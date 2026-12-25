import TwoBand.Calibration.FullCalibration
import TwoBand.Calibration.SweepLayers
import TwoBand.Calibration.Discrepancy
import TwoBand.Jets.FontainePrism
import OAI.NumberTheory.Beal.WindowPrice.Mix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.NumberField.Norm

/-!
# Tensor Sweeps, Discrepancy, Level Selection, & Reserve Extension (`spectral-main.tex` §7.5)

Assembles all §7.5 calibration machinery on top of `FullCalibration`, `SweepCost`,
`SweepLayers`, `Discrepancy`, `SweepPolar`, and `FontainePrism`:
1. **Multi-shift tile saturation (`shiftedBlock`, `cost_tile_shifted`, `shifted_layer_credit`)**:
   extends `TwoBand.Jets.cost_tile'` and `SweepCost` (`ShiftedTile`, `ShiftedStep`,
   `shifted_sweep_bound`, `shifted_warm`, `shifted_cold`) to pairwise disjoint bands carrying
   different Frobenius shifts `m_i`, plus `split_into_period` splitting any `log p_*`-disjoint
   family into a single fundamental period `Strip.period p_* l₀`.
2. **Integral Cramer denominators (`cramer_unit_comb`, `isUnit_modO_of_norm_lt_prime`,
   `has_jet_of_cramer_comb`) & Tensor Gram-Schmidt (`tensor_gs_residual`,
   `expect_norm_sq_linear_indep`)**: clears denominators over `𝓞 K` with explicit norm bounds
   below `p_*`, and computes the exact independent second moment of lower-triangular tensor
   orthogonal projections with zero `log N_w` loss.
3. **Tensor packet arrays, factor-sum identity (`eq:C5-factor-sum`), `piMarkerState`,
   `normalized_shadow_swap`, & `lem_C5_sweep`**: constructs the tensor array of independent
   packets, small-`ℓ` pointwise-bounded shadows, uniform-depth calibration (`eq:C5-uniform`),
   and positive-scale / zero-scale sweep bounds with arbitrary extra jet and residue credits `E_j`.
4. **`prop_C5_discrepancy`, `lem_C5_selection`, `prop_C5_selected`**: proves the `O(√G (log G)^{c+1})`
   discrepancy bound, common-shift stability, groupwise basal extension, level selection, and
   selected-level upper bound (`eq:C5-upper`) & shift formula (`eq:C5-shift`).
5. **Reserve prefix extension & shortfall (`thm:C(5)`)**: mode-`M` old-marker fee bound,
   telescoping `L`-average increment, and `o(1)` intermediate shortfall via
   `TreeShadow.reserve_prefix_shortfall`.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500

namespace TwoBand.Calibration.TensorSweep

open Real NumberField Filter Matrix
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.BProbe OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open TwoBand.Jets TwoBand.Calibration TwoBand.Calibration.SweepCost
open TwoBand.Calibration.Period TwoBand.Calibration.Period.Schedule
open TwoBand.Calibration.Period.Schedule.CorrectedRoute
open TwoBand.Calibration.FullCalibration
open scoped BigOperators Classical Topology

/-! ## Section 1 · Multi-shift Tile Saturation, `split_into_period`, & Shifted Sweeps -/

section MultiShiftTile

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K} {I : Sector}

/-- Restrict a strip to an arbitrary measurable set `E : Set ℝ`. -/
def stripRestrict (g : Strip b) (E : Set ℝ) (hE : MeasurableSet E) : Strip b :=
  g.lower (E.indicator g) (g.measurable.indicator hE)
    (fun r _ => by
      by_cases hr : r ∈ E
      · rw [Set.indicator_of_mem hr]; exact ⟨g.nonneg _, le_rfl⟩
      · rw [Set.indicator_of_notMem hr]; exact ⟨le_rfl, g.nonneg _⟩)
    (fun r hr => by
      by_cases hE' : r ∈ E
      · rw [Set.indicator_of_mem hE', g.off hr]
      · exact Set.indicator_of_notMem hE' _)

lemma stripRestrict_apply (g : Strip b) (E : Set ℝ) (hE : MeasurableSet E) (r : ℝ) :
    stripRestrict g E hE r = E.indicator g r := rfl

lemma stripRestrict_le (g : Strip b) (E : Set ℝ) (hE : MeasurableSet E) :
    stripRestrict g E hE ≤ g := by
  intro r
  rw [stripRestrict_apply]
  by_cases hr : r ∈ E
  · rw [Set.indicator_of_mem hr]
  · rw [Set.indicator_of_notMem hr]; exact g.nonneg r

lemma stripRestrict_chord {t : ℝ} {f g h : Strip b} (hc : Strip.Chord t f g h)
    (E : Set ℝ) (hE : MeasurableSet E) :
    Strip.Chord t (stripRestrict f E hE) (stripRestrict g E hE) (stripRestrict h E hE) := by
  refine ⟨hc.1, fun r hr => ?_⟩
  simp only [stripRestrict_apply]
  by_cases hmem : r ∈ E
  · simp only [Set.indicator_of_mem hmem, hc.2 r hr]
  · simp only [Set.indicator_of_notMem hmem, mul_zero, add_zero]

lemma stripCut_chord {t : ℝ} {f g h : Strip b} (hc : Strip.Chord t f g h) (D : Band) :
    Strip.Chord t (f.cut D) (g.cut D) (h.cut D) := by
  refine ⟨hc.1, fun r hr => ?_⟩
  by_cases hmem : r ∈ D
  · rw [f.cut_of_mem hmem, g.cut_of_mem hmem, h.cut_of_mem hmem, hc.2 r hr]
  · rw [f.cut_on D hmem, g.cut_on D hmem, h.cut_on D hmem, mul_zero, mul_zero, add_zero]

lemma stripRestrict_area (g : Strip b) (E : Set ℝ) (hE : MeasurableSet E) :
    (stripRestrict g E hE).area = ∫ r, E.indicator g r ∂Profile.logHaar := rfl

lemma stripCut_area (g : Strip b) (D : Band) :
    (g.cut D).area = ∫ r, (D : Set ℝ).indicator g r ∂Profile.logHaar := rfl

lemma strip_disjoint_cut_of_disjoint (g : Strip b) {D₁ D₂ : Band}
    (hd : Disjoint (D₁ : Set ℝ) (D₂ : Set ℝ)) :
    Disjoint (g.cut D₁) (g.cut D₂) :=
  (g.cut_on D₁).disjoint (g.cut_on D₂) hd

lemma strip_disjoint_cut_restrict (g : Strip b) {α : Type*} {S : Finset α}
    (B : α → Band) (hU : MeasurableSet (⋃ i ∈ S, (B i : Set ℝ))ᶜ) {i : α} (hi : i ∈ S) :
    Disjoint (g.cut (B i)) (stripRestrict g (⋃ j ∈ S, (B j : Set ℝ))ᶜ hU) := by
  rw [Strip.disjoint_iff]
  intro r
  by_cases hr : r ∈ B i
  · right
    rw [stripRestrict_apply, Set.indicator_of_notMem]
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_not]
    exact ⟨i, hi, hr⟩
  · exact Or.inl (g.cut_on (B i) hr)

lemma strip_sup_cuts_restrict (g : Strip b) {α : Type*} (S : Finset α) (B : α → Band)
    (hU : MeasurableSet (⋃ i ∈ S, (B i : Set ℝ))ᶜ) :
    (S.sup fun i => g.cut (B i)) ⊔ stripRestrict g (⋃ i ∈ S, (B i : Set ℝ))ᶜ hU = g := by
  refine le_antisymm (sup_le (Finset.sup_le fun i _ => g.cut_le (B i)) (stripRestrict_le g _ hU)) ?_
  intro r
  by_cases hr : ∃ i ∈ S, r ∈ B i
  · obtain ⟨i, hi, hri⟩ := hr
    have h1 : g.cut (B i) ≤ S.sup (fun j => g.cut (B j)) := Finset.le_sup (f := fun j => g.cut (B j)) hi
    have h2 : S.sup (fun j => g.cut (B j)) ≤
        (S.sup fun j => g.cut (B j)) ⊔ stripRestrict g (⋃ j ∈ S, (B j : Set ℝ))ᶜ hU := le_sup_left
    calc g r = g.cut (B i) r := (g.cut_of_mem hri).symm
      _ ≤ _ := (h1.trans h2) r
  · have hmem : r ∈ (⋃ i ∈ S, (B i : Set ℝ))ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
      exact fun ⟨i, hi, hri⟩ => hr ⟨i, hi, hri⟩
    have h2 : stripRestrict g (⋃ j ∈ S, (B j : Set ℝ))ᶜ hU ≤
        (S.sup fun j => g.cut (B j)) ⊔ stripRestrict g (⋃ j ∈ S, (B j : Set ℝ))ᶜ hU := le_sup_right
    calc g r = stripRestrict g (⋃ i ∈ S, (B i : Set ℝ))ᶜ hU r := by
          rw [stripRestrict_apply, Set.indicator_of_mem hmem]
      _ ≤ _ := h2 r

lemma strip_area_cuts_add_restrict (g : Strip b) {α : Type*} (S : Finset α) (B : α → Band)
    (hdisj : (S : Set α).Pairwise fun i j => Disjoint (B i : Set ℝ) (B j : Set ℝ))
    (hU : MeasurableSet (⋃ i ∈ S, (B i : Set ℝ))ᶜ) :
    (∑ i ∈ S, (g.cut (B i)).area) + (stripRestrict g (⋃ i ∈ S, (B i : Set ℝ))ᶜ hU).area =
      g.area := by
  have hint_cut (i : α) : MeasureTheory.Integrable ((B i : Set ℝ).indicator g) Profile.logHaar :=
    (g.cut (B i)).integral
  have hint_rest : MeasureTheory.Integrable ((⋃ i ∈ S, (B i : Set ℝ))ᶜ.indicator g) Profile.logHaar :=
    (stripRestrict g _ hU).integral
  simp_rw [stripCut_area, stripRestrict_area]
  rw [← MeasureTheory.integral_finsetSum S (fun i _ => hint_cut i),
    ← MeasureTheory.integral_add (MeasureTheory.integrable_finsetSum S fun i _ => hint_cut i) hint_rest]
  unfold Strip.area
  congr 1
  funext r
  by_cases hr : ∃ i ∈ S, r ∈ B i
  · obtain ⟨i, hi, hri⟩ := hr
    have hnot_rest : r ∉ (⋃ j ∈ S, (B j : Set ℝ))ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_not]
      exact ⟨i, hi, hri⟩
    rw [Set.indicator_of_notMem hnot_rest, add_zero, Finset.sum_eq_single i]
    · exact Set.indicator_of_mem hri _
    · intro j hj hji
      exact Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hi hj hji.symm) hri) _
    · intro hni; exact (hni hi).elim
  · have hmem : r ∈ (⋃ j ∈ S, (B j : Set ℝ))ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
      exact fun ⟨i, hi, hri⟩ => hr ⟨i, hi, hri⟩
    have hsum0 : ∑ i ∈ S, (B i : Set ℝ).indicator g r = 0 :=
      Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (fun hri => hr ⟨i, hi, hri⟩) _
    rw [hsum0, zero_add, Set.indicator_of_mem hmem]

omit [NumberField K] in
lemma curved_sup {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {A B : Strip b → BProbe L I X} (hA : Curved A) (hB : Curved B) :
    Curved (fun g => A g ⊔ B g) := by
  intro t f g h hc Y _ _ x
  change Read.Interp t ((A f ⊔ B f).read x) ((A g ⊔ B g).read x) ((A h ⊔ B h).read x)
  rw [BProbe.read_sup, BProbe.read_sup, BProbe.read_sup]
  exact (hA hc x).sup (hB hc x)

omit [NumberField K] in
lemma curved_finset_sup {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {α : Type*} (S : Finset α) (A : α → Strip b → BProbe L I X)
    (hA : ∀ i ∈ S, Curved (A i)) :
    Curved (fun g => S.sup fun i => A i g) := by
  intro t f g h hc Y _ _ x
  change Read.Interp t ((S.sup fun i => A i f).read x) ((S.sup fun i => A i g).read x)
    ((S.sup fun i => A i h).read x)
  rw [BProbe.read_finset_sup, BProbe.read_finset_sup, BProbe.read_finset_sup]
  exact Read.interp_finset_sup fun i hi => hA i hi hc x

lemma measurableSet_compl_biUnion_band {α : Type*} (S : Finset α) (B : α → Band) :
    MeasurableSet (⋃ i ∈ S, (B i : Set ℝ))ᶜ :=
  (Finset.measurableSet_biUnion S fun i _ => (B i).measurableSet).compl

/-- Multi-shift block probe combining `T.block I (m i) j` on pairwise disjoint bands `B i`
with `T.block I 0 j` on the complement. -/
def shiftedBlock (T : Frame L P b) (I : Sector) (j : ℕ) {α : Type*}
    (S : Finset α) (m : α → ℕ) (B : α → Band) (g : Strip b) : BProbe L I T.X :=
  (S.sup fun i => T.block I (m i) j (g.cut (B i))) ⊔
    T.block I 0 j (stripRestrict g (⋃ i ∈ S, (B i : Set ℝ))ᶜ (measurableSet_compl_biUnion_band S B))

lemma curved_shiftedBlock (T : Frame L P b) (I : Sector) (j : ℕ) {α : Type*}
    (S : Finset α) (m : α → ℕ) (B : α → Band) :
    Curved (shiftedBlock T I j S m B) := by
  have hblk (k : ℕ) : Curved (T.block I k j) :=
    Curved.pull (X := T.X) (Y := T.X) (T.interp_F I) (T.C.act (P.xi k ^ (b.n - j)))
  have h1 : Curved (fun g => S.sup fun i => T.block I (m i) j (g.cut (B i))) := by
    intro t f g h hc Y _ _ x
    exact curved_finset_sup (X := T.X) S (fun i g => T.block I (m i) j (g.cut (B i)))
      (fun i _ => fun hc' _ _ _ x' => hblk (m i) (stripCut_chord hc' (B i)) x') hc x
  have h2 : Curved (fun g =>
      T.block I 0 j (stripRestrict g (⋃ i ∈ S, (B i : Set ℝ))ᶜ (measurableSet_compl_biUnion_band S B))) := by
    intro t f g h hc Y _ _ x
    exact hblk 0 (stripRestrict_chord hc _ (measurableSet_compl_biUnion_band S B)) x
  intro t f g h hc Y _ _ x
  exact curved_sup (X := T.X) h1 h2 hc x

lemma cap_shiftedBlock (T : Frame L P b) (I : Sector) {j : ℕ} {α : Type*}
    (S : Finset α) (m : α → ℕ) (B : α → Band)
    (hm : ∀ i ∈ S, m i ≤ b.shifts) (hj : j ≤ b.n)
    (hdisj : (S : Set α).Pairwise fun i k => Disjoint (B i : Set ℝ) (B k : Set ℝ))
    (g : Strip b) :
    (shiftedBlock T I j S m B g).cap = (j * Module.finrank ℚ K : ℝ) * g.area := by
  let hU := measurableSet_compl_biUnion_band S B
  let g_rest := stripRestrict g (⋃ i ∈ S, (B i : Set ℝ))ᶜ hU
  let S' : Finset (Option α) := insert none (S.image some)
  let g' : Option α → Strip b
    | none => g_rest
    | some i => g.cut (B i)
  let A' : Option α → BProbe L I T.X
    | none => T.block I 0 j g_rest
    | some i => T.block I (m i) j (g.cut (B i))
  have hsup_eq : shiftedBlock T I j S m B g = S'.sup A' := by
    unfold shiftedBlock S'
    rw [Finset.sup_insert, Finset.sup_image, sup_comm]
    rfl
  have hle' : ∀ x ∈ S', A' x ≤ T.F I (g' x) := by
    intro x _
    cases x with
    | none => exact T.block_le I 0 j g_rest
    | some i => exact T.block_le I (m i) j (g.cut (B i))
  have hdisj' : (S' : Set (Option α)).Pairwise fun x y => Disjoint (g' x) (g' y) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, S', Finset.mem_insert, Finset.mem_image] at hx hy
    rcases hx with rfl | ⟨i, hi, rfl⟩
    · rcases hy with rfl | ⟨k, hk, rfl⟩
      · exact (hxy rfl).elim
      · exact (strip_disjoint_cut_restrict g B hU hk).symm
    · rcases hy with rfl | ⟨k, hk, rfl⟩
      · exact strip_disjoint_cut_restrict g B hU hi
      · have hik : i ≠ k := fun h => hxy (congrArg some h)
        exact strip_disjoint_cut_of_disjoint g (hdisj hi hk hik)
  rw [hsup_eq, T.additive_split g' A' hle' hdisj']
  have hnone : (none : Option α) ∉ S.image some := by simp
  rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  simp only [A']
  rw [cap_block' T I (Nat.zero_le _) hj g_rest]
  have hsum_cap : ∑ i ∈ S, (T.block I (m i) j (g.cut (B i))).cap =
      ∑ i ∈ S, ((j : ℝ) * Module.finrank ℚ K) * (g.cut (B i)).area :=
    Finset.sum_congr rfl fun i hi => by
      rw [cap_block' T I (hm i hi) hj (g.cut (B i)), mul_assoc]
  rw [hsum_cap, ← Finset.mul_sum, ← mul_assoc, ← mul_add, add_comm g_rest.area,
    strip_area_cuts_add_restrict g S B hdisj hU]

lemma block_eq_zero_of_low (T : Frame L P b) (I : Sector) {m j : ℕ} {g : Strip b}
    (hl : g.Low (threshold p m)) :
    T.block I m j g = T.block I 0 j g := by
  have hp_m : T.C.star ((p.val : P.R) ^ (b.n - j)) (T.F I g) = T.block I m j g :=
    T.C.star_congr (T.C.kill_dvd (T.kill_p_sub_xi I hl) (sub_dvd_pow_sub_pow ..))
  have hl0 : g.Low (threshold p 0) :=
    hl.mono (by rw [threshold_zero]; exact threshold_le p m)
  have hp_0 : T.C.star ((p.val : P.R) ^ (b.n - j)) (T.F I g) = T.block I 0 j g :=
    T.C.star_congr (T.C.kill_dvd (T.kill_p_sub_xi I hl0) (sub_dvd_pow_sub_pow ..))
  exact hp_m.symm.trans hp_0

lemma threshold_antitone (p : Nat.Primes) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    threshold p m₂ ≤ threshold p m₁ := by
  unfold threshold
  exact div_le_div_of_nonneg_left (log_prime_pos p).le
    (pow_pos (one_pos.trans (prime_gt p)) m₁)
    (pow_le_pow_right₀ (prime_gt p).le h)

/-- **Multi-shift arbitrary-order tile saturation**: extends `TwoBand.Jets.cost_tile'` to any
subprobe of `shiftedBlock T I j S m B g` on a simple strip `g`. -/
theorem cost_tile_shifted (T : Frame L P b) (I : Sector) {j : ℕ} {α : Type*}
    (S : Finset α) (m : α → ℕ) (B : α → Band)
    (hm : ∀ i ∈ S, m i ≤ b.shifts) (hj : j ≤ b.n)
    (hdisj : (S : Set α).Pairwise fun i k => Disjoint (B i : Set ℝ) (B k : Set ℝ))
    (y : ModO K (p.val ^ j) → 𝓞 K) (hy : ∀ x, modO _ (y x) = x)
    {g : Strip b} (hs : g.Simple) {A : BProbe L I T.X}
    (ha : A ≤ shiftedBlock T I j S m B g) :
    ((A.pull T.lit).read (fun _ x => modO _ (y x))).cost = scale u I A.cap := by
  rw [read_pull]
  refine cost_read_eq_of_le _ ha ?_
  let m_max : ℕ := S.sup m
  refine Curved.cost_sat (curved_shiftedBlock T I j S m B) (j * Module.finrank ℚ K)
    (cap_shiftedBlock T I S m B hm hj hdisj) _ (threshold_pos p m_max) ?_ hs
  intro f D t hd hf hl
  have hsh_eq : shiftedBlock T I j S m B f = T.block I 0 j f := by
    unfold shiftedBlock
    have hlow_i (i : α) (hi : i ∈ S) : (f.cut (B i)).Low (threshold p (m i)) := by
      intro r hr
      calc r * (f.cut (B i) r) ≤ r * f r := mul_le_mul_of_nonneg_left (f.cut_le (B i) r) hr.le
        _ ≤ threshold p m_max := hl r hr
        _ ≤ threshold p (m i) := threshold_antitone p (Finset.le_sup (f := m) hi)
    have hsup_eq : (S.sup fun i => T.block I (m i) j (f.cut (B i))) =
        S.sup fun i => T.block I 0 j (f.cut (B i)) :=
      Finset.sup_congr rfl fun i hi => block_eq_zero_of_low T I (hlow_i i hi)
    rw [hsup_eq]
    have hblock_sup : ∀ f₁ f₂ : Strip b, T.block I 0 j (f₁ ⊔ f₂) =
        T.block I 0 j f₁ ⊔ T.block I 0 j f₂ := fun f₁ f₂ => by
      simp only [Frame.block, Frame.F_sup, Coeff.star_sup]
    rw [← through_sup (T.block I 0 j) hblock_sup (T.block_bot I 0 j),
      ← hblock_sup, strip_sup_cuts_restrict f S B (measurableSet_compl_biUnion_band S B)]
  have hl0 : f.Low (threshold p 0) :=
    hl.mono (by rw [threshold_zero]; exact threshold_le p m_max)
  have e (i : ι) : (fun x => down (pow_dvd_pow p.val hj) i (modO _ (y x))) = id :=
    funext fun x => (down_modO ..).trans (hy x)
  rw [hsh_eq, ← read_pull, lit_block' T I hd hf hl0 hj, read_pull, funext e,
    cost_read_id, cap_tap_prime K p j hf.1, cap_block' T I (Nat.zero_le _) hj,
    hf.area, hd.len]

/-- **Multi-shift layer credit**: combines `SweepCost.layer_credit` across pairwise disjoint
bands `B i` carrying arbitrary shifts `m i` (and arbitrary embeddings `σ` on each band). -/
theorem shifted_layer_credit (T : Frame L P b) (I : Sector)
    (hu : ‖(discr K : ℂ_[p])‖ = 1) {j : ℕ} (hj : 2 * j ≤ b.n)
    {α : Type*} (S : Finset α) (m : α → ℕ) (B : α → Band)
    (hm : ∀ i ∈ S, m i ≤ b.shifts)
    (hdisj : (S : Set α).Pairwise fun i k => Disjoint (B i : Set ℝ) (B k : Set ℝ))
    (g : α → Strip b) (hg : ∀ i ∈ S, (g i).On (B i))
    (f : α → (K →+* ℂ_[p]) → ℕ → Strip b)
    (hle : ∀ i ∈ S, ∀ σ, ∀ k < j, f i σ k ≤ g i)
    {A : BProbe L I T.X}
    (hA : ∀ i ∈ S, ∀ σ, ∀ k < j, T.jet I (m i, σ) (k + 1) (f i σ k) ≤ A) :
    ∑ i ∈ S, ∑ σ : K →+* ℂ_[p], ∑ k ∈ Finset.range j, (f i σ k).area ≤ A.cap := by
  let A_i (i : α) : BProbe L I T.X :=
    Finset.univ.sup fun σ : K →+* ℂ_[p] => layered T I (m i, σ) j (f i σ)
  have hAi_le_F (i : α) (hi : i ∈ S) : A_i i ≤ T.F I (g i) := by
    refine Finset.sup_le fun σ _ => Finset.sup_le fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    exact (T.jet_le I _ _ _).trans (T.F_mono I (hle i hi σ k hk'))
  have hAi_le_A : S.sup A_i ≤ A :=
    Finset.sup_le fun i hi => Finset.sup_le fun σ _ => Finset.sup_le fun k hk =>
      hA i hi σ k (Finset.mem_range.mp hk)
  have hdisj_g : (S : Set α).Pairwise fun i k => Disjoint (g i) (g k) :=
    fun i hi k hk hik => (hg i hi).disjoint (hg k hk) (hdisj hi hk hik)
  refine le_trans ?_ (cap_mono hAi_le_A)
  rw [T.additive_split g A_i hAi_le_F hdisj_g]
  refine Finset.sum_le_sum fun i hi => ?_
  exact SweepCost.layer_credit T hu (hm i hi) hj id (fun _ => g i) (f i)
    (fun σ _ k hk => hle i hi σ k hk)
    (fun σ₁ _ σ₂ _ hne heq => (hne heq).elim)
    (fun σ _ k hk => Finset.le_sup_of_le (Finset.mem_univ σ)
      (Finset.le_sup (f := fun a => T.jet I (m i, σ) (a + 1) (f i σ a)) (Finset.mem_range.mpr hk)))

/-- Multi-shift variant of `SweepCost.Tile`: probe bounded by `shiftedBlock` on a simple strip. -/
structure ShiftedTile (L : Series u) (I : Sector) (K : Type) [Field K] [NumberField K] where
  p : Nat.Primes
  budget : Budget p
  prism : Prism p K
  frame : Frame L prism budget
  j : ℕ
  precision : j ≤ budget.n
  α : Type
  S : Finset α
  shifts : α → ℕ
  shifts_le : ∀ i ∈ S, shifts i ≤ budget.shifts
  bands : α → Band
  disj : (S : Set α).Pairwise fun i k => Disjoint (bands i : Set ℝ) (bands k : Set ℝ)
  strip : Strip budget
  simple : strip.Simple
  probe : BProbe L I frame.X
  within : probe ≤ shiftedBlock frame I j S shifts bands strip

namespace ShiftedTile

variable (D : ShiftedTile L I K)

abbrev Digits := ModO K (D.p.val ^ D.j)
abbrev measured := D.probe.pull D.frame.lit
abbrev reduce := (modO (K := K) (D.p.val ^ D.budget.n)).toAddMonoidHom

lemma credit (P : 𝓞 K) (z : D.Digits → 𝓞 K)
    (hz : ∀ y, modO _ (P * z y) = y) (a : ℝ) :
    ((D.measured.cool a).read (fun _ y => D.reduce (P * z y))).cost =
      Asymptotic.const u (I.mass * (D.probe.cool a).cap) := by
  rw [measured, BProbe.cool_pull]
  exact cost_tile_shifted D.frame I D.S D.shifts D.bands D.shifts_le D.precision D.disj
    (fun y => P * z y) hz D.simple ((D.probe.cool_le a).trans D.within)

end ShiftedTile

/-- Multi-shift per-coordinate sweep data (exact mirror of `SweepCost.Step` with `ShiftedTile`). -/
structure ShiftedStep (L : Series u) {X : Type} [Fintype X] (A : Env X) (I : Sector)
    (U : X → 𝓞 K) (b : ℝ) where
  D : ShiftedTile L I K
  ceil : D.probe.Ceil b
  P : 𝓞 K
  nz : P ≠ 0
  z : D.Digits → 𝓞 K
  lift : ∀ y, modO _ (P * z y) = y
  F : Type
  [grp : AddCommGroup F]
  [fin : Fintype F]
  aux : BProbe L I (fun _ => F)
  auxCeil : aux.Ceil b
  reduce : 𝓞 K →+ F
  plus : F → 𝓞 K
  auxLift : ∀ y t, reduce (P * (z y + plus t)) = t
  Z : Type
  label : X → Z
  typed : A.Typed I label
  congr : ∀ x x', label x = label x' → P ∣ U x - U x'
  est : (K →+* ℂ) → Z → ℂ
  s : (K →+* ℂ) → ℝ
  nonneg : ∀ σ, 0 ≤ s σ
  moment : let _ := Fintype.ofFinite D.Digits
           ∀ σ, (𝔼 w, ‖residual U P (fun t : D.Digits × F => z t.1 + plus t.2) label est σ w‖ ^ 2)
             ≤ exp (s σ) ^ 2

attribute [instance] ShiftedStep.grp ShiftedStep.fin

namespace ShiftedStep

variable {X : Type} [Fintype X] [Nonempty X] {A : Env X} {U : X → 𝓞 K} {b_top : ℝ}
variable (D : ShiftedStep L A I U b_top)

def need : Read L (fun _ => A) := ask b_top D.label ⊔
  (D.D.measured.raw.prod D.aux.raw).read (fun i x => combined (fun _ => D.D.reduce) D.reduce i (U x))

def price (a : ℝ) : ℝ :=
  (b_top - a) * (∑ σ, (D.s σ + 7)) - ((D.D.probe.cool a).cap + (D.aux.cool a).cap)

def Budgeted (a price_v slack extra : ℝ) : Prop :=
  ∃ base : ℝ, (∑ σ, (D.s σ + 7)) ≤ price_v + slack + base ∧
    (b_top - a) * base + extra ≤ (D.D.probe.cool a).cap + (D.aux.cool a).cap

omit [Nonempty X] in
lemma Budgeted.le {a price_v slack extra : ℝ}
    (h : D.Budgeted a price_v slack extra) (hab : a ≤ b_top) :
    D.price a ≤ (b_top - a) * (price_v + slack) - extra := by
  obtain ⟨base, hs, hc⟩ := h
  unfold ShiftedStep.price
  linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hab), hc]

theorem cost {a : ℝ} (S : Read L (fun _ => A)) (hU : A.Typed I U)
    (ha : 0 ≤ a) (hab : a ≤ b_top) (hstart : ask a U ≤ S) (hneed : D.need ≤ S) :
    (S ⊔ ask b_top U).cost ≤ S.cost + Asymptotic.const u (I.mass * D.price a) := by
  let _ := Fintype.ofFinite D.D.Digits
  have hh := SweepCost.coordinate_aux S U hU D.nz D.z D.plus ha hab D.label D.typed D.est D.congr
    hstart (le_sup_left.trans hneed) D.s D.nonneg D.moment D.D.measured D.aux
    (fun _ => D.D.reduce) D.reduce D.auxLift (D.ceil.pull (ha.trans hab) _) D.auxCeil
    (le_sup_right.trans hneed)
  rw [D.D.credit D.P D.z D.lift] at hh
  rw [price, mul_sub, mul_add, ← mul_assoc, map_sub, map_add, ← add_sub_assoc, le_sub_iff_add_le]
  exact hh

end ShiftedStep

/-- Multi-shift positive-scale sweep bound (direct mirror of `SweepCost.sweep_bound`). -/
theorem shifted_sweep_bound {X J : Type} [Fintype X] [Nonempty X] [Fintype J] [LinearOrder J]
    {A : Env X} (R : Read L (fun _ => A)) (U : J → X → 𝓞 K)
    (hU : ∀ j, A.Typed I (U j)) (d t : J → ℝ) (hd : ∀ j, 0 ≤ d j) (ht : ∀ j, d j ≤ t j)
    (price extra : J → ℝ) (slack : ℝ) (D : ∀ j, ShiftedStep L A I (U j) (t j))
    (hs : ∀ j, (D j).need ≤ SweepCost.before R U d t j)
    (hb : ∀ j, (D j).Budgeted (d j) (price j) slack (extra j)) :
    (R ⊔ taps L A U t).cost ≤ (R ⊔ taps L A U d).cost +
      Asymptotic.const u (I.mass * ∑ j, ((t j - d j) * (price j + slack) - extra j)) := by
  have htele := SweepCost.telescope (R ⊔ taps L A U d) (fun j => ask (t j) (U j))
    (fun j => I.mass * (D j).price (d j)) fun j =>
      (D j).cost (SweepCost.before R U d t j) (hU j) (hd j) (ht j)
        (((Finset.le_sup (f := fun i => ask (d i) (U i))
          (Finset.mem_univ j)).trans le_sup_right).trans le_sup_left) (hs j)
  change ((R ⊔ taps L A U d) ⊔ taps L A U t).cost ≤ _ at htele
  rw [sup_assoc, sup_eq_right.mpr (taps_mono _ _ _ ht), ← Finset.mul_sum] at htele
  refine htele.trans (add_le_add le_rfl ?_)
  rw [Asymptotic.const_le]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    ShiftedStep.Budgeted.le (D j) (hb j) (ht j)) I.mass_pos.le

/-- Multi-shift supplies predicate for `WindowPrice.System`. -/
def ShiftedSupplies {X J : Type} [Fintype X] [Nonempty X] [Fintype J] [LinearOrder J]
    {A : Env X} {v : FinPlace K} {κ : ℝ} (R : Test K A) (I : Sector) (U : J → X → 𝓞 K)
    (d t price : J → ℝ) (slack : ℝ) (Z : ScaledModel v κ) : Prop :=
  ∃ D : ∀ j, ShiftedStep Z.series A I (U j) (t j),
    (∀ j, (D j).need ≤ SweepCost.before (R.read Z) U d t j) ∧
    ∀ j, (D j).Budgeted (d j) (price j) slack 0

theorem shifted_warm [Profiles] {X J : Type} [Fintype X] [Nonempty X] [Fintype J] [LinearOrder J]
    {A : Env X} (sys : WindowPrice.System K) (v : FinPlace K) {κ : ℝ} (hk : 0 < κ)
    (R : Test K A) (U : J → X → 𝓞 K) (hU : ∀ j, A.Typed I (U j))
    (d t : J → ℝ) (hd : ∀ j, 0 ≤ d j) (ht : ∀ j, d j ≤ t j)
    (price : J → ℝ) (slack : ℝ)
    (hs : ∀ Z : ScaledModel v κ, ShiftedSupplies R I U d t price slack Z) :
    (sys.W v κ).cost (SweepCost.test R U hU t) ≤ (sys.W v κ).cost (SweepCost.test R U hU d) +
      I.mass * ∑ j, (t j - d j) * (price j + slack) := by
  transfer_price sys.W_transfer v hk
  intro Z
  obtain ⟨D, hs, hb⟩ := hs Z
  rw [← Asymptotic.const_le (u := Z.U), map_add, Z.const_testPrice, Z.const_testPrice,
    read_test, read_test]
  simpa only [sub_zero] using shifted_sweep_bound (R.read Z) U hU d t hd ht price (fun _ => 0)
    slack D hs hb

theorem shifted_cold [Profiles] {X J : Type} [Fintype X] [Nonempty X] [Fintype J] [LinearOrder J]
    {A : Env X} (sys : WindowPrice.System K) (v : FinPlace K)
    (R : Test K A) (hR : R.Pure) (U : J → X → 𝓞 K) (hU : ∀ j, A.Typed I (U j))
    (d t : J → ℝ) (hd : ∀ j, 0 ≤ d j) (ht : ∀ j, d j ≤ t j)
    (price : J → ℝ) (slack : ℝ)
    (hs : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ Z : ScaledModel v κ, ShiftedSupplies R I U d t price slack Z) :
    sys.C.cost (SweepCost.test R U hU t) - sys.C.cost (SweepCost.test R U hU d) ≤
      I.mass * ∑ j, (t j - d j) * (price j + slack) := by
  apply sub_nonpos.mp
  have hl : Tendsto (fun κ : ℝ => κ * ((SweepCost.test R U hU t).fee / v.place.weight))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      (a := 0) (s := Set.Ioi (0 : ℝ))
      ((tendsto_id (α := ℝ)).mul_const ((SweepCost.test R U hU t).fee / v.place.weight))
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin, hs] with κ hk hκ
  have hk' : 0 < κ := hk
  linarith only [sys.pf_single v hk' (SweepCost.pure R hR U hU t),
    sys.dom v hk' (SweepCost.pure R hR U hU d),
    shifted_warm sys v hk' R U hU d t hd ht price slack hκ]

/-! ### Splitting a `log p`-disjoint family of bands into a single fundamental period -/

/-- A single piece obtained by projecting a band `B` into `Strip.period p l₀ hl₀` at shift `m`. -/
structure PeriodPiece (p : Nat.Primes) (l₀ : ℝ) (hl₀ : 0 < l₀) where
  band : Band
  shift : ℕ
  sub_period : band ≤ Strip.period p l₀ hl₀

/-- Split a band `B` with `l₀ ≤ B.lo` and `B.hi < p * B.lo` into 1 or 2 pieces inside
`Strip.period p l₀ hl₀`, preserving total log-length and with each shifted piece `≤ B`. -/
lemma split_band_into_period (p : Nat.Primes) {l₀ : ℝ} (hl₀ : 0 < l₀) (B : Band)
    (hlo : l₀ ≤ B.lo) (hlen : B.hi < (p.val : ℝ) * B.lo) :
    ∃ (pieces : Finset (PeriodPiece p l₀ hl₀)),
      (∀ c ∈ pieces, c.band.scale ((p.val : ℝ) ^ c.shift) (pow_pos (one_pos.trans (prime_gt p)) _) ≤ B) ∧
      (∀ c ∈ pieces, (c.shift : ℝ) * log (p.val : ℝ) ≤ log (B.hi / l₀)) ∧
      (pieces : Set (PeriodPiece p l₀ hl₀)).Pairwise
        (fun c₁ c₂ => Disjoint (c₁.band : Set ℝ) (c₂.band : Set ℝ)) ∧
      (∑ c ∈ pieces, c.band.len) = B.len := by
  have hp1 : (1 : ℝ) < p.val := prime_gt p
  have hp_pos : (0 : ℝ) < p.val := one_pos.trans hp1
  have hlogp : 0 < log (p.val : ℝ) := log_prime_pos p
  have hratio_ge : 1 ≤ B.lo / l₀ := (one_le_div hl₀).mpr hlo
  have hlog_nn : 0 ≤ log (B.lo / l₀) / log (p.val : ℝ) := div_nonneg (log_nonneg hratio_ge) hlogp.le
  let m : ℕ := ⌊log (B.lo / l₀) / log (p.val : ℝ)⌋₊
  have hm_le : (m : ℝ) * log (p.val : ℝ) ≤ log (B.lo / l₀) :=
    (le_div_iff₀ hlogp).mp (Nat.floor_le hlog_nn)
  have hm_lt : log (B.lo / l₀) < ((m : ℝ) + 1) * log (p.val : ℝ) :=
    (div_lt_iff₀ hlogp).mp (Nat.lt_floor_add_one _)
  have hpm_pos : (0 : ℝ) < (p.val : ℝ) ^ m := pow_pos hp_pos m
  have hpm1_pos : (0 : ℝ) < (p.val : ℝ) ^ (m + 1) := pow_pos hp_pos (m + 1)
  have hpow_le : (p.val : ℝ) ^ m * l₀ ≤ B.lo := by
    have h1 : (p.val : ℝ) ^ m ≤ B.lo / l₀ := by
      rw [← exp_log (div_pos B.pos hl₀), ← exp_log hpm_pos, Real.log_pow]
      exact exp_le_exp.mpr hm_le
    exact (le_div_iff₀ hl₀).mp h1
  have hlo_lt : B.lo < (p.val : ℝ) ^ (m + 1) * l₀ := by
    have h1 : B.lo / l₀ < (p.val : ℝ) ^ (m + 1) := by
      rw [← exp_log (div_pos B.pos hl₀), ← exp_log hpm1_pos, Real.log_pow, Nat.cast_add, Nat.cast_one]
      exact exp_lt_exp.mpr hm_lt
    exact (div_lt_iff₀ hl₀).mp h1
  let mid : ℝ := (p.val : ℝ) ^ (m + 1) * l₀
  have hmid_pos : 0 < mid := mul_pos hpm1_pos hl₀
  by_cases hfit : B.hi ≤ mid
  · -- Single piece with shift `m`.
    let D₁ : Band := B.scale ((p.val : ℝ) ^ m)⁻¹ (inv_pos.mpr hpm_pos)
    have hD1_sub : D₁ ≤ Strip.period p l₀ hl₀ := by
      rw [Band.le_iff]
      simp only [D₁, Strip.period, Band.lo_scale, Band.hi_scale]
      constructor
      · rw [inv_mul_eq_div, le_div_iff₀ hpm_pos]; linarith
      · rw [inv_mul_eq_div, div_le_iff₀ hpm_pos]
        calc B.hi ≤ (p.val : ℝ) ^ (m + 1) * l₀ := hfit
          _ = (p.val : ℝ) * l₀ * (p.val : ℝ) ^ m := by rw [pow_succ]; ring
    let c₁ : PeriodPiece p l₀ hl₀ := ⟨D₁, m, hD1_sub⟩
    refine ⟨{c₁}, ?_, ?_, by simp, ?_⟩
    · intro c hc
      rw [Finset.mem_singleton.mp hc]
      rw [Band.le_iff]
      simp only [c₁, D₁, Band.lo_scale, Band.hi_scale]
      rw [← mul_assoc, mul_inv_cancel₀ hpm_pos.ne', one_mul, ← mul_assoc,
        mul_inv_cancel₀ hpm_pos.ne', one_mul]
      exact ⟨le_rfl, le_rfl⟩
    · intro c hc
      rw [Finset.mem_singleton.mp hc]
      exact hm_le.trans (log_le_log (div_pos B.pos hl₀) (div_le_div_of_nonneg_right B.lt.le hl₀.le))
    · simp only [Finset.sum_singleton, c₁, D₁, Band.len_scale]
  · -- Two pieces: `[B.lo, mid]` at shift `m`, and `[mid, B.hi]` at shift `m + 1`.
    push Not at hfit
    let B₁ : Band := ⟨B.lo, mid, B.pos, hlo_lt⟩
    let B₂ : Band := ⟨mid, B.hi, hmid_pos, hfit⟩
    let D₁ : Band := B₁.scale ((p.val : ℝ) ^ m)⁻¹ (inv_pos.mpr hpm_pos)
    let D₂ : Band := B₂.scale ((p.val : ℝ) ^ (m + 1))⁻¹ (inv_pos.mpr hpm1_pos)
    have hD1_sub : D₁ ≤ Strip.period p l₀ hl₀ := by
      rw [Band.le_iff]
      simp only [D₁, B₁, Strip.period, Band.lo_scale, Band.hi_scale, mid]
      constructor
      · rw [inv_mul_eq_div, le_div_iff₀ hpm_pos]; linarith
      · rw [inv_mul_eq_div, div_le_iff₀ hpm_pos, pow_succ]; linarith
    have hD2_sub : D₂ ≤ Strip.period p l₀ hl₀ := by
      rw [Band.le_iff]
      simp only [D₂, B₂, Strip.period, Band.lo_scale, Band.hi_scale, mid]
      constructor
      · rw [← mul_assoc, inv_mul_cancel₀ hpm1_pos.ne', one_mul]
      · rw [inv_mul_eq_div, div_le_iff₀ hpm1_pos]
        calc B.hi ≤ (p.val : ℝ) * B.lo := hlen.le
          _ ≤ (p.val : ℝ) * ((p.val : ℝ) ^ (m + 1) * l₀) := mul_le_mul_of_nonneg_left hlo_lt.le hp_pos.le
          _ = (p.val : ℝ) * l₀ * (p.val : ℝ) ^ (m + 1) := by ring
    have hD2_lt_D1 : D₂.hi < D₁.lo := by
      simp only [D₁, D₂, B₁, B₂, Band.lo_scale, Band.hi_scale]
      rw [inv_mul_eq_div, inv_mul_eq_div, div_lt_div_iff₀ hpm1_pos hpm_pos, pow_succ]
      have := mul_lt_mul_of_pos_right hlen hpm_pos
      linarith
    have hdisj12 : Disjoint (D₁ : Set ℝ) (D₂ : Set ℝ) := by
      rw [Set.disjoint_left]
      intro r hr1 hr2
      have h1 : D₁.lo ≤ r := hr1.1
      have h2 : r < D₂.hi := hr2.2
      linarith
    let c₁ : PeriodPiece p l₀ hl₀ := ⟨D₁, m, hD1_sub⟩
    let c₂ : PeriodPiece p l₀ hl₀ := ⟨D₂, m + 1, hD2_sub⟩
    have hne12 : c₁ ≠ c₂ := by
      intro h
      have hsh : c₁.shift = c₂.shift := congrArg PeriodPiece.shift h
      dsimp only [c₁, c₂] at hsh; omega
    have hm1_le : ((m + 1 : ℕ) : ℝ) * log (p.val : ℝ) ≤ log (B.hi / l₀) := by
      have h1 : (p.val : ℝ) ^ (m + 1) ≤ B.hi / l₀ := (le_div_iff₀ hl₀).mpr hfit.le
      rw [← Real.log_pow]
      exact log_le_log hpm1_pos h1
    refine ⟨{c₁, c₂}, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc2
      · rw [Band.le_iff]
        simp only [c₁, D₁, B₁, Band.lo_scale, Band.hi_scale]
        rw [← mul_assoc, mul_inv_cancel₀ hpm_pos.ne', one_mul, ← mul_assoc,
          mul_inv_cancel₀ hpm_pos.ne', one_mul]
        exact ⟨le_rfl, hfit.le⟩
      · rw [Finset.mem_singleton.mp hc2, Band.le_iff]
        simp only [c₂, D₂, B₂, Band.lo_scale, Band.hi_scale]
        rw [← mul_assoc, mul_inv_cancel₀ hpm1_pos.ne', one_mul, ← mul_assoc,
          mul_inv_cancel₀ hpm1_pos.ne', one_mul]
        exact ⟨hlo_lt.le, le_rfl⟩
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc2
      · exact hm_le.trans (log_le_log (div_pos B.pos hl₀) (div_le_div_of_nonneg_right B.lt.le hl₀.le))
      · rw [Finset.mem_singleton.mp hc2]; exact hm1_le
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hdisj12
      · exact hdisj12.symm
      · exact (hxy rfl).elim
    · rw [Finset.sum_pair hne12]
      dsimp only [c₁, c₂, D₁, D₂]
      rw [Band.len_scale, Band.len_scale, Band.len_eq, Band.len_eq, Band.len_eq]
      dsimp only [B₁, B₂]
      ring

/-- Pairwise disjointness modulo `log p` implies pairwise disjointness after `split_band_into_period`. -/
lemma periodPieces_disjoint_of_mod_log (p : Nat.Primes) {l₀ : ℝ} (hl₀ : 0 < l₀)
    {B₁ B₂ : Band}
    (hmod : ∀ r₁ ∈ B₁, ∀ r₂ ∈ B₂, ∀ z : ℤ, log r₁ - log r₂ ≠ z * log (p.val : ℝ))
    {c₁ c₂ : PeriodPiece p l₀ hl₀}
    (hc₁ : c₁.band.scale ((p.val : ℝ) ^ c₁.shift) (pow_pos (one_pos.trans (prime_gt p)) _) ≤ B₁)
    (hc₂ : c₂.band.scale ((p.val : ℝ) ^ c₂.shift) (pow_pos (one_pos.trans (prime_gt p)) _) ≤ B₂) :
    Disjoint (c₁.band : Set ℝ) (c₂.band : Set ℝ) := by
  have hp_pos : (0 : ℝ) < p.val := one_pos.trans (prime_gt p)
  rw [Set.disjoint_left]
  intro r hr1 hr2
  have h1 : (p.val : ℝ) ^ c₁.shift * r ∈ B₁ :=
    hc₁ ((Band.mem_scale ..).mpr (by rw [mul_div_cancel_left₀ _ (pow_pos hp_pos _).ne']; exact hr1))
  have h2 : (p.val : ℝ) ^ c₂.shift * r ∈ B₂ :=
    hc₂ ((Band.mem_scale ..).mpr (by rw [mul_div_cancel_left₀ _ (pow_pos hp_pos _).ne']; exact hr2))
  have hr_pos : 0 < r := c₁.band.mem_pos hr1
  refine hmod _ h1 _ h2 ((c₁.shift : ℤ) - (c₂.shift : ℤ)) ?_
  rw [Real.log_mul (pow_pos hp_pos _).ne' hr_pos.ne',
    Real.log_mul (pow_pos hp_pos _).ne' hr_pos.ne',
    Real.log_pow, Real.log_pow, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  ring

end MultiShiftTile

/-! ## Section 2 · Integral Cramer Denominators & Tensor Gram-Schmidt -/

section CramerAndGS

variable {K : Type} [Field K] [NumberField K]

private lemma norm_det_bound_complex {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) {B : ℝ} (h : ∀ i j, ‖M i j‖ ≤ B) :
    ‖M.det‖ ≤ (Nat.factorial (Fintype.card m) : ℝ) * B ^ Fintype.card m := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul, ← Fintype.card_perm, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun σ_p _ => ?_
  have hsign : ‖((↑(Equiv.Perm.sign σ_p) : ℤ) : ℂ)‖ = 1 := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs,
      Equiv.Perm.sign_abs, Int.cast_one]
  rw [norm_mul, hsign, one_mul, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _)

omit [NumberField K] in
/-- **Cramer integral combination (`§7.5` L10567–10574, `§7.6` L11473–11485)**:
given a finite family of bounded-height integral vectors `v : ι → (Fin N → 𝓞 K)` and an integral
target `w : Fin N → 𝓞 K` lying in their `K`-span, there exist `d : 𝓞 K` (`d ≠ 0`) and
`c : ι → 𝓞 K` such that `d • w = ∑ i, c i • v i` and `∀ σ : K →+* ℂ, ‖σ d‖ ≤ N! * B ^ N`. -/
theorem cramer_unit_comb {ι : Type*} [Fintype ι] {N : ℕ}
    (v : ι → Fin N → 𝓞 K) (w : Fin N → 𝓞 K) {B : ℝ} (hB : 1 ≤ B)
    (hv : ∀ (σ : K →+* ℂ) i j, ‖σ ((v i j : 𝓞 K) : K)‖ ≤ B)
    (hmem : (fun j => (w j : K)) ∈ Submodule.span K (Set.range fun i j => (v i j : K))) :
    ∃ (d : 𝓞 K) (c : ι → 𝓞 K), d ≠ 0 ∧
      (∀ j, d * w j = ∑ i, c i * v i j) ∧
      (∀ σ : K →+* ℂ, ‖σ (d : K)‖ ≤ (Nat.factorial N : ℝ) * B ^ N) := by
  -- Extract a linearly independent subset of indices whose images span `span K (range v)`.
  let vK : ι → Fin N → K := fun i j => (v i j : K)
  let V : Submodule K (Fin N → K) := Submodule.span K (Set.range vK)
  have hex_basis : ∃ (S : Finset ι), LinearIndependent K (fun i : S => vK i.1) ∧
      Submodule.span K (Set.range fun i : S => vK i.1) = V := by
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range vK)
    have hfin : s.Finite := (Set.finite_range vK).subset hs_sub
    let sFin : Finset (Fin N → K) := hfin.toFinset
    have hpick : ∀ x ∈ sFin, ∃ i : ι, vK i = x := fun x hx => hs_sub (hfin.mem_toFinset.mp hx)
    choose pick hpick using hpick
    let S : Finset ι := sFin.attach.image fun x => pick x.1 x.2
    have himg : Set.range (fun i : S => vK i.1) = s := by
      ext y
      constructor
      · rintro ⟨⟨i, hi⟩, rfl⟩
        obtain ⟨⟨x, hx⟩, _, hxi⟩ := Finset.mem_image.mp hi
        change vK i ∈ s
        rw [← hxi, hpick x hx]
        exact hfin.mem_toFinset.mp hx
      · intro hy
        have hx : y ∈ sFin := hfin.mem_toFinset.mpr hy
        refine ⟨⟨pick y hx, Finset.mem_image.mpr ⟨⟨y, hx⟩, Finset.mem_attach _ _, rfl⟩⟩, hpick y hx⟩
    have hinj : Function.Injective (fun i : S => vK i.1) := by
      intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
      obtain ⟨⟨x₁, hx₁⟩, _, h1⟩ := Finset.mem_image.mp hi₁
      obtain ⟨⟨x₂, hx₂⟩, _, h2⟩ := Finset.mem_image.mp hi₂
      have hx : x₁ = x₂ := by rw [← hpick x₁ hx₁, ← hpick x₂ hx₂, h1, h2]; exact heq
      subst hx
      exact Subtype.ext (h1.symm.trans h2)
    refine ⟨S, ?_, by rw [himg, hs_span]⟩
    have hli_range : LinearIndependent K (fun x : s => (x : Fin N → K)) := hs_li
    let e : S ≃ s := Equiv.ofBijective (fun i => ⟨vK i.1, himg ▸ ⟨i, rfl⟩⟩)
      ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        obtain ⟨i, hi⟩ := himg.symm ▸ hy; exact ⟨i, Subtype.ext hi⟩⟩
    exact hli_range.comp e e.injective
  obtain ⟨S, hS_li, hS_span⟩ := hex_basis
  let r : ℕ := S.card
  let eS : Fin r ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let rowsK : Fin r → Fin N → K := fun a => vK (eS a).1
  have hrows_li : LinearIndependent K rowsK := hS_li.comp eS eS.injective
  have hr_le : r ≤ N := by
    have := hrows_li.fintype_card_le_finrank
    simpa [Module.finrank_fin_fun] using this
  -- Express `w` in the `K`-span of `rowsK`.
  have hw_span : (fun j => (w j : K)) ∈ Submodule.span K (Set.range rowsK) := by
    have hrange : Set.range rowsK = Set.range (fun i : S => vK i.1) := by
      ext y; exact ⟨fun ⟨a, ha⟩ => ⟨eS a, ha⟩, fun ⟨i, hi⟩ => ⟨eS.symm i, by simpa [rowsK] using hi⟩⟩
    rw [hrange, hS_span]; exact hmem
  rw [Submodule.mem_span_range_iff_exists_fun] at hw_span
  obtain ⟨αK, hαK⟩ := hw_span
  -- The `r × N` matrix `A_K` has row rank `r`, hence column rank `r`, so `r` columns are linearly independent.
  let A_O : Matrix (Fin r) (Fin N) (𝓞 K) := Matrix.of fun a j => v (eS a).1 j
  let A_K : Matrix (Fin r) (Fin N) K := Matrix.of fun a j => (A_O a j : K)
  have hcol_span : Submodule.span K (Set.range A_K.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hrank_eq : Module.finrank K (Submodule.span K (Set.range A_K.col)) =
        Module.finrank K (Submodule.span K (Set.range A_K.row)) := by
      have h1 : A_K.rank = Module.finrank K (Submodule.span K (Set.range A_K.col)) := by
        rw [Matrix.rank, Matrix.range_mulVecLin]
      have h2 : A_Kᵀ.rank = Module.finrank K (Submodule.span K (Set.range A_K.row)) := by
        rw [Matrix.rank, Matrix.range_mulVecLin]; rfl
      rw [← h1, ← h2, Matrix.rank_transpose]
    rw [hrank_eq, Module.finrank_fin_fun]
    exact finrank_span_eq_card hrows_li |>.trans (Fintype.card_fin r)
  obtain ⟨cols_set, hcols_sub, hcols_span, hcols_li⟩ := exists_linearIndependent K (Set.range A_K.col)
  have hcols_fin : cols_set.Finite := (Set.finite_range A_K.col).subset hcols_sub
  let colsFin : Finset (Fin r → K) := hcols_fin.toFinset
  have hcols_card : colsFin.card = r := by
    let _ : Fintype cols_set := hcols_fin.fintype
    have hspan_top : Submodule.span K (cols_set : Set (Fin r → K)) = ⊤ := hcols_span.trans hcol_span
    have hcard := finrank_span_eq_card hcols_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan_top, finrank_top,
      Module.finrank_fin_fun] at hcard
    have hcoe : Fintype.card cols_set = colsFin.card := by
      rw [← Set.toFinset_card]
      exact congrArg Finset.card (by ext x; simp [colsFin])
    rw [← hcoe]
    exact hcard.symm
  have hpick_col : ∀ x ∈ colsFin, ∃ j : Fin N, A_K.col j = x :=
    fun x hx => hcols_sub (hcols_fin.mem_toFinset.mp hx)
  choose pickCol hpickCol using hpick_col
  let eC : Fin r ≃ colsFin := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcols_card])).symm
  let cols : Fin r → Fin N := fun b => pickCol (eC b).1 (eC b).2
  -- Square submatrix `B_O` on columns `cols` has nonzero determinant `d : 𝓞 K`.
  let B_O : Matrix (Fin r) (Fin r) (𝓞 K) := A_O.submatrix id cols
  let B_K : Matrix (Fin r) (Fin r) K := A_K.submatrix id cols
  have hBK_cols_li : LinearIndependent K B_K.col := by
    have heq : B_K.col = fun b => (eC b).1 := funext fun b => by
      change A_K.col (cols b) = (eC b).1
      exact hpickCol (eC b).1 (eC b).2
    rw [heq]
    let eC' : Fin r ≃ cols_set := eC.trans (Equiv.subtypeEquivRight fun _ => hcols_fin.mem_toFinset)
    exact hcols_li.comp eC' eC'.injective
  have hBK_det_ne : B_K.det ≠ 0 := by
    intro h0
    have hnot_u : ¬ IsUnit B_K := fun hu => (B_K.isUnit_iff_isUnit_det.mp hu).ne_zero h0
    have hcol_top : Submodule.span K (Set.range B_K.col) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hBK_cols_li, Fintype.card_fin, Module.finrank_fin_fun]
    have hsurj : Function.Surjective B_K.mulVecLin := by
      rw [← LinearMap.range_eq_top, Matrix.range_mulVecLin]; exact hcol_top
    exact hnot_u (Matrix.mulVec_surjective_iff_isUnit.mp hsurj)
  let d : 𝓞 K := B_O.det
  have hd_K : (d : K) = B_K.det := by
    change algebraMap (𝓞 K) K B_O.det = B_K.det
    rw [RingHom.map_det]
    rfl
  have hd_ne : d ≠ 0 := fun h0 => hBK_det_ne (by rw [← hd_K, h0]; exact map_zero (algebraMap (𝓞 K) K))
  -- Solve `d • αK = B_Oᵀ.adjugate *ᵥ (w ∘ cols)` in `𝓞 K` via Cramer's rule!
  let w_sub_O : Fin r → 𝓞 K := fun b => w (cols b)
  let c_sub : Fin r → 𝓞 K := B_Oᵀ.adjugate *ᵥ w_sub_O
  have hα_cramer : ∀ a : Fin r, (c_sub a : K) = (d : K) * αK a := by
    -- We have `B_Kᵀ *ᵥ αK = w ∘ cols` because `∑ a, αK a * rowsK a (cols b) = w (cols b)`.
    have hsys : B_Kᵀ *ᵥ αK = fun b => (w_sub_O b : K) := by
      funext b
      have hb := congrFun hαK (cols b)
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, B_K, Matrix.submatrix_apply,
        id_eq, A_K, Matrix.of_apply, A_O, w_sub_O]
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rowsK, vK, mul_comm] using hb
    have hc_K : (fun a => (c_sub a : K)) = B_Kᵀ.adjugate *ᵥ (fun b => (w_sub_O b : K)) := by
      funext a
      simp only [c_sub, Matrix.mulVec, dotProduct, map_sum, map_mul, RingOfIntegers.coe_eq_algebraMap]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      have hadj : ((algebraMap (𝓞 K) K).mapMatrix B_Oᵀ.adjugate) = B_Kᵀ.adjugate := by
        rw [RingHom.map_adjugate]; rfl
      exact congrFun (congrFun hadj a) b
    have hmul := congrArg (B_Kᵀ.adjugate *ᵥ ·) hsys
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, ← hd_K,
      Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    intro a
    exact congrFun (hc_K.trans hmul.symm) a
  -- Extend `c_sub` from `S` to all `ι` by zero outside `S`.
  let c : ι → 𝓞 K := fun i => if h : i ∈ S then c_sub (eS.symm ⟨i, h⟩) else 0
  refine ⟨d, c, hd_ne, ?_, ?_⟩
  · intro j
    apply Subtype.ext
    change algebraMap (𝓞 K) K (d * w j) = algebraMap (𝓞 K) K (∑ i : ι, c i * v i j)
    rw [map_mul, map_sum]
    simp_rw [map_mul]
    change (d : K) * (w j : K) = ∑ i : ι, (c i : K) * (v i j : K)
    have hsum_S : ∑ i : ι, (c i : K) * (v i j : K) = ∑ a : Fin r, (c_sub a : K) * rowsK a j := by
      have h1 : ∑ i : ι, (c i : K) * (v i j : K) = ∑ i ∈ S, (c i : K) * (v i j : K) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun i _ hni => ?_
        simp [c, hni]
      rw [h1, ← Finset.sum_attach S]
      refine Fintype.sum_equiv eS.symm _ _ fun x => ?_
      simp [c, x.2, rowsK, vK]
    rw [hsum_S]
    have hwj := congrFun hαK j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hwj
    rw [← hwj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hα_cramer a, mul_assoc]
  · intro σ
    have hmap : σ (d : K) = (B_O.map (fun x => σ (x : K))).det := by
      change (σ.comp (algebraMap (𝓞 K) K)) B_O.det = _
      rw [RingHom.map_det]; rfl
    rw [hmap]
    have hbd := norm_det_bound_complex (B_O.map fun x => σ (x : K))
      (fun a b => hv σ (eS a).1 (cols b))
    rw [Fintype.card_fin] at hbd
    refine hbd.trans (mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hr_le))
      (pow_le_pow_right₀ hB hr_le) (by positivity) (by positivity))

private lemma norm_eq_prod_ringHom (x : K) :
    (Algebra.norm ℚ x : ℂ) = ∏ σ : K →+* ℂ, σ x := by
  have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  let e : (K →+* ℂ) ≃ (K →ₐ[ℚ] ℂ) :=
    { toFun := RingHom.toRatAlgHom
      invFun := AlgHom.toRingHom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc (Algebra.norm ℚ x : ℂ)
      = (algebraMap ℚ ℂ) (Algebra.norm ℚ x) := rfl
    _ = ∏ σ : K →ₐ[ℚ] ℂ, σ x := h1
    _ = ∏ σ : K →+* ℂ, σ x := (Fintype.prod_equiv e _ _ fun _ => rfl).symm

/-- If `d : 𝓞 K` is nonzero and `∏_σ ‖σ d‖ < p` for a prime `p`, then `d` is invertible
modulo `p^n` for every `n : ℕ`. -/
theorem isUnit_modO_of_norm_lt_prime {d : 𝓞 K} (hd : d ≠ 0) {p : ℕ} (hp : Nat.Prime p)
    (hprod : ∏ σ : K →+* ℂ, ‖σ (d : K)‖ < (p : ℝ)) (n : ℕ) :
    ∃ u_inv : 𝓞 K, modO (p ^ n) (u_inv * d) = 1 := by
  have hnorm_eq : ((Algebra.norm ℤ d).natAbs : ℝ) = ∏ σ : K →+* ℂ, ‖σ (d : K)‖ := by
    have h1 : (Algebra.norm ℚ (d : K) : ℂ) = ∏ σ : K →+* ℂ, σ (d : K) :=
      norm_eq_prod_ringHom (d : K)
    have h2 : (Algebra.norm ℤ d : ℚ) = Algebra.norm ℚ (d : K) :=
      Algebra.coe_norm_int d
    have h3 : ‖(Algebra.norm ℚ (d : K) : ℂ)‖ = ((Algebra.norm ℤ d).natAbs : ℝ) := by
      rw [← h2, Rat.cast_intCast, ← Complex.ofReal_intCast, Complex.norm_real,
        Real.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [← h3, h1, norm_prod]
  have hnat_lt : (Algebra.norm ℤ d).natAbs < p := by
    exact_mod_cast hnorm_eq.symm ▸ hprod
  have hnat_pos : 0 < (Algebra.norm ℤ d).natAbs := by
    rw [Int.natAbs_pos]
    intro h0
    have hQ0 : Algebra.norm ℚ (d : K) = 0 := by rw [← Algebra.coe_norm_int, h0, Int.cast_zero]
    exact hd (RingOfIntegers.coe_eq_zero_iff.mp ((Algebra.norm_eq_zero_iff (S := K)).mp hQ0))
  have hcop_p : Nat.Coprime (Algebra.norm ℤ d).natAbs p :=
    ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hnat_pos hnat_lt)).symm
  have hcop_pn : Nat.Coprime (Algebra.norm ℤ d).natAbs (p ^ n) := hcop_p.pow_right n
  have hcop_int : IsCoprime (Algebra.norm ℤ d) (p ^ n : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_pow, Int.natAbs_natCast]
    exact hcop_pn
  obtain ⟨a, b, hab⟩ := hcop_int
  -- `d ∣ (Algebra.norm ℤ d : 𝓞 K)` via adjugate of `Algebra.leftMulMatrix bas d`!
  have hd_dvd : d ∣ (Algebra.norm ℤ d : 𝓞 K) := by
    let bas := RingOfIntegers.basis K
    let M := Algebra.leftMulMatrix bas d
    let q : 𝓞 K := bas.equivFun.symm (M.adjugate *ᵥ bas.equivFun 1)
    refine ⟨q, ?_⟩
    have hM_mul : M * M.adjugate = M.det • 1 := Matrix.mul_adjugate M
    have hdet : M.det = Algebra.norm ℤ d := (Algebra.norm_eq_matrix_det bas d).symm
    have hrepr : bas.equivFun (d * q) = bas.equivFun (Algebra.norm ℤ d : 𝓞 K) := by
      have h1 : M *ᵥ bas.equivFun q = bas.equivFun (d * q) :=
        Algebra.leftMulMatrix_mulVec_repr bas d q
      rw [← h1]
      dsimp only [q]
      rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, hM_mul, hdet,
        Matrix.smul_mulVec, Matrix.one_mulVec, ← map_smul, zsmul_eq_mul, mul_one]
    exact (bas.equivFun.injective hrepr).symm
  obtain ⟨q, hq⟩ := hd_dvd
  refine ⟨(a : 𝓞 K) * q, ?_⟩
  have hcast : ((a : 𝓞 K) * q) * d = 1 - (b : 𝓞 K) * ((p ^ n : ℕ) : 𝓞 K) := by
    have h1 : ((a : 𝓞 K) * q) * d = (a : 𝓞 K) * (Algebra.norm ℤ d : 𝓞 K) := by
      rw [mul_assoc, mul_comm q d, ← hq]
    have h2 : (a : 𝓞 K) * (Algebra.norm ℤ d : 𝓞 K) + (b : 𝓞 K) * ((p ^ n : ℕ) : 𝓞 K) = 1 := by
      have hab' := congrArg (Int.cast (R := 𝓞 K)) hab
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_one,
        Nat.cast_pow] using hab'
    linear_combination h1 + h2
  rw [hcast, map_sub, map_one, map_mul, map_natCast, ModO.cast_self, mul_zero, sub_zero]

/-- **Cramer jet transport**: if `d • w = ∑ i, c i • v i` with `d` a unit mod `p^b.n`, and every
`v i` carries the jet `T.jet I slot q g`, then `w` also carries `T.jet I slot q g`. -/
theorem has_jet_of_cramer_comb {v_p : FinPlace K} {κ : ℝ} {L : ScaledModel v_p κ}
    {b : Budget v_p.resPrime} {P : Prism v_p.resPrime K} (T : Frame L.series P b)
    {I : Sector} {slot : OAI.NumberTheory.Beal.Jets.Slot v_p.resPrime K} {q : ℕ} {g : Strip b}
    {W : World L.series} {α : Type*} (S : Finset α)
    (v : α → W.Val (fun _ => 𝓞 K)) (w : W.Val (fun _ => 𝓞 K))
    (d : 𝓞 K) (c : α → 𝓞 K)
    (hcomb : ∀ i ω, d * w i ω = ∑ a ∈ S, c a * v a i ω)
    (hu_inv : ∃ u_inv : 𝓞 K, modO (v_p.resPrime.val ^ b.n) (u_inv * d) = 1)
    (hv : ∀ a ∈ S, W.Has (T.jet I slot q g).raw (T.push W (v a))) :
    W.Has (T.jet I slot q g).raw (T.push W w) := by
  obtain ⟨u_inv, hu⟩ := hu_inv
  have hsum : W.Has (T.jet I slot q g).raw (T.push W (fun i ω => d * w i ω)) := by
    have hlin := TwoBand.Calibration.has_jet_linear_comb T S c v hv
    exact hlin.congr (.of_forall fun i => funext fun ω => by
      simp [Frame.push, hcomb i ω, Finset.sum_apply, Pi.smul_apply, smul_eq_mul])
  have hmul : W.Has (T.jet I slot q g).raw (T.push W (u_inv • (fun i ω => d * w i ω))) :=
    TwoBand.Calibration.has_jet_smul T hsum u_inv
  refine hmul.congr (.of_forall fun i => funext fun ω => ?_)
  change T.global i (u_inv * (d * w i ω)) = T.global i (w i ω)
  rw [← mul_assoc, map_mul]
  have hu1 : T.global i (u_inv * d) = 1 := by
    change T.literal i (modO (v_p.resPrime.val ^ b.n) (u_inv * d)) = 1
    rw [hu, map_one]
  rw [hu1, one_mul]

/-! ### Tensor Gram-Schmidt & Independent Second Moment -/

/-- Exact lower-triangular Gram-Schmidt coefficients for `M * diag S` (`TreeShadow` `gsVec`). -/
lemma exists_gs_lower {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (S : Fin n → ℝ) :
    ∃ L : Matrix (Fin n) (Fin n) ℂ,
      L.IsLowerTriangular ∧ (∀ j, L j j = 1) ∧
      ∀ j l, (L * (M * Matrix.diagonal fun k => (S k : ℂ))) j l = gsVec M S j l := by
  have hproj (j : Fin n) :
      ∃ c : Fin n → ℂ, (∀ i, j ≤ i → c i = 0) ∧
        (prevRowSpan M S j).starProjection (scaledRow M S j) =
          ∑ i : Fin n, c i • scaledRow M S i := by
    have hmem : (prevRowSpan M S j).starProjection (scaledRow M S j) ∈
        Submodule.span ℂ (Set.range fun i : {i : Fin n // i < j} => scaledRow M S i.1) := by
      have h0 := Submodule.starProjection_apply_mem (prevRowSpan M S j) (scaledRow M S j)
      change _ ∈ Submodule.span ℂ ((fun i : {i : Fin n // i < j} => scaledRow M S i.1) '' Set.univ)
        at h0
      rwa [Set.image_univ] at h0
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨f, hf⟩ := hmem
    refine ⟨fun i => if h : i < j then f ⟨i, h⟩ else 0,
      fun i hi => dite_eq_right (not_lt.mpr hi), ?_⟩
    rw [← hf]
    have hsub : (∑ i : Fin n, (if h : i < j then f ⟨i, h⟩ else 0) • scaledRow M S i) =
        ∑ i ∈ Finset.univ.filter (· < j), (if h : i < j then f ⟨i, h⟩ else 0) • scaledRow M S i := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [hsub]
    refine Finset.sum_bij (fun (x : {i : Fin n // i < j}) _ => x.1)
      (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      (fun x _ => by simp [x.2])
  choose c hc_zero hc_eq using hproj
  let L : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j i => if j = i then 1 else -c j i
  refine ⟨L, ?_, fun j => by simp [L], ?_⟩
  · intro j i hji
    have hlt : j < i := hji
    simp [L, ne_of_lt hlt, hc_zero j i hlt.le]
  · intro j l
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]
    simp only [L, Matrix.of_apply]
    have hgs : gsVec M S j l = scaledRow M S j l - ∑ i : Fin n, c j i * scaledRow M S i l := by
      unfold gsVec
      rw [hc_eq j]
      simp [Finset.sum_apply]
    rw [hgs, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    have hsplit : ∑ i : Fin n, (if j = i then (1 : ℂ) else -c j i) * (M i l * (S l : ℂ)) =
        (M j l * (S l : ℂ)) + ∑ i ∈ Finset.univ.erase j, (-c j i) * (M i l * (S l : ℂ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_erase.mp hi).1.symm]
    rw [hsplit]
    have hcj : c j j = 0 := hc_zero j j le_rfl
    have hsum' : ∑ i : Fin n, -(c j i * scaledRow M S i l) =
        ∑ i ∈ Finset.univ.erase j, (-c j i) * (M i l * (S l : ℂ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hcj, zero_mul, neg_zero, zero_add]
      exact Finset.sum_congr rfl fun i _ => by simp [scaledRow]
    rw [hsum']; rfl

/-- Tensor (Kronecker) product of matrices over a finite family of factors `p : ι`. -/
def tensorMat {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] {n : ι → ℕ}
    (M : ∀ p : ι, Matrix (Fin (n p)) (Fin (n p)) R) :
    Matrix (∀ p : ι, Fin (n p)) (∀ p : ι, Fin (n p)) R :=
  Matrix.of fun j ν => ∏ p : ι, M p (j p) (ν p)

lemma tensorMat_mul {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] {n : ι → ℕ}
    (A B : ∀ p : ι, Matrix (Fin (n p)) (Fin (n p)) R) :
    tensorMat A * tensorMat B = tensorMat (fun p => A p * B p) := by
  ext j ν
  simp only [Matrix.mul_apply, tensorMat, Matrix.of_apply]
  have h := (Fintype.prod_sum fun p k => A p (j p) k * B p k (ν p)).symm
  refine (Finset.sum_congr rfl fun k _ => (Finset.prod_mul_distrib).symm).trans h

lemma tensorMat_one {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] {n : ι → ℕ} :
    tensorMat (fun p : ι => (1 : Matrix (Fin (n p)) (Fin (n p)) R)) = 1 := by
  ext j ν
  simp only [tensorMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : j = ν
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨p, hp⟩ : ∃ p, j p ≠ ν p := by by_contra! hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp])

lemma tensorMat_isUnit {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] {n : ι → ℕ}
    {M : ∀ p : ι, Matrix (Fin (n p)) (Fin (n p)) R} (hM : ∀ p, IsUnit (M p)) :
    IsUnit (tensorMat M) := by
  choose u hu using hM
  refine isUnit_iff_exists_inv.mpr ⟨tensorMat (fun p => (u p)⁻¹.val), ?_⟩
  rw [tensorMat_mul]
  have h1 : (fun p => M p * (u p)⁻¹.val) = fun p => (1 : Matrix (Fin (n p)) (Fin (n p)) R) :=
    funext fun p => by rw [← hu p, Units.mul_inv]
  rw [h1, tensorMat_one]

/-- **Tensor Gram-Schmidt residual identity (`§7.5` L10705–10727)**:
given `M p` and positive diagonal scales `S p`, there is a tensor lower-triangular unit-diagonal
matrix `L_⊗` (supported strictly on `j' ≤_{prod} j`) such that `(L_⊗ * M_⊗) j ν` satisfies
`∑_ν ‖(L_⊗ * M_⊗) j ν‖^2 * (∏_p S p (ν p))^2 = ∏_p (gsDist (M p) (S p) (j p))^2`. -/
theorem tensor_gs_residual {ι : Type*} [Fintype ι] {n : ι → ℕ}
    (M : ∀ p : ι, Matrix (Fin (n p)) (Fin (n p)) ℂ)
    (S : ∀ p : ι, Fin (n p) → ℝ) (hS : ∀ p l, 0 < S p l) :
    ∃ L : Matrix (∀ p : ι, Fin (n p)) (∀ p : ι, Fin (n p)) ℂ,
      (∀ j, L j j = 1) ∧
      (∀ j j', L j j' ≠ 0 → ∀ p, j' p ≤ j p) ∧
      ∀ j, ∑ ν : ∀ p : ι, Fin (n p),
        ‖(L * tensorMat M) j ν‖ ^ 2 * (∏ p : ι, S p (ν p)) ^ 2 =
        ∏ p : ι, (gsDist (M p) (S p) (j p)) ^ 2 := by
  choose Lp hLp_tri hLp_diag hLp_gs using fun p => exists_gs_lower (M p) (S p)
  refine ⟨tensorMat Lp, ?_, ?_, ?_⟩
  · intro j
    simp only [tensorMat, Matrix.of_apply]
    exact Finset.prod_eq_one fun p _ => hLp_diag p (j p)
  · intro j j' hne p
    by_contra hgt
    push Not at hgt
    apply hne
    simp only [tensorMat, Matrix.of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (hLp_tri p hgt)
  · intro j
    rw [tensorMat_mul]
    have hterm (ν : ∀ p : ι, Fin (n p)) :
        ‖tensorMat (fun p => Lp p * M p) j ν‖ ^ 2 * (∏ p : ι, S p (ν p)) ^ 2 =
        ∏ p : ι, ‖gsVec (M p) (S p) (j p) (ν p)‖ ^ 2 := by
      simp only [tensorMat, Matrix.of_apply, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      have hmul : (Lp p * M p) (j p) (ν p) * (S p (ν p) : ℂ) = gsVec (M p) (S p) (j p) (ν p) := by
        have h1 := hLp_gs p (j p) (ν p)
        rw [← Matrix.mul_assoc, Matrix.mul_diagonal] at h1
        exact h1
      rw [← hmul, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (hS p (ν p)).le]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun p l => ‖gsVec (M p) (S p) (j p) l‖ ^ 2)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [gsDist, EuclideanSpace.norm_sq_eq]

/-- **Independent centered second-moment identity (`§7.5` L10729–10739)**:
for independent variables `Y ν : X ν → ℂ` on a product space `∀ ν, X ν`, subtracting the mean
`μ ν = 𝔼[Y ν]` yields `𝔼[‖∑_ν v ν * (Y ν - μ ν)‖^2] ≤ ∑_ν ‖v ν‖^2 * 𝔼[‖Y ν‖^2]`, with ZERO
loss in `Fintype.card J`! -/
theorem expect_norm_sq_linear_indep {J : Type*} [Fintype J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (v : J → ℂ) (Y : ∀ j : J, X j → ℂ) :
    let μ (j : J) : ℂ := 𝔼 x : X j, Y j x
    (𝔼 w : (∀ j : J, X j), ‖∑ j : J, v j * (Y j (w j) - μ j)‖ ^ 2) ≤
      ∑ j : J, ‖v j‖ ^ 2 * (𝔼 x : X j, ‖Y j x‖ ^ 2) := by
  intro μ
  -- Expand `‖∑_j a_j‖^2 = (∑_j a_j) * conj (∑_k a_k) = ∑_j ∑_k a_j * conj a_k` in `ℂ`.
  have hzero (j : J) : (𝔼 x : X j, (Y j x - μ j)) = 0 := by
    rw [Finset.expect_sub_distrib, Fintype.expect_const]
    exact sub_self _
  have hprod_factor {j k : J} (hjk : j ≠ k) (f : X j → ℂ) (g : X k → ℂ) :
      (𝔼 w : (∀ i : J, X i), f (w j) * g (w k)) =
      (𝔼 x : X j, f x) * (𝔼 y : X k, g y) := by
    let h (i : J) (x : X i) : ℂ :=
      if hij : i = j then f (hij ▸ x) else if hik : i = k then g (hik ▸ x) else 1
    have hprod_w (w : ∀ i : J, X i) : (∏ i : J, h i (w i)) = f (w j) * g (w k) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
      have h1 : h j (w j) = f (w j) := by simp [h]
      have h2 : h k (w k) = g (w k) := by simp [h, hjk.symm]
      have hrest : ∏ i ∈ (Finset.univ.erase j).erase k, h i (w i) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hik : i ≠ k := (Finset.mem_erase.mp hi).1
          have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [h, hij, hik]
      rw [h1, h2, hrest, mul_one]
    have hexp_prod : (𝔼 w : (∀ i : J, X i), ∏ i : J, h i (w i)) =
        ∏ i : J, (𝔼 x : X i, h i x) := by
      simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_pi, Nat.cast_prod]
      rw [← Fintype.prod_sum (fun i x => h i x), Finset.prod_div_distrib]
    rw [← Finset.expect_congr rfl fun w _ => hprod_w w, hexp_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
    have e1 : (𝔼 x : X j, h j x) = 𝔼 x : X j, f x :=
      Finset.expect_congr rfl fun x _ => by simp [h]
    have e2 : (𝔼 x : X k, h k x) = 𝔼 y : X k, g y :=
      Finset.expect_congr rfl fun x _ => by simp [h, hjk.symm]
    have e3 : ∏ i ∈ (Finset.univ.erase j).erase k, (𝔼 x : X i, h i x) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hconst : (𝔼 x : X i, h i x) = 𝔼 _x : X i, (1 : ℂ) :=
          Finset.expect_congr rfl fun x _ => by simp [h, hij, hik]
        rw [hconst, Fintype.expect_const]
    rw [e1, e2, e3, mul_one]
  have hsingle (j : J) (f : X j → ℝ) :
      (𝔼 w : (∀ i : J, X i), f (w j)) = 𝔼 x : X j, f x := by
    let h (i : J) (x : X i) : ℝ := if hij : i = j then f (hij ▸ x) else 1
    have hprod_w (w : ∀ i : J, X i) : (∏ i : J, h i (w i)) = f (w j) := by
      rw [Finset.prod_eq_single j]
      · simp [h]
      · intro i _ hij; simp [h, hij]
      · simp
    have hexp_prod : (𝔼 w : (∀ i : J, X i), ∏ i : J, h i (w i)) =
        ∏ i : J, (𝔼 x : X i, h i x) := by
      simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_pi, Nat.cast_prod]
      rw [← Fintype.prod_sum (fun i x => h i x), Finset.prod_div_distrib]
    rw [← Finset.expect_congr rfl fun w _ => hprod_w w, hexp_prod, Finset.prod_eq_single j]
    · exact Finset.expect_congr rfl fun x _ => by simp [h]
    · intro i _ hij
      have hc : (𝔼 x : X i, h i x) = 𝔼 _x : X i, (1 : ℝ) :=
        Finset.expect_congr rfl fun x _ => by simp [h, hij]
      rw [hc, Fintype.expect_const]
    · simp
  -- Exact equality `𝔼 ‖∑_j v_j (Y_j - μ_j)‖^2 = ∑_j ‖v_j‖^2 * 𝔼 ‖Y_j - μ_j‖^2`.
  have hexact :
      ((𝔼 w : (∀ j : J, X j), ‖∑ j : J, v j * (Y j (w j) - μ j)‖ ^ 2 : ℝ) : ℂ) =
      ((∑ j : J, ‖v j‖ ^ 2 * (𝔼 x : X j, ‖Y j x - μ j‖ ^ 2) : ℝ) : ℂ) := by
    have hsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hcast_exp : ∀ (g : (∀ j : J, X j) → ℝ),
        ((𝔼 w, g w : ℝ) : ℂ) = 𝔼 w, ((g w : ℝ) : ℂ) := fun g => by
      simp only [Finset.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_natCast]
    rw [hcast_exp]
    simp_rw [hsq, map_sum, Finset.sum_mul, Finset.mul_sum, Finset.expect_sum_comm]
    have hdiag (j : J) :
        ∑ k : J, (𝔼 w : (∀ i : J, X i),
          v j * (Y j (w j) - μ j) * starRingEnd ℂ (v k * (Y k (w k) - μ k))) =
        ((‖v j‖ ^ 2 * (𝔼 x : X j, ‖Y j x - μ j‖ ^ 2) : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single j]
      · have hterm (w : ∀ i : J, X i) :
            v j * (Y j (w j) - μ j) * starRingEnd ℂ (v j * (Y j (w j) - μ j)) =
            ((‖v j‖ ^ 2 * ‖Y j (w j) - μ j‖ ^ 2 : ℝ) : ℂ) := by
          rw [map_mul, Complex.ofReal_mul, hsq, hsq]; ring
        simp_rw [hterm]
        rw [← hcast_exp, ← Finset.mul_expect, hsingle j (fun x => ‖Y j x - μ j‖ ^ 2)]
      · intro k _ hkj
        have hsep : (𝔼 w : (∀ i : J, X i),
            v j * (Y j (w j) - μ j) * starRingEnd ℂ (v k * (Y k (w k) - μ k))) =
            (𝔼 x : X j, v j * (Y j x - μ j)) *
              (𝔼 y : X k, starRingEnd ℂ (v k * (Y k y - μ k))) :=
          hprod_factor hkj.symm (fun x => v j * (Y j x - μ j))
            (fun y => starRingEnd ℂ (v k * (Y k y - μ k)))
        rw [hsep, ← Finset.mul_expect, hzero j, mul_zero, zero_mul]
      · simp
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => hdiag j
  have hreal : (𝔼 w : (∀ j : J, X j), ‖∑ j : J, v j * (Y j (w j) - μ j)‖ ^ 2) =
      ∑ j : J, ‖v j‖ ^ 2 * (𝔼 x : X j, ‖Y j x - μ j‖ ^ 2) :=
    Complex.ofReal_injective hexact
  rw [hreal]
  -- Finally, `𝔼 ‖Y_j - μ_j‖^2 = 𝔼 ‖Y_j‖^2 - ‖μ_j‖^2 ≤ 𝔼 ‖Y_j‖^2`.
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hvar : ((𝔼 x : X j, ‖Y j x - μ j‖ ^ 2 : ℝ) : ℂ) =
      ((𝔼 x : X j, ‖Y j x‖ ^ 2 : ℝ) : ℂ) - ((‖μ j‖ ^ 2 : ℝ) : ℂ) := by
    have hsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hcast_exp (g : X j → ℝ) : ((𝔼 x : X j, g x : ℝ) : ℂ) = 𝔼 x : X j, ((g x : ℝ) : ℂ) := by
      simp only [Finset.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_natCast]
    have hconj_exp : (𝔼 x : X j, starRingEnd ℂ (Y j x)) = starRingEnd ℂ (μ j) := by
      simp only [Finset.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast, μ]
    rw [hcast_exp, hcast_exp]
    simp_rw [hsq, map_sub]
    have hexp_alg : ∀ x : X j, (Y j x - μ j) * (starRingEnd ℂ (Y j x) - starRingEnd ℂ (μ j)) =
        Y j x * starRingEnd ℂ (Y j x) - Y j x * starRingEnd ℂ (μ j) -
        μ j * starRingEnd ℂ (Y j x) + μ j * starRingEnd ℂ (μ j) := fun x => by ring
    simp_rw [hexp_alg, Finset.expect_add_distrib, Finset.expect_sub_distrib,
      ← Finset.expect_mul, ← Finset.mul_expect, Fintype.expect_const, hconj_exp]
    change _ - μ j * starRingEnd ℂ (μ j) - μ j * starRingEnd ℂ (μ j) +
      μ j * starRingEnd ℂ (μ j) = _
    ring
  have hvar_r : (𝔼 x : X j, ‖Y j x - μ j‖ ^ 2) = (𝔼 x : X j, ‖Y j x‖ ^ 2) - ‖μ j‖ ^ 2 :=
    Complex.ofReal_injective (by rw [Complex.ofReal_sub]; exact hvar)
  linarith [sq_nonneg ‖μ j‖]

/-- Explicit upper and lower bounds on `gsDist (σ M) S j` for unimodular `M` with entry bound `B`. -/
lemma gsDist_bounds_of_entry_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) (𝓞 K))
    (hM : IsUnit M) (S : Fin n → ℝ) {S_min S_max B : ℝ}
    (hS_pos : 0 < S_min) (hS_lo : ∀ j, S_min ≤ S j) (hS_hi : ∀ j, S j ≤ S_max)
    (hB : 1 ≤ B) (hM_bd : ∀ (σ : K →+* ℂ) i j, ‖σ ((M i j : 𝓞 K) : K)‖ ≤ B) :
    ∀ (σ : K →+* ℂ) (j : Fin n),
      let U_bd := √(n : ℝ) * B * S_max
      0 < gsDist (M.map fun a => σ (a : K)) S j ∧
      gsDist (M.map fun a => σ (a : K)) S j ≤ U_bd ∧
      ((n : ℝ) ≠ 0 →
        S_min ^ n / (U_bd ^ (n - 1) * ((Nat.factorial n : ℝ) * B ^ n) ^ (Module.finrank ℚ K - 1)) ≤
          gsDist (M.map fun a => σ (a : K)) S j) := by
  intro σ j U_bd
  have hS_p (i : Fin n) : 0 < S i := hS_pos.trans_le (hS_lo i)
  have hdet_unit : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  have hdet_ne : M.det ≠ 0 := hdet_unit.ne_zero
  have hMσ_det_ne (ρ : K →+* ℂ) : (M.map fun a => ρ (a : K)).det ≠ 0 := by
    have hmap : (M.map fun a => ρ (a : K)).det = ρ (M.det : K) := by
      change ((ρ.comp (algebraMap (𝓞 K) K)).mapMatrix M).det = _
      rw [← RingHom.map_det]; rfl
    rw [hmap]
    exact (map_ne_zero ρ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hdet_ne)
  have hpos : 0 < gsDist (M.map fun a => σ (a : K)) S j :=
    gsDist_pos_of_det_ne_zero (hMσ_det_ne σ) hS_p j
  have hub (ρ : K →+* ℂ) (i : Fin n) : gsDist (M.map fun a => ρ (a : K)) S i ≤ U_bd := by
    have hproj_le : ‖gsVec (M.map fun a => ρ (a : K)) S i‖ ≤
        ‖scaledRow (M.map fun a => ρ (a : K)) S i‖ := by
      have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection
        (scaledRow (M.map fun a => ρ (a : K)) S i) (prevRowSpan (M.map fun a => ρ (a : K)) S i)
      rw [Submodule.starProjection_orthogonal] at hpyth
      simp only [_root_.sub_apply, ContinuousLinearMap.id_apply] at hpyth
      have hsq : ‖gsVec (M.map fun a => ρ (a : K)) S i‖ ^ 2 ≤
          ‖scaledRow (M.map fun a => ρ (a : K)) S i‖ ^ 2 := by
        unfold gsVec
        linarith [sq_nonneg ‖(prevRowSpan (M.map fun a => ρ (a : K)) S i).starProjection
          (scaledRow (M.map fun a => ρ (a : K)) S i)‖]
      nlinarith [norm_nonneg (gsVec (M.map fun a => ρ (a : K)) S i),
        norm_nonneg (scaledRow (M.map fun a => ρ (a : K)) S i)]
    refine hproj_le.trans ?_
    have hSmax_nn : 0 ≤ S_max := (hS_pos.trans_le (hS_lo i)).le.trans (hS_hi i)
    have hB_nn : 0 ≤ B := zero_le_one.trans hB
    have hsq_le : ‖scaledRow (M.map fun a => ρ (a : K)) S i‖ ^ 2 ≤ U_bd ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm (l : Fin n) : ‖scaledRow (M.map fun a => ρ (a : K)) S i l‖ ^ 2 ≤ (B * S_max) ^ 2 := by
        change ‖ρ ((M i l : 𝓞 K) : K) * (S l : ℂ)‖ ^ 2 ≤ (B * S_max) ^ 2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS_p l).le]
        have h1 : ‖ρ ((M i l : 𝓞 K) : K)‖ * S l ≤ B * S_max :=
          mul_le_mul (hM_bd ρ i l) (hS_hi l) (hS_p l).le hB_nn
        exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (hS_p l).le) h1 2
      calc ∑ l : Fin n, ‖scaledRow (M.map fun a => ρ (a : K)) S i l‖ ^ 2
          ≤ ∑ _l : Fin n, (B * S_max) ^ 2 := Finset.sum_le_sum fun l _ => hterm l
        _ = (n : ℝ) * (B * S_max) ^ 2 := by simp
        _ = U_bd ^ 2 := by
            dsimp only [U_bd]
            rw [mul_pow (√(n : ℝ) * B), mul_pow (√(n : ℝ)), Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    have hU_nn : 0 ≤ U_bd := by dsimp only [U_bd]; positivity
    nlinarith [norm_nonneg (scaledRow (M.map fun a => ρ (a : K)) S i)]
  refine ⟨hpos, hub σ j, fun hn0 => ?_⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by exact_mod_cast hn0)
  have hSmax_pos : 0 < S_max := (hS_pos.trans_le (hS_lo j)).trans_le (hS_hi j)
  have hU_pos : 0 < U_bd := by dsimp only [U_bd]; positivity
  -- Product formula on the unit `M.det`: `∏_ρ ‖ρ(M.det)‖ = 1`!
  have hprod_det : ∏ ρ : K →+* ℂ, ‖ρ ((M.det : 𝓞 K) : K)‖ = 1 := by
    have h1 : (Algebra.norm ℚ ((M.det : 𝓞 K) : K) : ℂ) = ∏ ρ : K →+* ℂ, ρ ((M.det : 𝓞 K) : K) :=
      norm_eq_prod_ringHom ((M.det : 𝓞 K) : K)
    have h2 : IsUnit (Algebra.norm ℤ M.det) := hdet_unit.map (Algebra.norm ℤ)
    have h3 : (Algebra.norm ℤ M.det).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp h2
    have h4 : ‖(Algebra.norm ℚ ((M.det : 𝓞 K) : K) : ℂ)‖ = 1 := by
      rw [← Algebra.coe_norm_int, Rat.cast_intCast, ← Complex.ofReal_intCast, Complex.norm_real,
        Real.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, h3, Nat.cast_one, Int.cast_one]
    rw [← norm_prod, ← h1, h4]
  have hdet_ub (ρ : K →+* ℂ) : ‖ρ ((M.det : 𝓞 K) : K)‖ ≤ (Nat.factorial n : ℝ) * B ^ n := by
    have hm : ρ ((M.det : 𝓞 K) : K) = (M.map fun a => ρ (a : K)).det := by
      change (ρ.comp (algebraMap (𝓞 K) K)) M.det = _; rw [RingHom.map_det]; rfl
    rw [hm]
    simpa only [Fintype.card_fin] using norm_det_bound_complex (M.map fun a => ρ (a : K))
      (fun a b => hM_bd ρ a b)
  have hdet_lb : 1 / ((Nat.factorial n : ℝ) * B ^ n) ^ (Module.finrank ℚ K - 1) ≤
      ‖(M.map fun a => σ (a : K)).det‖ := by
    have hmap : ‖(M.map fun a => σ (a : K)).det‖ = ‖σ ((M.det : 𝓞 K) : K)‖ := by
      congr 1; change ((σ.comp (algebraMap (𝓞 K) K)).mapMatrix M).det = _; rw [← RingHom.map_det]; rfl
    rw [hmap, div_le_iff₀ (by positivity)]
    rw [← hprod_det, ← Finset.mul_prod_erase _ _ (Finset.mem_univ σ)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ∏ ρ ∈ Finset.univ.erase σ, ‖ρ ((M.det : 𝓞 K) : K)‖
        ≤ ∏ _ρ ∈ Finset.univ.erase σ, ((Nat.factorial n : ℝ) * B ^ n) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ρ _ => hdet_ub ρ
      _ = ((Nat.factorial n : ℝ) * B ^ n) ^ (Module.finrank ℚ K - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ σ),
            Finset.card_univ, Embeddings.card]
  have hprod_gs := prod_gsDist_eq_norm_det (M.map fun a => σ (a : K)) S (fun i => (hS_p i).le)
  have hprod_other : ∏ i ∈ Finset.univ.erase j, gsDist (M.map fun a => σ (a : K)) S i ≤ U_bd ^ (n - 1) := by
    calc ∏ i ∈ Finset.univ.erase j, gsDist (M.map fun a => σ (a : K)) S i
        ≤ ∏ _i ∈ Finset.univ.erase j, U_bd :=
          Finset.prod_le_prod₀ (fun i _ => (gsDist_pos_of_det_ne_zero (hMσ_det_ne σ) hS_p i).le)
            (fun i _ => hub σ i)
      _ = U_bd ^ (n - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
            Fintype.card_fin]
  have hS_prod : S_min ^ n ≤ ∏ i : Fin n, S i := by
    calc S_min ^ n = ∏ _i : Fin n, S_min := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin n, S i := Finset.prod_le_prod₀ (fun _ _ => hS_pos.le) (fun i _ => hS_lo i)
  rw [div_le_iff₀ (by positivity)]
  calc S_min ^ n
      = (1 / ((Nat.factorial n : ℝ) * B ^ n) ^ (Module.finrank ℚ K - 1)) * S_min ^ n *
          ((Nat.factorial n : ℝ) * B ^ n) ^ (Module.finrank ℚ K - 1) := by
            field_simp [(by positivity : ((Nat.factorial n : ℝ) * B ^ n) ^ (Module.finrank ℚ K - 1) ≠ 0)]
    _ ≤ ‖(M.map fun a => σ (a : K)).det‖ * (∏ i : Fin n, S i) *
          ((Nat.factorial n : ℝ) * B ^ n) ^ (Module.finrank ℚ K - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul hdet_lb hS_prod (by positivity) (norm_nonneg _)
    _ = (∏ i : Fin n, gsDist (M.map fun a => σ (a : K)) S i) *
          ((Nat.factorial n : ℝ) * B ^ n) ^ (Module.finrank ℚ K - 1) := by rw [hprod_gs]
    _ = gsDist (M.map fun a => σ (a : K)) S j *
          (∏ i ∈ Finset.univ.erase j, gsDist (M.map fun a => σ (a : K)) S i) *
          ((Nat.factorial n : ℝ) * B ^ n) ^ (Module.finrank ℚ K - 1) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    _ ≤ gsDist (M.map fun a => σ (a : K)) S j *
          (U_bd ^ (n - 1) * ((Nat.factorial n : ℝ) * B ^ n) ^ (Module.finrank ℚ K - 1)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hprod_other (by positivity)) hpos.le

end CramerAndGS

/-! ## Section 3 · Polylog Tensor Arrays, Factor-Sum Identity, `piMarkerState`, & `lem_C5_sweep` -/

section PolylogFamily

variable {K : Type} [Field K] [NumberField K]

/-- Polylog-bounded uniformizer `δ` for `Low K D` and `v₀` (`‖δ‖ ≤ O(D² p₀²)` in `ℤ`-basis). -/
theorem exists_small_common_delta {D : ℕ} (hD : 1 < D) (L : OAI.NumberTheory.Beal.Width.Low K D)
    {v₀ : FinPlace K} (hv₀ : (D : 𝓞 K) ∉ v₀.asIdeal) :
    let bas := RingOfIntegers.basis K
    ∃ δ : 𝓞 K,
      v₀.intValuation δ = WithZero.exp (-1) ∧
      (∀ i : L.ι, (L.v i).intValuation δ = WithZero.exp (-1)) ∧
      (∀ s, |(bas.equivFun δ s : ℝ)| ≤ ((D ^ 2 * v₀.resPrime.val ^ 2 : ℕ) : ℝ)) := by
  intro bas
  obtain ⟨y, hy0, hyL⟩ := exists_common_delta L hv₀
  let M : ℕ := D ^ 2 * v₀.resPrime.val ^ 2
  have hM_pos : 0 < M := Nat.mul_pos (pow_pos (zero_lt_one.trans hD) 2)
    (pow_pos v₀.resPrime.property.pos 2)
  have hM_int_pos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM_pos
  let δ : 𝓞 K := bas.equivFun.symm (fun s => (bas.equivFun y s) % (M : ℤ))
  have hdiff_dvd : ((M : ℕ) : 𝓞 K) ∣ y - δ := by
    let q : 𝓞 K := bas.equivFun.symm (fun s => (bas.equivFun y s) / (M : ℤ))
    refine ⟨q, ?_⟩
    apply bas.equivFun.injective
    ext s
    rw [map_sub, Pi.sub_apply, LinearEquiv.apply_symm_apply]
    have hmul : bas.equivFun (((M : ℕ) : 𝓞 K) * q) s = (M : ℤ) * ((bas.equivFun y s) / (M : ℤ)) := by
      have hsm : ((M : ℕ) : 𝓞 K) * q = (M : ℤ) • q := by
        rw [zsmul_eq_mul, Int.cast_natCast]
      rw [hsm, map_zsmul, Pi.smul_apply, smul_eq_mul, LinearEquiv.apply_symm_apply]
    rw [hmul]
    have hdiv := Int.emod_add_mul_ediv (bas.equivFun y s) (M : ℤ)
    linarith
  have hmem_v0 : y - δ ∈ v₀.asIdeal ^ 2 := by
    have hdiv_p2 : ((v₀.resPrime.val : 𝓞 K) ^ 2) ∣ ((M : ℕ) : 𝓞 K) := by
      refine ⟨((D ^ 2 : ℕ) : 𝓞 K), ?_⟩
      simp [M, Nat.cast_mul, Nat.cast_pow, mul_comm]
    have hp_mem : (v₀.resPrime.val : 𝓞 K) ∈ v₀.asIdeal := by
      rw [v₀.natCast_mem]
    obtain ⟨c, hc⟩ := hdiv_p2.trans hdiff_dvd
    rw [hc]
    exact Ideal.mul_mem_right c _ (Ideal.pow_mem_pow hp_mem 2)
  have hmem_low (i : L.ι) : y - δ ∈ (L.v i).asIdeal ^ 2 := by
    have hdiv_D2 : ((D : 𝓞 K) ^ 2) ∣ ((M : ℕ) : 𝓞 K) := by
      refine ⟨((v₀.resPrime.val ^ 2 : ℕ) : 𝓞 K), ?_⟩
      simp [M, Nat.cast_mul, Nat.cast_pow]
    have hD_mem : (D : 𝓞 K) ∈ (L.v i).asIdeal := Ideal.pow_le_self (L.pos i).ne' (L.mem i)
    obtain ⟨c, hc⟩ := hdiv_D2.trans hdiff_dvd
    rw [hc]
    exact Ideal.mul_mem_right c _ (Ideal.pow_mem_pow hD_mem 2)
  have hval_eq (w : FinPlace K) (hyw : w.intValuation y = WithZero.exp (-1))
      (hsub : y - δ ∈ w.asIdeal ^ 2) : w.intValuation δ = WithZero.exp (-1) := by
    have hsub' : δ - y ∈ w.asIdeal ^ 2 := by
      have := Submodule.neg_mem _ hsub
      simpa only [neg_sub] using this
    rw [← hyw]
    apply Valuation.map_eq_of_sub_lt
    rw [hyw]
    exact ((w.intValuation_le_pow_iff_mem _ 2).mpr hsub').trans_lt
      (WithZero.exp_lt_exp.mpr (show (-((2 : ℕ) : ℤ)) < -1 by decide))
  refine ⟨δ, hval_eq v₀ hy0 hmem_v0, fun i => hval_eq (L.v i) (hyL i) (hmem_low i), fun s => ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  have hnn : (0 : ℤ) ≤ (bas.equivFun y s) % (M : ℤ) := Int.emod_nonneg _ hM_int_pos.ne'
  have hlt : (bas.equivFun y s) % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ hM_int_pos
  have hnnR : (0 : ℝ) ≤ (((bas.equivFun y s) % (M : ℤ) : ℤ) : ℝ) := by exact_mod_cast hnn
  have hleR : (((bas.equivFun y s) % (M : ℤ) : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hlt.le
  rw [abs_of_nonneg hnnR]
  exact hleR

/-- Twin of `growing_family` exposing the exact `a.C`, `a.B`, and polylog `a.δ` bounds needed
for the polylog shadow-output estimate in `lem_C5_sweep`. -/
theorem growing_family_polylog (K : Type) [Field K] [NumberField K] (t : GateTree)
    {D : ℕ} (hD : 1 < D) {ε : ℝ} (hε : 0 < ε) :
    let bas := RingOfIntegers.basis K
    ∃ (b : ℕ) (H₀ : Polynomial ℝ) (Y B_lo : ℝ), 0 < b ∧ 0 ≤ B_lo ∧
      ∀ l : ℕ, 1 ≤ l → ∀ q : RawSplit K, D < q.v.resPrime.val →
        Y ≤ q.lp → q.lp ≤ (log (l : ℝ)) ^ 3 + 1 →
          ∀ m : ℕ, 0 < m → ∃ a : TreeAlphabet K t D,
            a.q = m * b ∧ a.v₀ = q.v ∧ a.ε = ε ∧
            a.B = B_lo ∧
            a.C = max (1 + (D : ℝ) ^ 2 * (q.v.resPrime.val : ℝ)) (exp (Width.start q.v) ^ 2) ∧
            (∀ s, |(bas.equivFun a.δ s : ℝ)| ≤ ((D ^ 2 * q.v.resPrime.val ^ 2 : ℕ) : ℝ)) ∧
            (∀ n : ℕ, n ≤ l ^ 100 → a.width n + log (max 1 (a.C + a.B)) ≤ H₀.eval (l : ℝ)) := by
  intro bas
  obtain ⟨L⟩ := OAI.NumberTheory.Beal.Width.low_exists (K := K) hD
  obtain ⟨B, hB, hlo⟩ := L.bound_signal
  obtain ⟨b, X, hb, shapes⟩ := tree_shapes_at (K := K) t hB hε
  obtain ⟨H₀, Y, hsize⟩ := split_size (K := K) t hD hB X
  refine ⟨b, H₀, Y, B, hb, hB, fun l hl q hq hY hp m hm => ?_⟩
  have hv : (D : 𝓞 K) ∉ q.v.asIdeal := by
    rw [q.v.natCast_mem]
    exact fun hd => hq.not_ge (Nat.le_of_dvd (zero_lt_one.trans hD) hd)
  obtain ⟨hX, bound⟩ := hsize l hl q hY hp
  obtain ⟨S, hS⟩ := shapes q.v hX D _ (split_lift hv q.hf) m hm
  obtain ⟨δ, hδ, hδ', hδ_bd⟩ := exists_small_common_delta hD L hv
  let a : TreeAlphabet K t D :=
    { L := L
      v₀ := q.v
      hv₀ := hv
      q := m * b
      hq := Nat.mul_pos hm hb
      δ := δ
      hδ_v0 := hδ
      hδ_low := hδ'
      S := S
      B := B
      hB := hB
      hlo := fun z => hlo z
      C := max (1 + (D : ℝ) ^ 2 * (q.v.resPrime.val : ℝ)) (exp (Width.start q.v) ^ 2)
      hC := le_max_of_le_right (sq_nonneg _)
      ε := ε
      hε := hε
      bounds := hS }
  exact ⟨a, rfl, rfl, rfl, rfl, rfl, hδ_bd, bound a rfl rfl rfl⟩

end PolylogFamily

/-! ### Tensor Alphabet, Slot Patterns, & Factor-Sum Identity (`eq:C5-factor-sum`) -/

section TensorAlphabetSec

variable {K : Type} [Field K] [NumberField K]

/-- Alphabet of letters at one tensor position (`§7.5` L10349–10358).
Reserve letters carry symbol `0`; main letters carry symbol `0` (unmarked) or `1..k`. -/
structure TensorAlphabet (k : ℕ) where
  Letter : Type
  [fintype : Fintype Letter]
  [nonempty : Nonempty Letter]
  sym : Letter → Fin (k + 1)
  isRes : Letter → Bool
  res_sym : ∀ a, isRes a = true → sym a = 0

attribute [instance] TensorAlphabet.fintype TensorAlphabet.nonempty

/-- Restrict a tensor alphabet to any nonempty subset `S ⊆ 𝒜.Letter`. -/
def TensorAlphabet.restrict {k : ℕ} (𝒜 : TensorAlphabet k) (S : Finset 𝒜.Letter)
    (hS : S.Nonempty) : TensorAlphabet k where
  Letter := S
  fintype := inferInstance
  nonempty := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  sym a := 𝒜.sym a.1
  isRes a := 𝒜.isRes a.1
  res_sym a ha := 𝒜.res_sym a.1 ha

/-- Pattern family `A : LeafPath tree × Fin e → ℕ → Finset Band` generated by a finite family of
elementary `MarkingSlot`s (`§7.1`, `§7.5`). -/
def patternOfSlots {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k e : ℕ}
    (σ : Fin e ≃ Gal(K/ℚ)) (slots : ι_s → MarkingSlot K tree k) :
    LeafPath tree × Fin e → ℕ → Finset Band :=
  fun a s =>
    if h : 0 < s ∧ s ≤ k then
      (Finset.univ.filter fun u : ι_s =>
        (slots u).g = σ a.2 ∧ (slots u).marked ⟨s - 1, by omega⟩ a.1 = true).image
        (fun u => (slots u).band)
    else ∅

lemma patternOfSlots_zero {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k e : ℕ}
    (σ : Fin e ≃ Gal(K/ℚ)) (slots : ι_s → MarkingSlot K tree k) (a : LeafPath tree × Fin e) :
    patternOfSlots σ slots a 0 = ∅ := by
  simp [patternOfSlots]

lemma patternOfSlots_apart {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k e : ℕ}
    (σ : Fin e ≃ Gal(K/ℚ)) (slots : ι_s → MarkingSlot K tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (a : LeafPath tree × Fin e) (s : ℕ) (_hs : s ≤ k) :
    PatternInput.Apart (patternOfSlots σ slots a s) := by
  unfold PatternInput.Apart patternOfSlots
  split_ifs with h
  · intro D₁ hD₁ D₂ hD₂ hne
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hD₁
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hD₂
    have hu_ne : u₁ ≠ u₂ := fun heq => hne (congrArg (fun u => (slots u).band) heq)
    exact hdisj u₁ u₂ hu_ne ((Finset.mem_filter.mp hu₁).2.1.trans (Finset.mem_filter.mp hu₂).2.1.symm)
  · simp

/-- Exact conservation of pattern log-length: for each positive symbol `i + 1`, the total log-length
across all leaves and embeddings of `patternOfSlots σ slots` equals `rowWeight slots i` (`= B_i`). -/
theorem patternOfSlots_sum_len {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k e : ℕ}
    (σ : Fin e ≃ Gal(K/ℚ)) (slots : ι_s → MarkingSlot K tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (i : Fin k) :
    ∑ p : LeafPath tree, ∑ j_e : Fin e,
        ∑ D ∈ patternOfSlots σ slots (p, j_e) (i.val + 1), D.len =
      rowWeight slots i := by
  rw [rowWeight_eq_sum_order]
  have hband_inj (j_e : Fin e) :
      Set.InjOn (fun u : ι_s => (slots u).band)
        {u : ι_s | (slots u).g = σ j_e} := by
    intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne
    have hd := hdisj u₁ u₂ hne (hu₁.trans hu₂.symm)
    have hmem : (slots u₁).band.lo ∈ ((slots u₁).band : Set ℝ) := ⟨le_rfl, (slots u₁).band.lt⟩
    have hbe : (slots u₁).band = (slots u₂).band := heq
    have hmem2 : (slots u₁).band.lo ∈ ((slots u₂).band : Set ℝ) := by
      rw [← hbe]; exact hmem
    exact Set.disjoint_left.mp hd hmem hmem2
  have hinner (p : LeafPath tree) (j_e : Fin e) :
      ∑ D ∈ patternOfSlots σ slots (p, j_e) (i.val + 1), D.len =
        ∑ u : ι_s, if (slots u).g = σ j_e ∧ (slots u).marked i p = true then (slots u).band.len else 0 := by
    unfold patternOfSlots
    have hcond : 0 < i.val + 1 ∧ i.val + 1 ≤ k := ⟨Nat.succ_pos _, i.isLt⟩
    rw [dite_eq_left hcond]
    have hsub : (⟨i.val + 1 - 1, by omega⟩ : Fin k) = i := Fin.ext (by simp)
    simp_rw [hsub]
    rw [Finset.sum_image (fun u₁ hu₁ u₂ hu₂ heq =>
      hband_inj j_e (Finset.mem_filter.mp hu₁).2.1 (Finset.mem_filter.mp hu₂).2.1 heq),
      Finset.sum_filter]
  simp_rw [hinner]
  calc ∑ p : LeafPath tree, ∑ j_e : Fin e,
          ∑ u : ι_s, (if (slots u).g = σ j_e ∧ (slots u).marked i p = true then (slots u).band.len else 0)
      = ∑ p : LeafPath tree, ∑ u : ι_s, ∑ j_e : Fin e,
          (if (slots u).g = σ j_e ∧ (slots u).marked i p = true then (slots u).band.len else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ u : ι_s, ∑ p : LeafPath tree, ∑ j_e : Fin e,
          (if (slots u).g = σ j_e ∧ (slots u).marked i p = true then (slots u).band.len else 0) :=
        Finset.sum_comm
    _ = ∑ u : ι_s, ∑ j_e : Fin e, ∑ p : LeafPath tree,
          (if (slots u).g = σ j_e ∧ (slots u).marked i p = true then (slots u).band.len else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ u : ι_s, ((slots u).order i : ℝ) * (slots u).band.len := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have huniq (j_e : Fin e) :
            ∑ p : LeafPath tree,
                (if (slots u).g = σ j_e ∧ (slots u).marked i p = true then (slots u).band.len else 0) =
              if j_e = σ.symm (slots u).g then
                ∑ p : LeafPath tree, (if (slots u).marked i p = true then (slots u).band.len else 0)
              else 0 := by
          by_cases hj : j_e = σ.symm (slots u).g
          · subst hj; simp
          · have hne : (slots u).g ≠ σ j_e := fun h => hj (by rw [h, Equiv.symm_apply_apply])
            simp [hj, hne]
        simp_rw [huniq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        unfold MarkingSlot.order
        rw [Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp

/-- Per-letter pattern log-length `B_{sym a}` (zero for unmarked / reserve letters). -/
def letterPatternLen {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k : ℕ}
    (slots : ι_s → MarkingSlot K tree k) (𝒜 : TensorAlphabet k) (a : 𝒜.Letter) : ℝ :=
  if h : 0 < (𝒜.sym a).val then
    rowWeight slots ⟨(𝒜.sym a).val - 1, by omega⟩
  else 0

/-- Diagonal factor column scale `S_p` (`§7.5` L10437–10443):
`exp (-D₀)` on reserve letters, `exp (B_i / e)` on built marked letters, `1` otherwise. -/
def factorScale {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k n : ℕ}
    (slots : ι_s → MarkingSlot K tree k) (𝒜 : TensorAlphabet k) (ord : Fin n ≃ 𝒜.Letter)
    (built : Bool) (D₀ : ℝ) (c : Fin n) : ℝ :=
  if 𝒜.isRes (ord c) = true then
    exp (-D₀)
  else if built = true ∧ 0 < (𝒜.sym (ord c)).val then
    exp (letterPatternLen slots 𝒜 (ord c) / (Module.finrank ℚ K : ℝ))
  else 1

lemma factorScale_pos {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k n : ℕ}
    (slots : ι_s → MarkingSlot K tree k) (𝒜 : TensorAlphabet k) (ord : Fin n ≃ 𝒜.Letter)
    (built : Bool) (D₀ : ℝ) (c : Fin n) :
    0 < factorScale slots 𝒜 ord built D₀ c := by
  unfold factorScale
  split_ifs <;> positivity

/-- Marked letter indicator at slot `u` and layer `a` (`1 ≤ a ≤ tree.numLeaves`). -/
def letterMarkedAt {tree : GateTree} {k : ℕ}
    (sl : MarkingSlot K tree k) (𝒜 : TensorAlphabet k) (a : ℕ) (x : 𝒜.Letter) : Prop :=
  ∃ h : 0 < (𝒜.sym x).val, a ≤ sl.order ⟨(𝒜.sym x).val - 1, by omega⟩

/-- Marked coordinate subspace `U_{p, a}(u)` in `Fin n → K` (`§7.5` L10448). -/
def markedSubspace {tree : GateTree} {k n : ℕ}
    (sl : MarkingSlot K tree k) (𝒜 : TensorAlphabet k) (ord : Fin n ≃ 𝒜.Letter)
    (built : Bool) (a : ℕ) : Submodule K (Fin n → K) :=
  if built = true then
    Submodule.span K ((fun c : Fin n => (Pi.single c (1 : K) : Fin n → K)) ''
      {c : Fin n | letterMarkedAt sl 𝒜 a (ord c)})
  else ⊥

/-- Marked subspace pulled into the row-basis coordinates of `M ∈ GL_n(𝓞 K)` via `M_K⁻¹ᵀ`,
so that `SweepPolar.lastPivot (factorPivotSpace ...) l` is the exact pivot indicator
`dim (F_l ∩ U_a) - dim (F_{l-1} ∩ U_a)`. -/
def factorPivotSpace {tree : GateTree} {k n : ℕ}
    (sl : MarkingSlot K tree k) (𝒜 : TensorAlphabet k) (ord : Fin n ≃ 𝒜.Letter)
    (built : Bool) (a : ℕ) (M : Matrix (Fin n) (Fin n) (𝓞 K)) :
    Submodule K (Fin n → K) :=
  let M_K : Matrix (Fin n) (Fin n) K := M.map (algebraMap (𝓞 K) K)
  (markedSubspace sl 𝒜 ord built a).map (M_K⁻¹ᵀ).mulVecLin

/-- Integrated factor pivot count `J_{p, l}(M)` (`§7.5` L10455). -/
def factorPivotCount {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k n : ℕ}
    (slots : ι_s → MarkingSlot K tree k) (𝒜 : TensorAlphabet k) (ord : Fin n ≃ 𝒜.Letter)
    (built : Bool) (M : Matrix (Fin n) (Fin n) (𝓞 K)) (l : Fin n) : ℝ :=
  ∑ u : ι_s, (slots u).band.len *
    ∑ a ∈ Finset.Icc 1 tree.numLeaves,
      (lastPivot (factorPivotSpace (slots u) 𝒜 ord built a M) l : ℝ)

omit [NumberField K] in
lemma sum_lastPivot_eq_finrank {n : ℕ} (V : Submodule K (Fin n → K)) :
    ∑ l : Fin n, (lastPivot V l : ℝ) = (Module.finrank K V : ℝ) := by
  let f : ℕ → ℝ := fun j =>
    (Module.finrank K (V ⊓ prefixSpace K n j : Submodule K (Fin n → K)) : ℝ)
  have hterm (l : Fin n) : (lastPivot V l : ℝ) = f (l.val + 1) - f l.val := by
    rw [lastPivot, Nat.cast_sub (finrank_inf_prefixSpace_mono V (Nat.le_succ l.val))]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j + 1) - f j), Finset.sum_range_sub f n]
  dsimp only [f]
  rw [prefixSpace_full, prefixSpace_zero, inf_top_eq, inf_bot_eq, finrank_bot, Nat.cast_zero,
    sub_zero]

lemma finrank_markedSubspace {tree : GateTree} {k n : ℕ}
    (sl : MarkingSlot K tree k) (𝒜 : TensorAlphabet k) (ord : Fin n ≃ 𝒜.Letter) (a : ℕ) :
    Module.finrank K (markedSubspace sl 𝒜 ord true a) =
      (Finset.univ.filter fun c : Fin n => letterMarkedAt sl 𝒜 a (ord c)).card := by
  unfold markedSubspace
  rw [ite_eq_left rfl]
  let S : Finset (Fin n) := Finset.univ.filter fun c : Fin n => letterMarkedAt sl 𝒜 a (ord c)
  have hli : LinearIndependent K (fun x : S => (Pi.single x.1 (1 : K) : Fin n → K)) := by
    have hstd : LinearIndependent K (fun c : Fin n => (Pi.single c (1 : K) : Fin n → K)) := by
      have h0 := (Pi.basisFun K (Fin n)).linearIndependent
      convert h0 using 1
      ext c j
      simp [Pi.basisFun_apply]
    exact hstd.comp Subtype.val Subtype.val_injective
  have hspan :
      Submodule.span K ((fun c : Fin n => (Pi.single c (1 : K) : Fin n → K)) ''
        {c : Fin n | letterMarkedAt sl 𝒜 a (ord c)}) =
      Submodule.span K (Set.range fun x : S => (Pi.single x.1 (1 : K) : Fin n → K)) := by
    congr 1; ext v; simp [S]
  rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]

/-- Exact sum of `gammaJ M S j` for ANY unimodular `M ∈ GL_n(𝓞 K)` (`IsUnit M.det`). -/
theorem sum_gammaJ_of_isUnit_det {n : ℕ} {M : Matrix (Fin n) (Fin n) (𝓞 K)}
    (hdet : IsUnit M.det) {S : Fin n → ℝ} (hS : ∀ j, 0 < S j) :
    ∑ j : Fin n, gammaJ M S j = (Module.finrank ℚ K : ℝ) * ∑ j : Fin n, Real.log (S j) := by
  have hnorm1 : ∏ σ : K →+* ℂ, ‖σ (M.det : K)‖ = 1 := by
    have hprod := norm_eq_prod_ringHom (K := K) M.det
    have hu_int : IsUnit (Algebra.norm ℤ M.det) := hdet.map (Algebra.norm ℤ)
    have h1 : ‖((Algebra.norm ℚ (M.det : K) : ℚ) : ℂ)‖ = ∏ σ : K →+* ℂ, ‖σ (M.det : K)‖ := by
      rw [hprod, norm_prod]
    have hcoe : ((Algebra.norm ℚ (M.det : K) : ℚ) : ℂ) = ((Algebra.norm ℤ M.det : ℤ) : ℂ) := by
      rw [← Algebra.coe_norm_int M.det]; push_cast; rfl
    rw [hcoe, Complex.norm_intCast] at h1
    rcases Int.isUnit_iff.mp hu_int with h_eq | h_eq
    · rw [← h1, h_eq]; simp
    · rw [← h1, h_eq]; simp
  have hmd_ne (σ : K →+* ℂ) : (M.map fun a => σ (a : K)).det ≠ 0 := by
    have hmap : (M.map fun a => σ (a : K)).det = σ (M.det : K) := by
      change ((σ.comp (algebraMap (𝓞 K) K)).mapMatrix M).det = _
      rw [← RingHom.map_det]; rfl
    rw [hmap]
    exact (map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hdet.ne_zero)
  have hsum_det : ∑ σ : K →+* ℂ, Real.log ‖(M.map fun a => σ (a : K)).det‖ = 0 := by
    have hmap (σ : K →+* ℂ) : ‖(M.map fun a => σ (a : K)).det‖ = ‖σ (M.det : K)‖ := by
      have h : (M.map fun a => σ (a : K)).det = σ (M.det : K) := by
        change ((σ.comp (algebraMap (𝓞 K) K)).mapMatrix M).det = _
        rw [← RingHom.map_det]; rfl
      rw [h]
    simp_rw [hmap]
    rw [← Real.log_prod (fun σ _ => norm_ne_zero_iff.mpr
      ((map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hdet.ne_zero))), hnorm1, Real.log_one]
  unfold gammaJ
  rw [Finset.sum_comm]
  calc ∑ σ : K →+* ℂ, ∑ j : Fin n, Real.log (gsDist (M.map fun a => σ (a : K)) S j)
      = ∑ σ : K →+* ℂ, (Real.log ‖(M.map fun a => σ (a : K)).det‖ + ∑ j : Fin n, Real.log (S j)) :=
        Finset.sum_congr rfl fun σ _ => sum_log_gsDist (hmd_ne σ) hS
    _ = (∑ σ : K →+* ℂ, Real.log ‖(M.map fun a => σ (a : K)).det‖) +
          ∑ _σ : K →+* ℂ, ∑ j : Fin n, Real.log (S j) := Finset.sum_add_distrib
    _ = (Module.finrank ℚ K : ℝ) * ∑ j : Fin n, Real.log (S j) := by
        rw [hsum_det, zero_add, Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul]

/-- **Factor-sum identity (`eq:C5-factor-sum`, `spectral-main.tex` L10496)**:
for any unimodular `M ∈ GL_n(𝓞 K)`,
`∑ l, (γ_l(M, S_p) - J_{p, l}(M)) = -e * D₀ * #{c : Fin n | isRes (ord c)}`. -/
theorem sum_gamma_sub_pivot {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k n : ℕ}
    (slots : ι_s → MarkingSlot K tree k) (𝒜 : TensorAlphabet k) (ord : Fin n ≃ 𝒜.Letter)
    (built : Bool) (D₀ : ℝ) {M : Matrix (Fin n) (Fin n) (𝓞 K)} (hdet : IsUnit M.det) :
    ∑ l : Fin n, (gammaJ M (factorScale slots 𝒜 ord built D₀) l -
        factorPivotCount slots 𝒜 ord built M l) =
      -(Module.finrank ℚ K : ℝ) * D₀ *
        ((Finset.univ.filter fun c : Fin n => 𝒜.isRes (ord c) = true).card : ℝ) := by
  have he_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [Finset.sum_sub_distrib, sum_gammaJ_of_isUnit_det hdet (factorScale_pos slots 𝒜 ord built D₀)]
  -- Sum of `factorPivotCount` over `l`:
  have hMK_unit : IsUnit (M.map (algebraMap (𝓞 K) K)).det := by
    have hmap : (M.map (algebraMap (𝓞 K) K)).det = algebraMap (𝓞 K) K M.det := by
      change ((algebraMap (𝓞 K) K).mapMatrix M).det = _
      rw [← RingHom.map_det]
    rw [hmap]
    exact hdet.map (algebraMap (𝓞 K) K)
  have hMK_inv_inj : Function.Injective (((M.map (algebraMap (𝓞 K) K))⁻¹ᵀ).mulVecLin) := by
    let M_K := M.map (algebraMap (𝓞 K) K)
    intro x y hxy
    have hleft : M_Kᵀ * M_K⁻¹ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul M_K hMK_unit, Matrix.transpose_one]
    have h1 := congrArg (M_Kᵀ.mulVecLin) hxy
    change M_Kᵀ *ᵥ (M_K⁻¹ᵀ *ᵥ x) = M_Kᵀ *ᵥ (M_K⁻¹ᵀ *ᵥ y) at h1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact h1
  have hpivot_sum :
      ∑ l : Fin n, factorPivotCount slots 𝒜 ord built M l =
        if built = true then
          ∑ c : Fin n, letterPatternLen slots 𝒜 (ord c)
        else 0 := by
    unfold factorPivotCount
    rw [Finset.sum_comm]
    have hu (u : ι_s) :
        ∑ l : Fin n, (slots u).band.len *
            ∑ a ∈ Finset.Icc 1 tree.numLeaves,
              (lastPivot (factorPivotSpace (slots u) 𝒜 ord built a M) l : ℝ) =
          (slots u).band.len * ∑ a ∈ Finset.Icc 1 tree.numLeaves,
            (Module.finrank K (markedSubspace (slots u) 𝒜 ord built a) : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sum_lastPivot_eq_finrank, factorPivotSpace]
      exact congrArg Nat.cast
        (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hMK_inv_inj _).symm)
    simp_rw [hu]
    cases built with
    | false =>
      have hbot : ∀ u : ι_s, ∀ a ∈ Finset.Icc 1 tree.numLeaves,
          (Module.finrank K (markedSubspace (slots u) 𝒜 ord false a) : ℝ) = 0 := by
        intro u a _
        change (Module.finrank K (⊥ : Submodule K (Fin n → K)) : ℝ) = 0
        rw [finrank_bot, Nat.cast_zero]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Finset.sum_eq_zero fun u _ => by rw [Finset.sum_eq_zero (hbot u), mul_zero]
    | true =>
      simp only [ite_true]
      simp_rw [finrank_markedSubspace]
      have hcard_sum (u : ι_s) :
          ∑ a ∈ Finset.Icc 1 tree.numLeaves,
              ((Finset.univ.filter fun c : Fin n => letterMarkedAt (slots u) 𝒜 a (ord c)).card : ℝ) =
            ∑ c : Fin n,
              if h : 0 < (𝒜.sym (ord c)).val then
                ((slots u).order ⟨(𝒜.sym (ord c)).val - 1, by omega⟩ : ℝ)
              else 0 := by
        have hstep (a : ℕ) :
            ((Finset.univ.filter fun c : Fin n => letterMarkedAt (slots u) 𝒜 a (ord c)).card : ℝ) =
              ∑ c : Fin n, if letterMarkedAt (slots u) 𝒜 a (ord c) then (1 : ℝ) else 0 := by
          rw [Finset.sum_boole]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hpos : 0 < (𝒜.sym (ord c)).val
        · rw [dite_eq_left hpos]
          let i : Fin k := ⟨(𝒜.sym (ord c)).val - 1, by omega⟩
          have hord_le : (slots u).order i ≤ tree.numLeaves := (slots u).order_le_numLeaves i
          have hfilt :
              (Finset.Icc 1 tree.numLeaves).filter (fun a => letterMarkedAt (slots u) 𝒜 a (ord c)) =
                Finset.Icc 1 ((slots u).order i) := by
            ext a
            rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨ha1, _⟩, ⟨_, hao⟩⟩; exact ⟨ha1, hao⟩
            · rintro ⟨ha1, hao⟩; exact ⟨⟨ha1, hao.trans hord_le⟩, ⟨hpos, hao⟩⟩
          rw [Finset.sum_boole, hfilt, Nat.card_Icc]
          simp [i]
        · rw [dite_eq_right hpos]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hnot : ¬ letterMarkedAt (slots u) 𝒜 a (ord c) := fun ⟨h, _⟩ => hpos h
          rw [ite_eq_right hnot]
      simp_rw [hcard_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold letterPatternLen
      by_cases hpos : 0 < (𝒜.sym (ord c)).val
      · simp only [dite_eq_left hpos, rowWeight_eq_sum_order]
        refine Finset.sum_congr rfl fun u _ => mul_comm _ _
      · simp [hpos]
  rw [hpivot_sum, Finset.mul_sum]
  -- Evaluate `e * log (factorScale c)` term by term.
  have hlog_term (c : Fin n) :
      (Module.finrank ℚ K : ℝ) * Real.log (factorScale slots 𝒜 ord built D₀ c) =
        (if 𝒜.isRes (ord c) = true then -(Module.finrank ℚ K : ℝ) * D₀ else 0) +
        (if built = true then letterPatternLen slots 𝒜 (ord c) else 0) := by
    unfold factorScale
    by_cases hres : 𝒜.isRes (ord c) = true
    · have hsym0 : 𝒜.sym (ord c) = 0 := 𝒜.res_sym (ord c) hres
      have hpat0 : letterPatternLen slots 𝒜 (ord c) = 0 := by
        unfold letterPatternLen; simp [hsym0]
      simp [hres, hpat0, Real.log_exp]
    · rw [ite_eq_right hres, ite_eq_right hres, zero_add]
      cases built with
      | false => simp
      | true =>
        simp only [true_and, ite_true]
        by_cases hpos : 0 < (𝒜.sym (ord c)).val
        · rw [ite_eq_left hpos, Real.log_exp, mul_div_cancel₀ _ he_ne]
        · rw [ite_eq_right hpos, Real.log_one, mul_zero]
          unfold letterPatternLen
          rw [dite_eq_right hpos]
  simp_rw [hlog_term, Finset.sum_add_distrib]
  have hres_sum :
      (∑ c : Fin n, if 𝒜.isRes (ord c) = true then -(Module.finrank ℚ K : ℝ) * D₀ else 0) =
        -(Module.finrank ℚ K : ℝ) * D₀ *
          ((Finset.univ.filter fun c : Fin n => 𝒜.isRes (ord c) = true).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hpat_sum :
      (∑ c : Fin n, if built = true then letterPatternLen slots 𝒜 (ord c) else 0) =
        if built = true then ∑ c : Fin n, letterPatternLen slots 𝒜 (ord c) else 0 := by
    cases built <;> simp
  rw [hres_sum, hpat_sum, add_sub_cancel_right]

/-- Tensor predicted row width `a_j` (`eq:C5-prediction`, `spectral-main.tex` L10484). -/
def predictedWidth {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k L_pos : ℕ}
    (slots : ι_s → MarkingSlot K tree k)
    (𝒜 : Fin L_pos → TensorAlphabet k) (n_p : Fin L_pos → ℕ)
    (ord : ∀ p, Fin (n_p p) ≃ (𝒜 p).Letter) (built : Fin L_pos → Bool)
    (W₀ logPL D₀ : ℝ) (M : ∀ p, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (j : ∀ p : Fin L_pos, Fin (n_p p)) : ℝ :=
  (Module.finrank ℚ K : ℝ) * (W₀ - logPL) +
    ∑ p : Fin L_pos,
      (gammaJ (M p) (factorScale slots (𝒜 p) (ord p) (built p) D₀) (j p) -
        factorPivotCount slots (𝒜 p) (ord p) (built p) (M p) (j p))

/-- Tensor predicted cost `F(d) = avg_j (d_j * a_j)` (`eq:C5-prediction`, L10486). -/
def predictedCost {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k L_pos : ℕ}
    (slots : ι_s → MarkingSlot K tree k)
    (𝒜 : Fin L_pos → TensorAlphabet k) (n_p : Fin L_pos → ℕ)
    (ord : ∀ p, Fin (n_p p) ≃ (𝒜 p).Letter) (built : Fin L_pos → Bool)
    (W₀ logPL D₀ : ℝ) (M : ∀ p, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (d : (∀ p : Fin L_pos, Fin (n_p p)) → ℝ) : ℝ :=
  𝔼 j : (∀ p : Fin L_pos, Fin (n_p p)),
    d j * predictedWidth slots 𝒜 n_p ord built W₀ logPL D₀ M j

/-- Exact uniform-depth identity: `F(t • 1) = t * e * (avg_ν w_ν - log P_L)`! -/
theorem predictedCost_uniform {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k L_pos : ℕ}
    (slots : ι_s → MarkingSlot K tree k)
    (𝒜 : Fin L_pos → TensorAlphabet k) (n_p : Fin L_pos → ℕ)
    (ord : ∀ p, Fin (n_p p) ≃ (𝒜 p).Letter) (built : Fin L_pos → Bool)
    (W₀ logPL D₀ : ℝ) (M : ∀ p, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (hdet : ∀ p, IsUnit (M p).det) (t : ℝ) :
    predictedCost slots 𝒜 n_p ord built W₀ logPL D₀ M (fun _ => t) =
      t * ((Module.finrank ℚ K : ℝ) *
        ((𝔼 ν : (∀ p : Fin L_pos, Fin (n_p p)),
            (W₀ - D₀ * ((Finset.univ.filter fun p => (𝒜 p).isRes (ord p (ν p)) = true).card : ℝ))) -
          logPL)) := by
  have hpos_np (p : Fin L_pos) : 0 < n_p p := by
    have hcard := Fintype.card_congr (ord p)
    rw [Fintype.card_fin] at hcard
    rw [hcard]
    exact Fintype.card_pos
  have _ : ∀ p : Fin L_pos, Nonempty (Fin (n_p p)) := fun p => ⟨⟨0, hpos_np p⟩⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card (∀ p : Fin L_pos, Fin (n_p p)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  -- Average of a single-coordinate function over the product equals its single-factor average.
  have havg_coord (p : Fin L_pos) (f : Fin (n_p p) → ℝ) :
      (𝔼 j : (∀ q : Fin L_pos, Fin (n_p q)), f (j p)) = (∑ c : Fin (n_p p), f c) / (n_p p : ℝ) := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
    have hsum : (∑ j : (∀ q : Fin L_pos, Fin (n_p q)), f (j p)) =
        ((Fintype.card (∀ q : Fin L_pos, Fin (n_p q)) : ℝ) / (n_p p : ℝ)) * ∑ c : Fin (n_p p), f c := by
      let y (q : Fin L_pos) (c : Fin (n_p q)) : ℝ := if h : q = p then f (h ▸ c) else 1
      have hterm (j : ∀ q, Fin (n_p q)) : ∏ q : Fin L_pos, y q (j q) = f (j p) := by
        rw [Finset.prod_eq_single p]
        · simp [y]
        · intro q _ hqp; simp [y, hqp]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hprod_sum : (∑ j : ∀ q, Fin (n_p q), f (j p)) = ∏ q : Fin L_pos, ∑ c : Fin (n_p q), y q c := by
        simp_rw [← hterm]
        exact (Fintype.prod_sum y).symm
      rw [hprod_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
      have hp_fac : ∑ c : Fin (n_p p), y p c = ∑ c : Fin (n_p p), f c := by simp [y]
      have hother : ∏ q ∈ Finset.univ.erase p, ∑ c : Fin (n_p q), y q c =
          (Fintype.card (∀ q : Fin L_pos, Fin (n_p q)) : ℝ) / (n_p p : ℝ) := by
        have h1 : ∏ q ∈ Finset.univ.erase p, ∑ c : Fin (n_p q), y q c =
            ∏ q ∈ Finset.univ.erase p, (n_p q : ℝ) := by
          refine Finset.prod_congr rfl fun q hq => ?_
          have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
          simp [y, hqp]
        rw [h1, Fintype.card_pi, Nat.cast_prod]
        simp_rw [Fintype.card_fin]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p),
          mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (hpos_np p).ne')]
      rw [hp_fac, hother, mul_comm]
    rw [hsum]
    have hnp_ne : (n_p p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos_np p).ne'
    field_simp [hcard_pos.ne', hnp_ne]
  -- Compute both expectations!
  unfold predictedCost predictedWidth
  rw [← Finset.mul_expect, Finset.expect_add_distrib, Finset.expect_const (by simp),
    Finset.expect_sum_comm]
  have h1 :
      ∑ p : Fin L_pos, (𝔼 j : (∀ q, Fin (n_p q)),
          (gammaJ (M p) (factorScale slots (𝒜 p) (ord p) (built p) D₀) (j p) -
            factorPivotCount slots (𝒜 p) (ord p) (built p) (M p) (j p))) =
      ∑ p : Fin L_pos,
        -(Module.finrank ℚ K : ℝ) * D₀ *
          (((Finset.univ.filter fun c : Fin (n_p p) => (𝒜 p).isRes (ord p c) = true).card : ℝ) /
            (n_p p : ℝ)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [havg_coord p (fun c => gammaJ (M p) (factorScale slots (𝒜 p) (ord p) (built p) D₀) c -
          factorPivotCount slots (𝒜 p) (ord p) (built p) (M p) c),
      sum_gamma_sub_pivot slots (𝒜 p) (ord p) (built p) D₀ (hdet p)]
    ring
  have h2 :
      (𝔼 ν : (∀ q, Fin (n_p q)),
          (W₀ - D₀ * ((Finset.univ.filter fun p => (𝒜 p).isRes (ord p (ν p)) = true).card : ℝ))) =
      W₀ - D₀ * ∑ p : Fin L_pos,
        (((Finset.univ.filter fun c : Fin (n_p p) => (𝒜 p).isRes (ord p c) = true).card : ℝ) /
          (n_p p : ℝ)) := by
    rw [Finset.expect_sub_distrib, Finset.expect_const (by simp), ← Finset.mul_expect]
    congr 2
    have hcard_eq (ν : ∀ q, Fin (n_p q)) :
        ((Finset.univ.filter fun p => (𝒜 p).isRes (ord p (ν p)) = true).card : ℝ) =
          ∑ p : Fin L_pos, if (𝒜 p).isRes (ord p (ν p)) = true then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
    simp_rw [hcard_eq]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [havg_coord p (fun c => if (𝒜 p).isRes (ord p c) = true then (1 : ℝ) else 0),
      Finset.sum_boole]
  rw [h1, h2]
  congr 1
  rw [← Finset.mul_sum]
  ring

end TensorAlphabetSec

/-! ### `Background.net` Monotonicity, Convexity, Thermal Comparison, & Shadow Equivalence -/

section ShadowAndPi

variable {K : Type} [Field K] [NumberField K]

/-- Monotonicity of `Background.net` from labwise read ordering. -/
theorem background_net_mono [Profiles] {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {R : Period.Background A} (hR : R.Approx K) {v : FinPlace K} {κ : ℝ}
    {b : TestPrice K} (hb : b.At v κ) {m₁ m₂ : Test K A}
    (hle : ∀ L : ScaledModel v κ, m₁.read L ≤ m₂.read L) :
    R.net b m₁ ≤ R.net b m₂ := by
  have h := Period.Background.transfer hb hR hR (m := m₁) (n := m₂) (D := 0) (E := 0) fun L => by
    simp only [map_zero, add_zero]
    exact sub_le_sub_right (Read.cost_mono (sup_le_sup_right (hle L) _)) _
  linarith

/-- Convexity of `Background.net` under `Test.Mix`. -/
theorem background_net_mix [Profiles] {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {R : Period.Background A} (hR : R.Approx K) {v : FinPlace K} {κ : ℝ}
    {b : TestPrice K} (hb : b.At v κ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {x y z : Test K A} (hmix : Test.Mix (1 - s) s x y z) :
    R.net b z ≤ (1 - s) * R.net b x + s * R.net b y := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨a, ha⟩ := hR (ε / 2) (by positivity)
  have h1 := abs_le.mp (Period.Background.net_close hb ha z)
  have h2 := abs_le.mp (Period.Background.net_close hb ha x)
  have h3 := abs_le.mp (Period.Background.net_close hb ha y)
  have hmix_a : Test.Mix (1 - s) s (x + a) (y + a) (z + a) := hmix.add (Test.Mix.refl a s)
  have hcost := hb.mix hs hmix_a
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have hs0 : 0 ≤ s := hs.1
  have hcomb : (1 - s) * (b.cost (x + a) - b.cost a) + s * (b.cost (y + a) - b.cost a) ≤
      (1 - s) * (R.net b x + ε / 2) + s * (R.net b y + ε / 2) :=
    add_le_add (mul_le_mul_of_nonneg_left (by linarith [h2.1]) h1s)
      (mul_le_mul_of_nonneg_left (by linarith [h3.1]) hs0)
  nlinarith [h1.2, hcost, hcomb]

/-- **Thermal comparison (`eq:C5-thermal`)**: for any approximable background `R` and pure test `m`,
`0 ≤ R.net P.C m - R.net (P.W v κ) m ≤ κ * (m.fee / v.place.weight)`. -/
theorem background_net_thermal [Profiles] {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {R : Period.Background A} (hR : R.Approx K) (P : WindowPrice.System K)
    (v : FinPlace K) {κ : ℝ} (hκ : 0 < κ) {m : Test K A} (hm : m.Pure) :
    0 ≤ R.net P.C m - R.net (P.W v κ) m ∧
      R.net P.C m - R.net (P.W v κ) m ≤ κ * (m.fee / v.place.weight) := by
  constructor
  · rw [sub_nonneg]
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨a, ha⟩ := hR (ε / 2) (by positivity)
    have hC := abs_le.mp (Period.Background.net_close P.C_transfer ha m)
    have hW := abs_le.mp (Period.Background.net_close (P.W_transfer v hκ) ha m)
    have htap : (P.W v κ).cost a = P.C.cost a := P.taps v hκ ha.1.1
    have hdom : (P.W v κ).cost (m + a) ≤ P.C.cost (m + a) :=
      P.dom v hκ ((Test.all_add ..).mpr ⟨hm, ha.1.1.pure⟩)
    linarith
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨a, ha⟩ := hR (ε / 2) (by positivity)
    have hC := abs_le.mp (Period.Background.net_close P.C_transfer ha m)
    have hW := abs_le.mp (Period.Background.net_close (P.W_transfer v hκ) ha m)
    have htap : (P.W v κ).cost a = P.C.cost a := P.taps v hκ ha.1.1
    have hpf := P.pf_single v hκ ((Test.all_add ..).mpr ⟨hm, ha.1.1.pure⟩)
    rw [map_add, ha.1.1.fee, add_zero] at hpf
    linarith

/-- Shadow equivalence / swap for `relative` across an `Env`-isomorphism `e : X₁ ≃ X₂`:
simultaneously proves `normalized_shadow_swap` (for `e = Equiv.refl`) and `normalized_congr_equiv`. -/
theorem relative_shadow_equiv [Profiles]
    {X₁ X₂ J N : Type} [Finite X₁] [Nonempty X₁] [Finite X₂] [Nonempty X₂] [Fintype J] [Fintype N]
    {A₁ : Env X₁} {A₂ : Env X₂} {I : Sector} {t : GateTree} {η : ℝ} {q : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle t η I} {H : ℝ} (hH : 0 ≤ H)
    (e : X₁ ≃ X₂) (he_iso : A₁.IsIso A₂ e)
    {x₁ : J → LeafPath t → X₁ → BatchRing K q δ}
    {x₂ : J → LeafPath t → X₂ → BatchRing K q δ}
    (hx : ∀ j p a, x₂ j p (e a) = x₁ j p a)
    (r₁ : Period.Family A₁ δ ta H x₁) (r₂ : Period.Family A₂ δ ta H x₂)
    (m₁ : Test K A₁) (m₂ : Test K A₂)
    (hm : ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ),
      (m₂.read L).comap (fun _ => e) = m₁.read L)
    {v : FinPlace K} {κ : ℝ} {b_price : TestPrice K} (hb : b_price.At v κ)
    (out : N → Period.Output K (J × Fin q)) (hh : ∀ i, (out i).h ≤ H) :
    |Period.relative r₁ m₁ (Period.outputs out r₁.typed) b_price -
      Period.relative r₂ m₂ (Period.outputs out r₂.typed) b_price| ≤
      r₁.C.err + r₂.C.err := by
  have he_loc : A₁.Local A₂ e := he_iso.local
  have he_symm_iso : A₂.IsIso A₁ e.symm := fun J' a b => by
    have h0 := he_iso J' (e.symm a) (e.symm b)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h0
    exact h0.symm
  have he_symm_loc : A₂.Local A₁ e.symm := he_symm_iso.local
  -- One-sided bound helper: `relative r₁ ... ≤ relative r₂ ... + r₁.C.err + r₂.C.err`.
  have hone :
      ∀ {Y₁ Y₂ : Type} [Finite Y₁] [Nonempty Y₁] [Finite Y₂] [Nonempty Y₂]
        {B₁ : Env Y₁} {B₂ : Env Y₂} (f : Y₁ ≃ Y₂) (hf_iso : B₁.IsIso B₂ f)
        {y₁ : J → LeafPath t → Y₁ → BatchRing K q δ}
        {y₂ : J → LeafPath t → Y₂ → BatchRing K q δ}
        (_hy : ∀ j p a, y₂ j p (f a) = y₁ j p a)
        (s₁ : Period.Family B₁ δ ta H y₁) (s₂ : Period.Family B₂ δ ta H y₂)
        (n₁ : Test K B₁) (n₂ : Test K B₂)
        (_hn : ∀ (L : ScaledModel v κ), (n₂.read L).comap (fun _ => f) = n₁.read L),
        Period.relative s₁ n₁ (Period.outputs out s₁.typed) b_price ≤
          Period.relative s₂ n₂ (Period.outputs out s₂.typed) b_price + (s₁.C.err + s₂.C.err) := by
    intro Y₁ Y₂ _ _ _ _ B₁ B₂ f hf_iso y₁ y₂ hy s₁ s₂ n₁ n₂ hn
    have hf_loc : B₁.Local B₂ f := hf_iso.local
    unfold Period.relative
    have htr := Period.Background.transfer hb (Period.approx_background s₁.C 1)
      (Period.approx_background s₂.C 1)
      (m := n₁.pull Env.local_fst + Period.outputs out s₁.typed)
      (n := n₂.pull Env.local_fst + Period.outputs out s₂.typed)
      (D := 0) (E := s₁.C.err + s₂.C.err) fun L => by
      simp only [map_zero, add_zero]
      let fProd : Y₁ × s₂.U ≃ Y₂ × s₂.U := Equiv.prodCongr f (Equiv.refl _)
      have hfProd_iso : (B₁.prod s₂.E).IsIso (B₂.prod s₂.E) fProd :=
        fun J' a b => ⟨fun h => ⟨(hf_iso J' a.1 b.1).mp h.1, h.2⟩,
          fun h => ⟨(hf_iso J' a.1 b.1).mpr h.1, h.2⟩⟩
      let c₂' := s₂.C.pullback hf_loc
      let R₁ : Read L.series (fun _ => B₁.prod s₁.E) :=
        (n₁.pull Env.local_fst + Period.outputs out s₁.typed).read L
      let R₂ : Read L.series (fun _ => B₂.prod s₂.E) :=
        (n₂.pull Env.local_fst + Period.outputs out s₂.typed).read L
      let R₂' : Read L.series (fun _ => B₁.prod s₂.E) := R₂.comap (fun _ => fProd)
      have hc₂'_read : c₂'.read L.series 1 = (s₂.C.read L.series 1).comap (fun _ => fProd) :=
        ShadowChain.pullback_read L.series 1 hf_loc s₂.C
      have hc₂'_err : c₂'.err = s₂.C.err := ShadowChain.pullback_err hf_loc s₂.C
      have hcost_R₂ : (R₂' ⊔ c₂'.read L.series 1).cost = (R₂ ⊔ s₂.C.read L.series 1).cost := by
        rw [hc₂'_read, ← Read.comap_sup (.of_forall fun _ => hfProd_iso.local)]
        exact Read.cost_comap (.of_forall fun _ => hfProd_iso) _
      have hcost_c₂ : (c₂'.read L.series 1).cost = (s₂.C.read L.series 1).cost := by
        rw [hc₂'_read]
        exact Read.cost_comap (.of_forall fun _ => hfProd_iso) _
      have hdia := ShadowChain.diamond_cost_le L.series zero_le_one s₁.C c₂' R₁ R₂' (by
        intro W z h1 h2 hR2'
        rw [hc₂'_read] at h2
        have h2_raw := (World.sees_comap (.of_forall fun _ => hfProd_iso.local)).mp h2 |>.2
        have hR2_raw := (World.sees_comap (.of_forall fun _ => hfProd_iso.local)).mp hR2' |>.2
        simp only [R₂, Test.read_add, World.sees_sup] at hR2_raw
        have hn1 : W.Sees ((n₁.pull (Env.local_fst (A := B₁) (B := s₁.E))).read L)
            (fun i w => ((z i w).1, (z i w).2.1)) := by
          have hm2 := hR2_raw.1
          rw [Test.read_pull] at hm2 ⊢
          have hm2' := (World.sees_comap (.of_forall fun _ => Env.local_fst (A := B₂) (B := s₂.E))).mp hm2 |>.2
          have hm1 : W.Sees ((n₂.read L).comap (B := fun _ => B₁) (fun _ => f)) (fun i w => (z i w).1) :=
            (World.sees_comap (.of_forall fun _ => hf_loc)).mpr
              ⟨(World.assigns_prod.mp h1.assigns).1, hm2'⟩
          rw [hn L] at hm1
          exact (World.sees_comap (.of_forall fun _ => Env.local_fst (A := B₁) (B := s₁.E))).mpr
            ⟨h1.assigns, hm1⟩
        have hout1 : W.Sees ((Period.outputs out s₁.typed).read L)
            (fun i w => ((z i w).1, (z i w).2.1)) := by
          rw [Period.sees_outputs] at hR2_raw ⊢
          refine ⟨h1.assigns, fun i => ?_⟩
          have hat2 := hR2_raw.2.2 i
          have hdiff (jk : J × Fin q) :
              W.At (up H) (fun r ω =>
                s₂.out (f (z r ω).1, (z r ω).2.2) jk - s₁.out ((z r ω).1, (z r ω).2.1) jk) := by
            have hrec := (s₁.packet jk.1).realizes.recover_literal (s₂.packet jk.1).realizes
              zero_le_one zero_le_one
              ((s₁.projects jk.1).2 L.series 1 W _ h1)
              ((s₂.projects jk.1).2 L.series 1 W _ h2_raw)
              hH (by linarith) (by linarith) le_rfl (fun _ => 1) (fun p => by
                have hzero : W.At (up (3 ^ t.height * H))
                    (fun (_ : L.ι) (_ : W.Ω) => (0 : BatchRing K q δ)) :=
                  World.at_const W (up (3 ^ t.height * H)) (fun _ => (0 : BatchRing K q δ))
                refine hzero.congr (.of_forall fun r => funext fun ω => ?_)
                change (0 : BatchRing K q δ) = y₂ jk.1 p (f (z r ω).1) - 1 * y₁ jk.1 p (z r ω).1
                rw [one_mul, hy, sub_self])
            have hrec' : W.At (up H) (fun r ω =>
                s₂.out (f (z r ω).1, (z r ω).2.2) jk - s₁.out ((z r ω).1, (z r ω).2.1) jk) := by
              refine (hrec.map (fun _ u => u.coeff jk.2)).congr (.of_forall fun r => funext fun ω => ?_)
              simp [Period.Family.out, fProd, BatchRing.sub_coeff]
            exact hrec'
          have hdiff_vec : W.At (up H) (fun r ω =>
              s₂.out (f (z r ω).1, (z r ω).2.2) - s₁.out ((z r ω).1, (z r ω).2.1)) :=
            World.at_pi.mpr fun jk => hdiff jk
          have hdiff_f : W.At (up (out i).h) (fun r ω =>
              (out i).f (s₂.out (f (z r ω).1, (z r ω).2.2)) -
                (out i).f (s₁.out ((z r ω).1, (z r ω).2.1))) :=
            ((hdiff_vec.cool (fun _ => by simpa using hh i)).map (fun _ v => (out i).f v)).congr
              (.of_forall fun r => funext fun ω => map_sub (out i).f _ _)
          exact (hat2.sub hdiff_f).congr (.of_forall fun r => funext fun ω => by
            change (out i).f (s₂.out (f (z r ω).1, (z r ω).2.2)) -
              ((out i).f (s₂.out (f (z r ω).1, (z r ω).2.2)) -
                (out i).f (s₁.out ((z r ω).1, (z r ω).2.1))) =
              (out i).f (s₁.out ((z r ω).1, (z r ω).2.1))
            abel)
        have hR1_eq : R₁ = (n₁.pull (Env.local_fst (A := B₁) (B := s₁.E))).read L ⊔
            (Period.outputs out s₁.typed).read L := Test.read_add ..
        rw [hR1_eq]
        exact World.sees_sup.mpr ⟨hn1, hout1⟩)
      rw [hcost_R₂, hcost_c₂, hc₂'_err, one_mul] at hdia
      exact hdia
    linarith
  rw [abs_le]
  constructor
  · have h2 := hone e.symm he_symm_iso
      (fun j p a => by rw [← hx j p (e.symm a), Equiv.apply_symm_apply])
      r₂ r₁ m₂ m₁ (fun L => by
        rw [← hm L, Read.comap_comap (.of_forall fun _ => he_loc) (.of_forall fun _ => he_symm_loc)]
        have hid : (fun (_ : L.ι) => e ∘ e.symm) = (fun _ => id) := by ext _ a; simp
        change (m₂.read L).comap (fun (_ : L.ι) => e ∘ e.symm) = m₂.read L
        rw [hid, Read.comap_id])
    linarith
  · have h1 := hone e he_iso hx r₁ r₂ m₁ m₂ (fun L => hm L)
    linarith

/-- **Shadow swap on the same `MarkerState`**: changing the auxiliary shadow chain `rb₁ ↔ rb₂`
changes `normalized` by at most `(rb₁.C.err + rb₂.C.err) / m`! -/
theorem normalized_shadow_swap [Profiles]
    {X Y J N : Type} [Finite X] [Nonempty X] [Fintype Y] [Fintype J] [Fintype N]
    {A : Env X} {I : Sector} {t : GateTree} {η : ℝ} {q n : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle t η I} {H T m : ℝ} (hH : 0 ≤ H) (hm : 0 < m)
    (R : Y → Period.Row K X A) (idx : J → LeafPath t → Fin n → Y)
    (B : J → LeafPath t → Matrix (Fin q) (Fin n) (𝓞 K))
    (r₁ r₂ : Period.Original R δ ta idx B H) (P : WindowPrice.System K)
    (out : N → Period.Output K (J × Fin q)) (hh : ∀ i, (out i).h ≤ H) :
    |Period.normalized R δ ta idx B r₁ P T m out -
      Period.normalized R δ ta idx B r₂ P T m out| ≤
      (r₁.C.err + r₂.C.err) / m := by
  have hrel := relative_shadow_equiv hH (Equiv.refl X)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => rfl) r₁ r₂
    (Period.before R T) (Period.before R T)
    (fun L => Read.comap_id _) P.C_transfer out hh
  unfold Period.normalized
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hm]
  exact div_le_div_of_nonneg_right hrel hm.le

/-- Equivalence of two `MarkerState`s over the same row index type `Y`:
an `Env`-isomorphism `e : a₁.X ≃ a₂.X` preserving every row's sector, old markers (up to
permutation `oldEquiv`), and signal! -/
structure MarkerStateEquiv {Y : Type} (a₁ a₂ : TwoBand.Calibration.Period.MarkerState K Y) where
  equiv : a₁.X ≃ a₂.X
  isIso : a₁.A.IsIso a₂.A equiv
  sector : ∀ y, (a₁.R y).I = (a₂.R y).I
  oldEquiv : ∀ y, Fin (a₁.R y).n ≃ Fin (a₂.R y).n
  old_eq : ∀ y i, (a₁.R y).old i = (a₂.R y).old (oldEquiv y i)
  signal : ∀ y x, (a₂.R y).z (equiv x) = (a₁.R y).z x

lemma MarkerStateEquiv.before_comap [Profiles] {Y : Type} [Fintype Y]
    {a₁ a₂ : TwoBand.Calibration.Period.MarkerState K Y} (E : MarkerStateEquiv a₁ a₂)
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (T : ℝ) :
    ((TwoBand.Calibration.Period.before a₂.R T).read L).comap (B := fun _ => a₁.A)
      (fun _ => E.equiv) = (TwoBand.Calibration.Period.before a₁.R T).read L := by
  have hloc : a₁.A.Local a₂.A E.equiv := E.isIso.local
  unfold TwoBand.Calibration.Period.before TwoBand.Calibration.Period.Row.original
    TwoBand.Calibration.Period.stack
  rw [Test.read_sum, Test.read_sum, Read.comap_finset_sup (.of_forall fun _ => hloc)]
  refine Finset.sup_congr rfl fun y _ => ?_
  rw [Test.read_sum, Test.read_sum, Read.comap_finset_sup (.of_forall fun _ => hloc)]
  have hfin_sup :
      (Finset.univ.sup fun i : Fin (a₂.R y).n =>
          ((TwoBand.Calibration.Period.test (a₂.R y).typed ((a₂.R y).old i) T).read L).comap
            (B := fun _ => a₁.A) (fun _ => E.equiv)) =
      (Finset.univ.sup fun i : Fin (a₁.R y).n =>
          ((TwoBand.Calibration.Period.test (a₂.R y).typed ((a₂.R y).old (E.oldEquiv y i)) T).read L).comap
            (B := fun _ => a₁.A) (fun _ => E.equiv)) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
    · have hi := Finset.le_sup (f := fun j : Fin (a₁.R y).n =>
          ((TwoBand.Calibration.Period.test (a₂.R y).typed ((a₂.R y).old (E.oldEquiv y j)) T).read L).comap
            (B := fun _ => a₁.A) (fun _ => E.equiv)) (Finset.mem_univ ((E.oldEquiv y).symm i))
      simpa only [Equiv.apply_symm_apply] using hi
    · exact Finset.le_sup (f := fun j : Fin (a₂.R y).n =>
          ((TwoBand.Calibration.Period.test (a₂.R y).typed ((a₂.R y).old j) T).read L).comap
            (B := fun _ => a₁.A) (fun _ => E.equiv)) (Finset.mem_univ (E.oldEquiv y i))
  rw [hfin_sup]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [← Test.read_pull L hloc]
  refine congrArg (Test.read L) ?_
  unfold TwoBand.Calibration.Period.test
  rw [Test.win, Test.win, Test.pull_run, Cmd.pull]
  have hD_eq : ((a₂.R y).old (E.oldEquiv y i)).D = ((a₁.R y).old i).D :=
    congrArg TwoBand.Calibration.Period.Marker.D (E.old_eq y i).symm
  have hw_eq : (Win.marker (a₂.R y).I (((a₂.R y).old (E.oldEquiv y i)).g ∘ (a₂.R y).z)
      ((a₂.R y).typed.post _)).pull hloc =
      Win.marker (a₁.R y).I (((a₁.R y).old i).g ∘ (a₁.R y).z) ((a₁.R y).typed.post _) := by
    apply Win.ext
    · exact congrArg Cut.full (E.sector y).symm
    · funext x
      change ((a₂.R y).old (E.oldEquiv y i)).g ((a₂.R y).z (E.equiv x)) =
        ((a₁.R y).old i).g ((a₁.R y).z x)
      rw [← E.old_eq y i, E.signal y x]
    · rfl
    · rfl
  rw [hD_eq, hw_eq]

lemma MarkerStateEquiv.budget_eq {Y : Type} [Fintype Y]
    {a₁ a₂ : TwoBand.Calibration.Period.MarkerState K Y} (E : MarkerStateEquiv a₁ a₂) (T : ℝ) :
    TwoBand.Calibration.Period.budget a₁.R T = TwoBand.Calibration.Period.budget a₂.R T := by
  unfold TwoBand.Calibration.Period.budget
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [E.sector y]
  congr 1
  exact Fintype.sum_equiv (E.oldEquiv y) _ _ fun i => by
    rw [E.old_eq y i]

/-- Transporting `normalized` across a `MarkerStateEquiv` incurs ONLY the shadow error `(r₁ + r₂) / m`. -/
theorem normalized_congr_equiv [Profiles]
    {Y J N : Type} [Fintype Y] [Fintype J] [Fintype N]
    {I : Sector} {t : GateTree} {η : ℝ} {q n : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle t η I} {H T m : ℝ} (hH : 0 ≤ H) (hm : 0 < m)
    {a₁ a₂ : TwoBand.Calibration.Period.MarkerState K Y} (E : MarkerStateEquiv a₁ a₂)
    (idx : J → LeafPath t → Fin n → Y)
    (B : J → LeafPath t → Matrix (Fin q) (Fin n) (𝓞 K))
    (r₁ : TwoBand.Calibration.Period.Original a₁.R δ ta idx B H)
    (r₂ : TwoBand.Calibration.Period.Original a₂.R δ ta idx B H)
    (P : WindowPrice.System K) (out : N → TwoBand.Calibration.Period.Output K (J × Fin q))
    (hh : ∀ i, (out i).h ≤ H) :
    |TwoBand.Calibration.Period.normalized a₁.R δ ta idx B r₁ P T m out -
      TwoBand.Calibration.Period.normalized a₂.R δ ta idx B r₂ P T m out| ≤
      (r₁.C.err + r₂.C.err) / m := by
  have hx (j : J) (p : LeafPath t) (x : a₁.X) :
      TwoBand.Calibration.Period.input δ a₂.R (idx j) (B j) p (E.equiv x) =
        TwoBand.Calibration.Period.input δ a₁.R (idx j) (B j) p x := by
    unfold TwoBand.Calibration.Period.input
    congr 1
    funext k
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun d _ => by rw [E.signal (idx j p d) x]
  have hrel := relative_shadow_equiv hH E.equiv E.isIso hx r₁ r₂
    (TwoBand.Calibration.Period.before a₁.R T) (TwoBand.Calibration.Period.before a₂.R T)
    (fun L => E.before_comap L T) P.C_transfer out hh
  unfold TwoBand.Calibration.Period.normalized
  rw [E.budget_eq T, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hm]
  exact div_le_div_of_nonneg_right hrel hm.le

/-- Independent product of a finite family of `MarkerState`s over index `Z`. -/
def piMarkerState {Z Y : Type} [Fintype Z] [Nonempty Z]
    (st : Z → TwoBand.Calibration.Period.MarkerState K Y) :
    TwoBand.Calibration.Period.MarkerState K (Z × Y) where
  X := ∀ j : Z, (st j).X
  finite := inferInstance
  nonempty := inferInstance
  A := Env.pi fun j => (st j).A
  R y :=
    { I := ((st y.1).R y.2).I
      z := fun x => ((st y.1).R y.2).z (x y.1)
      typed := fun _ _ h => ((st y.1).R y.2).typed (h y.1)
      P := ((st y.1).R y.2).P
      finite := ((st y.1).R y.2).finite
      c := ((st y.1).R y.2).c
      rep := ((st y.1).R y.2).rep
      hrep := ((st y.1).R y.2).hrep
      n := ((st y.1).R y.2).n
      old := ((st y.1).R y.2).old
      k := ((st y.1).R y.2).k
      g := ((st y.1).R y.2).g
      s := ((st y.1).R y.2).s
      D := ((st y.1).R y.2).D }

lemma budget_piMarkerState {Z Y : Type} [Fintype Z] [Nonempty Z] [Fintype Y]
    (st : Z → TwoBand.Calibration.Period.MarkerState K Y) (T : ℝ) :
    TwoBand.Calibration.Period.budget (piMarkerState st).R T =
      ∑ j : Z, TwoBand.Calibration.Period.budget (st j).R T := by
  unfold TwoBand.Calibration.Period.budget
  rw [Fintype.sum_prod_type]
  rfl

lemma before_piMarkerState_read [Profiles] {Z Y : Type} [Fintype Z] [Nonempty Z] [Fintype Y]
    (st : Z → TwoBand.Calibration.Period.MarkerState K Y)
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (T : ℝ) :
    ((TwoBand.Calibration.Period.before (piMarkerState st).R T).read L) =
      Finset.univ.sup fun j : Z =>
        ((TwoBand.Calibration.Period.before (st j).R T).read L).comap
          (B := fun _ => (piMarkerState st).A) (fun _ (x : ∀ j, (st j).X) => x j) := by
  unfold TwoBand.Calibration.Period.before TwoBand.Calibration.Period.Row.original
    TwoBand.Calibration.Period.stack
  have hloc (j : Z) : (piMarkerState st).A.Local (st j).A (fun (x : (piMarkerState st).X) => x j) :=
    fun _ _ _ h => h j
  have h1 : (∑ y : Z × Y, ∑ i : Fin (((piMarkerState st).R y).n),
      TwoBand.Calibration.Period.test ((piMarkerState st).R y).typed
        (((piMarkerState st).R y).old i) T) =
      ∑ j : Z, (∑ y : Y, ∑ i : Fin ((st j).R y).n,
        TwoBand.Calibration.Period.test ((st j).R y).typed (((st j).R y).old i) T).pull (hloc j) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold TwoBand.Calibration.Period.test
    rw [Test.win, Test.win, Test.pull_run, Cmd.pull]
    rfl
  rw [h1, Test.read_sum]
  refine Finset.sup_congr rfl fun j _ => ?_
  exact Test.read_pull L (hloc j) _

lemma signal_piMarkerState {Z Y : Type} [Fintype Z] [Nonempty Z]
    (st : Z → TwoBand.Calibration.Period.MarkerState K Y) {H : ℝ}
    (hs : ∀ j, Signal (st j) H) :
    Signal (piMarkerState st) H :=
  fun y ρ x => hs y.1 y.2 ρ (x y.1)

lemma sizeState_piMarkerState {F Z Y : Type} [Fintype F] [Fintype Z] [Nonempty Z] [Fintype Y]
    {k e L J M R : ℕ} {u v τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}
    {d P H : ℝ} {S : Z → ℝ} {j_cnt : ℕ}
    (st : Z → TwoBand.Calibration.Period.MarkerState K Y)
    (h : ∀ j, SizeState U d P (S j) H j_cnt (st j)) :
    SizeState U d P (∑ j : Z, S j) H j_cnt (piMarkerState st) := by
  refine ⟨?_, fun y => (h y.1).count y.2, fun y z => (h y.1).bands y.2 z,
    signal_piMarkerState st (fun j => (h j).signal)⟩
  change (∑ y : Z × Y, ((st y.1).R y.2).I.mass) ≤ ∑ j : Z, S j
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun j _ => (h j).mass

/-- Lift a single-packet `CorrectedRoute U Y` to the independent product `Z × Y`
(sharing `level, candidate, symbol, order, source, shift, offset` definitionally!). -/
def liftPiRoute {F Z Y : Type} [Fintype F]
    {k e L J M R : ℕ} {u v τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}
    (r : CorrectedRoute U Y) : CorrectedRoute U (Z × Y) where
  level := r.level
  candidate := r.candidate
  symbol := r.symbol
  source y := r.source y.2
  shift y := r.shift y.2
  offset := r.offset

/-- Exact `MarkerStateEquiv` between running `(liftPiRoute r).endAt` on `piMarkerState st` vs
running `r.endAt` independently on each factor `st j`! -/
def piMarkerState_endAt_equiv {F Z Y : Type} [Fintype F] [Fintype Z] [Nonempty Z] [Fintype Y]
    {k e L J M R : ℕ} {u v τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}
    (r : CorrectedRoute U Y) (st : Z → TwoBand.Calibration.Period.MarkerState K Y) :
    MarkerStateEquiv ((liftPiRoute (Z := Z) r).endAt (piMarkerState st))
      (piMarkerState fun j => r.endAt (st j)) := by
  let r_pi : CorrectedRoute U (Z × Y) := liftPiRoute (Z := Z) r
  -- Single-step equivalence for `Route.advance` on `piMarkerState` (all route fields match by `rfl`!).
  have hstep :
      ∀ (cur₁ : TwoBand.Calibration.Period.MarkerState K (Z × Y))
        (cur₂ : Z → TwoBand.Calibration.Period.MarkerState K Y)
        (E : MarkerStateEquiv cur₁ (piMarkerState cur₂)) (o : Option (RunKey F k e)),
        MarkerStateEquiv (Route.advance (r_pi.prepare o cur₁))
          (piMarkerState fun j => Route.advance (r.prepare o (cur₂ j))) := by
    intro cur₁ cur₂ E o
    -- All `Digit` types match definitionally (`rfl`)!
    have hdig (j : Z) (y : Y) :
        ((r_pi.prepare o cur₁).R (j, y)).Digit = ((r.prepare o (cur₂ j)).R y).Digit := by
      cases o <;> rfl
    let eqv : (Route.advance (r_pi.prepare o cur₁)).X ≃
        (piMarkerState fun j => Route.advance (r.prepare o (cur₂ j))).X :=
      { toFun := fun (w : cur₁.X × TwoBand.Calibration.Period.Digits (r_pi.prepare o cur₁).R) j =>
          (E.equiv w.1 j, fun y => cast (hdig j y) (w.2 (j, y)))
        invFun := fun (w : ∀ j, (cur₂ j).X × TwoBand.Calibration.Period.Digits (r.prepare o (cur₂ j)).R) =>
          (E.equiv.symm (fun j => (w j).1), fun jy => cast (hdig jy.1 jy.2).symm ((w jy.1).2 jy.2))
        left_inv := fun (w : cur₁.X × TwoBand.Calibration.Period.Digits (r_pi.prepare o cur₁).R) =>
          Prod.ext (E.equiv.symm_apply_apply w.1)
            (funext fun jy => by simp only [cast_cast, cast_eq])
        right_inv := fun (w : ∀ j, (cur₂ j).X × TwoBand.Calibration.Period.Digits (r.prepare o (cur₂ j)).R) =>
          funext fun j => Prod.ext
            (congrFun (E.equiv.apply_symm_apply (fun j' => (w j').1)) j)
            (funext fun y => by simp only [cast_cast, cast_eq]) }
    have hrow_I (j : Z) (y : Y) :
        ((r_pi.prepare o cur₁).R (j, y)).I = ((r.prepare o (cur₂ j)).R y).I := by
      cases o <;> exact E.sector (j, y)
    let hocc (j : Z) (y : Y) :
        ((r_pi.prepare o cur₁).R (j, y)).Occurrence ≃ ((r.prepare o (cur₂ j)).R y).Occurrence :=
      match o with
      | none => Equiv.sumCongr (E.oldEquiv (j, y)) (Equiv.refl _)
      | some _ => Equiv.sumCongr (E.oldEquiv (j, y)) (Equiv.refl _)
    have hocc_mk (j : Z) (y : Y) (x : ((r_pi.prepare o cur₁).R (j, y)).Occurrence) :
        ((r_pi.prepare o cur₁).R (j, y)).markerAt x =
          ((r.prepare o (cur₂ j)).R y).markerAt (hocc j y x) := by
      cases o with
      | none =>
        cases x with
        | inl i => exact E.old_eq (j, y) i
        | inr _ => rfl
      | some _ =>
        cases x with
        | inl i => exact E.old_eq (j, y) i
        | inr _ => rfl
    let oldEq (jy : Z × Y) :
        Fin ((Route.advance (r_pi.prepare o cur₁)).R jy).n ≃
          Fin (((piMarkerState fun j => Route.advance (r.prepare o (cur₂ j))).R jy).n) :=
      ((Fintype.equivFin ((r_pi.prepare o cur₁).R jy).Occurrence).symm.trans
        (hocc jy.1 jy.2)).trans
        (Fintype.equivFin ((r.prepare o (cur₂ jy.1)).R jy.2).Occurrence)
    refine
      { equiv := eqv
        isIso := fun I' (x y : cur₁.X × TwoBand.Calibration.Period.Digits (r_pi.prepare o cur₁).R) => by
          change (cur₁.A.prod (TwoBand.Calibration.Period.tags (r_pi.prepare o cur₁).R)).rel I' x y ↔
            (Env.pi fun j => (cur₂ j).A.prod (TwoBand.Calibration.Period.tags (r.prepare o (cur₂ j)).R)).rel I'
              (eqv x) (eqv y)
          simp only [Env.prod, Env.pi, TwoBand.Calibration.Period.tags, Env.atom]
          constructor
          · rintro ⟨h1, h2⟩ j
            refine ⟨((E.isIso I' x.1 y.1).mp h1) j, fun y' hy' => ?_⟩
            have hy1 : ((r_pi.prepare o cur₁).R (j, y')).I ≤ I' := (hrow_I j y').symm ▸ hy'
            exact congrArg (cast (hdig j y')) (h2 (j, y') hy1)
          · intro h
            refine ⟨(E.isIso I' x.1 y.1).mpr (fun j => (h j).1), fun jy hjy => ?_⟩
            have hj2 : ((r.prepare o (cur₂ jy.1)).R jy.2).I ≤ I' := (hrow_I jy.1 jy.2) ▸ hjy
            have hc := congrArg (cast (hdig jy.1 jy.2).symm) ((h jy.1).2 jy.2 hj2)
            change cast (hdig jy.1 jy.2).symm (cast (hdig jy.1 jy.2) (x.2 jy)) =
              cast (hdig jy.1 jy.2).symm (cast (hdig jy.1 jy.2) (y.2 jy)) at hc
            simpa only [cast_cast, cast_eq] using hc
        sector := fun jy => hrow_I jy.1 jy.2
        oldEquiv := oldEq
        old_eq := fun jy i => by
          change ((r_pi.prepare o cur₁).R jy).flattened i =
            ((r.prepare o (cur₂ jy.1)).R jy.2).flattened (oldEq jy i)
          unfold TwoBand.Calibration.Period.Row.flattened
          change ((r_pi.prepare o cur₁).R (jy.1, jy.2)).markerAt
              ((Fintype.equivFin ((r_pi.prepare o cur₁).R (jy.1, jy.2)).Occurrence).symm i) =
            ((r.prepare o (cur₂ jy.1)).R jy.2).markerAt
              ((Fintype.equivFin ((r.prepare o (cur₂ jy.1)).R jy.2).Occurrence).symm
                (Fintype.equivFin ((r.prepare o (cur₂ jy.1)).R jy.2).Occurrence
                  (hocc jy.1 jy.2
                    ((Fintype.equivFin ((r_pi.prepare o cur₁).R (jy.1, jy.2)).Occurrence).symm i))))
          rw [Equiv.symm_apply_apply]
          exact hocc_mk jy.1 jy.2 _
        signal := fun jy (w : cur₁.X × TwoBand.Calibration.Period.Digits (r_pi.prepare o cur₁).R) => by
          have hsig : ((cur₂ jy.1).R jy.2).z (E.equiv w.1 jy.1) = (cur₁.R jy).z w.1 := E.signal jy w.1
          cases o with
          | none =>
            change ((r.prepare none (cur₂ jy.1)).R jy.2).c *
                ((cur₂ jy.1).R jy.2).z (E.equiv w.1 jy.1) +
                ((r.prepare none (cur₂ jy.1)).R jy.2).rep (w.2 jy) =
              ((r_pi.prepare none cur₁).R jy).c * (cur₁.R jy).z w.1 +
                ((r_pi.prepare none cur₁).R jy).rep (w.2 jy)
            rw [hsig]; rfl
          | some rk =>
            change ((r.prepare (some rk) (cur₂ jy.1)).R jy.2).c *
                ((cur₂ jy.1).R jy.2).z (E.equiv w.1 jy.1) +
                ((r.prepare (some rk) (cur₂ jy.1)).R jy.2).rep (w.2 jy) =
              ((r_pi.prepare (some rk) cur₁).R jy).c * (cur₁.R jy).z w.1 +
                ((r_pi.prepare (some rk) cur₁).R jy).rep (w.2 jy)
            rw [hsig]; rfl }
  -- Induct over `xs : List (RunKey F k e)` for `result xs`!
  have hres :
      ∀ (xs : List (RunKey F k e)) (cur₁ : TwoBand.Calibration.Period.MarkerState K (Z × Y))
        (cur₂ : Z → TwoBand.Calibration.Period.MarkerState K Y),
        MarkerStateEquiv cur₁ (piMarkerState cur₂) →
        MarkerStateEquiv (r_pi.result xs cur₁) (piMarkerState fun j => r.result xs (cur₂ j)) := by
    intro xs
    induction xs with
    | nil => intro cur₁ cur₂ E; exact hstep cur₁ cur₂ E none
    | cons rk xs ih =>
      intro cur₁ cur₂ E
      exact ih _ _ (hstep cur₁ cur₂ E (some rk))
  have E_res : MarkerStateEquiv (r_pi.result r_pi.order (piMarkerState st))
      (piMarkerState fun j => r.result r.order (st j)) :=
    hres r.order (piMarkerState st) st
      ⟨Equiv.refl _, fun _ _ _ => Iff.rfl, fun _ => rfl, fun _ => Equiv.refl _, fun _ _ => rfl,
        fun _ _ => rfl⟩
  -- `endAt` divides by `r_pi.scale jy = r.scale jy.2` (definitionally equal!) without changing `X, A, I, old`.
  refine
    { equiv := E_res.equiv
      isIso := E_res.isIso
      sector := E_res.sector
      oldEquiv := E_res.oldEquiv
      old_eq := E_res.old_eq
      signal := fun jy (w : (r_pi.result r_pi.order (piMarkerState st)).X) => by
        apply mul_left_cancel₀ (r_pi.scale_ne jy)
        have h1 := TwoBand.Calibration.Period.divideSignals_eq
          (r_pi.result r_pi.order (piMarkerState st)).R
          r_pi.scale (r_pi.divisible (piMarkerState st)) jy w
        have h2 := TwoBand.Calibration.Period.divideSignals_eq
          (r.result r.order (st jy.1)).R
          r.scale (r.divisible (st jy.1)) jy.2 (E_res.equiv w jy.1)
        change r_pi.scale jy * TwoBand.Calibration.Period.divideSignals
            (r.result r.order (st jy.1)).R r.scale (r.divisible (st jy.1)) jy.2 (E_res.equiv w jy.1) =
          r_pi.scale jy * TwoBand.Calibration.Period.divideSignals
            (r_pi.result r_pi.order (piMarkerState st)).R r_pi.scale
            (r_pi.divisible (piMarkerState st)) jy w
        rw [← h1]
        change r.scale jy.2 * TwoBand.Calibration.Period.divideSignals
            (r.result r.order (st jy.1)).R r.scale (r.divisible (st jy.1)) jy.2 (E_res.equiv w jy.1) = _
        rw [← h2]
        exact E_res.signal jy w }

end ShadowAndPi

/-! ### Budget, Residue Auxiliary Probe, CRT Lift, Polylog Packet Shadow, & Uniform Calibration -/

section SweepBuildingBlocks

variable {K : Type} [Field K] [NumberField K]

/-- Construct a `Budget p` for arbitrary positive energy `E`, shift bound `s`, and jet order bound `n₀`. -/
def mkBudget (p : Nat.Primes) {E : ℝ} (hE : 0 < E) (s n₀ : ℕ) : Budget p :=
  let d : ℕ := max 4 (max n₀ ⌈(p.val : ℝ) ^ s * E / Real.log (p.val : ℝ)⌉₊)
  let n : ℕ := max 4 (2 * n₀ + 1) * (p.val ^ d * d.factorial)
  { energy := E
    pos := hE
    shifts := s
    n := n
    big := by
      have hp1 : 1 ≤ p.val ^ d := Nat.one_le_pow d p.val p.property.pos
      have hf1 : 1 ≤ d.factorial := Nat.factorial_pos d
      have hprod1 : 1 ≤ p.val ^ d * d.factorial := Nat.mul_pos hp1 hf1
      have h4 : 4 ≤ max 4 (2 * n₀ + 1) := le_max_left _ _
      exact h4.trans (Nat.le_mul_of_pos_right _ hprod1)
    enough := by
      refine ⟨d, ?_, ?_, dvd_mul_left _ _⟩
      · have hd_le_fac : d ≤ d.factorial := Nat.self_le_factorial d
        have hp1 : 1 ≤ p.val ^ d := Nat.one_le_pow d p.val p.property.pos
        have hm1 : 1 ≤ max 4 (2 * n₀ + 1) := le_trans (by decide) (le_max_left _ _)
        calc d ≤ d.factorial := hd_le_fac
          _ ≤ p.val ^ d * d.factorial := Nat.le_mul_of_pos_left _ hp1
          _ ≤ max 4 (2 * n₀ + 1) * (p.val ^ d * d.factorial) := Nat.le_mul_of_pos_left _ hm1
      · have hlogp : 0 < Real.log (p.val : ℝ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
        have hceil : (p.val : ℝ) ^ s * E / Real.log (p.val : ℝ) ≤ (d : ℝ) := by
          have hle : ⌈(p.val : ℝ) ^ s * E / Real.log (p.val : ℝ)⌉₊ ≤ d :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
        exact (div_le_iff₀ hlogp).mp hceil }

omit [NumberField K] in
lemma mkBudget_two_mul_le (p : Nat.Primes) {E : ℝ} (hE : 0 < E) (s n₀ : ℕ) :
    2 * n₀ ≤ (mkBudget p hE s n₀).n := by
  let d : ℕ := max 4 (max n₀ ⌈(p.val : ℝ) ^ s * E / Real.log (p.val : ℝ)⌉₊)
  have hp1 : 1 ≤ p.val ^ d := Nat.one_le_pow d p.val p.property.pos
  have hf1 : 1 ≤ d.factorial := Nat.factorial_pos d
  have hprod1 : 1 ≤ p.val ^ d * d.factorial := Nat.mul_pos hp1 hf1
  calc 2 * n₀ ≤ max 4 (2 * n₀ + 1) := le_trans (by omega) (le_max_right _ _)
    _ ≤ max 4 (2 * n₀ + 1) * (p.val ^ d * d.factorial) := Nat.le_mul_of_pos_right _ hprod1

/-- Auxiliary residue BProbe on a finite family of places `q : α → FinPlace K` with heights `h : α → ℝ`. -/
def resAuxProbe {ι : Type} {u : Ultrafilter ι} (L : Series u) (I : Sector)
    {α : Type} [Fintype α] (q : α → FinPlace K) (h : α → ℝ) :
    BProbe L I (fun _ => ∀ r : α, OAI.NumberTheory.Beal.Width.Res (q r)) :=
  Finset.univ.sup fun r : α =>
    (BProbe.tap (h r) : BProbe L I (fun _ => OAI.NumberTheory.Beal.Width.Res (q r))).pull
      (fun _ => Pi.evalAddMonoidHom (fun r => OAI.NumberTheory.Beal.Width.Res (q r)) r)

lemma resAuxProbe_ceil {ι : Type} {u : Ultrafilter ι} (L : Series u) (I : Sector)
    {α : Type} [Fintype α] (q : α → FinPlace K) (h : α → ℝ) {b_top : ℝ}
    (hb : 0 ≤ b_top) (hle : ∀ r, h r ≤ b_top) :
    (resAuxProbe L I q h).Ceil b_top := by
  refine BProbe.ceil_finset_sup hb fun r _ => ?_
  have hce : (BProbe.tap (h r) : BProbe L I (fun _ => OAI.NumberTheory.Beal.Width.Res (q r))).Ceil b_top := by
    by_cases hr0 : 0 ≤ h r
    · exact (BProbe.ceil_tap hr0).mono (hle r)
    · push Not at hr0
      have htap0 : (BProbe.tap (h r) : BProbe L I (fun _ => OAI.NumberTheory.Beal.Width.Res (q r))) = ⊥ := by
        apply BProbe.raw_injective
        change Probe.tap (up (max (h r) 0)) = Probe.tap 0
        rw [max_eq_right hr0.le, up_zero]
      rw [htap0]
      exact BProbe.ceil_bot hb
  exact hce.pull hb _

lemma resAuxProbe_cool_cap {ι : Type} {u : Ultrafilter ι} (L : Series u) (I : Sector)
    {α : Type} [Fintype α] (q : α → FinPlace K) (h : α → ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hle : ∀ r, a ≤ h r) :
    ((resAuxProbe L I q h).cool a).cap =
      ∑ r : α, (h r - a) * Real.log (Nat.card (OAI.NumberTheory.Beal.Width.Res (q r))) := by
  let F := ∀ r : α, OAI.NumberTheory.Beal.Width.Res (q r)
  have hcool_tap (r : α) :
      ((BProbe.tap (h r) : BProbe L I (fun _ => OAI.NumberTheory.Beal.Width.Res (q r))).cool a) =
        BProbe.tap (h r - a) := by
    apply BProbe.raw_injective
    have hr0 : 0 ≤ h r := ha.trans (hle r)
    have hra : 0 ≤ h r - a := sub_nonneg.mpr (hle r)
    rw [BProbe.raw_cool _ ha, BProbe.raw_tap hr0, BProbe.raw_tap hra, Probe.shift_tap]
    have hup : up (h r) + -up a = up (h r - a) := by
      ext v; by_cases hv : v = 1 <;> simp [up, hv]; ring
    rw [hup]
    exact sup_eq_left.mpr (Probe.tap_mono fun _ _ => by simpa using hra)
  have hcool_eq :
      (resAuxProbe L I q h).cool a =
        Finset.univ.sup fun r : α =>
          (BProbe.tap (h r - a) : BProbe L I (fun _ => OAI.NumberTheory.Beal.Width.Res (q r))).pull
            (fun _ => Pi.evalAddMonoidHom (fun r => OAI.NumberTheory.Beal.Width.Res (q r)) r) := by
    unfold resAuxProbe
    rw [BProbe.cool_finset_sup]
    refine Finset.sup_congr rfl fun r _ => ?_
    rw [BProbe.cool_pull, hcool_tap r]
  have hread_id :
      (((resAuxProbe L I q h).cool a).read (fun _ => id) : Read L (fun _ => Env.atom I F)) =
        Finset.univ.sup fun r : α =>
          (Read.tap (up (h r - a)) (L := L) (A := fun _ => Env.atom I (OAI.NumberTheory.Beal.Width.Res (q r)))
            (fun _ => id)).comap (B := fun _ => Env.atom I F) (fun _ x => x r) := by
    rw [hcool_eq, BProbe.read_finset_sup]
    refine Finset.sup_congr rfl fun r _ => ?_
    refine Read.ext fun W x hx => ?_
    have hra : 0 ≤ h r - a := sub_nonneg.mpr (hle r)
    have hloc_r : (Env.atom I F).Local (Env.atom I (OAI.NumberTheory.Beal.Width.Res (q r)))
        (fun x => x r) :=
      fun _ _ _ h hJ => congrFun (h hJ) r
    have htyp_r : (Env.atom I F).Typed I (fun x => x r) := fun _ _ h => congrFun (h le_rfl) r
    rw [BProbe.read, World.sees_read (.of_forall fun _ => Env.typed_atom), BProbe.has_pull,
      BProbe.raw_tap hra, World.has_tap, World.has_tap,
      World.sees_comap (.of_forall fun _ => hloc_r), World.sees_tap]
    constructor
    · rintro ⟨hxA, ⟨_, htx, h0⟩, htr, hhr⟩
      exact ⟨hxA, hxA.map (.of_forall fun _ => hloc_r), hhr⟩
    · rintro ⟨hxA, _, hhr⟩
      refine ⟨hxA, ⟨hxA.typed (.of_forall fun _ => Env.typed_atom), hxA.zero⟩,
        hxA.typed (.of_forall fun _ => htyp_r), hhr⟩
  have hiso : (Env.atom I F).IsIso (Env.pi fun r : α => Env.atom I (OAI.NumberTheory.Beal.Width.Res (q r)))
      (Equiv.refl F) :=
    fun J x y => by
      simp only [Env.atom, Env.pi, Equiv.refl_apply]
      constructor
      · intro h r hr; exact congrFun (h hr) r
      · intro h hr; exact funext fun r => h r hr
  have hcost_lhs : (((resAuxProbe L I q h).cool a).read (fun _ => id) : Read L (fun _ => Env.atom I F)).cost =
      Asymptotic.const u (I.mass * ((resAuxProbe L I q h).cool a).cap) := by
    rw [BProbe.cost_read_id, BProbe.scale_apply]
  have hcost_rhs :
      (Finset.univ.sup fun r : α =>
          (Read.tap (up (h r - a)) (L := L)
              (A := fun _ => Env.atom I (OAI.NumberTheory.Beal.Width.Res (q r))) (fun _ => id)).comap
            (B := fun _ => Env.atom I F) (fun _ x => x r)).cost =
        Asymptotic.const u (I.mass *
          ∑ r : α, (h r - a) * Real.log (Nat.card (OAI.NumberTheory.Beal.Width.Res (q r)))) := by
    have heq_comap :
        (Finset.univ.sup fun r : α =>
            (Read.tap (up (h r - a)) (L := L)
                (A := fun _ => Env.atom I (OAI.NumberTheory.Beal.Width.Res (q r))) (fun _ => id)).comap
              (B := fun _ => Env.atom I F) (fun _ x => x r)) =
          (Finset.univ.sup fun r : α =>
            (Read.tap (up (h r - a)) (L := L)
                (A := fun _ => Env.atom I (OAI.NumberTheory.Beal.Width.Res (q r))) (fun _ => id)).comap
              (B := fun _ => Env.pi fun r : α => Env.atom I (OAI.NumberTheory.Beal.Width.Res (q r)))
              (fun _ x => x r)).comap (B := fun _ => Env.atom I F) (fun _ => (Equiv.refl F : F → F)) := by
      rw [Read.comap_finset_sup (.of_forall fun _ => hiso.local)]
      refine Finset.sup_congr rfl fun r _ => ?_
      have hproj_loc :
          (Env.pi fun r : α => Env.atom I (OAI.NumberTheory.Beal.Width.Res (q r))).Local
            (Env.atom I (OAI.NumberTheory.Beal.Width.Res (q r))) (fun x => x r) :=
        fun _ _ _ h' => h' r
      rw [Read.comap_comap (.of_forall fun _ => hproj_loc) (.of_forall fun _ => hiso.local)]
      rfl
    rw [heq_comap, Read.cost_comap (.of_forall fun _ => hiso), Read.cost_pi, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Read.cost_tap_id_atom_up (sub_nonneg.mpr (hle r))]
    congr 1; ring
  have hconst_eq :
      Asymptotic.const u (I.mass * ((resAuxProbe L I q h).cool a).cap) =
        Asymptotic.const u (I.mass *
          ∑ r : α, (h r - a) * Real.log (Nat.card (OAI.NumberTheory.Beal.Width.Res (q r)))) := by
    rw [← hcost_lhs, hread_id, hcost_rhs]
  have hreal_eq := Asymptotic.const_inj.mp hconst_eq
  exact mul_left_cancel₀ I.mass_pos.ne' hreal_eq

lemma resAuxProbe_read_le {ι : Type} {u : Ultrafilter ι} (L : Series u) (I : Sector)
    {X α : Type} [Finite X] [Nonempty X] [Fintype α] {A : Env X}
    (q : α → FinPlace K) (h : α → ℝ) (hh : ∀ r, 0 ≤ h r)
    (U : X → 𝓞 K) (hU : A.Typed I U) :
    ((resAuxProbe L I q h).raw.read (A := fun _ => A)
      (fun _ x r => OAI.NumberTheory.Beal.Width.Res.red (q r) (U x))) ≤
      Read.tap (up (0 : ℝ)) (L := L) (A := fun _ => A) (fun _ => U) ⊔
      Finset.univ.sup fun r : α =>
        Read.tap (up (h r)) (L := L) (A := fun _ => A)
          (fun _ x => OAI.NumberTheory.Beal.Width.Res.red (q r) (U x)) := by
  let red : 𝓞 K →+ (∀ r : α, OAI.NumberTheory.Beal.Width.Res (q r)) :=
    { toFun := fun z r => OAI.NumberTheory.Beal.Width.Res.red (q r) z
      map_zero' := by ext r; simp
      map_add' := fun a b => by ext r; simp }
  refine Read.le_iff.mpr fun W x hx => ?_
  rw [World.sees_sup, World.sees_tap, World.sees_finset_sup] at hx
  rcases hx with ⟨⟨hxA, hU0⟩, _, hres⟩
  change W.Sees ((resAuxProbe L I q h).raw.read (A := fun _ => A) (fun _ => red ∘ U)) x
  rw [World.sees_read (.of_forall fun _ => hU.post red)]
  refine ⟨hxA, ?_⟩
  by_cases hne : (Finset.univ : Finset α).Nonempty
  · unfold resAuxProbe
    rw [BProbe.raw_finset_sup hne]
    have hstep (r : α) :
        W.Has (((BProbe.tap (h r) : BProbe L I (fun _ => OAI.NumberTheory.Beal.Width.Res (q r))).pull
          (fun _ => Pi.evalAddMonoidHom (fun r => OAI.NumberTheory.Beal.Width.Res (q r)) r)).raw)
          (fun i w => red (U (x i w))) := by
      rw [BProbe.has_pull, BProbe.raw_tap (hh r), World.has_tap, World.has_tap]
      have htr : W.At (up (h r)) (fun i w => OAI.NumberTheory.Beal.Width.Res.red (q r) (U (x i w))) :=
        (World.sees_tap.mp (hres r (Finset.mem_univ r))).2
      exact ⟨⟨hxA.typed (.of_forall fun _ => hU.post red), hU0.map (fun _ => red) |>.cool (fun _ => by simp)⟩,
        hxA.typed (.of_forall fun _ => hU.post (OAI.NumberTheory.Beal.Width.Res.red (q r))), htr⟩
    have haux (s : Finset α) (hs : s.Nonempty) :
        W.Has (s.sup' hs fun r =>
          ((BProbe.tap (h r) : BProbe L I (fun _ => OAI.NumberTheory.Beal.Width.Res (q r))).pull
            (fun _ => Pi.evalAddMonoidHom (fun r => OAI.NumberTheory.Beal.Width.Res (q r)) r)).raw)
          (fun i w => red (U (x i w))) := by
      induction hs using Finset.Nonempty.cons_induction with
      | singleton r => rw [Finset.sup'_singleton]; exact hstep r
      | cons r s _ hs ih => rw [Finset.sup'_cons hs]; exact World.has_sup.mpr ⟨hstep r, ih⟩
    exact haux Finset.univ hne
  · have hemp : (Finset.univ : Finset α) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    unfold resAuxProbe
    rw [hemp, Finset.sup_empty]
    change W.Has (Probe.tap 0) _
    rw [World.has_tap]
    exact ⟨hxA.typed (.of_forall fun _ => hU.post red),
      (hU0.map (fun _ => red)).cool (fun _ => by simp)⟩

/-- **Explicit CRT lift for `ShiftedStep`**: given `p_*^m`, pairwise distinct finite places
`q : α → FinPlace K` with `(q r).resPrime ≠ p_*`, and `P_L` coprime to `p_*` and all `q r`,
constructs `z : ModO K (p_*^m) → 𝓞 K` and `plus : (∀ r, Res (q r)) → 𝓞 K` such that:
1. `modO (p_*^m) (P_L * z y) = y`,
2. `Res.red (q r) (P_L * (z y + plus t)) = t r`,
3. `‖σ (z y + plus t)‖ ≤ 2 * digitConstant K * (p_*^m * ∏ r, (q r).resPrime.val)`! -/
theorem crt_lift_modO_res (p_s : Nat.Primes) (m : ℕ)
    {α : Type} [Fintype α] (q : α → FinPlace K)
    (hq_inj : Function.Injective q)
    (hq_ne : ∀ r, (q r).resPrime ≠ p_s)
    {P_L : ℕ} (hPL_p : P_L.Coprime p_s.val) (hPL_q : ∀ r, P_L.Coprime (q r).resPrime.val) :
    let M_jet := p_s.val ^ m
    let Q_prod := ∏ r : α, (q r).resPrime.val
    let M_crt := M_jet * Q_prod
    ∃ (z : ModO K M_jet → 𝓞 K) (plus : (∀ r : α, OAI.NumberTheory.Beal.Width.Res (q r)) → 𝓞 K),
      (∀ y, modO M_jet ((P_L : 𝓞 K) * z y) = y) ∧
      (∀ y t r, OAI.NumberTheory.Beal.Width.Res.red (q r) ((P_L : 𝓞 K) * (z y + plus t)) = t r) ∧
      (∀ y t (σ : K →+* ℂ),
        ‖σ ((z y + plus t : 𝓞 K) : K)‖ ≤ 2 * digitConstant K * (M_crt : ℝ)) := by
  intro M_jet Q_prod M_crt
  have hMjet_pos : 0 < M_jet := pow_pos p_s.property.pos m
  have hQ_pos : 0 < Q_prod := Finset.prod_pos fun r _ => (q r).resPrime.property.pos
  have hMcrt_pos : 0 < M_crt := Nat.mul_pos hMjet_pos hQ_pos
  have hcop_jet_Q : Nat.Coprime M_jet Q_prod := by
    refine Nat.Coprime.prod_right fun r _ => ?_
    refine Nat.Coprime.pow_left m ?_
    exact (Nat.coprime_primes p_s.property (q r).resPrime.property).mpr (fun h => hq_ne r (Subtype.ext h.symm))
  have hcop_PL_crt : Nat.Coprime P_L M_crt :=
    Nat.Coprime.mul_right (hPL_p.pow_right m) (Nat.Coprime.prod_right fun r _ => hPL_q r)
  -- `u_P * P_L ≡ 1 (mod M_crt)` in `ℤ`.
  have hcop1 : IsCoprime (P_L : ℤ) (M_crt : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_PL_crt)
  obtain ⟨u_P, v_P, hbez_P⟩ := hcop1
  -- `e_jet ≡ 1 (mod M_jet)` and `e_jet ≡ 0 (mod Q_prod)` in `ℤ`.
  have hcop2 : IsCoprime (M_jet : ℤ) (Q_prod : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_jet_Q)
  obtain ⟨a_j, b_j, hbez_j⟩ := hcop2
  let e_jet : ℤ := b_j * (Q_prod : ℤ)
  have he_mod_jet : (e_jet : 𝓞 K) - 1 = -((a_j : 𝓞 K) * (M_jet : 𝓞 K)) := by
    have h1 : e_jet - 1 = -(a_j * (M_jet : ℤ)) := by
      dsimp only [e_jet]; linarith [hbez_j]
    have h2 := congrArg (Int.cast (R := 𝓞 K)) h1
    simpa only [Int.cast_sub, Int.cast_one, Int.cast_neg, Int.cast_mul, Int.cast_natCast] using h2
  have he_mod_Q : (Q_prod : 𝓞 K) ∣ (e_jet : 𝓞 K) := ⟨(b_j : 𝓞 K), by
    simp [e_jet, mul_comm]⟩
  have huP_eq : ((u_P : 𝓞 K) * (P_L : 𝓞 K)) - 1 = -((v_P : 𝓞 K) * (M_crt : 𝓞 K)) := by
    have h1 : u_P * (P_L : ℤ) - 1 = -(v_P * (M_crt : ℤ)) := by linarith [hbez_P]
    have h2 := congrArg (Int.cast (R := 𝓞 K)) h1
    simpa only [Int.cast_sub, Int.cast_one, Int.cast_neg, Int.cast_mul, Int.cast_natCast] using h2
  -- Reduction modulo `M_crt` in `RingOfIntegers.basis K`.
  let bas := RingOfIntegers.basis K
  let reduceMod (x : 𝓞 K) : 𝓞 K := bas.equivFun.symm fun s => (bas.equivFun x s) % (M_crt : ℤ)
  have hred_dvd (x : 𝓞 K) : ((M_crt : ℕ) : 𝓞 K) ∣ x - reduceMod x := by
    refine ⟨bas.equivFun.symm fun s => (bas.equivFun x s) / (M_crt : ℤ), ?_⟩
    apply bas.equivFun.injective
    ext s
    rw [map_sub, Pi.sub_apply, LinearEquiv.apply_symm_apply]
    have hsm : ((M_crt : ℕ) : 𝓞 K) * (bas.equivFun.symm fun s => (bas.equivFun x s) / (M_crt : ℤ)) =
        (M_crt : ℤ) • (bas.equivFun.symm fun s => (bas.equivFun x s) / (M_crt : ℤ)) := by
      rw [zsmul_eq_mul, Int.cast_natCast]
    rw [hsm, map_zsmul, Pi.smul_apply, smul_eq_mul, LinearEquiv.apply_symm_apply]
    have hdiv := Int.emod_add_mul_ediv (bas.equivFun x s) (M_crt : ℤ)
    linarith
  have hred_norm (x : 𝓞 K) (σ : K →+* ℂ) :
      ‖σ ((reduceMod x : 𝓞 K) : K)‖ ≤ digitConstant K * (M_crt : ℝ) := by
    have hrepr : reduceMod x = ∑ s, (bas.equivFun (reduceMod x) s) • bas s := (bas.sum_repr _).symm
    rw [hrepr, RingOfIntegers.coe_eq_algebraMap, map_sum, map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hterm (s) : ‖σ (algebraMap (𝓞 K) K ((bas.equivFun (reduceMod x) s) • bas s))‖ ≤
        (M_crt : ℝ) * ‖σ (bas s : K)‖ := by
      rw [zsmul_eq_mul, map_mul, map_mul, map_intCast, map_intCast, norm_mul, Complex.norm_intCast]
      have hcoord : bas.equivFun (reduceMod x) s = (bas.equivFun x s) % (M_crt : ℤ) :=
        congrFun (LinearEquiv.apply_symm_apply bas.equivFun (fun s => (bas.equivFun x s) % (M_crt : ℤ))) s
      rw [hcoord]
      have hnn : (0 : ℤ) ≤ (bas.equivFun x s) % (M_crt : ℤ) :=
        Int.emod_nonneg _ (Int.natCast_pos.mpr hMcrt_pos).ne'
      have hlt : (bas.equivFun x s) % (M_crt : ℤ) < (M_crt : ℤ) :=
        Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hMcrt_pos)
      have habs : |(((bas.equivFun x s) % (M_crt : ℤ) : ℤ) : ℝ)| ≤ (M_crt : ℝ) := by
        rw [abs_of_nonneg (by exact_mod_cast hnn)]
        exact_mod_cast hlt.le
      exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
    refine (Finset.sum_le_sum fun s _ => hterm s).trans ?_
    rw [← Finset.mul_sum, mul_comm]
    have hle_dc : (∑ s, ‖σ (bas s : K)‖) ≤ digitConstant K := by
      unfold digitConstant
      refine le_trans ?_ (le_max_right _ _)
      exact Finset.single_le_sum (f := fun τ : K →+* ℂ => ∑ i, ‖τ (RingOfIntegers.basis K i : K)‖)
        (fun τ _ => Finset.sum_nonneg fun s _ => norm_nonneg _) (Finset.mem_univ σ)
    exact mul_le_mul_of_nonneg_right hle_dc (Nat.cast_nonneg _)
  -- Helper: `M_crt` maps to `0` under `modO M_jet` and under every `Res.red (q r)`.
  have hmod_Mjet : modO M_jet ((M_jet : ℕ) : 𝓞 K) = 0 := modO_eq_zero.mpr dvd_rfl
  have hmod_Mcrt : modO M_jet ((M_crt : ℕ) : 𝓞 K) = 0 := by
    have hd : (M_jet : 𝓞 K) ∣ (M_crt : 𝓞 K) := ⟨(Q_prod : 𝓞 K), by simp [M_crt]⟩
    exact modO_eq_zero.mpr hd
  have hres_Mcrt (r : α) : OAI.NumberTheory.Beal.Width.Res.red (q r) ((M_crt : ℕ) : 𝓞 K) = 0 := by
    rw [OAI.NumberTheory.Beal.Width.Res.red_eq_zero]
    have hd1 : ((q r).resPrime.val : 𝓞 K) ∣ (Q_prod : 𝓞 K) := by
      have hd_nat : (q r).resPrime.val ∣ Q_prod := Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
      obtain ⟨c, hc⟩ := hd_nat
      exact ⟨(c : 𝓞 K), by exact_mod_cast hc⟩
    have hd2 : (Q_prod : 𝓞 K) ∣ (M_crt : 𝓞 K) := ⟨(M_jet : 𝓞 K), by simp [M_crt, mul_comm]⟩
    obtain ⟨c, hc⟩ := hd1.trans hd2
    rw [hc]
    exact Ideal.mul_mem_right c _ (((q r).natCast_mem (q r).resPrime.val).mpr dvd_rfl)
  -- Construct `z y` and `plus t`!
  let z_raw (y : ModO K M_jet) : 𝓞 K := (e_jet : 𝓞 K) * (u_P : 𝓞 K) * (modO_surjective y).choose
  let z (y : ModO K M_jet) : 𝓞 K := reduceMod (z_raw y)
  have hcrt_res (t : ∀ r : α, OAI.NumberTheory.Beal.Width.Res (q r)) :
      ∃ x : 𝓞 K, ∀ r : α, OAI.NumberTheory.Beal.Width.Res.red (q r) x = t r := by
    choose rep hrep using fun r => Ideal.Quotient.mk_surjective (t r)
    obtain ⟨x, hx⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := Finset.univ)
      (fun r : α => (q r).asIdeal) (fun _ => 1)
      (fun r _ => (q r).prime)
      (fun r₁ _ r₂ _ hne h => hne (hq_inj (IsDedekindDomain.HeightOneSpectrum.ext h)))
      (fun r => rep r.1)
    refine ⟨x, fun r => ?_⟩
    rw [← hrep r]
    exact Ideal.Quotient.eq.mpr (by simpa only [pow_one] using hx r (Finset.mem_univ r))
  let plus_raw (t : ∀ r : α, OAI.NumberTheory.Beal.Width.Res (q r)) : 𝓞 K :=
    (1 - (e_jet : 𝓞 K)) * (u_P : 𝓞 K) * (hcrt_res t).choose
  let plus (t : ∀ r : α, OAI.NumberTheory.Beal.Width.Res (q r)) : 𝓞 K := reduceMod (plus_raw t)
  refine ⟨z, plus, ?_, ?_, ?_⟩
  · intro y
    have hred_eq : modO M_jet (z y) = modO M_jet (z_raw y) := by
      obtain ⟨c, hc⟩ := hred_dvd (z_raw y)
      have h0 : modO M_jet (z_raw y - z y) = 0 := by
        change modO M_jet (z_raw y - reduceMod (z_raw y)) = 0
        rw [hc, map_mul, hmod_Mcrt, zero_mul]
      rw [map_sub, sub_eq_zero] at h0
      exact h0.symm
    have huP_mod : modO M_jet ((u_P : 𝓞 K) * (P_L : 𝓞 K)) = 1 := by
      have h0 : modO M_jet (((u_P : 𝓞 K) * (P_L : 𝓞 K)) - 1) = 0 := by
        rw [huP_eq, map_neg, map_mul, hmod_Mcrt, mul_zero, neg_zero]
      rwa [map_sub, map_one, sub_eq_zero] at h0
    have he_mod : modO M_jet (e_jet : 𝓞 K) = 1 := by
      have h0 : modO M_jet ((e_jet : 𝓞 K) - 1) = 0 := by
        rw [he_mod_jet, map_neg, map_mul, hmod_Mjet, mul_zero, neg_zero]
      rwa [map_sub, map_one, sub_eq_zero] at h0
    rw [map_mul, hred_eq]
    dsimp only [z_raw]
    rw [map_mul, map_mul, he_mod, one_mul, ← mul_assoc, mul_comm (modO M_jet (P_L : 𝓞 K)),
      ← map_mul, huP_mod, one_mul]
    exact (modO_surjective y).choose_spec
  · intro y t r
    have hred_eq (x : 𝓞 K) :
        OAI.NumberTheory.Beal.Width.Res.red (q r) (reduceMod x) =
          OAI.NumberTheory.Beal.Width.Res.red (q r) x := by
      obtain ⟨c, hc⟩ := hred_dvd x
      have h0 : OAI.NumberTheory.Beal.Width.Res.red (q r) (x - reduceMod x) = 0 := by
        rw [hc, map_mul, hres_Mcrt r, zero_mul]
      rw [map_sub, sub_eq_zero] at h0
      exact h0.symm
    have huP_res : OAI.NumberTheory.Beal.Width.Res.red (q r) ((u_P : 𝓞 K) * (P_L : 𝓞 K)) = 1 := by
      have h0 : OAI.NumberTheory.Beal.Width.Res.red (q r) (((u_P : 𝓞 K) * (P_L : 𝓞 K)) - 1) = 0 := by
        rw [huP_eq, map_neg, map_mul, hres_Mcrt r, mul_zero, neg_zero]
      rwa [map_sub, map_one, sub_eq_zero] at h0
    have he_res : OAI.NumberTheory.Beal.Width.Res.red (q r) (e_jet : 𝓞 K) = 0 := by
      rw [OAI.NumberTheory.Beal.Width.Res.red_eq_zero]
      have hd1 : ((q r).resPrime.val : 𝓞 K) ∣ (Q_prod : 𝓞 K) := by
        have hd_nat : (q r).resPrime.val ∣ Q_prod := Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
        obtain ⟨c, hc⟩ := hd_nat
        exact ⟨(c : 𝓞 K), by exact_mod_cast hc⟩
      obtain ⟨c, hc⟩ := hd1.trans he_mod_Q
      rw [hc]
      exact Ideal.mul_mem_right c _ (((q r).natCast_mem (q r).resPrime.val).mpr dvd_rfl)
    rw [map_mul, map_add, hred_eq (z_raw y), hred_eq (plus_raw t)]
    dsimp only [z_raw, plus_raw]
    rw [map_mul, map_mul, he_res, zero_mul, zero_mul, zero_add,
      map_mul, map_mul, map_sub, map_one, he_res, sub_zero, one_mul, ← mul_assoc,
      mul_comm (OAI.NumberTheory.Beal.Width.Res.red (q r) (P_L : 𝓞 K)),
      ← map_mul, huP_res, one_mul]
    exact (hcrt_res t).choose_spec r
  · intro y t σ
    rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_add]
    refine (norm_add_le _ _).trans ?_
    have h1 := hred_norm (z_raw y) σ
    have h2 := hred_norm (plus_raw t) σ
    linarith

/-- Sum of filler widths in `P.pieces e k` equals `P.free k`. -/
lemma tilingPlan_pieces_sum {k e : ℕ} {H : ℝ} {R : ℕ → ℝ}
    (P : TilingPlan k H R) (he : 0 < e) :
    ∑ fi ∈ P.pieces e k, P.width fi = P.free k := by
  rw [TilingPlan.pieces, Finset.sum_disjSum]
  change (∑ a ∈ P.strip.cuts, (P.strip.edge a - a)) +
      ∑ r ∈ runParts e k, runWidth P.free e r.1 = P.free k
  rw [P.strip.total, run_sum _ _ he, P.free_zero]
  ring

/-- `oneLevelFillerLength U p` equals the sum of widths over all embeddings and all fillers in `pieces e k`. -/
lemma oneLevelFillerLength_eq_sum_pieces
    {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (p : LeafPath tree) :
    oneLevelFillerLength U p =
      ∑ j_e : Fin e, ∑ fi ∈ (U.Z.P (p, j_e)).pieces e k, (U.Z.P (p, j_e)).width fi := by
  unfold oneLevelFillerLength
  refine Finset.sum_congr rfl fun j_e _ => (tilingPlan_pieces_sum (U.Z.P (p, j_e)) U.Z.placed.degree).symm

/-- Descending level index matching the order in `CorrectedRoute.program`:
position `p = 0, 1, …, L - 1` builds level `L - 1, L - 2, …, 0`. -/
def levelOf (L : ℕ) (p : Fin L) : Fin L := ⟨L - 1 - p.val, by omega⟩

lemma levelOf_involutive (L : ℕ) (p : Fin L) : levelOf L (levelOf L p) = p := by
  ext; dsimp [levelOf]; omega

lemma levelOf_injective (L : ℕ) : Function.Injective (levelOf L) :=
  fun _ _ h => by have := congrArg (levelOf L) h; rwa [levelOf_involutive, levelOf_involutive] at this

lemma sort_fin_ge_eq_ofFn (L : ℕ) :
    (Finset.univ : Finset (Fin L)).sort (· ≥ ·) = List.ofFn (levelOf L) := by
  have hnd : (List.ofFn (levelOf L)).Nodup := List.nodup_ofFn.mpr (levelOf_injective L)
  have hsort : (List.ofFn (levelOf L)).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn, levelOf, ge_iff_le, Fin.le_def]
    omega
  have hmem : ∀ x : Fin L, x ∈ List.ofFn (levelOf L) := fun x =>
    List.mem_ofFn.mpr ⟨levelOf L x, levelOf_involutive L x⟩
  have hperm : ((Finset.univ : Finset (Fin L)).sort (· ≥ ·)).Perm (List.ofFn (levelOf L)) :=
    (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd).mpr fun x => by
      simp [Finset.mem_sort, hmem]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
    (Finset.pairwise_sort _ _) hsort

lemma subprogram_succ {Y : Type}
    {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (leaf : Y → LeafPath tree) (shift : LeafPath tree → ℝ)
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k + 1))
    {g₀ : ℕ} (hg : g₀ < L) :
    subprogram U leaf shift candidate symbol (g₀ + 1) =
      subprogram U leaf shift candidate symbol g₀ ++
        [atLevel U leaf shift candidate symbol (levelOf L ⟨g₀, hg⟩)] := by
  unfold subprogram program
  rw [sort_fin_ge_eq_ofFn, List.map_ofFn]
  have hlen : g₀ < (List.ofFn (atLevel U leaf shift candidate symbol ∘ levelOf L)).length := by
    rw [List.length_ofFn]; exact hg
  rw [List.take_succ_eq_append_getElem hlen]
  simp only [List.getElem_ofFn, Function.comp_apply]

lemma finishAt_append_singleton {F Y : Type} [Fintype F] [Fintype Y]
    {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u₀ v₀ τ ξ W G ε}
    (rs : List (CorrectedRoute U Y)) (r : CorrectedRoute U Y)
    (a : TwoBand.Calibration.Period.MarkerState K Y) :
    finishAt (rs ++ [r]) a = r.endAt (finishAt rs a) := by
  induction rs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih (x.endAt a)

/-- Exact signed product magnitude on a `subprogram` of length `g₀`:
`log |(signedProduct rs (p, d)).natAbs| = ∑_{i < g₀} log (U.primeProduct ...)`. -/
lemma log_signedProduct_subprogram
    {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    {Y : Type} (leaf : Y → LeafPath tree) (shift : LeafPath tree → ℝ)
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k + 1))
    {g₀ : ℕ} (hg : g₀ ≤ L) (y : Y) :
    Real.log ((signedProduct (subprogram U leaf shift candidate symbol g₀) y).natAbs : ℝ) =
      ∑ i : Fin g₀,
        Real.log (U.primeProduct (symbol (levelOf L ⟨i.val, lt_of_lt_of_le i.isLt hg⟩))
          (fun f => leaf y = f.1) : ℝ) := by
  have htake :
      (List.ofFn (atLevel U leaf shift candidate symbol ∘ levelOf L)).take g₀ =
        List.ofFn fun i : Fin g₀ =>
          atLevel U leaf shift candidate symbol (levelOf L ⟨i.val, lt_of_lt_of_le i.isLt hg⟩) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hg]
    · intro idx h1 h2
      simp only [List.getElem_take, List.getElem_ofFn, Function.comp_apply]
  have hprod :
      (signedProduct (subprogram U leaf shift candidate symbol g₀) y).natAbs =
        ∏ i : Fin g₀,
          U.primeProduct (symbol (levelOf L ⟨i.val, lt_of_lt_of_le i.isLt hg⟩))
            (fun f => leaf y = f.1) := by
    rw [signedProduct_abs]
    unfold subprogram program
    rw [sort_fin_ge_eq_ofFn, List.map_ofFn, htake, List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hact : (fun f => (atLevel U leaf shift candidate symbol
        (levelOf L ⟨i.val, lt_of_lt_of_le i.isLt hg⟩)).active f y) =
        (fun f => leaf y = f.1) :=
      funext fun f => propext (active_iff U leaf shift candidate symbol _ y f)
    dsimp only [Function.comp_apply]
    rw [hact]
    rfl
  have hpos_prod : (0 : ℝ) < ∏ i : Fin g₀,
      (U.primeProduct (symbol (levelOf L ⟨i.val, lt_of_lt_of_le i.isLt hg⟩))
        (fun f => leaf y = f.1) : ℝ) := by
    rw [← Nat.cast_prod, ← hprod]
    exact Nat.cast_pos.mpr (signedProduct_pos _ _)
  rw [hprod, Nat.cast_prod, Real.log_prod]
  intro i hi
  exact Finset.prod_ne_zero_iff.mp hpos_prod.ne' i hi

/-- Exact nominal length of a `subprogram` of length `g₀` on leaf `p`,
decomposed into `g₀ * oneLevelFillerLength U p` plus built-level pattern lengths! -/
def subNominalLength
    {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (symbol : Fin L → Fin (k + 1)) (g₀ : ℕ) (hg : g₀ ≤ L) (p : LeafPath tree) : ℝ :=
  (g₀ : ℝ) * oneLevelFillerLength U p +
    ∑ i : Fin g₀, ∑ j_e : Fin e,
      ∑ D ∈ A (p, j_e) (symbol (levelOf L ⟨i.val, lt_of_lt_of_le i.isLt hg⟩)).val, D.len

lemma log_signedProduct_subprogram_bounds
    {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    {Y : Type} (leaf : Y → LeafPath tree) (shift : LeafPath tree → ℝ)
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k + 1))
    {g₀ : ℕ} (hg : g₀ ≤ L) (hL : (L : ℝ) = G) (hε : ε = exp (-((log G) ^ 2))) (y : Y) :
    let d := Real.log ((signedProduct (subprogram U leaf shift candidate symbol g₀) y).natAbs : ℝ) -
      subNominalLength U symbol g₀ hg (leaf y) / (e : ℝ)
    0 ≤ d ∧ d ≤ productError tree k e G := by
  intro d
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr U.Z.placed.degree
  have hε0 : 0 ≤ ε := hε.symm ▸ (exp_pos _).le
  have hsub_eq : subNominalLength U symbol g₀ hg (leaf y) / (e : ℝ) =
      ∑ i : Fin g₀,
        ((U.Z.p (some (symbol (levelOf L ⟨i.val, lt_of_lt_of_le i.isLt hg⟩)))).weight +
          U.nominalRuns (symbol (levelOf L ⟨i.val, lt_of_lt_of_le i.isLt hg⟩))
            (fun f => leaf y = f.1)) := by
    unfold subNominalLength
    have hfill : (g₀ : ℝ) * oneLevelFillerLength U (leaf y) =
        ∑ _i : Fin g₀, oneLevelFillerLength U (leaf y) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hfill, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    let s := symbol (levelOf L ⟨i.val, lt_of_lt_of_le i.isLt hg⟩)
    change (oneLevelFillerLength U (leaf y) + ∑ j_e : Fin e, ∑ D ∈ A (leaf y, j_e) s.val, D.len) / (e : ℝ) =
      (U.Z.p (some s)).weight + U.nominalRuns s (fun f => leaf y = f.1)
    unfold oneLevelFillerLength
    rw [← nominalLength_one_level_decomp U s (leaf y), nominalTiles_eq, nominalSingletons_eq,
      ← mul_add, mul_div_cancel_left₀ _ he_pos.ne']
    unfold CorrectedAssembly.nominalRuns
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun a _ => ?_)
    by_cases ha : leaf y = a.1.1 <;> simp [ha]
  dsimp only [d]
  rw [log_signedProduct_subprogram U leaf shift candidate symbol hg y, hsub_eq,
    ← Finset.sum_sub_distrib]
  have hterm (i : Fin g₀) :=
    U.log_prime_product (symbol (levelOf L ⟨i.val, lt_of_lt_of_le i.isLt hg⟩))
      (fun f => leaf y = f.1) hε0
  refine ⟨Finset.sum_nonneg fun i _ => (hterm i).1, ?_⟩
  refine (Finset.sum_le_sum fun i _ => (hterm i).2).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hε]
  unfold productError
  have hgL : (g₀ : ℝ) ≤ G := by rw [← hL]; exact_mod_cast hg
  exact mul_le_mul_of_nonneg_right hgL (by positivity)

/-- **Polylog pointwise-bounded shadow on a single finished packet** (`§7.5` L10698–10703):
applies `TreeShadow.exists_treeShadow` using `SectorTap.sweep_basis K` at arbitrary parameter `ℓ ≥ 0`,
producing a `Period.Run` whose literal output has explicit pointwise norm bound proportional to
`exp (a.width n + (∑ p, subNominalLength U symbol g₀ hg p) / e)` times a polylog factor! -/
theorem shadow_small_of_packet
    {k e L J M R D : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ η : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)} {I : Sector}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (shift : LeafPath tree → ℝ) (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k + 1))
    {g₀ n : ℕ} (hg : g₀ ≤ L) (hL : (L : ℝ) = G) (hε_eq : ε = exp (-((log G) ^ 2)))
    (hε2 : 2 * ε ≤ 1) (hC₀ : 0 ≤ C₀) (hG0 : 0 ≤ G)
    {H_top ℓ : ℝ} (hH : 0 ≤ H_top) (hℓ : 0 ≤ ℓ)
    {d_bas : ℝ} (bas : Module.Basis (K →+* ℂ) ℤ (𝓞 K)) (hd_bas : 0 ≤ d_bas)
    (hbas_to : ∀ (x : 𝓞 K) r, (∀ ρ : K →+* ℂ, ‖ρ (x : K)‖ ≤ exp r) →
      ∀ s, |(bas.equivFun x s : ℝ)| ≤ exp (r + d_bas))
    (hbas_from : ∀ (x : 𝓞 K) r, (∀ s, |(bas.equivFun x s : ℝ)| ≤ exp r) →
      ∀ ρ : K →+* ℂ, ‖ρ (x : K)‖ ≤ exp (r + d_bas))
    -- Dominance of raw width over finishBound on every leaf:
    (hdom : ∀ p : LeafPath tree,
      maxSteps (LeafPath tree × Fin e) k e G * (log 2 + C₀ + log (digitConstant K) + (W + 1)) ≤
        p.share * a.width n) :
    let rs := subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree) shift candidate symbol g₀
    let x' := finishAt rs (rawState a ta n)
    let C_leaf : ℝ := log (max 1 (a.q : ℝ)) + 2 * log (max 1 (a.C + a.B)) + log 2 + d_bas
    let S_log : ℝ := a.width n +
      (∑ p : LeafPath tree, subNominalLength U symbol g₀ hg p) / (e : ℝ) +
      (tree.numLeaves : ℝ) * (productError tree k e G + C_leaf) +
      (tree.numInternal : ℝ) * (batchRingMulLog bas a.q a.δ + 2 * ℓ)
    ∃ run : TwoBand.Calibration.Period.Run x'.A a.δ ta H_top
        (TwoBand.Calibration.Period.input a.δ x'.R (fun p d => (p, d)) a.S.M),
      run.C.err ≤ (tree.numInternal : ℝ) *
        (2 * SectorTap.fee (Nat.card (Fin a.q × (K →+* ℂ))) (3 ^ tree.height * H_top) 2 S_log ℓ) ∧
      (∀ z (k_q : Fin a.q) (ρ : K →+* ℂ),
        ‖ρ (((run.y z).coeff k_q : 𝓞 K) : K)‖ ≤ exp (S_log + d_bas)) := by
  intro rs x' C_leaf S_log
  have hq1 : (1 : ℝ) ≤ max 1 (a.q : ℝ) := le_max_left _ _
  have hC1 : (1 : ℝ) ≤ max 1 (a.C + a.B) := le_max_left _ _
  have hC_le : a.C ≤ max 1 (a.C + a.B) := le_trans (le_add_of_nonneg_right a.hB) (le_max_right _ _)
  have hC_leaf_nn : 0 ≤ C_leaf :=
    add_nonneg (add_nonneg (add_nonneg (log_nonneg hq1)
      (mul_nonneg (by norm_num) (log_nonneg hC1))) (log_nonneg (by norm_num))) hd_bas
  -- Exact leaf bound `Y p` for `exists_treeShadow`!
  let Y (p : LeafPath tree) : ℝ :=
    p.share * a.width n + subNominalLength U symbol g₀ hg p / (e : ℝ) +
      productError tree k e G + C_leaf
  have hprod_err_nn : 0 ≤ productError tree k e G := by
    unfold productError; positivity
  have hsub_nn (p : LeafPath tree) : 0 ≤ subNominalLength U symbol g₀ hg p := by
    unfold subNominalLength oneLevelFillerLength
    refine add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j_e _ => ?_))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun D _ => (Band.len_pos D).le)
    rw [← tilingPlan_pieces_sum (U.Z.P (p, j_e)) U.Z.placed.degree]
    exact Finset.sum_nonneg fun fi hfi => (U.Z.P (p, j_e)).piece_bounds U.Z.placed.degree le_rfl fi hfi |>.1.le
  have hY_nn (p : LeafPath tree) : 0 ≤ Y p := by
    dsimp only [Y]
    have hsh : 0 ≤ p.share := by unfold LeafPath.share; positivity
    have hw := raw_width_nonneg a n
    have he0 : 0 ≤ (e : ℝ) := Nat.cast_nonneg e
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hsh hw) (div_nonneg (hsub_nn p) he0))
      hprod_err_nn) hC_leaf_nn
  have hsteps_le : (costSteps rs : ℝ) ≤ maxSteps (LeafPath tree × Fin e) k e G := by
    refine (Nat.cast_le.mpr (costSteps_le rs)).trans ?_
    rw [Nat.cast_mul, subprogram_length U _ shift candidate symbol hg]
    have hgG : (g₀ : ℝ) ≤ G := by rw [← hL]; exact_mod_cast hg
    exact mul_le_mul_of_nonneg_right hgG (Nat.cast_nonneg _)
  have hW1_nn : 0 ≤ log 2 + C₀ + log (digitConstant K) + (W + 1) := by
    have hw : 0 ≤ W + 1 :=
      (U.Z.p (some 0)).toRawSplit.lp_pos.le.trans ((prime_limits U hε2).2 0)
    exact add_nonneg (add_nonneg (add_nonneg (log_nonneg (by norm_num)) hC₀)
      (log_nonneg (one_le_digitConstant K))) hw
  -- Pointwise norm bound on every row coordinate of `x'`!
  have hrow_bd (p : LeafPath tree) (d : Fin a.q) (w : x'.X) (ρ : K →+* ℂ) :
      ‖ρ ((x'.R (p, d)).z w : K)‖ ≤
        2 * max 1 (a.C + a.B) * exp (p.share * a.width n + subNominalLength U symbol g₀ hg p / (e : ℝ) +
          productError tree k e G) := by
    obtain ⟨b_rem, hb_eq, hb_bd⟩ := finishAt_expansion_proj rs (rawState a ta n) w (p, d)
    have hsp_eq := (log_signedProduct_subprogram_bounds U Prod.fst shift candidate symbol hg hL hε_eq (p, d)).2
    have hsp_pos : (0 : ℝ) < ((signedProduct rs (p, d)).natAbs : ℝ) :=
      Nat.cast_pos.mpr (signedProduct_pos rs (p, d))
    have hsp_le : ((signedProduct rs (p, d)).natAbs : ℝ) ≤
        exp (subNominalLength U symbol g₀ hg p / (e : ℝ) + productError tree k e G) := by
      rw [← exp_log hsp_pos]
      exact exp_le_exp.mpr (by linarith)
    have hraw_le : ‖ρ (((rawState a ta n).R (p, d)).z (finishProj rs (rawState a ta n) w) : K)‖ ≤
        max 1 (a.C + a.B) * exp (p.share * a.width n) :=
      (a.leaf_small n p _ d ρ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
    have hrem_le : ‖ρ (b_rem : K)‖ ≤ exp (p.share * a.width n) := by
      refine (hb_bd ρ).trans ((finishBound_le rs (p, d) ρ hε2 hC₀).trans (exp_le_exp.mpr ?_))
      exact (mul_le_mul_of_nonneg_right hsteps_le hW1_nn).trans (hdom p)
    have hrem_le2 : ‖ρ (b_rem : K)‖ ≤
        max 1 (a.C + a.B) * exp (p.share * a.width n + subNominalLength U symbol g₀ hg p / (e : ℝ) +
          productError tree k e G) := by
      refine hrem_le.trans ?_
      have h1 : exp (p.share * a.width n) ≤
          exp (p.share * a.width n + subNominalLength U symbol g₀ hg p / (e : ℝ) +
            productError tree k e G) :=
        exp_le_exp.mpr (by linarith [div_nonneg (hsub_nn p) (Nat.cast_nonneg (α := ℝ) e), hprod_err_nn])
      exact h1.trans (le_mul_of_one_le_left (exp_pos _).le hC1)
    rw [hb_eq, RingOfIntegers.coe_eq_algebraMap, map_add, map_add]
    refine (norm_add_le _ _).trans ?_
    rw [map_mul, map_mul, norm_mul, ← RingOfIntegers.coe_eq_algebraMap, norm_integer]
    have hmain : ((signedProduct rs (p, d)).natAbs : ℝ) *
        ‖ρ (((rawState a ta n).R (p, d)).z (finishProj rs (rawState a ta n) w) : K)‖ ≤
        max 1 (a.C + a.B) * exp (p.share * a.width n + subNominalLength U symbol g₀ hg p / (e : ℝ) +
          productError tree k e G) := by
      refine (mul_le_mul hsp_le hraw_le (norm_nonneg _) (exp_pos _).le).trans_eq ?_
      rw [mul_left_comm, ← exp_add]
      congr 2; ring
    linarith
  -- Pointwise norm bound on the matrix-shaped leaf `input a.δ x'.R ... p w`!
  have hleaf_bd (p : LeafPath tree) (w : x'.X) (k_q : Fin a.q) (s : K →+* ℂ) :
      |(bas.equivFun ((TwoBand.Calibration.Period.input a.δ x'.R (fun p d => (p, d)) a.S.M p w).coeff k_q) s : ℝ)| ≤
        exp (Y p) := by
    have hcoeff_bd (ρ : K →+* ℂ) :
        ‖ρ (((TwoBand.Calibration.Period.input a.δ x'.R (fun p d => (p, d)) a.S.M p w).coeff k_q : 𝓞 K) : K)‖ ≤
          exp (p.share * a.width n + subNominalLength U symbol g₀ hg p / (e : ℝ) +
            productError tree k e G + (log (max 1 (a.q : ℝ)) + 2 * log (max 1 (a.C + a.B)) + log 2)) := by
      change ‖ρ ((∑ d : Fin a.q, a.S.M p k_q d * (x'.R (p, d)).z w : 𝓞 K) : K)‖ ≤ _
      rw [RingOfIntegers.coe_eq_algebraMap, map_sum, map_sum]
      refine (norm_sum_le _ _).trans ?_
      have hterm (d : Fin a.q) :
          ‖ρ (algebraMap (𝓞 K) K (a.S.M p k_q d * (x'.R (p, d)).z w))‖ ≤
            (max 1 (a.C + a.B)) * (2 * max 1 (a.C + a.B) * exp (p.share * a.width n +
              subNominalLength U symbol g₀ hg p / (e : ℝ) + productError tree k e G)) := by
        rw [map_mul, map_mul, norm_mul]
        have hm : ‖ρ (algebraMap (𝓞 K) K (a.S.M p k_q d))‖ ≤ max 1 (a.C + a.B) :=
          (a.bounds.mat p k_q d ρ).trans hC_le
        exact mul_le_mul hm (hrow_bd p d w ρ) (norm_nonneg _) (zero_le_one.trans hC1)
      refine (Finset.sum_le_sum fun d _ => hterm d).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hq_le : (a.q : ℝ) ≤ max 1 (a.q : ℝ) := le_max_right _ _
      have hexp_eq :
          exp (p.share * a.width n + subNominalLength U symbol g₀ hg p / (e : ℝ) +
            productError tree k e G + (log (max 1 (a.q : ℝ)) + 2 * log (max 1 (a.C + a.B)) + log 2)) =
          max 1 (a.q : ℝ) * ((max 1 (a.C + a.B)) * (2 * max 1 (a.C + a.B) *
            exp (p.share * a.width n + subNominalLength U symbol g₀ hg p / (e : ℝ) +
              productError tree k e G))) := by
        rw [exp_add (p.share * a.width n + subNominalLength U symbol g₀ hg p / (e : ℝ) + productError tree k e G),
          exp_add (log (max 1 (a.q : ℝ)) + 2 * log (max 1 (a.C + a.B))),
          exp_add (log (max 1 (a.q : ℝ))),
          exp_log (zero_lt_one.trans_le hq1),
          show 2 * log (max 1 (a.C + a.B)) = log (max 1 (a.C + a.B) ^ 2) by rw [Real.log_pow]; ring,
          exp_log (pow_pos (zero_lt_one.trans_le hC1) 2), exp_log (by norm_num : (0 : ℝ) < 2)]
        ring
      rw [hexp_eq]
      exact mul_le_mul_of_nonneg_right hq_le (by positivity)
    have hbas := hbas_to _ _ hcoeff_bd s
    refine hbas.trans_eq ?_
    congr 1; dsimp only [Y, C_leaf]; ring
  -- Sum of `Y p` equals `S_log - tree.numInternal * (batchRingMulLog + 2 * ℓ)`!
  have hsumY :
      (∑ p : LeafPath tree, Y p) + (tree.numInternal : ℝ) * (batchRingMulLog bas a.q a.δ + 2 * ℓ) =
        S_log := by
    have hsum1 : ∑ p : LeafPath tree, Y p =
        a.width n + (∑ p : LeafPath tree, subNominalLength U symbol g₀ hg p) / (e : ℝ) +
          (tree.numLeaves : ℝ) * (productError tree k e G + C_leaf) := by
      dsimp only [Y]
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, LeafPath.sum_share, one_mul,
        ← Finset.sum_div, Finset.sum_const, Finset.card_univ, LeafPath.card_eq_numLeaves,
        nsmul_eq_mul]
      ring
    rw [hsum1]
  have hsec_x' : ∀ p d, (x'.R (p, d)).I = ta.leafSec p := by
    intro p d
    have hpres : ∀ (ls : List (CorrectedRoute U (LeafPath tree × Fin a.q)))
        (cur : TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin a.q)),
        (cur.R (p, d)).I = ta.leafSec p → ((finishAt ls cur).R (p, d)).I = ta.leafSec p := by
      intro ls
      induction ls with
      | nil => intro _ h; exact h
      | cons r0 rs0 ih => intro cur h; exact ih (r0.endAt cur) ((r0.result_sector r0.order cur _).trans h)
    exact hpres rs (rawState a ta n) rfl
  obtain ⟨Aux, hAuxFin, hAuxNe, auxEnv, ch, out, hts, herr, hout_bd⟩ :=
    exists_treeShadow x'.A bas a.δ ta
      (TwoBand.Calibration.Period.input a.δ x'.R (fun p d => (p, d)) a.S.M)
      (TwoBand.Calibration.Period.input_typed a.δ x'.R (fun p d => (p, d)) a.S.M ta hsec_x')
      hH hℓ hY_nn hleaf_bd
  rw [hsumY] at herr hout_bd
  let _ := hAuxFin
  let _ := hAuxNe
  refine ⟨⟨Aux, auxEnv, ch, out, hts⟩, herr, fun z k_q ρ => ?_⟩
  exact hbas_from ((out z).coeff k_q) S_log (hout_bd z k_q) ρ

/-- Tensor output list: literal taps on `tensorMat M_fac *ᵥ y` at depths `d j` plus
prefix taps `modO P_L` on every raw packet coordinate `y (ν, k)` through `T_P`! -/
def tensorOutputs {L_pos q : ℕ} {n_p : Fin L_pos → ℕ}
    (M_fac : ∀ p : Fin L_pos, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (P_L : ℕ) (d : (∀ p : Fin L_pos, Fin (n_p p)) → ℝ) (T_P : ℝ) :
    ((∀ p : Fin L_pos, Fin (n_p p)) × Fin q) ⊕ ((∀ p : Fin L_pos, Fin (n_p p)) × Fin q) →
      TwoBand.Calibration.Period.Output K ((∀ p : Fin L_pos, Fin (n_p p)) × Fin q)
  | .inl jk =>
      { Y := 𝓞 K
        f :=
          { toFun := fun y => ∑ ν : (∀ p : Fin L_pos, Fin (n_p p)), tensorMat M_fac jk.1 ν * y (ν, jk.2)
            map_add' := fun u v => by
              simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun c u => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ν _ => by ring }
        h := d jk.1 }
  | .inr jk => prefixOutput (K := K) P_L jk.1 jk.2 T_P

lemma tensorOutputs_height {L_pos q : ℕ} {n_p : Fin L_pos → ℕ}
    (M_fac : ∀ p : Fin L_pos, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (P_L : ℕ) {d : (∀ p : Fin L_pos, Fin (n_p p)) → ℝ} {T_P H : ℝ}
    (hd : ∀ j, d j ≤ H) (hT : T_P ≤ H) :
    ∀ i, (tensorOutputs (q := q) M_fac P_L d T_P i).h ≤ H := by
  rintro (jk | jk)
  · exact hd jk.1
  · exact hT

lemma tensorOutputs_allowed {L_pos q : ℕ} {n_p : Fin L_pos → ℕ}
    (M_fac : ∀ p : Fin L_pos, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    {P_L support : ℕ} (hPL : 0 < P_L) (hfac : ∀ p ∈ P_L.primeFactors, p ∣ support)
    (d : (∀ p : Fin L_pos, Fin (n_p p)) → ℝ) (T_P : ℝ) :
    ∀ i, AllowedOutput support (tensorOutputs (q := q) M_fac P_L d T_P i) := by
  rintro (jk | jk)
  · dsimp only [tensorOutputs]
    exact Or.inl fun p hp => mul_right_injective₀ (Nat.cast_ne_zero.mpr hp.ne')
  · exact prefixOutput_allowed hPL hfac jk.1 jk.2 T_P

/-- At uniform depth `d = fun _ => t`, when `∀ p, IsUnit (M_fac p).det`, the tensor output test
`tensorOutputs M_fac P_L (fun _ => t) T_P` is read-equivalent to `fullOutputs P_L t T_P`! -/
lemma outputs_tensorOutputs_uniform_eq [Profiles]
    {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
    {L_pos q : ℕ} {n_p : Fin L_pos → ℕ}
    (M_fac : ∀ p : Fin L_pos, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (hdet : ∀ p, IsUnit (M_fac p).det)
    (P_L : ℕ) (t T_P : ℝ)
    {y : X → ((∀ p : Fin L_pos, Fin (n_p p)) × Fin q) → 𝓞 K} (hy : A.Typed I y)
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) :
    (TwoBand.Calibration.Period.outputs (tensorOutputs M_fac P_L (fun _ => t) T_P) hy).read L =
      (TwoBand.Calibration.Period.outputs (fullOutputs P_L t T_P) hy).read L := by
  let M_inv (p : Fin L_pos) : Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K) :=
    ↑(((Matrix.isUnit_iff_isUnit_det (M_fac p)).mpr (hdet p)).unit⁻¹)
  have hMinv_fac (p : Fin L_pos) : M_inv p * M_fac p = 1 :=
    ((Matrix.isUnit_iff_isUnit_det (M_fac p)).mpr (hdet p)).val_inv_mul
  let Minv := tensorMat M_inv
  have hMinv_right : Minv * tensorMat M_fac = 1 := by
    ext j ν
    have hmul : (Minv * tensorMat M_fac) j ν = ∏ p : Fin L_pos, (M_inv p * M_fac p) (j p) (ν p) := by
      simp only [Matrix.mul_apply, Minv, tensorMat, Matrix.of_apply]
      have h := (Fintype.prod_sum fun p k => M_inv p (j p) k * M_fac p k (ν p)).symm
      exact (Finset.sum_congr rfl fun k _ => (Finset.prod_mul_distrib).symm).trans h
    rw [hmul]
    simp_rw [hMinv_fac]
    by_cases h : j = ν
    · subst h; simp
    · rw [Matrix.one_apply, ite_eq_right h]
      obtain ⟨p, hp⟩ : ∃ p, j p ≠ ν p := Function.ne_iff.mp h
      rw [Finset.prod_eq_zero
        (f := fun p : Fin L_pos => (1 : Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K)) (j p) (ν p))
        (Finset.mem_univ p) (by rw [Matrix.one_apply, ite_eq_right hp])]
  have hat_finset_sum : ∀ {α : Type} (s : Finset α) (W : World L.series)
      (f : α → W.Val (fun _ => 𝓞 K)),
      (∀ a ∈ s, W.At (up t) (f a)) →
      W.At (up t) (fun i w => ∑ a ∈ s, f a i w) := by
    intro α s W f hf
    induction s using Finset.cons_induction with
    | empty =>
      exact (W.at_const (up t) (fun _ => (0 : 𝓞 K))).congr
        (.of_forall fun _ => funext fun _ => by simp)
    | cons a s has ih =>
      have ha := hf a (Finset.mem_cons_self a s)
      have hs := ih fun b hb => hf b (Finset.mem_cons_of_mem hb)
      exact (ha.add hs).congr (.of_forall fun i => funext fun w =>
        (Finset.sum_cons (f := fun b => f b i w) has).symm)
  refine Read.ext fun W x hx => ?_
  rw [TwoBand.Calibration.Period.sees_outputs, TwoBand.Calibration.Period.sees_outputs]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · rintro (jk | jk)
    · have hcomb : W.At (up t) (fun i w =>
          ∑ j, Minv jk.1 j * ∑ ν, tensorMat M_fac j ν * y (x i w) (ν, jk.2)) := by
        refine hat_finset_sum Finset.univ W
          (fun j i w => Minv jk.1 j * ∑ ν, tensorMat M_fac j ν * y (x i w) (ν, jk.2))
          fun j _ => ?_
        have hj : W.At (up t) (fun i w => ∑ ν, tensorMat M_fac j ν * y (x i w) (ν, jk.2)) :=
          h (.inl (j, jk.2))
        exact hj.map (fun _ v => Minv jk.1 j * v)
      refine hcomb.congr (.of_forall fun i => funext fun w => ?_)
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm (ν : ∀ p, Fin (n_p p)) :
          ∑ j, Minv jk.1 j * (tensorMat M_fac j ν * y (x i w) (ν, jk.2)) =
            (if jk.1 = ν then 1 else 0) * y (x i w) (ν, jk.2) := by
        simp_rw [← mul_assoc, ← Finset.sum_mul]
        congr 1
        have hmul := congrFun (congrFun hMinv_right jk.1) ν
        simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
      simp_rw [hterm]
      simp [fullOutputs]
      rfl
    · exact h (.inr jk)
  · rintro (jk | jk)
    · refine hat_finset_sum Finset.univ W
        (fun ν i w => tensorMat M_fac jk.1 ν * y (x i w) (ν, jk.2))
        fun ν _ => ?_
      have hν : W.At (up t) (fun i w => y (x i w) (ν, jk.2)) := h (.inl (ν, jk.2))
      exact hν.map (fun _ v => tensorMat M_fac jk.1 ν * v)
    · exact h (.inr jk)

/-- Packet-normalized tensor cost above prior capacities (`§7.5` L10413):
`f(d) = normalized ... (tensorOutputs M_fac P_L d T_P) - e * log P_L * T_P`. -/
def tensorCost {Y : Type} [Fintype Y] {I : Sector} {tree : GateTree} {η : ℝ} {q n : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle tree η I} {H : ℝ}
    {L_pos : ℕ} {n_p : Fin L_pos → ℕ}
    (st : TwoBand.Calibration.Period.MarkerState K Y)
    (idx : (∀ p : Fin L_pos, Fin (n_p p)) → LeafPath tree → Fin n → Y)
    (B : (∀ p : Fin L_pos, Fin (n_p p)) → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    (rb : TwoBand.Calibration.Period.Original st.R δ ta idx B H)
    (P : WindowPrice.System K) (T_M : ℝ)
    (M_fac : ∀ p : Fin L_pos, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (P_L : ℕ) (T_P : ℝ) (d : (∀ p : Fin L_pos, Fin (n_p p)) → ℝ) : ℝ :=
  let m := (Fintype.card (∀ p : Fin L_pos, Fin (n_p p)) : ℝ) * (q : ℝ) * I.mass
  TwoBand.Calibration.Period.normalized st.R δ ta idx B rb P T_M m
      (tensorOutputs M_fac P_L d T_P) -
    (Module.finrank ℚ K : ℝ) * Real.log (P_L : ℝ) * T_P

lemma tensorCost_mono [Profiles] {Y : Type} [Fintype Y] {I : Sector} {tree : GateTree} {η : ℝ}
    {q n : ℕ} [NeZero q] {δ : 𝓞 K} {ta : TreeAngle tree η I} {H : ℝ}
    {L_pos : ℕ} {n_p : Fin L_pos → ℕ} [∀ p, Nonempty (Fin (n_p p))]
    (st : TwoBand.Calibration.Period.MarkerState K Y)
    (idx : (∀ p : Fin L_pos, Fin (n_p p)) → LeafPath tree → Fin n → Y)
    (B : (∀ p : Fin L_pos, Fin (n_p p)) → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    (rb : TwoBand.Calibration.Period.Original st.R δ ta idx B H)
    (P : WindowPrice.System K) (T_M : ℝ)
    (M_fac : ∀ p : Fin L_pos, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (P_L : ℕ) (T_P : ℝ) :
    Monotone (tensorCost st idx B rb P T_M M_fac P_L T_P) := by
  intro d₁ d₂ hd
  have hm_pos : 0 < (Fintype.card (∀ p : Fin L_pos, Fin (n_p p)) : ℝ) * (q : ℝ) * I.mass :=
    mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (NeZero.pos q))) I.mass_pos
  unfold tensorCost TwoBand.Calibration.Period.normalized TwoBand.Calibration.Period.relative
  refine sub_le_sub_right (div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) hm_pos.le) _
  refine background_net_mono (TwoBand.Calibration.Period.approx_background rb.C 1) P.C_transfer fun L => ?_
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup_left ?_ _
  refine Read.le_iff.mpr fun W x hx => ?_
  rw [TwoBand.Calibration.Period.sees_outputs] at hx ⊢
  refine ⟨hx.1, fun i => ?_⟩
  cases i with
  | inl jk => exact (hx.2 (.inl jk)).cool (fun _ => by dsimp only [tensorOutputs]; simpa using hd jk.1)
  | inr jk => exact hx.2 (.inr jk)

lemma tensorCost_convex_comb [Profiles] {Y : Type} [Fintype Y] {I : Sector} {tree : GateTree} {η : ℝ}
    {q n : ℕ} [NeZero q] {δ : 𝓞 K} {ta : TreeAngle tree η I} {H : ℝ}
    {L_pos : ℕ} {n_p : Fin L_pos → ℕ} [∀ p, Nonempty (Fin (n_p p))]
    (st : TwoBand.Calibration.Period.MarkerState K Y)
    (idx : (∀ p : Fin L_pos, Fin (n_p p)) → LeafPath tree → Fin n → Y)
    (B : (∀ p : Fin L_pos, Fin (n_p p)) → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    (rb : TwoBand.Calibration.Period.Original st.R δ ta idx B H)
    (P : WindowPrice.System K) (T_M : ℝ)
    (M_fac : ∀ p : Fin L_pos, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (P_L : ℕ) (T_P : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (d₁ d₂ : (∀ p : Fin L_pos, Fin (n_p p)) → ℝ) :
    tensorCost st idx B rb P T_M M_fac P_L T_P (fun j => (1 - s) * d₁ j + s * d₂ j) ≤
      (1 - s) * tensorCost st idx B rb P T_M M_fac P_L T_P d₁ +
        s * tensorCost st idx B rb P T_M M_fac P_L T_P d₂ := by
  let m : ℝ := (Fintype.card (∀ p : Fin L_pos, Fin (n_p p)) : ℝ) * (q : ℝ) * I.mass
  have hm_pos : 0 < m :=
    mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (NeZero.pos q))) I.mass_pos
  -- Build a single depth-independent `Tap K (st.A.prod rb.E)` for each literal output `jk`,
  -- so `Test.Mix.run` applies directly!
  let litVal (jk : (∀ p : Fin L_pos, Fin (n_p p)) × Fin q) : (st.X × rb.U) → 𝓞 K :=
    fun x => ∑ ν : (∀ p : Fin L_pos, Fin (n_p p)), tensorMat M_fac jk.1 ν * rb.out x (ν, jk.2)
  have hlit_typed (jk : (∀ p : Fin L_pos, Fin (n_p p)) × Fin q) :
      (st.A.prod rb.E).Typed I (litVal jk) :=
    rb.typed.post (tensorOutputs (q := q) M_fac P_L d₁ T_P (.inl jk)).f
  have htap_exists (jk : (∀ p : Fin L_pos, Fin (n_p p)) × Fin q) :
      ∃ tp : Tap K (st.A.prod rb.E), ∀ (h : ℝ) {v : FinPlace K} {κ : ℝ} (S : ScaledModel v κ),
        (Test.tap tp h).read S = Read.tap (up h) (fun _ x => litVal jk x) := by
    obtain ⟨m₀, _, f, hf, he⟩ := exists_plane_code K (hlit_typed jk)
    let tp : Tap K (st.A.prod rb.E) := ⟨⟨I, I, le_rfl⟩, f, hf, m₀⟩
    refine ⟨tp, fun h v κ S => ?_⟩
    have ht := tap_eq_of_fibers (A := st.A.prod rb.E) (h := modO m₀ ∘ f) S.series (up h) he
    refine Eq.trans ?_ ht.symm
    unfold tp
    rw [test_tap_mask, Probe.mask_self]
    refine Read.ext fun W x hx => ?_
    have htyped := hf.post (modO m₀)
    rw [World.sees_read (.of_forall fun _ => htyped), World.has_tap, World.sees_tap]
    exact and_congr_right fun _ => and_iff_right (hx.typed (.of_forall fun _ => htyped))
  choose tp htp using htap_exists
  let prefTest : Test K (st.A.prod rb.E) :=
    ∑ jk : (∀ p : Fin L_pos, Fin (n_p p)) × Fin q,
      (prefixOutput (K := K) P_L jk.1 jk.2 T_P).test rb.typed
  let explicitTest (d : (∀ p : Fin L_pos, Fin (n_p p)) → ℝ) : Test K (st.A.prod rb.E) :=
    (TwoBand.Calibration.Period.before st.R T_M).pull Env.local_fst +
      ((∑ jk : (∀ p : Fin L_pos, Fin (n_p p)) × Fin q, Test.tap (tp jk) (d jk.1)) + prefTest)
  have hnet_eq (d : (∀ p : Fin L_pos, Fin (n_p p)) → ℝ) :
      (TwoBand.Calibration.Period.background rb.C 1).net P.C
          ((TwoBand.Calibration.Period.before st.R T_M).pull Env.local_fst +
            TwoBand.Calibration.Period.outputs (tensorOutputs M_fac P_L d T_P) rb.typed) =
        (TwoBand.Calibration.Period.background rb.C 1).net P.C (explicitTest d) := by
    have hread_eq (L : ScaledModel P.v₀ 0) :
        (((TwoBand.Calibration.Period.before st.R T_M).pull Env.local_fst +
            TwoBand.Calibration.Period.outputs (tensorOutputs M_fac P_L d T_P) rb.typed).read L) =
          (explicitTest d).read L := by
      dsimp only [explicitTest, prefTest]
      rw [Test.read_add, Test.read_add]
      congr 1
      unfold TwoBand.Calibration.Period.outputs
      rw [Fintype.sum_sum_type, Test.read_add, Test.read_add]
      congr 1
      rw [Test.read_sum, Test.read_sum]
      refine Finset.sup_congr rfl fun jk _ => ?_
      rw [TwoBand.Calibration.Period.Output.test_read, htp jk (d jk.1)]
      rfl
    exact le_antisymm
      (background_net_mono (TwoBand.Calibration.Period.approx_background rb.C 1) P.C_transfer
        fun L => (hread_eq L).le)
      (background_net_mono (TwoBand.Calibration.Period.approx_background rb.C 1) P.C_transfer
        fun L => (hread_eq L).ge)
  have hmix : Test.Mix (1 - s) s (explicitTest d₁) (explicitTest d₂)
      (explicitTest (fun j => (1 - s) * d₁ j + s * d₂ j)) := by
    refine (Test.Mix.refl _ _).add ((Test.Mix.sum fun jk _ => ?_).add (Test.Mix.refl _ _))
    exact Test.Mix.run le_rfl
  have hnet := background_net_mix (TwoBand.Calibration.Period.approx_background rb.C 1)
    P.C_transfer hs hmix
  rw [← hnet_eq d₁, ← hnet_eq d₂, ← hnet_eq (fun j => (1 - s) * d₁ j + s * d₂ j)] at hnet
  let v₁ : ℝ := (TwoBand.Calibration.Period.background rb.C 1).net P.C
    ((TwoBand.Calibration.Period.before st.R T_M).pull Env.local_fst +
      TwoBand.Calibration.Period.outputs (tensorOutputs M_fac P_L d₁ T_P) rb.typed)
  let v₂ : ℝ := (TwoBand.Calibration.Period.background rb.C 1).net P.C
    ((TwoBand.Calibration.Period.before st.R T_M).pull Env.local_fst +
      TwoBand.Calibration.Period.outputs (tensorOutputs M_fac P_L d₂ T_P) rb.typed)
  let v₃ : ℝ := (TwoBand.Calibration.Period.background rb.C 1).net P.C
    ((TwoBand.Calibration.Period.before st.R T_M).pull Env.local_fst +
      TwoBand.Calibration.Period.outputs
        (tensorOutputs M_fac P_L (fun j => (1 - s) * d₁ j + s * d₂ j) T_P) rb.typed)
  let B_m : ℝ := TwoBand.Calibration.Period.budget st.R T_M
  let P_c : ℝ := (Module.finrank ℚ K : ℝ) * Real.log (P_L : ℝ) * T_P
  change (v₃ - B_m) / m - P_c ≤ (1 - s) * ((v₁ - B_m) / m - P_c) + s * ((v₂ - B_m) / m - P_c)
  have hnet' : v₃ ≤ (1 - s) * v₁ + s * v₂ := hnet
  have hdiv : (v₃ - B_m) / m ≤ ((1 - s) * v₁ + s * v₂ - B_m) / m :=
    div_le_div_of_nonneg_right (by linarith) hm_pos.le
  have halg : ((1 - s) * v₁ + s * v₂ - B_m) / m - P_c =
      (1 - s) * ((v₁ - B_m) / m - P_c) + s * ((v₂ - B_m) / m - P_c) := by ring
  linarith

/-- Wrap a single `Period.Run` as a `Unit`-indexed `Period.Family`. -/
abbrev runToUnitFamily {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector} {t : GateTree}
    {η : ℝ} {q : ℕ} [NeZero q] {δ : 𝓞 K} {ta : TreeAngle t η I} {H : ℝ}
    {x : LeafPath t → X → BatchRing K q δ}
    (r : TwoBand.Calibration.Period.Run A δ ta H x) :
    TwoBand.Calibration.Period.Family A δ ta H (fun (_ : Unit) => x) where
  packet := fun _ => r
  U := r.U
  E := r.E
  C := r.C
  proj := fun _ => id
  projects := fun _ => ⟨fun _ _ _ h => h, fun _ _ _ _ h => h⟩

/-- Cost of a supremum of coordinate-pulled readings across an isomorphic product environment. -/
private lemma cost_sup_comap_iso_pi {ι : Type} {u : Ultrafilter ι} (L : Series u)
    {Z : Type} [Fintype Z] {X_x : Type} [Finite X_x] [Nonempty X_x]
    {X_j : Z → Type} [∀ j, Finite (X_j j)] [∀ j, Nonempty (X_j j)]
    {E_x : Env X_x} {E_j : ∀ j : Z, Env (X_j j)}
    (φ : X_x ≃ ∀ j : Z, X_j j) (hφ : E_x.IsIso (Env.pi E_j) φ)
    (F_j : ∀ j : Z, Read L (fun _ => E_j j)) :
    (Finset.univ.sup fun j : Z =>
      (F_j j).comap (B := fun _ => E_x) (fun _ w => φ w j)).cost =
    ∑ j : Z, (F_j j).cost := by
  have heq :
      (Finset.univ.sup fun j : Z =>
        (F_j j).comap (B := fun _ => E_x) (fun _ w => φ w j)) =
      (Finset.univ.sup fun j : Z =>
        (F_j j).comap (B := fun _ => Env.pi E_j) (fun _ w => w j)).comap
          (B := fun _ => E_x) (fun _ => φ) := by
    rw [Read.comap_finset_sup (.of_forall fun _ => hφ.local)]
    refine Finset.sup_congr rfl fun j _ => ?_
    have hproj : (Env.pi E_j).Local (E_j j) (fun w => w j) := fun _ _ _ h => h j
    rw [Read.comap_comap (.of_forall fun _ => hproj) (.of_forall fun _ => hφ.local)]
  rw [heq, Read.cost_comap (.of_forall fun _ => hφ), Read.cost_pi]

/-- **Uniform-depth tensor calibration (`eq:C5-uniform`, `spectral-main.tex` L10425)**:
on an independent product `piMarkerState pkt` of per-packet finished states (with arbitrary
per-packet symbol histories `sym_ν` and raw indices `r ν`), for any unimodular `M_fac`,
`f(t • 1)` equals `t * e * (avg_ν (a.width (r ν)) - log P_L)` up to single-packet calibration
error plus shadow-swap error! -/
theorem tensor_uniform_calibration [Profiles] [Bose] [Degree.SegreTheory] [IsGalois ℚ K]
    {k e L J M R D : ℕ} {u₀ v₀ τ ξ C θ δ W G ε C₀ η : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)} {I : Sector}
    {U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε}
    {H₀ D₁ D₂ : Polynomial ℝ}
    (hPB : ProgramBounds U tree (tree.numLeaves : ℝ) H₀ D₁ D₂)
    (hε : 0 ≤ ε)
    (hM : 0 < M) (hbad_M : M.primeFactors ⊆ bad)
    {p₀ : ℕ} (hp₀ : Nat.Prime p₀) (hbad_p₀ : p₀ ∈ bad) (hR_p₀ : R < p₀)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    {L_pos : ℕ} {n_p : Fin L_pos → ℕ} [∀ p, Nonempty (Fin (n_p p))]
    (r : (∀ p : Fin L_pos, Fin (n_p p)) → ℕ)
    (hr : ∀ ν, a.width (r ν) + log (max 1 (a.C + a.B)) ≤ H₀.eval G)
    (shift : LeafPath tree → ℝ) (hshift : ∀ p, ShiftOK C G ε (shift p))
    (candidate : Fin L → Fin J)
    (symOf : (∀ p : Fin L_pos, Fin (n_p p)) → Fin L → Fin (k + 1))
    (g₀ : ℕ) (hg₀ : g₀ ≤ L)
    (M_fac : ∀ p : Fin L_pos, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (hdet : ∀ p, IsUnit (M_fac p).det)
    (run : ∀ ν : (∀ p : Fin L_pos, Fin (n_p p)),
      let x_ν := finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        shift candidate (symOf ν) g₀) (rawState a ta (r ν))
      TwoBand.Calibration.Period.Run x_ν.A a.δ ta (G ^ 250)
        (TwoBand.Calibration.Period.input a.δ x_ν.R (fun p d => (p, d)) a.S.M))
    (P : WindowPrice.System K) {P_L : ℕ} {t T_P : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T_P) (hTH : T_P ≤ G ^ 250)
    (hPL : 0 < P_L) (hfac : ∀ p ∈ P_L.primeFactors, p ∣ M * p₀)
    (hdvd : ∀ ν, P_L ∣ D ^ (r ν * tree.denom)) :
    let Word := ∀ p : Fin L_pos, Fin (n_p p)
    let pkt (ν : Word) := finishAt
      (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree) shift candidate (symOf ν) g₀)
      (rawState a ta (r ν))
    let arr := piMarkerState pkt
    let idx := fun (ν : Word) (p : LeafPath tree) (d : Fin a.q) => (ν, p, d)
    let f_mat := fun (_ : Word) => a.S.M
    let rb : TwoBand.Calibration.Period.Original arr.R a.δ ta idx f_mat (G ^ 250) :=
      (family_of_runs run).choose
    let m_pkt := (a.q : ℝ) * I.mass
    let errPer (ν : Word) :=
      totalLoss A k e D₁ D₂ G +
        T_P * (Module.finrank ℚ K : ℝ) * a.width (r ν) * rawSatErr a (r ν) η +
        exp (-G) + (run ν).C.err / m_pkt
    |tensorCost arr idx f_mat rb P (G ^ 300) M_fac P_L T_P (fun _ => t) -
      t * ((Module.finrank ℚ K : ℝ) * ((𝔼 ν : Word, a.width (r ν)) - Real.log (P_L : ℝ)))| ≤
      𝔼 ν : Word, errPer ν := by
  intro Word pkt arr idx f_mat rb m_pkt errPer
  have hrb_spec := (family_of_runs run).choose_spec
  obtain ⟨e_rb, herr_rb, hiso_rb, hout_rb, hread_rb⟩ := hrb_spec
  have hcard_pos : (0 : ℝ) < (Fintype.card Word : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm_pkt_pos : 0 < m_pkt := mul_pos (Nat.cast_pos.mpr a.hq) I.mass_pos
  have hm_pos : 0 < (Fintype.card Word : ℝ) * m_pkt := mul_pos hcard_pos hm_pkt_pos
  -- Step 1: Switch `tensorOutputs M_fac P_L (fun _ => t) T_P` to `fullOutputs P_L t T_P`!
  have hsw_out :
      TwoBand.Calibration.Period.relative rb (TwoBand.Calibration.Period.before arr.R (G ^ 300))
          (TwoBand.Calibration.Period.outputs (tensorOutputs M_fac P_L (fun _ => t) T_P) rb.typed) P.C =
      TwoBand.Calibration.Period.relative rb (TwoBand.Calibration.Period.before arr.R (G ^ 300))
          (TwoBand.Calibration.Period.outputs (fullOutputs P_L t T_P) rb.typed) P.C := by
    refine le_antisymm ?_ ?_
    · refine background_net_mono (TwoBand.Calibration.Period.approx_background rb.C 1) P.C_transfer fun L => ?_
      rw [Test.read_add, Test.read_add, outputs_tensorOutputs_uniform_eq M_fac hdet P_L t T_P rb.typed L]
    · refine background_net_mono (TwoBand.Calibration.Period.approx_background rb.C 1) P.C_transfer fun L => ?_
      rw [Test.read_add, Test.read_add, outputs_tensorOutputs_uniform_eq M_fac hdet P_L t T_P rb.typed L]
  -- Step 2: By independence (`Read.cost_pi` via `e_rb`), `relative rb` splits as the EXACT sum over `ν`!
  have hsplit_rel :
      TwoBand.Calibration.Period.relative rb (TwoBand.Calibration.Period.before arr.R (G ^ 300))
          (TwoBand.Calibration.Period.outputs (fullOutputs P_L t T_P) rb.typed) P.C =
        ∑ ν : Word,
          TwoBand.Calibration.Period.relative (runToUnitFamily (run ν))
            (TwoBand.Calibration.Period.before (pkt ν).R (G ^ 300))
            (TwoBand.Calibration.Period.outputs (fullOutputs (Z := Unit) P_L t T_P)
              (runToUnitFamily (run ν)).typed) P.C := by
    have hpi_lab (L : ScaledModel P.v₀ 0) :
        (((TwoBand.Calibration.Period.before arr.R (G ^ 300)).pull Env.local_fst +
            TwoBand.Calibration.Period.outputs (fullOutputs P_L t T_P) rb.typed).read L ⊔
            rb.C.read L.series 1).cost - (rb.C.read L.series 1).cost =
          ∑ ν : Word,
            ((((TwoBand.Calibration.Period.before (pkt ν).R (G ^ 300)).pull Env.local_fst +
                TwoBand.Calibration.Period.outputs (fullOutputs (Z := Unit) P_L t T_P)
                  (runToUnitFamily (run ν)).typed).read L ⊔
                (run ν).C.read L.series 1).cost - ((run ν).C.read L.series 1).cost) := by
      let φ : arr.X × rb.U ≃ ∀ ν : Word, (pkt ν).X × (run ν).U :=
        { toFun := fun z ν => (z.1 ν, e_rb z.2 ν)
          invFun := fun f => (fun ν => (f ν).1, e_rb.symm fun ν => (f ν).2)
          left_inv := fun z => Prod.ext rfl (e_rb.symm_apply_apply z.2)
          right_inv := fun f => funext fun ν => Prod.ext rfl (congrFun (e_rb.apply_symm_apply _) ν) }
      have hφ_iso : (arr.A.prod rb.E).IsIso (Env.pi fun ν => (pkt ν).A.prod (run ν).E) φ :=
        fun J x y => by
          simp only [arr, piMarkerState, Env.prod, Env.pi, φ]
          constructor
          · rintro ⟨h1, h2⟩ ν
            exact ⟨h1 ν, ((hiso_rb J x.2 y.2).mp h2) ν⟩
          · intro h
            exact ⟨fun ν => (h ν).1, (hiso_rb J x.2 y.2).mpr (fun ν => (h ν).2)⟩
      let R_ν (ν : Word) : Read L.series (fun _ => (pkt ν).A.prod (run ν).E) :=
        ((TwoBand.Calibration.Period.before (pkt ν).R (G ^ 300)).pull Env.local_fst +
          TwoBand.Calibration.Period.outputs (fullOutputs (Z := Unit) P_L t T_P)
            (runToUnitFamily (run ν)).typed).read L ⊔ (run ν).C.read L.series 1
      let C_ν (ν : Word) : Read L.series (fun _ => (pkt ν).A.prod (run ν).E) :=
        (run ν).C.read L.series 1
      have hC_eq : rb.C.read L.series 1 =
          Finset.univ.sup fun ν : Word => (C_ν ν).comap (B := fun _ => arr.A.prod rb.E) (fun _ z => φ z ν) :=
        hread_rb L.series 1
      have hR_eq :
          ((TwoBand.Calibration.Period.before arr.R (G ^ 300)).pull Env.local_fst +
            TwoBand.Calibration.Period.outputs (fullOutputs P_L t T_P) rb.typed).read L ⊔
            rb.C.read L.series 1 =
          Finset.univ.sup fun ν : Word => (R_ν ν).comap (B := fun _ => arr.A.prod rb.E) (fun _ z => φ z ν) := by
        have hloc_ν (ν : Word) : (arr.A.prod rb.E).Local ((pkt ν).A.prod (run ν).E) (fun z => φ z ν) :=
          fun _ _ _ h => (hφ_iso _ _ _).mp h ν
        have hbef_eq : (TwoBand.Calibration.Period.before arr.R (G ^ 300)).read L =
            Finset.univ.sup fun ν : Word =>
              ((TwoBand.Calibration.Period.before (pkt ν).R (G ^ 300)).read L).comap
                (B := fun _ => arr.A) (fun _ x => x ν) :=
          before_piMarkerState_read pkt L (G ^ 300)
        refine Read.ext fun W z hz => ?_
        have hloc_arr (ν : Word) : arr.A.Local (pkt ν).A (fun x => x ν) := fun _ _ _ h => h ν
        have hsees_Rν (ν : Word) :
            W.Sees ((R_ν ν).comap (B := fun _ => arr.A.prod rb.E) (fun _ w => φ w ν)) z ↔
              W.Assigns (fun _ => arr.A.prod rb.E) z ∧
                (((W.Assigns (fun _ => (pkt ν).A.prod (run ν).E) (fun i w => φ (z i w) ν) ∧
                    W.Sees ((TwoBand.Calibration.Period.before (pkt ν).R (G ^ 300)).read L)
                      (fun i w => (φ (z i w) ν).1)) ∧
                  (W.Assigns (fun _ => (pkt ν).A.prod (run ν).E) (fun i w => φ (z i w) ν) ∧
                    ∀ j, W.At (up (fullOutputs (K := K) (Z := Unit) P_L t T_P j).h)
                      (fun i w => (fullOutputs (K := K) (Z := Unit) P_L t T_P j).f
                        ((runToUnitFamily (run ν)).out (φ (z i w) ν))))) ∧
                W.Sees ((run ν).C.read L.series 1) (fun i w => φ (z i w) ν)) := by
          rw [World.sees_comap (.of_forall fun _ => hloc_ν ν)]
          dsimp only [R_ν]
          rw [World.sees_sup, Test.read_add, World.sees_sup, Test.read_pull,
            World.sees_comap (.of_forall fun _ => Env.local_fst),
            TwoBand.Calibration.Period.sees_outputs]
        have hsees_Cν (ν : Word) :
            W.Sees ((C_ν ν).comap (B := fun _ => arr.A.prod rb.E) (fun _ w => φ w ν)) z ↔
              W.Assigns (fun _ => arr.A.prod rb.E) z ∧
                W.Sees ((run ν).C.read L.series 1) (fun i w => φ (z i w) ν) :=
          World.sees_comap (.of_forall fun _ => hloc_ν ν)
        rw [World.sees_sup, Test.read_add, World.sees_sup, Test.read_pull,
          World.sees_comap (.of_forall fun _ => Env.local_fst), hbef_eq,
          World.sees_finset_sup, TwoBand.Calibration.Period.sees_outputs, hC_eq,
          World.sees_finset_sup, World.sees_finset_sup]
        constructor
        · rintro ⟨⟨⟨_, _, hbef⟩, _, hout⟩, _, hch⟩
          refine ⟨hz, fun ν _ => (hsees_Rν ν).mpr ?_⟩
          have hbef_ν := ((World.sees_comap (.of_forall fun _ => hloc_arr ν)).mp
            (hbef ν (Finset.mem_univ ν))).2
          have hch_ν := ((hsees_Cν ν).mp (hch ν (Finset.mem_univ ν))).2
          refine ⟨hz, ⟨⟨⟨hch_ν.assigns, hbef_ν⟩, hch_ν.assigns, ?_⟩, hch_ν⟩⟩
          rintro (⟨⟨⟩, k_q⟩ | ⟨⟨⟩, k_q⟩)
          · exact (hout (.inl (ν, k_q))).congr (.of_forall fun i => funext fun w => by
              change rb.out (z i w) (ν, k_q) = ((run ν).y (φ (z i w) ν)).coeff k_q
              exact hout_rb (z i w) ν k_q)
          · exact (hout (.inr (ν, k_q))).congr (.of_forall fun i => funext fun w => by
              change modO P_L (rb.out (z i w) (ν, k_q)) = modO P_L (((run ν).y (φ (z i w) ν)).coeff k_q)
              exact congrArg (modO P_L) (hout_rb (z i w) ν k_q))
        · rintro ⟨_, hall⟩
          have hall' (ν : Word) := ((hsees_Rν ν).mp (hall ν (Finset.mem_univ ν))).2
          refine ⟨⟨⟨hz, (World.assigns_prod.mp hz).1, fun ν _ =>
              (World.sees_comap (.of_forall fun _ => hloc_arr ν)).mpr
                ⟨(World.assigns_prod.mp hz).1, (hall' ν).1.1.2⟩⟩,
            hz, ?_⟩, hz, fun ν _ => (hsees_Cν ν).mpr ⟨hz, (hall' ν).2⟩⟩
          rintro (⟨ν, k_q⟩ | ⟨ν, k_q⟩)
          · exact ((hall' ν).1.2.2 (.inl ((), k_q))).congr
              (.of_forall fun i => funext fun w => (hout_rb (z i w) ν k_q).symm)
          · exact ((hall' ν).1.2.2 (.inr ((), k_q))).congr
              (.of_forall fun i => funext fun w => congrArg (modO P_L) (hout_rb (z i w) ν k_q).symm)
      rw [hR_eq, hC_eq, cost_sup_comap_iso_pi L.series φ hφ_iso R_ν,
        cost_sup_comap_iso_pi L.series φ hφ_iso C_ν, ← Finset.sum_sub_distrib]
    -- Transfer the exact labwise identity to `P.C` via `Background.net_close` + `P.C_transfer`!
    let m_all : Test K (arr.A.prod rb.E) :=
      (TwoBand.Calibration.Period.before arr.R (G ^ 300)).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (fullOutputs P_L t T_P) rb.typed
    let m_ν (ν : Word) : Test K ((pkt ν).A.prod (run ν).E) :=
      (TwoBand.Calibration.Period.before (pkt ν).R (G ^ 300)).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (fullOutputs (Z := Unit) P_L t T_P)
          (runToUnitFamily (run ν)).typed
    refine le_antisymm ?_ ?_
    · apply le_of_forall_pos_le_add
      intro δ_e hδ_e
      have hε_pos : 0 < δ_e / (2 * ((Fintype.card Word : ℝ) + 1)) := by positivity
      obtain ⟨a_all, ha_all⟩ := TwoBand.Calibration.Period.approx_background (K := K) rb.C 1 _ hε_pos
      choose a_ν ha_ν using fun ν : Word =>
        TwoBand.Calibration.Period.approx_background (K := K) (run ν).C 1 _ hε_pos
      have htr : P.C.cost (m_all + a_all) - P.C.cost a_all ≤
          (∑ ν : Word, (P.C.cost (m_ν ν + a_ν ν) - P.C.cost (a_ν ν))) +
            ((Fintype.card Word : ℝ) + 1) * (δ_e / (2 * ((Fintype.card Word : ℝ) + 1))) := by
        transfer_price P.C_transfer
        intro L
        have h1 := abs_le.mp (TwoBand.Calibration.Period.Background.net_close L.testPrice_at ha_all m_all)
        have h2 (ν : Word) :=
          abs_le.mp (TwoBand.Calibration.Period.Background.net_close L.testPrice_at (ha_ν ν) (m_ν ν))
        have hnet_eq : (TwoBand.Calibration.Period.background rb.C 1).net L.testPrice m_all =
            ∑ ν : Word, (TwoBand.Calibration.Period.background (run ν).C 1).net L.testPrice (m_ν ν) := by
          apply (Asymptotic.const_inj (u := L.U)).mp
          rw [map_sum, TwoBand.Calibration.Period.Background.const_net
            (TwoBand.Calibration.Period.approx_background rb.C 1)]
          simp_rw [TwoBand.Calibration.Period.Background.const_net
            (TwoBand.Calibration.Period.approx_background (run _).C 1)]
          exact hpi_lab L
        have hsum_bd :
            ∑ ν : Word, (TwoBand.Calibration.Period.background (run ν).C 1).net L.testPrice (m_ν ν) ≤
              ∑ ν : Word, ((L.testPrice.cost (m_ν ν + a_ν ν) - L.testPrice.cost (a_ν ν)) +
                δ_e / (2 * ((Fintype.card Word : ℝ) + 1))) :=
          Finset.sum_le_sum fun ν _ => by linarith [(h2 ν).2]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_bd
        linarith [h1.1, hnet_eq, hsum_bd]
      have h1C := abs_le.mp (TwoBand.Calibration.Period.Background.net_close P.C_transfer ha_all m_all)
      have h2C (ν : Word) :=
        abs_le.mp (TwoBand.Calibration.Period.Background.net_close P.C_transfer (ha_ν ν) (m_ν ν))
      have hsumC :
          ∑ ν : Word, (P.C.cost (m_ν ν + a_ν ν) - P.C.cost (a_ν ν)) ≤
            ∑ ν : Word, ((TwoBand.Calibration.Period.background (run ν).C 1).net P.C (m_ν ν) +
              δ_e / (2 * ((Fintype.card Word : ℝ) + 1))) :=
        Finset.sum_le_sum fun ν _ => by linarith [(h2C ν).1]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsumC
      have hcancel :
          2 * (((Fintype.card Word : ℝ) + 1) * (δ_e / (2 * ((Fintype.card Word : ℝ) + 1)))) = δ_e := by
        field_simp [(by positivity : (Fintype.card Word : ℝ) + 1 ≠ 0)]
      change (TwoBand.Calibration.Period.background rb.C 1).net P.C m_all ≤
        (∑ ν : Word, (TwoBand.Calibration.Period.background (run ν).C 1).net P.C (m_ν ν)) + δ_e
      linarith [h1C.2, htr, hsumC, hcancel]
    · apply le_of_forall_pos_le_add
      intro δ_e hδ_e
      have hε_pos : 0 < δ_e / (2 * ((Fintype.card Word : ℝ) + 1)) := by positivity
      obtain ⟨a_all, ha_all⟩ := TwoBand.Calibration.Period.approx_background (K := K) rb.C 1 _ hε_pos
      choose a_ν ha_ν using fun ν : Word =>
        TwoBand.Calibration.Period.approx_background (K := K) (run ν).C 1 _ hε_pos
      have htr : (∑ ν : Word, (P.C.cost (m_ν ν + a_ν ν) - P.C.cost (a_ν ν))) ≤
          P.C.cost (m_all + a_all) - P.C.cost a_all +
            ((Fintype.card Word : ℝ) + 1) * (δ_e / (2 * ((Fintype.card Word : ℝ) + 1))) := by
        transfer_price P.C_transfer
        intro L
        have h1 := abs_le.mp (TwoBand.Calibration.Period.Background.net_close L.testPrice_at ha_all m_all)
        have h2 (ν : Word) :=
          abs_le.mp (TwoBand.Calibration.Period.Background.net_close L.testPrice_at (ha_ν ν) (m_ν ν))
        have hnet_eq : (TwoBand.Calibration.Period.background rb.C 1).net L.testPrice m_all =
            ∑ ν : Word, (TwoBand.Calibration.Period.background (run ν).C 1).net L.testPrice (m_ν ν) := by
          apply (Asymptotic.const_inj (u := L.U)).mp
          rw [map_sum, TwoBand.Calibration.Period.Background.const_net
            (TwoBand.Calibration.Period.approx_background rb.C 1)]
          simp_rw [TwoBand.Calibration.Period.Background.const_net
            (TwoBand.Calibration.Period.approx_background (run _).C 1)]
          exact hpi_lab L
        have hsum_bd :
            ∑ ν : Word, (L.testPrice.cost (m_ν ν + a_ν ν) - L.testPrice.cost (a_ν ν)) ≤
              ∑ ν : Word, ((TwoBand.Calibration.Period.background (run ν).C 1).net L.testPrice (m_ν ν) +
                δ_e / (2 * ((Fintype.card Word : ℝ) + 1))) :=
          Finset.sum_le_sum fun ν _ => by linarith [(h2 ν).1]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_bd
        linarith [h1.2, hnet_eq, hsum_bd]
      have h1C := abs_le.mp (TwoBand.Calibration.Period.Background.net_close P.C_transfer ha_all m_all)
      have h2C (ν : Word) :=
        abs_le.mp (TwoBand.Calibration.Period.Background.net_close P.C_transfer (ha_ν ν) (m_ν ν))
      have hsumC :
          ∑ ν : Word, (TwoBand.Calibration.Period.background (run ν).C 1).net P.C (m_ν ν) ≤
            ∑ ν : Word, ((P.C.cost (m_ν ν + a_ν ν) - P.C.cost (a_ν ν)) +
              δ_e / (2 * ((Fintype.card Word : ℝ) + 1))) :=
        Finset.sum_le_sum fun ν _ => by linarith [(h2C ν).2]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsumC
      have hcancel :
          2 * (((Fintype.card Word : ℝ) + 1) * (δ_e / (2 * ((Fintype.card Word : ℝ) + 1)))) = δ_e := by
        field_simp [(by positivity : (Fintype.card Word : ℝ) + 1 ≠ 0)]
      change (∑ ν : Word, (TwoBand.Calibration.Period.background (run ν).C 1).net P.C (m_ν ν)) ≤
        (TwoBand.Calibration.Period.background rb.C 1).net P.C m_all + δ_e
      linarith [h1C.1, htr, hsumC, hcancel]
  -- Step 3: For each single packet `ν`, compare `runToUnitFamily (run ν)` with `lem_C4_full_quantitative` via `normalized_shadow_swap`!
  have hper_pkt (ν : Word) :
      |((TwoBand.Calibration.Period.relative (runToUnitFamily (run ν))
            (TwoBand.Calibration.Period.before (pkt ν).R (G ^ 300))
            (TwoBand.Calibration.Period.outputs (fullOutputs (Z := Unit) P_L t T_P)
              (runToUnitFamily (run ν)).typed) P.C -
          TwoBand.Calibration.Period.budget (pkt ν).R (G ^ 300)) / m_pkt -
          (Module.finrank ℚ K : ℝ) * Real.log (P_L : ℝ) * T_P) -
        t * ((Module.finrank ℚ K : ℝ) * (a.width (r ν) - Real.log (P_L : ℝ)))| ≤ errPer ν := by
    -- Build `MarkerStateEquiv` between `rawBatch a ta (fun _ : Unit => r ν)` and `rawState a ta (r ν)`!
    let eRaw : (rawBatch a ta (fun _ : Unit => r ν)).X ≃ (rawState a ta (r ν)).X :=
      Equiv.funUnique Unit (rawState a ta (r ν)).X
    have heRaw_iso : (rawBatch a ta (fun _ : Unit => r ν)).A.IsIso (rawState a ta (r ν)).A eRaw :=
      fun J x y => by
        change (∀ u : Unit, (rawState a ta (r ν)).A.rel J (x u) (y u)) ↔
          (rawState a ta (r ν)).A.rel J (x ()) (y ())
        exact ⟨fun h => h (), fun h u => by cases u; exact h⟩
    have hE_raw : MarkerStateEquiv
        (finishAt (subprogram U (fun y : Unit × LeafPath tree × Fin a.q => y.2.1)
          shift candidate (symOf ν) g₀) (rawBatch a ta (fun _ : Unit => r ν)))
        (piMarkerState (fun _ : Unit => pkt ν)) := by
      -- Induct on `g₀` using `subprogram_succ` + `finishAt_append_singleton` + `piMarkerState_endAt_equiv`!
      have hgen (m_g : ℕ) (hm_g : m_g ≤ L) :
          MarkerStateEquiv
            (finishAt (subprogram U (fun y : Unit × LeafPath tree × Fin a.q => y.2.1)
              shift candidate (symOf ν) m_g) (rawBatch a ta (fun _ : Unit => r ν)))
            (piMarkerState (fun _ : Unit => finishAt
              (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
                shift candidate (symOf ν) m_g) (rawState a ta (r ν)))) := by
        induction m_g with
        | zero =>
          exact ⟨Equiv.refl _, fun _ _ _ => Iff.rfl, fun _ => rfl, fun _ => Equiv.refl _,
            fun _ _ => rfl, fun _ _ => rfl⟩
        | succ m_g ih =>
          have hlt : m_g < L := hm_g
          rw [subprogram_succ U _ shift candidate (symOf ν) hlt, finishAt_append_singleton]
          have hstep_single :
              finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
                shift candidate (symOf ν) (m_g + 1)) (rawState a ta (r ν)) =
              (atLevel U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
                shift candidate (symOf ν) (levelOf L ⟨m_g, hlt⟩)).endAt
                (finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
                  shift candidate (symOf ν) m_g) (rawState a ta (r ν))) := by
            rw [subprogram_succ U _ shift candidate (symOf ν) hlt, finishAt_append_singleton]
          let r_s := atLevel U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
            shift candidate (symOf ν) (levelOf L ⟨m_g, hlt⟩)
          let r_p : CorrectedRoute U (Unit × LeafPath tree × Fin a.q) := liftPiRoute (Z := Unit) r_s
          have hr_eq : atLevel U (fun y : Unit × LeafPath tree × Fin a.q => y.2.1)
              shift candidate (symOf ν) (levelOf L ⟨m_g, hlt⟩) = r_p := rfl
          rw [hr_eq]
          suffices hsuff : MarkerStateEquiv
              (r_p.endAt (finishAt (subprogram U (fun y : Unit × LeafPath tree × Fin a.q => y.2.1)
                shift candidate (symOf ν) m_g) (rawBatch a ta (fun _ : Unit => r ν))))
              (piMarkerState fun _ : Unit => r_s.endAt
                (finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
                  shift candidate (symOf ν) m_g) (rawState a ta (r ν)))) by
            exact (congrArg (fun (s : TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin a.q)) =>
              piMarkerState (fun _ : Unit => s)) hstep_single).symm ▸ hsuff
          -- Transport `r_p.endAt` across `ih hlt.le` then compose with `piMarkerState_endAt_equiv`!
          have htrans_endAt :
              ∀ {Y' : Type} [Fintype Y'] (rc : CorrectedRoute U Y')
                {s₁ s₂ : TwoBand.Calibration.Period.MarkerState K Y'} (E : MarkerStateEquiv s₁ s₂),
                MarkerStateEquiv (rc.endAt s₁) (rc.endAt s₂) := by
            intro Y' _ rc s₁ s₂ E
            have hst : ∀ (cur₁ cur₂ : TwoBand.Calibration.Period.MarkerState K Y')
                (Ec : MarkerStateEquiv cur₁ cur₂) (o : Option (RunKey (LeafPath tree × Fin e) k e)),
                MarkerStateEquiv (Route.advance (rc.prepare o cur₁)) (Route.advance (rc.prepare o cur₂)) := by
              intro cur₁ cur₂ Ec o
              have hdig (y : Y') : ((rc.prepare o cur₁).R y).Digit = ((rc.prepare o cur₂).R y).Digit := by
                cases o <;> rfl
              let eqv : (Route.advance (rc.prepare o cur₁)).X ≃ (Route.advance (rc.prepare o cur₂)).X :=
                { toFun := fun (w : cur₁.X × TwoBand.Calibration.Period.Digits (rc.prepare o cur₁).R) =>
                    (Ec.equiv w.1, fun y => cast (hdig y) (w.2 y))
                  invFun := fun (w : cur₂.X × TwoBand.Calibration.Period.Digits (rc.prepare o cur₂).R) =>
                    (Ec.equiv.symm w.1, fun y => cast (hdig y).symm (w.2 y))
                  left_inv := fun (w : cur₁.X × TwoBand.Calibration.Period.Digits (rc.prepare o cur₁).R) =>
                    Prod.ext (Ec.equiv.symm_apply_apply w.1) (funext fun y => by simp only [cast_cast, cast_eq])
                  right_inv := fun (w : cur₂.X × TwoBand.Calibration.Period.Digits (rc.prepare o cur₂).R) =>
                    Prod.ext (Ec.equiv.apply_symm_apply w.1) (funext fun y => by simp only [cast_cast, cast_eq]) }
              have hI (y : Y') : ((rc.prepare o cur₁).R y).I = ((rc.prepare o cur₂).R y).I := by
                cases o <;> exact Ec.sector y
              let hocc (y : Y') : ((rc.prepare o cur₁).R y).Occurrence ≃ ((rc.prepare o cur₂).R y).Occurrence :=
                match o with
                | none => Equiv.sumCongr (Ec.oldEquiv y) (Equiv.refl _)
                | some _ => Equiv.sumCongr (Ec.oldEquiv y) (Equiv.refl _)
              let oldEq (y : Y') :
                  Fin ((Route.advance (rc.prepare o cur₁)).R y).n ≃
                    Fin ((Route.advance (rc.prepare o cur₂)).R y).n :=
                ((Fintype.equivFin _).symm.trans (hocc y)).trans (Fintype.equivFin _)
              refine ⟨eqv, fun I' (x y : cur₁.X × TwoBand.Calibration.Period.Digits (rc.prepare o cur₁).R) => ?_,
                hI, oldEq, fun y i => ?_, fun y (w : cur₁.X × TwoBand.Calibration.Period.Digits (rc.prepare o cur₁).R) => ?_⟩
              · change (cur₁.A.prod (TwoBand.Calibration.Period.tags (rc.prepare o cur₁).R)).rel I' x y ↔
                  (cur₂.A.prod (TwoBand.Calibration.Period.tags (rc.prepare o cur₂).R)).rel I' (eqv x) (eqv y)
                simp only [Env.prod, TwoBand.Calibration.Period.tags, Env.atom]
                constructor
                · rintro ⟨h1, h2⟩
                  refine ⟨(Ec.isIso I' x.1 y.1).mp h1, fun y' hy' => ?_⟩
                  exact congrArg (cast (hdig y')) (h2 y' ((hI y').symm ▸ hy'))
                · rintro ⟨h1, h2⟩
                  refine ⟨(Ec.isIso I' x.1 y.1).mpr h1, fun y' hy' => ?_⟩
                  have hc := congrArg (cast (hdig y').symm) (h2 y' ((hI y') ▸ hy'))
                  change cast (hdig y').symm (cast (hdig y') (x.2 y')) =
                    cast (hdig y').symm (cast (hdig y') (y.2 y')) at hc
                  simpa only [cast_cast, cast_eq] using hc
              · change ((rc.prepare o cur₁).R y).markerAt ((Fintype.equivFin _).symm i) =
                  ((rc.prepare o cur₂).R y).markerAt ((Fintype.equivFin _).symm
                    ((Fintype.equivFin _) (hocc y ((Fintype.equivFin _).symm i))))
                rw [Equiv.symm_apply_apply]
                cases o with
                | none => cases ((Fintype.equivFin _).symm i) with
                  | inl a => exact Ec.old_eq y a
                  | inr _ => rfl
                | some _ => cases ((Fintype.equivFin _).symm i) with
                  | inl a => exact Ec.old_eq y a
                  | inr _ => rfl
              · have hsig := Ec.signal y w.1
                cases o with
                | none =>
                  change ((rc.prepare none cur₂).R y).c * (cur₂.R y).z (Ec.equiv w.1) +
                      ((rc.prepare none cur₂).R y).rep (w.2 y) =
                    ((rc.prepare none cur₁).R y).c * (cur₁.R y).z w.1 +
                      ((rc.prepare none cur₁).R y).rep (w.2 y)
                  rw [hsig]; rfl
                | some _ =>
                  change ((rc.prepare (some _) cur₂).R y).c * (cur₂.R y).z (Ec.equiv w.1) +
                      ((rc.prepare (some _) cur₂).R y).rep (w.2 y) =
                    ((rc.prepare (some _) cur₁).R y).c * (cur₁.R y).z w.1 +
                      ((rc.prepare (some _) cur₁).R y).rep (w.2 y)
                  rw [hsig]; rfl
            have hres : ∀ (xs : List (RunKey (LeafPath tree × Fin e) k e))
                (cur₁ cur₂ : TwoBand.Calibration.Period.MarkerState K Y'),
                MarkerStateEquiv cur₁ cur₂ →
                MarkerStateEquiv (rc.result xs cur₁) (rc.result xs cur₂) := by
              intro xs
              induction xs with
              | nil => intro cur₁ cur₂ Ec; exact hst cur₁ cur₂ Ec none
              | cons rk xs ihxs => intro cur₁ cur₂ Ec; exact ihxs _ _ (hst cur₁ cur₂ Ec (some rk))
            have Er := hres rc.order s₁ s₂ E
            refine ⟨Er.equiv, Er.isIso, Er.sector, Er.oldEquiv, Er.old_eq,
              fun y (w : (rc.result rc.order s₁).X) => ?_⟩
            apply mul_left_cancel₀ (rc.scale_ne y)
            have h1 := TwoBand.Calibration.Period.divideSignals_eq (rc.result rc.order s₁).R
              rc.scale (rc.divisible s₁) y w
            have h2 := TwoBand.Calibration.Period.divideSignals_eq (rc.result rc.order s₂).R
              rc.scale (rc.divisible s₂) y (Er.equiv w)
            change rc.scale y * TwoBand.Calibration.Period.divideSignals (rc.result rc.order s₂).R
                rc.scale (rc.divisible s₂) y (Er.equiv w) =
              rc.scale y * TwoBand.Calibration.Period.divideSignals (rc.result rc.order s₁).R
                rc.scale (rc.divisible s₁) y w
            rw [← h1, ← h2]
            exact Er.signal y w
          have E1 := htrans_endAt r_p (ih hlt.le)
          have E2 := piMarkerState_endAt_equiv (Z := Unit) r_s
            (fun _ => finishAt (subprogram U Prod.fst shift candidate (symOf ν) m_g) (rawState a ta (r ν)))
          exact ⟨E1.equiv.trans E2.equiv, fun I' x y => (E1.isIso I' x y).trans (E2.isIso I' _ _),
            fun y => (E1.sector y).trans (E2.sector y),
            fun y => (E1.oldEquiv y).trans (E2.oldEquiv y),
            fun y i => (E1.old_eq y i).trans (E2.old_eq y _),
            fun y x => (E2.signal y (E1.equiv x)).trans (E1.signal y x)⟩
      exact hgen g₀ hg₀
    -- Call `lem_C4_full_quantitative` on `Z := Unit`!
    obtain ⟨rb_u, hrb_u_err, hcal_u⟩ := lem_C4_full_quantitative hPB hε hM hbad_M hp₀ hbad_p₀ hR_p₀
      a ta (Z := Unit) (fun _ => r ν) (fun _ => hr ν) shift hshift candidate (symOf ν) g₀ hg₀
    have hcal_ν := hcal_u P ht0 htT hTH hPL hfac (fun _ => hdvd ν)
    -- Compare `(run ν).toFamily` (on `pkt ν`) with `rb_u` (on `finishAt ... (rawBatch Unit)`) via `E_raw` + `Equiv.funUnique`!
    have hE_unit : MarkerStateEquiv (piMarkerState (fun _ : Unit => pkt ν))
        ⟨(pkt ν).X, (pkt ν).A, fun y : Unit × LeafPath tree × Fin a.q => (pkt ν).R y.2⟩ :=
      ⟨Equiv.funUnique Unit (pkt ν).X,
        fun J x y => ⟨fun h => h (), fun h u => by cases u; exact h⟩,
        fun _ => rfl, fun _ => Equiv.refl _, fun _ _ => rfl, fun _ _ => rfl⟩
    let E_tot : MarkerStateEquiv
        (finishAt (subprogram U (fun y : Unit × LeafPath tree × Fin a.q => y.2.1)
          shift candidate (symOf ν) g₀) (rawBatch a ta (fun _ : Unit => r ν)))
        ⟨(pkt ν).X, (pkt ν).A, fun y : Unit × LeafPath tree × Fin a.q => (pkt ν).R y.2⟩ :=
      ⟨hE_raw.equiv.trans hE_unit.equiv,
        fun I' x y => (hE_raw.isIso I' x y).trans (hE_unit.isIso I' _ _),
        fun y => (hE_raw.sector y).trans (hE_unit.sector y),
        fun y => (hE_raw.oldEquiv y).trans (hE_unit.oldEquiv y),
        fun y i => (hE_raw.old_eq y i).trans (hE_unit.old_eq y _),
        fun y x => (hE_unit.signal y (hE_raw.equiv x)).trans (hE_raw.signal y x)⟩
    have hH250 : (0 : ℝ) ≤ G ^ 250 := pow_nonneg (by rw [← hPB.gap]; exact Nat.cast_nonneg _) 250
    have hswap := normalized_congr_equiv (T := G ^ 300) (m := m_pkt) hH250 hm_pkt_pos E_tot
      (fun (j : Unit) p d => (j, p, d)) (fun _ => a.S.M) rb_u (runToUnitFamily (run ν)) P
      (fullOutputs (Z := Unit) P_L t T_P) (fun i => fullOutputs_height P_L htT hTH i)
    have hm_u : (Fintype.card Unit : ℝ) * (a.q : ℝ) * I.mass = m_pkt := by simp [m_pkt]
    rw [hm_u] at hcal_ν hrb_u_err
    have hbud_u :
        TwoBand.Calibration.Period.budget (fun y : Unit × LeafPath tree × Fin a.q => (pkt ν).R y.2) (G ^ 300) =
          TwoBand.Calibration.Period.budget (pkt ν).R (G ^ 300) := by
      unfold TwoBand.Calibration.Period.budget
      exact Fintype.sum_equiv (Equiv.uniqueProd _ _) _ _ (fun _ => rfl)
    have hbef_u :
        TwoBand.Calibration.Period.before (fun y : Unit × LeafPath tree × Fin a.q => (pkt ν).R y.2) (G ^ 300) =
          TwoBand.Calibration.Period.before (pkt ν).R (G ^ 300) := by
      unfold TwoBand.Calibration.Period.before
      exact Fintype.sum_equiv (Equiv.uniqueProd _ _) _ _ (fun _ => rfl)
    have hnorm_u_eq :
        TwoBand.Calibration.Period.normalized
            (fun y : Unit × LeafPath tree × Fin a.q => (pkt ν).R y.2) a.δ ta
            (fun (j : Unit) p d => (j, p, d)) (fun _ => a.S.M) (runToUnitFamily (run ν)) P (G ^ 300) m_pkt
            (fullOutputs (Z := Unit) P_L t T_P) =
          (TwoBand.Calibration.Period.relative (runToUnitFamily (run ν))
            (TwoBand.Calibration.Period.before (pkt ν).R (G ^ 300))
            (TwoBand.Calibration.Period.outputs (fullOutputs (Z := Unit) P_L t T_P)
              (runToUnitFamily (run ν)).typed) P.C -
          TwoBand.Calibration.Period.budget (pkt ν).R (G ^ 300)) / m_pkt := by
      unfold TwoBand.Calibration.Period.normalized
      rw [hbud_u, hbef_u]
      rfl
    rw [hnorm_u_eq] at hswap
    have hrb_u_div : rb_u.C.err / m_pkt ≤ exp (-G) / 2 := by
      refine (div_le_div_of_nonneg_right hrb_u_err hm_pkt_pos.le).trans_eq ?_
      field_simp [hm_pkt_pos.ne']
    have hrun_err_eq : (runToUnitFamily (run ν)).C.err = (run ν).C.err := rfl
    rw [hrun_err_eq, add_div] at hswap
    simp only [Fintype.card_unique, Nat.cast_one, Finset.univ_unique, Finset.sum_singleton,
      div_one] at hcal_ν
    have hsat_nn : 0 ≤ T_P * (Module.finrank ℚ K : ℝ) * a.width (r ν) * rawSatErr a (r ν) η :=
      mul_nonneg (mul_nonneg (mul_nonneg (ht0.trans htT) (Nat.cast_nonneg _)) (raw_width_nonneg a (r ν)))
        (rawSatErr_nonneg a (r ν) ta.η_pos.le)
    have hloss_nn : 0 ≤ totalLoss A k e D₁ D₂ G := by
      unfold totalLoss maxSteps TwoBand.Calibration.Period.loss roundingError
      have hG_nn : 0 ≤ G := by rw [← hPB.gap]; exact Nat.cast_nonneg _
      positivity
    rw [abs_le] at hswap ⊢
    dsimp only [errPer]
    constructor <;> linarith [hcal_ν.1, hcal_ν.2, hswap.1, hswap.2, hrb_u_div, hsat_nn, hloss_nn]
  -- Step 4: Average `hper_pkt` over `ν : Word`!
  have hrew :
      tensorCost arr idx f_mat rb P (G ^ 300) M_fac P_L T_P (fun _ => t) -
        t * ((Module.finrank ℚ K : ℝ) * ((𝔼 ν : Word, a.width (r ν)) - Real.log (P_L : ℝ))) =
      𝔼 ν : Word,
        (((TwoBand.Calibration.Period.relative (runToUnitFamily (run ν))
            (TwoBand.Calibration.Period.before (pkt ν).R (G ^ 300))
            (TwoBand.Calibration.Period.outputs (fullOutputs (Z := Unit) P_L t T_P)
              (runToUnitFamily (run ν)).typed) P.C -
          TwoBand.Calibration.Period.budget (pkt ν).R (G ^ 300)) / m_pkt -
          (Module.finrank ℚ K : ℝ) * Real.log (P_L : ℝ) * T_P) -
        t * ((Module.finrank ℚ K : ℝ) * (a.width (r ν) - Real.log (P_L : ℝ)))) := by
    unfold tensorCost TwoBand.Calibration.Period.normalized
    rw [hsw_out, hsplit_rel, budget_piMarkerState]
    simp_rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
    have hmul_m : (Fintype.card Word : ℝ) * (a.q : ℝ) * I.mass = (Fintype.card Word : ℝ) * m_pkt := by
      dsimp only [m_pkt]; ring
    rw [hmul_m]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_pos.ne', hm_pkt_pos.ne']
  rw [hrew]
  calc |𝔼 ν : Word, _|
      ≤ 𝔼 ν : Word, |_| := by
        rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.card_univ,
          abs_div, abs_of_pos hcard_pos]
        exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hcard_pos.le
    _ ≤ 𝔼 ν : Word, errPer ν := Finset.expect_le_expect fun ν _ => hper_pkt ν

end SweepBuildingBlocks

/-! ## Section 3B-2 · Multi-Row Tensor Sweep (`lem:C5-sweep`) -/

section TensorSweepLemma

variable {K : Type} [Field K] [NumberField K]

/-- Sub-band generalization of `lem_C1_marker_finished_primed`: if every marked leaf carries a
marker on a band `D_big p` CONTAINING `enlargeBand ε (D.scale (p.share * freq v κ m))`, then any
`𝓞 K`-linear combination over `s` supplies the jet on `D`! -/
theorem lem_C1_marker_finished_primed_of_le [Profiles] {Y Z : Type} [Fintype Y] [Fintype Z]
    {tree : GateTree} {D_step : ℕ} {η : ℝ} {I : Sector}
    (a : TreeAlphabet K tree D_step) (ta : TreeAngle tree η I)
    {H : ℝ} (x' : TwoBand.Calibration.Period.MarkerState K Y) (idx : Z → LeafPath tree → Fin a.q → Y)
    (hsec : ∀ j p d, (x'.R (idx j p d)).I = ta.leafSec p)
    (rb : TwoBand.Calibration.Period.Original x'.R a.δ ta idx (fun _ => a.S.M) H)
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} [L.WindowLaws]
    {P : Prism v.resPrime K} {b : Budget v.resPrime} {T : Frame L.series P b}
    (hReady : Ready T) {m : ℕ} (hm : m ≤ b.shifts) (τ : Gal(K/ℚ))
    (W : World L.series) (z : W.Val (fun _ => x'.X × rb.U))
    {T_top : ℝ} (hsee_bef : W.Sees ((TwoBand.Calibration.Period.before x'.R T_top).read L) (fun i w => (z i w).1))
    (hsee_ch : W.Sees (rb.C.read L.series 1) z)
    (s : Finset Z) (c : Z → 𝓞 K) (marked : LeafPath tree → Bool)
    (hord : 2 * (∑ p : LeafPath tree, if marked p then 1 else 0) ≤ b.n)
    (D : Band) {ε : ℝ} (hε_tree : 2 * (tree.height : ℝ) * η ≤ ε)
    (hT0 : 0 ≤ T_top) (hTH : T_top / 3 ^ tree.height ≤ H) (hen : D.hi * T_top ≤ b.energy)
    (D_big : LeafPath tree → Band)
    (hsub : ∀ p, marked p = true →
      enlargeBand ε (le_trans (by have := ta.η_pos; positivity) hε_tree)
        (D.scale (p.share * freq v κ m)
          (mul_pos (by unfold LeafPath.share; positivity) (freq_pos hReady.pos))) ≤ D_big p)
    (hmk : ∀ j ∈ s, ∀ p, marked p = true → ∀ d : Fin a.q,
      RowHasMarker (x'.R (idx j p d)) ⟨(runAut τ⁻¹).toRingHom, D_big p⟩)
    (k : Fin a.q) :
    W.Has (T.jet I (m, emb v τ) (∑ p : LeafPath tree, if marked p then 1 else 0)
      (Strip.rect b D (T_top / 3 ^ tree.height))).raw
      (T.push W (fun i w => ∑ j ∈ s, c j * rb.out (z i w) (j, k))) := by
  have hη_pos : 0 < η := ta.η_pos
  have hη_small : η ≤ 1 / 10 := ta.η_small
  refine lem_C1_marker_primed T s c (fun j i w k' => rb.out (z i w) (j, k')) (fun j hj => ?_) k
  let f_prof (p : LeafPath tree) : ℝ → ℝ := Profile.rise 0 T_top (D_big p : Set ℝ)
  have hch_j := (rb.projects j).2 L.series 1 W z hsee_ch
  exact lem_C1_marker
    (TwoBand.Calibration.Period.input_typed a.δ x'.R (idx j) a.S.M ta (hsec j))
    (rb.packet j).realizes hReady hm τ zero_le_one W
    (fun i w => ((z i w).1, rb.proj j (z i w).2)) hch_j
    hη_pos hη_small marked hord D hε_tree hT0 (by simpa only [one_mul] using hTH) hen
    f_prof
    (fun p _ => (D_big p).window_up 0 T_top)
    (fun p hp r hr => by
      dsimp only [f_prof, Profile.rise]
      have hr' : r ∈ (D_big p : Set ℝ) := hsub p hp hr
      rw [ite_eq_left hr']
      exact le_max_right _ _)
    (fun p hp k_q => by
      have hrad : Profile.Radial 0 (f_prof p) := ((D_big p).window_up 0 T_top).toRadial
      have hterm (d : Fin a.q) :
          L.RealizesProfile W (.full (ta.leafSec p)) (f_prof p)
            ((runAut τ⁻¹ (a.S.M p k_q d)) •
              fun i w => runAut τ⁻¹ ((x'.R (idx j p d)).z (z i w).1)) := by
        have hr0 := realizesProfile_of_before_marker L x' hsee_bef (hmk j hj p hp d)
        rw [hsec j p d] at hr0
        exact hr0.smul hrad (runAut τ⁻¹ (a.S.M p k_q d))
      have hsum := ScaledModel.RealizesProfile.sum (s := Finset.univ) (fun d _ => hterm d)
      refine hsum.congr (.of_forall fun i => funext fun w => ?_)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, TwoBand.Calibration.Period.input,
        Matrix.mulVec, dotProduct]
      change ∑ d : Fin a.q, (runAut τ⁻¹) (a.S.M p k_q d) *
          (runAut τ⁻¹) ((x'.R (idx j p d)).z (z i w).1) =
        τ⁻¹ • ∑ d : Fin a.q, a.S.M p k_q d * (x'.R (idx j p d)).z (z i w).1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      change (runAut τ⁻¹) (a.S.M p k_q d) * (runAut τ⁻¹) ((x'.R (idx j p d)).z (z i w).1) =
        (runAut τ⁻¹) (a.S.M p k_q d * (x'.R (idx j p d)).z (z i w).1)
      rw [map_mul])

lemma block_le_block_of_le {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {p : Nat.Primes} {b : Budget p} {P : Prism p K}
    (T : Frame L P b) (I : Sector) (m : ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) (g : Strip b) :
    T.block I m j₁ g ≤ T.block I m j₂ g :=
  T.C.star_anti (T.stable_F I g) (pow_dvd_pow _ (Nat.sub_le_sub_left h b.n))

lemma strip_rect_cool {p : Nat.Primes} {b : Budget p} (D : Band) {a h : ℝ}
    (ha : 0 ≤ a) (hah : a ≤ h) (he : D.hi * h ≤ b.energy) :
    (Strip.rect b D h).cool a = Strip.rect b D (h - a) := by
  have hh : 0 ≤ h := ha.trans hah
  have hsub : 0 ≤ h - a := sub_nonneg.mpr hah
  have he' : D.hi * (h - a) ≤ b.energy :=
    (mul_le_mul_of_nonneg_left (by linarith) D.hi_pos.le).trans he
  have hf1 := Strip.rect_flat hh he
  have hf2 := Strip.rect_flat hsub he'
  refine Strip.ext_pos fun r hr => ?_
  rw [Strip.cool_apply _ ha, hf1.2 r hr, hf2.2 r hr]
  by_cases hD : r ∈ D
  · rw [D.up_of_mem _ _ hD, D.up_of_mem _ _ hD, max_eq_right hh, max_eq_right hsub]
  · rw [D.up_of_notMem _ _ hD, D.up_of_notMem _ _ hD, zero_sub, max_eq_left (by linarith)]

lemma strip_rect_cool_area {p : Nat.Primes} {b : Budget p} (D : Band) {a h : ℝ}
    (ha : 0 ≤ a) (hah : a ≤ h) (he : D.hi * h ≤ b.energy) :
    ((Strip.rect b D h).cool a).area = (h - a) * D.len := by
  rw [strip_rect_cool D ha hah he]
  have hsub : 0 ≤ h - a := sub_nonneg.mpr hah
  have he' : D.hi * (h - a) ≤ b.energy :=
    (mul_le_mul_of_nonneg_left (by linarith) D.hi_pos.le).trans he
  rw [(Strip.rect_flat hsub he').area, mul_comm]

lemma strip_area_finset_sup_disjoint {p : Nat.Primes} {b : Budget p}
    {α : Type*} (S : Finset α) (f : α → Strip b)
    (hdisj : (S : Set α).Pairwise fun i j => Disjoint (f i) (f j)) :
    (S.sup f).area = ∑ i ∈ S, (f i).area := by
  induction S using Finset.cons_induction with
  | empty => simp [Strip.area]
  | cons a s has ih =>
    rw [Finset.sup_cons, Finset.sum_cons]
    have hdisj_s : (s : Set α).Pairwise fun i j => Disjoint (f i) (f j) :=
      hdisj.mono (by intro x hx; exact Finset.mem_cons_of_mem hx)
    have hdisj_as : Disjoint (f a) (s.sup f) := by
      rw [Strip.disjoint_iff]
      intro r
      by_cases ha0 : f a r = 0
      · exact Or.inl ha0
      · right
        have hmem : ∀ i ∈ s, f i r = 0 := fun i hi => by
          have hne : a ≠ i := fun h => has (h ▸ hi)
          have hdi := (Strip.disjoint_iff.mp
            (hdisj (Finset.mem_cons_self a s) (Finset.mem_cons_of_mem hi) hne)) r
          exact hdi.resolve_left ha0
        have hsup0 : ∀ (t : Finset α), (∀ i ∈ t, f i r = 0) → (t.sup f) r = 0 := by
          intro t ht
          induction t using Finset.cons_induction with
          | empty => rw [Finset.sup_empty]; rfl
          | cons b t' hbt ih' =>
            rw [Finset.sup_cons]
            change max (f b r) ((t'.sup f) r) = 0
            rw [ht b (Finset.mem_cons_self b t'), ih' (fun i hi => ht i (Finset.mem_cons_of_mem hi)),
              max_self]
        exact hsup0 s hmem
    rw [Strip.area_sup hdisj_as, ih hdisj_s]

/-- Intersection of two overlapping bands `B₁, B₂`. -/
def bandInter (B₁ B₂ : Band) (h : max B₁.lo B₂.lo < min B₁.hi B₂.hi) : Band where
  lo := max B₁.lo B₂.lo
  hi := min B₁.hi B₂.hi
  pos := lt_of_lt_of_le B₁.pos (le_max_left _ _)
  lt := h

lemma bandInter_le_left (B₁ B₂ : Band) (h : max B₁.lo B₂.lo < min B₁.hi B₂.hi) :
    bandInter B₁ B₂ h ≤ B₁ :=
  Band.le_iff.mpr ⟨le_max_left _ _, min_le_left _ _⟩

lemma bandInter_le_right (B₁ B₂ : Band) (h : max B₁.lo B₂.lo < min B₁.hi B₂.hi) :
    bandInter B₁ B₂ h ≤ B₂ :=
  Band.le_iff.mpr ⟨le_max_right _ _, min_le_right _ _⟩

/-- Optional pulled-back intersection of a sub-band `B_sub` with a `PeriodPiece` `c`. -/
def bandPieceSub {p : Nat.Primes} {l₀ : ℝ} {hl₀ : 0 < l₀} (B_sub : Band)
    (c : PeriodPiece p l₀ hl₀) : Option Band :=
  let hp_pow : 0 < (p.val : ℝ) ^ c.shift := pow_pos (one_pos.trans (prime_gt p)) _
  let D_img := c.band.scale ((p.val : ℝ) ^ c.shift) hp_pow
  if h : max B_sub.lo D_img.lo < min B_sub.hi D_img.hi then
    some ((bandInter B_sub D_img h).scale ((p.val : ℝ) ^ c.shift)⁻¹ (inv_pos.mpr hp_pow))
  else none

lemma bandPieceSub_le_piece {p : Nat.Primes} {l₀ : ℝ} {hl₀ : 0 < l₀} (B_sub : Band)
    (c : PeriodPiece p l₀ hl₀) {D : Band} (hD : bandPieceSub B_sub c = some D) :
    D ≤ c.band := by
  unfold bandPieceSub at hD
  dsimp only at hD
  split_ifs at hD with h
  have hEq : D = (bandInter B_sub (c.band.scale ((p.val : ℝ) ^ c.shift)
      (pow_pos (one_pos.trans (prime_gt p)) _)) h).scale ((p.val : ℝ) ^ c.shift)⁻¹
      (inv_pos.mpr (pow_pos (one_pos.trans (prime_gt p)) _)) :=
    (Option.some.inj hD).symm
  rw [hEq, Band.le_iff]
  have hp_pos : (0 : ℝ) < (p.val : ℝ) ^ c.shift := pow_pos (one_pos.trans (prime_gt p)) _
  simp only [Band.lo_scale, Band.hi_scale, bandInter]
  constructor
  · rw [inv_mul_eq_div, le_div_iff₀ hp_pos, mul_comm]; exact le_max_right _ _
  · rw [inv_mul_eq_div, div_le_iff₀ hp_pos, mul_comm]; exact min_le_right _ _

lemma bandPieceSub_scale_le {p : Nat.Primes} {l₀ : ℝ} {hl₀ : 0 < l₀} (B_sub : Band)
    (c : PeriodPiece p l₀ hl₀) {D : Band} (hD : bandPieceSub B_sub c = some D) :
    D.scale ((p.val : ℝ) ^ c.shift) (pow_pos (one_pos.trans (prime_gt p)) _) ≤ B_sub := by
  unfold bandPieceSub at hD
  dsimp only at hD
  split_ifs at hD with h
  have hEq : D = (bandInter B_sub (c.band.scale ((p.val : ℝ) ^ c.shift)
      (pow_pos (one_pos.trans (prime_gt p)) _)) h).scale ((p.val : ℝ) ^ c.shift)⁻¹
      (inv_pos.mpr (pow_pos (one_pos.trans (prime_gt p)) _)) :=
    (Option.some.inj hD).symm
  rw [hEq, Band.le_iff]
  have hp_pos : (0 : ℝ) < (p.val : ℝ) ^ c.shift := pow_pos (one_pos.trans (prime_gt p)) _
  simp only [Band.lo_scale, Band.hi_scale, bandInter]
  rw [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul,
    ← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
  exact ⟨le_max_left _ _, min_le_left _ _⟩

lemma bandPieceSub_disjoint {p : Nat.Primes} {l₀ : ℝ} {hl₀ : 0 < l₀}
    {B₁ B₂ : Band} (hdisj : Disjoint (B₁ : Set ℝ) (B₂ : Set ℝ))
    (c : PeriodPiece p l₀ hl₀) {D₁ D₂ : Band}
    (hD₁ : bandPieceSub B₁ c = some D₁) (hD₂ : bandPieceSub B₂ c = some D₂) :
    Disjoint (D₁ : Set ℝ) (D₂ : Set ℝ) := by
  have hp_pos : (0 : ℝ) < (p.val : ℝ) ^ c.shift := pow_pos (one_pos.trans (prime_gt p)) _
  have h1 := bandPieceSub_scale_le B₁ c hD₁
  have h2 := bandPieceSub_scale_le B₂ c hD₂
  rw [Set.disjoint_left]
  intro r hr1 hr2
  have hm1 : (p.val : ℝ) ^ c.shift * r ∈ B₁ :=
    h1 ((Band.mem_scale ..).mpr (by rw [mul_div_cancel_left₀ _ hp_pos.ne']; exact hr1))
  have hm2 : (p.val : ℝ) ^ c.shift * r ∈ B₂ :=
    h2 ((Band.mem_scale ..).mpr (by rw [mul_div_cancel_left₀ _ hp_pos.ne']; exact hr2))
  exact Set.disjoint_left.mp hdisj hm1 hm2

private lemma bandPieceSub_len_of_scale {p : Nat.Primes} {l₀ : ℝ} {hl₀ : 0 < l₀}
    (B_sub B_img : Band) (c : PeriodPiece p l₀ hl₀)
    (himg : c.band.scale ((p.val : ℝ) ^ c.shift) (pow_pos (one_pos.trans (prime_gt p)) _) = B_img) :
    (bandPieceSub B_sub c).elim 0 Band.len =
      if max B_sub.lo B_img.lo < min B_sub.hi B_img.hi then
        log (min B_sub.hi B_img.hi) - log (max B_sub.lo B_img.lo)
      else 0 := by
  unfold bandPieceSub
  dsimp only
  simp only [himg]
  split_ifs with h
  · rw [Option.elim_some, Band.len_scale, Band.len_eq]; rfl
  · rfl

/-- Covering refinement of `split_band_into_period`: in addition to disjointness, shift bound,
and inclusion into `B`, the pieces also partition EVERY sub-band `B_sub ≤ B` cleanly via
`bandPieceSub`, preserving total log-length `B_sub.len`! -/
lemma split_band_into_period_cover (p : Nat.Primes) {l₀ : ℝ} (hl₀ : 0 < l₀) (B : Band)
    (hlo : l₀ ≤ B.lo) (hlen : B.hi < (p.val : ℝ) * B.lo) :
    ∃ (pieces : Finset (PeriodPiece p l₀ hl₀)),
      (∀ c ∈ pieces, c.band.scale ((p.val : ℝ) ^ c.shift) (pow_pos (one_pos.trans (prime_gt p)) _) ≤ B) ∧
      (∀ c ∈ pieces, (c.shift : ℝ) * log (p.val : ℝ) ≤ log (B.hi / l₀)) ∧
      (pieces : Set (PeriodPiece p l₀ hl₀)).Pairwise
        (fun c₁ c₂ => Disjoint (c₁.band : Set ℝ) (c₂.band : Set ℝ)) ∧
      (∀ B_sub : Band, B_sub ≤ B →
        ∑ c ∈ pieces, (bandPieceSub B_sub c).elim 0 Band.len = B_sub.len) := by
  have hp1 : (1 : ℝ) < p.val := prime_gt p
  have hp_pos : (0 : ℝ) < p.val := one_pos.trans hp1
  have hlogp : 0 < log (p.val : ℝ) := log_prime_pos p
  have hratio_ge : 1 ≤ B.lo / l₀ := (one_le_div hl₀).mpr hlo
  have hlog_nn : 0 ≤ log (B.lo / l₀) / log (p.val : ℝ) := div_nonneg (log_nonneg hratio_ge) hlogp.le
  let m : ℕ := ⌊log (B.lo / l₀) / log (p.val : ℝ)⌋₊
  have hm_le : (m : ℝ) * log (p.val : ℝ) ≤ log (B.lo / l₀) :=
    (le_div_iff₀ hlogp).mp (Nat.floor_le hlog_nn)
  have hm_lt : log (B.lo / l₀) < ((m : ℝ) + 1) * log (p.val : ℝ) :=
    (div_lt_iff₀ hlogp).mp (Nat.lt_floor_add_one _)
  have hpm_pos : (0 : ℝ) < (p.val : ℝ) ^ m := pow_pos hp_pos m
  have hpm1_pos : (0 : ℝ) < (p.val : ℝ) ^ (m + 1) := pow_pos hp_pos (m + 1)
  have hpow_le : (p.val : ℝ) ^ m * l₀ ≤ B.lo := by
    have h1 : (p.val : ℝ) ^ m ≤ B.lo / l₀ := by
      rw [← exp_log (div_pos B.pos hl₀), ← exp_log hpm_pos, Real.log_pow]
      exact exp_le_exp.mpr hm_le
    exact (le_div_iff₀ hl₀).mp h1
  have hlo_lt : B.lo < (p.val : ℝ) ^ (m + 1) * l₀ := by
    have h1 : B.lo / l₀ < (p.val : ℝ) ^ (m + 1) := by
      rw [← exp_log (div_pos B.pos hl₀), ← exp_log hpm1_pos, Real.log_pow, Nat.cast_add, Nat.cast_one]
      exact exp_lt_exp.mpr hm_lt
    exact (div_lt_iff₀ hl₀).mp h1
  let mid : ℝ := (p.val : ℝ) ^ (m + 1) * l₀
  have hmid_pos : 0 < mid := mul_pos hpm1_pos hl₀
  by_cases hfit : B.hi ≤ mid
  · let D₁ : Band := B.scale ((p.val : ℝ) ^ m)⁻¹ (inv_pos.mpr hpm_pos)
    have hD1_sub : D₁ ≤ Strip.period p l₀ hl₀ := by
      rw [Band.le_iff]; simp only [D₁, Strip.period, Band.lo_scale, Band.hi_scale]
      constructor
      · rw [inv_mul_eq_div, le_div_iff₀ hpm_pos]; linarith
      · rw [inv_mul_eq_div, div_le_iff₀ hpm_pos]
        calc B.hi ≤ (p.val : ℝ) ^ (m + 1) * l₀ := hfit
          _ = (p.val : ℝ) * l₀ * (p.val : ℝ) ^ m := by rw [pow_succ]; ring
    let c₁ : PeriodPiece p l₀ hl₀ := ⟨D₁, m, hD1_sub⟩
    have hc1_img : c₁.band.scale ((p.val : ℝ) ^ c₁.shift) hpm_pos = B := by
      apply Band.ext <;> simp only [c₁, D₁, Band.lo_scale, Band.hi_scale] <;>
        rw [← mul_assoc, mul_inv_cancel₀ hpm_pos.ne', one_mul]
    refine ⟨{c₁}, ?_, ?_, by simp, ?_⟩
    · intro c hc; rw [Finset.mem_singleton.mp hc, hc1_img]
    · intro c hc; rw [Finset.mem_singleton.mp hc]
      exact hm_le.trans (log_le_log (div_pos B.pos hl₀) (div_le_div_of_nonneg_right B.lt.le hl₀.le))
    · intro B_sub hsub
      rw [Finset.sum_singleton, bandPieceSub_len_of_scale B_sub B c₁ hc1_img]
      have hle := Band.le_iff.mp hsub
      have hmax : max B_sub.lo B.lo = B_sub.lo := max_eq_left hle.1
      have hmin : min B_sub.hi B.hi = B_sub.hi := min_eq_left hle.2
      rw [hmax, hmin, ite_eq_left B_sub.lt, Band.len_eq]
  · push Not at hfit
    let B₁ : Band := ⟨B.lo, mid, B.pos, hlo_lt⟩
    let B₂ : Band := ⟨mid, B.hi, hmid_pos, hfit⟩
    let D₁ : Band := B₁.scale ((p.val : ℝ) ^ m)⁻¹ (inv_pos.mpr hpm_pos)
    let D₂ : Band := B₂.scale ((p.val : ℝ) ^ (m + 1))⁻¹ (inv_pos.mpr hpm1_pos)
    have hD1_sub : D₁ ≤ Strip.period p l₀ hl₀ := by
      rw [Band.le_iff]; simp only [D₁, B₁, Strip.period, Band.lo_scale, Band.hi_scale, mid]
      constructor
      · rw [inv_mul_eq_div, le_div_iff₀ hpm_pos]; linarith
      · rw [inv_mul_eq_div, div_le_iff₀ hpm_pos, pow_succ]; linarith
    have hD2_sub : D₂ ≤ Strip.period p l₀ hl₀ := by
      rw [Band.le_iff]; simp only [D₂, B₂, Strip.period, Band.lo_scale, Band.hi_scale, mid]
      constructor
      · rw [← mul_assoc, inv_mul_cancel₀ hpm1_pos.ne', one_mul]
      · rw [inv_mul_eq_div, div_le_iff₀ hpm1_pos]
        calc B.hi ≤ (p.val : ℝ) * B.lo := hlen.le
          _ ≤ (p.val : ℝ) * ((p.val : ℝ) ^ (m + 1) * l₀) := mul_le_mul_of_nonneg_left hlo_lt.le hp_pos.le
          _ = (p.val : ℝ) * l₀ * (p.val : ℝ) ^ (m + 1) := by ring
    have hD2_lt_D1 : D₂.hi < D₁.lo := by
      simp only [D₁, D₂, B₁, B₂, Band.lo_scale, Band.hi_scale]
      rw [inv_mul_eq_div, inv_mul_eq_div, div_lt_div_iff₀ hpm1_pos hpm_pos, pow_succ]
      have := mul_lt_mul_of_pos_right hlen hpm_pos
      linarith
    have hdisj12 : Disjoint (D₁ : Set ℝ) (D₂ : Set ℝ) := by
      rw [Set.disjoint_left]; intro r hr1 hr2; linarith [hr1.1, hr2.2]
    let c₁ : PeriodPiece p l₀ hl₀ := ⟨D₁, m, hD1_sub⟩
    let c₂ : PeriodPiece p l₀ hl₀ := ⟨D₂, m + 1, hD2_sub⟩
    have hne12 : c₁ ≠ c₂ := fun h => by
      have hsh : c₁.shift = c₂.shift := congrArg PeriodPiece.shift h
      dsimp only [c₁, c₂] at hsh; omega
    have hc1_img : c₁.band.scale ((p.val : ℝ) ^ c₁.shift) hpm_pos = B₁ := by
      apply Band.ext <;> simp only [c₁, D₁, Band.lo_scale, Band.hi_scale] <;>
        rw [← mul_assoc, mul_inv_cancel₀ hpm_pos.ne', one_mul]
    have hc2_img : c₂.band.scale ((p.val : ℝ) ^ c₂.shift) hpm1_pos = B₂ := by
      apply Band.ext <;> simp only [c₂, D₂, Band.lo_scale, Band.hi_scale] <;>
        rw [← mul_assoc, mul_inv_cancel₀ hpm1_pos.ne', one_mul]
    have hm1_le : ((m + 1 : ℕ) : ℝ) * log (p.val : ℝ) ≤ log (B.hi / l₀) := by
      rw [← Real.log_pow]
      exact log_le_log hpm1_pos ((le_div_iff₀ hl₀).mpr hfit.le)
    refine ⟨{c₁, c₂}, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc2
      · rw [hc1_img, Band.le_iff]; exact ⟨le_rfl, hfit.le⟩
      · rw [Finset.mem_singleton.mp hc2, hc2_img, Band.le_iff]; exact ⟨hlo_lt.le, le_rfl⟩
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc2
      · exact hm_le.trans (log_le_log (div_pos B.pos hl₀) (div_le_div_of_nonneg_right B.lt.le hl₀.le))
      · rw [Finset.mem_singleton.mp hc2]; exact hm1_le
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hdisj12
      · exact hdisj12.symm
      · exact (hxy rfl).elim
    · intro B_sub hsub
      rw [Finset.sum_pair hne12, bandPieceSub_len_of_scale B_sub B₁ c₁ hc1_img,
        bandPieceSub_len_of_scale B_sub B₂ c₂ hc2_img]
      have hle := Band.le_iff.mp hsub
      change (if max B_sub.lo B.lo < min B_sub.hi mid then
          log (min B_sub.hi mid) - log (max B_sub.lo B.lo) else 0) +
        (if max B_sub.lo mid < min B_sub.hi B.hi then
          log (min B_sub.hi B.hi) - log (max B_sub.lo mid) else 0) = B_sub.len
      have hmax1 : max B_sub.lo B.lo = B_sub.lo := max_eq_left hle.1
      have hmin2 : min B_sub.hi B.hi = B_sub.hi := min_eq_left hle.2
      rw [hmax1, hmin2, Band.len_eq]
      by_cases h1 : B_sub.hi ≤ mid
      · have hmin1 : min B_sub.hi mid = B_sub.hi := min_eq_left h1
        have hcond2 : ¬ max B_sub.lo mid < B_sub.hi := by
          push Not; exact le_trans h1 (le_max_right _ _)
        rw [hmin1, ite_eq_left B_sub.lt, ite_eq_right hcond2, add_zero]
      · push Not at h1
        by_cases h2 : mid ≤ B_sub.lo
        · have hmax2 : max B_sub.lo mid = B_sub.lo := max_eq_left h2
          have hcond1 : ¬ B_sub.lo < min B_sub.hi mid := by
            push Not; exact (min_le_right _ _).trans h2
          rw [hmax2, ite_eq_right hcond1, ite_eq_left B_sub.lt, zero_add]
        · push Not at h2
          have hmin1 : min B_sub.hi mid = mid := min_eq_right h1.le
          have hmax2 : max B_sub.lo mid = mid := max_eq_right h2.le
          rw [hmin1, hmax2, ite_eq_left h2, ite_eq_left h1]
          ring

/-- Slot envelope band `[exp (U.Z.t s) / κ, exp (U.Z.t s + W) / κ]` for any `s : Schedule.Slot`. -/
def envBand {F : Type} [Fintype F] {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ}
    {bad : Finset ℕ} {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    {κ : ℝ} (hκ : 0 < κ) (hW : 0 < W) (s : Schedule.Slot U.Z.P e L J) : Band :=
  ⟨exp (U.Z.t s) / κ, exp (U.Z.t s + W) / κ,
    div_pos (exp_pos _) hκ,
    div_lt_div_of_pos_right (exp_lt_exp.mpr (by linarith)) hκ⟩

/-- Simultaneous period-splitting of ALL slot envelope bands of `U.Z` into pairwise disjoint
`PeriodPiece`s inside `Strip.period p_s l₀ hl₀`, with a `κ`-independent shift bound! -/
theorem slot_envelope_pieces {F : Type} [Fintype F] [Nonempty F]
    {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (hL_pos : 0 < L) (hJ_pos : 0 < J) (hW : 0 < W)
    (hW_lt : W < Real.log ((U.Z.p none).v.resPrime.val : ℝ))
    {κ : ℝ} (hκ : 0 < κ) :
    let p_s := (U.Z.p none).v.resPrime
    let l₀ : ℝ := (Finset.univ : Finset (Schedule.Slot U.Z.P e L J)).inf'
      (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hL_pos⟩, .inl ⟨0, hJ_pos⟩)⟩)
      (fun s => (envBand U hκ hW s).lo)
    have hl₀ : 0 < l₀ :=
      (Finset.lt_inf'_iff _).mpr fun s _ => (envBand U hκ hW s).pos
    ∃ (pieces : Schedule.Slot U.Z.P e L J → Finset (PeriodPiece p_s l₀ hl₀)),
      (∀ s, ∀ c ∈ pieces s,
        c.band.scale ((p_s.val : ℝ) ^ c.shift) (pow_pos (one_pos.trans (prime_gt p_s)) _) ≤
          envBand U hκ hW s) ∧
      (∀ s, ∀ c ∈ pieces s,
        (c.shift : ℝ) * log (p_s.val : ℝ) ≤
          roundBound k (slotsNeeded A k e L J) u₀ v₀ τ W G + W) ∧
      (∀ s, ∀ B_sub : Band, B_sub ≤ envBand U hκ hW s →
        ∑ c ∈ pieces s, (bandPieceSub B_sub c).elim 0 Band.len = B_sub.len) ∧
      (∀ s₁ s₂, ∀ c₁ ∈ pieces s₁, ∀ c₂ ∈ pieces s₂,
        (s₁ ≠ s₂ ∨ c₁ ≠ c₂) → Disjoint (c₁.band : Set ℝ) (c₂.band : Set ℝ)) := by
  intro p_s l₀ hl₀
  have hlp_eq : (U.Z.p none).weight = log (p_s.val : ℝ) := rfl
  have hslot_lo (s : Schedule.Slot U.Z.P e L J) : l₀ ≤ (envBand U hκ hW s).lo :=
    Finset.inf'_le (fun s => (envBand U hκ hW s).lo) (Finset.mem_univ s)
  have hslot_len (s : Schedule.Slot U.Z.P e L J) :
      (envBand U hκ hW s).hi < (p_s.val : ℝ) * (envBand U hκ hW s).lo := by
    simp only [envBand]
    rw [mul_div_assoc', div_lt_div_iff_of_pos_right hκ, exp_add, mul_comm (exp (U.Z.t s))]
    have hp_pos : (0 : ℝ) < p_s.val := one_pos.trans (prime_gt p_s)
    exact mul_lt_mul_of_pos_right (by rw [← exp_log hp_pos]; exact exp_lt_exp.mpr hW_lt) (exp_pos _)
  choose pieces hsub hsh hdisj_in hcov using fun s =>
    split_band_into_period_cover p_s hl₀ (envBand U hκ hW s) (hslot_lo s) (hslot_len s)
  refine ⟨pieces, hsub, ?_, hcov, ?_⟩
  · intro s c hc
    have h1 := hsh s c hc
    have hl₀_ge : 1 / κ ≤ l₀ :=
      (Finset.le_inf'_iff _ _).mpr fun s' _ =>
        div_le_div_of_nonneg_right (one_le_exp (U.Z.placed.slots.pos s').le) hκ.le
    have hratio : (envBand U hκ hW s).hi / l₀ ≤
        exp (roundBound k (slotsNeeded A k e L J) u₀ v₀ τ W G + W) := by
      have hhi_le : (envBand U hκ hW s).hi ≤
          exp (roundBound k (slotsNeeded A k e L J) u₀ v₀ τ W G + W) / κ := by
        simp only [envBand]
        exact div_le_div_of_nonneg_right
          (exp_le_exp.mpr (by linarith [U.Z.placed.slots.upper s])) hκ.le
      calc (envBand U hκ hW s).hi / l₀
          ≤ (exp (roundBound k (slotsNeeded A k e L J) u₀ v₀ τ W G + W) / κ) / (1 / κ) :=
            div_le_div₀ (by positivity) hhi_le (div_pos one_pos hκ) hl₀_ge
        _ = exp (roundBound k (slotsNeeded A k e L J) u₀ v₀ τ W G + W) := by
            field_simp [hκ.ne']
    exact h1.trans ((log_le_log (div_pos (envBand U hκ hW s).hi_pos hl₀) hratio).trans_eq
      (log_exp _))
  · intro s₁ s₂ c₁ hc₁ c₂ hc₂ hne
    rcases eq_or_ne s₁ s₂ with rfl | hs_ne
    · exact hdisj_in s₁ hc₁ hc₂ (hne.resolve_left (not_not.mpr rfl))
    · refine periodPieces_disjoint_of_mod_log p_s hl₀ ?_ (hsub s₁ c₁ hc₁) (hsub s₂ c₂ hc₂)
      intro r₁ hr₁ r₂ hr₂ z heq
      have hr1_lo : U.Z.t s₁ - log κ ≤ log r₁ := by
        have h := log_le_log (div_pos (exp_pos _) hκ) hr₁.1
        rwa [log_div (exp_pos _).ne' hκ.ne', log_exp] at h
      have hr1_hi : log r₁ ≤ U.Z.t s₁ + W - log κ := by
        have h := log_le_log (lt_of_lt_of_le (div_pos (exp_pos _) hκ) hr₁.1) hr₁.2.le
        change log r₁ ≤ log (exp (U.Z.t s₁ + W) / κ) at h
        rwa [log_div (exp_pos _).ne' hκ.ne', log_exp] at h
      have hr2_lo : U.Z.t s₂ - log κ ≤ log r₂ := by
        have h := log_le_log (div_pos (exp_pos _) hκ) hr₂.1
        rwa [log_div (exp_pos _).ne' hκ.ne', log_exp] at h
      have hr2_hi : log r₂ ≤ U.Z.t s₂ + W - log κ := by
        have h := log_le_log (lt_of_lt_of_le (div_pos (exp_pos _) hκ) hr₂.1) hr₂.2.le
        change log r₂ ≤ log (exp (U.Z.t s₂ + W) / κ) at h
        rwa [log_div (exp_pos _).ne' hκ.ne', log_exp] at h
      let x : ℝ := log r₁ + log κ - U.Z.t s₁
      let y : ℝ := log r₂ + log κ - U.Z.t s₂
      have hinj := U.Z.placed.slots.inj s₁ s₂ x y z
        (by dsimp [x]; linarith) (by dsimp [x]; linarith)
        (by dsimp [y]; linarith) (by dsimp [y]; linarith)
        (by
          change U.Z.t s₁ + x - (U.Z.t s₂ + y) = (z : ℝ) * (U.Z.p none).weight
          rw [hlp_eq]; dsimp [x, y]; linarith)
      exact hs_ne hinj.1

/-- **Exact width + nominal length conservation (`§7.5` L10690–10697)**:
for a word `ν : ∀ p : Fin L, Fin (n_p p)`, the raw width `a.width (r ν)` plus the total built
nominal length divided by `e` equals `W₀ + Λ / e + ∑_p log (factorScale ... (ν p))` EXACTLY! -/
theorem subNominalLength_sum_eq
    {ι_s : Type*} [Fintype ι_s] {k e L J M R D : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ}
    {bad : Finset ℕ} {tree : GateTree} {σ : Fin e ≃ Gal(K/ℚ)}
    (slots : ι_s → MarkingSlot K tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (U : CorrectedAssembly (patternOfSlots σ slots) k L J bad (fun a => runAut (σ a.2)) σ
      M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (he_eq : e = Module.finrank ℚ K)
    (a : TreeAlphabet K tree D)
    (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ)
    (ord : ∀ p : Fin L, Fin (n_p p) ≃ (𝒜 p).Letter)
    (r₀ Δ_n : ℕ) (hΔ : Δ_n * L ≤ r₀) (g₀ : ℕ) (hg₀ : g₀ ≤ L)
    (ν : ∀ p : Fin L, Fin (n_p p)) :
    let symOf : Fin L → Fin (k + 1) :=
      fun l => (𝒜 (levelOf L l)).sym (ord (levelOf L l) (ν (levelOf L l)))
    let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card
    let W₀ : ℝ := a.width r₀
    let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
    let Λ : ℝ := (g₀ : ℝ) * ∑ p : LeafPath tree, oneLevelFillerLength U p
    a.width r_ν + (∑ p : LeafPath tree, subNominalLength U symOf g₀ hg₀ p) / (e : ℝ) =
      W₀ + Λ / (e : ℝ) +
        ∑ p : Fin L, Real.log (factorScale slots (𝒜 p) (ord p) (decide (p.val < g₀)) D₀ (ν p)) := by
  intro symOf r_ν W₀ D₀ Λ
  have he_ne : (e : ℝ) ≠ 0 := by rw [he_eq]; exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hcard_le : (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card ≤ L := by
    calc _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_filter_le _ _
      _ = L := Fintype.card_fin L
  have hsub_le : Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card ≤ r₀ :=
    (Nat.mul_le_mul_left Δ_n hcard_le).trans hΔ
  have hwidth_eq : a.width r_ν =
      W₀ - D₀ * ((Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card : ℝ) := by
    dsimp only [W₀, D₀, r_ν]
    unfold TreeAlphabet.width
    have hmul_sub : (r₀ - Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card) *
        tree.denom = r₀ * tree.denom -
        (Δ_n * tree.denom) * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card := by
      rw [Nat.sub_mul]; congr 1; ring
    rw [hmul_sub, Nat.cast_sub (by
      calc (Δ_n * tree.denom) * _ = (Δ_n * _) * tree.denom := by ring
        _ ≤ r₀ * tree.denom := Nat.mul_le_mul_right _ hsub_le)]
    push_cast; ring
  have hnom_eq :
      (∑ p : LeafPath tree, subNominalLength U symOf g₀ hg₀ p) =
        Λ + ∑ i : Fin g₀, letterPatternLen slots (𝒜 ⟨i.val, lt_of_lt_of_le i.isLt hg₀⟩)
          (ord ⟨i.val, lt_of_lt_of_le i.isLt hg₀⟩ (ν ⟨i.val, lt_of_lt_of_le i.isLt hg₀⟩)) := by
    unfold subNominalLength Λ
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    let p_pos : Fin L := ⟨i.val, lt_of_lt_of_le i.isLt hg₀⟩
    have hsym_eq : symOf (levelOf L p_pos) = (𝒜 p_pos).sym (ord p_pos (ν p_pos)) := by
      dsimp only [symOf]; rw [levelOf_involutive]
    rw [hsym_eq]
    unfold letterPatternLen
    by_cases hpos : 0 < ((𝒜 p_pos).sym (ord p_pos (ν p_pos))).val
    · rw [dite_eq_left hpos]
      have hsucc : ((𝒜 p_pos).sym (ord p_pos (ν p_pos))).val =
          (((𝒜 p_pos).sym (ord p_pos (ν p_pos))).val - 1) + 1 := by omega
      let idx_k : Fin k := ⟨((𝒜 p_pos).sym (ord p_pos (ν p_pos))).val - 1, by omega⟩
      have hval : ((𝒜 p_pos).sym (ord p_pos (ν p_pos))).val = idx_k.val + 1 := hsucc
      conv_lhs => rw [hval]
      exact patternOfSlots_sum_len σ slots hdisj idx_k
    · rw [dite_eq_right hpos]
      have hz : ((𝒜 p_pos).sym (ord p_pos (ν p_pos))).val = 0 := by omega
      rw [hz]
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun j_e _ => ?_
      rw [patternOfSlots_zero, Finset.sum_empty]
  have hlog_sum :
      ∑ p : Fin L, Real.log (factorScale slots (𝒜 p) (ord p) (decide (p.val < g₀)) D₀ (ν p)) =
        -D₀ * ((Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card : ℝ) +
          (∑ i : Fin g₀, letterPatternLen slots (𝒜 ⟨i.val, lt_of_lt_of_le i.isLt hg₀⟩)
            (ord ⟨i.val, lt_of_lt_of_le i.isLt hg₀⟩ (ν ⟨i.val, lt_of_lt_of_le i.isLt hg₀⟩))) / (e : ℝ) := by
    have hterm (p : Fin L) :
        Real.log (factorScale slots (𝒜 p) (ord p) (decide (p.val < g₀)) D₀ (ν p)) =
          (if (𝒜 p).isRes (ord p (ν p)) = true then -D₀ else 0) +
          (if p.val < g₀ then letterPatternLen slots (𝒜 p) (ord p (ν p)) / (e : ℝ) else 0) := by
      unfold factorScale
      by_cases hres : (𝒜 p).isRes (ord p (ν p)) = true
      · have hsym0 : (𝒜 p).sym (ord p (ν p)) = 0 := (𝒜 p).res_sym _ hres
        have hpat0 : letterPatternLen slots (𝒜 p) (ord p (ν p)) = 0 := by
          unfold letterPatternLen; simp [hsym0]
        simp [hres, hpat0, Real.log_exp]
      · rw [ite_eq_right hres, ite_eq_right hres, zero_add]
        by_cases hlt : p.val < g₀
        · rw [ite_eq_left hlt]
          have hdec : decide (p.val < g₀) = true := decide_eq_true hlt
          by_cases hpos : 0 < ((𝒜 p).sym (ord p (ν p))).val
          · simp only [hdec, hpos, and_self, ↓reduceIte, Real.log_exp, ← he_eq]
          · simp only [hdec, hpos, and_false, ↓reduceIte, Real.log_one]
            unfold letterPatternLen; rw [dite_eq_right hpos, zero_div]
        · rw [ite_eq_right hlt]
          have hdec : decide (p.val < g₀) = false := decide_eq_false hlt
          simp [hdec, Real.log_one]
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · rw [← Finset.sum_filter, Finset.sum_div]
      refine (Finset.sum_nbij (fun i : Fin g₀ => (⟨i.val, lt_of_lt_of_le i.isLt hg₀⟩ : Fin L))
        ?_ ?_ ?_ ?_).symm
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro p hp
        have hlt := (Finset.mem_filter.mp hp).2
        exact ⟨⟨p.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro i _; rfl
  rw [hwidth_eq, hnom_eq, add_div, hlog_sum]
  ring

/-- Monotonicity of `Period.before` in the top height `T`: seeing `before R T₂` implies seeing
`before R T₁` for any `0 ≤ T₁ ≤ T₂`. -/
lemma before_read_mono [Profiles] {Y : Type} [Fintype Y]
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (R : Y → TwoBand.Calibration.Period.Row K X A)
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) [L.WindowLaws]
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT : T₁ ≤ T₂) :
    (TwoBand.Calibration.Period.before R T₁).read L ≤
      (TwoBand.Calibration.Period.before R T₂).read L := by
  refine Read.le_iff.mpr fun W x hx => ?_
  unfold TwoBand.Calibration.Period.before TwoBand.Calibration.Period.Row.original
    TwoBand.Calibration.Period.stack at hx ⊢
  rw [Test.read_sum, World.sees_finset_sup] at hx ⊢
  refine ⟨hx.1, fun y _ => ?_⟩
  have hy := hx.2 y (Finset.mem_univ y)
  rw [Test.read_sum, World.sees_finset_sup] at hy ⊢
  refine ⟨hy.1, fun z _ => ?_⟩
  have hz := TwoBand.Calibration.Period.sees.mp (hy.2 z (Finset.mem_univ z))
  refine TwoBand.Calibration.Period.sees.mpr ⟨hz.1, ?_⟩
  have hT₂ : 0 ≤ T₂ := hT₁.trans hT
  refine hz.2.mono (((R y).old z).D.window_up 0 T₂).toRadial (((R y).old z).D.window_up 0 T₁).toRadial ?_
  intro r _
  unfold Profile.rise
  split_ifs with hr
  · exact max_le_max_left 0 hT
  · exact le_rfl

/-- An additional jet supply on an unused candidate slot of `U.Z` (`§7.5` L10588–10594, `§7.6` L11594–11601). -/
structure ExtraJetItem {F : Type} [Fintype F]
    {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (tree : GateTree) (g₀ : ℕ) (hg₀ : g₀ ≤ L) (candidate : Fin L → Fin J)
    (d_j t_j : ℝ) where
  level : Fin L
  cand : Fin J
  unused : ∀ i : Fin g₀,
    (level, cand) ≠ (levelOf L ⟨i.val, lt_of_lt_of_le i.isLt hg₀⟩,
      candidate (levelOf L ⟨i.val, lt_of_lt_of_le i.isLt hg₀⟩))
  subBand : Band
  sub_lo : 0 ≤ Real.log subBand.lo
  sub_hi : Real.log subBand.hi ≤ W
  emb : K →+* ℂ_[(U.Z.p none).v.resPrime]
  layer : ℕ
  layer_lo : 1 ≤ layer
  layer_hi : layer ≤ tree.numLeaves
  height : ℝ
  height_lo : d_j ≤ height
  height_hi : height ≤ t_j

/-- Nominal shifted band `(it.subBand.scale (exp (U.Z.t (it.level, .inl it.cand)))).scale κ⁻¹`. -/
def ExtraJetItem.bandAt {F : Type} [Fintype F]
    {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u₀ v₀ τ ξ W G ε}
    {tree : GateTree} {g₀ : ℕ} {hg₀ : g₀ ≤ L} {candidate : Fin L → Fin J}
    {d_j t_j : ℝ} (it : ExtraJetItem U tree g₀ hg₀ candidate d_j t_j)
    {κ : ℝ} (hκ : 0 < κ) : Band :=
  (it.subBand.scale (exp (U.Z.t (it.level, .inl it.cand))) (exp_pos _)).scale κ⁻¹ (inv_pos.mpr hκ)

lemma ExtraJetItem.bandAt_le_env {F : Type} [Fintype F]
    {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u₀ v₀ τ ξ W G ε}
    {tree : GateTree} {g₀ : ℕ} {hg₀ : g₀ ≤ L} {candidate : Fin L → Fin J}
    {d_j t_j : ℝ} (it : ExtraJetItem U tree g₀ hg₀ candidate d_j t_j)
    {κ : ℝ} (hκ : 0 < κ) (hW : 0 < W) :
    it.bandAt hκ ≤ envBand U hκ hW (it.level, .inl it.cand) := by
  rw [Band.le_iff]
  simp only [ExtraJetItem.bandAt, envBand, Band.lo_scale, Band.hi_scale]
  rw [inv_mul_eq_div, inv_mul_eq_div]
  constructor
  · refine div_le_div_of_nonneg_right ?_ hκ.le
    have h1 : (1 : ℝ) ≤ it.subBand.lo := by
      rw [← exp_zero, ← exp_log it.subBand.pos]; exact exp_le_exp.mpr it.sub_lo
    exact le_mul_of_one_le_right (exp_pos _).le h1
  · refine div_le_div_of_nonneg_right ?_ hκ.le
    have h2 : it.subBand.hi ≤ exp W := by
      rw [← exp_log it.subBand.hi_pos]; exact exp_le_exp.mpr it.sub_hi
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left h2 (exp_pos _).le

/-- Additional auxiliary residue taps for one row `j` (`§7.5` L10595–10599, `§7.6` L11601–11605). -/
structure ExtraResSpec (K : Type) [Field K] [NumberField K] (p_s : Nat.Primes) (P_L : ℕ)
    (d_j t_j : ℝ) where
  α : Type
  [fin : Fintype α]
  q : α → FinPlace K
  inj : Function.Injective q
  ne_sweep : ∀ r, (q r).resPrime ≠ p_s
  coprime_PL : ∀ r, P_L.Coprime (q r).resPrime.val
  height : α → ℝ
  height_lo : ∀ r, d_j ≤ height r
  height_hi : ∀ r, height r ≤ t_j

attribute [instance] ExtraResSpec.fin

/-- Credit contributed by an `ExtraResSpec` above `d_j`. -/
def ExtraResSpec.credit {p_s : Nat.Primes} {P_L : ℕ} {d_j t_j : ℝ}
    (E : ExtraResSpec K p_s P_L d_j t_j) : ℝ :=
  ∑ r : E.α, (E.height r - d_j) * Real.log (Nat.card (OAI.NumberTheory.Beal.Width.Res (E.q r)))

private lemma enlargeBand_lo (ε : ℝ) (hε : 0 ≤ ε) (D : Band) :
    (enlargeBand ε hε D).lo = exp (-ε) * D.lo := rfl

private lemma enlargeBand_hi (ε : ℝ) (hε : 0 ≤ ε) (D : Band) :
    (enlargeBand ε hε D).hi = exp ε * D.hi := rfl

private lemma enlargeBand_mono {ε : ℝ} (hε : 0 ≤ ε) {D₁ D₂ : Band} (h : D₁ ≤ D₂) :
    enlargeBand ε hε D₁ ≤ enlargeBand ε hε D₂ := by
  rw [Band.le_iff] at h ⊢
  exact ⟨mul_le_mul_of_nonneg_left h.1 (exp_pos _).le,
    mul_le_mul_of_nonneg_left h.2 (exp_pos _).le⟩

private lemma band_scale_mono {c : ℝ} (hc : 0 < c) {D₁ D₂ : Band} (h : D₁ ≤ D₂) :
    D₁.scale c hc ≤ D₂.scale c hc := by
  rw [Band.le_iff] at h ⊢
  simp only [Band.lo_scale, Band.hi_scale]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hc.le, mul_le_mul_of_nonneg_left h.2 hc.le⟩

private lemma band_disjoint_scale {c : ℝ} (hc : 0 < c) {D₁ D₂ : Band}
    (h : Disjoint (D₁ : Set ℝ) (D₂ : Set ℝ)) :
    Disjoint (D₁.scale c hc : Set ℝ) (D₂.scale c hc : Set ℝ) := by
  rw [Set.disjoint_left] at h ⊢
  intro r hr1 hr2
  exact h ((Band.mem_scale ..).mp hr1) ((Band.mem_scale ..).mp hr2)

private lemma strip_cool_le {p : Nat.Primes} {b : Budget p} (g : Strip b) {a : ℝ} (ha : 0 ≤ a) :
    g.cool a ≤ g :=
  fun r => by rw [g.cool_apply ha]; exact max_le (g.nonneg r) (by linarith)

private lemma bprobe_cool_mono {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {P Q : BProbe L I X} (h : P ≤ Q) (t : ℝ) : P.cool t ≤ Q.cool t := by
  rw [← sup_eq_right.mpr h, BProbe.cool_sup]; exact le_sup_left

private lemma strip_area_nonneg {p : Nat.Primes} {b : Budget p} (g : Strip b) : 0 ≤ g.area :=
  MeasureTheory.integral_nonneg fun r => g.nonneg r

private lemma strip_cool_bot {p : Nat.Primes} {b : Budget p} {a : ℝ} (ha : 0 ≤ a) :
    (⊥ : Strip b).cool a = ⊥ :=
  Strip.ext_pos fun r _ => by rw [Strip.cool_apply _ ha, Strip.bot_apply, zero_sub, max_eq_left (by linarith)]

private lemma strip_cool_sup {p : Nat.Primes} {b : Budget p} (g₁ g₂ : Strip b) {a : ℝ} (ha : 0 ≤ a) :
    (g₁ ⊔ g₂).cool a = g₁.cool a ⊔ g₂.cool a :=
  Strip.ext_pos fun r _ => by
    rw [Strip.cool_apply _ ha, Strip.sup_apply, Strip.sup_apply, Strip.cool_apply _ ha,
      Strip.cool_apply _ ha, ← max_sub_sub_right,
      max_assoc 0 (g₁.val r - a) (max 0 (g₂.val r - a)),
      max_left_comm (g₁.val r - a) 0 (g₂.val r - a),
      ← max_assoc 0 0, max_self]

private lemma strip_cool_finset_sup {p : Nat.Primes} {b : Budget p} {α : Type*}
    (s : Finset α) (f : α → Strip b) {a : ℝ} (ha : 0 ≤ a) :
    (s.sup f).cool a = s.sup fun x => (f x).cool a :=
  through_sup (fun g : Strip b => g.cool a) (fun g₁ g₂ => strip_cool_sup g₁ g₂ ha)
    (strip_cool_bot ha) s f

set_option maxHeartbeats 800000 in
/-- **Gram-Schmidt second-moment step for `lem_C5_sweep`**: constructs the exact `label`, `est`,
and `s : (K →+* ℂ) → ℝ` for row `(j, k_q)` on the independent product `arr.X × rb.U`,
proving `ShiftedStep.moment` via `tensor_gs_residual` + `expect_norm_sq_linear_indep`! -/
theorem sweep_gram_schmidt_moment
    {ι_s : Type*} [Fintype ι_s] {k e L J M R D : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ}
    {bad : Finset ℕ} {tree : GateTree} {σ : Fin e ≃ Gal(K/ℚ)} {η : ℝ} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (U : CorrectedAssembly (patternOfSlots σ slots) k L J bad (fun a => runAut (σ a.2)) σ
      M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (he_eq : e = Module.finrank ℚ K)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (ord : ∀ p : Fin L, Fin (n_p p) ≃ (𝒜 p).Letter)
    (r₀ Δ_n : ℕ) (hΔ : Δ_n * L ≤ r₀) (g₀ : ℕ) (hg₀ : g₀ ≤ L)
    (candidate : Fin L → Fin J)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (hdet : ∀ p, IsUnit (M_fac p).det)
    (run : ∀ ν : (∀ p : Fin L, Fin (n_p p)),
      let symOf : Fin L → Fin (k + 1) :=
        fun l => (𝒜 (levelOf L l)).sym (ord (levelOf L l) (ν (levelOf L l)))
      let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card
      let x_ν := finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) candidate symOf g₀) (rawState a ta r_ν)
      TwoBand.Calibration.Period.Run x_ν.A a.δ ta (G ^ 250)
        (TwoBand.Calibration.Period.input a.δ x_ν.R (fun p d => (p, d)) a.S.M))
    {R_sh : ℝ}
    (hrun_bd : ∀ ν z k_q (ρ : K →+* ℂ),
      let symOf : Fin L → Fin (k + 1) :=
        fun l => (𝒜 (levelOf L l)).sym (ord (levelOf L l) (ν (levelOf L l)))
      let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card
      ‖ρ (((run ν).y z).coeff k_q : K)‖ ≤
        exp (a.width r_ν + (∑ p : LeafPath tree, subNominalLength U symOf g₀ hg₀ p) / (e : ℝ) + R_sh))
    (sweepOrder : (∀ p : Fin L, Fin (n_p p)) ≃ Fin (Fintype.card (∀ p : Fin L, Fin (n_p p))))
    (hord_prod : ∀ j₁ j₂ : (∀ p : Fin L, Fin (n_p p)), (∀ p, j₁ p ≤ j₂ p) → sweepOrder j₁ ≤ sweepOrder j₂)
    {P_L : ℕ} (hPL_pos : 0 < P_L)
    {Y_fresh : Type} [Fintype Y_fresh] [Nonempty Y_fresh]
    (z_fresh : Y_fresh → 𝓞 K) {B_fresh : ℝ}
    (hz_bd : ∀ y (ρ : K →+* ℂ), ‖ρ (z_fresh y : K)‖ ≤ B_fresh)
    (j : ∀ p : Fin L, Fin (n_p p)) (k_q : Fin a.q)
    (hdom_fresh : ∀ ρ : K →+* ℂ,
      let W₀ : ℝ := a.width r₀
      let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
      let Λ : ℝ := (g₀ : ℝ) * ∑ p : LeafPath tree, oneLevelFillerLength U p
      let D_ρ := W₀ + Λ / (e : ℝ) +
        ∑ p : Fin L, Real.log (gsDist ((M_fac p).map fun x => ρ (x : K))
          (factorScale slots (𝒜 p) (ord p) (decide (p.val < g₀)) D₀) (j p))
      B_fresh ≤ exp (D_ρ - Real.log (P_L : ℝ) + R_sh) ∧
      0 ≤ D_ρ - Real.log (P_L : ℝ) + R_sh + Real.log 2) :
    let Word := ∀ p : Fin L, Fin (n_p p)
    let symOf (ν : Word) (l : Fin L) : Fin (k + 1) :=
      (𝒜 (levelOf L l)).sym (ord (levelOf L l) (ν (levelOf L l)))
    let r_of (ν : Word) : ℕ :=
      r₀ - Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card
    let pkt (ν : Word) := finishAt
      (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) candidate (symOf ν) g₀) (rawState a ta (r_of ν))
    let arr := piMarkerState pkt
    let idx := fun (ν : Word) (p : LeafPath tree) (d : Fin a.q) => (ν, p, d)
    let f_mat := fun (_ : Word) => a.S.M
    let rb : TwoBand.Calibration.Period.Original arr.R a.δ ta idx f_mat (G ^ 250) :=
      (family_of_runs run).choose
    let U_row (j' : Word) (w : arr.X × rb.U) : 𝓞 K :=
      ∑ ν : Word, tensorMat M_fac j' ν * rb.out w (ν, k_q)
    let label : (arr.X × rb.U) → (ModO K P_L × ({j' : Word // sweepOrder j' < sweepOrder j} → 𝓞 K)) :=
      fun w => (modO P_L (U_row j w), fun j' => U_row j'.1 w)
    let W₀ : ℝ := a.width r₀
    let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
    let Λ : ℝ := (g₀ : ℝ) * ∑ p : LeafPath tree, oneLevelFillerLength U p
    let s : (K →+* ℂ) → ℝ := fun ρ =>
      W₀ + Λ / (e : ℝ) +
        (∑ p : Fin L, Real.log (gsDist ((M_fac p).map fun x => ρ (x : K))
          (factorScale slots (𝒜 p) (ord p) (decide (p.val < g₀)) D₀) (j p))) -
        Real.log (P_L : ℝ) + R_sh + Real.log 2
    ∃ est : (K →+* ℂ) → (ModO K P_L × ({j' : Word // sweepOrder j' < sweepOrder j} → 𝓞 K)) → ℂ,
      (∀ ρ, 0 ≤ s ρ) ∧
      (∀ [Fintype (arr.X × rb.U)] (ρ : K →+* ℂ),
        (𝔼 w : (arr.X × rb.U) × Y_fresh,
          ‖SweepCost.residual (U_row j) (P_L : 𝓞 K) z_fresh label est ρ w‖ ^ 2) ≤
          exp (s ρ) ^ 2) := by
  intro Word symOf r_of pkt arr idx f_mat rb U_row label W₀ D₀ Λ s
  have hrb_spec := (family_of_runs run).choose_spec
  obtain ⟨e_rb, _, _, hout_rb, _⟩ := hrb_spec
  let _ : ∀ ν : Word, Fintype ((pkt ν).X × (run ν).U) := fun _ => Fintype.ofFinite _
  let _ : ∀ ν : Word, Nonempty ((pkt ν).X × (run ν).U) := fun _ => inferInstance
  -- Bijection `φ : arr.X × rb.U ≃ ∀ ν : Word, (pkt ν).X × (run ν).U`.
  let φ : arr.X × rb.U ≃ ∀ ν : Word, (pkt ν).X × (run ν).U :=
    { toFun := fun z ν => (z.1 ν, e_rb z.2 ν)
      invFun := fun f => (fun ν => (f ν).1, e_rb.symm fun ν => (f ν).2)
      left_inv := fun z => Prod.ext rfl (e_rb.symm_apply_apply z.2)
      right_inv := fun f => funext fun ν => Prod.ext rfl (congrFun (e_rb.apply_symm_apply _) ν) }
  let S_p (p : Fin L) : Fin (n_p p) → ℝ :=
    factorScale slots (𝒜 p) (ord p) (decide (p.val < g₀)) D₀
  -- Choose tensor Gram-Schmidt lower-triangular matrix `L_ρ` for each embedding `ρ : K →+* ℂ`.
  have hgs_ex (ρ : K →+* ℂ) :=
    tensor_gs_residual (fun p => (M_fac p).map fun x => ρ (x : K)) S_p
      (fun p => factorScale_pos slots (𝒜 p) (ord p) (decide (p.val < g₀)) D₀)
  choose L_ρ hL_diag hL_tri hL_norm using hgs_ex
  let M_ρ (ρ : K →+* ℂ) : Matrix Word Word ℂ :=
    tensorMat (fun p => (M_fac p).map fun x => ρ (x : K))
  let v_ρ (ρ : K →+* ℂ) (ν : Word) : ℂ := (L_ρ ρ * M_ρ ρ) j ν
  let Y_ρ (ρ : K →+* ℂ) (ν : Word) (z : (pkt ν).X × (run ν).U) : ℂ :=
    ρ (((run ν).y z).coeff k_q : K)
  let μ_ρ (ρ : K →+* ℂ) (ν : Word) : ℂ := 𝔼 z : (pkt ν).X × (run ν).U, Y_ρ ρ ν z
  let est (ρ : K →+* ℂ) (lab : ModO K P_L × ({j' : Word // sweepOrder j' < sweepOrder j} → 𝓞 K)) : ℂ :=
    (∑ ν : Word, v_ρ ρ ν * μ_ρ ρ ν) -
      ∑ j' : {j' : Word // sweepOrder j' < sweepOrder j}, L_ρ ρ j j'.1 * ρ (lab.2 j' : K)
  refine ⟨est, fun ρ => (hdom_fresh ρ).2, fun {_} ρ => ?_⟩
  -- Key algebraic identity: `ρ (U_row j x) - est ρ (label x) = ∑ ν, v_ρ ρ ν * (Y_ρ ρ ν (φ x ν) - μ_ρ ρ ν)`!
  have hU_embed (j' : Word) (x : arr.X × rb.U) :
      ρ (U_row j' x : K) = ∑ ν : Word, M_ρ ρ j' ν * Y_ρ ρ ν (φ x ν) := by
    dsimp only [U_row, M_ρ, Y_ρ]
    rw [RingOfIntegers.coe_eq_algebraMap, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_mul, map_mul]
    congr 1
    · simp only [tensorMat, Matrix.of_apply, Matrix.map_apply, map_prod]
    · exact congrArg (fun u : 𝓞 K => ρ (u : K)) (hout_rb x ν k_q)
  have hdiff_eq (x : arr.X × rb.U) :
      ρ (U_row j x : K) - est ρ (label x) =
        ∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (φ x ν) - μ_ρ ρ ν) := by
    have hsum_L :
        ρ (U_row j x : K) +
          ∑ j' : {j' : Word // sweepOrder j' < sweepOrder j}, L_ρ ρ j j'.1 * ρ (U_row j'.1 x : K) =
          ∑ j' : Word, L_ρ ρ j j' * ρ (U_row j' x : K) := by
      have hzero : ∀ j' : Word, sweepOrder j < sweepOrder j' → L_ρ ρ j j' = 0 := by
        intro j' hlt
        by_contra hne
        have hle_prod := hL_tri ρ j j' hne
        exact hlt.not_ge (hord_prod j' j hle_prod)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hL_diag ρ j, one_mul]
      congr 1
      have hfilt :
          ∑ j' ∈ Finset.univ.erase j, L_ρ ρ j j' * ρ (U_row j' x : K) =
            ∑ j' ∈ Finset.univ.filter (fun j' => sweepOrder j' < sweepOrder j),
              L_ρ ρ j j' * ρ (U_row j' x : K) := by
        symm
        refine Finset.sum_subset (fun j' hj' => Finset.mem_erase.mpr
          ⟨fun heq => by subst heq; exact (Finset.mem_filter.mp hj').2.false, Finset.mem_univ _⟩) ?_
        intro j' hj' hnot
        have hne : j' ≠ j := (Finset.mem_erase.mp hj').1
        have hge : sweepOrder j ≤ sweepOrder j' :=
          not_lt.mp fun hlt => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        have hne_s : sweepOrder j ≠ sweepOrder j' := fun heq => hne (sweepOrder.injective heq.symm)
        rw [hzero j' (lt_of_le_of_ne hge hne_s), zero_mul]
      rw [hfilt]
      refine Finset.sum_nbij (fun j' : {j' : Word // sweepOrder j' < sweepOrder j} => j'.1)
        (fun j' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j'.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun j' hj' => ⟨⟨j', (Finset.mem_filter.mp hj').2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hmat_sum :
        ∑ j' : Word, L_ρ ρ j j' * ρ (U_row j' x : K) =
          ∑ ν : Word, v_ρ ρ ν * Y_ρ ρ ν (φ x ν) := by
      simp_rw [hU_embed, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      rfl
    dsimp only [est, label]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ρ (U_row j x : K) -
        ((∑ ν : Word, v_ρ ρ ν * μ_ρ ρ ν) -
          ∑ j' : {j' : Word // sweepOrder j' < sweepOrder j}, L_ρ ρ j j'.1 * ρ (U_row j'.1 x : K)) =
        (ρ (U_row j x : K) +
          ∑ j' : {j' : Word // sweepOrder j' < sweepOrder j}, L_ρ ρ j j'.1 * ρ (U_row j'.1 x : K)) -
        ∑ ν : Word, v_ρ ρ ν * μ_ρ ρ ν := by ring
    rw [h1, hsum_L, hmat_sum]
  -- Pointwise residual decomposition and triangle inequality `‖a + b‖^2 ≤ 2‖a‖^2 + 2‖b‖^2`.
  have hPL_ne : (P_L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hPL_pos.ne'
  have hres_eq (w : (arr.X × rb.U) × Y_fresh) :
      SweepCost.residual (U_row j) (P_L : 𝓞 K) z_fresh label est ρ w =
        (∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (φ w.1 ν) - μ_ρ ρ ν)) / (P_L : ℂ) +
          ρ (z_fresh w.2 : K) := by
    unfold SweepCost.residual SweepCost.mixed
    rw [show ((U_row j w.1 + (P_L : 𝓞 K) * z_fresh w.2 : 𝓞 K) : K) =
          (U_row j w.1 : K) + (P_L : K) * (z_fresh w.2 : K) by push_cast; rfl,
        show (((P_L : 𝓞 K) : K)) = (P_L : K) by push_cast; rfl,
        map_add, map_mul, map_natCast]
    have hsub_add : (ρ (U_row j w.1 : K) + (P_L : ℂ) * ρ (z_fresh w.2 : K) - est ρ (label w.1)) / (P_L : ℂ) =
        (ρ (U_row j w.1 : K) - est ρ (label w.1)) / (P_L : ℂ) + ρ (z_fresh w.2 : K) := by
      field_simp [hPL_ne]; ring
    rw [hsub_add, hdiff_eq w.1]
  have hsq_le (w : (arr.X × rb.U) × Y_fresh) :
      ‖SweepCost.residual (U_row j) (P_L : 𝓞 K) z_fresh label est ρ w‖ ^ 2 ≤
        2 * (‖∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (φ w.1 ν) - μ_ρ ρ ν)‖ ^ 2 / (P_L : ℝ) ^ 2) +
          2 * ‖ρ (z_fresh w.2 : K)‖ ^ 2 := by
    rw [hres_eq w]
    have htr := norm_add_le
      ((∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (φ w.1 ν) - μ_ρ ρ ν)) / (P_L : ℂ))
      (ρ (z_fresh w.2 : K))
    have h1 : ‖(∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (φ w.1 ν) - μ_ρ ρ ν)) / (P_L : ℂ)‖ =
        ‖∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (φ w.1 ν) - μ_ρ ρ ν)‖ / (P_L : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
    have h2 : ‖(∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (φ w.1 ν) - μ_ρ ρ ν)) / (P_L : ℂ) +
        ρ (z_fresh w.2 : K)‖ ^ 2 ≤
        (‖∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (φ w.1 ν) - μ_ρ ρ ν)‖ / (P_L : ℝ) +
          ‖ρ (z_fresh w.2 : K)‖) ^ 2 := by
      rw [← h1]
      exact pow_le_pow_left₀ (norm_nonneg _) htr 2
    have h3 : (‖∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (φ w.1 ν) - μ_ρ ρ ν)‖ / (P_L : ℝ) +
        ‖ρ (z_fresh w.2 : K)‖) ^ 2 ≤
        2 * (‖∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (φ w.1 ν) - μ_ρ ρ ν)‖ / (P_L : ℝ)) ^ 2 +
          2 * ‖ρ (z_fresh w.2 : K)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (φ w.1 ν) - μ_ρ ρ ν)‖ / (P_L : ℝ) -
        ‖ρ (z_fresh w.2 : K)‖)]
    rw [div_pow] at h3
    exact h2.trans h3
  -- Take expectation over `(arr.X × rb.U) × Y_fresh`!
  have hexp_split :
      (𝔼 w : (arr.X × rb.U) × Y_fresh,
        ‖SweepCost.residual (U_row j) (P_L : 𝓞 K) z_fresh label est ρ w‖ ^ 2) ≤
      2 * ((𝔼 x : arr.X × rb.U, ‖∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (φ x ν) - μ_ρ ρ ν)‖ ^ 2) /
          (P_L : ℝ) ^ 2) +
        2 * B_fresh ^ 2 := by
    calc (𝔼 w : (arr.X × rb.U) × Y_fresh,
            ‖SweepCost.residual (U_row j) (P_L : 𝓞 K) z_fresh label est ρ w‖ ^ 2)
        ≤ 𝔼 w : (arr.X × rb.U) × Y_fresh,
            (2 * (‖∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (φ w.1 ν) - μ_ρ ρ ν)‖ ^ 2 / (P_L : ℝ) ^ 2) +
              2 * ‖ρ (z_fresh w.2 : K)‖ ^ 2) :=
          Finset.expect_le_expect fun w _ => hsq_le w
      _ = (𝔼 w : (arr.X × rb.U) × Y_fresh,
            2 * (‖∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (φ w.1 ν) - μ_ρ ρ ν)‖ ^ 2 / (P_L : ℝ) ^ 2)) +
          (𝔼 w : (arr.X × rb.U) × Y_fresh, 2 * ‖ρ (z_fresh w.2 : K)‖ ^ 2) :=
          Finset.expect_add_distrib _ _ _
      _ ≤ 2 * ((𝔼 x : arr.X × rb.U, ‖∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (φ x ν) - μ_ρ ρ ν)‖ ^ 2) /
            (P_L : ℝ) ^ 2) +
          2 * B_fresh ^ 2 := by
          refine add_le_add ?_ ?_
          · apply le_of_eq
            simp_rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_prod,
              Nat.cast_mul, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
            have hcy : (Fintype.card Y_fresh : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            have hcx : (Fintype.card (arr.X × rb.U) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            field_simp [hcy, hcx, (Nat.cast_pos.mpr hPL_pos).ne']
          · calc (𝔼 w : (arr.X × rb.U) × Y_fresh, 2 * ‖ρ (z_fresh w.2 : K)‖ ^ 2)
                ≤ 𝔼 _w : (arr.X × rb.U) × Y_fresh, (2 * B_fresh ^ 2) :=
                  Finset.expect_le_expect fun w _ =>
                    mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (norm_nonneg _) (hz_bd w.2 ρ) 2) (by norm_num)
              _ = 2 * B_fresh ^ 2 := Fintype.expect_const _
  -- Bound the main variance via `expect_norm_sq_linear_indep` + `tensor_gs_residual`!
  have hvar_bd :
      (𝔼 x : arr.X × rb.U, ‖∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (φ x ν) - μ_ρ ρ ν)‖ ^ 2) ≤
        exp (2 * (W₀ + Λ / (e : ℝ) + R_sh)) *
          ∏ p : Fin L, (gsDist ((M_fac p).map fun x => ρ (x : K)) (S_p p) (j p)) ^ 2 := by
    have hreidx :
        (𝔼 x : arr.X × rb.U, ‖∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (φ x ν) - μ_ρ ρ ν)‖ ^ 2) =
          𝔼 w : (∀ ν : Word, (pkt ν).X × (run ν).U),
            ‖∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (w ν) - μ_ρ ρ ν)‖ ^ 2 := by
      simp_rw [Finset.expect_eq_sum_div_card]
      have hsum :
          (∑ x : arr.X × rb.U, ‖∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (φ x ν) - μ_ρ ρ ν)‖ ^ 2) =
            ∑ w : (∀ ν : Word, (pkt ν).X × (run ν).U),
              ‖∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (w ν) - μ_ρ ρ ν)‖ ^ 2 :=
        Finset.sum_nbij φ (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => φ.injective h)
          (fun w _ => ⟨φ.symm w, Finset.mem_univ _, φ.apply_symm_apply w⟩)
          (fun _ _ => rfl)
      have hcard :
          (Finset.univ : Finset (arr.X × rb.U)).card =
            (Finset.univ : Finset (∀ ν : Word, (pkt ν).X × (run ν).U)).card :=
        Finset.card_nbij φ (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => φ.injective h)
          (fun w _ => ⟨φ.symm w, Finset.mem_univ _, φ.apply_symm_apply w⟩)
      rw [hsum, hcard]
    rw [hreidx]
    have hind_bd := expect_norm_sq_linear_indep (v_ρ ρ) (Y_ρ ρ)
    have hreidx2 :
        (𝔼 w : (∀ ν : Word, (pkt ν).X × (run ν).U),
          ‖∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (w ν) - μ_ρ ρ ν)‖ ^ 2) ≤
        ∑ ν : Word, ‖v_ρ ρ ν‖ ^ 2 * (𝔼 z : (pkt ν).X × (run ν).U, ‖Y_ρ ρ ν z‖ ^ 2) := by
      refine le_trans (le_of_eq ?_) hind_bd
      congr 1
      exact congrArg (@Finset.univ (∀ ν : Word, (pkt ν).X × (run ν).U)) (Subsingleton.elim _ _)
    refine hreidx2.trans ?_
    have hY_sq (ν : Word) :
        (𝔼 z : (pkt ν).X × (run ν).U, ‖Y_ρ ρ ν z‖ ^ 2) ≤
          exp (2 * (W₀ + Λ / (e : ℝ) + R_sh)) * (∏ p : Fin L, S_p p (ν p)) ^ 2 := by
      calc (𝔼 z : (pkt ν).X × (run ν).U, ‖Y_ρ ρ ν z‖ ^ 2)
          ≤ 𝔼 _z : (pkt ν).X × (run ν).U,
              (exp (2 * (W₀ + Λ / (e : ℝ) + R_sh)) * (∏ p : Fin L, S_p p (ν p)) ^ 2) := by
            refine Finset.expect_le_expect fun z _ => ?_
            have hbd := hrun_bd ν z k_q ρ
            dsimp only at hbd
            rw [subNominalLength_sum_eq slots hdisj U he_eq a 𝒜 n_p ord r₀ Δ_n hΔ g₀ hg₀ ν] at hbd
            have hprod_pos : 0 < ∏ p : Fin L, S_p p (ν p) :=
              Finset.prod_pos fun p _ => factorScale_pos slots (𝒜 p) (ord p) (decide (p.val < g₀)) D₀ (ν p)
            have hexp_eq :
                exp (W₀ + Λ / (e : ℝ) + (∑ p : Fin L, Real.log (S_p p (ν p))) + R_sh) =
                  exp (W₀ + Λ / (e : ℝ) + R_sh) * ∏ p : Fin L, S_p p (ν p) := by
              rw [show W₀ + Λ / (e : ℝ) + (∑ p : Fin L, Real.log (S_p p (ν p))) + R_sh =
                  (W₀ + Λ / (e : ℝ) + R_sh) + ∑ p : Fin L, Real.log (S_p p (ν p)) by ring,
                exp_add, Real.exp_sum]
              congr 1
              exact Finset.prod_congr rfl fun p _ =>
                exp_log (factorScale_pos slots (𝒜 p) (ord p) (decide (p.val < g₀)) D₀ (ν p))
            rw [hexp_eq] at hbd
            have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd 2
            rw [mul_pow, ← exp_nat_mul] at hsq
            simpa only [Nat.cast_ofNat] using hsq
        _ = exp (2 * (W₀ + Λ / (e : ℝ) + R_sh)) * (∏ p : Fin L, S_p p (ν p)) ^ 2 :=
            Fintype.expect_const _
    calc ∑ ν : Word, ‖v_ρ ρ ν‖ ^ 2 * (𝔼 z : (pkt ν).X × (run ν).U, ‖Y_ρ ρ ν z‖ ^ 2)
        ≤ ∑ ν : Word, ‖v_ρ ρ ν‖ ^ 2 *
            (exp (2 * (W₀ + Λ / (e : ℝ) + R_sh)) * (∏ p : Fin L, S_p p (ν p)) ^ 2) :=
          Finset.sum_le_sum fun ν _ => mul_le_mul_of_nonneg_left (hY_sq ν) (sq_nonneg _)
      _ = exp (2 * (W₀ + Λ / (e : ℝ) + R_sh)) *
            ∑ ν : Word, ‖v_ρ ρ ν‖ ^ 2 * (∏ p : Fin L, S_p p (ν p)) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = exp (2 * (W₀ + Λ / (e : ℝ) + R_sh)) *
            ∏ p : Fin L, (gsDist ((M_fac p).map fun x => ρ (x : K)) (S_p p) (j p)) ^ 2 := by
          congr 1
          dsimp only [v_ρ, M_ρ]
          convert hL_norm ρ j
  -- Combine main variance + fresh term into `exp (s ρ) ^ 2`!
  let D_ρ : ℝ := W₀ + Λ / (e : ℝ) +
    ∑ p : Fin L, Real.log (gsDist ((M_fac p).map fun x => ρ (x : K)) (S_p p) (j p))
  have hgs_pos (p : Fin L) : 0 < gsDist ((M_fac p).map fun x => ρ (x : K)) (S_p p) (j p) := by
    have hmd_ne : ((M_fac p).map fun x => ρ (x : K)).det ≠ 0 := by
      have hmap : ((M_fac p).map fun x => ρ (x : K)).det = ρ ((M_fac p).det : K) := by
        change ((ρ.comp (algebraMap (𝓞 K) K)).mapMatrix (M_fac p)).det = _
        rw [← RingHom.map_det]; rfl
      rw [hmap]
      exact (map_ne_zero ρ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr (hdet p).ne_zero)
    exact gsDist_pos_of_det_ne_zero hmd_ne (factorScale_pos slots (𝒜 p) (ord p) (decide (p.val < g₀)) D₀) (j p)
  have hmain_eq :
      exp (2 * (W₀ + Λ / (e : ℝ) + R_sh)) *
          (∏ p : Fin L, (gsDist ((M_fac p).map fun x => ρ (x : K)) (S_p p) (j p)) ^ 2) /
        (P_L : ℝ) ^ 2 =
      exp (D_ρ - Real.log (P_L : ℝ) + R_sh) ^ 2 := by
    have hPL_r : (0 : ℝ) < (P_L : ℝ) := Nat.cast_pos.mpr hPL_pos
    have hprod_eq :
        ∏ p : Fin L, (gsDist ((M_fac p).map fun x => ρ (x : K)) (S_p p) (j p)) ^ 2 =
          exp (2 * ∑ p : Fin L, Real.log (gsDist ((M_fac p).map fun x => ρ (x : K)) (S_p p) (j p))) := by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [show 2 * Real.log (gsDist ((M_fac p).map fun x => ρ (x : K)) (S_p p) (j p)) =
          ((2 : ℕ) : ℝ) * Real.log (gsDist ((M_fac p).map fun x => ρ (x : K)) (S_p p) (j p)) by norm_num,
        ← Real.log_pow, exp_log (pow_pos (hgs_pos p) 2)]
    rw [hprod_eq, ← exp_add, show (P_L : ℝ) ^ 2 = exp (2 * Real.log (P_L : ℝ)) by
        rw [show 2 * Real.log (P_L : ℝ) = ((2 : ℕ) : ℝ) * Real.log (P_L : ℝ) by norm_num,
          ← Real.log_pow, exp_log (pow_pos hPL_r 2)],
      ← exp_sub, ← exp_nat_mul]
    congr 1
    dsimp only [D_ρ]; push_cast; ring
  have hB_nn : 0 ≤ B_fresh := by
    obtain ⟨y₀⟩ := ‹Nonempty Y_fresh›
    exact (norm_nonneg _).trans (hz_bd y₀ ρ)
  have hfresh_sq : B_fresh ^ 2 ≤ exp (D_ρ - Real.log (P_L : ℝ) + R_sh) ^ 2 :=
    pow_le_pow_left₀ hB_nn (hdom_fresh ρ).1 2
  have hvar_div :
      (𝔼 x : arr.X × rb.U, ‖∑ ν : Word, v_ρ ρ ν * (Y_ρ ρ ν (φ x ν) - μ_ρ ρ ν)‖ ^ 2) / (P_L : ℝ) ^ 2 ≤
        exp (D_ρ - Real.log (P_L : ℝ) + R_sh) ^ 2 := by
    rw [← hmain_eq]
    exact div_le_div_of_nonneg_right hvar_bd (sq_nonneg _)
  have h4_eq : 4 * exp (D_ρ - Real.log (P_L : ℝ) + R_sh) ^ 2 = exp (s ρ) ^ 2 := by
    have hs_eq : s ρ = (D_ρ - Real.log (P_L : ℝ) + R_sh) + Real.log 2 := rfl
    rw [hs_eq, exp_add (D_ρ - Real.log (P_L : ℝ) + R_sh) (Real.log 2),
      exp_log (by norm_num : (0 : ℝ) < 2), mul_pow]
    ring
  linarith only [hexp_split, hvar_div, hfresh_sq, h4_eq]

/-- **Pivot jet supply (`§7.5` L10556–10577)**: at any built position `p_pos` (`p_pos.val < g₀`),
slot `u`, and layer `a ∈ [1, tree.numLeaves]` where `lastPivot (factorPivotSpace ...) (j p_pos) = 1`,
seeing `before arr.R (3^height * t j)`, `rb.C`, and earlier rows `j' < j` at height `t j`
supplies the order-`a` jet on `U_row (j, k_q)` on any piece sub-band `D_sub` of `u`! -/
theorem sweep_pivot_jet_has [Profiles] [IsGalois ℚ K]
    {ι_s : Type*} [Fintype ι_s] {k e L J M R D : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ}
    {bad : Finset ℕ} {tree : GateTree} {σ : Fin e ≃ Gal(K/ℚ)} {η : ℝ} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (U : CorrectedAssembly (patternOfSlots σ slots) k L J bad (fun a => runAut (σ a.2)) σ
      M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (hε_tree : 2 * (tree.height : ℝ) * η ≤ ε)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (ord : ∀ p : Fin L, Fin (n_p p) ≃ (𝒜 p).Letter)
    (r_of : (∀ p : Fin L, Fin (n_p p)) → ℕ)
    (g₀ : ℕ) (hg₀ : g₀ ≤ L) (candidate : Fin L → Fin J)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (hdet : ∀ p, IsUnit (M_fac p).det)
    {B_M : ℝ} (hM_bd : ∀ p i l (ρ : K →+* ℂ), ‖ρ ((M_fac p i l : 𝓞 K) : K)‖ ≤ B_M)
    (hcramer : ∀ p : Fin L,
      (((n_p p).factorial : ℝ) * (max 1 B_M) ^ (n_p p)) ^ (Module.finrank ℚ K) <
        ((U.Z.p none).v.resPrime.val : ℝ))
    (run : ∀ ν : (∀ p : Fin L, Fin (n_p p)),
      let symOf : Fin L → Fin (k + 1) :=
        fun l => (𝒜 (levelOf L l)).sym (ord (levelOf L l) (ν (levelOf L l)))
      let x_ν := finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) candidate symOf g₀) (rawState a ta (r_of ν))
      TwoBand.Calibration.Period.Run x_ν.A a.δ ta (G ^ 250)
        (TwoBand.Calibration.Period.input a.δ x_ν.R (fun p d => (p, d)) a.S.M))
    {κ : ℝ} (hκ : 0 < κ) (L_mod : ScaledModel (U.Z.p none).v κ) [L_mod.WindowLaws]
    (b : Budget (U.Z.p none).v.resPrime)
    (hbn : 2 * tree.numLeaves ≤ b.n)
    (j : ∀ p : Fin L, Fin (n_p p)) (k_q : Fin a.q)
    {t_j : ℝ} (ht_nn : 0 ≤ t_j) (ht_H : t_j ≤ G ^ 250)
    (p_pos : Fin L) (hp_built : p_pos.val < g₀)
    (u : ι_s) (layer : ℕ) (_hlay_lo : 1 ≤ layer) (hlay_hi : layer ≤ tree.numLeaves)
    (hpiv : lastPivot (factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true layer (M_fac p_pos))
      (j p_pos) = 1)
    {m_sh : ℕ} (hm_sh : m_sh ≤ b.shifts) (D_sub : Band)
    (hD_le : D_sub.scale (freq (U.Z.p none).v κ m_sh) (freq_pos hκ) ≤
      (slots u).band.scale (exp (U.Z.t (levelOf L p_pos, .inl (candidate (levelOf L p_pos))) + θ))
        (exp_pos _))
    (hD_en : D_sub.hi * (3 ^ tree.height * t_j) ≤ b.energy) :
    let Word := ∀ p : Fin L, Fin (n_p p)
    let symOf (ν : Word) (l : Fin L) : Fin (k + 1) :=
      (𝒜 (levelOf L l)).sym (ord (levelOf L l) (ν (levelOf L l)))
    let pkt (ν : Word) := finishAt
      (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) candidate (symOf ν) g₀) (rawState a ta (r_of ν))
    let arr := piMarkerState pkt
    let idx := fun (ν : Word) (p : LeafPath tree) (d : Fin a.q) => (ν, p, d)
    let f_mat := fun (_ : Word) => a.S.M
    let rb : TwoBand.Calibration.Period.Original arr.R a.δ ta idx f_mat (G ^ 250) :=
      (family_of_runs run).choose
    let U_row (j' : Word) (w : arr.X × rb.U) : 𝓞 K :=
      ∑ ν : Word, tensorMat M_fac j' ν * rb.out w (ν, k_q)
    let T := TwoBand.Jets.buildFrame L_mod b hκ
    ∀ (W : World L_mod.series) (z : W.Val (fun _ => arr.X × rb.U)),
      W.Assigns (fun _ => arr.A.prod rb.E) z →
      W.Sees ((TwoBand.Calibration.Period.before arr.R (3 ^ tree.height * t_j)).read L_mod)
        (fun i w => (z i w).1) →
      W.Sees (rb.C.read L_mod.series 1) z →
      (∀ l' : Fin (n_p p_pos), l' < j p_pos →
        W.At (up t_j) (fun i w => U_row (Function.update j p_pos l') (z i w))) →
      W.Has (T.jet I (m_sh, emb (U.Z.p none).v (slots u).g⁻¹) layer (Strip.rect b D_sub t_j)).raw
        (T.push W (fun i w => U_row j (z i w))) := by
  intro Word symOf pkt arr idx f_mat rb U_row T W z hz hbef hch hprev
  have hReady : Ready T := ⟨hκ, TwoBand.Jets.buildFrame_realized L_mod b hκ⟩
  have hε0 : 0 ≤ ε := le_trans (by have := ta.η_pos; positivity) hε_tree
  -- Step 1: Extract the linear combination in `Fin (n_p p_pos) → K` from `lastPivot = 1`!
  have hpiv_ex : ∃ v ∈ factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true layer (M_fac p_pos),
      (∀ l' > j p_pos, v l' = 0) ∧ v (j p_pos) ≠ 0 := by
    have h1 := lastPivot_eq (factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true layer (M_fac p_pos))
      (j p_pos)
    rw [hpiv, Nat.cast_one] at h1
    by_contra hno
    rw [ite_eq_right hno] at h1
    norm_num at h1
  obtain ⟨v, hv_mem, hv_hi, hv_ne⟩ := hpiv_ex
  let M_K : Matrix (Fin (n_p p_pos)) (Fin (n_p p_pos)) K :=
    (M_fac p_pos).map (algebraMap (𝓞 K) K)
  have hMK_unit : IsUnit M_K.det := by
    have hmap : M_K.det = algebraMap (𝓞 K) K (M_fac p_pos).det := by
      change ((algebraMap (𝓞 K) K).mapMatrix (M_fac p_pos)).det = _
      rw [← RingHom.map_det]
    rw [hmap]; exact (hdet p_pos).map (algebraMap (𝓞 K) K)
  -- `M_Kᵀ *ᵥ v ∈ markedSubspace ...`!
  have hy_mem : M_Kᵀ *ᵥ v ∈ markedSubspace (slots u) (𝒜 p_pos) (ord p_pos) true layer := by
    obtain ⟨y, hy, hyv⟩ := hv_mem
    have hleft : M_Kᵀ * M_K⁻¹ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul M_K hMK_unit, Matrix.transpose_one]
    have hEq : M_Kᵀ *ᵥ v = y := by
      rw [← hyv]
      change M_Kᵀ *ᵥ (M_K⁻¹ᵀ *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]
    rwa [hEq]
  -- Apply `cramer_unit_comb` on `{e_c | marked c} ⊕ {row M_fac l' | l' < j p_pos}`!
  let MarkedIdx := {c : Fin (n_p p_pos) // letterMarkedAt (slots u) (𝒜 p_pos) layer (ord p_pos c)}
  let PrevIdx := {l' : Fin (n_p p_pos) // l' < j p_pos}
  let v_gen : MarkedIdx ⊕ PrevIdx → (Fin (n_p p_pos) → 𝓞 K)
    | .inl c => Pi.single c.1 1
    | .inr l' => fun c => M_fac p_pos l'.1 c
  have hv_gen_bd (ρ : K →+* ℂ) (x : MarkedIdx ⊕ PrevIdx) (c : Fin (n_p p_pos)) :
      ‖ρ ((v_gen x c : 𝓞 K) : K)‖ ≤ max 1 B_M := by
    cases x with
    | inl cm =>
      by_cases hc : c = cm.1
      · subst hc; simp [v_gen]
      · simp [v_gen, Pi.single_eq_of_ne hc]
    | inr l' => exact (hM_bd p_pos l'.1 c ρ).trans (le_max_right _ _)
  have hrow_in_span :
      (fun c => ((M_fac p_pos (j p_pos) c : 𝓞 K) : K)) ∈
        Submodule.span K (Set.range fun x c => ((v_gen x c : 𝓞 K) : K)) := by
    -- Express `row j = (v j)⁻¹ • (M_Kᵀ *ᵥ v) - ∑_{l' < j} ((v j)⁻¹ * v l') • row l'`.
    have hspan_mk :
        markedSubspace (slots u) (𝒜 p_pos) (ord p_pos) true layer ≤
          Submodule.span K (Set.range fun x c => ((v_gen x c : 𝓞 K) : K)) := by
      unfold markedSubspace
      rw [ite_eq_left rfl, Submodule.span_le]
      rintro _ ⟨c, hc, rfl⟩
      refine Submodule.subset_span ⟨.inl ⟨c, hc⟩, ?_⟩
      ext c'
      by_cases hcc : c' = c
      · subst hcc; simp [v_gen]
      · simp [v_gen, Pi.single_eq_of_ne hcc]
    have hprev_in (l' : PrevIdx) :
        (fun c => M_K l'.1 c) ∈
          Submodule.span K (Set.range fun x c => ((v_gen x c : 𝓞 K) : K)) :=
      Submodule.subset_span ⟨.inr l', funext fun _ => rfl⟩
    have hcomb_eq : (fun c => ((M_fac p_pos (j p_pos) c : 𝓞 K) : K)) =
        (v (j p_pos))⁻¹ • (M_Kᵀ *ᵥ v) -
          ∑ l' : PrevIdx, ((v (j p_pos))⁻¹ * v l'.1) • (fun c => M_K l'.1 c) := by
      ext c
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      have hsplit : ∑ l' : Fin (n_p p_pos), M_K l' c * v l' =
          M_K (j p_pos) c * v (j p_pos) + ∑ l' : PrevIdx, M_K l'.1 c * v l'.1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (j p_pos))]
        congr 1
        have hfilt : ∑ l' ∈ Finset.univ.erase (j p_pos), M_K l' c * v l' =
            ∑ l' ∈ Finset.univ.filter (· < j p_pos), M_K l' c * v l' := by
          symm
          refine Finset.sum_subset (fun l' hl' => Finset.mem_erase.mpr
            ⟨(Finset.mem_filter.mp hl').2.ne, Finset.mem_univ _⟩) ?_
          intro l' hl' hnot
          have hne : l' ≠ j p_pos := (Finset.mem_erase.mp hl').1
          have hge : j p_pos ≤ l' := not_lt.mp fun hlt => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          rw [hv_hi l' (lt_of_le_of_ne hge hne.symm), mul_zero]
        rw [hfilt]
        exact (Finset.sum_nbij (fun l' : PrevIdx => l'.1)
          (fun l' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l'.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun l' hl' => ⟨⟨l', (Finset.mem_filter.mp hl').2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)).symm
      rw [hsplit, mul_add, Finset.mul_sum]
      have hcancel : (v (j p_pos))⁻¹ * (M_K (j p_pos) c * v (j p_pos)) = M_K (j p_pos) c := by
        field_simp [hv_ne]
      have hsum_eq : ∑ l' : PrevIdx, (v (j p_pos))⁻¹ * (M_K l'.1 c * v l'.1) =
          ∑ l' : PrevIdx, (v (j p_pos))⁻¹ * v l'.1 * M_K l'.1 c :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hcancel, hsum_eq, add_sub_cancel_right]
      rfl
    rw [hcomb_eq]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hspan_mk hy_mem))
      (Submodule.sum_mem _ fun l' _ => Submodule.smul_mem _ _ (hprev_in l'))
  obtain ⟨d_cr, c_cr, hd_ne, hd_eq, hd_bd⟩ :=
    cramer_unit_comb v_gen (fun c => M_fac p_pos (j p_pos) c) (le_max_left _ _) hv_gen_bd hrow_in_span
  -- Step 2: `d_cr` is invertible modulo `p_s ^ b.n` by `isUnit_modO_of_norm_lt_prime`!
  have hu_inv : ∃ u_inv : 𝓞 K, modO ((U.Z.p none).v.resPrime.val ^ b.n) (u_inv * d_cr) = 1 := by
    refine isUnit_modO_of_norm_lt_prime hd_ne (U.Z.p none).v.resPrime.property ?_ b.n
    calc ∏ ρ : K →+* ℂ, ‖ρ (d_cr : K)‖
        ≤ ∏ _ρ : K →+* ℂ, (((n_p p_pos).factorial : ℝ) * (max 1 B_M) ^ (n_p p_pos)) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun ρ _ => hd_bd ρ)
      _ = (((n_p p_pos).factorial : ℝ) * (max 1 B_M) ^ (n_p p_pos)) ^ (Module.finrank ℚ K) := by
          rw [Finset.prod_const, Finset.card_univ, Embeddings.card]
      _ < ((U.Z.p none).v.resPrime.val : ℝ) := hcramer p_pos
  -- Step 3: Tensor the Cramer identity with the remaining factors `p' ≠ p_pos`!
  let termVal : MarkedIdx ⊕ PrevIdx → W.Val (fun _ => 𝓞 K)
    | .inl cm => fun i w =>
        ∑ ν ∈ Finset.univ.filter (fun ν : Word => ν p_pos = cm.1),
          (∏ p' ∈ Finset.univ.erase p_pos, M_fac p' (j p') (ν p')) * rb.out (z i w) (ν, k_q)
    | .inr l' => fun i w => U_row (Function.update j p_pos l'.1) (z i w)
  have htensor_eq (i : L_mod.ι) (w : W.Ω) :
      d_cr * U_row j (z i w) = ∑ x : MarkedIdx ⊕ PrevIdx, c_cr x * termVal x i w := by
    have hsplit_sum :
        ∑ x : MarkedIdx ⊕ PrevIdx, c_cr x * termVal x i w =
          (∑ cm : MarkedIdx, c_cr (.inl cm) * termVal (.inl cm) i w) +
            ∑ l' : PrevIdx, c_cr (.inr l') * termVal (.inr l') i w :=
      Fintype.sum_sum_type _
    rw [hsplit_sum]
    dsimp only [U_row, termVal]
    rw [Finset.mul_sum]
    have h_lhs :
        ∑ ν : Word, d_cr * (tensorMat M_fac j ν * rb.out (z i w) (ν, k_q)) =
          ∑ ν : Word,
            ((∑ cm : MarkedIdx, c_cr (.inl cm) * (if cm.1 = ν p_pos then (1 : 𝓞 K) else 0)) +
              ∑ l' : PrevIdx, c_cr (.inr l') * M_fac p_pos l'.1 (ν p_pos)) *
              ((∏ p' ∈ Finset.univ.erase p_pos, M_fac p' (j p') (ν p')) * rb.out (z i w) (ν, k_q)) := by
      refine Finset.sum_congr rfl fun ν _ => ?_
      have hfac_split : tensorMat M_fac j ν =
          M_fac p_pos (j p_pos) (ν p_pos) * ∏ p' ∈ Finset.univ.erase p_pos, M_fac p' (j p') (ν p') := by
        simp only [tensorMat, Matrix.of_apply]
        exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p_pos)).symm
      have hd_ν := hd_eq (ν p_pos)
      rw [Fintype.sum_sum_type] at hd_ν
      have hcm_eq : ∑ cm : MarkedIdx, c_cr (.inl cm) * v_gen (.inl cm) (ν p_pos) =
          ∑ cm : MarkedIdx, c_cr (.inl cm) * (if cm.1 = ν p_pos then (1 : 𝓞 K) else 0) :=
        Finset.sum_congr rfl fun cm _ => by
          by_cases h : cm.1 = ν p_pos
          · rw [← h]; simp [v_gen]
          · simp [v_gen, h]
      rw [hcm_eq] at hd_ν
      rw [hfac_split, ← mul_assoc, ← mul_assoc, hd_ν, mul_assoc]
    rw [h_lhs]
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun cm _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ν _ => ?_
      by_cases h : ν p_pos = cm.1
      · simp [h]
      · simp [h, Ne.symm h]
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      have hupd : tensorMat M_fac (Function.update j p_pos l'.1) ν =
          M_fac p_pos l'.1 (ν p_pos) * ∏ p' ∈ Finset.univ.erase p_pos, M_fac p' (j p') (ν p') := by
        simp only [tensorMat, Matrix.of_apply]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p_pos), Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun p' hp' => ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hp').1]
      rw [hupd]; ring
  -- Step 4: Verify jet supply on every `x : MarkedIdx ⊕ PrevIdx`!
  refine has_jet_of_cramer_comb T Finset.univ termVal (fun i w => U_row j (z i w)) d_cr c_cr
    htensor_eq hu_inv fun x _ => ?_
  cases x with
  | inl cm =>
    -- Every packet `ν` with `ν p_pos = cm.1` carries the marker at `(levelOf L p_pos, candidate)` on
    -- at least `layer` leaves! Pick an exact subset `S_a` of cardinality `layer`!
    obtain ⟨hpos_sym, hord_ge⟩ := cm.2
    let idx_k : Fin k := ⟨((𝒜 p_pos).sym (ord p_pos cm.1)).val - 1, by omega⟩
    have hcard_ge : layer ≤ (Finset.univ.filter fun p : LeafPath tree => (slots u).marked idx_k p = true).card := by
      have hord_eq : (slots u).order idx_k =
          (Finset.univ.filter fun p : LeafPath tree => (slots u).marked idx_k p = true).card := by
        unfold MarkingSlot.order
        rw [Finset.card_filter]
      rwa [← hord_eq]
    obtain ⟨S_a, hSa_sub, hSa_card⟩ := Finset.exists_subset_card_eq hcard_ge
    let marked_a (p : LeafPath tree) : Bool := decide (p ∈ S_a)
    have hsum_ord : ∑ p : LeafPath tree, (if marked_a p then 1 else 0) = layer := by
      have h1 : ∑ p : LeafPath tree, (if marked_a p then 1 else 0) =
          (Finset.univ.filter fun p => p ∈ S_a).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun p _ => by simp [marked_a]
      rw [h1, Finset.filter_mem_eq_inter, Finset.univ_inter, hSa_card]
    have hsec_arr : ∀ (ν : Word) (p : LeafPath tree) (d : Fin a.q), (arr.R (idx ν p d)).I = ta.leafSec p := by
      intro ν p d
      have hpres : ∀ (ls : List (CorrectedRoute U (LeafPath tree × Fin a.q)))
          (cur : TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin a.q)),
          (cur.R (p, d)).I = ta.leafSec p → ((finishAt ls cur).R (p, d)).I = ta.leafSec p := by
        intro ls
        induction ls with
        | nil => intro _ h; exact h
        | cons r0 rs0 ih => intro cur h; exact ih (r0.endAt cur) ((r0.result_sector r0.order cur _).trans h)
      exact hpres _ (rawState a ta (r_of ν)) rfl
    let D_nom : Band :=
      (slots u).band.scale (exp (U.Z.t (levelOf L p_pos, .inl (candidate (levelOf L p_pos))) + θ)) (exp_pos _)
    have hjet_m := lem_C1_marker_finished_primed_of_le a ta arr idx hsec_arr rb hReady hm_sh (slots u).g⁻¹
      W z hbef hch
      (Finset.univ.filter fun ν : Word => ν p_pos = cm.1)
      (fun ν => ∏ p' ∈ Finset.univ.erase p_pos, M_fac p' (j p') (ν p'))
      marked_a
      (by rw [hsum_ord]; exact le_trans (Nat.mul_le_mul_left 2 hlay_hi) hbn)
      D_sub hε_tree (by positivity)
      (by
        rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0))]
        exact ht_H)
      hD_en
      (fun p => enlargeBand ε hε0 (D_nom.scale p.share (by unfold LeafPath.share; positivity)))
      (fun p _ => by
        refine enlargeBand_mono hε0 ?_
        have hsh_pos : 0 < p.share := by unfold LeafPath.share; positivity
        rw [show D_sub.scale (p.share * freq (U.Z.p none).v κ m_sh)
              (mul_pos hsh_pos (freq_pos hReady.pos)) =
            (D_sub.scale (freq (U.Z.p none).v κ m_sh) (freq_pos hReady.pos)).scale p.share hsh_pos by
          apply Band.ext <;> simp only [Band.lo_scale, Band.hi_scale] <;> ring]
        exact band_scale_mono hsh_pos hD_le)
      (fun ν hν p hp d => by
        have hνp : ν p_pos = cm.1 := (Finset.mem_filter.mp hν).2
        have hp_mem : p ∈ S_a := of_decide_eq_true hp
        have hp_mk : (slots u).marked idx_k p = true := (Finset.mem_filter.mp (hSa_sub hp_mem)).2
        have hl_mem :
            atLevel U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
              (fun p => Real.log p.share) candidate (symOf ν) (levelOf L p_pos) ∈
            subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
              (fun p => Real.log p.share) candidate (symOf ν) g₀ := by
          unfold subprogram program
          rw [sort_fin_ge_eq_ofFn, List.map_ofFn]
          have htake :
              (List.ofFn (atLevel U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
                (fun p => Real.log p.share) candidate (symOf ν) ∘ levelOf L)).take g₀ =
              List.ofFn fun i : Fin g₀ =>
                atLevel U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
                  (fun p => Real.log p.share) candidate (symOf ν)
                  (levelOf L ⟨i.val, lt_of_lt_of_le i.isLt hg₀⟩) := by
            apply List.ext_getElem
            · simp [Nat.min_eq_left hg₀]
            · intro i_g h1 h2; simp only [List.getElem_take, List.getElem_ofFn, Function.comp_apply]
          rw [htake, List.mem_ofFn]
          exact ⟨⟨p_pos.val, hp_built⟩, rfl⟩
        have hsym_val : (symOf ν (levelOf L p_pos)).val = idx_k.val + 1 := by
          dsimp only [symOf, idx_k]
          rw [levelOf_involutive, hνp]
          omega
        have hD_in : (slots u).band ∈ patternOfSlots σ slots (p, σ.symm (slots u).g)
            (symOf ν (levelOf L p_pos)).val := by
          rw [hsym_val]
          unfold patternOfSlots
          have hcond : 0 < idx_k.val + 1 ∧ idx_k.val + 1 ≤ k := ⟨Nat.succ_pos _, idx_k.isLt⟩
          rw [dite_eq_left hcond]
          refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
          · exact (Equiv.apply_symm_apply σ _).symm
          · have hsub : (⟨idx_k.val + 1 - 1, by omega⟩ : Fin k) = idx_k := Fin.ext (by simp)
            rwa [hsub]
        have hmk_raw := finishAt_has_pattern_marker U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
          candidate (symOf ν) _ (rawState a ta (r_of ν)) hl_mem (p, d) (σ.symm (slots u).g) hD_in hε0
        have hg_eq : σ (σ.symm (slots u).g) = (slots u).g⁻¹⁻¹ := by
          rw [Equiv.apply_symm_apply, inv_inv]
        rw [hg_eq] at hmk_raw
        exact hmk_raw)
      k_q
    rw [hsum_ord, mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0))] at hjet_m
    exact hjet_m
  | inr l' =>
    -- Earlier row `Function.update j p_pos l'.1` is tapped at height `t_j`!
    have hat_l' := hprev l'.1 l'.2
    have hU_typed : (arr.A.prod rb.E).Typed I (U_row (Function.update j p_pos l'.1)) :=
      rb.typed.post (tensorOutputs (q := a.q) M_fac 1 (fun _ => t_j) t_j
        (.inl (Function.update j p_pos l'.1, k_q))).f
    have htap : W.HasTapMod (.full I) t_j 0 (termVal (.inr l')) :=
      World.hasTapMod_of_at (hz.typed (.of_forall fun _ => hU_typed))
        (hat_l'.cool (fun _ => by simpa using ht_nn)) hat_l' (fun _ _ => by simp)
    have hceil : (T.jet I (m_sh, emb (U.Z.p none).v (slots u).g⁻¹) layer (Strip.rect b D_sub t_j)).Ceil t_j :=
      T.ceil_jet I _ _ ((Strip.le_rect ht_nn).mp le_rfl).2
    have hsup := T.supply_exact (c := .full I) hceil htap
    change W.Has ((T.jet I (m_sh, emb (U.Z.p none).v (slots u).g⁻¹) layer (Strip.rect b D_sub t_j)).raw.focus I 0) _ at hsup
    rw [Probe.focus_self] at hsup
    exact hsup

private lemma bprobe_has_finset_sup {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {I : Sector} {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {W : World L} {x : W.Val Y} (h0 : W.Has (Probe.tap (I := I) 0) x)
    {α : Type*} (s_f : Finset α) (P_f : α → BProbe L I Y)
    (hP : ∀ a ∈ s_f, W.Has (P_f a).raw x) :
    W.Has (s_f.sup P_f).raw x := by
  by_cases hne : s_f.Nonempty
  · rw [BProbe.raw_finset_sup hne]
    induction hne using Finset.Nonempty.cons_induction with
    | singleton a => rw [Finset.sup'_singleton]; exact hP a (Finset.mem_singleton_self a)
    | cons a s'' _ hs'' ih =>
      rw [Finset.sup'_cons hs'']
      exact World.has_sup.mpr ⟨hP a (Finset.mem_cons_self a s''),
        ih fun y hy => hP y (Finset.mem_cons_of_mem hy)⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]
    exact h0

set_option maxHeartbeats 1200000 in
/-- **Positive-scale tensor sweep (`lem:C5-sweep`, `spectral-main.tex` L10605–10618)**:
in ANY positive-scale `ScaledModel (U.Z.p none).v κ` with any budget `b` big enough for the
sweep energy/shifts/layers, raising the literal taps on `tensorMat M_fac *ᵥ rb.out` from `d` to `t`
in an antitone sweep order extending the product order costs at most
`I.mass * a.q * ∑ j, ((t j - d j) * (predictedWidth j + R_G) - extraCredit j)`
above `R_extra` plus the starting taps, markers, prefix taps, and shadow chain! -/
theorem lem_C5_sweep_positive [Profiles] [IsGalois ℚ K]
    {ι_s : Type*} [Fintype ι_s] {k e L J M R D : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ}
    {bad : Finset ℕ} {tree : GateTree} {σ : Fin e ≃ Gal(K/ℚ)} {η : ℝ} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (U : CorrectedAssembly (patternOfSlots σ slots) k L J bad (fun a => runAut (σ a.2)) σ
      M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (he_eq : e = Module.finrank ℚ K)
    (hL_pos : 0 < L) (hJ_pos : 0 < J) (hW : 0 < W)
    (hW_lt : W < Real.log ((U.Z.p none).v.resPrime.val : ℝ))
    (hdiscr : ‖(discr K : ℂ_[(U.Z.p none).v.resPrime])‖ = 1)
    (hε_tree : 2 * (tree.height : ℝ) * η ≤ ε)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (ord : ∀ p : Fin L, Fin (n_p p) ≃ (𝒜 p).Letter)
    (r₀ Δ_n : ℕ) (hΔ : Δ_n * L ≤ r₀) (g₀ : ℕ) (hg₀ : g₀ ≤ L)
    (candidate : Fin L → Fin J)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (hdet : ∀ p, IsUnit (M_fac p).det)
    {B_M : ℝ} (hM_bd : ∀ p i l (ρ : K →+* ℂ), ‖ρ ((M_fac p i l : 𝓞 K) : K)‖ ≤ B_M)
    (hcramer : ∀ p : Fin L,
      (((n_p p).factorial : ℝ) * (max 1 B_M) ^ (n_p p)) ^ (Module.finrank ℚ K) <
        ((U.Z.p none).v.resPrime.val : ℝ))
    (run : ∀ ν : (∀ p : Fin L, Fin (n_p p)),
      let symOf : Fin L → Fin (k + 1) :=
        fun l => (𝒜 (levelOf L l)).sym (ord (levelOf L l) (ν (levelOf L l)))
      let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card
      let x_ν := finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) candidate symOf g₀) (rawState a ta r_ν)
      TwoBand.Calibration.Period.Run x_ν.A a.δ ta (G ^ 250)
        (TwoBand.Calibration.Period.input a.δ x_ν.R (fun p d => (p, d)) a.S.M))
    {R_sh : ℝ}
    (hrun_bd : ∀ ν z k_q (ρ : K →+* ℂ),
      let symOf : Fin L → Fin (k + 1) :=
        fun l => (𝒜 (levelOf L l)).sym (ord (levelOf L l) (ν (levelOf L l)))
      let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card
      ‖ρ (((run ν).y z).coeff k_q : K)‖ ≤
        exp (a.width r_ν + (∑ p : LeafPath tree, subNominalLength U symOf g₀ hg₀ p) / (e : ℝ) + R_sh))
    (sweepOrder : (∀ p : Fin L, Fin (n_p p)) ≃ Fin (Fintype.card (∀ p : Fin L, Fin (n_p p))))
    (hord_prod : ∀ j₁ j₂ : (∀ p : Fin L, Fin (n_p p)), (∀ p, j₁ p ≤ j₂ p) → sweepOrder j₁ ≤ sweepOrder j₂)
    (d t : (∀ p : Fin L, Fin (n_p p)) → ℝ)
    (hd_nn : ∀ j, 0 ≤ d j) (hdt : ∀ j, d j ≤ t j)
    (ht_anti : ∀ j₁ j₂, sweepOrder j₁ ≤ sweepOrder j₂ → t j₂ ≤ t j₁)
    {T_P : ℝ} (ht_TP : ∀ j, t j ≤ T_P) (hTP_H : T_P ≤ G ^ 250) (hTP_top : 3 ^ tree.height * T_P ≤ G ^ 300)
    {P_L : ℕ} (hPL_pos : 0 < P_L) (hPL_ps : P_L.Coprime (U.Z.p none).v.resPrime.val)
    {κ : ℝ} (hκ : 0 < κ) (L_mod : ScaledModel (U.Z.p none).v κ) [L_mod.WindowLaws]
    (b : Budget (U.Z.p none).v.resPrime)
    (hbn : 2 * tree.numLeaves ≤ b.n)
    (hb_sh : ⌊(roundBound k (slotsNeeded (patternOfSlots σ slots) k e L J) u₀ v₀ τ W G + W) /
      Real.log ((U.Z.p none).v.resPrime.val : ℝ)⌋₊ ≤ b.shifts)
    (hb_en : ((U.Z.p none).v.resPrime.val : ℝ) *
      ((Finset.univ : Finset (Schedule.Slot U.Z.P e L J)).inf'
        (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hL_pos⟩, .inl ⟨0, hJ_pos⟩)⟩)
        (fun s => (envBand U hκ hW s).lo)) * (3 ^ tree.height * T_P) ≤ b.energy)
    -- Additional jet & residue supplies per `(j, k_q)`:
    (extraJets : ∀ (j : ∀ p : Fin L, Fin (n_p p)), Fin a.q →
      Finset (ExtraJetItem U tree g₀ hg₀ candidate (d j) (t j)))
    (hextra_disj : ∀ j k_q,
      ∀ it₁ ∈ extraJets j k_q, ∀ it₂ ∈ extraJets j k_q, it₁ ≠ it₂ →
        (it₁.level = it₂.level ∧ it₁.cand = it₂.cand ∧ it₁.emb = it₂.emb ∧ it₁.layer = it₂.layer) →
          Disjoint (it₁.subBand : Set ℝ) (it₂.subBand : Set ℝ))
    (extraRes : ∀ (j : ∀ p : Fin L, Fin (n_p p)), Fin a.q →
      ExtraResSpec K (U.Z.p none).v.resPrime P_L (d j) (t j))
    (hdom_fresh : ∀ j k_q (ρ : K →+* ℂ),
      let W₀ : ℝ := a.width r₀
      let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
      let Λ : ℝ := (g₀ : ℝ) * ∑ p : LeafPath tree, oneLevelFillerLength U p
      let D_ρ := W₀ + Λ / (e : ℝ) +
        ∑ p : Fin L, Real.log (gsDist ((M_fac p).map fun x => ρ (x : K))
          (factorScale slots (𝒜 p) (ord p) (decide (p.val < g₀)) D₀) (j p))
      let M_crt : ℕ := (U.Z.p none).v.resPrime.val ^ tree.numLeaves *
        ∏ r : (extraRes j k_q).α, ((extraRes j k_q).q r).resPrime.val
      2 * digitConstant K * (M_crt : ℝ) ≤ exp (D_ρ - Real.log (P_L : ℝ) + R_sh) ∧
      0 ≤ D_ρ - Real.log (P_L : ℝ) + R_sh + Real.log 2) :
    let Word := ∀ p : Fin L, Fin (n_p p)
    let symOf (ν : Word) (l : Fin L) : Fin (k + 1) :=
      (𝒜 (levelOf L l)).sym (ord (levelOf L l) (ν (levelOf L l)))
    let r_of (ν : Word) : ℕ :=
      r₀ - Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card
    let pkt (ν : Word) := finishAt
      (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) candidate (symOf ν) g₀) (rawState a ta (r_of ν))
    let arr := piMarkerState pkt
    let idx := fun (ν : Word) (p : LeafPath tree) (d : Fin a.q) => (ν, p, d)
    let f_mat := fun (_ : Word) => a.S.M
    let rb : TwoBand.Calibration.Period.Original arr.R a.δ ta idx f_mat (G ^ 250) :=
      (family_of_runs run).choose
    let U_row (jk : Word × Fin a.q) (w : arr.X × rb.U) : 𝓞 K :=
      ∑ ν : Word, tensorMat M_fac jk.1 ν * rb.out w (ν, jk.2)
    let T := TwoBand.Jets.buildFrame L_mod b hκ
    let R_base : Read L_mod.series (fun _ => arr.A.prod rb.E) :=
      ((TwoBand.Calibration.Period.before arr.R (G ^ 300)).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (tensorOutputs M_fac P_L d T_P) rb.typed).read L_mod ⊔
      rb.C.read L_mod.series 1
    let R_top : Read L_mod.series (fun _ => arr.A.prod rb.E) :=
      ((TwoBand.Calibration.Period.before arr.R (G ^ 300)).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (tensorOutputs M_fac P_L t T_P) rb.typed).read L_mod ⊔
      rb.C.read L_mod.series 1
    let Idx := Lex (Fin (Fintype.card Word) × Fin a.q)
    let wordOf (x : Idx) : Word := sweepOrder.symm (ofLex x).1
    ∀ (R_extra : Read L_mod.series (fun _ => arr.A.prod rb.E)),
      let bef (j : Word) (k_q : Fin a.q) :=
        SweepCost.before (R_extra ⊔ R_base)
          (fun x : Idx => U_row (wordOf x, (ofLex x).2))
          (fun x : Idx => d (wordOf x))
          (fun x : Idx => t (wordOf x))
          (toLex (sweepOrder j, k_q))
      -- Extra jet supplies in `L_mod`:
      (∀ (j : Word) (k_q : Fin a.q) (it : ExtraJetItem U tree g₀ hg₀ candidate (d j) (t j)),
          it ∈ extraJets j k_q →
          ∀ {m_sh : ℕ} (_hm : m_sh ≤ b.shifts) (D_sub : Band),
          D_sub.scale (((U.Z.p none).v.resPrime.val : ℝ) ^ m_sh)
            (pow_pos (one_pos.trans (prime_gt (U.Z.p none).v.resPrime)) _) ≤ it.bandAt hκ →
          D_sub.hi * (3 ^ tree.height * T_P) ≤ b.energy →
          ∀ (W : World L_mod.series) (z : W.Val (fun _ => arr.X × rb.U)),
            W.Sees (bef j k_q) z →
            W.Has (T.jet I (m_sh, it.emb) it.layer (Strip.rect b D_sub it.height)).raw
              (T.push W (fun i w => U_row (j, k_q) (z i w)))) →
      -- Extra residue supplies in `L_mod`:
      (∀ (j : Word) (k_q : Fin a.q) (r : (extraRes j k_q).α),
          Read.tap (up ((extraRes j k_q).height r)) (L := L_mod.series)
            (A := fun _ => arr.A.prod rb.E)
            (fun _ w => OAI.NumberTheory.Beal.Width.Res.red ((extraRes j k_q).q r) (U_row (j, k_q) w)) ≤
          bef j k_q) →
      (R_extra ⊔ R_top).cost ≤ (R_extra ⊔ R_base).cost +
        Asymptotic.const L_mod.U (I.mass * ∑ j : Word, ∑ k_q : Fin a.q,
          ((t j - d j) * (predictedWidth slots 𝒜 n_p ord (fun p => decide (p.val < g₀))
              (a.width r₀) (Real.log (P_L : ℝ)) (((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ))
              M_fac j +
            (Module.finrank ℚ K : ℝ) * (R_sh + Real.log 2 + 7)) -
          ((∑ it ∈ extraJets j k_q, (it.height - d j) * it.subBand.len) +
            (extraRes j k_q).credit))) := by
  intro Word symOf r_of pkt arr idx f_mat rb U_row T R_base R_top Idx wordOf R_extra bef hextra_jet hextra_res
  let _ : Fintype (arr.X × rb.U) := Fintype.ofFinite _
  let p_s := (U.Z.p none).v.resPrime
  let l₀ : ℝ := (Finset.univ : Finset (Schedule.Slot U.Z.P e L J)).inf'
    (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hL_pos⟩, .inl ⟨0, hJ_pos⟩)⟩)
    (fun s => (envBand U hκ hW s).lo)
  have hl₀ : 0 < l₀ :=
    (Finset.lt_inf'_iff _).mpr fun s _ => (envBand U hκ hW s).pos
  have hReady : Ready T := ⟨hκ, TwoBand.Jets.buildFrame_realized L_mod b hκ⟩
  have hε0 : 0 ≤ ε := le_trans (by have := ta.η_pos; positivity) hε_tree
  have hU_typed (jk : Word × Fin a.q) : (arr.A.prod rb.E).Typed I (U_row jk) :=
    rb.typed.post (tensorOutputs (q := a.q) M_fac P_L d T_P (.inl jk)).f
  -- Period pieces covering ALL slot envelopes of `U.Z`!
  have : Nonempty (LeafPath tree × Fin e) :=
    ⟨⟨Classical.arbitrary _, ⟨0, by rw [he_eq]; exact Module.finrank_pos⟩⟩⟩
  obtain ⟨pieces, hpieces_sub, hpieces_sh, hpieces_cov, hpieces_disj⟩ :=
    slot_envelope_pieces U hL_pos hJ_pos hW hW_lt hκ
  have hsh_le (s : Schedule.Slot U.Z.P e L J) (c : PeriodPiece p_s l₀ hl₀) (hc : c ∈ pieces s) :
      c.shift ≤ b.shifts := by
    have h1 := hpieces_sh s c hc
    have hlogp : 0 < Real.log (p_s.val : ℝ) := log_prime_pos p_s
    have h2 : (c.shift : ℝ) ≤ (roundBound k (slotsNeeded (patternOfSlots σ slots) k e L J) u₀ v₀ τ W G + W) /
        Real.log (p_s.val : ℝ) := (le_div_iff₀ hlogp).mpr h1
    exact (Nat.le_floor h2).trans hb_sh
  have hper_en (h_top : ℝ) (hh : h_top ≤ 3 ^ tree.height * T_P) {D_sub : Band}
      (hD : D_sub ≤ Strip.period p_s l₀ hl₀) : D_sub.hi * h_top ≤ b.energy := by
    have hDhi : D_sub.hi ≤ (p_s.val : ℝ) * l₀ := (Band.le_iff.mp hD).2
    have hnn : 0 ≤ 3 ^ tree.height * T_P := by
      have hT0 : 0 ≤ T_P := (hd_nn (Classical.arbitrary _)).trans ((hdt _).trans (ht_TP _))
      positivity
    calc D_sub.hi * h_top
        ≤ D_sub.hi * (3 ^ tree.height * T_P) := mul_le_mul_of_nonneg_left hh D_sub.hi_pos.le
      _ ≤ ((p_s.val : ℝ) * l₀) * (3 ^ tree.height * T_P) := mul_le_mul_of_nonneg_right hDhi hnn
      _ ≤ b.energy := hb_en
  -- All `(slot, piece)` pairs as a finite index type `PieceIdx`!
  let PieceIdx := Σ s : Schedule.Slot U.Z.P e L J, {c : PeriodPiece p_s l₀ hl₀ // c ∈ pieces s}
  have hPieceDisj : ((Finset.univ : Finset PieceIdx) : Set PieceIdx).Pairwise
      (fun a₁ a₂ => Disjoint (a₁.2.1.band : Set ℝ) (a₂.2.1.band : Set ℝ)) := by
    intro a₁ _ a₂ _ hne
    refine hpieces_disj a₁.1 a₂.1 a₁.2.1 a₁.2.2 a₂.2.1 a₂.2.2 ?_
    by_cases hs : a₁.1 = a₂.1
    · right
      intro hc
      apply hne
      cases a₁ with | mk s₁ c₁ =>
      cases a₂ with | mk s₂ c₂ =>
      dsimp only at hs hc
      subst hs
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hc))
    · exact Or.inl hs
  -- Helper: every filler band lies inside `envBand`!
  have hfill_le_env (l : Fin L) (p : LeafPath tree) (j_e : Fin e)
      {fi : Filler e} (hfi : fi ∈ (U.Z.P (p, j_e)).pieces e k) :
      (logBand (U.Z.t (l, .inr ⟨(p, j_e), ⟨fi, hfi⟩⟩)) ((U.Z.P (p, j_e)).width fi) 0).scale
          κ⁻¹ (inv_pos.mpr hκ) ≤
        envBand U hκ hW (l, .inr ⟨(p, j_e), ⟨fi, hfi⟩⟩) := by
    have hw_pos : 0 < (U.Z.P (p, j_e)).width fi :=
      (U.Z.P (p, j_e)).piece_bounds U.Z.placed.degree le_rfl fi hfi |>.1
    have hw_le : (U.Z.P (p, j_e)).width fi ≤ W :=
      (U.Z.widths ⟨(p, j_e), ⟨fi, hfi⟩⟩).2
    rw [Band.le_iff]
    simp only [envBand, Band.lo_scale, Band.hi_scale, logBand_lo _ hw_pos le_rfl,
      logBand_hi _ hw_pos le_rfl, sub_zero, add_zero, inv_mul_eq_div]
    exact ⟨le_rfl, div_le_div_of_nonneg_right (exp_le_exp.mpr (add_le_add le_rfl hw_le)) hκ.le⟩
  -- Helper: every active slot band `(slots u).band` (for any `u` occurring in `patternOfSlots`) lies in `envBand`!
  have hslot_le_env (l : Fin L) (j_cand : Fin J) (u : ι_s) (i_k : Fin k) (p : LeafPath tree)
      (hmk_u : (slots u).marked i_k p = true) :
      ((slots u).band.scale (exp (U.Z.t (l, .inl j_cand) + θ)) (exp_pos _)).scale
          κ⁻¹ (inv_pos.mpr hκ) ≤
        envBand U hκ hW (l, .inl j_cand) := by
    have hD_in : (slots u).band ∈ patternOfSlots σ slots (p, σ.symm (slots u).g) (i_k.val + 1) := by
      unfold patternOfSlots
      rw [dite_eq_left ⟨Nat.succ_pos _, i_k.isLt⟩]
      refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
      · exact (Equiv.apply_symm_apply σ _).symm
      · have hsub : (⟨i_k.val + 1 - 1, by omega⟩ : Fin k) = i_k := Fin.ext (by simp)
        rwa [hsub]
    have hact := U.Z.actual (p, σ.symm (slots u).g) (i_k.val + 1) i_k.isLt
    have hstart : θ + Real.log (slots u).band.lo ∈ ((U.Z.P (p, σ.symm (slots u).g)).pat (i_k.val + 1)).starts := by
      rw [hact.1]; exact Finset.mem_image_of_mem _ hD_in
    have hbd := ((U.Z.P (p, σ.symm (slots u).g)).pat (i_k.val + 1)).bounds _ hstart
    rw [hact.2.1 _ hD_in, Band.len_eq] at hbd
    have hH_le : periods Fresh.weight U.Z.p 0 ≤ W := U.Z.placed.fit 0 (Nat.zero_le k)
    rw [Band.le_iff]
    simp only [envBand, Band.lo_scale, Band.hi_scale, inv_mul_eq_div]
    constructor
    · refine div_le_div_of_nonneg_right ?_ hκ.le
      have h1 : exp (U.Z.t (l, .inl j_cand)) ≤ exp (U.Z.t (l, .inl j_cand) + θ) * (slots u).band.lo := by
        rw [← exp_log (slots u).band.pos, ← exp_add]
        exact exp_le_exp.mpr (by linarith [hbd.1])
      exact h1
    · refine div_le_div_of_nonneg_right ?_ hκ.le
      have h2 : exp (U.Z.t (l, .inl j_cand) + θ) * (slots u).band.hi ≤ exp (U.Z.t (l, .inl j_cand) + W) := by
        rw [← exp_log (slots u).band.hi_pos, ← exp_add]
        exact exp_le_exp.mpr (by linarith [hbd.2, hH_le])
      exact h2
  -- Build `ShiftedStep` for every `jk : Idx`!
  let W₀ : ℝ := a.width r₀
  let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
  let Λ : ℝ := (g₀ : ℝ) * ∑ p : LeafPath tree, oneLevelFillerLength U p
  let priceOf (jk : Idx) : ℝ :=
    predictedWidth slots 𝒜 n_p ord (fun p => decide (p.val < g₀)) W₀ (Real.log (P_L : ℝ)) D₀
      M_fac (wordOf jk)
  let extraOf (jk : Idx) : ℝ :=
    (∑ it ∈ extraJets (wordOf jk) (ofLex jk).2, (it.height - d (wordOf jk)) * it.subBand.len) +
      (extraRes (wordOf jk) (ofLex jk).2).credit
  let slack : ℝ := (Module.finrank ℚ K : ℝ) * (R_sh + Real.log 2 + 7)
  have hstep_ex (jk : Idx) :
      ∃ step : ShiftedStep L_mod.series (arr.A.prod rb.E) I (U_row (wordOf jk, (ofLex jk).2)) (t (wordOf jk)),
        step.need ≤
          SweepCost.before (R_extra ⊔ R_base)
            (fun x : Idx => U_row (wordOf x, (ofLex x).2))
            (fun x : Idx => d (wordOf x))
            (fun x : Idx => t (wordOf x)) jk ∧
        step.Budgeted (d (wordOf jk)) (priceOf jk) slack (extraOf jk) := by
    let j : Word := wordOf jk
    let k_q : Fin a.q := (ofLex jk).2
    have hjk_eq : toLex (sweepOrder j, k_q) = jk := by
      dsimp only [j, k_q, wordOf]
      rw [Equiv.apply_symm_apply]
      rfl
    have hbef_eq :
        SweepCost.before (R_extra ⊔ R_base)
          (fun x : Idx => U_row (wordOf x, (ofLex x).2))
          (fun x : Idx => d (wordOf x))
          (fun x : Idx => t (wordOf x)) jk = bef j k_q := by
      dsimp only [bef]; rw [hjk_eq]
    rw [hbef_eq]
    have hd_j : 0 ≤ d j := hd_nn j
    have hdt_j : d j ≤ t j := hdt j
    have ht_j : 0 ≤ t j := hd_j.trans hdt_j
    have ht_TP_j : t j ≤ T_P := ht_TP j
    have ht_H_j : t j ≤ G ^ 250 := ht_TP_j.trans hTP_H
    have ht_top_j : 3 ^ tree.height * t j ≤ G ^ 300 :=
      (mul_le_mul_of_nonneg_left ht_TP_j (by positivity)).trans hTP_top
    have h3_ge : (1 : ℝ) ≤ (3 : ℝ) ^ tree.height := one_le_pow₀ (by norm_num)
    have ht_3TP : t j ≤ 3 ^ tree.height * T_P :=
      ht_TP_j.trans (le_mul_of_one_le_left (ht_j.trans ht_TP_j) h3_ge)
    -- Step A: For each `pi : PieceIdx`, `ρ : K →+* ℂ_[p_s]`, `a_idx < tree.numLeaves`,
    -- define the strip `fStrip pi ρ a_idx` (a supremum of pairwise disjoint sub-band rects on `pi.2.1.band`)!
    let isBuiltPos (l : Fin L) : Prop := (levelOf L l).val < g₀
    -- Sub-strips at `(pi, ρ, a_idx)`:
    -- Case 1: `pi.1 = (l, .inr ⟨(p, j_e), ⟨fi, hfi⟩⟩)` with `isBuiltPos l`, `ρ = emb v_s (σ j_e)⁻¹`, `a_idx = 0`:
    --   filler sub-band rect at height `t j`.
    -- Case 2: `pi.1 = (l, .inl j_cand)` with `isBuiltPos l` and `j_cand = candidate l`:
    --   sup over `u : ι_s` with `emb v_s (slots u).g⁻¹ = ρ` and `lastPivot ... (a_idx + 1) (j p_pos) = 1`
    --   of `Strip.rect b D_u (t j)`.
    -- Case 3: `pi.1 = (l, .inl j_cand)` NOT built candidate:
    --   sup over `it ∈ extraJets j k_q` with `(it.level, it.cand, it.emb, it.layer) = (l, j_cand, ρ, a_idx + 1)`
    --   of `Strip.rect b D_it it.height`.
    let fillBandAt (l : Fin L) (p : LeafPath tree) (j_e : Fin e) {fi : Filler e}
        (hfi : fi ∈ (U.Z.P (p, j_e)).pieces e k) : Band :=
      (logBand (U.Z.t (l, .inr ⟨(p, j_e), ⟨fi, hfi⟩⟩)) ((U.Z.P (p, j_e)).width fi) 0).scale
        κ⁻¹ (inv_pos.mpr hκ)
    let pivBandAt (l : Fin L) (j_cand : Fin J) (u : ι_s) : Band :=
      ((slots u).band.scale (exp (U.Z.t (l, .inl j_cand) + θ)) (exp_pos _)).scale
        κ⁻¹ (inv_pos.mpr hκ)
    let fStrip (pi : PieceIdx) (ρ : K →+* ℂ_[p_s]) (a_idx : ℕ) : Strip b :=
      match pi.1 with
      | (l, .inr ⟨⟨p, j_e⟩, ⟨fi, hfi⟩⟩) =>
        if isBuiltPos l ∧ ρ = emb (U.Z.p none).v (σ j_e)⁻¹ ∧ a_idx = 0 then
          (bandPieceSub (fillBandAt l p j_e hfi) pi.2.1).elim ⊥ (fun D => Strip.rect b D (t j))
        else ⊥
      | (l, .inl j_cand) =>
        if isBuiltPos l ∧ j_cand = candidate l then
          let p_pos := levelOf L l
          Finset.univ.sup fun u : ι_s =>
            if ρ = emb (U.Z.p none).v (slots u).g⁻¹ ∧
                lastPivot (factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true (a_idx + 1) (M_fac p_pos))
                  (j p_pos) = 1 then
              (bandPieceSub (pivBandAt l j_cand u) pi.2.1).elim ⊥ (fun D => Strip.rect b D (t j))
            else ⊥
        else
          (extraJets j k_q).sup fun it =>
            if it.level = l ∧ it.cand = j_cand ∧ it.emb = ρ ∧ it.layer = a_idx + 1 then
              (bandPieceSub (it.bandAt hκ) pi.2.1).elim ⊥ (fun D => Strip.rect b D it.height)
            else ⊥
    let gEnv (pi : PieceIdx) : Strip b := Strip.rect b pi.2.1.band (t j)
    have hgEnv_on (pi : PieceIdx) : (gEnv pi).On pi.2.1.band :=
      ((Strip.le_rect ht_j).mp le_rfl).1
    have hfStrip_le (pi : PieceIdx) (ρ : K →+* ℂ_[p_s]) (a_idx : ℕ) :
        fStrip pi ρ a_idx ≤ gEnv pi := by
      rcases pi with ⟨⟨l, slot_r⟩, c⟩
      cases slot_r with
      | inr lab =>
        rcases lab with ⟨⟨p, j_e⟩, ⟨fi, hfi⟩⟩
        dsimp only [fStrip, gEnv]
        split_ifs with hc
        · cases hsub : bandPieceSub (fillBandAt l p j_e hfi) c.1 with
          | none => exact bot_le
          | some D =>
            simp only [Option.elim_some]
            refine (Strip.le_rect ht_j).mpr
              ⟨((Strip.le_rect ht_j).mp le_rfl).1.mono (bandPieceSub_le_piece _ _ hsub),
                ((Strip.le_rect ht_j).mp le_rfl).2⟩
        · exact bot_le
      | inl j_cand =>
        dsimp only [fStrip, gEnv]
        split_ifs with hc
        · refine Finset.sup_le fun u _ => ?_
          split_ifs
          · cases hsub : bandPieceSub (pivBandAt l j_cand u) c.1 with
            | none => exact bot_le
            | some D =>
              simp only [Option.elim_some]
              refine (Strip.le_rect ht_j).mpr
                ⟨((Strip.le_rect ht_j).mp le_rfl).1.mono (bandPieceSub_le_piece _ _ hsub),
                  ((Strip.le_rect ht_j).mp le_rfl).2⟩
          · exact bot_le
        · refine Finset.sup_le fun it _ => ?_
          split_ifs
          · cases hsub : bandPieceSub (it.bandAt hκ) c.1 with
            | none => exact bot_le
            | some D =>
              simp only [Option.elim_some]
              have hit_nn : 0 ≤ it.height := hd_j.trans it.height_lo
              refine (Strip.le_rect ht_j).mpr
                ⟨((Strip.le_rect hit_nn).mp le_rfl).1.mono (bandPieceSub_le_piece _ _ hsub),
                  ((Strip.le_rect hit_nn).mp le_rfl).2.mono it.height_hi⟩
          · exact bot_le
    -- Define the combined jet probe `A_probe`!
    let A_probe : BProbe L_mod.series I T.X :=
      Finset.univ.sup fun pi : PieceIdx =>
        Finset.univ.sup fun ρ : K →+* ℂ_[p_s] =>
          (Finset.range tree.numLeaves).sup fun a_idx =>
            T.jet I (pi.2.1.shift, ρ) (a_idx + 1) (fStrip pi ρ a_idx)
    have hA_ceil : A_probe.Ceil (t j) := by
      refine BProbe.ceil_finset_sup ht_j fun pi _ => BProbe.ceil_finset_sup ht_j fun ρ _ =>
        BProbe.ceil_finset_sup ht_j fun a_idx _ => ?_
      exact T.ceil_jet I _ _ (((Strip.le_rect ht_j).mp (hfStrip_le pi ρ a_idx)).2)
    let perStrip : Strip b := Strip.rect b (Strip.period p_s l₀ hl₀) (t j)
    have hper_simple : perStrip.Simple :=
      ((Strip.le_rect ht_j).mp le_rfl).1.simple (by simp [Strip.period, p_s])
    have hA_within : A_probe ≤
        shiftedBlock T I tree.numLeaves Finset.univ (fun pi : PieceIdx => pi.2.1.shift)
          (fun pi : PieceIdx => pi.2.1.band) perStrip := by
      refine Finset.sup_le fun pi _ => Finset.sup_le fun ρ _ => Finset.sup_le fun a_idx ha => ?_
      have ha_lt : a_idx < tree.numLeaves := Finset.mem_range.mp ha
      refine le_trans (T.jet_le_block I (pi.2.1.shift, ρ) (a_idx + 1) (fStrip pi ρ a_idx)) ?_
      refine le_trans (block_le_block_of_le T I pi.2.1.shift ha_lt (fStrip pi ρ a_idx)) ?_
      have hcut : fStrip pi ρ a_idx ≤ perStrip.cut pi.2.1.band := by
        refine (hfStrip_le pi ρ a_idx).trans ?_
        -- `gEnv pi = Strip.rect b pi.2.1.band (t j) ≤ perStrip.cut pi.2.1.band`!
        intro r
        by_cases hr : r ∈ pi.2.1.band
        · rw [perStrip.cut_of_mem hr]
          have hrect_le : Strip.rect b pi.2.1.band (t j) ≤ perStrip :=
            (Strip.le_rect ht_j).mpr
              ⟨((Strip.le_rect ht_j).mp le_rfl).1.mono pi.2.1.sub_period,
                ((Strip.le_rect ht_j).mp le_rfl).2⟩
          exact hrect_le r
        · rw [hgEnv_on pi hr]; exact (perStrip.cut _).nonneg r
      refine le_trans (T.block_mono I pi.2.1.shift tree.numLeaves hcut) ?_
      exact le_trans (Finset.le_sup (f := fun pi : PieceIdx =>
        T.block I pi.2.1.shift tree.numLeaves (perStrip.cut pi.2.1.band)) (Finset.mem_univ pi))
        le_sup_left
    let D_tile : ShiftedTile L_mod.series I K :=
      ⟨p_s, b, TwoBand.Jets.fontainePrism p_s K, T, tree.numLeaves, by omega,
        PieceIdx, Finset.univ, fun pi => pi.2.1.shift, fun pi _ => hsh_le pi.1 pi.2.1 pi.2.2,
        fun pi => pi.2.1.band, hPieceDisj, perStrip, hper_simple, A_probe, hA_within⟩
    -- Step B: Compute `(A_probe.cool (d j)).cap ≥ (t j - d j) * (Λ + ∑ p, J_{p, j p}) + extraJetCredit`!
    have hA_cap :
        (t j - d j) * (Λ + ∑ p : Fin L, factorPivotCount slots (𝒜 p) (ord p) (decide (p.val < g₀))
            (M_fac p) (j p)) +
          (∑ it ∈ extraJets j k_q, (it.height - d j) * it.subBand.len) ≤
        (A_probe.cool (d j)).cap := by
      have hcool_ge (pi : PieceIdx) (ρ : K →+* ℂ_[p_s]) (a_idx : ℕ) (ha : a_idx < tree.numLeaves) :
          T.jet I (pi.2.1.shift, ρ) (a_idx + 1) ((fStrip pi ρ a_idx).cool (d j)) ≤ A_probe.cool (d j) := by
        rw [← T.jet_cool I (pi.2.1.shift, ρ) (a_idx + 1) (fStrip pi ρ a_idx) hd_j]
        refine bprobe_cool_mono ?_ (d j)
        have h1 : T.jet I (pi.2.1.shift, ρ) (a_idx + 1) (fStrip pi ρ a_idx) ≤
            (Finset.range tree.numLeaves).sup fun a_idx =>
              T.jet I (pi.2.1.shift, ρ) (a_idx + 1) (fStrip pi ρ a_idx) :=
          Finset.le_sup (f := fun a_idx =>
            T.jet I (pi.2.1.shift, ρ) (a_idx + 1) (fStrip pi ρ a_idx)) (Finset.mem_range.mpr ha)
        have h2 : ((Finset.range tree.numLeaves).sup fun a_idx =>
              T.jet I (pi.2.1.shift, ρ) (a_idx + 1) (fStrip pi ρ a_idx)) ≤
            Finset.univ.sup fun ρ => (Finset.range tree.numLeaves).sup fun a_idx =>
              T.jet I (pi.2.1.shift, ρ) (a_idx + 1) (fStrip pi ρ a_idx) :=
          Finset.le_sup (f := fun ρ => (Finset.range tree.numLeaves).sup fun a_idx =>
            T.jet I (pi.2.1.shift, ρ) (a_idx + 1) (fStrip pi ρ a_idx)) (Finset.mem_univ ρ)
        have h3 : (Finset.univ.sup fun ρ => (Finset.range tree.numLeaves).sup fun a_idx =>
              T.jet I (pi.2.1.shift, ρ) (a_idx + 1) (fStrip pi ρ a_idx)) ≤ A_probe :=
          Finset.le_sup (f := fun pi : PieceIdx => Finset.univ.sup fun ρ =>
            (Finset.range tree.numLeaves).sup fun a_idx =>
              T.jet I (pi.2.1.shift, ρ) (a_idx + 1) (fStrip pi ρ a_idx)) (Finset.mem_univ pi)
        exact h1.trans (h2.trans h3)
      have hlc := shifted_layer_credit T I hdiscr hbn Finset.univ
        (fun pi : PieceIdx => pi.2.1.shift) (fun pi : PieceIdx => pi.2.1.band)
        (fun pi _ => hsh_le pi.1 pi.2.1 pi.2.2) hPieceDisj
        gEnv (fun pi _ => hgEnv_on pi)
        (fun pi ρ a_idx => (fStrip pi ρ a_idx).cool (d j))
        (fun pi _ ρ a_idx _ => (strip_cool_le (fStrip pi ρ a_idx) hd_j).trans (hfStrip_le pi ρ a_idx))
        (fun pi _ ρ a_idx ha => hcool_ge pi ρ a_idx ha)
      refine le_trans ?_ hlc
      -- Evaluate the sum over `PieceIdx` by grouping by `s : Schedule.Slot U.Z.P e L J`!
      rw [Fintype.sum_sigma]
      have hslot_lower (s : Schedule.Slot U.Z.P e L J) :
          (match s with
          | (l, .inr ⟨⟨p, j_e⟩, ⟨fi, hfi⟩⟩) =>
            if isBuiltPos l then (t j - d j) * (U.Z.P (p, j_e)).width fi else 0
          | (l, .inl j_cand) =>
            if isBuiltPos l ∧ j_cand = candidate l then
              (t j - d j) * factorPivotCount slots (𝒜 (levelOf L l)) (ord (levelOf L l)) true
                (M_fac (levelOf L l)) (j (levelOf L l))
            else
              ∑ it ∈ (extraJets j k_q).filter (fun it => it.level = l ∧ it.cand = j_cand),
                (it.height - d j) * it.subBand.len) ≤
          ∑ c : {c : PeriodPiece p_s l₀ hl₀ // c ∈ pieces s},
            ∑ ρ : K →+* ℂ_[p_s], ∑ a_idx ∈ Finset.range tree.numLeaves,
              ((fStrip ⟨s, c⟩ ρ a_idx).cool (d j)).area := by
        have htree_pos : 0 < tree.numLeaves := by
          rw [← LeafPath.card_eq_numLeaves]; exact Fintype.card_pos
        cases s with
        | mk l slot_r =>
          cases slot_r with
          | inr lab =>
            rcases lab with ⟨⟨p, j_e⟩, ⟨fi, hfi⟩⟩
            dsimp only
            by_cases hblt : isBuiltPos l
            · rw [ite_eq_left hblt]
              have hterm_c (c : {c : PeriodPiece p_s l₀ hl₀ // c ∈ pieces (l, .inr ⟨⟨p, j_e⟩, ⟨fi, hfi⟩⟩)}) :
                  (t j - d j) * (bandPieceSub (fillBandAt l p j_e hfi) c.1).elim 0 Band.len ≤
                    ∑ ρ : K →+* ℂ_[p_s], ∑ a_idx ∈ Finset.range tree.numLeaves,
                      ((fStrip ⟨(l, .inr ⟨⟨p, j_e⟩, ⟨fi, hfi⟩⟩), c⟩ ρ a_idx).cool (d j)).area := by
                refine le_trans ?_ (Finset.single_le_sum
                  (fun _ _ => Finset.sum_nonneg fun _ _ => strip_area_nonneg _)
                  (Finset.mem_univ (emb (U.Z.p none).v (σ j_e)⁻¹)))
                refine le_trans ?_ (Finset.single_le_sum
                  (fun _ _ => strip_area_nonneg _) (Finset.mem_range.mpr htree_pos))
                dsimp only [fStrip]
                rw [ite_eq_left ⟨hblt, rfl, rfl⟩]
                cases hsub : bandPieceSub (fillBandAt l p j_e hfi) c.1 with
                | none =>
                  simp only [Option.elim_none, mul_zero]
                  exact strip_area_nonneg _
                | some D =>
                  simp only [Option.elim_some]
                  rw [strip_rect_cool_area D hd_j hdt_j
                    (hper_en (t j) ht_3TP ((bandPieceSub_le_piece _ _ hsub).trans c.1.sub_period))]
              refine le_trans ?_ (Finset.sum_le_sum fun c _ => hterm_c c)
              rw [← Finset.mul_sum, Finset.sum_coe_sort (pieces _)
                (fun c => (bandPieceSub (fillBandAt l p j_e hfi) c).elim 0 Band.len),
                hpieces_cov _ _ (hfill_le_env l p j_e hfi)]
              have hlen_fill : (fillBandAt l p j_e hfi).len = (U.Z.P (p, j_e)).width fi := by
                have hw_pos : 0 < (U.Z.P (p, j_e)).width fi :=
                  (U.Z.P (p, j_e)).piece_bounds U.Z.placed.degree le_rfl fi hfi |>.1
                dsimp only [fillBandAt]
                rw [Band.len_scale, Band.len_eq, logBand_lo _ hw_pos le_rfl,
                  logBand_hi _ hw_pos le_rfl, log_exp, log_exp]
                ring
              rw [hlen_fill]
            · rw [ite_eq_right hblt]
              exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => strip_area_nonneg _
          | inl j_cand =>
            dsimp only
            by_cases hblt : isBuiltPos l ∧ j_cand = candidate l
            · rw [ite_eq_left hblt]
              let p_pos := levelOf L l
              -- On each `(c, ρ, a_idx)`, the active `u`'s have pairwise disjoint sub-bands!
              have hterm_inner (c : {c : PeriodPiece p_s l₀ hl₀ // c ∈ pieces (l, .inl j_cand)})
                  (ρ : K →+* ℂ_[p_s]) (a_idx : ℕ) :
                  (t j - d j) * ∑ u : ι_s,
                    (if ρ = emb (U.Z.p none).v (slots u).g⁻¹ ∧
                        lastPivot (factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true (a_idx + 1) (M_fac p_pos))
                          (j p_pos) = 1 then
                      (bandPieceSub (pivBandAt l j_cand u) c.1).elim 0 Band.len
                    else 0) ≤
                  ((fStrip ⟨(l, .inl j_cand), c⟩ ρ a_idx).cool (d j)).area := by
                let fu (u : ι_s) : Strip b :=
                  if ρ = emb (U.Z.p none).v (slots u).g⁻¹ ∧
                      lastPivot (factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true (a_idx + 1) (M_fac p_pos))
                        (j p_pos) = 1 then
                    (bandPieceSub (pivBandAt l j_cand u) c.1).elim ⊥ (fun D => Strip.rect b D (t j))
                  else ⊥
                have hcool_sup : (Finset.univ.sup fu).cool (d j) =
                    Finset.univ.sup fun u : ι_s => (fu u).cool (d j) :=
                  strip_cool_finset_sup Finset.univ fu hd_j
                have hf_eq : fStrip ⟨(l, .inl j_cand), c⟩ ρ a_idx = Finset.univ.sup fu := by
                  dsimp only [fStrip]; rw [ite_eq_left hblt]
                rw [hf_eq, hcool_sup]
                have hdisj_fu : ((Finset.univ : Finset ι_s) : Set ι_s).Pairwise
                    (fun u₁ u₂ => Disjoint ((fu u₁).cool (d j)) ((fu u₂).cool (d j))) := by
                  intro u₁ _ u₂ _ hne
                  dsimp only [fu]
                  split_ifs with h1 h2
                  · cases hb1 : bandPieceSub (pivBandAt l j_cand u₁) c.1 with
                    | none => simp [strip_cool_bot hd_j]
                    | some D₁ =>
                      cases hb2 : bandPieceSub (pivBandAt l j_cand u₂) c.1 with
                      | none => simp [strip_cool_bot hd_j]
                      | some D₂ =>
                        simp only [Option.elim_some]
                        have hg_eq : (slots u₁).g = (slots u₂).g :=
                          inv_injective (emb_inj (U.Z.p none).v (h1.1.symm.trans h2.1))
                        have hd_piv : Disjoint (pivBandAt l j_cand u₁ : Set ℝ) (pivBandAt l j_cand u₂ : Set ℝ) := by
                          have hds := hdisj u₁ u₂ hne hg_eq
                          have hsc := band_disjoint_scale (exp_pos (U.Z.t (l, .inl j_cand) + θ)) hds
                          exact band_disjoint_scale (inv_pos.mpr hκ) hsc
                        have hd_D := bandPieceSub_disjoint hd_piv c.1 hb1 hb2
                        exact ((((Strip.le_rect ht_j).mp (strip_cool_le (Strip.rect b D₁ (t j)) hd_j)).1).disjoint
                          (((Strip.le_rect ht_j).mp (strip_cool_le (Strip.rect b D₂ (t j)) hd_j)).1) hd_D)
                  · simp [strip_cool_bot hd_j]
                  · simp [strip_cool_bot hd_j]
                  · simp [strip_cool_bot hd_j]
                rw [strip_area_finset_sup_disjoint Finset.univ (fun u => (fu u).cool (d j)) hdisj_fu,
                  Finset.mul_sum]
                refine Finset.sum_le_sum fun u _ => ?_
                dsimp only [fu]
                split_ifs with hu
                · cases hb : bandPieceSub (pivBandAt l j_cand u) c.1 with
                  | none =>
                    simp only [Option.elim_none, mul_zero]
                    exact strip_area_nonneg _
                  | some D =>
                    simp only [Option.elim_some]
                    rw [strip_rect_cool_area D hd_j hdt_j
                      (hper_en (t j) ht_3TP ((bandPieceSub_le_piece _ _ hb).trans c.1.sub_period))]
                · simp only [mul_zero]; exact strip_area_nonneg _
              have hsum_step :
                  ∑ c : {c : PeriodPiece p_s l₀ hl₀ // c ∈ pieces (l, .inl j_cand)},
                    ∑ ρ : K →+* ℂ_[p_s], ∑ a_idx ∈ Finset.range tree.numLeaves,
                      (t j - d j) * ∑ u : ι_s,
                        (if ρ = emb (U.Z.p none).v (slots u).g⁻¹ ∧
                            lastPivot (factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true (a_idx + 1) (M_fac p_pos))
                              (j p_pos) = 1 then
                          (bandPieceSub (pivBandAt l j_cand u) c.1).elim 0 Band.len
                        else 0) ≤
                  ∑ c : {c : PeriodPiece p_s l₀ hl₀ // c ∈ pieces (l, .inl j_cand)},
                    ∑ ρ : K →+* ℂ_[p_s], ∑ a_idx ∈ Finset.range tree.numLeaves,
                      ((fStrip ⟨(l, .inl j_cand), c⟩ ρ a_idx).cool (d j)).area :=
                Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun ρ _ =>
                  Finset.sum_le_sum fun a_idx _ => hterm_inner c ρ a_idx
              refine le_trans ?_ hsum_step
              -- Swap sums to evaluate `∑ c, bandPieceSub (pivBandAt u) c = (slots u).band.len`!
              apply le_of_eq
              unfold factorPivotCount
              rw [Finset.mul_sum]
              -- Swap `c`, `ρ`, `a_idx`, `u` on the RHS!
              rw [Finset.sum_comm]
              have hrhs_swap :
                  (∑ ρ : K →+* ℂ_[p_s], ∑ c : {c : PeriodPiece p_s l₀ hl₀ // c ∈ pieces (l, .inl j_cand)},
                    ∑ a_idx ∈ Finset.range tree.numLeaves, ∑ u : ι_s,
                      if ρ = emb (U.Z.p none).v (slots u).g⁻¹ ∧
                          lastPivot (factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true (a_idx + 1) (M_fac p_pos))
                            (j p_pos) = 1 then
                        (t j - d j) * (bandPieceSub (pivBandAt l j_cand u) c.1).elim 0 Band.len
                      else 0) =
                  ∑ u : ι_s, (t j - d j) * ((slots u).band.len *
                    ∑ a ∈ Finset.Icc 1 tree.numLeaves,
                      (lastPivot (factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true a (M_fac p_pos))
                        (j p_pos) : ℝ)) := by
                have hinner_a (ρ : K →+* ℂ_[p_s])
                    (c : {c : PeriodPiece p_s l₀ hl₀ // c ∈ pieces (l, .inl j_cand)}) :
                    (∑ a_idx ∈ Finset.range tree.numLeaves, ∑ u : ι_s,
                      if ρ = emb (U.Z.p none).v (slots u).g⁻¹ ∧
                          lastPivot (factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true (a_idx + 1) (M_fac p_pos))
                            (j p_pos) = 1 then
                        (t j - d j) * (bandPieceSub (pivBandAt l j_cand u) c.1).elim 0 Band.len
                      else 0) =
                    ∑ u : ι_s, ∑ a_idx ∈ Finset.range tree.numLeaves,
                      if ρ = emb (U.Z.p none).v (slots u).g⁻¹ ∧
                          lastPivot (factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true (a_idx + 1) (M_fac p_pos))
                            (j p_pos) = 1 then
                        (t j - d j) * (bandPieceSub (pivBandAt l j_cand u) c.1).elim 0 Band.len
                      else 0 := Finset.sum_comm
                simp_rw [hinner_a]
                have hswap_c (ρ : K →+* ℂ_[p_s]) :
                    (∑ c : {c : PeriodPiece p_s l₀ hl₀ // c ∈ pieces (l, .inl j_cand)}, ∑ u : ι_s,
                      ∑ a_idx ∈ Finset.range tree.numLeaves,
                        if ρ = emb (U.Z.p none).v (slots u).g⁻¹ ∧
                            lastPivot (factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true (a_idx + 1) (M_fac p_pos))
                              (j p_pos) = 1 then
                          (t j - d j) * (bandPieceSub (pivBandAt l j_cand u) c.1).elim 0 Band.len
                        else 0) =
                    ∑ u : ι_s, ∑ c : {c : PeriodPiece p_s l₀ hl₀ // c ∈ pieces (l, .inl j_cand)},
                      ∑ a_idx ∈ Finset.range tree.numLeaves,
                        if ρ = emb (U.Z.p none).v (slots u).g⁻¹ ∧
                            lastPivot (factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true (a_idx + 1) (M_fac p_pos))
                              (j p_pos) = 1 then
                          (t j - d j) * (bandPieceSub (pivBandAt l j_cand u) c.1).elim 0 Band.len
                        else 0 := Finset.sum_comm
                simp_rw [hswap_c]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u _ => ?_
                have huniq_ρ :
                    (∑ ρ : K →+* ℂ_[p_s], ∑ c : {c : PeriodPiece p_s l₀ hl₀ // c ∈ pieces (l, .inl j_cand)},
                      ∑ a_idx ∈ Finset.range tree.numLeaves,
                        if ρ = emb (U.Z.p none).v (slots u).g⁻¹ ∧
                            lastPivot (factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true (a_idx + 1) (M_fac p_pos))
                              (j p_pos) = 1 then
                          (t j - d j) * (bandPieceSub (pivBandAt l j_cand u) c.1).elim 0 Band.len
                        else 0) =
                    ∑ c : {c : PeriodPiece p_s l₀ hl₀ // c ∈ pieces (l, .inl j_cand)},
                      ∑ a_idx ∈ Finset.range tree.numLeaves,
                        if lastPivot (factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true (a_idx + 1) (M_fac p_pos))
                            (j p_pos) = 1 then
                          (t j - d j) * (bandPieceSub (pivBandAt l j_cand u) c.1).elim 0 Band.len
                        else 0 := by
                  rw [Finset.sum_eq_single (emb (U.Z.p none).v (slots u).g⁻¹)]
                  · simp
                  · intro ρ _ hne
                    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
                    rw [ite_eq_right (fun h => hne h.1)]
                  · intro h; exact (h (Finset.mem_univ _)).elim
                rw [huniq_ρ, Finset.sum_comm]
                -- Reindex `Finset.range tree.numLeaves` to `Finset.Icc 1 tree.numLeaves` via `a_idx ↦ a_idx + 1`!
                have hreidx_icc :
                    (∑ a ∈ Finset.Icc 1 tree.numLeaves,
                      (lastPivot (factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true a (M_fac p_pos))
                        (j p_pos) : ℝ)) =
                    ∑ a_idx ∈ Finset.range tree.numLeaves,
                      (lastPivot (factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true (a_idx + 1) (M_fac p_pos))
                        (j p_pos) : ℝ) := by
                  refine (Finset.sum_nbij (fun a_idx => a_idx + 1) ?_ ?_ ?_ (fun _ _ => rfl)).symm
                  · intro a_idx ha; rw [Finset.mem_Icc]; have := Finset.mem_range.mp ha; omega
                  · intro a₁ _ a₂ _ h; dsimp only at h; omega
                  · intro a ha; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ha
                    exact ⟨a - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
                rw [hreidx_icc, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a_idx _ => ?_
                -- Notice `lastPivot V l` is 0 or 1!
                have hlp01 : lastPivot (factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true (a_idx + 1) (M_fac p_pos))
                    (j p_pos) = 0 ∨
                    lastPivot (factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true (a_idx + 1) (M_fac p_pos))
                      (j p_pos) = 1 := by
                  have h01 := lastPivot_eq (factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true (a_idx + 1) (M_fac p_pos))
                    (j p_pos)
                  split_ifs at h01
                  · right; exact_mod_cast h01
                  · left; exact_mod_cast h01
                rcases hlp01 with h0 | h1
                · simp [h0]
                · simp_rw [ite_eq_left h1]
                  rw [h1, Nat.cast_one, mul_one, ← Finset.mul_sum]
                  -- Since `lastPivot = 1` at `a_idx + 1 ≥ 1`, `markedSubspace` is nonzero, so `u` has at least one marked leaf!
                  have hex_mk : ∃ (i_k : Fin k) (p : LeafPath tree), (slots u).marked i_k p = true := by
                    by_contra hno
                    push Not at hno
                    have hbot : markedSubspace (slots u) (𝒜 p_pos) (ord p_pos) true (a_idx + 1) = ⊥ := by
                      unfold markedSubspace; rw [ite_eq_left rfl]
                      rw [Submodule.span_eq_bot]
                      rintro _ ⟨c_f, ⟨hpos_c, hord_c⟩, rfl⟩
                      let i_k : Fin k := ⟨((𝒜 p_pos).sym (ord p_pos c_f)).val - 1, by omega⟩
                      have hord0 : (slots u).order i_k = 0 := by
                        unfold MarkingSlot.order
                        exact Finset.sum_eq_zero fun p _ => by
                          have hfalse : (slots u).marked i_k p = false :=
                            Bool.eq_false_iff.mpr (hno i_k p)
                          simp [hfalse]
                      have hord_c' : a_idx + 1 ≤ (slots u).order i_k := hord_c
                      omega
                    have hfp_bot : factorPivotSpace (slots u) (𝒜 p_pos) (ord p_pos) true (a_idx + 1) (M_fac p_pos) = ⊥ := by
                      unfold factorPivotSpace; rw [hbot, Submodule.map_bot]
                    rw [hfp_bot] at h1
                    have hlp0 : (lastPivot (⊥ : Submodule K (Fin (n_p p_pos) → K)) (j p_pos) : ℝ) = 0 := by
                      rw [lastPivot_eq, ite_eq_right]
                      rintro ⟨v, hv, _, hne⟩
                      exact hne (congrFun ((Submodule.mem_bot K).mp hv) _)
                    have hlp0' : lastPivot (⊥ : Submodule K (Fin (n_p p_pos) → K)) (j p_pos) = 0 := by
                      exact_mod_cast hlp0
                    omega
                  obtain ⟨i_k, p_mk, hp_mk⟩ := hex_mk
                  rw [Finset.sum_coe_sort (pieces _)
                    (fun c => (bandPieceSub (pivBandAt l j_cand u) c).elim 0 Band.len),
                    hpieces_cov _ _ (hslot_le_env l j_cand u i_k p_mk hp_mk)]
                  rw [Band.len_scale, Band.len_scale]
              rw [← hrhs_swap]
              refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun c _ =>
                Finset.sum_congr rfl fun a_idx _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
            · -- Unused candidate slot: credit from `extraJets j k_q`!
              rw [ite_eq_right hblt]
              have hterm_ex (c : {c : PeriodPiece p_s l₀ hl₀ // c ∈ pieces (l, .inl j_cand)})
                  (ρ : K →+* ℂ_[p_s]) (a_idx : ℕ) :
                  (∑ it ∈ (extraJets j k_q).filter (fun it =>
                      it.level = l ∧ it.cand = j_cand ∧ it.emb = ρ ∧ it.layer = a_idx + 1),
                    (it.height - d j) * (bandPieceSub (it.bandAt hκ) c.1).elim 0 Band.len) ≤
                  ((fStrip ⟨(l, .inl j_cand), c⟩ ρ a_idx).cool (d j)).area := by
                let fit (it : ExtraJetItem U tree g₀ hg₀ candidate (d j) (t j)) : Strip b :=
                  if it.level = l ∧ it.cand = j_cand ∧ it.emb = ρ ∧ it.layer = a_idx + 1 then
                    (bandPieceSub (it.bandAt hκ) c.1).elim ⊥ (fun D => Strip.rect b D it.height)
                  else ⊥
                have hf_eq : fStrip ⟨(l, .inl j_cand), c⟩ ρ a_idx = (extraJets j k_q).sup fit := by
                  dsimp only [fStrip]; rw [ite_eq_right hblt]
                have hcool_sup : ((extraJets j k_q).sup fit).cool (d j) =
                    (extraJets j k_q).sup fun it => (fit it).cool (d j) :=
                  strip_cool_finset_sup (extraJets j k_q) fit hd_j
                rw [hf_eq, hcool_sup]
                have hdisj_fit : (extraJets j k_q : Set (ExtraJetItem U tree g₀ hg₀ candidate (d j) (t j))).Pairwise
                    (fun it₁ it₂ => Disjoint ((fit it₁).cool (d j)) ((fit it₂).cool (d j))) := by
                  intro it₁ hit₁ it₂ hit₂ hne
                  dsimp only [fit]
                  split_ifs with h1 h2
                  · cases hb1 : bandPieceSub (it₁.bandAt hκ) c.1 with
                    | none => simp [strip_cool_bot hd_j]
                    | some D₁ =>
                      cases hb2 : bandPieceSub (it₂.bandAt hκ) c.1 with
                      | none => simp [strip_cool_bot hd_j]
                      | some D₂ =>
                        simp only [Option.elim_some]
                        have hds := hextra_disj j k_q it₁ hit₁ it₂ hit₂ hne
                          ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm,
                           h1.2.2.1.trans h2.2.2.1.symm, h1.2.2.2.trans h2.2.2.2.symm⟩
                        have hd_at : Disjoint (it₁.bandAt hκ : Set ℝ) (it₂.bandAt hκ : Set ℝ) := by
                          have hteq : U.Z.t (it₁.level, .inl it₁.cand) = U.Z.t (it₂.level, .inl it₂.cand) := by
                            rw [h1.1, h1.2.1, h2.1, h2.2.1]
                          have hb2_eq : it₂.bandAt hκ =
                              (it₂.subBand.scale (exp (U.Z.t (it₁.level, .inl it₁.cand))) (exp_pos _)).scale
                                κ⁻¹ (inv_pos.mpr hκ) := by
                            apply Band.ext <;> simp only [ExtraJetItem.bandAt, Band.lo_scale, Band.hi_scale, hteq]
                          rw [hb2_eq]
                          exact band_disjoint_scale (inv_pos.mpr hκ)
                            (band_disjoint_scale (exp_pos _) hds)
                        have hd_D := bandPieceSub_disjoint hd_at c.1 hb1 hb2
                        exact ((((Strip.le_rect (hd_j.trans it₁.height_lo)).mp
                            (strip_cool_le (Strip.rect b D₁ it₁.height) hd_j)).1).disjoint
                          (((Strip.le_rect (hd_j.trans it₂.height_lo)).mp
                            (strip_cool_le (Strip.rect b D₂ it₂.height) hd_j)).1) hd_D)
                  · simp [strip_cool_bot hd_j]
                  · simp [strip_cool_bot hd_j]
                  · simp [strip_cool_bot hd_j]
                rw [strip_area_finset_sup_disjoint (extraJets j k_q) (fun it => (fit it).cool (d j)) hdisj_fit,
                  Finset.sum_filter]
                refine Finset.sum_le_sum fun it _ => ?_
                dsimp only [fit]
                split_ifs with hit
                · cases hb : bandPieceSub (it.bandAt hκ) c.1 with
                  | none =>
                    simp only [Option.elim_none, mul_zero]
                    exact strip_area_nonneg _
                  | some D =>
                    simp only [Option.elim_some]
                    rw [strip_rect_cool_area D hd_j it.height_lo
                      (hper_en it.height (it.height_hi.trans ht_3TP)
                        ((bandPieceSub_le_piece _ _ hb).trans c.1.sub_period))]
                · exact strip_area_nonneg _
              refine le_trans ?_ (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun ρ _ =>
                Finset.sum_le_sum fun a_idx _ => hterm_ex c ρ a_idx)
              apply le_of_eq
              -- Swap sums and collapse `(ρ, a_idx, c)` for each `it`!
              have hswap1 :
                  (∑ c : {c : PeriodPiece p_s l₀ hl₀ // c ∈ pieces (l, .inl j_cand)},
                    ∑ ρ : K →+* ℂ_[p_s], ∑ a_idx ∈ Finset.range tree.numLeaves,
                      ∑ it ∈ (extraJets j k_q).filter (fun it =>
                          it.level = l ∧ it.cand = j_cand ∧ it.emb = ρ ∧ it.layer = a_idx + 1),
                        (it.height - d j) * (bandPieceSub (it.bandAt hκ) c.1).elim 0 Band.len) =
                  ∑ it ∈ (extraJets j k_q).filter (fun it => it.level = l ∧ it.cand = j_cand),
                    (it.height - d j) * ∑ c : {c : PeriodPiece p_s l₀ hl₀ // c ∈ pieces (l, .inl j_cand)},
                      (bandPieceSub (it.bandAt hκ) c.1).elim 0 Band.len := by
                have hinner_c (c : {c : PeriodPiece p_s l₀ hl₀ // c ∈ pieces (l, .inl j_cand)}) :
                    (∑ ρ : K →+* ℂ_[p_s], ∑ a_idx ∈ Finset.range tree.numLeaves,
                      ∑ it ∈ (extraJets j k_q).filter (fun it =>
                          it.level = l ∧ it.cand = j_cand ∧ it.emb = ρ ∧ it.layer = a_idx + 1),
                        (it.height - d j) * (bandPieceSub (it.bandAt hκ) c.1).elim 0 Band.len) =
                    ∑ it ∈ (extraJets j k_q).filter (fun it => it.level = l ∧ it.cand = j_cand),
                      (it.height - d j) * (bandPieceSub (it.bandAt hκ) c.1).elim 0 Band.len := by
                  simp_rw [Finset.sum_filter]
                  have hsw :
                      (∑ ρ : K →+* ℂ_[p_s], ∑ a_idx ∈ Finset.range tree.numLeaves, ∑ it ∈ extraJets j k_q,
                        if it.level = l ∧ it.cand = j_cand ∧ it.emb = ρ ∧ it.layer = a_idx + 1 then
                          (it.height - d j) * (bandPieceSub (it.bandAt hκ) c.1).elim 0 Band.len
                        else 0) =
                      ∑ it ∈ extraJets j k_q, ∑ ρ : K →+* ℂ_[p_s], ∑ a_idx ∈ Finset.range tree.numLeaves,
                        if it.level = l ∧ it.cand = j_cand ∧ it.emb = ρ ∧ it.layer = a_idx + 1 then
                          (it.height - d j) * (bandPieceSub (it.bandAt hκ) c.1).elim 0 Band.len
                        else 0 := by
                    calc _ = ∑ ρ : K →+* ℂ_[p_s], ∑ it ∈ extraJets j k_q, ∑ a_idx ∈ Finset.range tree.numLeaves, _ :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                      _ = _ := Finset.sum_comm
                  rw [hsw]
                  refine Finset.sum_congr rfl fun it _ => ?_
                  by_cases hlc : it.level = l ∧ it.cand = j_cand
                  · rw [ite_eq_left hlc]
                    rw [Finset.sum_eq_single it.emb]
                    · rw [Finset.sum_eq_single (it.layer - 1)]
                      · have hlay : it.layer = (it.layer - 1) + 1 := by have := it.layer_lo; omega
                        rw [ite_eq_left ⟨hlc.1, hlc.2, rfl, hlay⟩]
                      · intro a_idx _ hne
                        have hneq : it.layer ≠ a_idx + 1 := by have := it.layer_lo; omega
                        rw [ite_eq_right (fun h => hneq h.2.2.2)]
                      · intro hnot
                        exfalso; apply hnot
                        rw [Finset.mem_range]; have := it.layer_lo; have := it.layer_hi; omega
                    · intro ρ _ hne
                      refine Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => hne h.2.2.1.symm)
                    · intro h; exact (h (Finset.mem_univ _)).elim
                  · rw [ite_eq_right hlc]
                    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
                    rw [ite_eq_right (fun h => hlc ⟨h.1, h.2.1⟩)]
                simp_rw [hinner_c]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun it _ => (Finset.mul_sum _ _ _).symm
              rw [hswap1]
              refine Finset.sum_congr rfl fun it hit => ?_
              have hlc := (Finset.mem_filter.mp hit).2
              have hcov := hpieces_cov (l, .inl j_cand) (it.bandAt hκ)
                (by rw [← hlc.1, ← hlc.2]; exact it.bandAt_le_env hκ hW)
              rw [Finset.sum_coe_sort (pieces _) (fun c => (bandPieceSub (it.bandAt hκ) c).elim 0 Band.len),
                hcov]
              dsimp only [ExtraJetItem.bandAt]
              rw [Band.len_scale, Band.len_scale]
      refine le_trans ?_ (Finset.sum_le_sum fun s _ => hslot_lower s)
      -- Sum `match s` over `Schedule.Slot = Fin L × (Fin J ⊕ Label)`!
      apply le_of_eq
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
      -- Rearrange: fillers (`inr`) + built pivots (`inl`, built) + extra jets (`inl`, unused)!
      have hfill_total :
          (∑ l : Fin L, ∑ lab : Schedule.Label U.Z.P e,
            if isBuiltPos l then (t j - d j) * (U.Z.P lab.1).width lab.2.1 else 0) =
          (t j - d j) * Λ := by
        have hinner (l : Fin L) :
            (∑ lab : Schedule.Label U.Z.P e,
              if isBuiltPos l then (t j - d j) * (U.Z.P lab.1).width lab.2.1 else 0) =
            if isBuiltPos l then (t j - d j) * ∑ p : LeafPath tree, oneLevelFillerLength U p else 0 := by
          by_cases hblt : isBuiltPos l
          · simp only [hblt, ↓reduceIte, ← Finset.mul_sum]
            congr 1
            rw [Fintype.sum_sigma, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [oneLevelFillerLength_eq_sum_pieces U p]
            refine Finset.sum_congr rfl fun j_e _ => ?_
            dsimp only
            exact Finset.sum_coe_sort ((U.Z.P (p, j_e)).pieces e k) (fun fi => (U.Z.P (p, j_e)).width fi)
          · rw [ite_eq_right hblt]
            exact Finset.sum_eq_zero fun _ _ => ite_eq_right hblt
        simp_rw [hinner]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard_built : (Finset.univ.filter fun l : Fin L => isBuiltPos l).card = g₀ := by
          have hbij : (Finset.univ.filter fun l : Fin L => isBuiltPos l) =
              Finset.univ.image (fun i : Fin g₀ => levelOf L ⟨i.val, lt_of_lt_of_le i.isLt hg₀⟩) := by
            ext l
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, isBuiltPos]
            constructor
            · intro hlt
              exact ⟨⟨(levelOf L l).val, hlt⟩, levelOf_involutive L l⟩
            · rintro ⟨i, rfl⟩
              rw [levelOf_involutive]; exact i.isLt
          rw [hbij, Finset.card_image_of_injective _ (fun i₁ i₂ h => by
            have hv : (⟨i₁.val, lt_of_lt_of_le i₁.isLt hg₀⟩ : Fin L).val =
                (⟨i₂.val, lt_of_lt_of_le i₂.isLt hg₀⟩ : Fin L).val :=
              congrArg Fin.val (levelOf_injective L h)
            exact Fin.ext hv), Finset.card_univ, Fintype.card_fin]
        rw [hcard_built]; dsimp only [Λ]; ring
      have hcand_total :
          (∑ l : Fin L, ∑ j_cand : Fin J,
            if isBuiltPos l ∧ j_cand = candidate l then
              (t j - d j) * factorPivotCount slots (𝒜 (levelOf L l)) (ord (levelOf L l)) true
                (M_fac (levelOf L l)) (j (levelOf L l))
            else
              ∑ it ∈ (extraJets j k_q).filter (fun it => it.level = l ∧ it.cand = j_cand),
                (it.height - d j) * it.subBand.len) =
          (t j - d j) * (∑ p : Fin L, factorPivotCount slots (𝒜 p) (ord p) (decide (p.val < g₀))
              (M_fac p) (j p)) +
            ∑ it ∈ extraJets j k_q, (it.height - d j) * it.subBand.len := by
        -- Split `if cond then A else B = (if cond then A else 0) + (if ¬cond then B else 0)`!
        have hsplit (l : Fin L) (j_cand : Fin J) :
            (if isBuiltPos l ∧ j_cand = candidate l then
              (t j - d j) * factorPivotCount slots (𝒜 (levelOf L l)) (ord (levelOf L l)) true
                (M_fac (levelOf L l)) (j (levelOf L l))
            else
              ∑ it ∈ (extraJets j k_q).filter (fun it => it.level = l ∧ it.cand = j_cand),
                (it.height - d j) * it.subBand.len) =
            (if isBuiltPos l ∧ j_cand = candidate l then
              (t j - d j) * factorPivotCount slots (𝒜 (levelOf L l)) (ord (levelOf L l)) true
                (M_fac (levelOf L l)) (j (levelOf L l))
            else 0) +
            (∑ it ∈ (extraJets j k_q).filter (fun it => it.level = l ∧ it.cand = j_cand),
              (it.height - d j) * it.subBand.len) := by
          by_cases hc : isBuiltPos l ∧ j_cand = candidate l
          · rw [ite_eq_left hc, ite_eq_left hc]
            have hemp : (extraJets j k_q).filter (fun it => it.level = l ∧ it.cand = j_cand) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro it _ ⟨hl_eq, hj_eq⟩
              have hblt := hc.1
              have hne := it.unused ⟨(levelOf L l).val, hblt⟩
              apply hne
              have hl_inv : levelOf L ⟨(levelOf L l).val, lt_of_lt_of_le hblt hg₀⟩ = l :=
                levelOf_involutive L l
              rw [hl_inv]
              exact Prod.ext hl_eq (hj_eq.trans hc.2)
            rw [hemp, Finset.sum_empty, add_zero]
          · rw [ite_eq_right hc, ite_eq_right hc, zero_add]
        simp_rw [hsplit, Finset.sum_add_distrib]
        congr 1
        · -- Built pivots sum via `levelOf L` equivalence!
          have hinner_j (l : Fin L) :
              (∑ j_cand : Fin J,
                if isBuiltPos l ∧ j_cand = candidate l then
                  (t j - d j) * factorPivotCount slots (𝒜 (levelOf L l)) (ord (levelOf L l)) true
                    (M_fac (levelOf L l)) (j (levelOf L l))
                else 0) =
              if isBuiltPos l then
                (t j - d j) * factorPivotCount slots (𝒜 (levelOf L l)) (ord (levelOf L l)) true
                  (M_fac (levelOf L l)) (j (levelOf L l))
              else 0 := by
            rw [Finset.sum_eq_single (candidate l)]
            · simp
            · intro j_cand _ hne; simp [hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          simp_rw [hinner_j]
          let eLvl : Fin L ≃ Fin L :=
            ⟨levelOf L, levelOf L, levelOf_involutive L, levelOf_involutive L⟩
          rw [Fintype.sum_equiv eLvl _ (fun p : Fin L =>
              (t j - d j) * factorPivotCount slots (𝒜 p) (ord p) (decide (p.val < g₀)) (M_fac p) (j p))]
          · rw [Finset.mul_sum]
          · intro l
            change (if (levelOf L l).val < g₀ then _ else 0) =
              (t j - d j) * factorPivotCount slots (𝒜 (levelOf L l)) (ord (levelOf L l))
                (decide ((levelOf L l).val < g₀)) (M_fac (levelOf L l)) (j (levelOf L l))
            by_cases hlt : (levelOf L l).val < g₀
            · simp [hlt]
            · rw [ite_eq_right hlt, decide_eq_false hlt]
              have h0 : factorPivotCount slots (𝒜 (levelOf L l)) (ord (levelOf L l)) false
                  (M_fac (levelOf L l)) (j (levelOf L l)) = 0 := by
                unfold factorPivotCount factorPivotSpace markedSubspace
                refine Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ ?_
                refine Finset.sum_eq_zero fun a _ => ?_
                simp only [Bool.false_eq_true, ↓reduceIte, Submodule.map_bot]
                rw [lastPivot_eq, ite_eq_right]
                rintro ⟨v, hv, _, hne⟩
                exact hne (congrFun ((Submodule.mem_bot K).mp hv) _)
              rw [h0, mul_zero]
        · -- Extra jets partition over `(l, j_cand) : Fin L × Fin J`!
          simp_rw [Finset.sum_filter]
          have hswap_in (l : Fin L) :
              (∑ j_cand : Fin J, ∑ it ∈ extraJets j k_q,
                if it.level = l ∧ it.cand = j_cand then (it.height - d j) * it.subBand.len else 0) =
              ∑ it ∈ extraJets j k_q, ∑ j_cand : Fin J,
                if it.level = l ∧ it.cand = j_cand then (it.height - d j) * it.subBand.len else 0 :=
            Finset.sum_comm
          simp_rw [hswap_in]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun it _ => ?_
          rw [Finset.sum_eq_single it.level]
          · rw [Finset.sum_eq_single it.cand]
            · simp
            · intro j' _ hne; rw [ite_eq_right (fun h => hne h.2.symm)]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro l' _ hne
            exact Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => hne h.1.symm)
          · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hfill_total, hcand_total]; ring
    -- Step C: Construct CRT lifts `z_crt`, `plus_crt`, auxiliary probe `aux`, and Gram-Schmidt `est`!
    obtain ⟨z_crt, plus_crt, hz_mod, hplus_res, hcrt_bd⟩ :=
      crt_lift_modO_res p_s tree.numLeaves (extraRes j k_q).q (extraRes j k_q).inj
        (extraRes j k_q).ne_sweep hPL_ps (extraRes j k_q).coprime_PL
    let aux_probe := resAuxProbe L_mod.series I (extraRes j k_q).q (extraRes j k_q).height
    have haux_ceil : aux_probe.Ceil (t j) :=
      resAuxProbe_ceil L_mod.series I (extraRes j k_q).q (extraRes j k_q).height ht_j
        (extraRes j k_q).height_hi
    have haux_cap : (aux_probe.cool (d j)).cap = (extraRes j k_q).credit :=
      resAuxProbe_cool_cap L_mod.series I (extraRes j k_q).q (extraRes j k_q).height hd_j
        (extraRes j k_q).height_lo
    let _ : Fintype D_tile.Digits := Fintype.ofFinite _
    let z_comb : D_tile.Digits × (∀ r : (extraRes j k_q).α, OAI.NumberTheory.Beal.Width.Res ((extraRes j k_q).q r)) → 𝓞 K :=
      fun t => z_crt t.1 + plus_crt t.2
    let M_crt : ℕ := p_s.val ^ tree.numLeaves *
      ∏ r : (extraRes j k_q).α, ((extraRes j k_q).q r).resPrime.val
    obtain ⟨est, hs_nn, hmoment⟩ := sweep_gram_schmidt_moment slots hdisj U he_eq a ta 𝒜 n_p ord
      r₀ Δ_n hΔ g₀ hg₀ candidate M_fac hdet run hrun_bd sweepOrder hord_prod hPL_pos z_comb
      (fun y ρ => hcrt_bd y.1 y.2 ρ) j k_q (hdom_fresh j k_q)
    let redAux : 𝓞 K →+ (∀ r : (extraRes j k_q).α, OAI.NumberTheory.Beal.Width.Res ((extraRes j k_q).q r)) :=
      { toFun := fun x r => OAI.NumberTheory.Beal.Width.Res.red ((extraRes j k_q).q r) x
        map_zero' := by ext r; simp
        map_add' := fun x y => by ext r; simp }
    let label_j : (arr.X × rb.U) → (ModO K P_L × ({j' : Word // sweepOrder j' < sweepOrder j} → 𝓞 K)) :=
      fun w => (modO P_L (U_row (j, k_q) w), fun j' => U_row (j'.1, k_q) w)
    have hlabel_typed : (arr.A.prod rb.E).Typed I label_j := by
      intro x y hxy
      refine Prod.ext (congrArg (modO P_L) (hU_typed (j, k_q) hxy)) ?_
      exact funext fun j' => hU_typed (j'.1, k_q) hxy
    have hlabel_congr : ∀ x x', label_j x = label_j x' →
        (P_L : 𝓞 K) ∣ U_row (j, k_q) x - U_row (j, k_q) x' := by
      intro x x' h
      have hm : modO P_L (U_row (j, k_q) x) = modO P_L (U_row (j, k_q) x') := congrArg Prod.fst h
      rw [← modO_eq_zero, map_sub, hm, sub_self]
    let step : ShiftedStep L_mod.series (arr.A.prod rb.E) I (U_row (j, k_q)) (t j) :=
      { D := D_tile
        ceil := hA_ceil
        P := (P_L : 𝓞 K)
        nz := Nat.cast_ne_zero.mpr hPL_pos.ne'
        z := z_crt
        lift := hz_mod
        F := ∀ r : (extraRes j k_q).α, OAI.NumberTheory.Beal.Width.Res ((extraRes j k_q).q r)
        aux := aux_probe
        auxCeil := haux_ceil
        reduce := redAux
        plus := plus_crt
        auxLift := fun y t => funext fun r => hplus_res y t r
        Z := ModO K P_L × ({j' : Word // sweepOrder j' < sweepOrder j} → 𝓞 K)
        label := label_j
        typed := hlabel_typed
        congr := hlabel_congr
        est := est
        s := fun ρ => W₀ + Λ / (e : ℝ) +
          (∑ p : Fin L, Real.log (gsDist ((M_fac p).map fun x => ρ (x : K))
            (factorScale slots (𝒜 p) (ord p) (decide (p.val < g₀)) D₀) (j p))) -
          Real.log (P_L : ℝ) + R_sh + Real.log 2
        nonneg := hs_nn
        moment := fun ρ => hmoment ρ }
    refine ⟨step, ?_, ?_⟩
    · -- Step D: Prove `step.need ≤ bef j k_q`!
      refine sup_le ?_ ?_
      · -- `ask (t j) label_j ≤ bef j k_q`: prefix mod `P_L` (from `R_base`) + earlier rows `j' < j` (from `bef`)!
        refine Read.le_iff.mpr fun W z hz_see => ?_
        have hz_ass := hz_see.assigns
        rw [SweepCost.ask, World.sees_tap]
        refine ⟨hz_ass, ?_⟩
        -- Extract `R_base` seeing from `bef j k_q`!
        have hbase_le : R_base ≤ bef j k_q :=
          le_trans le_sup_right (le_trans le_sup_left le_sup_left)
        have hbase_see := hz_see.mono hbase_le
        rw [World.sees_sup, Test.read_add, World.sees_sup, TwoBand.Calibration.Period.sees_outputs] at hbase_see
        have hpref_at : W.At (up (t j)) (fun i w => modO P_L (U_row (j, k_q) (z i w))) := by
          have hat_sum : ∀ (s_w : Finset Word) (f_w : Word → W.Val (fun _ => ModO K P_L)),
              (∀ ν ∈ s_w, W.At (up (t j)) (f_w ν)) →
              W.At (up (t j)) (fun i w => ∑ ν ∈ s_w, f_w ν i w) := by
            intro s_w f_w hf_w
            induction s_w using Finset.cons_induction with
            | empty =>
              exact (W.at_const (up (t j)) (fun _ => (0 : ModO K P_L))).congr
                (.of_forall fun _ => funext fun _ => by simp)
            | cons a s' has ih =>
              exact ((hf_w a (Finset.mem_cons_self a s')).add
                (ih fun b hb => hf_w b (Finset.mem_cons_of_mem hb))).congr
                (.of_forall fun i => funext fun w => (Finset.sum_cons (f := fun b => f_w b i w) has).symm)
          refine (hat_sum Finset.univ (fun ν i w => modO P_L (tensorMat M_fac j ν) *
              modO P_L (rb.out (z i w) (ν, k_q))) fun ν _ => ?_).congr
            (.of_forall fun i => funext fun w => by
              dsimp only [U_row]; rw [map_sum]; simp_rw [map_mul])
          have hpr : W.At (up T_P) (fun i w => modO P_L (rb.out (z i w) (ν, k_q))) :=
            hbase_see.1.2.2 (.inr (ν, k_q))
          exact (hpr.cool (fun _ => by simpa using ht_TP_j)).map
            (fun _ v => modO P_L (tensorMat M_fac j ν) * v)
        have hprev_at (j' : {j' : Word // sweepOrder j' < sweepOrder j}) :
            W.At (up (t j)) (fun i w => U_row (j'.1, k_q) (z i w)) := by
          have hlt_lex : toLex (sweepOrder j'.1, k_q) < toLex (sweepOrder j, k_q) :=
            Prod.Lex.toLex_lt_toLex.mpr (Or.inl j'.2)
          have hle_bef : SweepCost.ask (t j'.1) (U_row (j'.1, k_q)) ≤ bef j k_q := by
            refine le_trans ?_ le_sup_right
            have hmem := Finset.le_sup
              (s := (Finset.univ : Finset Idx).filter (· < toLex (sweepOrder j, k_q)))
              (f := fun x : Idx => SweepCost.ask (L := L_mod.series) (A := arr.A.prod rb.E)
                (t (wordOf x)) (U_row (wordOf x, (ofLex x).2)))
              (Finset.mem_filter.mpr ⟨Finset.mem_univ (toLex (sweepOrder j'.1, k_q)), hlt_lex⟩)
            simpa only [wordOf, ofLex_toLex, Equiv.symm_apply_apply] using hmem
          have hsee_j' := (World.sees_tap.mp (hz_see.mono hle_bef)).2
          exact hsee_j'.cool (fun _ => by simpa using ht_anti j'.1 j j'.2.le)
        exact hpref_at.pair (World.at_pi.mpr hprev_at)
      · -- Jet probe + auxiliary residue probe supply!
        -- Split `D.D.measured.raw.prod D.aux.raw` into `D.D.measured.raw` and `D.aux.raw`!
        refine Read.le_iff.mpr fun W z hz_see => ?_
        have hz_ass := hz_see.assigns
        have htyp_comb : ∀ i : L_mod.ι, (arr.A.prod rb.E).Typed I
            (SweepCost.combined (fun _ => step.D.reduce) step.reduce i ∘ U_row (j, k_q)) :=
          fun i => (hU_typed (j, k_q)).post (SweepCost.combined (fun _ => step.D.reduce) step.reduce i)
        change W.Sees ((step.D.measured.raw.prod step.aux.raw).read (fun i =>
          SweepCost.combined (fun _ => step.D.reduce) step.reduce i ∘ U_row (j, k_q))) z
        rw [World.sees_read (.of_forall htyp_comb)]
        refine ⟨hz_ass, World.has_prod.mpr ⟨?_, ?_⟩⟩
        · -- Jet probe `D_tile.measured = A_probe.pull T.lit` on `modO (p_s ^ b.n) ∘ U_row (j, k_q)`!
          have hstart_le : SweepCost.ask (d j) (U_row (j, k_q)) ≤ bef j k_q := by
            have hmem := Finset.le_sup (f := fun x : Idx =>
              SweepCost.ask (L := L_mod.series) (A := arr.A.prod rb.E)
                (d (wordOf x)) (U_row (wordOf x, (ofLex x).2))) (Finset.mem_univ jk)
            exact le_trans hmem (le_trans le_sup_right le_sup_left)
          have hU_at0 : W.At 0 (fun i w => U_row (j, k_q) (z i w)) :=
            ((World.sees_tap.mp (hz_see.mono hstart_le)).2).cool (fun _ => by simpa using hd_j)
          have hsup_lit : W.Supplies (.full I) (A_probe.pull T.lit)
              (fun i w => modO (p_s.val ^ b.n) (U_row (j, k_q) (z i w))) := by
            refine T.supply_lit (hz_ass.typed (.of_forall fun _ => hU_typed (j, k_q))) hU_at0 ?_
            change W.Has (A_probe.raw.focus I 0) _
            rw [Probe.focus_self]
            -- Prove `W.Has A_probe.raw (T.push W (U_row (j, k_q) ∘ z))` piece by piece!
            have hbase_see := hz_see.mono (le_trans le_sup_right (le_trans le_sup_left le_sup_left))
            rw [World.sees_sup, Test.read_add, World.sees_sup, Test.read_pull,
              World.sees_comap (.of_forall fun _ => Env.local_fst)] at hbase_see
            have hbef_3 : W.Sees ((TwoBand.Calibration.Period.before arr.R (3 ^ tree.height * t j)).read L_mod)
                (fun i w => (z i w).1) :=
              hbase_see.1.1.2.mono (before_read_mono arr.R L_mod (by positivity) ht_top_j)
            have hch_see : W.Sees (rb.C.read L_mod.series 1) z := hbase_see.2
            have hpush_tap0 : W.Has (Probe.tap 0) (T.push W (fun i w => U_row (j, k_q) (z i w))) :=
              World.has_tap.mpr
                ⟨(hz_ass.typed (.of_forall fun _ => hU_typed (j, k_q))).map (fun i => T.global i),
                  hU_at0.map (fun i => T.global i)⟩
            dsimp only [A_probe]
            refine bprobe_has_finset_sup hpush_tap0 Finset.univ _ fun pi _ =>
              bprobe_has_finset_sup hpush_tap0 Finset.univ _ fun ρ _ =>
              bprobe_has_finset_sup hpush_tap0 (Finset.range tree.numLeaves) _ fun a_idx ha => ?_
            have ha_lt : a_idx < tree.numLeaves := Finset.mem_range.mp ha
            rcases pi with ⟨⟨l, slot_r⟩, c⟩
            cases slot_r with
            | inr lab =>
              rcases lab with ⟨⟨p, j_e⟩, ⟨fi, hfi⟩⟩
              dsimp only [fStrip]
              split_ifs with hc
              · cases hsub : bandPieceSub (fillBandAt l p j_e hfi) c.1 with
                | none =>
                  simp only [Option.elim_none, Frame.jet_bot]
                  exact hpush_tap0
                | some D =>
                  simp only [Option.elim_some]
                  rw [hc.2.1, hc.2.2, zero_add]
                  -- Supply order-1 filler jet on `D` via `lem_C1_marker_finished_primed_of_le`!
                  let marked_p (p' : LeafPath tree) : Bool := decide (p' = p)
                  have hsum1 : ∑ p' : LeafPath tree, (if marked_p p' then 1 else 0) = 1 := by
                    rw [Finset.sum_eq_single p]
                    · simp [marked_p]
                    · intro p' _ hne; simp [marked_p, hne]
                    · intro h; exact (h (Finset.mem_univ _)).elim
                  have hsec_arr : ∀ (ν : Word) (p' : LeafPath tree) (d_q : Fin a.q),
                      (arr.R (idx ν p' d_q)).I = ta.leafSec p' := by
                    intro ν p' d_q
                    have hpres : ∀ (ls : List (CorrectedRoute U (LeafPath tree × Fin a.q)))
                        (cur : TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin a.q)),
                        (cur.R (p', d_q)).I = ta.leafSec p' → ((finishAt ls cur).R (p', d_q)).I = ta.leafSec p' := by
                      intro ls
                      induction ls with
                      | nil => intro _ h; exact h
                      | cons r0 rs0 ih => intro cur h; exact ih (r0.endAt cur) ((r0.result_sector r0.order cur _).trans h)
                    exact hpres _ (rawState a ta (r_of ν)) rfl
                  let D_fill_nom : Band :=
                    logBand (U.Z.t (l, .inr ⟨(p, j_e), ⟨fi, hfi⟩⟩)) ((U.Z.P (p, j_e)).width fi) 0
                  have hw_pos : 0 < (U.Z.P (p, j_e)).width fi :=
                    (U.Z.P (p, j_e)).piece_bounds U.Z.placed.degree le_rfl fi hfi |>.1
                  have hjet_f := lem_C1_marker_finished_primed_of_le a ta arr idx hsec_arr rb hReady
                    (hsh_le (l, .inr ⟨(p, j_e), ⟨fi, hfi⟩⟩) c.1 c.2) (σ j_e)⁻¹ W z hbef_3 hch_see
                    Finset.univ (fun ν => tensorMat M_fac j ν) marked_p
                    (by rw [hsum1]; have : 0 < tree.numLeaves := by rw [← LeafPath.card_eq_numLeaves]; exact Fintype.card_pos
                        omega)
                    D hε_tree (by positivity)
                    (by rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0))]; exact ht_H_j)
                    (hper_en (3 ^ tree.height * t j) (mul_le_mul_of_nonneg_left ht_TP_j (by positivity))
                      ((bandPieceSub_le_piece _ _ hsub).trans c.1.sub_period))
                    (fun p' => logBand (U.Z.t (l, .inr ⟨(p, j_e), ⟨fi, hfi⟩⟩) + Real.log p'.share)
                      ((U.Z.P (p, j_e)).width fi) ε)
                    (fun p' hp' => by
                      have hpeq : p' = p := of_decide_eq_true hp'
                      subst p'
                      have hsh_pos : 0 < p.share := by unfold LeafPath.share; positivity
                      have hsc_le : D.scale (freq (U.Z.p none).v κ c.1.shift) (freq_pos hReady.pos) ≤ D_fill_nom := by
                        have h1 := bandPieceSub_scale_le (fillBandAt l p j_e hfi) c.1 hsub
                        rw [Band.le_iff] at h1 ⊢
                        simp only [Band.lo_scale, Band.hi_scale, fillBandAt, D_fill_nom, freq] at h1 ⊢
                        rw [mul_assoc, mul_assoc]
                        constructor
                        · have := mul_le_mul_of_nonneg_left h1.1 hκ.le
                          rwa [← mul_assoc κ κ⁻¹, mul_inv_cancel₀ hκ.ne', one_mul] at this
                        · have := mul_le_mul_of_nonneg_left h1.2 hκ.le
                          rwa [← mul_assoc κ κ⁻¹, mul_inv_cancel₀ hκ.ne', one_mul] at this
                      have hbig_eq :
                          enlargeBand ε hε0 (D_fill_nom.scale p.share hsh_pos) =
                            logBand (U.Z.t (l, .inr ⟨(p, j_e), ⟨fi, hfi⟩⟩) + Real.log p.share)
                              ((U.Z.P (p, j_e)).width fi) ε := by
                        apply Band.ext
                        · rw [enlargeBand_lo, Band.lo_scale, logBand_lo _ hw_pos le_rfl,
                            logBand_lo _ hw_pos hε0, ← exp_log hsh_pos, ← exp_add, ← exp_add]
                          congr 1; rw [Real.log_exp]; ring
                        · rw [enlargeBand_hi, Band.hi_scale, logBand_hi _ hw_pos le_rfl,
                            logBand_hi _ hw_pos hε0, ← exp_log hsh_pos, ← exp_add, ← exp_add]
                          congr 1; rw [Real.log_exp]; ring
                      rw [← hbig_eq]
                      refine enlargeBand_mono hε0 ?_
                      rw [show D.scale (p.share * freq (U.Z.p none).v κ c.1.shift)
                            (mul_pos hsh_pos (freq_pos hReady.pos)) =
                          (D.scale (freq (U.Z.p none).v κ c.1.shift) (freq_pos hReady.pos)).scale p.share hsh_pos by
                        apply Band.ext <;> simp only [Band.lo_scale, Band.hi_scale] <;> ring]
                      exact band_scale_mono hsh_pos hsc_le)
                    (fun ν _ p' hp' d_q => by
                      have hpeq : p' = p := of_decide_eq_true hp'
                      subst p'
                      have hl_mem :
                          atLevel U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
                            (fun p => Real.log p.share) candidate (symOf ν) l ∈
                          subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
                            (fun p => Real.log p.share) candidate (symOf ν) g₀ := by
                        unfold subprogram program
                        rw [sort_fin_ge_eq_ofFn, List.map_ofFn]
                        have htake :
                            (List.ofFn (atLevel U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
                              (fun p => Real.log p.share) candidate (symOf ν) ∘ levelOf L)).take g₀ =
                            List.ofFn fun i : Fin g₀ =>
                              atLevel U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
                                (fun p => Real.log p.share) candidate (symOf ν)
                                (levelOf L ⟨i.val, lt_of_lt_of_le i.isLt hg₀⟩) := by
                          apply List.ext_getElem
                          · simp [Nat.min_eq_left hg₀]
                          · intro i_g h1 h2; simp only [List.getElem_take, List.getElem_ofFn, Function.comp_apply]
                        rw [htake, List.mem_ofFn]
                        exact ⟨⟨(levelOf L l).val, hc.1⟩, by
                          change atLevel U _ _ _ _ (levelOf L (levelOf L l)) = _; rw [levelOf_involutive]⟩
                      have hmk := finishAt_has_filler_marker U
                        (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree) (fun p => Real.log p.share)
                        candidate (symOf ν) _ (rawState a ta (r_of ν)) hl_mem (p, d_q) j_e hfi
                      obtain ⟨z_m, hz_m⟩ := hmk
                      exact ⟨z_m, by rwa [inv_inv]⟩)
                    k_q
                  rw [hsum1, mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0))] at hjet_f
                  exact hjet_f
              · rw [Frame.jet_bot]
                exact hpush_tap0
            | inl j_cand =>
              dsimp only [fStrip]
              split_ifs with hc
              · -- Built pivot slot: `T.jet` commutes with finite `sup`, apply `sweep_pivot_jet_has`!
                rw [through_sup (T.jet I (c.1.shift, ρ) (a_idx + 1)) (T.jet_sup I _ _) (T.jet_bot I _ _)]
                refine bprobe_has_finset_sup hpush_tap0 Finset.univ _ fun u _ => ?_
                split_ifs with hu
                · cases hsub : bandPieceSub (pivBandAt l j_cand u) c.1 with
                  | none =>
                    simp only [Option.elim_none, Frame.jet_bot]
                    exact hpush_tap0
                  | some D =>
                    simp only [Option.elim_some]
                    rw [hu.1]
                    let p_pos := levelOf L l
                    have hl_eq : levelOf L p_pos = l := levelOf_involutive L l
                    have hD_le : D.scale (freq (U.Z.p none).v κ c.1.shift) (freq_pos hκ) ≤
                        (slots u).band.scale (exp (U.Z.t (levelOf L p_pos, .inl (candidate (levelOf L p_pos))) + θ))
                          (exp_pos _) := by
                      rw [hl_eq, ← hc.2]
                      have h1 := bandPieceSub_scale_le (pivBandAt l j_cand u) c.1 hsub
                      rw [Band.le_iff] at h1 ⊢
                      simp only [Band.lo_scale, Band.hi_scale, pivBandAt, freq] at h1 ⊢
                      rw [mul_assoc, mul_assoc]
                      constructor
                      · have := mul_le_mul_of_nonneg_left h1.1 hκ.le
                        rwa [← mul_assoc κ κ⁻¹, mul_inv_cancel₀ hκ.ne', one_mul] at this
                      · have := mul_le_mul_of_nonneg_left h1.2 hκ.le
                        rwa [← mul_assoc κ κ⁻¹, mul_inv_cancel₀ hκ.ne', one_mul] at this
                    exact sweep_pivot_jet_has slots U hε_tree a ta 𝒜 n_p ord r_of g₀ hg₀ candidate
                      M_fac hdet hM_bd hcramer run hκ L_mod b hbn j k_q ht_j ht_H_j p_pos hc.1 u
                      (a_idx + 1) (Nat.succ_pos _) ha_lt hu.2 (hsh_le (l, .inl j_cand) c.1 c.2) D hD_le
                      (hper_en (3 ^ tree.height * t j) (mul_le_mul_of_nonneg_left ht_TP_j (by positivity))
                        ((bandPieceSub_le_piece _ _ hsub).trans c.1.sub_period))
                      W z hz_ass hbef_3 hch_see fun l' hl' => by
                        have hlt_w : sweepOrder (Function.update j p_pos l') < sweepOrder j := by
                          refine lt_of_le_of_ne (hord_prod _ _ fun p' => ?_) ?_
                          · by_cases hp' : p' = p_pos
                            · subst hp'; rw [Function.update_self]; exact hl'.le
                            · rw [Function.update_of_ne hp']
                          · intro heq
                            have hfun := sweepOrder.injective heq
                            have := congrFun hfun p_pos
                            rw [Function.update_self] at this
                            exact hl'.ne this
                        have hlt_lex : toLex (sweepOrder (Function.update j p_pos l'), k_q) <
                            toLex (sweepOrder j, k_q) :=
                          Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt_w)
                        have hle_bef : SweepCost.ask (t (Function.update j p_pos l'))
                            (U_row (Function.update j p_pos l', k_q)) ≤ bef j k_q := by
                          refine le_trans ?_ le_sup_right
                          have hmem := Finset.le_sup
                            (s := (Finset.univ : Finset Idx).filter (· < toLex (sweepOrder j, k_q)))
                            (f := fun x : Idx => SweepCost.ask (L := L_mod.series) (A := arr.A.prod rb.E)
                              (t (wordOf x)) (U_row (wordOf x, (ofLex x).2)))
                            (Finset.mem_filter.mpr ⟨Finset.mem_univ
                              (toLex (sweepOrder (Function.update j p_pos l'), k_q)), hlt_lex⟩)
                          simpa only [wordOf, ofLex_toLex, Equiv.symm_apply_apply] using hmem
                        exact ((World.sees_tap.mp (hz_see.mono hle_bef)).2).cool
                          (fun _ => by simpa using ht_anti _ j hlt_w.le)
                · rw [Frame.jet_bot]
                  exact hpush_tap0
              · -- Unused candidate slot: supply from `hextra_jet`!
                rw [through_sup (T.jet I (c.1.shift, ρ) (a_idx + 1)) (T.jet_sup I _ _) (T.jet_bot I _ _)]
                refine bprobe_has_finset_sup hpush_tap0 (extraJets j k_q) _ fun it hit => ?_
                split_ifs with hmatch
                · cases hsub : bandPieceSub (it.bandAt hκ) c.1 with
                  | none =>
                    simp only [Option.elim_none, Frame.jet_bot]
                    exact hpush_tap0
                  | some D =>
                    simp only [Option.elim_some]
                    rw [← hmatch.2.2.1, ← hmatch.2.2.2]
                    exact hextra_jet j k_q it hit (hsh_le (l, .inl j_cand) c.1 c.2) D
                      (bandPieceSub_scale_le _ _ hsub)
                      (hper_en (3 ^ tree.height * T_P) le_rfl
                        ((bandPieceSub_le_piece _ _ hsub).trans c.1.sub_period))
                      W z hz_see
                · rw [Frame.jet_bot]
                  exact hpush_tap0
          change W.Has ((A_probe.pull T.lit).raw.focus I 0) _ at hsup_lit
          rw [Probe.focus_self] at hsup_lit
          exact hsup_lit
        · -- Auxiliary residue probe `aux_probe` from `resAuxProbe_read_le` + `hextra_res`!
          have haux_le : aux_probe.raw.read (A := fun _ => arr.A.prod rb.E)
              (fun _ x r => OAI.NumberTheory.Beal.Width.Res.red ((extraRes j k_q).q r) (U_row (j, k_q) x)) ≤
              bef j k_q := by
            refine (resAuxProbe_read_le L_mod.series I (extraRes j k_q).q (extraRes j k_q).height
              (fun r => hd_j.trans ((extraRes j k_q).height_lo r)) (U_row (j, k_q)) (hU_typed (j, k_q))).trans ?_
            refine sup_le ?_ (Finset.sup_le fun r _ => hextra_res j k_q r)
            have hstart_le : SweepCost.ask (d j) (U_row (j, k_q)) ≤ bef j k_q := by
              have hmem := Finset.le_sup (f := fun x : Idx =>
                SweepCost.ask (L := L_mod.series) (A := arr.A.prod rb.E)
                  (d (wordOf x)) (U_row (wordOf x, (ofLex x).2))) (Finset.mem_univ jk)
              exact le_trans hmem (le_trans le_sup_right le_sup_left)
            exact (Read.le_iff.mpr fun W' z' hz' =>
              World.sees_tap.mpr ⟨hz'.assigns, (World.sees_tap.mp hz').2.cool fun _ => by simpa using hd_j⟩).trans
              hstart_le
          have hsee_aux := hz_see.mono haux_le
          change W.Sees (aux_probe.raw.read (A := fun _ => arr.A.prod rb.E) (fun _ => redAux ∘ U_row (j, k_q))) z at hsee_aux
          exact ((World.sees_read (.of_forall fun _ => (hU_typed (j, k_q)).post redAux)).mp hsee_aux).2
    · -- Step E: Prove `step.Budgeted (d j) (priceOf jk) slack (extraOf jk)`!
      refine ⟨Λ + ∑ p : Fin L, factorPivotCount slots (𝒜 p) (ord p) (decide (p.val < g₀)) (M_fac p) (j p),
        ?_, ?_⟩
      · apply le_of_eq
        dsimp only [step, priceOf, slack, predictedWidth, j]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Embeddings.card, nsmul_eq_mul]
        rw [Finset.sum_comm]
        have hgam (p : Fin L) :
            ∑ ρ : K →+* ℂ, Real.log (gsDist ((M_fac p).map fun x => ρ (x : K))
              (factorScale slots (𝒜 p) (ord p) (decide (p.val < g₀)) D₀) (wordOf jk p)) =
            gammaJ (M_fac p) (factorScale slots (𝒜 p) (ord p) (decide (p.val < g₀)) D₀) (wordOf jk p) := rfl
        simp_rw [hgam, he_eq]
        have he_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
        field_simp [he_ne]
        ring
      · dsimp only [step, D_tile, extraOf]
        rw [haux_cap]
        linarith only [hA_cap]
  -- Step F: Assemble `shifted_sweep_bound` over `Idx`!
  choose D_step hD_need hD_bud using hstep_ex
  have hsweep := shifted_sweep_bound (R_extra ⊔ R_base)
    (fun jk : Idx => U_row (wordOf jk, (ofLex jk).2))
    (fun jk => hU_typed (wordOf jk, (ofLex jk).2))
    (fun jk => d (wordOf jk)) (fun jk => t (wordOf jk))
    (fun jk => hd_nn (wordOf jk)) (fun jk => hdt (wordOf jk))
    priceOf extraOf slack D_step hD_need hD_bud
  -- Simplify `(R_extra ⊔ R_base) ⊔ taps t = R_extra ⊔ R_top` and `(R_extra ⊔ R_base) ⊔ taps d = R_extra ⊔ R_base`!
  have htaps_le_base :
      SweepCost.taps L_mod.series (arr.A.prod rb.E)
        (fun jk : Idx => U_row (wordOf jk, (ofLex jk).2)) (fun jk => d (wordOf jk)) ≤ R_base := by
    refine Finset.sup_le fun jk _ => Read.le_iff.mpr fun W z hz => ?_
    rw [World.sees_sup, Test.read_add, World.sees_sup, TwoBand.Calibration.Period.sees_outputs] at hz
    rw [SweepCost.ask, World.sees_tap]
    exact ⟨hz.1.2.1, hz.1.2.2 (.inl (wordOf jk, (ofLex jk).2))⟩
  have hbase_sup_taps_t :
      R_base ⊔ SweepCost.taps L_mod.series (arr.A.prod rb.E)
        (fun jk : Idx => U_row (wordOf jk, (ofLex jk).2)) (fun jk => t (wordOf jk)) = R_top := by
    refine Read.ext fun W z hz => ?_
    rw [World.sees_sup, World.sees_sup, World.sees_sup, Test.read_add, Test.read_add,
      World.sees_sup, World.sees_sup, TwoBand.Calibration.Period.sees_outputs,
      TwoBand.Calibration.Period.sees_outputs, SweepCost.taps, World.sees_finset_sup]
    constructor
    · rintro ⟨⟨⟨hbef, _, hout⟩, hch⟩, _, htaps⟩
      refine ⟨⟨hbef, hz, ?_⟩, hch⟩
      rintro (jk | jk)
      · have h1 := (World.sees_tap.mp (htaps (toLex (sweepOrder jk.1, jk.2)) (Finset.mem_univ _))).2
        have h1' : W.At (up (t jk.1)) (fun i w => U_row (jk.1, jk.2) (z i w)) := by
          simpa only [wordOf, ofLex_toLex, Equiv.symm_apply_apply] using h1
        exact h1'
      · exact hout (.inr jk)
    · rintro ⟨⟨hbef, _, hout⟩, hch⟩
      refine ⟨⟨⟨hbef, hz, ?_⟩, hch⟩, hz, fun jk _ => ?_⟩
      · rintro (jk | jk)
        · exact (hout (.inl jk)).cool (fun _ => by dsimp only [tensorOutputs]; simpa using hdt jk.1)
        · exact hout (.inr jk)
      · exact World.sees_tap.mpr ⟨hz, hout (.inl (wordOf jk, (ofLex jk).2))⟩
  rw [sup_assoc, hbase_sup_taps_t, sup_eq_left.mpr (htaps_le_base.trans le_sup_right)] at hsweep
  refine hsweep.trans_eq ?_
  congr 2
  dsimp only [priceOf, extraOf, slack, W₀, D₀]
  let eIdx : Idx ≃ Word × Fin a.q :=
    ofLex.trans (Equiv.prodCongr sweepOrder.symm (Equiv.refl (Fin a.q)))
  congr 1
  exact (Fintype.sum_equiv eIdx _ (fun jk : Word × Fin a.q =>
    (t jk.1 - d jk.1) * (predictedWidth slots 𝒜 n_p ord (fun p => decide (p.val < g₀))
        (a.width r₀) (Real.log (P_L : ℝ)) (((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)) M_fac jk.1 +
        (Module.finrank ℚ K : ℝ) * (R_sh + Real.log 2 + 7)) -
      ((∑ it ∈ extraJets jk.1 jk.2, (it.height - d jk.1) * it.subBand.len) +
        (extraRes jk.1 jk.2).credit)) (fun _ => rfl)).trans (Fintype.sum_prod_type _)

set_option maxHeartbeats 800000 in
/-- **Zero-scale tensor sweep (`lem:C5-sweep`, zero-scale case, `spectral-main.tex` L10616–10617)**:
with no additional readings, the zero-scale difference `tensorCost ... t - tensorCost ... d` is
bounded above by `𝔼 j, (t j - d j) * (predictedWidth j + R_G)` where `R_G = e * (R_sh + log 2 + 7)`! -/
theorem lem_C5_sweep_zero [Profiles] [IsGalois ℚ K]
    {ι_s : Type*} [Fintype ι_s] {k e L J M R D : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ}
    {bad : Finset ℕ} {tree : GateTree} {σ : Fin e ≃ Gal(K/ℚ)} {η : ℝ} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (U : CorrectedAssembly (patternOfSlots σ slots) k L J bad (fun a => runAut (σ a.2)) σ
      M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (he_eq : e = Module.finrank ℚ K)
    (hL_pos : 0 < L) (hJ_pos : 0 < J) (hW : 0 < W)
    (hW_lt : W < Real.log ((U.Z.p none).v.resPrime.val : ℝ))
    (hdiscr : ‖(discr K : ℂ_[(U.Z.p none).v.resPrime])‖ = 1)
    (hε_tree : 2 * (tree.height : ℝ) * η ≤ ε)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (ord : ∀ p : Fin L, Fin (n_p p) ≃ (𝒜 p).Letter)
    (r₀ Δ_n : ℕ) (hΔ : Δ_n * L ≤ r₀) (g₀ : ℕ) (hg₀ : g₀ ≤ L)
    (candidate : Fin L → Fin J)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (hdet : ∀ p, IsUnit (M_fac p).det)
    {B_M : ℝ} (hM_bd : ∀ p i l (ρ : K →+* ℂ), ‖ρ ((M_fac p i l : 𝓞 K) : K)‖ ≤ B_M)
    (hcramer : ∀ p : Fin L,
      (((n_p p).factorial : ℝ) * (max 1 B_M) ^ (n_p p)) ^ (Module.finrank ℚ K) <
        ((U.Z.p none).v.resPrime.val : ℝ))
    (run : ∀ ν : (∀ p : Fin L, Fin (n_p p)),
      let symOf : Fin L → Fin (k + 1) :=
        fun l => (𝒜 (levelOf L l)).sym (ord (levelOf L l) (ν (levelOf L l)))
      let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card
      let x_ν := finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) candidate symOf g₀) (rawState a ta r_ν)
      TwoBand.Calibration.Period.Run x_ν.A a.δ ta (G ^ 250)
        (TwoBand.Calibration.Period.input a.δ x_ν.R (fun p d => (p, d)) a.S.M))
    {R_sh : ℝ}
    (hrun_bd : ∀ ν z k_q (ρ : K →+* ℂ),
      let symOf : Fin L → Fin (k + 1) :=
        fun l => (𝒜 (levelOf L l)).sym (ord (levelOf L l) (ν (levelOf L l)))
      let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card
      ‖ρ (((run ν).y z).coeff k_q : K)‖ ≤
        exp (a.width r_ν + (∑ p : LeafPath tree, subNominalLength U symOf g₀ hg₀ p) / (e : ℝ) + R_sh))
    (sweepOrder : (∀ p : Fin L, Fin (n_p p)) ≃ Fin (Fintype.card (∀ p : Fin L, Fin (n_p p))))
    (hord_prod : ∀ j₁ j₂ : (∀ p : Fin L, Fin (n_p p)), (∀ p, j₁ p ≤ j₂ p) → sweepOrder j₁ ≤ sweepOrder j₂)
    (d t : (∀ p : Fin L, Fin (n_p p)) → ℝ)
    (hd_nn : ∀ j, 0 ≤ d j) (hdt : ∀ j, d j ≤ t j)
    (ht_anti : ∀ j₁ j₂, sweepOrder j₁ ≤ sweepOrder j₂ → t j₂ ≤ t j₁)
    {T_P : ℝ} (ht_TP : ∀ j, t j ≤ T_P) (hTP_H : T_P ≤ G ^ 250) (hTP_top : 3 ^ tree.height * T_P ≤ G ^ 300)
    {P_L : ℕ} (hPL_pos : 0 < P_L) (hPL_ps : P_L.Coprime (U.Z.p none).v.resPrime.val)
    (hdom_fresh : ∀ (j : ∀ p : Fin L, Fin (n_p p)) (ρ : K →+* ℂ),
      let W₀ : ℝ := a.width r₀
      let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
      let Λ : ℝ := (g₀ : ℝ) * ∑ p : LeafPath tree, oneLevelFillerLength U p
      let D_ρ := W₀ + Λ / (e : ℝ) +
        ∑ p : Fin L, Real.log (gsDist ((M_fac p).map fun x => ρ (x : K))
          (factorScale slots (𝒜 p) (ord p) (decide (p.val < g₀)) D₀) (j p))
      2 * digitConstant K * ((U.Z.p none).v.resPrime.val ^ tree.numLeaves : ℝ) ≤
        exp (D_ρ - Real.log (P_L : ℝ) + R_sh) ∧
      0 ≤ D_ρ - Real.log (P_L : ℝ) + R_sh + Real.log 2)
    (P : WindowPrice.System K) :
    let Word := ∀ p : Fin L, Fin (n_p p)
    let symOf (ν : Word) (l : Fin L) : Fin (k + 1) :=
      (𝒜 (levelOf L l)).sym (ord (levelOf L l) (ν (levelOf L l)))
    let r_of (ν : Word) : ℕ :=
      r₀ - Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card
    let pkt (ν : Word) := finishAt
      (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) candidate (symOf ν) g₀) (rawState a ta (r_of ν))
    let arr := piMarkerState pkt
    let idx := fun (ν : Word) (p : LeafPath tree) (d : Fin a.q) => (ν, p, d)
    let f_mat := fun (_ : Word) => a.S.M
    let rb : TwoBand.Calibration.Period.Original arr.R a.δ ta idx f_mat (G ^ 250) :=
      (family_of_runs run).choose
    tensorCost arr idx f_mat rb P (G ^ 300) M_fac P_L T_P t -
      tensorCost arr idx f_mat rb P (G ^ 300) M_fac P_L T_P d ≤
      𝔼 j : Word, (t j - d j) *
        (predictedWidth slots 𝒜 n_p ord (fun p => decide (p.val < g₀))
            (a.width r₀) (Real.log (P_L : ℝ)) (((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ))
            M_fac j +
          (Module.finrank ℚ K : ℝ) * (R_sh + Real.log 2 + 7)) := by
  intro Word symOf r_of pkt arr idx f_mat rb
  let m_t : Test K (arr.A.prod rb.E) :=
    (TwoBand.Calibration.Period.before arr.R (G ^ 300)).pull Env.local_fst +
      TwoBand.Calibration.Period.outputs (tensorOutputs M_fac P_L t T_P) rb.typed
  let m_d : Test K (arr.A.prod rb.E) :=
    (TwoBand.Calibration.Period.before arr.R (G ^ 300)).pull Env.local_fst +
      TwoBand.Calibration.Period.outputs (tensorOutputs M_fac P_L d T_P) rb.typed
  have hm_t_pure : m_t.Pure :=
    (Test.all_add ..).mpr ⟨TwoBand.Calibration.Period.pull_pure Env.local_fst
        (TwoBand.Calibration.Period.before_pure arr.R (G ^ 300)),
      (TwoBand.Calibration.Period.outputs_taps _ _).pure⟩
  have hm_d_pure : m_d.Pure :=
    (Test.all_add ..).mpr ⟨TwoBand.Calibration.Period.pull_pure Env.local_fst
        (TwoBand.Calibration.Period.before_pure arr.R (G ^ 300)),
      (TwoBand.Calibration.Period.outputs_taps _ _).pure⟩
  let S_rhs : ℝ :=
    I.mass * (a.q : ℝ) * ∑ j : Word, (t j - d j) *
      (predictedWidth slots 𝒜 n_p ord (fun p => decide (p.val < g₀))
          (a.width r₀) (Real.log (P_L : ℝ)) (((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ))
          M_fac j +
        (Module.finrank ℚ K : ℝ) * (R_sh + Real.log 2 + 7))
  have hnet_diff :
      (TwoBand.Calibration.Period.background rb.C 1).net P.C m_t -
        (TwoBand.Calibration.Period.background rb.C 1).net P.C m_d ≤ S_rhs := by
    -- Apply `Background.cold` at arbitrary `κ > 0`, then let `κ ↓ 0`!
    have hκ_bd (κ : ℝ) (hκ : 0 < κ) :
        (TwoBand.Calibration.Period.background rb.C 1).net P.C m_t ≤
          (TwoBand.Calibration.Period.background rb.C 1).net P.C m_d +
            (S_rhs + κ * (m_t.fee / (U.Z.p none).v.place.weight)) := by
      have hcold := TwoBand.Calibration.Period.Background.cold (v := (U.Z.p none).v) P hκ
        (TwoBand.Calibration.Period.approx_background rb.C 1)
        (TwoBand.Calibration.Period.approx_background rb.C 1)
        hm_t_pure hm_d_pure (D := 0) (E := S_rhs) fun L_mod => by
          let p_s := (U.Z.p none).v.resPrime
          let E_need : ℝ := (p_s.val : ℝ) *
            ((Finset.univ : Finset (Schedule.Slot U.Z.P e L J)).inf'
              (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hL_pos⟩, .inl ⟨0, hJ_pos⟩)⟩)
              (fun s => (envBand U hκ hW s).lo)) * (3 ^ tree.height * T_P)
          let sh_need : ℕ :=
            ⌊(roundBound k (slotsNeeded (patternOfSlots σ slots) k e L J) u₀ v₀ τ W G + W) /
              Real.log (p_s.val : ℝ)⌋₊
          have hE_pos : 0 < max E_need 1 := lt_max_of_lt_right zero_lt_one
          let b := mkBudget p_s hE_pos sh_need tree.numLeaves
          let emptyRes (j : Word) : ExtraResSpec K p_s P_L (d j) (t j) :=
            { α := PEmpty
              q := PEmpty.elim
              inj := fun x => x.elim
              ne_sweep := fun x => x.elim
              coprime_PL := fun x => x.elim
              height := fun x => x.elim
              height_lo := fun x => x.elim
              height_hi := fun x => x.elim }
          have hsw := lem_C5_sweep_positive slots hdisj U he_eq hL_pos hJ_pos hW hW_lt hdiscr
            hε_tree a ta 𝒜 n_p ord r₀ Δ_n hΔ g₀ hg₀ candidate M_fac hdet hM_bd hcramer run hrun_bd
            sweepOrder hord_prod d t hd_nn hdt ht_anti ht_TP hTP_H hTP_top hPL_pos hPL_ps hκ L_mod b
            (mkBudget_two_mul_le p_s hE_pos sh_need tree.numLeaves)
            le_rfl (le_max_left E_need 1)
            (fun _ _ => ∅) (fun _ _ _ h => (Finset.notMem_empty _ h).elim) (fun j _ => emptyRes j)
            (fun j _ ρ => by
              have h1 := hdom_fresh j ρ
              simpa only [emptyRes, Finset.univ_eq_empty, Finset.prod_empty, mul_one, Nat.cast_pow] using h1)
            ⊥ (fun _ _ _ h => (Finset.notMem_empty _ h).elim) (fun _ _ r => r.elim)
          have hcr_eq :
              I.mass * ∑ j : Word, ∑ _k_q : Fin a.q,
                ((t j - d j) *
                  (predictedWidth slots 𝒜 n_p ord (fun p => decide (p.val < g₀))
                      (a.width r₀) (Real.log (P_L : ℝ)) (((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ))
                      M_fac j +
                    (Module.finrank ℚ K : ℝ) * (R_sh + Real.log 2 + 7)) -
                  ((∑ it ∈ (∅ : Finset (ExtraJetItem U tree g₀ hg₀ candidate (d j) (t j))),
                      (it.height - d j) * it.subBand.len) + (emptyRes j).credit)) = S_rhs := by
            have h0 (j : Word) :
                (∑ it ∈ (∅ : Finset (ExtraJetItem U tree g₀ hg₀ candidate (d j) (t j))),
                    (it.height - d j) * it.subBand.len) + (emptyRes j).credit = 0 := by
              unfold ExtraResSpec.credit; simp [emptyRes]
            simp_rw [h0, sub_zero]
            have hinner : ∀ j : Word,
                ∑ _k_q : Fin a.q,
                  (t j - d j) *
                    (predictedWidth slots 𝒜 n_p ord (fun p => decide (p.val < g₀))
                        (a.width r₀) (Real.log (P_L : ℝ)) (((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ))
                        M_fac j +
                      (Module.finrank ℚ K : ℝ) * (R_sh + Real.log 2 + 7)) =
                (a.q : ℝ) * ((t j - d j) *
                  (predictedWidth slots 𝒜 n_p ord (fun p => decide (p.val < g₀))
                      (a.width r₀) (Real.log (P_L : ℝ)) (((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ))
                      M_fac j +
                    (Module.finrank ℚ K : ℝ) * (R_sh + Real.log 2 + 7))) := fun _ => by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp_rw [hinner, ← Finset.mul_sum]
            dsimp only [S_rhs]; ring
          have hsw' :
              (m_t.read L_mod ⊔ rb.C.read L_mod.series 1).cost ≤
                (m_d.read L_mod ⊔ rb.C.read L_mod.series 1).cost +
                  Asymptotic.const L_mod.U S_rhs :=
            (le_of_eq (congrArg Read.cost (bot_sup_eq _).symm)).trans
              (hsw.trans (le_of_eq (congrArg₂ (· + ·)
                (congrArg Read.cost (bot_sup_eq _))
                (congrArg (Asymptotic.const L_mod.U) hcr_eq))))
          rw [map_zero, add_zero]
          dsimp only [TwoBand.Calibration.Period.background]
          have hsub := sub_le_sub_right hsw' (rb.C.read L_mod.series 1).cost
          rw [add_sub_right_comm] at hsub
          exact hsub
      simpa only [add_zero] using hcold
    have hle : (TwoBand.Calibration.Period.background rb.C 1).net P.C m_t ≤
        (TwoBand.Calibration.Period.background rb.C 1).net P.C m_d + S_rhs := by
      apply le_of_forall_pos_le_add
      intro δ_e hδ_e
      have hw_pos : 0 < (U.Z.p none).v.place.weight := (U.Z.p none).v.place.weight_pos
      let M_fee : ℝ := max m_t.fee 0
      have hM_nn : 0 ≤ M_fee := le_max_right _ _
      let κ := δ_e * (U.Z.p none).v.place.weight / (M_fee + 1)
      have hκ : 0 < κ := div_pos (mul_pos hδ_e hw_pos) (by linarith)
      have h1 := hκ_bd κ hκ
      have h2 : κ * (m_t.fee / (U.Z.p none).v.place.weight) ≤ δ_e := by
        have hstep1 : κ * (m_t.fee / (U.Z.p none).v.place.weight) ≤
            κ * (M_fee / (U.Z.p none).v.place.weight) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_max_left _ _) hw_pos.le) hκ.le
        have hcancel : κ * (M_fee / (U.Z.p none).v.place.weight) =
            δ_e * (M_fee / (M_fee + 1)) := by
          dsimp only [κ]
          field_simp [hw_pos.ne', (by linarith : M_fee + 1 ≠ 0)]
        have hstep2 : δ_e * (M_fee / (M_fee + 1)) ≤ δ_e :=
          mul_le_of_le_one_right hδ_e.le ((div_le_one (by linarith)).mpr (by linarith))
        exact hstep1.trans (hcancel.le.trans hstep2)
      exact h1.trans (by rw [← add_assoc]; exact add_le_add le_rfl h2)
    exact sub_le_iff_le_add'.mpr hle
  -- Divide by `Fintype.card Word * a.q * I.mass`!
  have hcard_pos : (0 : ℝ) < (Fintype.card Word : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_pos : (0 : ℝ) < (a.q : ℝ) := Nat.cast_pos.mpr a.hq
  have hm_pos : 0 < (Fintype.card Word : ℝ) * (a.q : ℝ) * I.mass :=
    mul_pos (mul_pos hcard_pos hq_pos) I.mass_pos
  unfold tensorCost TwoBand.Calibration.Period.normalized TwoBand.Calibration.Period.relative
  dsimp only
  have hdiff_eq :
      ((TwoBand.Calibration.Period.background rb.C 1).net P.C m_t -
          TwoBand.Calibration.Period.budget arr.R (G ^ 300)) /
          ((Fintype.card Word : ℝ) * (a.q : ℝ) * I.mass) -
        (Module.finrank ℚ K : ℝ) * Real.log (P_L : ℝ) * T_P -
      (((TwoBand.Calibration.Period.background rb.C 1).net P.C m_d -
          TwoBand.Calibration.Period.budget arr.R (G ^ 300)) /
          ((Fintype.card Word : ℝ) * (a.q : ℝ) * I.mass) -
        (Module.finrank ℚ K : ℝ) * Real.log (P_L : ℝ) * T_P) =
      ((TwoBand.Calibration.Period.background rb.C 1).net P.C m_t -
        (TwoBand.Calibration.Period.background rb.C 1).net P.C m_d) /
        ((Fintype.card Word : ℝ) * (a.q : ℝ) * I.mass) := by ring
  rw [show ((TwoBand.Calibration.Period.background rb.C 1).net P.C
          ((TwoBand.Calibration.Period.before arr.R (G ^ 300)).pull Env.local_fst +
            TwoBand.Calibration.Period.outputs (tensorOutputs M_fac P_L t T_P) rb.typed) -
        TwoBand.Calibration.Period.budget arr.R (G ^ 300)) /
        ((Fintype.card Word : ℝ) * (a.q : ℝ) * I.mass) -
      (Module.finrank ℚ K : ℝ) * Real.log (P_L : ℝ) * T_P -
    (((TwoBand.Calibration.Period.background rb.C 1).net P.C
          ((TwoBand.Calibration.Period.before arr.R (G ^ 300)).pull Env.local_fst +
            TwoBand.Calibration.Period.outputs (tensorOutputs M_fac P_L d T_P) rb.typed) -
        TwoBand.Calibration.Period.budget arr.R (G ^ 300)) /
        ((Fintype.card Word : ℝ) * (a.q : ℝ) * I.mass) -
      (Module.finrank ℚ K : ℝ) * Real.log (P_L : ℝ) * T_P) =
    ((TwoBand.Calibration.Period.background rb.C 1).net P.C m_t -
      (TwoBand.Calibration.Period.background rb.C 1).net P.C m_d) /
      ((Fintype.card Word : ℝ) * (a.q : ℝ) * I.mass) from hdiff_eq]
  refine (div_le_div_of_nonneg_right hnet_diff hm_pos.le).trans_eq ?_
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  dsimp only [S_rhs]
  field_simp [hcard_pos.ne', hq_pos.ne', I.mass_pos.ne']

end TensorSweepLemma

end TwoBand.Calibration.TensorSweep
