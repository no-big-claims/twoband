import TwoBand.Volume.CalibratedGraphCore

/-!
# M3.10b · Calibrated Graph Old-Band Echo (`eq:D5old`) and Small-Place Prior (`eq:D5prior`)

TheoremC-parametric savings bounds on top of `TwoBand.Volume.CalibratedGraphCore`:
1. **Section 0 · Shared Cost / `Afford` / Norm Helpers**:
   - `cost_scale_le_of_pure`, `afford_finset_sup_over`, `afford_tap_mod_bot`,
     `cost_T_pref_X_le`, `cost_T_pref_Z_le`, `cost_T_old_marks_X_le`, `cost_T_curr_marks_X_le`,
     `cost_T_marks_Z_le`, `pieceAt_cover_of_setup`, and `O(G ^ 115)` bounds on `T_basal` /
     `T_row_base` / `T_row_mixed`.
2. **Section 1 · Large-Prime Old-Band Echoes (`oldBandPrimes`, `calibrated_old_le`, `eq:D5old`)**:
   - Constructs `S_1(G)` (`oldBandPrimes`) and `V_1(G)` (`oldBandPlaces`), verifies disjointness
     from `S.S_0`, unramifiedness, Mertens bound via `S.hC_mert_spec`, and proves the full
     `old - err_old ≤ oldSaving` lower bound via `recession_reduced_markers_only`,
     `oldEcho_disjoint_family_afford`, and `S.hC_echo_spec`.
3. **Section 2 · Small-Place Prior Savings (`calibrated_prior_le`, `eq:D5prior`)**:
   - Applies `recession_reduced_incremental` on `cs.A_X.prod cs.A_Z`, `prior_leaf_markers_afford`,
     `prior_jet_prime_le`, `prior_prefix_over_J_afford`, `sum_placeWeight_leafContact_dilated_eq`,
     and `sum_placeWeight_prefix_R_pkt_eq` to prove `leaf + mass * logP - err_prior ≤ prior`.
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

local instance : Profiles := canonicalProfiles

local instance {p : Nat.Primes} : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun hu => by
    have h1 : ‖((p.val : OC p) : ℂ_[p])‖ = 1 :=
      OAI.NumberTheory.Transcendence.Arith.Local.isUnit_iff_norm.mp hu
    have h2 : ((p.val : OC p) : ℂ_[p]) = (p.val : ℂ_[p]) := map_natCast (OC p).subtype p.val
    rw [h2] at h1
    exact (OAI.NumberTheory.Transcendence.Arith.Local.norm_p_lt_one p.val ℂ_[p]).ne h1⟩

/-! ## Section 0 · Shared Cost, `Afford`, Scaling, and Period-Cover Helpers -/

section SharedHelpers

/-- For any test `t` and `0 ≤ s`, `P.C.cost (t.scale s) ≤ s * P.C.cost t`. -/
lemma cold_cost_scale_le_of_pure {K : Type} [Field K] [NumberField K]
    (P : WindowPrice.System K) {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (t : Test K A) (_ht : t.Pure) {s : ℝ} (hs0 : 0 ≤ s) (_hs1 : s ≤ 1) :
    P.C.cost (t.scale s) ≤ s * P.C.cost t :=
  (P.C_scale_nonneg hs0 t).le

/-- Monotonicity of `P.C.cost` under pointwise `Test.read L` order. -/
lemma cold_cost_mono {K : Type} [Field K] [NumberField K]
    (P : WindowPrice.System K) {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {t₁ t₂ : Test K A} (h : ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ), t₁.read L ≤ t₂.read L) :
    P.C.cost t₁ ≤ P.C.cost t₂ := by
  transfer_price P.C_transfer
  intro L
  rw [← Asymptotic.const_le (u := L.U), L.const_testPrice, L.const_testPrice]
  exact Read.cost_mono (h L)

/-- Warm-plus-cold subadditivity via recession: if `t₂.Pure`, then
`(P.W v κ).cost (t₁ + t₂) ≤ (P.W v κ).cost t₁ + P.C.cost t₂`. -/
lemma warm_cost_add_cold_le {K : Type} [Field K] [NumberField K]
    (P : WindowPrice.System K) (v : FinPlace K) {κ : ℝ} (hκ : 0 < κ)
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (t₁ t₂ : Test K A) (ht₂ : t₂.Pure) :
    (P.W v κ).cost (t₁ + t₂) ≤ (P.W v κ).cost t₁ + P.C.cost t₂ := by
  have hmix : Test.Mix 1 1 (t₁ + t₂.scale 0) (t₁.scale 0 + t₂) (t₁ + t₂) :=
    (Test.Mix.pad_right t₁).add (Test.Mix.pad_left t₂)
  have h1 := P.recession v hκ hmix
  have hW : (P.W v κ).cost (t₁ + t₂.scale 0) = (P.W v κ).cost t₁ :=
    (P.W_transfer v hκ).cost_congr fun L => by
      rw [Test.read_add, ht₂.read_scale_zero, sup_bot_eq]
  have hC : P.C.cost (t₁.scale 0 + t₂) = P.C.cost t₂ :=
    P.C_transfer.cost_congr fun L => by
      rw [Test.read_add, Test.read_scale_zero, bot_sup_eq]
  rwa [hW, hC] at h1

/-- `Test.pull` preserves `Test.Taps`. -/
lemma test_pull_taps {K : Type} [Field K] {X Y : Type} {A : Env X} {E : Env Y}
    {f : Y → X} (hf : E.Local A f) {t : Test K A} (ht : t.Taps) :
    (t.pull hf).Taps := by
  intro w D h hm
  rw [Test.pull] at hm
  simp only [Multiset.mapAddMonoidHom_apply, Multiset.mem_map] at hm
  rcases hm with ⟨⟨c, h'⟩, hc, heq⟩
  cases c with
  | tap _ => simp [Cmd.pull] at heq
  | win w' D' =>
    simp [Cmd.pull] at heq
    exact ht w' D' h' hc

/-- Finite-set `Afford` composition over an arbitrary base reading `R₀`:
if every `f j` satisfies `Afford (f j) R₀ (c j)`, then `Afford (s.sup f) R₀ (∑ j ∈ s, c j)`. -/
theorem afford_finset_sup_over {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
    {J : Type*} (s : Finset J) (f : J → Read L A) (R₀ : Read L A) (c : J → ℝ)
    (h : ∀ j ∈ s, Afford (f j) R₀ (c j)) :
    Afford (s.sup f) R₀ (∑ j ∈ s, c j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.sum_empty]
    unfold Afford; rw [map_zero]
    exact (Read.ub_refl R₀).mono bot_le le_rfl
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    have hrest : Afford (s.sup f) R₀ (∑ j ∈ s, c j) :=
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have ha' : Afford (f a) (s.sup f ⊔ R₀) (c a) :=
      (h a (Finset.mem_insert_self a s)).mono le_rfl le_sup_right
    exact (ha'.attach.trans hrest.attach).mono (sup_le le_sup_left (le_sup_of_le_right le_sup_left)) le_rfl

/-- Single modular tap `Afford` over `⊥` (`t.m ≠ 0`, `h ≥ 0`). -/
theorem afford_tap_mod_bot {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (t : Tap K A) (hm : t.m ≠ 0) {h : ℝ} (hh : 0 ≤ h) :
    Afford ((Test.tap t h).read L) ⊥
      (t.cut.J.mass * h * (Module.finrank ℚ K : ℝ) * Real.log (t.m : ℝ)) := by
  have : NeZero t.m := ⟨hm⟩
  rw [Test.read_tap]
  change Read.UB (Read.tapMod (L := L.series) t.cut h t.m t.x) ⊥ _
  have hub := Read.tapMod_grow (L := L.series) (c := t.cut) t.typed hh hm
  have hbot : Read.tapMod (L := L.series) (A := A) t.cut 0 t.m t.x = ⊥ := by
    rw [Read.tapMod_ne_zero]
    let g : ∀ _ : L.ι, X → ModO K t.m := fun _ => modO t.m ∘ t.x
    have hg : ∀ᶠ i : L.ι in L.U, A.Typed t.cut.I (g i) :=
      Eventually.of_forall fun _ => t.typed.post (modO t.m)
    refine le_antisymm ?_ bot_le
    refine Read.le_iff.mpr fun W x hx => ?_
    change W.Sees ((Probe.mask (L := L.series) (I := t.cut.I) t.cut.J 0 (up 0)).read (A := fun _ => A) g) x
    rw [World.sees_read hg]
    refine ⟨hx.assigns, ?_⟩
    rw [Probe.mask, up_zero, Probe.focus_tap _ t.cut.le]
    exact World.has_tap.mpr ⟨hx.assigns.typed hg, hx.assigns.zero.map _⟩
  rw [hbot, sub_zero] at hub
  have heq : t.cut.J.mass * h * (Module.finrank ℚ K : ℝ) * Real.log (t.m : ℝ) =
      t.cut.J.mass * h * ((Module.finrank ℚ K : ℝ) * Real.log (t.m : ℝ)) := by ring
  rw [heq]
  exact hub

lemma T_old_marks_X_pure {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {P : WindowPrice.System K} {tree : GateTree} {k r : ℕ}
    {ι_s : Type*} [Fintype ι_s] {slots : ι_s → MarkingSlot K tree k}
    {L_row : Fin k → Fin r → 𝓞 K} {S_P : Finset Nat.Primes}
    {h_star slack : ℝ} {a_max : ℕ} {G : ℝ}
    (cs : CalibratedSystem K P tree k r slots L_row S_P h_star slack a_max G) :
    cs.T_old_marks_X.Pure := by
  rw [cs.hT_old_marks_X_eq, Test.Pure]
  simp only [Test.all_sum, Test.all_win]
  intro _ _ _ _ _ _ _ _ _ _
  exact ⟨rfl, rfl⟩

lemma T_curr_marks_X_pure {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {P : WindowPrice.System K} {tree : GateTree} {k r : ℕ}
    {ι_s : Type*} [Fintype ι_s] {slots : ι_s → MarkingSlot K tree k}
    {L_row : Fin k → Fin r → 𝓞 K} {S_P : Finset Nat.Primes}
    {h_star slack : ℝ} {a_max : ℕ} {G : ℝ}
    (cs : CalibratedSystem K P tree k r slots L_row S_P h_star slack a_max G) :
    cs.T_curr_marks_X.Pure := by
  rw [cs.hT_curr_marks_X_eq, Test.Pure]
  simp only [Test.all_sum, Test.all_win]
  intro _ _ _ _ _ _ _ _ _ _
  exact ⟨rfl, rfl⟩

lemma T_marks_X_pure {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {P : WindowPrice.System K} {tree : GateTree} {k r : ℕ}
    {ι_s : Type*} [Fintype ι_s] {slots : ι_s → MarkingSlot K tree k}
    {L_row : Fin k → Fin r → 𝓞 K} {S_P : Finset Nat.Primes}
    {h_star slack : ℝ} {a_max : ℕ} {G : ℝ}
    (cs : CalibratedSystem K P tree k r slots L_row S_P h_star slack a_max G) :
    cs.T_marks_X.Pure := by
  rw [cs.hT_marks_X_eq, Test.Pure, Test.all_add]
  exact ⟨T_old_marks_X_pure cs, T_curr_marks_X_pure cs⟩

lemma T_marks_Z_pure {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {P : WindowPrice.System K} {tree : GateTree} {k r : ℕ}
    {ι_s : Type*} [Fintype ι_s] {slots : ι_s → MarkingSlot K tree k}
    {L_row : Fin k → Fin r → 𝓞 K} {S_P : Finset Nat.Primes}
    {h_star slack : ℝ} {a_max : ℕ} {G : ℝ}
    (cs : CalibratedSystem K P tree k r slots L_row S_P h_star slack a_max G) :
    cs.T_marks_Z.Pure := by
  rw [cs.hT_marks_Z_eq, Test.Pure]
  simp only [Test.all_sum, Test.all_win]
  intro _ _ _ _ _ _ _ _ _ _
  exact ⟨rfl, rfl⟩

lemma T_pref_X_taps {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {P : WindowPrice.System K} {tree : GateTree} {k r : ℕ}
    {ι_s : Type*} [Fintype ι_s] {slots : ι_s → MarkingSlot K tree k}
    {L_row : Fin k → Fin r → 𝓞 K} {S_P : Finset Nat.Primes}
    {h_star slack : ℝ} {a_max : ℕ} {G : ℝ}
    (cs : CalibratedSystem K P tree k r slots L_row S_P h_star slack a_max G) (l : ℕ) :
    (cs.T_pref_X l).Taps := by
  rw [cs.hT_pref_X_eq l, Test.Taps]
  simp only [Test.all_sum, Test.all_tap, implies_true]

lemma T_pref_Z_taps {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {P : WindowPrice.System K} {tree : GateTree} {k r : ℕ}
    {ι_s : Type*} [Fintype ι_s] {slots : ι_s → MarkingSlot K tree k}
    {L_row : Fin k → Fin r → 𝓞 K} {S_P : Finset Nat.Primes}
    {h_star slack : ℝ} {a_max : ℕ} {G : ℝ}
    (cs : CalibratedSystem K P tree k r slots L_row S_P h_star slack a_max G) (l : ℕ) :
    (cs.T_pref_Z l).Taps := by
  rw [cs.hT_pref_Z_eq l, Test.Taps]
  simp only [Test.all_sum, Test.all_tap, implies_true]

lemma T_basal_X_taps {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {P : WindowPrice.System K} {tree : GateTree} {k r : ℕ}
    {ι_s : Type*} [Fintype ι_s] {slots : ι_s → MarkingSlot K tree k}
    {L_row : Fin k → Fin r → 𝓞 K} {S_P : Finset Nat.Primes}
    {h_star slack : ℝ} {a_max : ℕ} {G : ℝ}
    (cs : CalibratedSystem K P tree k r slots L_row S_P h_star slack a_max G) :
    cs.T_basal_X.Taps := by
  rw [cs.hT_basal_X_eq, Test.Taps]
  simp only [Test.all_sum, Test.all_tap, implies_true]

lemma T_basal_Z_taps {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {P : WindowPrice.System K} {tree : GateTree} {k r : ℕ}
    {ι_s : Type*} [Fintype ι_s] {slots : ι_s → MarkingSlot K tree k}
    {L_row : Fin k → Fin r → 𝓞 K} {S_P : Finset Nat.Primes}
    {h_star slack : ℝ} {a_max : ℕ} {G : ℝ}
    (cs : CalibratedSystem K P tree k r slots L_row S_P h_star slack a_max G) :
    cs.T_basal_Z.Taps := by
  rw [cs.hT_basal_Z_eq, Test.Taps]
  simp only [Test.all_sum, Test.all_tap, implies_true]

/-- Cold-cost upper bound for `(cs.T_pref_X l).scale c` (`c ≥ 0`). -/
lemma cost_T_pref_X_scale_le {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {P : WindowPrice.System K} {tree : GateTree} {k r : ℕ}
    {ι_s : Type*} [Fintype ι_s] {slots : ι_s → MarkingSlot K tree k}
    {L_row : Fin k → Fin r → 𝓞 K} {S_P : Finset Nat.Primes}
    {h_star slack : ℝ} {a_max : ℕ} {G : ℝ}
    (cs : CalibratedSystem K P tree k r slots L_row S_P h_star slack a_max G)
    (l : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    P.C.cost ((cs.T_pref_X l).scale c) ≤
      cs.denom * (((k + r : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) *
        Real.log (cs.P_mod l : ℝ) * (c * cs.T_P)) := by
  rw [cs.hT_pref_X_eq l]
  simp_rw [test_scale_sum, Test.scale_run]
  calc P.C.cost _
      ≤ ∑ i : Fin (k + r), P.C.cost _ := cold_cost_sum_le P Finset.univ _
    _ ≤ ∑ i : Fin (k + r), ∑ α : cs.A_idx, P.C.cost _ :=
        Finset.sum_le_sum fun _ _ => cold_cost_sum_le P Finset.univ _
    _ ≤ ∑ i : Fin (k + r), ∑ α : cs.A_idx, ∑ d : Fin cs.b_batch,
          P.C.cost (Test.tap ⟨Cut.full cs.I₀, cs.x_prime i α d, cs.hx_prime_typed i α d, cs.P_mod l⟩
            (c * cs.T_P)) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => cold_cost_sum_le P Finset.univ _
    _ ≤ ∑ _i : Fin (k + r), ∑ _α : cs.A_idx, ∑ _d : Fin cs.b_batch,
          cs.I₀.mass * (c * cs.T_P) * (Module.finrank ℚ K : ℝ) * Real.log (cs.P_mod l : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun d _ =>
          cost_tap_mod_le P ⟨Cut.full cs.I₀, cs.x_prime i α d, cs.hx_prime_typed i α d, cs.P_mod l⟩
            (cs.hP_mod_pos l).ne' (mul_nonneg hc cs.hT_P_pos.le)
    _ = cs.denom * (((k + r : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) *
          Real.log (cs.P_mod l : ℝ) * (c * cs.T_P)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cs.hdenom_eq]
        ring

/-- Cold-cost upper bound for `(cs.T_pref_Z l).scale c` (`c ≥ 0`). -/
lemma cost_T_pref_Z_scale_le {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {P : WindowPrice.System K} {tree : GateTree} {k r : ℕ}
    {ι_s : Type*} [Fintype ι_s] {slots : ι_s → MarkingSlot K tree k}
    {L_row : Fin k → Fin r → 𝓞 K} {S_P : Finset Nat.Primes}
    {h_star slack : ℝ} {a_max : ℕ} {G : ℝ}
    (cs : CalibratedSystem K P tree k r slots L_row S_P h_star slack a_max G)
    (l : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    P.C.cost ((cs.T_pref_Z l).scale c) ≤
      cs.denom * (((k + r : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) *
        Real.log (cs.P_mod l : ℝ) * (c * cs.T_P)) := by
  rw [cs.hT_pref_Z_eq l]
  simp_rw [test_scale_sum, Test.scale_run]
  calc P.C.cost _
      ≤ ∑ i : Fin (k + r), P.C.cost _ := cold_cost_sum_le P Finset.univ _
    _ ≤ ∑ i : Fin (k + r), ∑ α : cs.A_idx, P.C.cost _ :=
        Finset.sum_le_sum fun _ _ => cold_cost_sum_le P Finset.univ _
    _ ≤ ∑ i : Fin (k + r), ∑ α : cs.A_idx, ∑ d : Fin cs.b_batch,
          P.C.cost (Test.tap ⟨Cut.full cs.I₀, cs.z_prime i α d, cs.hz_prime_typed i α d, cs.P_mod l⟩
            (c * cs.T_P)) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => cold_cost_sum_le P Finset.univ _
    _ ≤ ∑ _i : Fin (k + r), ∑ _α : cs.A_idx, ∑ _d : Fin cs.b_batch,
          cs.I₀.mass * (c * cs.T_P) * (Module.finrank ℚ K : ℝ) * Real.log (cs.P_mod l : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun d _ =>
          cost_tap_mod_le P ⟨Cut.full cs.I₀, cs.z_prime i α d, cs.hz_prime_typed i α d, cs.P_mod l⟩
            (cs.hP_mod_pos l).ne' (mul_nonneg hc cs.hT_P_pos.le)
    _ = cs.denom * (((k + r : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) *
          Real.log (cs.P_mod l : ℝ) * (c * cs.T_P)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cs.hdenom_eq]
        ring

/-- Cold-cost upper bound for `(cs.T_old_marks_X).scale c` (`c ≥ 0`). -/
lemma cost_T_old_marks_X_scale_le {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {P : WindowPrice.System K} {tree : GateTree} {k r : ℕ}
    {ι_s : Type*} [Fintype ι_s] {slots : ι_s → MarkingSlot K tree k}
    {L_row : Fin k → Fin r → 𝓞 K} {S_P : Finset Nat.Primes}
    {h_star slack : ℝ} {a_max : ℕ} {G : ℝ}
    (cs : CalibratedSystem K P tree k r slots L_row S_P h_star slack a_max G)
    {c : ℝ} (hc : 0 ≤ c) :
    P.C.cost (cs.T_old_marks_X.scale c) ≤ c * cs.cap_old_marks := by
  rw [cs.hT_old_marks_X_eq, cs.hcap_old_marks_eq]
  simp_rw [test_scale_sum, Test.scale_run]
  calc P.C.cost _
      ≤ ∑ i : Fin (k + r), P.C.cost _ := cold_cost_sum_le P Finset.univ _
    _ ≤ ∑ i : Fin (k + r), ∑ α : cs.A_idx, P.C.cost _ :=
        Finset.sum_le_sum fun _ _ => cold_cost_sum_le P Finset.univ _
    _ ≤ ∑ i : Fin (k + r), ∑ α : cs.A_idx, ∑ p : LeafPath tree, P.C.cost _ :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => cold_cost_sum_le P Finset.univ _
    _ ≤ ∑ i : Fin (k + r), ∑ α : cs.A_idx, ∑ p : LeafPath tree, ∑ d : Fin cs.b_batch, P.C.cost _ :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          cold_cost_sum_le P Finset.univ _
    _ ≤ ∑ i : Fin (k + r), ∑ α : cs.A_idx, ∑ p : LeafPath tree, ∑ d : Fin cs.b_batch,
          ∑ o : cs.OldIdx α p,
            P.C.cost (Test.win (Win.marker (cs.ta.leafSec p)
              (fun w => (runAut (cs.old_g α p o)) (cs.x_leaf i α p d w))
              (fun _ _ h => congrArg (runAut (cs.old_g α p o)) (cs.hx_leaf_typed i α p d h)))
              (enlargeBand cs.ε cs.hε_pos.le (cs.old_D_nom α p o)) (c * cs.T_M)) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum fun _ _ => cold_cost_sum_le P Finset.univ _
    _ ≤ ∑ _i : Fin (k + r), ∑ α : cs.A_idx, ∑ p : LeafPath tree, ∑ _d : Fin cs.b_batch,
          ∑ o : cs.OldIdx α p,
            (cs.ta.leafSec p).mass * ((enlargeBand cs.ε cs.hε_pos.le (cs.old_D_nom α p o)).len * (c * cs.T_M)) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            cost_win_pure_le P _ rfl _ (mul_nonneg hc cs.hT_M_pos.le)
    _ = c * ∑ _i : Fin (k + r), ∑ α : cs.A_idx, ∑ p : LeafPath tree, ∑ _d : Fin cs.b_batch,
          (cs.ta.leafSec p).mass * cs.T_M *
            ∑ o : cs.OldIdx α p, (enlargeBand cs.ε cs.hε_pos.le (cs.old_D_nom α p o)).len := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring

/-- Cold-cost upper bound for `(cs.T_marks_Z).scale c` (`c ≥ 0`). -/
lemma cost_T_marks_Z_scale_le {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {P : WindowPrice.System K} {tree : GateTree} {k r : ℕ}
    {ι_s : Type*} [Fintype ι_s] {slots : ι_s → MarkingSlot K tree k}
    {L_row : Fin k → Fin r → 𝓞 K} {S_P : Finset Nat.Primes}
    {h_star slack : ℝ} {a_max : ℕ} {G : ℝ}
    (cs : CalibratedSystem K P tree k r slots L_row S_P h_star slack a_max G)
    {c : ℝ} (hc : 0 ≤ c) :
    P.C.cost (cs.T_marks_Z.scale c) ≤ c * cs.cap_old_marks := by
  rw [cs.hT_marks_Z_eq, cs.hcap_old_marks_eq]
  simp_rw [test_scale_sum, Test.scale_run]
  calc P.C.cost _
      ≤ ∑ i : Fin (k + r), P.C.cost _ := cold_cost_sum_le P Finset.univ _
    _ ≤ ∑ i : Fin (k + r), ∑ α : cs.A_idx, P.C.cost _ :=
        Finset.sum_le_sum fun _ _ => cold_cost_sum_le P Finset.univ _
    _ ≤ ∑ i : Fin (k + r), ∑ α : cs.A_idx, ∑ p : LeafPath tree, P.C.cost _ :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => cold_cost_sum_le P Finset.univ _
    _ ≤ ∑ i : Fin (k + r), ∑ α : cs.A_idx, ∑ p : LeafPath tree, ∑ d : Fin cs.b_batch, P.C.cost _ :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          cold_cost_sum_le P Finset.univ _
    _ ≤ ∑ i : Fin (k + r), ∑ α : cs.A_idx, ∑ p : LeafPath tree, ∑ d : Fin cs.b_batch,
          ∑ o : cs.OldIdx α p,
            P.C.cost (Test.win (Win.marker (cs.ta.leafSec p)
              (fun w => (runAut (cs.old_g α p o)) (cs.z_leaf i α p d w))
              (fun _ _ h => congrArg (runAut (cs.old_g α p o)) (cs.hz_leaf_typed i α p d h)))
              (enlargeBand cs.ε cs.hε_pos.le (cs.old_D_nom α p o)) (c * cs.T_M)) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum fun _ _ => cold_cost_sum_le P Finset.univ _
    _ ≤ ∑ _i : Fin (k + r), ∑ α : cs.A_idx, ∑ p : LeafPath tree, ∑ _d : Fin cs.b_batch,
          ∑ o : cs.OldIdx α p,
            (cs.ta.leafSec p).mass * ((enlargeBand cs.ε cs.hε_pos.le (cs.old_D_nom α p o)).len * (c * cs.T_M)) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            cost_win_pure_le P _ rfl _ (mul_nonneg hc cs.hT_M_pos.le)
    _ = c * ∑ _i : Fin (k + r), ∑ α : cs.A_idx, ∑ p : LeafPath tree, ∑ _d : Fin cs.b_batch,
          (cs.ta.leafSec p).mass * cs.T_M *
            ∑ o : cs.OldIdx α p, (enlargeBand cs.ε cs.hε_pos.le (cs.old_D_nom α p o)).len := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring

/-- Cold-cost upper bound for `(cs.T_curr_marks_X).scale c` (`c ≥ 0`). -/
lemma cost_T_curr_marks_X_scale_le {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {P : WindowPrice.System K} {tree : GateTree} {k r : ℕ}
    {ι_s : Type*} [Fintype ι_s] {slots : ι_s → MarkingSlot K tree k}
    {L_row : Fin k → Fin r → 𝓞 K} {S_P : Finset Nat.Primes}
    {h_star slack : ℝ} {a_max : ℕ} {G : ℝ}
    (cs : CalibratedSystem K P tree k r slots L_row S_P h_star slack a_max G)
    {c : ℝ} (hc : 0 ≤ c) :
    P.C.cost (cs.T_curr_marks_X.scale c) ≤ c * cs.cap_curr_marks := by
  rw [cs.hT_curr_marks_X_eq, cs.hcap_curr_marks_eq]
  simp_rw [test_scale_sum, Test.scale_run]
  calc P.C.cost _
      ≤ ∑ i : Fin k, P.C.cost _ := cold_cost_sum_le P Finset.univ _
    _ ≤ ∑ i : Fin k, ∑ α : cs.A_idx, P.C.cost _ :=
        Finset.sum_le_sum fun _ _ => cold_cost_sum_le P Finset.univ _
    _ ≤ ∑ i : Fin k, ∑ α : cs.A_idx, ∑ p : LeafPath tree, P.C.cost _ :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => cold_cost_sum_le P Finset.univ _
    _ ≤ ∑ i : Fin k, ∑ α : cs.A_idx, ∑ p : LeafPath tree, ∑ d : Fin cs.b_batch, P.C.cost _ :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          cold_cost_sum_le P Finset.univ _
    _ ≤ ∑ i : Fin k, ∑ α : cs.A_idx, ∑ p : LeafPath tree, ∑ d : Fin cs.b_batch,
          ∑ u ∈ Finset.univ.filter (fun u : ι_s => (slots u).marked i p = true),
            P.C.cost (Test.win (Win.marker (cs.ta.leafSec p)
              (fun w => (runAut (slots u).g) (cs.x_leaf (Fin.castAdd r i) α p d w))
              (fun _ _ h => congrArg (runAut (slots u).g) (cs.hx_leaf_typed (Fin.castAdd r i) α p d h)))
              (enlargeBand cs.ε cs.hε_pos.le (((slots u).band.scale cs.κ₀ cs.hκ₀_pos).scale p.share p.share_pos))
              (c * cs.T_M)) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum fun _ _ => cold_cost_sum_le P _ _
    _ ≤ ∑ i : Fin k, ∑ _α : cs.A_idx, ∑ p : LeafPath tree, ∑ _d : Fin cs.b_batch,
          ∑ u ∈ Finset.univ.filter (fun u : ι_s => (slots u).marked i p = true),
            (cs.ta.leafSec p).mass *
              ((enlargeBand cs.ε cs.hε_pos.le (((slots u).band.scale cs.κ₀ cs.hκ₀_pos).scale p.share p.share_pos)).len *
                (c * cs.T_M)) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            cost_win_pure_le P _ rfl _ (mul_nonneg hc cs.hT_M_pos.le)
    _ = c * ∑ i : Fin k, ∑ _α : cs.A_idx, ∑ p : LeafPath tree, ∑ _d : Fin cs.b_batch,
          (cs.ta.leafSec p).mass * cs.T_M *
            ∑ u ∈ Finset.univ.filter (fun u : ι_s => (slots u).marked i p = true),
              (enlargeBand cs.ε cs.hε_pos.le (((slots u).band.scale cs.κ₀ cs.hκ₀_pos).scale p.share p.share_pos)).len := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring

/-- Period-refinement cover property derived from `FrameGraphSetup`:
every `u ∈ S.fsp.part.piece i` is of the form `(v.resPrime ^ s) * u₀` with `u₀ ∈ S.D_k v m` and
`S.pieceAt v m s = some i`. -/
lemma FrameGraphSetup.pieceAt_cover {spec : TwoBandSpec} {pf : PresentedFrame spec}
    {a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)}
    {A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M))}
    (S : FrameGraphSetup pf a A) (v : FinPlace (EM spec.base pf.M)) :
    ∀ (i : Fin S.fsp.N_part) (u : ℝ), u ∈ (S.fsp.part.piece i : Set ℝ) →
      ∃ (m : Fin (S.K_p v)) (s : Fin (S.S_max v + 1)),
        S.pieceAt v m s = some i ∧ u ∈ ((S.D_k v m).scale ((v.resPrime.val : ℝ) ^ s.val)
          (pow_pos (by exact_mod_cast v.resPrime.property.pos) _) : Set ℝ) := by
  intro i u hu
  have hp_gt1 : (1 : ℝ) < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  have hp_pos : (0 : ℝ) < (v.resPrime.val : ℝ) := zero_lt_one.trans hp_gt1
  have hlogp_pos : 0 < Real.log (v.resPrime.val : ℝ) := Real.log_pos hp_gt1
  have hD0_lo_pos : 0 < (S.D₀ v).lo := (S.D₀ v).pos
  have hu_ge_lo : (S.D₀ v).lo ≤ u := by
    have h1 : (S.D₀ v).lo < (S.D₀ v).hi := (S.D₀ v).lt
    have h2 : (S.D₀ v).hi ≤ S.fsp.u_min := S.hD₀_le v
    have h3 : S.fsp.u_min ≤ (S.fsp.part.piece i).lo := S.part_lo_ge i
    have h4 : (S.fsp.part.piece i).lo ≤ u := hu.1
    linarith
  have hu_div_ge1 : 1 ≤ u / (S.D₀ v).lo := (one_le_div hD0_lo_pos).mpr hu_ge_lo
  let s_nat : ℕ := Nat.floor (Real.log (u / (S.D₀ v).lo) / Real.log (v.resPrime.val : ℝ))
  have hs_le : (s_nat : ℝ) ≤ Real.log (u / (S.D₀ v).lo) / Real.log (v.resPrime.val : ℝ) :=
    Nat.floor_le (div_nonneg (Real.log_nonneg hu_div_ge1) hlogp_pos.le)
  have hs_lt : Real.log (u / (S.D₀ v).lo) / Real.log (v.resPrime.val : ℝ) < (s_nat : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hpow_le : (v.resPrime.val : ℝ) ^ s_nat ≤ u / (S.D₀ v).lo := by
    rw [← Real.log_le_log_iff (pow_pos hp_pos s_nat) (by positivity), Real.log_pow]
    exact (le_div_iff₀ hlogp_pos).mp hs_le
  have hlt_pow : u / (S.D₀ v).lo < (v.resPrime.val : ℝ) ^ (s_nat + 1) := by
    rw [← Real.log_lt_log_iff (by positivity) (pow_pos hp_pos (s_nat + 1)), Real.log_pow]
    push_cast
    exact (div_lt_iff₀ hlogp_pos).mp hs_lt
  let u₀ : ℝ := u / (v.resPrime.val : ℝ) ^ s_nat
  have hu_eq : (v.resPrime.val : ℝ) ^ s_nat * u₀ = u := mul_div_cancel₀ u (pow_pos hp_pos s_nat).ne'
  have hu₀_mem : u₀ ∈ (S.D₀ v : Set ℝ) := by
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ (pow_pos hp_pos s_nat)]
      have := (le_div_iff₀ hD0_lo_pos).mp hpow_le
      linarith
    · rw [div_lt_iff₀ (pow_pos hp_pos s_nat)]
      have hper : (S.D₀ v).hi = (v.resPrime.val : ℝ) * (S.D₀ v).lo := S.hD₀ v
      rw [hper]
      have h1 := (div_lt_iff₀ hD0_lo_pos).mp hlt_pow
      rw [pow_succ'] at h1
      linarith
  rw [← S.hD_union v, Set.mem_iUnion] at hu₀_mem
  obtain ⟨m, hm_mem⟩ := hu₀_mem
  have hs_le_max : s_nat ≤ S.S_max v := by
    by_contra hgt
    push Not at hgt
    exact S.hgt_Smax v m s_nat hgt u₀ hm_mem i (by rwa [hu_eq])
  let s_fin : Fin (S.S_max v + 1) := ⟨s_nat, Nat.lt_succ_of_le hs_le_max⟩
  have hp_at := S.hpieceAt v m s_fin
  cases hopt : S.pieceAt v m s_fin with
  | none =>
    rw [hopt] at hp_at
    exact False.elim (hp_at u₀ hm_mem i (by simpa [s_fin, hu_eq] using hu))
  | some i' =>
    rw [hopt] at hp_at
    have hi'_mem : u ∈ (S.fsp.part.piece i' : Set ℝ) := by
      simpa [s_fin, hu_eq] using hp_at u₀ hm_mem
    have hi_eq : i' = i := by
      by_contra hne
      rcases S.fsp.hdisj i' i hne with h1 | h1 <;> linarith [hi'_mem.1, hi'_mem.2, hu.1, hu.2]
    subst hi_eq
    refine ⟨m, s_fin, hopt, ?_⟩
    have hpow_pos : (0 : ℝ) < (v.resPrime.val : ℝ) ^ s_fin.val := pow_pos hp_pos s_fin.val
    refine (Band.mem_scale (S.D_k v m) ((v.resPrime.val : ℝ) ^ s_fin.val) hpow_pos).mpr ?_
    rwa [← hu_eq, mul_div_cancel_left₀ _ hpow_pos.ne']

/-- Universal embedding-norm bound for linear combinations `∑ j, M i j * x j`. -/
lemma norm_mat_vec_le {K : Type} [Field K] [NumberField K] {N : ℕ} (_hN : 0 < N)
    (M : Matrix (Fin N) (Fin N) (𝓞 K)) (x : Fin N → 𝓞 K)
    (ρ : K →+* ℂ) {M_bd B_x : ℝ} (hM_nn : 0 ≤ M_bd) (_hB_nn : 0 ≤ B_x)
    (hM : ∀ i j, ‖ρ (M i j : K)‖ ≤ M_bd) (hx : ∀ j, ‖ρ (x j : K)‖ ≤ B_x)
    (i : Fin N) :
    ‖ρ ((∑ j : Fin N, M i j * x j : 𝓞 K) : K)‖ ≤ (N : ℝ) * M_bd * B_x := by
  have hcoe : ((∑ j : Fin N, M i j * x j : 𝓞 K) : K) =
      ∑ j : Fin N, (M i j : K) * (x j : K) := by
    push_cast; rfl
  rw [hcoe, map_sum]
  calc ‖∑ j : Fin N, ρ ((M i j : K) * (x j : K))‖
      ≤ ∑ j : Fin N, ‖ρ ((M i j : K) * (x j : K))‖ := norm_sum_le _ _
    _ = ∑ j : Fin N, ‖ρ (M i j : K)‖ * ‖ρ (x j : K)‖ := by
        refine Finset.sum_congr rfl fun j _ => by rw [map_mul, norm_mul]
    _ ≤ ∑ _j : Fin N, M_bd * B_x :=
        Finset.sum_le_sum fun j _ => mul_le_mul (hM i j) (hx j) (norm_nonneg _) hM_nn
    _ = (N : ℝ) * M_bd * B_x := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Every point of `D` lies in `enlargeBand ε hε D`. -/
lemma mem_enlargeBand_of_mem {ε : ℝ} (hε : 0 ≤ ε) {D : Band} {r : ℝ} (hr : r ∈ D) :
    r ∈ enlargeBand ε hε D := by
  have hlo : Real.exp (-ε) * D.lo ≤ D.lo :=
    mul_le_of_le_one_left D.pos.le (Real.exp_le_one_iff.mpr (by linarith))
  have hhi : D.hi ≤ Real.exp ε * D.hi :=
    le_mul_of_one_le_left (D.pos.trans D.lt).le (Real.one_le_exp hε)
  exact ⟨hlo.trans hr.1, lt_of_lt_of_le hr.2 hhi⟩

/-- Packet-row `marked` predicate of `frameMarkingSlots`. -/
lemma frameMarkingSlots_marked_pkt {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (k_ext : ℕ)
    (u : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ))
    (i₀ : Fin (Fintype.card pf.pres.ιP)) (l : Fin pf.pres.D.numLeaves) :
    (frameMarkingSlots fsp k_ext (u, g)).marked (Fin.castAdd k_ext i₀)
        (dyadicGateTreeEquiv pf.pres.D l) =
      decide (fsp.dLeafNat u g ((Fintype.equivFin pf.pres.ιP).symm i₀) l = 1) := by
  unfold frameMarkingSlots
  dsimp only
  rw [Fin.addCases_left (motive := fun _ => LeafPath (dyadicGateTree pf.pres.D) → Bool),
    Equiv.symm_apply_apply]

/-- Extension-row `marked` predicate of `frameMarkingSlots` is always `false`. -/
lemma frameMarkingSlots_marked_ext {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (k_ext : ℕ)
    (u : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ))
    (i_ext : Fin k_ext) (p : LeafPath (dyadicGateTree pf.pres.D)) :
    (frameMarkingSlots fsp k_ext (u, g)).marked (Fin.natAdd (Fintype.card pf.pres.ιP) i_ext) p = false := by
  unfold frameMarkingSlots
  dsimp only
  rw [Fin.addCases_right (motive := fun _ => LeafPath (dyadicGateTree pf.pres.D) → Bool)]

end SharedHelpers

/-! ## Section 1 · Large-Prime Old-Band Echoes (`oldBandPrimes`, `calibrated_old_le`) -/

section OldBandEchoBridge

variable {spec : TwoBandSpec} {pf : PresentedFrame spec}
  {a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)}
  {A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M))}

/-- Primes resonant with a single old band `D_old`:
`p ∈ (D_old.lo / (κ₀ * c_max * u_max), D_old.hi / (κ₀ * c_min * u_min))`. -/
def oldPrimeSet (S : FrameGraphSetup pf a A) {slack G : ℝ}
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    (D_old : Band) : Finset Nat.Primes :=
  ((Finset.range (Nat.ceil (D_old.hi / (cs.κ₀ * S.c_min * S.fsp.u_min)) + 1)).subtype Nat.Prime).filter
    fun p : Nat.Primes =>
      D_old.lo / (cs.κ₀ * S.c_max * S.fsp.u_max) < (p.val : ℝ) ∧
      (p.val : ℝ) < D_old.hi / (cs.κ₀ * S.c_min * S.fsp.u_min)

/-- Large-prime set `S_1(G)` covering all Frobenius resonances of `cs.allOldBands`. -/
def oldBandPrimes (S : FrameGraphSetup pf a A) {slack G : ℝ}
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G) :
    Finset Nat.Primes :=
  cs.allOldBands.biUnion (oldPrimeSet S cs)

/-- Large-place set `V_1(G) = S_1(G).biUnion pPlaces`. -/
def oldBandPlaces (S : FrameGraphSetup pf a A) {slack G : ℝ}
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G) :
    Finset (FinPlace (EM spec.base pf.M)) :=
  (oldBandPrimes S cs).biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val)

lemma mem_oldBandPrimes_of_mem_range (S : FrameGraphSetup pf a A) {slack G : ℝ}
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    {D_old : Band} (hD : D_old ∈ cs.allOldBands) (l : Fin pf.pres.D.numLeaves)
    {p : Nat.Primes}
    (hlo : D_old.lo / (cs.κ₀ * (pf.pres.D.leafShare l * S.fsp.u_max)) < (p.val : ℝ))
    (hhi : (p.val : ℝ) < D_old.hi / (cs.κ₀ * (pf.pres.D.leafShare l * S.fsp.u_min))) :
    p ∈ oldBandPrimes S cs := by
  refine Finset.mem_biUnion.mpr ⟨D_old, hD, ?_⟩
  have hc_pos : 0 < pf.pres.D.leafShare l := pf.pres.D.leafShare_pos l
  have hu_max_pos : 0 < S.fsp.u_max := S.fsp.hu_min.trans S.fsp.hu_lt
  have hlo' : D_old.lo / (cs.κ₀ * S.c_max * S.fsp.u_max) < (p.val : ℝ) := by
    refine lt_of_le_of_lt ?_ hlo
    refine div_le_div_of_nonneg_left D_old.pos.le (mul_pos cs.hκ₀_pos (mul_pos hc_pos hu_max_pos)) ?_
    have hle := S.le_c_max l
    have hmul : pf.pres.D.leafShare l * S.fsp.u_max ≤ S.c_max * S.fsp.u_max :=
      mul_le_mul_of_nonneg_right hle hu_max_pos.le
    nlinarith [cs.hκ₀_pos]
  have hhi' : (p.val : ℝ) < D_old.hi / (cs.κ₀ * S.c_min * S.fsp.u_min) := by
    refine lt_of_lt_of_le hhi ?_
    refine div_le_div_of_nonneg_left (D_old.pos.trans D_old.lt).le
      (mul_pos (mul_pos cs.hκ₀_pos S.c_min_pos) S.fsp.hu_min) ?_
    have hle := S.c_min_le l
    have hmul : S.c_min * S.fsp.u_min ≤ pf.pres.D.leafShare l * S.fsp.u_min :=
      mul_le_mul_of_nonneg_right hle S.fsp.hu_min.le
    nlinarith [cs.hκ₀_pos]
  have hceil : p.val < Nat.ceil (D_old.hi / (cs.κ₀ * S.c_min * S.fsp.u_min)) + 1 := by
    have h1 : (p.val : ℝ) ≤ (Nat.ceil (D_old.hi / (cs.κ₀ * S.c_min * S.fsp.u_min)) : ℝ) :=
      hhi'.le.trans (Nat.le_ceil _)
    have h2 : p.val ≤ Nat.ceil (D_old.hi / (cs.κ₀ * S.c_min * S.fsp.u_min)) := by exact_mod_cast h1
    omega
  dsimp only [oldPrimeSet]
  exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mpr (Finset.mem_range.mpr hceil), hlo', hhi'⟩

lemma oldBandPrimes_lower_bound (S : FrameGraphSetup pf a A) {slack G : ℝ}
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    {p : Nat.Primes} (hp : p ∈ oldBandPrimes S cs) :
    Real.exp G / (S.c_max * S.fsp.u_max) < (p.val : ℝ) := by
  have hu_max_pos : 0 < S.fsp.u_max := S.fsp.hu_min.trans S.fsp.hu_lt
  obtain ⟨D_old, hD, hpD⟩ := Finset.mem_biUnion.mp hp
  have hlo : D_old.lo / (cs.κ₀ * S.c_max * S.fsp.u_max) < (p.val : ℝ) :=
    (Finset.mem_filter.mp hpD).2.1
  have hfreq := cs.hallOld_freq D_old hD
  have hquot : Real.exp G / (S.c_max * S.fsp.u_max) ≤
      D_old.lo / (cs.κ₀ * S.c_max * S.fsp.u_max) := by
    have h1 : Real.exp G / (S.c_max * S.fsp.u_max) =
        (cs.κ₀ * Real.exp G) / (cs.κ₀ * S.c_max * S.fsp.u_max) := by
      have hne1 : cs.κ₀ ≠ 0 := cs.hκ₀_pos.ne'
      have hne2 : S.c_max * S.fsp.u_max ≠ 0 := (mul_pos S.c_max_pos hu_max_pos).ne'
      field_simp [hne1, hne2]
    rw [h1]
    exact div_le_div_of_nonneg_right hfreq (mul_pos (mul_pos cs.hκ₀_pos S.c_max_pos) hu_max_pos).le
  exact lt_of_le_of_lt hquot hlo

lemma oldBandPrimes_disjoint_S0 (S : FrameGraphSetup pf a A) {slack G : ℝ}
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    (hS0_lt : ∀ q ∈ S.S_0, (q.val : ℝ) ≤ Real.exp G / (S.c_max * S.fsp.u_max)) :
    Disjoint S.S_0 (oldBandPrimes S cs) := by
  rw [Finset.disjoint_left]
  intro p hp0 hp1
  linarith [hS0_lt p hp0, oldBandPrimes_lower_bound S cs hp1]

lemma oldBandPlaces_disjoint_V0 (S : FrameGraphSetup pf a A) {slack G : ℝ}
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    (hS0_lt : ∀ q ∈ S.S_0, (q.val : ℝ) ≤ Real.exp G / (S.c_max * S.fsp.u_max)) :
    Disjoint S.V_0 (oldBandPlaces S cs) := by
  rw [Finset.disjoint_left]
  intro v hv0 hv1
  obtain ⟨p₀, hp₀, hvp₀⟩ := Finset.mem_biUnion.mp hv0
  obtain ⟨p₁, hp₁, hvp₁⟩ := Finset.mem_biUnion.mp hv1
  have hp_eq : p₀ = p₁ := Subtype.ext ((mem_pPlaces.mp hvp₀).symm.trans (mem_pPlaces.mp hvp₁))
  subst hp_eq
  exact Finset.disjoint_left.mp (oldBandPrimes_disjoint_S0 S cs hS0_lt) hp₀ hp₁

lemma oldBandPrimes_unramified (S : FrameGraphSetup pf a A) {slack G : ℝ}
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    (hdiscr_lt : |(NumberField.discr (EM spec.base pf.M) : ℝ)| ≤ Real.exp G / (S.c_max * S.fsp.u_max)) :
    ∀ p ∈ oldBandPrimes S cs, ∀ v ∈ pPlaces (EM spec.base pf.M) p.val,
      v.abv (NumberField.discr (EM spec.base pf.M)) = 1 := by
  intro p hp v hv
  have hcoe : (((NumberField.discr (EM spec.base pf.M) : 𝓞 (EM spec.base pf.M)) : EM spec.base pf.M)) =
      (NumberField.discr (EM spec.base pf.M) : EM spec.base pf.M) := by simp
  rw [← hcoe, v.abv_eq_one_iff, v.intCast_mem, mem_pPlaces.mp hv]
  intro hdvd
  have hne : NumberField.discr (EM spec.base pf.M) ≠ 0 := NumberField.discr_ne_zero (EM spec.base pf.M)
  have hle_abs : (p.val : ℝ) ≤ |(NumberField.discr (EM spec.base pf.M) : ℝ)| := by
    have h1 : p.val ≤ (NumberField.discr (EM spec.base pf.M)).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hdvd)
    have h2 : ((NumberField.discr (EM spec.base pf.M)).natAbs : ℝ) = |(NumberField.discr (EM spec.base pf.M) : ℝ)| := by
      simp [Int.cast_abs]
    rw [← h2]; exact_mod_cast h1
  linarith [oldBandPrimes_lower_bound S cs hp, hdiscr_lt]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith [hunion, ih]

/-- Explicit Mertens upper bound on `∑ p ∈ oldBandPrimes S cs, log p / p`. -/
lemma sum_log_div_prime_oldBandPrimes_le (S : FrameGraphSetup pf a A) {slack G : ℝ}
    (_hG_pos : 0 < G)
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    (hA_ge2 : 2 ≤ Real.exp G / (S.c_max * S.fsp.u_max))
    (hdiscr_lt : |(NumberField.discr (EM spec.base pf.M) : ℝ)| ≤ Real.exp G / (S.c_max * S.fsp.u_max)) :
    ∑ p ∈ oldBandPrimes S cs, Real.log (p.val : ℝ) / (p.val : ℝ) ≤
      G ^ 10 * (((S.k_tot : ℝ) + 2) * (Real.log G) ^ 8 +
        Real.log ((S.c_max * S.fsp.u_max) / (S.c_min * S.fsp.u_min)) + S.C_mert) := by
  have hu_max_pos : 0 < S.fsp.u_max := S.fsp.hu_min.trans S.fsp.hu_lt
  have hunram := oldBandPrimes_unramified S cs hdiscr_lt
  have hterm_nn : ∀ p : Nat.Primes, 0 ≤ Real.log (p.val : ℝ) / (p.val : ℝ) := fun p =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)) (Nat.cast_nonneg _)
  have hbi : ∑ p ∈ oldBandPrimes S cs, Real.log (p.val : ℝ) / (p.val : ℝ) ≤
      ∑ D_old ∈ cs.allOldBands, ∑ p ∈ oldPrimeSet S cs D_old, Real.log (p.val : ℝ) / (p.val : ℝ) :=
    sum_biUnion_le_of_nonneg cs.allOldBands (oldPrimeSet S cs) _ hterm_nn
  have hper_D : ∀ D_old ∈ cs.allOldBands,
      ∑ p ∈ oldPrimeSet S cs D_old, Real.log (p.val : ℝ) / (p.val : ℝ) ≤
        ((S.k_tot : ℝ) + 2) * (Real.log G) ^ 8 +
          Real.log ((S.c_max * S.fsp.u_max) / (S.c_min * S.fsp.u_min)) + S.C_mert := fun D_old hD => by
    let A_lo := D_old.lo / (cs.κ₀ * S.c_max * S.fsp.u_max)
    let B_hi := D_old.hi / (cs.κ₀ * S.c_min * S.fsp.u_min)
    have hA_lo_ge : Real.exp G / (S.c_max * S.fsp.u_max) ≤ A_lo := by
      dsimp only [A_lo]
      have h1 : Real.exp G / (S.c_max * S.fsp.u_max) =
          (cs.κ₀ * Real.exp G) / (cs.κ₀ * S.c_max * S.fsp.u_max) := by
        field_simp [cs.hκ₀_pos.ne', (mul_pos S.c_max_pos hu_max_pos).ne']
      rw [h1]
      exact div_le_div_of_nonneg_right (cs.hallOld_freq D_old hD)
        (mul_pos (mul_pos cs.hκ₀_pos S.c_max_pos) hu_max_pos).le
    have hA2 : 2 ≤ A_lo := hA_ge2.trans hA_lo_ge
    have hAB : A_lo ≤ B_hi := by
      dsimp only [A_lo, B_hi]
      have h1 : D_old.lo ≤ D_old.hi := D_old.lt.le
      have h2 : cs.κ₀ * S.c_min * S.fsp.u_min ≤ cs.κ₀ * S.c_max * S.fsp.u_max := by
        have hc : S.c_min ≤ S.c_max := (S.c_min_le ⟨0, FrameGraphSetup.numLeaves_pos_aux pf⟩).trans
          (S.le_c_max ⟨0, FrameGraphSetup.numLeaves_pos_aux pf⟩)
        have hu : S.fsp.u_min ≤ S.fsp.u_max := S.fsp.hu_lt.le
        have hmul : S.c_min * S.fsp.u_min ≤ S.c_max * S.fsp.u_max :=
          mul_le_mul hc hu S.fsp.hu_min.le S.c_max_pos.le
        nlinarith [cs.hκ₀_pos]
      exact (div_le_div_of_nonneg_right h1 (mul_pos (mul_pos cs.hκ₀_pos S.c_max_pos) hu_max_pos).le).trans
        (div_le_div_of_nonneg_left (D_old.pos.trans D_old.lt).le
          (mul_pos (mul_pos cs.hκ₀_pos S.c_min_pos) S.fsp.hu_min) h2)
    have hmert := S.hC_mert_spec A_lo B_hi (oldPrimeSet S cs D_old) hA2 hAB
      (fun p hp => ⟨(Finset.mem_filter.mp hp).2.1.le, (Finset.mem_filter.mp hp).2.2.le⟩)
      (fun p hp => hunram p (Finset.mem_biUnion.mpr ⟨D_old, hD, hp⟩))
    have hlog_BA : Real.log (B_hi / A_lo) =
        D_old.len + Real.log ((S.c_max * S.fsp.u_max) / (S.c_min * S.fsp.u_min)) := by
      have hquot : B_hi / A_lo =
          (D_old.hi / D_old.lo) * ((S.c_max * S.fsp.u_max) / (S.c_min * S.fsp.u_min)) := by
        dsimp only [A_lo, B_hi]
        field_simp [cs.hκ₀_pos.ne', D_old.pos.ne', S.c_min_pos.ne', S.c_max_pos.ne',
          S.fsp.hu_min.ne', hu_max_pos.ne']
      rw [hquot, Real.log_mul (div_pos (D_old.pos.trans D_old.lt) D_old.pos).ne'
        (div_pos (mul_pos S.c_max_pos hu_max_pos) (mul_pos S.c_min_pos S.fsp.hu_min)).ne']
      rfl
    have hexp_le1 : Real.exp (-S.hCheb.c * Real.sqrt (Real.log A_lo)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr S.hCheb.c_pos.le) (Real.sqrt_nonneg _))
    have hlen := cs.hallOld_len D_old hD
    rw [hlog_BA] at hmert
    nlinarith [S.hC_mert_pos]
  have hB_nn : 0 ≤ ((S.k_tot : ℝ) + 2) * (Real.log G) ^ 8 +
      Real.log ((S.c_max * S.fsp.u_max) / (S.c_min * S.fsp.u_min)) + S.C_mert := by
    have h1 : 0 ≤ ((S.k_tot : ℝ) + 2) * (Real.log G) ^ 8 :=
      mul_nonneg (by positivity) (Even.pow_nonneg (by decide : Even 8) _)
    have h2 : 1 ≤ (S.c_max * S.fsp.u_max) / (S.c_min * S.fsp.u_min) := by
      rw [one_le_div (mul_pos S.c_min_pos S.fsp.hu_min)]
      exact mul_le_mul ((S.c_min_le ⟨0, FrameGraphSetup.numLeaves_pos_aux pf⟩).trans
        (S.le_c_max ⟨0, FrameGraphSetup.numLeaves_pos_aux pf⟩)) S.fsp.hu_lt.le
        S.fsp.hu_min.le S.c_max_pos.le
    linarith [Real.log_nonneg h2, S.hC_mert_pos]
  calc ∑ p ∈ oldBandPrimes S cs, Real.log (p.val : ℝ) / (p.val : ℝ)
      ≤ ∑ D_old ∈ cs.allOldBands, ∑ p ∈ oldPrimeSet S cs D_old, Real.log (p.val : ℝ) / (p.val : ℝ) := hbi
    _ ≤ ∑ _D_old ∈ cs.allOldBands, (((S.k_tot : ℝ) + 2) * (Real.log G) ^ 8 +
          Real.log ((S.c_max * S.fsp.u_max) / (S.c_min * S.fsp.u_min)) + S.C_mert) :=
        Finset.sum_le_sum hper_D
    _ = (cs.allOldBands.card : ℝ) * (((S.k_tot : ℝ) + 2) * (Real.log G) ^ 8 +
          Real.log ((S.c_max * S.fsp.u_max) / (S.c_min * S.fsp.u_min)) + S.C_mert) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ G ^ 10 * (((S.k_tot : ℝ) + 2) * (Real.log G) ^ 8 +
          Real.log ((S.c_max * S.fsp.u_max) / (S.c_min * S.fsp.u_min)) + S.C_mert) :=
        mul_le_mul_of_nonneg_right cs.hallOld_card hB_nn

/-- At any place `v ∉ pf.V_set`, `Y.tapsFlag` for `frameBlocks S.fsp` equals `Y.taps0`. -/
lemma frameFilteredSignals_tapsFlag_eq_taps0 (S : FrameGraphSetup pf a A)
    {X A_idx : Type} [Fintype A_idx] {A_X : Env X} {b_batch : ℕ} (I₀ : Sector)
    (x_prime : Fin (S.k_tot + S.r) → A_idx → Fin b_batch → X → 𝓞 (EM spec.base pf.M))
    (hx_prime : ∀ i α d, A_X.Typed I₀ (x_prime i α d))
    (d_α : A_idx → ℝ) {v : FinPlace (EM spec.base pf.M)} (hv : v ∉ pf.V_set) :
    let Y := frameFilteredSignals S.fsp I₀ x_prime hx_prime d_α S.t_h
    Y.tapsFlag (fun blk => (frameBlocks S.fsp blk).flagMatrix v)
      (fun blk => (frameBlocks S.fsp blk).flagWeights v) = Y.taps0 := by
  intro Y
  have hflag := frame_rowFlag_eq_diff_add_tapsFlag S.fsp S.L_pkt A I₀ x_prime hx_prime d_α S.t_h S.U v
  have hpure := frame_rowPure_eq_diff_add_taps0 S.fsp S.L_pkt A I₀ x_prime hx_prime d_α S.t_h S.U
  have hM_eq : frameMFlag pf S.L_pkt A v = frameMDiff pf S.L_pkt A := by
    unfold frameMFlag frameMDiff diffFormMatrix coldFlagMat
    rw [ite_eq_right hv]
  have hw_zero : ∀ j : Fin S.r, coldFlagWeight pf v j = 0 := fun j => by
    unfold coldFlagWeight; rw [dite_eq_right hv]; rfl
  have hrow_eq :
      (∑ i : Fin (S.k_tot + S.r), ∑ α : A_idx, ∑ d : Fin b_batch,
        Test.tap ⟨Cut.full I₀, fun w => ∑ j, frameMFlag pf S.L_pkt A v i j * x_prime j α d w,
          fun _ _ h0 => Finset.sum_congr rfl fun j _ =>
            congrArg (frameMFlag pf S.L_pkt A v i j * ·) (hx_prime j α d h0), 0⟩
          (d_α α + Fin.addCases (motive := fun _ => ℝ) (fun _ => S.U)
            (fun j => S.t_h (frameBlockOfCol pf j) + coldFlagWeight pf v j) i)) =
      (∑ i : Fin (S.k_tot + S.r), ∑ α : A_idx, ∑ d : Fin b_batch,
        Test.tap ⟨Cut.full I₀, fun w => ∑ j, frameMDiff pf S.L_pkt A i j * x_prime j α d w,
          fun _ _ h0 => Finset.sum_congr rfl fun j _ =>
            congrArg (frameMDiff pf S.L_pkt A i j * ·) (hx_prime j α d h0), 0⟩
          (d_α α + Fin.addCases (motive := fun _ => ℝ) (fun _ => S.U)
            (fun j => S.t_h (frameBlockOfCol pf j)) i)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun d _ => ?_
    have hh_eq : Fin.addCases (motive := fun _ => ℝ) (fun _ => S.U)
        (fun j => S.t_h (frameBlockOfCol pf j) + coldFlagWeight pf v j) i =
      Fin.addCases (motive := fun _ => ℝ) (fun _ => S.U)
        (fun j => S.t_h (frameBlockOfCol pf j)) i := by
      simp_rw [hw_zero, add_zero]
    rw [hh_eq]
    congr 1
    refine Tap.ext rfl (funext fun w => ?_) rfl
    change (∑ j : Fin (S.k_tot + S.r), frameMFlag pf S.L_pkt A v i j * x_prime j α d w) =
      ∑ j : Fin (S.k_tot + S.r), frameMDiff pf S.L_pkt A i j * x_prime j α d w
    exact Finset.sum_congr rfl fun j _ => by rw [hM_eq]
  have hadd_eq : frameDiffTest S.L_pkt A I₀ x_prime hx_prime d_α S.U +
      Y.tapsFlag (fun blk => (frameBlocks S.fsp blk).flagMatrix v)
        (fun blk => (frameBlocks S.fsp blk).flagWeights v) =
      frameDiffTest S.L_pkt A I₀ x_prime hx_prime d_α S.U + Y.taps0 := by
    rw [← hflag, hrow_eq, hpure]
  exact add_left_cancel hadd_eq

set_option maxHeartbeats 800000 in
/-- **Master `old_le` theorem (`calibrated_old_le`, `eq:D5old`):**
for large `G`, proves the weighted sum over `v ∈ oldBandPlaces S cs` of the `L_star`-averaged
trial saving recovers `old = ∑ j, ∑ l, R_slot (d_leaf j l) * ℓ_bar l / (c_l * e)` up to an
explicit error `err_old` tending to `0` as `G → ∞`! -/
theorem calibrated_old_le (S : FrameGraphSetup pf a A)
    {slack G δ_bg : ℝ} (hG_ge1 : 1 ≤ G) (hδ_nn : 0 ≤ δ_bg)
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    (a_X : Test (EM spec.base pf.M) cs.A_X) (ha_X_taps : a_X.Taps)
    (ha_X_close : ∀ s : ℝ, 0 ≤ s → (cs.bg_X s).Close (a_X.scale s) (s * δ_bg))
    (hdisj : ∀ j l, Archimedean.DisjointInteriors (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)))
    (hstrict : ∀ j l, ∀ b ∈ enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l), b.q < b.p)
    (hA_ge2 : 2 ≤ Real.exp G / (S.c_max * S.fsp.u_max))
    (hS0_lt : ∀ q ∈ S.S_0, (q.val : ℝ) ≤ Real.exp G / (S.c_max * S.fsp.u_max))
    (hdiscr_lt : |(NumberField.discr (EM spec.base pf.M) : ℝ)| ≤ Real.exp G / (S.c_max * S.fsp.u_max))
    (hs_le1 : 1 / (S.c_min * S.fsp.u_min) ≤ cs.T_M) :
    let Y := frameFilteredSignals S.fsp cs.I₀ cs.x_prime cs.hx_prime_typed cs.d_α S.t_h
    let ιG := { t : Fin (Fintype.card pf.pres.ιP) × cs.A_idx × Fin pf.pres.D.numLeaves //
      0 < (leafScaledPieces S.fsp ((Fintype.equivFin pf.pres.ιP).symm t.1) t.2.2).length }
    let T_grp : Test (EM spec.base pf.M) cs.A_X :=
      ∑ t : ιG, (leafJointGroup S.fsp cs.hb_pos cs.ta cs.hleaf_mass_eq cs.x_leaf cs.hx_leaf_typed
        cs.hε_pos.le cs.T_M t.1.1 t.1.2.1 t.1.2.2 t.2 (hdisj _ _) (hstrict _ _)).test cs.κ₀ cs.hκ₀_pos
    let T_diff := frameDiffTest S.L_pkt A cs.I₀ cs.x_prime cs.hx_prime_typed cs.d_α S.U
    let T_base_trial (l : Fin cs.L_star) : Test (EM spec.base pf.M) cs.A_X :=
      a_X + cs.T_old_marks_X + T_grp + cs.T_pref_X l.val + cs.T_basal_X + T_diff
    let V_1 := oldBandPlaces S cs
    let e : ℝ := (Fintype.card pf.F_data.G : ℝ)
    let ℓ_bar (l : Fin pf.pres.D.numLeaves) : ℝ :=
      𝔼 α : cs.A_idx, cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l)
    let old : ℝ := ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
      R_slot pf.F_data (pf.pres.d_leaf j l) * ℓ_bar l / (pf.pres.D.leafShare l * e)
    let K_0 : ℝ := 1 / (S.c_min * S.fsp.u_min)
    let M_mert : ℝ := G ^ 10 * (((S.k_tot : ℝ) + 2) * (Real.log G) ^ 8 +
      Real.log ((S.c_max * S.fsp.u_max) / (S.c_min * S.fsp.u_min)) + S.C_mert)
    let H_ent : ℝ := cs.H_norm + Real.log (((S.k_tot + S.r : ℕ) : ℝ) * S.M_max)
    let C_oth : ℝ :=
      ((S.k_tot + S.r : ℕ) : ℝ) * G ^ 10 * (S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * cs.H_norm) +
      ((S.k_tot + S.r : ℕ) : ℝ) * (G ^ 10 + S.U) * (S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * H_ent)
    let err_echo : ℝ :=
      G ^ 10 * (S.C_echo * Real.exp (-S.hCheb.c * Real.sqrt (Real.log (Real.exp G / (S.c_max * S.fsp.u_max))))) *
        (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
          R_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l)
    let err_rem : ℝ := (K_0 / cs.T_M) * M_mert * (cs.err + δ_bg / cs.denom + C_oth)
    old - (err_echo + err_rem) ≤
      ∑ v ∈ V_1, v.place.weight * 𝔼 l : Fin cs.L_star,
        (S.J_sys.sys.C.cost (T_base_trial l + Y.taps0) -
         (S.J_sys.sys.W v cs.κ₀).cost (T_base_trial l +
           Y.tapsFlag (fun blk => (frameBlocks S.fsp blk).flagMatrix v)
             (fun blk => (frameBlocks S.fsp blk).flagWeights v))) / cs.denom := by
  intro Y ιG T_grp T_diff T_base_trial V_1 e ℓ_bar old K_0 M_mert H_ent C_oth err_echo err_rem
  let P := S.J_sys.sys
  let S_1 := oldBandPrimes S cs
  let eL := dyadicGateTreeEquiv pf.pres.D
  let eP := Fintype.equivFin pf.pres.ιP
  let M_diff := frameMDiff pf S.L_pkt A
  let y_row (i : Fin (S.k_tot + S.r)) (α : cs.A_idx) (d : Fin cs.b_batch) (w : cs.EnvX_ty) : 𝓞 (EM spec.base pf.M) :=
    ∑ j : Fin (S.k_tot + S.r), M_diff i j * cs.x_prime j α d w
  let hy : ∀ i α d, cs.A_X.Typed cs.I₀ (y_row i α d) := fun i α d _ _ h0 =>
    Finset.sum_congr rfl fun j _ => congrArg (M_diff i j * ·) (cs.hx_prime_typed j α d h0)
  let T_row_base : Test (EM spec.base pf.M) cs.A_X :=
    ∑ i : Fin (S.k_tot + S.r), ∑ α : cs.A_idx, ∑ d : Fin cs.b_batch,
      Test.tap ⟨Cut.full cs.I₀, y_row i α d, hy i α d, 0⟩ (cs.d_α α + S.h_base i)
  have hbase_eq : T_row_base = T_diff + Y.taps0 :=
    frame_rowPure_eq_diff_add_taps0 S.fsp S.L_pkt A cs.I₀ cs.x_prime cs.hx_prime_typed cs.d_α S.t_h S.U
  have hT_row_base_taps : T_row_base.Taps := by
    dsimp only [T_row_base, Test.Taps]
    simp only [Test.all_sum, Test.all_tap, implies_true]
  have hV1_disj : Disjoint S.V_0 V_1 := oldBandPlaces_disjoint_V0 S cs hS0_lt
  have hunram : ∀ p ∈ S_1, ∀ v ∈ pPlaces (EM spec.base pf.M) p.val, v.abv (NumberField.discr (EM spec.base pf.M)) = 1 :=
    oldBandPrimes_unramified S cs hdiscr_lt
  -- Universal bound `P.C.cost (cs.T_basal_X + T_row_base) / cs.denom ≤ C_oth`
  have hoth_bd : P.C.cost (cs.T_basal_X + T_row_base) / cs.denom ≤ C_oth := by
    have h1 : P.C.cost cs.T_basal_X / cs.denom ≤
        ((S.k_tot + S.r : ℕ) : ℝ) * G ^ 10 * (S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * cs.H_norm) := by
      rw [cs.hT_basal_X_eq]
      exact S.exact_taps_cold_cost_le cs.I₀ cs.x_prime cs.hx_prime_typed (fun _ α => cs.d_α α)
        (by positivity) cs.hH_norm_nn (fun _ α => cs.hd_α_nn α) (fun _ α => cs.hd_α_upper α)
        cs.hx_prime_norm cs.hdenom_eq cs.hdenom_pos
    have hkr_pos : 0 < S.k_tot + S.r := by
      have : 0 < frameRank pf := by unfold frameRank; omega
      dsimp only [FrameGraphSetup.k_tot, FrameGraphSetup.r]; omega
    have hM_diff_bd : ∀ (ρ : EM spec.base pf.M →+* ℂ) (i j : Fin (S.k_tot + S.r)),
        ‖ρ (M_diff i j : EM spec.base pf.M)‖ ≤ S.M_max := fun ρ i j => by
      have hex : ∃ v₀ : FinPlace (EM spec.base pf.M), v₀ ∉ pf.V_set := by
        obtain ⟨p₀, hp₀⟩ := Nat.exists_infinite_primes
          ((pf.S_P.sup fun q : Nat.Primes => q.val) + 1)
        have : Fact p₀.Prime := ⟨hp₀.2⟩
        obtain ⟨v₀, hv₀⟩ := pPlaces_nonempty (EM spec.base pf.M) p₀
        refine ⟨v₀, fun hmem => ?_⟩
        rw [pf.hV_set] at hmem
        obtain ⟨q, hq, hvq⟩ := Finset.mem_biUnion.mp hmem
        have hqp : q.val = p₀ := (mem_pPlaces.mp hvq).symm.trans (mem_pPlaces.mp hv₀)
        have hle := Finset.le_sup (f := fun q : Nat.Primes => q.val) hq
        omega
      obtain ⟨v₀, hv₀⟩ := hex
      have hEq : frameMFlag pf S.L_pkt A v₀ = M_diff := by
        unfold frameMFlag M_diff frameMDiff diffFormMatrix coldFlagMat
        rw [ite_eq_right hv₀]
      rw [← hEq]
      exact S.hM_max_bound v₀ ρ i j
    have hH_ent_nn : 0 ≤ H_ent := by
      have hge1 : 1 ≤ ((S.k_tot + S.r : ℕ) : ℝ) * S.M_max := by
        have h1 : (1 : ℝ) ≤ ((S.k_tot + S.r : ℕ) : ℝ) := by exact_mod_cast hkr_pos
        nlinarith [S.hM_max_ge]
      exact add_nonneg cs.hH_norm_nn (Real.log_nonneg hge1)
    have h2 : P.C.cost T_row_base / cs.denom ≤
        ((S.k_tot + S.r : ℕ) : ℝ) * (G ^ 10 + S.U) * (S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * H_ent) := by
      refine S.exact_taps_cold_cost_le cs.I₀ y_row hy (fun i α => cs.d_α α + S.h_base i)
        (add_nonneg (by positivity) S.hU_pos.le) hH_ent_nn
        (fun i α => add_nonneg (cs.hd_α_nn α) (S.h_base_spec.2.2 i))
        (fun i α => add_le_add (cs.hd_α_upper α) (S.h_base_spec.1 i))
        (fun i α d w ρ => ?_) cs.hdenom_eq cs.hdenom_pos
      have hnm := norm_mat_vec_le hkr_pos M_diff (fun j => cs.x_prime j α d w) ρ
        (le_trans zero_le_one S.hM_max_ge) (Real.exp_pos cs.H_norm).le
        (hM_diff_bd ρ) (fun j => cs.hx_prime_norm j α d w ρ) i
      have hexp : Real.exp H_ent = ((S.k_tot + S.r : ℕ) : ℝ) * S.M_max * Real.exp cs.H_norm := by
        dsimp only [H_ent]
        rw [Real.exp_add, Real.exp_log (mul_pos (Nat.cast_pos.mpr hkr_pos) (lt_of_lt_of_le zero_lt_one S.hM_max_ge))]
        ring
      rwa [hexp]
    have hsub := div_le_div_of_nonneg_right (P.C_add_le cs.T_basal_X T_row_base) cs.hdenom_pos.le
    rw [add_div] at hsub
    linarith
  -- Per-place local echo saving helper at `v ∈ V_1`
  let echoSum_v (v : FinPlace (EM spec.base pf.M)) : ℝ :=
    𝔼 α : cs.A_idx, ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
      ∑ o : cs.OldIdx α (eL l),
        ∑ u ∈ Finset.univ.filter (fun u : Fin S.fsp.N_part =>
            S.fsp.dLeafNat u ((frob v)⁻¹ * cs.old_g α (eL l) o) j l = 1),
          oldEchoAmount ((S.fsp.part.piece u).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l))
            cs.κ₀ (cs.old_D_nom α (eL l) o) v.resPrime
  have hper_vl : ∀ v ∈ V_1, ∀ l : Fin cs.L_star,
      echoSum_v v - (K_0 / cs.T_M) * (Real.log (v.resPrime.val : ℝ) / (v.resPrime.val : ℝ)) *
        (cs.err + δ_bg / cs.denom + C_oth) ≤
      (P.C.cost (T_base_trial l + Y.taps0) -
       (P.W v cs.κ₀).cost (T_base_trial l +
         Y.tapsFlag (fun blk => (frameBlocks S.fsp blk).flagMatrix v)
           (fun blk => (frameBlocks S.fsp blk).flagWeights v))) / cs.denom := fun v hv l => by
    have hv_not_V0 : v ∉ S.V_0 := Finset.disjoint_right.mp hV1_disj hv
    have hv_not_Vset : v ∉ pf.V_set := fun hmem => hv_not_V0 (S.V_set_subset_V_0 hmem)
    obtain ⟨p_v, hp_v_mem, hvp_v⟩ := Finset.mem_biUnion.mp hv
    have hu_discr : v.abv (NumberField.discr (EM spec.base pf.M)) = 1 := hunram p_v hp_v_mem v hvp_v
    have htflag_eq : Y.tapsFlag (fun blk => (frameBlocks S.fsp blk).flagMatrix v)
        (fun blk => (frameBlocks S.fsp blk).flagWeights v) = Y.taps0 :=
      frameFilteredSignals_tapsFlag_eq_taps0 S cs.I₀ cs.x_prime cs.hx_prime_typed cs.d_α hv_not_Vset
    rw [htflag_eq]
    -- Identify `T_base_trial l + Y.taps0` with `Y_std = a_X + cs.T_marks_X + T_other`
    let T_other : Test (EM spec.base pf.M) cs.A_X := cs.T_pref_X l.val + (cs.T_basal_X + T_row_base)
    let Y_std : Test (EM spec.base pf.M) cs.A_X := a_X + cs.T_marks_X + T_other
    have hread_eq : ∀ {v' : FinPlace (EM spec.base pf.M)} {κ' : ℝ} (L : ScaledModel v' κ'),
        (T_base_trial l + Y.taps0).read L = Y_std.read L := fun L => by
      have hgrp : cs.T_curr_marks_X.read L = T_grp.read L := by
        have h := read_sum_leafJointGroup_eq_T_curr_marks S.fsp cs.hb_pos cs.ta cs.hleaf_mass_eq
          cs.x_leaf cs.hx_leaf_typed cs.hκ₀_pos cs.hε_pos cs.hT_M_pos.le hdisj hstrict L
        dsimp only at h
        rwa [← cs.hT_curr_marks_X_eq] at h
      dsimp only [T_base_trial, Y_std, T_other]
      rw [hbase_eq, cs.hT_marks_X_eq]
      simp only [Test.read_add, hgrp]
      ac_rfl
    have hC_eq : P.C.cost (T_base_trial l + Y.taps0) = P.C.cost Y_std :=
      cold_cost_eq_of_read_eq P _ _ fun L => hread_eq L
    have hW_eq : (P.W v cs.κ₀).cost (T_base_trial l + Y.taps0) = (P.W v cs.κ₀).cost Y_std :=
      warm_cost_eq_of_read_eq P cs.hκ₀_pos _ _ fun L => hread_eq L
    rw [hC_eq, hW_eq]
    -- Apply `recession_reduced_markers_only` with `s = K_0 * (log p / p) / T_M`!
    have hp_gt1 : (1 : ℝ) < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
    have hp_pos : (0 : ℝ) < (v.resPrime.val : ℝ) := zero_lt_one.trans hp_gt1
    have hlogp_pos : 0 < Real.log (v.resPrime.val : ℝ) := Real.log_pos hp_gt1
    have hlogp_div_le1 : Real.log (v.resPrime.val : ℝ) / (v.resPrime.val : ℝ) ≤ 1 := by
      rw [div_le_one hp_pos]
      linarith [Real.log_le_sub_one_of_pos hp_pos]
    let s : ℝ := K_0 * (Real.log (v.resPrime.val : ℝ) / (v.resPrime.val : ℝ)) / cs.T_M
    have hK0_pos : 0 < K_0 := div_pos zero_lt_one (mul_pos S.c_min_pos S.fsp.hu_min)
    have hs_pos : 0 < s := div_pos (mul_pos hK0_pos (div_pos hlogp_pos hp_pos)) cs.hT_M_pos
    have hs_le1' : s ≤ 1 := by
      dsimp only [s]
      rw [div_le_one cs.hT_M_pos]
      calc K_0 * (Real.log (v.resPrime.val : ℝ) / (v.resPrime.val : ℝ))
          ≤ K_0 * 1 := mul_le_mul_of_nonneg_left hlogp_div_le1 hK0_pos.le
        _ = K_0 := mul_one _
        _ ≤ cs.T_M := hs_le1
    have hT_other_pure : T_other.Pure := by
      dsimp only [T_other]
      rw [Test.Pure, Test.all_add, Test.all_add]
      exact ⟨(T_pref_X_taps cs l.val).pure, (T_basal_X_taps cs).pure, hT_row_base_taps.pure⟩
    have hrec := recession_reduced_markers_only P v cs.hκ₀_pos a_X cs.T_marks_X T_other
      ha_X_taps.pure (T_marks_X_pure cs) hT_other_pure s hs_pos hs_le1'
    dsimp only at hrec
    -- Step A: Lower-bound `P.C.cost Y_std - P.C.cost a_X - P.C.cost T_other`
    have hC_low : (cs.cap_old_marks + cs.cap_curr_marks) -
        cs.denom * (cs.err + δ_bg / cs.denom + C_oth) ≤
        (P.C.cost Y_std - P.C.cost a_X) - P.C.cost T_other := by
      have hmono : P.C.cost (cs.T_marks_X + cs.T_pref_X l.val + a_X) ≤ P.C.cost Y_std := by
        refine cold_cost_mono P fun L => ?_
        dsimp only [Y_std, T_other]
        simp only [Test.read_add]
        exact sup_le (sup_le (le_sup_of_le_left le_sup_right) (le_sup_of_le_right le_sup_left))
          (le_sup_of_le_left le_sup_left)
      have hclose := abs_le.mp (Background.net_close P.C_transfer
        (by simpa only [one_mul, Test.scale_one] using ha_X_close 1 zero_le_one)
        (cs.T_marks_X + cs.T_pref_X l.val))
      have hsat := abs_le.mp (cs.prior_sat_X l.val (Nat.lt_add_right S.a_max l.isLt))
      have hsat_mul : (cs.cap_old_marks + cs.cap_curr_marks) +
          cs.denom * (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
            Real.log (cs.P_mod l.val : ℝ) * cs.T_P) - cs.denom * cs.err ≤
          (cs.bg_X 1).net P.C (cs.T_marks_X + cs.T_pref_X l.val) := by
        have h1 : (cs.cap_old_marks + cs.cap_curr_marks) / cs.denom +
            ((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
              Real.log (cs.P_mod l.val : ℝ) * cs.T_P - cs.err ≤
            (cs.bg_X 1).net P.C (cs.T_marks_X + cs.T_pref_X l.val) / cs.denom := by
          linarith [hsat.1]
        have h2 := mul_le_mul_of_nonneg_left h1 cs.hdenom_pos.le
        have hne : cs.denom ≠ 0 := cs.hdenom_pos.ne'
        have hL_eq : cs.denom * ((cs.cap_old_marks + cs.cap_curr_marks) / cs.denom +
            ((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
              Real.log (cs.P_mod l.val : ℝ) * cs.T_P - cs.err) =
            (cs.cap_old_marks + cs.cap_curr_marks) +
              cs.denom * (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
                Real.log (cs.P_mod l.val : ℝ) * cs.T_P) - cs.denom * cs.err := by
          field_simp [hne]
        have hR_eq : cs.denom * ((cs.bg_X 1).net P.C (cs.T_marks_X + cs.T_pref_X l.val) / cs.denom) =
            (cs.bg_X 1).net P.C (cs.T_marks_X + cs.T_pref_X l.val) := mul_div_cancel₀ _ hne
        linarith
      have hpref_up : P.C.cost (cs.T_pref_X l.val) ≤
          cs.denom * (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
            Real.log (cs.P_mod l.val : ℝ) * cs.T_P) := by
        simpa only [Test.scale_one, one_mul] using cost_T_pref_X_scale_le cs l.val zero_le_one
      have hT_other_up : P.C.cost T_other ≤
          P.C.cost (cs.T_pref_X l.val) + P.C.cost (cs.T_basal_X + T_row_base) :=
        P.C_add_le _ _
      have hoth_mul : P.C.cost (cs.T_basal_X + T_row_base) ≤ cs.denom * C_oth :=
        ((div_le_iff₀ cs.hdenom_pos).mp hoth_bd).trans_eq (mul_comm _ _)
      have hδ_mul : cs.denom * (δ_bg / cs.denom) = δ_bg := mul_div_cancel₀ δ_bg cs.hdenom_pos.ne'
      linarith
    -- Step B: Upper-bound `(P.W v cs.κ₀).cost (a_X.scale s + cs.T_marks_X.scale s) - s * P.C.cost a_X`
    have hW_marks : (P.W v cs.κ₀).cost (cs.T_marks_X.scale s) ≤
        s * (cs.cap_old_marks + cs.cap_curr_marks) - cs.denom * echoSum_v v := by
      refine cost_le_of_afford_bot P cs.hκ₀_pos _ fun L => ?_
      rw [cs.hT_marks_X_eq, test_scale_add, Test.read_add]
      have hsTM_eq : s * cs.T_M = K_0 * (Real.log (v.resPrime.val : ℝ) / (v.resPrime.val : ℝ)) := by
        dsimp only [s]; exact div_mul_cancel₀ _ cs.hT_M_pos.ne'
      have hsTM_nn : 0 ≤ s * cs.T_M := mul_nonneg hs_pos.le cs.hT_M_pos.le
      -- Substep B1: `T_curr_marks_X.scale s` from `⊥` costs `≤ s * cs.cap_curr_marks`
      have haff_curr : Afford ((cs.T_curr_marks_X.scale s).read L) ⊥ (s * cs.cap_curr_marks) := by
        rw [cs.hT_curr_marks_X_eq, cs.hcap_curr_marks_eq]
        simp_rw [test_scale_sum, Test.scale_run, Test.read_sum, Finset.mul_sum]
        refine afford_finset_sup_bot Finset.univ _ _ fun i _ =>
          afford_finset_sup_bot Finset.univ _ _ fun α _ =>
            afford_finset_sup_bot Finset.univ _ _ fun p _ =>
              afford_finset_sup_bot Finset.univ _ _ fun d _ => ?_
        refine afford_finset_sup_bot _ _ _ fun u _ => ?_
        have hwin := afford_win_marker_bot L (cs.ta.leafSec p)
          (fun w => (runAut (S.slots u).g) (cs.x_leaf (Fin.castAdd S.r i) α p d w))
          (fun _ _ h => congrArg (runAut (S.slots u).g) (cs.hx_leaf_typed (Fin.castAdd S.r i) α p d h))
          (enlargeBand cs.ε cs.hε_pos.le (((S.slots u).band.scale cs.κ₀ cs.hκ₀_pos).scale p.share p.share_pos))
          hsTM_nn
        have heq : (cs.ta.leafSec p).mass *
            ((enlargeBand cs.ε cs.hε_pos.le (((S.slots u).band.scale cs.κ₀ cs.hκ₀_pos).scale p.share p.share_pos)).len *
              (s * cs.T_M)) =
            s * ((cs.ta.leafSec p).mass * cs.T_M *
              (enlargeBand cs.ε cs.hε_pos.le (((S.slots u).band.scale cs.κ₀ cs.hκ₀_pos).scale p.share p.share_pos)).len) := by
          ring
        rwa [← heq]
      -- Substep B2: `T_old_marks_X.scale s` over `T_curr_marks_X.scale s` saves `cs.denom * echoSum_v v`!
      let sav_at (i : Fin (S.k_tot + S.r)) (α : cs.A_idx) (p : LeafPath (dyadicGateTree pf.pres.D))
          (o : cs.OldIdx α p) : ℝ :=
        if hi : i.val < Fintype.card pf.pres.ιP then
          let j := eP.symm ⟨i.val, hi⟩
          let l_f := eL.symm p
          ∑ u ∈ Finset.univ.filter (fun u : Fin S.fsp.N_part =>
              S.fsp.dLeafNat u ((frob v)⁻¹ * cs.old_g α p o) j l_f = 1),
            oldEchoAmount ((S.fsp.part.piece u).scale (pf.pres.D.leafShare l_f) (pf.pres.D.leafShare_pos l_f))
              cs.κ₀ (cs.old_D_nom α p o) v.resPrime
        else 0
      have haff_old : Afford ((cs.T_old_marks_X.scale s).read L) ((cs.T_curr_marks_X.scale s).read L)
          (∑ i : Fin (S.k_tot + S.r), ∑ α : cs.A_idx, ∑ p : LeafPath (dyadicGateTree pf.pres.D),
            ∑ _d : Fin cs.b_batch, ∑ o : cs.OldIdx α p,
              (cs.ta.leafSec p).mass *
                ((enlargeBand cs.ε cs.hε_pos.le (cs.old_D_nom α p o)).len * (s * cs.T_M) -
                  sav_at i α p o)) := by
        rw [cs.hT_old_marks_X_eq]
        simp_rw [test_scale_sum, Test.scale_run, Test.read_sum]
        refine afford_finset_sup_over Finset.univ _ _ _ fun i _ =>
          afford_finset_sup_over Finset.univ _ _ _ fun α _ =>
            afford_finset_sup_over Finset.univ _ _ _ fun p _ =>
              afford_finset_sup_over Finset.univ _ _ _ fun d _ =>
                afford_finset_sup_over Finset.univ _ _ _ fun o _ => ?_
        by_cases hi : i.val < Fintype.card pf.pres.ιP
        · let i₀ : Fin (Fintype.card pf.pres.ιP) := ⟨i.val, hi⟩
          let j := eP.symm i₀
          let l_f := eL.symm p
          have hi_eq : Fin.castAdd S.r (Fin.castAdd (S.r + S.r) i₀) = i := Fin.ext rfl
          have hp_eq : eL l_f = p := Equiv.apply_symm_apply eL p
          let g_old := cs.old_g α p o
          let g_curr := (frob v)⁻¹ * g_old
          let s_act := Finset.univ.filter (fun u : Fin S.fsp.N_part =>
            S.fsp.dLeafNat u g_curr j l_f = 1)
          let w_old : Win (EM spec.base pf.M) cs.A_X := Win.marker (cs.ta.leafSec p)
            (fun w => (runAut g_old) (cs.x_leaf i α p d w))
            (fun _ _ h => congrArg (runAut g_old) (cs.hx_leaf_typed i α p d h))
          let w_curr : Win (EM spec.base pf.M) cs.A_X := Win.marker (cs.ta.leafSec p)
            (fun w => (runAut g_curr) (cs.x_leaf i α p d w))
            (fun _ _ h => congrArg (runAut g_curr) (cs.hx_leaf_typed i α p d h))
          let c_l := pf.pres.D.leafShare l_f
          let hc_l := pf.pres.D.leafShare_pos l_f
          let I_nom (u : Fin S.fsp.N_part) : Band := (S.fsp.part.piece u).scale c_l hc_l
          let I_curr (u : Fin S.fsp.N_part) : Band :=
            enlargeBand cs.ε cs.hε_pos.le (((S.fsp.part.piece u).scale cs.κ₀ cs.hκ₀_pos).scale p.share p.share_pos)
          have hdisj_nom : (s_act : Set (Fin S.fsp.N_part)).PairwiseDisjoint (fun u => (I_nom u : Set ℝ)) := by
            intro u₁ _ u₂ _ hne
            exact scale_pairwise_disjoint (fun a b hab => S.fsp.part.disjoint_coe hab) hc_l hne
          have hp_share_eq : p.share = c_l := by
            rw [← hp_eq]; exact dyadicGateTreeEquiv_share pf.pres.D l_f
          have hsub_curr : ∀ u ∈ s_act, ∀ r, r ∈ (I_nom u).scale cs.κ₀ cs.hκ₀_pos → r ∈ I_curr u := by
            intro u _ r hr
            apply mem_enlargeBand_of_mem cs.hε_pos.le
            have hband_eq : (I_nom u).scale cs.κ₀ cs.hκ₀_pos =
                ((S.fsp.part.piece u).scale cs.κ₀ cs.hκ₀_pos).scale p.share p.share_pos := by
              ext
              · simp [I_nom, Band.scale, hp_share_eq]; ring
              · simp [I_nom, Band.scale, hp_share_eq]; ring
            rwa [← hband_eq]
          have hhh : ∀ u ∈ s_act, oldEchoDepth (I_nom u).lo v.resPrime ≤ s * cs.T_M := fun u _ => by
            rw [hsTM_eq]
            have hlo_ge : S.c_min * S.fsp.u_min ≤ (I_nom u).lo := by
              change S.c_min * S.fsp.u_min ≤ c_l * (S.fsp.part.piece u).lo
              exact mul_le_mul (S.c_min_le l_f) (S.part_lo_ge u) S.fsp.hu_min.le hc_l.le
            have hanti := oldEchoDepth_anti (mul_pos S.c_min_pos S.fsp.hu_min) hlo_ge v.resPrime
            have hK_eq : oldEchoDepth (S.c_min * S.fsp.u_min) v.resPrime =
                K_0 * (Real.log (v.resPrime.val : ℝ) / (v.resPrime.val : ℝ)) := by
              unfold oldEchoDepth; dsimp only [K_0]; ring
            rwa [hK_eq] at hanti
          have hfrob_eq : ∀ w : cs.EnvX_ty, w_old.x w = frob v • w_curr.x w := fun w => by
            apply Subtype.ext
            change (g_old : EM spec.base pf.M →+* EM spec.base pf.M) (cs.x_leaf i α p d w : EM spec.base pf.M) =
              (frob v : EM spec.base pf.M →+* EM spec.base pf.M) ((g_curr : EM spec.base pf.M →+* EM spec.base pf.M) (cs.x_leaf i α p d w : EM spec.base pf.M))
            change g_old (cs.x_leaf i α p d w : EM spec.base pf.M) =
              (frob v * g_curr) (cs.x_leaf i α p d w : EM spec.base pf.M)
            simp [g_curr]
          have hecho := oldEcho_disjoint_family_afford cs.hκ₀_pos hu_discr L s_act w_curr w_old
            rfl hfrob_eq I_nom I_curr hdisj_nom hsub_curr (cs.old_D_nom α p o)
            (enlargeBand cs.ε cs.hε_pos.le (cs.old_D_nom α p o))
            (fun r hr => mem_enlargeBand_of_mem cs.hε_pos.le hr) hsTM_nn hhh
          have hsup_le : (s_act.sup fun u => w_curr.read L (I_curr u) (s * cs.T_M) 0) ≤
              (cs.T_curr_marks_X.scale s).read L := by
            rw [cs.hT_curr_marks_X_eq]
            simp_rw [test_scale_sum, Test.scale_run, Test.read_sum]
            refine Finset.sup_le fun u hu => ?_
            have hact : S.fsp.dLeafNat u g_curr j l_f = 1 := (Finset.mem_filter.mp hu).2
            have hmk : (S.slots (u, g_curr)).marked (Fin.castAdd (S.r + S.r) i₀) p = true := by
              have h1 := frameMarkingSlots_marked_pkt S.fsp (S.r + S.r) u g_curr i₀ l_f
              rw [hp_eq] at h1
              rw [h1, hact]; decide
            refine Finset.le_sup_of_le (f := fun i' : Fin S.k_tot => _) (Finset.mem_univ (Fin.castAdd (S.r + S.r) i₀)) ?_
            refine Finset.le_sup_of_le (f := fun α' : cs.A_idx => _) (Finset.mem_univ α) ?_
            refine Finset.le_sup_of_le (f := fun p' : LeafPath (dyadicGateTree pf.pres.D) => _) (Finset.mem_univ p) ?_
            refine Finset.le_sup_of_le (f := fun d' : Fin cs.b_batch => _) (Finset.mem_univ d) ?_
            refine Finset.le_sup_of_le (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, g_curr), hmk⟩) ?_
            rw [Test.read_win, Win.slope_one rfl]
            have hwin_eq : Win.marker (cs.ta.leafSec p)
                (fun w => (runAut (S.slots (u, g_curr)).g)
                  (cs.x_leaf (Fin.castAdd S.r (Fin.castAdd (S.r + S.r) i₀)) α p d w))
                (fun _ _ h => congrArg (runAut (S.slots (u, g_curr)).g)
                  (cs.hx_leaf_typed (Fin.castAdd S.r (Fin.castAdd (S.r + S.r) i₀)) α p d h)) = w_curr := by
              cases hi_eq; rfl
            rw [hwin_eq]; exact le_rfl
          rw [Test.read_win, Win.slope_one rfl]
          have hsav_eq : sav_at i α p o = ∑ u ∈ s_act, oldEchoAmount (I_nom u) cs.κ₀ (cs.old_D_nom α p o) v.resPrime := by
            simp only [sav_at, dite_eq_left hi, i₀, j, l_f, s_act, I_nom, g_curr, g_old, c_l]
          rw [hsav_eq]
          exact hecho.mono le_rfl hsup_le
        · have hsav0 : sav_at i α p o = 0 := by simp [sav_at, dite_eq_right hi]
          rw [hsav0, sub_zero]
          exact (afford_win_marker_bot L (cs.ta.leafSec p) _ _ _ hsTM_nn).mono le_rfl bot_le
      -- Combine B1 & B2 and evaluate the sum of `sav_at` = `cs.denom * echoSum_v v`!
      have hcomb := (haff_old.attach.trans haff_curr).mono (sup_le le_sup_left le_sup_right) le_rfl
      have hsum_split :
          (∑ i : Fin (S.k_tot + S.r), ∑ α : cs.A_idx, ∑ p : LeafPath (dyadicGateTree pf.pres.D),
            ∑ _d : Fin cs.b_batch, ∑ o : cs.OldIdx α p,
              (cs.ta.leafSec p).mass *
                ((enlargeBand cs.ε cs.hε_pos.le (cs.old_D_nom α p o)).len * (s * cs.T_M) -
                  sav_at i α p o)) + s * cs.cap_curr_marks =
          s * (cs.cap_old_marks + cs.cap_curr_marks) - cs.denom * echoSum_v v := by
        have hsplit1 :
            (∑ i : Fin (S.k_tot + S.r), ∑ α : cs.A_idx, ∑ p : LeafPath (dyadicGateTree pf.pres.D),
              ∑ _d : Fin cs.b_batch, ∑ o : cs.OldIdx α p,
                (cs.ta.leafSec p).mass *
                  ((enlargeBand cs.ε cs.hε_pos.le (cs.old_D_nom α p o)).len * (s * cs.T_M) -
                    sav_at i α p o)) =
            s * cs.cap_old_marks -
            ∑ i : Fin (S.k_tot + S.r), ∑ α : cs.A_idx, ∑ p : LeafPath (dyadicGateTree pf.pres.D),
              ∑ _d : Fin cs.b_batch, ∑ o : cs.OldIdx α p, (cs.ta.leafSec p).mass * sav_at i α p o := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          congr 1
          rw [cs.hcap_old_marks_eq]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
        have hsav_tot :
            (∑ i : Fin (S.k_tot + S.r), ∑ α : cs.A_idx, ∑ p : LeafPath (dyadicGateTree pf.pres.D),
              ∑ _d : Fin cs.b_batch, ∑ o : cs.OldIdx α p, (cs.ta.leafSec p).mass * sav_at i α p o) =
            cs.denom * echoSum_v v := by
          have hi_split : ∀ (f : Fin (S.k_tot + S.r) → ℝ),
              (∀ i : Fin (S.k_tot + S.r), ¬ i.val < Fintype.card pf.pres.ιP → f i = 0) →
              ∑ i : Fin (S.k_tot + S.r), f i =
                ∑ i₀ : Fin (Fintype.card pf.pres.ιP), f (Fin.castAdd S.r (Fin.castAdd (S.r + S.r) i₀)) := by
            intro f hf0
            rw [Fin.sum_univ_add, Fin.sum_univ_add]
            have h2 : ∑ i : Fin (S.r + S.r), f (Fin.castAdd S.r (Fin.natAdd (Fintype.card pf.pres.ιP) i)) = 0 :=
              Finset.sum_eq_zero fun i _ => hf0 _ (by simp)
            have h3 : ∑ i : Fin S.r, f (Fin.natAdd S.k_tot i) = 0 :=
              Finset.sum_eq_zero fun i _ => hf0 _ (by dsimp only [FrameGraphSetup.k_tot]; simp; omega)
            rw [h2, h3, add_zero, add_zero]
          rw [hi_split _ (fun i hnot => by
            refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
            simp [sav_at, dite_eq_right hnot])]
          rw [Finset.sum_comm]
          have hinner : ∀ α : cs.A_idx,
              (∑ i₀ : Fin (Fintype.card pf.pres.ιP), ∑ p : LeafPath (dyadicGateTree pf.pres.D),
                ∑ _d : Fin cs.b_batch, ∑ o : cs.OldIdx α p,
                  (cs.ta.leafSec p).mass * sav_at (Fin.castAdd S.r (Fin.castAdd (S.r + S.r) i₀)) α p o) =
              (cs.b_batch : ℝ) * cs.I₀.mass *
                ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves, ∑ o : cs.OldIdx α (eL l),
                  ∑ u ∈ Finset.univ.filter (fun u : Fin S.fsp.N_part =>
                      S.fsp.dLeafNat u ((frob v)⁻¹ * cs.old_g α (eL l) o) j l = 1),
                    oldEchoAmount ((S.fsp.part.piece u).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l))
                      cs.κ₀ (cs.old_D_nom α (eL l) o) v.resPrime := fun α => by
            rw [← Equiv.sum_comp eP.symm]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i₀ _ => ?_
            rw [← Equiv.sum_comp eL]
            refine Finset.sum_congr rfl fun l_f _ => ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              cs.hleaf_mass_eq (eL l_f)]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun o _ => ?_
            have hlt : (Fin.castAdd S.r (Fin.castAdd (S.r + S.r) i₀)).val < Fintype.card pf.pres.ιP := i₀.isLt
            simp only [sav_at, dite_eq_left hlt, Equiv.symm_apply_apply]
            have hfi : (⟨(Fin.castAdd S.r (Fin.castAdd (S.r + S.r) i₀)).val, hlt⟩ : Fin (Fintype.card pf.pres.ιP)) = i₀ :=
              Fin.ext rfl
            rw [hfi, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => by ring
          simp_rw [hinner, ← Finset.mul_sum]
          dsimp only [echoSum_v]
          rw [Finset.expect_eq_sum_div_card, Finset.card_univ, cs.hdenom_eq]
          have hcardA_ne : (Fintype.card cs.A_idx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
          field_simp [hcardA_ne]
        rw [hsplit1, hsav_tot]; ring
      rwa [hsum_split] at hcomb
    -- Combine `hrec`, `hC_low`, `hW_marks` and divide by `cs.denom`!
    have hW_tot : (P.W v cs.κ₀).cost (a_X.scale s + cs.T_marks_X.scale s) - s * P.C.cost a_X ≤
        s * (cs.cap_old_marks + cs.cap_curr_marks) - cs.denom * echoSum_v v := by
      have haX_s_pure : (a_X.scale s).Pure := by rw [Test.Pure, Test.all_scale]; exact ha_X_taps.pure
      have hcomm : a_X.scale s + cs.T_marks_X.scale s = cs.T_marks_X.scale s + a_X.scale s := add_comm _ _
      rw [hcomm]
      have hsub := warm_cost_add_cold_le P v cs.hκ₀_pos (cs.T_marks_X.scale s) (a_X.scale s) haX_s_pure
      rw [P.C_scale_nonneg hs_pos.le] at hsub
      linarith [hsub, hW_marks]
    have hs_mul_low := mul_le_mul_of_nonneg_left hC_low hs_pos.le
    have hfin : cs.denom * echoSum_v v - s * (cs.denom * (cs.err + δ_bg / cs.denom + C_oth)) ≤
        P.C.cost Y_std - (P.W v cs.κ₀).cost Y_std := by
      linarith [hrec, hs_mul_low, hW_tot]
    have hdiv := div_le_div_of_nonneg_right hfin cs.hdenom_pos.le
    have hLHS_eq : (cs.denom * echoSum_v v - s * (cs.denom * (cs.err + δ_bg / cs.denom + C_oth))) / cs.denom =
        echoSum_v v - (K_0 / cs.T_M) * (Real.log (v.resPrime.val : ℝ) / (v.resPrime.val : ℝ)) *
          (cs.err + δ_bg / cs.denom + C_oth) := by
      have hne : cs.denom ≠ 0 := cs.hdenom_pos.ne'
      dsimp only [s]
      field_simp [hne, cs.hT_M_pos.ne']
    rwa [hLHS_eq] at hdiv
  -- Average over `l : Fin cs.L_star` and sum weighted by `v.place.weight` over `v ∈ V_1`!
  have hsum_v :
      (∑ v ∈ V_1, v.place.weight * echoSum_v v) -
        (K_0 / cs.T_M) * (∑ v ∈ V_1, v.place.weight * (Real.log (v.resPrime.val : ℝ) / (v.resPrime.val : ℝ))) *
          (cs.err + δ_bg / cs.denom + C_oth) ≤
      ∑ v ∈ V_1, v.place.weight * 𝔼 l : Fin cs.L_star,
        (P.C.cost (T_base_trial l + Y.taps0) -
         (P.W v cs.κ₀).cost (T_base_trial l +
           Y.tapsFlag (fun blk => (frameBlocks S.fsp blk).flagMatrix v)
             (fun blk => (frameBlocks S.fsp blk).flagWeights v))) / cs.denom := by
    have havg : ∀ v ∈ V_1,
        echoSum_v v - (K_0 / cs.T_M) * (Real.log (v.resPrime.val : ℝ) / (v.resPrime.val : ℝ)) *
          (cs.err + δ_bg / cs.denom + C_oth) ≤
        𝔼 l : Fin cs.L_star,
          (P.C.cost (T_base_trial l + Y.taps0) -
           (P.W v cs.κ₀).cost (T_base_trial l +
             Y.tapsFlag (fun blk => (frameBlocks S.fsp blk).flagMatrix v)
               (fun blk => (frameBlocks S.fsp blk).flagWeights v))) / cs.denom := fun v hv => by
      have hle := Finset.expect_le_expect (s := Finset.univ) fun l _ => hper_vl v hv l
      rwa [Finset.expect_const Finset.univ_nonempty] at hle
    have hsum := Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (havg v hv) v.place.weight_pos.le
    refine le_trans (le_of_eq ?_) hsum
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => by ring
  -- Evaluate the Mertens sum over `V_1 = S_1.biUnion pPlaces`!
  have hmert_V1 :
      ∑ v ∈ V_1, v.place.weight * (Real.log (v.resPrime.val : ℝ) / (v.resPrime.val : ℝ)) ≤ M_mert := by
    have hp_disj : (S_1 : Set Nat.Primes).PairwiseDisjoint (fun p => pPlaces (EM spec.base pf.M) p.val) := by
      intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hne (Subtype.ext ((mem_pPlaces.mp hv1).symm.trans (mem_pPlaces.mp hv2)))
    dsimp only [V_1, oldBandPlaces]
    rw [Finset.sum_biUnion hp_disj]
    have hper_p : ∀ p ∈ S_1,
        ∑ v ∈ pPlaces (EM spec.base pf.M) p.val, v.place.weight * (Real.log (v.resPrime.val : ℝ) / (v.resPrime.val : ℝ)) =
        Real.log (p.val : ℝ) / (p.val : ℝ) := fun p _ => by
      have hcongr : ∑ v ∈ pPlaces (EM spec.base pf.M) p.val,
            v.place.weight * (Real.log (v.resPrime.val : ℝ) / (v.resPrime.val : ℝ)) =
          (∑ v ∈ pPlaces (EM spec.base pf.M) p.val, v.place.weight) * (Real.log (p.val : ℝ) / (p.val : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v hv => by rw [mem_pPlaces.mp hv]
      rw [hcongr, sum_weight_pPlaces (E := EM spec.base pf.M) p, one_mul]
    rw [Finset.sum_congr rfl hper_p]
    exact sum_log_div_prime_oldBandPrimes_le S (lt_of_lt_of_le zero_lt_one hG_ge1) cs hA_ge2 hdiscr_lt
  have hrem_le :
      (K_0 / cs.T_M) * (∑ v ∈ V_1, v.place.weight * (Real.log (v.resPrime.val : ℝ) / (v.resPrime.val : ℝ))) *
        (cs.err + δ_bg / cs.denom + C_oth) ≤ err_rem := by
    have hK_nn : 0 ≤ K_0 / cs.T_M := div_nonneg (div_nonneg zero_le_one (mul_pos S.c_min_pos S.fsp.hu_min).le) cs.hT_M_pos.le
    have hC_oth_nn : 0 ≤ C_oth := by
      have hH_ent_nn : 0 ≤ H_ent := by
        have hkr_pos : 0 < S.k_tot + S.r := by
          have : 0 < frameRank pf := by unfold frameRank; omega
          dsimp only [FrameGraphSetup.k_tot, FrameGraphSetup.r]; omega
        have h1 : (1 : ℝ) ≤ ((S.k_tot + S.r : ℕ) : ℝ) * S.M_max := by
          have : (1 : ℝ) ≤ ((S.k_tot + S.r : ℕ) : ℝ) := by exact_mod_cast hkr_pos
          nlinarith [S.hM_max_ge]
        exact add_nonneg cs.hH_norm_nn (Real.log_nonneg h1)
      have h1 : 0 ≤ S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * cs.H_norm :=
        add_nonneg S.hCK_pos.le (mul_nonneg (Nat.cast_nonneg _) cs.hH_norm_nn)
      have h2 : 0 ≤ S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * H_ent :=
        add_nonneg S.hCK_pos.le (mul_nonneg (Nat.cast_nonneg _) hH_ent_nn)
      dsimp only [C_oth]
      have hG10 : 0 ≤ G ^ 10 := by positivity
      have hG10U : 0 ≤ G ^ 10 + S.U := add_nonneg hG10 S.hU_pos.le
      exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hG10) h1)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hG10U) h2)
    have hfac_nn : 0 ≤ cs.err + δ_bg / cs.denom + C_oth :=
      add_nonneg (add_nonneg cs.herr_nn (div_nonneg hδ_nn cs.hdenom_pos.le)) hC_oth_nn
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmert_V1 hK_nn) hfac_nn
  -- Evaluate `∑ v ∈ V_1, v.place.weight * echoSum_v v` via `S.hC_echo_spec`!
  have hecho_main : old - err_echo ≤ ∑ v ∈ V_1, v.place.weight * echoSum_v v := by
    have hcomm : ∑ v ∈ V_1, v.place.weight * echoSum_v v =
        𝔼 α : cs.A_idx, ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
          ∑ o : cs.OldIdx α (eL l),
            ∑ p ∈ S_1, ∑ u : Fin S.fsp.N_part, ∑ g : Gal(EM spec.base pf.M / ℚ),
              if S.fsp.dLeafNat u g j l = 1 then
                frobWeight (EM spec.base pf.M) (cs.old_g α (eL l) o * g⁻¹) p *
                  oldEchoAmount ((S.fsp.part.piece u).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l))
                    cs.κ₀ (cs.old_D_nom α (eL l) o) p
              else 0 := by
      simp_rw [echoSum_v, Finset.mul_expect]
      rw [← Finset.expect_sum_comm]
      refine Finset.expect_congr rfl fun α _ => ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun o _ => ?_
      have hp_disj : (S_1 : Set Nat.Primes).PairwiseDisjoint (fun p => pPlaces (EM spec.base pf.M) p.val) := by
        intro p₁ _ p₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact hne (Subtype.ext ((mem_pPlaces.mp hv1).symm.trans (mem_pPlaces.mp hv2)))
      dsimp only [V_1, oldBandPlaces]
      rw [Finset.sum_biUnion hp_disj]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hinner_p :
          (∑ v ∈ pPlaces (EM spec.base pf.M) p.val,
            v.place.weight *
              ∑ u ∈ Finset.univ.filter (fun u : Fin S.fsp.N_part =>
                  S.fsp.dLeafNat u ((frob v)⁻¹ * cs.old_g α (eL l) o) j l = 1),
                oldEchoAmount ((S.fsp.part.piece u).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l))
                  cs.κ₀ (cs.old_D_nom α (eL l) o) v.resPrime) =
          ∑ u : Fin S.fsp.N_part, ∑ g : Gal(EM spec.base pf.M / ℚ),
            if S.fsp.dLeafNat u g j l = 1 then
              frobWeight (EM spec.base pf.M) (cs.old_g α (eL l) o * g⁻¹) p *
                oldEchoAmount ((S.fsp.part.piece u).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l))
                  cs.κ₀ (cs.old_D_nom α (eL l) o) p
            else 0 := by
        have hstep1 : ∀ v ∈ pPlaces (EM spec.base pf.M) p.val,
            v.place.weight *
              ∑ u ∈ Finset.univ.filter (fun u : Fin S.fsp.N_part =>
                  S.fsp.dLeafNat u ((frob v)⁻¹ * cs.old_g α (eL l) o) j l = 1),
                oldEchoAmount ((S.fsp.part.piece u).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l))
                  cs.κ₀ (cs.old_D_nom α (eL l) o) v.resPrime =
            ∑ u : Fin S.fsp.N_part, ∑ g : Gal(EM spec.base pf.M / ℚ),
              if S.fsp.dLeafNat u g j l = 1 ∧ frob v = cs.old_g α (eL l) o * g⁻¹ then
                v.place.weight *
                  oldEchoAmount ((S.fsp.part.piece u).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l))
                    cs.κ₀ (cs.old_D_nom α (eL l) o) p
              else 0 := fun v hv => by
          have hp_eq : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
          rw [hp_eq, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_eq_single ((frob v)⁻¹ * cs.old_g α (eL l) o)]
          · have hinv : cs.old_g α (eL l) o * ((frob v)⁻¹ * cs.old_g α (eL l) o)⁻¹ = frob v := by group
            by_cases hd : S.fsp.dLeafNat u ((frob v)⁻¹ * cs.old_g α (eL l) o) j l = 1
            · rw [ite_eq_left hd, ite_eq_left ⟨hd, hinv.symm⟩]
            · rw [ite_eq_right hd, mul_zero, ite_eq_right (fun h => hd h.1)]
          · intro g _ hne
            refine ite_eq_right fun h => hne ?_
            have h1 : frob v * g = cs.old_g α (eL l) o := by
              rw [h.2, inv_mul_cancel_right]
            exact eq_inv_mul_of_mul_eq h1
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hd : S.fsp.dLeafNat u g j l = 1
        · rw [ite_eq_left hd]
          unfold frobWeight
          rw [Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hu_v : v.abv (NumberField.discr (EM spec.base pf.M)) = 1 := hunram p hp v hv
          by_cases hf : frob v = cs.old_g α (eL l) o * g⁻¹
          · rw [ite_eq_left ⟨hd, hf⟩, ite_eq_left ⟨hu_v, hf⟩]
          · rw [ite_eq_right (fun h => hf h.2), ite_eq_right (fun h => hf h.2), zero_mul]
        · rw [ite_eq_right hd]
          exact Finset.sum_eq_zero fun v _ => ite_eq_right fun h => hd h.1
      simp_rw [← Finset.mul_sum]
      exact hinner_p
    rw [hcomm]
    -- Apply `S.hC_echo_spec` to each `(α, j, l, o)`!
    have hper_α : ∀ α : cs.A_idx,
        (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
          R_slot pf.F_data (pf.pres.d_leaf j l) * cs.ℓ_old α (eL l) / (pf.pres.D.leafShare l * e)) -
          err_echo ≤
        ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves, ∑ o : cs.OldIdx α (eL l),
          ∑ p ∈ S_1, ∑ u : Fin S.fsp.N_part, ∑ g : Gal(EM spec.base pf.M / ℚ),
            if S.fsp.dLeafNat u g j l = 1 then
              frobWeight (EM spec.base pf.M) (cs.old_g α (eL l) o * g⁻¹) p *
                oldEchoAmount ((S.fsp.part.piece u).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l))
                  cs.κ₀ (cs.old_D_nom α (eL l) o) p
            else 0 := fun α => by
      have hper_jlo : ∀ (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) (o : cs.OldIdx α (eL l)),
          R_slot pf.F_data (pf.pres.d_leaf j l) * (cs.old_D_nom α (eL l) o).len / (pf.pres.D.leafShare l * e) -
            (S.C_echo * Real.exp (-S.hCheb.c * Real.sqrt (Real.log (Real.exp G / (S.c_max * S.fsp.u_max))))) *
              (R_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l) ≤
          ∑ p ∈ S_1, ∑ u : Fin S.fsp.N_part, ∑ g : Gal(EM spec.base pf.M / ℚ),
            if S.fsp.dLeafNat u g j l = 1 then
              frobWeight (EM spec.base pf.M) (cs.old_g α (eL l) o * g⁻¹) p *
                oldEchoAmount ((S.fsp.part.piece u).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l))
                  cs.κ₀ (cs.old_D_nom α (eL l) o) p
            else 0 := fun j l o => by
        have hu_max_pos : 0 < S.fsp.u_max := S.fsp.hu_min.trans S.fsp.hu_lt
        have hD_mem := cs.hallOld_mem α (eL l) o
        have hlo_ge : Real.exp G / (S.c_max * S.fsp.u_max) ≤
            (cs.old_D_nom α (eL l) o).lo / (cs.κ₀ * (pf.pres.D.leafShare l * S.fsp.u_max)) := by
          have h1 : Real.exp G / (S.c_max * S.fsp.u_max) =
              (cs.κ₀ * Real.exp G) / (cs.κ₀ * (S.c_max * S.fsp.u_max)) := by
            field_simp [cs.hκ₀_pos.ne', (mul_pos S.c_max_pos hu_max_pos).ne']
          rw [h1]
          have hnum := cs.hallOld_freq _ hD_mem
          have hden : cs.κ₀ * (pf.pres.D.leafShare l * S.fsp.u_max) ≤ cs.κ₀ * (S.c_max * S.fsp.u_max) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (S.le_c_max l) hu_max_pos.le) cs.hκ₀_pos.le
          exact (div_le_div_of_nonneg_right hnum (mul_pos cs.hκ₀_pos (mul_pos S.c_max_pos hu_max_pos)).le).trans
            (div_le_div_of_nonneg_left (cs.old_D_nom α (eL l) o).pos.le
              (mul_pos cs.hκ₀_pos (mul_pos (pf.pres.D.leafShare_pos l) hu_max_pos)) hden)
        have hspec := S.hC_echo_spec j l (cs.old_g α (eL l) o) (cs.old_D_nom α (eL l) o)
          cs.hκ₀_pos S_1 (hA_ge2.trans hlo_ge)
          (fun p hlo hhi => mem_oldBandPrimes_of_mem_range S cs hD_mem l hlo hhi)
        have hR_nn : 0 ≤ R_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l := by
          have hR0 : 0 ≤ R_slot pf.F_data (pf.pres.d_leaf j l) := by
            have h1 := R_slot_eq_sum_width S.fsp.part (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram)
              (pf.pres.d_leaf j l) (fun i g => (S.fsp.dLeafNat i g j l : ℝ)) S.fsp.hdisj
              (fun i g u hu => S.fsp.hdLeaf_on i g j l u hu)
              (fun g u hu => S.fsp.hdLeaf_out g j l u hu)
            rw [h1]
            exact Finset.sum_nonneg fun i _ => mul_nonneg (Band.width_pos _).le
              (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
          exact div_nonneg hR0 (pf.pres.D.leafShare_pos l).le
        have hexp_mono : Real.exp (-S.hCheb.c * Real.sqrt (Real.log
              ((cs.old_D_nom α (eL l) o).lo / (cs.κ₀ * (pf.pres.D.leafShare l * S.fsp.u_max))))) ≤
            Real.exp (-S.hCheb.c * Real.sqrt (Real.log (Real.exp G / (S.c_max * S.fsp.u_max)))) := by
          apply Real.exp_le_exp.mpr
          have hlog_le : Real.log (Real.exp G / (S.c_max * S.fsp.u_max)) ≤
              Real.log ((cs.old_D_nom α (eL l) o).lo / (cs.κ₀ * (pf.pres.D.leafShare l * S.fsp.u_max))) :=
            Real.log_le_log (by linarith) hlo_ge
          have hsq := Real.sqrt_le_sqrt hlog_le
          nlinarith [S.hCheb.c_pos]
        have herr_mono : (S.C_echo * Real.exp (-S.hCheb.c * Real.sqrt (Real.log
              ((cs.old_D_nom α (eL l) o).lo / (cs.κ₀ * (pf.pres.D.leafShare l * S.fsp.u_max)))))) *
              (R_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l) ≤
            (S.C_echo * Real.exp (-S.hCheb.c * Real.sqrt (Real.log (Real.exp G / (S.c_max * S.fsp.u_max))))) *
              (R_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_mono S.hC_echo_pos.le) hR_nn
        linarith
      have hsum_jlo :
          (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves, ∑ o : cs.OldIdx α (eL l),
            (R_slot pf.F_data (pf.pres.d_leaf j l) * (cs.old_D_nom α (eL l) o).len / (pf.pres.D.leafShare l * e) -
              (S.C_echo * Real.exp (-S.hCheb.c * Real.sqrt (Real.log (Real.exp G / (S.c_max * S.fsp.u_max))))) *
                (R_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l))) ≤
          ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves, ∑ o : cs.OldIdx α (eL l),
            ∑ p ∈ S_1, ∑ u : Fin S.fsp.N_part, ∑ g : Gal(EM spec.base pf.M / ℚ),
              if S.fsp.dLeafNat u g j l = 1 then
                frobWeight (EM spec.base pf.M) (cs.old_g α (eL l) o * g⁻¹) p *
                  oldEchoAmount ((S.fsp.part.piece u).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l))
                    cs.κ₀ (cs.old_D_nom α (eL l) o) p
              else 0 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
          Finset.sum_le_sum fun o _ => hper_jlo j l o
      refine le_trans ?_ hsum_jlo
      simp only [Finset.sum_sub_distrib]
      have hmain_eq :
          (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves, ∑ o : cs.OldIdx α (eL l),
            R_slot pf.F_data (pf.pres.d_leaf j l) * (cs.old_D_nom α (eL l) o).len / (pf.pres.D.leafShare l * e)) =
          ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
            R_slot pf.F_data (pf.pres.d_leaf j l) * cs.ℓ_old α (eL l) / (pf.pres.D.leafShare l * e) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_div, ← Finset.mul_sum, cs.hold_sum_len α (eL l)]
      have herr_le :
          (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves, ∑ _o : cs.OldIdx α (eL l),
            (S.C_echo * Real.exp (-S.hCheb.c * Real.sqrt (Real.log (Real.exp G / (S.c_max * S.fsp.u_max))))) *
              (R_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l)) ≤ err_echo := by
        dsimp only [err_echo]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hR_nn : 0 ≤ R_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l := by
          have h1 := R_slot_eq_sum_width S.fsp.part (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram)
            (pf.pres.d_leaf j l) (fun i g => (S.fsp.dLeafNat i g j l : ℝ)) S.fsp.hdisj
            (fun i g u hu => S.fsp.hdLeaf_on i g j l u hu)
            (fun g u hu => S.fsp.hdLeaf_out g j l u hu)
          rw [h1]
          exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (Band.width_pos _).le
            (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) (pf.pres.D.leafShare_pos l).le
        have hfac_nn : 0 ≤ (S.C_echo * Real.exp (-S.hCheb.c * Real.sqrt (Real.log (Real.exp G / (S.c_max * S.fsp.u_max))))) *
            (R_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l) :=
          mul_nonneg (mul_nonneg S.hC_echo_pos.le (Real.exp_pos _).le) hR_nn
        have hcard := cs.hallOld_idx_card α (eL l)
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcard hfac_nn
      rw [hmain_eq]
      linarith [herr_le]
    have havg := Finset.expect_le_expect (s := Finset.univ) fun α _ => hper_α α
    refine le_trans (le_of_eq ?_) havg
    rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
    congr 1
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hlin : (fun α : cs.A_idx =>
        R_slot pf.F_data (pf.pres.d_leaf j l) * cs.ℓ_old α (eL l) / (pf.pres.D.leafShare l * e)) =
        fun α => (R_slot pf.F_data (pf.pres.d_leaf j l) / (pf.pres.D.leafShare l * e)) * cs.ℓ_old α (eL l) :=
      funext fun _ => by ring
    rw [hlin, ← Finset.mul_expect]
    dsimp only [ℓ_bar]; ring
  linarith

end OldBandEchoBridge

/-! ## Section 2 · Small-Place Prior Savings (`calibrated_prior_le`, `eq:D5prior`) -/

section PriorSavingsBridge

variable {spec : TwoBandSpec} {pf : PresentedFrame spec}
  {a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)}
  {A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M))}

/-- Constructs one uniform `Budget v.resPrime` covering all leaf-marker and packet-prefix
orders, shifts, and energies at a small place `v`. Returning an existential hides `b.n` from
kernel reduction inside downstream `Afford` proofs. -/
private lemma prior_exists_budget (S : FrameGraphSetup pf a A) (v : FinPlace (EM spec.base pf.M))
    {t_star m_star : ℝ} (ht_star_pos : 0 < t_star) (hm_star_pos : 0 < m_star) :
    ∃ b : Budget v.resPrime,
      (∀ l_f : Fin pf.pres.D.numLeaves,
        ((S.D₀ v).scale (pf.pres.D.leafShare l_f) (pf.pres.D.leafShare_pos l_f)).hi * m_star ≤ b.energy) ∧
      (S.D₀ v).hi * t_star ≤ b.energy ∧
      (∀ (j : pf.pres.ιP) (l_f : Fin pf.pres.D.numLeaves) (m : Fin (S.K_p v))
          (a_idx : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ)),
        0 < (reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.dLeafNat u g j l_f) m).order a_idx →
        ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.dLeafNat u g j l_f) m).slot a_idx).1 ≤ b.shifts ∧
        2 * (reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.dLeafNat u g j l_f) m).order a_idx ≤ b.n ∧
        ∃ n' : ℕ,
          (reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.dLeafNat u g j l_f) m).order a_idx + n' - 1 ≤ b.n ∧
          (v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.dLeafNat u g j l_f) m).slot a_idx).1 *
            (((S.D_k v m).scale (pf.pres.D.leafShare l_f) (pf.pres.D.leafShare_pos l_f)).hi * m_star) ≤
            (n' : ℝ) * Real.log (v.resPrime.val : ℝ)) ∧
      (∀ (j : pf.pres.ιP) (m : Fin (S.K_p v)) (a_idx : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ)),
        0 < (reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.qPktNat u g j) m).order a_idx →
        ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.qPktNat u g j) m).slot a_idx).1 ≤ b.shifts ∧
        2 * (reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.qPktNat u g j) m).order a_idx ≤ b.n ∧
        ∃ n' : ℕ,
          (reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.qPktNat u g j) m).order a_idx + n' - 1 ≤ b.n ∧
          (v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.qPktNat u g j) m).slot a_idx).1 *
            ((S.D_k v m).hi * t_star) ≤
            (n' : ℝ) * Real.log (v.resPrime.val : ℝ)) := by
  let shifts_need : ℕ := S.S_max v
  let energy_need : ℝ := max ((S.D₀ v).hi * (S.c_max * m_star)) ((S.D₀ v).hi * t_star) + 1
  have henergy_pos : 0 < energy_need := by
    dsimp only [energy_need]
    have h1 : 0 ≤ (S.D₀ v).hi * t_star := mul_nonneg ((S.D₀ v).pos.trans (S.D₀ v).lt).le ht_star_pos.le
    linarith [le_max_right ((S.D₀ v).hi * (S.c_max * m_star)) ((S.D₀ v).hi * t_star)]
  have hlogp_pos : 0 < Real.log (v.resPrime.val : ℝ) :=
    Real.log_pos (by exact_mod_cast v.resPrime.property.one_lt)
  let n_leaf_bd : ℕ :=
    1 + Nat.floor ((v.resPrime.val : ℝ) ^ S.S_max v * ((S.D₀ v).hi * (S.c_max * m_star)) /
      Real.log (v.resPrime.val : ℝ))
  let n_pkt_bd : ℕ :=
    1 + Nat.floor ((v.resPrime.val : ℝ) ^ S.S_max v * ((S.D₀ v).hi * t_star) /
      Real.log (v.resPrime.val : ℝ))
  let d_energy : ℕ :=
    1 + Nat.floor ((v.resPrime.val : ℝ) ^ S.S_max v * energy_need / Real.log (v.resPrime.val : ℝ))
  let ord_max : ℕ :=
    1 + ∑ u : Fin S.fsp.N_part × Gal(EM spec.base pf.M / ℚ), ∑ i : Fin S.k_tot, (S.slots u).order i
  let d_need : ℕ := max 4 (max d_energy (max (2 * ord_max) (ord_max + max n_leaf_bd n_pkt_bd)))
  let n_need : ℕ := v.resPrime.val ^ d_need * d_need.factorial
  have hd_le_n : d_need ≤ n_need := by
    have hp1 : 1 ≤ v.resPrime.val ^ d_need := Nat.one_le_pow d_need v.resPrime.val v.resPrime.property.pos
    have hf : d_need ≤ d_need.factorial := Nat.self_le_factorial d_need
    calc d_need = 1 * d_need := (one_mul _).symm
      _ ≤ v.resPrime.val ^ d_need * d_need.factorial := Nat.mul_le_mul hp1 hf
  let b : Budget v.resPrime :=
    { energy := energy_need
      pos := henergy_pos
      shifts := shifts_need
      n := n_need
      big := (le_max_left 4 _).trans hd_le_n
      enough := ⟨d_need, hd_le_n, by
        have hfl : (v.resPrime.val : ℝ) ^ shifts_need * energy_need / Real.log (v.resPrime.val : ℝ) ≤
            (d_energy : ℝ) := by
          dsimp only [d_energy, shifts_need]; push_cast
          linarith [Nat.lt_floor_add_one
            ((v.resPrime.val : ℝ) ^ S.S_max v * energy_need / Real.log (v.resPrime.val : ℝ))]
        have hle_d : (d_energy : ℝ) ≤ (d_need : ℝ) := by
          exact_mod_cast (le_max_left d_energy _).trans (le_max_right 4 _)
        exact (div_le_iff₀ hlogp_pos).mp (hfl.trans hle_d), dvd_rfl⟩ }
  have hD_hi_le : ∀ m : Fin (S.K_p v), (S.D_k v m).hi ≤ (S.D₀ v).hi := fun m => by
    by_contra hgt
    push Not at hgt
    have hmem : (S.D₀ v).hi ∈ (S.D_k v m : Set ℝ) := by
      have hlo_lt : (S.D_k v m).lo < (S.D₀ v).hi := by
        have hlo_mem : (S.D_k v m).lo ∈ (S.D₀ v : Set ℝ) := by
          rw [← S.hD_union v]; exact Set.mem_iUnion.mpr ⟨m, (S.D_k v m).lo_mem⟩
        exact hlo_mem.2
      exact ⟨hlo_lt.le, hgt⟩
    have hmem0 : (S.D₀ v).hi ∈ (S.D₀ v : Set ℝ) := by
      rw [← S.hD_union v]; exact Set.mem_iUnion.mpr ⟨m, hmem⟩
    exact lt_irrefl _ hmem0.2
  have hp_ge1 : (1 : ℝ) ≤ (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt.le
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro l_f
    dsimp only [b, energy_need, Band.scale]
    have h2 : pf.pres.D.leafShare l_f * (S.D₀ v).hi ≤ S.c_max * (S.D₀ v).hi :=
      mul_le_mul_of_nonneg_right (S.le_c_max l_f) ((S.D₀ v).pos.trans (S.D₀ v).lt).le
    have h1 : pf.pres.D.leafShare l_f * (S.D₀ v).hi * m_star ≤ (S.D₀ v).hi * (S.c_max * m_star) :=
      (mul_le_mul_of_nonneg_right h2 hm_star_pos.le).trans_eq (by ring)
    linarith [le_max_left ((S.D₀ v).hi * (S.c_max * m_star)) ((S.D₀ v).hi * t_star)]
  · dsimp only [b, energy_need]
    linarith [le_max_right ((S.D₀ v).hi * (S.c_max * m_star)) ((S.D₀ v).hi * t_star)]
  · intro j l_f m a_idx _hord_pos
    have hord_le1 : (reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.dLeafNat u g j l_f) m).order a_idx ≤ 1 := by
      dsimp only [reqOfProfile]
      cases hopt : S.pieceAt v m a_idx.1 with
      | none => simp
      | some u =>
        simp only [Option.elim_some]
        exact S.fsp.hdLeaf_le u a_idx.2 j l_f
    have hord_le_max : (reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.dLeafNat u g j l_f) m).order a_idx ≤ ord_max :=
      hord_le1.trans (Nat.le_add_right 1 _)
    refine ⟨Nat.le_of_lt_succ a_idx.1.isLt, ?_, n_leaf_bd, ?_, ?_⟩
    · exact ((Nat.mul_le_mul_left 2 hord_le_max).trans
        (((le_max_left (2 * ord_max) _).trans (le_max_right d_energy _)).trans (le_max_right 4 _))).trans hd_le_n
    · exact ((Nat.sub_le _ 1).trans ((Nat.add_le_add hord_le_max (le_max_left n_leaf_bd n_pkt_bd)).trans
        (((le_max_right (2 * ord_max) _).trans (le_max_right d_energy _)).trans (le_max_right 4 _)))).trans hd_le_n
    · have hpow_le : (v.resPrime.val : ℝ) ^ a_idx.1.val ≤ (v.resPrime.val : ℝ) ^ S.S_max v :=
        pow_le_pow_right₀ hp_ge1 (Nat.le_of_lt_succ a_idx.1.isLt)
      have hhi_le : ((S.D_k v m).scale (pf.pres.D.leafShare l_f) (pf.pres.D.leafShare_pos l_f)).hi * m_star ≤
          (S.D₀ v).hi * (S.c_max * m_star) := by
        dsimp only [Band.scale]
        have hDm_nn : 0 ≤ (S.D_k v m).hi := ((S.D_k v m).pos.trans (S.D_k v m).lt).le
        have hprod : pf.pres.D.leafShare l_f * (S.D_k v m).hi ≤ S.c_max * (S.D₀ v).hi :=
          mul_le_mul (S.le_c_max l_f) (hD_hi_le m) hDm_nn S.c_max_pos.le
        exact (mul_le_mul_of_nonneg_right hprod hm_star_pos.le).trans_eq (by ring)
      have hlt_fl : (v.resPrime.val : ℝ) ^ S.S_max v * ((S.D₀ v).hi * (S.c_max * m_star)) /
          Real.log (v.resPrime.val : ℝ) ≤ (n_leaf_bd : ℝ) := by
        dsimp only [n_leaf_bd]; push_cast
        linarith [Nat.lt_floor_add_one
          ((v.resPrime.val : ℝ) ^ S.S_max v * ((S.D₀ v).hi * (S.c_max * m_star)) / Real.log (v.resPrime.val : ℝ))]
      exact (mul_le_mul hpow_le hhi_le
        (mul_nonneg (Band.hi_pos _).le hm_star_pos.le) (pow_nonneg (Nat.cast_nonneg _) _)).trans
        ((div_le_iff₀ hlogp_pos).mp hlt_fl)
  · intro j m a_idx hord_pos
    have hord_le_max : (reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.qPktNat u g j) m).order a_idx ≤ ord_max := by
      dsimp only [reqOfProfile] at hord_pos ⊢
      cases hopt : S.pieceAt v m a_idx.1 with
      | none => simp [hopt] at hord_pos
      | some u =>
        simp only [Option.elim_some]
        let i₀ : Fin (Fintype.card pf.pres.ιP) := Fintype.equivFin pf.pres.ιP j
        have hq_eq : S.fsp.qPktNat u a_idx.2 j =
            (S.slots (u, a_idx.2)).order (Fin.castAdd (S.r + S.r) i₀) := by
          have h := frameMarkingSlots_order_pkt S.fsp (S.r + S.r) u a_idx.2 i₀
          simpa [i₀] using h.symm
        rw [hq_eq]
        have h1 : (S.slots (u, a_idx.2)).order (Fin.castAdd (S.r + S.r) i₀) ≤
            ∑ i' : Fin S.k_tot, (S.slots (u, a_idx.2)).order i' :=
          Finset.single_le_sum (f := fun i' => (S.slots (u, a_idx.2)).order i')
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        have h2 : (∑ i' : Fin S.k_tot, (S.slots (u, a_idx.2)).order i') ≤
            ∑ u' : Fin S.fsp.N_part × Gal(EM spec.base pf.M / ℚ), ∑ i' : Fin S.k_tot, (S.slots u').order i' :=
          Finset.single_le_sum (f := fun u' => ∑ i' : Fin S.k_tot, (S.slots u').order i')
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (u, a_idx.2))
        exact (h1.trans h2).trans (Nat.le_add_left _ 1)
    refine ⟨Nat.le_of_lt_succ a_idx.1.isLt, ?_, n_pkt_bd, ?_, ?_⟩
    · exact ((Nat.mul_le_mul_left 2 hord_le_max).trans
        (((le_max_left (2 * ord_max) _).trans (le_max_right d_energy _)).trans (le_max_right 4 _))).trans hd_le_n
    · exact ((Nat.sub_le _ 1).trans ((Nat.add_le_add hord_le_max (le_max_right n_leaf_bd n_pkt_bd)).trans
        (((le_max_right (2 * ord_max) _).trans (le_max_right d_energy _)).trans (le_max_right 4 _)))).trans hd_le_n
    · have hpow_le : (v.resPrime.val : ℝ) ^ a_idx.1.val ≤ (v.resPrime.val : ℝ) ^ S.S_max v :=
        pow_le_pow_right₀ hp_ge1 (Nat.le_of_lt_succ a_idx.1.isLt)
      have hhi_le : (S.D_k v m).hi * t_star ≤ (S.D₀ v).hi * t_star :=
        mul_le_mul_of_nonneg_right (hD_hi_le m) ht_star_pos.le
      have hlt_fl : (v.resPrime.val : ℝ) ^ S.S_max v * ((S.D₀ v).hi * t_star) /
          Real.log (v.resPrime.val : ℝ) ≤ (n_pkt_bd : ℝ) := by
        dsimp only [n_pkt_bd]; push_cast
        linarith [Nat.lt_floor_add_one
          ((v.resPrime.val : ℝ) ^ S.S_max v * ((S.D₀ v).hi * t_star) / Real.log (v.resPrime.val : ℝ))]
      exact (mul_le_mul hpow_le hhi_le
        (mul_nonneg (Band.hi_pos _).le ht_star_pos.le) (pow_nonneg (Nat.cast_nonneg _) _)).trans
        ((div_le_iff₀ hlogp_pos).mp hlt_fl)

/-- Substep 3X-A of `calibrated_prior_le`: leaf-marker contact savings from `⊥` at an opaque
budget `b : Budget v.resPrime`. -/
private lemma prior_curr_marks_afford_bot (S : FrameGraphSetup pf a A) {slack G : ℝ}
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    (v : FinPlace (EM spec.base pf.M)) (L : ScaledModel v cs.κ₀) [L.WindowLaws] (b : Budget v.resPrime)
    {s_M m_star : ℝ} (hm_star_pos : 0 < m_star) (hsM_TM : s_M * cs.T_M = m_star)
    (hle_H_leaf : ∀ l_f : Fin pf.pres.D.numLeaves,
      ((S.D₀ v).scale (pf.pres.D.leafShare l_f) (pf.pres.D.leafShare_pos l_f)).hi * m_star ≤ b.energy)
    (hprec_leaf : ∀ (j : pf.pres.ιP) (l_f : Fin pf.pres.D.numLeaves) (m : Fin (S.K_p v))
        (a_idx : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ)),
      0 < (reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.dLeafNat u g j l_f) m).order a_idx →
      ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.dLeafNat u g j l_f) m).slot a_idx).1 ≤ b.shifts ∧
      2 * (reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.dLeafNat u g j l_f) m).order a_idx ≤ b.n ∧
      ∃ n' : ℕ,
        (reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.dLeafNat u g j l_f) m).order a_idx + n' - 1 ≤ b.n ∧
        (v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.dLeafNat u g j l_f) m).slot a_idx).1 *
          (((S.D_k v m).scale (pf.pres.D.leafShare l_f) (pf.pres.D.leafShare_pos l_f)).hi * m_star) ≤
          (n' : ℝ) * Real.log (v.resPrime.val : ℝ))
    (hstab_leaf_v : ∀ (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) (m : Fin (S.K_p v)),
      @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
        (reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.dLeafNat i g j l) m).slot
        (fun a => ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.dLeafNat i g j l) m).order a : ℝ)) <
      ((S.D_k v m).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l)).lo * m_star) :
    Afford ((cs.T_curr_marks_X.scale s_M).read L) ⊥
      (s_M * cs.cap_curr_marks - cs.denom *
        (∑ j : pf.pres.ιP, ∑ l_f : Fin pf.pres.D.numLeaves,
          (C_local_inner pf.F_data v.resPrime.val (placeIdxOf pf v)
            (fun g u => (pf.pres.d_leaf j l_f g u : ℂ))
            (fun g u => (pf.pres.d_leaf j l_f g u : ℂ))).re / pf.pres.D.leafShare l_f)) := by
  let eL := dyadicGateTreeEquiv pf.pres.D
  let eP := Fintype.equivFin pf.pres.ιP
  let leaf_v : ℝ := ∑ j : pf.pres.ιP, ∑ l_f : Fin pf.pres.D.numLeaves,
    (C_local_inner pf.F_data v.resPrime.val (placeIdxOf pf v)
      (fun g u => (pf.pres.d_leaf j l_f g u : ℂ))
      (fun g u => (pf.pres.d_leaf j l_f g u : ℂ))).re / pf.pres.D.leafShare l_f
  have hD_union_fin : (⋃ m ∈ (Finset.univ : Finset (Fin (S.K_p v))), (S.D_k v m : Set ℝ)) =
      (S.D₀ v : Set ℝ) := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using S.hD_union v
  have hpiece_cov := S.pieceAt_cover v
  let _ : LinearOrder (Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ)) := S.instLO v
  rw [cs.hT_curr_marks_X_eq]
  simp_rw [test_scale_sum, Test.scale_run, Test.read_sum]
  have hcontact_eq : ∀ (j : pf.pres.ιP) (l_f : Fin pf.pres.D.numLeaves),
      ∑ m : Fin (S.K_p v), (S.D_k v m).width *
          pairContactSum (p := v.resPrime) (K := EM spec.base pf.M)
            (reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.dLeafNat i g j l_f) m).slot
            (fun a => ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.dLeafNat i g j l_f) m).order a : ℝ)) =
        (C_local_inner pf.F_data v.resPrime.val (placeIdxOf pf v)
          (fun g u => (pf.pres.d_leaf j l_f g u : ℂ))
          (fun g u => (pf.pres.d_leaf j l_f g u : ℂ))).re := fun j l_f =>
    sum_width_pairContactSum_eq_C_local pf v S.fsp.part S.fsp.hu_min S.fsp.hbounds
      (S.D₀ v) (S.hD₀ v) (S.hD₀_le v) (S.D_k v) (S.pieceAt v) (S.hD_disj v) (S.hD_union v)
      (S.hgt_Smax v) (fun m s => by have h' := S.hpieceAt v m s; cases hEq : S.pieceAt v m s <;> (rw [hEq] at h'; exact h'))
      (pf.pres.d_leaf j l_f) (fun i g => S.fsp.dLeafNat i g j l_f)
      (fun i g u hu => S.fsp.hdLeaf_on i g j l_f u hu) (fun g u hu => S.fsp.hdLeaf_out g j l_f u hu)
  let cost_i (i : Fin S.k_tot) (_α : cs.A_idx) (p : LeafPath (dyadicGateTree pf.pres.D))
      (_d : Fin cs.b_batch) : ℝ :=
    if hi : i.val < Fintype.card pf.pres.ιP then
      let j := eP.symm ⟨i.val, hi⟩
      let l_f := eL.symm p
      let active := Finset.univ.filter fun u : Fin S.fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
        S.fsp.dLeafNat u.1 u.2 j l_f = 1
      (cs.ta.leafSec p).mass * (m_star * B_slot pf.F_data (pf.pres.d_leaf j l_f) -
        (C_local_inner pf.F_data v.resPrime.val (placeIdxOf pf v)
          (fun g u => (pf.pres.d_leaf j l_f g u : ℂ))
          (fun g u => (pf.pres.d_leaf j l_f g u : ℂ))).re / pf.pres.D.leafShare l_f +
        2 * cs.ε * m_star * (active.card : ℝ))
    else 0
  have haff_sum : Afford (Finset.univ.sup fun i : Fin S.k_tot => Finset.univ.sup fun α : cs.A_idx =>
      Finset.univ.sup fun p : LeafPath (dyadicGateTree pf.pres.D) => Finset.univ.sup fun d : Fin cs.b_batch =>
        (Finset.univ.filter (fun u : Fin S.fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
          (S.slots u).marked i p = true)).sup fun u =>
          (Test.win (Win.marker (cs.ta.leafSec p)
            (fun w => (runAut (S.slots u).g) (cs.x_leaf (Fin.castAdd S.r i) α p d w))
            (fun _ _ h => congrArg (runAut (S.slots u).g) (cs.hx_leaf_typed (Fin.castAdd S.r i) α p d h)))
            (enlargeBand cs.ε cs.hε_pos.le (((S.slots u).band.scale cs.κ₀ cs.hκ₀_pos).scale p.share p.share_pos))
            (s_M * cs.T_M)).read L) ⊥
      (∑ i : Fin S.k_tot, ∑ α : cs.A_idx, ∑ p : LeafPath (dyadicGateTree pf.pres.D),
        ∑ d : Fin cs.b_batch, cost_i i α p d) := by
    refine afford_finset_sup_bot Finset.univ _ _ fun i _ =>
      afford_finset_sup_bot Finset.univ _ _ fun α _ =>
        afford_finset_sup_bot Finset.univ _ _ fun p _ =>
          afford_finset_sup_bot Finset.univ _ _ fun d _ => ?_
    by_cases hi : i.val < Fintype.card pf.pres.ιP
    · let i₀ : Fin (Fintype.card pf.pres.ιP) := ⟨i.val, hi⟩
      let j := eP.symm i₀
      let l_f := eL.symm p
      have hi_eq : Fin.castAdd (S.r + S.r) i₀ = i := Fin.ext rfl
      have hp_eq : eL l_f = p := Equiv.apply_symm_apply eL p
      have hp_share : p.share = pf.pres.D.leafShare l_f := by
        rw [← hp_eq]; exact dyadicGateTreeEquiv_share pf.pres.D l_f
      have hleaf_aff := prior_leaf_markers_afford S.fsp v cs.hκ₀_pos L b (S.hD₀ v) (S.D_k v) (S.pieceAt v)
        (S.hD_disj v) hD_union_fin hpiece_cov (S.hfold_len v) hcontact_eq j l_f cs.hε_pos hm_star_pos
        (hle_H_leaf l_f) (hprec_leaf j l_f) (hstab_leaf_v j l_f) (cs.x_leaf (Fin.castAdd S.r i) α p d)
        (cs.hx_leaf_typed (Fin.castAdd S.r i) α p d)
      have hfilt_eq : Finset.univ.filter (fun u : Fin S.fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
          (S.slots u).marked i p = true) =
        Finset.univ.filter (fun u : Fin S.fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
          S.fsp.dLeafNat u.1 u.2 j l_f = 1) := by
        ext ⟨u, g⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hi_eq, ← hp_eq, frameMarkingSlots_marked_pkt S.fsp (S.r + S.r) u g i₀ l_f]
        simp [j, eP]
      have hread_match :
          (Finset.univ.filter (fun u : Fin S.fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
            (S.slots u).marked i p = true)).sup (fun u =>
            (Test.win (Win.marker (cs.ta.leafSec p)
              (fun w => (runAut (S.slots u).g) (cs.x_leaf (Fin.castAdd S.r i) α p d w))
              (fun _ _ h => congrArg (runAut (S.slots u).g) (cs.hx_leaf_typed (Fin.castAdd S.r i) α p d h)))
              (enlargeBand cs.ε cs.hε_pos.le (((S.slots u).band.scale cs.κ₀ cs.hκ₀_pos).scale p.share p.share_pos))
              (s_M * cs.T_M)).read L) =
          (Finset.univ.filter (fun u : Fin S.fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
            S.fsp.dLeafNat u.1 u.2 j l_f = 1)).sup (fun u =>
            (Win.marker (cs.ta.leafSec p)
              (fun w => (runAut u.2) (cs.x_leaf (Fin.castAdd S.r i) α p d w))
              (fun _ _ h => congrArg (runAut u.2) (cs.hx_leaf_typed (Fin.castAdd S.r i) α p d h))).read L
              (enlargeBand cs.ε cs.hε_pos.le (((S.fsp.part.piece u.1).scale cs.κ₀ cs.hκ₀_pos).scale
                (pf.pres.D.leafShare l_f) (pf.pres.D.leafShare_pos l_f))) m_star 0) := by
        rw [hfilt_eq]
        refine Finset.sup_congr rfl fun ⟨u, g⟩ _ => ?_
        rw [Test.read_win, Win.slope_one rfl, hsM_TM]
        have hband_eq : enlargeBand cs.ε cs.hε_pos.le
            (((S.slots (u, g)).band.scale cs.κ₀ cs.hκ₀_pos).scale p.share p.share_pos) =
          enlargeBand cs.ε cs.hε_pos.le
            (((S.fsp.part.piece u).scale cs.κ₀ cs.hκ₀_pos).scale
              (pf.pres.D.leafShare l_f) (pf.pres.D.leafShare_pos l_f)) := by
          simp [FrameGraphSetup.slots, frameMarkingSlots, hp_share]
        rw [hband_eq]; rfl
      rw [hread_match]
      simp only [cost_i, dite_eq_left hi, i₀, j, l_f]
      exact hleaf_aff
    · have hemp : Finset.univ.filter (fun u : Fin S.fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
          (S.slots u).marked i p = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨u, g⟩ _
        let i_ext : Fin (S.r + S.r) := ⟨i.val - Fintype.card pf.pres.ιP, by
          have hlt := i.isLt
          dsimp only [FrameGraphSetup.k_tot, FrameGraphSetup.r] at hlt ⊢
          omega⟩
        have hi_eq : Fin.natAdd (Fintype.card pf.pres.ιP) i_ext = i := Fin.ext (by
          change Fintype.card pf.pres.ιP + (i.val - Fintype.card pf.pres.ιP) = i.val
          omega)
        rw [← hi_eq, frameMarkingSlots_marked_ext S.fsp (S.r + S.r) u g i_ext p]
        decide
      rw [hemp, Finset.sup_empty]
      simp only [cost_i, dite_eq_right hi]
      unfold Afford; rw [map_zero]; exact Read.ub_refl _
  have hcost_eq :
      (∑ i : Fin S.k_tot, ∑ α : cs.A_idx, ∑ p : LeafPath (dyadicGateTree pf.pres.D),
        ∑ d : Fin cs.b_batch, cost_i i α p d) =
      s_M * cs.cap_curr_marks - cs.denom * leaf_v := by
    have hsplit_sum : ∀ f : Fin S.k_tot → ℝ,
        ∑ i : Fin S.k_tot, f i =
          (∑ i₀ : Fin (Fintype.card pf.pres.ιP), f (Fin.castAdd (S.r + S.r) i₀)) +
          (∑ i_ext : Fin (S.r + S.r), f (Fin.natAdd (Fintype.card pf.pres.ιP) i_ext)) :=
      fun f => Fin.sum_univ_add f
    rw [cs.hcap_curr_marks_eq, hsplit_sum, hsplit_sum]
    have hzero1 : ∑ i : Fin (S.r + S.r), ∑ α : cs.A_idx,
        ∑ p : LeafPath (dyadicGateTree pf.pres.D), ∑ d : Fin cs.b_batch,
          cost_i (Fin.natAdd (Fintype.card pf.pres.ιP) i) α p d = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [cost_i]
    have hzero2 : ∑ i : Fin (S.r + S.r), ∑ _α : cs.A_idx,
        ∑ p : LeafPath (dyadicGateTree pf.pres.D), ∑ _d : Fin cs.b_batch,
          (cs.ta.leafSec p).mass * cs.T_M *
            ∑ u ∈ Finset.univ.filter (fun u : Fin S.fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
                (S.slots u).marked (Fin.natAdd (Fintype.card pf.pres.ιP) i) p = true),
              (enlargeBand cs.ε cs.hε_pos.le
                (((S.slots u).band.scale cs.κ₀ cs.hκ₀_pos).scale p.share p.share_pos)).len = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun p _ =>
        Finset.sum_eq_zero fun _ _ => ?_
      have hemp : Finset.univ.filter (fun u : Fin S.fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
          (S.slots u).marked (Fin.natAdd (Fintype.card pf.pres.ιP) i) p = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨u, g⟩ _
        rw [frameMarkingSlots_marked_ext S.fsp (S.r + S.r) u g i p]; decide
      rw [hemp, Finset.sum_empty, mul_zero]
    rw [hzero1, hzero2, add_zero, add_zero]
    have hcap_match : ∀ (i₀ : Fin (Fintype.card pf.pres.ιP)) (p : LeafPath (dyadicGateTree pf.pres.D)),
        let j := eP.symm i₀
        let l_f := eL.symm p
        let active := Finset.univ.filter fun u : Fin S.fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
          S.fsp.dLeafNat u.1 u.2 j l_f = 1
        (∑ u ∈ Finset.univ.filter (fun u : Fin S.fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
            (S.slots u).marked (Fin.castAdd (S.r + S.r) i₀) p = true),
          (enlargeBand cs.ε cs.hε_pos.le
            (((S.slots u).band.scale cs.κ₀ cs.hκ₀_pos).scale p.share p.share_pos)).len) =
        B_slot pf.F_data (pf.pres.d_leaf j l_f) + 2 * cs.ε * (active.card : ℝ) := fun i₀ p => by
      intro j l_f active
      have hp_eq : eL l_f = p := Equiv.apply_symm_apply eL p
      have hfilt_eq : Finset.univ.filter (fun u : Fin S.fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
          (S.slots u).marked (Fin.castAdd (S.r + S.r) i₀) p = true) = active := by
        ext ⟨u, g⟩
        simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hp_eq, frameMarkingSlots_marked_pkt S.fsp (S.r + S.r) u g i₀ l_f]
        simp [j, eP]
      rw [hfilt_eq]
      have hterm : ∀ u ∈ active,
          (enlargeBand cs.ε cs.hε_pos.le
            (((S.slots u).band.scale cs.κ₀ cs.hκ₀_pos).scale p.share p.share_pos)).len =
          (S.fsp.part.piece u.1).len + 2 * cs.ε := fun ⟨u, g⟩ _ => by
        rw [enlargeBand_len, Band.len_scale, Band.len_scale]; rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_comm (active.card : ℝ) (2 * cs.ε)]
      congr 1
      have hB : B_slot pf.F_data (pf.pres.d_leaf j l_f) =
          ∑ u : Fin S.fsp.N_part, (S.fsp.part.piece u).len *
            ∑ g : Gal(EM spec.base pf.M / ℚ), (S.fsp.dLeafNat u g j l_f : ℝ) :=
        B_slot_eq_sum_len S.fsp.part (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram)
          (pf.pres.d_leaf j l_f) (fun u g => (S.fsp.dLeafNat u g j l_f : ℝ)) S.fsp.hdisj
          (fun u g x hx => S.fsp.hdLeaf_on u g j l_f x hx)
          (fun g x hx => S.fsp.hdLeaf_out g j l_f x hx)
      rw [hB]
      dsimp only [active]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      have h01 := S.fsp.hdLeaf_le u g j l_f
      by_cases h1 : S.fsp.dLeafNat u g j l_f = 1
      · rw [ite_eq_left h1, h1]; simp
      · have h0 : S.fsp.dLeafNat u g j l_f = 0 :=
          (Nat.le_one_iff_eq_zero_or_eq_one.mp h01).resolve_right h1
        rw [ite_eq_right h1, h0]; simp
    have hlhs_rew :
        (∑ i₀ : Fin (Fintype.card pf.pres.ιP), ∑ α : cs.A_idx,
          ∑ p : LeafPath (dyadicGateTree pf.pres.D), ∑ d : Fin cs.b_batch,
            cost_i (Fin.castAdd (S.r + S.r) i₀) α p d) =
        (∑ i₀ : Fin (Fintype.card pf.pres.ιP), ∑ _α : cs.A_idx,
          ∑ p : LeafPath (dyadicGateTree pf.pres.D), ∑ _d : Fin cs.b_batch,
            s_M * ((cs.ta.leafSec p).mass * cs.T_M *
              (∑ u ∈ Finset.univ.filter (fun u : Fin S.fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
                  (S.slots u).marked (Fin.castAdd (S.r + S.r) i₀) p = true),
                (enlargeBand cs.ε cs.hε_pos.le
                  (((S.slots u).band.scale cs.κ₀ cs.hκ₀_pos).scale p.share p.share_pos)).len))) -
        (∑ i₀ : Fin (Fintype.card pf.pres.ιP), ∑ _α : cs.A_idx,
          ∑ p : LeafPath (dyadicGateTree pf.pres.D), ∑ _d : Fin cs.b_batch,
            (cs.ta.leafSec p).mass *
              ((C_local_inner pf.F_data v.resPrime.val (placeIdxOf pf v)
                (fun g u => (pf.pres.d_leaf (eP.symm i₀) (eL.symm p) g u : ℂ))
                (fun g u => (pf.pres.d_leaf (eP.symm i₀) (eL.symm p) g u : ℂ))).re /
                pf.pres.D.leafShare (eL.symm p))) := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d _ => ?_
      have hlt : (Fin.castAdd (S.r + S.r) i₀).val < Fintype.card pf.pres.ιP := i₀.isLt
      simp only [cost_i, dite_eq_left hlt]
      have hfi : (⟨(Fin.castAdd (S.r + S.r) i₀).val, hlt⟩ : Fin (Fintype.card pf.pres.ιP)) = i₀ := Fin.ext rfl
      rw [hfi, hcap_match i₀ p, ← hsM_TM]; ring
    rw [hlhs_rew, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun _ _ => by simp_rw [Finset.mul_sum]
    · dsimp only [leaf_v]
      rw [← Equiv.sum_comp eP.symm, cs.hdenom_eq]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₀ _ => ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Equiv.sum_comp eL]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l_f _ => ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        cs.hleaf_mass_eq (eL l_f), Equiv.symm_apply_apply]
      ring
  rwa [hcost_eq] at haff_sum

/-- Helper rewriting `(buildFrame L b hκ).lit` without unfolding `buildFrame` inside large `BProbe` terms. -/
private lemma buildFrame_lit_eq {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) [L.WindowLaws]
    (b : Budget v.resPrime) (hκ : 0 < κ) :
    (buildFrame L b hκ).lit = fun j => (Build.lit L b j).toAddMonoidHom := rfl

/-- Standalone `row = 1` lemma for `reqOfProfile` so the kernel never unfolds `SCoef`/`fontaineModel`
inside `prior_prefix_per_pkt_row`. -/
private lemma reqOfProfile_row_eq_one {spec : TwoBandSpec} {pf : PresentedFrame spec} {ι : Type}
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option ι)
    (fNat : ι → Gal(EM spec.base pf.M / ℚ) → ℕ) (m : Fin K_p)
    (a : Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) :
    (reqOfProfile (pf := pf) v pieceAt fNat m).row a 0 = 1 := rfl

private lemma add_rearrange_4 {M : Type*} [AddCommMonoid M] (a b c d : M) :
    a + (b + c) + d = (a + (c + d)) + b := by ac_rfl

private lemma add_rearrange_6a {M : Type*} [AddCommMonoid M] (a b c d e f : M) :
    (a + b) + (c + d) + (e + f) = (c + e + a) + (d + f + b) := by ac_rfl

private lemma add_rearrange_6b {M : Type*} [AddCommMonoid M] (a b c d e f : M) :
    (a + b) + (c + d) + (e + f) = (a + c + e) + (b + d + f) := by ac_rfl

private lemma add_rearrange_9 {M : Type*} [AddCommMonoid M] (a b c d e f g h i : M) :
    a + b + (c + d + e) + (f + g + h) + i = (a + b) + (c + f) + (d + g) + (e + h + i) := by ac_rfl

set_option maxHeartbeats 600000 in
/-- Single-row packet-prefix saving for `prior_prefix_afford_over`. Taking `hi_eq` and calling
`subst hi_eq` upfront avoids dependent `Eq.ndrec` rewrites over `buildFrame`. -/
private lemma prior_prefix_per_pkt_row (S : FrameGraphSetup pf a A) {slack G δ_bg : ℝ}
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    (a_X : Test (EM spec.base pf.M) cs.A_X)
    (ha_X_close : ∀ s : ℝ, 0 ≤ s → (cs.bg_X s).Close (a_X.scale s) (s * δ_bg))
    (v : FinPlace (EM spec.base pf.M)) (l : Fin cs.L_star) (L : ScaledModel v cs.κ₀) [L.WindowLaws]
    (b : Budget v.resPrime)
    {s_P s_M t_star m_star : ℝ}
    (ht_star_pos : 0 < t_star) (hsP_pos : 0 < s_P) (hsM_pos : 0 < s_M)
    (hsM_TM : s_M * cs.T_M = m_star) (hsP_TP : s_P * cs.T_P = t_star)
    (hm_eq : m_star = (3 : ℝ) ^ (dyadicGateTree pf.pres.D).height * t_star)
    (hle_H_pkt : (S.D₀ v).hi * t_star ≤ b.energy)
    (hprec_pkt : ∀ (j : pf.pres.ιP) (m : Fin (S.K_p v)) (a_idx : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ)),
      0 < (reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.qPktNat u g j) m).order a_idx →
      ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.qPktNat u g j) m).slot a_idx).1 ≤ b.shifts ∧
      2 * (reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.qPktNat u g j) m).order a_idx ≤ b.n ∧
      ∃ n' : ℕ,
        (reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.qPktNat u g j) m).order a_idx + n' - 1 ≤ b.n ∧
        (v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.qPktNat u g j) m).slot a_idx).1 *
          ((S.D_k v m).hi * t_star) ≤
          (n' : ℝ) * Real.log (v.resPrime.val : ℝ))
    (hstab_pkt_vl : ∀ (j : pf.pres.ιP) (m : Fin (S.K_p v)),
      @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
        (reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).slot
        (fun a => ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).order a : ℝ)) +
      (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) *
        ∑ a : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
          ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).order a : ℝ) *
            ((v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).slot a).1)⁻¹ <
      (S.D_k v m).lo * t_star)
    (i : Fin (S.k_tot + S.r)) (i₀ : Fin (Fintype.card pf.pres.ιP))
    (hi_eq : Fin.castAdd S.r (Fin.castAdd (S.r + S.r) i₀) = i)
    (α : cs.A_idx) (d : Fin cs.b_batch) :
    Afford
      ((Test.tap ⟨Cut.full cs.I₀, cs.x_prime i α d, cs.hx_prime_typed i α d, cs.P_mod l.val⟩ t_star).read L)
      ((a_X.scale s_P).read L ⊔ (cs.T_curr_marks_X.scale s_M).read L)
      (cs.I₀.mass * (t_star * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * Real.log (cs.P_mod l.val : ℝ) -
        (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) *
          pf.X.R_pkt ((Fintype.equivFin pf.pres.ιP).symm i₀))) := by
  subst hi_eq
  let j := (Fintype.equivFin pf.pres.ιP).symm i₀
  let C_tree : ℝ := (3 : ℝ) ^ (dyadicGateTree pf.pres.D).height
  have hC_tree_pos : 0 < C_tree := by dsimp only [C_tree]; positivity
  have hD_union_fin : (⋃ m ∈ (Finset.univ : Finset (Fin (S.K_p v))), (S.D_k v m : Set ℝ)) =
      (S.D₀ v : Set ℝ) := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using S.hD_union v
  let _ : LinearOrder (Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ)) := S.instLO v
  have : NeZero (cs.P_mod l.val) := ⟨(cs.hP_mod_pos l.val).ne'⟩
  let m'_p : ℕ := v.resPrime.val ^ b.n
  have : NeZero m'_p := ⟨pow_ne_zero _ v.resPrime.property.ne_zero⟩
  let req_k (m : Fin (S.K_p v)) :=
    reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.qPktNat u g j) m
  have hpref_aff := prior_prefix_over_J_afford L cs.hκ₀_pos b cs.I₀ (S.hD₀ v) (S.D_k v)
    (S.hD_disj v) hD_union_fin req_k (fun m => reqOfProfile_indep v (S.pieceAt v) _ m)
    (fun m a => reqOfProfile_row_eq_one v (S.pieceAt v) (fun u g => S.fsp.qPktNat u g j) m a)
    (cs.P_mod l.val) m'_p dvd_rfl ht_star_pos hle_H_pkt (hprec_pkt j)
    (hstab_pkt_vl j)
    (g := fun _ => modO (cs.P_mod l.val * m'_p) ∘ cs.x_prime (Fin.castAdd S.r (Fin.castAdd (S.r + S.r) i₀)) α d)
    (Eventually.of_forall fun _ => (cs.hx_prime_typed _ α d).post _)
  have hRq_eq :
      (∑ m : Fin (S.K_p v), (S.D_k v m).width *
        ∑ a_idx : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
          ((req_k m).order a_idx : ℝ) * ((v.resPrime.val : ℝ) ^ ((req_k m).slot a_idx).1)⁻¹) =
      pf.X.R_pkt j :=
    sum_width_pktReq_eq_R_pkt S.fsp v (S.D_k v) (S.pieceAt v) (S.hfold_width v) j
  have htap_le : (Test.tap ⟨Cut.full cs.I₀, cs.x_prime (Fin.castAdd S.r (Fin.castAdd (S.r + S.r) i₀)) α d,
      cs.hx_prime_typed _ α d, cs.P_mod l.val⟩ t_star).read L ≤
      (((BProbe.tap t_star).pull (down (dvd_mul_right (cs.P_mod l.val) m'_p))).raw.read
        (A := fun _ => cs.A_X)
        (fun _ => modO (cs.P_mod l.val * m'_p) ∘ cs.x_prime (Fin.castAdd S.r (Fin.castAdd (S.r + S.r) i₀)) α d)) :=
    prior_prefix_tap_le_bpre L (cs.x_prime _ α d) (cs.hx_prime_typed _ α d) (cs.P_mod l.val) m'_p ht_star_pos.le
  have hJ_le :
      (((Finset.univ.sup fun m : Fin (S.K_p v) =>
        (Finset.univ.filter fun a_idx : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ) =>
            0 < (req_k m).order a_idx).sup fun a_idx =>
          ((buildFrame L b cs.hκ₀_pos).jet cs.I₀ ((req_k m).slot a_idx) ((req_k m).order a_idx)
            (Strip.rect b (S.D_k v m) t_star)).pull (fun n_i => (Build.lit L b n_i).toAddMonoidHom)).pull
        (down (dvd_rfl.trans (dvd_mul_left m'_p (cs.P_mod l.val))))).raw.read
        (A := fun _ => cs.A_X)
        (fun _ => modO (cs.P_mod l.val * m'_p) ∘ cs.x_prime (Fin.castAdd S.r (Fin.castAdd (S.r + S.r) i₀)) α d)) ≤
      (a_X.scale s_P).read L ⊔ (cs.T_curr_marks_X.scale s_M).read L := by
    have hJ_raw := prior_jet_prime_le L b (buildFrame L b cs.hκ₀_pos) (S.D_k v) req_k
      (cs.P_mod l.val) m'_p dvd_rfl (cs.x_prime _ α d) (cs.hx_prime_typed _ α d)
      ((a_X.scale s_P).read L ⊔ (cs.T_curr_marks_X.scale s_M).read L) (fun W z hsees m a_idx hord_pos => by
      have hsees_aX : W.Sees ((a_X.scale s_P).read L) z :=
        (Read.le_iff.mp le_sup_left) W z hsees
      have hsees_bg : W.Sees ((cs.bg_X s_P).read L.series) z :=
        (Read.le_iff.mp ((ha_X_close s_P hsP_pos.le).1.2 L)) W z hsees_aX
      have hsees_curr : W.Sees ((cs.T_curr_marks_X.scale s_M).read L) z :=
        (Read.le_iff.mp le_sup_right) W z hsees
      have hopt_some : ∃ u : Fin S.fsp.N_part, S.pieceAt v m a_idx.1 = some u := by
        cases hopt : S.pieceAt v m a_idx.1 with
        | none => simp [req_k, reqOfProfile, hopt] at hord_pos
        | some u => exact ⟨u, rfl⟩
      obtain ⟨u, hopt⟩ := hopt_some
      have hslot_eq : (req_k m).slot a_idx = (a_idx.1.val, emb v a_idx.2⁻¹) := rfl
      have hord_eq : (req_k m).order a_idx = (S.slots (u, a_idx.2)).order (Fin.castAdd (S.r + S.r) i₀) := by
        simp only [req_k, reqOfProfile, hopt, Option.elim_some]
        exact (frameMarkingSlots_order_pkt S.fsp (S.r + S.r) u a_idx.2 i₀).symm
      have hReady : Ready (buildFrame L b cs.hκ₀_pos) :=
        ⟨cs.hκ₀_pos, TwoBand.Jets.buildFrame_realized L b cs.hκ₀_pos⟩
      have hD_piece_eq :
          (((S.slots (u, a_idx.2)).band.scale cs.κ₀ cs.hκ₀_pos).scale
            (freq v cs.κ₀ a_idx.1.val)⁻¹ (inv_pos.mpr (freq_pos hReady.pos))).scale
            (freq v cs.κ₀ a_idx.1.val) (freq_pos hReady.pos) =
          (S.slots (u, a_idx.2)).band.scale cs.κ₀ cs.hκ₀_pos := by
        ext
        · simp [Band.scale, mul_inv_cancel_left₀ (freq_pos hReady.pos).ne']
        · simp [Band.scale, mul_inv_cancel_left₀ (freq_pos hReady.pos).ne']
      have hDk_sub_D : ((S.D_k v m : Set ℝ)) ⊆
          (((S.slots (u, a_idx.2)).band.scale cs.κ₀ cs.hκ₀_pos).scale
            (freq v cs.κ₀ a_idx.1.val)⁻¹ (inv_pos.mpr (freq_pos hReady.pos)) : Set ℝ) := by
        intro x₀ hx₀
        have hmem_piece : (v.resPrime.val : ℝ) ^ a_idx.1.val * x₀ ∈ (S.fsp.part.piece u : Set ℝ) := by
          have h' := S.hpieceAt v m a_idx.1; rw [hopt] at h'; exact h' x₀ hx₀
        have hmem_scaled : freq v cs.κ₀ a_idx.1.val * x₀ ∈
            ((S.slots (u, a_idx.2)).band.scale cs.κ₀ cs.hκ₀_pos : Set ℝ) := by
          refine (Band.mem_scale _ cs.κ₀ cs.hκ₀_pos).mpr ?_
          have hdiv : freq v cs.κ₀ a_idx.1.val * x₀ / cs.κ₀ = (v.resPrime.val : ℝ) ^ a_idx.1.val * x₀ := by
            unfold freq; field_simp [cs.hκ₀_pos.ne']
          rwa [hdiv]
        refine (Band.mem_scale _ (freq v cs.κ₀ a_idx.1.val)⁻¹ (inv_pos.mpr (freq_pos hReady.pos))).mpr ?_
        rwa [div_inv_eq_mul, mul_comm]
      have hDk_le_D : S.D_k v m ≤
          ((S.slots (u, a_idx.2)).band.scale cs.κ₀ cs.hκ₀_pos).scale
            (freq v cs.κ₀ a_idx.1.val)⁻¹ (inv_pos.mpr (freq_pos hReady.pos)) := by
        rw [Band.le_iff]
        refine ⟨(hDk_sub_D (S.D_k v m).lo_mem).1, ?_⟩
        by_contra hgt
        push Not at hgt
        let D_tgt := ((S.slots (u, a_idx.2)).band.scale cs.κ₀ cs.hκ₀_pos).scale
          (freq v cs.κ₀ a_idx.1.val)⁻¹ (inv_pos.mpr (freq_pos hReady.pos))
        let mid : ℝ := max (S.D_k v m).lo ((D_tgt.hi + (S.D_k v m).hi) / 2)
        have hmid_mem : mid ∈ (S.D_k v m : Set ℝ) :=
          ⟨le_max_left _ _, max_lt (S.D_k v m).lt (by linarith)⟩
        have hmid_tgt := hDk_sub_D hmid_mem
        have hmid_ge : (D_tgt.hi + (S.D_k v m).hi) / 2 ≤ mid := le_max_right _ _
        linarith [hmid_tgt.2]
      have hht_eq : s_M * cs.T_M / (3 : ℝ) ^ (dyadicGateTree pf.pres.D).height = t_star := by
        rw [hsM_TM, hm_eq]; exact mul_div_cancel_left₀ t_star hC_tree_pos.ne'
      have hsM_H : s_M * cs.T_M / (3 : ℝ) ^ (dyadicGateTree pf.pres.D).height ≤ s_P * cs.H_orig := by
        rw [hht_eq, ← hsP_TP]
        exact mul_le_mul_of_nonneg_left cs.hT_P_le_H hsP_pos.le
      have h2q : 2 * (S.slots (u, a_idx.2)).order (Fin.castAdd (S.r + S.r) i₀) ≤ b.n := by
        rw [← hord_eq]; exact (hprec_pkt j m a_idx hord_pos).2.1
      have hsh_le : a_idx.1.val ≤ b.shifts := (hprec_pkt j m a_idx hord_pos).1
      have hjet := cs.jet_supply_X_primed hReady hsh_le a_idx.2⁻¹
        hsP_pos.le W z hsees_bg hsM_pos.le hsees_curr (u, a_idx.2)
        (by simp [FrameGraphSetup.slots, frameMarkingSlots]) (Fin.castAdd (S.r + S.r) i₀)
        (((S.slots (u, a_idx.2)).band.scale cs.κ₀ cs.hκ₀_pos).scale
          (freq v cs.κ₀ a_idx.1.val)⁻¹ (inv_pos.mpr (freq_pos hReady.pos)))
        hD_piece_eq h2q hsM_H α d
      rw [hht_eq, ← hord_eq] at hjet
      rw [hslot_eq]
      exact hjet.mono ((buildFrame L b cs.hκ₀_pos).jet_mono _ _ _
        ((Strip.le_rect ht_star_pos.le).mpr
          ⟨((Strip.le_rect ht_star_pos.le).mp le_rfl).1.mono hDk_le_D,
           ((Strip.le_rect ht_star_pos.le).mp le_rfl).2.mono le_rfl⟩)))
    dsimp only at hJ_raw
    rwa [buildFrame_lit_eq L b cs.hκ₀_pos] at hJ_raw
  rw [hRq_eq] at hpref_aff
  exact hpref_aff.mono htap_le hJ_le

/-- Substep 3X-B of `calibrated_prior_le`: packet-prefix savings over
`(a_X.scale s_P) ⊔ (T_curr_marks_X.scale s_M)` at an opaque budget `b : Budget v.resPrime`. -/
private lemma prior_prefix_afford_over (S : FrameGraphSetup pf a A) {slack G δ_bg : ℝ}
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    (a_X : Test (EM spec.base pf.M) cs.A_X)
    (ha_X_close : ∀ s : ℝ, 0 ≤ s → (cs.bg_X s).Close (a_X.scale s) (s * δ_bg))
    (v : FinPlace (EM spec.base pf.M)) (l : Fin cs.L_star) (L : ScaledModel v cs.κ₀) [L.WindowLaws]
    (b : Budget v.resPrime)
    {s_P s_M t_star m_star : ℝ}
    (ht_star_pos : 0 < t_star) (hsP_pos : 0 < s_P) (hsM_pos : 0 < s_M)
    (hsM_TM : s_M * cs.T_M = m_star) (hsP_TP : s_P * cs.T_P = t_star)
    (hm_eq : m_star = (3 : ℝ) ^ (dyadicGateTree pf.pres.D).height * t_star)
    (hle_H_pkt : (S.D₀ v).hi * t_star ≤ b.energy)
    (hprec_pkt : ∀ (j : pf.pres.ιP) (m : Fin (S.K_p v)) (a_idx : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ)),
      0 < (reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.qPktNat u g j) m).order a_idx →
      ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.qPktNat u g j) m).slot a_idx).1 ≤ b.shifts ∧
      2 * (reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.qPktNat u g j) m).order a_idx ≤ b.n ∧
      ∃ n' : ℕ,
        (reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.qPktNat u g j) m).order a_idx + n' - 1 ≤ b.n ∧
        (v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun u g => S.fsp.qPktNat u g j) m).slot a_idx).1 *
          ((S.D_k v m).hi * t_star) ≤
          (n' : ℝ) * Real.log (v.resPrime.val : ℝ))
    (hstab_pkt_vl : ∀ (j : pf.pres.ιP) (m : Fin (S.K_p v)),
      @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
        (reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).slot
        (fun a => ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).order a : ℝ)) +
      (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) *
        ∑ a : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
          ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).order a : ℝ) *
            ((v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).slot a).1)⁻¹ <
      (S.D_k v m).lo * t_star) :
    Afford (((cs.T_pref_X l.val).scale s_P).read L)
      ((a_X.scale s_P).read L ⊔ (cs.T_curr_marks_X.scale s_M).read L)
      (cs.denom * (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
        Real.log (cs.P_mod l.val : ℝ) * t_star) -
        cs.denom * ((valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) *
          (∑ j : pf.pres.ιP, pf.X.R_pkt j))) := by
  let eP := Fintype.equivFin pf.pres.ιP
  let mass : ℝ := ∑ j : pf.pres.ιP, pf.X.R_pkt j
  rw [cs.hT_pref_X_eq l.val]
  simp_rw [test_scale_sum, Test.scale_run, Test.read_sum, hsP_TP]
  let cost_p (i : Fin (S.k_tot + S.r)) : ℝ :=
    cs.I₀.mass * (t_star * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * Real.log (cs.P_mod l.val : ℝ) -
      if hi : i.val < Fintype.card pf.pres.ιP then
        (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) *
          pf.X.R_pkt (eP.symm ⟨i.val, hi⟩)
      else 0)
  have haff_p_sum : Afford (Finset.univ.sup fun i : Fin (S.k_tot + S.r) =>
      Finset.univ.sup fun α : cs.A_idx => Finset.univ.sup fun d : Fin cs.b_batch =>
        (Test.tap ⟨Cut.full cs.I₀, cs.x_prime i α d, cs.hx_prime_typed i α d, cs.P_mod l.val⟩ t_star).read L)
      ((a_X.scale s_P).read L ⊔ (cs.T_curr_marks_X.scale s_M).read L)
      (∑ i : Fin (S.k_tot + S.r), ∑ _α : cs.A_idx, ∑ _d : Fin cs.b_batch, cost_p i) := by
    refine afford_finset_sup_over Finset.univ _ _ _ fun i _ =>
      afford_finset_sup_over Finset.univ _ _ _ fun α _ =>
        afford_finset_sup_over Finset.univ _ _ _ fun d _ => ?_
    by_cases hi : i.val < Fintype.card pf.pres.ιP
    · let i₀ : Fin (Fintype.card pf.pres.ιP) := ⟨i.val, hi⟩
      have hi_eq : Fin.castAdd S.r (Fin.castAdd (S.r + S.r) i₀) = i := Fin.ext rfl
      have hcost_p_eq : cost_p i =
          cs.I₀.mass * (t_star * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * Real.log (cs.P_mod l.val : ℝ) -
            (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) * pf.X.R_pkt (eP.symm i₀)) := by
        simp only [cost_p, dite_eq_left hi, i₀]
      rw [hcost_p_eq]
      exact prior_prefix_per_pkt_row S cs a_X ha_X_close v l L b ht_star_pos hsP_pos hsM_pos
        hsM_TM hsP_TP hm_eq hle_H_pkt hprec_pkt hstab_pkt_vl i i₀ hi_eq α d
    · have hcost_p_eq : cost_p i =
          cs.I₀.mass * t_star * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * Real.log (cs.P_mod l.val : ℝ) := by
        simp only [cost_p, dite_eq_right hi, sub_zero]; ring
      rw [hcost_p_eq]
      exact (afford_tap_mod_bot L ⟨Cut.full cs.I₀, cs.x_prime i α d, cs.hx_prime_typed i α d, cs.P_mod l.val⟩
        (cs.hP_mod_pos l.val).ne' ht_star_pos.le).mono le_rfl bot_le
  have hsum_cost_p :
      (∑ i : Fin (S.k_tot + S.r), ∑ _α : cs.A_idx, ∑ _d : Fin cs.b_batch, cost_p i) =
      cs.denom * (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
        Real.log (cs.P_mod l.val : ℝ) * t_star) -
      cs.denom * ((valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) * mass) := by
    simp_rw [cost_p, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cs.hdenom_eq]; ring
    · have hsplit :
          (∑ i : Fin (S.k_tot + S.r), ∑ _α : cs.A_idx, ∑ _d : Fin cs.b_batch,
            cs.I₀.mass * if hi : i.val < Fintype.card pf.pres.ιP then
              (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) *
                pf.X.R_pkt (eP.symm ⟨i.val, hi⟩)
            else 0) =
          ∑ i₀ : Fin (Fintype.card pf.pres.ιP), ∑ _α : cs.A_idx, ∑ _d : Fin cs.b_batch,
            cs.I₀.mass * ((valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) *
              pf.X.R_pkt (eP.symm i₀)) := by
        have hi_split : ∀ (f : Fin (S.k_tot + S.r) → ℝ),
            (∀ i : Fin (S.k_tot + S.r), ¬ i.val < Fintype.card pf.pres.ιP → f i = 0) →
            ∑ i : Fin (S.k_tot + S.r), f i =
              ∑ i₀ : Fin (Fintype.card pf.pres.ιP), f (Fin.castAdd S.r (Fin.castAdd (S.r + S.r) i₀)) := by
          intro f hf0
          rw [Fin.sum_univ_add, Fin.sum_univ_add]
          have h2 : ∑ i : Fin (S.r + S.r), f (Fin.castAdd S.r (Fin.natAdd (Fintype.card pf.pres.ιP) i)) = 0 :=
            Finset.sum_eq_zero fun i _ => hf0 _ (by simp)
          have h3 : ∑ i : Fin S.r, f (Fin.natAdd S.k_tot i) = 0 :=
            Finset.sum_eq_zero fun i _ => hf0 _ (Nat.not_lt.mpr
              ((Nat.le_add_right (Fintype.card pf.pres.ιP) (S.r + S.r)).trans (Nat.le_add_right S.k_tot i.val)))
          rw [h2, h3, add_zero, add_zero]
        rw [hi_split _ (fun i hnot => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          rw [dite_eq_right hnot, mul_zero])]
        refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => ?_
        have hlt : (Fin.castAdd S.r (Fin.castAdd (S.r + S.r) i₀)).val < Fintype.card pf.pres.ιP := i₀.isLt
        rw [dite_eq_left hlt]
        have hfi : (⟨(Fin.castAdd S.r (Fin.castAdd (S.r + S.r) i₀)).val, hlt⟩ : Fin (Fintype.card pf.pres.ιP)) = i₀ :=
          Fin.ext rfl
        rw [hfi]
      rw [hsplit]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [mass]
      rw [← Equiv.sum_comp eP.symm, cs.hdenom_eq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₀ _ => by ring
  rwa [hsum_cost_p] at haff_p_sum

set_option maxHeartbeats 600000 in
/-- **Master `prior_le` theorem (`calibrated_prior_le`, `eq:D5prior`):**
at large `G`, proves the weighted sum over `v ∈ S.V_0` of the `L_star`-averaged prior bracket
`cy_raw v l - wy_raw v l` is at least `leaf + mass * logP - err_prior`! -/
theorem calibrated_prior_le (S : FrameGraphSetup pf a A)
    {slack G δ_bg : ℝ} (hG_ge1 : 1 ≤ G) (_hδ_nn : 0 ≤ δ_bg)
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    (a_X : Test (EM spec.base pf.M) cs.A_X) (ha_X_taps : a_X.Taps)
    (ha_X_close : ∀ s : ℝ, 0 ≤ s → (cs.bg_X s).Close (a_X.scale s) (s * δ_bg))
    (a_Z : Test (EM spec.base pf.M) cs.A_Z) (ha_Z_taps : a_Z.Taps)
    (ha_Z_close : ∀ s : ℝ, 0 ≤ s → (cs.bg_Z s).Close (a_Z.scale s) (s * δ_bg))
    (hsM_le_sP : (3 : ℝ) ^ (dyadicGateTree pf.pres.D).height * (G ^ 60) / cs.T_M ≤ G ^ 60 / cs.T_P)
    (hsP_le1 : G ^ 60 / cs.T_P ≤ 1)
    (hstab_leaf : ∀ v ∈ S.V_0, ∀ (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) (m : Fin (S.K_p v)),
      @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
        (reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.dLeafNat i g j l) m).slot
        (fun a => ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.dLeafNat i g j l) m).order a : ℝ)) <
      ((S.D_k v m).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l)).lo *
        ((3 : ℝ) ^ (dyadicGateTree pf.pres.D).height * G ^ 60))
    (hstab_pkt : ∀ v ∈ S.V_0, ∀ (l : Fin cs.L_star) (j : pf.pres.ιP) (m : Fin (S.K_p v)),
      @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
        (reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).slot
        (fun a => ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).order a : ℝ)) +
      (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) *
        ∑ a : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
          ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).order a : ℝ) *
            ((v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).slot a).1)⁻¹ <
      (S.D_k v m).lo * G ^ 60) :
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
    let Y_mix (v : FinPlace (EM spec.base pf.M)) (l : Fin cs.L_star) : Test (EM spec.base pf.M) (cs.A_X.prod cs.A_Z) :=
      a_X.pull Env.local_fst + a_Z.pull Env.local_snd +
        (cs.T_base_X l.val).pull Env.local_fst + (cs.T_base_Z l.val).pull Env.local_snd + T_row_mixed v
    let cy_raw (v : FinPlace (EM spec.base pf.M)) (l : Fin cs.L_star) : ℝ :=
      (S.J_sys.sys.C.cost (Y_mix v l) - S.J_sys.sys.C.cost (a_X.pull Env.local_fst + a_Z.pull Env.local_snd)) / cs.denom
    let wy_raw (v : FinPlace (EM spec.base pf.M)) (l : Fin cs.L_star) : ℝ :=
      ((S.J_sys.sys.W v cs.κ₀).cost (Y_mix v l) -
        (S.J_sys.sys.W v cs.κ₀).cost (a_X.pull Env.local_fst + a_Z.pull Env.local_snd)) / cs.denom
    let leaf : ℝ := ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
      C_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l
    let mass : ℝ := ∑ j : pf.pres.ιP, pf.X.R_pkt j
    let logP : ℝ := 𝔼 l : Fin cs.L_star, Real.log (cs.P_mod l.val : ℝ)
    let H_ent_mix : ℝ := cs.H_norm + Real.log (2 * ((S.k_tot + S.r : ℕ) : ℝ) * S.M_max)
    let C_oth_mix : ℝ :=
      2 * (((S.k_tot + S.r : ℕ) : ℝ) * G ^ 10 * (S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * cs.H_norm)) +
      ((S.k_tot + S.r : ℕ) : ℝ) * (G ^ 10 + S.U) * (S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * H_ent_mix)
    let err_prior : ℝ :=
      (∑ v ∈ S.V_0, v.place.weight) * ((G ^ 60 / cs.T_P) * (2 * cs.err + 2 * δ_bg / cs.denom + C_oth_mix))
    leaf + mass * logP - err_prior ≤
      ∑ v ∈ S.V_0, v.place.weight * 𝔼 l : Fin cs.L_star, (cy_raw v l - wy_raw v l) := by
  intro xz_row hxz T_row_mixed Y_mix cy_raw wy_raw leaf mass logP H_ent_mix C_oth_mix err_prior
  let P := S.J_sys.sys
  let C_tree : ℝ := (3 : ℝ) ^ (dyadicGateTree pf.pres.D).height
  have hC_tree_pos : 0 < C_tree := by dsimp only [C_tree]; positivity
  let t_star : ℝ := G ^ 60
  have ht_star_pos : 0 < t_star := by dsimp only [t_star]; positivity
  let m_star : ℝ := C_tree * t_star
  have hm_star_pos : 0 < m_star := mul_pos hC_tree_pos ht_star_pos
  let s_P : ℝ := t_star / cs.T_P
  let s_M : ℝ := m_star / cs.T_M
  have hsP_pos : 0 < s_P := div_pos ht_star_pos cs.hT_P_pos
  have hsM_pos : 0 < s_M := div_pos hm_star_pos cs.hT_M_pos
  have hsM_le : s_M ≤ s_P := hsM_le_sP
  have hsP_le1' : s_P ≤ 1 := hsP_le1
  have hsM_TM : s_M * cs.T_M = m_star := div_mul_cancel₀ _ cs.hT_M_pos.ne'
  have hsP_TP : s_P * cs.T_P = t_star := div_mul_cancel₀ _ cs.hT_P_pos.ne'
  have h1_sub_sM : 0 ≤ 1 - s_M / s_P := sub_nonneg.mpr ((div_le_one hsP_pos).mpr hsM_le)
  have hkr_pos : 0 < S.k_tot + S.r := by
    have : 0 < frameRank pf := by unfold frameRank; omega
    dsimp only [FrameGraphSetup.k_tot, FrameGraphSetup.r]; omega
  -- Universal cold-cost bound on `T_other v = T_basal_X.pull fst + T_basal_Z.pull snd + T_row_mixed v`
  have hT_other_bd : ∀ v ∈ S.V_0,
      P.C.cost (cs.T_basal_X.pull Env.local_fst + cs.T_basal_Z.pull Env.local_snd + T_row_mixed v) / cs.denom ≤
        C_oth_mix := fun v hv => by
    have hX : P.C.cost (cs.T_basal_X.pull (Env.local_fst (B := cs.A_Z))) / cs.denom ≤
        ((S.k_tot + S.r : ℕ) : ℝ) * G ^ 10 * (S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * cs.H_norm) := by
      have hfst : P.C.cost (cs.T_basal_X.pull (Env.local_fst (B := cs.A_Z))) = P.C.cost cs.T_basal_X := by
        simpa only [map_zero, P.C_transfer.cost_zero, add_zero] using
          P.C_transfer.cost_prod cs.T_basal_X (0 : Test (EM spec.base pf.M) cs.A_Z)
      rw [hfst, cs.hT_basal_X_eq]
      exact S.exact_taps_cold_cost_le cs.I₀ cs.x_prime cs.hx_prime_typed (fun _ α => cs.d_α α)
        (by positivity) cs.hH_norm_nn (fun _ α => cs.hd_α_nn α) (fun _ α => cs.hd_α_upper α)
        cs.hx_prime_norm cs.hdenom_eq cs.hdenom_pos
    have hZ : P.C.cost (cs.T_basal_Z.pull (Env.local_snd (A := cs.A_X))) / cs.denom ≤
        ((S.k_tot + S.r : ℕ) : ℝ) * G ^ 10 * (S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * cs.H_norm) := by
      have hsnd : P.C.cost (cs.T_basal_Z.pull (Env.local_snd (A := cs.A_X))) = P.C.cost cs.T_basal_Z := by
        simpa only [map_zero, P.C_transfer.cost_zero, zero_add] using
          P.C_transfer.cost_prod (0 : Test (EM spec.base pf.M) cs.A_X) cs.T_basal_Z
      rw [hsnd, cs.hT_basal_Z_eq]
      exact S.exact_taps_cold_cost_le cs.I₀ cs.z_prime cs.hz_prime_typed (fun _ α => cs.d_α α)
        (by positivity) cs.hH_norm_nn (fun _ α => cs.hd_α_nn α) (fun _ α => cs.hd_α_upper α)
        cs.hz_prime_norm cs.hdenom_eq cs.hdenom_pos
    have hH_ent_nn : 0 ≤ H_ent_mix := by
      have hge1 : 1 ≤ 2 * ((S.k_tot + S.r : ℕ) : ℝ) * S.M_max := by
        have h1 : (1 : ℝ) ≤ ((S.k_tot + S.r : ℕ) : ℝ) := by exact_mod_cast hkr_pos
        nlinarith [S.hM_max_ge]
      exact add_nonneg cs.hH_norm_nn (Real.log_nonneg hge1)
    have hM : P.C.cost (T_row_mixed v) / cs.denom ≤
        ((S.k_tot + S.r : ℕ) : ℝ) * (G ^ 10 + S.U) *
          (S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * H_ent_mix) := by
      refine S.exact_taps_cold_cost_le cs.I₀ (xz_row v) (hxz v) (fun i α => cs.d_α α + S.h_flag v i)
        (add_nonneg (by positivity) S.hU_pos.le) hH_ent_nn
        (fun i α => add_nonneg (cs.hd_α_nn α) ((S.h_flag_spec hv).2.2 i))
        (fun i α => add_le_add (cs.hd_α_upper α) ((S.h_flag_spec hv).1 i))
        (fun i α d w ρ => ?_) cs.hdenom_eq cs.hdenom_pos
      have hxz_bd : ∀ j : Fin (S.k_tot + S.r),
          ‖ρ (((cs.x_prime j α d w.1 + cs.z_prime j α d w.2 : 𝓞 (EM spec.base pf.M)) : EM spec.base pf.M))‖ ≤
            2 * Real.exp cs.H_norm := fun j => by
        push_cast; rw [map_add]
        calc ‖ρ (cs.x_prime j α d w.1 : EM spec.base pf.M) + ρ (cs.z_prime j α d w.2 : EM spec.base pf.M)‖
            ≤ ‖ρ (cs.x_prime j α d w.1 : EM spec.base pf.M)‖ + ‖ρ (cs.z_prime j α d w.2 : EM spec.base pf.M)‖ := norm_add_le _ _
          _ ≤ Real.exp cs.H_norm + Real.exp cs.H_norm :=
              add_le_add (cs.hx_prime_norm j α d w.1 ρ) (cs.hz_prime_norm j α d w.2 ρ)
          _ = 2 * Real.exp cs.H_norm := by ring
      have hnm := norm_mat_vec_le hkr_pos (frameMFlag pf S.L_pkt A v)
        (fun j => cs.x_prime j α d w.1 + cs.z_prime j α d w.2) ρ
        (le_trans zero_le_one S.hM_max_ge) (by positivity)
        (S.hM_max_bound v ρ) hxz_bd i
      have hexp : Real.exp H_ent_mix = 2 * ((S.k_tot + S.r : ℕ) : ℝ) * S.M_max * Real.exp cs.H_norm := by
        dsimp only [H_ent_mix]
        rw [Real.exp_add, Real.exp_log (by
          have : (0 : ℝ) < ((S.k_tot + S.r : ℕ) : ℝ) := Nat.cast_pos.mpr hkr_pos
          have : (0 : ℝ) < S.M_max := lt_of_lt_of_le zero_lt_one S.hM_max_ge
          positivity)]
        ring
      rw [hexp]; linarith
    have hsub1 := P.C_add_le (cs.T_basal_X.pull Env.local_fst + cs.T_basal_Z.pull Env.local_snd) (T_row_mixed v)
    have hsub2 := P.C_add_le (cs.T_basal_X.pull Env.local_fst) (cs.T_basal_Z.pull Env.local_snd)
    have hdiv := div_le_div_of_nonneg_right (show P.C.cost (cs.T_basal_X.pull Env.local_fst + cs.T_basal_Z.pull Env.local_snd + T_row_mixed v) ≤
      P.C.cost (cs.T_basal_X.pull Env.local_fst) + P.C.cost (cs.T_basal_Z.pull Env.local_snd) + P.C.cost (T_row_mixed v) by linarith) cs.hdenom_pos.le
    rw [add_div, add_div] at hdiv
    linarith
  -- Per-place, per-`l` prior saving inequality!
  let leaf_v (v : FinPlace (EM spec.base pf.M)) : ℝ :=
    ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
      (C_local_inner pf.F_data v.resPrime.val (placeIdxOf pf v)
        (fun g u => (pf.pres.d_leaf j l g u : ℂ))
        (fun g u => (pf.pres.d_leaf j l g u : ℂ))).re / pf.pres.D.leafShare l
  have hper_vl : ∀ v ∈ S.V_0, ∀ l : Fin cs.L_star,
      leaf_v v + (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) * mass -
        s_P * (2 * cs.err + 2 * δ_bg / cs.denom + C_oth_mix) ≤
      cy_raw v l - wy_raw v l := fun v hv l => by
    let T_bg : Test (EM spec.base pf.M) (cs.A_X.prod cs.A_Z) := a_X.pull Env.local_fst + a_Z.pull Env.local_snd
    let T_marks : Test (EM spec.base pf.M) (cs.A_X.prod cs.A_Z) :=
      cs.T_marks_X.pull Env.local_fst + cs.T_marks_Z.pull Env.local_snd
    let T_pref : Test (EM spec.base pf.M) (cs.A_X.prod cs.A_Z) :=
      (cs.T_pref_X l.val).pull Env.local_fst + (cs.T_pref_Z l.val).pull Env.local_snd
    let T_other : Test (EM spec.base pf.M) (cs.A_X.prod cs.A_Z) :=
      cs.T_basal_X.pull Env.local_fst + cs.T_basal_Z.pull Env.local_snd + T_row_mixed v
    have hT_bg_taps : T_bg.Taps := by
      dsimp only [T_bg, Test.Taps]
      rw [Test.all_add]
      exact ⟨test_pull_taps Env.local_fst ha_X_taps, test_pull_taps Env.local_snd ha_Z_taps⟩
    have hT_other_pure : T_other.Pure := by
      have hmix_taps : (T_row_mixed v).Taps := by
        dsimp only [T_row_mixed, Test.Taps]
        simp only [Test.all_sum, Test.all_tap, implies_true]
      dsimp only [T_other]
      rw [Test.Pure, Test.all_add, Test.all_add]
      exact ⟨⟨(test_pull_taps Env.local_fst (T_basal_X_taps cs)).pure,
        (test_pull_taps Env.local_snd (T_basal_Z_taps cs)).pure⟩, hmix_taps.pure⟩
    have hT_pref_pure : T_pref.Pure := by
      dsimp only [T_pref]
      rw [Test.Pure, Test.all_add]
      exact ⟨(test_pull_taps Env.local_fst (T_pref_X_taps cs l.val)).pure,
        (test_pull_taps Env.local_snd (T_pref_Z_taps cs l.val)).pure⟩
    have hY_eq : Y_mix v l = T_bg + T_marks + T_pref + T_other := by
      dsimp only [Y_mix, T_bg, T_marks, T_pref, T_other]
      rw [cs.hT_base_X_eq l.val, cs.hT_base_Z_eq l.val]
      simp only [map_add]
      exact add_rearrange_9 _ _ _ _ _ _ _ _ _
    have hW_bg_eq : (P.W v cs.κ₀).cost T_bg = P.C.cost T_bg := P.taps v cs.hκ₀_pos hT_bg_taps
    have hdiff_eq : cy_raw v l - wy_raw v l = (P.C.cost (Y_mix v l) - (P.W v cs.κ₀).cost (Y_mix v l)) / cs.denom := by
      dsimp only [cy_raw, wy_raw]
      rw [hW_bg_eq]; ring
    rw [hdiff_eq, hY_eq]
    have hrec := recession_reduced_incremental P v cs.hκ₀_pos T_bg T_marks T_pref T_other
      hT_bg_taps.pure hT_other_pure s_P s_M s_P hsP_pos hsP_le1'
    dsimp only at hrec
    -- Step 1: Lower bound `P.C.cost Y - P.C.cost T_bg` via `cost_prod` + `prior_sat_X` + `prior_sat_Z`!
    have hC_low :
        (2 * cs.cap_old_marks + cs.cap_curr_marks) +
          2 * cs.denom * (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
            Real.log (cs.P_mod l.val : ℝ) * cs.T_P) -
          cs.denom * (2 * cs.err + 2 * δ_bg / cs.denom) ≤
        P.C.cost (T_bg + T_marks + T_pref + T_other) - P.C.cost T_bg := by
      have hmono : P.C.cost (T_bg + T_marks + T_pref) ≤ P.C.cost (T_bg + T_marks + T_pref + T_other) :=
        cold_cost_mono P fun L => by
          simp only [Test.read_add]
          exact sup_le (sup_le (le_sup_of_le_left (le_sup_of_le_left le_sup_left))
            (le_sup_of_le_left (le_sup_of_le_left le_sup_right)))
            (le_sup_of_le_left le_sup_right)
      have hprod_eq : T_bg + T_marks + T_pref =
          (cs.T_marks_X + cs.T_pref_X l.val + a_X).pull Env.local_fst +
            (cs.T_marks_Z + cs.T_pref_Z l.val + a_Z).pull Env.local_snd := by
        dsimp only [T_bg, T_marks, T_pref]; simp only [map_add]
        exact add_rearrange_6a _ _ _ _ _ _
      have hC_prod : P.C.cost (T_bg + T_marks + T_pref) =
          P.C.cost (cs.T_marks_X + cs.T_pref_X l.val + a_X) +
            P.C.cost (cs.T_marks_Z + cs.T_pref_Z l.val + a_Z) := by
        rw [hprod_eq]; exact P.C_transfer.cost_prod _ _
      have hbg_prod : P.C.cost T_bg = P.C.cost a_X + P.C.cost a_Z := P.C_transfer.cost_prod a_X a_Z
      have hclX := abs_le.mp (Background.net_close P.C_transfer
        (by simpa only [one_mul, Test.scale_one] using ha_X_close 1 zero_le_one)
        (cs.T_marks_X + cs.T_pref_X l.val))
      have hclZ := abs_le.mp (Background.net_close P.C_transfer
        (by simpa only [one_mul, Test.scale_one] using ha_Z_close 1 zero_le_one)
        (cs.T_marks_Z + cs.T_pref_Z l.val))
      have hsatX := abs_le.mp (cs.prior_sat_X l.val (Nat.lt_add_right S.a_max l.isLt))
      have hsatZ := abs_le.mp (cs.prior_sat_Z l.val (Nat.lt_add_right S.a_max l.isLt))
      have hne : cs.denom ≠ 0 := cs.hdenom_pos.ne'
      have hsatX' : cs.cap_old_marks + cs.cap_curr_marks +
          cs.denom * (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
            Real.log (cs.P_mod l.val : ℝ) * cs.T_P) - cs.denom * cs.err ≤
          (cs.bg_X 1).net P.C (cs.T_marks_X + cs.T_pref_X l.val) := by
        have h1 : (cs.cap_old_marks + cs.cap_curr_marks) / cs.denom +
            ((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
              Real.log (cs.P_mod l.val : ℝ) * cs.T_P - cs.err ≤
            (cs.bg_X 1).net P.C (cs.T_marks_X + cs.T_pref_X l.val) / cs.denom := by linarith [hsatX.1]
        have h2 := mul_le_mul_of_nonneg_left h1 cs.hdenom_pos.le
        have hL_eq : cs.denom * ((cs.cap_old_marks + cs.cap_curr_marks) / cs.denom +
            ((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
              Real.log (cs.P_mod l.val : ℝ) * cs.T_P - cs.err) =
            cs.cap_old_marks + cs.cap_curr_marks +
              cs.denom * (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
                Real.log (cs.P_mod l.val : ℝ) * cs.T_P) - cs.denom * cs.err := by
          field_simp [hne]
        have hR_eq : cs.denom * ((cs.bg_X 1).net P.C (cs.T_marks_X + cs.T_pref_X l.val) / cs.denom) =
            (cs.bg_X 1).net P.C (cs.T_marks_X + cs.T_pref_X l.val) := mul_div_cancel₀ _ hne
        linarith
      have hsatZ' : cs.cap_old_marks +
          cs.denom * (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
            Real.log (cs.P_mod l.val : ℝ) * cs.T_P) - cs.denom * cs.err ≤
          (cs.bg_Z 1).net P.C (cs.T_marks_Z + cs.T_pref_Z l.val) := by
        have h1 : cs.cap_old_marks / cs.denom +
            ((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
              Real.log (cs.P_mod l.val : ℝ) * cs.T_P - cs.err ≤
            (cs.bg_Z 1).net P.C (cs.T_marks_Z + cs.T_pref_Z l.val) / cs.denom := by linarith [hsatZ.1]
        have h2 := mul_le_mul_of_nonneg_left h1 cs.hdenom_pos.le
        have hL_eq : cs.denom * (cs.cap_old_marks / cs.denom +
            ((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
              Real.log (cs.P_mod l.val : ℝ) * cs.T_P - cs.err) =
            cs.cap_old_marks +
              cs.denom * (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
                Real.log (cs.P_mod l.val : ℝ) * cs.T_P) - cs.denom * cs.err := by
          field_simp [hne]
        have hR_eq : cs.denom * ((cs.bg_Z 1).net P.C (cs.T_marks_Z + cs.T_pref_Z l.val) / cs.denom) =
            (cs.bg_Z 1).net P.C (cs.T_marks_Z + cs.T_pref_Z l.val) := mul_div_cancel₀ _ hne
        linarith
      have hδ_mul : cs.denom * (2 * δ_bg / cs.denom) = 2 * δ_bg := by field_simp [hne]
      linarith
    -- Step 2: Upper bound `P.C.cost Y_rem` (`T_pref.scale (1 - s_P / s_P) = T_pref.scale 0` vanishes!)
    have hYrem_up :
        P.C.cost (T_marks.scale (1 - s_M / s_P) + T_pref.scale (1 - s_P / s_P) + T_other) ≤
          (1 - s_M / s_P) * (2 * cs.cap_old_marks + cs.cap_curr_marks) + cs.denom * C_oth_mix := by
      have hpref0 : P.C.cost (T_marks.scale (1 - s_M / s_P) + T_pref.scale (1 - s_P / s_P) + T_other) =
          P.C.cost (T_marks.scale (1 - s_M / s_P) + T_other) := by
        rw [div_self hsP_pos.ne', sub_self]
        exact P.C_transfer.cost_congr fun L => by
          rw [Test.read_add, Test.read_add, hT_pref_pure.read_scale_zero, sup_bot_eq, ← Test.read_add]
      rw [hpref0]
      have hmarks_up : P.C.cost (T_marks.scale (1 - s_M / s_P)) ≤
          (1 - s_M / s_P) * (2 * cs.cap_old_marks + cs.cap_curr_marks) := by
        dsimp only [T_marks]
        rw [test_scale_add, ← Test.pull_scale, ← Test.pull_scale, P.C_transfer.cost_prod]
        have hX_up : P.C.cost (cs.T_marks_X.scale (1 - s_M / s_P)) ≤
            (1 - s_M / s_P) * (cs.cap_old_marks + cs.cap_curr_marks) := by
          rw [cs.hT_marks_X_eq, test_scale_add]
          have h1 := P.C_add_le (cs.T_old_marks_X.scale (1 - s_M / s_P)) (cs.T_curr_marks_X.scale (1 - s_M / s_P))
          linarith [h1, cost_T_old_marks_X_scale_le cs h1_sub_sM, cost_T_curr_marks_X_scale_le cs h1_sub_sM]
        have hZ_up : P.C.cost (cs.T_marks_Z.scale (1 - s_M / s_P)) ≤
            (1 - s_M / s_P) * cs.cap_old_marks := cost_T_marks_Z_scale_le cs h1_sub_sM
        linarith
      have hoth_up : P.C.cost T_other ≤ cs.denom * C_oth_mix :=
        ((div_le_iff₀ cs.hdenom_pos).mp (hT_other_bd v hv)).trans_eq (mul_comm _ _)
      linarith [P.C_add_le (T_marks.scale (1 - s_M / s_P)) T_other, hmarks_up, hoth_up]
    -- Step 3: Upper bound `(P.W v cs.κ₀).cost Y_red - s_P * P.C.cost T_bg` via product split!
    let Y_red_X : Test (EM spec.base pf.M) cs.A_X :=
      a_X.scale s_P + cs.T_marks_X.scale s_M + (cs.T_pref_X l.val).scale s_P
    let Y_red_Z : Test (EM spec.base pf.M) cs.A_Z :=
      a_Z.scale s_P + cs.T_marks_Z.scale s_M + (cs.T_pref_Z l.val).scale s_P
    have hYred_prod : T_bg.scale s_P + T_marks.scale s_M + T_pref.scale s_P =
        Y_red_X.pull Env.local_fst + Y_red_Z.pull Env.local_snd := by
      dsimp only [T_bg, T_marks, T_pref, Y_red_X, Y_red_Z]
      simp only [map_add, Test.pull_scale]
      exact add_rearrange_6b _ _ _ _ _ _
    -- Substep 3Z: Bound `Y_red_Z` via `warm_cost_add_cold_le`!
    have hZ_red : (P.W v cs.κ₀).cost Y_red_Z - s_P * P.C.cost a_Z ≤
        s_M * cs.cap_old_marks +
          cs.denom * (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
            Real.log (cs.P_mod l.val : ℝ) * (s_P * cs.T_P)) := by
      dsimp only [Y_red_Z]
      have hprefZ_pure : ((cs.T_pref_Z l.val).scale s_P).Pure := by
        rw [Test.Pure, Test.all_scale]; exact (T_pref_Z_taps cs l.val).pure
      have hmarksZ_pure : (cs.T_marks_Z.scale s_M).Pure := by
        rw [Test.Pure, Test.all_scale]; exact T_marks_Z_pure cs
      have h1 := warm_cost_add_cold_le P v cs.hκ₀_pos (a_Z.scale s_P + cs.T_marks_Z.scale s_M)
        ((cs.T_pref_Z l.val).scale s_P) hprefZ_pure
      have h2 := warm_cost_add_cold_le P v cs.hκ₀_pos (a_Z.scale s_P)
        (cs.T_marks_Z.scale s_M) hmarksZ_pure
      have h3 : (P.W v cs.κ₀).cost (a_Z.scale s_P) = s_P * P.C.cost a_Z := by
        have ht : (a_Z.scale s_P).Taps := by rw [Test.Taps, Test.all_scale]; exact ha_Z_taps
        rw [P.taps v cs.hκ₀_pos ht, P.C_scale_nonneg hsP_pos.le]
      have h4 : P.C.cost (cs.T_marks_Z.scale s_M) ≤ s_M * cs.cap_old_marks :=
        cost_T_marks_Z_scale_le cs hsM_pos.le
      have h5 : P.C.cost ((cs.T_pref_Z l.val).scale s_P) ≤
          cs.denom * (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
            Real.log (cs.P_mod l.val : ℝ) * (s_P * cs.T_P)) :=
        cost_T_pref_Z_scale_le cs l.val hsP_pos.le
      linarith
    -- Substep 3X: Bound `Y_red_X` using `prior_leaf_markers_afford` + `prior_prefix_over_J_afford`!
    have hX_red : (P.W v cs.κ₀).cost Y_red_X - s_P * P.C.cost a_X ≤
        s_M * (cs.cap_old_marks + cs.cap_curr_marks) +
          cs.denom * (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
            Real.log (cs.P_mod l.val : ℝ) * (s_P * cs.T_P)) -
          cs.denom * (leaf_v v + (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) * mass) := by
      have hsplit_X : Y_red_X =
          (a_X.scale s_P + (cs.T_curr_marks_X.scale s_M + (cs.T_pref_X l.val).scale s_P)) +
            cs.T_old_marks_X.scale s_M := by
        dsimp only [Y_red_X]; rw [cs.hT_marks_X_eq, map_add (Test.scale s_M)]
        exact add_rearrange_4 _ _ _ _
      rw [hsplit_X]
      have holdX_pure : (cs.T_old_marks_X.scale s_M).Pure := by
        rw [Test.Pure, Test.all_scale]
        have h := T_marks_X_pure cs
        rw [cs.hT_marks_X_eq, Test.Pure, Test.all_add] at h
        exact h.1
      have hsub_X := warm_cost_add_cold_le P v cs.hκ₀_pos
        (a_X.scale s_P + (cs.T_curr_marks_X.scale s_M + (cs.T_pref_X l.val).scale s_P))
        (cs.T_old_marks_X.scale s_M) holdX_pure
      have hold_X : P.C.cost (cs.T_old_marks_X.scale s_M) ≤ s_M * cs.cap_old_marks :=
        cost_T_old_marks_X_scale_le cs hsM_pos.le
      have haX_s : (P.W v cs.κ₀).cost (a_X.scale s_P) = s_P * P.C.cost a_X := by
        have ht : (a_X.scale s_P).Taps := by rw [Test.Taps, Test.all_scale]; exact ha_X_taps
        rw [P.taps v cs.hκ₀_pos ht, P.C_scale_nonneg hsP_pos.le]
      -- Bound `(P.W v cs.κ₀).cost (a_X.scale s_P + (T_curr.scale s_M + T_pref.scale s_P))` over `a_X.scale s_P`!
      have hover_X :
          (P.W v cs.κ₀).cost (a_X.scale s_P + (cs.T_curr_marks_X.scale s_M + (cs.T_pref_X l.val).scale s_P)) ≤
            (P.W v cs.κ₀).cost (a_X.scale s_P) +
              (s_M * cs.cap_curr_marks - cs.denom * leaf_v v +
                (cs.denom * (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
                  Real.log (cs.P_mod l.val : ℝ) * t_star) -
                  cs.denom * ((valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) * mass))) := by
        refine cost_le_of_afford_over P cs.hκ₀_pos (a_X.scale s_P)
          (cs.T_curr_marks_X.scale s_M + (cs.T_pref_X l.val).scale s_P) fun L => ?_
        rw [Test.read_add]
        obtain ⟨b, hle_H_leaf, hle_H_pkt, hprec_leaf, hprec_pkt⟩ :=
          prior_exists_budget S v ht_star_pos hm_star_pos
        have haff_curr : Afford ((cs.T_curr_marks_X.scale s_M).read L) ((a_X.scale s_P).read L)
            (s_M * cs.cap_curr_marks - cs.denom * leaf_v v) :=
          (prior_curr_marks_afford_bot S cs v L b hm_star_pos hsM_TM hle_H_leaf hprec_leaf
            (hstab_leaf v hv)).mono le_rfl bot_le
        have haff_pref := prior_prefix_afford_over S cs a_X ha_X_close v l L b
          ht_star_pos hsP_pos hsM_pos hsM_TM hsP_TP rfl
          hle_H_pkt hprec_pkt (hstab_pkt v hv l)
        have hstep1 := haff_curr.attach
        have hstep2 := (haff_pref.mono le_rfl (le_of_eq (sup_comm _ _))).attach
        have htr := hstep2.trans hstep1
        rw [add_comm]
        exact htr.mono (sup_le (le_sup_of_le_right le_sup_left) le_sup_left) le_rfl
      rw [hsP_TP]
      linarith [hsub_X, hold_X, haX_s, hover_X]
    -- Combine `hrec`, `hC_low`, `hYrem_up`, `hZ_red`, `hX_red`!
    have hW_red_tot :
        (P.W v cs.κ₀).cost (T_bg.scale s_P + T_marks.scale s_M + T_pref.scale s_P) - s_P * P.C.cost T_bg ≤
        s_M * (2 * cs.cap_old_marks + cs.cap_curr_marks) +
          2 * cs.denom * (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
            Real.log (cs.P_mod l.val : ℝ) * (s_P * cs.T_P)) -
          cs.denom * (leaf_v v + (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) * mass) := by
      rw [hYred_prod, (P.W_transfer v cs.hκ₀_pos).cost_prod,
        show P.C.cost T_bg = P.C.cost a_X + P.C.cost a_Z from P.C_transfer.cost_prod a_X a_Z]
      linarith [hX_red, hZ_red]
    have hs_cancel : s_P * (1 - s_M / s_P) = s_P - s_M := by
      have hne : s_P ≠ 0 := hsP_pos.ne'
      field_simp [hne]
    have hcomb_num :
        cs.denom * (leaf_v v + (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) * mass) -
          s_P * (cs.denom * (2 * cs.err + 2 * δ_bg / cs.denom + C_oth_mix)) ≤
        P.C.cost (T_bg + T_marks + T_pref + T_other) -
          (P.W v cs.κ₀).cost (T_bg + T_marks + T_pref + T_other) := by
      have h1 := mul_le_mul_of_nonneg_left (sub_le_sub hC_low hYrem_up) hsP_pos.le
      have hmul1 : s_P * ((2 * cs.cap_old_marks + cs.cap_curr_marks) -
          (1 - s_M / s_P) * (2 * cs.cap_old_marks + cs.cap_curr_marks)) =
          s_M * (2 * cs.cap_old_marks + cs.cap_curr_marks) := by
        have hne : s_P ≠ 0 := hsP_pos.ne'
        field_simp [hne]; ring
      have hmul2 : s_P * (2 * cs.denom * (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
            Real.log (cs.P_mod l.val : ℝ) * cs.T_P)) =
          2 * cs.denom * (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
            Real.log (cs.P_mod l.val : ℝ) * (s_P * cs.T_P)) := by ring
      linarith [hrec, h1, hW_red_tot, hmul1, hmul2]
    have hdiv := div_le_div_of_nonneg_right hcomb_num cs.hdenom_pos.le
    have hLHS_eq :
        (cs.denom * (leaf_v v + (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) * mass) -
          s_P * (cs.denom * (2 * cs.err + 2 * δ_bg / cs.denom + C_oth_mix))) / cs.denom =
        leaf_v v + (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) * mass -
          s_P * (2 * cs.err + 2 * δ_bg / cs.denom + C_oth_mix) := by
      field_simp [cs.hdenom_pos.ne']
    rwa [hLHS_eq] at hdiv
  -- Average over `l : Fin cs.L_star` and sum weighted by `v.place.weight` over `v ∈ S.V_0`!
  have hsum_v :
      (∑ v ∈ S.V_0, v.place.weight * leaf_v v) +
        (𝔼 l : Fin cs.L_star, ∑ v ∈ S.V_0, v.place.weight *
          ((valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) * mass)) -
        err_prior ≤
      ∑ v ∈ S.V_0, v.place.weight * 𝔼 l : Fin cs.L_star, (cy_raw v l - wy_raw v l) := by
    have havg : ∀ v ∈ S.V_0,
        leaf_v v + (𝔼 l : Fin cs.L_star, (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) * mass) -
          s_P * (2 * cs.err + 2 * δ_bg / cs.denom + C_oth_mix) ≤
        𝔼 l : Fin cs.L_star, (cy_raw v l - wy_raw v l) := fun v hv => by
      have hle := Finset.expect_le_expect (s := Finset.univ) fun l _ => hper_vl v hv l
      rwa [Finset.expect_sub_distrib, Finset.expect_add_distrib,
        Finset.expect_const Finset.univ_nonempty, Finset.expect_const Finset.univ_nonempty] at hle
    have hsum := Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (havg v hv) v.place.weight_pos.le
    refine le_trans (le_of_eq ?_) hsum
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.mul_expect]
    rw [← Finset.expect_sum_comm]
    dsimp only [err_prior, s_P, t_star]
    ring
  -- Global identity 1: `∑ v ∈ S.V_0, v.place.weight * leaf_v v = leaf`!
  have hleaf_glob : ∑ v ∈ S.V_0, v.place.weight * leaf_v v = leaf := by
    dsimp only [leaf_v, leaf]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l_f _ => ?_
    have hstep : ∀ v ∈ S.V_0,
        v.place.weight * ((C_local_inner pf.F_data v.resPrime.val (placeIdxOf pf v)
          (fun g u => (pf.pres.d_leaf j l_f g u : ℂ))
          (fun g u => (pf.pres.d_leaf j l_f g u : ℂ))).re / pf.pres.D.leafShare l_f) =
        v.place.weight * (∑ m : Fin (S.K_p v), ((S.D_k v m).scale (pf.pres.D.leafShare l_f) (pf.pres.D.leafShare_pos l_f)).width *
          @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
            (reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.dLeafNat i g j l_f) m).slot
            (fun a => ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.dLeafNat i g j l_f) m).order a : ℝ))) := fun v _ => by
      congr 1
      let _ : LinearOrder (Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ)) := S.instLO v
      have hloc := sum_width_pairContactSum_eq_C_local pf v S.fsp.part S.fsp.hu_min S.fsp.hbounds
        (S.D₀ v) (S.hD₀ v) (S.hD₀_le v) (S.D_k v) (S.pieceAt v) (S.hD_disj v) (S.hD_union v)
        (S.hgt_Smax v) (fun m s => by have h' := S.hpieceAt v m s; cases hEq : S.pieceAt v m s <;> (rw [hEq] at h'; exact h'))
        (pf.pres.d_leaf j l_f) (fun i g => S.fsp.dLeafNat i g j l_f)
        (fun i g u hu => S.fsp.hdLeaf_on i g j l_f u hu) (fun g u hu => S.fsp.hdLeaf_out g j l_f u hu)
      rw [← hloc, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => by rw [Band.width_scale, div_mul_eq_mul_div]
    rw [Finset.sum_congr rfl hstep]
    exact sum_placeWeight_leafContact_dilated_eq S.fsp S.S_0 S.hSP_sub S.hS0_ratio S.D₀ S.hD₀ S.hD₀_le
      S.K_p S.S_max S.D_k S.pieceAt S.hD_disj S.hD_union S.hgt_Smax
      (fun v m s => by have h' := S.hpieceAt v m s; cases hEq : S.pieceAt v m s <;> (rw [hEq] at h'; exact h'))
      S.instLO j l_f
  -- Global identity 2: `𝔼 l, ∑ v ∈ S.V_0, v.place.weight * (ν_v(P_mod l) * mass) = mass * logP`!
  have hpref_glob :
      (𝔼 l : Fin cs.L_star, ∑ v ∈ S.V_0, v.place.weight *
        ((valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) * mass)) = mass * logP := by
    have hper_l : ∀ l : Fin cs.L_star,
        (∑ v ∈ S.V_0, v.place.weight *
          ((valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) * mass)) =
        mass * Real.log (cs.P_mod l.val : ℝ) := fun l =>
      sum_placeWeight_prefix_R_pkt_eq pf S.S_0 (cs.hP_mod_pos l.val).ne' (cs.hP_mod_supp l.val)
    simp_rw [hper_l, ← Finset.mul_expect]
    rfl
  rw [hleaf_glob, hpref_glob] at hsum_v
  exact hsum_v

end PriorSavingsBridge

end TwoBand.Volume
