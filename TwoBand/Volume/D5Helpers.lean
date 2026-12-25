import OAI.NumberTheory.Beal.WindowPrice.Mix
import OAI.NumberTheory.Beal.ProbeCalculus.ResidueBound
import TwoBand.Volume.PortalBridge

/-!
# M3.9 · Product Formula for Natural Prefix Moduli, `lem:D5reduced`, and `P.C.cost` Tap/Window Bounds

Standalone helper module for Bridge 3B (`TwoBand.Volume.CalibratedGraphs`) containing:
1. **`sum_placeWeight_valDomainOC_nat_eq_log`**: exact product formula
   `∑ v ∈ V_set, v.place.weight * (valDomainOC v.resPrime).val (P : OC v.resPrime) = Real.log P`
   whenever `V_set = S_P.biUnion (fun p => pPlaces E p.val)` covers all prime factors of `P ≠ 0`.
2. **`recession_reduced_D5`**: exact `lem:D5reduced` rearrangement (`spectral-main.tex` L13158–13174)
   splitting `P.C.cost Y_rem` by subadditivity and homogeneity of `P.C.cost`.
3. **`cost_tap_exact_le`**, **`cost_tap_mod_le`**, **`cost_win_pure_le`**: universal `P.C.cost`
   upper bounds for single exact taps (via `Read.tap_ub`), modular taps (via `Probe.cap_modO`),
   and pure windows (via `Win.read_ub_bot`).
4. **`exists_log_ncard_ringOfIntegers_bound`**: `O_K(1 + [K : ℚ] * log B)` bound on
   `Real.log (Set.range f).ncard` for `f : X → 𝓞 K` with archimedean norm `≤ B` (`prop:B5`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Volume

open Real Filter NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.SpectralBound OAI.NumberTheory.Beal.Jets
open TwoBand.Jets
open scoped Classical BigOperators Matrix

/-! ## Section 1 · Product Formula for Natural Prefix Moduli -/

section PrefixProductFormula

variable {E : Type} [Field E] [NumberField E]

/-- `valDomainOC v.resPrime` of a nonzero natural number `P` equals `-Real.log (v.abv (P : E))`. -/
lemma valDomainOC_natCast_eq_neg_log_abv (v : FinPlace E) {P : ℕ} (hP : P ≠ 0) :
    (valDomainOC v.resPrime).val (P : OC v.resPrime) = -Real.log (v.abv (P : E)) := by
  have hP_ne : (P : ℂ_[v.resPrime]) ≠ 0 := Nat.cast_ne_zero.mpr hP
  have hne_oc : (P : OC v.resPrime) ≠ 0 := fun h0 =>
    hP_ne (by simpa using congrArg Subtype.val h0)
  have hnorm : ‖(P : ℂ_[v.resPrime])‖ = v.abv (P : E) := by
    have h := emb_norm v (1 : Gal(E/ℚ)) (P : E)
    simpa [map_natCast] using h
  have hcoe : ((P : OC v.resPrime) : ℂ_[v.resPrime]) = (P : ℂ_[v.resPrime]) := by simp
  simp only [valDomainOC, ite_eq_right hne_oc, hcoe, hnorm]

/-- If `v.resPrime.val` does not divide `P`, then `v.abv (P : E) = 1`. -/
lemma finPlace_abv_natCast_eq_one_of_not_dvd (v : FinPlace E) {P : ℕ}
    (hndvd : ¬ v.resPrime.val ∣ P) :
    v.abv (P : E) = 1 :=
  (v.abv_eq_one_iff (P : 𝓞 E)).mpr (fun hmem => hndvd ((v.natCast_mem P).mp hmem))

/-- **Product formula for natural prefix moduli (`spectral-main.tex` L13521):**
for `V_set = S_P.biUnion (fun p => pPlaces E p.val)` and `P ≠ 0` whose prime divisors all lie
in `S_P`, `∑ v ∈ V_set, v.place.weight * (valDomainOC v.resPrime).val (P : OC v.resPrime) = Real.log P`! -/
theorem sum_placeWeight_valDomainOC_nat_eq_log
    (S_P : Finset Nat.Primes) (V_set : Finset (FinPlace E))
    (hV_set : V_set = S_P.biUnion (fun p : Nat.Primes => pPlaces E p.val))
    {P : ℕ} (hP : P ≠ 0)
    (hP_supp : ∀ p : Nat.Primes, p.val ∣ P → p ∈ S_P) :
    ∑ v ∈ V_set, v.place.weight * (valDomainOC v.resPrime).val (P : OC v.resPrime) =
      Real.log (P : ℝ) := by
  have hP_E : (P : E) ≠ 0 := Nat.cast_ne_zero.mpr hP
  have hsupp_fin : Function.HasFiniteSupport
      (fun w : Place E => w.weight * Real.log (w.abv (P : E))) := by
    refine (Place.hasFiniteMulSupport hP_E).subset fun w hw => ?_
    simp only [Function.mem_support, ne_eq] at hw
    change w.abv (P : E) ≠ 1
    intro h1
    exact hw (by rw [h1, Real.log_one, mul_zero])
  have hpf := Place.product_formula (P : E)
  rw [Place.finsum_split hsupp_fin] at hpf
  have hinf : ∑ w : InfinitePlace E, (Place.inf w).weight * Real.log ((Place.inf w).abv (P : E)) =
      Real.log (P : ℝ) := by
    have hterm : ∀ w : InfinitePlace E, (Place.inf w).abv (P : E) = (P : ℝ) := fun w => by
      change w (P : E) = (P : ℝ)
      rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
    simp_rw [hterm, ← Finset.sum_mul, Place.sum_weight_inf E, one_mul]
  have hfin_supp : Function.support
      (fun v : FinPlace E => (Place.fin v).weight * Real.log ((Place.fin v).abv (P : E))) ⊆
      (V_set : Set (FinPlace E)) := by
    intro v hv
    simp only [Function.mem_support, ne_eq] at hv
    by_contra hnot
    have hndvd : ¬ v.resPrime.val ∣ P := fun hdvd => by
      have hp_mem : v.resPrime ∈ S_P := hP_supp v.resPrime hdvd
      apply hnot
      rw [hV_set]
      exact Finset.mem_biUnion.mpr ⟨v.resPrime, hp_mem, mem_pPlaces.mpr rfl⟩
    rw [Place.abv_fin, finPlace_abv_natCast_eq_one_of_not_dvd v hndvd, Real.log_one, mul_zero] at hv
    exact hv rfl
  rw [hinf, finsum_eq_sum_of_support_subset _ hfin_supp] at hpf
  have hsum_neg : ∑ v ∈ V_set, v.place.weight * (valDomainOC v.resPrime).val (P : OC v.resPrime) =
      -(∑ v ∈ V_set, (Place.fin v).weight * Real.log ((Place.fin v).abv (P : E))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Place.abv_fin, valDomainOC_natCast_eq_neg_log_abv v hP]
    change v.place.weight * -Real.log (v.abv (P : E)) = -(v.place.weight * Real.log (v.abv (P : E)))
    ring
  linarith

end PrefixProductFormula

/-! ## Section 2 · `lem:D5reduced` Rearrangement with Cold Cost Subadditivity -/

section ReducedDepthD5

variable {K : Type} [Field K] [NumberField K]

/-- **Exact `lem:D5reduced` rearrangement (`spectral-main.tex` L13154–13174):**
combines `recession_reduced_incremental` with subadditivity and homogeneity of `P.C.cost` so
the caller only needs to bound `P.C.cost T_marks ≤ A_marks`, `P.C.cost T_pref ≤ A_pref`,
`P.C.cost Y - P.C.cost T_bg ≥ A_marks + A_pref - err`, and `P.C.cost T_other ≤ B_other`! -/
theorem recession_reduced_D5 [Profiles] (P : WindowPrice.System K)
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (v : FinPlace K) {κ : ℝ} (hκ : 0 < κ)
    (T_bg T_marks T_pref T_other : Test K A)
    (hbg : T_bg.Pure) (hoth : T_other.Pure)
    {s s_M s_P : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hsMs : s_M ≤ s) (hsPs : s_P ≤ s) :
    let Y := T_bg + T_marks + T_pref + T_other
    let Y_red := T_bg.scale s + T_marks.scale s_M + T_pref.scale s_P
    s * ((P.C.cost Y - P.C.cost T_bg) - (P.C.cost T_marks + P.C.cost T_pref)) +
      (s_M * P.C.cost T_marks + s_P * P.C.cost T_pref -
        ((P.W v κ).cost Y_red - s * P.C.cost T_bg)) -
      s * P.C.cost T_other ≤
      P.C.cost Y - (P.W v κ).cost Y := by
  intro Y Y_red
  have hrec := recession_reduced_incremental P v hκ T_bg T_marks T_pref T_other hbg hoth
    s s_M s_P hs hs1
  have hrM_nn : 0 ≤ 1 - s_M / s := sub_nonneg.mpr ((div_le_one hs).mpr hsMs)
  have hrP_nn : 0 ≤ 1 - s_P / s := sub_nonneg.mpr ((div_le_one hs).mpr hsPs)
  have hrem_le :
      P.C.cost (T_marks.scale (1 - s_M / s) + T_pref.scale (1 - s_P / s) + T_other) ≤
      (1 - s_M / s) * P.C.cost T_marks + (1 - s_P / s) * P.C.cost T_pref + P.C.cost T_other := by
    calc P.C.cost (T_marks.scale (1 - s_M / s) + T_pref.scale (1 - s_P / s) + T_other)
        ≤ P.C.cost (T_marks.scale (1 - s_M / s) + T_pref.scale (1 - s_P / s)) + P.C.cost T_other :=
          P.C_add_le _ _
      _ ≤ P.C.cost (T_marks.scale (1 - s_M / s)) + P.C.cost (T_pref.scale (1 - s_P / s)) +
            P.C.cost T_other :=
          add_le_add (P.C_add_le _ _) le_rfl
      _ = (1 - s_M / s) * P.C.cost T_marks + (1 - s_P / s) * P.C.cost T_pref + P.C.cost T_other := by
          rw [P.C_scale_nonneg hrM_nn, P.C_scale_nonneg hrP_nn]
  have hmul := mul_le_mul_of_nonneg_left hrem_le hs.le
  have hsim : s * ((1 - s_M / s) * P.C.cost T_marks + (1 - s_P / s) * P.C.cost T_pref + P.C.cost T_other) =
      (s - s_M) * P.C.cost T_marks + (s - s_P) * P.C.cost T_pref + s * P.C.cost T_other := by
    field_simp [hs.ne']
  rw [hsim] at hmul
  linarith [hrec, hmul]

end ReducedDepthD5

/-! ## Section 3 · Universal `P.C.cost` Upper Bounds for Single Taps and Pure Windows -/

section ColdCostUpperBounds

variable {K : Type} [Field K] [NumberField K]

/-- Universal `P.C.cost` upper bound for a single exact tap (`t.m = 0`, `h ≥ 0`):
`P.C.cost (Test.tap t h) ≤ t.cut.I.mass * h * Real.log (Set.range t.x).ncard`. -/
theorem cost_tap_exact_le [Profiles] (P : WindowPrice.System K)
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (t : Tap K A) (hm : t.m = 0) {h : ℝ} (hh : 0 ≤ h) :
    P.C.cost (Test.tap t h) ≤ t.cut.I.mass * h * Real.log ((Set.range t.x).ncard : ℝ) := by
  transfer_price P.C_transfer
  intro L
  rw [← Asymptotic.const_le (u := L.U), L.const_testPrice, Test.read_tap]
  change (Read.tapMod (L := L.series) t.cut h t.m t.x).cost ≤ _
  rw [hm, Read.tapMod_exact]
  let f : ∀ i : L.ι, X → ModO K (SectorTap.seq L.U i) := fun i => modO (SectorTap.seq L.U i) ∘ t.x
  have hf : ∀ᶠ i : L.ι in L.U, A.Typed t.cut.I (f i) :=
    Eventually.of_forall fun i => t.typed.post (modO (SectorTap.seq L.U i))
  have hmle : Probe.mask (L := L.series) (I := t.cut.I) (X := fun i => ModO K (SectorTap.seq L.U i)) t.cut.J 0 (up h) ≤
      Probe.tap (up h) := by
    rw [Probe.mask, Probe.focus_le_iff t.cut.le (Probe.tap_mono (by simp [hh])), Probe.res_tap _ t.cut.le]
  have hle_tap : (Probe.mask (L := L.series) (I := t.cut.I) t.cut.J 0 (up h)).read (A := fun _ => A) f ≤
      (Probe.tap (L := L.series) (I := t.cut.I) (up h)).read (A := fun _ => A) f :=
    Read.le_iff.mpr fun W x hx => by
      rw [World.sees_read hf] at hx ⊢
      exact ⟨hx.1, hx.2.mono hmle⟩
  have htap_eq : (Probe.tap (L := L.series) (I := t.cut.I) (up h)).read (A := fun _ => A) f =
      Read.tap (L := L.series) (A := fun _ => A) (up h) f :=
    Probe.read_tap hf (up h)
  have hub := Read.tap_ub (L := L.series) (A := fun _ => A) (up h) 0 hf
  have hcost_bot : (Read.tap (L := L.series) (A := fun _ => A) 0 f).cost = 0 := by
    have hbot : Read.tap (L := L.series) (A := fun _ => A) 0 f = ⊥ := by
      refine le_antisymm ?_ bot_le
      refine Read.le_iff.mpr fun W x hx => ?_
      rw [World.sees_tap]
      exact ⟨hx.assigns, hx.assigns.zero.map _⟩
    rw [hbot, Read.cost_bot]
  have hcost_tap : (Read.tap (L := L.series) (A := fun _ => A) (up h) f).cost ≤
      Asymptotic.mk L.U (fun i =>
        t.cut.I.width (fun r => max (temp r (up h) - temp r 0) 0) *
          Real.log ((Set.range (f i)).ncard : ℝ)) := by
    have h1 := Read.UB.cost hub
    rwa [hcost_bot, zero_add] at h1
  calc ((Probe.mask (L := L.series) (I := t.cut.I) t.cut.J 0 (up h)).read (A := fun _ => A) f).cost
      ≤ (Read.tap (L := L.series) (A := fun _ => A) (up h) f).cost := by
        rw [← htap_eq]; exact Read.cost_mono hle_tap
    _ ≤ Asymptotic.mk L.U (fun i =>
          t.cut.I.width (fun r => max (temp r (up h) - temp r 0) 0) *
            Real.log ((Set.range (f i)).ncard : ℝ)) := hcost_tap
    _ ≤ Asymptotic.const L.U (t.cut.I.mass * h * Real.log ((Set.range t.x).ncard : ℝ)) := by
        rw [← Asymptotic.mk_const]
        refine Asymptotic.mk_mono (Eventually.of_forall fun i => ?_)
        have hw : t.cut.I.width (fun r => max (temp r (up h) - temp r 0) 0) = t.cut.I.mass * h := by
          have hfn : (fun r : ℝ => max (temp r (up h) - temp r 0) 0) = fun _ => h := by
            funext r; simp [hh]
          rw [hfn, Sector.width_const]
        rw [hw]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg t.cut.I.mass_pos.le hh)
        have hpos_i : (0 : ℝ) < ((Set.range (f i)).ncard : ℝ) := by
          have hne : (Set.range (f i)).Nonempty := Set.range_nonempty _
          exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hne
        have hncard_le : (Set.range (f i)).ncard ≤ (Set.range t.x).ncard := by
          have hreq : Set.range (f i) = (modO (SectorTap.seq L.U i)) '' Set.range t.x := by
            ext z; simp [f, Set.mem_image, Set.mem_range]
          rw [hreq]
          exact Set.ncard_image_le (Set.toFinite _)
        exact Real.log_le_log hpos_i (by exact_mod_cast hncard_le)

/-- Universal `P.C.cost` upper bound for a single modular tap (`t.m ≠ 0`, `h ≥ 0`):
`P.C.cost (Test.tap t h) ≤ t.cut.J.mass * h * (Module.finrank ℚ K : ℝ) * Real.log (t.m : ℝ)`. -/
theorem cost_tap_mod_le [Profiles] (P : WindowPrice.System K)
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (t : Tap K A) (hm : t.m ≠ 0) {h : ℝ} (hh : 0 ≤ h) :
    P.C.cost (Test.tap t h) ≤
      t.cut.J.mass * h * (Module.finrank ℚ K : ℝ) * Real.log (t.m : ℝ) := by
  transfer_price P.C_transfer
  intro L
  rw [← Asymptotic.const_le (u := L.U), L.const_testPrice, Test.read_tap]
  change (Read.tapMod (L := L.series) t.cut h t.m t.x).cost ≤ _
  have hub := Read.tapMod_grow (L := L.series) (c := t.cut) t.typed hh hm
  have hzero : (Read.tapMod (L := L.series) (A := A) t.cut 0 t.m t.x).cost = 0 := by
    have : NeZero t.m := ⟨hm⟩
    rw [Read.tapMod_ne_zero]
    let g : ∀ _ : L.ι, X → ModO K t.m := fun _ => modO t.m ∘ t.x
    have hg : ∀ᶠ i : L.ι in L.U, A.Typed t.cut.I (g i) :=
      Eventually.of_forall fun _ => t.typed.post (modO t.m)
    have hbot : (Probe.mask (L := L.series) (I := t.cut.I) t.cut.J 0 (up 0)).read (A := fun _ => A) g = ⊥ := by
      refine le_antisymm ?_ bot_le
      refine Read.le_iff.mpr fun W x hx => ?_
      rw [World.sees_read hg]
      refine ⟨hx.assigns, ?_⟩
      rw [Probe.mask, up_zero, Probe.focus_tap _ t.cut.le]
      exact World.has_tap.mpr ⟨hx.assigns.typed hg, hx.assigns.zero.map _⟩
    change ((Probe.mask (L := L.series) (I := t.cut.I) t.cut.J 0 (up 0)).read (A := fun _ => A) g).cost = 0
    rw [hbot, Read.cost_bot]
  have hc := Read.UB.cost hub
  rw [hzero, zero_add, sub_zero] at hc
  refine hc.trans (Asymptotic.const_le.mpr (le_of_eq (by ring)))

/-- Universal `P.C.cost` upper bound for a single pure window (`w.d = 1`, `h ≥ 0`):
`P.C.cost (Test.win w D h) ≤ w.cut.J.mass * (D.len * h)`. -/
theorem cost_win_pure_le [Profiles] (P : WindowPrice.System K)
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (w : Win K A) (hd : w.d = 1) (D : Band) {h : ℝ} (hh : 0 ≤ h) :
    P.C.cost (Test.win w D h) ≤ w.cut.J.mass * (D.len * h) := by
  transfer_price P.C_transfer
  intro L
  rw [← Asymptotic.const_le (u := L.U), L.const_testPrice, Test.read_win, Win.slope_one hd]
  have hc := Read.UB.cost (Win.read_ub_bot L w (D := D) hh le_rfl)
  rw [Read.cost_bot, zero_add] at hc
  simpa only [zero_mul, add_zero] using hc

end ColdCostUpperBounds

/-! ## Section 4 · Lattice Point Counting Bound for `𝓞 K` (`prop:B5`) -/

section LatticeCounting

/-- For any number field `K`, there exists a constant `C_K > 0` such that any finite family
`f : X → 𝓞 K` whose complex embeddings are all bounded by `B ≥ 1` has
`Real.log ((Set.range f).ncard : ℝ) ≤ C_K + (Module.finrank ℚ K : ℝ) * Real.log B`! -/
theorem exists_log_ncard_ringOfIntegers_bound (K : Type) [Field K] [NumberField K] :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ (B : ℝ), 1 ≤ B →
      ∀ {X : Type} [Finite X] [Nonempty X] (f : X → 𝓞 K),
        (∀ (x : X) (σ : K →+* ℂ), ‖σ (f x : K)‖ ≤ B) →
        Real.log ((Set.range f).ncard : ℝ) ≤ C_K + (Module.finrank ℚ K : ℝ) * Real.log B := by
  let b := NumberField.RingOfIntegers.basis K
  let ιB := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hcard_B : Fintype.card ιB = d := by
    have h1 := NumberField.RingOfIntegers.rank K
    have h2 : Module.finrank ℤ (𝓞 K) = Fintype.card ιB := Module.finrank_eq_card_basis b
    omega
  let eB : Fin d ≃ ιB := (Fintype.equivFinOfCardEq hcard_B).symm
  let bFin : Module.Basis (Fin d) ℤ (𝓞 K) := b.reindex eB.symm
  let bQ : Module.Basis (Fin d) ℚ K := (NumberField.integralBasis K).reindex eB.symm
  have hbQ_eq : ∀ c : Fin d, bQ c = (bFin c : K) := fun c => by
    simp only [bQ, bFin, Module.Basis.reindex_apply, Equiv.symm_symm]
    exact NumberField.integralBasis_apply K (eB c)
  -- Embedding matrix `A r c = (eEmb r) (bFin c : K)` is invertible over `ℂ` because `det (Aᵀ A) = discr ℚ bQ ≠ 0`.
  let eAlg : (K →+* ℂ) ≃ (K →ₐ[ℚ] ℂ) :=
    { toFun := RingHom.toRatAlgHom
      invFun := AlgHom.toRingHom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eEmb : Fin d ≃ (K →+* ℂ) :=
    (Fintype.equivFinOfCardEq (NumberField.Embeddings.card K ℂ)).symm
  let A_mat : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun r c => eEmb r (bFin c : K)
  have hdet_ne : A_mat.det ≠ 0 := by
    have hnz : (Algebra.discr ℚ bQ : ℂ) ≠ 0 := by
      exact_mod_cast Algebra.discr_not_zero_of_basis ℚ bQ
    have hmul : (A_matᵀ * A_mat).det = (Algebra.discr ℚ bQ : ℂ) := by
      have hT : ∀ i j : Fin d, (A_matᵀ * A_mat) i j =
          ((Algebra.traceMatrix ℚ bQ).map (algebraMap ℚ ℂ)) i j := fun i j => by
        rw [Algebra.traceMatrix_eq_embeddingsMatrix_mul_trans ℚ ℂ bQ, Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_equiv (eEmb.trans eAlg) (by simp) fun r _ => ?_
        simp only [Matrix.transpose_apply, A_mat, Matrix.of_apply, Algebra.embeddingsMatrix_apply,
          Equiv.trans_apply, eAlg, hbQ_eq]
        rfl
      have hmat_eq : A_matᵀ * A_mat =
          (algebraMap ℚ ℂ).mapMatrix (Algebra.traceMatrix ℚ bQ) := by
        ext i j; exact hT i j
      rw [hmat_eq, ← RingHom.map_det, ← Algebra.discr_def]
      rfl
    intro h0
    rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul] at hmul
    exact hnz hmul.symm
  let A_inv : Matrix (Fin d) (Fin d) ℂ := A_mat⁻¹
  have hinv_mul : A_inv * A_mat = 1 := Matrix.nonsing_inv_mul A_mat (isUnit_iff_ne_zero.mpr hdet_ne)
  let M_K : ℝ := 1 + ∑ i : Fin d, ∑ r : Fin d, ‖A_inv i r‖
  have hM_pos : 0 < M_K := by
    have hnn : 0 ≤ ∑ i : Fin d, ∑ r : Fin d, ‖A_inv i r‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  let C_K : ℝ := (d : ℝ) * Real.log (2 * M_K + 1) + 1
  have hCK_pos : 0 < C_K := by
    have h1 : 1 < 2 * M_K + 1 := by linarith
    have hlog : 0 < Real.log (2 * M_K + 1) := Real.log_pos h1
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    nlinarith
  refine ⟨C_K, hCK_pos, fun B hB X _ _ f hf => ?_⟩
  have hB_pos : 0 < B := by linarith
  let N_nat : ℕ := Nat.floor (M_K * B)
  -- Map each `z ∈ Set.range f` to its integer coordinate vector in `Fin d → Finset.Icc (-N_nat) N_nat`.
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N_nat : ℤ)) (N_nat : ℤ)
  let coords (z : 𝓞 K) : Fin d → ℤ := fun i => bFin.repr z i
  have hinj : Function.Injective coords := fun z₁ z₂ h => bFin.repr.injective (Finsupp.ext (congrFun h))
  have hmem_box : ∀ x : X, coords (f x) ∈ box := fun x => by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hvec : ∀ r : Fin d, (eEmb r) (f x : K) =
        ∑ c : Fin d, A_mat r c * (coords (f x) c : ℂ) := fun r => by
      have hz : f x = ∑ c : Fin d, coords (f x) c • bFin c := (bFin.sum_repr (f x)).symm
      have hzK : (f x : K) = ∑ c : Fin d, (coords (f x) c : K) * (bFin c : K) := by
        have h1 := congrArg (algebraMap (𝓞 K) K) hz
        simp only [map_sum, zsmul_eq_mul] at h1
        exact h1
      rw [hzK, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, map_intCast, mul_comm]
      rfl
    have hci : (coords (f x) i : ℂ) = ∑ r : Fin d, A_inv i r * (eEmb r) (f x : K) := by
      simp_rw [hvec, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ c : Fin d, ∑ r : Fin d, A_inv i r * (A_mat r c * (coords (f x) c : ℂ)) =
          (A_inv * A_mat) i c * (coords (f x) c : ℂ) := fun c => by
        rw [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by ring
      simp_rw [hterm, hinv_mul, Matrix.one_apply]
      simp
    have hnorm_ci : |(coords (f x) i : ℝ)| ≤ M_K * B := by
      have h1 : |(coords (f x) i : ℝ)| = ‖(coords (f x) i : ℂ)‖ := by
        rw [Complex.norm_intCast]
      rw [h1, hci]
      calc ‖∑ r : Fin d, A_inv i r * (eEmb r) (f x : K)‖
          ≤ ∑ r : Fin d, ‖A_inv i r * (eEmb r) (f x : K)‖ := norm_sum_le _ _
        _ = ∑ r : Fin d, ‖A_inv i r‖ * ‖(eEmb r) (f x : K)‖ := by
            refine Finset.sum_congr rfl fun r _ => norm_mul _ _
        _ ≤ ∑ r : Fin d, ‖A_inv i r‖ * B :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hf x (eEmb r)) (norm_nonneg _)
        _ = (∑ r : Fin d, ‖A_inv i r‖) * B := (Finset.sum_mul _ _ _).symm
        _ ≤ M_K * B := by
            refine mul_le_mul_of_nonneg_right ?_ hB_pos.le
            have hle_sum : ∑ r : Fin d, ‖A_inv i r‖ ≤ ∑ j : Fin d, ∑ r : Fin d, ‖A_inv j r‖ :=
              Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
            linarith
    have hnat_abs : (coords (f x) i).natAbs ≤ N_nat := by
      rw [Nat.le_floor_iff (mul_nonneg hM_pos.le hB_pos.le)]
      have hcast : ((coords (f x) i).natAbs : ℝ) = |(coords (f x) i : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rwa [hcast]
    have habs_int : |coords (f x) i| ≤ (N_nat : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hnat_abs
    exact abs_le.mp habs_int
  have hncard_le : (Set.range f).ncard ≤ box.card := by
    have himg : coords '' Set.range f ⊆ (box : Set (Fin d → ℤ)) := by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact Finset.mem_coe.mpr (hmem_box x)
    calc (Set.range f).ncard
        = (coords '' Set.range f).ncard := (Set.ncard_image_of_injective _ hinj).symm
      _ ≤ (box : Set (Fin d → ℤ)).ncard := Set.ncard_le_ncard himg box.finite_toSet
      _ = box.card := Set.ncard_coe_finset box
  have hbox_card : (box.card : ℝ) ≤ ((2 * M_K + 1) * B) ^ d := by
    have hcard_eq : box.card = (2 * N_nat + 1) ^ d := by
      dsimp only [box]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [Int.card_Icc]
      omega
    rw [hcard_eq]
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have hfl : (N_nat : ℝ) ≤ M_K * B := Nat.floor_le (mul_nonneg hM_pos.le hB_pos.le)
    nlinarith
  have hpos_r : (0 : ℝ) < ((Set.range f).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty f)
  have hle_real : ((Set.range f).ncard : ℝ) ≤ ((2 * M_K + 1) * B) ^ d :=
    (Nat.cast_le.mpr hncard_le).trans hbox_card
  have hlog := Real.log_le_log hpos_r hle_real
  rw [Real.log_pow, Real.log_mul (by linarith) hB_pos.ne'] at hlog
  dsimp only [C_K]
  linarith

end LatticeCounting

end TwoBand.Volume
