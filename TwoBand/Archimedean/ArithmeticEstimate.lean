import TwoBand.Archimedean.ArithmeticTrial
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Uniform estimates after restriction to one finite valuation ring

Every coefficient in the construction is chosen in the number field
and integral at the selected finite place. Density is proved for this
particular ring and embedding. The finite family of polynomials is
chosen before the alphabet size and its embedding extension.
-/
noncomputable section
set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator Classical
open Filter Topology NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
namespace TwoBand.Archimedean.CascadeData.Arithmetic
open Transfer
open Noise (Mat Vec)

variable {m n : ℕ}

section Local
variable {K : Type} [Field K] [NumberField K] (v : FinPlace K) (σ : K →+* ℂ)

abbrev Integers := (v.valuation K).integer

def atInfinity : Integers v →+* ℂ := σ.comp (Integers v).subtype

lemma atInfinity_injective : Function.Injective (atInfinity v σ) :=
  σ.injective.comp (Integers v).subtype_injective

lemma local_rat (r : ℚ) (hr : ¬ v.resPrime.val ∣ r.den) : (r : K) ∈ Integers v := by
  have hc := (v.resPrime.property.coprime_iff_not_dvd.mpr hr).isCoprime.map (Int.castRingHom (𝓞 K))
  simp only [map_natCast] at hc
  have hn : (r.den : 𝓞 K) ∉ v.asIdeal := by
    intro he
    obtain ⟨a,b,hab⟩ := hc
    exact v.isPrime.one_notMem (hab ▸ v.asIdeal.add_mem
      (v.asIdeal.mul_mem_left a v.resPrime_mem) (v.asIdeal.mul_mem_left b he))
  have hd : v.abv (r.den : K) = 1 := by
    simpa using (v.abv_eq_one_iff _).mpr hn
  rw [Valuation.mem_integer_iff, ← v.abv_le_one_iff, Rat.cast_def, map_div₀, hd, div_one]
  exact v.isNonarchimedean.apply_intCast_le_one (by simp) (map_one _) v.abv.map_neg

theorem atInfinity_dense [IsTotallyComplex K] : Dense (Set.range (atInfinity v σ)) := by
  have hx : ∃ x : 𝓞 K, (σ (x : K)).im ≠ 0 := by
    by_contra! h
    apply IsTotallyComplex.complexEmbedding_not_isReal σ
    rw [ComplexEmbedding.isReal_iff]
    apply IsFractionRing.ringHom_ext (A := 𝓞 K)
    intro x
    change star (σ (x : K)) = σ (x : K)
    exact Complex.ext rfl (by simp [h x])
  obtain ⟨x,hx⟩ := hx
  refine (dense_int_loc_span_complex v.resPrime.property hx).mono ?_
  rintro _ ⟨a,b,ha,hb,rfl⟩
  have hi : (x : K) ∈ Integers v := (v.abv_le_one_iff _).mp (v.abv_le_one x)
  refine ⟨⟨(a : K) + (b : K) * x, (Integers v).add_mem (local_rat v a ha)
    ((Integers v).mul_mem (local_rat v b hb) hi)⟩,?_⟩
  change σ ((a : K) + (b : K) * x) = _
  rw [map_add, map_mul, map_ratCast, map_ratCast]

end Local


abbrev Domain (n m : ℕ) := Vars n m × Inputs n m
abbrev Error (n m : ℕ) := Table n m ℂ × ℂ
abbrev Pair (n m : ℕ) := Domain n m × Error n m

variable (D : CascadeData n m)

def ports (F : Coeffs n m ℂ) (p : Pair n m) : Table n m ℂ :=
  values F p.1.1 + p.2.1

def yRead (C₀ : ℝ) (F : Coeffs n m ℂ) (p : Pair n m) : Vec m :=
  (Real.exp (-C₀) : ℂ) • trialY (ports F p) (pack p.1.1) p.1.2 p.2.2

def zRead (C₀ : ℝ) (F : Coeffs n m ℂ) (p : Pair n m) : Mat m :=
  (Real.exp (-2*C₀) : ℂ) • trialZ (ports F p) p.2.2

def phRead (F : Coeffs n m ℂ) (p : Pair n m) : ℂ :=
  phase (ports F p) p.2.2

lemma ports_cont (F : Coeffs n m ℂ) : Continuous (ports F) :=
  ((values_continuous F).comp continuous_fst.fst).add continuous_snd.fst

lemma yRead_cont (C₀ : ℝ) (F : Coeffs n m ℂ) : Continuous (yRead C₀ F) :=
  (continuous_const (y := (Real.exp (-C₀) : ℂ))).smul
    (y_cont (ports_cont F)
      ((continuous_iff_continuousAt.mpr fun z => (pack_analyticAt z).continuousAt).comp
        continuous_fst.fst) continuous_fst.snd continuous_snd.snd)

lemma zRead_cont (C₀ : ℝ) (F : Coeffs n m ℂ) : Continuous (zRead C₀ F) :=
  (continuous_const (y := (Real.exp (-2*C₀) : ℂ))).smul
    (z_cont (ports_cont F) continuous_snd.snd)

lemma phRead_cont (F : Coeffs n m ℂ) : Continuous (phRead F) :=
  phase_cont (ports_cont F) continuous_snd.snd

def reset (p : Pair n m) : Pair n m := (p.1,0)

def good (C₀ : ℝ) (F : Coeffs n m ℂ) (δ η : ℝ) : Set (Pair n m) :=
  {p | phRead F p ≠ 0 ∧
    ‖yRead C₀ F p - yRead C₀ F (reset p)‖ < δ ∧
    ‖zRead C₀ F p - zRead C₀ F (reset p)‖ < δ ∧
    |Real.log ‖phRead F p‖ - Real.log ‖phRead F (reset p)‖| < η}

lemma good_base (C₀ : ℝ) (F : Coeffs n m ℂ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (x : Domain n m) (h : phRead F (x,0) ≠ 0) : (x,0) ∈ interior (good C₀ F δ η) := by
  have hc : Continuous (reset (n := n) (m := m)) := continuous_fst.prodMk continuous_const
  have hY := yRead_cont C₀ F
  have hZ := zRead_cont C₀ F
  have hp := phRead_cont F
  have hn := norm_ne_zero_iff.mpr h
  have hl : ContinuousAt (fun p => Real.log ‖phRead F p‖) (x,0) :=
    hp.norm.continuousAt.log hn
  have hl' : ContinuousAt (fun p => Real.log ‖phRead F (reset p)‖) (x,0) :=
    hl.comp' (x := (x,0)) (f := reset) hc.continuousAt
  rw [mem_interior_iff_mem_nhds]
  have h0 := hp.continuousAt.eventually_ne h
  have h1 := (hY.sub (hY.comp hc)).norm.continuousAt.eventually_lt
    (continuousAt_const (y := δ) (x := (x,0))) (by simp [reset,hδ])
  have h2 := (hZ.sub (hZ.comp hc)).norm.continuousAt.eventually_lt
    (continuousAt_const (y := δ) (x := (x,0))) (by simp [reset,hδ])
  have h3 := (hl.sub hl').abs.eventually_lt (continuousAt_const (y := η)) (by simp [reset,hη])
  exact h0.and (h1.and (h2.and h3))

theorem tolerance (C₀ R : ℝ) (F : Coeffs n m ℂ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hne : ∀ z ∈ closedPolydisk D.radii, phase (values F z) 0 ≠ 0) :
    ∃ ε > 0, ∀ z ∈ closedPolydisk D.radii, ∀ a : Inputs n m, ‖a‖ ≤ R →
      ∀ p : Table n m ℂ, ‖p - values F z‖ < ε → ∀ d : ℂ, ‖d‖ < ε →
      phase p d ≠ 0 ∧
      ‖(Real.exp (-C₀) : ℂ) • trialY p (pack z) a d -
        (Real.exp (-C₀) : ℂ) • trialY (values F z) (pack z) a 0‖ < δ ∧
      ‖(Real.exp (-2*C₀) : ℂ) • trialZ p d -
        (Real.exp (-2*C₀) : ℂ) • trialZ (values F z) 0‖ < δ ∧
      |Real.log ‖phase p d‖ - Real.log ‖phase (values F z) 0‖| < η := by
  let K := (closedPolydisk D.radii) ×ˢ Metric.closedBall (0 : Inputs n m) R
  have hk : IsCompact K := (isCompact_closedPolydisk D.radii).prod (isCompact_closedBall _ _)
  have hsub : K ×ˢ ({0} : Set (Error n m)) ⊆ interior (good C₀ F δ η) := by
    rintro ⟨x,e⟩ ⟨hx,he⟩
    change e = 0 at he
    subst e
    apply good_base C₀ F hδ hη
    simpa [phRead,ports] using hne x.1 hx.1
  obtain ⟨U,V,_,hV,hU,hV0,hUV⟩ := generalized_tube_lemma hk isCompact_singleton
    isOpen_interior hsub
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp hV 0 (hV0 rfl)
  refine ⟨ε,hε,fun z hz a ha p hp d hd => ?_⟩
  have hm : (z,a) ∈ K := ⟨hz, by simpa [Metric.mem_closedBall] using ha⟩
  have hs : ((z,a),(p - values F z,d)) ∈ good C₀ F δ η :=
    interior_subset (hUV ⟨hU hm,hb (by simpa [Metric.mem_ball,Prod.norm_mk] using And.intro hp hd)⟩)
  simpa only [good,Set.mem_ofPred,phRead,yRead,zRead,reset,ports,Prod.fst_zero,Prod.snd_zero,
    add_zero,add_sub_cancel] using hs


variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable (v : FinPlace K) (σ : K →+* ℂ)

def localValues (W : Coeffs n m (Integers v)) : Vars n m → Table n m ℂ :=
  values (mapped (atInfinity v σ) W)

omit [IsTotallyComplex K] in
lemma localBound (W : Coeffs n m (Integers v)) (i : Key n m) (d : Edges n m →₀ ℕ) :
    v.abv (((W i).coeff d : Integers v) : K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr ((W i).coeff d).property

variable {X : Type} [Fintype X] (S : Signal n m X)

/-- The three simultaneous approximations over the fixed valuation ring.
The output table is independent of the assignment, the alphabet and b. -/
theorem local_approx (C₀ R : ℝ) {l : Fin (n+1) → Fin m → ℝ}
    (hc : calibrated D) (ho : Ordered D C₀ l) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (W : Coeffs n m (Integers v)) (M₀ : ℝ), Triangular l W ∧
      (∃ T : Trial n m, Refines W (chart D C₀ T)) ∧
      ∀ z ∈ closedPolydisk D.radii, ∀ M : ℝ, M₀ ≤ M → ∀ d : ℂ, ‖d‖ ≤ Real.exp (-M) →
        let p := localValues v σ W z
        phase p d ≠ 0 ∧
        |Real.log ‖phase p d‖ - (-(S.refPhase D z).re / 2)| < η ∧
        ‖(Real.exp (-2*C₀) : ℂ) • trialZ p d - D.targetXi (pack z)‖ < δ ∧
        ∀ a : Inputs n m, ‖a‖ ≤ R →
          ‖(Real.exp (-C₀) : ℂ) • trialY p (pack z) a d - D.targetW (pack z) a‖ < δ := by
  obtain ⟨P,Mp,hP,_,hp⟩ := D.phase_poly S.ref.p S.ref.a (half_pos hη)
  obtain ⟨T,My,hTP,hy⟩ := trial_approx D C₀ R P hP (half_pos hδ)
  let F := chart D C₀ T
  have he (z : Vars n m) : phase (values F z) 0 = phaseMultiplier P z 0 := by
    rw [← hTP]; exact chart_phase D C₀ T z 0
  have h0 (M : ℝ) : ‖(0 : ℂ)‖ ≤ Real.exp (-M) := by rw [norm_zero]; positivity
  have hne (z : Vars n m) (hz : z ∈ closedPolydisk D.radii) :
      phase (values F z) 0 ≠ 0 := by
    rw [he]
    exact (hp Mp le_rfl z hz 0 (h0 Mp)).1
  let R' := max R 0
  obtain ⟨ε,hε,ht⟩ := tolerance D C₀ R' F (half_pos hδ) (half_pos hη) hne
  obtain ⟨W,hw,ha⟩ := approx D _ (atInfinity_injective v σ) (atInfinity_dense v σ) F hε
  obtain ⟨M₀,hM₀⟩ := eventually_atTop.1
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hε)
  refine ⟨W,M₀,triangular D hw ho,⟨T,hw⟩,fun z hz M hM d hd => ?_⟩
  let p := localValues v σ W z
  have htol (a : Inputs n m) (ha' : ‖a‖ ≤ R') := ht z hz a ha' p (ha z hz) d (hd.trans_lt (hM₀ M hM))
  obtain ⟨hn,_,hz',hp'⟩ := htol 0 (by rw [norm_zero]; exact le_max_right _ _)
  obtain ⟨hz0,hy0⟩ := hy z hz My le_rfl 0 (h0 My)
  rw [he] at hp'
  have hp0 := (hp Mp le_rfl z hz 0 (h0 Mp)).2
  refine ⟨hn,?_,?_,?_⟩
  · rw [← Real.norm_eq_abs]
    refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (Real.log ‖phaseMultiplier P z 0‖) _) ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (add_lt_add hp' hp0).trans_eq (add_halves η)
  · unfold F at hz'
    rw [chart_z] at hz'
    exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      ((add_lt_add hz' hz0).trans_eq (add_halves δ))
  · intro a ha'
    have h := (htol a (ha'.trans (le_max_left _ _))).2.1
    unfold F at h
    rw [chart_y D hc] at h
    exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      ((add_lt_add h (hy0 a ha')).trans_eq (add_halves δ))


private theorem log_small {η : ℝ} (hη : 0 < η) :
    ∀ᶠ b : ℕ in atTop, 4 * (m : ℝ) * Real.log (b : ℝ) ≤ (b : ℝ) * η / 3 := by
  have ht : Tendsto (fun b : ℕ => 4 * (m : ℝ) * (Real.log (b : ℝ) / b)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, id_eq] using
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (4 * (m : ℝ)))
  filter_upwards [ht.eventually_le_const (show 0 < η / 3 by positivity),eventually_gt_atTop 0]
    with b hb hb'
  rw [← mul_div_assoc, div_le_iff₀ (show (0 : ℝ) < b by positivity)] at hb
  exact hb.trans_eq (by ring)

/-- Arithmetic version of the analytic estimate. The same coefficient table
has the triangular constraints, specializes at one and yields the uniform
penalized norm estimate for all sufficiently large actual seed alphabets. -/
theorem exists_integral_trial (C₀ : ℝ) {l : Fin (n+1) → Fin m → ℝ}
    (hc : calibrated D) (ho : Ordered D C₀ l) {η : ℝ} (hη : 0 < η) :
    ∃ (W : Coeffs n m (Integers v)) (M₀ : ℝ), Triangular l W ∧
      (∃ T : Trial n m, Refines W (chart D C₀ T)) ∧
      ∀ᶠ b : ℕ in atTop, ∀ [Fintype (Seed b)] (A : Type) [Field A] [CharZero A] [IsAlgClosed A]
          (τ : A →+* ℂ),
        ∀ z, D.onPolytorus (pack z) →
        ∀ M : ℝ, M₀ ≤ M → ∀ d : ℂ, ‖d‖ ≤ Real.exp (-M) →
        let p := localValues v σ W z
        phase p d ≠ 0 ∧
          ∑ u : X × (Edges n m → Seed b), (S.px u.1 * Noise.prob u.2) *
            Sample.logCost C₀ b (phase p d) (trialY p (pack z) (assignment S τ u) d) (trialZ p d) ≤
            (b : ℝ) * (S.refCharge D + η) := by
  obtain ⟨δ,hδ,ht⟩ := Sample.target_tolerance D (‖S.x‖ + 1) (show 0 < η / 3 by positivity)
  obtain ⟨W,M₀,htr,hr,ha⟩ :=
    local_approx D v σ S C₀ (‖S.x‖+1) hc ho hδ (show 0 < η / 6 by positivity)
  refine ⟨W,M₀,htr,hr,?_⟩
  filter_upwards [eventually_ge_atTop 2, log_small (m := m) hη,
    tendsto_natCast_atTop_atTop.eventually (Seed.tends_cutoff.eventually (eventually_ge_atTop 1)),
    tendsto_natCast_atTop_atTop.eventually (S.model_eventually D (show 0 < 2 * η / 3 by positivity))]
    with b hb hlarge hcut hcost
  intro _ A _ _ _ τ z hz M hM d hd
  let L := Noise.seed τ hcut
  let p := localValues v σ W z
  have he : z ∈ closedPolydisk D.radii := fun e => hz.inClosedPolydisk e.1 e.2
  obtain ⟨hne,happrox,hΞ,hy⟩ := ha z he M hM d hd
  have hq (u : X × (Edges n m → Seed b)) :=
    ht z he ((S.sample L).a u) (S.assignment_bound L u) _ _ hΞ
      (hy ((S.sample L).a u) (S.assignment_bound L u))
  have hn : Nonempty (X × (Edges n m → Seed b)) := by
    by_contra! h
    simpa using (S.sample L).p_sum
  obtain ⟨u⟩ := hn
  exact ⟨hne,(S.sample L).logCost_average D C₀ hb hlarge hne happrox
    (fun t => trialY p (pack z) ((S.sample L).a t) d) (trialZ_sym p d) (hq u).1
    (fun t => (hq t).2) (S.avg_upper D hz L (hcost z he))⟩

end TwoBand.Archimedean.CascadeData.Arithmetic
