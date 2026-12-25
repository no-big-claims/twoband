import TwoBand.Archimedean.NoiseMoments

/-!
# One phase polynomial for the full family of seed alphabets

The reference alphabet is the four fourth roots of unity. By the moment
formula its average quadratic cost is the value at zero of the same model
that describes the seed alphabet. Compactness makes convergence uniform
on the entire closed polydisk and independent of the embedding.
-/
noncomputable section
set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator Classical
open Filter Topology OAI.NumberTheory.Beal
namespace TwoBand.Archimedean.CascadeData

open Noise

structure Signal (n m : ℕ) (X : Type) [Fintype X] where
  px : X → ℝ
  px_nonneg : ∀ t, 0 ≤ px t
  px_sum : ∑ t, px t = 1
  x : X → Inputs n m
  x_tail : ∀ t, x t (Fin.last n) = 0

namespace Signal

variable {m n : ℕ} {X T : Type} [Fintype X] [Fintype T] [Nonempty T] {μ : ℝ}
variable (S : Signal n m X) (D : CascadeData n m)

omit [Nonempty T] in
private theorem prob_ave (f : T → ℂ) : ∑ t, (prob t : ℂ) * f t = ave f := by
  simp [prob, ave]

omit [Nonempty T] in
private theorem mean_star (L : Letter T μ) : ave (fun t => star (L.val t)) = (μ : ℂ) := by
  have h := congrArg star L.mean
  simpa only [ave, star_sum, star_mul, RCLike.star_def, map_inv₀, map_natCast,
    Complex.conj_ofReal, mul_comm] using h

private theorem abs_mu (L : Letter T μ) : |μ| ≤ 1 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← L.mean, ← prob_ave]
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_mul, L.unit, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (prob_nonneg _)] using (prob_sum (T := T)).le

/-- A signal together with a fresh independent copy of the same alphabet
at each edge, including the terminal edge. -/
def sample (L : Letter T μ) : Sample n m X (Edges n m → T) where
  px := S.px
  px_nonneg := S.px_nonneg
  px_sum := S.px_sum
  pw := prob
  pw_nonneg := prob_nonneg
  pw_sum := prob_sum
  x := S.x
  x_tail := S.x_tail
  w u := pack (L.val ∘ u)
  w_unit _ _ _ := L.unit _
  τ := |μ|
  τ_nonneg := abs_nonneg _
  w_mean := by
    intro j i
    simp only [pack, Function.comp_apply]
    rw [prob_ave, ave_at (E := Edges n m) L.val (j.castSucc,i), L.mean]
    simp
  w_cov := by
    intro j i k h
    have hij : (j.castSucc,i) ≠ (j.castSucc,k) := fun he => h (congrArg Prod.snd he)
    simp only [pack, Function.comp_apply]
    rw [prob_ave, ave_pair (E := Edges n m) (fun t => star (L.val t)) L.val _ _ hij, mean_star, L.mean]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_mu L)
  w_sym := by
    intro j i k
    simp only [pack, Function.comp_apply]
    rw [prob_ave]
    by_cases h : i = k
    · subst k
      have hh := L.second
      simp only [pow_two] at hh
      rw [ave_at (E := Edges n m) (fun t => L.val t * L.val t) (j.castSucc,i), hh]
      simp
    · have hij : (j.castSucc,i) ≠ (j.castSucc,k) := fun he => h (congrArg Prod.snd he)
      rw [ave_pair (E := Edges n m) L.val L.val _ _ hij, L.mean]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_mu L)

def ref : Sample n m X (Edges n m → Fin 4) := S.sample ideal

def refPhase (z : Edges n m → ℂ) : ℂ := D.phaseMean S.ref.p S.ref.a z

def refCharge : ℝ := S.ref.charge D

lemma ref_bound {z : Edges n m → ℂ} (hz : D.onPolytorus (pack z)) :
    ∑ u, S.ref.p u * S.ref.Q D z u ≤ 2 * S.refCharge D + (S.refPhase D z).re := by
  have he : S.ref.discrepancy D = 0 := by
    rw [Sample.discrepancy, show S.ref.τ = |(0 : ℝ)| from rfl, abs_zero, mul_zero]
  simpa only [he, add_zero, refCharge, refPhase] using S.ref.finite_average D hz


def transfer (z : Edges n m → ℂ) : (Edges n m → ℂ) →ₗ[ℝ] Vec m :=
  (Sample.linearW D (pack z)).toLinearMap.comp ({
    toFun := pack
    map_add' _ _ := rfl
    map_smul' _ _ := rfl } : (Edges n m → ℂ) →ₗ[ℝ] Inputs n m)

def terms (z : Edges n m → ℂ) (t : X) : Index (Edges n m) → Vec m :=
  values (D.targetW (pack z) (S.x t)) (transfer D z)

def costModel (z : Edges n m → ℂ) (μ : ℝ) : ℝ :=
  ∑ t, S.px t * model (D.targetXi (pack z)) (S.terms D z t) μ

/-- An exact reduction of the full joint average to the one-parameter model. -/
theorem avg_model (L : Letter T μ) (z : Edges n m → ℂ) :
    ∑ u, (S.sample L).p u * (S.sample L).Q D z u = S.costModel D z μ := by
  rw [Fintype.sum_prod_type, costModel]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hw (u : Edges n m → T) :
      D.targetW (pack z) ((S.sample L).a (t,u)) =
      D.targetW (pack z) (S.x t) + transfer D z (L.val ∘ u) := by
    change D.targetW (pack z) (S.x t + pack (L.val ∘ u)) =
      D.targetW (pack z) (S.x t) + Sample.linearW D (pack z) (pack (L.val ∘ u))
    rw [Sample.affineW D _ (S.x t + _), Sample.affineW D _ (S.x t), map_add]
    abel
  rw [terms, ← ave_quad L, ave, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Sample.Q, hw, Sample.p, mul_assoc]
  rfl

theorem terms_cont (t : X) (i : Index (Edges n m)) {z : Edges n m → ℂ}
    (hz : z ∈ closedPolydisk D.radii) :
    ContinuousAt (fun y => S.terms D y t i) z := by
  rcases i with _|⟨e,s⟩
  · exact ((D.targetW_analyticAt (D.pack_mem hz) (S.x t)).comp (pack_analyticAt z)).continuousAt
  · let a := pack (basis e s)
    change ContinuousAt (fun y => D.targetWZero (pack y) a) z
    have he (y : Edges n m → ℂ) : D.targetWZero (pack y) a =
        D.targetW (pack y) a - D.targetW (pack y) 0 := by
      have h : D.targetW (pack y) a - D.targetWZero (pack y) a = D.targetW (pack y) 0 :=
        D.targetW_sub_zero_independent (pack y) a
      rw [← h]
      abel
    simp_rw [he]
    exact (((D.targetW_analyticAt (D.pack_mem hz) a).comp (pack_analyticAt z)).continuousAt).sub
      (((D.targetW_analyticAt (D.pack_mem hz) 0).comp (pack_analyticAt z)).continuousAt)

private lemma cont_sum {Y I : Type} [TopologicalSpace Y] {x : Y} {f : I → Y → ℝ}
    (s : Finset I) (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := tendsto_finsetSum s hf

theorem costModel_cont {z : Edges n m → ℂ} (hz : z ∈ closedPolydisk D.radii) (r : ℝ) :
    ContinuousAt (fun p : (Edges n m → ℂ) × ℝ => S.costModel D p.1 p.2) (z,r) := by
  have hc : ContinuousAt (fun y => D.targetXi (pack y)) z :=
    ((D.targetXi_analyticAt (D.pack_mem hz)).comp (pack_analyticAt z)).continuousAt
  have hq {v : (Edges n m → ℂ) → Vec m} (hv : ContinuousAt v z) :
      ContinuousAt (fun p : (Edges n m → ℂ) × ℝ =>
        quadForm (D.targetXi (pack p.1)) (v p.1)) (z,r) := by
    have h := Sample.quad_cont (x := (D.targetXi (pack z), v z))
      (D.targetXi_symm_and_opNorm_lt_one (D.pack_mem hz)).2
    exact (h.comp' (x := z) (f := fun y => (D.targetXi (pack y),v y))
      (hc.prodMk_nhds hv)).comp' (x := (z,r)) (f := Prod.fst) continuousAt_fst
  unfold costModel model
  refine cont_sum _ (fun t _ => continuousAt_const.mul ?_)
  refine cont_sum _ (fun i _ => cont_sum _ (fun j _ => ?_))
  have hi := S.terms_cont D t i hz
  have hj := S.terms_cont D t j hz
  exact ((moment_cont i j).comp continuous_snd).continuousAt.mul
    ((((hq (hi.add hj)).sub (hq hi)).sub (hq hj)).div_const _)


/-- The convergence is uniform on the closed polydisk and independent of
the embedding used to evaluate the seed. -/
theorem model_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, ∀ z ∈ closedPolydisk D.radii,
      S.costModel D z (τ b) < S.costModel D z 0 + ε := by
  let A := {p : (Edges n m → ℂ) × ℝ |
    S.costModel D p.1 p.2 < S.costModel D p.1 0 + ε}
  have hsub : closedPolydisk D.radii ×ˢ ({0} : Set ℝ) ⊆ interior A := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    change t = 0 at ht
    subst t
    rw [mem_interior_iff_mem_nhds]
    have hc := S.costModel_cont D hz 0
    have hc' : ContinuousAt (fun p : (Edges n m → ℂ) × ℝ => S.costModel D p.1 0) (z,0) :=
      hc.comp' (x := (z,0)) (f := fun p : (Edges n m → ℂ) × ℝ => (p.1,0))
        (continuousAt_fst.prodMk_nhds continuousAt_const)
    exact hc.eventually_lt (hc'.add (continuousAt_const (y := ε))) (by simp [hε])
  obtain ⟨U,V,_,hV,hU,hV0,hUV⟩ := generalized_tube_lemma
    (isCompact_closedPolydisk D.radii) isCompact_singleton isOpen_interior hsub
  filter_upwards [τ_tendsto (hV.mem_nhds (hV0 rfl))] with b hb
  intro z hz
  exact (show (z,τ b) ∈ A from interior_subset (hUV ⟨hU hz,hb⟩))

lemma avg_upper {ε : ℝ} {z : Edges n m → ℂ} (hz : D.onPolytorus (pack z))
    (L : Letter T μ) (hc : S.costModel D z μ < S.costModel D z 0 + ε) :
    ∑ u, (S.sample L).p u * (S.sample L).Q D z u ≤
      2 * S.refCharge D + (S.refPhase D z).re + ε := by
  have href := S.ref_bound D hz
  rw [avg_model]
  rw [← S.avg_model D ideal] at hc
  exact hc.le.trans (add_le_add_left href ε)


private theorem log_eventually {η : ℝ} (hη : 0 < η) :
    ∀ᶠ b : ℕ in atTop, 4 * (m : ℝ) * Real.log (b : ℝ) ≤ (b : ℝ) * η / 3 := by
  have ht : Tendsto (fun b : ℕ => 4 * (m : ℝ) * (Real.log (b : ℝ) / b)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, id_eq] using
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (4 * (m : ℝ)))
  filter_upwards [ht.eventually_le_const (show 0 < η / 3 by positivity),eventually_gt_atTop 0]
    with b hb hb'
  rw [← mul_div_assoc, div_le_iff₀ (show (0 : ℝ) < b by positivity)] at hb
  exact hb.trans_eq (by ring)

lemma assignment_bound (L : Letter T μ) (u : X × (Edges n m → T)) :
    ‖(S.sample L).a u‖ ≤ ‖S.x‖ + 1 := by
  refine le_trans (norm_add_le _ _) (add_le_add (norm_le_pi_norm S.x _) ?_)
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  exact fun i => ((S.sample L).w_unit u.2 j i).le

/-- Lemma A4(i), averaged norm estimate for the actual seed alphabet.
The compensating phase polynomial, its scale threshold and the radius
of approximation are fixed before b and the complex embedding are chosen. -/
theorem seed_logCost_bound (C₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (P : MvPolynomial (Edges n m) ℂ) (M₀ δ : ℝ), P.coeff 0 = 0 ∧
      (∀ z, phaseMultiplier P z 1 = 1) ∧ 0 < δ ∧
      ∀ᶠ b : ℕ in atTop, ∀ [Fintype (Seed b)] (A : Type) [Field A] [CharZero A] [IsAlgClosed A]
          (σ : A →+* ℂ),
        ∀ z, D.onPolytorus (pack z) →
        ∀ M : ℝ, M₀ ≤ M → ∀ d : ℂ, ‖d‖ ≤ Real.exp (-M) →
        ∀ (y : X × (Edges n m → Seed b) → Fin m → ℂ) (Z : Mat m), Zᵀ = Z →
        ‖(Real.exp (-2 * C₀) : ℂ) • Z - D.targetXi (pack z)‖ < δ →
        (∀ u, ‖(Real.exp (-C₀) : ℂ) • y u -
          D.targetW (pack z) (S.x u.1 + pack (fun i => σ (Seed.value A (u.2 i))))‖ < δ) →
        phaseMultiplier P z d ≠ 0 ∧
          ∑ u, (S.px u.1 * prob u.2) * Sample.logCost C₀ b (phaseMultiplier P z d) (y u) Z ≤
            (b : ℝ) * (S.refCharge D + η) := by
  obtain ⟨δ,hδ,ht⟩ := Sample.target_tolerance D (‖S.x‖ + 1) (show 0 < η / 3 by positivity)
  obtain ⟨P,M₀,hP,hP1,hphase⟩ := D.phase_poly S.ref.p S.ref.a (show 0 < η / 6 by positivity)
  refine ⟨P,M₀,δ,hP,hP1,hδ,?_⟩
  filter_upwards [eventually_ge_atTop 2, log_eventually (m := m) hη,
    tendsto_natCast_atTop_atTop.eventually (Seed.tends_cutoff.eventually (eventually_ge_atTop 1)),
    tendsto_natCast_atTop_atTop.eventually (S.model_eventually D (show 0 < 2 * η / 3 by positivity))]
    with b hb hlarge hcut hcost
  intro _ A _ _ _ σ z hz M hM d hd y Z hZ hΞ hy
  let L := seed σ hcut
  have he : z ∈ closedPolydisk D.radii := fun e => hz.inClosedPolydisk e.1 e.2
  obtain ⟨hne,happrox⟩ := hphase M hM z he d hd
  have hq (u : X × (Edges n m → Seed b)) :=
    ht z he ((S.sample L).a u) (S.assignment_bound L u) _ _ hΞ (hy u)
  have hn : Nonempty (X × (Edges n m → Seed b)) := by
    by_contra! h
    simpa using (S.sample L).p_sum
  obtain ⟨u⟩ := hn
  exact ⟨hne,(S.sample L).logCost_average D C₀ hb hlarge hne happrox y hZ (hq u).1
    (fun t => (hq t).2) (S.avg_upper D hz L (hcost z he))⟩

end TwoBand.Archimedean.CascadeData.Signal
