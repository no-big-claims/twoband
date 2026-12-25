import TwoBand.Archimedean.AnalyticPhase

/-!
# Finite assignment estimates for the cascade

The error term in the finite assignment average depends on the centered
signals, the fixed node matrices, and the noise moments. It is independent
of the point on the boundary torus.
-/
noncomputable section
set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator Classical
open Filter Topology
namespace TwoBand.Archimedean.CascadeData

variable {m n : ℕ} {X W : Type} [Fintype X] [Fintype W]

/-- Independent finite distributions of signals and unit noises.
The noise coordinates need only satisfy the displayed moment estimates. -/
structure Sample (n m : ℕ) (X W : Type) [Fintype X] [Fintype W] where
  px : X → ℝ
  px_nonneg : ∀ i, 0 ≤ px i
  px_sum : ∑ i, px i = 1
  pw : W → ℝ
  pw_nonneg : ∀ i, 0 ≤ pw i
  pw_sum : ∑ i, pw i = 1
  x : X → Inputs n m
  w : W → Inputs n m
  x_tail : ∀ u, x u (Fin.last n) = 0
  w_unit : ∀ u j i, ‖w u j i‖ = 1
  τ : ℝ
  τ_nonneg : 0 ≤ τ
  w_mean : ∀ (j : Fin n) i, ‖∑ u, (pw u : ℂ) * w u j.castSucc i‖ ≤ τ
  w_cov : ∀ (j : Fin n) i k, i ≠ k →
    ‖∑ u, (pw u : ℂ) * (star (w u j.castSucc i) * w u j.castSucc k)‖ ≤ τ
  w_sym : ∀ (j : Fin n) i k,
    ‖∑ u, (pw u : ℂ) * (w u j.castSucc i * w u j.castSucc k)‖ ≤ τ

end TwoBand.Archimedean.CascadeData
namespace TwoBand.Archimedean.CascadeData.Sample

variable {m n : ℕ} {X W : Type} [Fintype X] [Fintype W]
variable (S : Sample n m X W) (D : CascadeData n m)

def p (u : X × W) : ℝ := S.px u.1 * S.pw u.2

def a (u : X × W) : Inputs n m := S.x u.1 + S.w u.2

lemma p_nonneg (u : X × W) : 0 ≤ S.p u := mul_nonneg (S.px_nonneg _) (S.pw_nonneg _)

lemma p_sum : ∑ u, S.p u = 1 := by
  simp only [Fintype.sum_prod_type, p, ← Finset.mul_sum, S.pw_sum, mul_one, S.px_sum]

def c (t : X) (j : Fin n) : Fin m → ℂ :=
  S.x t j.castSucc - (D.nodes j).μ

def B (j : Fin n) : ℝ :=
  ((∑ t, S.px t * (D.nodes j).energy (S.c D t j)) + (D.nodes j).G.trace.re) / 2

def errorCoeff (t : X) (j : Fin n) : ℝ :=
  ∑ i, ∑ k, ((‖S.c D t j i‖ + ‖S.c D t j k‖ + 1) * ‖(D.nodes j).G i k‖ +
      (‖S.c D t j i‖ + ‖S.c D t j k‖ + 1) * ‖(D.nodes j).K i k‖)

def charge : ℝ := (∑ i, D.pTail i) / 2 + ∑ j, S.B D j

def discrepancy : ℝ := (∑ j, ∑ t, S.px t * S.errorCoeff D t j) * S.τ

lemma energy_avg (t : X) (j : Fin n) :
    ∑ u, S.pw u * (D.nodes j).energy (S.c D t j + S.w u j.castSucc) ≤
      (D.nodes j).energy (S.c D t j) + (D.nodes j).G.trace.re + S.errorCoeff D t j * S.τ := by
  have hb := node_finite_alphabet_error S.pw S.pw_sum (fun u => S.w u j.castSucc) S.τ_nonneg
    (fun u i => S.w_unit u j.castSucc i) (S.w_mean j) (S.w_cov j) (S.w_sym j)
    (D.nodes j).G (D.nodes j).K (S.c D t j)
  rw [add_comm _ (S.errorCoeff D t j * S.τ)]
  exact sub_le_iff_le_add.mp (abs_le.mp hb).2

lemma node_avg (j : Fin n) :
    ∑ u, S.p u * (D.nodes j).energy (S.c D u.1 j + S.w u.2 j.castSucc) ≤
      2 * S.B D j + (∑ t, S.px t * S.errorCoeff D t j) * S.τ := by
  rw [Fintype.sum_prod_type]
  simp only [p, mul_assoc, ← Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (fun t _ =>
    mul_le_mul_of_nonneg_left (S.energy_avg D t j) (S.px_nonneg t))) ?_
  simp only [B, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, S.px_sum]
  apply le_of_eq
  ring

def Q (z : Edges n m → ℂ) (u : X × W) : ℝ :=
  quadForm (D.targetXi (pack z)) (D.targetW (pack z) (S.a u))

lemma pointwise {z : Edges n m → ℂ} (hz : D.onPolytorus (pack z)) (u : X × W) :
    S.Q D z u = (∑ i, D.pTail i) +
      (∑ j, (D.nodes j).energy (S.c D u.1 j + S.w u.2 j.castSucc)) +
      (D.phaseAsn (pack z) (S.a u)).re := by
  rw [Q, D.quadForm_target_polytorus hz]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    have ht : S.x u.1 ⟨n, Nat.lt_succ_self n⟩ = 0 := S.x_tail u.1
    simp [a, ht, S.w_unit]
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    change S.x u.1 j.castSucc + S.w u.2 j.castSucc - (D.nodes j).μ =
      S.x u.1 j.castSucc - (D.nodes j).μ + S.w u.2 j.castSucc
    abel

/-- Finite-alphabet form of the cascade average in §5.4. -/
theorem finite_average {z : Edges n m → ℂ} (hz : D.onPolytorus (pack z)) :
    ∑ u, S.p u * S.Q D z u ≤
      2 * S.charge D + S.discrepancy D + (D.phaseMean S.p S.a z).re := by
  simp_rw [S.pointwise D hz, mul_add, Finset.sum_add_distrib]
  have hphase : (D.phaseMean S.p S.a z).re =
      ∑ u, S.p u * (D.phaseAsn (pack z) (S.a u)).re := by
    simp [phaseMean, Complex.re_sum]
  rw [hphase, ← Finset.sum_mul, S.p_sum, one_mul]
  apply add_le_add_left
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply le_trans (add_le_add_right (Finset.sum_le_sum (fun j _ => S.node_avg D j)) _)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, charge, discrepancy]
  apply le_of_eq
  ring


/-- The measured logarithmic cost of the deformed array on the torus. -/
def logCost (C₀ : ℝ) (b : ℕ) (Φ : ℂ) (y : Fin m → ℂ) (Z : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  Real.log (Real.sqrt (∑ k : Fin m → Fin (b ^ 2),
    ‖Φ ^ b * penalizedHermiteEntry C₀ b y Z (fun i => (k i).val)‖ ^ 2))

/-- The real part of any common phase term cancels in the logarithmic average.
This form allows the polynomial and target charge to be fixed before varying b. -/
theorem logCost_average (C₀ : ℝ) {η : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hb_large : 4 * (m : ℝ) * Real.log (b : ℝ) ≤ (b : ℝ) * η / 3)
    {z : Edges n m → ℂ} {H : ℝ} {Φ : ℂ} (hΦ : Φ ≠ 0)
    (hphase : |Real.log ‖Φ‖ - (-H / 2)| < η / 6)
    (y : X × W → Fin m → ℂ) {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : Zᵀ = Z)
    (hΞ : ‖(Real.exp (-2 * C₀) : ℂ) • Z‖ < 1)
    (hQ : ∀ u, quadForm ((Real.exp (-2 * C₀) : ℂ) • Z)
      ((Real.exp (-C₀) : ℂ) • y u) < S.Q D z u + η / 3)
    (havg : ∑ u, S.p u * S.Q D z u ≤ 2 * S.charge D + H + 2 * η / 3) :
    ∑ u, S.p u * logCost C₀ b Φ (y u) Z ≤ (b : ℝ) * (S.charge D + η) := by
  have hp (u : X × W) : logCost C₀ b Φ (y u) Z ≤
      (b : ℝ) / 2 * (S.Q D z u - H) + 2 * (b : ℝ) * η / 3 := by
    refine uniform_deformed_norm_estimate C₀ hb (y u) hZ hΞ hΦ _ _ _ ?_ hb_large
    linarith only [hQ u, (abs_lt.mp hphase).2]
  refine le_trans (Finset.sum_le_sum (fun u _ =>
    mul_le_mul_of_nonneg_left (hp u) (S.p_nonneg u))) ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, S.p_sum, one_mul]
  simp_rw [mul_left_comm (S.p _) ((b : ℝ) / 2), ← Finset.mul_sum]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, S.p_sum, one_mul]
  linarith only [mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg (α := ℝ) b)]


abbrev Pair (m : ℕ) := Matrix (Fin m) (Fin m) ℂ × (Fin m → ℂ)

set_option maxHeartbeats 600000 in
theorem quad_cont {x : Pair m} (hx : ‖x.1‖ < 1) :
    ContinuousAt (fun p : Pair m => quadForm p.1 p.2) x := by
  let f : Pair m → Matrix (Fin m) (Fin m) ℂ := fun p => 1 - p.1 * matConj p.1
  have hf : Continuous f :=
    continuous_const.sub (continuous_fst.mul (continuous_fst.matrix_map continuous_star))
  have hi : ContinuousAt (fun p => (f p)⁻¹) x := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    exact (analyticAt_inverse (𝕜 := ℂ) (isUnit_one_sub_mul_matConj hx).unit).continuousAt.comp (f := f)
      hf.continuousAt
  have hmul : Continuous (fun p : Pair m => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hsol : ContinuousAt (fun p : Pair m => solVec p.1 p.2) x :=
    hmul.continuousAt.comp
      (f := fun q : Pair m => ((f q)⁻¹, q.2 - q.1 *ᵥ star q.2)) (hi.prodMk_nhds
      (continuous_snd.sub (continuous_fst.matrix_mulVec continuous_snd.star)).continuousAt)
  have hdot : Continuous (fun p : (Fin m → ℂ) × (Fin m → ℂ) => (star p.1 ⬝ᵥ p.2).re) :=
    Complex.continuous_re.comp (continuous_fst.star.dotProduct continuous_snd)
  exact hdot.continuousAt.comp (f := fun p : Pair m => (solVec p.1 p.2, p.2))
    (hsol.prodMk_nhds continuous_snd.continuousAt)

/-- A single tolerance controls both the contraction and the quadratic form
throughout any compact collection of target pairs. -/
theorem perturb_uniform {K : Set (Pair m)} (hK : IsCompact K)
    (hK' : ∀ p ∈ K, ‖p.1‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ K, ∀ q : Pair m, ‖q - p‖ < δ →
      ‖q.1‖ < 1 ∧ quadForm q.1 q.2 < quadForm p.1 p.2 + ε := by
  let A := {x : Pair m × Pair m | ‖(x.1 + x.2).1‖ < 1 ∧
    quadForm (x.1 + x.2).1 (x.1 + x.2).2 < quadForm x.1.1 x.1.2 + ε}
  have hsub : K ×ˢ ({0} : Set (Pair m)) ⊆ interior A := by
    rintro ⟨p,q⟩ ⟨hp,hq⟩
    change q = 0 at hq
    subst q
    have hn := hK' p hp
    have hsum : ContinuousAt (fun x : Pair m × Pair m => x.1 + x.2) (p,0) :=
      (continuous_fst.add continuous_snd).continuousAt
    have hc : ContinuousAt (fun x : Pair m => quadForm x.1 x.2) (p + 0) := by
      simpa only [add_zero] using quad_cont hn
    rw [mem_interior_iff_mem_nhds]
    have h1 : ∀ᶠ x : Pair m × Pair m in 𝓝 (p,0), ‖(x.1 + x.2).1‖ < 1 :=
      hsum.fst.norm.eventually_lt continuousAt_const (by simpa using hn)
    have h2 : ∀ᶠ x : Pair m × Pair m in 𝓝 (p,0),
        quadForm (x.1 + x.2).1 (x.1 + x.2).2 < quadForm x.1.1 x.1.2 + ε :=
      (hc.comp' (x := (p,0)) (f := fun x : Pair m × Pair m => x.1 + x.2) hsum).eventually_lt
        (((quad_cont hn).comp' (x := (p,0)) (f := fun x : Pair m × Pair m => x.1)
          (continuousAt_fst (p := (p,0)))).add (continuousAt_const (y := ε))) (by simp [hε])
    exact h1.and h2
  obtain ⟨U,V,_,hV,hU,hV0,hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton isOpen_interior hsub
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp hV 0 (hV0 rfl)
  refine ⟨δ,hδ,fun p hp q hq => ?_⟩
  have hab : (p,q-p) ∈ A :=
    interior_subset (hUV ⟨hU hp, hb (by simpa [Metric.mem_ball] using hq)⟩)
  simpa only [A, Set.mem_ofPred, add_sub_cancel] using hab


/-- The nonconstant part of the target vector is real-linear in the assignment.
The conjugated assignment in the recurrence precludes complex linearity. -/
def linearW (V : Inputs n m) : Inputs n m →L[ℝ] (Fin m → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := D.targetWZero V
    map_add' := by
      intro a b
      have hw (k : ℕ) (hk : k ≤ n) :
          D.wRevWithCenters V (a + b) 0 k hk =
          D.wRevWithCenters V a 0 k hk + D.wRevWithCenters V b 0 k hk := by
        induction k with
        | zero => simp [wRevWithCenters, Matrix.mulVec_add]
        | succ k ih =>
          simp only [wRevWithCenters, ih, squeezeW, Pi.add_apply, Pi.zero_apply, sub_zero,
            Matrix.mulVec_add, star_add]
          abel
      simp only [targetWZero, wZeroRev, hw, Matrix.mulVec_add]
    map_smul' := by
      intro r a
      have hw (k : ℕ) (hk : k ≤ n) :
          D.wRevWithCenters V (r • a) 0 k hk =
          r • D.wRevWithCenters V a 0 k hk := by
        induction k with
        | zero => simp [wRevWithCenters, Matrix.mulVec_smul]
        | succ k ih =>
          simp only [wRevWithCenters, ih, squeezeW, Pi.smul_apply, Pi.zero_apply, sub_zero,
            Matrix.mulVec_smul, star_smul, star_trivial, ← smul_add]
      simp only [targetWZero, wZeroRev, hw, Matrix.mulVec_smul, RingHom.id_apply] }

theorem affineW (V a : Inputs n m) :
    D.targetW V a = linearW D V a + D.targetW V 0 := by
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp (D.targetW_sub_zero_independent V a)

theorem target_pair_cont {z : Edges n m → ℂ} (hz : z ∈ closedPolydisk D.radii)
    (a : Inputs n m) :
    ContinuousAt (fun p : (Edges n m → ℂ) × Inputs n m =>
      (D.targetXi (pack p.1), D.targetW (pack p.1) p.2)) (z,a) := by
  have hc : ContinuousAt (fun y => linearW D (pack y)) z := by
    refine continuousAt_clm_apply.mpr (fun x => ?_)
    change ContinuousAt (fun y => D.targetWZero (pack y) x) z
    have he : (fun y => D.targetWZero (pack y) x) =
        fun y => D.targetW (pack y) x - D.targetW (pack y) 0 := by
      funext y
      have h : D.targetW (pack y) x - D.targetWZero (pack y) x =
          D.targetW (pack y) 0 := D.targetW_sub_zero_independent (pack y) x
      rw [← h]
      abel
    rw [he]
    exact (((D.targetW_analyticAt (D.pack_mem hz) x).comp (pack_analyticAt z)).continuousAt).sub
      (((D.targetW_analyticAt (D.pack_mem hz) 0).comp (pack_analyticAt z)).continuousAt)
  simp_rw [affineW D _ (Prod.snd _)]
  exact ((((D.targetXi_analyticAt (D.pack_mem hz)).comp
    (pack_analyticAt z)).continuousAt.comp' (x := (z,a)) (f := Prod.fst) continuousAt_fst).prodMk_nhds
      (((hc.comp' (x := (z,a)) (f := Prod.fst) continuousAt_fst).clm_apply continuousAt_snd).add
        (((D.targetW_analyticAt (D.pack_mem hz) 0).comp (pack_analyticAt z)).continuousAt.comp'
           (x := (z,a)) (f := Prod.fst) continuousAt_fst)))


/-- Perturbation tolerance uniform in bounded assignments. In particular,
neither the alphabet size nor the choice of a particular assignment enters δ. -/
theorem target_tolerance (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ closedPolydisk D.radii, ∀ a : Inputs n m, ‖a‖ ≤ R →
      ∀ (Z : Matrix (Fin m) (Fin m) ℂ) (y : Fin m → ℂ),
        ‖Z - D.targetXi (pack z)‖ < δ → ‖y - D.targetW (pack z) a‖ < δ →
        ‖Z‖ < 1 ∧ quadForm Z y < quadForm (D.targetXi (pack z)) (D.targetW (pack z) a) + ε := by
  let f : (Edges n m → ℂ) × Inputs n m → Pair m := fun p =>
    (D.targetXi (pack p.1), D.targetW (pack p.1) p.2)
  let K := (closedPolydisk D.radii) ×ˢ Metric.closedBall (0 : Inputs n m) R
  have hc : ContinuousOn f K := fun p hp =>
    (target_pair_cont D hp.1 p.2).continuousWithinAt
  have hk : IsCompact K := (isCompact_closedPolydisk D.radii).prod (isCompact_closedBall _ _)
  have hn : ∀ q ∈ f '' K, ‖q.1‖ < 1 := by
    rintro _ ⟨p,hp,rfl⟩
    exact (D.targetXi_symm_and_opNorm_lt_one (D.pack_mem hp.1)).2
  obtain ⟨δ,hδ,ha⟩ := perturb_uniform (hk.image_of_continuousOn hc) hn hε
  refine ⟨δ,hδ,fun z hz a hR Z y hZ hy => ?_⟩
  have hm : (z,a) ∈ K := ⟨hz, by simpa [Metric.mem_closedBall] using hR⟩
  refine ha (f (z,a)) ⟨(z,a),hm,rfl⟩ (Z,y) ?_
  rw [Prod.norm_def]
  exact max_lt hZ hy


theorem a_bounded : ∃ R : ℝ, ∀ u, ‖S.a u‖ ≤ R := by
  refine ⟨‖S.x‖ + 1, fun u => le_trans (norm_add_le _ _) (add_le_add (norm_le_pi_norm S.x _) ?_)⟩
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  exact fun i => (S.w_unit u.2 j i).le

/-- Finite assignment form of Lemma A4(i). The phase is produced from
the distribution. For this statement the distribution is fixed first. -/
theorem finite_logCost_bound (C₀ : ℝ) {η : ℝ} (hη : 0 < η)
    (hdisc : S.discrepancy D ≤ 2 * η / 3) :
    ∃ (P : MvPolynomial (Edges n m) ℂ) (M₀ δ : ℝ), P.coeff 0 = 0 ∧
      (∀ z, phaseMultiplier P z 1 = 1) ∧ 0 < δ ∧
      ∀ (b : ℕ), 2 ≤ b → 4 * (m : ℝ) * Real.log (b : ℝ) ≤ (b : ℝ) * η / 3 →
      ∀ z, D.onPolytorus (pack z) →
      ∀ M : ℝ, M₀ ≤ M → ∀ d : ℂ, ‖d‖ ≤ Real.exp (-M) →
      ∀ (y : X × W → Fin m → ℂ) (Z : Matrix (Fin m) (Fin m) ℂ), Zᵀ = Z →
      ‖(Real.exp (-2 * C₀) : ℂ) • Z - D.targetXi (pack z)‖ < δ →
      (∀ u, ‖(Real.exp (-C₀) : ℂ) • y u - D.targetW (pack z) (S.a u)‖ < δ) →
      phaseMultiplier P z d ≠ 0 ∧
        ∑ u, S.p u * logCost C₀ b (phaseMultiplier P z d) (y u) Z ≤
          (b : ℝ) * (S.charge D + η) := by
  obtain ⟨R,hR⟩ := S.a_bounded
  obtain ⟨δ,hδ,ht⟩ := target_tolerance D R (show 0 < η / 3 by positivity)
  obtain ⟨P,M₀,hP,hP1,hphase⟩ := D.phase_poly S.p S.a (show 0 < η / 6 by positivity)
  refine ⟨P,M₀,δ,hP,hP1,hδ,fun b hb hlarge z hz M hM d hd y Z hZ hΞ hy => ?_⟩
  have he : z ∈ closedPolydisk D.radii := fun e => hz.inClosedPolydisk e.1 e.2
  obtain ⟨hne,happrox⟩ := hphase M hM z he d hd
  have hq (u : X × W) := ht z he (S.a u) (hR u) _ _ hΞ (hy u)
  have hn : Nonempty (X × W) := by
    by_contra! h
    simpa using S.p_sum
  obtain ⟨u⟩ := hn
  refine ⟨hne,S.logCost_average D C₀ hb hlarge hne happrox y hZ (hq u).1 (fun t => (hq t).2) ?_⟩
  linarith only [S.finite_average D hz, hdisc]

end TwoBand.Archimedean.CascadeData.Sample
