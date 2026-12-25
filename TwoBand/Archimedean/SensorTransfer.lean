import TwoBand.Archimedean.SeedAverage

/-!
# Structured transfer for the polynomial sensor

We factor the two required edge multipliers outside the analytic matrix
that will be approximated. Thus every term of the nonlinear transmission
has both edge factors even after an arbitrary polynomial substitution.
At parameter zero the exact transfer gives the uncentered target, and
at parameter one all corrections vanish.
-/

noncomputable section
set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator Classical
open Filter Topology
namespace TwoBand.Archimedean.CascadeData.Transfer

open Noise (Mat Vec)

variable {m n : ℕ}

def middle (N : NodeData m) (Λ X : Mat m) : Mat m :=
  X * Λᵀ * (1 + N.C * (Λ * X * Λᵀ))⁻¹

def transmit (N : NodeData m) (L Λ : Mat m) (v : Vec m) (R : Mat m) : Mat m :=
  N.U * Λ * L - Matrix.diagonal v - N.U * Λ * R * N.C * Λ * L

def localP (N : NodeData m) (Λ R : Mat m) : Mat m := -(N.U * Λ * R * N.C * N.U⁻¹)

def localQ (N : NodeData m) (Λ R : Mat m) : Mat m := N.U * Λ * R * matConj N.U⁻¹

/-- Single-step transfer with both transmission factors visible. -/
theorem step (N : NodeData m) (L Λ X : Mat m) (v : Vec m)
    (hΛ : ‖Λ‖ ≤ 1) (hX : ‖X‖ < 1) (a s : Vec m) :
    let Ξ := Λ * X * Λᵀ
    let h := N.U⁻¹ *ᵥ a
    let R := middle N Λ X
    N.L⁻¹ *ᵥ squeezeW N.T Ξ N.C (Λ *ᵥ (L *ᵥ s) + h + Ξ *ᵥ star h) =
      a + Matrix.diagonal v *ᵥ s +
        (transmit N L Λ v R *ᵥ s + localP N Λ R *ᵥ a + localQ N Λ R *ᵥ star a) := by
  intro Ξ h R
  have ht := eq_A4_transfer N.U_isUnit N.L_isUnit N.C_opNorm_lt_one
    (opNorm_mul_transpose_lt_one hΛ hX) a (Λ *ᵥ (L *ᵥ s))
  have hr : N.U * Ξ * (1 + N.C * Ξ)⁻¹ = N.U * Λ * R := by
    simp only [Ξ, R, middle, Matrix.mul_assoc]
  rw [squeezeW, Matrix.mulVec_mulVec]
  change (N.L⁻¹ * (N.T * (squeezeJ Ξ N.C)⁻¹)) *ᵥ _ = _
  refine ht.trans ?_
  change a + N.U *ᵥ (Λ *ᵥ (L *ᵥ s)) +
    (N.U * Ξ * (1 + N.C * Ξ)⁻¹) *ᵥ (star h - N.C *ᵥ (Λ *ᵥ (L *ᵥ s) + h)) = _
  rw [hr]
  simp only [h, transmit, localP, localQ, Matrix.mulVec_sub, Matrix.mulVec_add,
    Matrix.neg_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, matConj_mulVec]
  abel

variable (D : CascadeData n m)

def current (j : Fin n) : Fin (n+1) := j.succ

def rem (j : Fin n) := n - (j.1 + 1)

def transferMatrix (V : Inputs n m) (j : Fin n) : Mat m :=
  middle (D.nodes j) (D.edgeDiag V (current j)) (D.xiRev V (rem j) (Nat.sub_le _ _))

def A (V : Inputs n m) (R : Fin n → Mat m) (j : Fin n) : Mat m :=
  transmit (D.nodes j) (D.edgeL (current j)) (D.edgeDiag V (current j)) (V (current j)) (R j)

def P (V : Inputs n m) (R : Fin n → Mat m) (j : Fin n) : Mat m :=
  localP (D.nodes j) (D.edgeDiag V (current j)) (R j)

def Q (V : Inputs n m) (R : Fin n → Mat m) (j : Fin n) : Mat m :=
  localQ (D.nodes j) (D.edgeDiag V (current j)) (R j)

def sensor (V a : Inputs n m) (d : ℂ) (R : Fin n → Mat m) : Vec m :=
  perturbedSensorRev V a d (A D V R) (P D V R) (Q D V R) n le_rfl

theorem sensor_at_one (V a : Inputs n m) (R : Fin n → Mat m) :
    sensor D V a 1 R = origSensorRev V a n le_rfl :=
  perturbedSensorRev_at_one V a _ _ _ n le_rfl

lemma edgeL_cast (j : Fin n) : D.edgeL j.castSucc = (D.nodes j).L := by
  simp [edgeL, j.isLt]

theorem rev_exact {V : Inputs n m} (hV : D.inClosedPolydisk V)
    (a : Inputs n m) (k : ℕ) (hk : k ≤ n) :
    let R := transferMatrix D V
    D.edgeL ⟨n-k,by omega⟩ *ᵥ perturbedSensorRev V a 0
      (A D V R) (P D V R) (Q D V R) k hk = D.wZeroRev V a k hk := by
  intro R
  induction k with
  | zero => simp [wZeroRev, wRevWithCenters, perturbedSensorRev, edgeL]
  | succ k ih =>
    let j : Fin n := ⟨n-(k+1),by omega⟩
    let j' : Fin (n+1) := ⟨n-k, by omega⟩
    let t := perturbedSensorRev V a 0 (A D V R) (P D V R) (Q D V R) k (by omega)
    have hre : rem j = k := by unfold rem j; dsimp; omega
    have hc : current j = j' := by ext; simp [current,j,j']; omega
    have hr : R j = middle (D.nodes j) (D.edgeDiag V j') (D.xiRev V k (by omega)) := by
      unfold R transferMatrix
      simp only [hc]
      congr 2
    have he := step (D.nodes j) (D.edgeL j') (D.edgeDiag V j')
      (D.xiRev V k (by omega)) (V j') (D.edgeDiag_opNorm_le_one hV j')
      (D.xiRev_symm_and_opNorm_lt_one hV k (by omega)).2 (a j.castSucc) t
    have hw : D.edgeL j' *ᵥ t = D.wRevWithCenters V a 0 k (by omega) := ih (by omega)
    have hL : IsUnit (D.nodes j).L.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (D.nodes j).L_isUnit
    dsimp only at he
    rw [hw] at he
    have hback := congrArg (fun x => (D.nodes j).L *ᵥ x) he.symm
    conv_rhs at hback => rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hL, Matrix.one_mulVec]
    have hl : D.edgeL ⟨n-(k+1),by omega⟩ = (D.nodes j).L := edgeL_cast D j
    rw [hl, perturbedSensorRev, wZeroRev, wRevWithCenters]
    change (D.nodes j).L *ᵥ (a j.castSucc + Matrix.diagonal (V j') *ᵥ t +
      (1-0 : ℂ) • (A D V R j *ᵥ t + P D V R j *ᵥ a j.castSucc +
      Q D V R j *ᵥ star (a j.castSucc))) = _
    simp only [A,P,Q,hc,hr,sub_zero,one_smul,Pi.zero_apply]
    exact hback

theorem sensor_exact {V : Inputs n m} (hV : D.inClosedPolydisk V) (a : Inputs n m) :
    D.edgeDiag V 0 *ᵥ (D.edgeL 0 *ᵥ sensor D V a 0 (transferMatrix D V)) =
      D.targetWZero V a := by
  have ht := rev_exact D hV a n le_rfl
  have hidx : (⟨n-n,by omega⟩ : Fin (n+1)) = 0 := by ext; simp
  rw [hidx] at ht
  exact congrArg (fun v => D.edgeDiag V 0 *ᵥ v) ht


abbrev Vars (n m : ℕ) := Edges n m → ℂ

theorem analytic_transfer {V : Inputs n m} (hV : D.inClosedPolydisk V) (j : Fin n) :
    AnalyticAt ℂ (fun W => transferMatrix D W j) V := by
  let X := fun W => D.xiRev W (rem j) (Nat.sub_le _ _)
  let Λ := fun W => D.edgeDiag W (current j)
  let N := D.nodes j
  have hx : AnalyticAt ℂ X V := D.xiRev_analyticAt hV (rem j) (Nat.sub_le _ _)
  have he : AnalyticAt ℂ Λ V := D.edgeDiag_analyticAt V _
  have ht : AnalyticAt ℂ (fun W => (Λ W)ᵀ) V := by
    have eq : (fun W => (Λ W)ᵀ) = Λ := funext fun _ => Matrix.diagonal_transpose _
    exact eq.symm ▸ he
  let F := fun W => 1 + N.C * (Λ W * X W * (Λ W)ᵀ)
  have hF : AnalyticAt ℂ F V :=
    analyticAt_const.fun_add (analyticAt_const.fun_mul ((he.fun_mul hx).fun_mul ht))
  have hu : IsUnit (F V) := isUnit_one_add_C_mul_Xi
    (opNorm_mul_transpose_lt_one (D.edgeDiag_opNorm_le_one hV _)
      (D.xiRev_symm_and_opNorm_lt_one hV _ _).2) N.C_opNorm_lt_one
  have hi : AnalyticAt ℂ (fun W => (F W)⁻¹) V := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    exact (analyticAt_inverse (𝕜 := ℂ) hu.unit).comp (f := F) hF
  exact (hx.fun_mul ht).fun_mul hi

def mask (j : Fin n) (z : Vars n m) : Vars n m :=
  fun e => if j.val < e.1.val then z e else 0

lemma mask_mem (j : Fin n) {z : Vars n m} (hz : z ∈ closedPolydisk D.radii) :
    mask j z ∈ closedPolydisk D.radii := by
  intro e
  unfold mask
  split_ifs
  · exact hz e
  · rw [norm_zero]
    exact (D.radii_pos e).le

lemma diag_mask (j : Fin n) (z : Vars n m) (t : Fin (n+1)) (h : j.val < t.val) :
    D.edgeDiag (pack (mask j z)) t = D.edgeDiag (pack z) t := by
  simp [edgeDiag, pack, mask, h]

lemma xi_mask (j : Fin n) (z : Vars n m) (k : ℕ) (hk : k ≤ n)
    (h : k ≤ rem j) :
    D.xiRev (pack (mask j z)) k hk = D.xiRev (pack z) k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : j.val < n-k := by unfold rem at h; omega
    simp only [xiRev, ih (by omega) (by omega), diag_mask D j z ⟨n-k,by omega⟩ hlt]

lemma transfer_mask (j : Fin n) (z : Vars n m) :
    transferMatrix D (pack (mask j z)) j = transferMatrix D (pack z) j := by
  unfold transferMatrix
  exact congrArg₂ (middle (D.nodes j)) (diag_mask D j z (current j) (Nat.lt_succ_self _))
    (xi_mask D j z (rem j) (Nat.sub_le _ _) le_rfl)

abbrev MiddlePoly (n m : ℕ) := Fin n → Fin m → Fin m → MvPolynomial (Edges n m) ℂ

def evalMid (B : MiddlePoly n m) (z : Vars n m) (j : Fin n) : Mat m :=
  Matrix.of fun i k => MvPolynomial.eval (mask j z) (B j i k)

/-- Each edge's middle polynomial is evaluated only in that edge and later
edges. Truncation does not introduce a dependence on any earlier edge. -/
theorem middle_poly {ε : ℝ} (hε : 0 < ε) :
    ∃ B : MiddlePoly n m, ∀ z ∈ closedPolydisk D.radii, ∀ j i k,
      ‖evalMid B z j i k - transferMatrix D (pack z) j i k‖ < ε := by
  let F := fun j i k (z : Vars n m) => transferMatrix D (pack z) j i k
  have ha (j : Fin n) (i k : Fin m) : AnalyticOnNhd ℂ (F j i k) (closedPolydisk D.radii) := by
    intro z hz
    exact ((Matrix.entryLinearMap ℂ ℂ i k).toContinuousLinearMap.analyticAt _).comp
      ((analytic_transfer D (D.pack_mem hz) j).comp (pack_analyticAt z))
  choose B _ herr using fun j i k => polydisk_taylor_approx D.radii_pos
    (isOpen_analyticAt ℂ (F j i k)) (fun _ hz => ha j i k _ hz) (fun _ hz => hz) hε
  refine ⟨B,fun z hz j i k => ?_⟩
  have h := herr j i k (mask j z) (mask_mem D j hz)
  simp only [F, transfer_mask] at h
  rw [norm_sub_rev]
  exact h


def scaledRow (C₀ : ℝ) (V : Inputs n m) : Mat m :=
  (Real.exp C₀ : ℂ) • (D.edgeDiag V 0 * D.edgeL 0)

def output (C₀ : ℝ) (V a : Inputs n m) (d : ℂ) (R : Fin n → Mat m) (r : Vec m) : Vec m :=
  let v := sensor D V a d R
  let L := Matrix.diagonal (V 0)
  L *ᵥ v + (1-d) • ((scaledRow D C₀ V - L) *ᵥ v + r)

theorem output_at_one (C₀ : ℝ) (V a : Inputs n m) (R : Fin n → Mat m) (r : Vec m) :
    output D C₀ V a 1 R r = Matrix.diagonal (V 0) *ᵥ origSensorRev V a n le_rfl := by
  simp [output, sensor_at_one]

def center (C₀ : ℝ) (V : Inputs n m) : Vec m :=
  (Real.exp C₀ : ℂ) • D.targetW V 0

theorem output_exact (C₀ : ℝ) {V : Inputs n m} (hV : D.inClosedPolydisk V)
    (a : Inputs n m) :
    (Real.exp (-C₀) : ℂ) • output D C₀ V a 0 (transferMatrix D V) (center D C₀ V) =
      D.targetW V a := by
  have he : D.targetW V a - D.targetWZero V a = D.targetW V 0 :=
    D.targetW_sub_zero_independent V a
  have hcancel : (Real.exp (-C₀) : ℂ) * (Real.exp C₀ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  rw [output]
  simp only [sub_zero, one_smul, Matrix.sub_mulVec, scaledRow, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, sensor_exact D hV, center ]
  rw [← he, smul_sub]
  have hs : ∀ v : Vec m, (Real.exp (-C₀) : ℂ) • ((Real.exp C₀ : ℂ) • v) = v := by
    intro v
    rw [smul_smul, hcancel, one_smul]
  simp only [smul_add, smul_sub, hs]
  abel

section Continuous
variable {Y : Type} [TopologicalSpace Y]

private lemma sensor_cont_aux (V a : Y → Inputs n m) (d : Y → ℂ)
    (B P Q : Y → Fin n → Mat m) (hV : Continuous V) (ha : Continuous a)
    (hd : Continuous d) (hB : Continuous B) (hP : Continuous P) (hQ : Continuous Q)
    (k : ℕ) (hk : k ≤ n) :
    Continuous (fun t => perturbedSensorRev (V t) (a t) (d t) (B t) (P t) (Q t) k hk) := by
  induction k with
  | zero =>
    simp only [perturbedSensorRev]
    exact (continuous_apply _).comp ha
  | succ k ih =>
    have hv := ih (by omega)
    simp only [perturbedSensorRev]
    exact (((continuous_apply _).comp ha).add
      (((continuous_apply _).comp hV).matrix_diagonal.matrix_mulVec hv)).add
        ((continuous_const.sub hd).smul
          (((((continuous_apply _).comp hB).matrix_mulVec hv).add
            (((continuous_apply _).comp hP).matrix_mulVec ((continuous_apply _).comp ha))).add
            (((continuous_apply _).comp hQ).matrix_mulVec (((continuous_apply _).comp ha).star))))

theorem output_cont (C₀ : ℝ) (V a : Y → Inputs n m) (d : Y → ℂ)
    (R : Y → Fin n → Mat m) (r : Y → Vec m) (hV : Continuous V) (ha : Continuous a)
    (hd : Continuous d) (hR : Continuous R) (hr : Continuous r) :
    Continuous (fun t => output D C₀ (V t) (a t) (d t) (R t) (r t)) := by
  have he (j : Fin (n+1)) : Continuous (fun t => D.edgeDiag (V t) j) :=
    (continuous_iff_continuousAt.mpr fun W => (D.edgeDiag_analyticAt W j).continuousAt).comp hV
  have hA : Continuous (fun t => A D (V t) (R t)) := by
    refine continuous_pi fun j => ?_
    have hΛ := he (current j)
    have hVj := (continuous_apply (current j)).comp hV
    have hRj := (continuous_apply j).comp hR
    unfold A transmit
    fun_prop
  have hP : Continuous (fun t => P D (V t) (R t)) := by
    refine continuous_pi fun j => ?_
    have hΛ := he (current j)
    have hRj := (continuous_apply j).comp hR
    unfold P localP
    fun_prop
  have hQ : Continuous (fun t => Q D (V t) (R t)) := by
    refine continuous_pi fun j => ?_
    have hΛ := he (current j)
    have hRj := (continuous_apply j).comp hR
    unfold Q localQ
    fun_prop
  have hs : Continuous (fun t => sensor D (V t) (a t) (d t) (R t)) :=
    sensor_cont_aux _ _ _ _ _ _ hV ha hd hA hP hQ n le_rfl
  have hL : Continuous (fun t => Matrix.diagonal (V t 0)) :=
    ((continuous_apply _).comp hV).matrix_diagonal
  have hS : Continuous (fun t => scaledRow D C₀ (V t)) :=
    (continuous_const (y := (Real.exp C₀ : ℂ))).smul ((he 0).mul (continuous_const (y := D.edgeL 0)))
  exact (hL.matrix_mulVec hs).add
    ((continuous_const.sub hd).smul (((hS.sub hL).matrix_mulVec hs).add hr))

end Continuous


private theorem uniform_at_compact {Y Z : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    {K : Set Y} (hK : IsCompact K) {f : Y → Z} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ K, ∀ q : Y, ‖q - p‖ < δ → ‖f q - f p‖ < ε := by
  let A := {x : Y × Y | ‖f (x.1 + x.2) - f x.1‖ < ε}
  have ho : IsOpen A := isOpen_lt
    (((hf.comp (continuous_fst.add continuous_snd)).sub (hf.comp continuous_fst)).norm)
    continuous_const
  have hsub : K ×ˢ ({0} : Set Y) ⊆ A := by
    rintro ⟨p,q⟩ ⟨_,hq⟩
    change q = 0 at hq
    subst q
    simpa [A] using hε
  obtain ⟨U,V,_,hV,hU,hV0,hUV⟩ := generalized_tube_lemma hK isCompact_singleton ho hsub
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp hV 0 (hV0 rfl)
  refine ⟨δ,hδ,fun p hp q hq => ?_⟩
  have hab : (p,q-p) ∈ A :=
    hUV ⟨hU hp, hb (by simpa [Metric.mem_ball] using hq)⟩
  simpa only [A, Set.mem_ofPred, add_sub_cancel] using hab

abbrev Raw (n m : ℕ) := Fin n → Fin m → Fin m → ℂ

abbrev State (n m : ℕ) :=
  Inputs n m × Inputs n m × ℂ × Raw n m × Vec m

def base (C₀ : ℝ) (p : Vars n m × Inputs n m) : State n m :=
  (pack p.1, p.2, 0, fun j i k => transferMatrix D (pack p.1) j i k, center D C₀ (pack p.1))

def readout (C₀ : ℝ) (p : State n m) : Vec m :=
  (Real.exp (-C₀) : ℂ) • output D C₀ p.1 p.2.1 p.2.2.1
    (fun j => Matrix.of (p.2.2.2.1 j)) p.2.2.2.2

theorem readout_cont (C₀ : ℝ) : Continuous (readout D C₀) := by
  have hR : Continuous (fun p : State n m => fun j => Matrix.of (p.2.2.2.1 j)) :=
    continuous_pi fun j => ((continuous_apply j).comp continuous_snd.snd.snd.fst).matrixOf
  exact (continuous_const (y := (Real.exp (-C₀) : ℂ))).smul
    (output_cont D C₀ _ _ _ _ _ continuous_fst continuous_snd.fst continuous_snd.snd.fst hR
      continuous_snd.snd.snd.snd)

set_option maxHeartbeats 450000 in
theorem base_cont (C₀ : ℝ) {z : Vars n m} (hz : z ∈ closedPolydisk D.radii) (a : Inputs n m) :
    ContinuousAt (base D C₀) (z,a) := by
  have hp : ContinuousAt (fun p : Vars n m × Inputs n m => pack p.1) (z,a) :=
    (pack_analyticAt z).continuousAt.comp' (x := (z,a)) (f := Prod.fst) continuousAt_fst
  have hc : ContinuousAt (fun p : Vars n m × Inputs n m => center D C₀ (pack p.1)) (z,a) :=
    (continuousAt_const (y := (Real.exp C₀ : ℂ))).smul
      ((D.targetW_analyticAt (D.pack_mem hz) 0).continuousAt.comp'
        (x := (z,a)) (f := fun p => pack p.1) hp)
  have hR : ContinuousAt (fun p : Vars n m × Inputs n m =>
      fun j i k => transferMatrix D (pack p.1) j i k) (z,a) := by
    refine continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun k => ?_
    have hj : AnalyticAt ℂ (fun y => transferMatrix D (pack y) j i k) z :=
      ((Matrix.entryLinearMap ℂ ℂ i k).toContinuousLinearMap.analyticAt _).comp
        ((analytic_transfer D (D.pack_mem hz) j).comp (pack_analyticAt z))
    exact hj.continuousAt.comp' (x := (z,a)) (f := Prod.fst) continuousAt_fst
  exact hp.prodMk_nhds (continuousAt_snd.prodMk_nhds
    (continuousAt_const.prodMk_nhds (hR.prodMk_nhds hc)))

/-- Uniform in all bounded assignments, including complex unit noises.
The matrix errors are measured entrywise so each middle entry can be
approximated by a scalar polynomial. -/
theorem output_uniform (C₀ R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ closedPolydisk D.radii, ∀ a : Inputs n m, ‖a‖ ≤ R →
      ∀ (d : ℂ) (B : Fin n → Mat m) (r : Vec m), ‖d‖ < δ →
      (∀ j i k, ‖B j i k - transferMatrix D (pack z) j i k‖ < δ) →
      (∀ i, ‖r i - center D C₀ (pack z) i‖ < δ) →
      ‖(Real.exp (-C₀) : ℂ) • output D C₀ (pack z) a d B r -
        D.targetW (pack z) a‖ < ε := by
  let K := (closedPolydisk D.radii) ×ˢ Metric.closedBall (0 : Inputs n m) R
  have hc : ContinuousOn (base D C₀) K := fun p hp =>
    (base_cont D C₀ hp.1 p.2).continuousWithinAt
  have hk : IsCompact K := (isCompact_closedPolydisk D.radii).prod (isCompact_closedBall _ _)
  obtain ⟨δ,hδ,ht⟩ := uniform_at_compact (hk.image_of_continuousOn hc) (readout_cont D C₀) hε
  refine ⟨δ,hδ,fun z hz a ha d B r hd hB hr => ?_⟩
  have hm : (z,a) ∈ K := ⟨hz, by simpa [Metric.mem_closedBall] using ha⟩
  let q : State n m := (pack z,a,d,fun j i k => B j i k,r)
  have he : readout D C₀ (base D C₀ (z,a)) = D.targetW (pack z) a :=
    output_exact D C₀ (D.pack_mem hz) a
  rw [← he]
  refine ht _ ⟨(z,a),hm,rfl⟩ q ?_
  simp only [q,base,Prod.mk_sub_mk,sub_self,sub_zero,Prod.norm_mk,norm_zero,max_lt_iff,
    pi_norm_lt_iff hδ,Pi.sub_apply]
  exact ⟨hδ,hδ,hd,hB,hr⟩

end TwoBand.Archimedean.CascadeData.Transfer
