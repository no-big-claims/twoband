import TwoBand.Archimedean.PolyDeform

/-!
# Analyticity of the cascade deformation

The inverse in the quadratic change of variables is analytic at each point of
the closed polydisk by the strict contraction bound. In the recursion, conjugation
acts only on constants. This distinction matters for constructing the polynomial
that removes the averaged phase in §5.4.
-/
noncomputable section
set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator Classical
open Filter Topology
namespace TwoBand.Archimedean.CascadeData

variable {m n : ℕ}

private abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
private abbrev Vec (m : ℕ) := Fin m → ℂ

section MatrixLemmas
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}

private theorem anEntry {F : E → Mat m} (h : AnalyticAt ℂ F z) (i j : Fin m) :
    AnalyticAt ℂ (fun x => F x i j) z :=
  ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _).comp h

private theorem anCoord {F : E → Vec m} (h : AnalyticAt ℂ F z) (i : Fin m) :
    AnalyticAt ℂ (fun x => F x i) z :=
  analyticAt_pi_iff.mp h i

private theorem anSum {I : Type} [Fintype I] {F : E → I → ℂ}
    (h : ∀ i, AnalyticAt ℂ (fun x => F x i) z) :
    AnalyticAt ℂ (fun x => ∑ i, F x i) z := by
  rw [show (fun x => ∑ i, F x i) = ∑ i, (fun x => F x i) by funext; simp only [Finset.sum_apply]]
  exact Finset.univ.analyticAt_sum (f := fun i x => F x i) (fun i _ => h i)

private theorem anDot {F G : E → Vec m} (h : AnalyticAt ℂ F z) (h' : AnalyticAt ℂ G z) :
    AnalyticAt ℂ (fun x => F x ⬝ᵥ G x) z :=
  anSum (F := fun x i => F x i * G x i) fun i => (anCoord h i).fun_mul (anCoord h' i)

private theorem anMulVec {F : E → Mat m} {G : E → Vec m}
    (h : AnalyticAt ℂ F z) (h' : AnalyticAt ℂ G z) :
    AnalyticAt ℂ (fun x => F x *ᵥ G x) z := by
  apply analyticAt_pi_iff.mpr
  intro i
  exact anSum (F := fun x j => F x i j * G x j)
    fun j => (anEntry h i j).fun_mul (anCoord h' j)

private theorem anInv {F : E → Mat m} (h : AnalyticAt ℂ F z) (hu : IsUnit (F z)) :
    AnalyticAt ℂ (fun x => (F x)⁻¹) z := by
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact (analyticAt_inverse (𝕜 := ℂ) hu.unit).comp (f := F) h

private theorem anJ {F : E → Mat m} (h : AnalyticAt ℂ F z)
    (hn : ‖F z‖ < 1) (N : NodeData m) :
    AnalyticAt ℂ (fun x => (squeezeJ (F x) N.C)⁻¹) z :=
  anInv (analyticAt_const.fun_add (h.fun_mul analyticAt_const))
    (squeezeJ_isUnit hn N.C_opNorm_lt_one)

private theorem anStep {F : E → Mat m} {G : E → Vec m} (h : AnalyticAt ℂ F z)
    (h' : AnalyticAt ℂ G z) (hn : ‖F z‖ < 1) (N : NodeData m) (v : Vec m) :
    AnalyticAt ℂ (fun x => nodeStepHolomorphic N.C v (G x) (F x)) z := by
  have ht := anMulVec h (analyticAt_const (v := star v))
  have hw := (h'.fun_add (analyticAt_const (v := v))).fun_add ht
  have h2 : AnalyticAt ℂ (fun x => (2 : ℂ) • G x) z :=
    (analyticAt_const (v := (2 : ℂ))).smul h'
  exact (anDot analyticAt_const ((h2.fun_add analyticAt_const).fun_add ht)).fun_sub
    (anDot hw (anMulVec (analyticAt_const.fun_mul (anJ h hn N)) hw))

end MatrixLemmas

variable (D : CascadeData n m)

abbrev Inputs (n m : ℕ) := Fin (n+1) → Fin m → ℂ

theorem edgeDiag_analyticAt (V : Inputs n m) (j : Fin (n+1)) :
    AnalyticAt ℂ (fun W => D.edgeDiag W j) V := by
  let L : Inputs n m →ₗ[ℂ] Mat m := {
    toFun := fun W => D.edgeDiag W j
    map_add' := by
      intro x y
      ext i k
      by_cases h : i = k
      · subst k; simp [edgeDiag, mul_add]
      · simp [edgeDiag, Matrix.diagonal_apply_ne _ h]
    map_smul' := by
      intro r x
      ext i k
      by_cases h : i = k
      · subst k; simp [edgeDiag]; ring
      · simp [edgeDiag, Matrix.diagonal_apply_ne _ h] }
  exact L.toContinuousLinearMap.analyticAt _

private theorem anIn {V : Inputs n m} {F : Inputs n m → Mat m}
    (h : AnalyticAt ℂ F V) (j : Fin (n+1)) :
    AnalyticAt ℂ (fun W => D.edgeDiag W j * F W * (D.edgeDiag W j)ᵀ) V := by
  have ha := D.edgeDiag_analyticAt V j
  have ht : (fun W => (D.edgeDiag W j)ᵀ) = fun W => D.edgeDiag W j := by
    funext W; exact Matrix.diagonal_transpose _
  exact (ha.fun_mul h).fun_mul (ht.symm ▸ ha)

theorem xiRev_analyticAt {V : Inputs n m} (hV : D.inClosedPolydisk V)
    (k : ℕ) (hk : k ≤ n) : AnalyticAt ℂ (fun W => D.xiRev W k hk) V := by
  induction k with
  | zero => simp only [xiRev]; exact analyticAt_const
  | succ k ih =>
    let j : Fin (n+1) := ⟨n-k,by omega⟩
    let N := D.nodes ⟨n-(k+1),by omega⟩
    have hu := anJ (D.anIn (ih (by omega)) j)
      (opNorm_mul_transpose_lt_one (D.edgeDiag_opNorm_le_one hV j)
        (D.xiRev_symm_and_opNorm_lt_one hV k (by omega)).2) N
    simp only [xiRev, squeezeXi]
    exact ((analyticAt_const.fun_mul hu).fun_mul
      ((D.anIn (ih (by omega)) j).fun_add analyticAt_const)).fun_mul analyticAt_const

theorem wRevWithCenters_analyticAt {V : Inputs n m} (hV : D.inClosedPolydisk V)
    (a : Inputs n m) (μ : Fin n → Fin m → ℂ) (k : ℕ) (hk : k ≤ n) :
    AnalyticAt ℂ (fun W => D.wRevWithCenters W a μ k hk) V := by
  induction k with
  | zero => simp only [wRevWithCenters]; exact analyticAt_const
  | succ k ih =>
    let j : Fin (n+1) := ⟨n-k,by omega⟩
    let N := D.nodes ⟨n-(k+1),by omega⟩
    have hx := D.anIn (D.xiRev_analyticAt hV k (by omega)) j
    have hu := anJ hx
      (opNorm_mul_transpose_lt_one (D.edgeDiag_opNorm_le_one hV j)
        (D.xiRev_symm_and_opNorm_lt_one hV k (by omega)).2) N
    have hw := anMulVec (D.edgeDiag_analyticAt V j) (ih (by omega))
    simp only [wRevWithCenters, squeezeW]
    exact anMulVec (analyticAt_const.fun_mul hu)
      ((hw.fun_add analyticAt_const).fun_add (anMulVec hx analyticAt_const))

theorem phaseRev_analyticAt {V : Inputs n m} (hV : D.inClosedPolydisk V)
    (a : Inputs n m) (k : ℕ) (hk : k ≤ n) :
    AnalyticAt ℂ (fun W => D.phaseRev W a k hk) V := by
  induction k with
  | zero => simp only [phaseRev]; exact analyticAt_const
  | succ k ih =>
    let j : Fin (n+1) := ⟨n-k,by omega⟩
    let N := D.nodes ⟨n-(k+1),by omega⟩
    have hx := D.anIn (D.xiRev_analyticAt hV k (by omega)) j
    have hw := anMulVec (D.edgeDiag_analyticAt V j)
      (D.wRevWithCenters_analyticAt hV a (fun i => (D.nodes i).μ) k (by omega))
    simp only [phaseRev]
    exact (ih (by omega)).fun_add ((anStep hx hw
      (opNorm_mul_transpose_lt_one (D.edgeDiag_opNorm_le_one hV j)
        (D.xiRev_symm_and_opNorm_lt_one hV k (by omega)).2) N _).fun_sub analyticAt_const)

theorem targetXi_analyticAt {V : Inputs n m} (hV : D.inClosedPolydisk V) :
    AnalyticAt ℂ D.targetXi V :=
  D.anIn (D.xiRev_analyticAt hV n le_rfl) 0

theorem targetW_analyticAt {V : Inputs n m} (hV : D.inClosedPolydisk V) (a : Inputs n m) :
    AnalyticAt ℂ (fun W => D.targetW W a) V :=
  anMulVec (D.edgeDiag_analyticAt V 0)
    (D.wRevWithCenters_analyticAt hV a (fun i => (D.nodes i).μ) n le_rfl)

theorem phaseAsn_analyticAt {V : Inputs n m} (hV : D.inClosedPolydisk V) (a : Inputs n m) :
    AnalyticAt ℂ (fun W => D.phaseAsn W a) V :=
  D.phaseRev_analyticAt hV a n le_rfl


abbrev Edges (n m : ℕ) := Fin (n+1) × Fin m

def radii (e : Edges n m) : ℝ := Real.exp (D.ρ e.1 e.2)

lemma radii_pos (e : Edges n m) : 0 < D.radii e := Real.exp_pos _

def pack (z : Edges n m → ℂ) : Inputs n m := fun j i => z (j,i)

theorem pack_analyticAt (z : Edges n m → ℂ) : AnalyticAt ℂ pack z := by
  let L : (Edges n m → ℂ) →ₗ[ℂ] Inputs n m := {
    toFun := pack
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  exact L.toContinuousLinearMap.analyticAt _

lemma pack_mem {z : Edges n m → ℂ} (hz : z ∈ closedPolydisk D.radii) :
    D.inClosedPolydisk (pack z) :=
  fun j i => hz (j,i)

def phaseMean {I : Type} [Fintype I] (p : I → ℝ) (a : I → Inputs n m)
    (z : Edges n m → ℂ) : ℂ := ∑ i, (p i : ℂ) * D.phaseAsn (pack z) (a i)

theorem analytic_phaseMean {I : Type} [Fintype I] (p : I → ℝ) (a : I → Inputs n m) :
    AnalyticOnNhd ℂ (D.phaseMean p a) (closedPolydisk D.radii) := by
  intro z hz
  exact anSum (F := fun u i => (p i : ℂ) * D.phaseAsn (pack u) (a i))
    fun i => analyticAt_const.fun_mul
      ((D.phaseAsn_analyticAt (D.pack_mem hz) (a i)).comp (pack_analyticAt z))

/-- The compensating phase polynomial exists for every finite joint distribution
of the assignments. Its constant term vanishes, and at d = 1 the multiplier is one. -/
theorem phase_poly {I : Type} [Fintype I] (p : I → ℝ) (a : I → Inputs n m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : MvPolynomial (Edges n m) ℂ) (M₀ : ℝ), P.coeff 0 = 0 ∧
      (∀ z, phaseMultiplier P z 1 = 1) ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ z ∈ closedPolydisk D.radii, ∀ d : ℂ, ‖d‖ ≤ Real.exp (-M) →
        phaseMultiplier P z d ≠ 0 ∧
        |Real.log ‖phaseMultiplier P z d‖ - (-(D.phaseMean p a z).re / 2)| < ε := by
  have h0 : D.phaseMean p a 0 = 0 := by
    have he : pack (0 : Edges n m → ℂ) = 0 := rfl
    simp [phaseMean, he, phaseAsn_zero]
  obtain ⟨P, M, hc, hp⟩ := exists_phaseMultiplier_approx D.radii_pos
    (isOpen_analyticAt ℂ (D.phaseMean p a)) (fun _ hz => D.analytic_phaseMean p a _ hz)
    (fun z hz => hz) h0 hε
  exact ⟨P, M, hc, phaseMultiplier_at_one P, hp⟩

/-- Center corrections can be approximated simultaneously for every signal
assignment by one polynomial vector with zero constant terms. -/
theorem center_poly (C₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Fin m → MvPolynomial (Edges n m) ℂ,
      (∀ i, (r i).coeff 0 = 0) ∧ ∀ z ∈ closedPolydisk D.radii, ∀ a : Inputs n m,
      ∀ i, ‖(Real.exp C₀ : ℂ) * (D.targetW (pack z) a - D.targetWZero (pack z) a) i -
        MvPolynomial.eval z (r i)‖ < ε := by
  let f : Fin m → (Edges n m → ℂ) → ℂ :=
    fun i z => (Real.exp C₀ : ℂ) * D.targetW (pack z) 0 i
  have he (z : Edges n m → ℂ) (a : Inputs n m) :
      D.targetW (pack z) a - D.targetWZero (pack z) a = D.targetW (pack z) 0 :=
    D.targetW_sub_zero_independent (pack z) a
  have hf (i : Fin m) : AnalyticOnNhd ℂ (f i) (closedPolydisk D.radii) := by
    intro z hz
    exact analyticAt_const.fun_mul
      (anCoord ((D.targetW_analyticAt (D.pack_mem hz) 0).comp (pack_analyticAt z)) i)
  choose r hr hb using fun i => polydisk_taylor_approx D.radii_pos
    (isOpen_analyticAt ℂ (f i)) (fun _ hz => hf i _ hz) (fun _ hz => hz) hε
  refine ⟨r, fun i => ?_, fun z hz a i => ?_⟩
  · have hzero : D.targetW (pack 0) 0 = 0 :=
      (he 0 0).symm.trans (D.targetW_sub_zero_at_zero 0)
    simp [hr, f, hzero]
  · rw [he]; exact hb i z hz

/-- Approximate the target contraction by a symmetric matrix of polynomials.
Symmetrization off the closed polydisk avoids requiring a single larger
polydisk where every recursively computed matrix is symmetric. -/
theorem xi_poly {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Matrix (Fin m) (Fin m) (MvPolynomial (Edges n m) ℂ),
      Pᵀ = P ∧ (∀ i j, (P i j).coeff 0 = 0) ∧
      ∀ z ∈ closedPolydisk D.radii,
        ‖D.targetXi (pack z) - Matrix.of (fun i j => MvPolynomial.eval z (P i j))‖ < ε := by
  let F : (Edges n m → ℂ) → Mat m := fun z => D.targetXi (pack z)
  let H : (Edges n m → ℂ) → Mat m := fun z =>
    Matrix.of fun i j => (F z i j + F z j i) / 2
  have he (z : Edges n m → ℂ) (hz : z ∈ closedPolydisk D.radii) : H z = F z := by
    have hs : (F z)ᵀ = F z := (D.targetXi_symm_and_opNorm_lt_one (D.pack_mem hz)).1
    ext i j
    have heij : F z j i = F z i j := congrArg (fun M => M i j) hs
    simp only [H, Matrix.of_apply, heij]
    ring
  have hf : closedPolydisk D.radii ⊆ {z | AnalyticAt ℂ F z} := fun z hz =>
    (D.targetXi_analyticAt (D.pack_mem hz)).comp (pack_analyticAt z)
  have hh (i j : Fin m) : AnalyticOnNhd ℂ (fun z => H z i j) {z | AnalyticAt ℂ F z} := by
    intro z hz
    exact ((anEntry hz i j).fun_add (anEntry hz j i)).div analyticAt_const (by norm_num)
  have hsym (z : Edges n m → ℂ) : (H z)ᵀ = H z := by
    ext i j
    simp only [H, Matrix.of_apply, Matrix.transpose_apply, add_comm]
  obtain ⟨P,hP,h0,herr⟩ := polydisk_taylor_approx_symm_matrix D.radii_pos
    (isOpen_analyticAt ℂ F) hf hh (fun z _ => hsym z) hε
  refine ⟨P,hP,fun i j => ?_,fun z hz => ?_⟩
  · have hz := zero_mem_closedPolydisk (fun e => (D.radii_pos e).le)
    rw [h0, he 0 hz, show F 0 = 0 from D.targetXi_zero]
    rfl
  · rw [← show H z = D.targetXi (pack z) from he z hz]
    exact herr z hz

end TwoBand.Archimedean.CascadeData
