import TwoBand.Archimedean.SensorTransfer

/-!
# Polynomial sensor trial over the complex numbers

This file assembles the analytic estimate for the actual seed alphabet.
The polynomials are over ℂ. Integrality of the coefficients at a chosen
finite place and the geometric map on power arrays are separate issues.
-/

noncomputable section
set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator Classical
open Filter Topology OAI.NumberTheory.Beal
namespace TwoBand.Archimedean.CascadeData.Transfer

open Noise (Mat Vec prob)

variable {m n : ℕ}

abbrev Poly (n m : ℕ) := MvPolynomial (Edges n m) ℂ

structure Trial (n m : ℕ) where
  B : MiddlePoly n m
  r : Fin m → Poly n m
  M : Matrix (Fin m) (Fin m) (Poly n m)
  P : Poly n m
  r_zero : ∀ i, (r i).coeff 0 = 0
  M_zero : ∀ i j, (M i j).coeff 0 = 0
  M_sym : Mᵀ = M
  P_zero : P.coeff 0 = 0

def evalMat (M : Matrix (Fin m) (Fin m) (Poly n m)) (z : Vars n m) : Mat m :=
  Matrix.of fun i j => MvPolynomial.eval z (M i j)

def outputZ (C₀ : ℝ) (M : Matrix (Fin m) (Fin m) (Poly n m)) (z : Vars n m) (d : ℂ) : Mat m :=
  (Real.exp (2 * C₀) : ℂ) • ((1-d) • evalMat M z)

lemma outputZ_symm (C₀ : ℝ) {M : Matrix (Fin m) (Fin m) (Poly n m)} (hM : Mᵀ = M)
    (z : Vars n m) (d : ℂ) : (outputZ C₀ M z d)ᵀ = outputZ C₀ M z d := by
  have he : (evalMat M z)ᵀ = evalMat M z := by
    ext i j
    have hij : M j i = M i j := congrArg (fun N => N i j) hM
    simp [evalMat, hij]
  rw [outputZ, Matrix.transpose_smul, Matrix.transpose_smul, he]

lemma outputZ_estimate (C₀ : ℝ) {M : Matrix (Fin m) (Fin m) (Poly n m)}
    {z : Vars n m} {d : ℂ} {X : Mat m} (hX : ‖X‖ < 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : ‖d‖ < δ) (hM : ‖X - evalMat M z‖ < δ) :
    ‖(Real.exp (-2*C₀) : ℂ) • outputZ C₀ M z d - X‖ < 3 * δ := by
  have hcancel : (Real.exp (-2*C₀) : ℂ) * (Real.exp (2*C₀) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one]
  rw [outputZ, smul_smul, hcancel, one_smul, sub_smul, one_smul]
  have hbound : ‖evalMat M z‖ < 2 := by
    have h := norm_sub_le X (X - evalMat M z)
    rw [sub_sub_cancel] at h
    linarith
  rw [sub_right_comm]
  apply lt_of_le_of_lt (norm_sub_le _ _)
  rw [norm_sub_rev (evalMat M z), norm_smul]
  linarith only [hM, mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hd.le hbound (norm_nonneg _) hδ]

variable (D : CascadeData n m)

def outputY (T : Trial n m) (C₀ : ℝ) (z : Vars n m) (d : ℂ) (a : Inputs n m) : Vec m :=
  output D C₀ (pack z) a d (evalMid T.B z) (fun i => MvPolynomial.eval z (T.r i))

theorem trial_at_one (T : Trial n m) (C₀ : ℝ) (z : Vars n m) (a : Inputs n m) :
    phaseMultiplier T.P z 1 = 1 ∧ outputZ C₀ T.M z 1 = 0 ∧
    outputY D T C₀ z 1 a = Matrix.diagonal (pack z 0) *ᵥ origSensorRev (pack z) a n le_rfl := by
  exact ⟨phaseMultiplier_at_one _ _, by simp [outputZ], output_at_one D C₀ _ _ _ _⟩


/-- Simultaneous construction of the vector and matrix approximations.
The vector is the structured perturbed sensor, with each middle matrix
evaluated on the masked variables. -/
theorem trial_approx (C₀ R : ℝ) (P : Poly n m) (hP : P.coeff 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Trial n m) (M₁ : ℝ), T.P = P ∧
      ∀ z ∈ closedPolydisk D.radii, ∀ M : ℝ, M₁ ≤ M → ∀ d : ℂ, ‖d‖ ≤ Real.exp (-M) →
        ‖(Real.exp (-2*C₀) : ℂ) • outputZ C₀ T.M z d - D.targetXi (pack z)‖ < ε ∧
        ∀ a : Inputs n m, ‖a‖ ≤ R →
          ‖(Real.exp (-C₀) : ℂ) • outputY D T C₀ z d a - D.targetW (pack z) a‖ < ε := by
  obtain ⟨δ,hδ,ht⟩ := output_uniform D C₀ R hε
  obtain ⟨B,hB⟩ := middle_poly D hδ
  obtain ⟨r,hr0,hr⟩ := D.center_poly C₀ hδ
  let δ' := min 1 (ε/3)
  have hδ' : 0 < δ' := by unfold δ'; positivity
  obtain ⟨Z,hZs,hZ0,hZ⟩ := D.xi_poly hδ'
  obtain ⟨M₁,hM₁⟩ := eventually_atTop.1
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (lt_min hδ hδ'))
  let T : Trial n m := ⟨B,r,Z,P,hr0,hZ0,hZs,hP⟩
  refine ⟨T,M₁,rfl,fun z hz M hM d hd => ?_⟩
  have hd' := lt_min_iff.mp (hd.trans_lt (hM₁ M hM))
  refine ⟨?_,fun a ha => ht z hz a ha d (evalMid B z) (fun i => MvPolynomial.eval z (r i))
    hd'.1 (hB z hz) ?_⟩
  · have hb := outputZ_estimate C₀ (M := Z) (z := z)
      (D.targetXi_symm_and_opNorm_lt_one (D.pack_mem hz)).2 hδ'
      (min_le_left _ _) hd'.2 (hZ z hz)
    exact hb.trans_le (by linarith only [show δ' ≤ ε/3 from min_le_right _ _])
  · intro i
    have hc := hr z hz a i
    have he : D.targetW (pack z) a - D.targetWZero (pack z) a = D.targetW (pack z) 0 :=
      D.targetW_sub_zero_independent (pack z) a
    rw [he] at hc
    rw [norm_sub_rev]
    exact hc

variable {X : Type} [Fintype X] (S : Signal n m X)

def assignment {b : ℕ} {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (σ : A →+* ℂ) (u : X × (Edges n m → Seed b)) : Inputs n m :=
  S.x u.1 + pack (fun i => σ (Seed.value A (u.2 i)))

lemma assignment_norm {b : ℕ} {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (σ : A →+* ℂ) (u : X × (Edges n m → Seed b)) :
    ‖assignment S σ u‖ ≤ ‖S.x‖ + 1 := by
  refine le_trans (norm_add_le _ _) (add_le_add (norm_le_pi_norm S.x _) ?_)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  exact (Seed.norm_embedding_value A σ (u.2 (j,i))).le

/-- The averaged analytic estimate with a single complex polynomial trial
chosen before the alphabet size and the extension of the embedding. The
approximation hypotheses on y and Z are discharged by trial_approx. -/
theorem exists_trial (C₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (T : Trial n m) (M₀ : ℝ),
      ∀ᶠ b : ℕ in atTop, ∀ [Fintype (Seed b)] (A : Type) [Field A] [CharZero A] [IsAlgClosed A]
          (σ : A →+* ℂ),
        ∀ z, D.onPolytorus (pack z) →
        ∀ M : ℝ, M₀ ≤ M → ∀ d : ℂ, ‖d‖ ≤ Real.exp (-M) →
        phaseMultiplier T.P z d ≠ 0 ∧
          ∑ u : X × (Edges n m → Seed b), (S.px u.1 * prob u.2) *
            Sample.logCost C₀ b (phaseMultiplier T.P z d)
              (outputY D T C₀ z d (assignment S σ u)) (outputZ C₀ T.M z d) ≤
            (b : ℝ) * (S.refCharge D + η) := by
  obtain ⟨P,M₀,δ,hP,_,hδ,ht⟩ := S.seed_logCost_bound D C₀ hη
  obtain ⟨T,M₁,hTP,ha⟩ := trial_approx D C₀ (‖S.x‖+1) P hP hδ
  refine ⟨T,max M₀ M₁,?_⟩
  filter_upwards [ht] with b hb
  intro _ A _ _ _ σ z hz M hM d hd
  have he : z ∈ closedPolydisk D.radii := fun e => hz.inClosedPolydisk e.1 e.2
  obtain ⟨hZ,hy⟩ := ha z he M (max_le_iff.mp hM).2 d hd
  rw [hTP]
  exact hb A σ z hz M (max_le_iff.mp hM).1 d hd
    (fun u => outputY D T C₀ z d (assignment S σ u)) (outputZ C₀ T.M z d)
    (outputZ_symm _ T.M_sym _ _) hZ (fun u => hy _ (assignment_norm S σ u))

end TwoBand.Archimedean.CascadeData.Transfer
