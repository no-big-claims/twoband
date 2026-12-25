import TwoBand.Volume.CalibratedGraphGlue
import TwoBand.Calibration.UniformProjection

/-!
# M3.9c · `Test`, `JointGroup`, `FilteredSignals`, and `predictor` Cast Bridges for `CalibratedGraphs.lean`

TheoremC-independent structural bridges connecting `PresentedFrame` and `CalibratedGraphGlue`
directly to the test families appearing in `TwoBand.Volume.CalibratedGraphs`:

1. **Section 1 · `predictor` Dimension-Cast Bridge (`k_p + (r + r) + r ≃ k_p + r + r + r`)**:
   - `predictor_finCongr`, `frame_predictor_price_cast`, `frame_predictor_flag_cast`.
2. **Section 2 · `FilteredSignals` ↔ `T_row_pure` / `T_row_flag` Exact `Test` Equalities & `M_flag` Bounds**:
   - `frameFilteredSignals`, `frameDiffTest`, `frameRowPureTest`, `frameRowFlagTest`, `frameRowMixedTest`,
   - `frame_rowPure_eq_diff_add_taps0`, `frame_rowPure_eq_diff_add_tapsShift`,
   - `frame_rowFlag_eq_diff_add_tapsFlag`,
   - `frame_M_flag_isUnit_det`, `exists_frame_M_flag_norm_bound`.
3. **Section 3 · `mergeTouching` Enlarged-Window Reading Identity & `leafJointGroup` Match**:
   - `read_win_enlargeBand_union`: two touching enlarged windows have the exact same reading on every lab
     as their merged enlarged window,
   - `leafJointGroup`, `leafJointGroup_centeredVar_le`,
   - `read_sum_leafJointGroup_eq_T_curr_marks`: `T_curr_marks_X` and `∑ grp, grp.test κ₀ hκ₀` produce
     identically equal readings on every lab `L : ScaledModel v κ`,
   - `leafScaledPieces_empty_zero`: empty leaf lists contribute zero `R_slot`, `W_energy`, `C_slot`.
4. **Section 4 · `Test.All`, `Test.Pure`, and `TestPrice` Equality-from-Reading Helpers**.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Volume

open Real Filter Topology NumberField Matrix
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.SpectralBound OAI.NumberTheory.Beal.Jets
open TwoBand.Archimedean TwoBand.Calibration TwoBand.Calibration.Period
open TwoBand.Calibration.Period.Schedule.CorrectedRoute TwoBand.Jets
open TwoBand.Height TwoBand.Height.MetricFlag TwoBand.Core
open scoped BigOperators Classical

/-! ## Section 1 · `predictor` Dimension-Cast Bridge -/

section PredictorCastBridge

/-- `predictor` is invariant under `finCongr` casts of the dimension `m₁ = m₂`. -/
theorem predictor_finCongr {K : Type} [Field K] [NumberField K]
    {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (M : Matrix (Fin m₂) (Fin m₂) (𝓞 K))
    (scale : Fin m₂ → ℝ) (bL : ℝ) (h : Fin m₂ → ℝ) :
    predictor (M.submatrix (finCongr hm) (finCongr hm))
      (fun i => scale (finCongr hm i)) bL (fun i => h (finCongr hm i)) =
      predictor M scale bL h := by
  subst hm
  rfl

/-- Concrete `k_p + (r + r)` row-matrix matching `CalibratedSystem`'s `L_row` dimension. -/
def frameAugRowMat {spec : TwoBandSpec} (pf : PresentedFrame spec)
    (L_pkt : Matrix (Fin (Fintype.card pf.pres.ιP)) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M))) :
    Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf)) → Fin (frameRank pf) → 𝓞 (EM spec.base pf.M) :=
  let eCast : Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf)) ≃
      Fin (Fintype.card pf.pres.ιP + frameRank pf + frameRank pf) :=
    finCongr (Nat.add_assoc _ _ _).symm
  fun i => augmentedPacketMatrix L_pkt (A.submatrix (coldColEquiv pf) (coldColEquiv pf)) (eCast i)

/-- Difference-form `(k_tot + r) × (k_tot + r)` unimodular matrix in `CalibratedSystem` indexing. -/
def frameMDiff {spec : TwoBandSpec} (pf : PresentedFrame spec)
    (L_pkt : Matrix (Fin (Fintype.card pf.pres.ιP)) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M))) :
    Matrix (Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf) + frameRank pf))
      (Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf) + frameRank pf))
      (𝓞 (EM spec.base pf.M)) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (diffFormMatrix (frameAugRowMat pf L_pkt A))

/-- Flagged `(k_tot + r) × (k_tot + r)` unimodular matrix at finite place `v` in `CalibratedSystem` indexing. -/
def frameMFlag {spec : TwoBandSpec} (pf : PresentedFrame spec)
    (L_pkt : Matrix (Fin (Fintype.card pf.pres.ιP)) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    (v : FinPlace (EM spec.base pf.M)) :
    Matrix (Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf) + frameRank pf))
      (Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf) + frameRank pf))
      (𝓞 (EM spec.base pf.M)) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks 1 (-Matrix.of (frameAugRowMat pf L_pkt A)) 0 (coldFlagMat pf v))

lemma frameMFlag_isUnit_det {spec : TwoBandSpec} (pf : PresentedFrame spec)
    (L_pkt : Matrix (Fin (Fintype.card pf.pres.ιP)) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    (v : FinPlace (EM spec.base pf.M)) :
    IsUnit (frameMFlag pf L_pkt A v).det := by
  unfold frameMFlag
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    coldFlagMat_det pf v]
  exact isUnit_one

/-- Uniform archimedean entry norm bound for `frameMFlag pf L_pkt A v` over ALL `v : FinPlace (EM spec.base pf.M)`. -/
theorem exists_frameMFlag_norm_bound {spec : TwoBandSpec} (pf : PresentedFrame spec)
    (L_pkt : Matrix (Fin (Fintype.card pf.pres.ιP)) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M))) :
    ∃ M_max : ℝ, 1 ≤ M_max ∧ ∀ (v : FinPlace (EM spec.base pf.M)) (ρ : EM spec.base pf.M →+* ℂ)
      (i j : Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf) + frameRank pf)),
      ‖ρ (frameMFlag pf L_pkt A v i j : EM spec.base pf.M)‖ ≤ M_max := by
  let S_v : Finset (FinPlace (EM spec.base pf.M)) := pf.V_set
  let M_base : ℝ := Finset.univ.sup' ⟨(Classical.arbitrary _, 0, 0), Finset.mem_univ _⟩
    fun t : (EM spec.base pf.M →+* ℂ) ×
        Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf) + frameRank pf) ×
        Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf) + frameRank pf) =>
      ‖t.1 (frameMDiff pf L_pkt A t.2.1 t.2.2 : EM spec.base pf.M)‖
  let M_flag_sup : ℝ :=
    ∑ v ∈ S_v, ∑ ρ : EM spec.base pf.M →+* ℂ,
      ∑ i : Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf) + frameRank pf),
      ∑ j : Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf) + frameRank pf),
        ‖ρ (frameMFlag pf L_pkt A v i j : EM spec.base pf.M)‖
  refine ⟨max 1 (max M_base M_flag_sup), le_max_left _ _, fun v ρ i j => ?_⟩
  by_cases hv : v ∈ pf.V_set
  · have hle : ‖ρ (frameMFlag pf L_pkt A v i j : EM spec.base pf.M)‖ ≤ M_flag_sup := by
      have h1 : ‖ρ (frameMFlag pf L_pkt A v i j : EM spec.base pf.M)‖ ≤
          ∑ j' : Fin _, ‖ρ (frameMFlag pf L_pkt A v i j' : EM spec.base pf.M)‖ :=
        Finset.single_le_sum (f := fun j' => ‖ρ (frameMFlag pf L_pkt A v i j' : EM spec.base pf.M)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      have h2 : (∑ j' : Fin _, ‖ρ (frameMFlag pf L_pkt A v i j' : EM spec.base pf.M)‖) ≤
          ∑ i' : Fin _, ∑ j' : Fin _, ‖ρ (frameMFlag pf L_pkt A v i' j' : EM spec.base pf.M)‖ :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin _, ‖ρ (frameMFlag pf L_pkt A v i' j' : EM spec.base pf.M)‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      have h3 : (∑ i' : Fin _, ∑ j' : Fin _, ‖ρ (frameMFlag pf L_pkt A v i' j' : EM spec.base pf.M)‖) ≤
          ∑ ρ' : EM spec.base pf.M →+* ℂ, ∑ i' : Fin _, ∑ j' : Fin _, ‖ρ' (frameMFlag pf L_pkt A v i' j' : EM spec.base pf.M)‖ :=
        Finset.single_le_sum
          (f := fun ρ' : EM spec.base pf.M →+* ℂ => ∑ i' : Fin _, ∑ j' : Fin _, ‖ρ' (frameMFlag pf L_pkt A v i' j' : EM spec.base pf.M)‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ ρ)
      have h4 : (∑ ρ' : EM spec.base pf.M →+* ℂ, ∑ i' : Fin _, ∑ j' : Fin _, ‖ρ' (frameMFlag pf L_pkt A v i' j' : EM spec.base pf.M)‖) ≤
          M_flag_sup :=
        Finset.single_le_sum
          (f := fun v' => ∑ ρ' : EM spec.base pf.M →+* ℂ, ∑ i' : Fin _, ∑ j' : Fin _, ‖ρ' (frameMFlag pf L_pkt A v' i' j' : EM spec.base pf.M)‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hv
      linarith
    exact hle.trans ((le_max_right _ _).trans (le_max_right _ _))
  · have hEq : frameMFlag pf L_pkt A v = frameMDiff pf L_pkt A := by
      unfold frameMFlag frameMDiff diffFormMatrix coldFlagMat
      rw [ite_eq_right hv]
    rw [hEq]
    have hle : ‖ρ (frameMDiff pf L_pkt A i j : EM spec.base pf.M)‖ ≤ M_base :=
      Finset.le_sup' (f := fun t : (EM spec.base pf.M →+* ℂ) × _ × _ =>
        ‖t.1 (frameMDiff pf L_pkt A t.2.1 t.2.2 : EM spec.base pf.M)‖) (Finset.mem_univ (ρ, i, j))
    exact hle.trans ((le_max_left _ _).trans (le_max_right _ _))

/-- Cast-aligned `eq:D5price` predictor difference on `frameMDiff` and `rowWeight (frameMarkingSlots fsp (r + r))`! -/
theorem frame_predictor_price_cast {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    (L_pkt : Matrix (Fin (Fintype.card pf.pres.ιP)) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
    (hL_pkt : ∀ i j, (L_pkt i j : EM spec.base pf.M) =
      (a ((Fintype.equivFin pf.pres.ιP).symm i) : EM spec.base pf.M) *
        pf.frame.rows ((Fintype.equivFin pf.pres.ιP).symm i) (coldColEquiv pf j))
    (bL U : ℝ) (h₀ : Fin (frameRank pf) → ℝ) :
    let r := frameRank pf
    let k_tot := Fintype.card pf.pres.ιP + (r + r)
    let δ : Fin r → ℝ := fun j => pf.X.delta (pf.mfr.blockEquiv (frameBlockOfCol pf j))
    let h_base : Fin (k_tot + r) → ℝ := Fin.addCases (motive := fun _ => ℝ) (fun _ => U) h₀
    let h_shift : Fin (k_tot + r) → ℝ := Fin.addCases (motive := fun _ => ℝ) (fun _ => U) (fun j => h₀ j - δ j)
    predictor (frameMDiff pf L_pkt A)
        (scaleX (EM spec.base pf.M) (rowWeight (frameMarkingSlots fsp (r + r)))) bL h_shift -
      predictor (frameMDiff pf L_pkt A)
        (scaleX (EM spec.base pf.M) (rowWeight (frameMarkingSlots fsp (r + r)))) bL h_base =
      -(bL / (Fintype.card pf.F_data.G : ℝ)) * (∑ i : pf.pres.ιP, pf.X.R_pkt i) -
        ∑ h : Option pf.pres.ιH,
          pf.X.delta h * ((Fintype.card pf.F_data.G : ℝ) * pf.frame.blockVolume a A h) := by
  intro r k_tot δ h_base h_shift
  let k_p := Fintype.card pf.pres.ιP
  let hm : k_tot + r = k_p + r + r + r := by dsimp only [k_tot, k_p]; omega
  let eAll : Fin (k_tot + r) ≃ Fin (k_p + r + r + r) := finCongr hm
  let L_old := augmentedPacketMatrix L_pkt (A.submatrix (coldColEquiv pf) (coldColEquiv pf))
  let B_old := augmentedWeights (r := r) (fun i => pf.X.B_pkt ((Fintype.equivFin pf.pres.ιP).symm i))
  let M_old : Matrix (Fin (k_p + r + r + r)) (Fin (k_p + r + r + r)) (𝓞 (EM spec.base pf.M)) :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-L_old) 0 1)
  have hM_eq : frameMDiff pf L_pkt A = M_old.submatrix eAll eAll := by
    ext i j
    simp only [frameMDiff, M_old, diffFormMatrix, frameAugRowMat, Matrix.submatrix_apply,
      Matrix.reindex_apply]
    have hfin : ∀ idx : Fin (k_tot + r),
        finSumFinEquiv.symm (eAll idx) =
          Sum.map (finCongr (Nat.add_assoc k_p r r).symm) id (finSumFinEquiv.symm idx) := by
      intro idx
      refine Fin.addCases (motive := fun idx => finSumFinEquiv.symm (eAll idx) =
          Sum.map (finCongr (Nat.add_assoc k_p r r).symm) id (finSumFinEquiv.symm idx))
        (fun i₁ => ?_) (fun i₂ => ?_) idx
      · have h1 : eAll (Fin.castAdd r i₁) = Fin.castAdd r (finCongr (Nat.add_assoc k_p r r).symm i₁) :=
          Fin.ext rfl
        rw [h1, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd]; rfl
      · have h2 : eAll (Fin.natAdd k_tot i₂) = Fin.natAdd (k_p + r + r) i₂ := by
          apply Fin.ext; simp [eAll, k_tot, k_p, Nat.add_assoc]
        rw [h2, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd]; rfl
    rw [hfin i, hfin j]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
      simp [Matrix.fromBlocks, L_old, Matrix.one_apply, Fin.ext_iff]
  have hS_eq : scaleX (EM spec.base pf.M) (rowWeight (frameMarkingSlots fsp (r + r))) =
      fun i => scaleX (EM spec.base pf.M) B_old (eAll i) := by
    funext i
    refine Fin.addCases (motive := fun i => scaleX (EM spec.base pf.M) (rowWeight (frameMarkingSlots fsp (r + r))) i =
        scaleX (EM spec.base pf.M) B_old (eAll i)) (fun i₁ => ?_) (fun i₂ => ?_) i
    · have h1 : eAll (Fin.castAdd r i₁) = Fin.castAdd r (finCongr (Nat.add_assoc k_p r r).symm i₁) :=
        Fin.ext rfl
      rw [h1]; unfold scaleX
      rw [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd]
      dsimp only
      congr 1; congr 1
      have heq := congrFun (rowWeight_frameMarkingSlots_eq_augmentedWeights fsp)
        (finCongr (Nat.add_assoc k_p r r).symm i₁)
      exact (Equiv.symm_apply_apply (finCongr (Nat.add_assoc k_p r r).symm) i₁) ▸ heq
    · have h2 : eAll (Fin.natAdd k_tot i₂) = Fin.natAdd (k_p + r + r) i₂ := by
        apply Fin.ext; simp [eAll, k_tot, k_p, Nat.add_assoc]
      rw [h2]; unfold scaleX
      rw [finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd]
  have hh_cast : ∀ (f : Fin r → ℝ),
      Fin.addCases (motive := fun _ => ℝ) (fun _ : Fin k_tot => U) f =
      fun i => Fin.addCases (motive := fun _ => ℝ) (fun _ : Fin (k_p + r + r) => U) f (eAll i) := by
    intro f; funext i
    refine Fin.addCases (motive := fun i =>
        Fin.addCases (motive := fun _ => ℝ) (fun _ : Fin k_tot => U) f i =
        Fin.addCases (motive := fun _ => ℝ) (fun _ : Fin (k_p + r + r) => U) f (eAll i))
      (fun i₁ => ?_) (fun i₂ => ?_) i
    · have h1 : eAll (Fin.castAdd r i₁) = Fin.castAdd r (finCongr (Nat.add_assoc k_p r r).symm i₁) :=
        Fin.ext rfl
      rw [h1, Fin.addCases_left, Fin.addCases_left]
    · have h2 : eAll (Fin.natAdd k_tot i₂) = Fin.natAdd (k_p + r + r) i₂ := by
        apply Fin.ext; simp [eAll, k_tot, k_p, Nat.add_assoc]
      rw [h2, Fin.addCases_right, Fin.addCases_right]
  rw [hM_eq, hS_eq, show h_shift = _ from hh_cast (fun j => h₀ j - δ j),
    show h_base = _ from hh_cast h₀,
    predictor_finCongr hm M_old (scaleX (EM spec.base pf.M) B_old) bL,
    predictor_finCongr hm M_old (scaleX (EM spec.base pf.M) B_old) bL]
  exact predictor_diff_frame17_price pf (Fintype.equivFin pf.pres.ιP).symm a A L_pkt hL_pkt bL
    (fun _ => U) h₀

/-- Cast-aligned `eq:D5cold` flag-charge sum over ANY `V ⊇ pf.V_set` on `frameMFlag` / `frameMDiff`! -/
theorem frame_predictor_flag_cast {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    (L_pkt : Matrix (Fin (Fintype.card pf.pres.ιP)) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
    (hL_pkt : ∀ i j, (L_pkt i j : EM spec.base pf.M) =
      (a ((Fintype.equivFin pf.pres.ιP).symm i) : EM spec.base pf.M) *
        pf.frame.rows ((Fintype.equivFin pf.pres.ιP).symm i) (coldColEquiv pf j))
    (bL U : ℝ) (t_block : Fin (coldNumBlocks pf) → ℝ)
    (V : Finset (FinPlace (EM spec.base pf.M))) (hV_sub : pf.V_set ⊆ V) :
    let r := frameRank pf
    let k_tot := Fintype.card pf.pres.ιP + (r + r)
    let t : Fin r → ℝ := fun j => t_block (frameBlockOfCol pf j)
    let h_id : Fin (k_tot + r) → ℝ := Fin.addCases (motive := fun _ => ℝ) (fun _ => U) t
    let h_flag (v : FinPlace (EM spec.base pf.M)) : Fin (k_tot + r) → ℝ :=
      Fin.addCases (motive := fun _ => ℝ) (fun _ => U) (fun j => t j + coldFlagWeight pf v j)
    ∑ v ∈ V, v.place.weight *
        (predictor (frameMFlag pf L_pkt A v)
            (scaleX (EM spec.base pf.M) (rowWeight (frameMarkingSlots fsp (r + r)))) bL (h_flag v) -
         predictor (frameMDiff pf L_pkt A)
            (scaleX (EM spec.base pf.M) (rowWeight (frameMarkingSlots fsp (r + r)))) bL h_id) =
      (Fintype.card pf.F_data.G : ℝ) * pf.frame.flagCharge a A := by
  intro r k_tot t h_id h_flag
  let k_p := Fintype.card pf.pres.ιP
  let hm : k_tot + r = k_p + r + r + r := by dsimp only [k_tot, k_p]; omega
  let eAll : Fin (k_tot + r) ≃ Fin (k_p + r + r + r) := finCongr hm
  let L_old := augmentedPacketMatrix L_pkt (A.submatrix (coldColEquiv pf) (coldColEquiv pf))
  let B_old := augmentedWeights (r := r) (fun i => pf.X.B_pkt ((Fintype.equivFin pf.pres.ιP).symm i))
  let M_old_id : Matrix (Fin (k_p + r + r + r)) (Fin (k_p + r + r + r)) (𝓞 (EM spec.base pf.M)) :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-L_old) 0 1)
  let M_old_flag (v : FinPlace (EM spec.base pf.M)) :
      Matrix (Fin (k_p + r + r + r)) (Fin (k_p + r + r + r)) (𝓞 (EM spec.base pf.M)) :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-L_old) 0 (coldFlagMat pf v))
  have hfin : ∀ idx : Fin (k_tot + r),
      finSumFinEquiv.symm (eAll idx) =
        Sum.map (finCongr (Nat.add_assoc k_p r r).symm) id (finSumFinEquiv.symm idx) := by
    intro idx
    refine Fin.addCases (motive := fun idx => finSumFinEquiv.symm (eAll idx) =
        Sum.map (finCongr (Nat.add_assoc k_p r r).symm) id (finSumFinEquiv.symm idx))
      (fun i₁ => ?_) (fun i₂ => ?_) idx
    · have h1 : eAll (Fin.castAdd r i₁) = Fin.castAdd r (finCongr (Nat.add_assoc k_p r r).symm i₁) :=
        Fin.ext rfl
      rw [h1, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd]; rfl
    · have h2 : eAll (Fin.natAdd k_tot i₂) = Fin.natAdd (k_p + r + r) i₂ := by
        apply Fin.ext; simp [eAll, k_tot, k_p, Nat.add_assoc]
      rw [h2, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd]; rfl
  have hS_eq : scaleX (EM spec.base pf.M) (rowWeight (frameMarkingSlots fsp (r + r))) =
      fun i => scaleX (EM spec.base pf.M) B_old (eAll i) := by
    funext i
    refine Fin.addCases (motive := fun i => scaleX (EM spec.base pf.M) (rowWeight (frameMarkingSlots fsp (r + r))) i =
        scaleX (EM spec.base pf.M) B_old (eAll i)) (fun i₁ => ?_) (fun i₂ => ?_) i
    · have h1 : eAll (Fin.castAdd r i₁) = Fin.castAdd r (finCongr (Nat.add_assoc k_p r r).symm i₁) :=
        Fin.ext rfl
      rw [h1]; unfold scaleX
      rw [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd]
      dsimp only
      congr 1; congr 1
      have heq := congrFun (rowWeight_frameMarkingSlots_eq_augmentedWeights fsp)
        (finCongr (Nat.add_assoc k_p r r).symm i₁)
      exact (Equiv.symm_apply_apply (finCongr (Nat.add_assoc k_p r r).symm) i₁) ▸ heq
    · have h2 : eAll (Fin.natAdd k_tot i₂) = Fin.natAdd (k_p + r + r) i₂ := by
        apply Fin.ext; simp [eAll, k_tot, k_p, Nat.add_assoc]
      rw [h2]; unfold scaleX
      rw [finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd]
  have hh_cast : ∀ (f : Fin r → ℝ),
      Fin.addCases (motive := fun _ => ℝ) (fun _ : Fin k_tot => U) f =
      fun i => Fin.addCases (motive := fun _ => ℝ) (fun _ : Fin (k_p + r + r) => U) f (eAll i) := by
    intro f; funext i
    refine Fin.addCases (motive := fun i =>
        Fin.addCases (motive := fun _ => ℝ) (fun _ : Fin k_tot => U) f i =
        Fin.addCases (motive := fun _ => ℝ) (fun _ : Fin (k_p + r + r) => U) f (eAll i))
      (fun i₁ => ?_) (fun i₂ => ?_) i
    · have h1 : eAll (Fin.castAdd r i₁) = Fin.castAdd r (finCongr (Nat.add_assoc k_p r r).symm i₁) :=
        Fin.ext rfl
      rw [h1, Fin.addCases_left, Fin.addCases_left]
    · have h2 : eAll (Fin.natAdd k_tot i₂) = Fin.natAdd (k_p + r + r) i₂ := by
        apply Fin.ext; simp [eAll, k_tot, k_p, Nat.add_assoc]
      rw [h2, Fin.addCases_right, Fin.addCases_right]
  have hMid : frameMDiff pf L_pkt A = M_old_id.submatrix eAll eAll := by
    ext i j
    simp only [frameMDiff, M_old_id, diffFormMatrix, frameAugRowMat, Matrix.submatrix_apply,
      Matrix.reindex_apply]
    rw [hfin i, hfin j]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
      simp [Matrix.fromBlocks, L_old, Matrix.one_apply, Fin.ext_iff]
  have hMfl : ∀ v, frameMFlag pf L_pkt A v = (M_old_flag v).submatrix eAll eAll := fun v => by
    ext i j
    simp only [frameMFlag, M_old_flag, frameAugRowMat, Matrix.submatrix_apply, Matrix.reindex_apply]
    rw [hfin i, hfin j]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
      simp [Matrix.fromBlocks, L_old, Matrix.one_apply, Fin.ext_iff]
  rw [← sum_predictor_diff_coldFlag_over_V pf (Fintype.equivFin pf.pres.ιP).symm a A L_pkt hL_pkt
    bL (fun _ => U) t_block V hV_sub]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hMfl v, hMid, hS_eq, show h_flag v = _ from hh_cast (fun j => t j + coldFlagWeight pf v j),
    show h_id = _ from hh_cast t,
    predictor_finCongr hm (M_old_flag v) (scaleX (EM spec.base pf.M) B_old) bL,
    predictor_finCongr hm M_old_id (scaleX (EM spec.base pf.M) B_old) bL]

end PredictorCastBridge

/-! ## Section 2 · `FilteredSignals` ↔ `T_row_pure` / `T_row_flag` Exact `Test` Equalities -/

section FilteredSignalsTestBridge

/-- Bijection between the sigma type `(blk : Fin (frameNumBlocks pf)) × Fin (frameBlocks fsp blk).rank`
used by `FilteredSignals` and the column index `Fin (frameRank pf)` used by `FrameColdCost` / `TheoremC`. -/
def frameBlockSigmaEquiv {spec : TwoBandSpec} {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf) :
    ((blk : Fin (frameNumBlocks pf)) × Fin (frameBlocks fsp blk).rank) ≃ Fin (frameRank pf) :=
  ((Equiv.sigmaCongrRight fun blk => frameFlatBlockEquiv fsp blk).trans
    (Equiv.sigmaFiberEquiv (frameYBlock pf))).trans (coldToFlatEquiv pf).symm

lemma frameBlockOfCol_sigmaEquiv {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf)
    (p : (blk : Fin (frameNumBlocks pf)) × Fin (frameBlocks fsp blk).rank) :
    frameBlockOfCol pf (frameBlockSigmaEquiv fsp p) = p.1 := by
  unfold frameBlockSigmaEquiv
  simp only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]
  rw [← frameYBlock_coldToFlatEquiv, Equiv.apply_symm_apply]
  exact (frameFlatBlockEquiv fsp p.1 p.2).2

lemma coldFlagWeight_sigmaEquiv {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (v : FinPlace (EM spec.base pf.M))
    (p : (blk : Fin (frameNumBlocks pf)) × Fin (frameBlocks fsp blk).rank) :
    coldFlagWeight pf v (frameBlockSigmaEquiv fsp p) = (frameBlocks fsp p.1).flagWeights v p.2 := by
  rw [coldFlagWeight_eq_flat fsp v]
  unfold frameBlockSigmaEquiv
  simp only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply,
    Equiv.apply_symm_apply]
  exact frameFlagWeightsFlat_blockEquiv fsp v p.1 p.2

private lemma frameBlocks_flagMatrix_sym {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (v : FinPlace (EM spec.base pf.M))
    (k₁ k₂ : Fin (2 * pf.m + 1)) :
    (frameBlocks fsp (pf.mfr.blockEquiv.symm none)).flagMatrix v
      (Fin.cast (frameBlocks_rank_sym fsp).symm k₁)
      (Fin.cast (frameBlocks_rank_sym fsp).symm k₂) =
      symFlagMatrixIntFrame pf v k₁ k₂ := by
  have h : ∀ (B : AdmissibleBlock (EM spec.base pf.M) (Fin fsp.N_part)) (hB : B = frameSymBlock fsp)
      (hr : B.rank = 2 * pf.m + 1),
      B.flagMatrix v (Fin.cast hr.symm k₁) (Fin.cast hr.symm k₂) =
        (frameSymBlock fsp).flagMatrix v k₁ k₂ := by
    rintro B rfl hr; rfl
  rw [h _ (frameBlocks_sym fsp) (frameBlocks_rank_sym fsp)]
  rfl

private lemma frameBlocks_flagMatrix_sc {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (v : FinPlace (EM spec.base pf.M)) (h₀ : pf.pres.ιH)
    (c c' : Fin (frameBlocks fsp (pf.mfr.blockEquiv.symm (some h₀))).rank) :
    (frameBlocks fsp (pf.mfr.blockEquiv.symm (some h₀))).flagMatrix v c c' = 1 := by
  revert c c'
  rw [frameBlocks_sc fsp h₀]
  intro c c'
  have hcc : c = c' := Fin.ext (by
    have h1 : c.val < 1 := c.isLt
    have h2 : c'.val < 1 := c'.isLt
    omega)
  simp [AdmissibleBlock.flagMatrix, Matrix.one_apply, hcc]

private lemma frameFlagMatFlat_blockEquiv_diag {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (v : FinPlace (EM spec.base pf.M))
    (blk : Fin (frameNumBlocks pf)) (c c' : Fin (frameBlocks fsp blk).rank) :
    frameFlagMatFlat pf v (frameFlatBlockEquiv fsp blk c).1 (frameFlatBlockEquiv fsp blk c').1 =
      (frameBlocks fsp blk).flagMatrix v c c' := by
  cases hb : pf.mfr.blockEquiv blk with
  | none =>
    have hblk : blk = pf.mfr.blockEquiv.symm none := (Equiv.eq_symm_apply _).mpr hb
    subst hblk
    let k₁ : Fin (2 * pf.m + 1) := Fin.cast (frameBlocks_rank_sym fsp) c
    let k₂ : Fin (2 * pf.m + 1) := Fin.cast (frameBlocks_rank_sym fsp) c'
    have hc1 : c = Fin.cast (frameBlocks_rank_sym fsp).symm k₁ := Fin.ext rfl
    have hc2 : c' = Fin.cast (frameBlocks_rank_sym fsp).symm k₂ := Fin.ext rfl
    rw [hc1, hc2, frameFlatBlockEquiv_sym fsp k₁, frameFlatBlockEquiv_sym fsp k₂,
      frameBlocks_flagMatrix_sym fsp v k₁ k₂]
    simp [frameFlagMatFlat, Matrix.reindex_apply, Matrix.fromBlocks]
  | some h₀ =>
    have hblk : blk = pf.mfr.blockEquiv.symm (some h₀) := (Equiv.eq_symm_apply _).mpr hb
    subst hblk
    rw [frameFlatBlockEquiv_sc fsp h₀ c, frameFlatBlockEquiv_sc fsp h₀ c',
      frameBlocks_flagMatrix_sc fsp v h₀ c c']
    simp [frameFlagMatFlat, Matrix.reindex_apply, Matrix.fromBlocks]

private lemma frameFlagMatFlat_blockEquiv_offDiag {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (v : FinPlace (EM spec.base pf.M))
    (blk blk' : Fin (frameNumBlocks pf)) (hne : blk ≠ blk')
    (c : Fin (frameBlocks fsp blk).rank) (c' : Fin (frameBlocks fsp blk').rank) :
    frameFlagMatFlat pf v (frameFlatBlockEquiv fsp blk c).1 (frameFlatBlockEquiv fsp blk' c').1 = 0 := by
  cases hb : pf.mfr.blockEquiv blk with
  | none =>
    have hblk : blk = pf.mfr.blockEquiv.symm none := (Equiv.eq_symm_apply _).mpr hb
    subst hblk
    cases hb' : pf.mfr.blockEquiv blk' with
    | none =>
      have hblk' : blk' = pf.mfr.blockEquiv.symm none := (Equiv.eq_symm_apply _).mpr hb'
      exact absurd hblk'.symm hne
    | some h₁ =>
      have hblk' : blk' = pf.mfr.blockEquiv.symm (some h₁) := (Equiv.eq_symm_apply _).mpr hb'
      subst hblk'
      let k₁ : Fin (2 * pf.m + 1) := Fin.cast (frameBlocks_rank_sym fsp) c
      have hc1 : c = Fin.cast (frameBlocks_rank_sym fsp).symm k₁ := Fin.ext rfl
      rw [hc1, frameFlatBlockEquiv_sym fsp k₁, frameFlatBlockEquiv_sc fsp h₁ c']
      simp [frameFlagMatFlat, Matrix.reindex_apply, Matrix.fromBlocks]
  | some h₀ =>
    have hblk : blk = pf.mfr.blockEquiv.symm (some h₀) := (Equiv.eq_symm_apply _).mpr hb
    subst hblk
    cases hb' : pf.mfr.blockEquiv blk' with
    | none =>
      have hblk' : blk' = pf.mfr.blockEquiv.symm none := (Equiv.eq_symm_apply _).mpr hb'
      subst hblk'
      let k₂ : Fin (2 * pf.m + 1) := Fin.cast (frameBlocks_rank_sym fsp) c'
      have hc2 : c' = Fin.cast (frameBlocks_rank_sym fsp).symm k₂ := Fin.ext rfl
      rw [hc2, frameFlatBlockEquiv_sc fsp h₀ c, frameFlatBlockEquiv_sym fsp k₂]
      simp [frameFlagMatFlat, Matrix.reindex_apply, Matrix.fromBlocks]
    | some h₁ =>
      have hblk' : blk' = pf.mfr.blockEquiv.symm (some h₁) := (Equiv.eq_symm_apply _).mpr hb'
      subst hblk'
      have hhne : h₀ ≠ h₁ := fun h => hne (by subst h; rfl)
      rw [frameFlatBlockEquiv_sc fsp h₀ c, frameFlatBlockEquiv_sc fsp h₁ c']
      have hfin_ne : Fintype.equivFin pf.pres.ιH h₀ ≠ Fintype.equivFin pf.pres.ιH h₁ :=
        fun h => hhne ((Fintype.equivFin pf.pres.ιH).injective h)
      simp [frameFlagMatFlat, Matrix.reindex_apply, Matrix.fromBlocks, hfin_ne]

/-- Block-diagonal flag multiplication compatibility: multiplying by `coldFlagMat pf v` on column
`frameBlockSigmaEquiv fsp ⟨blk, c⟩` equals multiplying by `(frameBlocks fsp blk).flagMatrix v` on block `blk`! -/
theorem sum_coldFlagMat_sigmaEquiv {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (v : FinPlace (EM spec.base pf.M))
    (x : Fin (frameRank pf) → 𝓞 (EM spec.base pf.M))
    (blk : Fin (frameNumBlocks pf)) (c : Fin (frameBlocks fsp blk).rank) :
    ∑ col : Fin (frameRank pf), coldFlagMat pf v (frameBlockSigmaEquiv fsp ⟨blk, c⟩) col * x col =
      ∑ c' : Fin (frameBlocks fsp blk).rank,
        (frameBlocks fsp blk).flagMatrix v c c' * x (frameBlockSigmaEquiv fsp ⟨blk, c'⟩) := by
  rw [← Equiv.sum_comp (frameBlockSigmaEquiv fsp), Fintype.sum_sigma]
  rw [Finset.sum_eq_single blk]
  · refine Finset.sum_congr rfl fun c' _ => ?_
    congr 1
    rw [coldFlagMat_eq_submatrix_flat pf v, Matrix.submatrix_apply]
    unfold frameBlockSigmaEquiv
    simp only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply,
      Equiv.apply_symm_apply]
    exact frameFlagMatFlat_blockEquiv_diag fsp v blk c c'
  · intro blk' _ hne
    refine Finset.sum_eq_zero fun c' _ => ?_
    have h0 : coldFlagMat pf v (frameBlockSigmaEquiv fsp ⟨blk, c⟩)
        (frameBlockSigmaEquiv fsp ⟨blk', c'⟩) = 0 := by
      rw [coldFlagMat_eq_submatrix_flat pf v, Matrix.submatrix_apply]
      unfold frameBlockSigmaEquiv
      simp only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply,
        Equiv.apply_symm_apply]
      exact frameFlagMatFlat_blockEquiv_offDiag fsp v blk blk' (Ne.symm hne) c c'
    rw [h0, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ blk) hnot

/-- The `FilteredSignals` constructed from `CalibratedSystem`'s bottom `r` primed coordinates `x_prime`. -/
def frameFilteredSignals {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf)
    {X A_idx : Type} {A_X : Env X} {b_batch : ℕ} (I₀ : Sector)
    (x_prime : Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf) + frameRank pf) →
      A_idx → Fin b_batch → X → 𝓞 (EM spec.base pf.M))
    (hx_prime : ∀ i α d, A_X.Typed I₀ (x_prime i α d))
    (d_α : A_idx → ℝ) (t_h : Fin (frameNumBlocks pf) → ℝ) :
    FilteredSignals (EM spec.base pf.M) A_X (A_idx × Fin b_batch) (fun blk => (frameBlocks fsp blk).rank) where
  cut _ := Cut.full I₀
  y j blk w c :=
    x_prime (Fin.natAdd (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf))
      (frameBlockSigmaEquiv fsp ⟨blk, c⟩)) j.1 j.2 w
  typed j blk _ _ h0 := funext fun c =>
    hx_prime (Fin.natAdd _ (frameBlockSigmaEquiv fsp ⟨blk, c⟩)) j.1 j.2 h0
  d j := d_α j.1
  t := t_h

/-- The top `k_tot` difference-form exact taps at heights `d_α α + U` on `A_X`. -/
def frameDiffTest {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (L_pkt : Matrix (Fin (Fintype.card pf.pres.ιP)) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    {X A_idx : Type} [Fintype A_idx] {A_X : Env X} {b_batch : ℕ} (I₀ : Sector)
    (x_prime : Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf) + frameRank pf) →
      A_idx → Fin b_batch → X → 𝓞 (EM spec.base pf.M))
    (hx_prime : ∀ i α d, A_X.Typed I₀ (x_prime i α d))
    (d_α : A_idx → ℝ) (U : ℝ) : Test (EM spec.base pf.M) A_X :=
  let r := frameRank pf
  let k_tot := Fintype.card pf.pres.ιP + (r + r)
  let L_row := frameAugRowMat pf L_pkt A
  ∑ i : Fin k_tot, ∑ α : A_idx, ∑ d : Fin b_batch,
    Test.tap ⟨Cut.full I₀,
      fun w => x_prime (Fin.castAdd r i) α d w -
        ∑ j : Fin r, L_row i j * x_prime (Fin.natAdd k_tot j) α d w,
      fun _ _ h0 => congrArg₂ (· - ·) (hx_prime (Fin.castAdd r i) α d h0)
        (Finset.sum_congr rfl fun j _ => congrArg (L_row i j * ·) (hx_prime (Fin.natAdd k_tot j) α d h0)),
      0⟩ (d_α α + U)

lemma frameDiffTest_taps {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (L_pkt : Matrix (Fin (Fintype.card pf.pres.ιP)) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    {X A_idx : Type} [Fintype A_idx] {A_X : Env X} {b_batch : ℕ} (I₀ : Sector)
    (x_prime : Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf) + frameRank pf) →
      A_idx → Fin b_batch → X → 𝓞 (EM spec.base pf.M))
    (hx_prime : ∀ i α d, A_X.Typed I₀ (x_prime i α d))
    (d_α : A_idx → ℝ) (U : ℝ) :
    (frameDiffTest L_pkt A I₀ x_prime hx_prime d_α U).Taps := by
  unfold frameDiffTest Test.Taps
  rw [Test.all_sum]; intro i _
  rw [Test.all_sum]; intro α _
  rw [Test.all_sum]; intro d _
  exact Test.all_tap _ _ _

private lemma fromBlocks_top_row_sum {k_tot r : ℕ} {R : Type*} [CommRing R]
    (L_row : Fin k_tot → Fin r → R) (B : Matrix (Fin r) (Fin r) R)
    (i : Fin k_tot) (v : Fin (k_tot + r) → R) :
    ∑ j : Fin (k_tot + r),
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-Matrix.of L_row) 0 B)
        (Fin.castAdd r i) j * v j =
      v (Fin.castAdd r i) - ∑ j : Fin r, L_row i j * v (Fin.natAdd k_tot j) := by
  rw [Fin.sum_univ_add]
  have h1 : ∑ j : Fin k_tot,
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-Matrix.of L_row) 0 B)
        (Fin.castAdd r i) (Fin.castAdd r j) * v (Fin.castAdd r j) = v (Fin.castAdd r i) := by
    simp [Matrix.reindex_apply, Matrix.fromBlocks, Matrix.one_apply]
  have h2 : ∑ j : Fin r,
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-Matrix.of L_row) 0 B)
        (Fin.castAdd r i) (Fin.natAdd k_tot j) * v (Fin.natAdd k_tot j) =
      -(∑ j : Fin r, L_row i j * v (Fin.natAdd k_tot j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.reindex_apply, Matrix.fromBlocks]
  rw [h1, h2, sub_eq_add_neg]

private lemma fromBlocks_bot_row_sum {k_tot r : ℕ} {R : Type*} [CommRing R]
    (L_row : Fin k_tot → Fin r → R) (B : Matrix (Fin r) (Fin r) R)
    (i : Fin r) (v : Fin (k_tot + r) → R) :
    ∑ j : Fin (k_tot + r),
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-Matrix.of L_row) 0 B)
        (Fin.natAdd k_tot i) j * v j =
      ∑ j : Fin r, B i j * v (Fin.natAdd k_tot j) := by
  rw [Fin.sum_univ_add]
  have h1 : ∑ j : Fin k_tot,
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-Matrix.of L_row) 0 B)
        (Fin.natAdd k_tot i) (Fin.castAdd r j) * v (Fin.castAdd r j) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Matrix.reindex_apply, Matrix.fromBlocks]
  have h2 : ∑ j : Fin r,
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-Matrix.of L_row) 0 B)
        (Fin.natAdd k_tot i) (Fin.natAdd k_tot j) * v (Fin.natAdd k_tot j) =
      ∑ j : Fin r, B i j * v (Fin.natAdd k_tot j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.reindex_apply, Matrix.fromBlocks]
  rw [h1, zero_add, h2]

/-- Exact equality between `CalibratedSystem.pure_test_cost`'s `T_row_pure` at `h_base = (U, t_h)`
and `frameDiffTest + Y.taps0`! -/
theorem frame_rowPure_eq_diff_add_taps0 {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf)
    (L_pkt : Matrix (Fin (Fintype.card pf.pres.ιP)) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    {X A_idx : Type} [Fintype A_idx] {A_X : Env X} {b_batch : ℕ} (I₀ : Sector)
    (x_prime : Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf) + frameRank pf) →
      A_idx → Fin b_batch → X → 𝓞 (EM spec.base pf.M))
    (hx_prime : ∀ i α d, A_X.Typed I₀ (x_prime i α d))
    (d_α : A_idx → ℝ) (t_h : Fin (frameNumBlocks pf) → ℝ) (U : ℝ) :
    let r := frameRank pf
    let k_tot := Fintype.card pf.pres.ιP + (r + r)
    let M_diff := frameMDiff pf L_pkt A
    let h_base : Fin (k_tot + r) → ℝ :=
      Fin.addCases (motive := fun _ => ℝ) (fun _ => U) (fun j => t_h (frameBlockOfCol pf j))
    let y_row (i : Fin (k_tot + r)) (α : A_idx) (d : Fin b_batch) (w : X) : 𝓞 (EM spec.base pf.M) :=
      ∑ j : Fin (k_tot + r), M_diff i j * x_prime j α d w
    let hy : ∀ i α d, A_X.Typed I₀ (y_row i α d) := fun i α d _ _ h0 =>
      Finset.sum_congr rfl fun j _ => congrArg (M_diff i j * ·) (hx_prime j α d h0)
    (∑ i : Fin (k_tot + r), ∑ α : A_idx, ∑ d : Fin b_batch,
      Test.tap ⟨Cut.full I₀, y_row i α d, hy i α d, 0⟩ (d_α α + h_base i)) =
      frameDiffTest L_pkt A I₀ x_prime hx_prime d_α U +
        (frameFilteredSignals fsp I₀ x_prime hx_prime d_α t_h).taps0 := by
  intro r k_tot M_diff h_base y_row hy
  rw [Fin.sum_univ_add]
  congr 1
  · unfold frameDiffTest
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun d _ => ?_
    have hhi : h_base (Fin.castAdd r i) = U := Fin.addCases_left ..
    rw [hhi]
    congr 1
    exact Tap.ext rfl (funext fun w =>
      fromBlocks_top_row_sum (frameAugRowMat pf L_pkt A) 1 i (fun j => x_prime j α d w)) rfl
  · unfold FilteredSignals.taps0
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hswap : (∑ α : A_idx, ∑ i : Fin r, ∑ d : Fin b_batch,
        Test.tap ⟨Cut.full I₀, y_row (Fin.natAdd k_tot i) α d, hy (Fin.natAdd k_tot i) α d, 0⟩
          (d_α α + h_base (Fin.natAdd k_tot i))) =
        ∑ α : A_idx, ∑ d : Fin b_batch, ∑ i : Fin r,
          Test.tap ⟨Cut.full I₀, y_row (Fin.natAdd k_tot i) α d, hy (Fin.natAdd k_tot i) α d, 0⟩
            (d_α α + h_base (Fin.natAdd k_tot i)) :=
      Finset.sum_congr rfl fun α _ => Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← Equiv.sum_comp (frameBlockSigmaEquiv fsp), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun blk _ => Finset.sum_congr rfl fun c _ => ?_
    have hhi : h_base (Fin.natAdd k_tot (frameBlockSigmaEquiv fsp ⟨blk, c⟩)) = t_h blk := by
      dsimp only [h_base]
      rw [Fin.addCases_right, frameBlockOfCol_sigmaEquiv]
    rw [hhi]
    congr 1
    refine Tap.ext rfl (funext fun w => ?_) rfl
    have hbot := fromBlocks_bot_row_sum (frameAugRowMat pf L_pkt A) 1
      (frameBlockSigmaEquiv fsp ⟨blk, c⟩) (fun j => x_prime j α d w)
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at hbot
    exact hbot

/-- Exact equality between `CalibratedSystem.pure_test_cost`'s `T_row_pure` at `h_shift = (U, t_h - δ)`
and `frameDiffTest + Y.tapsShift (fun blk => (frameBlocks fsp blk).delta)`! -/
theorem frame_rowPure_eq_diff_add_tapsShift {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf)
    (L_pkt : Matrix (Fin (Fintype.card pf.pres.ιP)) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    {X A_idx : Type} [Fintype A_idx] {A_X : Env X} {b_batch : ℕ} (I₀ : Sector)
    (x_prime : Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf) + frameRank pf) →
      A_idx → Fin b_batch → X → 𝓞 (EM spec.base pf.M))
    (hx_prime : ∀ i α d, A_X.Typed I₀ (x_prime i α d))
    (d_α : A_idx → ℝ) (t_h : Fin (frameNumBlocks pf) → ℝ) (U : ℝ) :
    let r := frameRank pf
    let k_tot := Fintype.card pf.pres.ιP + (r + r)
    let M_diff := frameMDiff pf L_pkt A
    let h_shift : Fin (k_tot + r) → ℝ :=
      Fin.addCases (motive := fun _ => ℝ) (fun _ => U)
        (fun j => t_h (frameBlockOfCol pf j) - pf.X.delta (pf.mfr.blockEquiv (frameBlockOfCol pf j)))
    let y_row (i : Fin (k_tot + r)) (α : A_idx) (d : Fin b_batch) (w : X) : 𝓞 (EM spec.base pf.M) :=
      ∑ j : Fin (k_tot + r), M_diff i j * x_prime j α d w
    let hy : ∀ i α d, A_X.Typed I₀ (y_row i α d) := fun i α d _ _ h0 =>
      Finset.sum_congr rfl fun j _ => congrArg (M_diff i j * ·) (hx_prime j α d h0)
    (∑ i : Fin (k_tot + r), ∑ α : A_idx, ∑ d : Fin b_batch,
      Test.tap ⟨Cut.full I₀, y_row i α d, hy i α d, 0⟩ (d_α α + h_shift i)) =
      frameDiffTest L_pkt A I₀ x_prime hx_prime d_α U +
        (frameFilteredSignals fsp I₀ x_prime hx_prime d_α t_h).tapsShift
          (fun blk => (frameBlocks fsp blk).delta) := by
  intro r k_tot M_diff h_shift y_row hy
  rw [Fin.sum_univ_add]
  congr 1
  · unfold frameDiffTest
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun d _ => ?_
    have hhi : h_shift (Fin.castAdd r i) = U := Fin.addCases_left ..
    rw [hhi]
    congr 1
    exact Tap.ext rfl (funext fun w =>
      fromBlocks_top_row_sum (frameAugRowMat pf L_pkt A) 1 i (fun j => x_prime j α d w)) rfl
  · unfold FilteredSignals.tapsShift
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hswap : (∑ α : A_idx, ∑ i : Fin r, ∑ d : Fin b_batch,
        Test.tap ⟨Cut.full I₀, y_row (Fin.natAdd k_tot i) α d, hy (Fin.natAdd k_tot i) α d, 0⟩
          (d_α α + h_shift (Fin.natAdd k_tot i))) =
        ∑ α : A_idx, ∑ d : Fin b_batch, ∑ i : Fin r,
          Test.tap ⟨Cut.full I₀, y_row (Fin.natAdd k_tot i) α d, hy (Fin.natAdd k_tot i) α d, 0⟩
            (d_α α + h_shift (Fin.natAdd k_tot i)) :=
      Finset.sum_congr rfl fun α _ => Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← Equiv.sum_comp (frameBlockSigmaEquiv fsp), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun blk _ => Finset.sum_congr rfl fun c _ => ?_
    have hhi : d_α α + h_shift (Fin.natAdd k_tot (frameBlockSigmaEquiv fsp ⟨blk, c⟩)) =
        d_α α + t_h blk - (frameBlocks fsp blk).delta := by
      dsimp only [h_shift]
      rw [Fin.addCases_right, frameBlockOfCol_sigmaEquiv, frameBlocks_delta fsp blk]
      ring
    rw [hhi]
    congr 1
    refine Tap.ext rfl (funext fun w => ?_) rfl
    have hbot := fromBlocks_bot_row_sum (frameAugRowMat pf L_pkt A) 1
      (frameBlockSigmaEquiv fsp ⟨blk, c⟩) (fun j => x_prime j α d w)
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at hbot
    exact hbot

/-- Exact equality between the `frameMFlag v` row taps on `x_prime` at `h_flag v = (U, t_h + w_v)`
and `frameDiffTest + Y.tapsFlag (flagMatrix v) (flagWeights v)`! -/
theorem frame_rowFlag_eq_diff_add_tapsFlag {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf)
    (L_pkt : Matrix (Fin (Fintype.card pf.pres.ιP)) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    {X A_idx : Type} [Fintype A_idx] {A_X : Env X} {b_batch : ℕ} (I₀ : Sector)
    (x_prime : Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf) + frameRank pf) →
      A_idx → Fin b_batch → X → 𝓞 (EM spec.base pf.M))
    (hx_prime : ∀ i α d, A_X.Typed I₀ (x_prime i α d))
    (d_α : A_idx → ℝ) (t_h : Fin (frameNumBlocks pf) → ℝ) (U : ℝ)
    (v : FinPlace (EM spec.base pf.M)) :
    let r := frameRank pf
    let k_tot := Fintype.card pf.pres.ιP + (r + r)
    let M_fl := frameMFlag pf L_pkt A v
    let h_flag : Fin (k_tot + r) → ℝ :=
      Fin.addCases (motive := fun _ => ℝ) (fun _ => U)
        (fun j => t_h (frameBlockOfCol pf j) + coldFlagWeight pf v j)
    let y_row (i : Fin (k_tot + r)) (α : A_idx) (d : Fin b_batch) (w : X) : 𝓞 (EM spec.base pf.M) :=
      ∑ j : Fin (k_tot + r), M_fl i j * x_prime j α d w
    let hy : ∀ i α d, A_X.Typed I₀ (y_row i α d) := fun i α d _ _ h0 =>
      Finset.sum_congr rfl fun j _ => congrArg (M_fl i j * ·) (hx_prime j α d h0)
    (∑ i : Fin (k_tot + r), ∑ α : A_idx, ∑ d : Fin b_batch,
      Test.tap ⟨Cut.full I₀, y_row i α d, hy i α d, 0⟩ (d_α α + h_flag i)) =
      frameDiffTest L_pkt A I₀ x_prime hx_prime d_α U +
        (frameFilteredSignals fsp I₀ x_prime hx_prime d_α t_h).tapsFlag
          (fun blk => (frameBlocks fsp blk).flagMatrix v)
          (fun blk => (frameBlocks fsp blk).flagWeights v) := by
  intro r k_tot M_fl h_flag y_row hy
  rw [Fin.sum_univ_add]
  congr 1
  · unfold frameDiffTest
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun d _ => ?_
    have hhi : h_flag (Fin.castAdd r i) = U := Fin.addCases_left ..
    rw [hhi]
    congr 1
    exact Tap.ext rfl (funext fun w =>
      fromBlocks_top_row_sum (frameAugRowMat pf L_pkt A) (coldFlagMat pf v) i (fun j => x_prime j α d w)) rfl
  · unfold FilteredSignals.tapsFlag
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hswap : (∑ α : A_idx, ∑ i : Fin r, ∑ d : Fin b_batch,
        Test.tap ⟨Cut.full I₀, y_row (Fin.natAdd k_tot i) α d, hy (Fin.natAdd k_tot i) α d, 0⟩
          (d_α α + h_flag (Fin.natAdd k_tot i))) =
        ∑ α : A_idx, ∑ d : Fin b_batch, ∑ i : Fin r,
          Test.tap ⟨Cut.full I₀, y_row (Fin.natAdd k_tot i) α d, hy (Fin.natAdd k_tot i) α d, 0⟩
            (d_α α + h_flag (Fin.natAdd k_tot i)) :=
      Finset.sum_congr rfl fun α _ => Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← Equiv.sum_comp (frameBlockSigmaEquiv fsp), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun blk _ => Finset.sum_congr rfl fun c _ => ?_
    have hhi : d_α α + h_flag (Fin.natAdd k_tot (frameBlockSigmaEquiv fsp ⟨blk, c⟩)) =
        d_α α + t_h blk + (frameBlocks fsp blk).flagWeights v c := by
      dsimp only [h_flag]
      rw [Fin.addCases_right, frameBlockOfCol_sigmaEquiv, coldFlagWeight_sigmaEquiv]
      ring
    rw [hhi]
    congr 1
    refine Tap.ext rfl (funext fun w => ?_) rfl
    dsimp only [y_row, M_fl, frameMFlag, frameFilteredSignals, FilteredSignals.flagTap, k_tot, r]
    have hbot := fromBlocks_bot_row_sum (frameAugRowMat pf L_pkt A) (coldFlagMat pf v)
      (frameBlockSigmaEquiv fsp ⟨blk, c⟩) (fun j => x_prime j α d w)
    rw [hbot]
    exact sum_coldFlagMat_sigmaEquiv fsp v (fun col => x_prime (Fin.natAdd k_tot col) α d w) blk c

end FilteredSignalsTestBridge

/-! ## Section 3 · `mergeTouching` Enlarged-Window Reading Identity & `leafJointGroup` Match -/

section MergedLeafJointGroupBridge

variable {K : Type} [Field K] [NumberField K]

/-- Two touching bands `[a, b)` and `[b, c)` enlarged by `ε > 0` overlap at `b` and their union
is identically `[exp (-ε) * a, exp ε * c)`, so their window readings on ANY lab `L` have the
exact same join as the single merged enlarged window! -/
theorem read_win_enlargeBand_union [Profiles] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    [L.WindowLaws] {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (w : Win K A) {a b c ε H : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hε : 0 < ε) (_hH : 0 ≤ H) :
    let D₁ : Band := ⟨a, b, ha, hab⟩
    let D₂ : Band := ⟨b, c, ha.trans hab, hbc⟩
    let D₁₂ : Band := ⟨a, c, ha, hab.trans hbc⟩
    w.read L (enlargeBand ε hε.le D₁) H 0 ⊔ w.read L (enlargeBand ε hε.le D₂) H 0 =
      w.read L (enlargeBand ε hε.le D₁₂) H 0 := by
  intro D₁ D₂ D₁₂
  have h1_sub : ∀ r, r ∈ enlargeBand ε hε.le D₁ → r ∈ enlargeBand ε hε.le D₁₂ := fun r hr =>
    ⟨hr.1, hr.2.trans (mul_lt_mul_of_pos_left hbc (Real.exp_pos ε))⟩
  have h2_sub : ∀ r, r ∈ enlargeBand ε hε.le D₂ → r ∈ enlargeBand ε hε.le D₁₂ := fun r hr =>
    ⟨(mul_lt_mul_of_pos_left hab (Real.exp_pos (-ε))).le.trans hr.1, hr.2⟩
  have hlid_eq : ∀ (B : Band) (r : ℝ), B.lid 0 H 0 r = if r ∈ B then max 0 H else 0 := fun B r => by
    simp [Band.lid]
  refine le_antisymm ?_ ?_
  · refine sup_le ?_ ?_
    · rw [Read.le_iff]
      intro W z hsees
      rw [Win.sees_read] at hsees ⊢
      refine ⟨hsees.1, hsees.2.mono ((enlargeBand ε hε.le D₁₂).window_lid 0 H 0).toRadial
        ((enlargeBand ε hε.le D₁).window_lid 0 H 0).toRadial fun r _ => ?_⟩
      rw [hlid_eq, hlid_eq]
      split_ifs with h1 h12
      · exact le_rfl
      · exact absurd (h1_sub r h1) h12
      · exact le_max_left 0 H
      · exact le_rfl
    · rw [Read.le_iff]
      intro W z hsees
      rw [Win.sees_read] at hsees ⊢
      refine ⟨hsees.1, hsees.2.mono ((enlargeBand ε hε.le D₁₂).window_lid 0 H 0).toRadial
        ((enlargeBand ε hε.le D₂).window_lid 0 H 0).toRadial fun r _ => ?_⟩
      rw [hlid_eq, hlid_eq]
      split_ifs with h2 h12
      · exact le_rfl
      · exact absurd (h2_sub r h2) h12
      · exact le_max_left 0 H
      · exact le_rfl
  · rw [Read.le_iff]
    intro W z hsees
    have h1 : W.Sees (w.read L (enlargeBand ε hε.le D₁) H 0) z :=
      (Read.le_iff.mp le_sup_left) W z hsees
    have h2 : W.Sees (w.read L (enlargeBand ε hε.le D₂) H 0) z :=
      (Read.le_iff.mp le_sup_right) W z hsees
    rw [Win.sees_read] at h1 h2 ⊢
    refine ⟨h1.1, ?_⟩
    let parts : Fin 2 → Band := ![enlargeBand ε hε.le D₁, enlargeBand ε hε.le D₂]
    refine ScaledModel.RealizesProfile.of_cover (s := Finset.univ)
      (f := fun i : Fin 2 => (parts i).lid 0 H 0)
      (fun i _ => by fin_cases i; exact h1.2; exact h2.2)
      (fun i _ => ((parts i).window_lid 0 H 0).toRadial)
      (((enlargeBand ε hε.le D₁₂).window_lid 0 H 0).toRadial) fun r _ => ?_
    rw [hlid_eq (enlargeBand ε hε.le D₁₂) r]
    by_cases hr : r ∈ enlargeBand ε hε.le D₁₂
    · rw [ite_eq_left hr]
      by_cases hlt : r < Real.exp ε * b
      · refine ⟨0, Finset.mem_univ _, ?_⟩
        rw [hlid_eq (parts 0) r, ite_eq_left (show r ∈ parts 0 from ⟨hr.1, hlt⟩)]
      · push Not at hlt
        have hlt_b : Real.exp (-ε) * b < Real.exp ε * b :=
          mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by linarith)) (ha.trans hab)
        refine ⟨1, Finset.mem_univ _, ?_⟩
        rw [hlid_eq (parts 1) r, ite_eq_left (show r ∈ parts 1 from ⟨hlt_b.le.trans hlt, hr.2⟩)]
    · rw [ite_eq_right hr]
      refine ⟨0, Finset.mem_univ _, ?_⟩
      rw [hlid_eq (parts 0) r]
      split_ifs
      · exact le_max_left 0 H
      · exact le_rfl

/-- Band associated to a strict `BandPiece` (`q < p`) after multiplying by `s > 0` and enlarging by `ε ≥ 0`. -/
def pieceEnlargedBand {G : Type} (b : BandPiece G) (hlt : b.q < b.p)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) : Band :=
  enlargeBand ε hε ⟨s * b.p⁻¹, s * b.q⁻¹, mul_pos hs (inv_pos.mpr b.hp_pos),
    mul_lt_mul_of_pos_left (inv_strictAnti₀ b.hq_pos hlt) hs⟩

lemma pieceEnlargedBand_eq_scale_enlargePiece {G : Type} (b : BandPiece G) (hlt : b.q < b.p)
    {κ₀ c_l ε : ℝ} (hκ₀ : 0 < κ₀) (hc_l : 0 < c_l) (hε : 0 ≤ ε) :
    let b_sc := BandPiece.scale (inv_pos.mpr hc_l) b
    let b_en := enlargePiece hε b_sc
    have hlt_en : b_en.q < b_en.p := enlargePiece_strict hε
      (mul_lt_mul_of_pos_left hlt (inv_pos.mpr hc_l))
    (⟨b_en.p⁻¹, b_en.q⁻¹, inv_pos.mpr b_en.hp_pos, inv_strictAnti₀ b_en.hq_pos hlt_en⟩ : Band).scale κ₀ hκ₀ =
      pieceEnlargedBand b hlt (mul_pos hκ₀ hc_l) hε := by
  intro b_sc b_en hlt_en
  ext
  · simp only [Band.scale, pieceEnlargedBand, enlargeBand, b_en, b_sc, enlargePiece, BandPiece.scale,
      mul_inv, inv_inv, ← Real.exp_neg]
    ring
  · simp only [Band.scale, pieceEnlargedBand, enlargeBand, b_en, b_sc, enlargePiece, BandPiece.scale,
      mul_inv, inv_inv, ← Real.exp_neg, neg_neg]
    ring

private lemma mergeTouching_label_aux {G : Type} (g : G) :
    ∀ L : List (BandPiece G), (∀ b ∈ L, b.label = g) → ∀ b ∈ mergeTouching g L, b.label = g
  | [], _, _, hb => by simp [mergeTouching] at hb
  | [x], hlab, b, hb => by
    simp only [mergeTouching, List.mem_singleton] at hb
    subst hb; exact hlab b (List.mem_singleton_self _)
  | b₁ :: b₂ :: rest, hlab, b, hb => by
    unfold mergeTouching at hb
    split_ifs at hb with h
    · refine mergeTouching_label_aux g _ ?_ b hb
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hrest
      · rfl
      · exact hlab y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest))
    · rcases List.mem_cons.mp hb with rfl | htail
      · exact hlab b (List.mem_cons_self ..)
      · exact mergeTouching_label_aux g (b₂ :: rest) (fun y hy => hlab y (List.mem_cons_of_mem _ hy)) b htail
termination_by L => L.length

/-- Non-dependent enlarged-window reading of a `BandPiece` (`⊥` if degenerate), eliminating
all dependent `.attach` proofs during `mergeTouching` recursion. -/
private def pieceEnlargedRead [Profiles] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) [L.WindowLaws]
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (w : Win K A) {s ε H : ℝ} (hs : 0 < s) (hε : 0 ≤ ε)
    (b : BandPiece Gal(K/ℚ)) : Read L.series (fun _ => A) :=
  if h : b.q < b.p then w.read L (pieceEnlargedBand b h hs hε) H 0 else ⊥

private lemma list_sup_mergeTouching_enlarge [Profiles] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) [L.WindowLaws]
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (w : Win K A) {s ε H : ℝ} (hs : 0 < s) (hε : 0 < ε) (hH : 0 ≤ H) (g : Gal(K/ℚ)) :
    ∀ (lst : List (BandPiece Gal(K/ℚ))), (∀ b ∈ lst, b.q < b.p) →
      (lst.map (pieceEnlargedRead L w hs hε.le (H := H))).foldr (· ⊔ ·) ⊥ =
      ((mergeTouching g lst).map (pieceEnlargedRead L w hs hε.le (H := H))).foldr (· ⊔ ·) ⊥ := by
  intro lst
  induction hlen : lst.length using Nat.strong_induction_on generalizing lst with
  | _ m ih =>
    intro hlt
    match lst with
    | [] => rw [mergeTouching]
    | [b] => rw [mergeTouching]
    | b₁ :: b₂ :: rest =>
      have h1_lt : b₁.q < b₁.p := hlt b₁ (List.mem_cons_self ..)
      have h2_lt : b₂.q < b₂.p := hlt b₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      by_cases hpq : b₁.p = b₂.q
      · let b₁₂ : BandPiece Gal(K/ℚ) := ⟨b₁.q, b₂.p, g, b₁.hq_pos, b₁.hle.trans (hpq ▸ b₂.hle)⟩
        have h12_lt : b₁₂.q < b₁₂.p := by dsimp only [b₁₂]; linarith
        have hlt' : ∀ b ∈ b₁₂ :: rest, b.q < b.p := by
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hr
          · exact h12_lt
          · exact hlt b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
        rw [mergeTouching, dite_eq_left hpq]
        have hstep := ih (b₁₂ :: rest).length (by simp [← hlen]) (b₁₂ :: rest) rfl hlt'
        rw [← hstep]
        simp only [List.map_cons, List.foldr_cons, ← sup_assoc]
        congr 1
        dsimp only [pieceEnlargedRead]
        rw [dite_eq_left h1_lt, dite_eq_left h2_lt, dite_eq_left h12_lt]
        have hmerge := read_win_enlargeBand_union L w (a := s * b₂.p⁻¹) (b := s * b₁.p⁻¹) (c := s * b₁.q⁻¹)
          (mul_pos hs (inv_pos.mpr b₂.hp_pos))
          (mul_lt_mul_of_pos_left (inv_strictAnti₀ b₁.hp_pos (by linarith)) hs)
          (mul_lt_mul_of_pos_left (inv_strictAnti₀ b₁.hq_pos h1_lt) hs)
          hε hH
        rw [sup_comm]
        have h2_eq : pieceEnlargedBand b₂ h2_lt hs hε.le =
            enlargeBand ε hε.le ⟨s * b₂.p⁻¹, s * b₁.p⁻¹, mul_pos hs (inv_pos.mpr b₂.hp_pos),
              mul_lt_mul_of_pos_left (inv_strictAnti₀ b₁.hp_pos (by linarith)) hs⟩ := by
          ext <;> simp [pieceEnlargedBand, enlargeBand, hpq]
        rw [h2_eq]
        exact hmerge
      · rw [mergeTouching, dite_eq_right hpq]
        have hlt' : ∀ b ∈ b₂ :: rest, b.q < b.p := fun b hb => hlt b (List.mem_cons_of_mem _ hb)
        have hstep := ih (b₂ :: rest).length (by simp [← hlen]) (b₂ :: rest) rfl hlt'
        simp only [List.map_cons, List.foldr_cons]
        congr 1

private lemma finset_sup_eq_list_foldr {α β : Type*} [DecidableEq α] [SemilatticeSup β] [OrderBot β]
    (l : List α) (f : α → β) :
    (l.toFinset.sup f) = (l.map f).foldr (· ⊔ ·) ⊥ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.toFinset_cons, Finset.sup_insert, List.map_cons, List.foldr_cons, ih]

private lemma sum_fin_get_read_eq_foldr_nondep {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) [L.WindowLaws]
    {X : Type} [Finite X] [Nonempty X] {A : Env X} {α : Type*}
    (l : List α) (f : α → Test K A) :
    (∑ i : Fin l.length, f (l.get i)).read L =
      (l.map fun a => (f a).read L).foldr (· ⊔ ·) ⊥ := by
  induction l with
  | nil =>
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, Test.read_zero,
      List.map_nil, List.foldr_nil]
  | cons a rest ih =>
    have hsum : (∑ i : Fin (a :: rest).length, f ((a :: rest).get i)) =
        f a + ∑ i : Fin rest.length, f (rest.get i) :=
      Fin.sum_univ_succ _
    rw [hsum, Test.read_add]
    simp only [List.map_cons, List.foldr_cons]
    congr 1

/-- The concrete `JointGroup` for a nonempty leaf `(i₀, α, l)` built from `enlargeList hε (leafScaledPieces fsp j l)`. -/
def leafJointGroup {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf)
    {X A_idx : Type} {A_X : Env X} {b_batch : ℕ} (hb_pos : 0 < b_batch)
    {I₀ : Sector} {η : ℝ} (ta : TreeAngle (dyadicGateTree pf.pres.D) η I₀)
    (hleaf_mass : ∀ p : LeafPath (dyadicGateTree pf.pres.D), (ta.leafSec p).mass = I₀.mass)
    (x_leaf : Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf) + frameRank pf) →
      A_idx → LeafPath (dyadicGateTree pf.pres.D) → Fin b_batch → X → 𝓞 (EM spec.base pf.M))
    (hx_leaf : ∀ i α p d, A_X.Typed (ta.leafSec p) (x_leaf i α p d))
    {ε : ℝ} (hε : 0 ≤ ε)
    (T_M : ℝ)
    (i₀ : Fin (Fintype.card pf.pres.ιP)) (α : A_idx) (l : Fin pf.pres.D.numLeaves)
    (hne : 0 < (leafScaledPieces fsp ((Fintype.equivFin pf.pres.ιP).symm i₀) l).length)
    (hdisj : Archimedean.DisjointInteriors
      (enlargeList hε (leafScaledPieces fsp ((Fintype.equivFin pf.pres.ιP).symm i₀) l)))
    (hstrict : ∀ b ∈ enlargeList hε (leafScaledPieces fsp ((Fintype.equivFin pf.pres.ιP).symm i₀) l),
      b.q < b.p) :
    JointGroup (EM spec.base pf.M) A_X where
  d := b_batch
  hd := hb_pos
  ω := I₀.mass
  hω := I₀.mass_pos
  sec _ := ta.leafSec (dyadicGateTreeEquiv pf.pres.D l)
  hmass _ := hleaf_mass (dyadicGateTreeEquiv pf.pres.D l)
  sig d w := x_leaf (Fin.castAdd (frameRank pf) (Fin.castAdd (frameRank pf + frameRank pf) i₀))
    α (dyadicGateTreeEquiv pf.pres.D l) d w
  typed d := hx_leaf _ α (dyadicGateTreeEquiv pf.pres.D l) d
  J := enlargeList hε (leafScaledPieces fsp ((Fintype.equivFin pf.pres.ιP).symm i₀) l)
  hJ_ne := by simp [enlargeList, hne]
  hdisj := hdisj
  hpos i := hstrict _ (List.get_mem _ i)
  top _ _ := T_M

/-- `leafJointGroup.centeredVar` is bounded directly by `CalibratedSystem.hx_rms`! -/
theorem leafJointGroup_centeredVar_le {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf)
    {X A_idx : Type} [Finite X] [Nonempty X] {A_X : Env X} {b_batch : ℕ} (hb_pos : 0 < b_batch)
    {I₀ : Sector} {η : ℝ} (ta : TreeAngle (dyadicGateTree pf.pres.D) η I₀)
    (hleaf_mass : ∀ p : LeafPath (dyadicGateTree pf.pres.D), (ta.leafSec p).mass = I₀.mass)
    (x_leaf : Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf) + frameRank pf) →
      A_idx → LeafPath (dyadicGateTree pf.pres.D) → Fin b_batch → X → 𝓞 (EM spec.base pf.M))
    (hx_leaf : ∀ i α p d, A_X.Typed (ta.leafSec p) (x_leaf i α p d))
    {ε : ℝ} (hε : 0 ≤ ε) (T_M : ℝ)
    (i₀ : Fin (Fintype.card pf.pres.ιP)) (α : A_idx) (l : Fin pf.pres.D.numLeaves)
    (hne : 0 < (leafScaledPieces fsp ((Fintype.equivFin pf.pres.ιP).symm i₀) l).length)
    (hdisj : Archimedean.DisjointInteriors
      (enlargeList hε (leafScaledPieces fsp ((Fintype.equivFin pf.pres.ιP).symm i₀) l)))
    (hstrict : ∀ b ∈ enlargeList hε (leafScaledPieces fsp ((Fintype.equivFin pf.pres.ιP).symm i₀) l),
      b.q < b.p)
    {Y : ℝ}
    (hrms : (𝔼 d : Fin b_batch, 𝔼 ρ : EM spec.base pf.M →+* ℂ,
      uniformAverage (fun w : X =>
        ‖ρ (x_leaf (Fin.castAdd (frameRank pf) (Fin.castAdd (frameRank pf + frameRank pf) i₀))
          α (dyadicGateTreeEquiv pf.pres.D l) d w : EM spec.base pf.M)‖ ^ 2)) ≤ Y ^ 2) :
    (leafJointGroup fsp hb_pos ta hleaf_mass x_leaf hx_leaf hε T_M i₀ α l hne hdisj hstrict).centeredVar ≤
      Y ^ 2 := by
  let _ : Fintype X := Fintype.ofFinite X
  have h1 := (leafJointGroup fsp hb_pos ta hleaf_mass x_leaf hx_leaf hε T_M i₀ α l hne hdisj hstrict).centeredVar_le_uncentered
  refine h1.trans (le_trans (le_of_eq ?_) hrms)
  dsimp only [leafJointGroup]
  have hEq : (∑ d : Fin b_batch, ∑ ρ : EM spec.base pf.M →+* ℂ,
      𝔼 w : X, ‖ρ (x_leaf (Fin.castAdd (frameRank pf) (Fin.castAdd (frameRank pf + frameRank pf) i₀))
        α (dyadicGateTreeEquiv pf.pres.D l) d w : EM spec.base pf.M)‖ ^ 2) =
      ∑ d : Fin b_batch, ∑ ρ : EM spec.base pf.M →+* ℂ,
        uniformAverage (fun w : X =>
          ‖ρ (x_leaf (Fin.castAdd (frameRank pf) (Fin.castAdd (frameRank pf + frameRank pf) i₀))
            α (dyadicGateTreeEquiv pf.pres.D l) d w : EM spec.base pf.M)‖ ^ 2) :=
    Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun ρ _ => (uniformAverage_eq _).symm
  change 1 / ((b_batch : ℝ) * (Fintype.card (EM spec.base pf.M →+* ℂ) : ℝ)) *
      (∑ d : Fin b_batch, ∑ ρ : EM spec.base pf.M →+* ℂ,
        𝔼 w : X, ‖ρ (x_leaf (Fin.castAdd (frameRank pf) (Fin.castAdd (frameRank pf + frameRank pf) i₀))
          α (dyadicGateTreeEquiv pf.pres.D l) d w : EM spec.base pf.M)‖ ^ 2) = _
  rw [hEq]
  simp_rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin, ← Finset.sum_div, div_div]
  ring

/-- **Master Leaf-Reading Identity (`read_sum_leafJointGroup_eq_T_curr_marks`):**
on EVERY lab `L : ScaledModel v κ`, the reading of `CalibratedSystem.T_curr_marks_X` (using
unmerged `frameMarkingSlots`) equals the reading of `∑ g, (leafJointGroup g).test κ₀ hκ₀`
(using merged `leafScaledPieces`) IDENTICALLY! -/
theorem read_sum_leafJointGroup_eq_T_curr_marks [Profiles] {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf)
    {X A_idx : Type} [Finite X] [Nonempty X] [Fintype A_idx]
    {A_X : Env X} {b_batch : ℕ} (hb_pos : 0 < b_batch)
    {I₀ : Sector} {η : ℝ} (ta : TreeAngle (dyadicGateTree pf.pres.D) η I₀)
    (hleaf_mass : ∀ p : LeafPath (dyadicGateTree pf.pres.D), (ta.leafSec p).mass = I₀.mass)
    (x_leaf : Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf) + frameRank pf) →
      A_idx → LeafPath (dyadicGateTree pf.pres.D) → Fin b_batch → X → 𝓞 (EM spec.base pf.M))
    (hx_leaf : ∀ i α p d, A_X.Typed (ta.leafSec p) (x_leaf i α p d))
    {κ₀ ε T_M : ℝ} (hκ₀ : 0 < κ₀) (hε : 0 < ε) (hT_M : 0 ≤ T_M)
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
    T_curr.read L = T_grp.read L := by
  intro r k_p slots T_curr ιG T_grp
  -- Step 1: Drop the extension rows `Fin.natAdd k_p _` in `T_curr` (where `marked = false`).
  have hT_curr_pkt : T_curr =
      ∑ i₀ : Fin k_p, ∑ α : A_idx, ∑ l : Fin pf.pres.D.numLeaves, ∑ d : Fin b_batch,
        ∑ u ∈ Finset.univ.filter (fun u : Fin fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
            fsp.dLeafNat u.1 u.2 ((Fintype.equivFin pf.pres.ιP).symm i₀) l = 1),
          Test.win (Win.marker (ta.leafSec (dyadicGateTreeEquiv pf.pres.D l))
            (fun w => (runAut u.2) (x_leaf (Fin.castAdd r (Fin.castAdd (r + r) i₀)) α
              (dyadicGateTreeEquiv pf.pres.D l) d w))
            (fun _ _ h => congrArg (runAut u.2) (hx_leaf _ α _ d h)))
            (enlargeBand ε hε.le ((((fsp.part.piece u.1).scale κ₀ hκ₀).scale
              (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l)))) T_M := by
    dsimp only [T_curr]
    rw [Fin.sum_univ_add]
    have hext0 : ∑ i_ext : Fin (r + r), ∑ α : A_idx, ∑ p : LeafPath (dyadicGateTree pf.pres.D),
        ∑ d : Fin b_batch,
        ∑ u ∈ Finset.univ.filter (fun u => (slots u).marked (Fin.natAdd k_p i_ext) p = true),
          Test.win (Win.marker (ta.leafSec p)
            (fun w => (runAut (slots u).g) (x_leaf (Fin.castAdd r (Fin.natAdd k_p i_ext)) α p d w))
            (fun _ _ h => congrArg (runAut (slots u).g) (hx_leaf _ α p d h)))
            (enlargeBand ε hε.le (((slots u).band.scale κ₀ hκ₀).scale p.share p.share_pos)) T_M = 0 := by
      refine Finset.sum_eq_zero fun i_ext _ => Finset.sum_eq_zero fun α _ =>
        Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun d _ => ?_
      have hempty : (Finset.univ.filter (fun u => (slots u).marked (Fin.natAdd k_p i_ext) p = true)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u _
        dsimp only [slots, frameMarkingSlots, k_p]
        rw [Fin.addCases_right]
        exact Bool.false_ne_true
      rw [hempty, Finset.sum_empty]
    rw [hext0, add_zero]
    refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun α _ => ?_
    rw [← Equiv.sum_comp (dyadicGateTreeEquiv pf.pres.D)]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun d _ => ?_
    have hfilt : (Finset.univ.filter fun u : Fin fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
        (slots u).marked (Fin.castAdd (r + r) i₀) (dyadicGateTreeEquiv pf.pres.D l) = true) =
        Finset.univ.filter fun u : Fin fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
          fsp.dLeafNat u.1 u.2 ((Fintype.equivFin pf.pres.ιP).symm i₀) l = 1 := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, slots, frameMarkingSlots,
        Fin.addCases_left, Equiv.symm_apply_apply, decide_eq_true_eq]
    rw [hfilt]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsh : (dyadicGateTreeEquiv pf.pres.D l).share = pf.pres.D.leafShare l :=
      dyadicGateTreeEquiv_share pf.pres.D l
    congr 1
    ext <;> simp [enlargeBand, Band.scale, slots, frameMarkingSlots, hsh]
  -- Step 2: Compare `T_curr.read L` and `T_grp.read L` per `(i₀, α, l, d)`!
  have hsingle : ∀ (i₀ : Fin k_p) (α : A_idx) (l : Fin pf.pres.D.numLeaves) (d : Fin b_batch),
      let j := (Fintype.equivFin pf.pres.ιP).symm i₀
      let p := dyadicGateTreeEquiv pf.pres.D l
      let x := x_leaf (Fin.castAdd r (Fin.castAdd (r + r) i₀)) α p d
      let hx := hx_leaf (Fin.castAdd r (Fin.castAdd (r + r) i₀)) α p d
      (∑ u ∈ Finset.univ.filter (fun u : Fin fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
          fsp.dLeafNat u.1 u.2 j l = 1),
        Test.win (Win.marker (ta.leafSec p) (fun w => (runAut u.2) (x w))
          (fun _ _ h => congrArg (runAut u.2) (hx h)))
          (enlargeBand ε hε.le ((((fsp.part.piece u.1).scale κ₀ hκ₀).scale
            (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l)))) T_M).read L =
      if hne : 0 < (leafScaledPieces fsp j l).length then
        ((leafJointGroup fsp hb_pos ta hleaf_mass x_leaf hx_leaf hε.le T_M
          i₀ α l hne (hdisj j l) (hstrict j l)).block d).test κ₀ hκ₀ |>.read L
      else ⊥ := by
    intro i₀ α l d j p x hx
    -- Split the LHS by Galois element `g : Gal(EM spec.base pf.M / ℚ)`
    let w_g (g : Gal(EM spec.base pf.M / ℚ)) : Win (EM spec.base pf.M) A_X :=
      Win.marker (ta.leafSec p) (fun w => (runAut g) (x w))
        (fun _ _ h => congrArg (runAut g) (hx h))
    let c_l := pf.pres.D.leafShare l
    let hc_l := pf.pres.D.leafShare_pos l
    let rd_i (g : Gal(EM spec.base pf.M / ℚ)) (i : Fin fsp.N_part) : Read L.series (fun _ => A_X) :=
      (w_g g).read L (enlargeBand ε hε.le (((fsp.part.piece i).scale κ₀ hκ₀).scale c_l hc_l)) T_M 0
    let rd_g (g : Gal(EM spec.base pf.M / ℚ)) : Read L.series (fun _ => A_X) :=
      (Finset.univ.filter (fun i : Fin fsp.N_part => fsp.dLeafNat i g j l = 1)).sup (rd_i g)
    let rd_u (u : Fin fsp.N_part × Gal(EM spec.base pf.M / ℚ)) : Read L.series (fun _ => A_X) :=
      (Test.win (w_g u.2)
        (enlargeBand ε hε.le (((fsp.part.piece u.1).scale κ₀ hκ₀).scale c_l hc_l)) T_M).read L
    have hrd_u_eq : ∀ u, rd_u u = rd_i u.2 u.1 := fun u => by
      dsimp only [rd_u, rd_i]
      rw [Test.read_win, Win.slope_one rfl]
    have hLHS_g :
        (∑ u ∈ Finset.univ.filter (fun u : Fin fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
            fsp.dLeafNat u.1 u.2 j l = 1),
          Test.win (w_g u.2)
            (enlargeBand ε hε.le (((fsp.part.piece u.1).scale κ₀ hκ₀).scale c_l hc_l)) T_M).read L =
        Finset.univ.sup fun g : Gal(EM spec.base pf.M / ℚ) =>
          ((leafBandPiecesFor fsp j l g).map
            (pieceEnlargedRead L (w_g g) (mul_pos hκ₀ hc_l) hε.le (H := T_M))).foldr (· ⊔ ·) ⊥ := by
      rw [Test.read_sum]
      have hpart_g : (Finset.univ.filter (fun u : Fin fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
          fsp.dLeafNat u.1 u.2 j l = 1)).sup rd_u = Finset.univ.sup rd_g := by
        refine le_antisymm ?_ ?_
        · refine Finset.sup_le fun u hu => ?_
          have hu1 : fsp.dLeafNat u.1 u.2 j l = 1 := (Finset.mem_filter.mp hu).2
          rw [hrd_u_eq u]
          exact le_trans
            (Finset.le_sup (f := rd_i u.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, hu1⟩))
            (Finset.le_sup (f := rd_g) (Finset.mem_univ u.2))
        · refine Finset.sup_le fun g _ => Finset.sup_le fun i hi => ?_
          have hi1 : fsp.dLeafNat i g j l = 1 := (Finset.mem_filter.mp hi).2
          have hmem : (i, g) ∈ Finset.univ.filter (fun u : Fin fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
              fsp.dLeafNat u.1 u.2 j l = 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩
          rw [← hrd_u_eq (i, g)]
          exact Finset.le_sup (f := rd_u) hmem
      change (Finset.univ.filter (fun u : Fin fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
          fsp.dLeafNat u.1 u.2 j l = 1)).sup rd_u = _
      rw [hpart_g]
      refine Finset.sup_congr rfl fun g _ => ?_
      -- Compare `rd_g g` with `mergeTouching g (leafBandPiecesForRaw fsp j l g)`!
      let raw := leafBandPiecesForRaw fsp j l g
      have hraw_lt : ∀ b ∈ raw, b.q < b.p := by
        intro b hb
        rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
        exact one_div_lt_one_div_of_lt (fsp.part.piece i).pos (fsp.part.piece i).lt
      have hmerge := list_sup_mergeTouching_enlarge L (w_g g) (mul_pos hκ₀ hc_l) hε hT_M g raw hraw_lt
      change rd_g g = ((mergeTouching g raw).map (pieceEnlargedRead L (w_g g) (mul_pos hκ₀ hc_l) hε.le (H := T_M))).foldr (· ⊔ ·) ⊥
      rw [← hmerge]
      let active_g := Finset.univ.filter fun i : Fin fsp.N_part => fsp.dLeafNat i g j l = 1
      let rd_raw := pieceEnlargedRead L (w_g g) (mul_pos hκ₀ hc_l) hε.le (H := T_M)
      have hfold_eq : (raw.map rd_raw).foldr (· ⊔ ·) ⊥ = rd_g g := by
        rw [← finset_sup_eq_list_foldr]
        refine le_antisymm ?_ ?_
        · refine Finset.sup_le fun b hb => ?_
          have hb_raw : b ∈ raw := List.mem_toFinset.mp hb
          rcases List.mem_map.mp hb_raw with ⟨i, hi, rfl⟩
          have hi_mem : i ∈ active_g := (Finset.mem_sort _).mp hi
          have hlt_b : (1 / (fsp.part.piece i).hi : ℝ) < 1 / (fsp.part.piece i).lo :=
            one_div_lt_one_div_of_lt (fsp.part.piece i).pos (fsp.part.piece i).lt
          have hband_eq : pieceEnlargedBand
              ⟨1 / (fsp.part.piece i).hi, 1 / (fsp.part.piece i).lo, g,
                one_div_pos.mpr (fsp.part.piece i).hi_pos, hlt_b.le⟩ hlt_b (mul_pos hκ₀ hc_l) hε.le =
              enlargeBand ε hε.le (((fsp.part.piece i).scale κ₀ hκ₀).scale c_l hc_l) := by
            ext <;> simp [pieceEnlargedBand, enlargeBand, Band.scale] <;> ring
          have hterm : rd_raw ⟨1 / (fsp.part.piece i).hi, 1 / (fsp.part.piece i).lo, g,
              one_div_pos.mpr (fsp.part.piece i).hi_pos, hlt_b.le⟩ = rd_i g i := by
            dsimp only [rd_raw, pieceEnlargedRead, rd_i]
            rw [dite_eq_left hlt_b, hband_eq]
          rw [hterm]
          exact Finset.le_sup (f := rd_i g) hi_mem
        · refine Finset.sup_le fun i hi => ?_
          let b_i : BandPiece Gal(EM spec.base pf.M / ℚ) :=
            { q := 1 / (fsp.part.piece i).hi
              p := 1 / (fsp.part.piece i).lo
              label := g
              hq_pos := one_div_pos.mpr (fsp.part.piece i).hi_pos
              hle := (one_div_le_one_div (fsp.part.piece i).hi_pos (fsp.part.piece i).pos).mpr
                (fsp.part.piece i).lt.le }
          have hb_mem : b_i ∈ raw := List.mem_map.mpr ⟨i, (Finset.mem_sort _).mpr hi, rfl⟩
          have hlt_b : b_i.q < b_i.p := hraw_lt b_i hb_mem
          have hband_eq : pieceEnlargedBand b_i hlt_b (mul_pos hκ₀ hc_l) hε.le =
              enlargeBand ε hε.le (((fsp.part.piece i).scale κ₀ hκ₀).scale c_l hc_l) := by
            ext <;> simp [b_i, pieceEnlargedBand, enlargeBand, Band.scale] <;> ring
          have hterm : rd_i g i = rd_raw b_i := by
            dsimp only [rd_i, rd_raw, pieceEnlargedRead]
            rw [dite_eq_left hlt_b, hband_eq]
          rw [hterm]
          exact Finset.le_sup (f := rd_raw) (List.mem_toFinset.mpr hb_mem)
      exact hfold_eq.symm
    rw [hLHS_g]
    by_cases hne : 0 < (leafScaledPieces fsp j l).length
    · rw [dite_eq_left hne]
      dsimp only [MatrixBlock.test, MatrixBlock.relBand, JointGroup.block, leafJointGroup]
      let f_test (a : BandPiece Gal(EM spec.base pf.M / ℚ)) : Test (EM spec.base pf.M) A_X :=
        if h : a.q < a.p then
          Test.win (Win.marker (ta.leafSec p) (fun w => a.label • x w)
            (fun _ _ hh => congrArg (a.label • ·) (hx hh)))
            ((⟨a.p⁻¹, a.q⁻¹, inv_pos.mpr a.hp_pos, inv_strictAnti₀ a.hq_pos h⟩ : Band).scale κ₀ hκ₀) T_M
        else 0
      have hsum_eq :
          (∑ i : Fin (enlargeList hε.le (leafScaledPieces fsp j l)).length,
            Test.win (Win.marker (ta.leafSec p)
              (fun w => ((enlargeList hε.le (leafScaledPieces fsp j l)).get i).label • x w)
              (fun _ _ hh => congrArg (((enlargeList hε.le (leafScaledPieces fsp j l)).get i).label • ·) (hx hh)))
              ((⟨((enlargeList hε.le (leafScaledPieces fsp j l)).get i).p⁻¹,
                 ((enlargeList hε.le (leafScaledPieces fsp j l)).get i).q⁻¹,
                 inv_pos.mpr ((enlargeList hε.le (leafScaledPieces fsp j l)).get i).hp_pos,
                 inv_strictAnti₀ ((enlargeList hε.le (leafScaledPieces fsp j l)).get i).hq_pos
                   (hstrict j l _ (List.get_mem _ i))⟩ : Band).scale κ₀ hκ₀) T_M) =
          ∑ i : Fin (enlargeList hε.le (leafScaledPieces fsp j l)).length,
            f_test ((enlargeList hε.le (leafScaledPieces fsp j l)).get i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [f_test]
        rw [dite_eq_left (hstrict j l _ (List.get_mem _ i))]
      rw [hsum_eq, sum_fin_get_read_eq_foldr_nondep L (enlargeList hε.le (leafScaledPieces fsp j l)) f_test]
      rw [← finset_sup_eq_list_foldr]
      let rd_m (g : Gal(EM spec.base pf.M / ℚ)) := pieceEnlargedRead L (w_g g) (mul_pos hκ₀ hc_l) hε.le (H := T_M)
      let rd_m_g (g : Gal(EM spec.base pf.M / ℚ)) : Read L.series (fun _ => A_X) :=
        ((leafBandPiecesFor fsp j l g).map (rd_m g)).foldr (· ⊔ ·) ⊥
      let rd_a (a : BandPiece Gal(EM spec.base pf.M / ℚ)) : Read L.series (fun _ => A_X) := (f_test a).read L
      change Finset.univ.sup rd_m_g = (enlargeList hε.le (leafScaledPieces fsp j l)).toFinset.sup rd_a
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun g _ => ?_
        dsimp only [rd_m_g]
        rw [← finset_sup_eq_list_foldr]
        refine Finset.sup_le fun b hb => ?_
        have hb_g : b ∈ leafBandPiecesFor fsp j l g := List.mem_toFinset.mp hb
        have hb_all : b ∈ leafBandPieces fsp j l :=
          List.mem_flatMap.mpr ⟨g, Finset.mem_toList.mpr (Finset.mem_univ g), hb_g⟩
        have hb_lt : b.q < b.p := leafBandPieces_strict fsp j l b hb_all
        have hb_lab : b.label = g := by
          have hraw_lab : ∀ y ∈ leafBandPiecesForRaw fsp j l g, y.label = g := by
            intro y hy; rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; rfl
          exact mergeTouching_label_aux g _ hraw_lab b hb_g
        let b_en : BandPiece Gal(EM spec.base pf.M / ℚ) :=
          enlargePiece hε.le (BandPiece.scale (inv_pos.mpr hc_l) b)
        have hben_mem : b_en ∈ enlargeList hε.le (leafScaledPieces fsp j l) :=
          List.mem_map.mpr ⟨BandPiece.scale (inv_pos.mpr hc_l) b,
            List.mem_map.mpr ⟨b, hb_all, rfl⟩, rfl⟩
        have hben_lt : b_en.q < b_en.p := hstrict j l b_en hben_mem
        have hle_rhs := Finset.le_sup (f := rd_a) (List.mem_toFinset.mpr hben_mem)
        have hwin_eq : Win.marker (ta.leafSec p) (fun w => b_en.label • x w)
            (fun _ _ h => congrArg (b_en.label • ·) (hx h)) = w_g g := by
          have hlab_en : b_en.label = g := hb_lab
          congr 1; funext w; rw [hlab_en]; exact Subtype.ext rfl
        have hband_eq := pieceEnlargedBand_eq_scale_enlargePiece b hb_lt hκ₀ hc_l hε.le
        have hterm : rd_a b_en = rd_m g b := by
          dsimp only [rd_a, f_test, rd_m, pieceEnlargedRead]
          rw [dite_eq_left hben_lt, dite_eq_left hb_lt, Test.read_win, Win.slope_one rfl, hwin_eq, hband_eq]
        rwa [hterm] at hle_rhs
      · refine Finset.sup_le fun a ha => ?_
        have ha_mem : a ∈ enlargeList hε.le (leafScaledPieces fsp j l) := List.mem_toFinset.mp ha
        have ha_lt : a.q < a.p := hstrict j l a ha_mem
        rcases List.mem_map.mp ha_mem with ⟨b_sc, hb_sc, rfl⟩
        rcases List.mem_map.mp hb_sc with ⟨b0, hb0, rfl⟩
        rcases List.mem_flatMap.mp hb0 with ⟨g, _, hb0_g⟩
        have hb0_lt : b0.q < b0.p := leafBandPieces_strict fsp j l b0 hb0
        have hb0_lab : b0.label = g := by
          have hraw_lab : ∀ y ∈ leafBandPiecesForRaw fsp j l g, y.label = g := by
            intro y hy; rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; rfl
          exact mergeTouching_label_aux g _ hraw_lab b0 hb0_g
        have hwin_eq : Win.marker (ta.leafSec p)
            (fun w => (enlargePiece hε.le (BandPiece.scale (inv_pos.mpr hc_l) b0)).label • x w)
            (fun _ _ h => congrArg (_ • ·) (hx h)) = w_g g := by
          have hlab : (enlargePiece hε.le (BandPiece.scale (inv_pos.mpr hc_l) b0)).label = g := hb0_lab
          congr 1; funext w; rw [hlab]; exact Subtype.ext rfl
        have hband_eq := pieceEnlargedBand_eq_scale_enlargePiece b0 hb0_lt hκ₀ hc_l hε.le
        have hterm : rd_a (enlargePiece hε.le (BandPiece.scale (inv_pos.mpr hc_l) b0)) = rd_m g b0 := by
          dsimp only [rd_a, f_test, rd_m, pieceEnlargedRead]
          rw [dite_eq_left ha_lt, dite_eq_left hb0_lt, Test.read_win, Win.slope_one rfl, hwin_eq, hband_eq]
        rw [hterm]
        refine le_trans ?_ (Finset.le_sup (f := rd_m_g) (Finset.mem_univ g))
        dsimp only [rd_m_g]
        rw [← finset_sup_eq_list_foldr]
        exact Finset.le_sup (f := rd_m g) (List.mem_toFinset.mpr hb0_g)
    · rw [dite_eq_right hne]
      have hlen0 : (leafBandPieces fsp j l).length = 0 := by
        simpa [leafScaledPieces] using Nat.eq_zero_of_not_pos hne
      have hnil : leafBandPieces fsp j l = [] := List.eq_nil_of_length_eq_zero hlen0
      refine le_antisymm ?_ bot_le
      refine Finset.sup_le fun g _ => ?_
      have hgnil : leafBandPiecesFor fsp j l g = [] := by
        by_contra hne_g
        obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hne_g
        have hmem : b ∈ leafBandPieces fsp j l :=
          List.mem_flatMap.mpr ⟨g, Finset.mem_toList.mpr (Finset.mem_univ g), hb⟩
        rw [hnil] at hmem
        exact List.not_mem_nil hmem
      simp [hgnil]
  -- Step 3: Sum `hsingle` over `(i₀, α, l, d)`!
  rw [hT_curr_pkt]
  let f_d (i₀ : Fin k_p) (α : A_idx) (l : Fin pf.pres.D.numLeaves) (d : Fin b_batch) : Read L.series (fun _ => A_X) :=
    if hne : 0 < (leafScaledPieces fsp ((Fintype.equivFin pf.pres.ιP).symm i₀) l).length then
      ((leafJointGroup fsp hb_pos ta hleaf_mass x_leaf hx_leaf hε.le T_M
        i₀ α l hne (hdisj _ _) (hstrict _ _)).block d).test κ₀ hκ₀ |>.read L
    else ⊥
  let f_grp (t : ιG) (d : Fin b_batch) : Read L.series (fun _ => A_X) :=
    ((leafJointGroup fsp hb_pos ta hleaf_mass x_leaf hx_leaf hε.le T_M
      t.1.1 t.1.2.1 t.1.2.2 t.2 (hdisj _ _) (hstrict _ _)).block d).test κ₀ hκ₀ |>.read L
  have hL_read :
      (∑ i₀ : Fin k_p, ∑ α : A_idx, ∑ l : Fin pf.pres.D.numLeaves, ∑ d : Fin b_batch,
        ∑ u ∈ Finset.univ.filter (fun u : Fin fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
            fsp.dLeafNat u.1 u.2 ((Fintype.equivFin pf.pres.ιP).symm i₀) l = 1),
          Test.win (Win.marker (ta.leafSec (dyadicGateTreeEquiv pf.pres.D l))
            (fun w => (runAut u.2) (x_leaf (Fin.castAdd r (Fin.castAdd (r + r) i₀)) α
              (dyadicGateTreeEquiv pf.pres.D l) d w))
            (fun _ _ h => congrArg (runAut u.2) (hx_leaf _ α _ d h)))
            (enlargeBand ε hε.le ((((fsp.part.piece u.1).scale κ₀ hκ₀).scale
              (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l)))) T_M).read L =
      Finset.univ.sup fun i₀ : Fin k_p => Finset.univ.sup fun α : A_idx =>
        Finset.univ.sup fun l : Fin pf.pres.D.numLeaves => Finset.univ.sup (f_d i₀ α l) := by
    simp_rw [Test.read_sum]
    refine Finset.sup_congr rfl fun i₀ _ => Finset.sup_congr rfl fun α _ =>
      Finset.sup_congr rfl fun l _ => Finset.sup_congr rfl fun d _ => ?_
    have hs := hsingle i₀ α l d
    dsimp only at hs
    rwa [Test.read_sum] at hs
  rw [hL_read]
  dsimp only [T_grp, JointGroup.test]
  simp_rw [Test.read_sum]
  change (Finset.univ.sup fun i₀ => Finset.univ.sup fun α =>
      Finset.univ.sup fun l => Finset.univ.sup (f_d i₀ α l)) =
    Finset.univ.sup fun t : ιG => Finset.univ.sup (f_grp t)
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun i₀ _ => Finset.sup_le fun α _ =>
      Finset.sup_le fun l _ => Finset.sup_le fun d _ => ?_
    dsimp only [f_d]
    split_ifs with hne
    · let t₀ : ιG := ⟨(i₀, α, l), hne⟩
      exact le_trans
        (Finset.le_sup (f := f_grp t₀) (Finset.mem_univ d))
        (Finset.le_sup (f := fun t : ιG => Finset.univ.sup (f_grp t)) (Finset.mem_univ t₀))
    · exact bot_le
  · refine Finset.sup_le fun t _ => Finset.sup_le fun d _ => ?_
    have hle : f_grp t d ≤ Finset.univ.sup (f_d t.1.1 t.1.2.1 t.1.2.2) := by
      have h := Finset.le_sup (f := f_d t.1.1 t.1.2.1 t.1.2.2) (Finset.mem_univ d)
      dsimp only [f_d] at h
      rwa [dite_eq_left t.2] at h
    exact hle.trans
      ((Finset.le_sup (f := fun l => Finset.univ.sup (f_d t.1.1 t.1.2.1 l)) (Finset.mem_univ t.1.2.2)).trans
        ((Finset.le_sup (f := fun α => Finset.univ.sup fun l => Finset.univ.sup (f_d t.1.1 α l))
            (Finset.mem_univ t.1.2.1)).trans
          (Finset.le_sup (f := fun i₀ => Finset.univ.sup fun α =>
            Finset.univ.sup fun l => Finset.univ.sup (f_d i₀ α l)) (Finset.mem_univ t.1.1))))

/-- When a leaf has no active slots (`(leafScaledPieces fsp j l).length = 0`), its `d_leaf` is
identically zero, so `R_slot = 0`, `W_energy = 0`, and `C_slot = 0`! -/
theorem leafScaledPieces_empty_zero {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves)
    (h0 : (leafScaledPieces fsp j l).length = 0) :
    R_slot pf.F_data (pf.pres.d_leaf j l) = 0 ∧
      W_energy pf.F_data (pf.pres.d_leaf j l) = 0 ∧
      C_slot pf.F_data (pf.pres.d_leaf j l) = 0 := by
  have hnil : leafScaledPieces fsp j l = [] := List.eq_nil_of_length_eq_zero h0
  have hR_eq := leafScaledPieces_R_eq fsp j l
  rw [hnil] at hR_eq
  have hR0_list : Archimedean.R ([] : List (BandPiece Gal(EM spec.base pf.M / ℚ))) = 0 := rfl
  rw [hR0_list] at hR_eq
  have hR_zero : R_slot pf.F_data (pf.pres.d_leaf j l) = 0 := by
    have hc := (pf.pres.D.leafShare_pos l).ne'
    have := hR_eq.symm
    exact (div_eq_zero_iff.mp this).resolve_right hc
  have hd_zero : ∀ g u, pf.pres.d_leaf j l g u = 0 := by
    have heq_sum := R_slot_eq_sum_width fsp.part (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram)
      (pf.pres.d_leaf j l) (fun i g => (fsp.dLeafNat i g j l : ℝ)) fsp.hdisj
      (fun i g u hu => fsp.hdLeaf_on i g j l u hu) (fun g u hu => fsp.hdLeaf_out g j l u hu)
    rw [hR_zero] at heq_sum
    have hnat0 : ∀ i g, fsp.dLeafNat i g j l = 0 := by
      intro i g
      have hterm0 : (fsp.part.piece i).width * ∑ g' : Gal(EM spec.base pf.M / ℚ), (fsp.dLeafNat i g' j l : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => mul_nonneg (fsp.part.piece i').width_pos.le
          (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)).mp heq_sum.symm i (Finset.mem_univ i)
      have hsum0 : ∑ g' : Gal(EM spec.base pf.M / ℚ), (fsp.dLeafNat i g' j l : ℝ) = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left (fsp.part.piece i).width_pos.ne'
      have hcast0 : (fsp.dLeafNat i g j l : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.cast_nonneg _).mp hsum0 g (Finset.mem_univ g)
      exact Nat.cast_eq_zero.mp hcast0
    intro g u
    by_cases hu : ∃ i, u ∈ (fsp.part.piece i : Set ℝ)
    · obtain ⟨i, hi⟩ := hu
      let g' := (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram).symm g
      have h1 := fsp.hdLeaf_on i g' j l u hi
      rw [MulEquiv.apply_symm_apply, hnat0 i g', Nat.cast_zero] at h1
      exact h1
    · push Not at hu
      have h1 := fsp.hdLeaf_out ((galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram).symm g) j l u hu
      rwa [MulEquiv.apply_symm_apply] at h1
  have hd_fun : pf.pres.d_leaf j l = fun _ _ => 0 := by funext g u; exact hd_zero g u
  have hK0 : ∀ y : ℝ, K_corr (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) y = 0 := fun y => by
    unfold K_corr; simp
  have hB0 : B_int (fun _ => (0 : ℂ)) = 0 := by unfold B_int; simp
  have hR0 : R_int (fun _ => (0 : ℂ)) = 0 := by unfold R_int; simp
  have hC0 : C_slot_inner pf.F_data (fun _ _ => (0 : ℂ)) (fun _ _ => (0 : ℂ)) = 0 := by
    unfold C_slot_inner C_local_inner; simp [hK0]
  have hA0 : A_Gamma_inner pf.F_data (fun _ _ => (0 : ℂ)) (fun _ _ => (0 : ℂ)) = 0 := by
    unfold A_Gamma_inner archSameInner archSumInner; simp [hK0]
  refine ⟨hR_zero, ?_, ?_⟩
  · unfold W_energy W_inner
    simp [hd_fun, hA0, hK0, hB0, hR0, hC0]
  · unfold C_slot
    simp [hd_fun, hC0]

end MergedLeafJointGroupBridge

/-! ## Section 4 · `Test.All`, `Test.Pure`, and `TestPrice` Equality-from-Reading Helpers -/

section TestPriceReadingBridge

variable {K : Type} [Field K] [NumberField K]

/-- Two tests producing equal readings on every lab `L : ScaledModel v κ` have equal warm cost `(P.W v κ).cost`. -/
theorem warm_cost_eq_of_read_eq [Profiles] (P : WindowPrice.System K)
    {v : FinPlace K} {κ : ℝ} (hκ : 0 < κ)
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (T₁ T₂ : Test K A)
    (h : ∀ L : ScaledModel v κ, T₁.read L = T₂.read L) :
    (P.W v κ).cost T₁ = (P.W v κ).cost T₂ := by
  refine le_antisymm ?_ ?_
  · transfer_price (P.W_transfer v hκ)
    intro L
    rw [← Asymptotic.const_le (u := L.U), L.const_testPrice, L.const_testPrice, h L]
  · transfer_price (P.W_transfer v hκ)
    intro L
    rw [← Asymptotic.const_le (u := L.U), L.const_testPrice, L.const_testPrice, h L]

/-- Two tests producing equal readings on every lab `L : ScaledModel v κ` (for every `v, κ > 0`)
have equal cold cost `P.C.cost`. -/
theorem cold_cost_eq_of_read_eq [Profiles] (P : WindowPrice.System K)
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (T₁ T₂ : Test K A)
    (h : ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ), T₁.read L = T₂.read L) :
    P.C.cost T₁ = P.C.cost T₂ := by
  refine le_antisymm ?_ ?_
  · transfer_price P.C_transfer
    intro L
    rw [← Asymptotic.const_le (u := L.U), L.const_testPrice, L.const_testPrice, h L]
  · transfer_price P.C_transfer
    intro L
    rw [← Asymptotic.const_le (u := L.U), L.const_testPrice, L.const_testPrice, h L]

/-- Binary `Afford` composition over `⊥`: `Afford (R₁ ⊔ R₂) ⊥ (c₁ + c₂)`. -/
theorem afford_sup_bot {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
    {R₁ R₂ : Read L A} {c₁ c₂ : ℝ} (h₁ : Afford R₁ ⊥ c₁) (h₂ : Afford R₂ ⊥ c₂) :
    Afford (R₁ ⊔ R₂) ⊥ (c₁ + c₂) :=
  ((h₁.mono le_rfl bot_le).attach).trans h₂

/-- Finite-set `Afford` composition over `⊥`: `Afford (s.sup f) ⊥ (∑ i ∈ s, c i)`. -/
theorem afford_finset_sup_bot {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
    {J : Type*} (s : Finset J) (f : J → Read L A) (c : J → ℝ)
    (h : ∀ j ∈ s, Afford (f j) ⊥ (c j)) :
    Afford (s.sup f) ⊥ (∑ j ∈ s, c j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.sum_empty]
    unfold Afford; rw [map_zero]; exact Read.ub_refl _
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact afford_sup_bot (h a (Finset.mem_insert_self a s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Single-window pure cost bound over `⊥` (`slope = 0`, `h ≥ 0`). -/
theorem afford_win_marker_bot [Profiles] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) [L.WindowLaws]
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (sec : Sector) (x : X → 𝓞 K) (hx : A.Typed sec x) (D : Band) {h : ℝ} (hh : 0 ≤ h) :
    Afford ((Test.win (Win.marker sec x hx) D h).read L) ⊥ (sec.mass * (D.len * h)) := by
  rw [Test.read_win, Win.slope_one rfl]
  unfold Afford
  have h1 := (Win.marker sec x hx).read_ub_bot L (D := D) hh le_rfl
  simpa [Win.marker, Cut.full, zero_mul, add_zero] using h1

end TestPriceReadingBridge

end TwoBand.Volume
