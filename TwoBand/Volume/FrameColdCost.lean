import TwoBand.Core.PresentedFrame
import TwoBand.Volume.ColdCostBridge
import TwoBand.Volume.SymLocalVolume
import TwoBand.Volume.NeutralSub

/-!
# M3.6 · Concrete `PresentedFrame` Cold-Cost Predictor Identities (`eq:Dprice` & `eq:D5cold`)

Connects the abstract Woodbury / Schur-complement theorems of `ColdCostBridge.lean` directly
to the concrete `PresentedFrame` frame (`Core/PresentedFrame.lean`), proving the exact finite-graph
predictor identities needed in `CalibratedGraphs.lean`:

1. **Canonical block-ordered column bijection `coldColEquiv pf : Fin (frameRank pf) ≃ Fin (2 * pf.m + 1) ⊕ pf.pres.ιH`**
   ordering blocks by `pf.mfr.blockEquiv : Fin B ≃ Option pf.pres.ιH` and reversing coordinates
   via `Fin.rev` inside the symmetric block `none`, so each block `b : Fin B` occupies the
   contiguous interval `[frameBlockStart pf b, frameBlockStart pf b + frameBlockRank pf b)`.
2. **Column-reindex & determinant-1 row-change invariance of `frameLogGram`**
   (`frameLogGram_submatrix_cols`, `frameLogGram_mul_left_norm_det_one`,
   `frameLogGram_reindex_rows`).
3. **Exact block-volume `gammaJ` identity (`sum_gammaJ_frameBlock_eq_blockVolume`)**:
   for the augmented identity difference-form matrix `M_id`,
   `∑ j : Fin (frameBlockRank pf b), gammaJ M_id S (k_tot + start b + j) = [EM : ℚ] * pf.frame.blockVolume a A (eB b)`.
4. **Exact `eq:Dprice` identity (`predictor_diff_frame17_price`)**:
   shifting each block `b` by `-pf.X.delta (eB b)` changes `predictor M_id` by
   `-(bL / e) * ∑ i, pf.X.R_pkt i - ∑ h, pf.X.delta h * (e * pf.frame.blockVolume a A h)`.
5. **Exact `eq:D5cold` identity (`predictor_diff_frame17_flag` & `sum_predictor_diff_frame17_flag`)**:
   for the block-diagonal unimodular flag matrix `frameFlagMat pf v` (acting via
   `symFlagMatrixInt (2 * pf.m) (flagBasis v)` on block `none` and `1` on scalar blocks),
   - `det (frameFlagMat pf v) = 1`,
   - each block's unweighted `gammaJ` sum matches `M_id` identically,
   - each flag row `r_idx` on block `none` has `gammaJ = [EM : ℚ] * (pf.frame.flag (v, r_idx.rev)).logVolume (pf.frame.graphMetric a A)`,
   - hence the weighted sum over `v : ↥pf.V_set` of `predictor M_flag_v - predictor M_id` equals
     `[EM : ℚ] * pf.frame.flagCharge a A`!
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Volume

open Real NumberField Matrix OAI.NumberTheory.Transcendence.Arith
open TwoBand.Calibration TwoBand.Height TwoBand.Height.MetricFlag TwoBand.Core
open scoped BigOperators Classical ComplexConjugate ComplexOrder

/-! ## Section 1 · Invariance Lemmas for `frameLogGram` and `frameGraphMatrix` -/

section FrameLogGramInvariance

private lemma flg_inv_decEq {ι : Type*} [Fintype ι] {d1 d2 : DecidableEq ι}
    (M : Matrix ι ι ℂ) :
    @Inv.inv _ (@Matrix.inv ι ℂ _ d1 _) M = @Inv.inv _ (@Matrix.inv ι ℂ _ d2 _) M := by
  have : d1 = d2 := Subsingleton.elim d1 d2
  subst this; rfl

private lemma flg_det_decEq {ι : Type*} [Fintype ι] {d1 d2 : DecidableEq ι}
    (M : Matrix ι ι ℂ) :
    @Matrix.det ι d1 _ _ _ M = @Matrix.det ι d2 _ _ _ M := by
  have : d1 = d2 := Subsingleton.elim d1 d2
  subst this; rfl

private lemma flg_eq_of_det {I ι : Type*} [Fintype I] [Fintype ι]
    [DecidableEq I] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (P : Matrix I ι ℂ) (z : ℂ)
    (h : (P * G⁻¹ * Pᴴ).det = z) :
    frameLogGram G P = Real.log ‖z‖ / 2 := by
  unfold frameLogGram
  rw [flg_inv_decEq (d1 := Classical.decEq ι) (d2 := ‹DecidableEq ι›) G,
    flg_det_decEq (d1 := Classical.decEq I) (d2 := ‹DecidableEq I›) _, h]

/-- Reindexing the columns of both `G` and `P` by a bijection `e : ι₁ ≃ ι₂` preserves `frameLogGram`. -/
theorem frameLogGram_submatrix_cols {I ι₁ ι₂ : Type*} [Fintype I] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq I] [DecidableEq ι₁] [DecidableEq ι₂]
    {G : Matrix ι₂ ι₂ ℂ} (hG : G.PosDef) (P : Matrix I ι₂ ℂ) (e : ι₁ ≃ ι₂) :
    frameLogGram (G.submatrix e e) (P.submatrix id e) = frameLogGram G P := by
  have hG_unit : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hinv : (G.submatrix e e)⁻¹ = G⁻¹.submatrix e e := by
    apply Matrix.inv_eq_right_inv
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [Equiv.sum_comp e (fun k => G (e i) k * G⁻¹ k (e j))]
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv G hG_unit) (e i)) (e j)
    simp only [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] at hmul
    exact hmul
  have hmat : (P.submatrix id e) * (G.submatrix e e)⁻¹ * (P.submatrix id e)ᴴ = P * G⁻¹ * Pᴴ := by
    rw [hinv]
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, id_eq]
    rw [Equiv.sum_comp e (fun k => (∑ l : ι₁, P i (e l) * G⁻¹ (e l) k) * star (P j k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact Equiv.sum_comp e (fun l => P i l * G⁻¹ l k)
  rw [flg_eq_of_det _ _ _ (congrArg Matrix.det hmat), flg_eq_of_det _ _ _ rfl]

/-- Left-multiplying rows by an invertible matrix `C` with `‖C.det‖ = 1` preserves `frameLogGram`. -/
theorem frameLogGram_mul_left_norm_det_one {I ι : Type*} [Fintype I] [Fintype ι]
    [DecidableEq I] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (P : Matrix I ι ℂ) (C : Matrix I I ℂ) (hC : ‖C.det‖ = 1) :
    frameLogGram G (C * P) = frameLogGram G P := by
  have hdet : ((C * P) * G⁻¹ * (C * P)ᴴ).det = C.det * (P * G⁻¹ * Pᴴ).det * star C.det := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc P G⁻¹ (Pᴴ * Cᴴ), ← Matrix.mul_assoc (P * G⁻¹) Pᴴ Cᴴ,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
    ring
  rw [flg_eq_of_det _ _ _ hdet, flg_eq_of_det _ _ _ rfl, norm_mul, norm_mul, norm_star, hC,
    one_mul, mul_one]

/-- Reindexing rows by a bijection `e : I₁ ≃ I₂` preserves `frameLogGram`. -/
theorem frameLogGram_reindex_rows {I₁ I₂ ι : Type*} [Fintype I₁] [Fintype I₂] [Fintype ι]
    [DecidableEq I₁] [DecidableEq I₂] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (P : Matrix I₂ ι ℂ) (e : I₁ ≃ I₂) :
    frameLogGram G (P.submatrix e id) = frameLogGram G P := by
  have hsub : (P.submatrix e id) * G⁻¹ * (P.submatrix e id)ᴴ =
      (P * G⁻¹ * Pᴴ).submatrix e e := by
    ext i j
    simp [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  have hdet : ((P.submatrix e id) * G⁻¹ * (P.submatrix e id)ᴴ).det = (P * G⁻¹ * Pᴴ).det := by
    rw [hsub]
    exact Matrix.det_reindex_self e.symm (P * G⁻¹ * Pᴴ)
  rw [flg_eq_of_det _ _ _ hdet, flg_eq_of_det _ _ _ rfl]

/-- Reindexing both packet rows and columns of `frameGraphMatrix` by bijections `eP`, `eC`
yields `(frameGraphMatrix ...).submatrix eC eC`! -/
theorem frameGraphMatrix_submatrix_equiv {E : Type} [Field E] [NumberField E]
    {I₁ I₂ ι₁ ι₂ : Type*} [Fintype I₁] [Fintype I₂] [Fintype ι₁] [Fintype ι₂]
    (σ : E →+* ℂ) (c : I₂ → ℝ) (L : I₂ → ι₂ → E) (a : I₂ → 𝓞 E) (A : Matrix ι₂ ι₂ (𝓞 E))
    (eI : I₁ ≃ I₂) (eC : ι₁ ≃ ι₂) :
    frameGraphMatrix σ (fun i => c (eI i)) (fun i j => L (eI i) (eC j))
        (fun i => a (eI i)) (A.submatrix eC eC) =
      (frameGraphMatrix σ c L a A).submatrix eC eC := by
  let M₁ := frameGraphMatrix σ (fun i => c (eI i)) (fun i j => L (eI i) (eC j))
    (fun i => a (eI i)) (A.submatrix eC eC)
  let M₂ := (frameGraphMatrix σ c L a A).submatrix eC eC
  have hH₁ : M₁.IsHermitian := (frameGraphMatrix_posDef σ _ _ _ _).isHermitian
  have hH₂ : M₂.IsHermitian := by
    have h := (frameGraphMatrix_posDef σ c L a A).isHermitian
    ext i j
    simpa [M₂, Matrix.conjTranspose_apply, Matrix.submatrix_apply] using
      congrFun (congrFun h.eq (eC i)) (eC j)
  have hquad : ∀ y : ι₁ → ℂ, (star y ⬝ᵥ M₁ *ᵥ y).re = (star y ⬝ᵥ M₂ *ᵥ y).re := fun y => by
    let y₂ : ι₂ → ℂ := fun j => y (eC.symm j)
    have hM₂_quad : (star y ⬝ᵥ M₂ *ᵥ y).re = (star y₂ ⬝ᵥ frameGraphMatrix σ c L a A *ᵥ y₂).re := by
      congr 1
      simp only [dotProduct, Matrix.mulVec, M₂, Matrix.submatrix_apply, Pi.star_apply]
      rw [← Equiv.sum_comp eC]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [y₂, Equiv.symm_apply_apply]
      congr 1
      rw [← Equiv.sum_comp eC]
      refine Finset.sum_congr rfl fun j _ => by simp [Equiv.symm_apply_apply]
    rw [hM₂_quad, frameGraphMatrix_apply, frameGraphMatrix_apply]
    dsimp only [frameGraphSq, framePacketSq]
    have hnorm : ∑ j : ι₁, ‖y j‖ ^ 2 = ∑ j : ι₂, ‖y₂ j‖ ^ 2 := by
      rw [← Equiv.sum_comp eC]
      refine Finset.sum_congr rfl fun j _ => by simp [y₂]
    have hA_sq : ∑ i : ι₁, ‖∑ j : ι₁, σ ((A.submatrix eC eC) i j : E) * y j‖ ^ 2 =
        ∑ i : ι₂, ‖∑ j : ι₂, σ (A i j : E) * y₂ j‖ ^ 2 := by
      rw [← Equiv.sum_comp eC]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      rw [← Equiv.sum_comp eC]
      refine Finset.sum_congr rfl fun j _ => by simp [y₂, Matrix.submatrix_apply]
    have hL_sq : ∑ i : I₁, Real.exp (-2 * c (eI i)) *
          ‖σ (a (eI i) : E) * frameRow σ (fun j => L (eI i) (eC j)) y‖ ^ 2 =
        ∑ i : I₂, Real.exp (-2 * c i) *
          ‖σ (a i : E) * frameRow σ (L i) y₂‖ ^ 2 := by
      rw [← Equiv.sum_comp eI]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      congr 1
      congr 1
      unfold frameRow
      rw [← Equiv.sum_comp eC]
      refine Finset.sum_congr rfl fun j _ => by simp [y₂]
    rw [hnorm, hA_sq, hL_sq]
  have ht1 : Filter.Tendsto (fun _ : ℕ => M₁) Filter.atTop (nhds M₁) := tendsto_const_nhds
  have ht2 : Filter.Tendsto (fun _ : ℕ => M₁) Filter.atTop (nhds M₂) :=
    tendsto_hermitian_of_columns (fun _ => hH₁) hH₂ fun y => by
      simpa only [hquad y] using (tendsto_const_nhds (x := (star y ⬝ᵥ M₂ *ᵥ y).re))
  exact tendsto_nhds_unique ht1 ht2

end FrameLogGramInvariance

/-! ## Section 2 · Block-Ordered Column Bijection for `PresentedFrame` -/

section BlockOrdering

variable {spec : TwoBandSpec} (pf : PresentedFrame spec)

/-- Number of blocks `B = 1 + |ιH|`. -/
abbrev coldNumBlocks : ℕ := 1 + Fintype.card pf.pres.ιH

/-- Total column dimension `r = (2 * m + 1) + |ιH|`. -/
abbrev frameRank : ℕ := (2 * pf.m + 1) + Fintype.card pf.pres.ιH

/-- Index of the symmetric block `none` in `Fin (coldNumBlocks pf)`. -/
def frameSymBlockIdx : Fin (coldNumBlocks pf) :=
  pf.mfr.blockEquiv.symm none

/-- Rank of block `b : Fin (coldNumBlocks pf)`: `2*m + 1` for `none`, `1` for `some h`. -/
def frameBlockRank (b : Fin (coldNumBlocks pf)) : ℕ :=
  match pf.mfr.blockEquiv b with
  | none => 2 * pf.m + 1
  | some _ => 1

lemma frameBlockRank_sym :
    frameBlockRank pf (frameSymBlockIdx pf) = 2 * pf.m + 1 := by
  simp [frameBlockRank, frameSymBlockIdx]

lemma frameBlockRank_scalar (h : pf.pres.ιH) :
    frameBlockRank pf (pf.mfr.blockEquiv.symm (some h)) = 1 := by
  simp [frameBlockRank]

lemma frameBlockRank_cast (b : Fin (coldNumBlocks pf)) :
    (frameBlockRank pf b : ℝ) = SymTransferInputs.rank (2 * pf.m) (pf.mfr.blockEquiv b) := by
  unfold frameBlockRank
  cases pf.mfr.blockEquiv b with
  | none => simp [SymTransferInputs.rank, symRank]
  | some _ => simp [SymTransferInputs.rank]

/-- Starting offset in `Fin (frameRank pf)` of block `b`:
`b` if `b ≤ b₀`, and `b + 2 * m` if `b₀ < b`. -/
def frameBlockStart (b : Fin (coldNumBlocks pf)) : ℕ :=
  if b.val ≤ (frameSymBlockIdx pf).val then b.val else b.val + 2 * pf.m

lemma frameBlockStart_add_rank_le (b : Fin (coldNumBlocks pf)) :
    frameBlockStart pf b + frameBlockRank pf b ≤ frameRank pf := by
  unfold frameBlockStart frameBlockRank
  have hb := b.isLt
  have hb0 := (frameSymBlockIdx pf).isLt
  by_cases hle : b.val ≤ (frameSymBlockIdx pf).val
  · rw [ite_eq_left hle]
    cases heq : pf.mfr.blockEquiv b with
    | none =>
      have hbe : b = frameSymBlockIdx pf := pf.mfr.blockEquiv.injective (by simp [frameSymBlockIdx, heq])
      subst hbe; dsimp only [frameRank, coldNumBlocks] at *; omega
    | some _ =>
      have hne : b ≠ frameSymBlockIdx pf := fun h => by
        have := congrArg pf.mfr.blockEquiv h; simp [frameSymBlockIdx, heq] at this
      have hlt : b.val < (frameSymBlockIdx pf).val := lt_of_le_of_ne hle (fun hv => hne (Fin.ext hv))
      dsimp only [frameRank, coldNumBlocks] at *; omega
  · rw [ite_eq_right hle]
    have hne : b ≠ frameSymBlockIdx pf := fun h => hle (by rw [h])
    cases heq : pf.mfr.blockEquiv b with
    | none =>
      exact absurd (pf.mfr.blockEquiv.injective (by simp [frameSymBlockIdx, heq])) hne
    | some _ => dsimp only [frameRank, coldNumBlocks] at *; omega

/-- Explicit coordinate in `Fin (2 * m + 1) ⊕ ιH` at position `p : Fin (frameRank pf)` in the
block-ordered listing (`eB 0, eB 1, ...`, with **`Fin.rev`** inside `none`!). -/
def frameColAt (p : Fin (frameRank pf)) : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH :=
  let b₀ := (frameSymBlockIdx pf).val
  if h1 : p.val < b₀ then
    match hopt : pf.mfr.blockEquiv ⟨p.val, Nat.lt_trans h1 (frameSymBlockIdx pf).isLt⟩ with
    | none => Sum.inl ⟨0, Nat.succ_pos _⟩ -- unreachable
    | some h => Sum.inr h
  else if h2 : p.val < b₀ + (2 * pf.m + 1) then
    Sum.inl (⟨p.val - b₀, by omega⟩ : Fin (2 * pf.m + 1)).rev
  else
    match hopt : pf.mfr.blockEquiv ⟨p.val - 2 * pf.m, by
      have hp := p.isLt; dsimp only [frameRank, coldNumBlocks] at *; omega⟩ with
    | none => Sum.inl ⟨0, Nat.succ_pos _⟩ -- unreachable
    | some h => Sum.inr h

/-- Inverse map from `Fin (2 * m + 1) ⊕ ιH` to `Fin (frameRank pf)`. -/
def frameColPos (j : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) : Fin (frameRank pf) :=
  match j with
  | Sum.inl k =>
    ⟨(frameSymBlockIdx pf).val + k.rev.val, by
      have hb0 := (frameSymBlockIdx pf).isLt
      have hk := k.rev.isLt
      dsimp only [frameRank, coldNumBlocks] at *; omega⟩
  | Sum.inr h =>
    let b := pf.mfr.blockEquiv.symm (some h)
    ⟨frameBlockStart pf b, by
      have hle := frameBlockStart_add_rank_le pf b
      have hr : frameBlockRank pf b = 1 := frameBlockRank_scalar pf h
      omega⟩

lemma frameColAt_frameColPos (j : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) :
    frameColAt pf (frameColPos pf j) = j := by
  cases j with
  | inl k =>
    dsimp only [frameColAt, frameColPos]
    have hnot1 : ¬ (frameSymBlockIdx pf).val + k.rev.val < (frameSymBlockIdx pf).val := by omega
    have h2 : (frameSymBlockIdx pf).val + k.rev.val < (frameSymBlockIdx pf).val + (2 * pf.m + 1) := by
      have := k.rev.isLt; omega
    rw [dite_eq_right hnot1, dite_eq_left h2]
    congr 1
    have hsub : (⟨(frameSymBlockIdx pf).val + k.rev.val - (frameSymBlockIdx pf).val, by omega⟩ :
        Fin (2 * pf.m + 1)) = k.rev := Fin.ext (by simp)
    rw [hsub, Fin.rev_rev]
  | inr h =>
    dsimp only [frameColAt, frameColPos]
    set b := pf.mfr.blockEquiv.symm (some h)
    have hne : b ≠ frameSymBlockIdx pf := fun heq => by
      have := congrArg pf.mfr.blockEquiv heq
      simp [b, frameSymBlockIdx] at this
    by_cases hlt : b.val < (frameSymBlockIdx pf).val
    · have hbs : frameBlockStart pf b = b.val := by
        unfold frameBlockStart; exact ite_eq_left hlt.le
      have hlt' : frameBlockStart pf b < (frameSymBlockIdx pf).val := by rw [hbs]; exact hlt
      rw [dite_eq_left hlt']
      have hfin : (⟨frameBlockStart pf b, Nat.lt_trans hlt' (frameSymBlockIdx pf).isLt⟩ : Fin (coldNumBlocks pf)) = b :=
        Fin.ext hbs
      split
      · rename_i heq; rw [hfin] at heq; simp [b] at heq
      · rename_i h' heq; rw [hfin] at heq; simp [b] at heq; rw [heq]
    · have hgt : (frameSymBlockIdx pf).val < b.val :=
        lt_of_le_of_ne (not_lt.mp hlt) (fun heq => hne (Fin.ext heq.symm))
      have hbs : frameBlockStart pf b = b.val + 2 * pf.m := by
        unfold frameBlockStart; exact ite_eq_right (not_le.mpr hgt)
      have hnot1 : ¬ frameBlockStart pf b < (frameSymBlockIdx pf).val := by rw [hbs]; omega
      have hnot2 : ¬ frameBlockStart pf b < (frameSymBlockIdx pf).val + (2 * pf.m + 1) := by rw [hbs]; omega
      rw [dite_eq_right hnot1, dite_eq_right hnot2]
      have hfin : (⟨frameBlockStart pf b - 2 * pf.m, by
          have hb := b.isLt; dsimp only [coldNumBlocks] at *; omega⟩ : Fin (coldNumBlocks pf)) = b :=
        Fin.ext (by simp [hbs])
      split
      · rename_i heq; rw [hfin] at heq; simp [b] at heq
      · rename_i h' heq; rw [hfin] at heq; simp [b] at heq; rw [heq]

lemma frameColPos_frameColAt (p : Fin (frameRank pf)) :
    frameColPos pf (frameColAt pf p) = p := by
  dsimp only [frameColAt]
  by_cases h1 : p.val < (frameSymBlockIdx pf).val
  · rw [dite_eq_left h1]
    set b : Fin (coldNumBlocks pf) := ⟨p.val, Nat.lt_trans h1 (frameSymBlockIdx pf).isLt⟩
    have hne : b ≠ frameSymBlockIdx pf := fun h => by
      have := congrArg Fin.val h; dsimp only [b] at this; omega
    split
    · rename_i heq
      exact absurd (pf.mfr.blockEquiv.injective (by simp [frameSymBlockIdx, heq])) hne
    · rename_i h heq
      have hsymm : pf.mfr.blockEquiv.symm (some h) = b :=
        pf.mfr.blockEquiv.injective (by simp [heq])
      apply Fin.ext
      simp only [frameColPos, hsymm, frameBlockStart, b, ite_eq_left h1.le]
  · rw [dite_eq_right h1]
    by_cases h2 : p.val < (frameSymBlockIdx pf).val + (2 * pf.m + 1)
    · rw [dite_eq_left h2]
      apply Fin.ext
      simp only [frameColPos, Fin.rev_rev]
      omega
    · rw [dite_eq_right h2]
      set b : Fin (coldNumBlocks pf) :=
        ⟨p.val - 2 * pf.m, by have hp := p.isLt; dsimp only [frameRank, coldNumBlocks] at *; omega⟩
      have hgt : (frameSymBlockIdx pf).val < b.val := by dsimp only [b]; omega
      have hne : b ≠ frameSymBlockIdx pf := fun h => by
        have := congrArg Fin.val h; omega
      split
      · rename_i heq
        exact absurd (pf.mfr.blockEquiv.injective (by simp [frameSymBlockIdx, heq])) hne
      · rename_i h heq
        have hsymm : pf.mfr.blockEquiv.symm (some h) = b :=
          pf.mfr.blockEquiv.injective (by simp [heq])
        apply Fin.ext
        simp only [frameColPos, hsymm, frameBlockStart, ite_eq_right (not_le.mpr hgt), b]
        omega

/-- Canonical block-ordered column bijection `Fin (frameRank pf) ≃ Fin (2*m + 1) ⊕ ιH`. -/
def coldColEquiv : Fin (frameRank pf) ≃ Fin (2 * pf.m + 1) ⊕ pf.pres.ιH where
  toFun := frameColAt pf
  invFun := frameColPos pf
  left_inv := frameColPos_frameColAt pf
  right_inv := frameColAt_frameColPos pf

lemma coldColEquiv_sym (j : Fin (2 * pf.m + 1)) :
    coldColEquiv pf ⟨frameBlockStart pf (frameSymBlockIdx pf) + j.val, by
      have hle := frameBlockStart_add_rank_le pf (frameSymBlockIdx pf)
      have hr := frameBlockRank_sym pf
      have hj := j.isLt
      omega⟩ = Sum.inl j.rev := by
  apply (coldColEquiv pf).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  simp [coldColEquiv, frameColPos, frameBlockStart, Fin.rev_rev]

lemma coldColEquiv_scalar (h : pf.pres.ιH) :
    coldColEquiv pf ⟨frameBlockStart pf (pf.mfr.blockEquiv.symm (some h)), by
      have hle := frameBlockStart_add_rank_le pf (pf.mfr.blockEquiv.symm (some h))
      have hr := frameBlockRank_scalar pf h
      omega⟩ = Sum.inr h := by
  apply (coldColEquiv pf).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  rfl

lemma blockOfCoord_coldColEquiv_lt_iff (b : Fin (coldNumBlocks pf)) (p : Fin (frameRank pf)) :
    blockOfCoord pf.mfr.blockEquiv (coldColEquiv pf p) < b ↔ p.val < frameBlockStart pf b := by
  obtain ⟨j, rfl⟩ := (coldColEquiv pf).symm.surjective p
  rw [Equiv.apply_symm_apply]
  cases j with
  | inl k =>
    simp only [blockOfCoord, Sum.elim_inl, coldColEquiv, Equiv.coe_fn_symm_mk, frameColPos,
      frameBlockStart]
    have hk := k.rev.isLt
    change (frameSymBlockIdx pf).val < b.val ↔ _
    split_ifs with hle
    · constructor <;> intro h <;> omega
    · constructor <;> intro h <;> omega
  | inr h =>
    set bh := pf.mfr.blockEquiv.symm (some h)
    have hbh_ne : bh ≠ frameSymBlockIdx pf := fun heq => by
      have := congrArg pf.mfr.blockEquiv heq; simp [bh, frameSymBlockIdx] at this
    change bh.val < b.val ↔ frameBlockStart pf bh < frameBlockStart pf b
    unfold frameBlockStart
    by_cases h1 : bh.val ≤ (frameSymBlockIdx pf).val <;>
    by_cases h2 : b.val ≤ (frameSymBlockIdx pf).val
    · simp only [h1, h2, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte]
      have h1' : bh.val < (frameSymBlockIdx pf).val :=
        lt_of_le_of_ne h1 fun hv => hbh_ne (Fin.ext hv)
      constructor <;> intro _ <;> omega
    · simp only [h1, h2, ↓reduceIte]
      constructor <;> intro h <;> omega
    · simp only [h1, h2, ↓reduceIte]
      constructor <;> intro h <;> omega

lemma card_precCols_eq_frameBlockStart (b : Fin (coldNumBlocks pf)) :
    (precCols (n := 2 * pf.m) pf.mfr.blockEquiv b).card = frameBlockStart pf b := by
  let s : Finset (Fin (frameRank pf)) := Finset.univ.filter (fun p => p.val < frameBlockStart pf b)
  have hs_card : s.card = frameBlockStart pf b := by
    have hle : frameBlockStart pf b ≤ frameRank pf :=
      Nat.le_trans (Nat.le_add_right _ _) (frameBlockStart_add_rank_le pf b)
    let f : Fin (frameBlockStart pf b) → Fin (frameRank pf) :=
      fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩
    have hf : Function.Injective f := fun _ _ h => Fin.ext (by simpa [f] using congrArg Fin.val h)
    have heq : s = Finset.univ.image f := by
      ext p
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      exact ⟨fun h => ⟨⟨p.val, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
    rw [heq, Finset.card_image_of_injective Finset.univ hf,
      Finset.card_univ, Fintype.card_fin]
  rw [← hs_card]
  refine Finset.card_bij (fun j _ => (coldColEquiv pf).symm j)
    (fun j hj => ?_)
    (fun _ _ _ _ h => (coldColEquiv pf).symm.injective h)
    (fun p hp => ⟨coldColEquiv pf p, ?_, Equiv.symm_apply_apply _ _⟩)
  · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← blockOfCoord_coldColEquiv_lt_iff pf b, Equiv.apply_symm_apply]
    exact (Finset.mem_filter.mp hj).2
  · simp only [precCols, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [blockOfCoord_coldColEquiv_lt_iff pf b]
    exact (Finset.mem_filter.mp hp).2

end BlockOrdering

/-! ## Section 3 · Unimodular Flag Matrix & Exact `eq:Dprice` / `eq:D5cold` Identities -/

section FrameColdCost

variable {spec : TwoBandSpec} (pf : PresentedFrame spec)

/-- Integral `2 × 2` flag matrix at `v` over `𝓞 (EM spec.base pf.M)`. -/
def frameFlagMat2Int (v : FinPlace (EM spec.base pf.M)) : Matrix (Fin 2) (Fin 2) (𝓞 (EM spec.base pf.M)) :=
  let F := spec.placeFlag (v.comap (embK₀ToEM spec.base pf.M))
  !![(F.α 0 : 𝓞 (EM spec.base pf.M)), (F.α 1 : 𝓞 (EM spec.base pf.M));
     (F.β 0 : 𝓞 (EM spec.base pf.M)), (F.β 1 : 𝓞 (EM spec.base pf.M))]

lemma frameFlagMat2Int_coe (v : FinPlace (EM spec.base pf.M)) (i j : Fin 2) :
    (frameFlagMat2Int pf v i j : EM spec.base pf.M) = flagMatEM spec pf.M v i j := by
  fin_cases i <;> fin_cases j <;> simp [frameFlagMat2Int, flagMatEM, UnimodFlag.toMatrix]

lemma frameFlagMat2Int_det (v : FinPlace (EM spec.base pf.M)) :
    (frameFlagMat2Int pf v).det = 1 := by
  apply RingOfIntegers.ext
  have h1 : (((frameFlagMat2Int pf v).det : 𝓞 (EM spec.base pf.M)) : EM spec.base pf.M) = (flagMatEM spec pf.M v).det := by
    change (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) (frameFlagMat2Int pf v).det = _
    rw [RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    exact frameFlagMat2Int_coe pf v i j
  rw [h1, flagMatEM_det spec pf.M v]; rfl

lemma symFlagMatrixInt_flagMat2Int_coe (v : FinPlace (EM spec.base pf.M))
    (i j : Fin (2 * pf.m + 1)) :
    (symFlagMatrixInt (2 * pf.m) (frameFlagMat2Int pf v) i j : EM spec.base pf.M) =
      symPowMat (2 * pf.m) (flagMatEM spec pf.M v) i.rev j.rev := by
  have h1 : (symFlagMatrixInt (2 * pf.m) (frameFlagMat2Int pf v) i j : EM spec.base pf.M) =
      symMatrix (2 * pf.m) (flagMatEM spec pf.M v) i j := by
    have hgal := gal_symFlagMatrixInt (2 * pf.m) (1 : Gal(EM spec.base pf.M / ℚ))
      (frameFlagMat2Int pf v) i j
    rw [AlgEquiv.one_apply] at hgal
    rw [hgal]
    have hvec : ∀ a : Fin 2, galVec (1 : Gal(EM spec.base pf.M / ℚ)) (fun l => (frameFlagMat2Int pf v a l : EM spec.base pf.M)) =
        flagMatEM spec pf.M v a := fun a => by
      ext l; simp [galVec, frameFlagMat2Int_coe]
    rw [hvec 0, hvec 1]
    exact symMonomial_eq_symMatrix (2 * pf.m) (flagMatEM spec pf.M v) i j
  rw [h1]
  exact symMatrix_eq_symPowMat_rev (2 * pf.m) (flagMatEM spec pf.M v) i j

private lemma symPowMat_upperTri_det_eq_one {K : Type*} [Field K] (n : ℕ)
    (M : Matrix (Fin 2) (Fin 2) K) (h10 : M 1 0 = 0) (hdet : M.det = 1) :
    (symPowMat n M).det = 1 := by
  have hlt : ∀ i l : Fin (n + 1), i < l → symPowMat n M i l = 0 := fun i l hil => by
    rw [symPowMat_eq_sum]
    refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hjk
    · have hj_le : j ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hk_pos : 0 < k := by
        have : i.val < l.val := hil
        omega
      rw [h10, zero_pow hk_pos.ne', mul_zero, zero_mul]
    · rfl
  have hdiag : ∀ i : Fin (n + 1), symPowMat n M i i = M 0 0 ^ i.val * M 1 1 ^ (n - i.val) := fun i => by
    rw [symPowMat_eq_sum]
    rw [Finset.sum_eq_single i.val]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0
        split_ifs with hjk
        · exfalso; omega
        · rfl
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    · intro j hj hji
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with hjk
      · have hj_le : j ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hk_pos : 0 < k := by omega
        rw [h10, zero_pow hk_pos.ne', mul_zero, zero_mul]
      · rfl
    · intro hi; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i.val)) hi
  have htri : (symPowMat n M).BlockTriangular OrderDual.toDual := by
    intro i l hil
    exact hlt i l hil
  rw [Matrix.det_of_isLowerTriangular (symPowMat n M) htri]
  simp_rw [hdiag, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hsum_rev : ∑ i : Fin (n + 1), (n - i.val) = ∑ i : Fin (n + 1), i.val := by
    rw [← Equiv.sum_comp (Fin.revPerm (n := n + 1))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := i.isLt
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [hsum_rev, ← mul_pow]
  have hprod : M 0 0 * M 1 1 = 1 := by
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
    exact hdet
  rw [hprod, one_pow]

private lemma symPowMat_lowerTri_det_eq_one {K : Type*} [Field K] (n : ℕ)
    (M : Matrix (Fin 2) (Fin 2) K) (h01 : M 0 1 = 0) (hdet : M.det = 1) :
    (symPowMat n M).det = 1 := by
  have hgt : ∀ i l : Fin (n + 1), l < i → symPowMat n M i l = 0 := fun i l hli => by
    rw [symPowMat_eq_sum]
    refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hjk
    · have hj_le : j ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpos : 0 < i.val - j := by
        have : l.val < i.val := hli
        omega
      rw [h01, zero_pow hpos.ne', mul_zero, zero_mul, zero_mul]
    · rfl
  have hdiag : ∀ i : Fin (n + 1), symPowMat n M i i = M 0 0 ^ i.val * M 1 1 ^ (n - i.val) := fun i => by
    rw [symPowMat_eq_sum]
    rw [Finset.sum_eq_single i.val]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0
        split_ifs with hjk
        · exfalso; omega
        · rfl
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    · intro j hj hji
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with hjk
      · have hj_le : j ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpos : 0 < i.val - j := by omega
        rw [h01, zero_pow hpos.ne', mul_zero, zero_mul, zero_mul]
      · rfl
    · intro hi; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i.val)) hi
  have htri : (symPowMat n M).BlockTriangular id := by
    intro i l hil
    exact hgt i l hil
  rw [Matrix.det_of_isUpperTriangular htri]
  simp_rw [hdiag, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hsum_rev : ∑ i : Fin (n + 1), (n - i.val) = ∑ i : Fin (n + 1), i.val := by
    rw [← Equiv.sum_comp (Fin.revPerm (n := n + 1))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := i.isLt
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [hsum_rev, ← mul_pow]
  have hprod : M 0 0 * M 1 1 = 1 := by
    rw [Matrix.det_fin_two, h01, zero_mul, sub_zero] at hdet
    exact hdet
  rw [hprod, one_pow]

/-- Every matrix `M ∈ SL₂(K)` over any field `K` induces a determinant-1 symmetric power
`(symPowMat n M).det = 1`. -/
theorem symPowMat_det_eq_one {K : Type*} [Field K] (n : ℕ)
    (M : Matrix (Fin 2) (Fin 2) K) (hdet : M.det = 1) :
    (symPowMat n M).det = 1 := by
  by_cases hc : M 1 0 = 0
  · exact symPowMat_upperTri_det_eq_one n M hc hdet
  · let u : K := (M 0 0 - 1) / M 1 0
    let v : K := (M 1 1 - 1) / M 1 0
    let U₁ : Matrix (Fin 2) (Fin 2) K := !![1, u; 0, 1]
    let L₀ : Matrix (Fin 2) (Fin 2) K := !![1, 0; M 1 0, 1]
    let U₂ : Matrix (Fin 2) (Fin 2) K := !![1, v; 0, 1]
    have hfac : M = U₁ * L₀ * U₂ := by
      have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact hdet
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U₁, L₀, U₂, Matrix.mul_apply, Fin.sum_univ_two, u, v]
      · field_simp [hc]; ring
      · field_simp [hc]; linear_combination -hd
      · field_simp [hc]; ring
    have hU₁ : (symPowMat n U₁).det = 1 :=
      symPowMat_upperTri_det_eq_one n U₁ rfl (by simp [U₁, Matrix.det_fin_two])
    have hL₀ : (symPowMat n L₀).det = 1 :=
      symPowMat_lowerTri_det_eq_one n L₀ rfl (by simp [L₀, Matrix.det_fin_two])
    have hU₂ : (symPowMat n U₂).det = 1 :=
      symPowMat_upperTri_det_eq_one n U₂ rfl (by simp [U₂, Matrix.det_fin_two])
    rw [hfac, symPowMat_mul, symPowMat_mul, Matrix.det_mul, Matrix.det_mul, hU₁, hL₀, hU₂,
      one_mul, one_mul]

lemma symFlagMatrixInt_flagMat2Int_det (v : FinPlace (EM spec.base pf.M)) :
    (symFlagMatrixInt (2 * pf.m) (frameFlagMat2Int pf v)).det = 1 := by
  apply RingOfIntegers.ext
  have h1 : (((symFlagMatrixInt (2 * pf.m) (frameFlagMat2Int pf v)).det : 𝓞 (EM spec.base pf.M)) : EM spec.base pf.M) =
      ((symPowMat (2 * pf.m) (flagMatEM spec pf.M v)).submatrix Fin.rev Fin.rev).det := by
    change (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) _ = _
    rw [RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    exact symFlagMatrixInt_flagMat2Int_coe pf v i j
  rw [h1]
  have hperm := Matrix.det_reindex_self (Fin.revPerm (n := 2 * pf.m + 1))
    (symPowMat (2 * pf.m) (flagMatEM spec pf.M v))
  change ((symPowMat (2 * pf.m) (flagMatEM spec pf.M v)).submatrix Fin.rev Fin.rev).det =
    (symPowMat (2 * pf.m) (flagMatEM spec pf.M v)).det at hperm
  rw [hperm, symPowMat_det_eq_one (2 * pf.m) (flagMatEM spec pf.M v) (flagMatEM_det spec pf.M v)]
  rfl

lemma finrank_EM_eq_card_G :
    Module.finrank ℚ (EM spec.base pf.M) = Fintype.card pf.F_data.G := by
  have h1 : Fintype.card Gal(EM spec.base pf.M / ℚ) = Module.finrank ℚ (EM spec.base pf.M) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  rw [← h1]
  exact Fintype.card_congr (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram).toEquiv

lemma card_embeddings_EM_eq_card_G :
    Fintype.card (EM spec.base pf.M →+* ℂ) = Fintype.card pf.F_data.G := by
  rw [NumberField.Embeddings.card (EM spec.base pf.M) ℂ, finrank_EM_eq_card_G pf]

/-- Block-diagonal unimodular flag matrix `frameFlagMat pf v` in `Fin (frameRank pf)` coordinates:
acts as `symFlagMatrixInt (2 * pf.m) (frameFlagMat2Int pf v)` on the symmetric block `none`
(contiguous interval `[frameBlockStart pf b₀, frameBlockStart pf b₀ + 2 * m + 1)`) and as the
identity on all scalar blocks `some h`. -/
def frameFlagMat (v : FinPlace (EM spec.base pf.M)) :
    Matrix (Fin (frameRank pf)) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)) :=
  Matrix.of fun i j =>
    match coldColEquiv pf i, coldColEquiv pf j with
    | Sum.inl ki, Sum.inl kj => symFlagMatrixInt (2 * pf.m) (frameFlagMat2Int pf v) ki.rev kj.rev
    | Sum.inr hi, Sum.inr hj => if hi = hj then 1 else 0
    | _, _ => 0

lemma frameFlagMat_sym_block (v : FinPlace (EM spec.base pf.M)) (r c : Fin (2 * pf.m + 1)) :
    frameFlagMat pf v
      ⟨frameBlockStart pf (frameSymBlockIdx pf) + r.val, by
        have hle := frameBlockStart_add_rank_le pf (frameSymBlockIdx pf)
        have hr := frameBlockRank_sym pf
        have := r.isLt; omega⟩
      ⟨frameBlockStart pf (frameSymBlockIdx pf) + c.val, by
        have hle := frameBlockStart_add_rank_le pf (frameSymBlockIdx pf)
        have hr := frameBlockRank_sym pf
        have := c.isLt; omega⟩ =
      symFlagMatrixInt (2 * pf.m) (frameFlagMat2Int pf v) r c := by
  dsimp only [frameFlagMat, Matrix.of_apply]
  rw [coldColEquiv_sym pf r, coldColEquiv_sym pf c]
  dsimp only
  rw [Fin.rev_rev, Fin.rev_rev]

lemma frameFlagMat_other_row (v : FinPlace (EM spec.base pf.M))
    {i : Fin (frameRank pf)} (hi : ∀ k_idx : Fin (2 * pf.m + 1), coldColEquiv pf i ≠ Sum.inl k_idx)
    (j : Fin (frameRank pf)) :
    frameFlagMat pf v i j = if i = j then 1 else 0 := by
  dsimp only [frameFlagMat, Matrix.of_apply]
  cases hci : coldColEquiv pf i with
  | inl ki => exact absurd hci (hi ki)
  | inr h₁ =>
    cases hcj : coldColEquiv pf j with
    | inl kj =>
      have hne : i ≠ j := fun heq => by rw [heq, hcj] at hci; cases hci
      simp [hne]
    | inr h₂ =>
      have hiff : h₁ = h₂ ↔ i = j := by
        constructor
        · intro heq; exact (coldColEquiv pf).injective (by rw [hci, hcj, heq])
        · intro heq; rw [heq, hcj] at hci; exact (Sum.inr.inj hci).symm
      simp [hiff]

lemma frameFlagMat_det (v : FinPlace (EM spec.base pf.M)) :
    (frameFlagMat pf v).det = 1 := by
  let S : Matrix (Fin (2 * pf.m + 1)) (Fin (2 * pf.m + 1)) (𝓞 (EM spec.base pf.M)) :=
    (symFlagMatrixInt (2 * pf.m) (frameFlagMat2Int pf v)).submatrix Fin.rev Fin.rev
  have hsub : (frameFlagMat pf v).submatrix (coldColEquiv pf).symm (coldColEquiv pf).symm =
      Matrix.fromBlocks S 0 0 (1 : Matrix pf.pres.ιH pf.pres.ιH (𝓞 (EM spec.base pf.M))) := by
    ext (ki | hi) (kj | hj)
    · simp [frameFlagMat, S, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁]
    · simp [frameFlagMat, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂]
    · simp [frameFlagMat, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁]
    · simp [frameFlagMat, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
  have hre := Matrix.det_reindex_self (coldColEquiv pf) (frameFlagMat pf v)
  change ((frameFlagMat pf v).submatrix (coldColEquiv pf).symm (coldColEquiv pf).symm).det =
    (frameFlagMat pf v).det at hre
  rw [← hre, hsub, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have hperm := Matrix.det_reindex_self (Fin.revPerm (n := 2 * pf.m + 1))
    (symFlagMatrixInt (2 * pf.m) (frameFlagMat2Int pf v))
  change S.det = (symFlagMatrixInt (2 * pf.m) (frameFlagMat2Int pf v)).det at hperm
  rw [hperm, symFlagMatrixInt_flagMat2Int_det pf v]

/-- Auxiliary lemma: `frameFlagMat` restricted to a prefix `[0, m)` that does NOT split the
symmetric block (`m ≤ s₀` or `s₀ + 2*m + 1 ≤ m`) equals `C * F_id_pref` with `C.det = 1`. -/
private lemma frameLogGram_flag_prefix_eq_id_prefix
    (v : FinPlace (EM spec.base pf.M)) (σ : EM spec.base pf.M →+* ℂ)
    (G : Matrix (Fin (frameRank pf)) (Fin (frameRank pf)) ℂ)
    {m : ℕ} (hm : m ≤ frameRank pf)
    (hns : m ≤ frameBlockStart pf (frameSymBlockIdx pf) ∨
      frameBlockStart pf (frameSymBlockIdx pf) + (2 * pf.m + 1) ≤ m) :
    let F_flag : Matrix (Fin m) (Fin (frameRank pf)) ℂ :=
      Matrix.of fun i j => σ (frameFlagMat pf v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ j : EM spec.base pf.M)
    let F_id : Matrix (Fin m) (Fin (frameRank pf)) ℂ :=
      Matrix.of fun i j =>
        σ ((1 : Matrix (Fin (frameRank pf)) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ j : EM spec.base pf.M)
    frameLogGram G F_flag = frameLogGram G F_id := by
  intro F_flag F_id
  set s₀ := frameBlockStart pf (frameSymBlockIdx pf)
  have hsym_iff : ∀ p : Fin (frameRank pf),
      (∃ k_idx, coldColEquiv pf p = Sum.inl k_idx) ↔ s₀ ≤ p.val ∧ p.val < s₀ + (2 * pf.m + 1) := by
    intro p
    constructor
    · rintro ⟨k_idx, hk⟩
      have hp : p = (coldColEquiv pf).symm (Sum.inl k_idx) := (coldColEquiv pf).injective (by simp [hk])
      subst hp
      simp only [coldColEquiv, Equiv.coe_fn_symm_mk, frameColPos, s₀, frameBlockStart, le_refl,
        ↓reduceIte]
      have := k_idx.rev.isLt
      omega
    · rintro ⟨h1, h2⟩
      let r : Fin (2 * pf.m + 1) := ⟨p.val - s₀, by omega⟩
      refine ⟨r.rev, ?_⟩
      have hp : p = ⟨s₀ + r.val, by
          have hle := frameBlockStart_add_rank_le pf (frameSymBlockIdx pf)
          have hr := frameBlockRank_sym pf; have := r.isLt; omega⟩ := Fin.ext (by simp [r]; omega)
      rw [hp]
      exact coldColEquiv_sym pf r
  let C_int : Matrix (Fin m) (Fin m) (𝓞 (EM spec.base pf.M)) :=
    Matrix.of fun i j =>
      frameFlagMat pf v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
  let C : Matrix (Fin m) (Fin m) ℂ := C_int.map fun x => σ (x : EM spec.base pf.M)
  have hmul : F_flag = C * F_id := by
    ext i j
    simp only [F_flag, F_id, C, C_int, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.one_apply]
    by_cases hj : j.val < m
    · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
      · simp
      · intro l _ hl
        have hne : (⟨l.val, Nat.lt_of_lt_of_le l.isLt hm⟩ : Fin (frameRank pf)) ≠ j :=
          fun h => hl (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun x _ => by
        have hne : (⟨x.val, Nat.lt_of_lt_of_le x.isLt hm⟩ : Fin (frameRank pf)) ≠ j :=
          fun h => hj (congrArg Fin.val h ▸ x.isLt)
        simp [hne]]
      have hij_ne : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ : Fin (frameRank pf)) ≠ j :=
        fun h => hj (congrArg Fin.val h ▸ i.isLt)
      have hflag0 : frameFlagMat pf v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ j = 0 := by
        by_cases hi_sym : ∃ k_idx, coldColEquiv pf ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ = Sum.inl k_idx
        · have hi_rng : s₀ ≤ i.val ∧ i.val < s₀ + (2 * pf.m + 1) := (hsym_iff _).mp hi_sym
          have hj_not : ¬ (s₀ ≤ j.val ∧ j.val < s₀ + (2 * pf.m + 1)) := by
            rcases hns with hle | hge
            · exfalso; have := i.isLt; omega
            · omega
          have hj_not_sym : ∀ k_idx, coldColEquiv pf j ≠ Sum.inl k_idx := fun k_idx hk =>
            hj_not ((hsym_iff j).mp ⟨k_idx, hk⟩)
          dsimp only [frameFlagMat, Matrix.of_apply]
          obtain ⟨ki, hki⟩ := hi_sym
          rw [hki]
          cases hcj : coldColEquiv pf j with
          | inl kj => exact absurd hcj (hj_not_sym kj)
          | inr _ => rfl
        · push Not at hi_sym
          rw [frameFlagMat_other_row pf v hi_sym j, ite_eq_right hij_ne]
      rw [hflag0]; simp
  have hC_det_int : C_int.det = 1 := by
    rcases hns with hle | hge
    · -- `m ≤ s₀`: `C_int = 1`!
      have hC1 : C_int = 1 := by
        ext i j
        have hi_not : ∀ k_idx, coldColEquiv pf ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ≠ Sum.inl k_idx :=
          fun k_idx hk => by
            have h1 : s₀ ≤ i.val := ((hsym_iff _).mp ⟨k_idx, hk⟩).1
            have := i.isLt; omega
        dsimp only [C_int, Matrix.of_apply]
        rw [frameFlagMat_other_row pf v hi_not]
        simp [Matrix.one_apply, Fin.ext_iff]
      rw [hC1, Matrix.det_one]
    · -- `s₀ + 2*m + 1 ≤ m`: `frameFlagMat` is block diagonal `fromBlocks C_int 0 0 1`!
      let eSplit : Fin (frameRank pf) ≃ Fin m ⊕ Fin (frameRank pf - m) :=
        (finCongr (Nat.add_sub_of_le hm).symm).trans finSumFinEquiv.symm
      have hblocks : (frameFlagMat pf v).submatrix eSplit.symm eSplit.symm =
          Matrix.fromBlocks C_int 0 0 1 := by
        ext (i₁ | i₂) (j₁ | j₂)
        · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, C_int, Matrix.of_apply]
          have hval : ∀ x : Fin m, eSplit.symm (Sum.inl x) = ⟨x.val, Nat.lt_of_lt_of_le x.isLt hm⟩ := fun x => by
            apply Fin.ext
            simp [eSplit, finSumFinEquiv_apply_left]
          rw [hval i₁, hval j₁]
        · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
          set p1 := eSplit.symm (Sum.inl i₁)
          set p2 := eSplit.symm (Sum.inr j₂)
          have hp1_lt : p1.val < m := by simp [p1, eSplit, finSumFinEquiv_apply_left]
          have hp2_ge : m ≤ p2.val := by simp [p2, eSplit, finSumFinEquiv_apply_right]
          have hp2_not : ∀ k_idx, coldColEquiv pf p2 ≠ Sum.inl k_idx := fun k_idx hk => by
            have := ((hsym_iff p2).mp ⟨k_idx, hk⟩).2; omega
          have hne : p1 ≠ p2 := fun h => by rw [h] at hp1_lt; omega
          dsimp only [frameFlagMat, Matrix.of_apply]
          cases hcj : coldColEquiv pf p2 with
          | inl kj => exact absurd hcj (hp2_not kj)
          | inr h₂ =>
            cases hci : coldColEquiv pf p1 with
            | inl ki => rfl
            | inr h₁ =>
              have hne' : h₁ ≠ h₂ := fun heq => hne ((coldColEquiv pf).injective (by rw [hci, hcj, heq]))
              simp [hne']
        · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          set p1 := eSplit.symm (Sum.inr i₂)
          set p2 := eSplit.symm (Sum.inl j₁)
          have hp1_ge : m ≤ p1.val := by simp [p1, eSplit, finSumFinEquiv_apply_right]
          have hp2_lt : p2.val < m := by simp [p2, eSplit, finSumFinEquiv_apply_left]
          have hp1_not : ∀ k_idx, coldColEquiv pf p1 ≠ Sum.inl k_idx := fun k_idx hk => by
            have := ((hsym_iff p1).mp ⟨k_idx, hk⟩).2; omega
          have hne : p1 ≠ p2 := fun h => by rw [h] at hp1_ge; omega
          rw [frameFlagMat_other_row pf v hp1_not p2, ite_eq_right hne]
        · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
          set p1 := eSplit.symm (Sum.inr i₂)
          set p2 := eSplit.symm (Sum.inr j₂)
          have hp1_ge : m ≤ p1.val := by simp [p1, eSplit, finSumFinEquiv_apply_right]
          have hp1_not : ∀ k_idx, coldColEquiv pf p1 ≠ Sum.inl k_idx := fun k_idx hk => by
            have := ((hsym_iff p1).mp ⟨k_idx, hk⟩).2; omega
          rw [frameFlagMat_other_row pf v hp1_not p2]
          have hiff : p1 = p2 ↔ i₂ = j₂ := by
            constructor
            · intro h; exact Sum.inr.inj (eSplit.symm.injective h)
            · intro h; simp [p1, p2, h]
          simp [hiff]
      have hre := Matrix.det_reindex_self eSplit (frameFlagMat pf v)
      change ((frameFlagMat pf v).submatrix eSplit.symm eSplit.symm).det = (frameFlagMat pf v).det at hre
      rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, frameFlagMat_det pf v] at hre
      exact hre
  have hC_norm : ‖C.det‖ = 1 := by
    have hdetC : C.det = 1 := by
      change (RingHom.mapMatrix (σ.comp (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M))) C_int).det = 1
      rw [← RingHom.map_det, hC_det_int, map_one]
    rw [hdetC, norm_one]
  rw [hmul]
  exact frameLogGram_mul_left_norm_det_one G F_id C hC_norm

/-- Canonical bijection from `precRowMat` row indices to `Fin (frameBlockStart pf b)`. -/
private def precRowEquiv (b : Fin (coldNumBlocks pf)) :
    Fin (precCols (n := 2 * pf.m) pf.mfr.blockEquiv b).card ≃ Fin (frameBlockStart pf b) where
  toFun i :=
    let c := ((precCols (n := 2 * pf.m) pf.mfr.blockEquiv b).equivFin.symm i).1
    let hc := ((precCols (n := 2 * pf.m) pf.mfr.blockEquiv b).equivFin.symm i).2
    ⟨((coldColEquiv pf).symm c).val, by
      rw [← blockOfCoord_coldColEquiv_lt_iff pf b, Equiv.apply_symm_apply]
      exact (Finset.mem_filter.mp hc).2⟩
  invFun i :=
    let hs : frameBlockStart pf b ≤ frameRank pf :=
      Nat.le_trans (Nat.le_add_right _ _) (frameBlockStart_add_rank_le pf b)
    let p : Fin (frameRank pf) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hs⟩
    (precCols (n := 2 * pf.m) pf.mfr.blockEquiv b).equivFin
      ⟨coldColEquiv pf p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (blockOfCoord_coldColEquiv_lt_iff pf b p).mpr i.isLt⟩⟩
  left_inv i := by
    apply (precCols (n := 2 * pf.m) pf.mfr.blockEquiv b).equivFin.symm.injective
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    set c := ((precCols (n := 2 * pf.m) pf.mfr.blockEquiv b).equivFin.symm i).1
    have hp : (⟨((coldColEquiv pf).symm c).val,
        Nat.lt_of_lt_of_le (by
          rw [← blockOfCoord_coldColEquiv_lt_iff pf b, Equiv.apply_symm_apply]
          exact (Finset.mem_filter.mp ((precCols (n := 2 * pf.m) pf.mfr.blockEquiv b).equivFin.symm i).2).2)
        (Nat.le_trans (Nat.le_add_right _ _) (frameBlockStart_add_rank_le pf b))⟩ : Fin (frameRank pf)) =
        (coldColEquiv pf).symm c := Fin.ext rfl
    change coldColEquiv pf _ = c
    rw [hp, Equiv.apply_symm_apply]
  right_inv i := by
    apply Fin.ext
    simp only [Equiv.symm_apply_apply]

private lemma precRowEquiv_apply_eq (b : Fin (coldNumBlocks pf))
    (i : Fin (precCols (n := 2 * pf.m) pf.mfr.blockEquiv b).card)
    (j : Fin (frameRank pf)) (hs : frameBlockStart pf b ≤ frameRank pf) :
    coldColEquiv pf j = ((precCols (n := 2 * pf.m) pf.mfr.blockEquiv b).equivFin.symm i).1 ↔
      (⟨(precRowEquiv pf b i).val, Nat.lt_of_lt_of_le (precRowEquiv pf b i).isLt hs⟩ : Fin (frameRank pf)) = j := by
  constructor
  · intro h
    apply Fin.ext
    have h1 : j = (coldColEquiv pf).symm ((precCols (n := 2 * pf.m) pf.mfr.blockEquiv b).equivFin.symm i).1 :=
      (coldColEquiv pf).injective (by simp [h])
    simp [precRowEquiv, h1]
  · intro h
    have h1 : (coldColEquiv pf).symm ((precCols (n := 2 * pf.m) pf.mfr.blockEquiv b).equivFin.symm i).1 = j :=
      Fin.ext (congrArg Fin.val h)
    rw [← h1, Equiv.apply_symm_apply]

private lemma prependBlockRows_rows_apply {κ : Type*} [Fintype κ] {n : ℕ} {ιH : Type*} [Fintype ιH]
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH) (b : Fin (1 + Fintype.card ιH))
    (Q : FrameQuotient κ (Fin (n + 1) ⊕ ιH))
    {hQ_supp : ∀ σ i j, Q.rows σ i j ≠ 0 → blockOfCoord eB j = b}
    (σ : κ) (i : Fin ((precCols (n := n) eB b).card + Q.baseRank + Q.rank)) (j : Fin (n + 1) ⊕ ιH) :
    (prependBlockRows eB b Q hQ_supp).rows σ i j =
      Fin.addCases (motive := fun _ => ℂ)
        (fun i₁ => precRowMat (n := n) eB b i₁ j)
        (fun i₂ => Q.rows σ i₂ j)
        (Fin.cast (add_assoc _ _ _) i) := rfl

private lemma orderedBlockQuotient_none_rows_apply (σ : EM spec.base pf.M →+* ℂ)
    (i : Fin ((orderedBlockQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv none).baseRank +
      (orderedBlockQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv none).rank))
    (j : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) :
    (orderedBlockQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv none).rows σ i j =
      Fin.addCases (motive := fun _ => ℂ)
        (fun i₁ => precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm none) i₁ j)
        (fun i₂ => (symBlockQuotient (EM spec.base pf.M) (2 * pf.m) pf.pres.ιH).rows σ i₂ j)
        (Fin.cast (add_assoc _ _ _) i) := rfl

private lemma orderedBlockQuotient_some_rows_apply (h : pf.pres.ιH) (σ : EM spec.base pf.M →+* ℂ)
    (i : Fin ((orderedBlockQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv (some h)).baseRank +
      (orderedBlockQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv (some h)).rank))
    (j : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) :
    (orderedBlockQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv (some h)).rows σ i j =
      Fin.addCases (motive := fun _ => ℂ)
        (fun i₁ => precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm (some h)) i₁ j)
        (fun i₂ => (scalarBlockQuotient (EM spec.base pf.M) (2 * pf.m) h).rows σ i₂ j)
        (Fin.cast (add_assoc _ _ _) i) := rfl

private lemma orderedSymFlagQuotient_rows_apply (v : FinPlace (EM spec.base pf.M))
    (k_idx : Fin (2 * pf.m + 1)) (σ : EM spec.base pf.M →+* ℂ)
    (i : Fin ((orderedSymFlagQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv
      (flagMatEM spec pf.M v) (flagMatEM_det spec pf.M v) k_idx).baseRank +
      (orderedSymFlagQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv
      (flagMatEM spec pf.M v) (flagMatEM_det spec pf.M v) k_idx).rank))
    (j : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) :
    (orderedSymFlagQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv
      (flagMatEM spec pf.M v) (flagMatEM_det spec pf.M v) k_idx).rows σ i j =
      Fin.addCases (motive := fun _ => ℂ)
        (fun i₁ => precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv (frameSymBlockIdx pf) i₁ j)
        (fun i₂ => padLeftRows (2 * pf.m) pf.pres.ιH
          (symPowPrefix (2 * pf.m) ((2 * pf.m - k_idx.val) + 1) (by omega)
            ((flagMatEM spec pf.M v).map σ)) i₂ j)
        (Fin.cast (add_assoc _ _ _) i) := rfl

private lemma orderedSymFlagQuotient_initial_apply (v : FinPlace (EM spec.base pf.M))
    (k_idx : Fin (2 * pf.m + 1)) (σ : EM spec.base pf.M →+* ℂ)
    (i : Fin (orderedSymFlagQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv
      (flagMatEM spec pf.M v) (flagMatEM_det spec pf.M v) k_idx).baseRank)
    (j : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) :
    (orderedSymFlagQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv
      (flagMatEM spec pf.M v) (flagMatEM_det spec pf.M v) k_idx).initial σ i j =
      Fin.addCases (motive := fun _ => ℂ)
        (fun i₁ => precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv (frameSymBlockIdx pf) i₁ j)
        (fun i₂ => padLeftRows (2 * pf.m) pf.pres.ιH
          (symPowPrefix (2 * pf.m) ((2 * pf.m - k_idx.val) + 1) (by omega)
            ((flagMatEM spec pf.M v).map σ)) i₂ j)
        (Fin.cast (add_assoc _ _ _) (Fin.castAdd 1 i)) := rfl

private lemma addCases_congr_val {a b₁ b₂ : ℕ} {α : Type*}
    (f₁ : Fin a → α) (f₂ : Fin b₁ → α) (g₂ : Fin b₂ → α)
    (x : Fin (a + b₁)) (y : Fin (a + b₂)) (hxy : x.val = y.val)
    (hg : ∀ (k : ℕ) (h1 : k < b₁) (h2 : k < b₂), f₂ ⟨k, h1⟩ = g₂ ⟨k, h2⟩) :
    Fin.addCases (motive := fun _ => α) f₁ f₂ x = Fin.addCases (motive := fun _ => α) f₁ g₂ y := by
  by_cases hx : x.val < a
  · have hx' : x = Fin.castAdd b₁ ⟨x.val, hx⟩ := Fin.ext rfl
    have hy' : y = Fin.castAdd b₂ ⟨x.val, hx⟩ := Fin.ext hxy.symm
    rw [hx', hy', Fin.addCases_left, Fin.addCases_left]
  · have h1 : x.val - a < b₁ := by have := x.isLt; omega
    have h2 : x.val - a < b₂ := by have := y.isLt; omega
    have hx' : x = Fin.natAdd a ⟨x.val - a, h1⟩ := Fin.ext (by simp; omega)
    have hy' : y = Fin.natAdd a ⟨x.val - a, h2⟩ := Fin.ext (by simp; omega)
    rw [hx', hy', Fin.addCases_right, Fin.addCases_right]
    exact hg _ h1 h2

/-- Helper: `frameLogGram` of the standard prefix `F_id_pref (frameBlockStart pf b)` equals
`frameLogGram` of `precRowMat pf.mfr.blockEquiv b` in the frame metric. -/
private lemma frameLogGram_id_prefix_eq_precRowMat
    (G : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) ℂ)
    (hG : G.PosDef) (b : Fin (coldNumBlocks pf)) :
    let s := frameBlockStart pf b
    let hs : s ≤ frameRank pf :=
      Nat.le_trans (Nat.le_add_right _ _) (frameBlockStart_add_rank_le pf b)
    let F_id : Matrix (Fin s) (Fin (frameRank pf)) ℂ :=
      Matrix.of fun i j => if (⟨i.val, Nat.lt_of_lt_of_le i.isLt hs⟩ : Fin (frameRank pf)) = j then 1 else 0
    frameLogGram (G.submatrix (coldColEquiv pf) (coldColEquiv pf)) F_id =
      frameLogGram G (precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv b) := by
  intro s hs F_id
  have hsub_eq : (precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv b).submatrix id (coldColEquiv pf) =
      F_id.submatrix (precRowEquiv pf b) id := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, precRowMat, F_id, Matrix.of_apply,
      precRowEquiv_apply_eq pf b i j hs]
  rw [← frameLogGram_submatrix_cols hG (precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv b) (coldColEquiv pf),
    hsub_eq, frameLogGram_reindex_rows]

/-- **Exact Block-Volume Identity:** for any integral graph `(a, A)` and packet rows `L_pkt`
with `(L_pkt i j : E) = (a (eP i) : E) * pf.frame.rows (eP i) (coldColEquiv pf j)`, the
`gammaJ` sum on block `b` of the augmented identity difference-form matrix `M_id` equals
`e * pf.frame.blockVolume a A (pf.mfr.blockEquiv b)`! -/
theorem sum_gammaJ_frameBlock_eq_blockVolume {k_p : ℕ}
    (eP : Fin k_p ≃ pf.pres.ιP)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    (L_pkt : Matrix (Fin k_p) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
    (hL_pkt : ∀ i j, (L_pkt i j : EM spec.base pf.M) =
      (a (eP i) : EM spec.base pf.M) * pf.frame.rows (eP i) (coldColEquiv pf j))
    (b : Fin (coldNumBlocks pf)) :
    let r := frameRank pf
    let k_tot := k_p + r + r
    let L_tot := augmentedPacketMatrix L_pkt (A.submatrix (coldColEquiv pf) (coldColEquiv pf))
    let B_tot := augmentedWeights (r := r) (fun i => pf.X.B_pkt (eP i))
    let M_id : Matrix (Fin (k_tot + r)) (Fin (k_tot + r)) (𝓞 (EM spec.base pf.M)) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-L_tot) 0 1)
    ∑ j : Fin (frameBlockRank pf b),
        gammaJ M_id (scaleX (EM spec.base pf.M) B_tot)
          (Fin.natAdd k_tot ⟨frameBlockStart pf b + j.val,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (frameBlockStart_add_rank_le pf b)⟩) =
      (Fintype.card pf.F_data.G : ℝ) * pf.frame.blockVolume a A (pf.mfr.blockEquiv b) := by
  intro r k_tot L_tot B_tot M_id
  have h1 := sum_gammaJ_diffForm_interval_eq_logVolume (frameBlockStart_add_rank_le pf b)
    L_tot (1 : Matrix (Fin r) (Fin r) (𝓞 (EM spec.base pf.M))) (by simp) B_tot
  dsimp only at h1
  rw [h1]
  have hcard : (Fintype.card (EM spec.base pf.M →+* ℂ) : ℝ) = (Fintype.card pf.F_data.G : ℝ) := by
    exact_mod_cast card_embeddings_EM_eq_card_G pf
  have hcard_ne : (Fintype.card pf.F_data.G : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(1 : pf.F_data.G)⟩).ne'
  unfold SymTransferInputs.FiniteFrame.blockVolume FrameQuotient.logVolume
  rw [hcard, mul_div_cancel₀ _ hcard_ne]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hG_eq :
      (1 : Matrix (Fin r) (Fin r) ℂ) +
        (Matrix.diagonal (fun i : Fin k_tot => ((Real.exp (B_tot i / Module.finrank ℚ (EM spec.base pf.M)))⁻¹ : ℂ)) *
          L_tot.map fun x => σ (x : EM spec.base pf.M))ᴴ *
        (Matrix.diagonal (fun i : Fin k_tot => ((Real.exp (B_tot i / Module.finrank ℚ (EM spec.base pf.M)))⁻¹ : ℂ)) *
          L_tot.map fun x => σ (x : EM spec.base pf.M)) =
      (pf.frame.graphMetric a A σ).submatrix (coldColEquiv pf) (coldColEquiv pf) := by
    have haug := augmented_graph_matrix_eq_frameGraphMatrix
      (fun i j => pf.frame.rows (eP i) (coldColEquiv pf j))
      (fun i => a (eP i)) L_pkt hL_pkt
      (A.submatrix (coldColEquiv pf) (coldColEquiv pf))
      (fun i => pf.X.B_pkt (eP i)) σ
    dsimp only at haug
    rw [haug, finrank_EM_eq_card_G pf]
    exact frameGraphMatrix_submatrix_equiv σ (fun i => pf.X.B_pkt i / (Fintype.card pf.F_data.G : ℝ))
      pf.frame.rows a A eP (coldColEquiv pf)
  have hG_pos : (pf.frame.graphMetric a A σ).PosDef :=
    frameGraphMatrix_posDef σ _ pf.frame.rows a A
  rw [hG_eq, pf.hframe_block (pf.mfr.blockEquiv b)]
  set s := frameBlockStart pf b
  set d := frameBlockRank pf b
  have hs : s ≤ r := Nat.le_trans (Nat.le_add_right _ _) (frameBlockStart_add_rank_le pf b)
  have hsd : s + d ≤ r := frameBlockStart_add_rank_le pf b
  have hF_simp : ∀ (m : ℕ) (hm : m ≤ r),
      Matrix.of (fun (i : Fin m) (j : Fin r) =>
        σ ((1 : Matrix (Fin r) (Fin r) (𝓞 (EM spec.base pf.M))) ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ j : EM spec.base pf.M)) =
      Matrix.of (fun (i : Fin m) (j : Fin r) =>
        if (⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ : Fin r) = j then (1 : ℂ) else 0) := by
    intro m hm; ext i j; simp only [Matrix.of_apply, Matrix.one_apply]; split_ifs <;> simp
  rw [hF_simp (s + d) hsd, hF_simp s hs]
  have hprec_eq := frameLogGram_id_prefix_eq_precRowMat pf (pf.frame.graphMetric a A σ) hG_pos b
  dsimp only at hprec_eq
  cases hopt : pf.mfr.blockEquiv b with
  | none =>
    have hb_eq : b = frameSymBlockIdx pf :=
      pf.mfr.blockEquiv.injective (by simp [frameSymBlockIdx, hopt])
    have hd_eq : d = 2 * pf.m + 1 := by simp [d, frameBlockRank, hopt]
    have hinit_match :
        frameLogGram (pf.frame.graphMetric a A σ)
          ((orderedBlockQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv none).initial σ) =
        frameLogGram (pf.frame.graphMetric a A σ)
          (precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv b) := by
      let he_init : Fin ((orderedBlockQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv none).baseRank) ≃
          Fin (precCols (n := 2 * pf.m) pf.mfr.blockEquiv b).card :=
        finCongr (by simp [orderedBlockQuotient, prependBlockRows, symBlockQuotient, hb_eq, frameSymBlockIdx])
      have hmat : ((orderedBlockQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv none).initial σ) =
          (precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv b).submatrix he_init id := by
        ext i j
        have hi_lt : i.val < (precCols (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm none)).card := by
          have := i.isLt; simp [orderedBlockQuotient, prependBlockRows, symBlockQuotient] at this; exact this
        rw [FrameQuotient.initial, Matrix.submatrix_apply, Matrix.submatrix_apply]
        dsimp only [orderedBlockQuotient, prependBlockRows, symBlockQuotient, Matrix.of_apply, id_eq]
        have hca : Fin.cast (add_assoc _ 0 (2 * pf.m + 1)) (Fin.castAdd (2 * pf.m + 1) i) =
            Fin.castAdd (0 + (2 * pf.m + 1)) ⟨i.val, hi_lt⟩ := Fin.ext rfl
        rw [hca, Fin.addCases_left]
        subst hb_eq
        rfl
      rw [hmat, frameLogGram_reindex_rows]
    have hrows_match :
        frameLogGram ((pf.frame.graphMetric a A σ).submatrix (coldColEquiv pf) (coldColEquiv pf))
          (Matrix.of fun (i : Fin (s + d)) (j : Fin r) =>
            if (⟨i.val, Nat.lt_of_lt_of_le i.isLt hsd⟩ : Fin r) = j then (1 : ℂ) else 0) =
        frameLogGram (pf.frame.graphMetric a A σ)
          ((orderedBlockQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv none).rows σ) := by
      let Q := orderedBlockQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv none
      rw [← frameLogGram_submatrix_cols hG_pos (Q.rows σ) (coldColEquiv pf)]
      set p_card := (precCols (n := 2 * pf.m) pf.mfr.blockEquiv b).card
      have hQ_len : Q.baseRank + Q.rank = p_card + (2 * pf.m + 1) := by
        simp [Q, orderedBlockQuotient, prependBlockRows, symBlockQuotient, hb_eq, frameSymBlockIdx, p_card]
      let e1 : Fin (Q.baseRank + Q.rank) ≃ Fin (p_card + (2 * pf.m + 1)) := finCongr hQ_len
      let e_row : Fin (Q.baseRank + Q.rank) ≃ Fin (s + d) :=
        e1.trans
          (finSumFinEquiv.symm.trans
            (((precRowEquiv pf b).sumCongr (Fin.revPerm (n := 2 * pf.m + 1))).trans
              (finSumFinEquiv.trans (finCongr (by rw [hd_eq])))))
      have hmat_eq : (Q.rows σ).submatrix id (coldColEquiv pf) =
          (Matrix.of fun (i : Fin (s + d)) (j : Fin r) =>
            if (⟨i.val, Nat.lt_of_lt_of_le i.isLt hsd⟩ : Fin r) = j then (1 : ℂ) else 0).submatrix e_row id := by
        ext i j
        rw [Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq, id_eq, Matrix.of_apply]
        refine (orderedBlockQuotient_none_rows_apply pf σ i (coldColEquiv pf j)).trans ?_
        dsimp only [symBlockQuotient]
        have hp_eq : (precCols (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm none)).card = p_card := by
          simp [p_card, hb_eq, frameSymBlockIdx]
        by_cases hi : i.val < p_card
        · have hi' : i.val < (precCols (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm none)).card := by omega
          have hca : Fin.cast (add_assoc _ 0 (2 * pf.m + 1)) i =
              Fin.castAdd (0 + (2 * pf.m + 1)) ⟨i.val, hi'⟩ := Fin.ext rfl
          rw [hca, Fin.addCases_left]
          have he_val : (e_row i).val = (precRowEquiv pf b ⟨i.val, hi⟩).val := by
            have h1 : finSumFinEquiv.symm (e1 i) = Sum.inl ⟨i.val, hi⟩ := by
              apply finSumFinEquiv.injective
              rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
              exact Fin.ext rfl
            simp [e_row, h1, finSumFinEquiv_apply_left]
          have hidx_eq : (⟨(e_row i).val, Nat.lt_of_lt_of_le (e_row i).isLt hsd⟩ : Fin r) =
              ⟨(precRowEquiv pf b ⟨i.val, hi⟩).val,
                Nat.lt_of_lt_of_le (precRowEquiv pf b ⟨i.val, hi⟩).isLt hs⟩ := Fin.ext he_val
          rw [hidx_eq]
          have hprec_same : precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm none) ⟨i.val, hi'⟩ (coldColEquiv pf j) =
              precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv b ⟨i.val, hi⟩ (coldColEquiv pf j) := by
            subst hb_eq; rfl
          rw [hprec_same]
          simp only [precRowMat, Matrix.of_apply, precRowEquiv_apply_eq pf b ⟨i.val, hi⟩ j hs]
        · have hi_lt_tot : i.val < p_card + (2 * pf.m + 1) := by
            have := i.isLt
            dsimp only [Q, orderedBlockQuotient, prependBlockRows, symBlockQuotient] at this
            omega
          set t : Fin (2 * pf.m + 1) := ⟨i.val - p_card, by omega⟩
          have hca : Fin.cast (add_assoc _ 0 (2 * pf.m + 1)) i =
              Fin.natAdd (precCols (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm none)).card
                ⟨t.val, by have := t.isLt; omega⟩ :=
            Fin.ext (by change i.val = (precCols (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm none)).card + t.val; rw [hp_eq]; dsimp only [t]; omega)
          rw [hca, Fin.addCases_right]
          have he_val : (e_row i).val = s + t.rev.val := by
            have h1 : finSumFinEquiv.symm (e1 i) = Sum.inr t := by
              apply finSumFinEquiv.injective
              rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
              exact Fin.ext (by change i.val = p_card + t.val; dsimp only [t]; omega)
            simp [e_row, h1, finSumFinEquiv_apply_right, s]
          have hpos : (⟨(e_row i).val, Nat.lt_of_lt_of_le (e_row i).isLt hsd⟩ : Fin r) =
              (coldColEquiv pf).symm (Sum.inl t) := by
            apply (coldColEquiv pf).injective
            rw [Equiv.apply_symm_apply]
            have hs_eq : s = frameBlockStart pf (frameSymBlockIdx pf) := by rw [← hb_eq]
            have hsym := coldColEquiv_sym pf t.rev
            rw [Fin.rev_rev] at hsym
            convert hsym using 1
            congr 1; apply Fin.ext; simp [he_val, hs_eq]
          rw [hpos]
          dsimp only [padLeftRows, Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
          cases hcj : coldColEquiv pf j with
          | inl kj =>
            have hiff : (⟨t.val, t.isLt⟩ : Fin (2 * pf.m + 1)) = kj ↔ (coldColEquiv pf).symm (Sum.inl t) = j := by
              constructor
              · intro h; apply (coldColEquiv pf).injective; rw [Equiv.apply_symm_apply, hcj]; congr 1
              · intro h; have h2 := congrArg (coldColEquiv pf) h; rw [Equiv.apply_symm_apply, hcj] at h2
                exact Sum.inl.inj h2
            change (if (⟨t.val, t.isLt⟩ : Fin (2 * pf.m + 1)) = kj then (1 : ℂ) else 0) = _
            simp [hiff]
          | inr hj =>
            have hne : (coldColEquiv pf).symm (Sum.inl t) ≠ j := fun h => by
              have h2 := congrArg (coldColEquiv pf) h
              rw [Equiv.apply_symm_apply, hcj] at h2; cases h2
            simp [hne]
      rw [hmat_eq, frameLogGram_reindex_rows]
    rw [hinit_match, hprec_eq, hrows_match]
  | some h =>
    have hb_eq : b = pf.mfr.blockEquiv.symm (some h) :=
      pf.mfr.blockEquiv.injective (by simp [hopt])
    have hd_eq : d = 1 := by simp [d, frameBlockRank, hopt]
    have hinit_match :
        frameLogGram (pf.frame.graphMetric a A σ)
          ((orderedBlockQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv (some h)).initial σ) =
        frameLogGram (pf.frame.graphMetric a A σ)
          (precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv b) := by
      let he_init : Fin ((orderedBlockQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv (some h)).baseRank) ≃
          Fin (precCols (n := 2 * pf.m) pf.mfr.blockEquiv b).card :=
        finCongr (by simp [orderedBlockQuotient, prependBlockRows, scalarBlockQuotient, hb_eq])
      have hmat : ((orderedBlockQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv (some h)).initial σ) =
          (precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv b).submatrix he_init id := by
        ext i j
        have hi_lt : i.val < (precCols (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm (some h))).card := by
          have := i.isLt; simp [orderedBlockQuotient, prependBlockRows, scalarBlockQuotient] at this; exact this
        rw [FrameQuotient.initial, Matrix.submatrix_apply, Matrix.submatrix_apply]
        dsimp only [orderedBlockQuotient, prependBlockRows, scalarBlockQuotient, Matrix.of_apply, id_eq]
        have hca : Fin.cast (add_assoc _ 0 1) (Fin.castAdd 1 i) =
            Fin.castAdd (0 + 1) ⟨i.val, hi_lt⟩ := Fin.ext rfl
        rw [hca, Fin.addCases_left]
        subst hb_eq
        rfl
      rw [hmat, frameLogGram_reindex_rows]
    have hrows_match :
        frameLogGram ((pf.frame.graphMetric a A σ).submatrix (coldColEquiv pf) (coldColEquiv pf))
          (Matrix.of fun (i : Fin (s + d)) (j : Fin r) =>
            if (⟨i.val, Nat.lt_of_lt_of_le i.isLt hsd⟩ : Fin r) = j then (1 : ℂ) else 0) =
        frameLogGram (pf.frame.graphMetric a A σ)
          ((orderedBlockQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv (some h)).rows σ) := by
      let Q := orderedBlockQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv (some h)
      rw [← frameLogGram_submatrix_cols hG_pos (Q.rows σ) (coldColEquiv pf)]
      set p_card := (precCols (n := 2 * pf.m) pf.mfr.blockEquiv b).card
      have hQ_len : Q.baseRank + Q.rank = p_card + 1 := by
        simp [Q, orderedBlockQuotient, prependBlockRows, scalarBlockQuotient, hb_eq, p_card]
      let e1 : Fin (Q.baseRank + Q.rank) ≃ Fin (p_card + 1) := finCongr hQ_len
      let e_row : Fin (Q.baseRank + Q.rank) ≃ Fin (s + d) :=
        e1.trans
          (finSumFinEquiv.symm.trans
            (((precRowEquiv pf b).sumCongr (Equiv.refl (Fin 1))).trans
              (finSumFinEquiv.trans (finCongr (by rw [hd_eq])))))
      have hmat_eq : (Q.rows σ).submatrix id (coldColEquiv pf) =
          (Matrix.of fun (i : Fin (s + d)) (j : Fin r) =>
            if (⟨i.val, Nat.lt_of_lt_of_le i.isLt hsd⟩ : Fin r) = j then (1 : ℂ) else 0).submatrix e_row id := by
        ext i j
        rw [Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq, id_eq, Matrix.of_apply]
        refine (orderedBlockQuotient_some_rows_apply pf h σ i (coldColEquiv pf j)).trans ?_
        dsimp only [scalarBlockQuotient]
        have hp_eq : (precCols (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm (some h))).card = p_card := by
          simp [p_card, hb_eq]
        by_cases hi : i.val < p_card
        · have hi' : i.val < (precCols (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm (some h))).card := by omega
          have hca : Fin.cast (add_assoc _ 0 1) i = Fin.castAdd (0 + 1) ⟨i.val, hi'⟩ := Fin.ext rfl
          rw [hca, Fin.addCases_left]
          have he_val : (e_row i).val = (precRowEquiv pf b ⟨i.val, hi⟩).val := by
            have h1 : finSumFinEquiv.symm (e1 i) = Sum.inl ⟨i.val, hi⟩ := by
              apply finSumFinEquiv.injective
              rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
              exact Fin.ext rfl
            simp [e_row, h1, finSumFinEquiv_apply_left]
          have hidx_eq : (⟨(e_row i).val, Nat.lt_of_lt_of_le (e_row i).isLt hsd⟩ : Fin r) =
              ⟨(precRowEquiv pf b ⟨i.val, hi⟩).val,
                Nat.lt_of_lt_of_le (precRowEquiv pf b ⟨i.val, hi⟩).isLt hs⟩ := Fin.ext he_val
          rw [hidx_eq]
          have hprec_same : precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm (some h)) ⟨i.val, hi'⟩ (coldColEquiv pf j) =
              precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv b ⟨i.val, hi⟩ (coldColEquiv pf j) := by
            subst hb_eq; rfl
          rw [hprec_same]
          simp only [precRowMat, Matrix.of_apply, precRowEquiv_apply_eq pf b ⟨i.val, hi⟩ j hs]
        · have hi_eq : i.val = p_card := by
            have := i.isLt
            dsimp only [Q, orderedBlockQuotient, prependBlockRows, scalarBlockQuotient] at this
            omega
          have hca : Fin.cast (add_assoc _ 0 1) i =
              Fin.natAdd (precCols (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm (some h))).card ⟨0, Nat.zero_lt_one⟩ :=
            Fin.ext (by change i.val = (precCols (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm (some h))).card + 0; rw [hp_eq, add_zero]; exact hi_eq)
          rw [hca, Fin.addCases_right]
          have he_val : (e_row i).val = s := by
            have h1 : finSumFinEquiv.symm (e1 i) = Sum.inr ⟨0, Nat.zero_lt_one⟩ := by
              apply finSumFinEquiv.injective
              rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
              exact Fin.ext (by change i.val = p_card + 0; omega)
            simp [e_row, h1, finSumFinEquiv_apply_right, s]
          have hpos : (⟨(e_row i).val, Nat.lt_of_lt_of_le (e_row i).isLt hsd⟩ : Fin r) =
              (coldColEquiv pf).symm (Sum.inr h) := by
            apply (coldColEquiv pf).injective
            rw [Equiv.apply_symm_apply]
            have hs_eq : s = frameBlockStart pf (pf.mfr.blockEquiv.symm (some h)) := by rw [← hb_eq]
            convert coldColEquiv_scalar pf h using 1
            congr 1; apply Fin.ext; simp [he_val, hs_eq]
          rw [hpos]
          have hiff : coldColEquiv pf j = Sum.inr h ↔ (coldColEquiv pf).symm (Sum.inr h) = j := by
            constructor
            · intro h1; apply (coldColEquiv pf).injective; rw [Equiv.apply_symm_apply, h1]
            · intro h1; rw [← h1, Equiv.apply_symm_apply]
          simp [hiff]
      rw [hmat_eq, frameLogGram_reindex_rows]
    rw [hinit_match, hprec_eq, hrows_match]

/-- Block index of column `j : Fin (frameRank pf)` under `pf.mfr.blockEquiv`. -/
def frameBlockOfCol (j : Fin (frameRank pf)) : Fin (coldNumBlocks pf) :=
  blockOfCoord pf.mfr.blockEquiv (coldColEquiv pf j)

lemma frameBlockOfCol_start_add (b : Fin (coldNumBlocks pf)) (t : Fin (frameBlockRank pf b)) :
    frameBlockOfCol pf ⟨frameBlockStart pf b + t.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt _) (frameBlockStart_add_rank_le pf b)⟩ = b := by
  unfold frameBlockOfCol
  cases hopt : pf.mfr.blockEquiv b with
  | none =>
    have hb_eq : b = frameSymBlockIdx pf :=
      pf.mfr.blockEquiv.injective (by simp [frameSymBlockIdx, hopt])
    subst hb_eq
    have ht : t.val < 2 * pf.m + 1 := by simpa [frameBlockRank_sym] using t.isLt
    have hsym := coldColEquiv_sym pf ⟨t.val, ht⟩
    have hfin : (⟨frameBlockStart pf (frameSymBlockIdx pf) + t.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt _) (frameBlockStart_add_rank_le pf (frameSymBlockIdx pf))⟩ : Fin (frameRank pf)) =
        ⟨frameBlockStart pf (frameSymBlockIdx pf) + t.val, by
          have hle := frameBlockStart_add_rank_le pf (frameSymBlockIdx pf)
          have hr := frameBlockRank_sym pf; omega⟩ := Fin.ext rfl
    rw [hfin, hsym]
    simp [blockOfCoord, frameSymBlockIdx]
  | some h =>
    have hb_eq : b = pf.mfr.blockEquiv.symm (some h) :=
      pf.mfr.blockEquiv.injective (by simp [hopt])
    subst hb_eq
    have ht0 : t.val = 0 := by have := t.isLt; simp [frameBlockRank_scalar] at this; omega
    have hfin : (⟨frameBlockStart pf (pf.mfr.blockEquiv.symm (some h)) + t.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt _) (frameBlockStart_add_rank_le pf (pf.mfr.blockEquiv.symm (some h)))⟩ : Fin (frameRank pf)) =
        ⟨frameBlockStart pf (pf.mfr.blockEquiv.symm (some h)), by
          have hle := frameBlockStart_add_rank_le pf (pf.mfr.blockEquiv.symm (some h))
          have hr := frameBlockRank_scalar pf h; omega⟩ := Fin.ext (by simp [ht0])
    rw [hfin, coldColEquiv_scalar pf h]
    simp [blockOfCoord]

/-- Equivalence partitioning `Fin (frameRank pf)` into `(b : Fin (coldNumBlocks pf)) × Fin (frameBlockRank pf b)`. -/
def frameColBlockEquiv : (Σ b : Fin (coldNumBlocks pf), Fin (frameBlockRank pf b)) ≃ Fin (frameRank pf) where
  toFun p := ⟨frameBlockStart pf p.1 + p.2.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left p.2.isLt _) (frameBlockStart_add_rank_le pf p.1)⟩
  invFun j :=
    let b := frameBlockOfCol pf j
    ⟨b, ⟨j.val - frameBlockStart pf b, by
      cases hcj : coldColEquiv pf j with
      | inl k_idx =>
        have hb : b = frameSymBlockIdx pf := by simp [b, frameBlockOfCol, hcj, blockOfCoord, frameSymBlockIdx]
        have hj : j = (coldColEquiv pf).symm (Sum.inl k_idx) := (coldColEquiv pf).injective (by simp [hcj])
        subst hj
        simp only [hb, frameBlockRank_sym, coldColEquiv, Equiv.coe_fn_symm_mk, frameColPos,
          frameBlockStart, le_refl, ↓reduceIte]
        have := k_idx.rev.isLt; omega
      | inr h =>
        have hb : b = pf.mfr.blockEquiv.symm (some h) := by simp [b, frameBlockOfCol, hcj, blockOfCoord]
        have hj : j = (coldColEquiv pf).symm (Sum.inr h) := (coldColEquiv pf).injective (by simp [hcj])
        subst hj
        simp only [hb, frameBlockRank_scalar, coldColEquiv, Equiv.coe_fn_symm_mk, frameColPos]
        omega⟩⟩
  left_inv p := by
    obtain ⟨b, t⟩ := p
    set j : Fin (frameRank pf) := ⟨frameBlockStart pf b + t.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt _) (frameBlockStart_add_rank_le pf b)⟩
    have hbl : frameBlockOfCol pf j = b := frameBlockOfCol_start_add pf b t
    refine Sigma.ext hbl ?_
    refine (Fin.heq_ext_iff (congrArg (frameBlockRank pf) hbl)).mpr ?_
    change j.val - frameBlockStart pf (frameBlockOfCol pf j) = t.val
    rw [hbl]
    dsimp only [j]
    omega
  right_inv j := by
    apply Fin.ext
    dsimp only
    cases hcj : coldColEquiv pf j with
    | inl k_idx =>
      have hb : frameBlockOfCol pf j = frameSymBlockIdx pf := by
        simp [frameBlockOfCol, hcj, blockOfCoord, frameSymBlockIdx]
      have hj : j = (coldColEquiv pf).symm (Sum.inl k_idx) := (coldColEquiv pf).injective (by simp [hcj])
      rw [hb, hj]
      simp only [coldColEquiv, Equiv.coe_fn_symm_mk, frameColPos, frameBlockStart, le_refl, ↓reduceIte]
      omega
    | inr h =>
      have hb : frameBlockOfCol pf j = pf.mfr.blockEquiv.symm (some h) := by
        simp [frameBlockOfCol, hcj, blockOfCoord]
      have hj : j = (coldColEquiv pf).symm (Sum.inr h) := (coldColEquiv pf).injective (by simp [hcj])
      rw [hb, hj]
      simp only [coldColEquiv, Equiv.coe_fn_symm_mk, frameColPos]
      omega

/-- **Exact `eq:Dprice` Predictor Identity on `PresentedFrame`:**
shifting block `b` by `-pf.X.delta (pf.mfr.blockEquiv b)` changes `predictor M_id` by
`-(bL / e) * ∑ i, pf.X.R_pkt i - ∑ h, pf.X.delta h * (e * pf.frame.blockVolume a A h)`. -/
theorem predictor_diff_frame17_price {k_p : ℕ}
    (eP : Fin k_p ≃ pf.pres.ιP)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    (L_pkt : Matrix (Fin k_p) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
    (hL_pkt : ∀ i j, (L_pkt i j : EM spec.base pf.M) =
      (a (eP i) : EM spec.base pf.M) * pf.frame.rows (eP i) (coldColEquiv pf j))
    (bL : ℝ) (U : Fin (k_p + frameRank pf + frameRank pf) → ℝ) (h₀ : Fin (frameRank pf) → ℝ) :
    let r := frameRank pf
    let k_tot := k_p + r + r
    let L_tot := augmentedPacketMatrix L_pkt (A.submatrix (coldColEquiv pf) (coldColEquiv pf))
    let B_tot := augmentedWeights (r := r) (fun i => pf.X.B_pkt (eP i))
    let M_id : Matrix (Fin (k_tot + r)) (Fin (k_tot + r)) (𝓞 (EM spec.base pf.M)) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-L_tot) 0 1)
    let δ : Fin r → ℝ := fun j => pf.X.delta (pf.mfr.blockEquiv (frameBlockOfCol pf j))
    let h_base : Fin (k_tot + r) → ℝ := Fin.addCases (motive := fun _ => ℝ) U h₀
    let h_shift : Fin (k_tot + r) → ℝ := Fin.addCases (motive := fun _ => ℝ) U (fun j => h₀ j - δ j)
    predictor M_id (scaleX (EM spec.base pf.M) B_tot) bL h_shift -
        predictor M_id (scaleX (EM spec.base pf.M) B_tot) bL h_base =
      -(bL / (Fintype.card pf.F_data.G : ℝ)) * (∑ i : pf.pres.ιP, pf.X.R_pkt i) -
        ∑ h : Option pf.pres.ιH,
          pf.X.delta h * ((Fintype.card pf.F_data.G : ℝ) * pf.frame.blockVolume a A h) := by
  intro r k_tot L_tot B_tot M_id δ h_base h_shift
  rw [predictor_diff_price_eq M_id (scaleX (EM spec.base pf.M) B_tot) bL U h₀ δ]
  rw [← Equiv.sum_comp (frameColBlockEquiv pf), Fintype.sum_sigma]
  have hblock : ∀ b : Fin (coldNumBlocks pf),
      (∑ t : Fin (frameBlockRank pf b),
        δ (frameColBlockEquiv pf ⟨b, t⟩) *
          (bL + gammaJ M_id (scaleX (EM spec.base pf.M) B_tot) (Fin.natAdd k_tot (frameColBlockEquiv pf ⟨b, t⟩)))) =
      pf.X.delta (pf.mfr.blockEquiv b) *
        ((frameBlockRank pf b : ℝ) * bL +
          (Fintype.card pf.F_data.G : ℝ) * pf.frame.blockVolume a A (pf.mfr.blockEquiv b)) := fun b => by
    have hδ : ∀ t : Fin (frameBlockRank pf b),
        δ (frameColBlockEquiv pf ⟨b, t⟩) = pf.X.delta (pf.mfr.blockEquiv b) := fun t => by
      dsimp only [δ, frameColBlockEquiv, Equiv.coe_fn_mk]
      rw [frameBlockOfCol_start_add pf b t]
    simp_rw [hδ, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    congr 2
    exact sum_gammaJ_frameBlock_eq_blockVolume pf eP a A L_pkt hL_pkt b
  simp_rw [hblock]
  have hsum_split :
      (∑ b : Fin (coldNumBlocks pf), pf.X.delta (pf.mfr.blockEquiv b) *
        ((frameBlockRank pf b : ℝ) * bL +
          (Fintype.card pf.F_data.G : ℝ) * pf.frame.blockVolume a A (pf.mfr.blockEquiv b))) =
      bL * (∑ h : Option pf.pres.ιH, SymTransferInputs.rank (2 * pf.m) h * pf.X.delta h) +
      ∑ h : Option pf.pres.ιH,
        pf.X.delta h * ((Fintype.card pf.F_data.G : ℝ) * pf.frame.blockVolume a A h) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum, ← Equiv.sum_comp pf.mfr.blockEquiv]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [frameBlockRank_cast pf b]; ring
    · exact Equiv.sum_comp pf.mfr.blockEquiv
        (fun h => pf.X.delta h * ((Fintype.card pf.F_data.G : ℝ) * pf.frame.blockVolume a A h))
  rw [hsum_split]
  have hmass := pf.frame.mass
  have he_ne : (Fintype.card pf.F_data.G : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(1 : pf.F_data.G)⟩).ne'
  have hdiv : ∑ h : Option pf.pres.ιH, SymTransferInputs.rank (2 * pf.m) h * pf.X.delta h =
      (∑ i : pf.pres.ιP, pf.X.R_pkt i) / (Fintype.card pf.F_data.G : ℝ) := by
    rw [← hmass, mul_div_cancel_left₀ _ he_ne]
  rw [hdiv]
  ring

/-- **Block-sum invariance of `gammaJ` under `frameFlagMat pf v`:**
on every block `b : Fin (coldNumBlocks pf)`, the unweighted sum of `gammaJ` over block `b`
for `M_flag_v` equals the unweighted sum for `M_id`. -/
theorem sum_gammaJ_frameFlag_block_eq {k_p : ℕ}
    (eP : Fin k_p ≃ pf.pres.ιP)
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    (L_pkt : Matrix (Fin k_p) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
    (v : FinPlace (EM spec.base pf.M)) (b : Fin (coldNumBlocks pf)) :
    let r := frameRank pf
    let k_tot := k_p + r + r
    let L_tot := augmentedPacketMatrix L_pkt (A.submatrix (coldColEquiv pf) (coldColEquiv pf))
    let B_tot := augmentedWeights (r := r) (fun i => pf.X.B_pkt (eP i))
    let M_id : Matrix (Fin (k_tot + r)) (Fin (k_tot + r)) (𝓞 (EM spec.base pf.M)) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-L_tot) 0 1)
    let M_flag : Matrix (Fin (k_tot + r)) (Fin (k_tot + r)) (𝓞 (EM spec.base pf.M)) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks 1 (-L_tot) 0 (frameFlagMat pf v))
    ∑ j : Fin (frameBlockRank pf b),
        gammaJ M_flag (scaleX (EM spec.base pf.M) B_tot)
          (Fin.natAdd k_tot ⟨frameBlockStart pf b + j.val,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (frameBlockStart_add_rank_le pf b)⟩) =
      ∑ j : Fin (frameBlockRank pf b),
        gammaJ M_id (scaleX (EM spec.base pf.M) B_tot)
          (Fin.natAdd k_tot ⟨frameBlockStart pf b + j.val,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (frameBlockStart_add_rank_le pf b)⟩) := by
  intro r k_tot L_tot B_tot M_id M_flag
  have hflag_det : (frameFlagMat pf v).det ≠ 0 := by rw [frameFlagMat_det pf v]; exact one_ne_zero
  have h1 := sum_gammaJ_diffForm_interval_eq_logVolume (frameBlockStart_add_rank_le pf b)
    L_tot (frameFlagMat pf v) hflag_det B_tot
  have h2 := sum_gammaJ_diffForm_interval_eq_logVolume (frameBlockStart_add_rank_le pf b)
    L_tot (1 : Matrix (Fin r) (Fin r) (𝓞 (EM spec.base pf.M))) (by simp) B_tot
  dsimp only at h1 h2
  rw [h1, h2]
  have hns_start : frameBlockStart pf b ≤ frameBlockStart pf (frameSymBlockIdx pf) ∨
      frameBlockStart pf (frameSymBlockIdx pf) + (2 * pf.m + 1) ≤ frameBlockStart pf b := by
    unfold frameBlockStart
    by_cases hle : b.val ≤ (frameSymBlockIdx pf).val
    · left; simp [hle]
    · right; simp [hle]; omega
  have hns_end : frameBlockStart pf b + frameBlockRank pf b ≤ frameBlockStart pf (frameSymBlockIdx pf) ∨
      frameBlockStart pf (frameSymBlockIdx pf) + (2 * pf.m + 1) ≤ frameBlockStart pf b + frameBlockRank pf b := by
    unfold frameBlockStart frameBlockRank
    by_cases hlt : b.val < (frameSymBlockIdx pf).val
    · left
      have hne : b ≠ frameSymBlockIdx pf := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      cases hopt : pf.mfr.blockEquiv b with
      | none => exact absurd (pf.mfr.blockEquiv.injective (by simp [frameSymBlockIdx, hopt])) hne
      | some _ => simp [hlt.le]; omega
    · right
      by_cases heq : b = frameSymBlockIdx pf
      · subst heq; simp [frameSymBlockIdx]
      · have hgt : (frameSymBlockIdx pf).val < b.val :=
          lt_of_le_of_ne (not_lt.mp hlt) (fun h => heq (Fin.ext h.symm))
        simp [not_le.mpr hgt]; omega
  refine Finset.sum_congr rfl fun σ _ => ?_
  let Gσ : Matrix (Fin r) (Fin r) ℂ :=
    1 + (Matrix.diagonal (fun i : Fin k_tot => ((Real.exp (B_tot i / Module.finrank ℚ (EM spec.base pf.M)))⁻¹ : ℂ)) *
          L_tot.map fun x => σ (x : EM spec.base pf.M))ᴴ *
        (Matrix.diagonal (fun i : Fin k_tot => ((Real.exp (B_tot i / Module.finrank ℚ (EM spec.base pf.M)))⁻¹ : ℂ)) *
          L_tot.map fun x => σ (x : EM spec.base pf.M))
  have he1 := frameLogGram_flag_prefix_eq_id_prefix pf v σ Gσ (frameBlockStart_add_rank_le pf b) hns_end
  have he2 := frameLogGram_flag_prefix_eq_id_prefix pf v σ Gσ
    (Nat.le_trans (Nat.le_add_right _ _) (frameBlockStart_add_rank_le pf b)) hns_start
  dsimp only [Gσ] at he1 he2
  rw [he1, he2]

/-- **Exact Row-Wise Flag Log-Volume Identity:**
for every `v : ↥pf.V_set` and every `r_idx : Fin (2 * pf.m + 1)`, row `s₀ + r_idx` of `M_flag_v`
has `gammaJ = e * (pf.frame.flag (v, r_idx.rev)).logVolume (pf.frame.graphMetric a A)`! -/
theorem gammaJ_frameFlag_sym_eq {k_p : ℕ}
    (eP : Fin k_p ≃ pf.pres.ιP)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    (L_pkt : Matrix (Fin k_p) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
    (hL_pkt : ∀ i j, (L_pkt i j : EM spec.base pf.M) =
      (a (eP i) : EM spec.base pf.M) * pf.frame.rows (eP i) (coldColEquiv pf j))
    (v : ↥pf.V_set) (r_idx : Fin (2 * pf.m + 1)) :
    let r := frameRank pf
    let k_tot := k_p + r + r
    let L_tot := augmentedPacketMatrix L_pkt (A.submatrix (coldColEquiv pf) (coldColEquiv pf))
    let B_tot := augmentedWeights (r := r) (fun i => pf.X.B_pkt (eP i))
    let M_flag : Matrix (Fin (k_tot + r)) (Fin (k_tot + r)) (𝓞 (EM spec.base pf.M)) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks 1 (-L_tot) 0 (frameFlagMat pf v.1))
    let s₀ := frameBlockStart pf (frameSymBlockIdx pf)
    gammaJ M_flag (scaleX (EM spec.base pf.M) B_tot)
        (Fin.natAdd k_tot ⟨s₀ + r_idx.val, by
          have hle := frameBlockStart_add_rank_le pf (frameSymBlockIdx pf)
          have hr := frameBlockRank_sym pf; have := r_idx.isLt; omega⟩) =
      (Fintype.card pf.F_data.G : ℝ) *
        (pf.frame.flag (v, r_idx.rev)).logVolume (pf.frame.graphMetric a A) := by
  intro r k_tot L_tot B_tot M_flag s₀
  have hflag_det : (frameFlagMat pf v.1).det ≠ 0 := by rw [frameFlagMat_det pf v.1]; exact one_ne_zero
  have hm1 : (s₀ + r_idx.val) + 1 ≤ r := by
    have hle := frameBlockStart_add_rank_le pf (frameSymBlockIdx pf)
    have hr := frameBlockRank_sym pf; have := r_idx.isLt; omega
  have h1 := sum_gammaJ_diffForm_interval_eq_logVolume hm1 L_tot (frameFlagMat pf v.1) hflag_det B_tot
  dsimp only at h1
  simp only [Fin.sum_univ_one, Fin.val_zero, add_zero] at h1
  rw [h1]
  have hcard : (Fintype.card (EM spec.base pf.M →+* ℂ) : ℝ) = (Fintype.card pf.F_data.G : ℝ) := by
    exact_mod_cast card_embeddings_EM_eq_card_G pf
  have hcard_ne : (Fintype.card pf.F_data.G : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(1 : pf.F_data.G)⟩).ne'
  unfold FrameQuotient.logVolume
  rw [hcard, mul_div_cancel₀ _ hcard_ne]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hG_eq :
      (1 : Matrix (Fin r) (Fin r) ℂ) +
        (Matrix.diagonal (fun i : Fin k_tot => ((Real.exp (B_tot i / Module.finrank ℚ (EM spec.base pf.M)))⁻¹ : ℂ)) *
          L_tot.map fun x => σ (x : EM spec.base pf.M))ᴴ *
        (Matrix.diagonal (fun i : Fin k_tot => ((Real.exp (B_tot i / Module.finrank ℚ (EM spec.base pf.M)))⁻¹ : ℂ)) *
          L_tot.map fun x => σ (x : EM spec.base pf.M)) =
      (pf.frame.graphMetric a A σ).submatrix (coldColEquiv pf) (coldColEquiv pf) := by
    have haug := augmented_graph_matrix_eq_frameGraphMatrix
      (fun i j => pf.frame.rows (eP i) (coldColEquiv pf j))
      (fun i => a (eP i)) L_pkt hL_pkt
      (A.submatrix (coldColEquiv pf) (coldColEquiv pf))
      (fun i => pf.X.B_pkt (eP i)) σ
    dsimp only at haug
    rw [haug, finrank_EM_eq_card_G pf]
    exact frameGraphMatrix_submatrix_equiv σ (fun i => pf.X.B_pkt i / (Fintype.card pf.F_data.G : ℝ))
      pf.frame.rows a A eP (coldColEquiv pf)
  have hG_pos : (pf.frame.graphMetric a A σ).PosDef :=
    frameGraphMatrix_posDef σ _ pf.frame.rows a A
  rw [hG_eq, pf.hframe_flag (v, r_idx.rev)]
  -- Unified prefix-matching lemma for `d = r_idx.val` and `d = r_idx.val + 1`!
  have hpref_match : ∀ (d : ℕ) (hd : d ≤ 2 * pf.m + 1),
      let hd_r : s₀ + d ≤ r := by
        have hle := frameBlockStart_add_rank_le pf (frameSymBlockIdx pf)
        have hr := frameBlockRank_sym pf; omega
      let F_flag_d : Matrix (Fin (s₀ + d)) (Fin r) ℂ :=
        Matrix.of fun i j => σ (frameFlagMat pf v.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd_r⟩ j : EM spec.base pf.M)
      let P_ord_d : Matrix (Fin ((precCols (n := 2 * pf.m) pf.mfr.blockEquiv (frameSymBlockIdx pf)).card + d))
          (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) ℂ :=
        Matrix.of fun i j =>
          Fin.addCases (motive := fun _ => ℂ)
            (fun i₁ => precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv (frameSymBlockIdx pf) i₁ j)
            (fun i₂ => padLeftRows (2 * pf.m) pf.pres.ιH
              (symPowPrefix (2 * pf.m) d hd ((flagMatEM spec pf.M v.1).map σ)) i₂ j)
            i
      frameLogGram ((pf.frame.graphMetric a A σ).submatrix (coldColEquiv pf) (coldColEquiv pf)) F_flag_d =
        frameLogGram (pf.frame.graphMetric a A σ) P_ord_d := by
    intro d hd hd_r F_flag_d P_ord_d
    rw [← frameLogGram_submatrix_cols hG_pos P_ord_d (coldColEquiv pf)]
    have hs₀ : s₀ ≤ r := Nat.le_trans (Nat.le_add_right _ _) (frameBlockStart_add_rank_le pf (frameSymBlockIdx pf))
    let e_row : Fin ((precCols (n := 2 * pf.m) pf.mfr.blockEquiv (frameSymBlockIdx pf)).card + d) ≃ Fin (s₀ + d) :=
      finSumFinEquiv.symm.trans
        (((precRowEquiv pf (frameSymBlockIdx pf)).sumCongr (Equiv.refl (Fin d))).trans finSumFinEquiv)
    have hmat_eq : P_ord_d.submatrix id (coldColEquiv pf) = F_flag_d.submatrix e_row id := by
      ext i j
      dsimp only [P_ord_d, F_flag_d]
      simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq]
      by_cases hi : i.val < (precCols (n := 2 * pf.m) pf.mfr.blockEquiv (frameSymBlockIdx pf)).card
      · have hca : i = Fin.castAdd d ⟨i.val, hi⟩ := Fin.ext rfl
        rw [hca, Fin.addCases_left]
        have he_val : (e_row (Fin.castAdd d ⟨i.val, hi⟩)).val = (precRowEquiv pf (frameSymBlockIdx pf) ⟨i.val, hi⟩).val := by
          have h1 : finSumFinEquiv.symm (Fin.castAdd d ⟨i.val, hi⟩) = Sum.inl ⟨i.val, hi⟩ := by
            apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
          dsimp only [e_row, Equiv.trans_apply]
          rw [h1]
          simp [finSumFinEquiv_apply_left]
        set p : Fin r := ⟨(e_row (Fin.castAdd d ⟨i.val, hi⟩)).val,
          Nat.lt_of_lt_of_le (e_row (Fin.castAdd d ⟨i.val, hi⟩)).isLt hd_r⟩
        have hp_lt : p.val < s₀ := by
          change (e_row (Fin.castAdd d ⟨i.val, hi⟩)).val < s₀
          rw [he_val]; exact (precRowEquiv pf (frameSymBlockIdx pf) ⟨i.val, hi⟩).isLt
        have hp_not : ∀ k_idx, coldColEquiv pf p ≠ Sum.inl k_idx := fun k_idx hk => by
          have hbl := (blockOfCoord_coldColEquiv_lt_iff pf (frameSymBlockIdx pf) p).mpr hp_lt
          rw [hk] at hbl
          exact lt_irrefl _ hbl
        rw [frameFlagMat_other_row pf v.1 hp_not j]
        have hp_eq : p = ⟨(precRowEquiv pf (frameSymBlockIdx pf) ⟨i.val, hi⟩).val,
            Nat.lt_of_lt_of_le (precRowEquiv pf (frameSymBlockIdx pf) ⟨i.val, hi⟩).isLt hs₀⟩ :=
          Fin.ext he_val
        have hiff : coldColEquiv pf j =
            ((precCols (n := 2 * pf.m) pf.mfr.blockEquiv (frameSymBlockIdx pf)).equivFin.symm ⟨i.val, hi⟩).1 ↔
            p = j := by
          rw [hp_eq]
          exact precRowEquiv_apply_eq pf (frameSymBlockIdx pf) ⟨i.val, hi⟩ j hs₀
        dsimp only [precRowMat, Matrix.of_apply]
        by_cases hcond : p = j
        · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]; simp
        · rw [ite_eq_right (fun h => hcond (hiff.mp h)), ite_eq_right hcond]; simp
      · set t : Fin d := ⟨i.val - (precCols (n := 2 * pf.m) pf.mfr.blockEquiv (frameSymBlockIdx pf)).card, by
          have := i.isLt; omega⟩
        have hca : i = Fin.natAdd (precCols (n := 2 * pf.m) pf.mfr.blockEquiv (frameSymBlockIdx pf)).card t :=
          Fin.ext (by simp [t]; omega)
        rw [hca, Fin.addCases_right]
        have he_val : (e_row (Fin.natAdd _ t)).val = s₀ + t.val := by
          have h1 : finSumFinEquiv.symm (Fin.natAdd (precCols (n := 2 * pf.m) pf.mfr.blockEquiv (frameSymBlockIdx pf)).card t) =
              Sum.inr t := by
            apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
          dsimp only [e_row, Equiv.trans_apply]
          rw [h1]
          simp [finSumFinEquiv_apply_right, s₀]
        have ht_lt : t.val < 2 * pf.m + 1 := Nat.lt_of_lt_of_le t.isLt hd
        set rowIdx : Fin r := ⟨(e_row (Fin.natAdd _ t)).val, Nat.lt_of_lt_of_le (e_row (Fin.natAdd _ t)).isLt hd_r⟩
        have hrow_eq : coldColEquiv pf rowIdx = Sum.inl (⟨t.val, ht_lt⟩ : Fin (2 * pf.m + 1)).rev := by
          have hsym := coldColEquiv_sym pf ⟨t.val, ht_lt⟩
          convert hsym using 1
          congr 1; apply Fin.ext; exact he_val
        dsimp only [padLeftRows, frameFlagMat, Matrix.of_apply]
        rw [hrow_eq]
        cases hcj : coldColEquiv pf j with
        | inr hj => simp
        | inl l =>
          dsimp only
          rw [Fin.rev_rev, symFlagMatrixInt_flagMat2Int_coe pf v.1 ⟨t.val, ht_lt⟩ l.rev, Fin.rev_rev]
          simp only [symPowPrefix, Matrix.of_apply]
          have hmap := congrFun (congrFun (symPowMat_map σ (2 * pf.m) (flagMatEM spec pf.M v.1))
            (⟨t.val, ht_lt⟩ : Fin (2 * pf.m + 1)).rev) l
          simp only [Matrix.map_apply] at hmap
          rw [hmap]
          have hidx : (⟨2 * pf.m - t.val, by omega⟩ : Fin (2 * pf.m + 1)) = (⟨t.val, ht_lt⟩ : Fin (2 * pf.m + 1)).rev := by
            apply Fin.ext; simp only [Fin.val_rev]; omega
          rw [hidx]
    rw [hmat_eq, frameLogGram_reindex_rows]
  -- Apply `hpref_match` at `d = r_idx.val + 1` (rows) and `d = r_idx.val` (initial)!
  have hrev_sub : 2 * pf.m - r_idx.rev.val = r_idx.val := by
    have := r_idx.isLt; simp only [Fin.val_rev]; omega
  have hrows_eq :
      frameLogGram ((pf.frame.graphMetric a A σ).submatrix (coldColEquiv pf) (coldColEquiv pf))
        (Matrix.of fun (i : Fin (s₀ + r_idx.val + 1)) (j : Fin r) =>
          σ (frameFlagMat pf v.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm1⟩ j : EM spec.base pf.M)) =
      frameLogGram (pf.frame.graphMetric a A σ)
        ((orderedSymFlagQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv
          (flagMatEM spec pf.M v.1) (flagMatEM_det spec pf.M v.1) r_idx.rev).rows σ) := by
    have hassoc_mat :
        (Matrix.of fun (i : Fin (s₀ + r_idx.val + 1)) (j : Fin r) =>
          σ (frameFlagMat pf v.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm1⟩ j : EM spec.base pf.M)) =
        (Matrix.of fun (i : Fin (s₀ + (r_idx.val + 1))) (j : Fin r) =>
          σ (frameFlagMat pf v.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ j : EM spec.base pf.M)).submatrix
          (finCongr (add_assoc s₀ r_idx.val 1)) id := by
      ext i j; simp [Matrix.submatrix_apply, Matrix.of_apply]
    rw [hassoc_mat, frameLogGram_reindex_rows]
    have hpm := hpref_match (r_idx.val + 1) (by omega)
    dsimp only at hpm
    rw [hpm]
    let Q := orderedSymFlagQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv
      (flagMatEM spec pf.M v.1) (flagMatEM_det spec pf.M v.1) r_idx.rev
    let eQ : Fin (Q.baseRank + Q.rank) ≃
        Fin ((precCols (n := 2 * pf.m) pf.mfr.blockEquiv (frameSymBlockIdx pf)).card + (r_idx.val + 1)) :=
      finCongr (by dsimp only [Q, orderedSymFlagQuotient, prependBlockRows, symFlagQuotient, frameSymBlockIdx]; omega)
    have hmat : Q.rows σ = (Matrix.of fun i j =>
        Fin.addCases (motive := fun _ => ℂ)
          (fun i₁ => precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv (frameSymBlockIdx pf) i₁ j)
          (fun i₂ => padLeftRows (2 * pf.m) pf.pres.ιH
            (symPowPrefix (2 * pf.m) (r_idx.val + 1) (by omega) ((flagMatEM spec pf.M v.1).map σ)) i₂ j) i).submatrix eQ id := by
      ext i j
      rw [Matrix.submatrix_apply, id_eq, Matrix.of_apply]
      refine (orderedSymFlagQuotient_rows_apply pf v.1 r_idx.rev σ i j).trans ?_
      refine addCases_congr_val _ _ _ _ _ rfl fun t h1 h2 => ?_
      cases j <;> simp [padLeftRows, symPowPrefix]
    rw [hmat, frameLogGram_reindex_rows]
  have hinit_eq :
      frameLogGram ((pf.frame.graphMetric a A σ).submatrix (coldColEquiv pf) (coldColEquiv pf))
        (Matrix.of fun (i : Fin (s₀ + r_idx.val)) (j : Fin r) =>
          σ (frameFlagMat pf v.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_add_right _ _) hm1)⟩ j : EM spec.base pf.M)) =
      frameLogGram (pf.frame.graphMetric a A σ)
        ((orderedSymFlagQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv
          (flagMatEM spec pf.M v.1) (flagMatEM_det spec pf.M v.1) r_idx.rev).initial σ) := by
    have hpm := hpref_match r_idx.val (by omega)
    dsimp only at hpm
    rw [hpm]
    let Q := orderedSymFlagQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv
      (flagMatEM spec pf.M v.1) (flagMatEM_det spec pf.M v.1) r_idx.rev
    let eQ : Fin Q.baseRank ≃
        Fin ((precCols (n := 2 * pf.m) pf.mfr.blockEquiv (frameSymBlockIdx pf)).card + r_idx.val) :=
      finCongr (by dsimp only [Q, orderedSymFlagQuotient, prependBlockRows, symFlagQuotient, frameSymBlockIdx]; omega)
    have hmat : Q.initial σ = (Matrix.of fun i j =>
        Fin.addCases (motive := fun _ => ℂ)
          (fun i₁ => precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv (frameSymBlockIdx pf) i₁ j)
          (fun i₂ => padLeftRows (2 * pf.m) pf.pres.ιH
            (symPowPrefix (2 * pf.m) r_idx.val (by omega) ((flagMatEM spec pf.M v.1).map σ)) i₂ j) i).submatrix eQ id := by
      ext i j
      rw [Matrix.submatrix_apply, id_eq, Matrix.of_apply]
      refine (orderedSymFlagQuotient_initial_apply pf v.1 r_idx.rev σ i j).trans ?_
      refine addCases_congr_val _ _ _ _ _ rfl fun t h1 h2 => ?_
      cases j <;> simp [padLeftRows, symPowPrefix]
    rw [hmat, frameLogGram_reindex_rows]
  rw [hrows_eq, hinit_eq]

/-- Flag weight vector `frameFlagWeight pf v : Fin (frameRank pf) → ℝ`:
on the symmetric block `s₀ + r_idx`, takes decreasing value `pf.X.w_v v * ((r_idx.rev.val : ℝ) - pf.m)`;
on all scalar blocks, `0`. Sums to `0` on `Fin (frameRank pf)`. -/
def frameFlagWeight (v : ↥pf.V_set) (j : Fin (frameRank pf)) : ℝ :=
  match coldColEquiv pf j with
  | Sum.inl k_idx => pf.X.w_v v * ((k_idx.val : ℝ) - (pf.m : ℝ))
  | Sum.inr _ => 0

lemma frameFlagWeight_sym (v : ↥pf.V_set) (r_idx : Fin (2 * pf.m + 1)) :
    frameFlagWeight pf v ⟨frameBlockStart pf (frameSymBlockIdx pf) + r_idx.val, by
      have hle := frameBlockStart_add_rank_le pf (frameSymBlockIdx pf)
      have hr := frameBlockRank_sym pf; have := r_idx.isLt; omega⟩ =
    pf.X.w_v v * ((r_idx.rev.val : ℝ) - (pf.m : ℝ)) := by
  unfold frameFlagWeight
  rw [coldColEquiv_sym pf r_idx]

lemma frameFlagWeight_sum_zero (v : ↥pf.V_set) :
    ∑ j : Fin (frameRank pf), frameFlagWeight pf v j = 0 := by
  rw [← Equiv.sum_comp (coldColEquiv pf).symm]
  simp only [frameFlagWeight, Equiv.apply_symm_apply, Fintype.sum_sum_type,
    Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  have hzero : ∑ k_idx : Fin (2 * pf.m + 1), ((k_idx.val : ℝ) - (pf.m : ℝ)) = 0 := by
    have h := sum_centered_eq_zero (2 * pf.m)
    have hdiv : ∀ k_idx : Fin (2 * pf.m + 1),
        ((k_idx.val : ℝ) - (pf.m : ℝ)) =
          (1 / 2 : ℝ) * (2 * (k_idx.val : ℝ) - ((2 * pf.m : ℕ) : ℝ)) := fun k_idx => by
      push_cast; ring
    simp_rw [hdiv, ← Finset.mul_sum, h, mul_zero]
  rw [hzero, mul_zero]

/-- **Exact Single-Place `eq:D5cold` Predictor Difference:**
for any place `v : ↥pf.V_set` and any block-constant depth profile `t_block : Fin (coldNumBlocks pf) → ℝ`,
`predictor M_flag_v - predictor M_id = e * ∑ k_idx, pf.X.w_v v * (k_idx - m) * (pf.frame.flag (v, k_idx)).logVolume (graphMetric a A)`! -/
theorem predictor_diff_frame17_flag {k_p : ℕ}
    (eP : Fin k_p ≃ pf.pres.ιP)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    (L_pkt : Matrix (Fin k_p) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
    (hL_pkt : ∀ i j, (L_pkt i j : EM spec.base pf.M) =
      (a (eP i) : EM spec.base pf.M) * pf.frame.rows (eP i) (coldColEquiv pf j))
    (bL : ℝ) (U : Fin (k_p + frameRank pf + frameRank pf) → ℝ)
    (t_block : Fin (coldNumBlocks pf) → ℝ) (v : ↥pf.V_set) :
    let r := frameRank pf
    let k_tot := k_p + r + r
    let L_tot := augmentedPacketMatrix L_pkt (A.submatrix (coldColEquiv pf) (coldColEquiv pf))
    let B_tot := augmentedWeights (r := r) (fun i => pf.X.B_pkt (eP i))
    let M_id : Matrix (Fin (k_tot + r)) (Fin (k_tot + r)) (𝓞 (EM spec.base pf.M)) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-L_tot) 0 1)
    let M_flag : Matrix (Fin (k_tot + r)) (Fin (k_tot + r)) (𝓞 (EM spec.base pf.M)) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks 1 (-L_tot) 0 (frameFlagMat pf v.1))
    let t : Fin r → ℝ := fun j => t_block (frameBlockOfCol pf j)
    let w : Fin r → ℝ := frameFlagWeight pf v
    let h_id : Fin (k_tot + r) → ℝ := Fin.addCases (motive := fun _ => ℝ) U t
    let h_flag : Fin (k_tot + r) → ℝ := Fin.addCases (motive := fun _ => ℝ) U (fun j => t j + w j)
    predictor M_flag (scaleX (EM spec.base pf.M) B_tot) bL h_flag -
        predictor M_id (scaleX (EM spec.base pf.M) B_tot) bL h_id =
      (Fintype.card pf.F_data.G : ℝ) *
        ∑ k_idx : Fin (2 * pf.m + 1),
          (pf.X.w_v v * ((k_idx.val : ℝ) - (pf.m : ℝ))) *
            (pf.frame.flag (v, k_idx)).logVolume (pf.frame.graphMetric a A) := by
  intro r k_tot L_tot B_tot M_id M_flag t w h_id h_flag
  rw [predictor_diff_flag_eq L_tot (frameFlagMat pf v.1) B_tot bL U t w (frameFlagWeight_sum_zero pf v)]
  -- Split `∑ j, (t j + w j) * gamma_flag = ∑ j, t j * gamma_flag + ∑ j, w j * gamma_flag`,
  -- and cancel `∑ j, t j * gamma_flag = ∑ j, t j * gamma_id` block-by-block!
  have ht_cancel :
      (∑ j : Fin r, t j * gammaJ M_flag (scaleX (EM spec.base pf.M) B_tot) (Fin.natAdd k_tot j)) =
      ∑ j : Fin r, t j * gammaJ M_id (scaleX (EM spec.base pf.M) B_tot) (Fin.natAdd k_tot j) := by
    rw [← Equiv.sum_comp (frameColBlockEquiv pf), Fintype.sum_sigma,
      ← Equiv.sum_comp (frameColBlockEquiv pf), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun b _ => ?_
    have ht_const : ∀ idx : Fin (frameBlockRank pf b),
        t (frameColBlockEquiv pf ⟨b, idx⟩) = t_block b := fun idx => by
      dsimp only [t, frameColBlockEquiv, Equiv.coe_fn_mk]
      rw [frameBlockOfCol_start_add pf b idx]
    simp_rw [ht_const, ← Finset.mul_sum]
    exact congrArg (t_block b * ·) (sum_gammaJ_frameFlag_block_eq pf eP A L_pkt v.1 b)
  have hsplit :
      (∑ j : Fin r, (t j + w j) * gammaJ M_flag (scaleX (EM spec.base pf.M) B_tot) (Fin.natAdd k_tot j)) =
      (∑ j : Fin r, t j * gammaJ M_flag (scaleX (EM spec.base pf.M) B_tot) (Fin.natAdd k_tot j)) +
      (∑ j : Fin r, w j * gammaJ M_flag (scaleX (EM spec.base pf.M) B_tot) (Fin.natAdd k_tot j)) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hsplit, ht_cancel, add_sub_cancel_left]
  -- Evaluate `∑ j, w j * gammaJ M_flag`: only block `frameSymBlockIdx pf` is nonzero!
  rw [← Equiv.sum_comp (frameColBlockEquiv pf), Fintype.sum_sigma]
  rw [Finset.sum_eq_single (frameSymBlockIdx pf)]
  · rw [Finset.mul_sum]
    let e_sym : Fin (frameBlockRank pf (frameSymBlockIdx pf)) ≃ Fin (2 * pf.m + 1) :=
      finCongr (frameBlockRank_sym pf)
    rw [← Equiv.sum_comp e_sym.symm]
    symm
    rw [← Equiv.sum_comp (Fin.revPerm (n := 2 * pf.m + 1))]
    symm
    refine Finset.sum_congr rfl fun r_idx _ => ?_
    have hfin : frameColBlockEquiv pf ⟨frameSymBlockIdx pf, e_sym.symm r_idx⟩ =
        ⟨frameBlockStart pf (frameSymBlockIdx pf) + r_idx.val, by
          have hle := frameBlockStart_add_rank_le pf (frameSymBlockIdx pf)
          have hr := frameBlockRank_sym pf; have := r_idx.isLt; omega⟩ := Fin.ext rfl
    rw [hfin, show w ⟨frameBlockStart pf (frameSymBlockIdx pf) + r_idx.val, _⟩ =
        pf.X.w_v v * ((r_idx.rev.val : ℝ) - (pf.m : ℝ)) from frameFlagWeight_sym pf v r_idx,
      gammaJ_frameFlag_sym_eq pf eP a A L_pkt hL_pkt v r_idx]
    simp only [Fin.revPerm_apply]
    ring
  · intro b _ hne
    refine Finset.sum_eq_zero fun idx _ => ?_
    have hw0 : w (frameColBlockEquiv pf ⟨b, idx⟩) = 0 := by
      dsimp only [w, frameFlagWeight]
      cases hcol : coldColEquiv pf (frameColBlockEquiv pf ⟨b, idx⟩) with
      | inl k_idx =>
        exfalso
        have hbl := frameBlockOfCol_start_add pf b idx
        change blockOfCoord pf.mfr.blockEquiv (coldColEquiv pf (frameColBlockEquiv pf ⟨b, idx⟩)) = b at hbl
        rw [hcol] at hbl
        exact hne hbl.symm
      | inr _ => rfl
    rw [hw0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact Total `eq:D5cold` Flag Charge Identity:**
summing `pf.X.n_v v * (predictor M_flag_v - predictor M_id)` over all `v : ↥pf.V_set` equals
`e * pf.frame.flagCharge a A` identically! -/
theorem sum_predictor_diff_frame17_flag {k_p : ℕ}
    (eP : Fin k_p ≃ pf.pres.ιP)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    (L_pkt : Matrix (Fin k_p) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
    (hL_pkt : ∀ i j, (L_pkt i j : EM spec.base pf.M) =
      (a (eP i) : EM spec.base pf.M) * pf.frame.rows (eP i) (coldColEquiv pf j))
    (bL : ℝ) (U : Fin (k_p + frameRank pf + frameRank pf) → ℝ)
    (t_block : Fin (coldNumBlocks pf) → ℝ) :
    let r := frameRank pf
    let k_tot := k_p + r + r
    let L_tot := augmentedPacketMatrix L_pkt (A.submatrix (coldColEquiv pf) (coldColEquiv pf))
    let B_tot := augmentedWeights (r := r) (fun i => pf.X.B_pkt (eP i))
    let M_id : Matrix (Fin (k_tot + r)) (Fin (k_tot + r)) (𝓞 (EM spec.base pf.M)) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-L_tot) 0 1)
    let M_flag (v : ↥pf.V_set) : Matrix (Fin (k_tot + r)) (Fin (k_tot + r)) (𝓞 (EM spec.base pf.M)) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks 1 (-L_tot) 0 (frameFlagMat pf v.1))
    let t : Fin r → ℝ := fun j => t_block (frameBlockOfCol pf j)
    let h_id : Fin (k_tot + r) → ℝ := Fin.addCases (motive := fun _ => ℝ) U t
    let h_flag (v : ↥pf.V_set) : Fin (k_tot + r) → ℝ :=
      Fin.addCases (motive := fun _ => ℝ) U (fun j => t j + frameFlagWeight pf v j)
    ∑ v : ↥pf.V_set, pf.X.n_v v *
        (predictor (M_flag v) (scaleX (EM spec.base pf.M) B_tot) bL (h_flag v) -
         predictor M_id (scaleX (EM spec.base pf.M) B_tot) bL h_id) =
      (Fintype.card pf.F_data.G : ℝ) * pf.frame.flagCharge a A := by
  intro r k_tot L_tot B_tot M_id M_flag t h_id h_flag
  unfold SymTransferInputs.FiniteFrame.flagCharge
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [predictor_diff_frame17_flag pf eP a A L_pkt hL_pkt bL U t_block v]
  rw [← mul_assoc]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k_idx _ => ?_
  rw [pf.hframe_weight (v, k_idx)]
  ring

end FrameColdCost

end TwoBand.Volume
