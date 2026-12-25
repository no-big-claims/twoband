import TwoBand.Core.TwoBandSpec
import TwoBand.Height.MetricFlagAssembly
import TwoBand.Height.PacketCoordinates
import TwoBand.Height.FiniteComparison
import TwoBand.Height.SymPower
import TwoBand.Volume.GraphConstruction

/-!
# Core · Generic `PresentedFrame (S : TwoBandSpec)` and Spectral Transfer Reduction

Generic extraction of the concrete arithmetic + metric-flag frame construction from
`A274721/Frame17.lean`, parameterized by any `S : TwoBandSpec` and any tolerance `ε > 0`:
1. `markPE`, `markMatEM`, `flagMatEM` over `EM S.base M` and their determinant / archimedean
   log-norm identities.
2. Generic block-ordered frame quotients (`blockOfCoord`, `precCols`, `precRowMat`,
   `prependBlockRows`, `prependBlockRows_logVolume_symTotal`, `orderedBlockQuotient`,
   `orderedSymFlagQuotient`).
3. `PresentedFrame S`: packages the cyclotomic join `EM S.base M`, `S.bands.Partition (ε / 12)`,
   low-cost `SymPresentationResult` (with error `≤ (ε / 2) * |G| * J(2m)`), `MetricFlagResult`,
   `SymTransferInputs`, `FiniteFrame`, and exact `Realizes` property.
4. `exists_presentedFrame (S : TwoBandSpec) (ε : ℝ) (hε : 0 < ε)` and the generic conditional
   spectral inequality `PresentedFrame.spectral_ineq_of_calibrated`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Core

open scoped BigOperators Classical Matrix Real ComplexConjugate
open NumberField MeasureTheory
open OAI.NumberTheory.Transcendence.Arith
open TwoBand.Height TwoBand.Height.MetricFlag TwoBand.Volume

/-! ## Section 1 · Embedded Marks and Flag Matrices Over `EM S.base M` -/

/-- The marked point `S.markP` embedded in `EM S.base M`. -/
def markPE (S : TwoBandSpec) (M : ℕ) : Fin 2 → EM S.base M :=
  fun j => embK₀ToEM S.base M (S.markP j)

lemma markPE_ne_zero (S : TwoBandSpec) (M : ℕ) : markPE S M ≠ 0 := by
  intro h
  apply S.hmarkP_ne
  funext j
  have hj := congrFun h j
  simp only [markPE, Pi.zero_apply] at hj
  exact (embK₀ToEM S.base M).injective (by simpa using hj)

/-- Canonical unimodular `SL₂(EM S.base M)` completion of the mark `markPE S M`. -/
def markMatEM (S : TwoBandSpec) (M : ℕ) : Matrix (Fin 2) (Fin 2) (EM S.base M) :=
  (completeToSL2 (markPE S M) (markPE_ne_zero S M)).1

lemma markMatEM_det (S : TwoBandSpec) (M : ℕ) : (markMatEM S M).det = 1 :=
  (completeToSL2 (markPE S M) (markPE_ne_zero S M)).2.1

lemma markMatEM_row0 (S : TwoBandSpec) (M : ℕ) (j : Fin 2) :
    markMatEM S M 0 j = embK₀ToEM S.base M (S.markP j) :=
  (completeToSL2 (markPE S M) (markPE_ne_zero S M)).2.2 j

/-- Unimodular `2 × 2` flag matrix over `EM S.base M` at a finite place `v`, pulled back from
`S.placeFlag (v.comap (embK₀ToEM S.base M))`. -/
def flagMatEM (S : TwoBandSpec) (M : ℕ) (v : FinPlace (EM S.base M)) :
    Matrix (Fin 2) (Fin 2) (EM S.base M) :=
  (S.placeFlag (v.comap (embK₀ToEM S.base M))).toMatrix (EM S.base M)

lemma flagMatEM_det (S : TwoBandSpec) (M : ℕ) (v : FinPlace (EM S.base M)) :
    (flagMatEM S M v).det = 1 :=
  (S.placeFlag (v.comap (embK₀ToEM S.base M))).toMatrix_det (EM S.base M)

lemma flagMatEM_logNorm_eq_hMetric (S : TwoBandSpec) (M : ℕ) (v : FinPlace (EM S.base M)) :
    (∑ σ : EM S.base M →+* ℂ, Real.log (Real.sqrt
      (‖((flagMatEM S M v).map σ * S.L_mat.map Complex.ofReal) 0 0‖ ^ 2 +
       ‖((flagMatEM S M v).map σ * S.L_mat.map Complex.ofReal) 0 1‖ ^ 2))) /
      (Fintype.card (EM S.base M →+* ℂ) : ℝ) =
    hMetric S.L_mat ((S.placeFlag (v.comap (embK₀ToEM S.base M))).alphaK S.base.K₀) :=
  (S.placeFlag (v.comap (embK₀ToEM S.base M))).hMetric_alphaK_eq_archAvg S.L_mat

/-- Uniform operator-norm bound `Λ_unif F N J K` is always `≥ 2`. -/
lemma Λ_unif_ge_two (F : CyclotomicFieldData) (N J K : ℕ) :
    (2 : ℝ) ≤ Λ_unif F N J K := by
  unfold Λ_unif
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + (Fintype.card F.G : ℝ)) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt
      (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card F.G)]))
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 + 6 * K) := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ (4 : ℝ) ^ (2 * J * Fintype.card F.G * N) := one_le_pow₀ (by norm_num)
  have hprod : (1 : ℝ) ≤ Real.sqrt (1 + (Fintype.card F.G : ℝ)) *
      (2 : ℝ) ^ (4 + 6 * K) * (4 : ℝ) ^ (2 * J * Fintype.card F.G * N) * (2 : ℝ) ^ (4 + 6 * K) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h2
  linarith

/-! ## Section 2 · Block-Ordered Frame Quotients -/

/-- Block index of a coordinate `j : Fin (n + 1) ⊕ ιH` under `eB : Fin (1 + |ιH|) ≃ Option ιH`. -/
def blockOfCoord {n : ℕ} {ιH : Type*} [Fintype ιH]
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH) :
    Fin (n + 1) ⊕ ιH → Fin (1 + Fintype.card ιH) :=
  Sum.elim (fun _ => eB.symm none) (fun h => eB.symm (some h))

/-- Finset of coordinates strictly preceding block `b` in the `eB` ordering. -/
def precCols {n : ℕ} {ιH : Type*} [Fintype ιH]
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH) (b : Fin (1 + Fintype.card ιH)) :
    Finset (Fin (n + 1) ⊕ ιH) :=
  Finset.univ.filter (fun j => blockOfCoord eB j < b)

/-- Standard basis row matrix for all coordinates strictly preceding block `b`. -/
def precRowMat {n : ℕ} {ιH : Type*} [Fintype ιH]
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH) (b : Fin (1 + Fintype.card ιH)) :
    Matrix (Fin (precCols (n := n) eB b).card) (Fin (n + 1) ⊕ ιH) ℂ :=
  Matrix.of fun i j => if j = ((precCols (n := n) eB b).equivFin.symm i).1 then 1 else 0

private lemma precRowMat_linearIndependent {n : ℕ} {ιH : Type*} [Fintype ιH]
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH) (b : Fin (1 + Fintype.card ιH)) :
    LinearIndependent ℂ (precRowMat (n := n) eB b).row := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  set j₀ := ((precCols (n := n) eB b).equivFin.symm i).1
  have h0 := congrFun hg j₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, precRowMat,
    Matrix.of_apply, Pi.zero_apply] at h0
  rw [Finset.sum_eq_single i] at h0
  · simpa [j₀] using h0
  · intro i' _ hi'
    have hne : j₀ ≠ ((precCols (n := n) eB b).equivFin.symm i').1 := fun heq =>
      hi' ((precCols (n := n) eB b).equivFin.symm.injective (Subtype.ext heq.symm))
    simp [hne]
  · intro hnot; exact absurd hi hnot

private lemma symTotalColMetric_inv_apply_ne_block {n : ℕ} {ιH : Type*} [Fintype ιH]
    {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1)
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH)
    {j₁ j₂ : Fin (n + 1) ⊕ ιH} (hne : blockOfCoord eB j₁ ≠ blockOfCoord eB j₂) :
    (symTotalColMetric n ιH L)⁻¹ j₁ j₂ = 0 := by
  rw [symTotalColMetric_inv n ιH hL]
  cases j₁ with
  | inl k₁ =>
    cases j₂ with
    | inl k₂ => exact absurd rfl hne
    | inr h₂ => simp [Matrix.fromBlocks_apply₁₂]
  | inr h₁ =>
    cases j₂ with
    | inl k₂ => simp [Matrix.fromBlocks_apply₂₁]
    | inr h₂ =>
      have hne' : h₁ ≠ h₂ := fun heq => hne (by subst heq; rfl)
      simp [Matrix.fromBlocks_apply₂₂, Matrix.one_apply_ne hne']

/-- Prepending a row matrix supported on `blockOfCoord eB j < b` to a `FrameQuotient`
supported on `blockOfCoord eB j = b` yields a valid `FrameQuotient` with identical `logVolume`
in `symTotalColMetric`. -/
def prependBlockRows {κ : Type*} [Fintype κ] {n : ℕ} {ιH : Type*} [Fintype ιH]
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH) (b : Fin (1 + Fintype.card ιH))
    (Q : FrameQuotient κ (Fin (n + 1) ⊕ ιH))
    (hQ_supp : ∀ σ i j, Q.rows σ i j ≠ 0 → blockOfCoord eB j = b) :
    FrameQuotient κ (Fin (n + 1) ⊕ ιH) where
  baseRank := (precCols (n := n) eB b).card + Q.baseRank
  rank := Q.rank
  rows σ := Matrix.of fun i j =>
    Fin.addCases (motive := fun _ => ℂ)
      (fun i₁ => precRowMat (n := n) eB b i₁ j)
      (fun i₂ => Q.rows σ i₂ j)
      (Fin.cast (add_assoc _ _ _) i)
  independent σ := by
    rw [linearIndependent_iff']
    intro s g hg
    let d₁ := (precCols (n := n) eB b).card
    have hsplit : ∀ j,
        (∑ i ∈ s, g i *
          Fin.addCases (motive := fun _ => ℂ)
            (fun i₁ => precRowMat (n := n) eB b i₁ j)
            (fun i₂ => Q.rows σ i₂ j)
            (Fin.cast (add_assoc d₁ Q.baseRank Q.rank) i)) = 0 := fun j => by
      have hj := congrFun hg j
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] using hj
    let g₁ : Fin d₁ → ℂ := fun i₁ =>
      let i := Fin.cast (add_assoc d₁ Q.baseRank Q.rank).symm (Fin.castAdd (Q.baseRank + Q.rank) i₁)
      if i ∈ s then g i else 0
    let g₂ : Fin (Q.baseRank + Q.rank) → ℂ := fun i₂ =>
      let i := Fin.cast (add_assoc d₁ Q.baseRank Q.rank).symm (Fin.natAdd d₁ i₂)
      if i ∈ s then g i else 0
    have hsum_eq : ∀ j,
        (∑ i₁ : Fin d₁, g₁ i₁ * precRowMat (n := n) eB b i₁ j) +
        (∑ i₂ : Fin (Q.baseRank + Q.rank), g₂ i₂ * Q.rows σ i₂ j) = 0 := fun j => by
      rw [← hsplit j]
      have hl : (∑ i₁ : Fin d₁, g₁ i₁ * precRowMat (n := n) eB b i₁ j) +
          (∑ i₂ : Fin (Q.baseRank + Q.rank), g₂ i₂ * Q.rows σ i₂ j) =
          ∑ k : Fin (d₁ + (Q.baseRank + Q.rank)),
            (let i := Fin.cast (add_assoc d₁ Q.baseRank Q.rank).symm k
             if i ∈ s then g i *
               Fin.addCases (motive := fun _ => ℂ)
                 (fun i₁ => precRowMat (n := n) eB b i₁ j)
                 (fun i₂ => Q.rows σ i₂ j) k
             else 0) := by
        rw [Fin.sum_univ_add (a := d₁) (b := Q.baseRank + Q.rank)]
        refine congrArg₂ (fun x y : ℂ => x + y) ?_ ?_
        · refine Finset.sum_congr rfl fun i₁ _ => ?_
          dsimp only [g₁]; rw [Fin.addCases_left]; split_ifs <;> simp
        · refine Finset.sum_congr rfl fun i₂ _ => ?_
          dsimp only [g₂]; rw [Fin.addCases_right]; split_ifs <;> simp
      rw [hl]
      let eCast : Fin (d₁ + Q.baseRank + Q.rank) ≃ Fin (d₁ + (Q.baseRank + Q.rank)) :=
        finCongr (add_assoc d₁ Q.baseRank Q.rank)
      rw [← Equiv.sum_comp eCast (fun k : Fin (d₁ + (Q.baseRank + Q.rank)) =>
        let i := Fin.cast (add_assoc d₁ Q.baseRank Q.rank).symm k
        if i ∈ s then g i *
          Fin.addCases (motive := fun _ => ℂ)
            (fun i₁ => precRowMat (n := n) eB b i₁ j)
            (fun i₂ => Q.rows σ i₂ j) k
        else 0)]
      have hcast_id : ∀ i : Fin (d₁ + Q.baseRank + Q.rank),
          Fin.cast (add_assoc d₁ Q.baseRank Q.rank).symm (eCast i) = i := fun _ => Fin.ext rfl
      simp_rw [hcast_id]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun i _ => rfl
    have h1_zero : ∀ i₁ : Fin d₁, g₁ i₁ = 0 := by
      have hlin := linearIndependent_iff'.mp (precRowMat_linearIndependent (n := n) eB b) Finset.univ g₁
      have hcomb : ∑ i₁ ∈ (Finset.univ : Finset (Fin d₁)), g₁ i₁ • (precRowMat (n := n) eB b).row i₁ = 0 := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply]
        by_cases hlt : blockOfCoord eB j < b
        · have hq0 : ∑ i₂ : Fin (Q.baseRank + Q.rank), g₂ i₂ * Q.rows σ i₂ j = 0 :=
            Finset.sum_eq_zero fun i₂ _ => by
              have h0 : Q.rows σ i₂ j = 0 := by
                by_contra hne; exact hlt.ne (hQ_supp σ i₂ j hne)
              rw [h0, mul_zero]
          have hsj := hsum_eq j
          rw [hq0, add_zero] at hsj
          exact hsj
        · refine Finset.sum_eq_zero fun i₁ _ => ?_
          have hne : j ≠ ((precCols (n := n) eB b).equivFin.symm i₁).1 := fun heq => by
            have hmem := ((precCols (n := n) eB b).equivFin.symm i₁).2
            rw [← heq] at hmem
            exact hlt (Finset.mem_filter.mp hmem).2
          simp [precRowMat, hne]
      exact fun i₁ => hlin hcomb i₁ (Finset.mem_univ i₁)
    have h2_zero : ∀ i₂ : Fin (Q.baseRank + Q.rank), g₂ i₂ = 0 := by
      have hlin := linearIndependent_iff'.mp (Q.independent σ) Finset.univ g₂
      have hcomb : ∑ i₂ ∈ (Finset.univ : Finset (Fin (Q.baseRank + Q.rank))), g₂ i₂ • (Q.rows σ).row i₂ = 0 := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply]
        have hsj := hsum_eq j
        have h10 : ∑ i₁ : Fin d₁, g₁ i₁ * precRowMat (n := n) eB b i₁ j = 0 :=
          Finset.sum_eq_zero fun i₁ _ => by rw [h1_zero i₁, zero_mul]
        rw [h10, zero_add] at hsj
        exact hsj
      exact fun i₂ => hlin hcomb i₂ (Finset.mem_univ i₂)
    intro i hi
    let k := Fin.cast (add_assoc d₁ Q.baseRank Q.rank) i
    by_cases hk : k.val < d₁
    · let i₁ : Fin d₁ := ⟨k.val, hk⟩
      have hcast : Fin.cast (add_assoc d₁ Q.baseRank Q.rank).symm (Fin.castAdd (Q.baseRank + Q.rank) i₁) = i :=
        Fin.ext rfl
      have h0 := h1_zero i₁
      dsimp only [g₁] at h0
      rw [hcast, ite_eq_left hi] at h0
      exact h0
    · let i₂ : Fin (Q.baseRank + Q.rank) := ⟨k.val - d₁, by have := k.isLt; omega⟩
      have hcast : Fin.cast (add_assoc d₁ Q.baseRank Q.rank).symm (Fin.natAdd d₁ i₂) = i := by
        apply Fin.ext
        have hki : k.val = i.val := rfl
        have hk_ge : d₁ ≤ i.val := by omega
        simp only [Fin.val_cast, Fin.val_natAdd, i₂, hki]
        omega
      have h0 := h2_zero i₂
      dsimp only [g₂] at h0
      rw [hcast, ite_eq_left hi] at h0
      exact h0

private lemma matrix_inv_decEq_eq {ι : Type*} [Fintype ι] {d1 d2 : DecidableEq ι}
    (M : Matrix ι ι ℂ) :
    @Inv.inv _ (@Matrix.inv ι ℂ _ d1 _) M = @Inv.inv _ (@Matrix.inv ι ℂ _ d2 _) M := by
  have : d1 = d2 := Subsingleton.elim d1 d2
  subst this; rfl

private lemma matrix_det_decEq_eq {I : Type*} [Fintype I] {d1 d2 : DecidableEq I}
    (M : Matrix I I ℂ) :
    @Matrix.det I d1 _ _ _ M = @Matrix.det I d2 _ _ _ M := by
  have : d1 = d2 := Subsingleton.elim d1 d2
  subst this; rfl

private lemma frameLogGram_eq_of_det {I ι : Type*} [Fintype I] [Fintype ι]
    [DecidableEq I] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (P : Matrix I ι ℂ) (z : ℂ)
    (h : (P * G⁻¹ * Pᴴ).det = z) :
    frameLogGram G P = Real.log ‖z‖ / 2 := by
  unfold frameLogGram
  have h1 : @Inv.inv _ (@Matrix.inv ι ℂ _ (Classical.decEq ι) _) G = G⁻¹ :=
    matrix_inv_decEq_eq G
  have h2 : @Matrix.det I (Classical.decEq I) _ _ _ (P * G⁻¹ * Pᴴ) = (P * G⁻¹ * Pᴴ).det :=
    matrix_det_decEq_eq _
  rw [h1, h2, h]

open ComplexOrder in
private lemma frameLogGram_stack_orth_symTotal {n d₁ d₂ : ℕ} {ιH : Type*} [Fintype ιH]
    {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1)
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH) (b : Fin (1 + Fintype.card ιH))
    (A : Matrix (Fin d₁) (Fin (n + 1) ⊕ ιH) ℂ) (hA_li : LinearIndependent ℂ A.row)
    (hA_supp : ∀ i j, A i j ≠ 0 → blockOfCoord eB j < b)
    (R : Matrix (Fin d₂) (Fin (n + 1) ⊕ ιH) ℂ) (hR_li : LinearIndependent ℂ R.row)
    (hR_supp : ∀ i j, R i j ≠ 0 → blockOfCoord eB j = b) :
    let G := symTotalColMetric n ιH L
    let S : Matrix (Fin (d₁ + d₂)) (Fin (n + 1) ⊕ ιH) ℂ :=
      Matrix.of fun i j => Fin.addCases (motive := fun _ => ℂ) (fun i₁ => A i₁ j) (fun i₂ => R i₂ j) i
    frameLogGram G S = frameLogGram G A + frameLogGram G R := by
  intro G S
  have hG_pos : G.PosDef := symTotalColMetric_posDef n ιH hL
  have hGA_ne : (A * G⁻¹ * Aᴴ).det ≠ 0 :=
    (hG_pos.inv.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff.mpr hA_li)).det_pos.ne'
  have hGR_ne : (R * G⁻¹ * Rᴴ).det ≠ 0 :=
    (hG_pos.inv.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff.mpr hR_li)).det_pos.ne'
  have horth12 : A * G⁻¹ * Rᴴ = 0 := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j₂ _ => ?_
    by_cases hR0 : R i₂ j₂ = 0
    · simp [hR0]
    · have hb2 : blockOfCoord eB j₂ = b := hR_supp i₂ j₂ hR0
      have hinner : ∑ j₁, A i₁ j₁ * G⁻¹ j₁ j₂ = 0 :=
        Finset.sum_eq_zero fun j₁ _ => by
          by_cases hA0 : A i₁ j₁ = 0
          · simp [hA0]
          · have hb1 : blockOfCoord eB j₁ < b := hA_supp i₁ j₁ hA0
            rw [symTotalColMetric_inv_apply_ne_block hL eB (by rw [hb2]; exact hb1.ne), mul_zero]
      rw [hinner, zero_mul]
  have horth21 : R * G⁻¹ * Aᴴ = 0 := by
    have hH : (A * G⁻¹ * Rᴴ)ᴴ = 0 := by rw [horth12, Matrix.conjTranspose_zero]
    have hinvH : G⁻¹ᴴ = G⁻¹ := hG_pos.inv.isHermitian.eq
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hinvH, ← Matrix.mul_assoc] at hH
    exact hH
  have hdet_eq : (S * G⁻¹ * Sᴴ).det = (A * G⁻¹ * Aᴴ).det * (R * G⁻¹ * Rᴴ).det := by
    let e := finSumFinEquiv (m := d₁) (n := d₂)
    have hsub : (S * G⁻¹ * Sᴴ).submatrix e e =
        Matrix.fromBlocks (A * G⁻¹ * Aᴴ) 0 0 (R * G⁻¹ * Rᴴ) := by
      ext (i₁ | i₂) (k₁ | k₂)
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, e, finSumFinEquiv_apply_left,
          Matrix.mul_apply, Matrix.conjTranspose_apply, S, Matrix.of_apply, Fin.addCases_left]
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, e, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, Matrix.mul_apply, Matrix.conjTranspose_apply, S,
          Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
        exact congrFun (congrFun horth12 i₁) k₂
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, e, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, Matrix.mul_apply, Matrix.conjTranspose_apply, S,
          Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
        exact congrFun (congrFun horth21 i₂) k₁
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, e, finSumFinEquiv_apply_right,
          Matrix.mul_apply, Matrix.conjTranspose_apply, S, Matrix.of_apply, Fin.addCases_right]
    have hd := Matrix.det_reindex_self e.symm (S * G⁻¹ * Sᴴ)
    change ((S * G⁻¹ * Sᴴ).submatrix e e).det = (S * G⁻¹ * Sᴴ).det at hd
    rw [← hd, hsub, Matrix.det_fromBlocks_zero₂₁]
  have hS_fg : frameLogGram G S = Real.log ‖(A * G⁻¹ * Aᴴ).det * (R * G⁻¹ * Rᴴ).det‖ / 2 :=
    frameLogGram_eq_of_det G S _ (by convert hdet_eq)
  have hA_fg : frameLogGram G A = Real.log ‖(A * G⁻¹ * Aᴴ).det‖ / 2 :=
    frameLogGram_eq_of_det G A _ (by convert rfl)
  have hR_fg : frameLogGram G R = Real.log ‖(R * G⁻¹ * Rᴴ).det‖ / 2 :=
    frameLogGram_eq_of_det G R _ (by convert rfl)
  rw [hS_fg, hA_fg, hR_fg, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hGA_ne) (norm_ne_zero_iff.mpr hGR_ne), add_div]

lemma prependBlockRows_logVolume_symTotal {κ : Type*} [Fintype κ] {n : ℕ} {ιH : Type*} [Fintype ιH]
    {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1)
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH) (b : Fin (1 + Fintype.card ιH))
    (Q : FrameQuotient κ (Fin (n + 1) ⊕ ιH))
    (hQ_supp : ∀ σ i j, Q.rows σ i j ≠ 0 → blockOfCoord eB j = b) :
    (prependBlockRows eB b Q hQ_supp).logVolume (fun _ => symTotalColMetric n ιH L) =
      Q.logVolume (fun _ => symTotalColMetric n ιH L) := by
  unfold FrameQuotient.logVolume
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hA_supp : ∀ i j, precRowMat (n := n) eB b i j ≠ 0 → blockOfCoord eB j < b := by
    intro i j hne
    dsimp only [precRowMat, Matrix.of_apply] at hne
    split_ifs at hne with heq
    · have hmem := ((precCols (n := n) eB b).equivFin.symm i).2
      rw [← heq] at hmem
      exact (Finset.mem_filter.mp hmem).2
    · exact absurd rfl hne
  have hQinit_supp : ∀ i j, Q.initial σ i j ≠ 0 → blockOfCoord eB j = b :=
    fun i j hne => hQ_supp σ (Fin.castAdd Q.rank i) j hne
  have hrows_eq : frameLogGram (symTotalColMetric n ιH L) ((prependBlockRows eB b Q hQ_supp).rows σ) =
      frameLogGram (symTotalColMetric n ιH L) (precRowMat (n := n) eB b) +
      frameLogGram (symTotalColMetric n ιH L) (Q.rows σ) := by
    let eCast : Fin ((precCols (n := n) eB b).card + Q.baseRank + Q.rank) ≃
        Fin ((precCols (n := n) eB b).card + (Q.baseRank + Q.rank)) :=
      finCongr (add_assoc (precCols (n := n) eB b).card Q.baseRank Q.rank)
    let S_mat : Matrix (Fin ((precCols (n := n) eB b).card + (Q.baseRank + Q.rank)))
        (Fin (n + 1) ⊕ ιH) ℂ :=
      Matrix.of fun i j => Fin.addCases (motive := fun _ => ℂ)
        (fun i₁ => precRowMat (n := n) eB b i₁ j) (fun i₂ => Q.rows σ i₂ j) i
    let P_rows : Matrix (Fin ((precCols (n := n) eB b).card + Q.baseRank + Q.rank))
        (Fin (n + 1) ⊕ ιH) ℂ :=
      (prependBlockRows eB b Q hQ_supp).rows σ
    have hdet : (P_rows * (symTotalColMetric n ιH L)⁻¹ * P_rowsᴴ).det =
        (S_mat * (symTotalColMetric n ιH L)⁻¹ * S_matᴴ).det := by
      have hre : Matrix.reindex eCast eCast
          (P_rows * (symTotalColMetric n ιH L)⁻¹ * P_rowsᴴ) =
          S_mat * (symTotalColMetric n ιH L)⁻¹ * S_matᴴ := by
        ext i k
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun j₁ _ => congrArg₂ (fun x y : ℂ => x * y) ?_ ?_
        · refine Finset.sum_congr rfl fun j₂ _ => congrArg₂ (fun x y : ℂ => x * y) ?_ rfl
          have hcc : Fin.cast (add_assoc (precCols (n := n) eB b).card Q.baseRank Q.rank)
              (eCast.symm i) = i := Fin.ext rfl
          change Fin.addCases (motive := fun _ => ℂ) (fun i₁ => precRowMat (n := n) eB b i₁ j₂)
              (fun i₂ => Q.rows σ i₂ j₂)
              (Fin.cast (add_assoc (precCols (n := n) eB b).card Q.baseRank Q.rank) (eCast.symm i)) =
            Fin.addCases (motive := fun _ => ℂ) (fun i₁ => precRowMat (n := n) eB b i₁ j₂)
              (fun i₂ => Q.rows σ i₂ j₂) i
          rw [hcc]
        · congr 1
      calc (P_rows * (symTotalColMetric n ιH L)⁻¹ * P_rowsᴴ).det
          = (Matrix.reindex eCast eCast
              (P_rows * (symTotalColMetric n ιH L)⁻¹ * P_rowsᴴ)).det :=
            (Matrix.det_reindex_self eCast _).symm
        _ = (S_mat * (symTotalColMetric n ιH L)⁻¹ * S_matᴴ).det := congrArg Matrix.det hre
    have hfg : frameLogGram (symTotalColMetric n ιH L) P_rows =
        frameLogGram (symTotalColMetric n ιH L) S_mat := by
      rw [frameLogGram_eq_of_det _ _ _ (by convert hdet), frameLogGram_eq_of_det _ _ _ (by convert rfl)]
    rw [show frameLogGram (symTotalColMetric n ιH L) ((prependBlockRows eB b Q hQ_supp).rows σ) =
        frameLogGram (symTotalColMetric n ιH L) P_rows from rfl, hfg]
    exact frameLogGram_stack_orth_symTotal hL eB b (precRowMat (n := n) eB b)
      (precRowMat_linearIndependent eB b) hA_supp (Q.rows σ) (Q.independent σ) (hQ_supp σ)
  have hinit_eq : frameLogGram (symTotalColMetric n ιH L) ((prependBlockRows eB b Q hQ_supp).initial σ) =
      frameLogGram (symTotalColMetric n ιH L) (precRowMat (n := n) eB b) +
      frameLogGram (symTotalColMetric n ιH L) (Q.initial σ) := by
    have hmat_eq : (prependBlockRows eB b Q hQ_supp).initial σ =
        Matrix.of fun i j => Fin.addCases (motive := fun _ => ℂ)
          (fun i₁ => precRowMat (n := n) eB b i₁ j) (fun i₂ => Q.initial σ i₂ j) i := by
      ext i j
      simp only [FrameQuotient.initial, prependBlockRows, Matrix.submatrix_apply, id_eq]
      refine Fin.addCases (motive := fun i =>
          Fin.addCases (motive := fun _ => ℂ) (fun i₁ => precRowMat (n := n) eB b i₁ j)
            (fun i₂ => Q.rows σ i₂ j)
            (Fin.cast (add_assoc (precCols (n := n) eB b).card Q.baseRank Q.rank) (Fin.castAdd Q.rank i)) =
          Fin.addCases (motive := fun _ => ℂ) (fun i₁ => precRowMat (n := n) eB b i₁ j)
            (fun i₂ => Q.rows σ (Fin.castAdd Q.rank i₂) j) i)
        (fun i₁ => by
          have hc : Fin.cast (add_assoc (precCols (n := n) eB b).card Q.baseRank Q.rank)
              (Fin.castAdd Q.rank (Fin.castAdd Q.baseRank i₁)) =
              Fin.castAdd (Q.baseRank + Q.rank) i₁ := Fin.ext rfl
          rw [hc, Fin.addCases_left, Fin.addCases_left])
        (fun i₂ => by
          have hc : Fin.cast (add_assoc (precCols (n := n) eB b).card Q.baseRank Q.rank)
              (Fin.castAdd Q.rank (Fin.natAdd (precCols (n := n) eB b).card i₂)) =
              Fin.natAdd (precCols (n := n) eB b).card (Fin.castAdd Q.rank i₂) := Fin.ext rfl
          rw [hc, Fin.addCases_right, Fin.addCases_right]) i
    rw [hmat_eq]
    exact frameLogGram_stack_orth_symTotal hL eB b (precRowMat (n := n) eB b)
      (precRowMat_linearIndependent eB b) hA_supp (Q.initial σ) (Q.independent_initial σ) hQinit_supp
  linarith

/-- Block quotient projected off all preceding blocks in the `eB` ordering (`spectral-main.tex` §8.4). -/
def orderedBlockQuotient (E : Type*) [Field E] [NumberField E] (n : ℕ) {ιH : Type*} [Fintype ιH]
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH) :
    Option ιH → FrameQuotient (E →+* ℂ) (Fin (n + 1) ⊕ ιH)
  | none => prependBlockRows eB (eB.symm none) (symBlockQuotient E n ιH) fun _ i j hne => by
      cases j with
      | inl k => rfl
      | inr h => exfalso; exact hne rfl
  | some h => prependBlockRows eB (eB.symm (some h)) (scalarBlockQuotient E n h) fun _ i j hne => by
      dsimp only [scalarBlockQuotient, Matrix.of_apply] at hne
      split_ifs at hne with heq
      · rw [heq]; rfl
      · exact absurd rfl hne

/-- Symmetric flag quotient projected off all blocks preceding `none` in the `eB` ordering
and all higher-weight monomial flag rows (`spectral-main.tex` §8.5). -/
def orderedSymFlagQuotient (E : Type*) [Field E] [NumberField E] (n : ℕ) {ιH : Type*} [Fintype ιH]
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH)
    (P : Matrix (Fin 2) (Fin 2) E) (hP : P.det = 1) (k : Fin (n + 1)) :
    FrameQuotient (E →+* ℂ) (Fin (n + 1) ⊕ ιH) :=
  prependBlockRows eB (eB.symm none) (symFlagQuotient E n ιH P hP k) fun _ i j hne => by
    cases j with
    | inl k' => rfl
    | inr h => exfalso; exact hne rfl

/-! ## Section 3 · Generic `PresentedFrame (S : TwoBandSpec)` -/

/-- Complete concrete arithmetic + metric-flag frame package for an arbitrary `S : TwoBandSpec`.
Packages the tolerance `ε > 0`, the cyclotomic join `EM S.base M`, the simultaneous core partition
`q : S.bands.Partition (ε / 12)`, the low-cost `SymPresentationResult`, the `MetricFlagResult`,
the `SymTransferInputs`, the `FiniteFrame`, and the exact `Realizes` property. -/
structure PresentedFrame (S : TwoBandSpec) where
  ε : ℝ
  hε : 0 < ε
  q : S.bands.Partition (ε / 12)
  M : ℕ
  hM_prime : M.Prime
  hM_odd : M ≠ 2
  hM_unram : M ∉ (baseFieldData S.base).ramifiedPrimes
  c : q.Classes ((baseFieldData S.base).adjoinCyclotomic M hM_prime hM_odd hM_unram)
  m : ℕ
  J : ℕ
  K : ℕ
  hm : 1 ≤ m
  hJ : 1 ≤ J
  hK : 1 ≤ K
  pres : q.Packet c m J K
  hΛ : pres.Λ = Λ_unif ((baseFieldData S.base).adjoinCyclotomic M hM_prime hM_odd hM_unram) q.N J K
  hcost : pres.cost ≤ (ε / 2) *
    ((Fintype.card ((baseFieldData S.base).adjoinCyclotomic M hM_prime hM_odd hM_unram).G : ℝ) *
      (dynkinIndex (2 * m) : ℝ))
  P_cls : c.Cls → Matrix (Fin 2) (Fin 2) (EM S.base M)
  hP_cls_eq : ∀ (g : ((baseFieldData S.base).adjoinCyclotomic M hM_prime hM_odd hM_unram).G)
      (i : Fin q.N),
    P_cls (c.cls (g, i)) =
      (markMatEM S M).map ((galEMEquivF S.base hM_prime hM_odd hM_unram).symm g)⁻¹.toRingHom
  mfr : MetricFlagResult (EM S.base M)
    ((baseFieldData S.base).adjoinCyclotomic M hM_prime hM_odd hM_unram)
    q.core q.trace q.orders q.orders c.cls pres S.L_mat P_cls
  S_P : Finset Nat.Primes
  hbad_sub : S.badPrimes ⊆ S_P
  ha_mem : ∀ p : Nat.Primes, (p.val : ℝ) < S.bands.b₁ / S.bands.a₁ → p ∈ S_P
  hdiscr_mem : ∀ p : Nat.Primes, p.val ∣ (NumberField.discr (EM S.base M)).natAbs → p ∈ S_P
  ht_mem : ∀ p : Nat.Primes, C_p0 p.val (fun u => (q.t u : ℝ)) ≠ 0 → p ∈ S_P
  hmark_mem : ∀ v : FinPlace S.base.K₀,
    Real.log (max (v.abv (S.markP 0)) (v.abv (S.markP 1))) ≠ 0 → v.resPrime ∈ S_P
  V_set : Finset (FinPlace (EM S.base M))
  hV_set : V_set = S_P.biUnion (fun p : Nat.Primes => pPlaces (EM S.base M) p.val)
  X : SymTransferInputs (2 * m)
    (Fintype.card ((baseFieldData S.base).adjoinCyclotomic M hM_prime hM_odd hM_unram).G)
    ↥V_set pres.ιP pres.ιH
  frame : X.FiniteFrame (EM S.base M) (Fin (2 * m + 1) ⊕ pres.ιH) (↥V_set × Fin (2 * m + 1))
  hframe_rows : frame.rows = mfr.M
  hframe_G : frame.G = fun _ => symTotalColMetric (2 * m) pres.ιH S.L_mat
  hframe_block : ∀ h, frame.block h = orderedBlockQuotient (EM S.base M) (2 * m) mfr.blockEquiv h
  hframe_flag : ∀ p, frame.flag p = orderedSymFlagQuotient (EM S.base M) (2 * m) mfr.blockEquiv
    (flagMatEM S M p.1.1) (flagMatEM_det S M p.1.1) p.2
  hframe_weight : ∀ p, frame.weight p = X.n_v p.1 * X.w_v p.1 * ((p.2.val : ℝ) - (m : ℝ))
  hX_n_v : ∀ v : ↥V_set, X.n_v v = v.1.place.weight
  hX_G_v : ∀ v : ↥V_set,
    X.G_v v = S.placeW (v.1.comap (embK₀ToEM S.base M)) - C_p0 v.1.resPrime.val S.bands.aProfile / 2
  hX_w_v : ∀ v : ↥V_set, X.w_v v = S.placeWeight (v.1.comap (embK₀ToEM S.base M))
  hX_h_alpha : ∀ v : ↥V_set,
    X.h_alpha v = hMetric S.L_mat ((S.placeFlag (v.1.comap (embK₀ToEM S.base M))).alphaK S.base.K₀)
  hX_δ_v : ∀ v : ↥V_set, X.δ_v v = differentVal v.1.resPrime (EM S.base M)
  hX_repCorr : ∀ v : ↥V_set,
    X.repCorr_v v = -S.bands.markMass * Real.log (max (v.1.abv (markPE S M 0)) (v.1.abv (markPE S M 1)))
  hX_C_p0_nt : ∀ v : ↥V_set,
    X.C_p0_nt v = C_p0 v.1.resPrime.val (fun u => (2 * m : ℝ) * (q.t u : ℝ))
  hX_D_E : X.D_E = D_E ((baseFieldData S.base).adjoinCyclotomic M hM_prime hM_odd hM_unram)
  hX_Δ_sym : X.Δ_sym = (2 * m : ℝ) * (R_int (fun u => (SymPresentationResult.traceStep q.core q.trace u : ℂ))).re
  hX_B_sym : X.B_sym =
    (Fintype.card ((baseFieldData S.base).adjoinCyclotomic M hM_prime hM_odd hM_unram).G : ℝ) *
    (symRank (2 * m) : ℝ) *
    (2 * m : ℝ) * (B_int (fun u => (SymPresentationResult.traceStep q.core q.trace u : ℂ))).re
  hX_G_sym : X.G_sym_val = G_sym (2 * m)
  hX_L_inf : X.L_inf = mfr.L_inf
  hX_D_mult : X.D_mult_int = mfr.D_mult_int
  hX_logLambda : X.logLambda = Real.log pres.Λ
  hX_R_pkt : ∀ j, X.R_pkt j = R_slot ((baseFieldData S.base).adjoinCyclotomic M hM_prime hM_odd hM_unram) (pres.q_pkt j)
  hX_B_pkt : ∀ j, X.B_pkt j = B_slot ((baseFieldData S.base).adjoinCyclotomic M hM_prime hM_odd hM_unram) (pres.q_pkt j)
  hX_C_pkt : ∀ j, X.C_pkt j = C_slot ((baseFieldData S.base).adjoinCyclotomic M hM_prime hM_odd hM_unram) (pres.q_pkt j)
  hX_leaf : ∀ j, X.leafEnergySum j =
    ∑ l : Fin pres.D.numLeaves,
      W_energy ((baseFieldData S.base).adjoinCyclotomic M hM_prime hM_odd hM_unram) (pres.d_leaf j l) /
        pres.D.leafShare l
  hX_R_sc : ∀ h, X.R_sc h = R_slot ((baseFieldData S.base).adjoinCyclotomic M hM_prime hM_odd hM_unram) (pres.q_sc h)
  hX_B_sc : ∀ h, X.B_sc h = B_slot ((baseFieldData S.base).adjoinCyclotomic M hM_prime hM_odd hM_unram) (pres.q_sc h)
  hX_C_sc : ∀ h, X.C_sc h = C_slot ((baseFieldData S.base).adjoinCyclotomic M hM_prime hM_odd hM_unram) (pres.q_sc h)
  hX_qSqInt :
    (Fintype.card ((baseFieldData S.base).adjoinCyclotomic M hM_prime hM_odd hM_unram).G : ℝ) * X.qSqInt =
      ∑ k_idx : Fin (2 * m + 1),
        R2_slot ((baseFieldData S.base).adjoinCyclotomic M hM_prime hM_odd hM_unram)
          (symTargetProfile ((baseFieldData S.base).adjoinCyclotomic M hM_prime hM_odd hM_unram)
            q.core q.trace q.orders m k_idx)
  hX_markHeight : X.markHeightInt = S.bands.markMass * hMetric S.L_mat S.markP
  hX_W_Q : X.A_real_t + X.B_t * X.R_t - X.C_p0_t_sum = W_Q (fun u => (q.t u : ℝ))
  hX_archCost : X.C_P_val + X.D_P_val ≤ S.bands.C_P_diag + S.bands.D_P_max
  hrealizes : ∀ h : frame.CalibratedGraphs, pres.Realizes (frame.transfer_of_calibrated_graphs h)

/-- Canonical `CyclotomicFieldData` attached to `pf : PresentedFrame S`. -/
abbrev PresentedFrame.F_data {S : TwoBandSpec} (pf : PresentedFrame S) : CyclotomicFieldData :=
  (baseFieldData S.base).adjoinCyclotomic pf.M pf.hM_prime pf.hM_odd pf.hM_unram

/-- Existence of a `PresentedFrame S` at any tolerance `ε > 0`. -/
theorem exists_presentedFrame (S : TwoBandSpec) (ε : ℝ) (hε : 0 < ε) :
    ∃ pf : PresentedFrame S, pf.ε = ε := by
  have hε12 : 0 < ε / 12 := by linarith
  have hε2 : 0 < ε / 2 := by linarith
  let q : S.bands.Partition (ε / 12) := Classical.choice (S.bands.partition_exists hε12)
  let F₀ : BaseFieldData := baseFieldData S.base
  obtain ⟨J, M₀, hJ, hM⟩ := prop_E_presentation_cost q.core q.trace q.orders q.orders
    (fun _ => le_rfl) q.dom (2 * Fintype.card F₀.G) hε2
  obtain ⟨M, hM_prime, hM_odd, hM_unram, hM_bd⟩ :=
    exists_large_odd_prime_notMem F₀.ramifiedPrimes (max 5 M₀)
  let F_data := F₀.adjoinCyclotomic M hM_prime hM_odd hM_unram
  obtain ⟨K, hK, hL⟩ := hM F_data ((le_max_right _ _).trans hM_bd)
    (fun z => (F₀.card_clusterSet_adjoinCyclotomic M hM_prime hM_odd hM_unram z).le)
  -- Use `lem_E_unmerged` with `Mark := F_data.G`, `act := (· * ·)`, `mark := fun _ => 1`
  -- so `cls (g, i) = cls (g', i') → g = g'` for every `(g, i)` and `(g', i')`.
  obtain ⟨Cls, decCls, cls_fn, hvalidG, hexactG⟩ :=
    lem_E_unmerged F_data q.core (fun g m : F_data.G => g * m)
      (fun i => (q.orders i : ℝ)) (fun _ => (1 : F_data.G))
  have hCP_eq : C_P_form q.core (fun i => (q.orders i : ℝ)) (fun _ => (1 : F_data.G)) =
      C_P_form q.core (fun i => (q.orders i : ℝ)) (fun _ => ()) := by
    simp [C_P_form]
  let c : q.Classes F_data :=
    { Cls := Cls
      decEq := decCls
      cls := cls_fn
      valid :=
        { same_comp := hvalidG.same_comp
          same_line := fun _ _ _ _ _ => rfl
          single_or_side_uniform := hvalidG.single_or_side_uniform
          unmarked_singleton := hvalidG.unmarked_singleton }
      exact_cost := by rw [hexactG, hCP_eq]; rfl }
  have hcls_fst : ∀ (s z : F_data.G × Fin q.N), c.cls s = c.cls z → s.1 = z.1 := by
    intro s z hcz
    by_cases hs : (q.orders s.2 : ℝ) = 0
    · exact congrArg Prod.fst (hvalidG.unmarked_singleton s z hs hcz)
    · by_cases hz : (q.orders z.2 : ℝ) = 0
      · exact (congrArg Prod.fst (hvalidG.unmarked_singleton z s hz hcz.symm)).symm
      · have hline := hvalidG.same_line s z hcz hs hz
        simp only [mul_one] at hline
        exact inv_injective hline
  let classG : c.Cls → F_data.G := fun c_idx =>
    if h : ∃ s : F_data.G × Fin q.N, c.cls s = c_idx then h.choose.1 else 1
  have hclassG_apply : ∀ (g : F_data.G) (i : Fin q.N), classG (c.cls (g, i)) = g := by
    intro g i
    have hex : ∃ s : F_data.G × Fin q.N, c.cls s = c.cls (g, i) := ⟨(g, i), rfl⟩
    dsimp only [classG]
    rw [dite_eq_left hex]
    exact hcls_fst hex.choose (g, i) hex.choose_spec
  let Λ : ℝ := Λ_unif F_data q.N J K
  have hΛ2 : (2 : ℝ) ≤ Λ := Λ_unif_ge_two F_data q.N J K
  have hΛ1 : (1 : ℝ) ≤ Λ := by linarith
  have hΛsq : (2 : ℝ) ≤ Λ ^ 2 := by nlinarith
  obtain ⟨m₀, hm₀, hm_all⟩ := hL Λ hΛ1 hΛsq
  obtain ⟨pres, hΛ_eq, hcost⟩ := hm_all m₀ le_rfl (fun _ (_ : Unit) => ()) (fun _ => ()) c.cls c.valid
  let P_cls : c.Cls → Matrix (Fin 2) (Fin 2) (EM S.base M) := fun c_idx =>
    (markMatEM S M).map ((galEMEquivF S.base hM_prime hM_odd hM_unram).symm (classG c_idx))⁻¹.toRingHom
  have hP_cls_det : ∀ c_idx : c.Cls, (P_cls c_idx).det = 1 := fun c_idx => by
    dsimp only [P_cls]
    set σ₀ : Gal(EM S.base M / ℚ) := ((galEMEquivF S.base hM_prime hM_odd hM_unram).symm (classG c_idx))⁻¹
    change ((σ₀.toRingHom).mapMatrix (markMatEM S M)).det = 1
    rw [← RingHom.map_det, markMatEM_det S M, map_one]
  have hP_cls_eq : ∀ (g : F_data.G) (i : Fin q.N),
      P_cls (c.cls (g, i)) =
        (markMatEM S M).map ((galEMEquivF S.base hM_prime hM_odd hM_unram).symm g)⁻¹.toRingHom :=
    fun g i => by dsimp only [P_cls]; rw [hclassG_apply g i]
  obtain ⟨mfr⟩ := exists_metric_flag_presentation (EM S.base M) F_data q.core q.trace q.orders q.orders
    c.cls hJ (fun _ => le_rfl) q.dom pres S.L_mat S.hL_det P_cls hP_cls_det
  have h_unram_discr : ¬ (M : ℤ) ∣ NumberField.discr S.base.K₀ :=
    (not_mem_ramifiedPrimes_iff S.base M hM_prime).mp hM_unram
  -- Build finite prime set `S_P` covering `S.badPrimes`, primes `< b₁ / a₁`, `discr (EM S.base M)`,
  -- `q.t` contact, and `S.markP` archimedean/finite support.
  have ht_stepC : IsStepProfile (fun u => ((q.t u : ℝ) : ℂ)) := (q.step.cast_real).toComplex
  obtain ⟨a_t, b_t, _, ha_t, hab_t, _, hsupp_t, _⟩ := ht_stepC.exists_support_bounds
  obtain ⟨P_t, hP_t⟩ := exists_nat_gt (b_t / a_t)
  obtain ⟨P_a, hP_a⟩ := exists_nat_gt (S.bands.b₁ / S.bands.a₁)
  have ht_zero_ge : ∀ p : ℕ, P_t ≤ p → C_p0 p (fun u => (q.t u : ℝ)) = 0 := fun p hp => by
    have hba : b_t / a_t ≤ (p : ℝ) := hP_t.le.trans (Nat.cast_le.mpr hp)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      have : 1 < b_t / a_t := (one_lt_div ha_t).mpr hab_t
      linarith
    have hK0 : ∀ {y : ℝ}, b_t / a_t ≤ y →
        K_corr (fun u => ((q.t u : ℝ) : ℂ)) (fun u => ((q.t u : ℝ) : ℂ)) y = 0 := by
      intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le (div_pos (ha_t.trans hab_t) ha_t) hy
      unfold K_corr
      refine setIntegral_eq_zero_of_forall_eq_zero fun u _ => ?_
      by_cases hu_mem : u ∈ Set.Ico a_t b_t
      · have huy : u / y ∉ Set.Ico a_t b_t := fun h => by
          have h1 : a_t * y ≤ u := (le_div_iff₀ hy_pos).mp h.1
          have h2 : b_t ≤ y * a_t := (div_le_iff₀ ha_t).mp hy
          linarith [hu_mem.2]
        dsimp only; rw [hsupp_t (u / y) huy, zero_mul, zero_div]
      · dsimp only; rw [hsupp_t u hu_mem, star_zero, mul_zero, zero_div]
    unfold C_p0 C_p0_inner
    have htsum : (∑' j : ℕ, (1 / 2 : ℂ) *
        (K_corr (fun u => ((q.t u : ℝ) : ℂ)) (fun u => ((q.t u : ℝ) : ℂ)) ((p : ℝ) ^ (j + 1)) +
          star (K_corr (fun u => ((q.t u : ℝ) : ℂ)) (fun u => ((q.t u : ℝ) : ℂ)) ((p : ℝ) ^ (j + 1))))) = 0 := by
      have hzero : ∀ j : ℕ, (1 / 2 : ℂ) *
          (K_corr (fun u => ((q.t u : ℝ) : ℂ)) (fun u => ((q.t u : ℝ) : ℂ)) ((p : ℝ) ^ (j + 1)) +
            star (K_corr (fun u => ((q.t u : ℝ) : ℂ)) (fun u => ((q.t u : ℝ) : ℂ)) ((p : ℝ) ^ (j + 1)))) = 0 :=
        fun j => by
          have hpow : b_t / a_t ≤ (p : ℝ) ^ (j + 1) :=
            hba.trans ((pow_one (p : ℝ)).symm.trans_le (pow_le_pow_right₀ hp1 (Nat.succ_pos j)))
          rw [hK0 hpow, star_zero, add_zero, mul_zero]
      simp_rw [hzero, tsum_zero]
    rw [htsum, mul_zero, Complex.zero_re]
  have hmark_supp_fin :
      (Function.support (fun v : FinPlace S.base.K₀ =>
        Real.log (max (v.abv (S.markP 0)) (v.abv (S.markP 1))))).Finite := by
    have h := hasFiniteSupport_fin_log_max (K := S.base.K₀) S.hmarkP_ne
    refine h.subset fun v hv => ?_
    simp only [Function.mem_support, ne_eq] at hv ⊢
    exact mul_ne_zero v.place.weight_pos.ne' hv
  let P_nat : Finset ℕ :=
    (S.badPrimes.image Subtype.val) ∪ Finset.range P_a ∪
      (NumberField.discr (EM S.base M)).natAbs.primeFactors ∪
      Finset.range P_t ∪ hmark_supp_fin.toFinset.image (fun v => v.resPrime.val)
  let S_P : Finset Nat.Primes :=
    (P_nat.filter Nat.Prime).attach.image (fun p => (⟨p.1, (Finset.mem_filter.mp p.2).2⟩ : Nat.Primes))
  have hmem_SP : ∀ p : Nat.Primes, p.val ∈ P_nat → p ∈ S_P := fun p hp =>
    Finset.mem_image.mpr ⟨⟨p.val, Finset.mem_filter.mpr ⟨hp, p.property⟩⟩,
      Finset.mem_attach _ _, Subtype.ext rfl⟩
  have hbad_sub : S.badPrimes ⊆ S_P := fun p hp =>
    hmem_SP p (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)))))
  have ha_mem : ∀ p : Nat.Primes, (p.val : ℝ) < S.bands.b₁ / S.bands.a₁ → p ∈ S_P := fun p hlt => by
    have hp_lt : p.val < P_a := Nat.cast_lt.mp (hlt.trans hP_a)
    exact hmem_SP p (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_range.mpr hp_lt)))))
  have hdiscr_mem : ∀ p : Nat.Primes, p.val ∣ (NumberField.discr (EM S.base M)).natAbs → p ∈ S_P :=
    fun p hd => hmem_SP p (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨p.property, hd, Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero _)⟩))))
  have ht_mem : ∀ p : Nat.Primes, C_p0 p.val (fun u => (q.t u : ℝ)) ≠ 0 → p ∈ S_P := fun p hne => by
    have hlt : p.val < P_t := by
      by_contra hge
      exact hne (ht_zero_ge p.val (not_lt.mp hge))
    exact hmem_SP p (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_range.mpr hlt)))
  have hmark_mem : ∀ v : FinPlace S.base.K₀,
      Real.log (max (v.abv (S.markP 0)) (v.abv (S.markP 1))) ≠ 0 → v.resPrime ∈ S_P := fun v hne =>
    hmem_SP v.resPrime (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨v, hmark_supp_fin.mem_toFinset.mpr hne, rfl⟩))
  let V_set : Finset (FinPlace (EM S.base M)) := S_P.biUnion (fun p : Nat.Primes => pPlaces (EM S.base M) p.val)
  let e : ℕ := Fintype.card F_data.G
  have he_pos : 0 < e := Fintype.card_pos_iff.mpr ⟨1⟩
  have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
  have h2m_pos : 0 < 2 * m₀ := by omega
  let πE : ↥V_set → FinPlace S.base.K₀ := fun v => v.1.comap (embK₀ToEM S.base M)
  let qSqInt : ℝ := ∑ k_idx : Fin (2 * m₀ + 1),
    (R_int (fun u => ((symTargetProfile F_data q.core q.trace q.orders m₀ k_idx 1 u ^ 2 : ℝ) : ℂ))).re
  let R_t : ℝ := (R_int (fun u => (SymPresentationResult.traceStep q.core q.trace u : ℂ))).re
  let B_t : ℝ := (B_int (fun u => (SymPresentationResult.traceStep q.core q.trace u : ℂ))).re
  let A_real_t : ℝ := A_real (SymPresentationResult.traceStep q.core q.trace)
  let C_p0_t_sum : ℝ := ∑ p ∈ S_P, C_p0 p.val (fun u => (q.t u : ℝ))
  let repCorr_v : ↥V_set → ℝ := fun v =>
    -S.bands.markMass * Real.log (max (v.1.abv (markPE S M 0)) (v.1.abv (markPE S M 1)))
  let G_v : ↥V_set → ℝ := fun v =>
    S.placeW (πE v) - C_p0 v.1.resPrime.val S.bands.aProfile / 2
  let C_p0_nt : ↥V_set → ℝ := fun v =>
    C_p0 v.1.resPrime.val (fun u => (2 * m₀ : ℝ) * (q.t u : ℝ))
  let δ_v : ↥V_set → ℝ := fun v => differentVal v.1.resPrime (EM S.base M)
  let D_v_sym : ↥V_set → ℝ := fun v =>
    (e : ℝ) * ((dynkinIndex (2 * m₀) : ℝ) * (G_v v + repCorr_v v) +
      (symRank (2 * m₀) : ℝ) * C_p0_nt v + (δ_v v / 2) * qSqInt)
  -- Key identity 1: `∑ v, n_v * δ_v = D_E F_data`
  have h_discr : ∑ v : ↥V_set, v.1.place.weight * δ_v v = D_E F_data := by
    have hfib : ∑ v : ↥V_set, v.1.place.weight * δ_v v =
        ∑ p ∈ S_P, differentVal p (EM S.base M) := by
      have hmap : ∀ v : ↥V_set, v.1.resPrime ∈ S_P := fun v => by
        obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp v.2
        have hpeq : v.1.resPrime = p := Subtype.ext (mem_pPlaces.mp hvp)
        rwa [hpeq]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : ↥V_set => v.1.resPrime)
        (t := S_P) (fun v _ => hmap v)]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hterm : ∑ v ∈ Finset.univ.filter (fun v : ↥V_set => v.1.resPrime = p),
          v.1.place.weight * δ_v v =
          (∑ v : ↥V_set, if v.1.resPrime = p then v.1.place.weight else 0) *
            differentVal p (EM S.base M) := by
        rw [← Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v hv => ?_
        dsimp only [δ_v]; rw [(Finset.mem_filter.mp hv).2]
      rw [hterm, sum_weight_V_fiber_prime S.base M S_P hp, one_mul]
    rw [hfib, D_E_adjoinCyclotomic_eq_logRootDiscr S.base hM_prime hM_odd hM_unram,
      ← sum_differentVal_eq_logRootDiscr (EM S.base M)]
    symm
    refine Finset.sum_bij_ne_zero (fun q _ _ => (⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩ : Nat.Primes))
      (fun q _ _ => hdiscr_mem ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩
        (Nat.dvd_of_mem_primeFactors q.2))
      (fun q₁ _ _ q₂ _ _ h => Subtype.ext (congrArg (fun x : Nat.Primes => x.val) h))
      (fun p hp hne => ?_)
      (fun _ _ _ => rfl)
    have hdvd : p.val ∣ (NumberField.discr (EM S.base M)).natAbs := by
      by_contra hndvd
      have hfac0 : (NumberField.discr (EM S.base M)).natAbs.factorization p.val = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hndvd
      apply hne
      rw [differentVal_eq_factorization, hfac0, Nat.cast_zero, zero_mul, zero_div]
    have hmem : p.val ∈ (NumberField.discr (EM S.base M)).natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨p.property, hdvd, Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero _)⟩
    exact ⟨⟨p.val, hmem⟩, Finset.mem_attach _ _, hne, Subtype.ext rfl⟩
  -- Key identity 2: `∑ v, n_v * C_p0_nt v = (2*m)^2 * C_p0_t_sum`
  have h_C_p0_nt_sum : ∑ v : ↥V_set, v.1.place.weight * C_p0_nt v =
      ((2 * m₀ : ℕ) : ℝ) ^ 2 * C_p0_t_sum := by
    have hmap : ∀ v : ↥V_set, v.1.resPrime ∈ S_P := fun v => by
      obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp v.2
      rwa [show v.1.resPrime = p from Subtype.ext (mem_pPlaces.mp hvp)]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : ↥V_set => v.1.resPrime)
      (t := S_P) (fun v _ => hmap v), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hscale : C_p0 p.val (fun u => (2 * m₀ : ℝ) * (q.t u : ℝ)) =
        ((2 * m₀ : ℕ) : ℝ) ^ 2 * C_p0 p.val (fun u => (q.t u : ℝ)) := by
      have := C_p0_scale p.val ((2 * m₀ : ℕ) : ℝ) (fun u => (q.t u : ℝ))
      simpa [Nat.cast_mul, Nat.cast_ofNat] using this
    have hterm : ∑ v ∈ Finset.univ.filter (fun v : ↥V_set => v.1.resPrime = p),
        v.1.place.weight * C_p0_nt v =
        (∑ v : ↥V_set, if v.1.resPrime = p then v.1.place.weight else 0) *
          C_p0 p.val (fun u => (2 * m₀ : ℝ) * (q.t u : ℝ)) := by
      rw [← Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv => ?_
      dsimp only [C_p0_nt]; rw [(Finset.mem_filter.mp hv).2]
    rw [hterm, sum_weight_V_fiber_prime S.base M S_P hp, one_mul, hscale]
  -- Key identity 3: `markHeightInt = S.bands.markMass * hMetric S.L_mat S.markP`
  have hmarkLogNorm_eq : mfr.markLogNormInt =
      S.bands.markMass *
        (𝔼 σ : S.base.K₀ →+* ℂ, (1 / 2 : ℝ) * Real.log (metricNormSq S.L_mat (fun j => σ (S.markP j)))) := by
    rw [mfr.hmarkLogNormInt_def]
    have hconst : ∀ c_idx : c.Cls, mfr.markLogNorm c_idx =
        (𝔼 σ : S.base.K₀ →+* ℂ, (1 / 2 : ℝ) * Real.log (metricNormSq S.L_mat (fun j => σ (S.markP j)))) :=
      fun c_idx => by
      rw [mfr.hmarkLogNorm_def]
      set σ₀ : Gal(EM S.base M / ℚ) := ((galEMEquivF S.base hM_prime hM_odd hM_unram).symm (classG c_idx))⁻¹
      let eτ : (EM S.base M →+* ℂ) ≃ (EM S.base M →+* ℂ) :=
        { toFun := fun τ => τ.comp σ₀.toRingHom
          invFun := fun τ => τ.comp σ₀⁻¹.toRingHom
          left_inv := fun τ => by ext x; simp
          right_inv := fun τ => by ext x; simp }
      have hmap_eq : ∀ τ : EM S.base M →+* ℂ,
          (P_cls c_idx).map τ = (markMatEM S M).map (eτ τ) := fun τ => by
        ext i j; rfl
      simp_rw [hmap_eq]
      rw [Equiv.sum_comp eτ (fun τ : EM S.base M →+* ℂ =>
        Real.log (Real.sqrt
          (‖((markMatEM S M).map τ * S.L_mat.map Complex.ofReal) 0 0‖ ^ 2 +
           ‖((markMatEM S M).map τ * S.L_mat.map Complex.ofReal) 0 1‖ ^ 2)))]
      have hterm : ∀ τ : EM S.base M →+* ℂ,
          Real.log (Real.sqrt
            (‖((markMatEM S M).map τ * S.L_mat.map Complex.ofReal) 0 0‖ ^ 2 +
             ‖((markMatEM S M).map τ * S.L_mat.map Complex.ofReal) 0 1‖ ^ 2)) =
          (1 / 2 : ℝ) * Real.log (metricNormSq S.L_mat (fun j => τ (embK₀ToEM S.base M (S.markP j)))) :=
        fun τ => by
        have hnorm : ‖((markMatEM S M).map τ * S.L_mat.map Complex.ofReal) 0 0‖ ^ 2 +
            ‖((markMatEM S M).map τ * S.L_mat.map Complex.ofReal) 0 1‖ ^ 2 =
            metricNormSq S.L_mat (fun j => τ (embK₀ToEM S.base M (S.markP j))) := by
          unfold metricNormSq rowNormSq
          have heq : ∀ j : Fin 2,
              ((markMatEM S M).map τ * S.L_mat.map Complex.ofReal) 0 j =
              ((fun i => τ (embK₀ToEM S.base M (S.markP i))) ᵥ* S.L_mat.map Complex.ofReal) j := fun j => by
            simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.map_apply,
              markMatEM_row0, Fin.sum_univ_two]
          rw [heq 0, heq 1]
        rw [hnorm, Real.log_sqrt (metricNormSq_nonneg S.L_mat _)]; ring
      simp_rw [hterm]
      rw [archAvg_embK₀ToEM S.base hM_prime h_unram_discr
        (fun z => (1 / 2 : ℝ) * Real.log (metricNormSq S.L_mat z)) S.markP]
      simp [Finset.expect_eq_sum_div_card]
    simp_rw [hconst, mul_right_comm _ (𝔼 _ : S.base.K₀ →+* ℂ, _), ← Finset.sum_mul,
      S.bands.sum_orders_pieceMass_eq_markMass q]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    exact mul_div_cancel_left₀ _ he_ne
  have hmarkFin_eq : -∑ v : ↥V_set, v.1.place.weight * repCorr_v v =
      S.bands.markMass * ∑ᶠ w : FinPlace S.base.K₀,
        w.place.weight * Real.log (max (w.abv (S.markP 0)) (w.abv (S.markP 1))) := by
    have hneg : -∑ v : ↥V_set, v.1.place.weight * repCorr_v v =
        S.bands.markMass * ∑ v : ↥V_set,
          v.1.place.weight * Real.log (max ((πE v).abv (S.markP 0)) ((πE v).abv (S.markP 1))) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [repCorr_v, πE, markPE]
      rw [FinPlace.abv_comap, FinPlace.abv_comap]
      ring
    rw [hneg]
    congr 1
    let W_set : Finset (FinPlace S.base.K₀) := S_P.biUnion (fun p : Nat.Primes => pPlaces S.base.K₀ p.val)
    have hmap : ∀ v : ↥V_set, πE v ∈ W_set := fun v => by
      obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp v.2
      refine Finset.mem_biUnion.mpr ⟨p, hp, mem_pPlaces.mpr ?_⟩
      dsimp only [πE]
      rw [FinPlace.resPrime_comap]
      exact mem_pPlaces.mp hvp
    rw [← Finset.sum_fiberwise_of_maps_to (g := πE) (t := W_set) (fun v _ => hmap v)]
    have hfib : ∀ w ∈ W_set,
        ∑ v ∈ Finset.univ.filter (fun v : ↥V_set => πE v = w),
          v.1.place.weight * Real.log (max ((πE v).abv (S.markP 0)) ((πE v).abv (S.markP 1))) =
        w.place.weight * Real.log (max (w.abv (S.markP 0)) (w.abv (S.markP 1))) := fun w hw => by
      obtain ⟨p, hp, hwp⟩ := Finset.mem_biUnion.mp hw
      have hw_mem : w.resPrime ∈ S_P := by
        rwa [show w.resPrime = p from Subtype.ext (mem_pPlaces.mp hwp)]
      have hterm : ∑ v ∈ Finset.univ.filter (fun v : ↥V_set => πE v = w),
          v.1.place.weight * Real.log (max ((πE v).abv (S.markP 0)) ((πE v).abv (S.markP 1))) =
          (∑ v : ↥V_set, if πE v = w then v.1.place.weight else 0) *
            Real.log (max (w.abv (S.markP 0)) (w.abv (S.markP 1))) := by
        rw [← Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [(Finset.mem_filter.mp hv).2]
      rw [hterm, sum_weight_V_fiber_comap S.base M S_P hw_mem]
    rw [Finset.sum_congr rfl hfib, eq_comm]
    refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
    simp only [Function.mem_support, ne_eq] at hw
    have hlog_ne : Real.log (max (w.abv (S.markP 0)) (w.abv (S.markP 1))) ≠ 0 :=
      fun h0 => hw (by rw [h0, mul_zero])
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨w.resPrime, hmark_mem w hlog_ne, mem_pPlaces.mpr rfl⟩)
  have hmarkHeight_eq : mfr.markLogNormInt - ∑ v : ↥V_set, v.1.place.weight * repCorr_v v =
      S.bands.markMass * hMetric S.L_mat S.markP := by
    rw [sub_eq_add_neg, hmarkLogNorm_eq, hmarkFin_eq, ← mul_add, hMetric]
  -- Key identity 4: `W_Q_t = W_Q q.t`
  have hW_Q_eq : A_real_t + B_t * R_t - C_p0_t_sum = W_Q (fun u => (q.t u : ℝ)) := by
    rw [W_Q_eq_explicit_of_isStepProfile ht_stepC]
    dsimp only [A_real_t, B_t, R_t, C_p0_t_sum]
    rw [q.trace_eq]
    congr 1
    symm
    have htsum_eq : (∑' p : ℕ, if p.Prime then C_p0 p (fun u => (q.t u : ℝ)) else 0) =
        ∑ p ∈ S_P.image (fun p : Nat.Primes => (p : ℕ)),
          if p.Prime then C_p0 p (fun u => (q.t u : ℝ)) else 0 := by
      refine tsum_eq_sum fun p hp => ?_
      split_ifs with hpp
      · by_contra hne
        exact hp (Finset.mem_image.mpr ⟨⟨p, hpp⟩, ht_mem ⟨p, hpp⟩ hne, rfl⟩)
      · rfl
    rw [htsum_eq, Finset.sum_image (f := fun p : ℕ => if p.Prime then C_p0 p (fun u => (q.t u : ℝ)) else 0)
      (g := fun p : Nat.Primes => (p : ℕ)) (fun a _ b _ h => Subtype.ext h)]
    refine Finset.sum_congr rfl fun p _ => by simp [p.property]
  -- Assemble `X : SymTransferInputs`
  let X : SymTransferInputs (2 * m₀) e ↥V_set pres.ιP pres.ιH :=
    { hn := h2m_pos
      he := he_pos
      n_v := fun v => v.1.place.weight
      G_v := G_v
      w_v := fun v => S.placeWeight (πE v)
      h_alpha := fun v => hMetric S.L_mat ((S.placeFlag (πE v)).alphaK S.base.K₀)
      δ_v := δ_v
      D_v_sym := D_v_sym
      repCorr_v := repCorr_v
      C_p0_nt := C_p0_nt
      D_E := D_E F_data
      h_discr := h_discr
      Δ_sym := (2 * m₀ : ℝ) * R_t
      B_sym := (e : ℝ) * (symRank (2 * m₀) : ℝ) * (2 * m₀ : ℝ) * B_t
      G_sym_val := G_sym (2 * m₀)
      L_inf := mfr.L_inf
      qSqInt := qSqInt
      B_t := B_t
      R_t := R_t
      A_real_t := A_real_t
      C_p0_t_sum := C_p0_t_sum
      C_P_val := C_P_form q.core (fun i => (q.orders i : ℝ)) (fun _ => ())
      D_P_val := D_P_plus q.core (fun i => (q.orders i : ℝ))
      markLogNormInt := mfr.markLogNormInt
      markHeightInt := mfr.markLogNormInt - ∑ v : ↥V_set, v.1.place.weight * repCorr_v v
      R_pkt := fun j => R_slot F_data (pres.q_pkt j)
      B_pkt := fun j => B_slot F_data (pres.q_pkt j)
      R2_pkt := fun j => R2_slot F_data (pres.q_pkt j)
      A_Gamma_pkt := fun j => A_Gamma F_data (pres.q_pkt j)
      C_pkt := fun j => C_slot F_data (pres.q_pkt j)
      W_pkt := fun j => W_energy F_data (pres.q_pkt j)
      leafEnergySum := fun j =>
        ∑ l : Fin pres.D.numLeaves, W_energy F_data (pres.d_leaf j l) / pres.D.leafShare l
      D_mult_int := mfr.D_mult_int
      logLambda := Real.log pres.Λ
      R_sc := fun h => R_slot F_data (pres.q_sc h)
      B_sc := fun h => B_slot F_data (pres.q_sc h)
      R2_sc := fun h => R2_slot F_data (pres.q_sc h)
      A_Gamma_sc := fun h => A_Gamma F_data (pres.q_sc h)
      C_sc := fun h => C_slot F_data (pres.q_sc h)
      h_D_v_sym := fun v => by dsimp only [D_v_sym]; rw [mul_div_cancel_left₀ _ he_ne]
      h_C_p0_nt_sum := h_C_p0_nt_sum
      h_ΔB_sym := by push_cast; ring
      h_L_inf := mfr.hL_inf_id
      h_markHeight := rfl
      h_multiset_sq := sum_R2_slot_pkt_eq pres
      h_W_pkt := fun j => W_energy_eq_explicit F_data (pres.hpkt_step j) }
  -- Assemble `frame : X.FiniteFrame (EM S.base M) (Fin (2 * m₀ + 1) ⊕ pres.ιH) (↥V_set × Fin (2 * m₀ + 1))`
  let frame : X.FiniteFrame (EM S.base M) (Fin (2 * m₀ + 1) ⊕ pres.ιH) (↥V_set × Fin (2 * m₀ + 1)) :=
    { rows := mfr.M
      G := fun _ => symTotalColMetric (2 * m₀) pres.ιH S.L_mat
      positive := fun _ => symTotalColMetric_posDef (2 * m₀) pres.ιH S.hL_det
      conjugate := fun _ i j => (symTotalColMetric_conj (2 * m₀) pres.ιH S.L_mat i j).symm
      admissible := fun σ y => by
        change framePacketSq σ (fun _ => Real.exp (-Real.log pres.Λ)) mfr.M y ≤ _
        rw [hΛ_eq]
        exact mfr.h_admissible σ y
      block := orderedBlockQuotient (EM S.base M) (2 * m₀) mfr.blockEquiv
      ranks := fun h => by
        cases h with
        | none => simp [orderedBlockQuotient, prependBlockRows, symBlockQuotient, SymTransferInputs.rank, symRank]
        | some h₀ => simp [orderedBlockQuotient, prependBlockRows, scalarBlockQuotient, SymTransferInputs.rank]
      metrics := fun h => by
        cases h with
        | none =>
          dsimp only [orderedBlockQuotient]
          rw [prependBlockRows_logVolume_symTotal S.hL_det]
          exact symBlockQuotient_logVolume (EM S.base M) (2 * m₀) pres.ιH S.hL_det
        | some h₀ =>
          dsimp only [orderedBlockQuotient]
          rw [prependBlockRows_logVolume_symTotal S.hL_det]
          exact scalarBlockQuotient_logVolume (EM S.base M) (2 * m₀) h₀ S.hL_det
      flag := fun p => orderedSymFlagQuotient (EM S.base M) (2 * m₀) mfr.blockEquiv
        (flagMatEM S M p.1.1) (flagMatEM_det S M p.1.1) p.2
      weight := fun p => X.n_v p.1 * X.w_v p.1 * ((p.2.val : ℝ) - (m₀ : ℝ))
      balanced := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun v _ => ?_
        simp only [orderedSymFlagQuotient, prependBlockRows, symFlagQuotient, Nat.cast_one, mul_one,
          ← Finset.mul_sum]
        have hzero : ∑ k_idx : Fin (2 * m₀ + 1), ((k_idx.val : ℝ) - (m₀ : ℝ)) = 0 := by
          have h := sum_centered_eq_zero (2 * m₀)
          have hdiv : ∀ k_idx : Fin (2 * m₀ + 1),
              ((k_idx.val : ℝ) - (m₀ : ℝ)) = (1 / 2 : ℝ) * (2 * (k_idx.val : ℝ) - ((2 * m₀ : ℕ) : ℝ)) := by
            intro k_idx; push_cast; ring
          simp_rw [hdiv, ← Finset.mul_sum, h, mul_zero]
        rw [hzero, mul_zero]
      flags := by
        rw [Fintype.sum_prod_type]
        unfold SymTransferInputs.flags
        refine Finset.sum_congr rfl fun v _ => ?_
        have hinner : ∑ k_idx : Fin (2 * m₀ + 1),
            X.n_v v * X.w_v v * ((k_idx.val : ℝ) - (m₀ : ℝ)) *
              (orderedSymFlagQuotient (EM S.base M) (2 * m₀) mfr.blockEquiv
                (flagMatEM S M v.1) (flagMatEM_det S M v.1) k_idx).logVolume
                (fun _ => symTotalColMetric (2 * m₀) pres.ιH S.L_mat) =
            X.n_v v * X.w_v v *
              ∑ k_idx : Fin (2 * m₀ + 1), ((k_idx.val : ℝ) - (m₀ : ℝ)) *
                symGSLogLen (2 * m₀) (X.h_alpha v) k_idx := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k_idx _ => ?_
          dsimp only [orderedSymFlagQuotient]
          rw [prependBlockRows_logVolume_symTotal S.hL_det,
            symFlagQuotient_logVolume (EM S.base M) (2 * m₀) pres.ιH
              (flagMatEM S M v.1) (flagMatEM_det S M v.1) k_idx S.hL_det,
            flagMatEM_logNorm_eq_hMetric S M v.1]
          change _ = X.n_v v * X.w_v v * (((k_idx.val : ℝ) - (m₀ : ℝ)) * _)
          ring
        rw [hinner]
        have hgs_sum : ∑ k_idx : Fin (2 * m₀ + 1), ((k_idx.val : ℝ) - (m₀ : ℝ)) *
            symGSLogLen (2 * m₀) (X.h_alpha v) k_idx =
            (dynkinIndex (2 * m₀) : ℝ) * X.h_alpha v := by
          unfold symGSLogLen
          have hrew : ∀ k_idx : Fin (2 * m₀ + 1),
              ((k_idx.val : ℝ) - (m₀ : ℝ)) *
                ((2 * (k_idx.val : ℝ) - ((2 * m₀ : ℕ) : ℝ)) * X.h_alpha v -
                  (1 / 2) * Real.log ((2 * m₀).choose k_idx.val)) =
              2 * (((k_idx.val : ℝ) - ((2 * m₀ : ℕ) : ℝ) / 2) ^ 2) * X.h_alpha v -
                (1 / 2) * (((k_idx.val : ℝ) - ((2 * m₀ : ℕ) : ℝ) / 2) *
                  Real.log ((2 * m₀).choose k_idx.val)) := by
            intro k_idx; push_cast; ring
          simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            sum_half_centered_mul_log_choose (2 * m₀), mul_zero, sub_zero]
          have hdyn := two_mul_sum_sq_half_centered_eq_dynkin (2 * m₀)
          rw [hdyn]
        rw [hgs_sum]; ring
      totalMass := sum_R_slot_pkt_eq pres }
  have hrealizes : ∀ h : frame.CalibratedGraphs, pres.Realizes (frame.transfer_of_calibrated_graphs h) :=
    fun h =>
      { discr := rfl
        radius := fun _ => rfl
        pktArch := fun _ => rfl
        pktEnergy := fun _ => rfl
        leaves := fun _ => rfl
        scRadius := fun _ => rfl
        scLog := fun _ => rfl
        scSq := fun _ => rfl
        scArch := fun _ => rfl
        scContact := fun _ => rfl
        archTrace := rfl
        marks := c.exact_cost
        frame := rfl
        det := mfr.hD_mult_le }
  exact ⟨{
    ε := ε
    hε := hε
    q := q
    M := M
    hM_prime := hM_prime
    hM_odd := hM_odd
    hM_unram := hM_unram
    c := c
    m := m₀
    J := J
    K := K
    hm := hm₀
    hJ := hJ
    hK := hK
    pres := pres
    hΛ := hΛ_eq
    hcost := hcost
    P_cls := P_cls
    hP_cls_eq := hP_cls_eq
    mfr := mfr
    S_P := S_P
    hbad_sub := hbad_sub
    ha_mem := ha_mem
    hdiscr_mem := hdiscr_mem
    ht_mem := ht_mem
    hmark_mem := hmark_mem
    V_set := V_set
    hV_set := rfl
    X := X
    frame := frame
    hframe_rows := rfl
    hframe_G := rfl
    hframe_block := fun _ => rfl
    hframe_flag := fun _ => rfl
    hframe_weight := fun _ => rfl
    hX_n_v := fun _ => rfl
    hX_G_v := fun _ => rfl
    hX_w_v := fun _ => rfl
    hX_h_alpha := fun _ => rfl
    hX_δ_v := fun _ => rfl
    hX_repCorr := fun _ => rfl
    hX_C_p0_nt := fun _ => rfl
    hX_D_E := rfl
    hX_Δ_sym := rfl
    hX_B_sym := rfl
    hX_G_sym := rfl
    hX_L_inf := rfl
    hX_D_mult := rfl
    hX_logLambda := rfl
    hX_R_pkt := fun _ => rfl
    hX_B_pkt := fun _ => rfl
    hX_C_pkt := fun _ => rfl
    hX_leaf := fun _ => rfl
    hX_R_sc := fun _ => rfl
    hX_B_sc := fun _ => rfl
    hX_C_sc := fun _ => rfl
    hX_qSqInt := by
      change (e : ℝ) * qSqInt = ∑ k_idx : Fin (2 * m₀ + 1),
        R2_slot F_data (symTargetProfile F_data q.core q.trace q.orders m₀ k_idx)
      dsimp only [qSqInt]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k_idx _ => ?_
      unfold R2_slot
      have hconst : ∀ g : F_data.G,
          symTargetProfile F_data q.core q.trace q.orders m₀ k_idx g =
            symTargetProfile F_data q.core q.trace q.orders m₀ k_idx 1 := fun _ => rfl
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    hX_markHeight := hmarkHeight_eq
    hX_W_Q := hW_Q_eq
    hX_archCost := S.bands.archCost_le_C_P_diag_add_D_P_max q
    hrealizes := hrealizes }, rfl⟩

/-- **Generic Conditional Spectral Inequality:** if `pf.frame.CalibratedGraphs` holds for a
`PresentedFrame S`, then the global two-band spectral height inequality holds up to `pf.ε`:
`∑ᶠ w, n_w * (W_w - w_w h_L(α_w)) ≤ markMass * h_L(P) + (1/2)(C_P_diag + D_P_max) + (1/2) ∑_p C_p^0(a) + pf.ε`. -/
theorem PresentedFrame.spectral_ineq_of_calibrated {S : TwoBandSpec}
    (pf : PresentedFrame S) (hcal : pf.frame.CalibratedGraphs) :
    (∑ᶠ w : FinPlace S.base.K₀, w.place.weight * S.placeNet w) ≤
      S.bands.markMass * hMetric S.L_mat S.markP +
      (1 / 2 : ℝ) * (S.bands.C_P_diag + S.bands.D_P_max) +
      (1 / 2 : ℝ) * (∑' p : ℕ, if p.Prime then C_p0 p S.bands.aProfile else 0) +
      pf.ε := by
  let D := pf.frame.transfer_of_calibrated_graphs hcal
  have hreal : pf.pres.Realizes D := pf.hrealizes hcal
  have hW_lt : |D.W_Q_t| ≤ pf.ε / 12 := by
    have heq : D.W_Q_t = W_Q (fun u => (pf.q.t u : ℝ)) := pf.hX_W_Q
    rw [heq]; exact pf.q.small.le
  have herr_le : D.totalErr / ((Fintype.card pf.F_data.G : ℝ) * (dynkinIndex (2 * pf.m) : ℝ)) ≤
      pf.ε / 2 :=
    pf.pres.normalized_error D hreal pf.hcost
  have htr := D.prop_E2transfer_of_small_errors hW_lt herr_le
  -- Sum of `C_p0 aProfile / 2` over `V_set` equals `(1/2) * ∑' p, if p.Prime then C_p0 p aProfile else 0`
  have hCp0_sum : ∑ v : ↥pf.V_set, D.n_v v * (C_p0 v.1.resPrime.val S.bands.aProfile / 2) =
      (1 / 2 : ℝ) * (∑' p : ℕ, if p.Prime then C_p0 p S.bands.aProfile else 0) := by
    have hmap : ∀ v : ↥pf.V_set, v.1.resPrime ∈ pf.S_P := fun v => by
      have hv2 : v.1 ∈ pf.S_P.biUnion (fun q : Nat.Primes => pPlaces (EM S.base pf.M) q.val) :=
        pf.hV_set ▸ v.2
      obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp hv2
      rwa [show v.1.resPrime = p from Subtype.ext (mem_pPlaces.mp hvp)]
    have hfib : ∑ v : ↥pf.V_set, D.n_v v * (C_p0 v.1.resPrime.val S.bands.aProfile / 2) =
        ∑ p ∈ pf.S_P, C_p0 p.val S.bands.aProfile / 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : ↥pf.V_set => v.1.resPrime)
        (t := pf.S_P) (fun v _ => hmap v)]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hterm : ∑ v ∈ Finset.univ.filter (fun v : ↥pf.V_set => v.1.resPrime = p),
          D.n_v v * (C_p0 v.1.resPrime.val S.bands.aProfile / 2) =
          (∑ v : ↥pf.V_set, if v.1.resPrime = p then v.1.place.weight else 0) *
            (C_p0 p.val S.bands.aProfile / 2) := by
        rw [← Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hnv : D.n_v v = v.1.place.weight := pf.hX_n_v v
        have hv_eq : v.1.resPrime = p := (Finset.mem_filter.mp hv).2
        rw [hnv, hv_eq]
      have hsum1 : ∑ v : ↥pf.V_set, (if v.1.resPrime = p then v.1.place.weight else 0) = 1 := by
        rw [Finset.sum_coe_sort pf.V_set (fun v => if v.resPrime = p then v.place.weight else 0),
          pf.hV_set, ← Finset.sum_coe_sort]
        exact sum_weight_V_fiber_prime S.base pf.M pf.S_P hp
      rw [hterm, hsum1, one_mul]
    rw [hfib]
    have htsum_eq : (∑' p : ℕ, if p.Prime then C_p0 p S.bands.aProfile else 0) =
        ∑ p ∈ pf.S_P.image (fun p : Nat.Primes => (p : ℕ)),
          if p.Prime then C_p0 p S.bands.aProfile else 0 := by
      refine tsum_eq_sum fun p hp => ?_
      split_ifs with hpp
      · by_contra hne
        have hlt : (p : ℝ) < S.bands.b₁ / S.bands.a₁ := by
          by_contra hge
          exact hne (S.bands.C_p0_aProfile_eq_zero_of_ratio_le (p := ⟨p, hpp⟩) (not_lt.mp hge))
        exact hp (Finset.mem_image.mpr ⟨⟨p, hpp⟩, pf.ha_mem ⟨p, hpp⟩ hlt, rfl⟩)
      · rfl
    rw [htsum_eq,
      Finset.sum_image (f := fun p : ℕ => if p.Prime then C_p0 p S.bands.aProfile else 0)
        (g := fun p : Nat.Primes => (p : ℕ)) (fun a _ b _ h => Subtype.ext h),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by simp [p.property]; ring
  -- Pull back `∑ v, n_v * S.placeNet (π v)` to `∑ᶠ w : FinPlace S.base.K₀, w.place.weight * S.placeNet w`
  have hnet_eq : ∑ v : ↥pf.V_set, D.n_v v * S.placeNet (v.1.comap (embK₀ToEM S.base pf.M)) =
      ∑ᶠ w : FinPlace S.base.K₀, w.place.weight * S.placeNet w := by
    symm
    refine sum_over_places (fun v : ↥pf.V_set => v.1.comap (embK₀ToEM S.base pf.M))
      (fun w => w.place.weight) S.placeNet D.n_v fun w hw => ?_
    have hw_mem : w.resPrime ∈ pf.S_P := by
      apply pf.hbad_sub
      by_contra hnot
      exact hw (S.placeNet_eq_zero_of_not_mem_badPrimes hnot)
    have hrew : ∑ v : ↥pf.V_set, (if v.1.comap (embK₀ToEM S.base pf.M) = w then D.n_v v else 0) =
        ∑ v : ↥pf.V_set, (if v.1.comap (embK₀ToEM S.base pf.M) = w then v.1.place.weight else 0) :=
      Finset.sum_congr rfl fun v _ => by
        have hnv : D.n_v v = v.1.place.weight := pf.hX_n_v v
        rw [hnv]
    rw [hrew, Finset.sum_coe_sort pf.V_set
      (fun v => if v.comap (embK₀ToEM S.base pf.M) = w then v.place.weight else 0),
      pf.hV_set, ← Finset.sum_coe_sort]
    exact sum_weight_V_fiber_comap S.base pf.M pf.S_P hw_mem
  have hnet_split : ∑ v : ↥pf.V_set, D.n_v v * (D.G_v v - D.w_v v * D.h_alpha v) =
      (∑ᶠ w : FinPlace S.base.K₀, w.place.weight * S.placeNet w) -
      (1 / 2 : ℝ) * (∑' p : ℕ, if p.Prime then C_p0 p S.bands.aProfile else 0) := by
    rw [← hnet_eq, ← hCp0_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hG : D.G_v v = S.placeW (v.1.comap (embK₀ToEM S.base pf.M)) -
        C_p0 v.1.resPrime.val S.bands.aProfile / 2 := pf.hX_G_v v
    have hw : D.w_v v = S.placeWeight (v.1.comap (embK₀ToEM S.base pf.M)) := pf.hX_w_v v
    have hh : D.h_alpha v =
        hMetric S.L_mat ((S.placeFlag (v.1.comap (embK₀ToEM S.base pf.M))).alphaK S.base.K₀) :=
      pf.hX_h_alpha v
    rw [hG, hw, hh]
    unfold TwoBandSpec.placeNet
    ring
  rw [hnet_split] at htr
  have hmh : D.markHeightInt = S.bands.markMass * hMetric S.L_mat S.markP := pf.hX_markHeight
  have hcorr : D.C_P_val + D.D_P_val ≤ S.bands.C_P_diag + S.bands.D_P_max := pf.hX_archCost
  linarith

end TwoBand.Core
