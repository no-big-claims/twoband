import TwoBand.Height.PacketCoordinates
import TwoBand.Volume.FrameRealization
import OAI.NumberTheory.Beal.Calibration.LatticeApproximation

/-!
# Metric and Volume Realization of the Global Packet Flag (§§9.4–9.6)

Turns `SymPresentationResult.packet_flag` (and its inductive `ScalarRouting.Plan`
constituents) into an explicit invertible coordinate matrix `M : Matrix pres.ιP ι E`
over any number field `E` equipped with a determinant-one real metric `L_mat ∈ SL₂(ℝ)`:

1. Row-space Hermitian metrics, operator norms, duality to `Volume.framePacketSq`,
   and the block-triangular determinant identity `det T_b * det (L_b * R_comp) = 1`.
2. Purely algebraic matrix realization of every `ScalarRouting.Plan` with exact
   `±1` level determinants and uniform operator norm bound `≤ 2 ^ P.card`.
3. Symmetric quotient metric `symMetricMatrix`, exact orthonormal monomial bases
   via `symPowMat_gramSchmidt_metric_L`, and simultaneous rational approximation
   via `OAI.NumberTheory.Beal.ArchApprox.approximate`.
4. Global packet-flag matrix assembly (`supplied`, `interlaced_common_flag`, `absorbed`,
   `merge_cut`) with uniform operator norm bound `Λ_unif` independent of `m` and `X`,
   exact unit volume ratio at the orthonormal limit, and `D_mult_int ≤ L_inf + 1`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Height.MetricFlag

open scoped BigOperators Classical Matrix Real Topology ComplexConjugate ComplexOrder MatrixOrder
open Filter Matrix NumberField TwoBand.Volume TwoBand.Height.ScalarRouting
open TwoBand.Height.FilteredExchange

/-! ## Section 1 · Row-Space Metrics, Duality, and Block-Triangular Volume Identity -/

section LinearAlgebraHelpers

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- Squared norm of a row vector `v : I → ℂ` in a Hermitian row-metric matrix `Q`. -/
def rowNormSq (Q : Matrix I I ℂ) (v : I → ℂ) : ℝ :=
  (v ⬝ᵥ (Q *ᵥ star v)).re

lemma rowNormSq_one [DecidableEq I] (v : I → ℂ) : rowNormSq (1 : Matrix I I ℂ) v = ∑ i, ‖v i‖ ^ 2 := by
  unfold rowNormSq
  simp only [Matrix.one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
    Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma rowNormSq_nonneg {Q : Matrix I I ℂ} (hQ : Q.PosSemidef) (v : I → ℂ) :
    0 ≤ rowNormSq Q v := by
  have hT : Qᵀ.PosSemidef := hQ.transpose
  have h1 := hT.dotProduct_mulVec_nonneg v
  have heq : v ⬝ᵥ (Q *ᵥ star v) = star v ⬝ᵥ (Qᵀ *ᵥ v) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  unfold rowNormSq
  rw [heq]
  exact (Complex.nonneg_iff.mp h1).1

lemma rowNormSq_conjTranspose_mul_self (R : Matrix I J ℂ) (v : I → ℂ) :
    rowNormSq (R * Rᴴ) v = ∑ j : J, ‖(v ᵥ* R) j‖ ^ 2 := by
  unfold rowNormSq
  have hstar : star (v ᵥ* R) = Rᴴ *ᵥ star v := by
    ext j
    simp only [Pi.star_apply, vecMul, mulVec, dotProduct, star_sum, star_mul',
      Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hvec : (v ᵥ* R) ⬝ᵥ star (v ᵥ* R) = v ⬝ᵥ ((R * Rᴴ) *ᵥ star v) := by
    calc (v ᵥ* R) ⬝ᵥ star (v ᵥ* R)
        = (v ᵥ* R) ⬝ᵥ (Rᴴ *ᵥ star v) := by rw [hstar]
      _ = v ⬝ᵥ (R *ᵥ (Rᴴ *ᵥ star v)) := (dotProduct_mulVec v R (Rᴴ *ᵥ star v)).symm
      _ = v ⬝ᵥ ((R * Rᴴ) *ᵥ star v) := by rw [mulVec_mulVec]
  rw [← hvec]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re]

lemma rowNormSq_fromBlocks_diag {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (Q₁ : Matrix I₁ I₁ ℂ) (Q₂ : Matrix I₂ I₂ ℂ) (v : I₁ ⊕ I₂ → ℂ) :
    rowNormSq (Matrix.fromBlocks Q₁ 0 0 Q₂) v =
      rowNormSq Q₁ (v ∘ Sum.inl) + rowNormSq Q₂ (v ∘ Sum.inr) := by
  unfold rowNormSq
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Complex.add_re,
    Function.comp_apply, Pi.star_apply]

/-- Row-space operator norm bound `‖v ᵥ* M‖_{Q₂} ≤ C * ‖v‖_{Q₁}`. -/
def OpNormLe (Q₁ : Matrix I I ℂ) (Q₂ : Matrix J J ℂ) (M : Matrix I J ℂ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ v : I → ℂ, rowNormSq Q₂ (v ᵥ* M) ≤ C ^ 2 * rowNormSq Q₁ v

lemma OpNormLe.id [DecidableEq I] {Q : Matrix I I ℂ} :
    OpNormLe Q Q (1 : Matrix I I ℂ) 1 := by
  refine ⟨zero_le_one, fun v => ?_⟩
  simp only [vecMul_one, one_pow, one_mul, le_refl]

lemma OpNormLe.mono {Q₁ : Matrix I I ℂ} {Q₂ : Matrix J J ℂ} {M : Matrix I J ℂ}
    {C₁ C₂ : ℝ} (hQ₁ : Q₁.PosSemidef) (h : OpNormLe Q₁ Q₂ M C₁) (hle : C₁ ≤ C₂) :
    OpNormLe Q₁ Q₂ M C₂ := by
  refine ⟨h.1.trans hle, fun v => (h.2 v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 hle 2) (rowNormSq_nonneg hQ₁ v)

lemma OpNormLe.comp {Q₁ : Matrix I I ℂ} {Q₂ : Matrix J J ℂ} {Q₃ : Matrix K K ℂ}
    {M₁ : Matrix I J ℂ} {M₂ : Matrix J K ℂ} {C₁ C₂ : ℝ}
    (h₁ : OpNormLe Q₁ Q₂ M₁ C₁) (h₂ : OpNormLe Q₂ Q₃ M₂ C₂) :
    OpNormLe Q₁ Q₃ (M₁ * M₂) (C₁ * C₂) := by
  refine ⟨mul_nonneg h₁.1 h₂.1, fun v => ?_⟩
  rw [← vecMul_vecMul]
  calc rowNormSq Q₃ ((v ᵥ* M₁) ᵥ* M₂)
      ≤ C₂ ^ 2 * rowNormSq Q₂ (v ᵥ* M₁) := h₂.2 (v ᵥ* M₁)
    _ ≤ C₂ ^ 2 * (C₁ ^ 2 * rowNormSq Q₁ v) := mul_le_mul_of_nonneg_left (h₁.2 v) (sq_nonneg C₂)
    _ = (C₁ * C₂) ^ 2 * rowNormSq Q₁ v := by ring

lemma OpNormLe.fromBlocks_diag {I₁ I₂ J₁ J₂ : Type*}
    [Fintype I₁] [Fintype I₂] [Fintype J₁] [Fintype J₂]
    {Q₁ : Matrix I₁ I₁ ℂ} {Q₂ : Matrix I₂ I₂ ℂ}
    {R₁ : Matrix J₁ J₁ ℂ} {R₂ : Matrix J₂ J₂ ℂ}
    (hQ₁ : Q₁.PosSemidef) (hQ₂ : Q₂.PosSemidef)
    {M₁ : Matrix I₁ J₁ ℂ} {M₂ : Matrix I₂ J₂ ℂ} {C₁ C₂ : ℝ}
    (h₁ : OpNormLe Q₁ R₁ M₁ C₁) (h₂ : OpNormLe Q₂ R₂ M₂ C₂) :
    OpNormLe (Matrix.fromBlocks Q₁ 0 0 Q₂) (Matrix.fromBlocks R₁ 0 0 R₂)
      (Matrix.fromBlocks M₁ 0 0 M₂) (max C₁ C₂) := by
  have hmax_nn : 0 ≤ max C₁ C₂ := h₁.1.trans (le_max_left _ _)
  refine ⟨hmax_nn, fun v => ?_⟩
  have h1 : (v ᵥ* Matrix.fromBlocks M₁ 0 0 M₂) ∘ Sum.inl = (v ∘ Sum.inl) ᵥ* M₁ := by
    ext j
    simp [vecMul, dotProduct, Fintype.sum_sum_type]
  have h2 : (v ᵥ* Matrix.fromBlocks M₁ 0 0 M₂) ∘ Sum.inr = (v ∘ Sum.inr) ᵥ* M₂ := by
    ext j
    simp [vecMul, dotProduct, Fintype.sum_sum_type]
  rw [rowNormSq_fromBlocks_diag, rowNormSq_fromBlocks_diag, h1, h2, mul_add]
  refine add_le_add ?_ ?_
  · exact (h₁.2 _).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ h₁.1 (le_max_left _ _) 2) (rowNormSq_nonneg hQ₁ _))
  · exact (h₂.2 _).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ h₂.1 (le_max_right _ _) 2) (rowNormSq_nonneg hQ₂ _))

lemma OpNormLe.reindex {I' J' : Type*} [Fintype I'] [Fintype J']
    {Q₁ : Matrix I I ℂ} {Q₂ : Matrix J J ℂ} {M : Matrix I J ℂ} {C : ℝ}
    (eI : I ≃ I') (eJ : J ≃ J') (h : OpNormLe Q₁ Q₂ M C) :
    OpNormLe (Q₁.reindex eI eI) (Q₂.reindex eJ eJ) (M.reindex eI eJ) C := by
  refine ⟨h.1, fun v => ?_⟩
  have hvm : (v ᵥ* M.reindex eI eJ) ∘ eJ = (v ∘ eI) ᵥ* M := by
    ext j
    simp only [Function.comp_apply, vecMul, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp eI]
    refine Finset.sum_congr rfl fun i _ => by simp
  have hL : rowNormSq (Q₂.reindex eJ eJ) (v ᵥ* M.reindex eI eJ) =
      rowNormSq Q₂ ((v ∘ eI) ᵥ* M) := by
    unfold rowNormSq
    rw [← hvm]
    simp only [dotProduct, mulVec, Matrix.reindex_apply, Matrix.submatrix_apply, Function.comp_apply,
      Pi.star_apply]
    rw [← Equiv.sum_comp eJ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← Equiv.sum_comp eJ]
    refine Finset.sum_congr rfl fun j' _ => by simp
  have hR : rowNormSq (Q₁.reindex eI eI) v = rowNormSq Q₁ (v ∘ eI) := by
    unfold rowNormSq
    simp only [dotProduct, mulVec, Matrix.reindex_apply, Matrix.submatrix_apply, Function.comp_apply,
      Pi.star_apply]
    rw [← Equiv.sum_comp eI]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← Equiv.sum_comp eI]
    refine Finset.sum_congr rfl fun i' _ => by simp
  rw [hL, hR]
  exact h.2 (v ∘ eI)

lemma OpNormLe.of_equiv [DecidableEq I] [DecidableEq J] {e : I ≃ J} :
    OpNormLe (1 : Matrix I I ℂ) (1 : Matrix J J ℂ)
      (Matrix.of fun i j => if e i = j then (1 : ℂ) else 0) 1 := by
  refine ⟨zero_le_one, fun v => ?_⟩
  rw [rowNormSq_one, rowNormSq_one, one_pow, one_mul]
  have hvec : ∀ j : J, (v ᵥ* Matrix.of fun i j => if e i = j then (1 : ℂ) else 0) j = v (e.symm j) := by
    intro j
    simp only [vecMul, dotProduct, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (e.symm j)]
    · simp
    · intro i _ hne
      rw [ite_eq_right]
      intro heq
      exact hne (e.injective (by simpa using heq))
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  simp_rw [hvec]
  exact (Equiv.sum_comp e.symm (fun i => ‖v i‖ ^ 2)).le

/-- Cauchy–Schwarz for finite complex dot products. -/
lemma norm_dotProduct_sq_le (a b : J → ℂ) :
    ‖a ⬝ᵥ b‖ ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * (∑ j, ‖b j‖ ^ 2) := by
  have h1 : ‖a ⬝ᵥ b‖ ≤ ∑ j, ‖a j‖ * ‖b j‖ := by
    calc ‖∑ j, a j * b j‖ ≤ ∑ j, ‖a j * b j‖ := norm_sum_le _ _
      _ = ∑ j, ‖a j‖ * ‖b j‖ := Finset.sum_congr rfl fun j _ => norm_mul _ _
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset J) (fun j => ‖a j‖) (fun j => ‖b j‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- Duality from row-space operator norm `OpNormLe 1 G⁻¹ M Λ` to the column-space
weighted frame admissibility inequality `∑ i, Λ⁻² ‖(M *ᵥ y) i‖² ≤ (star y ⬝ᵥ G *ᵥ y).re`. -/
theorem frame_admissible_of_opNormLe [DecidableEq I] [DecidableEq J] {G : Matrix J J ℂ} (hG : G.PosDef)
    {M : Matrix I J ℂ} {Λ : ℝ} (hΛ : 0 < Λ) (hop : OpNormLe 1 G⁻¹ M Λ) (y : J → ℂ) :
    ∑ i : I, Real.exp (-Real.log Λ) ^ 2 * ‖(M *ᵥ y) i‖ ^ 2 ≤ (star y ⬝ᵥ G *ᵥ y).re := by
  have hexp : Real.exp (-Real.log Λ) = Λ⁻¹ := by rw [Real.exp_neg, Real.exp_log hΛ]
  rw [hexp, ← Finset.mul_sum]
  suffices hraw : ∑ i : I, ‖(M *ᵥ y) i‖ ^ 2 ≤ Λ ^ 2 * (star y ⬝ᵥ G *ᵥ y).re by
    calc (Λ⁻¹) ^ 2 * ∑ i, ‖(M *ᵥ y) i‖ ^ 2
        ≤ (Λ⁻¹) ^ 2 * (Λ ^ 2 * (star y ⬝ᵥ G *ᵥ y).re) :=
          mul_le_mul_of_nonneg_left hraw (sq_nonneg _)
      _ = (star y ⬝ᵥ G *ᵥ y).re := by field_simp [hΛ.ne']
  set S : ℝ := ∑ i : I, ‖(M *ᵥ y) i‖ ^ 2
  by_cases hS : S = 0
  · rw [hS]
    have hnn : 0 ≤ (star y ⬝ᵥ G *ᵥ y).re :=
      (Complex.nonneg_iff.mp (hG.posSemidef.dotProduct_mulVec_nonneg y)).1
    exact mul_nonneg (sq_nonneg Λ) hnn
  have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hS)
  let R : Matrix J J ℂ := CFC.sqrt G
  have hR_psd : R.PosSemidef := (CFC.sqrt_nonneg G).posSemidef
  have hR_sq : R * R = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hR_herm : Rᴴ = R := hR_psd.isHermitian.eq
  have hR_unit : IsUnit R := by
    have hdet : R.det * R.det = G.det := by rw [← Matrix.det_mul, hR_sq]
    have hRdet : R.det ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hdet; exact hG.det_pos.ne' hdet.symm
    exact (Matrix.isUnit_iff_isUnit_det R).mpr (isUnit_iff_ne_zero.mpr hRdet)
  have hR_mul_inv : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit)
  have hR_inv_sq : R⁻¹ * (R⁻¹)ᴴ = G⁻¹ := by
    have hinv_herm : (R⁻¹)ᴴ = R⁻¹ := by
      rw [Matrix.conjTranspose_nonsing_inv, hR_herm]
    rw [hinv_herm, ← Matrix.mul_inv_rev, hR_sq]
  let v : I → ℂ := star (M *ᵥ y)
  have hv_norm : rowNormSq (1 : Matrix I I ℂ) v = S := by
    rw [rowNormSq_one]
    refine Finset.sum_congr rfl fun i _ => by simp [v]
  have hdot : v ⬝ᵥ (M *ᵥ y) = (S : ℂ) := by
    simp only [v, S, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_sum]
  have hfactor : v ⬝ᵥ (M *ᵥ y) = ((v ᵥ* M) ᵥ* R⁻¹) ⬝ᵥ (R *ᵥ y) := by
    symm
    calc ((v ᵥ* M) ᵥ* R⁻¹) ⬝ᵥ (R *ᵥ y)
        = (((v ᵥ* M) ᵥ* R⁻¹) ᵥ* R) ⬝ᵥ y := dotProduct_mulVec _ _ _
      _ = ((v ᵥ* M) ᵥ* (R⁻¹ * R)) ⬝ᵥ y := by rw [vecMul_vecMul]
      _ = (v ᵥ* M) ⬝ᵥ y := by rw [hR_mul_inv, vecMul_one]
      _ = v ⬝ᵥ (M *ᵥ y) := (dotProduct_mulVec _ _ _).symm
  have ha_sq : ∑ j : J, ‖((v ᵥ* M) ᵥ* R⁻¹) j‖ ^ 2 = rowNormSq G⁻¹ (v ᵥ* M) := by
    rw [← hR_inv_sq, rowNormSq_conjTranspose_mul_self]
  have hb_sq : ∑ j : J, ‖(R *ᵥ y) j‖ ^ 2 = (star y ⬝ᵥ G *ᵥ y).re := by
    have h1 : (star y ⬝ᵥ (Rᴴ * R) *ᵥ y).re = ∑ j : J, ‖(R *ᵥ y) j‖ ^ 2 := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← h1, hR_herm, hR_sq]
  have hcs := norm_dotProduct_sq_le ((v ᵥ* M) ᵥ* R⁻¹) (R *ᵥ y)
  rw [← hfactor, hdot, Complex.norm_real, Real.norm_of_nonneg hS_pos.le, ha_sq, hb_sq] at hcs
  have hrow := hop.2 v
  rw [hv_norm] at hrow
  have hnn : 0 ≤ (star y ⬝ᵥ G *ᵥ y).re :=
    (Complex.nonneg_iff.mp (hG.posSemidef.dotProduct_mulVec_nonneg y)).1
  have hS2 : S ^ 2 ≤ (Λ ^ 2 * S) * (star y ⬝ᵥ G *ᵥ y).re :=
    hcs.trans (mul_le_mul_of_nonneg_right hrow hnn)
  nlinarith

/-- Row-space volume `√‖det (P * Q * Pᴴ)‖` of a row matrix `P` in row metric `Q`. -/
def rowVol (Q : Matrix I I ℂ) (P : Matrix K I ℂ) : ℝ :=
  Real.sqrt ‖(P * Q * Pᴴ).det‖

lemma rowVol_nonneg (Q : Matrix I I ℂ) (P : Matrix K I ℂ) : 0 ≤ rowVol Q P :=
  Real.sqrt_nonneg _

lemma rowVol_mul_left (Q : Matrix I I ℂ) (T : Matrix K K ℂ) (P : Matrix K I ℂ) :
    rowVol Q (T * P) = ‖T.det‖ * rowVol Q P := by
  unfold rowVol
  have h1 : (T * P) * Q * (T * P)ᴴ = T * (P * Q * Pᴴ) * Tᴴ := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_mul,
    norm_star,
    show ‖T.det‖ * ‖(P * Q * Pᴴ).det‖ * ‖T.det‖ = ‖T.det‖ ^ 2 * ‖(P * Q * Pᴴ).det‖ by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma rowVol_one_square (T : Matrix I I ℂ) : rowVol (1 : Matrix I I ℂ) T = ‖T.det‖ := by
  unfold rowVol
  rw [Matrix.mul_one, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star,
    ← sq, Real.sqrt_sq (norm_nonneg _)]

lemma log_rowVol_eq_frameLogGram (G : Matrix I I ℂ) (P : Matrix K I ℂ) :
    Real.log (rowVol G⁻¹ P) = frameLogGram G P := by
  unfold rowVol frameLogGram
  rw [Real.log_sqrt (norm_nonneg _)]

lemma rowVol_fromBlocks_diag {I₁ I₂ K₁ K₂ : Type*}
    [Fintype I₁] [Fintype I₂] [Fintype K₁] [Fintype K₂]
    (Q₁ : Matrix I₁ I₁ ℂ) (Q₂ : Matrix I₂ I₂ ℂ)
    (P₁ : Matrix K₁ I₁ ℂ) (P₂ : Matrix K₂ I₂ ℂ) :
    rowVol (Matrix.fromBlocks Q₁ 0 0 Q₂) (Matrix.fromBlocks P₁ 0 0 P₂) =
      rowVol Q₁ P₁ * rowVol Q₂ P₂ := by
  unfold rowVol
  have hmul :
      Matrix.fromBlocks P₁ 0 0 P₂ * Matrix.fromBlocks Q₁ 0 0 Q₂ *
        (Matrix.fromBlocks P₁ 0 0 P₂)ᴴ =
      Matrix.fromBlocks (P₁ * Q₁ * P₁ᴴ) 0 0 (P₂ * Q₂ * P₂ᴴ) := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  rw [hmul, ← Real.sqrt_mul (norm_nonneg _), ← norm_mul]
  congr 2
  convert Matrix.det_fromBlocks_zero₂₁ (P₁ * Q₁ * P₁ᴴ) 0 (P₂ * Q₂ * P₂ᴴ)

/-- For a square invertible prefix block `P₁₁`, `rowVol` splits multiplicatively on
block lower-triangular matrices `fromBlocks P₁₁ 0 P₂₁ P₂₂`. -/
lemma rowVol_fromBlocks_lower_square {I₁ I₂ K₂ : Type*}
    [Fintype I₁] [Fintype I₂] [Fintype K₂]
    (Q₁ : Matrix I₁ I₁ ℂ) (Q₂ : Matrix I₂ I₂ ℂ)
    (P₁₁ : Matrix I₁ I₁ ℂ) (hP₁₁ : P₁₁.det ≠ 0)
    (P₂₁ : Matrix K₂ I₁ ℂ) (P₂₂ : Matrix K₂ I₂ ℂ) :
    rowVol (Matrix.fromBlocks Q₁ 0 0 Q₂) (Matrix.fromBlocks P₁₁ 0 P₂₁ P₂₂) =
      rowVol Q₁ P₁₁ * rowVol Q₂ P₂₂ := by
  have hfac : Matrix.fromBlocks P₁₁ 0 P₂₁ P₂₂ =
      Matrix.fromBlocks (1 : Matrix I₁ I₁ ℂ) 0 (P₂₁ * P₁₁⁻¹) (1 : Matrix K₂ K₂ ℂ) *
      Matrix.fromBlocks P₁₁ 0 0 P₂₂ := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP₁₁), Matrix.mul_one]
  rw [hfac, rowVol_mul_left, rowVol_fromBlocks_diag]
  have hdet : (Matrix.fromBlocks (1 : Matrix I₁ I₁ ℂ) 0 (P₂₁ * P₁₁⁻¹) (1 : Matrix K₂ K₂ ℂ)).det = 1 := by
    have h1 := Matrix.det_fromBlocks_zero₁₂ (1 : Matrix I₁ I₁ ℂ) (P₂₁ * P₁₁⁻¹) (1 : Matrix K₂ K₂ ℂ)
    rw [Matrix.det_one, Matrix.det_one, mul_one] at h1
    convert h1
  convert one_mul (rowVol Q₁ P₁₁ * rowVol Q₂ P₂₂)
  rw [show (1 : ℝ) = ‖(1 : ℂ)‖ from norm_one.symm]
  congr 1
  convert hdet

/-- **Block-triangular right-inverse determinant identity:**
if `T * L` is lower-triangular with `1`s on the diagonal when right-multiplied by a fixed
right-inverse `R_comp`, then `T.det * (L * R_comp).det = 1`. -/
theorem det_mul_det_rightInv_eq_one {R : Type*} [CommRing R] {m : ℕ} {Idx : Type*} [Fintype Idx]
    (T : Matrix (Fin m) (Fin m) R) (L : Matrix (Fin m) Idx R) (R_comp : Matrix Idx (Fin m) R)
    (hupper : ∀ i j : Fin m, i < j → ((T * L) * R_comp) i j = 0)
    (hdiag : ∀ i : Fin m, ((T * L) * R_comp) i i = 1) :
    T.det * (L * R_comp).det = 1 := by
  rw [← Matrix.det_mul, ← Matrix.mul_assoc]
  have htri : ((T * L) * R_comp).IsLowerTriangular := fun i j hij => hupper i j hij
  rw [Matrix.det_of_isLowerTriangular ((T * L) * R_comp) htri]
  exact Finset.prod_eq_one fun i _ => hdiag i

end LinearAlgebraHelpers

/-! ## Section 2 · Purely Algebraic Matrix Realization of `ScalarRouting.Plan` -/

section ScalarPlanMatrix

variable {E G : Type} [Field E]

/-- Canonical 0- or 1-dimensional space underlying every `ScalarRouting.Plan`. -/
def optDim (s : Option (Profile G)) : ℕ :=
  match s with
  | none => 0
  | some _ => 1

def optProf : (s : Option (Profile G)) → Fin (optDim s) → Profile G
  | none => Fin.elim0
  | some p => fun _ => p

def optSpace (E : Type) [Field E] : Option (Profile G) → Space E G
  | none => empty E G
  | some p => line E p

lemma optSpace_injective : Function.Injective (optSpace (G := G) E) := by
  intro s₁ s₂ h
  cases s₁ with
  | none =>
    cases s₂ with
    | none => rfl
    | some p =>
      exfalso
      have hV : (Fin 0 → E) = E := congrArg Space.V h
      have hsub : Subsingleton E := hV ▸ (inferInstance : Subsingleton (Fin 0 → E))
      exact zero_ne_one (Subsingleton.elim (0 : E) 1)
  | some p =>
    cases s₂ with
    | none =>
      exfalso
      have hV : E = (Fin 0 → E) := congrArg Space.V h
      have hsub : Subsingleton E := hV.symm ▸ (inferInstance : Subsingleton (Fin 0 → E))
      exact zero_ne_one (Subsingleton.elim (0 : E) 1)
    | some q =>
      congr 1
      funext g u
      have hL : (line E p).level = (line E q).level :=
        eq_of_heq (by
          have h' : HEq (line E p).level (line E q).level := by
            change HEq (optSpace E (some p)).level (optSpace E (some q)).level
            rw [h]
          exact h')
      have hle : ∀ a b : Profile G, (line E a).level = (line E b).level → a g u ≤ b g u := by
        intro a b hab
        have hm1 : (1 : E) ∈ (line E a).level (g, u, a g u) := by
          rw [line_mem]; intro hlt; exact (lt_irrefl _ hlt).elim
        rw [hab, line_mem] at hm1
        by_contra hnot
        exact one_ne_zero (hm1 (lt_of_not_ge hnot))
      exact le_antisymm (hle p q hL) (hle q p hL.symm)

lemma plan_is_optSpace {U A : Space E G} {P R : Multiset (Profile G)}
    (h : Plan U P A R) :
    (∃ sU : Option (Profile G), U = optSpace E sU) ∧
    (∃ sA : Option (Profile G), A = optSpace E sA) := by
  induction h with
  | start_empty => exact ⟨⟨none, rfl⟩, ⟨none, rfl⟩⟩
  | start_line p => exact ⟨⟨some p, rfl⟩, ⟨some p, rfl⟩⟩
  | supply_mk p => exact ⟨⟨none, rfl⟩, ⟨some p, rfl⟩⟩
  | absorb_mk p => exact ⟨⟨some p, rfl⟩, ⟨none, rfl⟩⟩
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | compareThen _ _ _ _ => exact ⟨⟨some _, rfl⟩, ⟨some _, rfl⟩⟩

/-- Concrete finite-matrix realization of a scalar flag transformation with exact
`±1` level transition determinants and operator norm `≤ 2 ^ c`. -/
structure ScalarFlagMatrix (E G : Type) [Field E] {n : ℕ}
    (inProf outProf : Fin n → Profile G) (c : ℕ) where
  M : Matrix (Fin n) (Fin n) E
  M_inv : Matrix (Fin n) (Fin n) E
  h_mul : M * M_inv = 1
  h_inv_mul : M_inv * M = 1
  h_norm : ∀ σ : E →+* ℂ, OpNormLe 1 1 (M.map σ) ((2 : ℝ) ^ c)
  h_level : ∀ (g : G) (u l : ℝ),
    let inAct := {i : Fin n // l ≤ inProf i g u}
    let outAct := {j : Fin n // l ≤ outProf j g u}
    ∃ (e : outAct ≃ inAct)
      (T : Matrix outAct inAct E) (T_inv : Matrix inAct outAct E),
      T * T_inv = 1 ∧ T_inv * T = 1 ∧
      ((T.submatrix id e).det = 1 ∨ (T.submatrix id e).det = -1) ∧
      (∀ (j : outAct) (k : Fin n), j.1 < k →
        (∑ i : inAct, T j i * M i.1 k) = 0) ∧
      (∀ (j : outAct),
        (∑ i : inAct, T j i * M i.1 j.1) = 1)

private def subtypeEquivOfFun {α β : Type*} (e : α ≃ β) {P : α → Prop} {Q : β → Prop}
    (hPQ : ∀ a, Q (e a) ↔ P a) : {a // P a} ≃ {b // Q b} where
  toFun a := ⟨e a.1, (hPQ a.1).mpr a.2⟩
  invFun b := ⟨e.symm b.1, (hPQ (e.symm b.1)).mp (by simpa using b.2)⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)

private def sumSubtypeEquiv {α β : Type*} {P : α → Prop} {Q : β → Prop} :
    {a // P a} ⊕ {b // Q b} ≃ {x : α ⊕ β // Sum.elim P Q x} where
  toFun := Sum.elim (fun a => ⟨Sum.inl a.1, a.2⟩) (fun b => ⟨Sum.inr b.1, b.2⟩)
  invFun x := match x with
    | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, ha⟩
    | ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, hb⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨a | b, h⟩ <;> rfl

namespace ScalarFlagMatrix

/-- Identity scalar flag matrix (`c = 0`). -/
def refl {n : ℕ} (p : Fin n → Profile G) : ScalarFlagMatrix E G p p 0 where
  M := 1
  M_inv := 1
  h_mul := Matrix.one_mul 1
  h_inv_mul := Matrix.one_mul 1
  h_norm := fun σ => by
    have h1 : (1 : Matrix (Fin n) (Fin n) E).map σ = (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j; simp [Matrix.one_apply]
    rw [h1, pow_zero]
    exact OpNormLe.id
  h_level := fun g u l => by
    refine ⟨Equiv.refl _, 1, 1, Matrix.one_mul 1, Matrix.one_mul 1, Or.inl (by simp), ?_, ?_⟩
    · intro j k hjk
      rw [Finset.sum_eq_single j]
      · simp [hjk.ne]
      · intro i _ hij; simp [Matrix.one_apply, hij.symm]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    · intro j
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Matrix.one_apply, hij.symm]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot

/-- Reindex input coordinates by a permutation `σ_in : Fin n ≃ Fin n` (zero cost, norm `1`). -/
def permIn {n : ℕ} {p q : Fin n → Profile G} {c : ℕ}
    (σ_in : Fin n ≃ Fin n) (F : ScalarFlagMatrix E G p q c) :
    ScalarFlagMatrix E G (p ∘ σ_in) q c where
  M := F.M.submatrix σ_in id
  M_inv := F.M_inv.submatrix id σ_in
  h_mul := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    have h := congrFun (congrFun F.h_mul (σ_in i)) (σ_in j)
    simpa [Matrix.mul_apply, Matrix.one_apply, σ_in.injective.eq_iff] using h
  h_inv_mul := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    have h := congrFun (congrFun F.h_inv_mul i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← Equiv.sum_comp σ_in (fun k => F.M_inv i k * F.M k j)] at h
    exact h
  h_norm := fun τ => by
    have h := (F.h_norm τ).reindex σ_in.symm (Equiv.refl _)
    have heq : (F.M.map τ).reindex σ_in.symm (Equiv.refl _) = (F.M.submatrix σ_in id).map τ := by
      ext i j; simp
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ).reindex σ_in.symm σ_in.symm = 1 := by
      ext i j; simp [Matrix.one_apply]
    have h2 : (1 : Matrix (Fin n) (Fin n) ℂ).reindex (Equiv.refl _) (Equiv.refl _) = 1 := by
      ext i j; simp [Matrix.one_apply]
    rw [heq, h1, h2] at h
    exact h
  h_level := fun g u l => by
    obtain ⟨e, T, T_inv, hTT, hTT', hdet, hup, hdiag⟩ := F.h_level g u l
    let eIn : {i : Fin n // l ≤ p (σ_in i) g u} ≃ {i : Fin n // l ≤ p i g u} :=
      { toFun := fun i => ⟨σ_in i.1, i.2⟩
        invFun := fun i => ⟨σ_in.symm i.1, by simpa using i.2⟩
        left_inv := fun i => Subtype.ext (σ_in.symm_apply_apply i.1)
        right_inv := fun i => Subtype.ext (σ_in.apply_symm_apply i.1) }
    refine ⟨e.trans eIn.symm, T.submatrix id eIn, T_inv.submatrix eIn id, ?_, ?_, ?_, ?_, ?_⟩
    · ext j₁ j₂
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      have h1 : ∑ x : {i : Fin n // l ≤ p (σ_in i) g u}, T j₁ (eIn x) * T_inv (eIn x) j₂ =
          ∑ y : {i : Fin n // l ≤ p i g u}, T j₁ y * T_inv y j₂ :=
        Equiv.sum_comp eIn (fun y => T j₁ y * T_inv y j₂)
      exact h1.trans (by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hTT j₁) j₂)
    · ext i₁ i₂
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      have h := congrFun (congrFun hTT' (eIn i₁)) (eIn i₂)
      simpa [Matrix.mul_apply, Matrix.one_apply, eIn.injective.eq_iff] using h
    · have hsub : (T.submatrix id eIn).submatrix id (e.trans eIn.symm) = T.submatrix id e := by
        ext j₁ j₂; simp
      rw [hsub]; exact hdet
    · intro j k hjk
      simp only [Matrix.submatrix_apply, id_eq]
      have h1 : ∑ x : {i : Fin n // l ≤ p (σ_in i) g u}, T j (eIn x) * F.M (σ_in x.1) k =
          ∑ y : {i : Fin n // l ≤ p i g u}, T j y * F.M y.1 k :=
        Equiv.sum_comp eIn (fun y => T j y * F.M y.1 k)
      exact h1.trans (hup j k hjk)
    · intro j
      simp only [Matrix.submatrix_apply, id_eq]
      have h1 : ∑ x : {i : Fin n // l ≤ p (σ_in i) g u}, T j (eIn x) * F.M (σ_in x.1) j.1 =
          ∑ y : {i : Fin n // l ≤ p i g u}, T j y * F.M y.1 j.1 :=
        Equiv.sum_comp eIn (fun y => T j y * F.M y.1 j.1)
      exact h1.trans (hdiag j)

/-- Elementary two-line comparison `(x, y) ↦ (x, y - x)` on `Fin 2`, sending `(p, q)`
to `(min p q, max p q)` with `c = 1` (`OpNormLe ≤ 2`) and exact `±1` level determinants. -/
def compare2 (p q : Profile G) :
    ScalarFlagMatrix E G ![p, q] ![min p q, max p q] 1 where
  M := (!![(1 : E), -1; 0, 1] : Matrix (Fin 2) (Fin 2) E)
  M_inv := (!![(1 : E), 1; 0, 1] : Matrix (Fin 2) (Fin 2) E)
  h_mul := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  h_inv_mul := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  h_norm := fun σ => by
    refine ⟨by norm_num, fun v => ?_⟩
    have hv_eq : rowNormSq (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (v ᵥ* ((!![(1 : E), -1; 0, 1] : Matrix (Fin 2) (Fin 2) E).map σ)) =
        ‖v 0‖ ^ 2 + ‖v 1 - v 0‖ ^ 2 := by
      rw [rowNormSq_one, Fin.sum_univ_two]
      have hv0 : (v ᵥ* ((!![(1 : E), -1; 0, 1] : Matrix (Fin 2) (Fin 2) E).map σ)) 0 = v 0 := by
        simp [vecMul, dotProduct, Fin.sum_univ_two]
      have hv1 : (v ᵥ* ((!![(1 : E), -1; 0, 1] : Matrix (Fin 2) (Fin 2) E).map σ)) 1 = v 1 - v 0 := by
        simp [vecMul, dotProduct, Fin.sum_univ_two]; ring
      rw [hv0, hv1]
    have hv_in : rowNormSq (1 : Matrix (Fin 2) (Fin 2) ℂ) v = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
      rw [rowNormSq_one, Fin.sum_univ_two]
    rw [hv_eq, hv_in]
    have hsub : ‖v 1 - v 0‖ ^ 2 ≤ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
      have h1 : ‖v 1 - v 0‖ ≤ ‖v 1‖ + ‖v 0‖ := norm_sub_le (v 1) (v 0)
      have hsq : ‖v 1 - v 0‖ ^ 2 ≤ (‖v 1‖ + ‖v 0‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖)]
    nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
  h_level := fun g u l => by
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
    let inAct := {i : Fin 2 // l ≤ (![p, q] : Fin 2 → Profile G) i g u}
    let outAct := {j : Fin 2 // l ≤ (![min p q, max p q] : Fin 2 → Profile G) j g u}
    by_cases hp : l ≤ p g u
    · by_cases hq : l ≤ q g u
      · -- Both active: `T = !![1, 1; 0, 1]`, `det = 1`
        have hmin : l ≤ (min p q) g u := le_min hp hq
        have hmax : l ≤ (max p q) g u := le_max_of_le_left hp
        let eIn : Fin 2 ≃ inAct :=
          { toFun := fun i => ⟨i, by fin_cases i; exact hp; exact hq⟩
            invFun := Subtype.val
            left_inv := fun _ => rfl
            right_inv := fun _ => Subtype.ext rfl }
        let eOut : Fin 2 ≃ outAct :=
          { toFun := fun j => ⟨j, by fin_cases j; exact hmin; exact hmax⟩
            invFun := Subtype.val
            left_inv := fun _ => rfl
            right_inv := fun _ => Subtype.ext rfl }
        let T : Matrix outAct inAct E :=
          (!![(1 : E), 1; 0, 1] : Matrix (Fin 2) (Fin 2) E).submatrix eOut.symm eIn.symm
        let T_inv : Matrix inAct outAct E :=
          (!![(1 : E), -1; 0, 1] : Matrix (Fin 2) (Fin 2) E).submatrix eIn.symm eOut.symm
        refine ⟨eOut.symm.trans eIn, T, T_inv, ?_, ?_, ?_, ?_, ?_⟩
        · ext j₁ j₂
          simp only [T, T_inv, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
          rw [← Equiv.sum_comp eIn]
          have h1 : ∀ a b : Fin 2,
              (∑ k : Fin 2, (!![(1 : E), 1; 0, 1] : Matrix (Fin 2) (Fin 2) E) a k *
                (!![(1 : E), -1; 0, 1] : Matrix (Fin 2) (Fin 2) E) k b) =
              if a = b then 1 else 0 := by
            intro a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]
          simpa [eOut.symm.injective.eq_iff] using h1 (eOut.symm j₁) (eOut.symm j₂)
        · ext i₁ i₂
          simp only [T, T_inv, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
          rw [← Equiv.sum_comp eOut]
          have h1 : ∀ a b : Fin 2,
              (∑ k : Fin 2, (!![(1 : E), -1; 0, 1] : Matrix (Fin 2) (Fin 2) E) a k *
                (!![(1 : E), 1; 0, 1] : Matrix (Fin 2) (Fin 2) E) k b) =
              if a = b then 1 else 0 := by
            intro a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]
          simpa [eIn.symm.injective.eq_iff] using h1 (eIn.symm i₁) (eIn.symm i₂)
        · left
          have hsub : T.submatrix id (eOut.symm.trans eIn) =
              (!![(1 : E), 1; 0, 1] : Matrix (Fin 2) (Fin 2) E).reindex eOut eOut := by
            ext j₁ j₂; simp [T]
          rw [hsub, Matrix.det_reindex_self, Matrix.det_fin_two]; simp
        · intro j k hjk
          rw [← Equiv.sum_comp eIn]
          have hj0 : j.1 = 0 ∧ k = 1 := by
            rcases hfin2 j.1 with h0 | h1 <;> rcases hfin2 k with k0 | k1
            · rw [h0, k0] at hjk; exact absurd hjk (lt_irrefl _)
            · exact ⟨h0, k1⟩
            · rw [h1, k0] at hjk; exact absurd hjk (by decide)
            · rw [h1, k1] at hjk; exact absurd hjk (lt_irrefl _)
          have hej : eOut.symm j = 0 := eOut.symm_apply_eq.mpr (Subtype.ext hj0.1)
          simp [T, hej, hj0.2, eIn, Fin.sum_univ_two]
        · intro j
          rw [← Equiv.sum_comp eIn]
          rcases hfin2 j.1 with hj | hj
          · have hej : eOut.symm j = 0 := eOut.symm_apply_eq.mpr (Subtype.ext hj)
            simp [T, hej, hj, eIn, Fin.sum_univ_two]
          · have hej : eOut.symm j = 1 := eOut.symm_apply_eq.mpr (Subtype.ext hj)
            simp [T, hej, hj, eIn, Fin.sum_univ_two]
      · -- Only `p` active: `inAct = {0}`, `outAct = {1}`, `T = !![-1]`, `det = -1`
        have hmin : ¬ l ≤ (min p q) g u := fun h => hq (h.trans (min_le_right _ _))
        have hmax : l ≤ (max p q) g u := le_max_of_le_left hp
        let i0 : inAct := ⟨0, hp⟩
        let j1 : outAct := ⟨1, hmax⟩
        have hin_eq : ∀ i : inAct, i = i0 := fun i => by
          apply Subtype.ext; rcases hfin2 i.1 with h0 | h1
          · exact h0
          · exfalso; exact hq (by simpa [h1] using i.2)
        have hout_eq : ∀ j : outAct, j = j1 := fun j => by
          apply Subtype.ext; rcases hfin2 j.1 with h0 | h1
          · exfalso; exact hmin (by simpa [h0] using j.2)
          · exact h1
        let e : outAct ≃ inAct :=
          { toFun := fun _ => i0, invFun := fun _ => j1,
            left_inv := fun j => (hout_eq j).symm, right_inv := fun i => (hin_eq i).symm }
        let T : Matrix outAct inAct E := Matrix.of fun _ _ => (-1 : E)
        let T_inv : Matrix inAct outAct E := Matrix.of fun _ _ => (-1 : E)
        refine ⟨e, T, T_inv, ?_, ?_, ?_, ?_, ?_⟩
        · ext a b
          have ha := hout_eq a; have hb := hout_eq b; subst ha hb
          simp only [T, T_inv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ↓reduceIte]
          rw [Finset.sum_eq_single i0]
          · norm_num
          · intro x _ hx; exact absurd (hin_eq x) hx
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · ext a b
          have ha := hin_eq a; have hb := hin_eq b; subst ha hb
          simp only [T, T_inv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ↓reduceIte]
          rw [Finset.sum_eq_single j1]
          · norm_num
          · intro x _ hx; exact absurd (hout_eq x) hx
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · right
          let e1 : outAct ≃ Fin 1 :=
            { toFun := fun _ => 0, invFun := fun _ => j1,
              left_inv := fun j => (hout_eq j).symm, right_inv := fun x => Subsingleton.elim _ _ }
          rw [← Matrix.det_reindex_self e1]
          simp [T]
        · intro j k hjk
          have hj := hout_eq j; rw [hj] at hjk; simp [j1] at hjk; omega
        · intro j
          have hj := hout_eq j; subst hj
          rw [Finset.sum_eq_single i0]
          · simp [T, i0, j1]
          · intro x _ hx; exact absurd (hin_eq x) hx
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · by_cases hq : l ≤ q g u
      · -- Only `q` active: `inAct = {1}`, `outAct = {1}`, `T = !![1]`, `det = 1`
        have hmin : ¬ l ≤ (min p q) g u := fun h => hp (h.trans (min_le_left _ _))
        have hmax : l ≤ (max p q) g u := le_max_of_le_right hq
        let i1 : inAct := ⟨1, hq⟩
        let j1 : outAct := ⟨1, hmax⟩
        have hin_eq : ∀ i : inAct, i = i1 := fun i => by
          apply Subtype.ext; rcases hfin2 i.1 with h0 | h1
          · exfalso; exact hp (by simpa [h0] using i.2)
          · exact h1
        have hout_eq : ∀ j : outAct, j = j1 := fun j => by
          apply Subtype.ext; rcases hfin2 j.1 with h0 | h1
          · exfalso; exact hmin (by simpa [h0] using j.2)
          · exact h1
        let e : outAct ≃ inAct :=
          { toFun := fun _ => i1, invFun := fun _ => j1,
            left_inv := fun j => (hout_eq j).symm, right_inv := fun i => (hin_eq i).symm }
        let T : Matrix outAct inAct E := Matrix.of fun _ _ => (1 : E)
        let T_inv : Matrix inAct outAct E := Matrix.of fun _ _ => (1 : E)
        refine ⟨e, T, T_inv, ?_, ?_, ?_, ?_, ?_⟩
        · ext a b
          have ha := hout_eq a; have hb := hout_eq b; subst ha hb
          simp only [T, T_inv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ↓reduceIte]
          rw [Finset.sum_eq_single i1]
          · norm_num
          · intro x _ hx; exact absurd (hin_eq x) hx
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · ext a b
          have ha := hin_eq a; have hb := hin_eq b; subst ha hb
          simp only [T, T_inv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ↓reduceIte]
          rw [Finset.sum_eq_single j1]
          · norm_num
          · intro x _ hx; exact absurd (hout_eq x) hx
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · left
          let e1 : outAct ≃ Fin 1 :=
            { toFun := fun _ => 0, invFun := fun _ => j1,
              left_inv := fun j => (hout_eq j).symm, right_inv := fun x => Subsingleton.elim _ _ }
          rw [← Matrix.det_reindex_self e1]
          simp [T]
        · intro j k hjk
          have hj := hout_eq j; rw [hj] at hjk; simp [j1] at hjk; omega
        · intro j
          have hj := hout_eq j; subst hj
          rw [Finset.sum_eq_single i1]
          · simp [T, i1, j1]
          · intro x _ hx; exact absurd (hin_eq x) hx
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · -- Neither active: empty matrices, `det = 1`
        have hin_empty : IsEmpty inAct := ⟨fun i => by
          rcases hfin2 i.1 with h0 | h1
          · exact hp (by simpa [h0] using i.2)
          · exact hq (by simpa [h1] using i.2)⟩
        have hout_empty : IsEmpty outAct := ⟨fun j => by
          rcases hfin2 j.1 with h0 | h1
          · exact hp ((by simpa [h0] using j.2 : l ≤ min (p g u) (q g u)).trans (min_le_left _ _))
          · rcases le_max_iff.mp (by simpa [h1] using j.2 : l ≤ max (p g u) (q g u)) with h | h
            · exact hp h
            · exact hq h⟩
        refine ⟨Equiv.equivOfIsEmpty _ _, fun j => isEmptyElim j, fun i => isEmptyElim i,
          ?_, ?_, Or.inl (Matrix.det_isEmpty), fun j => isEmptyElim j, fun j => isEmptyElim j⟩
        · ext j; exact isEmptyElim j
        · ext i; exact isEmptyElim i

/-- Parallel block-diagonal product of two scalar flag matrices (norm = `max` of the two!). -/
def blockDiag {n₁ n₂ : ℕ} {p₁ q₁ : Fin n₁ → Profile G} {p₂ q₂ : Fin n₂ → Profile G} {c₁ c₂ : ℕ}
    (F₁ : ScalarFlagMatrix E G p₁ q₁ c₁) (F₂ : ScalarFlagMatrix E G p₂ q₂ c₂) :
    ScalarFlagMatrix E G (Fin.append p₁ p₂) (Fin.append q₁ q₂) (max c₁ c₂) where
  M := (Matrix.fromBlocks F₁.M 0 0 F₂.M).reindex finSumFinEquiv finSumFinEquiv
  M_inv := (Matrix.fromBlocks F₁.M_inv 0 0 F₂.M_inv).reindex finSumFinEquiv finSumFinEquiv
  h_mul := by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply]
    simp only [F₁.h_mul, F₂.h_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.fromBlocks_one]
    ext i j; simp [Matrix.one_apply]
  h_inv_mul := by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply]
    simp only [F₁.h_inv_mul, F₂.h_inv_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.fromBlocks_one]
    ext i j; simp [Matrix.one_apply]
  h_norm := fun σ => by
    have h := OpNormLe.fromBlocks_diag
      (Q₁ := (1 : Matrix (Fin n₁) (Fin n₁) ℂ)) (Q₂ := (1 : Matrix (Fin n₂) (Fin n₂) ℂ))
      (Matrix.PosSemidef.one (n := Fin n₁))
      (Matrix.PosSemidef.one (n := Fin n₂))
      (F₁.h_norm σ) (F₂.h_norm σ)
    have hre := h.reindex finSumFinEquiv finSumFinEquiv
    have hmax : max ((2 : ℝ) ^ c₁) ((2 : ℝ) ^ c₂) = (2 : ℝ) ^ (max c₁ c₂) := by
      rcases le_total c₁ c₂ with hle | hle
      · rw [max_eq_right hle, max_eq_right (pow_le_pow_right₀ (by norm_num) hle)]
      · rw [max_eq_left hle, max_eq_left (pow_le_pow_right₀ (by norm_num) hle)]
    have h1 : (Matrix.fromBlocks (1 : Matrix (Fin n₁) (Fin n₁) ℂ) 0 0
        (1 : Matrix (Fin n₂) (Fin n₂) ℂ)).reindex
        finSumFinEquiv finSumFinEquiv = 1 := by
      rw [Matrix.fromBlocks_one]; ext i j; simp [Matrix.one_apply]
    have hM : (Matrix.fromBlocks (F₁.M.map σ) 0 0 (F₂.M.map σ)).reindex finSumFinEquiv finSumFinEquiv =
        ((Matrix.fromBlocks F₁.M 0 0 F₂.M).reindex finSumFinEquiv finSumFinEquiv).map σ := by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply]
      cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
    rw [h1, hM, hmax] at hre
    exact hre
  h_level := fun g u l => by
    obtain ⟨e₁, T₁, T₁_inv, h1a, h1b, h1d, h1u, h1g⟩ := F₁.h_level g u l
    obtain ⟨e₂, T₂, T₂_inv, h2a, h2b, h2d, h2u, h2g⟩ := F₂.h_level g u l
    let inAct := {i : Fin (n₁ + n₂) // l ≤ Fin.append p₁ p₂ i g u}
    let outAct := {j : Fin (n₁ + n₂) // l ≤ Fin.append q₁ q₂ j g u}
    let in₁ := {i : Fin n₁ // l ≤ p₁ i g u}
    let in₂ := {i : Fin n₂ // l ≤ p₂ i g u}
    let out₁ := {j : Fin n₁ // l ≤ q₁ j g u}
    let out₂ := {j : Fin n₂ // l ≤ q₂ j g u}
    let eIn : in₁ ⊕ in₂ ≃ inAct :=
      { toFun := Sum.elim (fun i => ⟨Fin.castAdd n₂ i.1, by simpa [Fin.append_left] using i.2⟩)
                          (fun i => ⟨Fin.natAdd n₁ i.1, by simpa [Fin.append_right] using i.2⟩)
        invFun := fun i =>
          if h : i.1.val < n₁ then
            Sum.inl ⟨⟨i.1.val, h⟩, by
              have hi : i.1 = Fin.castAdd n₂ ⟨i.1.val, h⟩ := Fin.ext rfl
              have h2 := i.2; rw [hi, Fin.append_left] at h2; exact h2⟩
          else
            Sum.inr ⟨⟨i.1.val - n₁, by omega⟩, by
              have hi : i.1 = Fin.natAdd n₁ ⟨i.1.val - n₁, by omega⟩ := Fin.ext (by simp; omega)
              have h2 := i.2; rw [hi, Fin.append_right] at h2; exact h2⟩
        left_inv := fun x => by
          cases x with
          | inl i => simp [i.1.isLt]
          | inr i =>
            have hnot : ¬ (n₁ + i.1.val < n₁) := by omega
            simp [hnot]
        right_inv := fun i => by
          by_cases h : i.1.val < n₁
          · simp [h]
          · simp [h]; exact Subtype.ext (Fin.ext (by simp; omega)) }
    let eOut : out₁ ⊕ out₂ ≃ outAct :=
      { toFun := Sum.elim (fun j => ⟨Fin.castAdd n₂ j.1, by simpa [Fin.append_left] using j.2⟩)
                          (fun j => ⟨Fin.natAdd n₁ j.1, by simpa [Fin.append_right] using j.2⟩)
        invFun := fun j =>
          if h : j.1.val < n₁ then
            Sum.inl ⟨⟨j.1.val, h⟩, by
              have hj : j.1 = Fin.castAdd n₂ ⟨j.1.val, h⟩ := Fin.ext rfl
              have h2 := j.2; rw [hj, Fin.append_left] at h2; exact h2⟩
          else
            Sum.inr ⟨⟨j.1.val - n₁, by omega⟩, by
              have hj : j.1 = Fin.natAdd n₁ ⟨j.1.val - n₁, by omega⟩ := Fin.ext (by simp; omega)
              have h2 := j.2; rw [hj, Fin.append_right] at h2; exact h2⟩
        left_inv := fun x => by
          cases x with
          | inl j => simp [j.1.isLt]
          | inr j =>
            have hnot : ¬ (n₁ + j.1.val < n₁) := by omega
            simp [hnot]
        right_inv := fun j => by
          by_cases h : j.1.val < n₁
          · simp [h]
          · simp [h]; exact Subtype.ext (Fin.ext (by simp; omega)) }
    let e : outAct ≃ inAct := eOut.symm.trans ((Equiv.sumCongr e₁ e₂).trans eIn)
    let T : Matrix outAct inAct E := (Matrix.fromBlocks T₁ 0 0 T₂).reindex eOut eIn
    let T_inv : Matrix inAct outAct E := (Matrix.fromBlocks T₁_inv 0 0 T₂_inv).reindex eIn eOut
    refine ⟨e, T, T_inv, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [T, T_inv]
      rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply]
      simp only [h1a, h2a, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.fromBlocks_one]
      ext a b; simp [Matrix.one_apply]
    · dsimp only [T, T_inv]
      rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply]
      simp only [h1b, h2b, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.fromBlocks_one]
      ext a b; simp [Matrix.one_apply]
    · have hsub : T.submatrix id e =
          (Matrix.fromBlocks (T₁.submatrix id e₁) 0 0 (T₂.submatrix id e₂)).reindex eOut eOut := by
        ext a b
        simp only [T, e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply,
          Equiv.symm_apply_apply, id_eq]
        cases eOut.symm a <;> cases eOut.symm b <;> simp
      rw [hsub, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
      rcases h1d with h1 | h1 <;> rcases h2d with h2 | h2 <;> simp [h1, h2]
    · intro j k hjk
      rw [← Equiv.sum_comp eIn, Fintype.sum_sum_type]
      have hsym : ∀ (x : Fin n₁ ⊕ Fin n₂), finSumFinEquiv.symm (finSumFinEquiv x) = x :=
        fun x => finSumFinEquiv.symm_apply_apply x
      cases hj : eOut.symm j with
      | inl j₁ =>
        have hjval : j.1 = Fin.castAdd n₂ j₁.1 := by
          have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
        have hright0 : ∑ i : in₂, T j (eIn (Sum.inr i)) *
            (Matrix.fromBlocks F₁.M 0 0 F₂.M).reindex finSumFinEquiv finSumFinEquiv (eIn (Sum.inr i)).1 k = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [T, hj]
        rw [hright0, add_zero]
        cases hk : finSumFinEquiv.symm k with
        | inl k₁ =>
          have hkval : k = Fin.castAdd n₂ k₁ := by
            have := finSumFinEquiv.apply_symm_apply k; rw [hk] at this; simpa [finSumFinEquiv_apply_left] using this.symm
          have hlt : j₁.1 < k₁ := by
            rw [hjval, hkval] at hjk; exact hjk
          have heq : ∑ i : in₁, T j (eIn (Sum.inl i)) *
              (Matrix.fromBlocks F₁.M 0 0 F₂.M).reindex finSumFinEquiv finSumFinEquiv (eIn (Sum.inl i)).1 k =
              ∑ i : in₁, T₁ j₁ i * F₁.M i.1 k₁ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi : finSumFinEquiv.symm (eIn (Sum.inl i)).1 = Sum.inl i.1 := by
              change finSumFinEquiv.symm (Fin.castAdd n₂ i.1) = Sum.inl i.1
              rw [← finSumFinEquiv_apply_left, finSumFinEquiv.symm_apply_apply]
            simp [T, hj, hi, hk]
          rw [heq]; exact h1u j₁ k₁ hlt
        | inr k₂ =>
          refine Finset.sum_eq_zero fun i _ => ?_
          have hi : finSumFinEquiv.symm (eIn (Sum.inl i)).1 = Sum.inl i.1 := by
            change finSumFinEquiv.symm (Fin.castAdd n₂ i.1) = Sum.inl i.1
            rw [← finSumFinEquiv_apply_left, finSumFinEquiv.symm_apply_apply]
          simp [T, hj, hi, hk]
      | inr j₂ =>
        have hjval : j.1 = Fin.natAdd n₁ j₂.1 := by
          have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
        have hleft0 : ∑ i : in₁, T j (eIn (Sum.inl i)) *
            (Matrix.fromBlocks F₁.M 0 0 F₂.M).reindex finSumFinEquiv finSumFinEquiv (eIn (Sum.inl i)).1 k = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [T, hj]
        rw [hleft0, zero_add]
        cases hk : finSumFinEquiv.symm k with
        | inl k₁ =>
          have hkval : k = Fin.castAdd n₂ k₁ := by
            have := finSumFinEquiv.apply_symm_apply k; rw [hk] at this; simpa [finSumFinEquiv_apply_left] using this.symm
          exfalso; rw [hjval, hkval] at hjk; simp [Fin.lt_def] at hjk; omega
        | inr k₂ =>
          have hkval : k = Fin.natAdd n₁ k₂ := by
            have := finSumFinEquiv.apply_symm_apply k; rw [hk] at this; simpa [finSumFinEquiv_apply_right] using this.symm
          have hlt : j₂.1 < k₂ := by
            rw [hjval, hkval] at hjk; simp only [Fin.lt_def, Fin.val_natAdd] at hjk ⊢; omega
          have heq : ∑ i : in₂, T j (eIn (Sum.inr i)) *
              (Matrix.fromBlocks F₁.M 0 0 F₂.M).reindex finSumFinEquiv finSumFinEquiv (eIn (Sum.inr i)).1 k =
              ∑ i : in₂, T₂ j₂ i * F₂.M i.1 k₂ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi : finSumFinEquiv.symm (eIn (Sum.inr i)).1 = Sum.inr i.1 := by
              change finSumFinEquiv.symm (Fin.natAdd n₁ i.1) = Sum.inr i.1
              rw [← finSumFinEquiv_apply_right, finSumFinEquiv.symm_apply_apply]
            simp [T, hj, hi, hk]
          rw [heq]; exact h2u j₂ k₂ hlt
    · intro j
      rw [← Equiv.sum_comp eIn, Fintype.sum_sum_type]
      cases hj : eOut.symm j with
      | inl j₁ =>
        have hjval : finSumFinEquiv.symm j.1 = Sum.inl j₁.1 := by
          have := eOut.apply_symm_apply j; rw [hj] at this
          have h1 : j.1 = Fin.castAdd n₂ j₁.1 := congrArg Subtype.val this.symm
          rw [h1, ← finSumFinEquiv_apply_left, finSumFinEquiv.symm_apply_apply]
        have hright0 : ∑ i : in₂, T j (eIn (Sum.inr i)) *
            (Matrix.fromBlocks F₁.M 0 0 F₂.M).reindex finSumFinEquiv finSumFinEquiv (eIn (Sum.inr i)).1 j.1 = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [T, hj]
        rw [hright0, add_zero]
        have heq : ∑ i : in₁, T j (eIn (Sum.inl i)) *
            (Matrix.fromBlocks F₁.M 0 0 F₂.M).reindex finSumFinEquiv finSumFinEquiv (eIn (Sum.inl i)).1 j.1 =
            ∑ i : in₁, T₁ j₁ i * F₁.M i.1 j₁.1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi : finSumFinEquiv.symm (eIn (Sum.inl i)).1 = Sum.inl i.1 := by
            change finSumFinEquiv.symm (Fin.castAdd n₂ i.1) = Sum.inl i.1
            rw [← finSumFinEquiv_apply_left, finSumFinEquiv.symm_apply_apply]
          simp [T, hj, hi, hjval]
        rw [heq]; exact h1g j₁
      | inr j₂ =>
        have hjval : finSumFinEquiv.symm j.1 = Sum.inr j₂.1 := by
          have := eOut.apply_symm_apply j; rw [hj] at this
          have h1 : j.1 = Fin.natAdd n₁ j₂.1 := congrArg Subtype.val this.symm
          rw [h1, ← finSumFinEquiv_apply_right, finSumFinEquiv.symm_apply_apply]
        have hleft0 : ∑ i : in₁, T j (eIn (Sum.inl i)) *
            (Matrix.fromBlocks F₁.M 0 0 F₂.M).reindex finSumFinEquiv finSumFinEquiv (eIn (Sum.inl i)).1 j.1 = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [T, hj]
        rw [hleft0, zero_add]
        have heq : ∑ i : in₂, T j (eIn (Sum.inr i)) *
            (Matrix.fromBlocks F₁.M 0 0 F₂.M).reindex finSumFinEquiv finSumFinEquiv (eIn (Sum.inr i)).1 j.1 =
            ∑ i : in₂, T₂ j₂ i * F₂.M i.1 j₂.1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi : finSumFinEquiv.symm (eIn (Sum.inr i)).1 = Sum.inr i.1 := by
            change finSumFinEquiv.symm (Fin.natAdd n₁ i.1) = Sum.inr i.1
            rw [← finSumFinEquiv_apply_right, finSumFinEquiv.symm_apply_apply]
          simp [T, hj, hi, hjval]
        rw [heq]; exact h2g j₂

/-- Cast the dimension of a `ScalarFlagMatrix` along an equality `n₁ = n₂`. -/
def castDim {n₁ n₂ : ℕ} (h : n₁ = n₂) {p q : Fin n₁ → Profile G} {c : ℕ}
    (F : ScalarFlagMatrix E G p q c) :
    ScalarFlagMatrix E G (p ∘ Fin.cast h.symm) (q ∘ Fin.cast h.symm) c := by
  subst h
  exact F

/-- Adjoin `n₂` fresh untouched lines `p₂` directly into the middle between a prefix block `a`
(size `k`) and a suffix block `q₁` (size `r₁`), preserving `c`. -/
def insertMiddle {k r₁ n₂ : ℕ} {p : Fin (k + r₁) → Profile G}
    {a : Fin k → Profile G} {q₁ : Fin r₁ → Profile G} {c : ℕ}
    (F₁ : ScalarFlagMatrix E G p (Fin.append a q₁) c) (p₂ : Fin n₂ → Profile G) :
    ScalarFlagMatrix E G (Fin.append p p₂)
      (Fin.append (Fin.append a p₂) q₁ ∘ Fin.cast (by omega)) c := by
  -- Start from `blockDiag F₁ (refl p₂)` and permute output `(a ++ q₁) ++ p₂` to `(a ++ p₂) ++ q₁`.
  -- Actually, direct construction avoids any output-permutation subtlety because `p₂` is untouched!
  let hlen : (k + r₁) + n₂ = (k + n₂) + r₁ := by omega
  let eOutIdx : Fin (k + r₁) ⊕ Fin n₂ ≃ Fin ((k + r₁) + n₂) :=
    { toFun := Sum.elim
        (fun j => if h : j.val < k then ⟨j.val, by omega⟩ else ⟨j.val + n₂, by omega⟩)
        (fun j => ⟨k + j.val, by omega⟩)
      invFun := fun j =>
        if h1 : j.val < k then Sum.inl ⟨j.val, by omega⟩
        else if h2 : j.val < k + n₂ then Sum.inr ⟨j.val - k, by omega⟩
        else Sum.inl ⟨j.val - n₂, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl j =>
          by_cases h : j.val < k
          · simp [h]
          · have h1 : ¬ (j.val + n₂ < k) := by omega
            have h2 : ¬ (j.val + n₂ < k + n₂) := by omega
            simp [h, h1, h2]
        | inr j =>
          have h1 : ¬ (k + j.val < k) := by omega
          have h2 : k + j.val < k + n₂ := by omega
          simp [h1, h2]
      right_inv := fun j => by
        by_cases h1 : j.val < k
        · simp [h1]
        · by_cases h2 : j.val < k + n₂
          · simp [h1, h2, Fin.ext_iff]; omega
          · have h3 : ¬ (j.val - n₂ < k) := by omega
            simp [h1, h2, h3, Fin.ext_iff]; omega }
  let M0 : Matrix (Fin (k + r₁) ⊕ Fin n₂) (Fin (k + r₁) ⊕ Fin n₂) E :=
    Matrix.fromBlocks F₁.M 0 0 1
  let M0_inv : Matrix (Fin (k + r₁) ⊕ Fin n₂) (Fin (k + r₁) ⊕ Fin n₂) E :=
    Matrix.fromBlocks F₁.M_inv 0 0 1
  let M : Matrix (Fin ((k + r₁) + n₂)) (Fin ((k + r₁) + n₂)) E :=
    M0.reindex finSumFinEquiv eOutIdx
  let M_inv : Matrix (Fin ((k + r₁) + n₂)) (Fin ((k + r₁) + n₂)) E :=
    M0_inv.reindex eOutIdx finSumFinEquiv
  have hmul : M * M_inv = 1 := by
    dsimp only [M, M_inv]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have hm : M0 * M0_inv = 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp [F₁.h_mul, Matrix.fromBlocks_one]
    rw [hm]; ext i j; simp [Matrix.one_apply]
  have hinvmul : M_inv * M = 1 := by
    dsimp only [M, M_inv]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have hm : M0_inv * M0 = 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp [F₁.h_inv_mul, Matrix.fromBlocks_one]
    rw [hm]; ext i j; simp [Matrix.one_apply]
  have hnorm : ∀ σ : E →+* ℂ, OpNormLe 1 1 (M.map σ) ((2 : ℝ) ^ c) := by
    intro σ
    have h0 : OpNormLe (Matrix.fromBlocks (1 : Matrix (Fin (k + r₁)) (Fin (k + r₁)) ℂ) 0 0
          (1 : Matrix (Fin n₂) (Fin n₂) ℂ))
        (Matrix.fromBlocks (1 : Matrix (Fin (k + r₁)) (Fin (k + r₁)) ℂ) 0 0
          (1 : Matrix (Fin n₂) (Fin n₂) ℂ))
        (M0.map σ) (max ((2 : ℝ) ^ c) 1) := by
      have hmap : M0.map σ = Matrix.fromBlocks (F₁.M.map σ) 0 0 (1 : Matrix (Fin n₂) (Fin n₂) ℂ) := by
        ext i j; cases i <;> cases j <;> simp [M0, Matrix.one_apply]
      rw [hmap]
      exact OpNormLe.fromBlocks_diag
        (PosSemidef.one : (1 : Matrix (Fin (k + r₁)) (Fin (k + r₁)) ℂ).PosSemidef)
        (PosSemidef.one : (1 : Matrix (Fin n₂) (Fin n₂) ℂ).PosSemidef)
        (F₁.h_norm σ) OpNormLe.id
    have h1 : max ((2 : ℝ) ^ c) 1 = (2 : ℝ) ^ c :=
      max_eq_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    rw [h1] at h0
    have hre := h0.reindex finSumFinEquiv eOutIdx
    have hI1 : (Matrix.fromBlocks (1 : Matrix (Fin (k + r₁)) (Fin (k + r₁)) ℂ) 0 0
        (1 : Matrix (Fin n₂) (Fin n₂) ℂ)).reindex
        finSumFinEquiv finSumFinEquiv = 1 := by
      rw [Matrix.fromBlocks_one]; ext i j; simp [Matrix.one_apply]
    have hI2 : (Matrix.fromBlocks (1 : Matrix (Fin (k + r₁)) (Fin (k + r₁)) ℂ) 0 0
        (1 : Matrix (Fin n₂) (Fin n₂) ℂ)).reindex
        eOutIdx eOutIdx = 1 := by
      rw [Matrix.fromBlocks_one]; ext i j; simp [Matrix.one_apply]
    have hMmap : (M0.map σ).reindex finSumFinEquiv eOutIdx = M.map σ := by
      ext i j; simp [M]
    rw [hI1, hI2, hMmap] at hre
    exact hre
  have houtProf_eq : ∀ x : Fin (k + r₁) ⊕ Fin n₂,
      (Fin.append (Fin.append a p₂) q₁ ∘ Fin.cast hlen) (eOutIdx x) =
      Sum.elim (Fin.append a q₁) p₂ x := by
    intro x
    cases x with
    | inl j =>
      by_cases hj : j.val < k
      · have h1 : (Fin.cast hlen (eOutIdx (Sum.inl j))) =
            Fin.castAdd r₁ (Fin.castAdd n₂ ⟨j.val, hj⟩) := Fin.ext (by simp [eOutIdx, hj])
        have h2 : j = Fin.castAdd r₁ ⟨j.val, hj⟩ := Fin.ext rfl
        simp only [Function.comp_apply, Sum.elim_inl]
        rw [h1, Fin.append_left, Fin.append_left]
        conv_rhs => rw [h2]
        rw [Fin.append_left]
      · have h1 : (Fin.cast hlen (eOutIdx (Sum.inl j))) =
            Fin.natAdd (k + n₂) ⟨j.val - k, by omega⟩ := Fin.ext (by simp [eOutIdx, hj]; omega)
        have h2 : j = Fin.natAdd k ⟨j.val - k, by omega⟩ := Fin.ext (by simp; omega)
        simp only [Function.comp_apply, Sum.elim_inl]
        rw [h1, Fin.append_right]
        conv_rhs => rw [h2]
        rw [Fin.append_right]
    | inr j =>
      have h1 : (Fin.cast hlen (eOutIdx (Sum.inr j))) =
          Fin.castAdd r₁ (Fin.natAdd k j) := Fin.ext (by simp [eOutIdx])
      simp only [Function.comp_apply, Sum.elim_inr]
      rw [h1, Fin.append_left, Fin.append_right]
  refine ⟨M, M_inv, hmul, hinvmul, hnorm, fun g u l => ?_⟩
  obtain ⟨e₁, T₁, T₁_inv, h1a, h1b, h1d, h1u, h1g⟩ := F₁.h_level g u l
  let outProf := Fin.append (Fin.append a p₂) q₁ ∘ Fin.cast hlen
  let inAct := {i : Fin ((k + r₁) + n₂) // l ≤ Fin.append p p₂ i g u}
  let outAct := {j : Fin ((k + r₁) + n₂) // l ≤ outProf j g u}
  let in₁ := {i : Fin (k + r₁) // l ≤ p i g u}
  let in₂ := {i : Fin n₂ // l ≤ p₂ i g u}
  let out₁ := {j : Fin (k + r₁) // l ≤ Fin.append a q₁ j g u}
  let eIn : in₁ ⊕ in₂ ≃ inAct :=
    sumSubtypeEquiv.trans (subtypeEquivOfFun finSumFinEquiv fun x => by
      cases x <;> simp [Fin.append_left, Fin.append_right])
  let eOut : out₁ ⊕ in₂ ≃ outAct :=
    sumSubtypeEquiv.trans (subtypeEquivOfFun eOutIdx fun x => by
      change (l ≤ (Fin.append (Fin.append a p₂) q₁ ∘ Fin.cast hlen) (eOutIdx x) g u) ↔ _
      rw [houtProf_eq x]; cases x <;> rfl)
  let e : outAct ≃ inAct := eOut.symm.trans ((Equiv.sumCongr e₁ (Equiv.refl _)).trans eIn)
  let T : Matrix outAct inAct E := (Matrix.fromBlocks T₁ 0 0 1).reindex eOut eIn
  let T_inv : Matrix inAct outAct E := (Matrix.fromBlocks T₁_inv 0 0 1).reindex eIn eOut
  refine ⟨e, T, T_inv, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [T, T_inv]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply]
    simp only [h1a, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
      Matrix.fromBlocks_one]
    ext x y; simp [Matrix.one_apply]
  · dsimp only [T, T_inv]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply]
    simp only [h1b, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
      Matrix.fromBlocks_one]
    ext x y; simp [Matrix.one_apply]
  · have hsub : T.submatrix id e =
        (Matrix.fromBlocks (T₁.submatrix id e₁) 0 0 (1 : Matrix in₂ in₂ E)).reindex eOut eOut := by
      ext x y
      simp only [T, e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply,
        Equiv.symm_apply_apply, id_eq]
      cases eOut.symm x <;> cases eOut.symm y <;> simp
    rw [hsub, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact h1d
  · intro j k_idx hjk
    rw [← Equiv.sum_comp eIn, Fintype.sum_sum_type]
    cases hj : eOut.symm j with
    | inl j₁ =>
      have hj_eq : j.1 = eOutIdx (Sum.inl j₁.1) := by
        have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
      have hright0 : ∑ i : in₂, T j (eIn (Sum.inr i)) * M (eIn (Sum.inr i)).1 k_idx = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [T, hj]
      rw [hright0, add_zero]
      cases hk : eOutIdx.symm k_idx with
      | inl k₁ =>
        have hk_eq : k_idx = eOutIdx (Sum.inl k₁) := by
          have := eOutIdx.apply_symm_apply k_idx; rw [hk] at this; exact this.symm
        have hlt : j₁.1 < k₁ := by
          rw [hj_eq, hk_eq] at hjk
          dsimp only [eOutIdx, Equiv.coe_fn_mk, Sum.elim_inl] at hjk
          split_ifs at hjk with hja hka <;> simp only [Fin.lt_def] at hjk ⊢ <;> omega
        have heq : ∑ i : in₁, T j (eIn (Sum.inl i)) * M (eIn (Sum.inl i)).1 k_idx =
            ∑ i : in₁, T₁ j₁ i * F₁.M i.1 k₁ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi : finSumFinEquiv.symm (eIn (Sum.inl i)).1 = Sum.inl i.1 := by
            change finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i.1)) = Sum.inl i.1
            exact finSumFinEquiv.symm_apply_apply _
          simp [T, M, M0, hj, hi, hk]
        rw [heq]; exact h1u j₁ k₁ hlt
      | inr k₂ =>
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi : finSumFinEquiv.symm (eIn (Sum.inl i)).1 = Sum.inl i.1 := by
          change finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i.1)) = Sum.inl i.1
          exact finSumFinEquiv.symm_apply_apply _
        simp [T, M, M0, hj, hi, hk]
    | inr j₂ =>
      have hj_eq : j.1 = eOutIdx (Sum.inr j₂.1) := by
        have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
      have hleft0 : ∑ i : in₁, T j (eIn (Sum.inl i)) * M (eIn (Sum.inl i)).1 k_idx = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [T, hj]
      rw [hleft0, zero_add]
      cases hk : eOutIdx.symm k_idx with
      | inl k₁ =>
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi : finSumFinEquiv.symm (eIn (Sum.inr i)).1 = Sum.inr i.1 := by
          change finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i.1)) = Sum.inr i.1
          exact finSumFinEquiv.symm_apply_apply _
        simp [T, M, M0, hj, hi, hk]
      | inr k₂ =>
        have hk_eq : k_idx = eOutIdx (Sum.inr k₂) := by
          have := eOutIdx.apply_symm_apply k_idx; rw [hk] at this; exact this.symm
        have hne : j₂.1 ≠ k₂ := by
          intro hEq; rw [hj_eq, hk_eq, hEq] at hjk; exact lt_irrefl _ hjk
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi : finSumFinEquiv.symm (eIn (Sum.inr i)).1 = Sum.inr i.1 := by
          change finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i.1)) = Sum.inr i.1
          exact finSumFinEquiv.symm_apply_apply _
        by_cases hij : j₂ = i
        · subst hij; simp [T, M, M0, hj, hi, hk, hne]
        · simp [T, hj, hij]
  · intro j
    rw [← Equiv.sum_comp eIn, Fintype.sum_sum_type]
    cases hj : eOut.symm j with
    | inl j₁ =>
      have hj_sym : eOutIdx.symm j.1 = Sum.inl j₁.1 := by
        have := eOut.apply_symm_apply j; rw [hj] at this
        have h1 : j.1 = eOutIdx (Sum.inl j₁.1) := congrArg Subtype.val this.symm
        rw [h1, eOutIdx.symm_apply_apply]
      have hright0 : ∑ i : in₂, T j (eIn (Sum.inr i)) * M (eIn (Sum.inr i)).1 j.1 = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [T, hj]
      rw [hright0, add_zero]
      have heq : ∑ i : in₁, T j (eIn (Sum.inl i)) * M (eIn (Sum.inl i)).1 j.1 =
          ∑ i : in₁, T₁ j₁ i * F₁.M i.1 j₁.1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : finSumFinEquiv.symm (eIn (Sum.inl i)).1 = Sum.inl i.1 := by
          change finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i.1)) = Sum.inl i.1
          exact finSumFinEquiv.symm_apply_apply _
        simp [T, M, M0, hj, hi, hj_sym]
      rw [heq]; exact h1g j₁
    | inr j₂ =>
      have hj_sym : eOutIdx.symm j.1 = Sum.inr j₂.1 := by
        have := eOut.apply_symm_apply j; rw [hj] at this
        have h1 : j.1 = eOutIdx (Sum.inr j₂.1) := congrArg Subtype.val this.symm
        rw [h1, eOutIdx.symm_apply_apply]
      have hleft0 : ∑ i : in₁, T j (eIn (Sum.inl i)) * M (eIn (Sum.inl i)).1 j.1 = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [T, hj]
      rw [hleft0, zero_add]
      rw [Finset.sum_eq_single j₂]
      · have hi : finSumFinEquiv.symm (eIn (Sum.inr j₂)).1 = Sum.inr j₂.1 := by
          change finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j₂.1)) = Sum.inr j₂.1
          exact finSumFinEquiv.symm_apply_apply _
        simp [T, M, M0, hj, hi, hj_sym]
      · intro i _ hij; simp [T, hj, hij.symm]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Sequential composition of `F₁` into a middle block `a` (size `k`, sitting between prefix `a₀`
of size `m₀` and suffix `q₁` of size `r₁`) via `F₂ : a → b`, assuming `F₁`'s active lifts on `a`
restrict to the standard basis on `a` (automatic whenever `a` has size `≤ 1` or was formed by
`insertMiddle` / `blockDiag` from size `≤ 1` pieces!). -/
def composeMid {m₀ k r₁ : ℕ} {p : Fin ((m₀ + k) + r₁) → Profile G}
    {a₀ : Fin m₀ → Profile G} {a b : Fin k → Profile G} {q₁ : Fin r₁ → Profile G} {c₁ c₂ : ℕ}
    (F₁ : ScalarFlagMatrix E G p (Fin.append (Fin.append a₀ a) q₁) c₁)
    (F₂ : ScalarFlagMatrix E G a b c₂)
    (h_std : ∀ (g : G) (u l : ℝ),
      let outProf := Fin.append (Fin.append a₀ a) q₁
      let inAct := {i : Fin ((m₀ + k) + r₁) // l ≤ p i g u}
      let outAct := {j : Fin ((m₀ + k) + r₁) // l ≤ outProf j g u}
      ∃ (e : outAct ≃ inAct)
        (T : Matrix outAct inAct E) (T_inv : Matrix inAct outAct E),
        T * T_inv = 1 ∧ T_inv * T = 1 ∧
        ((T.submatrix id e).det = 1 ∨ (T.submatrix id e).det = -1) ∧
        (∀ (j : outAct) (t : Fin ((m₀ + k) + r₁)), j.1 < t →
          (∑ i : inAct, T j i * F₁.M i.1 t) = 0) ∧
        (∀ (j : outAct),
          (∑ i : inAct, T j i * F₁.M i.1 j.1) = 1) ∧
        (∀ (j : outAct) (t : Fin k), m₀ ≤ j.1.val → j.1.val < m₀ + k →
          (∑ i : inAct, T j i * F₁.M i.1 (Fin.castAdd r₁ (Fin.natAdd m₀ t))) =
            if j.1 = Fin.castAdd r₁ (Fin.natAdd m₀ t) then 1 else 0)) :
    ScalarFlagMatrix E G p (Fin.append (Fin.append a₀ b) q₁) (c₁ + c₂) := by
  let e3 : (Fin m₀ ⊕ Fin k) ⊕ Fin r₁ ≃ Fin ((m₀ + k) + r₁) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let M₂_blk : Matrix ((Fin m₀ ⊕ Fin k) ⊕ Fin r₁) ((Fin m₀ ⊕ Fin k) ⊕ Fin r₁) E :=
    Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 F₂.M) 0 0 1
  let M₂_blk_inv : Matrix ((Fin m₀ ⊕ Fin k) ⊕ Fin r₁) ((Fin m₀ ⊕ Fin k) ⊕ Fin r₁) E :=
    Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 F₂.M_inv) 0 0 1
  let M₂ : Matrix (Fin ((m₀ + k) + r₁)) (Fin ((m₀ + k) + r₁)) E := M₂_blk.reindex e3 e3
  let M₂_inv : Matrix (Fin ((m₀ + k) + r₁)) (Fin ((m₀ + k) + r₁)) E := M₂_blk_inv.reindex e3 e3
  have hM₂_mul : M₂ * M₂_inv = 1 := by
    dsimp only [M₂, M₂_inv]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have h1 : M₂_blk * M₂_blk_inv = 1 := by
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [F₂.h_mul, Matrix.fromBlocks_one]
    rw [h1]; ext i j; simp [Matrix.one_apply]
  have hM₂_inv_mul : M₂_inv * M₂ = 1 := by
    dsimp only [M₂, M₂_inv]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have h1 : M₂_blk_inv * M₂_blk = 1 := by
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [F₂.h_inv_mul, Matrix.fromBlocks_one]
    rw [h1]; ext i j; simp [Matrix.one_apply]
  have hM₂_norm : ∀ σ : E →+* ℂ, OpNormLe 1 1 (M₂.map σ) ((2 : ℝ) ^ c₂) := by
    intro σ
    have hinner : OpNormLe
        (Matrix.fromBlocks (1 : Matrix (Fin m₀) (Fin m₀) ℂ) 0 0 (1 : Matrix (Fin k) (Fin k) ℂ))
        (Matrix.fromBlocks (1 : Matrix (Fin m₀) (Fin m₀) ℂ) 0 0 (1 : Matrix (Fin k) (Fin k) ℂ))
        (Matrix.fromBlocks (1 : Matrix (Fin m₀) (Fin m₀) ℂ) 0 0 (F₂.M.map σ)) ((2 : ℝ) ^ c₂) := by
      have h := OpNormLe.fromBlocks_diag
        (PosSemidef.one : (1 : Matrix (Fin m₀) (Fin m₀) ℂ).PosSemidef)
        (PosSemidef.one : (1 : Matrix (Fin k) (Fin k) ℂ).PosSemidef)
        (OpNormLe.id (Q := (1 : Matrix (Fin m₀) (Fin m₀) ℂ))) (F₂.h_norm σ)
      rw [max_eq_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))] at h
      exact h
    have houter : OpNormLe
        (Matrix.fromBlocks
          (Matrix.fromBlocks (1 : Matrix (Fin m₀) (Fin m₀) ℂ) 0 0 (1 : Matrix (Fin k) (Fin k) ℂ))
          0 0 (1 : Matrix (Fin r₁) (Fin r₁) ℂ))
        (Matrix.fromBlocks
          (Matrix.fromBlocks (1 : Matrix (Fin m₀) (Fin m₀) ℂ) 0 0 (1 : Matrix (Fin k) (Fin k) ℂ))
          0 0 (1 : Matrix (Fin r₁) (Fin r₁) ℂ))
        (M₂_blk.map σ) ((2 : ℝ) ^ c₂) := by
      have hmap : M₂_blk.map σ = Matrix.fromBlocks
          (Matrix.fromBlocks (1 : Matrix (Fin m₀) (Fin m₀) ℂ) 0 0 (F₂.M.map σ)) 0 0
          (1 : Matrix (Fin r₁) (Fin r₁) ℂ) := by
        ext x y
        rcases x with (x | x) | x <;> rcases y with (y | y) | y <;> simp [M₂_blk, Matrix.one_apply]
      rw [hmap]
      have h := OpNormLe.fromBlocks_diag
        (by rw [Matrix.fromBlocks_one]; exact (PosSemidef.one : (1 : Matrix (Fin m₀ ⊕ Fin k) (Fin m₀ ⊕ Fin k) ℂ).PosSemidef))
        (PosSemidef.one : (1 : Matrix (Fin r₁) (Fin r₁) ℂ).PosSemidef)
        hinner OpNormLe.id
      rw [max_eq_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))] at h
      exact h
    have hre := houter.reindex e3 e3
    have hI : (Matrix.fromBlocks
        (Matrix.fromBlocks (1 : Matrix (Fin m₀) (Fin m₀) ℂ) 0 0 (1 : Matrix (Fin k) (Fin k) ℂ))
        0 0 (1 : Matrix (Fin r₁) (Fin r₁) ℂ)).reindex e3 e3 = 1 := by
      rw [Matrix.fromBlocks_one, Matrix.fromBlocks_one]; ext i j; simp [Matrix.one_apply]
    have hMmap : (M₂_blk.map σ).reindex e3 e3 = M₂.map σ := by ext i j; simp [M₂]
    rw [hI, hMmap] at hre
    exact hre
  refine ⟨F₁.M * M₂, M₂_inv * F₁.M_inv, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc M₂ M₂_inv, hM₂_mul, Matrix.one_mul, F₁.h_mul]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc F₁.M_inv F₁.M, F₁.h_inv_mul, Matrix.one_mul, hM₂_inv_mul]
  · intro σ
    rw [Matrix.map_mul, pow_add]
    exact (F₁.h_norm σ).comp (hM₂_norm σ)
  · intro g u l
    obtain ⟨e₁, T₁, T₁_inv, h1a, h1b, h1d, h1u, h1g, h1std⟩ := h_std g u l
    obtain ⟨e₂, T₂, T₂_inv, h2a, h2b, h2d, h2u, h2g⟩ := F₂.h_level g u l
    let prof₁ := Fin.append (Fin.append a₀ a) q₁
    let prof₂ := Fin.append (Fin.append a₀ b) q₁
    let inAct := {i : Fin ((m₀ + k) + r₁) // l ≤ p i g u}
    let midAct := {j : Fin ((m₀ + k) + r₁) // l ≤ prof₁ j g u}
    let outAct := {j : Fin ((m₀ + k) + r₁) // l ≤ prof₂ j g u}
    let a0Act := {j : Fin m₀ // l ≤ a₀ j g u}
    let aAct := {j : Fin k // l ≤ a j g u}
    let bAct := {j : Fin k // l ≤ b j g u}
    let q1Act := {j : Fin r₁ // l ≤ q₁ j g u}
    have hprof₁_e3 : ∀ x : (Fin m₀ ⊕ Fin k) ⊕ Fin r₁,
        prof₁ (e3 x) = Sum.elim (Sum.elim a₀ a) q₁ x := by
      rintro ((x | x) | x)
      · change Fin.append (Fin.append a₀ a) q₁ (Fin.castAdd r₁ (Fin.castAdd k x)) = a₀ x
        rw [Fin.append_left, Fin.append_left]
      · change Fin.append (Fin.append a₀ a) q₁ (Fin.castAdd r₁ (Fin.natAdd m₀ x)) = a x
        rw [Fin.append_left, Fin.append_right]
      · change Fin.append (Fin.append a₀ a) q₁ (Fin.natAdd (m₀ + k) x) = q₁ x
        rw [Fin.append_right]
    have hprof₂_e3 : ∀ x : (Fin m₀ ⊕ Fin k) ⊕ Fin r₁,
        prof₂ (e3 x) = Sum.elim (Sum.elim a₀ b) q₁ x := by
      rintro ((x | x) | x)
      · change Fin.append (Fin.append a₀ b) q₁ (Fin.castAdd r₁ (Fin.castAdd k x)) = a₀ x
        rw [Fin.append_left, Fin.append_left]
      · change Fin.append (Fin.append a₀ b) q₁ (Fin.castAdd r₁ (Fin.natAdd m₀ x)) = b x
        rw [Fin.append_left, Fin.append_right]
      · change Fin.append (Fin.append a₀ b) q₁ (Fin.natAdd (m₀ + k) x) = q₁ x
        rw [Fin.append_right]
    let eMid : (a0Act ⊕ aAct) ⊕ q1Act ≃ midAct :=
      ((Equiv.sumCongr sumSubtypeEquiv (Equiv.refl _)).trans sumSubtypeEquiv).trans
        (subtypeEquivOfFun e3 fun x => by
          rw [hprof₁_e3 x]; rcases x with (x | x) | x <;> rfl)
    let eOut : (a0Act ⊕ bAct) ⊕ q1Act ≃ outAct :=
      ((Equiv.sumCongr sumSubtypeEquiv (Equiv.refl _)).trans sumSubtypeEquiv).trans
        (subtypeEquivOfFun e3 fun x => by
          rw [hprof₂_e3 x]; rcases x with (x | x) | x <;> rfl)
    let eMidOut : outAct ≃ midAct :=
      eOut.symm.trans ((Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) e₂) (Equiv.refl _)).trans eMid)
    let S₂ : Matrix outAct midAct E :=
      (Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 T₂) 0 0 1).reindex eOut eMid
    let S₂_inv : Matrix midAct outAct E :=
      (Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 T₂_inv) 0 0 1).reindex eMid eOut
    have hS₂_mul : S₂ * S₂_inv = 1 := by
      dsimp only [S₂, S₂_inv]
      rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [h2a, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
        Matrix.fromBlocks_one]
      ext x y; simp [Matrix.one_apply]
    have hS₂_inv_mul : S₂_inv * S₂ = 1 := by
      dsimp only [S₂, S₂_inv]
      rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [h2b, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
        Matrix.fromBlocks_one]
      ext x y; simp [Matrix.one_apply]
    have hS₂_det : (S₂.submatrix id eMidOut).det = 1 ∨ (S₂.submatrix id eMidOut).det = -1 := by
      have hsub : S₂.submatrix id eMidOut =
          (Matrix.fromBlocks (Matrix.fromBlocks (1 : Matrix a0Act a0Act E) 0 0 (T₂.submatrix id e₂))
            0 0 (1 : Matrix q1Act q1Act E)).reindex eOut eOut := by
        ext x y
        simp only [S₂, eMidOut, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply,
          Equiv.symm_apply_apply, id_eq]
        rcases eOut.symm x with (x | x) | x <;> rcases eOut.symm y with (y | y) | y <;> simp
      rw [hsub, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁,
        Matrix.det_one, Matrix.det_one, one_mul, mul_one]
      exact h2d
    let T : Matrix outAct inAct E := S₂ * T₁
    let T_inv : Matrix inAct outAct E := T₁_inv * S₂_inv
    refine ⟨eMidOut.trans e₁, T, T_inv, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc T₁ T₁_inv, h1a, Matrix.one_mul, hS₂_mul]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc S₂_inv S₂, hS₂_inv_mul, Matrix.one_mul, h1b]
    · have hmul_sub : T.submatrix id (eMidOut.trans e₁) =
          S₂.submatrix id eMidOut * (T₁.submatrix id e₁).reindex eMidOut.symm eMidOut.symm := by
        ext x y
        simp only [T, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.reindex_apply,
          Equiv.trans_apply, Equiv.symm_symm, id_eq]
        rw [← Equiv.sum_comp eMidOut]
      rw [hmul_sub, Matrix.det_mul, Matrix.det_reindex_self]
      rcases hS₂_det with h2 | h2 <;> rcases h1d with h1 | h1 <;> simp [h1, h2]
    · -- Compute `(T * (F₁.M * M₂)) j t = ∑ m, (∑ i, T₁ m i * F₁.M i.1 s) * M₂ s t`
      have hP_entry : ∀ (j : outAct) (t : Fin ((m₀ + k) + r₁)),
          (∑ i : inAct, T j i * (F₁.M * M₂) i.1 t) =
          ∑ x : (Fin m₀ ⊕ Fin k) ⊕ Fin r₁,
            (∑ m : midAct, S₂ j m * (∑ i : inAct, T₁ m i * F₁.M i.1 (e3 x))) *
              M₂_blk x (e3.symm t) := by
        intro j t
        have hstep1 : (∑ i : inAct, T j i * (F₁.M * M₂) i.1 t) =
            ∑ s : Fin ((m₀ + k) + r₁),
              (∑ m : midAct, S₂ j m * (∑ i : inAct, T₁ m i * F₁.M i.1 s)) * M₂ s t := by
          simp only [T, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hstep1, ← Equiv.sum_comp e3]
        refine Finset.sum_congr rfl fun x _ => by simp [M₂]
      intro j t hjt
      rw [hP_entry j t]
      cases hj : eOut.symm j with
      | inl hj' => cases hj' with
        | inl j0 =>
          have hj_eq : j.1 = e3 (Sum.inl (Sum.inl j0.1)) := by
            have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
          let m0 : midAct := eMid (Sum.inl (Sum.inl j0))
          have hS_single : ∀ s : Fin ((m₀ + k) + r₁),
              (∑ m : midAct, S₂ j m * (∑ i : inAct, T₁ m i * F₁.M i.1 s)) =
              ∑ i : inAct, T₁ m0 i * F₁.M i.1 s := fun s => by
            rw [Finset.sum_eq_single m0]
            · simp [S₂, hj, m0]
            · intro m _ hm
              have hne : eMid.symm m ≠ Sum.inl (Sum.inl j0) := fun h => hm (eMid.symm.injective (by simpa [m0] using h))
              have h0 : S₂ j m = 0 := by
                simp only [S₂, Matrix.reindex_apply, Matrix.submatrix_apply, hj]
                rcases h' : eMid.symm m with (x | x) | x
                · have hx : j0 ≠ x := fun hx => hne (by rw [h', hx])
                  simp [hx]
                · simp
                · simp
              rw [h0, zero_mul]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          simp_rw [hS_single]
          cases ht : e3.symm t with
          | inl ht' => cases ht' with
            | inl t0 =>
              have ht_eq : t = e3 (Sum.inl (Sum.inl t0)) := by
                have := e3.apply_symm_apply t; rw [ht] at this; exact this.symm
              have hlt : m0.1 < t := by
                change e3 (Sum.inl (Sum.inl j0.1)) < t
                rw [← hj_eq]; exact hjt
              rw [Finset.sum_eq_single (Sum.inl (Sum.inl t0))]
              · simp only [M₂_blk, Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq, mul_one]
                exact h1u m0 (e3 (Sum.inl (Sum.inl t0))) (ht_eq ▸ hlt)
              · rintro ((x | x) | x) _ hne
                · have hx : x ≠ t0 := fun h => hne (by rw [h])
                  simp [M₂_blk, hx]
                · simp [M₂_blk]
                · simp [M₂_blk]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            | inr ta =>
              refine Finset.sum_eq_zero fun x _ => ?_
              rcases x with (x | x) | x
              · simp [M₂_blk]
              · have hlt : m0.1 < e3 (Sum.inl (Sum.inr x)) := by
                  change (Fin.castAdd r₁ (Fin.castAdd k j0.1) : Fin ((m₀ + k) + r₁)) <
                    Fin.castAdd r₁ (Fin.natAdd m₀ x)
                  simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
                rw [h1u m0 _ hlt, zero_mul]
              · simp [M₂_blk]
          | inr tq =>
            refine Finset.sum_eq_zero fun x _ => ?_
            rcases x with (x | x) | x
            · simp [M₂_blk]
            · simp [M₂_blk]
            · have hlt : m0.1 < e3 (Sum.inr x) := by
                change (Fin.castAdd r₁ (Fin.castAdd k j0.1) : Fin ((m₀ + k) + r₁)) <
                  Fin.natAdd (m₀ + k) x
                simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
              rw [h1u m0 _ hlt, zero_mul]
        | inr jb =>
          have hj_eq : j.1 = e3 (Sum.inl (Sum.inr jb.1)) := by
            have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
          have hS_mid : ∀ s : Fin ((m₀ + k) + r₁),
              (∑ m : midAct, S₂ j m * (∑ i : inAct, T₁ m i * F₁.M i.1 s)) =
              ∑ ma : aAct, T₂ jb ma * (∑ i : inAct, T₁ (eMid (Sum.inl (Sum.inr ma))) i * F₁.M i.1 s) := fun s => by
            rw [← Equiv.sum_comp eMid, Fintype.sum_sum_type, Fintype.sum_sum_type]
            have h0a : ∑ ma : a0Act, S₂ j (eMid (Sum.inl (Sum.inl ma))) *
                (∑ i : inAct, T₁ (eMid (Sum.inl (Sum.inl ma))) i * F₁.M i.1 s) = 0 :=
              Finset.sum_eq_zero fun _ _ => by simp [S₂, hj]
            have h0q : ∑ mq : q1Act, S₂ j (eMid (Sum.inr mq)) *
                (∑ i : inAct, T₁ (eMid (Sum.inr mq)) i * F₁.M i.1 s) = 0 :=
              Finset.sum_eq_zero fun _ _ => by simp [S₂, hj]
            rw [h0a, zero_add, h0q, add_zero]
            refine Finset.sum_congr rfl fun ma _ => by simp [S₂, hj]
          simp_rw [hS_mid]
          cases ht : e3.symm t with
          | inl ht' => cases ht' with
            | inl t0 =>
              exfalso
              have ht_eq : t = e3 (Sum.inl (Sum.inl t0)) := by
                have := e3.apply_symm_apply t; rw [ht] at this; exact this.symm
              rw [hj_eq, ht_eq] at hjt
              change (Fin.castAdd r₁ (Fin.natAdd m₀ jb.1) : Fin ((m₀ + k) + r₁)) <
                Fin.castAdd r₁ (Fin.castAdd k t0) at hjt
              simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hjt; omega
            | inr tb =>
              have ht_eq : t = e3 (Sum.inl (Sum.inr tb)) := by
                have := e3.apply_symm_apply t; rw [ht] at this; exact this.symm
              have hlt : jb.1 < tb := by
                rw [hj_eq, ht_eq] at hjt
                change (Fin.castAdd r₁ (Fin.natAdd m₀ jb.1) : Fin ((m₀ + k) + r₁)) <
                  Fin.castAdd r₁ (Fin.natAdd m₀ tb) at hjt
                simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hjt ⊢; omega
              rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
              have h0a : ∀ f : Fin m₀ → E,
                  ∑ x : Fin m₀, f x * M₂_blk (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inr tb)) = 0 :=
                fun _ => Finset.sum_eq_zero fun _ _ => by simp [M₂_blk]
              have h0q : ∀ f : Fin r₁ → E,
                  ∑ x : Fin r₁, f x * M₂_blk (Sum.inr x) (Sum.inl (Sum.inr tb)) = 0 :=
                fun _ => Finset.sum_eq_zero fun _ _ => by simp [M₂_blk]
              rw [h0a, zero_add, h0q, add_zero]
              have hmiddle : ∀ x : Fin k,
                  (∑ ma : aAct, T₂ jb ma *
                    (∑ i : inAct, T₁ (eMid (Sum.inl (Sum.inr ma))) i * F₁.M i.1 (e3 (Sum.inl (Sum.inr x))))) *
                    M₂_blk (Sum.inl (Sum.inr x)) (Sum.inl (Sum.inr tb)) =
                  ∑ ma : aAct, (if ma.1 = x then T₂ jb ma * F₂.M ma.1 tb else 0) := fun x => by
                have hstd_ma : ∀ ma : aAct,
                    (∑ i : inAct, T₁ (eMid (Sum.inl (Sum.inr ma))) i * F₁.M i.1 (e3 (Sum.inl (Sum.inr x)))) =
                    if ma.1 = x then 1 else 0 := fun ma => by
                  have hval : (eMid (Sum.inl (Sum.inr ma))).1 = Fin.castAdd r₁ (Fin.natAdd m₀ ma.1) := rfl
                  have hge : m₀ ≤ (eMid (Sum.inl (Sum.inr ma))).1.val := by rw [hval]; simp
                  have hlt' : (eMid (Sum.inl (Sum.inr ma))).1.val < m₀ + k := by rw [hval]; simp
                  have h1 := h1std (eMid (Sum.inl (Sum.inr ma))) x hge hlt'
                  change (∑ i : inAct, T₁ (eMid (Sum.inl (Sum.inr ma))) i * F₁.M i.1 (Fin.castAdd r₁ (Fin.natAdd m₀ x))) = _
                  rw [h1, hval]
                  have heq_iff : (Fin.castAdd r₁ (Fin.natAdd m₀ ma.1) = Fin.castAdd r₁ (Fin.natAdd m₀ x)) ↔ ma.1 = x := by
                    simp [Fin.ext_iff]
                  simp [heq_iff]
                simp_rw [hstd_ma, M₂_blk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
                  Finset.sum_mul]
                refine Finset.sum_congr rfl fun ma _ => by split_ifs with h <;> simp [h]
              simp_rw [hmiddle]
              rw [Finset.sum_comm]
              have hcollapse : ∀ ma : aAct,
                  (∑ x : Fin k, if ma.1 = x then T₂ jb ma * F₂.M ma.1 tb else 0) =
                  T₂ jb ma * F₂.M ma.1 tb := fun ma => by
                rw [Finset.sum_ite_eq Finset.univ ma.1]; simp
              simp_rw [hcollapse]
              exact h2u jb tb hlt
          | inr tq =>
            refine Finset.sum_eq_zero fun x _ => ?_
            rcases x with (x | x) | x
            · simp [M₂_blk]
            · simp [M₂_blk]
            · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun ma _ => ?_) _
              have hlt : (eMid (Sum.inl (Sum.inr ma))).1 < e3 (Sum.inr x) := by
                change (Fin.castAdd r₁ (Fin.natAdd m₀ ma.1) : Fin ((m₀ + k) + r₁)) < Fin.natAdd (m₀ + k) x
                simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
              rw [h1u _ _ hlt, mul_zero]
      | inr jq =>
        have hj_eq : j.1 = e3 (Sum.inr jq.1) := by
          have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
        let mq : midAct := eMid (Sum.inr jq)
        have hS_single : ∀ s : Fin ((m₀ + k) + r₁),
            (∑ m : midAct, S₂ j m * (∑ i : inAct, T₁ m i * F₁.M i.1 s)) =
            ∑ i : inAct, T₁ mq i * F₁.M i.1 s := fun s => by
          rw [Finset.sum_eq_single mq]
          · simp [S₂, hj, mq]
          · intro m _ hm
            have hne : eMid.symm m ≠ Sum.inr jq := fun h => hm (eMid.symm.injective (by simpa [mq] using h))
            have h0 : S₂ j m = 0 := by
              simp only [S₂, Matrix.reindex_apply, Matrix.submatrix_apply, hj]
              rcases h' : eMid.symm m with (x | x) | x
              · simp
              · simp
              · have hx : jq ≠ x := fun hx => hne (by rw [h', hx])
                simp [hx]
            rw [h0, zero_mul]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        simp_rw [hS_single]
        cases ht : e3.symm t with
        | inl ht' =>
          exfalso
          have ht_eq : t = e3 (Sum.inl ht') := by
            have := e3.apply_symm_apply t; rw [ht] at this; exact this.symm
          rw [hj_eq, ht_eq] at hjt
          rcases ht' with t0 | tb
          · change (Fin.natAdd (m₀ + k) jq.1 : Fin ((m₀ + k) + r₁)) < Fin.castAdd r₁ (Fin.castAdd k t0) at hjt
            simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hjt; omega
          · change (Fin.natAdd (m₀ + k) jq.1 : Fin ((m₀ + k) + r₁)) < Fin.castAdd r₁ (Fin.natAdd m₀ tb) at hjt
            simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hjt; omega
        | inr tq =>
          have ht_eq : t = e3 (Sum.inr tq) := by
            have := e3.apply_symm_apply t; rw [ht] at this; exact this.symm
          have hlt : mq.1 < t := by
            change e3 (Sum.inr jq.1) < t
            rw [← hj_eq]; exact hjt
          rw [Finset.sum_eq_single (Sum.inr tq)]
          · simp only [M₂_blk, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, mul_one]
            exact h1u mq (e3 (Sum.inr tq)) (ht_eq ▸ hlt)
          · rintro ((x | x) | x) _ hne
            · simp [M₂_blk]
            · simp [M₂_blk]
            · have hx : x ≠ tq := fun h => hne (by rw [h])
              simp [M₂_blk, hx]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · -- Diagonal entry `(T * (F₁.M * M₂)) j j.1 = 1`
      have hP_entry : ∀ (j : outAct) (t : Fin ((m₀ + k) + r₁)),
          (∑ i : inAct, T j i * (F₁.M * M₂) i.1 t) =
          ∑ x : (Fin m₀ ⊕ Fin k) ⊕ Fin r₁,
            (∑ m : midAct, S₂ j m * (∑ i : inAct, T₁ m i * F₁.M i.1 (e3 x))) *
              M₂_blk x (e3.symm t) := by
        intro j t
        have hstep1 : (∑ i : inAct, T j i * (F₁.M * M₂) i.1 t) =
            ∑ s : Fin ((m₀ + k) + r₁),
              (∑ m : midAct, S₂ j m * (∑ i : inAct, T₁ m i * F₁.M i.1 s)) * M₂ s t := by
          simp only [T, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hstep1, ← Equiv.sum_comp e3]
        refine Finset.sum_congr rfl fun x _ => by simp [M₂]
      intro j
      rw [hP_entry j j.1]
      cases hj : eOut.symm j with
      | inl hj' => cases hj' with
        | inl j0 =>
          have hj_sym : e3.symm j.1 = Sum.inl (Sum.inl j0.1) := by
            have := eOut.apply_symm_apply j; rw [hj] at this
            have h1 : j.1 = e3 (Sum.inl (Sum.inl j0.1)) := congrArg Subtype.val this.symm
            rw [h1, e3.symm_apply_apply]
          let m0 : midAct := eMid (Sum.inl (Sum.inl j0))
          have hS_single : ∀ s : Fin ((m₀ + k) + r₁),
              (∑ m : midAct, S₂ j m * (∑ i : inAct, T₁ m i * F₁.M i.1 s)) =
              ∑ i : inAct, T₁ m0 i * F₁.M i.1 s := fun s => by
            rw [Finset.sum_eq_single m0]
            · simp [S₂, hj, m0]
            · intro m _ hm
              have hne : eMid.symm m ≠ Sum.inl (Sum.inl j0) := fun h => hm (eMid.symm.injective (by simpa [m0] using h))
              have h0 : S₂ j m = 0 := by
                simp only [S₂, Matrix.reindex_apply, Matrix.submatrix_apply, hj]
                rcases h' : eMid.symm m with (x | x) | x
                · have hx : j0 ≠ x := fun hx => hne (by rw [h', hx])
                  simp [hx]
                · simp
                · simp
              rw [h0, zero_mul]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          simp_rw [hS_single, hj_sym]
          rw [Finset.sum_eq_single (Sum.inl (Sum.inl j0.1))]
          · simp only [M₂_blk, Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq, mul_one]
            exact h1g m0
          · rintro ((x | x) | x) _ hne
            · have hx : x ≠ j0.1 := fun h => hne (by rw [h])
              simp [M₂_blk, hx]
            · simp [M₂_blk]
            · simp [M₂_blk]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        | inr jb =>
          have hj_sym : e3.symm j.1 = Sum.inl (Sum.inr jb.1) := by
            have := eOut.apply_symm_apply j; rw [hj] at this
            have h1 : j.1 = e3 (Sum.inl (Sum.inr jb.1)) := congrArg Subtype.val this.symm
            rw [h1, e3.symm_apply_apply]
          have hS_mid : ∀ s : Fin ((m₀ + k) + r₁),
              (∑ m : midAct, S₂ j m * (∑ i : inAct, T₁ m i * F₁.M i.1 s)) =
              ∑ ma : aAct, T₂ jb ma * (∑ i : inAct, T₁ (eMid (Sum.inl (Sum.inr ma))) i * F₁.M i.1 s) := fun s => by
            rw [← Equiv.sum_comp eMid, Fintype.sum_sum_type, Fintype.sum_sum_type]
            have h0a : ∑ ma : a0Act, S₂ j (eMid (Sum.inl (Sum.inl ma))) *
                (∑ i : inAct, T₁ (eMid (Sum.inl (Sum.inl ma))) i * F₁.M i.1 s) = 0 :=
              Finset.sum_eq_zero fun _ _ => by simp [S₂, hj]
            have h0q : ∑ mq : q1Act, S₂ j (eMid (Sum.inr mq)) *
                (∑ i : inAct, T₁ (eMid (Sum.inr mq)) i * F₁.M i.1 s) = 0 :=
              Finset.sum_eq_zero fun _ _ => by simp [S₂, hj]
            rw [h0a, zero_add, h0q, add_zero]
            refine Finset.sum_congr rfl fun ma _ => by simp [S₂, hj]
          simp_rw [hS_mid, hj_sym]
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          have h0a : ∀ f : Fin m₀ → E,
              ∑ x : Fin m₀, f x * M₂_blk (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inr jb.1)) = 0 :=
            fun _ => Finset.sum_eq_zero fun _ _ => by simp [M₂_blk]
          have h0q : ∀ f : Fin r₁ → E,
              ∑ x : Fin r₁, f x * M₂_blk (Sum.inr x) (Sum.inl (Sum.inr jb.1)) = 0 :=
            fun _ => Finset.sum_eq_zero fun _ _ => by simp [M₂_blk]
          rw [h0a, zero_add, h0q, add_zero]
          have hmiddle : ∀ x : Fin k,
              (∑ ma : aAct, T₂ jb ma *
                (∑ i : inAct, T₁ (eMid (Sum.inl (Sum.inr ma))) i * F₁.M i.1 (e3 (Sum.inl (Sum.inr x))))) *
                M₂_blk (Sum.inl (Sum.inr x)) (Sum.inl (Sum.inr jb.1)) =
              ∑ ma : aAct, (if ma.1 = x then T₂ jb ma * F₂.M ma.1 jb.1 else 0) := fun x => by
            have hstd_ma : ∀ ma : aAct,
                (∑ i : inAct, T₁ (eMid (Sum.inl (Sum.inr ma))) i * F₁.M i.1 (e3 (Sum.inl (Sum.inr x)))) =
                if ma.1 = x then 1 else 0 := fun ma => by
              have hval : (eMid (Sum.inl (Sum.inr ma))).1 = Fin.castAdd r₁ (Fin.natAdd m₀ ma.1) := rfl
              have hge : m₀ ≤ (eMid (Sum.inl (Sum.inr ma))).1.val := by rw [hval]; simp
              have hlt' : (eMid (Sum.inl (Sum.inr ma))).1.val < m₀ + k := by rw [hval]; simp
              have h1 := h1std (eMid (Sum.inl (Sum.inr ma))) x hge hlt'
              change (∑ i : inAct, T₁ (eMid (Sum.inl (Sum.inr ma))) i * F₁.M i.1 (Fin.castAdd r₁ (Fin.natAdd m₀ x))) = _
              rw [h1, hval]
              have heq_iff : (Fin.castAdd r₁ (Fin.natAdd m₀ ma.1) = Fin.castAdd r₁ (Fin.natAdd m₀ x)) ↔ ma.1 = x := by
                simp [Fin.ext_iff]
              simp [heq_iff]
            simp_rw [hstd_ma, M₂_blk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun ma _ => by split_ifs with h <;> simp [h]
          simp_rw [hmiddle]
          rw [Finset.sum_comm]
          have hcollapse : ∀ ma : aAct,
              (∑ x : Fin k, if ma.1 = x then T₂ jb ma * F₂.M ma.1 jb.1 else 0) =
              T₂ jb ma * F₂.M ma.1 jb.1 := fun ma => by
            rw [Finset.sum_ite_eq Finset.univ ma.1]; simp
          simp_rw [hcollapse]
          exact h2g jb
      | inr jq =>
        have hj_sym : e3.symm j.1 = Sum.inr jq.1 := by
          have := eOut.apply_symm_apply j; rw [hj] at this
          have h1 : j.1 = e3 (Sum.inr jq.1) := congrArg Subtype.val this.symm
          rw [h1, e3.symm_apply_apply]
        let mq : midAct := eMid (Sum.inr jq)
        have hS_single : ∀ s : Fin ((m₀ + k) + r₁),
            (∑ m : midAct, S₂ j m * (∑ i : inAct, T₁ m i * F₁.M i.1 s)) =
            ∑ i : inAct, T₁ mq i * F₁.M i.1 s := fun s => by
          rw [Finset.sum_eq_single mq]
          · simp [S₂, hj, mq]
          · intro m _ hm
            have hne : eMid.symm m ≠ Sum.inr jq := fun h => hm (eMid.symm.injective (by simpa [mq] using h))
            have h0 : S₂ j m = 0 := by
              simp only [S₂, Matrix.reindex_apply, Matrix.submatrix_apply, hj]
              rcases h' : eMid.symm m with (x | x) | x
              · simp
              · simp
              · have hx : jq ≠ x := fun hx => hne (by rw [h', hx])
                simp [hx]
            rw [h0, zero_mul]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        simp_rw [hS_single, hj_sym]
        rw [Finset.sum_eq_single (Sum.inr jq.1)]
        · simp only [M₂_blk, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, mul_one]
          exact h1g mq
        · rintro ((x | x) | x) _ hne
          · simp [M₂_blk]
          · simp [M₂_blk]
          · have hx : x ≠ jq.1 := fun h => hne (by rw [h])
            simp [M₂_blk, hx]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Helper: `castEq` reindexing input/output profiles along pointwise equalities. -/
def castProf {n : ℕ} {p p' q q' : Fin n → Profile G} {c : ℕ}
    (hp : p = p') (hq : q = q') (F : ScalarFlagMatrix E G p q c) :
    ScalarFlagMatrix E G p' q' c := by
  subst hp hq; exact F

@[simp] lemma castDim_M {n₁ n₂ : ℕ} (h : n₁ = n₂) {p q : Fin n₁ → Profile G} {c : ℕ}
    (F : ScalarFlagMatrix E G p q c) (a b : Fin n₂) :
    (castDim h F).M a b = F.M (Fin.cast h.symm a) (Fin.cast h.symm b) := by
  subst h; rfl

@[simp] lemma castProf_M {n : ℕ} {p p' q q' : Fin n → Profile G} {c : ℕ}
    (hp : p = p') (hq : q = q') (F : ScalarFlagMatrix E G p q c) (a b : Fin n) :
    (castProf hp hq F).M a b = F.M a b := by
  subst hp hq; rfl

/-- Helper: `insertMiddle` with `k ≤ 1` satisfies `h_std` on the leading block `a ++ p₂` (`m₀ = 0`),
so we can directly compose any `F₂ : (a ++ p₂) → b` into the head of `insertMiddle F₁ p₂`. -/
def seqHead {k r₁ n₂ : ℕ} (hk : k ≤ 1)
    {p : Fin (k + r₁) → Profile G} {a : Fin k → Profile G} {q₁ : Fin r₁ → Profile G}
    {p₂ : Fin n₂ → Profile G} {b : Fin (k + n₂) → Profile G}
    {c₁ c₂ : ℕ}
    (F₁ : ScalarFlagMatrix E G p (Fin.append a q₁) c₁)
    (F₂ : ScalarFlagMatrix E G (Fin.append a p₂) b c₂)
    (hdim : (k + r₁) + n₂ = (k + n₂) + r₁ := by omega) :
    ScalarFlagMatrix E G
      (Fin.append p p₂ ∘ Fin.cast hdim.symm)
      (Fin.append b q₁) (c₁ + c₂) := by
  have hdim0 : (k + r₁) + n₂ = (0 + (k + n₂)) + r₁ := by omega
  have hdim0' : (0 + (k + n₂)) + r₁ = (k + n₂) + r₁ := by omega
  let Fmid_raw := insertMiddle F₁ p₂
  have hout_mid : (Fin.append (Fin.append a p₂) q₁ ∘ Fin.cast (by omega : (k + r₁) + n₂ = (k + n₂) + r₁)) ∘
      Fin.cast hdim0.symm =
      Fin.append (Fin.append (Fin.elim0 : Fin 0 → Profile G) (Fin.append a p₂)) q₁ := by
    ext i
    simp only [Function.comp_apply, Fin.cast_cast]
    by_cases hlt : i.val < k + n₂
    · have ha : Fin.cast (by omega : (0 + (k + n₂)) + r₁ = (k + n₂) + r₁) i =
          Fin.castAdd r₁ ⟨i.val, hlt⟩ := Fin.ext (by simp)
      have hb : i = Fin.castAdd r₁ (Fin.natAdd 0 ⟨i.val, hlt⟩) := Fin.ext (by simp)
      rw [ha, Fin.append_left]
      conv_rhs => rw [hb]; rw [Fin.append_left, Fin.append_right]
    · have ha : Fin.cast (by omega : (0 + (k + n₂)) + r₁ = (k + n₂) + r₁) i =
          Fin.natAdd (k + n₂) ⟨i.val - (k + n₂), by omega⟩ := Fin.ext (by simp; omega)
      have hb : i = Fin.natAdd (0 + (k + n₂)) ⟨i.val - (k + n₂), by omega⟩ := Fin.ext (by simp; omega)
      rw [ha, Fin.append_right]
      conv_rhs => rw [hb]; rw [Fin.append_right]
  let Fmid : ScalarFlagMatrix E G
      (Fin.append p p₂ ∘ Fin.cast hdim0.symm)
      (Fin.append (Fin.append (Fin.elim0 : Fin 0 → Profile G) (Fin.append a p₂)) q₁) c₁ :=
    castProf rfl hout_mid (castDim hdim0 Fmid_raw)
  let eOutIdx : Fin (k + r₁) ⊕ Fin n₂ ≃ Fin ((k + r₁) + n₂) :=
    { toFun := Sum.elim
        (fun j => if h : j.val < k then ⟨j.val, by omega⟩ else ⟨j.val + n₂, by omega⟩)
        (fun j => ⟨k + j.val, by omega⟩)
      invFun := fun j =>
        if h1 : j.val < k then Sum.inl ⟨j.val, by omega⟩
        else if h2 : j.val < k + n₂ then Sum.inr ⟨j.val - k, by omega⟩
        else Sum.inl ⟨j.val - n₂, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl j =>
          by_cases h : j.val < k
          · simp [h]
          · have h1 : ¬ (j.val + n₂ < k) := by omega
            have h2 : ¬ (j.val + n₂ < k + n₂) := by omega
            simp [h, h1, h2]
        | inr j =>
          have h1 : ¬ (k + j.val < k) := by omega
          have h2 : k + j.val < k + n₂ := by omega
          simp [h1, h2]
      right_inv := fun j => by
        by_cases h1 : j.val < k
        · simp [h1]
        · by_cases h2 : j.val < k + n₂
          · simp [h1, h2, Fin.ext_iff]; omega
          · have h3 : ¬ (j.val - n₂ < k) := by omega
            simp [h1, h2, h3, Fin.ext_iff]; omega }
  have hM_eq : ∀ (x y : Fin ((0 + (k + n₂)) + r₁)),
      Fmid.M x y = (Matrix.fromBlocks F₁.M 0 0 (1 : Matrix (Fin n₂) (Fin n₂) E)).reindex
        finSumFinEquiv eOutIdx (Fin.cast hdim0.symm x) (Fin.cast hdim0.symm y) := by
    intro x y
    dsimp only [Fmid, Fmid_raw]
    rw [castProf_M, castDim_M]; rfl
  have hstd : ∀ (g : G) (u l : ℝ),
      let outProf := Fin.append (Fin.append (Fin.elim0 : Fin 0 → Profile G) (Fin.append a p₂)) q₁
      let inAct := {i : Fin ((0 + (k + n₂)) + r₁) // l ≤ (Fin.append p p₂ ∘ Fin.cast hdim0.symm) i g u}
      let outAct := {j : Fin ((0 + (k + n₂)) + r₁) // l ≤ outProf j g u}
      ∃ (e : outAct ≃ inAct)
        (T : Matrix outAct inAct E) (T_inv : Matrix inAct outAct E),
        T * T_inv = 1 ∧ T_inv * T = 1 ∧
        ((T.submatrix id e).det = 1 ∨ (T.submatrix id e).det = -1) ∧
        (∀ (j : outAct) (t : Fin ((0 + (k + n₂)) + r₁)), j.1 < t →
          (∑ i : inAct, T j i * Fmid.M i.1 t) = 0) ∧
        (∀ (j : outAct),
          (∑ i : inAct, T j i * Fmid.M i.1 j.1) = 1) ∧
        (∀ (j : outAct) (t : Fin (k + n₂)), 0 ≤ j.1.val → j.1.val < 0 + (k + n₂) →
          (∑ i : inAct, T j i * Fmid.M i.1 (Fin.castAdd r₁ (Fin.natAdd 0 t))) =
            if j.1 = Fin.castAdd r₁ (Fin.natAdd 0 t) then 1 else 0) := by
    intro g u l outProf inAct outAct
    obtain ⟨e₁, T₁, T₁_inv, h1a, h1b, h1d, h1u, h1g⟩ := F₁.h_level g u l
    let in₁ := {i : Fin (k + r₁) // l ≤ p i g u}
    let in₂ := {i : Fin n₂ // l ≤ p₂ i g u}
    let out₁ := {j : Fin (k + r₁) // l ≤ Fin.append a q₁ j g u}
    let eInIdx : Fin (k + r₁) ⊕ Fin n₂ ≃ Fin ((0 + (k + n₂)) + r₁) :=
      finSumFinEquiv.trans (finCongr hdim0)
    let eOutIdx' : Fin (k + r₁) ⊕ Fin n₂ ≃ Fin ((0 + (k + n₂)) + r₁) :=
      eOutIdx.trans (finCongr hdim0)
    have houtProf_eq : ∀ x : Fin (k + r₁) ⊕ Fin n₂,
        outProf (eOutIdx' x) = Sum.elim (Fin.append a q₁) p₂ x := by
      intro x
      dsimp only [outProf, eOutIdx']
      simp only [Equiv.trans_apply, finCongr_apply]
      cases x with
      | inl j =>
        by_cases hj : j.val < k
        · have h1 : Fin.cast hdim0 (eOutIdx (Sum.inl j)) =
              Fin.castAdd r₁ (Fin.natAdd 0 (Fin.castAdd n₂ ⟨j.val, hj⟩)) :=
            Fin.ext (by simp [eOutIdx, hj])
          have h2 : j = Fin.castAdd r₁ ⟨j.val, hj⟩ := Fin.ext rfl
          simp only [Sum.elim_inl]
          rw [h1, Fin.append_left, Fin.append_right, Fin.append_left]
          conv_rhs => rw [h2]; rw [Fin.append_left]
        · have h1 : Fin.cast hdim0 (eOutIdx (Sum.inl j)) =
              Fin.natAdd (0 + (k + n₂)) ⟨j.val - k, by omega⟩ :=
            Fin.ext (by simp [eOutIdx, hj]; omega)
          have h2 : j = Fin.natAdd k ⟨j.val - k, by omega⟩ := Fin.ext (by simp; omega)
          simp only [Sum.elim_inl]
          rw [h1, Fin.append_right]
          conv_rhs => rw [h2]; rw [Fin.append_right]
      | inr j =>
        have h1 : Fin.cast hdim0 (eOutIdx (Sum.inr j)) =
            Fin.castAdd r₁ (Fin.natAdd 0 (Fin.natAdd k j)) :=
          Fin.ext (by simp [eOutIdx])
        simp only [Sum.elim_inr]
        rw [h1, Fin.append_left, Fin.append_right, Fin.append_right]
    let eIn : in₁ ⊕ in₂ ≃ inAct :=
      sumSubtypeEquiv.trans (subtypeEquivOfFun eInIdx fun x => by
        simp only [Function.comp_apply, eInIdx, Equiv.trans_apply, finCongr_apply,
          Fin.cast_cast, Fin.cast_refl, id_eq]
        cases x <;> simp [Fin.append_left, Fin.append_right])
    let eOut : out₁ ⊕ in₂ ≃ outAct :=
      sumSubtypeEquiv.trans (subtypeEquivOfFun eOutIdx' fun x => by
        rw [houtProf_eq x]; cases x <;> rfl)
    let e : outAct ≃ inAct := eOut.symm.trans ((Equiv.sumCongr e₁ (Equiv.refl _)).trans eIn)
    let T : Matrix outAct inAct E := (Matrix.fromBlocks T₁ 0 0 1).reindex eOut eIn
    let T_inv : Matrix inAct outAct E := (Matrix.fromBlocks T₁_inv 0 0 1).reindex eIn eOut
    have hM_at : ∀ (x y : Fin (k + r₁) ⊕ Fin n₂),
        Fmid.M (eInIdx x) (eOutIdx' y) =
          Matrix.fromBlocks F₁.M 0 0 (1 : Matrix (Fin n₂) (Fin n₂) E) x y := by
      intro x y
      rw [hM_eq]
      simp [eInIdx, eOutIdx', Matrix.reindex_apply]
    refine ⟨e, T, T_inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [T, T_inv]
      rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply]
      simp only [h1a, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
        Matrix.fromBlocks_one]
      ext x y; simp [Matrix.one_apply]
    · dsimp only [T, T_inv]
      rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply]
      simp only [h1b, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
        Matrix.fromBlocks_one]
      ext x y; simp [Matrix.one_apply]
    · have hsub : T.submatrix id e =
          (Matrix.fromBlocks (T₁.submatrix id e₁) 0 0 (1 : Matrix in₂ in₂ E)).reindex eOut eOut := by
        ext x y
        simp only [T, e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply,
          Equiv.symm_apply_apply, id_eq]
        cases eOut.symm x <;> cases eOut.symm y <;> simp
      rw [hsub, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
      exact h1d
    · intro j t hjt
      rw [← Equiv.sum_comp eIn, Fintype.sum_sum_type]
      cases hj : eOut.symm j with
      | inl j₁ =>
        have hj_eq : j.1 = eOutIdx' (Sum.inl j₁.1) := by
          have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
        have hright0 : ∑ i : in₂, T j (eIn (Sum.inr i)) * Fmid.M (eIn (Sum.inr i)).1 t = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [T, hj]
        rw [hright0, add_zero]
        cases ht : eOutIdx'.symm t with
        | inl t₁ =>
          have ht_eq : t = eOutIdx' (Sum.inl t₁) := by
            have := eOutIdx'.apply_symm_apply t; rw [ht] at this; exact this.symm
          have hlt : j₁.1 < t₁ := by
            rw [hj_eq, ht_eq] at hjt
            simp only [eOutIdx', Equiv.trans_apply, finCongr_apply,
              eOutIdx, Equiv.coe_fn_mk, Sum.elim_inl] at hjt
            split_ifs at hjt <;> simp only [Fin.lt_def, Fin.val_cast] at hjt ⊢ <;> omega
          have heq : ∑ i : in₁, T j (eIn (Sum.inl i)) * Fmid.M (eIn (Sum.inl i)).1 t =
              ∑ i : in₁, T₁ j₁ i * F₁.M i.1 t₁ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have h1 : (eIn (Sum.inl i)).1 = eInIdx (Sum.inl i.1) := rfl
            rw [h1, ht_eq, hM_at]; simp [T, hj]
          rw [heq]; exact h1u j₁ t₁ hlt
        | inr t₂ =>
          have ht_eq : t = eOutIdx' (Sum.inr t₂) := by
            have := eOutIdx'.apply_symm_apply t; rw [ht] at this; exact this.symm
          refine Finset.sum_eq_zero fun i _ => ?_
          have h1 : (eIn (Sum.inl i)).1 = eInIdx (Sum.inl i.1) := rfl
          rw [h1, ht_eq, hM_at]; simp [T, hj]
      | inr j₂ =>
        have hj_eq : j.1 = eOutIdx' (Sum.inr j₂.1) := by
          have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
        have hleft0 : ∑ i : in₁, T j (eIn (Sum.inl i)) * Fmid.M (eIn (Sum.inl i)).1 t = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [T, hj]
        rw [hleft0, zero_add]
        cases ht : eOutIdx'.symm t with
        | inl t₁ =>
          have ht_eq : t = eOutIdx' (Sum.inl t₁) := by
            have := eOutIdx'.apply_symm_apply t; rw [ht] at this; exact this.symm
          refine Finset.sum_eq_zero fun i _ => ?_
          have h1 : (eIn (Sum.inr i)).1 = eInIdx (Sum.inr i.1) := rfl
          rw [h1, ht_eq, hM_at]; simp [T, hj]
        | inr t₂ =>
          have ht_eq : t = eOutIdx' (Sum.inr t₂) := by
            have := eOutIdx'.apply_symm_apply t; rw [ht] at this; exact this.symm
          have hne : j₂.1 ≠ t₂ := fun hEq => by rw [hj_eq, ht_eq, hEq] at hjt; exact lt_irrefl _ hjt
          refine Finset.sum_eq_zero fun i _ => ?_
          have h1 : (eIn (Sum.inr i)).1 = eInIdx (Sum.inr i.1) := rfl
          rw [h1, ht_eq, hM_at]
          by_cases hij : j₂ = i
          · subst hij; simp [T, hj, hne]
          · simp [T, hj, hij]
    · intro j
      rw [← Equiv.sum_comp eIn, Fintype.sum_sum_type]
      cases hj : eOut.symm j with
      | inl j₁ =>
        have hj_eq : j.1 = eOutIdx' (Sum.inl j₁.1) := by
          have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
        have hright0 : ∑ i : in₂, T j (eIn (Sum.inr i)) * Fmid.M (eIn (Sum.inr i)).1 j.1 = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [T, hj]
        rw [hright0, add_zero]
        have heq : ∑ i : in₁, T j (eIn (Sum.inl i)) * Fmid.M (eIn (Sum.inl i)).1 j.1 =
            ∑ i : in₁, T₁ j₁ i * F₁.M i.1 j₁.1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : (eIn (Sum.inl i)).1 = eInIdx (Sum.inl i.1) := rfl
          rw [h1, hj_eq, hM_at]; simp [T, hj]
        rw [heq]; exact h1g j₁
      | inr j₂ =>
        have hj_eq : j.1 = eOutIdx' (Sum.inr j₂.1) := by
          have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
        have hleft0 : ∑ i : in₁, T j (eIn (Sum.inl i)) * Fmid.M (eIn (Sum.inl i)).1 j.1 = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [T, hj]
        rw [hleft0, zero_add]
        rw [Finset.sum_eq_single j₂]
        · have h1 : (eIn (Sum.inr j₂)).1 = eInIdx (Sum.inr j₂.1) := rfl
          rw [h1, hj_eq, hM_at]; simp [T, hj]
        · intro i _ hij; simp [T, hj, hij.symm]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · -- Standard-basis property on `0 ≤ j < k + n₂` (automatic since `k ≤ 1` and `p₂` is orthogonal block!)
      intro j t _ hjlt
      let tgt : Fin ((0 + (k + n₂)) + r₁) := Fin.castAdd r₁ (Fin.natAdd 0 t)
      change ∑ i : inAct, T j i * Fmid.M i.1 tgt = if j.1 = tgt then 1 else 0
      rw [← Equiv.sum_comp eIn, Fintype.sum_sum_type]
      cases hj : eOut.symm j with
      | inl j₁ =>
        have hj_eq : j.1 = eOutIdx' (Sum.inl j₁.1) := by
          have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
        have hj₁_lt : j₁.1.val < k := by
          by_contra hge
          have hv : j.1.val = j₁.1.val + n₂ := by
            rw [hj_eq]; simp [eOutIdx', eOutIdx, hge]
          omega
        have hright0 : ∑ i : in₂, T j (eIn (Sum.inr i)) * Fmid.M (eIn (Sum.inr i)).1 tgt = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [T, hj]
        rw [hright0, add_zero]
        cases ht : eOutIdx'.symm tgt with
        | inl t₁ =>
          have ht_eq : tgt = eOutIdx' (Sum.inl t₁) := by
            have := eOutIdx'.apply_symm_apply tgt; rw [ht] at this; exact this.symm
          have ht₁_lt : t₁.val < k := by
            by_contra hge
            have hv : tgt.val = t₁.val + n₂ := by
              rw [ht_eq]; simp [eOutIdx', eOutIdx, hge]
            have htgt : tgt.val < k + n₂ := by simp [tgt]
            omega
          have hjt1 : j₁.1 = t₁ := Fin.ext (by omega)
          have hj_tgt : j.1 = tgt := by rw [hj_eq, ht_eq, hjt1]
          rw [ite_eq_left hj_tgt]
          have heq : ∑ i : in₁, T j (eIn (Sum.inl i)) * Fmid.M (eIn (Sum.inl i)).1 tgt =
              ∑ i : in₁, T₁ j₁ i * F₁.M i.1 j₁.1 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have h1 : (eIn (Sum.inl i)).1 = eInIdx (Sum.inl i.1) := rfl
            rw [h1, ht_eq, ← hjt1, hM_at]; simp [T, hj]
          rw [heq]; exact h1g j₁
        | inr t₂ =>
          have ht_eq : tgt = eOutIdx' (Sum.inr t₂) := by
            have := eOutIdx'.apply_symm_apply tgt; rw [ht] at this; exact this.symm
          have hne : j.1 ≠ tgt := fun hEq => by
            have := congrArg eOutIdx'.symm hEq; rw [hj_eq, ht_eq, eOutIdx'.symm_apply_apply, eOutIdx'.symm_apply_apply] at this
            exact Sum.inl_ne_inr this
          rw [ite_eq_right hne]
          refine Finset.sum_eq_zero fun i _ => ?_
          have h1 : (eIn (Sum.inl i)).1 = eInIdx (Sum.inl i.1) := rfl
          rw [h1, ht_eq, hM_at]; simp [T, hj]
      | inr j₂ =>
        have hj_eq : j.1 = eOutIdx' (Sum.inr j₂.1) := by
          have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
        have hleft0 : ∑ i : in₁, T j (eIn (Sum.inl i)) * Fmid.M (eIn (Sum.inl i)).1 tgt = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [T, hj]
        rw [hleft0, zero_add]
        cases ht : eOutIdx'.symm tgt with
        | inl t₁ =>
          have ht_eq : tgt = eOutIdx' (Sum.inl t₁) := by
            have := eOutIdx'.apply_symm_apply tgt; rw [ht] at this; exact this.symm
          have hne : j.1 ≠ tgt := fun hEq => by
            have := congrArg eOutIdx'.symm hEq; rw [hj_eq, ht_eq, eOutIdx'.symm_apply_apply, eOutIdx'.symm_apply_apply] at this
            exact Sum.inr_ne_inl this
          rw [ite_eq_right hne]
          refine Finset.sum_eq_zero fun i _ => ?_
          have h1 : (eIn (Sum.inr i)).1 = eInIdx (Sum.inr i.1) := rfl
          rw [h1, ht_eq, hM_at]; simp [T, hj]
        | inr t₂ =>
          have ht_eq : tgt = eOutIdx' (Sum.inr t₂) := by
            have := eOutIdx'.apply_symm_apply tgt; rw [ht] at this; exact this.symm
          by_cases hjt2 : j₂.1 = t₂
          · have hj_tgt : j.1 = tgt := by rw [hj_eq, ht_eq, hjt2]
            rw [ite_eq_left hj_tgt]
            rw [Finset.sum_eq_single j₂]
            · have h1 : (eIn (Sum.inr j₂)).1 = eInIdx (Sum.inr j₂.1) := rfl
              rw [h1, ht_eq, ← hjt2, hM_at]; simp [T, hj]
            · intro i _ hij; simp [T, hj, hij.symm]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · have hne : j.1 ≠ tgt := fun hEq => by
              have := congrArg eOutIdx'.symm hEq; rw [hj_eq, ht_eq, eOutIdx'.symm_apply_apply, eOutIdx'.symm_apply_apply] at this
              exact hjt2 (Sum.inr.inj this)
            rw [ite_eq_right hne]
            refine Finset.sum_eq_zero fun i _ => ?_
            have h1 : (eIn (Sum.inr i)).1 = eInIdx (Sum.inr i.1) := rfl
            rw [h1, ht_eq, hM_at]
            by_cases hij : j₂ = i
            · subst hij; simp [T, hj, hjt2]
            · simp [T, hj, hij]
  let Fcomp := composeMid Fmid F₂ hstd
  refine castProf (by ext i; simp [Fin.cast_cast]) ?_ (castDim hdim0' Fcomp)
  ext i
  simp only [Function.comp_apply]
  by_cases hlt : i.val < k + n₂
  · have ha : Fin.cast hdim0'.symm i = Fin.castAdd r₁ (Fin.natAdd 0 ⟨i.val, hlt⟩) := Fin.ext (by simp)
    have hb : i = Fin.castAdd r₁ ⟨i.val, hlt⟩ := Fin.ext rfl
    rw [ha, Fin.append_left, Fin.append_right]
    conv_rhs => rw [hb]; rw [Fin.append_left]
  · have ha : Fin.cast hdim0'.symm i = Fin.natAdd (0 + (k + n₂)) ⟨i.val - (k + n₂), by omega⟩ :=
      Fin.ext (by simp; omega)
    have hb : i = Fin.natAdd (k + n₂) ⟨i.val - (k + n₂), by omega⟩ := Fin.ext (by simp; omega)
    rw [ha, Fin.append_right]
    conv_rhs => rw [hb]; rw [Fin.append_right]

/-- Helper: compose `compare2 x y` onto the leading `[x, y]` of `blockDiag (refl ![x]) F₁`,
where `F₁ : p₁ → (y :: r₁)`. -/
def compareHead {r₁ : ℕ} (x y : Profile G) {p₁ : Fin (1 + r₁) → Profile G}
    {q₁ : Fin r₁ → Profile G} {c₁ : ℕ}
    (F₁ : ScalarFlagMatrix E G p₁ (Fin.append ![y] q₁) c₁) :
    ScalarFlagMatrix E G
      (Fin.append ![x] p₁ ∘ Fin.cast (by omega : 2 + r₁ = 1 + (1 + r₁)))
      (Fin.append ![min x y, max x y] q₁) (c₁ + 1) := by
  -- Use `seqHead (k := 1)`? Even better: `blockDiag (refl ![x]) F₁` ALREADY has `0` cross-block
  -- between `x` (index `0`) and `F₁` (indices `1 .. 1 + r₁`)!
  -- Wait: `seqHead` handles `insertMiddle` with `k ≤ 1`; here `x` is on the LEFT (`Fin 1`) and `F₁` on the RIGHT (`1 + r₁`)!
  -- Notice `blockDiag (refl ![x]) F₁` has input `![x] ++ p₁` and output `![x] ++ (![y] ++ q₁) = (![x, y]) ++ q₁`!
  have hdim : 1 + (1 + r₁) = 2 + r₁ := by omega
  have h0 : Fin.append (Fin.elim0 : Fin 0 → Profile G) ![x, y] = ![x, y] := by ext i; simp
  have h0b : Fin.append (Fin.elim0 : Fin 0 → Profile G) ![min x y, max x y] = ![min x y, max x y] := by
    ext i; simp
  let Fblk := blockDiag (refl (E := E) ![x]) F₁
  have hout_eq : Fin.append ![x] (Fin.append ![y] q₁) ∘ Fin.cast hdim.symm =
      Fin.append (Fin.append (Fin.elim0 : Fin 0 → Profile G) ![x, y]) q₁ := by
    ext i
    simp only [Function.comp_apply, h0]
    by_cases h0i : i.val = 0
    · have hi1 : Fin.cast hdim.symm i = Fin.castAdd (1 + r₁) (0 : Fin 1) := Fin.ext (by simp [h0i])
      have hi2 : i = Fin.castAdd r₁ (0 : Fin 2) := Fin.ext (by simp [h0i])
      rw [hi1, hi2, Fin.append_left, Fin.append_left]; rfl
    · by_cases h1i : i.val = 1
      · have hi1 : Fin.cast hdim.symm i = Fin.natAdd 1 (Fin.castAdd r₁ (0 : Fin 1)) :=
          Fin.ext (by simp [h1i])
        have hi2 : i = Fin.castAdd r₁ (1 : Fin 2) := Fin.ext (by simp [h1i])
        rw [hi1, hi2, Fin.append_right, Fin.append_left, Fin.append_left]; rfl
      · have hi1 : Fin.cast hdim.symm i = Fin.natAdd 1 (Fin.natAdd 1 ⟨i.val - 2, by omega⟩) :=
          Fin.ext (by simp; omega)
        have hi2 : i = Fin.natAdd 2 ⟨i.val - 2, by omega⟩ := Fin.ext (by simp; omega)
        rw [hi1, Fin.append_right, Fin.append_right]
        conv_rhs => rw [hi2]; rw [Fin.append_right]
  let Fmid : ScalarFlagMatrix E G
      (Fin.append ![x] p₁ ∘ Fin.cast hdim.symm)
      (Fin.append (Fin.append (Fin.elim0 : Fin 0 → Profile G) ![x, y]) q₁) c₁ :=
    castProf rfl hout_eq (castDim hdim Fblk)
  have hM_eq : ∀ (a b : Fin (2 + r₁)),
      Fmid.M a b = (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) E) 0 0 F₁.M).reindex
        finSumFinEquiv finSumFinEquiv (Fin.cast hdim.symm a) (Fin.cast hdim.symm b) := by
    intro a b
    have h1 : Fmid.M a b = (castDim hdim Fblk).M a b :=
      castProf_M rfl hout_eq (castDim hdim Fblk) a b
    rw [h1]
    exact castDim_M hdim Fblk a b
  have hstd : ∀ (g : G) (u l : ℝ),
      let outProf := Fin.append (Fin.append (Fin.elim0 : Fin 0 → Profile G) ![x, y]) q₁
      let inAct := {i : Fin ((0 + 2) + r₁) // l ≤ (Fin.append ![x] p₁ ∘ Fin.cast hdim.symm) i g u}
      let outAct := {j : Fin ((0 + 2) + r₁) // l ≤ outProf j g u}
      ∃ (e : outAct ≃ inAct)
        (T : Matrix outAct inAct E) (T_inv : Matrix inAct outAct E),
        T * T_inv = 1 ∧ T_inv * T = 1 ∧
        ((T.submatrix id e).det = 1 ∨ (T.submatrix id e).det = -1) ∧
        (∀ (j : outAct) (t : Fin ((0 + 2) + r₁)), j.1 < t →
          (∑ i : inAct, T j i * Fmid.M i.1 t) = 0) ∧
        (∀ (j : outAct),
          (∑ i : inAct, T j i * Fmid.M i.1 j.1) = 1) ∧
        (∀ (j : outAct) (t : Fin 2), 0 ≤ j.1.val → j.1.val < 0 + 2 →
          (∑ i : inAct, T j i * Fmid.M i.1 (Fin.castAdd r₁ (Fin.natAdd 0 t))) =
            if j.1 = Fin.castAdd r₁ (Fin.natAdd 0 t) then 1 else 0) := by
    intro g u l outProf inAct outAct
    obtain ⟨e₁, T₁, T₁_inv, h1a, h1b, h1d, h1u, h1g⟩ := F₁.h_level g u l
    let in₀ := {i : Fin 1 // l ≤ (![x] : Fin 1 → Profile G) i g u}
    let in₁ := {i : Fin (1 + r₁) // l ≤ p₁ i g u}
    let out₁ := {j : Fin (1 + r₁) // l ≤ Fin.append ![y] q₁ j g u}
    let eIdx : Fin 1 ⊕ Fin (1 + r₁) ≃ Fin ((0 + 2) + r₁) :=
      finSumFinEquiv.trans (finCongr hdim)
    have hout_eIdx : ∀ s : Fin 1 ⊕ Fin (1 + r₁),
        outProf (eIdx s) = Sum.elim ![x] (Fin.append ![y] q₁) s := by
      intro s
      have h1 : outProf (eIdx s) = (Fin.append ![x] (Fin.append ![y] q₁) ∘ Fin.cast hdim.symm) (eIdx s) := by
        rw [hout_eq]
      rw [h1]
      simp only [Function.comp_apply, eIdx, Equiv.trans_apply, finCongr_apply,
        Fin.cast_cast, Fin.cast_refl, id_eq]
      cases s <;> simp [Fin.append_left, Fin.append_right]
    let eIn : in₀ ⊕ in₁ ≃ inAct :=
      sumSubtypeEquiv.trans (subtypeEquivOfFun eIdx fun s => by
        simp only [Function.comp_apply, eIdx, Equiv.trans_apply, finCongr_apply,
          Fin.cast_cast, Fin.cast_refl, id_eq]
        cases s <;> simp [Fin.append_left, Fin.append_right])
    let eOut : in₀ ⊕ out₁ ≃ outAct :=
      sumSubtypeEquiv.trans (subtypeEquivOfFun eIdx fun s => by
        rw [hout_eIdx s]; cases s <;> rfl)
    let e : outAct ≃ inAct := eOut.symm.trans ((Equiv.sumCongr (Equiv.refl _) e₁).trans eIn)
    let T : Matrix outAct inAct E := (Matrix.fromBlocks (1 : Matrix in₀ in₀ E) 0 0 T₁).reindex eOut eIn
    let T_inv : Matrix inAct outAct E := (Matrix.fromBlocks (1 : Matrix in₀ in₀ E) 0 0 T₁_inv).reindex eIn eOut
    have hM_at : ∀ (a b : Fin 1 ⊕ Fin (1 + r₁)),
        Fmid.M (eIdx a) (eIdx b) = Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) E) 0 0 F₁.M a b := by
      intro a b
      rw [hM_eq]; simp [eIdx, Matrix.reindex_apply]
    refine ⟨e, T, T_inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [T, T_inv]
      rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply]
      simp only [h1a, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
        Matrix.fromBlocks_one]
      ext a b; simp [Matrix.one_apply]
    · dsimp only [T, T_inv]
      rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply]
      simp only [h1b, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
        Matrix.fromBlocks_one]
      ext a b; simp [Matrix.one_apply]
    · have hsub : T.submatrix id e =
          (Matrix.fromBlocks (1 : Matrix in₀ in₀ E) 0 0 (T₁.submatrix id e₁)).reindex eOut eOut := by
        ext a b
        simp only [T, e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply,
          Equiv.symm_apply_apply, id_eq]
        cases eOut.symm a <;> cases eOut.symm b <;> simp
      rw [hsub, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
      exact h1d
    · intro j t hjt
      rw [← Equiv.sum_comp eIn, Fintype.sum_sum_type]
      cases hj : eOut.symm j with
      | inl j₀ =>
        have hj_eq : j.1 = eIdx (Sum.inl j₀.1) := by
          have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
        have hright0 : ∑ i : in₁, T j (eIn (Sum.inr i)) * Fmid.M (eIn (Sum.inr i)).1 t = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [T, hj]
        rw [hright0, add_zero]
        cases ht : eIdx.symm t with
        | inl t₀ =>
          have ht_eq : t = eIdx (Sum.inl t₀) := by
            have := eIdx.apply_symm_apply t; rw [ht] at this; exact this.symm
          have h00 : j₀.1 = t₀ := Subsingleton.elim _ _
          rw [hj_eq, ht_eq, h00] at hjt; exact absurd hjt (lt_irrefl _)
        | inr t₁ =>
          have ht_eq : t = eIdx (Sum.inr t₁) := by
            have := eIdx.apply_symm_apply t; rw [ht] at this; exact this.symm
          refine Finset.sum_eq_zero fun i _ => ?_
          have h1 : (eIn (Sum.inl i)).1 = eIdx (Sum.inl i.1) := rfl
          rw [h1, ht_eq, hM_at]; simp [T, hj]
      | inr j₁ =>
        have hj_eq : j.1 = eIdx (Sum.inr j₁.1) := by
          have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
        have hleft0 : ∑ i : in₀, T j (eIn (Sum.inl i)) * Fmid.M (eIn (Sum.inl i)).1 t = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [T, hj]
        rw [hleft0, zero_add]
        cases ht : eIdx.symm t with
        | inl t₀ =>
          have ht_eq : t = eIdx (Sum.inl t₀) := by
            have := eIdx.apply_symm_apply t; rw [ht] at this; exact this.symm
          refine Finset.sum_eq_zero fun i _ => ?_
          have h1 : (eIn (Sum.inr i)).1 = eIdx (Sum.inr i.1) := rfl
          rw [h1, ht_eq, hM_at]; simp [T, hj]
        | inr t₁ =>
          have ht_eq : t = eIdx (Sum.inr t₁) := by
            have := eIdx.apply_symm_apply t; rw [ht] at this; exact this.symm
          have hlt : j₁.1 < t₁ := by
            rw [hj_eq, ht_eq] at hjt
            simp only [eIdx, Equiv.trans_apply, finCongr_apply,
              finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_cast, Fin.val_natAdd] at hjt ⊢
            omega
          have heq : ∑ i : in₁, T j (eIn (Sum.inr i)) * Fmid.M (eIn (Sum.inr i)).1 t =
              ∑ i : in₁, T₁ j₁ i * F₁.M i.1 t₁ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have h1 : (eIn (Sum.inr i)).1 = eIdx (Sum.inr i.1) := rfl
            rw [h1, ht_eq, hM_at]; simp [T, hj]
          rw [heq]; exact h1u j₁ t₁ hlt
    · intro j
      rw [← Equiv.sum_comp eIn, Fintype.sum_sum_type]
      cases hj : eOut.symm j with
      | inl j₀ =>
        have hj_eq : j.1 = eIdx (Sum.inl j₀.1) := by
          have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
        have hright0 : ∑ i : in₁, T j (eIn (Sum.inr i)) * Fmid.M (eIn (Sum.inr i)).1 j.1 = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [T, hj]
        rw [hright0, add_zero]
        rw [Finset.sum_eq_single j₀]
        · have h1 : (eIn (Sum.inl j₀)).1 = eIdx (Sum.inl j₀.1) := rfl
          rw [h1, hj_eq, hM_at]; simp [T, hj]
        · intro i _ hij; simp [T, hj, hij.symm]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      | inr j₁ =>
        have hj_eq : j.1 = eIdx (Sum.inr j₁.1) := by
          have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
        have hleft0 : ∑ i : in₀, T j (eIn (Sum.inl i)) * Fmid.M (eIn (Sum.inl i)).1 j.1 = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [T, hj]
        rw [hleft0, zero_add]
        have heq : ∑ i : in₁, T j (eIn (Sum.inr i)) * Fmid.M (eIn (Sum.inr i)).1 j.1 =
            ∑ i : in₁, T₁ j₁ i * F₁.M i.1 j₁.1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : (eIn (Sum.inr i)).1 = eIdx (Sum.inr i.1) := rfl
          rw [h1, hj_eq, hM_at]; simp [T, hj]
        rw [heq]; exact h1g j₁
    · -- Standard-basis property on `[x, y]` (`j.val < 2`, `t : Fin 2`)!
      intro j t _ hjlt
      let tgt : Fin ((0 + 2) + r₁) := Fin.castAdd r₁ (Fin.natAdd 0 t)
      change ∑ i : inAct, T j i * Fmid.M i.1 tgt = if j.1 = tgt then 1 else 0
      rw [← Equiv.sum_comp eIn, Fintype.sum_sum_type]
      cases hj : eOut.symm j with
      | inl j₀ =>
        have hj_eq : j.1 = eIdx (Sum.inl j₀.1) := by
          have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
        have hright0 : ∑ i : in₁, T j (eIn (Sum.inr i)) * Fmid.M (eIn (Sum.inr i)).1 tgt = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [T, hj]
        rw [hright0, add_zero]
        cases ht : eIdx.symm tgt with
        | inl t₀ =>
          have ht_eq : tgt = eIdx (Sum.inl t₀) := by
            have := eIdx.apply_symm_apply tgt; rw [ht] at this; exact this.symm
          have h00 : j₀.1 = t₀ := Subsingleton.elim _ _
          have hj_tgt : j.1 = tgt := by rw [hj_eq, ht_eq, h00]
          rw [ite_eq_left hj_tgt]
          rw [Finset.sum_eq_single j₀]
          · have h1 : (eIn (Sum.inl j₀)).1 = eIdx (Sum.inl j₀.1) := rfl
            rw [h1, ht_eq, ← h00, hM_at]; simp [T, hj]
          · intro i _ hij; simp [T, hj, hij.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        | inr t₁ =>
          have ht_eq : tgt = eIdx (Sum.inr t₁) := by
            have := eIdx.apply_symm_apply tgt; rw [ht] at this; exact this.symm
          have hne : j.1 ≠ tgt := fun hEq => by
            have := congrArg eIdx.symm hEq; rw [hj_eq, ht_eq, eIdx.symm_apply_apply, eIdx.symm_apply_apply] at this
            exact Sum.inl_ne_inr this
          rw [ite_eq_right hne]
          refine Finset.sum_eq_zero fun i _ => ?_
          have h1 : (eIn (Sum.inl i)).1 = eIdx (Sum.inl i.1) := rfl
          rw [h1, ht_eq, hM_at]; simp [T, hj]
      | inr j₁ =>
        have hj_eq : j.1 = eIdx (Sum.inr j₁.1) := by
          have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
        have hj₁_0 : j₁.1.val = 0 := by
          have hv : j.1.val = 1 + j₁.1.val := by
            rw [hj_eq]; simp [eIdx, finSumFinEquiv_apply_right]
          omega
        have hleft0 : ∑ i : in₀, T j (eIn (Sum.inl i)) * Fmid.M (eIn (Sum.inl i)).1 tgt = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [T, hj]
        rw [hleft0, zero_add]
        cases ht : eIdx.symm tgt with
        | inl t₀ =>
          have ht_eq : tgt = eIdx (Sum.inl t₀) := by
            have := eIdx.apply_symm_apply tgt; rw [ht] at this; exact this.symm
          have hne : j.1 ≠ tgt := fun hEq => by
            have := congrArg eIdx.symm hEq; rw [hj_eq, ht_eq, eIdx.symm_apply_apply, eIdx.symm_apply_apply] at this
            exact Sum.inr_ne_inl this
          rw [ite_eq_right hne]
          refine Finset.sum_eq_zero fun i _ => ?_
          have h1 : (eIn (Sum.inr i)).1 = eIdx (Sum.inr i.1) := rfl
          rw [h1, ht_eq, hM_at]; simp [T, hj]
        | inr t₁ =>
          have ht_eq : tgt = eIdx (Sum.inr t₁) := by
            have := eIdx.apply_symm_apply tgt; rw [ht] at this; exact this.symm
          have ht₁_0 : t₁.val = 0 := by
            have hv : tgt.val = 1 + t₁.val := by
              rw [ht_eq]; simp [eIdx, finSumFinEquiv_apply_right]
            have htgt : tgt.val < 2 := by simp [tgt]; omega
            omega
          have hjt1 : j₁.1 = t₁ := Fin.ext (by omega)
          have hj_tgt : j.1 = tgt := by rw [hj_eq, ht_eq, hjt1]
          rw [ite_eq_left hj_tgt]
          have heq : ∑ i : in₁, T j (eIn (Sum.inr i)) * Fmid.M (eIn (Sum.inr i)).1 tgt =
              ∑ i : in₁, T₁ j₁ i * F₁.M i.1 j₁.1 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have h1 : (eIn (Sum.inr i)).1 = eIdx (Sum.inr i.1) := rfl
            rw [h1, ht_eq, ← hjt1, hM_at]; simp [T, hj]
          rw [heq]; exact h1g j₁
  let Fcomp := composeMid Fmid (compare2 (E := E) x y) hstd
  exact castProf rfl (by rw [h0b]) Fcomp

/-- Helper: `bag (Fin.append p q) = bag p + bag q`. -/
lemma bag_fin_append {n₁ n₂ : ℕ} (p : Fin n₁ → Profile G) (q : Fin n₂ → Profile G) :
    bag (Fin.append p q) = bag p + bag q := by
  unfold bag
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_left]
  · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_right]

lemma bag_comp_equiv {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (p : J → Profile G) :
    bag (p ∘ e) = bag p := by
  unfold bag; exact Equiv.sum_comp e (fun j => ({p j} : Multiset (Profile G)))

lemma bag_fin_zero (p : Fin 0 → Profile G) : bag p = 0 := by
  unfold bag; simp

lemma bag_fin_one (p : Profile G) : bag (![p] : Fin 1 → Profile G) = {p} := by
  unfold bag; simp

/-- **Exact algebraic matrix realization of ANY `ScalarRouting.Plan`:**
every `Plan (optSpace E sU) P (optSpace E sA) R` is realized by an invertible `ScalarFlagMatrix`
over `E` with exact `±1` level transition determinants and operator norm `≤ 2 ^ c`, where
`c + (if sU.isNone ∧ sA.isSome then 1 else 0) ≤ P.card` (hence always `c ≤ P.card`!). -/
theorem metric_of_plan {U A : Space E G} {P R : Multiset (Profile G)}
    (h : Plan U P A R) :
    ∀ (sU sA : Option (Profile G)), U = optSpace E sU → A = optSpace E sA →
      ∃ (nP nR c : ℕ) (hdim : optDim sU + nP = optDim sA + nR)
        (pIn : Fin nP → Profile G) (rOut : Fin nR → Profile G),
        bag pIn = P ∧ bag rOut = R ∧
        c + (if sU.isNone ∧ sA.isSome then 1 else 0) ≤ P.card ∧
        Nonempty (ScalarFlagMatrix E G
          (Fin.append (optProf sU) pIn)
          (Fin.append (optProf sA) rOut ∘ Fin.cast hdim) c) := by
  induction h with
  | start_empty =>
    intro sU sA hU hA
    have hsU : sU = none := optSpace_injective hU.symm
    have hsA : sA = none := optSpace_injective hA.symm
    subst hsU hsA
    refine ⟨0, 0, 0, rfl, Fin.elim0, Fin.elim0, bag_fin_zero _, bag_fin_zero _, by simp,
      ⟨castProf rfl (by ext i; exact i.elim0) (refl _)⟩⟩
  | start_line p =>
    intro sU sA hU hA
    have hsU : sU = some p := optSpace_injective hU.symm
    have hsA : sA = some p := optSpace_injective hA.symm
    subst hsU hsA
    refine ⟨0, 0, 0, rfl, Fin.elim0, Fin.elim0, bag_fin_zero _, bag_fin_zero _, by simp,
      ⟨castProf rfl (by ext i; simp) (refl _)⟩⟩
  | supply_mk p =>
    intro sU sA hU hA
    have hsU : sU = none := optSpace_injective hU.symm
    have hsA : sA = some p := optSpace_injective hA.symm
    subst hsU hsA
    have hdim : optDim (none : Option (Profile G)) + 1 = optDim (some p) + 0 := rfl
    refine ⟨1, 0, 0, hdim, ![p], Fin.elim0, bag_fin_one p, bag_fin_zero _, by simp, ⟨?_⟩⟩
    refine castProf (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl) (refl (E := E) ![p])
  | absorb_mk p =>
    intro sU sA hU hA
    have hsU : sU = some p := optSpace_injective hU.symm
    have hsA : sA = none := optSpace_injective hA.symm
    subst hsU hsA
    have hdim : optDim (some p) + 0 = optDim (none : Option (Profile G)) + 1 := rfl
    refine ⟨0, 1, 0, hdim, Fin.elim0, ![p], bag_fin_zero _, bag_fin_one p, by simp, ⟨?_⟩⟩
    refine castProf (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl) (refl (E := E) ![p])
  | @seq U' A' B' P₁ P₂ R₁ R₂ h₁ h₂ ih₁ ih₂ =>
    intro sU sB hU hB
    obtain ⟨sA, hsA⟩ := (plan_is_optSpace h₁).2
    obtain ⟨nP₁, nR₁, c₁, hdim₁, p₁, r₁, hp₁, hr₁, hc₁, ⟨F₁⟩⟩ := ih₁ sU sA hU hsA
    obtain ⟨nP₂, nR₂, c₂, hdim₂, p₂, r₂, hp₂, hr₂, hc₂, ⟨F₂⟩⟩ := ih₂ sA sB hsA hB
    have hdim : optDim sU + (nP₁ + nP₂) = optDim sB + (nR₂ + nR₁) := by omega
    have hcard_add : (P₁ + P₂).card = P₁.card + P₂.card := Multiset.card_add P₁ P₂
    have hc_bound : c₁ + c₂ + (if sU.isNone ∧ sB.isSome then 1 else 0) ≤ (P₁ + P₂).card := by
      rw [hcard_add]
      cases sU <;> cases sA <;> cases sB <;> simp at hc₁ hc₂ ⊢ <;> omega
    -- First cast `F₁` to `(optProf sU ++ p₁) ∘ cast → optProf sA ++ r₁`, and `F₂` to `optProf sA ++ p₂ → optProf sB ++ r₂`
    have hk_le : optDim sA ≤ 1 := by cases sA <;> simp [optDim]
    let F₁' : ScalarFlagMatrix E G (Fin.append (optProf sU) p₁ ∘ Fin.cast hdim₁.symm)
        (Fin.append (optProf sA) r₁) c₁ :=
      castProf rfl (by ext i; simp) (castDim hdim₁ F₁)
    let F₂' : ScalarFlagMatrix E G (Fin.append (optProf sA) p₂)
        (Fin.append (optProf sB) r₂ ∘ Fin.cast hdim₂) c₂ := F₂
    let Fseq := seqHead hk_le F₁' F₂' (by omega : (optDim sA + nR₁) + nP₂ = (optDim sA + nP₂) + nR₁)
    have hdim_seq : optDim sU + (nP₁ + nP₂) = (optDim sA + nP₂) + nR₁ := by omega
    let Ffin := castDim hdim_seq.symm Fseq
    refine ⟨nP₁ + nP₂, nR₂ + nR₁, c₁ + c₂, hdim, Fin.append p₁ p₂, Fin.append r₂ r₁,
      by rw [bag_fin_append, hp₁, hp₂], by rw [bag_fin_append, hr₁, hr₂, add_comm],
      hc_bound, ⟨?_⟩⟩
    refine castProf ?_ ?_ Ffin
    · ext i
      simp only [Function.comp_apply, Fin.cast_cast]
      by_cases h1 : i.val < optDim sU
      · have hi1 : i = Fin.castAdd (nP₁ + nP₂) ⟨i.val, h1⟩ := Fin.ext rfl
        have hi2 : Fin.cast (by omega : optDim sU + (nP₁ + nP₂) = (optDim sA + nR₁) + nP₂) i =
            Fin.castAdd nP₂ (Fin.cast hdim₁ (Fin.castAdd nP₁ ⟨i.val, h1⟩)) :=
          Fin.ext (by simp)
        rw [hi2, Fin.append_left, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
          Fin.append_left]
        conv_rhs => rw [hi1]; rw [Fin.append_left]
      · by_cases h2 : i.val < optDim sU + nP₁
        · have hi1 : i = Fin.natAdd (optDim sU) (Fin.castAdd nP₂ ⟨i.val - optDim sU, by omega⟩) :=
            Fin.ext (by simp; omega)
          have hi2 : Fin.cast (by omega : optDim sU + (nP₁ + nP₂) = (optDim sA + nR₁) + nP₂) i =
              Fin.castAdd nP₂ (Fin.cast hdim₁ (Fin.natAdd (optDim sU) ⟨i.val - optDim sU, by omega⟩)) :=
            Fin.ext (by simp; omega)
          rw [hi2, Fin.append_left, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
            Fin.append_right]
          conv_rhs => rw [hi1]; rw [Fin.append_right, Fin.append_left]
        · have hi1 : i = Fin.natAdd (optDim sU) (Fin.natAdd nP₁ ⟨i.val - (optDim sU + nP₁), by omega⟩) :=
            Fin.ext (by simp; omega)
          have hi2 : Fin.cast (by omega : optDim sU + (nP₁ + nP₂) = (optDim sA + nR₁) + nP₂) i =
              Fin.natAdd (optDim sA + nR₁) ⟨i.val - (optDim sU + nP₁), by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hi2, Fin.append_right]
          conv_rhs => rw [hi1]; rw [Fin.append_right, Fin.append_right]
    · ext i
      simp only [Function.comp_apply]
      by_cases h1 : i.val < optDim sB
      · have hi1 : Fin.cast hdim_seq i = Fin.castAdd nR₁ (Fin.cast hdim₂.symm (Fin.castAdd nR₂ ⟨i.val, h1⟩)) :=
          Fin.ext (by simp)
        have hi2 : Fin.cast hdim i = Fin.castAdd (nR₂ + nR₁) ⟨i.val, h1⟩ := Fin.ext (by simp)
        rw [hi1, Fin.append_left, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
          Fin.append_left, hi2, Fin.append_left]
      · by_cases h2 : i.val < optDim sB + nR₂
        · have hi1 : Fin.cast hdim_seq i = Fin.castAdd nR₁ (Fin.cast hdim₂.symm (Fin.natAdd (optDim sB) ⟨i.val - optDim sB, by omega⟩)) :=
            Fin.ext (by simp; omega)
          have hi2 : Fin.cast hdim i = Fin.natAdd (optDim sB) (Fin.castAdd nR₁ ⟨i.val - optDim sB, by omega⟩) :=
            Fin.ext (by simp; omega)
          rw [hi1, Fin.append_left, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
            Fin.append_right, hi2, Fin.append_right, Fin.append_left]
        · have hi1 : Fin.cast hdim_seq i = Fin.natAdd (optDim sA + nP₂) ⟨i.val - (optDim sB + nR₂), by omega⟩ :=
            Fin.ext (by simp; omega)
          have hi2 : Fin.cast hdim i = Fin.natAdd (optDim sB) (Fin.natAdd nR₂ ⟨i.val - (optDim sB + nR₂), by omega⟩) :=
            Fin.ext (by simp; omega)
          rw [hi1, Fin.append_right, hi2, Fin.append_right, Fin.append_right]
  | @compareThen x y P₁ P₂ R₁ R₂ h₁ h₂ ih₁ ih₂ =>
    intro sU sA hU hA
    have hsU : sU = some x := optSpace_injective hU.symm
    have hsA : sA = some (min x y) := optSpace_injective hA.symm
    subst hsU hsA
    obtain ⟨nP₁, nR₁, c₁, hdim₁, p₁, r₁, hp₁, hr₁, hc₁, ⟨F₁⟩⟩ := ih₁ none (some y) rfl rfl
    obtain ⟨nP₂, nR₂, c₂, hdim₂, p₂, r₂, hp₂, hr₂, hc₂, ⟨F₂⟩⟩ := ih₂ (some (max x y)) none rfl rfl
    have hdim : optDim (some x) + (nP₁ + nP₂) = optDim (some (min x y)) + (nR₂ + nR₁) := by
      simp only [optDim] at hdim₁ hdim₂ ⊢; omega
    have hc_bound : (c₁ + 1) + c₂ + (if (some x).isNone ∧ (some (min x y)).isSome then 1 else 0) ≤ (P₁ + P₂).card := by
      rw [Multiset.card_add]
      simp at hc₁ hc₂ ⊢; omega
    have hdim₁' : nP₁ = 1 + nR₁ := by simp only [optDim] at hdim₁; omega
    let F₁' : ScalarFlagMatrix E G (p₁ ∘ Fin.cast hdim₁'.symm) (Fin.append ![y] r₁) c₁ := by
      refine castProf ?_ ?_ (castDim hdim₁ F₁)
      · funext i
        change Fin.append (optProf none) p₁ (Fin.cast hdim₁.symm i) = p₁ (Fin.cast hdim₁'.symm i)
        have hi : Fin.cast hdim₁.symm i = Fin.natAdd (optDim none) (Fin.cast hdim₁'.symm i) :=
          Fin.ext (by simp only [Fin.val_natAdd, optDim, zero_add]; rfl)
        rw [hi, Fin.append_right]
      · funext i
        change Fin.append (optProf (some y)) r₁ (Fin.cast hdim₁ (Fin.cast hdim₁.symm i)) =
          Fin.append ![y] r₁ i
        rw [Fin.cast_cast, Fin.cast_refl, id_eq]
        by_cases h0 : i.val = 0
        · have h1 : i = Fin.castAdd nR₁ (⟨0, by simp [optDim]⟩ : Fin (optDim (some y))) := Fin.ext (by simp [h0])
          have h2 : i = Fin.castAdd nR₁ (0 : Fin 1) := Fin.ext (by simp [h0])
          conv_lhs => rw [h1]; rw [Fin.append_left]
          conv_rhs => rw [h2]; rw [Fin.append_left]
          rfl
        · have h1 : i = Fin.natAdd (optDim (some y)) ⟨i.val - 1, by have := i.isLt; simp only [optDim] at this; omega⟩ :=
            Fin.ext (by simp [optDim]; omega)
          have h2 : i = Fin.natAdd 1 ⟨i.val - 1, by have := i.isLt; simp only [optDim] at this; omega⟩ :=
            Fin.ext (by simp; omega)
          conv_lhs => rw [h1]; rw [Fin.append_right]
          conv_rhs => rw [h2]; rw [Fin.append_right]
    let F_cmp := compareHead x y F₁'
    have hdim₂' : 1 + nP₂ = nR₂ := by simp only [optDim] at hdim₂; omega
    let F₂' : ScalarFlagMatrix E G (Fin.append ![max x y] p₂) (r₂ ∘ Fin.cast hdim₂') c₂ := by
      refine castProf ?_ ?_ F₂
      · funext i
        by_cases h0 : i.val = 0
        · have h1 : i = Fin.castAdd nP₂ (⟨0, by simp [optDim]⟩ : Fin (optDim (some (max x y)))) := Fin.ext (by simp [h0])
          have h2 : i = Fin.castAdd nP₂ (0 : Fin 1) := Fin.ext (by simp [h0])
          conv_lhs => rw [h1]; rw [Fin.append_left]
          conv_rhs => rw [h2]; rw [Fin.append_left]
          rfl
        · have h1 : i = Fin.natAdd (optDim (some (max x y))) ⟨i.val - 1, by have := i.isLt; simp only [optDim] at this; omega⟩ :=
            Fin.ext (by simp [optDim]; omega)
          have h2 : i = Fin.natAdd 1 ⟨i.val - 1, by have := i.isLt; simp only [optDim] at this; omega⟩ :=
            Fin.ext (by simp; omega)
          conv_lhs => rw [h1]; rw [Fin.append_right]
          conv_rhs => rw [h2]; rw [Fin.append_right]
      · funext i
        change Fin.append (optProf none) r₂ (Fin.cast hdim₂ i) = r₂ (Fin.cast hdim₂' i)
        have hi : Fin.cast hdim₂ i = Fin.natAdd (optDim none) (Fin.cast hdim₂' i) :=
          Fin.ext (by simp only [Fin.val_natAdd, optDim, zero_add]; rfl)
        rw [hi, Fin.append_right]
    have hdim_ins : (2 + nR₁) + nP₂ = (1 + (1 + nP₂)) + nR₁ := by omega
    let F_ins_raw := insertMiddle F_cmp p₂
    let F_ins : ScalarFlagMatrix E G
        (Fin.append (Fin.append ![x] (p₁ ∘ Fin.cast hdim₁'.symm) ∘ Fin.cast (by omega)) p₂ ∘ Fin.cast hdim_ins.symm)
        (Fin.append (Fin.append ![min x y] (Fin.append ![max x y] p₂)) r₁) (c₁ + 1) := by
      refine castProf rfl ?_ (castDim hdim_ins F_ins_raw)
      ext i
      simp only [Function.comp_apply, Fin.cast_cast]
      by_cases h0 : i.val = 0
      · have ha : Fin.cast (by omega : (1 + (1 + nP₂)) + nR₁ = (2 + nP₂) + nR₁) i =
            Fin.castAdd nR₁ (Fin.castAdd nP₂ (0 : Fin 2)) := Fin.ext (by simp [h0])
        have hb : i = Fin.castAdd nR₁ (Fin.castAdd (1 + nP₂) (0 : Fin 1)) := Fin.ext (by simp [h0])
        conv_lhs => rw [ha]; rw [Fin.append_left, Fin.append_left]
        conv_rhs => rw [hb]; rw [Fin.append_left, Fin.append_left]
        rfl
      · by_cases h1 : i.val = 1
        · have ha : Fin.cast (by omega : (1 + (1 + nP₂)) + nR₁ = (2 + nP₂) + nR₁) i =
              Fin.castAdd nR₁ (Fin.castAdd nP₂ (1 : Fin 2)) := Fin.ext (by simp [h1])
          have hb : i = Fin.castAdd nR₁ (Fin.natAdd 1 (Fin.castAdd nP₂ (0 : Fin 1))) := Fin.ext (by simp [h1])
          conv_lhs => rw [ha]; rw [Fin.append_left, Fin.append_left]
          conv_rhs => rw [hb]; rw [Fin.append_left, Fin.append_right, Fin.append_left]
          rfl
        · by_cases h2 : i.val < 2 + nP₂
          · have ha : Fin.cast (by omega : (1 + (1 + nP₂)) + nR₁ = (2 + nP₂) + nR₁) i =
                Fin.castAdd nR₁ (Fin.natAdd 2 ⟨i.val - 2, by omega⟩) := Fin.ext (by simp; omega)
            have hb : i = Fin.castAdd nR₁ (Fin.natAdd 1 (Fin.natAdd 1 ⟨i.val - 2, by omega⟩)) := Fin.ext (by simp; omega)
            conv_lhs => rw [ha]; rw [Fin.append_left, Fin.append_right]
            conv_rhs => rw [hb]; rw [Fin.append_left, Fin.append_right, Fin.append_right]
          · have ha : Fin.cast (by omega : (1 + (1 + nP₂)) + nR₁ = (2 + nP₂) + nR₁) i =
                Fin.natAdd (2 + nP₂) ⟨i.val - (2 + nP₂), by omega⟩ := Fin.ext (by simp; omega)
            have hb : i = Fin.natAdd (1 + (1 + nP₂)) ⟨i.val - (2 + nP₂), by omega⟩ := Fin.ext (by simp; omega)
            conv_lhs => rw [ha]; rw [Fin.append_right]
            conv_rhs => rw [hb]; rw [Fin.append_right]
    let eOutIdx : Fin (2 + nR₁) ⊕ Fin nP₂ ≃ Fin ((2 + nR₁) + nP₂) :=
      { toFun := Sum.elim
          (fun j => if h : j.val < 2 then ⟨j.val, by omega⟩ else ⟨j.val + nP₂, by omega⟩)
          (fun j => ⟨2 + j.val, by omega⟩)
        invFun := fun j =>
          if h1 : j.val < 2 then Sum.inl ⟨j.val, by omega⟩
          else if h2 : j.val < 2 + nP₂ then Sum.inr ⟨j.val - 2, by omega⟩
          else Sum.inl ⟨j.val - nP₂, by omega⟩
        left_inv := fun s => by
          cases s with
          | inl j =>
            dsimp only [Sum.elim_inl]
            by_cases h : j.val < 2
            · rw [dite_eq_left h, dite_eq_left h]
            · rw [dite_eq_right h,
                dite_eq_right (show ¬ (j.val + nP₂ < 2) by omega),
                dite_eq_right (show ¬ (j.val + nP₂ < 2 + nP₂) by omega)]
              exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
          | inr j =>
            dsimp only [Sum.elim_inr]
            rw [dite_eq_right (show ¬ (2 + j.val < 2) by omega),
              dite_eq_left (show 2 + j.val < 2 + nP₂ by omega)]
            exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
        right_inv := fun j => by
          dsimp only
          by_cases h1 : j.val < 2
          · rw [dite_eq_left h1, Sum.elim_inl, dite_eq_left h1]
          · by_cases h2 : j.val < 2 + nP₂
            · rw [dite_eq_right h1, dite_eq_left h2, Sum.elim_inr]
              exact Fin.ext (by dsimp only; omega)
            · rw [dite_eq_right h1, dite_eq_right h2, Sum.elim_inl,
                dite_eq_right (show ¬ (j.val - nP₂ < 2) by omega)]
              exact Fin.ext (by dsimp only; omega) }
    have hM_ins : ∀ (a b : Fin ((1 + (1 + nP₂)) + nR₁)),
        F_ins.M a b = (Matrix.fromBlocks F_cmp.M 0 0 (1 : Matrix (Fin nP₂) (Fin nP₂) E)).reindex
          finSumFinEquiv eOutIdx (Fin.cast hdim_ins.symm a) (Fin.cast hdim_ins.symm b) := by
      intro a b
      dsimp only [F_ins, F_ins_raw]
      rw [castProf_M, castDim_M]; rfl
    have hstd_ins : ∀ (g : G) (u l : ℝ),
        let outProf := Fin.append (Fin.append ![min x y] (Fin.append ![max x y] p₂)) r₁
        let inAct := {i : Fin ((1 + (1 + nP₂)) + nR₁) // l ≤ (Fin.append (Fin.append ![x] (p₁ ∘ Fin.cast hdim₁'.symm) ∘ Fin.cast (by omega)) p₂ ∘ Fin.cast hdim_ins.symm) i g u}
        let outAct := {j : Fin ((1 + (1 + nP₂)) + nR₁) // l ≤ outProf j g u}
        ∃ (e : outAct ≃ inAct)
          (T : Matrix outAct inAct E) (T_inv : Matrix inAct outAct E),
          T * T_inv = 1 ∧ T_inv * T = 1 ∧
          ((T.submatrix id e).det = 1 ∨ (T.submatrix id e).det = -1) ∧
          (∀ (j : outAct) (t : Fin ((1 + (1 + nP₂)) + nR₁)), j.1 < t →
            (∑ i : inAct, T j i * F_ins.M i.1 t) = 0) ∧
          (∀ (j : outAct),
            (∑ i : inAct, T j i * F_ins.M i.1 j.1) = 1) ∧
          (∀ (j : outAct) (t : Fin (1 + nP₂)), 1 ≤ j.1.val → j.1.val < 1 + (1 + nP₂) →
            (∑ i : inAct, T j i * F_ins.M i.1 (Fin.castAdd nR₁ (Fin.natAdd 1 t))) =
              if j.1 = Fin.castAdd nR₁ (Fin.natAdd 1 t) then 1 else 0) := by
      intro g u l outProf inAct outAct
      obtain ⟨e₁, T₁, T₁_inv, h1a, h1b, h1d, h1u, h1g⟩ := F_cmp.h_level g u l
      let in₁ := {i : Fin (2 + nR₁) // l ≤ (Fin.append ![x] (p₁ ∘ Fin.cast hdim₁'.symm) ∘ Fin.cast (by omega)) i g u}
      let in₂ := {i : Fin nP₂ // l ≤ p₂ i g u}
      let out₁ := {j : Fin (2 + nR₁) // l ≤ Fin.append ![min x y, max x y] r₁ j g u}
      let eInIdx : Fin (2 + nR₁) ⊕ Fin nP₂ ≃ Fin ((1 + (1 + nP₂)) + nR₁) :=
        finSumFinEquiv.trans (finCongr hdim_ins)
      let eOutIdx' : Fin (2 + nR₁) ⊕ Fin nP₂ ≃ Fin ((1 + (1 + nP₂)) + nR₁) :=
        eOutIdx.trans (finCongr hdim_ins)
      have hout_eIdx : ∀ s : Fin (2 + nR₁) ⊕ Fin nP₂,
          outProf (eOutIdx' s) = Sum.elim (Fin.append ![min x y, max x y] r₁) p₂ s := by
        intro s
        dsimp only [outProf, eOutIdx']
        simp only [Equiv.trans_apply, finCongr_apply]
        cases s with
        | inl j =>
          by_cases h0 : j.val = 0
          · have ha : Fin.cast hdim_ins (eOutIdx (Sum.inl j)) = Fin.castAdd nR₁ (Fin.castAdd (1 + nP₂) (0 : Fin 1)) :=
              Fin.ext (by simp [eOutIdx, h0])
            have hb : j = Fin.castAdd nR₁ (0 : Fin 2) := Fin.ext (by simp [h0])
            rw [ha, Fin.append_left, Fin.append_left]; conv_rhs => simp only [Sum.elim_inl]; rw [hb]; rw [Fin.append_left]
            rfl
          · by_cases h1 : j.val = 1
            · have ha : Fin.cast hdim_ins (eOutIdx (Sum.inl j)) = Fin.castAdd nR₁ (Fin.natAdd 1 (Fin.castAdd nP₂ (0 : Fin 1))) :=
                Fin.ext (by simp [eOutIdx, h1])
              have hb : j = Fin.castAdd nR₁ (1 : Fin 2) := Fin.ext (by simp [h1])
              rw [ha, Fin.append_left, Fin.append_right, Fin.append_left]
              conv_rhs => simp only [Sum.elim_inl]; rw [hb]; rw [Fin.append_left]
              rfl
            · have hge : ¬ (j.val < 2) := by omega
              have ha : Fin.cast hdim_ins (eOutIdx (Sum.inl j)) = Fin.natAdd (1 + (1 + nP₂)) ⟨j.val - 2, by omega⟩ :=
                Fin.ext (by
                  dsimp only [eOutIdx, Equiv.coe_fn_mk, Sum.elim_inl]
                  rw [dite_eq_right (fun h => absurd h hge)]; simp; omega)
              have hb : j = Fin.natAdd 2 ⟨j.val - 2, by omega⟩ := Fin.ext (by simp; omega)
              rw [ha, Fin.append_right]; conv_rhs => simp only [Sum.elim_inl]; rw [hb]; rw [Fin.append_right]
        | inr j =>
          have ha : Fin.cast hdim_ins (eOutIdx (Sum.inr j)) = Fin.castAdd nR₁ (Fin.natAdd 1 (Fin.natAdd 1 j)) :=
            Fin.ext (by simp [eOutIdx]; omega)
          rw [ha, Fin.append_left, Fin.append_right, Fin.append_right]; rfl
      let eIn : in₁ ⊕ in₂ ≃ inAct :=
        sumSubtypeEquiv.trans (subtypeEquivOfFun eInIdx fun s => by
          simp only [Function.comp_apply, eInIdx, Equiv.trans_apply, finCongr_apply,
            Fin.cast_cast, Fin.cast_refl, id_eq]
          cases s <;> simp [Fin.append_left, Fin.append_right])
      let eOut : out₁ ⊕ in₂ ≃ outAct :=
        sumSubtypeEquiv.trans (subtypeEquivOfFun eOutIdx' fun s => by
          rw [hout_eIdx s]; cases s <;> rfl)
      let e : outAct ≃ inAct := eOut.symm.trans ((Equiv.sumCongr e₁ (Equiv.refl _)).trans eIn)
      let T : Matrix outAct inAct E := (Matrix.fromBlocks T₁ 0 0 1).reindex eOut eIn
      let T_inv : Matrix inAct outAct E := (Matrix.fromBlocks T₁_inv 0 0 1).reindex eIn eOut
      have hM_at : ∀ (a b : Fin (2 + nR₁) ⊕ Fin nP₂),
          F_ins.M (eInIdx a) (eOutIdx' b) = Matrix.fromBlocks F_cmp.M 0 0 (1 : Matrix (Fin nP₂) (Fin nP₂) E) a b := by
        intro a b
        rw [hM_ins]; simp [eInIdx, eOutIdx', Matrix.reindex_apply]
      refine ⟨e, T, T_inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [T, T_inv]
        rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp only [h1a, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.fromBlocks_one]
        ext a b; simp [Matrix.one_apply]
      · dsimp only [T, T_inv]
        rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp only [h1b, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.fromBlocks_one]
        ext a b; simp [Matrix.one_apply]
      · have hsub : T.submatrix id e =
            (Matrix.fromBlocks (T₁.submatrix id e₁) 0 0 (1 : Matrix in₂ in₂ E)).reindex eOut eOut := by
          ext a b
          simp only [T, e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply,
            Equiv.symm_apply_apply, id_eq]
          cases eOut.symm a <;> cases eOut.symm b <;> simp
        rw [hsub, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
        exact h1d
      · intro j t hjt
        rw [← Equiv.sum_comp eIn, Fintype.sum_sum_type]
        cases hj : eOut.symm j with
        | inl j₁ =>
          have hj_eq : j.1 = eOutIdx' (Sum.inl j₁.1) := by
            have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
          have hright0 : ∑ i : in₂, T j (eIn (Sum.inr i)) * F_ins.M (eIn (Sum.inr i)).1 t = 0 :=
            Finset.sum_eq_zero fun i _ => by simp [T, hj]
          rw [hright0, add_zero]
          cases ht : eOutIdx'.symm t with
          | inl t₁ =>
            have ht_eq : t = eOutIdx' (Sum.inl t₁) := by
              have := eOutIdx'.apply_symm_apply t; rw [ht] at this; exact this.symm
            have hlt : j₁.1 < t₁ := by
              rw [hj_eq, ht_eq] at hjt
              simp only [eOutIdx', Equiv.trans_apply, finCongr_apply,
                eOutIdx, Equiv.coe_fn_mk, Sum.elim_inl] at hjt
              split_ifs at hjt <;> simp only [Fin.lt_def, Fin.val_cast] at hjt ⊢ <;> omega
            have heq : ∑ i : in₁, T j (eIn (Sum.inl i)) * F_ins.M (eIn (Sum.inl i)).1 t =
                ∑ i : in₁, T₁ j₁ i * F_cmp.M i.1 t₁ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have h1 : (eIn (Sum.inl i)).1 = eInIdx (Sum.inl i.1) := rfl
              rw [h1, ht_eq, hM_at]; simp [T, hj]
            rw [heq]; exact h1u j₁ t₁ hlt
          | inr t₂ =>
            have ht_eq : t = eOutIdx' (Sum.inr t₂) := by
              have := eOutIdx'.apply_symm_apply t; rw [ht] at this; exact this.symm
            refine Finset.sum_eq_zero fun i _ => ?_
            have h1 : (eIn (Sum.inl i)).1 = eInIdx (Sum.inl i.1) := rfl
            rw [h1, ht_eq, hM_at]; simp [T, hj]
        | inr j₂ =>
          have hj_eq : j.1 = eOutIdx' (Sum.inr j₂.1) := by
            have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
          have hleft0 : ∑ i : in₁, T j (eIn (Sum.inl i)) * F_ins.M (eIn (Sum.inl i)).1 t = 0 :=
            Finset.sum_eq_zero fun i _ => by simp [T, hj]
          rw [hleft0, zero_add]
          cases ht : eOutIdx'.symm t with
          | inl t₁ =>
            have ht_eq : t = eOutIdx' (Sum.inl t₁) := by
              have := eOutIdx'.apply_symm_apply t; rw [ht] at this; exact this.symm
            refine Finset.sum_eq_zero fun i _ => ?_
            have h1 : (eIn (Sum.inr i)).1 = eInIdx (Sum.inr i.1) := rfl
            rw [h1, ht_eq, hM_at]; simp [T, hj]
          | inr t₂ =>
            have ht_eq : t = eOutIdx' (Sum.inr t₂) := by
              have := eOutIdx'.apply_symm_apply t; rw [ht] at this; exact this.symm
            have hne : j₂.1 ≠ t₂ := fun hEq => by rw [hj_eq, ht_eq, hEq] at hjt; exact lt_irrefl _ hjt
            refine Finset.sum_eq_zero fun i _ => ?_
            have h1 : (eIn (Sum.inr i)).1 = eInIdx (Sum.inr i.1) := rfl
            rw [h1, ht_eq, hM_at]
            by_cases hij : j₂ = i
            · subst hij; simp [T, hj, hne]
            · simp [T, hj, hij]
      · intro j
        rw [← Equiv.sum_comp eIn, Fintype.sum_sum_type]
        cases hj : eOut.symm j with
        | inl j₁ =>
          have hj_eq : j.1 = eOutIdx' (Sum.inl j₁.1) := by
            have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
          have hright0 : ∑ i : in₂, T j (eIn (Sum.inr i)) * F_ins.M (eIn (Sum.inr i)).1 j.1 = 0 :=
            Finset.sum_eq_zero fun i _ => by simp [T, hj]
          rw [hright0, add_zero]
          have heq : ∑ i : in₁, T j (eIn (Sum.inl i)) * F_ins.M (eIn (Sum.inl i)).1 j.1 =
              ∑ i : in₁, T₁ j₁ i * F_cmp.M i.1 j₁.1 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have h1 : (eIn (Sum.inl i)).1 = eInIdx (Sum.inl i.1) := rfl
            rw [h1, hj_eq, hM_at]; simp [T, hj]
          rw [heq]; exact h1g j₁
        | inr j₂ =>
          have hj_eq : j.1 = eOutIdx' (Sum.inr j₂.1) := by
            have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
          have hleft0 : ∑ i : in₁, T j (eIn (Sum.inl i)) * F_ins.M (eIn (Sum.inl i)).1 j.1 = 0 :=
            Finset.sum_eq_zero fun i _ => by simp [T, hj]
          rw [hleft0, zero_add]
          rw [Finset.sum_eq_single j₂]
          · have h1 : (eIn (Sum.inr j₂)).1 = eInIdx (Sum.inr j₂.1) := rfl
            rw [h1, hj_eq, hM_at]; simp [T, hj]
          · intro i _ hij; simp [T, hj, hij.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · -- Standard-basis property on `1 ≤ j.1.val < 1 + (1 + nP₂)` (`![max x y] ++ p₂`):
        intro j t hjge hjlt
        let tgt : Fin ((1 + (1 + nP₂)) + nR₁) := Fin.castAdd nR₁ (Fin.natAdd 1 t)
        change ∑ i : inAct, T j i * F_ins.M i.1 tgt = if j.1 = tgt then 1 else 0
        rw [← Equiv.sum_comp eIn, Fintype.sum_sum_type]
        cases hj : eOut.symm j with
        | inl j₁ =>
          have hj_eq : j.1 = eOutIdx' (Sum.inl j₁.1) := by
            have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
          have hj₁_eq1 : j₁.1.val = 1 := by
            have hv : j.1.val = if j₁.1.val < 2 then j₁.1.val else j₁.1.val + nP₂ := by
              rw [hj_eq]; dsimp only [eOutIdx', Equiv.trans_apply, finCongr_apply, eOutIdx,
                Equiv.coe_fn_mk, Sum.elim_inl]
              split_ifs <;> rfl
            split_ifs at hv <;> omega
          have hright0 : ∑ i : in₂, T j (eIn (Sum.inr i)) * F_ins.M (eIn (Sum.inr i)).1 tgt = 0 :=
            Finset.sum_eq_zero fun i _ => by simp [T, hj]
          rw [hright0, add_zero]
          cases ht : eOutIdx'.symm tgt with
          | inl t₁ =>
            have ht_eq : tgt = eOutIdx' (Sum.inl t₁) := by
              have := eOutIdx'.apply_symm_apply tgt; rw [ht] at this; exact this.symm
            have ht₁_eq1 : t₁.val = 1 := by
              have htgt_ge : 1 ≤ tgt.val := by simp [tgt]
              have htgt_lt : tgt.val < 2 + nP₂ := by simp [tgt]; omega
              have hv : tgt.val = if t₁.val < 2 then t₁.val else t₁.val + nP₂ := by
                rw [ht_eq]; dsimp only [eOutIdx', Equiv.trans_apply, finCongr_apply, eOutIdx,
                  Equiv.coe_fn_mk, Sum.elim_inl]
                split_ifs <;> rfl
              split_ifs at hv <;> omega
            have hjt1 : j₁.1 = t₁ := Fin.ext (by omega)
            have hj_tgt : j.1 = tgt := by rw [hj_eq, ht_eq, hjt1]
            rw [ite_eq_left hj_tgt]
            have heq : ∑ i : in₁, T j (eIn (Sum.inl i)) * F_ins.M (eIn (Sum.inl i)).1 tgt =
                ∑ i : in₁, T₁ j₁ i * F_cmp.M i.1 j₁.1 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have h1 : (eIn (Sum.inl i)).1 = eInIdx (Sum.inl i.1) := rfl
              rw [h1, ht_eq, ← hjt1, hM_at]; simp [T, hj]
            rw [heq]; exact h1g j₁
          | inr t₂ =>
            have ht_eq : tgt = eOutIdx' (Sum.inr t₂) := by
              have := eOutIdx'.apply_symm_apply tgt; rw [ht] at this; exact this.symm
            have hne : j.1 ≠ tgt := fun hEq => by
              have := congrArg eOutIdx'.symm hEq; rw [hj_eq, ht_eq, eOutIdx'.symm_apply_apply, eOutIdx'.symm_apply_apply] at this
              exact Sum.inl_ne_inr this
            rw [ite_eq_right hne]
            refine Finset.sum_eq_zero fun i _ => ?_
            have h1 : (eIn (Sum.inl i)).1 = eInIdx (Sum.inl i.1) := rfl
            rw [h1, ht_eq, hM_at]; simp [T, hj]
        | inr j₂ =>
          have hj_eq : j.1 = eOutIdx' (Sum.inr j₂.1) := by
            have := eOut.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this.symm
          have hleft0 : ∑ i : in₁, T j (eIn (Sum.inl i)) * F_ins.M (eIn (Sum.inl i)).1 tgt = 0 :=
            Finset.sum_eq_zero fun i _ => by simp [T, hj]
          rw [hleft0, zero_add]
          cases ht : eOutIdx'.symm tgt with
          | inl t₁ =>
            have ht_eq : tgt = eOutIdx' (Sum.inl t₁) := by
              have := eOutIdx'.apply_symm_apply tgt; rw [ht] at this; exact this.symm
            have hne : j.1 ≠ tgt := fun hEq => by
              have := congrArg eOutIdx'.symm hEq; rw [hj_eq, ht_eq, eOutIdx'.symm_apply_apply, eOutIdx'.symm_apply_apply] at this
              exact Sum.inr_ne_inl this
            rw [ite_eq_right hne]
            refine Finset.sum_eq_zero fun i _ => ?_
            have h1 : (eIn (Sum.inr i)).1 = eInIdx (Sum.inr i.1) := rfl
            rw [h1, ht_eq, hM_at]; simp [T, hj]
          | inr t₂ =>
            have ht_eq : tgt = eOutIdx' (Sum.inr t₂) := by
              have := eOutIdx'.apply_symm_apply tgt; rw [ht] at this; exact this.symm
            by_cases hjt2 : j₂.1 = t₂
            · have hj_tgt : j.1 = tgt := by rw [hj_eq, ht_eq, hjt2]
              rw [ite_eq_left hj_tgt]
              rw [Finset.sum_eq_single j₂]
              · have h1 : (eIn (Sum.inr j₂)).1 = eInIdx (Sum.inr j₂.1) := rfl
                rw [h1, ht_eq, ← hjt2, hM_at]; simp [T, hj]
              · intro i _ hij; simp [T, hj, hij.symm]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · have hne : j.1 ≠ tgt := fun hEq => by
                have := congrArg eOutIdx'.symm hEq; rw [hj_eq, ht_eq, eOutIdx'.symm_apply_apply, eOutIdx'.symm_apply_apply] at this
                exact hjt2 (Sum.inr.inj this)
              rw [ite_eq_right hne]
              refine Finset.sum_eq_zero fun i _ => ?_
              have h1 : (eIn (Sum.inr i)).1 = eInIdx (Sum.inr i.1) := rfl
              rw [h1, ht_eq, hM_at]
              by_cases hij : j₂ = i
              · subst hij; simp [T, hj, hjt2]
              · simp [T, hj, hij]
    let F_all := composeMid F_ins F₂' hstd_ins
    have hdim_all : (1 + (1 + nP₂)) + nR₁ = optDim (some x) + (nP₁ + nP₂) := by
      simp only [optDim]; omega
    let Ffin := castDim hdim_all F_all
    refine ⟨nP₁ + nP₂, nR₂ + nR₁, (c₁ + 1) + c₂, hdim, Fin.append p₁ p₂, Fin.append r₂ r₁,
      by rw [bag_fin_append, hp₁, hp₂], by rw [bag_fin_append, hr₁, hr₂, add_comm],
      hc_bound, ⟨?_⟩⟩
    refine castProf ?_ ?_ Ffin
    · funext i
      change (Fin.append (Fin.append ![x] (p₁ ∘ Fin.cast hdim₁'.symm) ∘ Fin.cast (by omega)) p₂ ∘
          Fin.cast hdim_ins.symm) (Fin.cast hdim_all.symm i) =
        Fin.append (optProf (some x)) (Fin.append p₁ p₂) i
      simp only [Function.comp_apply, Fin.cast_cast]
      have hi_lt : i.val < 1 + (nP₁ + nP₂) := i.isLt
      by_cases h0 : i.val = 0
      · have hi1 : i = Fin.castAdd (nP₁ + nP₂) (⟨0, by simp [optDim]⟩ : Fin (optDim (some x))) := Fin.ext (by simp [h0])
        have hi2 : Fin.cast (by omega : optDim (some x) + (nP₁ + nP₂) = (2 + nR₁) + nP₂) i =
            Fin.castAdd nP₂ (Fin.cast (by omega : 1 + (1 + nR₁) = 2 + nR₁) (Fin.castAdd (1 + nR₁) (0 : Fin 1))) :=
          Fin.ext (by simp [h0])
        rw [hi2, Fin.append_left, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq, Fin.append_left]
        conv_rhs => rw [hi1]; rw [Fin.append_left]
        rfl
      · by_cases h1 : i.val < 1 + nP₁
        · have hi1 : i = Fin.natAdd (optDim (some x)) (Fin.castAdd nP₂ ⟨i.val - 1, by omega⟩) :=
            Fin.ext (by simp [optDim]; omega)
          have hi2 : Fin.cast (by omega : optDim (some x) + (nP₁ + nP₂) = (2 + nR₁) + nP₂) i =
              Fin.castAdd nP₂ (Fin.cast (by omega : 1 + (1 + nR₁) = 2 + nR₁) (Fin.natAdd 1 ⟨i.val - 1, by omega⟩)) :=
            Fin.ext (by simp; omega)
          rw [hi2, Fin.append_left, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
            Fin.append_right, Function.comp_apply]
          conv_rhs => rw [hi1]; rw [Fin.append_right, Fin.append_left]
          congr 1
        · have hi1 : i = Fin.natAdd (optDim (some x)) (Fin.natAdd nP₁ ⟨i.val - (1 + nP₁), by omega⟩) :=
            Fin.ext (by simp [optDim]; omega)
          have hi2 : Fin.cast (by omega : optDim (some x) + (nP₁ + nP₂) = (2 + nR₁) + nP₂) i =
              Fin.natAdd (2 + nR₁) ⟨i.val - (1 + nP₁), by omega⟩ := Fin.ext (by simp; omega)
          rw [hi2, Fin.append_right]
          conv_rhs => rw [hi1]; rw [Fin.append_right, Fin.append_right]
    · funext i
      change Fin.append (Fin.append ![min x y] (r₂ ∘ Fin.cast hdim₂')) r₁ (Fin.cast hdim_all.symm i) =
        Fin.append (optProf (some (min x y))) (Fin.append r₂ r₁) (Fin.cast hdim i)
      have hi_lt : i.val < 1 + (nR₂ + nR₁) := by have := i.isLt; simp only [optDim] at this; omega
      by_cases h0 : i.val = 0
      · have hi1 : Fin.cast hdim_all.symm i = Fin.castAdd nR₁ (Fin.castAdd (1 + nP₂) (0 : Fin 1)) :=
          Fin.ext (by simp [h0])
        have hi2 : Fin.cast hdim i = Fin.castAdd (nR₂ + nR₁) (⟨0, by simp [optDim]⟩ : Fin (optDim (some (min x y)))) :=
          Fin.ext (by simp [h0])
        rw [hi1, Fin.append_left, Fin.append_left, hi2, Fin.append_left]; rfl
      · by_cases h1 : i.val < 1 + nR₂
        · have hi1 : Fin.cast hdim_all.symm i = Fin.castAdd nR₁ (Fin.natAdd 1 ⟨i.val - 1, by omega⟩) :=
            Fin.ext (by simp; omega)
          have hi2 : Fin.cast hdim i = Fin.natAdd (optDim (some (min x y))) (Fin.castAdd nR₁ ⟨i.val - 1, by omega⟩) :=
            Fin.ext (by change i.val = _; simp only [Fin.val_natAdd, Fin.val_castAdd, optDim]; omega)
          rw [hi1, Fin.append_left, Fin.append_right, Function.comp_apply, hi2, Fin.append_right, Fin.append_left]
          congr 1
        · have hi1 : Fin.cast hdim_all.symm i = Fin.natAdd (1 + (1 + nP₂)) ⟨i.val - (1 + nR₂), by omega⟩ :=
            Fin.ext (by simp; omega)
          have hi2 : Fin.cast hdim i = Fin.natAdd (optDim (some (min x y))) (Fin.natAdd nR₂ ⟨i.val - (1 + nR₂), by omega⟩) :=
            Fin.ext (by change i.val = _; simp only [Fin.val_natAdd, optDim]; omega)
          rw [hi1, Fin.append_right, hi2, Fin.append_right, Fin.append_right]

end ScalarFlagMatrix

end ScalarPlanMatrix

/-! ## Section 3 · Symmetric Quotient Metric, Flag Quotients, and Upper-Triangular Orthonormal Monomial Bases -/

section SymMetricAndFlagQuotients

/-- Complete any nonzero row vector `v : Fin 2 → E` over a field `E` to a matrix `P ∈ SL₂(E)`
with first row `P 0 = v` and `P.det = 1`. -/
def completeToSL2 {E : Type*} [Field E] (v : Fin 2 → E) (hv : v ≠ 0) :
    {P : Matrix (Fin 2) (Fin 2) E // P 0 = v ∧ P.det = 1} := by
  by_cases h0 : v 0 ≠ 0
  · refine ⟨!![v 0, v 1; 0, (v 0)⁻¹], ?_, ?_⟩
    · ext j; fin_cases j <;> rfl
    · simp [Matrix.det_fin_two, mul_inv_cancel₀ h0]
  · push Not at h0
    have h1 : v 1 ≠ 0 := by
      intro h1; apply hv; ext j; fin_cases j <;> assumption
    refine ⟨!![v 0, v 1; -(v 1)⁻¹, 0], ?_, ?_⟩
    · ext j; fin_cases j <;> rfl
    · simp [Matrix.det_fin_two, h0, mul_inv_cancel₀ h1]

/-- Inverse of `symQuotMetricMat n L`: `Q_inv = diag(√C(n, i)) * symPowMat n L⁻¹`. -/
def symQuotMetricInv (n : ℕ) (L : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal (fun i : Fin (n + 1) => ((Real.sqrt (n.choose i.val) : ℝ) : ℂ)) *
    symPowMat n (L⁻¹.map Complex.ofReal)

/-- Column-space Hermitian metric on `Fin (n + 1)` dual to the `Sym^n` quotient metric
induced by `L ∈ SL₂(ℝ)`: `symColMetric n L = Q_invᴴ * Q_inv`. -/
def symColMetric (n : ℕ) (L : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (symQuotMetricInv n L)ᴴ * symQuotMetricInv n L

lemma symQuotMetricMat_mul_inv (n : ℕ) {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1) :
    symQuotMetricMat n L * symQuotMetricInv n L = 1 := by
  have hLLinv : L.map Complex.ofReal * L⁻¹.map Complex.ofReal = 1 := by
    have hmul : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L (by rw [hL]; exact isUnit_one)
    ext i j
    have hij := congrFun (congrFun hmul i) j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hij ⊢
    have h1 : (∑ x : Fin 2, (L i x : ℂ) * (L⁻¹ x j : ℂ)) =
        ((∑ x : Fin 2, L i x * L⁻¹ x j : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, hij]; split_ifs <;> simp
  have hDinv :
      Matrix.diagonal (fun i : Fin (n + 1) => ((Real.sqrt (n.choose i.val) : ℝ) : ℂ)⁻¹) *
      Matrix.diagonal (fun i : Fin (n + 1) => ((Real.sqrt (n.choose i.val) : ℝ) : ℂ)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin (n + 1) =>
        ((Real.sqrt (n.choose i.val) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (n.choose i.val) : ℝ) : ℂ)) =
        fun _ => (1 : ℂ) := by
      ext i
      have hpos : (0 : ℝ) < Real.sqrt (n.choose i.val) :=
        Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp i.isLt))
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')
    rw [h1, Matrix.diagonal_one]
  unfold symQuotMetricMat symQuotMetricInv
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), hDinv, Matrix.one_mul,
    ← symPowMat_mul, hLLinv, symPowMat_one]

private lemma matrix_mul_eq_one_comm {I : Type*} [Fintype I] [DecidableEq I] {R : Type*} [Field R]
    {A B : Matrix I I R} (h : A * B = 1) : B * A = 1 := by
  have hdet : A.det ≠ 0 := fun h0 => by
    have h1 := congrArg Matrix.det h
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hB : A⁻¹ = B := Matrix.inv_eq_right_inv h
  rw [← hB]
  exact Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)

lemma symQuotMetricInv_mul_mat (n : ℕ) {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1) :
    symQuotMetricInv n L * symQuotMetricMat n L = 1 :=
  matrix_mul_eq_one_comm (symQuotMetricMat_mul_inv n hL)

lemma symQuotMetricMat_det_ne_zero (n : ℕ) {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1) :
    (symQuotMetricMat n L).det ≠ 0 := by
  intro h0
  have h1 := congrArg Matrix.det (symQuotMetricMat_mul_inv n hL)
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

lemma symQuotMetricInv_det_ne_zero (n : ℕ) {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1) :
    (symQuotMetricInv n L).det ≠ 0 := by
  intro h0
  have h1 := congrArg Matrix.det (symQuotMetricInv_mul_mat n hL)
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

lemma symQuotMetricMat_real (n : ℕ) (L : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin (n + 1)) :
    star (symQuotMetricMat n L i j) = symQuotMetricMat n L i j := by
  have hsym : symPowMat n (L.map Complex.ofReal) = (symPowMat n L).map Complex.ofReal :=
    (symPowMat_map Complex.ofRealHom n L).symm
  unfold symQuotMetricMat
  rw [hsym, Matrix.mul_diagonal, star_mul', Matrix.map_apply]
  simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal, mul_comm]

lemma symQuotMetricInv_real (n : ℕ) (L : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin (n + 1)) :
    star (symQuotMetricInv n L i j) = symQuotMetricInv n L i j := by
  have hsym : symPowMat n (L⁻¹.map Complex.ofReal) = (symPowMat n L⁻¹).map Complex.ofReal :=
    (symPowMat_map Complex.ofRealHom n L⁻¹).symm
  unfold symQuotMetricInv
  rw [hsym, Matrix.diagonal_mul, star_mul', Matrix.map_apply]
  simp only [Complex.star_def, Complex.conj_ofReal]

lemma symColMetric_posDef (n : ℕ) {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1) :
    (symColMetric n L).PosDef := by
  have hinj : Function.Injective (symQuotMetricInv n L).mulVec := fun u v huv => by
    have h := congrArg (symQuotMetricMat n L).mulVec huv
    simpa only [Matrix.mulVec_mulVec, symQuotMetricMat_mul_inv n hL, Matrix.one_mulVec] using h
  have h1 : ((symQuotMetricInv n L)ᴴ * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
      symQuotMetricInv n L).PosDef :=
    (PosDef.one (n := Fin (n + 1)) (R := ℂ)).conjTranspose_mul_mul_same hinj
  simpa only [symColMetric, Matrix.mul_one] using h1

lemma symColMetric_conj (n : ℕ) (L : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin (n + 1)) :
    conj (symColMetric n L i j) = symColMetric n L i j := by
  unfold symColMetric
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, map_mul, Complex.star_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := symQuotMetricInv_real n L k i
  have h2 := symQuotMetricInv_real n L k j
  simp only [Complex.star_def] at h1 h2
  rw [h1, h1, h2]

lemma symColMetric_inv (n : ℕ) {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1) :
    (symColMetric n L)⁻¹ = symQuotMetricMat n L * (symQuotMetricMat n L)ᴴ := by
  refine Matrix.inv_eq_right_inv ?_
  unfold symColMetric
  calc (symQuotMetricInv n L)ᴴ * symQuotMetricInv n L *
        (symQuotMetricMat n L * (symQuotMetricMat n L)ᴴ)
      = (symQuotMetricInv n L)ᴴ * (symQuotMetricInv n L * symQuotMetricMat n L) *
        (symQuotMetricMat n L)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (symQuotMetricInv n L)ᴴ * (symQuotMetricMat n L)ᴴ := by
        rw [symQuotMetricInv_mul_mat n hL, Matrix.mul_one]
    _ = (symQuotMetricMat n L * symQuotMetricInv n L)ᴴ :=
        (Matrix.conjTranspose_mul _ _).symm
    _ = 1 := by rw [symQuotMetricMat_mul_inv n hL, Matrix.conjTranspose_one]

lemma symColMetric_quad (n : ℕ) {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1)
    (y : Fin (n + 1) → ℂ) :
    (star y ⬝ᵥ symColMetric n L *ᵥ y).re = symQuotDualNormSq n L y := by
  have hpair := (symQuotMetricMat_pairing n hL 0 y).2
  rw [← hpair]
  unfold symColMetric cNormSq
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]
  rfl

/-- Suffix prefix of `symPowMat n P` taking rows `n, n-1, ..., n-k+1` (in decreasing monomial order). -/
def symPowPrefix (n k : ℕ) (hk : k ≤ n + 1) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin k) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j => symPowMat n P ⟨n - i.val, by omega⟩ j

lemma symPowMat_det_ne_zero_of_det_ne_zero (n : ℕ) {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P.det ≠ 0) : (symPowMat n P).det ≠ 0 := by
  have hmul : symPowMat n P * symPowMat n P⁻¹ = 1 := by
    rw [← symPowMat_mul, Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP), symPowMat_one]
  intro h0
  have h1 := congrArg Matrix.det hmul
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

lemma symPowPrefix_linearIndependent (n k : ℕ) (hk : k ≤ n + 1)
    {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.det ≠ 0) :
    LinearIndependent ℂ (symPowPrefix n k hk P).row := by
  have hli_all : LinearIndependent ℂ (symPowMat n P).row :=
    Matrix.linearIndependent_rows_of_det_ne_zero (symPowMat_det_ne_zero_of_det_ne_zero n hP)
  let f : Fin k → Fin (n + 1) := fun i => ⟨n - i.val, by omega⟩
  have hf_inj : Function.Injective f := fun a b hab => Fin.ext (by
    have hval : n - a.val = n - b.val := congrArg Fin.val hab
    omega)
  exact hli_all.comp f hf_inj

private lemma matrix_det_decEq_eq {I : Type*} [Fintype I] {d1 d2 : DecidableEq I}
    (M : Matrix I I ℂ) : @Matrix.det I d1 _ _ _ M = @Matrix.det I d2 _ _ _ M := by
  have : d1 = d2 := Subsingleton.elim d1 d2
  subst this; rfl

private lemma matrix_inv_decEq_eq {ι : Type*} [Fintype ι] {d1 d2 : DecidableEq ι}
    (M : Matrix ι ι ℂ) :
    @Inv.inv _ (@Matrix.inv ι ℂ _ d1 _) M = @Inv.inv _ (@Matrix.inv ι ℂ _ d2 _) M := by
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

/-- **Exact Gram–Schmidt log-volume of any suffix prefix `symPowPrefix n k hk P` in `symColMetric n L`:**
`frameLogGram (symColMetric n L) (symPowPrefix n k hk P) = ∑_{i < k} symGSLogLen n (log r) (n - i)`
where `r = ‖(P * L)_0‖₂`. -/
theorem frameLogGram_symPowPrefix (n k : ℕ) (hk : k ≤ n + 1)
    (P : Matrix (Fin 2) (Fin 2) ℂ) (L : Matrix (Fin 2) (Fin 2) ℝ)
    (hP : ‖P.det‖ = 1) (hL : L.det = 1) :
    let M := P * L.map Complex.ofReal
    let r : ℝ := Real.sqrt (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2)
    frameLogGram (symColMetric n L) (symPowPrefix n k hk P) =
      ∑ i : Fin k, symGSLogLen n (Real.log r) ⟨n - i.val, by omega⟩ := by
  intro M r
  have hL_detC : ‖(L.map Complex.ofReal).det‖ = 1 := by
    have h1 : (L.map Complex.ofReal).det = (L.det : ℂ) := by
      change (Complex.ofRealHom.mapMatrix L).det = Complex.ofRealHom L.det
      exact (RingHom.map_det Complex.ofRealHom L).symm
    rw [h1, hL, Complex.ofReal_one, norm_one]
  obtain ⟨hr_pos, gsRows, tri, htri, horth, hlog⟩ :=
    symPowMat_gramSchmidt_metric_L n P (L.map Complex.ofReal) hP hL_detC
  let D_inv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.diagonal (fun j : Fin (n + 1) => ((Real.sqrt (n.choose j.val) : ℝ) : ℂ)⁻¹)
  let T : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.of fun i j =>
      if i = j then 1 else if j < i then tri ⟨n - i.val, by omega⟩ ⟨n - j.val, by omega⟩ else 0
  let G_rows : Matrix (Fin k) (Fin (n + 1)) ℂ :=
    (Matrix.of fun i j => gsRows ⟨n - i.val, by omega⟩ j) * D_inv
  -- Factor `symPowPrefix * Q = T * G_rows`
  have hfac : symPowPrefix n k hk P * symQuotMetricMat n L = T * G_rows := by
    have hmulP : symPowPrefix n k hk P * symQuotMetricMat n L =
        (symPowPrefix n k hk M) * D_inv := by
      unfold symQuotMetricMat
      rw [← Matrix.mul_assoc]
      congr 1
      ext x y
      simp only [symPowPrefix, Matrix.mul_apply, Matrix.of_apply, M, symPowMat_mul]
    rw [hmulP]
    ext i l
    simp only [Matrix.mul_apply, D_inv, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, G_rows, Matrix.of_apply]
    have hrow := congrFun (htri ⟨n - i.val, by omega⟩) l
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrow
    change symPowMat n M ⟨n - i.val, by omega⟩ l * _ =
      ∑ j : Fin k, T i j * (gsRows ⟨n - j.val, by omega⟩ l * _)
    rw [hrow, add_mul, Finset.sum_mul]
    have hsplit : ∑ j : Fin k, T i j * (gsRows ⟨n - j.val, by omega⟩ l *
          ((Real.sqrt (n.choose l.val) : ℝ) : ℂ)⁻¹) =
        gsRows ⟨n - i.val, by omega⟩ l * ((Real.sqrt (n.choose l.val) : ℝ) : ℂ)⁻¹ +
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i),
          tri ⟨n - i.val, by omega⟩ ⟨n - j.val, by omega⟩ *
            (gsRows ⟨n - j.val, by omega⟩ l * ((Real.sqrt (n.choose l.val) : ℝ) : ℂ)⁻¹) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp [T]
      · rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun j : Fin k => j < i)]
        have hzero : ∑ j ∈ (Finset.univ.erase i).filter (fun j : Fin k => ¬ j < i),
            T i j * (gsRows ⟨n - j.val, by omega⟩ l * ((Real.sqrt (n.choose l.val) : ℝ) : ℂ)⁻¹) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hmem := Finset.mem_filter.mp hj
          have hne : i ≠ j := (Finset.mem_erase.mp hmem.1).1.symm
          simp [T, hne, hmem.2]
        rw [hzero, add_zero]
        have hfilt : (Finset.univ.erase i).filter (fun j : Fin k => j < i) =
            Finset.univ.filter (fun j : Fin k => j < i) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨And.right, fun hlt => ⟨hlt.ne, hlt⟩⟩
        rw [hfilt]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : j < i := (Finset.mem_filter.mp hj).2
        simp [T, hlt.ne.symm, hlt]
    rw [hsplit]
    congr 1
    symm
    refine Finset.sum_bij (fun j _ => (⟨n - j.val, by omega⟩ : Fin (n + 1))) ?_ ?_ ?_ ?_
    · intro j hj
      have hlt : j < i := (Finset.mem_filter.mp hj).2
      have hi := i.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hlt ⊢
      omega
    · intro a _ b _ hab
      have ha := a.isLt; have hb := b.isLt
      have hval : n - a.val = n - b.val := congrArg Fin.val hab
      exact Fin.ext (by omega)
    · intro j' hj'
      have hi := i.isLt; have hj'lt := j'.isLt
      have hgt : (⟨n - i.val, by omega⟩ : Fin (n + 1)) < j' := (Finset.mem_filter.mp hj').2
      simp only [Fin.lt_def] at hgt
      refine ⟨⟨n - j'.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      omega
    · intro j _; ring
  have hT_det : T.det = 1 := by
    have hlow : T.BlockTriangular OrderDual.toDual := fun i j hij => by
      have hij' : i < j := hij
      simp [T, hij'.ne, not_lt.mpr hij'.le]
    rw [Matrix.det_of_isLowerTriangular T hlow]
    exact Finset.prod_eq_one fun i _ => by simp [T]
  have hG_gram : G_rows * G_rowsᴴ =
      Matrix.diagonal (fun i : Fin k => (symQuotNormSq n (gsRows ⟨n - i.val, by omega⟩) : ℂ)) := by
    ext i j
    have hentry : (G_rows * G_rowsᴴ) i j =
        star (symQuotInner n (gsRows ⟨n - i.val, by omega⟩) (gsRows ⟨n - j.val, by omega⟩)) := by
      have hG_at : ∀ a l, G_rows a l = gsRows ⟨n - a.val, by omega⟩ l *
          ((Real.sqrt (n.choose l.val) : ℝ) : ℂ)⁻¹ := fun a l => by
        dsimp only [G_rows, D_inv]
        rw [Matrix.mul_diagonal]; rfl
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hG_at, symQuotInner, star_sum,
        star_mul', star_star]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hchoose_nn : (0 : ℝ) ≤ (n.choose l.val : ℝ) := Nat.cast_nonneg _
      have hsqrt_sq : ((Real.sqrt (n.choose l.val) : ℝ) : ℂ)⁻¹ *
          star (((Real.sqrt (n.choose l.val) : ℝ) : ℂ)⁻¹) =
          ((n.choose l.val : ℝ) : ℂ)⁻¹ := by
        rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt hchoose_nn]
      have hconj_inv : star (((n.choose l.val : ℝ) : ℂ)⁻¹) = ((n.choose l.val : ℝ) : ℂ)⁻¹ := by
        simp
      rw [hconj_inv, ← hsqrt_sq]
      ring
    rw [hentry, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, symQuotInner_self]
      simp
    · rw [ite_eq_right hij]
      have hi := i.isLt; have hj := j.isLt
      have hne : (⟨n - i.val, by omega⟩ : Fin (n + 1)) ≠ ⟨n - j.val, by omega⟩ := fun h =>
        hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      rw [horth _ _ hne, star_zero]
  have hP_ne : P.det ≠ 0 := by intro h; rw [h, norm_zero] at hP; norm_num at hP
  have hgram_eq : symPowPrefix n k hk P * (symColMetric n L)⁻¹ * (symPowPrefix n k hk P)ᴴ =
      T * (G_rows * G_rowsᴴ) * Tᴴ := by
    rw [symColMetric_inv n hL, ← Matrix.mul_assoc, hfac]
    have h2 : (symPowPrefix n k hk P * symQuotMetricMat n L)ᴴ =
        (symQuotMetricMat n L)ᴴ * (symPowPrefix n k hk P)ᴴ := Matrix.conjTranspose_mul _ _
    calc T * G_rows * (symQuotMetricMat n L)ᴴ * (symPowPrefix n k hk P)ᴴ
        = T * G_rows * ((symQuotMetricMat n L)ᴴ * (symPowPrefix n k hk P)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = (T * G_rows) * (T * G_rows)ᴴ := by rw [← h2, hfac]
      _ = T * (G_rows * G_rowsᴴ) * Tᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hdet_eq : (symPowPrefix n k hk P * (symColMetric n L)⁻¹ * (symPowPrefix n k hk P)ᴴ).det =
      ∏ i : Fin k, (symQuotNormSq n (gsRows ⟨n - i.val, by omega⟩) : ℂ) := by
    rw [hgram_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hT_det, hG_gram,
      Matrix.det_diagonal, star_one, one_mul, mul_one]
  have hgram_pos : (symPowPrefix n k hk P * (symColMetric n L)⁻¹ * (symPowPrefix n k hk P)ᴴ).PosDef :=
    (symColMetric_posDef n hL).inv.mul_mul_conjTranspose_same
      (Matrix.vecMul_injective_iff.mpr (symPowPrefix_linearIndependent n k hk hP_ne))
  have hdet_ne : (∏ i : Fin k, (symQuotNormSq n (gsRows ⟨n - i.val, by omega⟩) : ℂ)) ≠ 0 := by
    rw [← hdet_eq]; exact hgram_pos.det_pos.ne'
  rw [frameLogGram_eq_of_det _ _ _ hdet_eq, norm_prod, Real.log_prod (fun i _ => by
    rw [norm_ne_zero_iff]
    exact (Finset.prod_ne_zero_iff.mp hdet_ne) i (Finset.mem_univ i)), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (symQuotNormSq_nonneg _ _),
    show symQuotNormSq n (gsRows ⟨n - i.val, by omega⟩) =
      symQuotNorm n (gsRows ⟨n - i.val, by omega⟩) ^ 2 from
      (Real.sq_sqrt (symQuotNormSq_nonneg _ _)).symm,
    Real.log_pow, hlog ⟨n - i.val, by omega⟩]
  ring

/-- `frameLogGram (symColMetric n L) 1 = G_sym n` for any `L ∈ SL₂(ℝ)`. -/
theorem frameLogGram_symColMetric_one (n : ℕ) (L : Matrix (Fin 2) (Fin 2) ℝ) (hL : L.det = 1) :
    frameLogGram (symColMetric n L) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = G_sym n := by
  have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ).det‖ = 1 := by simp
  have hpref := frameLogGram_symPowPrefix n (n + 1) le_rfl 1 L h1 hL
  have hrev_eq : symPowPrefix n (n + 1) le_rfl (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).submatrix Fin.rev id := by
    ext i j
    simp only [symPowPrefix, Matrix.of_apply, symPowMat_one, Matrix.submatrix_apply,
      Matrix.one_apply]
    congr 2
    exact Fin.ext (by simp [Fin.val_rev])
  have hgram_eq : frameLogGram (symColMetric n L) (symPowPrefix n (n + 1) le_rfl 1) =
      frameLogGram (symColMetric n L) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    rw [hrev_eq]
    have hmat : ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).submatrix Fin.rev id) *
        (symColMetric n L)⁻¹ *
        ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).submatrix Fin.rev id)ᴴ =
        ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * (symColMetric n L)⁻¹ *
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ).reindex Fin.revPerm Fin.revPerm := by
      ext i j
      simp [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.one_apply]
    have hdet : (((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).submatrix Fin.rev id) *
        (symColMetric n L)⁻¹ *
        ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).submatrix Fin.rev id)ᴴ).det =
        ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * (symColMetric n L)⁻¹ *
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ).det := by
      rw [hmat, Matrix.det_reindex_self]
    rw [frameLogGram_eq_of_det _ _ _ hdet, frameLogGram_eq_of_det _ _ _ rfl]
  rw [← hgram_eq, hpref]
  let logR : ℝ := Real.log (Real.sqrt (‖((1 : Matrix (Fin 2) (Fin 2) ℂ) * L.map Complex.ofReal) 0 0‖ ^ 2 +
    ‖((1 : Matrix (Fin 2) (Fin 2) ℂ) * L.map Complex.ofReal) 0 1‖ ^ 2))
  have hsum : ∑ i : Fin (n + 1), symGSLogLen n logR ⟨n - i.val, by omega⟩ =
      ∑ i : Fin (n + 1), symGSLogLen n logR i := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    congr 1; exact Fin.ext (by simp [Fin.val_rev])
  exact hsum.trans (sum_symGSLogLen_eq_G_sym n logR)

/-- Block-diagonal column metric `fromBlocks (symColMetric n L) 0 0 1` on `Fin (n + 1) ⊕ ιH`. -/
def symTotalColMetric (n : ℕ) (ιH : Type*) [Fintype ιH] (L : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin (n + 1) ⊕ ιH) (Fin (n + 1) ⊕ ιH) ℂ :=
  Matrix.fromBlocks (symColMetric n L) 0 0 (1 : Matrix ιH ιH ℂ)

lemma symTotalColMetric_posDef (n : ℕ) (ιH : Type*) [Fintype ιH]
    {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1) :
    (symTotalColMetric n ιH L).PosDef := by
  have h1 := symColMetric_posDef n hL
  have h2 : (1 : Matrix ιH ιH ℂ).PosDef := PosDef.one
  have hherm : (symTotalColMetric n ιH L).IsHermitian := by
    ext i j
    cases i <;> cases j
    · exact congrFun (congrFun h1.isHermitian _) _
    · simp [symTotalColMetric]
    · simp [symTotalColMetric]
    · exact congrFun (congrFun h2.isHermitian _) _
  refine PosDef.of_dotProduct_mulVec_pos hherm fun v hv => ?_
  have hsplit : star v ⬝ᵥ (symTotalColMetric n ιH L *ᵥ v) =
      (star (v ∘ Sum.inl) ⬝ᵥ (symColMetric n L *ᵥ (v ∘ Sum.inl))) +
      (star (v ∘ Sum.inr) ⬝ᵥ ((1 : Matrix ιH ιH ℂ) *ᵥ (v ∘ Sum.inr))) := by
    simp only [symTotalColMetric, dotProduct, mulVec, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, Pi.star_apply, Function.comp_apply]
  rw [hsplit]
  by_cases h10 : v ∘ Sum.inl = 0
  · have h20 : v ∘ Sum.inr ≠ 0 := fun h => hv (funext fun x => by
      cases x with | inl a => exact congrFun h10 a | inr b => exact congrFun h b)
    have hp2 : 0 < star (v ∘ Sum.inr) ⬝ᵥ ((1 : Matrix ιH ιH ℂ) *ᵥ (v ∘ Sum.inr)) :=
      h2.dotProduct_mulVec_pos h20
    simpa [h10] using hp2
  · have hp1 : 0 < star (v ∘ Sum.inl) ⬝ᵥ (symColMetric n L *ᵥ (v ∘ Sum.inl)) :=
      h1.dotProduct_mulVec_pos h10
    have hp2 : 0 ≤ star (v ∘ Sum.inr) ⬝ᵥ ((1 : Matrix ιH ιH ℂ) *ᵥ (v ∘ Sum.inr)) :=
      h2.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
    exact add_pos_of_pos_of_nonneg hp1 hp2

lemma symTotalColMetric_conj (n : ℕ) (ιH : Type*) [Fintype ιH]
    (L : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin (n + 1) ⊕ ιH) :
    conj (symTotalColMetric n ιH L i j) = symTotalColMetric n ιH L i j := by
  cases i <;> cases j <;> simp [symTotalColMetric, symColMetric_conj, Matrix.one_apply]

lemma symTotalColMetric_inv (n : ℕ) (ιH : Type*) [Fintype ιH]
    {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1) :
    (symTotalColMetric n ιH L)⁻¹ =
      Matrix.fromBlocks (symQuotMetricMat n L * (symQuotMetricMat n L)ᴴ) 0 0
        (1 : Matrix ιH ιH ℂ) := by
  refine Matrix.inv_eq_right_inv ?_
  unfold symTotalColMetric
  rw [Matrix.fromBlocks_multiply]
  have h11 : symColMetric n L * (symQuotMetricMat n L * (symQuotMetricMat n L)ᴴ) = 1 := by
    rw [← symColMetric_inv n hL]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (symColMetric_posDef n hL).det_pos.ne')
  simp [h11, Matrix.fromBlocks_one]

/-- Left-block padding of a row matrix `R : Matrix I (Fin (n + 1)) ℂ` into `Fin (n + 1) ⊕ ιH`. -/
def padLeftRows {I : Type*} (n : ℕ) (ιH : Type*) (R : Matrix I (Fin (n + 1)) ℂ) :
    Matrix I (Fin (n + 1) ⊕ ιH) ℂ :=
  Matrix.of fun i j => match j with | Sum.inl j' => R i j' | Sum.inr _ => 0

lemma padLeftRows_linearIndependent {I : Type*} {n : ℕ} {ιH : Type*}
    {R : Matrix I (Fin (n + 1)) ℂ} (hR : LinearIndependent ℂ R.row) :
    LinearIndependent ℂ (padLeftRows n ιH R).row := by
  rw [linearIndependent_iff'] at hR ⊢
  intro s g hg i hi
  refine hR s g ?_ i hi
  ext j
  have h := congrFun hg (Sum.inl j)
  simpa [padLeftRows] using h

lemma frameLogGram_padLeftRows {I : Type*} [Fintype I] (n : ℕ) (ιH : Type*) [Fintype ιH]
    {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1) (R : Matrix I (Fin (n + 1)) ℂ) :
    frameLogGram (symTotalColMetric n ιH L) (padLeftRows n ιH R) =
      frameLogGram (symColMetric n L) R := by
  have hmat : padLeftRows n ιH R * (symTotalColMetric n ιH L)⁻¹ * (padLeftRows n ιH R)ᴴ =
      R * (symColMetric n L)⁻¹ * Rᴴ := by
    ext i j
    rw [symTotalColMetric_inv n ιH hL, symColMetric_inv n hL]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type, padLeftRows,
      Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, zero_mul, mul_zero, star_zero, Finset.sum_const_zero, add_zero]
  exact (frameLogGram_eq_of_det _ _ _ (congrArg Matrix.det hmat)).trans
    (frameLogGram_eq_of_det _ _ _ rfl).symm

/-- `FrameQuotient` for the full symmetric block `none : Option ιH` (`baseRank = 0`, `rank = n + 1`,
`logVolume = G_sym n`). -/
@[reducible] def symBlockQuotient (E : Type*) [Field E] [NumberField E]
    (n : ℕ) (ιH : Type*) [Fintype ιH] :
    FrameQuotient (E →+* ℂ) (Fin (n + 1) ⊕ ιH) where
  baseRank := 0
  rank := n + 1
  rows _ := padLeftRows n ιH ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).submatrix
    (Fin.cast (Nat.zero_add _)) id)
  independent _ := padLeftRows_linearIndependent
    ((Matrix.linearIndependent_rows_of_det_ne_zero
      (by simp : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).det ≠ 0)).comp
      (Fin.cast (Nat.zero_add _)) (Fin.cast_injective _))

lemma symBlockQuotient_logVolume (E : Type*) [Field E] [NumberField E]
    (n : ℕ) (ιH : Type*) [Fintype ιH] {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1) :
    (symBlockQuotient E n ιH).logVolume (fun _ => symTotalColMetric n ιH L) = G_sym n := by
  unfold FrameQuotient.logVolume
  have hterm : ∀ σ : E →+* ℂ,
      frameLogGram (symTotalColMetric n ιH L) ((symBlockQuotient E n ιH).rows σ) -
        frameLogGram (symTotalColMetric n ιH L) ((symBlockQuotient E n ιH).initial σ) = G_sym n := fun σ => by
    have hinit : frameLogGram (symTotalColMetric n ιH L) ((symBlockQuotient E n ιH).initial σ) = 0 := by
      rw [frameLogGram_eq_of_det _ _ (1 : ℂ) Matrix.det_isEmpty, norm_one, Real.log_one, zero_div]
    rw [hinit, sub_zero]
    rw [frameLogGram_padLeftRows n ιH hL]
    have hcast : frameLogGram (symColMetric n L)
        ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).submatrix (Fin.cast (Nat.zero_add _)) id) =
        frameLogGram (symColMetric n L) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
      have hmat : ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).submatrix (Fin.cast (Nat.zero_add _)) id) *
          (symColMetric n L)⁻¹ *
          ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).submatrix (Fin.cast (Nat.zero_add _)) id)ᴴ =
          ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * (symColMetric n L)⁻¹ *
            (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ).reindex (finCongr (Nat.zero_add _).symm)
            (finCongr (Nat.zero_add _).symm) := by
        ext i j
        simp [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.one_apply]
      have hdet : (((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).submatrix (Fin.cast (Nat.zero_add _)) id) *
          (symColMetric n L)⁻¹ *
          ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).submatrix (Fin.cast (Nat.zero_add _)) id)ᴴ).det =
          ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * (symColMetric n L)⁻¹ *
            (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ).det := by
        rw [hmat, Matrix.det_reindex_self]
      rw [frameLogGram_eq_of_det _ _ _ hdet, frameLogGram_eq_of_det _ _ _ rfl]
    rw [hcast, frameLogGram_symColMetric_one n L hL]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : (Fintype.card (E →+* ℂ) : ℝ) ≠ 0 := by positivity
  exact mul_div_cancel_left₀ _ hne

/-- `FrameQuotient` for a scalar residue coordinate `h : ιH` (`baseRank = 0`, `rank = 1`,
`logVolume = 0`). -/
@[reducible] def scalarBlockQuotient (E : Type*) [Field E] [NumberField E] (n : ℕ)
    {ιH : Type*} [Fintype ιH] (h : ιH) :
    FrameQuotient (E →+* ℂ) (Fin (n + 1) ⊕ ιH) where
  baseRank := 0
  rank := 1
  rows _ := Matrix.of fun _ j => if j = Sum.inr h then 1 else 0
  independent _ := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h0 := congrFun hg (Sum.inr h)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Matrix.of_apply,
      ↓reduceIte, mul_one, Pi.zero_apply] at h0
    have hs : s = {i} := by
      ext j; simp only [Finset.mem_singleton]
      exact ⟨fun _ => Fin.ext (by have := i.isLt; have := j.isLt; omega), fun hj => hj ▸ hi⟩
    rw [hs, Finset.sum_singleton] at h0
    exact h0

lemma scalarBlockQuotient_logVolume (E : Type*) [Field E] [NumberField E]
    (n : ℕ) {ιH : Type*} [Fintype ιH] (h : ιH) {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1) :
    (scalarBlockQuotient E n h).logVolume (fun _ => symTotalColMetric n ιH L) = 0 := by
  unfold FrameQuotient.logVolume
  have hterm : ∀ σ : E →+* ℂ,
      frameLogGram (symTotalColMetric n ιH L) ((scalarBlockQuotient E n h).rows σ) -
        frameLogGram (symTotalColMetric n ιH L) ((scalarBlockQuotient E n h).initial σ) = 0 := fun σ => by
    have hinit : frameLogGram (symTotalColMetric n ιH L) ((scalarBlockQuotient E n h).initial σ) = 0 := by
      rw [frameLogGram_eq_of_det _ _ (1 : ℂ) Matrix.det_isEmpty, norm_one, Real.log_one, zero_div]
    rw [hinit, sub_zero]
    have hent : ((scalarBlockQuotient E n h).rows σ * (symTotalColMetric n ιH L)⁻¹ *
        ((scalarBlockQuotient E n h).rows σ)ᴴ) = 1 := by
      ext i j
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      have hij : i = j := Fin.ext (by omega)
      subst hij
      rw [Matrix.one_apply_eq, symTotalColMetric_inv n ιH hL]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, reduceCtorEq, ↓reduceIte, zero_mul, mul_zero, star_zero,
        Finset.sum_const_zero, zero_add, Matrix.fromBlocks_apply₂₂,
        ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ]
      simp
    rw [frameLogGram_eq_of_det _ _ (1 : ℂ) (by rw [hent, Matrix.det_one]), norm_one,
      Real.log_one, zero_div]
  simp [hterm]

/-- `FrameQuotient` for the `k`-th monomial flag quotient (`k : Fin (n + 1)`) associated to
a unimodular matrix `P ∈ SL₂(E)` (`baseRank = n - k`, `rank = 1`). Its `logVolume` in
`symTotalColMetric n ιH L` is EXACTLY `symGSLogLen n (avg_σ log ‖(P.map σ * L)_0‖₂) k`! -/
@[reducible] def symFlagQuotient (E : Type*) [Field E] [NumberField E] (n : ℕ)
    (ιH : Type*) [Fintype ιH] (P : Matrix (Fin 2) (Fin 2) E) (hP : P.det = 1) (k : Fin (n + 1)) :
    FrameQuotient (E →+* ℂ) (Fin (n + 1) ⊕ ιH) where
  baseRank := n - k.val
  rank := 1
  rows σ := padLeftRows n ιH (symPowPrefix n ((n - k.val) + 1) (by omega) (P.map σ))
  independent σ := by
    refine padLeftRows_linearIndependent (symPowPrefix_linearIndependent n _ (by omega) ?_)
    have hdet : (P.map σ).det = 1 := by
      change (σ.mapMatrix P).det = 1
      rw [← RingHom.map_det σ P, hP, map_one]
    rw [hdet]; exact one_ne_zero

theorem symFlagQuotient_logVolume (E : Type*) [Field E] [NumberField E]
    (n : ℕ) (ιH : Type*) [Fintype ιH]
    (P : Matrix (Fin 2) (Fin 2) E) (hP : P.det = 1) (k : Fin (n + 1))
    {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1) :
    (symFlagQuotient E n ιH P hP k).logVolume (fun _ => symTotalColMetric n ιH L) =
      symGSLogLen n
        ((∑ σ : E →+* ℂ, Real.log (Real.sqrt (‖(P.map σ * L.map Complex.ofReal) 0 0‖ ^ 2 +
          ‖(P.map σ * L.map Complex.ofReal) 0 1‖ ^ 2))) / (Fintype.card (E →+* ℂ) : ℝ)) k := by
  unfold FrameQuotient.logVolume
  have hterm : ∀ σ : E →+* ℂ,
      frameLogGram (symTotalColMetric n ιH L) ((symFlagQuotient E n ιH P hP k).rows σ) -
        frameLogGram (symTotalColMetric n ιH L) ((symFlagQuotient E n ιH P hP k).initial σ) =
        symGSLogLen n (Real.log (Real.sqrt (‖(P.map σ * L.map Complex.ofReal) 0 0‖ ^ 2 +
          ‖(P.map σ * L.map Complex.ofReal) 0 1‖ ^ 2))) k := fun σ => by
    have hPσ : ‖(P.map σ).det‖ = 1 := by
      have h1 : (P.map σ).det = 1 := by
        change (σ.mapMatrix P).det = 1
        rw [← RingHom.map_det σ P, hP, map_one]
      rw [h1, norm_one]
    have hrows : frameLogGram (symTotalColMetric n ιH L) ((symFlagQuotient E n ιH P hP k).rows σ) =
        ∑ i : Fin ((n - k.val) + 1),
          symGSLogLen n (Real.log (Real.sqrt (‖(P.map σ * L.map Complex.ofReal) 0 0‖ ^ 2 +
            ‖(P.map σ * L.map Complex.ofReal) 0 1‖ ^ 2))) ⟨n - i.val, by omega⟩ := by
      rw [frameLogGram_padLeftRows n ιH hL]
      exact frameLogGram_symPowPrefix n ((n - k.val) + 1) (by omega) (P.map σ) L hPσ hL
    have hinit : frameLogGram (symTotalColMetric n ιH L) ((symFlagQuotient E n ιH P hP k).initial σ) =
        ∑ i : Fin (n - k.val),
          symGSLogLen n (Real.log (Real.sqrt (‖(P.map σ * L.map Complex.ofReal) 0 0‖ ^ 2 +
            ‖(P.map σ * L.map Complex.ofReal) 0 1‖ ^ 2))) ⟨n - i.val, by omega⟩ := by
      have heq : (symFlagQuotient E n ιH P hP k).initial σ =
          padLeftRows n ιH (symPowPrefix n (n - k.val) (by omega) (P.map σ)) := by
        ext i j; cases j <;> rfl
      rw [heq, frameLogGram_padLeftRows n ιH hL]
      exact frameLogGram_symPowPrefix n (n - k.val) (by omega) (P.map σ) L hPσ hL
    rw [hrows, hinit, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, add_sub_cancel_left]
    congr 1
    exact Fin.ext (by simp; omega)
  simp_rw [hterm]
  unfold symGSLogLen
  have hne : (Fintype.card (E →+* ℂ) : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    sub_div, mul_div_assoc, mul_div_cancel_left₀ _ hne]

/-- A lower-triangular unitary matrix `X` (`X * Xᴴ = 1`) is diagonal with unit-modulus entries. -/
lemma lowerTriangular_unitary_diag_norm_one {r : ℕ} (X : Matrix (Fin r) (Fin r) ℂ)
    (hlow : ∀ i j : Fin r, i < j → X i j = 0) (hunit : X * Xᴴ = 1) :
    ∀ j : Fin r, ‖X j j‖ = 1 ∧ ∀ i : Fin r, i ≠ j → X i j = 0 := by
  have hunit' : Xᴴ * X = 1 := matrix_mul_eq_one_comm hunit
  intro j
  induction hj : j.val using Nat.strong_induction_on generalizing j with
  | _ m ih =>
    have hrow0 : ∀ k : Fin r, k ≠ j → X j k = 0 := fun k hkj => by
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · exact (ih k.val (by omega) k rfl).2 j hkj.symm
      · exact hlow j k hgt
    have hdiag_sq : ‖X j j‖ ^ 2 = 1 := by
      have h1 := congrArg Complex.re (congrFun (congrFun hunit j) j)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Complex.one_re, Complex.re_sum] at h1
      rw [Finset.sum_eq_single j] at h1
      · simpa only [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          Complex.ofReal_re] using h1
      · intro k _ hkj; simp [hrow0 k hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hnorm1 : ‖X j j‖ = 1 := by nlinarith [norm_nonneg (X j j)]
    refine ⟨hnorm1, fun i hij => ?_⟩
    have hcol : ∑ a : Fin r, ‖X a j‖ ^ 2 = 1 := by
      have h1 := congrArg Complex.re (congrFun (congrFun hunit' j) j)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Complex.one_re, Complex.re_sum] at h1
      simpa only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re] using h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hdiag_sq] at hcol
    have hsum0 : ∑ a ∈ Finset.univ.erase j, ‖X a j‖ ^ 2 = 0 := by linarith
    have hi0 : ‖X i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).mp hsum0 i
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)

/-- Exact diagonal log-norm identity for `gsRec` applied to the reversed monomial basis
`(symPowMat n P).submatrix Fin.rev id * symQuotMetricMat n L`:
`- Real.log ‖L_GS i i‖ = symGSLogLen n (Real.log r) i.rev`. -/
lemma gsRec_diag_symPowMat (n : ℕ) (P : Matrix (Fin 2) (Fin 2) ℂ) (L : Matrix (Fin 2) (Fin 2) ℝ)
    (hP : ‖P.det‖ = 1) (hL : L.det = 1) :
    let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      (symPowMat n P).submatrix Fin.rev id * symQuotMetricMat n L
    let L_GS : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (gsRec W (n + 1) le_rfl).2
    let r : ℝ := Real.sqrt (‖(P * L.map Complex.ofReal) 0 0‖ ^ 2 + ‖(P * L.map Complex.ofReal) 0 1‖ ^ 2)
    ∀ i : Fin (n + 1), - Real.log ‖L_GS i i‖ = symGSLogLen n (Real.log r) i.rev := by
  intro W L_GS r i
  have hP_ne : P.det ≠ 0 := by intro h; rw [h, norm_zero] at hP; norm_num at hP
  have hL_detC : ‖(L.map Complex.ofReal).det‖ = 1 := by
    have h1 : (L.map Complex.ofReal).det = (L.det : ℂ) := by
      change (Complex.ofRealHom.mapMatrix L).det = Complex.ofRealHom L.det
      exact (RingHom.map_det Complex.ofRealHom L).symm
    rw [h1, hL, Complex.ofReal_one, norm_one]
  obtain ⟨_, gsRows, tri, htri, horth, hlog⟩ :=
    symPowMat_gramSchmidt_metric_L n P (L.map Complex.ofReal) hP hL_detC
  have hW_det : W.det ≠ 0 := by
    dsimp only [W]
    rw [Matrix.det_mul]
    refine mul_ne_zero ?_ (symQuotMetricMat_det_ne_zero n hL)
    have hrev_det : ((symPowMat n P).submatrix Fin.rev id).det =
        ((Equiv.Perm.sign Fin.revPerm : ℤ) : ℂ) * (symPowMat n P).det :=
      Matrix.det_permute Fin.revPerm (symPowMat n P)
    rw [hrev_det]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _))
      (symPowMat_det_ne_zero_of_det_ne_zero n hP_ne)
  have hGS := gsRec_spec W (Matrix.linearIndependent_rows_of_det_ne_zero hW_det) (n + 1) le_rfl
  have hL_unit : (L_GS * W) * (L_GS * W)ᴴ = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hrow : ∀ k : Fin (n + 1), (L_GS * W) k = (gsRec W (n + 1) le_rfl).1 k := fun k => by
      ext l
      rw [Matrix.mul_apply, hGS.2.2.1 k]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, L_GS]
    have hdot : ∑ k : Fin (n + 1), (L_GS * W) a k * (L_GS * W)ᴴ k b =
        cDot ((gsRec W (n + 1) le_rfl).1 a) ((gsRec W (n + 1) le_rfl).1 b) := by
      unfold cDot
      refine Finset.sum_congr rfl fun k _ => by
        rw [Matrix.conjTranspose_apply, congrFun (hrow a) k, congrFun (hrow b) k]
    rw [hdot, hGS.2.2.2.1 a b]
  let D_inv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.diagonal (fun j : Fin (n + 1) => ((Real.sqrt (n.choose j.val) : ℝ) : ℂ)⁻¹)
  let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun a b => if a = b then 1 else if b < a then tri a.rev b.rev else 0
  let G_rows : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    (Matrix.of fun a b => gsRows a.rev b) * D_inv
  have hW_fac : W = T * G_rows := by
    have hmulP : W = (symPowMat n (P * L.map Complex.ofReal)).submatrix Fin.rev id * D_inv := by
      dsimp only [W, symQuotMetricMat]
      rw [← Matrix.mul_assoc]
      congr 1
      ext u v
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, symPowMat_mul]
    rw [hmulP]
    ext a l
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, D_inv, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G_rows, Matrix.of_apply]
    have hrow := congrFun (htri a.rev) l
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrow
    rw [hrow, add_mul, Finset.sum_mul]
    have hsplit : ∑ b : Fin (n + 1), T a b * (gsRows b.rev l * ((Real.sqrt (n.choose l.val) : ℝ) : ℂ)⁻¹) =
        gsRows a.rev l * ((Real.sqrt (n.choose l.val) : ℝ) : ℂ)⁻¹ +
        ∑ b ∈ Finset.univ.filter (fun b : Fin (n + 1) => b < a),
          tri a.rev b.rev * (gsRows b.rev l * ((Real.sqrt (n.choose l.val) : ℝ) : ℂ)⁻¹) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      congr 1
      · simp [T]
      · rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase a) (fun b : Fin (n + 1) => b < a)]
        have hzero : ∑ b ∈ (Finset.univ.erase a).filter (fun b : Fin (n + 1) => ¬ b < a),
            T a b * (gsRows b.rev l * ((Real.sqrt (n.choose l.val) : ℝ) : ℂ)⁻¹) = 0 :=
          Finset.sum_eq_zero fun b hb => by
            have hm := Finset.mem_filter.mp hb
            have hne : a ≠ b := (Finset.mem_erase.mp hm.1).1.symm
            simp [T, hne, hm.2]
        rw [hzero, add_zero]
        have hfilt : (Finset.univ.erase a).filter (fun b : Fin (n + 1) => b < a) =
            Finset.univ.filter (fun b : Fin (n + 1) => b < a) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨And.right, fun hlt => ⟨hlt.ne, hlt⟩⟩
        rw [hfilt]
        refine Finset.sum_congr rfl fun b hb => by
          have hlt : b < a := (Finset.mem_filter.mp hb).2
          simp [T, hlt.ne.symm, hlt]
    rw [hsplit]; congr 1; symm
    refine Finset.sum_bij (fun b _ => b.rev) ?_ ?_ ?_ ?_
    · intro b hb
      have hlt : b < a := (Finset.mem_filter.mp hb).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_rev] at hlt ⊢
      omega
    · intro b₁ _ b₂ _ h; exact Fin.rev_injective h
    · intro j' hj'
      have hgt : a.rev < j' := (Finset.mem_filter.mp hj').2
      refine ⟨j'.rev, ?_, Fin.rev_rev j'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_rev] at hgt ⊢
      omega
    · intro b _; ring
  have hG_gram : G_rows * G_rowsᴴ =
      Matrix.diagonal (fun a : Fin (n + 1) => ((symQuotNorm n (gsRows a.rev) : ℂ) * (symQuotNorm n (gsRows a.rev) : ℂ))) := by
    ext a b
    have hentry : (G_rows * G_rowsᴴ) a b = star (symQuotInner n (gsRows a.rev) (gsRows b.rev)) := by
      have hG_at : ∀ x l, G_rows x l = gsRows x.rev l *
          ((Real.sqrt (n.choose l.val) : ℝ) : ℂ)⁻¹ := fun x l => by
        dsimp only [G_rows, D_inv]; rw [Matrix.mul_diagonal]; rfl
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hG_at, symQuotInner, star_sum,
        star_mul', star_star]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hsqrt_sq : ((Real.sqrt (n.choose l.val) : ℝ) : ℂ)⁻¹ *
          star (((Real.sqrt (n.choose l.val) : ℝ) : ℂ)⁻¹) =
          ((n.choose l.val : ℝ) : ℂ)⁻¹ := by
        rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (Nat.cast_nonneg _)]
      have hconj_inv : star (((n.choose l.val : ℝ) : ℂ)⁻¹) = ((n.choose l.val : ℝ) : ℂ)⁻¹ := by
        simp
      rw [hconj_inv, ← hsqrt_sq]; ring
    rw [hentry, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, symQuotInner_self, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (Real.mul_self_sqrt (symQuotNormSq_nonneg _ _)).symm
    · rw [ite_eq_right hab, horth _ _ (fun h => hab (Fin.rev_injective h)), star_zero]
  let D_sqrt : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.diagonal (fun a : Fin (n + 1) => (symQuotNorm n (gsRows a.rev) : ℂ))
  let X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (L_GS * T) * D_sqrt
  have hX_low : ∀ a b : Fin (n + 1), a < b → X a b = 0 := fun a b hab => by
    dsimp only [X, D_sqrt]
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have h0 : ∑ k : Fin (n + 1), L_GS a k * T k b = 0 := Finset.sum_eq_zero fun k _ => by
      by_cases hak : a < k
      · dsimp only [L_GS]; rw [hGS.1 a k hak, zero_mul]
      · have hkb : k < b := lt_of_le_of_lt (not_lt.mp hak) hab
        simp [T, hkb.ne, not_lt.mpr hkb.le]
    rw [h0, zero_mul]
  have hX_unit : X * Xᴴ = 1 := by
    have hD_gram : D_sqrt * D_sqrtᴴ = G_rows * G_rowsᴴ := by
      rw [hG_gram]
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [D_sqrt, Matrix.mul_apply, Matrix.diagonal_apply]
      · simp [D_sqrt, Matrix.mul_apply, Matrix.diagonal_apply, hab]
    calc X * Xᴴ
        = (L_GS * T) * (D_sqrt * D_sqrtᴴ) * (L_GS * T)ᴴ := by
          dsimp only [X]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (L_GS * T) * (G_rows * G_rowsᴴ) * (L_GS * T)ᴴ := by rw [hD_gram]
      _ = (L_GS * W) * (L_GS * W)ᴴ := by
          rw [hW_fac, Matrix.conjTranspose_mul L_GS (T * G_rows), Matrix.conjTranspose_mul T G_rows,
            Matrix.conjTranspose_mul L_GS T]
          simp only [Matrix.mul_assoc]
      _ = 1 := hL_unit
  have hX_diag : X i i = L_GS i i * (symQuotNorm n (gsRows i.rev) : ℂ) := by
    dsimp only [X, D_sqrt]
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [T]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · simp [T, hlt.ne, not_lt.mpr hlt.le]
      · dsimp only [L_GS]; rw [hGS.1 i k hgt, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hnorm1 : ‖L_GS i i‖ * symQuotNorm n (gsRows i.rev) = 1 := by
    have h1 := (lowerTriangular_unitary_diag_norm_one X hX_low hX_unit i).1
    rw [hX_diag, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ symQuotNorm n (gsRows i.rev) from Real.sqrt_nonneg _)] at h1
    exact h1
  have hL_ne : ‖L_GS i i‖ ≠ 0 := fun h => by rw [h, zero_mul] at hnorm1; norm_num at hnorm1
  have hN_ne : symQuotNorm n (gsRows i.rev) ≠ 0 := fun h => by rw [h, mul_zero] at hnorm1; norm_num at hnorm1
  have hlog_add : Real.log ‖L_GS i i‖ + Real.log (symQuotNorm n (gsRows i.rev)) = 0 := by
    rw [← Real.log_mul hL_ne hN_ne, hnorm1, Real.log_one]
  rw [← hlog i.rev]; linarith

/-- **Simultaneous Upper-Triangular Almost-Orthonormal Monomial Basis over a Number Field `E`:**
for any `P ∈ SL₂(E)`, `L ∈ SL₂(ℝ)`, and `ε > 0`, constructs an invertible
**upper-triangular** matrix `U_E : Matrix (Fin (n + 1)) (Fin (n + 1)) E` such that
`W_E := U_E * symPowMat n P` satisfies at EVERY embedding `τ : E →+* ℂ`:
1. `OpNormLe 1 (Q * Qᴴ) (W_E.map τ) (1 + ε)` and `OpNormLe (Q * Qᴴ) 1 ((W_E.map τ)⁻¹) (1 + ε)`
   where `Q := symQuotMetricMat n L`, AND
2. `|- Real.log ‖τ (U_E k k)‖ - symGSLogLen n (Real.log r_τ) k| < ε` for EVERY `k : Fin (n + 1)`! -/
theorem exists_approx_upper_monomial_basis (E : Type*) [Field E] [NumberField E] (n : ℕ)
    (L : Matrix (Fin 2) (Fin 2) ℝ) (hL : L.det = 1)
    (P : Matrix (Fin 2) (Fin 2) E) (hP : P.det = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U_E : Matrix (Fin (n + 1)) (Fin (n + 1)) E,
      (∀ i j : Fin (n + 1), j < i → U_E i j = 0) ∧
      (∀ i : Fin (n + 1), U_E i i ≠ 0) ∧
      (∀ τ : E →+* ℂ,
        let Q := symQuotMetricMat n L
        let W := U_E * symPowMat n P
        OpNormLe 1 (Q * Qᴴ) (W.map τ) (1 + ε) ∧
        OpNormLe (Q * Qᴴ) 1 ((W.map τ)⁻¹) (1 + ε)) ∧
      (∀ (τ : E →+* ℂ) (k : Fin (n + 1)),
        let r : ℝ := Real.sqrt (‖(P.map τ * L.map Complex.ofReal) 0 0‖ ^ 2 +
          ‖(P.map τ * L.map Complex.ofReal) 0 1‖ ^ 2)
        |- Real.log ‖τ (U_E k k)‖ - symGSLogLen n (Real.log r) k| < ε) := by
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := symQuotMetricMat n L
  let B_flag : Matrix (Fin (n + 1)) (Fin (n + 1)) E := (symPowMat n P).submatrix Fin.rev id
  have hB_det : B_flag.det ≠ 0 := by
    have hmul : symPowMat n P * symPowMat n P⁻¹ = 1 := by
      rw [← symPowMat_mul, Matrix.mul_nonsing_inv P (by rw [hP]; exact isUnit_one), symPowMat_one]
    have hsym_det : (symPowMat n P).det ≠ 0 := fun h0 => by
      have h1 := congrArg Matrix.det hmul
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    change ((symPowMat n P).submatrix Fin.revPerm id).det ≠ 0
    rw [Matrix.det_permute]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) hsym_det
  let W_mat : (E →+* ℂ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun τ => B_flag.map τ * Q
  let L_GS : (E →+* ℂ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun τ => (gsRec (W_mat τ) (n + 1) le_rfl).2
  have hPσ : ∀ τ : E →+* ℂ, ‖(P.map τ).det‖ = 1 := fun τ => by
    have h1 : (P.map τ).det = 1 := by
      change (τ.mapMatrix P).det = 1
      rw [← RingHom.map_det τ P, hP, map_one]
    rw [h1, norm_one]
  -- Choose `δ > 0` small enough for BOTH operator-norm proximity `≤ min (ε/2) (1/2)` and log-diagonal proximity `< ε`
  let r_dim : ℕ := n + 1
  have hr_pos : (0 : ℝ) < (r_dim : ℝ) := by positivity
  let M_W : ℝ := max 1 (Finset.univ.sup'
    ⟨(Classical.arbitrary (E →+* ℂ), (0, 0)), Finset.mem_univ _⟩
    (fun p : (E →+* ℂ) × Fin (n + 1) × Fin (n + 1) => ‖W_mat p.1 p.2.1 p.2.2‖))
  have hMW_pos : 0 < M_W := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMW_ge : ∀ τ i j, ‖W_mat τ i j‖ ≤ M_W := fun τ i j =>
    (Finset.le_sup' (f := fun p : (E →+* ℂ) × Fin (n + 1) × Fin (n + 1) => ‖W_mat p.1 p.2.1 p.2.2‖)
      (Finset.mem_univ (τ, (i, j)))).trans (le_max_right _ _)
  -- Minimum diagonal norm of `L_GS` across all `(τ, i)`
  have hLGS_pos : ∀ τ i, 0 < ‖L_GS τ i i‖ := fun τ i => by
    have hdetW : (W_mat τ).det ≠ 0 := by
      dsimp only [W_mat]
      rw [Matrix.det_mul]
      refine mul_ne_zero ?_ (symQuotMetricMat_det_ne_zero n hL)
      change (τ.mapMatrix B_flag).det ≠ 0
      rw [← RingHom.map_det τ B_flag]
      exact (map_ne_zero_iff τ τ.injective).mpr hB_det
    have hspec := gsRec_spec (W_mat τ) (Matrix.linearIndependent_rows_of_det_ne_zero hdetW) (n + 1) le_rfl
    exact lt_of_lt_of_le (hspec.2.1 i).2 (Complex.re_le_norm _)
  let d_min : ℝ := Finset.univ.inf'
    ⟨(Classical.arbitrary (E →+* ℂ), 0), Finset.mem_univ _⟩
    (fun p : (E →+* ℂ) × Fin (n + 1) => ‖L_GS p.1 p.2 p.2‖)
  have hd_min_pos : 0 < d_min := (Finset.lt_inf'_iff _).mpr fun p _ => hLGS_pos p.1 p.2
  have hd_min_le : ∀ τ i, d_min ≤ ‖L_GS τ i i‖ := fun τ i =>
    Finset.inf'_le (f := fun p : (E →+* ℂ) × Fin (n + 1) => ‖L_GS p.1 p.2 p.2‖) (Finset.mem_univ (τ, i))
  let η : ℝ := min (ε / (1 + ε)) (1 / 2)
  have hη_pos : 0 < η := lt_min (div_pos hε (by linarith)) (by norm_num)
  have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hη_inv : (1 - η)⁻¹ ≤ 1 + ε := by
    have h1 : 1 - η ≥ 1 / (1 + ε) := by
      have hle : η ≤ ε / (1 + ε) := min_le_left _ _
      have heq : 1 - ε / (1 + ε) = 1 / (1 + ε) := by field_simp [(by linarith : 1 + ε ≠ 0)]; ring
      linarith
    have hpos1 : (0 : ℝ) < 1 / (1 + ε) := by positivity
    calc (1 - η)⁻¹ ≤ (1 / (1 + ε))⁻¹ := inv_anti₀ hpos1 h1
      _ = 1 + ε := by field_simp [(by linarith : 1 + ε ≠ 0)]
  have hη_add : 1 + η ≤ 1 + ε := by
    have h1 : η ≤ ε / (1 + ε) := min_le_left _ _
    have h2 : ε / (1 + ε) ≤ ε := div_le_self hε.le (by linarith)
    linarith
  let δ_op : ℝ := η / ((r_dim : ℝ) ^ 2 * M_W)
  let δ_log : ℝ := d_min * min (1 / 2) (ε / 2)
  let δ : ℝ := min δ_op δ_log
  have hδ_pos : 0 < δ := lt_min (by positivity) (mul_pos hd_min_pos (lt_min (by norm_num) (half_pos hε)))
  obtain ⟨L_E, hL_tri, hL_diag, hL_close, hL_orth⟩ :=
    exists_approx_orthonormal_flag_basis E (fun _ => Q) (fun _ i j => symQuotMetricMat_real n L i j)
      (fun _ => symQuotMetricMat_det_ne_zero n hL) B_flag hB_det hδ_pos
  -- Conjugate `L_E` by `Fin.rev` to obtain upper-triangular `U_E`!
  let U_E : Matrix (Fin (n + 1)) (Fin (n + 1)) E := L_E.submatrix Fin.rev Fin.rev
  refine ⟨U_E, ?_, ?_, ?_, ?_⟩
  · intro i j hji
    exact hL_tri i.rev j.rev (by simp only [Fin.lt_def, Fin.val_rev] at hji ⊢; omega)
  · intro i; exact hL_diag i.rev
  · intro τ
    let W := U_E * symPowMat n P
    -- Note `(W.map τ * Q) = ((L_E.map τ) * W_mat τ).submatrix Fin.rev id`!
    have hW_rev : (W.map τ * Q) = (L_E.map τ * W_mat τ).submatrix Fin.rev id := by
      ext i j
      dsimp only [W, U_E, W_mat, B_flag]
      rw [Matrix.map_mul, Matrix.mul_assoc, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
        Matrix.mul_apply]
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Fin.revPerm_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
        Matrix.mul_apply, Fin.rev_rev]
    -- Show `OpNormLe 1 1 (A) (1 + ε)` and `OpNormLe 1 1 (A⁻¹) (1 + ε)` for `A := L_E.map τ * W_mat τ`
    let U_gs : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := L_GS τ * W_mat τ
    let E_mat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (L_E.map τ - L_GS τ) * W_mat τ
    have hU_orth : U_gs * U_gsᴴ = 1 := hL_orth τ
    have hU_left : U_gsᴴ * U_gs = 1 := matrix_mul_eq_one_comm hU_orth
    have hU_norm : ∀ v : Fin (n + 1) → ℂ, rowNormSq 1 (v ᵥ* U_gs) = rowNormSq 1 v := fun v => by
      have h1 : rowNormSq 1 (v ᵥ* U_gs) = rowNormSq (U_gs * U_gsᴴ) v := by
        rw [rowNormSq_one, rowNormSq_conjTranspose_mul_self]
      rw [h1, hU_orth]
    have hE_entry : ∀ i j : Fin (n + 1), ‖E_mat i j‖ ≤ η / (r_dim : ℝ) := fun i j => by
      dsimp only [E_mat]
      rw [Matrix.mul_apply]
      calc ‖∑ k : Fin (n + 1), (L_E.map τ - L_GS τ) i k * W_mat τ k j‖
          ≤ ∑ k : Fin (n + 1), ‖(L_E.map τ - L_GS τ) i k * W_mat τ k j‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin (n + 1), δ_op * M_W := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul]
            have hcl : ‖τ (L_E i k) - L_GS τ i k‖ ≤ δ_op :=
              (hL_close τ i k).le.trans (min_le_left _ _)
            exact mul_le_mul hcl (hMW_ge τ k j) (norm_nonneg _) (by positivity)
        _ = (r_dim : ℝ) * (δ_op * M_W) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = η / (r_dim : ℝ) := by dsimp only [δ_op]; field_simp [hr_pos.ne', hMW_pos.ne']
    have hE_norm : ∀ v : Fin (n + 1) → ℂ, rowNormSq 1 (v ᵥ* E_mat) ≤ η ^ 2 * rowNormSq 1 v := fun v => by
      simp only [rowNormSq_one]
      have hcomp : ∀ j : Fin (n + 1), ‖(v ᵥ* E_mat) j‖ ^ 2 ≤ (η ^ 2 / (r_dim : ℝ)) * ∑ i, ‖v i‖ ^ 2 := fun j => by
        have h1 : ‖(v ᵥ* E_mat) j‖ ≤ ∑ i, ‖v i‖ * ‖E_mat i j‖ := by
          simpa [Matrix.vecMul, dotProduct, norm_mul] using norm_sum_le Finset.univ
            (fun i : Fin (n + 1) => v i * E_mat i j)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin (n + 1) => ‖v i‖)
          (fun i => ‖E_mat i j‖)
        have hEsq : ∑ i : Fin (n + 1), ‖E_mat i j‖ ^ 2 ≤ (r_dim : ℝ) * (η / (r_dim : ℝ)) ^ 2 := by
          calc ∑ i : Fin (n + 1), ‖E_mat i j‖ ^ 2
              ≤ ∑ _i : Fin (n + 1), (η / (r_dim : ℝ)) ^ 2 :=
                Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hE_entry i j) 2
            _ = (r_dim : ℝ) * (η / (r_dim : ℝ)) ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have heq : (r_dim : ℝ) * (η / (r_dim : ℝ)) ^ 2 = η ^ 2 / (r_dim : ℝ) := by
          field_simp [hr_pos.ne']
        rw [heq] at hEsq
        exact h2.trans (hcs.trans (by
          rw [mul_comm (η ^ 2 / (r_dim : ℝ))]
          exact mul_le_mul_of_nonneg_left hEsq (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      calc ∑ j : Fin (n + 1), ‖(v ᵥ* E_mat) j‖ ^ 2
          ≤ ∑ _j : Fin (n + 1), (η ^ 2 / (r_dim : ℝ)) * ∑ i, ‖v i‖ ^ 2 :=
            Finset.sum_le_sum fun j _ => hcomp j
        _ = (r_dim : ℝ) * ((η ^ 2 / (r_dim : ℝ)) * ∑ i, ‖v i‖ ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = η ^ 2 * ∑ i, ‖v i‖ ^ 2 := by field_simp [hr_pos.ne']
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := W.map τ * Q
    have hA_split : ∀ v : Fin (n + 1) → ℂ,
        v ᵥ* A = ((v ∘ Fin.rev) ᵥ* U_gs) + ((v ∘ Fin.rev) ᵥ* E_mat) := fun v => by
      ext j
      dsimp only [A]
      rw [Pi.add_apply, hW_rev]
      have hsum_A : L_E.map τ * W_mat τ = U_gs + E_mat := by
        dsimp only [U_gs, E_mat]; rw [Matrix.sub_mul, add_sub_cancel]
      simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq, hsum_A, Matrix.add_apply,
        mul_add, Finset.sum_add_distrib, Function.comp_apply]
      congr 1
      · exact (Equiv.sum_comp Fin.revPerm (fun x => v x * U_gs x.rev j)).symm.trans (by simp)
      · exact (Equiv.sum_comp Fin.revPerm (fun x => v x * E_mat x.rev j)).symm.trans (by simp)
    have hrev_norm : ∀ v : Fin (n + 1) → ℂ, rowNormSq 1 (v ∘ Fin.rev) = rowNormSq 1 v := fun v => by
      simp only [rowNormSq_one, Function.comp_apply]
      exact Equiv.sum_comp Fin.revPerm (fun i => ‖v i‖ ^ 2)
    have hℓ2_tri : ∀ (x y : Fin (n + 1) → ℂ),
        Real.sqrt (rowNormSq 1 (x + y)) ≤ Real.sqrt (rowNormSq 1 x) + Real.sqrt (rowNormSq 1 y) := by
      intro x y
      have hx : 0 ≤ rowNormSq 1 x := rowNormSq_nonneg PosSemidef.one x
      have hy : 0 ≤ rowNormSq 1 y := rowNormSq_nonneg PosSemidef.one y
      have hxy : 0 ≤ rowNormSq 1 (x + y) := rowNormSq_nonneg PosSemidef.one (x + y)
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      apply Real.sqrt_le_sqrt
      have hsq : (Real.sqrt (rowNormSq 1 x) + Real.sqrt (rowNormSq 1 y)) ^ 2 =
          rowNormSq 1 x + rowNormSq 1 y + 2 * Real.sqrt (rowNormSq 1 x * rowNormSq 1 y) := by
        rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_mul hx]; ring
      rw [hsq]
      simp only [rowNormSq_one]
      have hcs : ∑ i : Fin (n + 1), ‖x i‖ * ‖y i‖ ≤
          Real.sqrt ((∑ i, ‖x i‖ ^ 2) * ∑ i, ‖y i‖ ^ 2) := by
        rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖x i‖) (fun i => ‖y i‖))
      have hpt : ∑ i : Fin (n + 1), ‖(x + y) i‖ ^ 2 ≤
          ∑ i, ‖x i‖ ^ 2 + ∑ i, ‖y i‖ ^ 2 + 2 * ∑ i, ‖x i‖ * ‖y i‖ := by
        calc ∑ i, ‖x i + y i‖ ^ 2
            ≤ ∑ i, (‖x i‖ + ‖y i‖) ^ 2 := Finset.sum_le_sum fun i _ =>
              pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
          _ = ∑ i, (‖x i‖ ^ 2 + ‖y i‖ ^ 2 + 2 * (‖x i‖ * ‖y i‖)) :=
              Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i, ‖x i‖ ^ 2 + ∑ i, ‖y i‖ ^ 2 + 2 * ∑ i, ‖x i‖ * ‖y i‖ := by
              simp only [Finset.sum_add_distrib, Finset.mul_sum]
      linarith
    have hA_upper : ∀ v : Fin (n + 1) → ℂ, rowNormSq 1 (v ᵥ* A) ≤ (1 + η) ^ 2 * rowNormSq 1 v := fun v => by
      have hv_nn : 0 ≤ rowNormSq 1 v := rowNormSq_nonneg PosSemidef.one v
      have htri := hℓ2_tri ((v ∘ Fin.rev) ᵥ* U_gs) ((v ∘ Fin.rev) ᵥ* E_mat)
      rw [← hA_split v, hU_norm, hrev_norm] at htri
      have hE_rt : Real.sqrt (rowNormSq 1 ((v ∘ Fin.rev) ᵥ* E_mat)) ≤ η * Real.sqrt (rowNormSq 1 v) := by
        have h1 := Real.sqrt_le_sqrt ((hE_norm (v ∘ Fin.rev)).trans_eq (by rw [hrev_norm]))
        rwa [Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη_pos.le] at h1
      have hrt : Real.sqrt (rowNormSq 1 (v ᵥ* A)) ≤ (1 + η) * Real.sqrt (rowNormSq 1 v) := by linarith
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
      rwa [Real.sq_sqrt (rowNormSq_nonneg PosSemidef.one _), mul_pow, Real.sq_sqrt hv_nn] at hsq
    have hA_lower : ∀ v : Fin (n + 1) → ℂ, (1 - η) ^ 2 * rowNormSq 1 v ≤ rowNormSq 1 (v ᵥ* A) := fun v => by
      have hv_nn : 0 ≤ rowNormSq 1 v := rowNormSq_nonneg PosSemidef.one v
      have htri := hℓ2_tri (v ᵥ* A) (-((v ∘ Fin.rev) ᵥ* E_mat))
      have hsum : v ᵥ* A + -((v ∘ Fin.rev) ᵥ* E_mat) = (v ∘ Fin.rev) ᵥ* U_gs := by
        rw [hA_split v]; abel
      have hneg : rowNormSq 1 (-((v ∘ Fin.rev) ᵥ* E_mat)) = rowNormSq 1 ((v ∘ Fin.rev) ᵥ* E_mat) := by
        simp [rowNormSq_one]
      rw [hsum, hneg, hU_norm, hrev_norm] at htri
      have hE_rt : Real.sqrt (rowNormSq 1 ((v ∘ Fin.rev) ᵥ* E_mat)) ≤ η * Real.sqrt (rowNormSq 1 v) := by
        have h1 := Real.sqrt_le_sqrt ((hE_norm (v ∘ Fin.rev)).trans_eq (by rw [hrev_norm]))
        rwa [Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη_pos.le] at h1
      have hrt : (1 - η) * Real.sqrt (rowNormSq 1 v) ≤ Real.sqrt (rowNormSq 1 (v ᵥ* A)) := by linarith
      have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hrt 2
      rwa [mul_pow, Real.sq_sqrt hv_nn, Real.sq_sqrt (rowNormSq_nonneg PosSemidef.one _)] at hsq
    have hW_det : (W.map τ).det ≠ 0 := by
      have hU_det : U_E.det ≠ 0 := by
        have hup : U_E.BlockTriangular id := fun i j hji => by
          have hji' : j < i := hji
          exact hL_tri i.rev j.rev (by simp only [Fin.lt_def, Fin.val_rev] at hji' ⊢; omega)
        rw [Matrix.det_of_isUpperTriangular hup]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => hL_diag i.rev
      have hW_detE : W.det ≠ 0 := by
        dsimp only [W]
        rw [Matrix.det_mul]
        refine mul_ne_zero hU_det ?_
        have hmul : symPowMat n P * symPowMat n P⁻¹ = 1 := by
          rw [← symPowMat_mul, Matrix.mul_nonsing_inv P (by rw [hP]; exact isUnit_one), symPowMat_one]
        intro h0
        have h1 := congrArg Matrix.det hmul
        rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
        exact zero_ne_one h1
      change (τ.mapMatrix W).det ≠ 0
      rw [← RingHom.map_det τ W]
      exact (map_ne_zero_iff τ τ.injective).mpr hW_detE
    constructor
    · refine ⟨by linarith, fun v => ?_⟩
      rw [rowNormSq_conjTranspose_mul_self, Matrix.vecMul_vecMul]
      have h1 : ∑ j, ‖(v ᵥ* A) j‖ ^ 2 = rowNormSq 1 (v ᵥ* A) := (rowNormSq_one _).symm
      rw [h1]
      exact (hA_upper v).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith) hη_add 2) (rowNormSq_nonneg PosSemidef.one v))
    · refine ⟨by linarith, fun w => ?_⟩
      let v : Fin (n + 1) → ℂ := w ᵥ* (W.map τ)⁻¹
      have hvA : v ᵥ* A = w ᵥ* Q := by
        dsimp only [v, A]
        rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hW_det), Matrix.one_mul]
      have hlo : (1 - η) ^ 2 * rowNormSq 1 v ≤ rowNormSq (Q * Qᴴ) w := by
        have h1 := hA_lower v
        rw [hvA] at h1
        exact h1.trans_eq (by rw [rowNormSq_one, rowNormSq_conjTranspose_mul_self])
      have h1m_pos : 0 < (1 - η) ^ 2 := sq_pos_of_pos (by linarith)
      have hdiv : rowNormSq 1 v ≤ (1 - η)⁻¹ ^ 2 * rowNormSq (Q * Qᴴ) w := by
        rw [inv_pow, inv_mul_eq_div, le_div_iff₀' h1m_pos]
        exact hlo
      have hQQ_psd : (Q * Qᴴ).PosSemidef := by
        simpa using posSemidef_conjTranspose_mul_self Qᴴ
      exact hdiv.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hη_inv 2)
        (rowNormSq_nonneg hQQ_psd w))
  · -- Log-diagonal bound `|- Real.log ‖τ (U_E k k)‖ - symGSLogLen n (Real.log r) k| < ε`
    intro τ k r
    have hdiag_eq : - Real.log ‖L_GS τ k.rev k.rev‖ = symGSLogLen n (Real.log r) k := by
      have h := gsRec_diag_symPowMat n (P.map τ) L (hPσ τ) hL k.rev
      have hW_eq : (symPowMat n (P.map τ)).submatrix Fin.rev id * symQuotMetricMat n L = W_mat τ := by
        ext a b
        simp only [W_mat, B_flag, Q, Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsym := congrFun (congrFun (symPowMat_map τ n P) a.rev) j
        simpa [Matrix.map_apply] using congrArg (· * symQuotMetricMat n L j b) hsym.symm
      simpa only [L_GS, hW_eq, Fin.rev_rev] using h
    rw [← hdiag_eq]
    have hcl : ‖τ (U_E k k) - L_GS τ k.rev k.rev‖ < δ_log :=
      (hL_close τ k.rev k.rev).trans_le (min_le_right _ _)
    let x : ℝ := ‖L_GS τ k.rev k.rev‖
    let y : ℝ := ‖τ (U_E k k)‖
    have hx_pos : 0 < x := hLGS_pos τ k.rev
    have hx_ge : d_min ≤ x := hd_min_le τ k.rev
    have hdiff : |y - x| < x * min (1 / 2) (ε / 2) := by
      have h1 : |y - x| ≤ ‖τ (U_E k k) - L_GS τ k.rev k.rev‖ := abs_norm_sub_norm_le _ _
      have h2 : δ_log ≤ x * min (1 / 2) (ε / 2) :=
        mul_le_mul_of_nonneg_right hx_ge (le_min (by norm_num) (half_pos hε).le)
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hcl h2)
    have hratio : |y / x - 1| < min (1 / 2) (ε / 2) := by
      have h1 : y / x - 1 = (y - x) / x := by field_simp [hx_pos.ne']
      rw [h1, abs_div, abs_of_pos hx_pos, div_lt_iff₀ hx_pos, mul_comm]
      exact hdiff
    have hrat_pos : 1 / 2 < y / x := by
      have h1 := (abs_lt.mp (lt_of_lt_of_le hratio (min_le_left _ _))).1
      linarith
    have hy_pos : 0 < y := (div_pos_iff_of_pos_right hx_pos).mp (by linarith)
    have hlog_eq : - Real.log y - (- Real.log x) = - Real.log (y / x) := by
      rw [Real.log_div hy_pos.ne' hx_pos.ne']; ring
    rw [hlog_eq, abs_neg]
    -- Use `Real.log t ≤ t - 1` and `Real.log (1 / t) ≤ 1 / t - 1` for `t = y / x > 1/2`!
    have hupper : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have habs_lt : |y / x - 1| < ε / 2 := lt_of_lt_of_le hratio (min_le_right _ _)
    have hbounds := abs_lt.mp habs_lt
    rw [abs_lt]
    refine ⟨?_, by linarith⟩
    by_cases hge1 : 1 ≤ y / x
    · have hnn : 0 ≤ Real.log (y / x) := Real.log_nonneg hge1
      linarith
    · push Not at hge1
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < y / x))
      rw [Real.log_inv] at hinv
      have hpos_r : 0 < y / x := by linarith
      have hmul : ((y / x)⁻¹ - 1) * (y / x) = 1 - y / x := by field_simp [hpos_r.ne']
      have hnonneg : 0 ≤ (y / x)⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ hpos_r |>.mpr hge1.le)
      have h2 : (y / x)⁻¹ - 1 ≤ 2 * (1 - y / x) := by nlinarith
      linarith

end SymMetricAndFlagQuotients

/-! ## Section 4a · Block-Ordered Flag Matrices & Universal Refinement (`LevelTri`, `blockRefine`) -/

section BlockFlagCombinators

private lemma det_blockDiagonal'_fin {n : ℕ} {m' : Fin n → Type*}
    [∀ i, Fintype (m' i)] [∀ i, DecidableEq (m' i)] {R : Type*} [CommRing R]
    (A : (i : Fin n) → Matrix (m' i) (m' i) R) :
    (Matrix.blockDiagonal' A).det = ∏ i : Fin n, (A i).det := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    have : IsEmpty ((i : Fin 0) × m' i) := ⟨fun p => Fin.elim0 p.1⟩
    exact Matrix.det_isEmpty
  | succ n ih =>
    let e : ((i : Fin (n + 1)) × m' i) ≃ (m' 0 ⊕ ((i : Fin n) × m' i.succ)) :=
      { toFun := fun p =>
          Fin.cases (motive := fun k => m' k → m' 0 ⊕ ((i : Fin n) × m' i.succ))
            Sum.inl (fun j x => Sum.inr ⟨j, x⟩) p.1 p.2
        invFun := Sum.elim (fun x => ⟨0, x⟩) (fun q => ⟨q.1.succ, q.2⟩)
        left_inv := fun p => by
          rcases p with ⟨k, x⟩
          refine Fin.cases ?_ ?_ k x
          · intro x; rfl
          · intro j x; rfl
        right_inv := fun q => by
          rcases q with x | ⟨j, x⟩ <;> rfl }
    have hre : (Matrix.blockDiagonal' A).reindex e e =
        Matrix.fromBlocks (A 0) 0 0 (Matrix.blockDiagonal' fun i : Fin n => A i.succ) := by
      ext p q
      rcases p with x | ⟨i, x⟩ <;> rcases q with y | ⟨j, y⟩
      · simp [e, Matrix.reindex_apply, Matrix.blockDiagonal'_apply]
      · simp [e, Matrix.reindex_apply, Matrix.blockDiagonal'_apply, (Fin.succ_ne_zero j).symm]
      · simp [e, Matrix.reindex_apply, Matrix.blockDiagonal'_apply, Fin.succ_ne_zero i]
      · simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.coe_fn_symm_mk,
          Sum.elim_inr, Matrix.blockDiagonal'_apply, Matrix.fromBlocks_apply₂₂]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
          simp [hij, hne]
    have hdet : (Matrix.blockDiagonal' A).det =
        (Matrix.fromBlocks (A 0) 0 0 (Matrix.blockDiagonal' fun i : Fin n => A i.succ)).det := by
      rw [← hre, Matrix.det_reindex_self]
    rw [hdet, Matrix.det_fromBlocks_zero₂₁, ih (fun i => A i.succ), Fin.prod_univ_succ]

/-- Determinant of a dependent block-diagonal matrix `Matrix.blockDiagonal' M`. -/
lemma det_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o] {m' : o → Type*}
    [∀ i, Fintype (m' i)] [∀ i, DecidableEq (m' i)] {R : Type*} [CommRing R]
    (M : (i : o) → Matrix (m' i) (m' i) R) :
    (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  let eqO : o ≃ Fin (Fintype.card o) := Fintype.equivFin o
  let eSig : ((i : o) × m' i) ≃ ((k : Fin (Fintype.card o)) × m' (eqO.symm k)) :=
    { toFun := fun p => ⟨eqO p.1, cast (congrArg m' (eqO.symm_apply_apply p.1).symm) p.2⟩
      invFun := fun q => ⟨eqO.symm q.1, q.2⟩
      left_inv := fun p => by
        rcases p with ⟨i, x⟩
        refine Sigma.ext (eqO.symm_apply_apply i) ?_
        exact cast_heq _ _
      right_inv := fun q => by
        rcases q with ⟨k, x⟩
        refine Sigma.ext (eqO.apply_symm_apply k) ?_
        exact cast_heq _ _ }
  have hre : (Matrix.blockDiagonal' M).reindex eSig eSig =
      Matrix.blockDiagonal' (fun k : Fin (Fintype.card o) => M (eqO.symm k)) := by
    ext ⟨k₁, x₁⟩ ⟨k₂, x₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eSig, Equiv.coe_fn_symm_mk,
      Matrix.blockDiagonal'_apply]
    by_cases hk : k₁ = k₂
    · subst hk; simp
    · have hne : eqO.symm k₁ ≠ eqO.symm k₂ := fun h => hk (eqO.symm.injective h)
      simp [hk, hne]
  rw [← Matrix.det_reindex_self eSig, hre, det_blockDiagonal'_fin]
  exact Equiv.prod_comp eqO.symm (fun i => (M i).det)

/-- Block-lower-triangular level triangularization of a matrix `M : Matrix I J E` with output
block ordering `blk : J → α`, input basis rows `E_in : Matrix inAct I E`, output leading rows
`E_out : Matrix outAct J E` (assigned to blocks `outBlk : outAct → α`), and exact determinant `d`. -/
def LevelTri {E : Type*} [Field E] {I J α : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [LinearOrder α]
    (M : Matrix I J E) (blk : J → α)
    {inAct outAct : Type*} [Fintype inAct] [Fintype outAct]
    [DecidableEq inAct] [DecidableEq outAct]
    (outBlk : outAct → α)
    (E_in : Matrix inAct I E) (E_out : Matrix outAct J E) (d : E) : Prop :=
  ∃ (e : outAct ≃ inAct) (T : Matrix outAct inAct E) (T_inv : Matrix inAct outAct E),
    T * T_inv = 1 ∧ T_inv * T = 1 ∧
    (T.submatrix id e).det = d ∧
    (∀ (j : outAct) (col : J), outBlk j < blk col → (T * (E_in * M)) j col = 0) ∧
    (∀ (j : outAct) (col : J), outBlk j = blk col → (T * (E_in * M)) j col = E_out j col)

/-- Standard-basis row matrix selecting coordinates `i.1 : I` for `i : act`. -/
def stdRows {E : Type*} [Field E] {I act : Type*} [DecidableEq I] (f : act → I) :
    Matrix act I E :=
  Matrix.of fun i col => if f i = col then 1 else 0

/-- Change the input basis `E_in = C * E_in'` by an invertible square matrix `C : Matrix inAct inAct E`,
multiplying the level determinant `d` by `C.det` without changing `M` or `E_out`. -/
lemma LevelTri.changeInBasis {E : Type*} [Field E] {I J α : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [LinearOrder α]
    {M : Matrix I J E} {blk : J → α}
    {inAct outAct : Type*} [Fintype inAct] [Fintype outAct]
    [DecidableEq inAct] [DecidableEq outAct]
    {outBlk : outAct → α} {E_in E_in' : Matrix inAct I E} {E_out : Matrix outAct J E} {d : E}
    (C C_inv : Matrix inAct inAct E) (hCC : C * C_inv = 1) (hC'C : C_inv * C = 1)
    (hE : E_in = C * E_in')
    (h : LevelTri M blk outBlk E_in E_out d) :
    LevelTri M blk outBlk E_in' E_out (d * C.det) := by
  obtain ⟨e, T, T_inv, hTT, hTT', hdet, hup, hdiag⟩ := h
  refine ⟨e, T * C, C_inv * T_inv, ?_, ?_, ?_, ?_, ?_⟩
  · calc (T * C) * (C_inv * T_inv) = T * (C * C_inv) * T_inv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hCC, Matrix.mul_one, hTT]
  · calc (C_inv * T_inv) * (T * C) = C_inv * (T_inv * T) * C := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hTT', Matrix.mul_one, hC'C]
  · have hsub : (T * C).submatrix id e = (T.submatrix id e) * (C.reindex e.symm e.symm) := by
      ext a b
      simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.reindex_apply]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [hsub, Matrix.det_mul, Matrix.det_reindex_self, hdet]
  · intro j col hlt
    have hmul : (T * C) * (E_in' * M) = T * (E_in * M) := by
      rw [hE]; simp only [Matrix.mul_assoc]
    rw [hmul]; exact hup j col hlt
  · intro j col heq
    have hmul : (T * C) * (E_in' * M) = T * (E_in * M) := by
      rw [hE]; simp only [Matrix.mul_assoc]
    rw [hmul]; exact hdiag j col heq

/-- Change the output leading basis `E_out' = D * E_out` by a block-diagonal invertible matrix `D`
(acting within each block `outBlk j`), multiplying the level determinant `d` by `D.det`. -/
lemma LevelTri.changeOutBasis {E : Type*} [Field E] {I J α : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [LinearOrder α]
    {M : Matrix I J E} {blk : J → α}
    {inAct outAct : Type*} [Fintype inAct] [Fintype outAct]
    [DecidableEq inAct] [DecidableEq outAct]
    {outBlk : outAct → α} {E_in : Matrix inAct I E} {E_out E_out' : Matrix outAct J E} {d : E}
    (D D_inv : Matrix outAct outAct E) (hDD : D * D_inv = 1) (hD'D : D_inv * D = 1)
    (hD_blk : ∀ j₁ j₂ : outAct, outBlk j₁ ≠ outBlk j₂ → D j₁ j₂ = 0)
    (hE : E_out' = D * E_out)
    (h : LevelTri M blk outBlk E_in E_out d) :
    LevelTri M blk outBlk E_in E_out' (D.det * d) := by
  obtain ⟨e, T, T_inv, hTT, hTT', hdet, hup, hdiag⟩ := h
  refine ⟨e, D * T, T_inv * D_inv, ?_, ?_, ?_, ?_, ?_⟩
  · calc (D * T) * (T_inv * D_inv) = D * (T * T_inv) * D_inv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hTT, Matrix.mul_one, hDD]
  · calc (T_inv * D_inv) * (D * T) = T_inv * (D_inv * D) * T := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD'D, Matrix.mul_one, hTT']
  · have hsub : (D * T).submatrix id e = D * (T.submatrix id e) := by
      ext a b; simp [Matrix.mul_apply]
    rw [hsub, Matrix.det_mul, hdet]
  · intro j col hlt
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hjk : outBlk j = outBlk k
    · rw [hup k col (hjk ▸ hlt), mul_zero]
    · rw [hD_blk j k hjk, zero_mul]
  · intro j col heq
    rw [Matrix.mul_assoc, Matrix.mul_apply, hE, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hjk : outBlk j = outBlk k
    · rw [hdiag k col (hjk ▸ heq)]
    · rw [hD_blk j k hjk, zero_mul, zero_mul]

/-- Relabel blocks along an order-preserving function `φ : α → β` (preserving `<` and `=`). -/
lemma LevelTri.relabel {E : Type*} [Field E] {I J α β : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [LinearOrder α] [LinearOrder β]
    {M : Matrix I J E} {blk : J → α}
    {inAct outAct : Type*} [Fintype inAct] [Fintype outAct]
    [DecidableEq inAct] [DecidableEq outAct]
    {outBlk : outAct → α} {E_in : Matrix inAct I E} {E_out : Matrix outAct J E} {d : E}
    (φ : α → β) (hφ_lt : ∀ x y, φ x < φ y → x < y) (hφ_eq : ∀ x y, φ x = φ y → x = y)
    (h : LevelTri M blk outBlk E_in E_out d) :
    LevelTri M (φ ∘ blk) (φ ∘ outBlk) E_in E_out d := by
  obtain ⟨e, T, T_inv, hTT, hTT', hdet, hup, hdiag⟩ := h
  exact ⟨e, T, T_inv, hTT, hTT', hdet,
    fun j col hlt => hup j col (hφ_lt _ _ hlt),
    fun j col heq => hdiag j col (hφ_eq _ _ heq)⟩

/-- Reindex columns of `M` by a bijection `eJ : J ≃ J'` (and rows of `M` by `eI : I ≃ I'`). -/
lemma LevelTri.reindex {E : Type*} [Field E] {I I' J J' α : Type*}
    [Fintype I] [Fintype I'] [Fintype J] [Fintype J']
    [DecidableEq I] [DecidableEq I'] [DecidableEq J] [DecidableEq J'] [LinearOrder α]
    {M : Matrix I J E} {blk : J → α}
    {inAct outAct : Type*} [Fintype inAct] [Fintype outAct]
    [DecidableEq inAct] [DecidableEq outAct]
    {outBlk : outAct → α} {E_in : Matrix inAct I E} {E_out : Matrix outAct J E} {d : E}
    (eI : I ≃ I') (eJ : J ≃ J')
    (h : LevelTri M blk outBlk E_in E_out d) :
    LevelTri (M.reindex eI eJ) (blk ∘ eJ.symm) outBlk
      (E_in.submatrix id eI.symm) (E_out.submatrix id eJ.symm) d := by
  obtain ⟨e, T, T_inv, hTT, hTT', hdet, hup, hdiag⟩ := h
  have hprod : T * (E_in.submatrix id eI.symm * M.reindex eI eJ) =
      (T * (E_in * M)).submatrix id eJ.symm := by
    ext j col
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.reindex_apply, id_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact Equiv.sum_comp eI.symm (fun k => E_in i k * M k (eJ.symm col))
  refine ⟨e, T, T_inv, hTT, hTT', hdet, ?_, ?_⟩
  · intro j col hlt
    rw [hprod]; exact hup j (eJ.symm col) hlt
  · intro j col heq
    rw [hprod]; exact hdiag j (eJ.symm col) heq

/-- Reindex active sets `inAct ≃ inAct'` and `outAct ≃ outAct'` (preserving determinant `d`!). -/
lemma LevelTri.reindexAct {E : Type*} [Field E] {I J α : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [LinearOrder α]
    {M : Matrix I J E} {blk : J → α}
    {inAct inAct' outAct outAct' : Type*}
    [Fintype inAct] [Fintype inAct'] [Fintype outAct] [Fintype outAct']
    [DecidableEq inAct] [DecidableEq inAct'] [DecidableEq outAct] [DecidableEq outAct']
    {outBlk : outAct → α} {E_in : Matrix inAct I E} {E_out : Matrix outAct J E} {d : E}
    (eIn : inAct ≃ inAct') (eOut : outAct ≃ outAct')
    (h : LevelTri M blk outBlk E_in E_out d) :
    LevelTri M blk (outBlk ∘ eOut.symm)
      (E_in.submatrix eIn.symm id) (E_out.submatrix eOut.symm id) d := by
  obtain ⟨e, T, T_inv, hTT, hTT', hdet, hup, hdiag⟩ := h
  let e' : outAct' ≃ inAct' := eOut.symm.trans (e.trans eIn)
  let T' : Matrix outAct' inAct' E := T.reindex eOut eIn
  let T_inv' : Matrix inAct' outAct' E := T_inv.reindex eIn eOut
  have hprod : T' * (E_in.submatrix eIn.symm id * M) = (T * (E_in * M)).submatrix eOut.symm id := by
    ext j col
    simp only [T', Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp eIn.symm (fun i => T (eOut.symm j) i * (E_in * M) i col)
  refine ⟨e', T', T_inv', ?_, ?_, ?_, ?_, ?_⟩
  · ext a b
    simp only [T', T_inv', Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.one_apply]
    have h1 := Equiv.sum_comp eIn.symm (fun k => T (eOut.symm a) k * T_inv k (eOut.symm b))
    rw [h1]
    have h2 := congrFun (congrFun hTT (eOut.symm a)) (eOut.symm b)
    simpa [Matrix.mul_apply, Matrix.one_apply, eOut.symm.injective.eq_iff] using h2
  · ext a b
    simp only [T', T_inv', Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.one_apply]
    have h1 := Equiv.sum_comp eOut.symm (fun k => T_inv (eIn.symm a) k * T k (eIn.symm b))
    rw [h1]
    have h2 := congrFun (congrFun hTT' (eIn.symm a)) (eIn.symm b)
    simpa [Matrix.mul_apply, Matrix.one_apply, eIn.symm.injective.eq_iff] using h2
  · have hsub : T'.submatrix id e' = (T.submatrix id e).reindex eOut eOut := by
      ext a b; simp [T', e']
    rw [hsub, Matrix.det_reindex_self, hdet]
  · intro j col hlt; rw [hprod]; exact hup (eOut.symm j) col hlt
  · intro j col heq; rw [hprod]; exact hdiag (eOut.symm j) col heq

/-- Helper: assemble block-refinement matrix `M₂_all : Matrix I₂ (Σ a, J₂ a) E` from fiber
matrices `M₂ a : Matrix {c : I₂ // blk₁ c = a} (J₂ a) E`. -/
def blockRefineMat {E : Type*} [Field E] {I₂ α : Type*} [DecidableEq α]
    (blk₁ : I₂ → α) {J₂ : α → Type*}
    (M₂ : ∀ a : α, Matrix {c : I₂ // blk₁ c = a} (J₂ a) E) :
    Matrix I₂ ((a : α) × J₂ a) E :=
  Matrix.of fun c p => if h : blk₁ c = p.1 then M₂ p.1 ⟨c, h⟩ p.2 else 0

/-- Helper: inverse of `blockRefineMat` from fiber inverses `M₂_inv a`. -/
def blockRefineMatInv {E : Type*} [Field E] {I₂ α : Type*} [DecidableEq α]
    (blk₁ : I₂ → α) {J₂ : α → Type*}
    (M₂_inv : ∀ a : α, Matrix (J₂ a) {c : I₂ // blk₁ c = a} E) :
    Matrix ((a : α) × J₂ a) I₂ E :=
  Matrix.of fun p c => if h : blk₁ c = p.1 then M₂_inv p.1 p.2 ⟨c, h⟩ else 0

lemma blockRefineMat_mul_inv {E : Type*} [Field E] {I₂ α : Type*}
    [Fintype I₂] [DecidableEq I₂] [Fintype α] [DecidableEq α]
    (blk₁ : I₂ → α) {J₂ : α → Type*} [∀ a, Fintype (J₂ a)]
    (M₂ : ∀ a : α, Matrix {c : I₂ // blk₁ c = a} (J₂ a) E)
    (M₂_inv : ∀ a : α, Matrix (J₂ a) {c : I₂ // blk₁ c = a} E)
    (h : ∀ a, M₂ a * M₂_inv a = 1) :
    blockRefineMat blk₁ M₂ * blockRefineMatInv blk₁ M₂_inv = 1 := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, blockRefineMat, blockRefineMatInv, Matrix.of_apply,
    Fintype.sum_sigma, Matrix.one_apply]
  rw [Finset.sum_eq_single (blk₁ c₁)]
  · by_cases heq : blk₁ c₂ = blk₁ c₁
    · simp only [↓reduceDIte, heq]
      have h1 := congrFun (congrFun (h (blk₁ c₁)) ⟨c₁, rfl⟩) ⟨c₂, heq⟩
      simpa [Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff] using h1
    · have hne : c₁ ≠ c₂ := fun h' => heq (congrArg blk₁ h'.symm)
      simp [heq, hne]
  · intro a _ ha
    exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm ha]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma blockRefineMatInv_mul {E : Type*} [Field E] {I₂ α : Type*}
    [Fintype I₂] [DecidableEq I₂] [Fintype α] [DecidableEq α]
    (blk₁ : I₂ → α) {J₂ : α → Type*} [∀ a, Fintype (J₂ a)] [∀ a, DecidableEq (J₂ a)]
    (M₂ : ∀ a : α, Matrix {c : I₂ // blk₁ c = a} (J₂ a) E)
    (M₂_inv : ∀ a : α, Matrix (J₂ a) {c : I₂ // blk₁ c = a} E)
    (h : ∀ a, M₂_inv a * M₂ a = 1) :
    blockRefineMatInv blk₁ M₂_inv * blockRefineMat blk₁ M₂ = 1 := by
  ext ⟨a₁, j₁⟩ ⟨a₂, j₂⟩
  simp only [Matrix.mul_apply, blockRefineMat, blockRefineMatInv, Matrix.of_apply, Matrix.one_apply]
  by_cases ha : a₁ = a₂
  · subst ha
    have hsum : (∑ c : I₂, (if h1 : blk₁ c = a₁ then M₂_inv a₁ j₁ ⟨c, h1⟩ else 0) *
        (if h2 : blk₁ c = a₁ then M₂ a₁ ⟨c, h2⟩ j₂ else 0)) =
        ∑ c : {c : I₂ // blk₁ c = a₁}, M₂_inv a₁ j₁ c * M₂ a₁ c j₂ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : I₂ => blk₁ c = a₁)]
      have h0 : ∑ c ∈ Finset.univ.filter (fun c : I₂ => ¬ blk₁ c = a₁),
          (if h1 : blk₁ c = a₁ then M₂_inv a₁ j₁ ⟨c, h1⟩ else 0) *
          (if h2 : blk₁ c = a₁ then M₂ a₁ ⟨c, h2⟩ j₂ else 0) = 0 :=
        Finset.sum_eq_zero fun c hc => by simp [(Finset.mem_filter.mp hc).2]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun c _ => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
        (fun c hc => by simp [(Finset.mem_filter.mp hc).2])
    rw [hsum]
    have h1 := congrFun (congrFun (h a₁) j₁) j₂
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  · have hne : (⟨a₁, j₁⟩ : (a : α) × J₂ a) ≠ ⟨a₂, j₂⟩ := fun h' => ha (congrArg Sigma.fst h')
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : blk₁ c = a₁
    · simp [h1, ha]
    · simp [h1]

/-- Operator norm bound for `blockRefineMat`: uniform fiber bound `C₂` lifts to `OpNormLe 1 1 _ C₂`! -/
lemma blockRefineMat_opNormLe {E : Type*} [Field E] {I₂ α : Type*}
    [Fintype I₂] [DecidableEq I₂] [Fintype α] [DecidableEq α]
    (blk₁ : I₂ → α) {J₂ : α → Type*} [∀ a, Fintype (J₂ a)] [∀ a, DecidableEq (J₂ a)]
    (M₂ : ∀ a : α, Matrix {c : I₂ // blk₁ c = a} (J₂ a) E)
    (τ : E →+* ℂ) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (h : ∀ a, OpNormLe 1 1 ((M₂ a).map τ) C₂) :
    OpNormLe 1 1 ((blockRefineMat blk₁ M₂).map τ) C₂ := by
  refine ⟨hC₂, fun v => ?_⟩
  rw [rowNormSq_one, rowNormSq_one, Fintype.sum_sigma]
  have hfib : ∀ a : α,
      ∑ j : J₂ a, ‖(v ᵥ* (blockRefineMat blk₁ M₂).map τ) ⟨a, j⟩‖ ^ 2 ≤
        C₂ ^ 2 * ∑ c : {c : I₂ // blk₁ c = a}, ‖v c.1‖ ^ 2 := fun a => by
    let va : {c : I₂ // blk₁ c = a} → ℂ := fun c => v c.1
    have hvm : ∀ j : J₂ a,
        (v ᵥ* (blockRefineMat blk₁ M₂).map τ) ⟨a, j⟩ = (va ᵥ* (M₂ a).map τ) j := fun j => by
      simp only [vecMul, dotProduct, Matrix.map_apply, blockRefineMat, Matrix.of_apply, va]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : I₂ => blk₁ c = a)]
      have h0 : ∑ c ∈ Finset.univ.filter (fun c : I₂ => ¬ blk₁ c = a),
          v c * τ (if h : blk₁ c = a then M₂ a ⟨c, h⟩ j else 0) = 0 :=
        Finset.sum_eq_zero fun c hc => by simp [(Finset.mem_filter.mp hc).2]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun c _ => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
        (fun c hc => by simp [(Finset.mem_filter.mp hc).2])
    simp_rw [hvm]
    simpa only [rowNormSq_one, va] using (h a).2 va
  calc ∑ a : α, ∑ j : J₂ a, ‖(v ᵥ* (blockRefineMat blk₁ M₂).map τ) ⟨a, j⟩‖ ^ 2
      ≤ ∑ a : α, C₂ ^ 2 * ∑ c : {c : I₂ // blk₁ c = a}, ‖v c.1‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => hfib a
    _ = C₂ ^ 2 * ∑ a : α, ∑ c : {c : I₂ // blk₁ c = a}, ‖v c.1‖ ^ 2 := (Finset.mul_sum ..).symm
    _ = C₂ ^ 2 * ∑ c : I₂, ‖v c‖ ^ 2 := by
        congr 1
        let eFib : ((a : α) × {c : I₂ // blk₁ c = a}) ≃ I₂ :=
          { toFun := fun p => p.2.1
            invFun := fun c => ⟨blk₁ c, ⟨c, rfl⟩⟩
            left_inv := fun ⟨a, ⟨c, hc⟩⟩ => by subst hc; rfl
            right_inv := fun _ => rfl }
        have hsig : (∑ p : (a : α) × {c : I₂ // blk₁ c = a}, ‖v p.2.1‖ ^ 2) =
            ∑ a : α, ∑ c : {c : I₂ // blk₁ c = a}, ‖v c.1‖ ^ 2 :=
          Fintype.sum_sigma (fun p : (a : α) × {c : I₂ // blk₁ c = a} => ‖v p.2.1‖ ^ 2)
        rw [← hsig]
        exact Equiv.sum_comp eFib (fun c => ‖v c‖ ^ 2)

/-- **Universal Block-Refinement Theorem (`blockRefine`):**
Given `M₁ : Matrix I₁ I₂ E` triangularized into blocks `blk₁ : I₂ → α` with determinant `d₁`,
and for every block `a : α` a fiber matrix `M₂ a : Matrix {c // blk₁ c = a} (J₂ a) E`
triangularized into refined blocks `blk₂ a : J₂ a → β` with determinant `d₂ a`,
their composition `M₁ * blockRefineMat blk₁ M₂` is triangularized into lexicographic blocks
`Lex (α × β)` with exact determinant `(∏ a, d₂ a) * d₁`! -/
theorem LevelTri.blockRefine {E : Type*} [Field E] {I₁ I₂ α β : Type*}
    [Fintype I₁] [Fintype I₂] [Fintype α]
    [DecidableEq I₁] [DecidableEq I₂] [DecidableEq α]
    [LinearOrder α] [LinearOrder β]
    {M₁ : Matrix I₁ I₂ E} {blk₁ : I₂ → α}
    {inAct midAct : Type*} [Fintype inAct] [Fintype midAct]
    [DecidableEq inAct] [DecidableEq midAct]
    {midBlk : midAct → α} {E_in : Matrix inAct I₁ E} {E_mid : Matrix midAct I₂ E} {d₁ : E}
    (h₁ : LevelTri M₁ blk₁ midBlk E_in E_mid d₁)
    {J₂ : α → Type*} [∀ a, Fintype (J₂ a)] [∀ a, DecidableEq (J₂ a)]
    (M₂ : ∀ a : α, Matrix {c : I₂ // blk₁ c = a} (J₂ a) E)
    (blk₂ : ∀ a : α, J₂ a → β)
    {outAct₂ : α → Type*} [∀ a, Fintype (outAct₂ a)] [∀ a, DecidableEq (outAct₂ a)]
    (outBlk₂ : ∀ a : α, outAct₂ a → β)
    (E_out₂ : ∀ a : α, Matrix (outAct₂ a) (J₂ a) E)
    (d₂ : α → E)
    (h₂ : ∀ a : α,
      LevelTri (M₂ a) (blk₂ a) (outBlk₂ a)
        (Matrix.of fun (m : {m : midAct // midBlk m = a}) (c : {c : I₂ // blk₁ c = a}) =>
          E_mid m.1 c.1)
        (E_out₂ a) (d₂ a)) :
    LevelTri (M₁ * blockRefineMat blk₁ M₂)
      (fun p : (a : α) × J₂ a => toLex (p.1, blk₂ p.1 p.2))
      (fun q : (a : α) × outAct₂ a => toLex (q.1, outBlk₂ q.1 q.2))
      E_in
      (Matrix.of fun (q : (a : α) × outAct₂ a) (p : (a : α) × J₂ a) =>
        if h : q.1 = p.1 then E_out₂ q.1 q.2 (h ▸ p.2) else 0)
      ((∏ a : α, d₂ a) * d₁) := by
  obtain ⟨e₁, T₁, T₁_inv, hT₁, hT₁', hdet₁, hup₁, hdiag₁⟩ := h₁
  choose e₂ T₂ T₂_inv hT₂ hT₂' hdet₂ hup₂ hdiag₂ using h₂
  -- Fiber decomposition equivalence `midAct ≃ Σ a, {m : midAct // midBlk m = a}`
  let eMid : ((a : α) × {m : midAct // midBlk m = a}) ≃ midAct :=
    { toFun := fun p => p.2.1
      invFun := fun m => ⟨midBlk m, ⟨m, rfl⟩⟩
      left_inv := fun ⟨a, ⟨m, hm⟩⟩ => by subst hm; rfl
      right_inv := fun _ => rfl }
  let eSig : ((a : α) × outAct₂ a) ≃ ((a : α) × {m : midAct // midBlk m = a}) :=
    Equiv.sigmaCongrRight e₂
  let eTot : ((a : α) × outAct₂ a) ≃ inAct := (eSig.trans eMid).trans e₁
  let S₂ : Matrix ((a : α) × outAct₂ a) midAct E :=
    (Matrix.blockDiagonal' T₂).submatrix id eMid.symm
  let S₂_inv : Matrix midAct ((a : α) × outAct₂ a) E :=
    (Matrix.blockDiagonal' T₂_inv).submatrix eMid.symm id
  have hSS : S₂ * S₂_inv = 1 := by
    ext q₁ q₂
    simp only [S₂, S₂_inv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    rw [← Equiv.sum_comp eMid]
    have hmul : (Matrix.blockDiagonal' T₂ * Matrix.blockDiagonal' T₂_inv) q₁ q₂ = (1 : Matrix _ _ E) q₁ q₂ := by
      rw [← Matrix.blockDiagonal'_mul]
      simp_rw [hT₂]
      rw [show (fun k : α => (1 : Matrix (outAct₂ k) (outAct₂ k) E)) = 1 from rfl,
        Matrix.blockDiagonal'_one]
    simpa [Matrix.mul_apply] using hmul
  have hS'S : S₂_inv * S₂ = 1 := by
    ext m₁ m₂
    simp only [S₂, S₂_inv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    have hmul : (Matrix.blockDiagonal' T₂_inv * Matrix.blockDiagonal' T₂) (eMid.symm m₁) (eMid.symm m₂) =
        (1 : Matrix _ _ E) (eMid.symm m₁) (eMid.symm m₂) := by
      rw [← Matrix.blockDiagonal'_mul]
      simp_rw [hT₂']
      rw [show (fun k : α => (1 : Matrix {m : midAct // midBlk m = k} _ E)) = 1 from rfl,
        Matrix.blockDiagonal'_one]
    simpa [Matrix.mul_apply, Matrix.one_apply, eMid.symm.injective.eq_iff] using hmul
  let T : Matrix ((a : α) × outAct₂ a) inAct E := S₂ * T₁
  let T_inv : Matrix inAct ((a : α) × outAct₂ a) E := T₁_inv * S₂_inv
  refine ⟨eTot, T, T_inv, ?_, ?_, ?_, ?_, ?_⟩
  · calc (S₂ * T₁) * (T₁_inv * S₂_inv) = S₂ * (T₁ * T₁_inv) * S₂_inv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hT₁, Matrix.mul_one, hSS]
  · calc (T₁_inv * S₂_inv) * (S₂ * T₁) = T₁_inv * (S₂_inv * S₂) * T₁ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS'S, Matrix.mul_one, hT₁']
  · have hsub : T.submatrix id eTot =
        (Matrix.blockDiagonal' fun a => (T₂ a).submatrix id (e₂ a)) *
        ((T₁.submatrix id e₁).reindex (eSig.trans eMid).symm (eSig.trans eMid).symm) := by
      ext ⟨q1a, q1j⟩ ⟨q2a, q2j⟩
      simp only [T, S₂, eTot, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.reindex_apply, id_eq,
        Equiv.trans_apply]
      rw [← Equiv.sum_comp (eSig.trans eMid)]
      refine Finset.sum_congr rfl fun ⟨ra, rj⟩ _ => ?_
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, eSig, Equiv.sigmaCongrRight_apply,
        Matrix.blockDiagonal'_apply]
      by_cases hqr : q1a = ra
      · subst hqr; simp
      · simp [hqr]
    rw [hsub, Matrix.det_mul, det_blockDiagonal', Matrix.det_reindex_self, hdet₁]
    congr 1
    exact Finset.prod_congr rfl fun a _ => hdet₂ a
  · -- Upper block vanishing: `(a, outBlk₂ a j) < (a', blk₂ a' col')`
    intro ⟨a, j⟩ ⟨a', col'⟩ hlt
    let A : Matrix midAct I₂ E := T₁ * (E_in * M₁)
    have hS2_eq : ∀ (a₁ : α) (m : {m : midAct // midBlk m = a₁}),
        S₂ ⟨a, j⟩ (eMid ⟨a₁, m⟩) = if h : a = a₁ then T₂ a j (cast (by rw [h]) m) else 0 := by
      intro a₁ m
      dsimp only [S₂]
      rw [Matrix.submatrix_apply, id_eq, eMid.symm_apply_apply, Matrix.blockDiagonal'_apply]
    have hprod_entry : (T * (E_in * (M₁ * blockRefineMat blk₁ M₂))) ⟨a, j⟩ ⟨a', col'⟩ =
        ∑ m : {m : midAct // midBlk m = a},
          T₂ a j m * ∑ c : {c : I₂ // blk₁ c = a'},
            A m.1 c.1 * M₂ a' c col' := by
      have hassoc : T * (E_in * (M₁ * blockRefineMat blk₁ M₂)) =
          S₂ * (A * blockRefineMat blk₁ M₂) := by
        dsimp only [T, A]; simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_apply, ← Equiv.sum_comp eMid, Fintype.sum_sigma]
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [hS2_eq a m, dite_eq_left rfl, cast_eq]
        congr 1
        change (A * blockRefineMat blk₁ M₂) m.1 ⟨a', col'⟩ = _
        rw [Matrix.mul_apply]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : I₂ => blk₁ c = a')]
        have h0 : ∑ c ∈ Finset.univ.filter (fun c : I₂ => ¬ blk₁ c = a'),
            A m.1 c * blockRefineMat blk₁ M₂ c ⟨a', col'⟩ = 0 :=
          Finset.sum_eq_zero fun c hc => by
            simp [blockRefineMat, (Finset.mem_filter.mp hc).2]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun c _ => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
          (fun c hc => by simp [blockRefineMat, (Finset.mem_filter.mp hc).2])
      · intro a₁ _ ha₁
        exact Finset.sum_eq_zero fun m _ => by
          rw [hS2_eq a₁ m, dite_eq_right (Ne.symm ha₁), zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hprod_entry]
    simp only [Prod.Lex.lt_iff, ofLex_toLex] at hlt
    rcases hlt with ha_lt | ⟨rfl, hb_lt⟩
    · refine Finset.sum_eq_zero fun m _ => ?_
      have h0 : ∑ c : {c : I₂ // blk₁ c = a'}, A m.1 c.1 * M₂ a' c col' = 0 :=
        Finset.sum_eq_zero fun c _ => by
          rw [show A m.1 c.1 = 0 from hup₁ m.1 c.1 (by rw [m.2, c.2]; exact ha_lt), zero_mul]
      rw [h0, mul_zero]
    · have heq : (∑ m : {m : midAct // midBlk m = a},
          T₂ a j m * ∑ c : {c : I₂ // blk₁ c = a}, A m.1 c.1 * M₂ a c col') =
          (T₂ a * ((Matrix.of fun (m : {m : midAct // midBlk m = a}) (c : {c : I₂ // blk₁ c = a}) =>
            E_mid m.1 c.1) * M₂ a)) j col' := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Matrix.of_apply]
        rw [show A m.1 c.1 = E_mid m.1 c.1 from hdiag₁ m.1 c.1 (m.2.trans c.2.symm)]
      rw [heq]
      exact hup₂ a j col' hb_lt
  · -- Diagonal block equality: `(a, outBlk₂ a j) = (a', blk₂ a' col')`
    intro ⟨a, j⟩ ⟨a', col'⟩ heq_lex
    have hpair : a = a' ∧ outBlk₂ a j = blk₂ a' col' := by
      have h1 := congrArg ofLex heq_lex
      exact Prod.mk.inj h1
    rcases hpair with ⟨rfl, hb_eq⟩
    let A : Matrix midAct I₂ E := T₁ * (E_in * M₁)
    have hS2_eq : ∀ (a₁ : α) (m : {m : midAct // midBlk m = a₁}),
        S₂ ⟨a, j⟩ (eMid ⟨a₁, m⟩) = if h : a = a₁ then T₂ a j (cast (by rw [h]) m) else 0 := by
      intro a₁ m
      dsimp only [S₂]
      rw [Matrix.submatrix_apply, id_eq, eMid.symm_apply_apply, Matrix.blockDiagonal'_apply]
    have hprod_entry : (T * (E_in * (M₁ * blockRefineMat blk₁ M₂))) ⟨a, j⟩ ⟨a, col'⟩ =
        (T₂ a * ((Matrix.of fun (m : {m : midAct // midBlk m = a}) (c : {c : I₂ // blk₁ c = a}) =>
          E_mid m.1 c.1) * M₂ a)) j col' := by
      have hassoc : T * (E_in * (M₁ * blockRefineMat blk₁ M₂)) =
          S₂ * (A * blockRefineMat blk₁ M₂) := by
        dsimp only [T, A]; simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_apply, ← Equiv.sum_comp eMid, Fintype.sum_sigma]
      rw [Finset.sum_eq_single a]
      · rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hS2_eq a m, dite_eq_left rfl, cast_eq]
        congr 1
        change (A * blockRefineMat blk₁ M₂) m.1 ⟨a, col'⟩ = _
        rw [Matrix.mul_apply, Matrix.mul_apply]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : I₂ => blk₁ c = a)]
        have h0 : ∑ c ∈ Finset.univ.filter (fun c : I₂ => ¬ blk₁ c = a),
            A m.1 c * blockRefineMat blk₁ M₂ c ⟨a, col'⟩ = 0 :=
          Finset.sum_eq_zero fun c hc => by
            simp [blockRefineMat, (Finset.mem_filter.mp hc).2]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun c _ => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
          (fun c hc => by
            have hca : blk₁ c = a := (Finset.mem_filter.mp hc).2
            simp only [blockRefineMat, Matrix.of_apply, hca, ↓reduceDIte]
            rw [show A m.1 c = E_mid m.1 c from hdiag₁ m.1 c (m.2.trans hca.symm)])
      · intro a₁ _ ha₁
        exact Finset.sum_eq_zero fun m _ => by
          rw [hS2_eq a₁ m, dite_eq_right (Ne.symm ha₁), zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hprod_entry, hdiag₂ a j col' hb_eq]
    simp

/-- Parallel family of `LevelTri` matrices assembled via `Matrix.blockDiagonal'`, with ANY global
block ordering `blk : (Σ a, J a) → γ` that agrees with each fiber's `blk_a` within fiber `a`!
Notice distinct fibers have ZERO cross-interaction, so their relative block order can be chosen freely! -/
theorem LevelTri.ofParallel {E : Type*} [Field E] {o γ : Type*}
    [Fintype o] [DecidableEq o] [LinearOrder γ]
    {I J : o → Type*} [∀ a, Fintype (I a)] [∀ a, Fintype (J a)]
    [∀ a, DecidableEq (I a)] [∀ a, DecidableEq (J a)]
    (M : ∀ a : o, Matrix (I a) (J a) E)
    (blk : ((a : o) × J a) → γ)
    {inAct outAct : o → Type*}
    [∀ a, Fintype (inAct a)] [∀ a, Fintype (outAct a)]
    [∀ a, DecidableEq (inAct a)] [∀ a, DecidableEq (outAct a)]
    (outBlk : ∀ a : o, outAct a → γ)
    (E_in : ∀ a : o, Matrix (inAct a) (I a) E)
    (E_out : ∀ a : o, Matrix (outAct a) (J a) E)
    (d : o → E)
    (h : ∀ a : o, LevelTri (M a) (fun j => blk ⟨a, j⟩) (outBlk a) (E_in a) (E_out a) (d a)) :
    LevelTri (Matrix.blockDiagonal' M) blk (fun q => outBlk q.1 q.2)
      (Matrix.blockDiagonal' E_in) (Matrix.blockDiagonal' E_out) (∏ a : o, d a) := by
  choose e T T_inv hTT hTT' hdet hup hdiag using h
  refine ⟨Equiv.sigmaCongrRight e, Matrix.blockDiagonal' T, Matrix.blockDiagonal' T_inv,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.blockDiagonal'_mul]
    simp_rw [hTT]
    exact Matrix.blockDiagonal'_one
  · rw [← Matrix.blockDiagonal'_mul]
    simp_rw [hTT']
    exact Matrix.blockDiagonal'_one
  · have hsub : (Matrix.blockDiagonal' T).submatrix id (Equiv.sigmaCongrRight e) =
        Matrix.blockDiagonal' fun a => (T a).submatrix id (e a) := by
      ext ⟨a₁, j₁⟩ ⟨a₂, j₂⟩
      simp only [Matrix.submatrix_apply, id_eq, Equiv.sigmaCongrRight_apply,
        Matrix.blockDiagonal'_apply]
      by_cases ha : a₁ = a₂
      · subst ha; simp
      · simp [ha]
    rw [hsub, det_blockDiagonal']
    exact Finset.prod_congr rfl fun a _ => hdet a
  · intro ⟨a₁, j₁⟩ ⟨a₂, col₂⟩ hlt
    rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul, Matrix.blockDiagonal'_apply]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [↓reduceDIte, cast_eq]
      exact hup a₁ j₁ col₂ hlt
    · simp [ha]
  · intro ⟨a₁, j₁⟩ ⟨a₂, col₂⟩ heq
    rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul, Matrix.blockDiagonal'_apply,
      Matrix.blockDiagonal'_apply]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [↓reduceDIte, cast_eq]
      exact hdiag a₁ j₁ col₂ heq
    · simp [ha]

/-- Operator norm bound for `Matrix.blockDiagonal' M`: uniform fiber bound `C` lifts directly. -/
lemma blockDiagonal'_opNormLe {E : Type*} [Field E] {o : Type*} [Fintype o] [DecidableEq o]
    {I J : o → Type*} [∀ a, Fintype (I a)] [∀ a, Fintype (J a)]
    [∀ a, DecidableEq (I a)] [∀ a, DecidableEq (J a)]
    (M : ∀ a : o, Matrix (I a) (J a) E) (τ : E →+* ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a, OpNormLe 1 1 ((M a).map τ) C) :
    OpNormLe 1 1 ((Matrix.blockDiagonal' M).map τ) C := by
  refine ⟨hC, fun v => ?_⟩
  rw [rowNormSq_one, rowNormSq_one, Fintype.sum_sigma, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  let va : I a → ℂ := fun i => v ⟨a, i⟩
  have hvm : ∀ j : J a,
      (v ᵥ* (Matrix.blockDiagonal' M).map τ) ⟨a, j⟩ = (va ᵥ* (M a).map τ) j := fun j => by
    simp only [vecMul, dotProduct, Matrix.map_apply, Matrix.blockDiagonal'_apply, Fintype.sum_sigma, va]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [ha']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  simp_rw [hvm]
  simpa only [rowNormSq_one, va] using (h a).2 va

/-- Wrap ANY `ScalarFlagMatrix E G inProf outProf c` into `LevelTri` with `d = 1 ∨ d = -1`! -/
lemma LevelTri.ofScalarFlag {E G : Type} [Field E] {n c : ℕ}
    {inProf outProf : Fin n → Profile G} (F : ScalarFlagMatrix E G inProf outProf c)
    (g : G) (u l : ℝ) :
    ∃ d : E, (d = 1 ∨ d = -1) ∧
      LevelTri F.M (id : Fin n → Fin n) (Subtype.val : {j : Fin n // l ≤ outProf j g u} → Fin n)
        (stdRows (E := E) (Subtype.val : {i : Fin n // l ≤ inProf i g u} → Fin n))
        (stdRows (E := E) (Subtype.val : {j : Fin n // l ≤ outProf j g u} → Fin n)) d := by
  obtain ⟨e, T, T_inv, hTT, hTT', hdet, hup, hdiag⟩ := F.h_level g u l
  have hEM : stdRows (E := E) (Subtype.val : {i : Fin n // l ≤ inProf i g u} → Fin n) * F.M =
      Matrix.of fun i col => F.M i.1 col := by
    ext i col
    simp only [Matrix.mul_apply, stdRows, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine ⟨(T.submatrix id e).det, hdet, e, T, T_inv, hTT, hTT', rfl, ?_, ?_⟩
  · intro j col hlt
    rw [hEM]
    simpa [Matrix.mul_apply] using hup j col hlt
  · intro j col heq
    have hjc : col = j.1 := heq.symm
    subst hjc
    rw [hEM]
    simpa [stdRows, Matrix.mul_apply] using hdiag j

/-- Identity matrix satisfies `LevelTri` on any active subset with `d = 1`, provided each row of
`E_in` vanishes on strictly later blocks `blk col > outBlk j`. -/
lemma LevelTri.ofId {E : Type*} [Field E] {I α : Type*} [Fintype I] [DecidableEq I] [LinearOrder α]
    (blk : I → α) {act : Type*} [Fintype act] [DecidableEq act] (outBlk : act → α)
    (E_in : Matrix act I E) (hsup : ∀ j col, outBlk j < blk col → E_in j col = 0) :
    LevelTri (1 : Matrix I I E) blk outBlk E_in E_in 1 := by
  refine ⟨Equiv.refl _, 1, 1, Matrix.one_mul 1, Matrix.one_mul 1, by simp, ?_, ?_⟩
  · intro j col hlt
    rw [Matrix.mul_one, Matrix.one_mul]
    exact hsup j col hlt
  · intro j col _
    rw [Matrix.mul_one, Matrix.one_mul]

/-- Matrix representation of `sumComponentsEquiv E hm : (Fin n × Fin r → E) → ((Fin (n - 1) × Fin r) ⊕ Fin r → E)`:
keeps components `0 .. n-2` on the left (`inl`) and sums all `n` components into the right (`inr`). -/
def sumComponentsMat (E : Type*) [Field E] (n r : ℕ) :
    Matrix (Fin n × Fin r) ((Fin (n - 1) × Fin r) ⊕ Fin r) E :=
  Matrix.of fun p q =>
    match q with
    | Sum.inl (c', k') => if p.1.val = c'.val ∧ p.2 = k' then 1 else 0
    | Sum.inr k' => if p.2 = k' then 1 else 0

/-- Inverse of `sumComponentsMat E n r`. -/
def sumComponentsMatInv (E : Type*) [Field E] (n r : ℕ) :
    Matrix ((Fin (n - 1) × Fin r) ⊕ Fin r) (Fin n × Fin r) E :=
  Matrix.of fun q p =>
    match q with
    | Sum.inl (c', k') =>
      if p.2 = k' then
        if p.1.val = c'.val then 1
        else if p.1.val = n - 1 then -1
        else 0
      else 0
    | Sum.inr k' => if p.1.val = n - 1 ∧ p.2 = k' then 1 else 0

lemma sumComponentsMat_mul_inv (E : Type*) [Field E] {n r : ℕ} (hn : 0 < n) :
    sumComponentsMat E n r * sumComponentsMatInv E n r = 1 := by
  ext ⟨c₁, k₁⟩ ⟨c₂, k₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, sumComponentsMat, sumComponentsMatInv,
    Matrix.of_apply, Matrix.one_apply]
  have hright : (∑ k' : Fin r, (if k₁ = k' then (1 : E) else 0) *
      (if c₂.val = n - 1 ∧ k₂ = k' then 1 else 0)) =
      if c₂.val = n - 1 ∧ k₂ = k₁ then 1 else 0 := by
    rw [Finset.sum_eq_single k₁]
    · simp
    · intro k' _ hk'; simp [hk'.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hleft : (∑ p : Fin (n - 1) × Fin r,
      (if c₁.val = p.1.val ∧ k₁ = p.2 then (1 : E) else 0) *
      (if k₂ = p.2 then if c₂.val = p.1.val then 1 else if c₂.val = n - 1 then -1 else 0 else 0)) =
      if c₁.val < n - 1 then
        if k₂ = k₁ then if c₂.val = c₁.val then 1 else if c₂.val = n - 1 then -1 else 0 else 0
      else 0 := by
    by_cases hc1 : c₁.val < n - 1
    · rw [ite_eq_left hc1, Finset.sum_eq_single (⟨c₁.val, hc1⟩, k₁)]
      · simp
      · rintro ⟨c', k'⟩ _ hne
        have hnot : ¬ (c₁.val = c'.val ∧ k₁ = k') := fun ⟨h1, h2⟩ =>
          hne (Prod.ext (Fin.ext h1.symm) h2.symm)
        simp [hnot]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [ite_eq_right hc1]
      refine Finset.sum_eq_zero fun ⟨c', k'⟩ _ => ?_
      have hne : c₁.val ≠ c'.val := by have := c'.isLt; omega
      simp [hne]
  rw [hleft, hright]
  have hc1_lt := c₁.isLt; have hc2_lt := c₂.isLt
  by_cases hc1 : c₁.val < n - 1
  · simp only [hc1, ↓reduceIte]
    by_cases hk : k₂ = k₁
    · subst hk
      by_cases hc2 : c₂.val = c₁.val
      · have heq : c₁ = c₂ := Fin.ext hc2.symm
        subst heq
        have hne : c₁.val ≠ n - 1 := by omega
        simp [hne]
      · have hne : c₁ ≠ c₂ := fun h => hc2 (congrArg Fin.val h.symm)
        by_cases hlast : c₂.val = n - 1
        · have hne_last : n - 1 ≠ c₁.val := by omega
          simp [hlast, hne, hne_last]
        · simp [hc2, hlast, hne]
    · have hne : (c₁, k₁) ≠ (c₂, k₂) := fun h => hk (congrArg Prod.snd h).symm
      simp [hk, hne]
  · have hc1_last : c₁.val = n - 1 := by omega
    simp only [hc1, ↓reduceIte, zero_add]
    by_cases h2 : c₂.val = n - 1 ∧ k₂ = k₁
    · have heq : (c₁, k₁) = (c₂, k₂) := Prod.ext (Fin.ext (hc1_last.trans h2.1.symm)) h2.2.symm
      simp [h2, heq]
    · have hne : (c₁, k₁) ≠ (c₂, k₂) := fun h => h2 ⟨by rw [← congrArg (fun x => x.1.val) h, hc1_last],
        (congrArg Prod.snd h).symm⟩
      simp [h2, hne]

lemma sumComponentsMatInv_mul (E : Type*) [Field E] {n r : ℕ} (hn : 0 < n) :
    sumComponentsMatInv E n r * sumComponentsMat E n r = 1 := by
  ext q₁ q₂
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, sumComponentsMat, sumComponentsMatInv,
    Matrix.of_apply, Matrix.one_apply]
  rcases q₁ with ⟨c₁, k₁⟩ | k₁ <;> rcases q₂ with ⟨c₂, k₂⟩ | k₂
  · -- inl × inl
    have hsum_k : ∀ c : Fin n,
        (∑ k : Fin r,
          (if k = k₁ then if c.val = c₁.val then (1 : E) else if c.val = n - 1 then -1 else 0 else 0) *
          (if c.val = c₂.val ∧ k = k₂ then 1 else 0)) =
        if k₁ = k₂ ∧ c.val = c₂.val then
          if c.val = c₁.val then 1 else if c.val = n - 1 then -1 else 0
        else 0 := fun c => by
      rw [Finset.sum_eq_single k₁]
      · by_cases hk : k₁ = k₂ <;> by_cases hc : c.val = c₂.val <;> simp [hk, hc]
      · intro k _ hk; simp [hk]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp_rw [hsum_k]
    have hc2_lt : c₂.val < n := by have := c₂.isLt; omega
    have hc2_ne : c₂.val ≠ n - 1 := by have := c₂.isLt; omega
    rw [Finset.sum_eq_single (⟨c₂.val, hc2_lt⟩ : Fin n)]
    · by_cases hk : k₁ = k₂
      · subst hk
        by_cases hc : c₁ = c₂
        · subst hc; simp
        · have hcv : c₂.val ≠ c₁.val := fun h => hc (Fin.ext h.symm)
          simp [hc, hcv, hc2_ne]
      · simp [hk]
    · intro c _ hne
      have hcv : c.val ≠ c₂.val := fun h => hne (Fin.ext h)
      simp [hcv]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · -- inl × inr
    simp only [reduceCtorEq, ↓reduceIte]
    have hsum_k : ∀ c : Fin n,
        (∑ k : Fin r,
          (if k = k₁ then if c.val = c₁.val then (1 : E) else if c.val = n - 1 then -1 else 0 else 0) *
          (if k = k₂ then 1 else 0)) =
        if k₁ = k₂ then
          if c.val = c₁.val then 1 else if c.val = n - 1 then -1 else 0
        else 0 := fun c => by
      rw [Finset.sum_eq_single k₁]
      · by_cases hk : k₁ = k₂ <;> simp [hk]
      · intro k _ hk; simp [hk]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp_rw [hsum_k]
    by_cases hk : k₁ = k₂
    · simp only [hk, ↓reduceIte]
      let c1' : Fin n := ⟨c₁.val, by have := c₁.isLt; omega⟩
      let clast : Fin n := ⟨n - 1, by omega⟩
      have hne1 : c1' ≠ clast := fun h => by
        have h1 : c₁.val = n - 1 := congrArg Fin.val h
        have := c₁.isLt; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c1'),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne1.symm, Finset.mem_univ clast⟩)]
      have hrest : ∑ c ∈ (Finset.univ.erase c1').erase clast,
          (if c.val = c₁.val then (1 : E) else if c.val = n - 1 then -1 else 0) = 0 :=
        Finset.sum_eq_zero fun c hc => by
          have h1 : c ≠ clast := (Finset.mem_erase.mp hc).1
          have h2 : c ≠ c1' := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          have hv1 : c.val ≠ n - 1 := fun h => h1 (Fin.ext h)
          have hv2 : c.val ≠ c₁.val := fun h => h2 (Fin.ext h)
          simp [hv1, hv2]
      rw [hrest, add_zero]
      have hv_ne : clast.val ≠ c₁.val := fun h => hne1 (Fin.ext h.symm)
      simp [c1', clast, hv_ne]
    · simp [hk]
  · -- inr × inl
    simp only [reduceCtorEq, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : c.val = n - 1
    · have h2 : n - 1 ≠ c₂.val := by have := c₂.isLt; omega
      simp [h1, h2]
    · simp [h1]
  · -- inr × inr
    rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
    · rw [Finset.sum_eq_single k₁]
      · by_cases hk : k₁ = k₂ <;> simp [hk]
      · intro k _ hk; simp [hk]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro c _ hne
      have hcv : c.val ≠ n - 1 := fun h => hne (Fin.ext h)
      exact Finset.sum_eq_zero fun k _ => by simp [hcv]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Operator norm bound for `sumComponentsMat E n r`: `OpNormLe 1 1 _ (Real.sqrt (1 + n))`. -/
lemma sumComponentsMat_opNormLe (E : Type*) [Field E] {n r : ℕ} (hn : 0 < n) (τ : E →+* ℂ) :
    OpNormLe 1 1 ((sumComponentsMat E n r).map τ) (Real.sqrt (1 + (n : ℝ))) := by
  refine ⟨Real.sqrt_nonneg _, fun v => ?_⟩
  rw [rowNormSq_one, rowNormSq_one, Real.sq_sqrt (by positivity), Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hvm_l : ∀ (c' : Fin (n - 1)) (k' : Fin r),
      (v ᵥ* (sumComponentsMat E n r).map τ) (Sum.inl (c', k')) = v (⟨c'.val, by omega⟩, k') := by
    intro c' k'
    simp only [vecMul, dotProduct, Matrix.map_apply, sumComponentsMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (⟨c'.val, by omega⟩, k')]
    · simp
    · rintro ⟨c, k⟩ _ hne
      have hnot : ¬ (c.val = c'.val ∧ k = k') := fun ⟨h1, h2⟩ =>
        hne (Prod.ext (Fin.ext h1) h2)
      simp [hnot]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hvm_r : ∀ k' : Fin r,
      (v ᵥ* (sumComponentsMat E n r).map τ) (Sum.inr k') = ∑ c : Fin n, v (c, k') := by
    intro k'
    simp only [vecMul, dotProduct, Matrix.map_apply, sumComponentsMat, Matrix.of_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single k']
    · simp
    · intro k _ hk; simp [hk]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  simp_rw [hvm_l, hvm_r]
  have hleft : ∑ c' : Fin (n - 1), ∑ k' : Fin r, ‖v (⟨c'.val, by omega⟩, k')‖ ^ 2 ≤
      ∑ c : Fin n, ∑ k : Fin r, ‖v (c, k)‖ ^ 2 := by
    let emb : Fin (n - 1) → Fin n := fun c' => ⟨c'.val, by omega⟩
    have hinj : Set.InjOn emb ↑(Finset.univ : Finset (Fin (n - 1))) :=
      fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
    have hsum_img : ∑ c ∈ Finset.image emb Finset.univ, ∑ k' : Fin r, ‖v (c, k')‖ ^ 2 =
        ∑ c' : Fin (n - 1), ∑ k' : Fin r, ‖v (emb c', k')‖ ^ 2 :=
      Finset.sum_image hinj
    rw [← hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hright : ∑ k' : Fin r, ‖∑ c : Fin n, v (c, k')‖ ^ 2 ≤
      (n : ℝ) * ∑ c : Fin n, ∑ k : Fin r, ‖v (c, k)‖ ^ 2 := by
    rw [Finset.sum_comm (s := Finset.univ (α := Fin n)), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : ‖∑ c : Fin n, v (c, k)‖ ≤ ∑ c : Fin n, ‖v (c, k)‖ :=
      norm_sum_le Finset.univ (fun c : Fin n => v (c, k))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c : Fin n => ‖v (c, k)‖) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (hcs.trans_eq (mul_comm _ _))
  nlinarith

/-- `LevelTri` for `sumComponentsMat E n r`: when all active input rows live in a single component
`c₀ : Fin n` (with arbitrary basis matrix `B_act : Matrix act (Fin r) E`), `sumComponentsMat`
transfers them with exact determinant `1` to the merged output block `Sum.inr` (`blk = 1`),
leaving the kernel block `Sum.inl` (`blk = 0`) empty! -/
lemma sumComponentsMat_levelTri (E : Type*) [Field E] {n r : ℕ}
    {act : Type*} [Fintype act] [DecidableEq act]
    (c₀ : Fin n) (B_act : Matrix act (Fin r) E) :
    LevelTri (sumComponentsMat E n r)
      (Sum.elim (fun _ => (0 : ℤ)) (fun _ => (1 : ℤ)))
      (fun _ : act => (1 : ℤ))
      (Matrix.of fun (a : act) (p : Fin n × Fin r) => if p.1 = c₀ then B_act a p.2 else 0)
      (Matrix.of fun (a : act) (q : (Fin (n - 1) × Fin r) ⊕ Fin r) =>
        match q with | Sum.inl _ => 0 | Sum.inr k => B_act a k)
      1 := by
  refine ⟨Equiv.refl _, 1, 1, Matrix.one_mul 1, Matrix.one_mul 1, by simp, ?_, ?_⟩
  · intro a q hlt
    rcases q with ⟨c', k'⟩ | k'
    · exfalso; simp at hlt
    · exfalso; simp at hlt
  · intro a q heq
    rcases q with ⟨c', k'⟩ | k'
    · exfalso; simp at heq
    · rw [Matrix.one_mul, Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [sumComponentsMat, Matrix.of_apply]
      rw [Finset.sum_eq_single c₀]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single k']
        · simp
        · intro k _ hk; simp [hk]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro c _ hc; exact Finset.sum_eq_zero fun _ _ => by simp [hc]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot

end BlockFlagCombinators

/-! ## Section 4b · Symmetric Exchange Matrices (`symIncMat`, `symDecMat`, `componentExchangeMat`) -/

section SymmetricExchangeMatrices

/-- Any finite product of `±1` in a ring is `±1`. -/
lemma prod_pm_one {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, f i = 1 ∨ f i = -1) :
    (∏ i ∈ s, f i) = 1 ∨ (∏ i ∈ s, f i) = -1 := by
  induction s using Finset.induction with
  | empty => left; simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases hf a (Finset.mem_insert_self _ _) with h1 | h1 <;>
      rcases ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) with h2 | h2 <;>
      simp [h1, h2]

/-- Any product of two `±1` elements is `±1`. -/
lemma mul_pm_one {R : Type*} [CommRing R] {a b : R}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- Empty active sets trivially satisfy `LevelTri` with `d = 1`. -/
lemma LevelTri.ofEmpty {E : Type*} [Field E] {I J α : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [LinearOrder α]
    (M : Matrix I J E) (blk : J → α)
    {inAct outAct : Type*} [Fintype inAct] [Fintype outAct]
    [DecidableEq inAct] [DecidableEq outAct]
    (hin : IsEmpty inAct) (hout : IsEmpty outAct)
    (outBlk : outAct → α) (E_in : Matrix inAct I E) (E_out : Matrix outAct J E) :
    LevelTri M blk outBlk E_in E_out 1 := by
  refine ⟨Equiv.equivOfIsEmpty outAct inAct, 0, 0, ?_, ?_, ?_, ?_, ?_⟩
  · ext a; exact hout.elim a
  · ext a; exact hin.elim a
  · exact Matrix.det_isEmpty
  · intro j; exact hout.elim j
  · intro j; exact hout.elim j

/-- Explicit coordinate-wise clipped order profile on `Fin (2 * m + 1)` at mesh point `(up, down)`. -/
def pieceStepOrd (p : Piece) (m J up down : ℕ) (k : Fin (2 * m + 1)) : ℝ :=
  if h : k.val < m then p.below m J down ⟨m - (k.val + 1), by omega⟩
  else if h' : m < k.val then p.above m J up ⟨k.val - (m + 1), by omega⟩
  else p.center m

lemma pieceStepOrd_zero (p : Piece) (m J : ℕ) (k : Fin (2 * m + 1)) :
    pieceStepOrd p m J 0 0 k = p.center m := by
  unfold pieceStepOrd
  split_ifs <;> simp [Piece.below, Piece.above, Piece.ramp, Piece.width, clipMesh_zero] <;> positivity

lemma pieceStepOrd_plusIndex (p : Piece) (m J up down : ℕ) (x : Fin m) :
    pieceStepOrd p m J up down (plusIndex x) = p.above m J up x := by
  unfold pieceStepOrd plusIndex
  have h1 : ¬ m + (x.val + 1) < m := by omega
  have h2 : m < m + (x.val + 1) := by omega
  simp only [h1, ↓reduceDIte, h2]
  congr 1; exact Fin.ext (by dsimp only; omega)

lemma pieceStepOrd_minusIndex (p : Piece) (m J up down : ℕ) (x : Fin m) :
    pieceStepOrd p m J up down (minusIndex x) = p.below m J down x := by
  unfold pieceStepOrd minusIndex
  have h1 : m - (x.val + 1) < m := by omega
  simp only [h1, ↓reduceDIte]
  congr 1; exact Fin.ext (by dsimp only; omega)

lemma pieceStepOrd_middleIndex (p : Piece) (m J up down : ℕ) :
    pieceStepOrd p m J up down (middleIndex m) = p.center m := by
  unfold pieceStepOrd middleIndex; simp

lemma pieceStepOrd_finish (p : Piece) (m J : ℕ) (hJ : 1 ≤ J) (hab : p.a ≤ p.b)
    (k : Fin (2 * m + 1)) :
    pieceStepOrd p m J J J k = p.target k := by
  rcases index_cases k with rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [pieceStepOrd_middleIndex]; simp [Piece.target, middleIndex]
  · rw [pieceStepOrd_minusIndex, p.target_below J hJ hab x]
  · rw [pieceStepOrd_plusIndex, p.target_above J hJ hab x]

lemma pieceStepOrd_ge_of_le_sub_width (p : Piece) (m J up down : ℕ) {l : ℝ}
    (hl : l ≤ p.center m - p.width m J down) (k : Fin (2 * m + 1)) :
    l ≤ pieceStepOrd p m J up down k := by
  have hc : l ≤ p.center m := hl.trans (sub_le_self _ (p.width_nonneg m J down))
  rcases index_cases k with rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [pieceStepOrd_middleIndex]; exact hc
  · rw [pieceStepOrd_minusIndex]
    exact hl.trans (sub_le_sub_left (min_le_right _ _) _)
  · rw [pieceStepOrd_plusIndex]
    exact hc.trans (le_add_of_nonneg_right (p.ramp_nonneg m J up x))

lemma pieceStepOrd_lt_of_add_width_lt (p : Piece) (m J up down : ℕ) {l : ℝ}
    (hl : p.center m + p.width m J up < l) (k : Fin (2 * m + 1)) :
    pieceStepOrd p m J up down k < l := by
  have hc : p.center m < l := (le_add_of_nonneg_right (p.width_nonneg m J up)).trans_lt hl
  rcases index_cases k with rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [pieceStepOrd_middleIndex]; exact hc
  · rw [pieceStepOrd_minusIndex]
    exact (sub_le_self _ (p.ramp_nonneg m J down x)).trans_lt hc
  · rw [pieceStepOrd_plusIndex]
    exact (add_le_add_right (min_le_right _ _) _).trans_lt hl

lemma plusIndex_injective {m : ℕ} : Function.Injective (@plusIndex m) := fun a b h =>
  Fin.ext (by have := congrArg Fin.val h; simp only [plusIndex] at this; omega)

lemma minusIndex_injective {m : ℕ} : Function.Injective (@minusIndex m) := fun a b h =>
  Fin.ext (by have := congrArg Fin.val h; simp only [minusIndex] at this; have := a.isLt; have := b.isLt; omega)

/-- Matrix of `inject ((B c).trans (coordinates E m))` when `(B c).symm = (· ᵥ* S)`. -/
def incInjectMat {E : Type*} [Field E] {m : ℕ} (S : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E) :
    Matrix (Fin m) (Fin (2 * m + 1)) E :=
  Matrix.of fun x k => S (plusIndex x) k

/-- Matrix of `symIncreaseEquiv` on `Fin (2 * m + 1) ⊕ Fin m → Fin m ⊕ Fin (2 * m + 1)`. -/
def symIncMat {E : Type*} [Field E] {m : ℕ} (S : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E) :
    Matrix (Fin (2 * m + 1) ⊕ Fin m) (Fin m ⊕ Fin (2 * m + 1)) E :=
  Matrix.fromBlocks 0 1 1 (incInjectMat S)

/-- Inverse of `symIncMat S`. -/
def symIncMatInv {E : Type*} [Field E] {m : ℕ} (S : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E) :
    Matrix (Fin m ⊕ Fin (2 * m + 1)) (Fin (2 * m + 1) ⊕ Fin m) E :=
  Matrix.fromBlocks (-incInjectMat S) 1 1 0

lemma symIncMat_mul_inv {E : Type*} [Field E] {m : ℕ}
    (S : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E) :
    symIncMat S * symIncMatInv S = 1 := by
  unfold symIncMat symIncMatInv
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

lemma symIncMatInv_mul {E : Type*} [Field E] {m : ℕ}
    (S : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E) :
    symIncMatInv S * symIncMat S = 1 := by
  unfold symIncMat symIncMatInv
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

lemma incInjectMat_opNormLe {E : Type*} [Field E] {m : ℕ}
    {S : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E} {τ : E →+* ℂ} {C : ℝ}
    (hS : OpNormLe 1 1 (S.map τ) C) :
    OpNormLe 1 1 ((incInjectMat S).map τ) C := by
  refine ⟨hS.1, fun w => ?_⟩
  let wpad : Fin (2 * m + 1) → ℂ := fun k =>
    if h : m < k.val then w ⟨k.val - (m + 1), by omega⟩ else 0
  have hvm : w ᵥ* (incInjectMat S).map τ = wpad ᵥ* S.map τ := by
    ext j
    simp only [vecMul, dotProduct, Matrix.map_apply, incInjectMat, Matrix.of_apply, wpad]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (2 * m + 1) => m < k.val)]
    have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => ¬ m < k.val),
        (if h : m < k.val then w ⟨k.val - (m + 1), by omega⟩ else 0) * τ (S k j) = 0 :=
      Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun k hk => ⟨k.val - (m + 1), by have := k.isLt; have := (Finset.mem_filter.mp hk).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => Fin.ext (by
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (fun x _ => ⟨plusIndex x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [plusIndex]⟩,
        Fin.ext (by simp only [plusIndex]; omega)⟩)
      (fun k hk => by
        have hlt := (Finset.mem_filter.mp hk).2
        simp only [hlt, ↓reduceDIte]
        have hk_eq : plusIndex ⟨k.val - (m + 1), by have := k.isLt; omega⟩ = k :=
          Fin.ext (by dsimp only [plusIndex]; omega)
        rw [hk_eq])
  have hwpad_norm : rowNormSq 1 wpad = rowNormSq 1 w := by
    rw [rowNormSq_one, rowNormSq_one]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (2 * m + 1) => m < k.val)]
    have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => ¬ m < k.val), ‖wpad k‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk => by simp [wpad, (Finset.mem_filter.mp hk).2]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun k hk => ⟨k.val - (m + 1), by have := k.isLt; have := (Finset.mem_filter.mp hk).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => Fin.ext (by
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (fun x _ => ⟨plusIndex x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [plusIndex]⟩,
        Fin.ext (by simp only [plusIndex]; omega)⟩)
      (fun k hk => by simp [wpad, (Finset.mem_filter.mp hk).2])
  rw [hvm, ← hwpad_norm]
  exact hS.2 wpad

lemma symIncMat_opNormLe {E : Type*} [Field E] {m : ℕ}
    {S : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E} {τ : E →+* ℂ}
    (hS : OpNormLe 1 1 (S.map τ) 2) :
    OpNormLe 1 1 ((symIncMat S).map τ) 4 := by
  have hA := incInjectMat_opNormLe hS
  refine ⟨by norm_num, fun v => ?_⟩
  let v1 : Fin (2 * m + 1) → ℂ := v ∘ Sum.inl
  let v2 : Fin m → ℂ := v ∘ Sum.inr
  let w : Fin (2 * m + 1) → ℂ := v2 ᵥ* (incInjectMat S).map τ
  have hv_in : rowNormSq 1 v = rowNormSq 1 v1 + rowNormSq 1 v2 := by
    rw [rowNormSq_one, rowNormSq_one, rowNormSq_one, Fintype.sum_sum_type]; rfl
  have hvm_l : (v ᵥ* (symIncMat S).map τ) ∘ Sum.inl = v2 := by
    ext x
    simp [vecMul, dotProduct, Fintype.sum_sum_type, symIncMat, Matrix.one_apply, v2]
  have hvm_r : (v ᵥ* (symIncMat S).map τ) ∘ Sum.inr = v1 + w := by
    ext k
    simp [vecMul, dotProduct, Fintype.sum_sum_type, symIncMat, Matrix.one_apply, v1, v2, w]
  have hv_out : rowNormSq 1 (v ᵥ* (symIncMat S).map τ) = rowNormSq 1 v2 + rowNormSq 1 (v1 + w) := by
    rw [rowNormSq_one, Fintype.sum_sum_type]
    have h1 : ∑ x : Fin m, ‖(v ᵥ* (symIncMat S).map τ) (Sum.inl x)‖ ^ 2 = rowNormSq 1 v2 := by
      rw [rowNormSq_one]; exact Finset.sum_congr rfl fun x _ => congrArg (‖·‖ ^ 2) (congrFun hvm_l x)
    have h2 : ∑ k : Fin (2 * m + 1), ‖(v ᵥ* (symIncMat S).map τ) (Sum.inr k)‖ ^ 2 = rowNormSq 1 (v1 + w) := by
      rw [rowNormSq_one]; exact Finset.sum_congr rfl fun k _ => congrArg (‖·‖ ^ 2) (congrFun hvm_r k)
    rw [h1, h2]
  have hadd : rowNormSq 1 (v1 + w) ≤ 2 * rowNormSq 1 v1 + 2 * rowNormSq 1 w := by
    simp only [rowNormSq_one, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (v1 k) (w k)) 2
    nlinarith [sq_nonneg (‖v1 k‖ - ‖w k‖)]
  have hw_le : rowNormSq 1 w ≤ 4 * rowNormSq 1 v2 :=
    (hA.2 v2).trans_eq (by ring)
  have hv1_nn : 0 ≤ rowNormSq 1 v1 := rowNormSq_nonneg PosSemidef.one v1
  have hv2_nn : 0 ≤ rowNormSq 1 v2 := rowNormSq_nonneg PosSemidef.one v2
  rw [hv_out, hv_in]
  nlinarith

/-- Matrix of `project (flip ((B c).trans (coordinates E m)))` when `B c = (· ᵥ* S_inv)`. -/
def decProjMat {E : Type*} [Field E] {m : ℕ} (S_inv : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E) :
    Matrix (Fin (2 * m + 1)) (Fin m) E :=
  Matrix.of fun k x => S_inv k (minusIndex x)

/-- Matrix of `symDecreaseEquiv` on `Fin (2 * m + 1) ⊕ Fin m → Fin (2 * m + 1) ⊕ Fin m`. -/
def symDecMat {E : Type*} [Field E] {m : ℕ} (S_inv : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E) :
    Matrix (Fin (2 * m + 1) ⊕ Fin m) (Fin (2 * m + 1) ⊕ Fin m) E :=
  Matrix.fromBlocks 1 (-decProjMat S_inv) 0 1

/-- Inverse of `symDecMat S_inv`. -/
def symDecMatInv {E : Type*} [Field E] {m : ℕ} (S_inv : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E) :
    Matrix (Fin (2 * m + 1) ⊕ Fin m) (Fin (2 * m + 1) ⊕ Fin m) E :=
  Matrix.fromBlocks 1 (decProjMat S_inv) 0 1

lemma symDecMat_mul_inv {E : Type*} [Field E] {m : ℕ}
    (S_inv : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E) :
    symDecMat S_inv * symDecMatInv S_inv = 1 := by
  unfold symDecMat symDecMatInv
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

lemma symDecMatInv_mul {E : Type*} [Field E] {m : ℕ}
    (S_inv : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E) :
    symDecMatInv S_inv * symDecMat S_inv = 1 := by
  unfold symDecMat symDecMatInv
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

lemma decProjMat_opNormLe {E : Type*} [Field E] {m : ℕ}
    {S_inv : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E} {τ : E →+* ℂ} {C : ℝ}
    (hS : OpNormLe 1 1 (S_inv.map τ) C) :
    OpNormLe 1 1 ((decProjMat S_inv).map τ) C := by
  refine ⟨hS.1, fun v => ?_⟩
  rw [rowNormSq_one]
  have hvm : ∀ x : Fin m, (v ᵥ* (decProjMat S_inv).map τ) x = (v ᵥ* S_inv.map τ) (minusIndex x) :=
    fun x => by simp [vecMul, dotProduct, decProjMat]
  simp_rw [hvm]
  have hinj : Set.InjOn (@minusIndex m) ↑(Finset.univ : Finset (Fin m)) :=
    fun a _ b _ h => minusIndex_injective h
  have hsum_img : ∑ k ∈ Finset.image (@minusIndex m) Finset.univ, ‖(v ᵥ* S_inv.map τ) k‖ ^ 2 =
      ∑ x : Fin m, ‖(v ᵥ* S_inv.map τ) (minusIndex x)‖ ^ 2 :=
    Finset.sum_image hinj
  rw [← hsum_img]
  have hle : ∑ k ∈ Finset.image (@minusIndex m) Finset.univ, ‖(v ᵥ* S_inv.map τ) k‖ ^ 2 ≤
      rowNormSq 1 (v ᵥ* S_inv.map τ) := by
    rw [rowNormSq_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  exact hle.trans (hS.2 v)

lemma symDecMat_opNormLe {E : Type*} [Field E] {m : ℕ}
    {S_inv : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E} {τ : E →+* ℂ}
    (hS : OpNormLe 1 1 (S_inv.map τ) 2) :
    OpNormLe 1 1 ((symDecMat S_inv).map τ) 4 := by
  have hA := decProjMat_opNormLe hS
  refine ⟨by norm_num, fun v => ?_⟩
  let v1 : Fin (2 * m + 1) → ℂ := v ∘ Sum.inl
  let v2 : Fin m → ℂ := v ∘ Sum.inr
  let w : Fin m → ℂ := v1 ᵥ* (decProjMat S_inv).map τ
  have hv_in : rowNormSq 1 v = rowNormSq 1 v1 + rowNormSq 1 v2 := by
    rw [rowNormSq_one, rowNormSq_one, rowNormSq_one, Fintype.sum_sum_type]; rfl
  have hvm_l : (v ᵥ* (symDecMat S_inv).map τ) ∘ Sum.inl = v1 := by
    ext k
    simp [vecMul, dotProduct, Fintype.sum_sum_type, symDecMat, Matrix.one_apply, v1]
  have hvm_r : (v ᵥ* (symDecMat S_inv).map τ) ∘ Sum.inr = v2 - w := by
    ext x
    simp [vecMul, dotProduct, Fintype.sum_sum_type, symDecMat, Matrix.one_apply, v1, v2, w]
    ring
  have hv_out : rowNormSq 1 (v ᵥ* (symDecMat S_inv).map τ) = rowNormSq 1 v1 + rowNormSq 1 (v2 - w) := by
    rw [rowNormSq_one, Fintype.sum_sum_type]
    have h1 : ∑ k : Fin (2 * m + 1), ‖(v ᵥ* (symDecMat S_inv).map τ) (Sum.inl k)‖ ^ 2 = rowNormSq 1 v1 := by
      rw [rowNormSq_one]; exact Finset.sum_congr rfl fun k _ => congrArg (‖·‖ ^ 2) (congrFun hvm_l k)
    have h2 : ∑ x : Fin m, ‖(v ᵥ* (symDecMat S_inv).map τ) (Sum.inr x)‖ ^ 2 = rowNormSq 1 (v2 - w) := by
      rw [rowNormSq_one]; exact Finset.sum_congr rfl fun x _ => congrArg (‖·‖ ^ 2) (congrFun hvm_r x)
    rw [h1, h2]
  have hsub : rowNormSq 1 (v2 - w) ≤ 2 * rowNormSq 1 v2 + 2 * rowNormSq 1 w := by
    simp only [rowNormSq_one, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (v2 x) (w x)) 2
    nlinarith [sq_nonneg (‖v2 x‖ - ‖w x‖)]
  have hw_le : rowNormSq 1 w ≤ 4 * rowNormSq 1 v1 :=
    (hA.2 v1).trans_eq (by ring)
  have hv1_nn : 0 ≤ rowNormSq 1 v1 := rowNormSq_nonneg PosSemidef.one v1
  have hv2_nn : 0 ≤ rowNormSq 1 v2 := rowNormSq_nonneg PosSemidef.one v2
  rw [hv_out, hv_in]
  nlinarith

/-- Single-step `LevelTri` for `symIncMat (S_cls c)` with exact determinant `1`! -/
theorem symIncMat_levelTri {E : Type*} [Field E] {F : CyclotomicFieldData} {N m J : ℕ}
    {Cls : Type} [DecidableEq Cls]
    (t a b : Fin N → ℕ) (cls : F.G × Fin N → Cls) (C : Finset F.G)
    (S_cls S_inv : Cls → Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E)
    (hS_inv_mul : ∀ c, S_inv c * S_cls c = 1)
    (j : ℕ) (c : Cls) (s : F.G × Fin N) (up : ℕ)
    (hup : a s.2 ≠ 0 ∧ cls s = c → up = j) (l : ℝ) :
    let p := data t a b C s
    let inSym := {k : Fin (2 * m + 1) // l ≤ pieceStepOrd p m J up j k}
    let outSym := {k : Fin (2 * m + 1) // l ≤ pieceStepOrd p m J (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else up) j k}
    let inAux := {x : Fin m // l ≤ exchPieceVal F t a b cls m J C c false x (j + 1) j s}
    let outAux := {x : Fin m // l ≤ exchPieceVal F t a b cls m J C c false x j j s}
    let E_in : Matrix (inSym ⊕ inAux) (Fin (2 * m + 1) ⊕ Fin m) E :=
      Matrix.fromBlocks (Matrix.of fun k col => S_cls (cls s) k.1 col) 0 0 (stdRows Subtype.val)
    let E_out : Matrix (outAux ⊕ outSym) (Fin m ⊕ Fin (2 * m + 1)) E :=
      Matrix.fromBlocks (stdRows Subtype.val) 0 0 (Matrix.of fun k col => S_cls (cls s) k.1 col)
    LevelTri (symIncMat (S_cls c))
      (Sum.elim (fun _ => (0 : ℤ)) (fun _ => (1 : ℤ)))
      (Sum.elim (fun _ => (0 : ℤ)) (fun _ => (1 : ℤ)))
      E_in E_out 1 := by
  intro p inSym outSym inAux outAux E_in E_out
  -- Compute `E_in * symIncMat (S_cls c)` explicitly!
  have hEM : E_in * symIncMat (S_cls c) =
      Matrix.fromBlocks (0 : Matrix inSym (Fin m) E)
        (Matrix.of fun k col => S_cls (cls s) k.1 col)
        (stdRows Subtype.val)
        (Matrix.of fun x col => S_cls c (plusIndex x.1) col) := by
    dsimp only [E_in, symIncMat]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add]
    congr 1
    ext x col
    simp [stdRows, incInjectMat, Matrix.mul_apply]
  by_cases hc : a s.2 ≠ 0 ∧ cls s = c
  · -- Case 1: in-class (`cls s = c`, `up = j`)
    have hup_eq : up = j := hup hc
    have hcs : cls s = c := hc.2
    have hinAux_iff : ∀ x : Fin m,
        exchPieceVal F t a b cls m J C c false x (j + 1) j s = p.above m J (j + 1) x := fun x => by
      have h := congrFun (order_formula t a b cls J C c s false (j + 1) j) x
      simpa [p, hc] using h
    have houtAux_iff : ∀ x : Fin m,
        exchPieceVal F t a b cls m J C c false x j j s = p.above m J j x := fun x => by
      have h := congrFun (order_formula t a b cls J C c s false j j) x
      simpa [p, hc] using h
    have hmono : ∀ x : Fin m, p.above m J j x ≤ p.above m J (j + 1) x := fun x =>
      add_le_add_right (p.ramp_mono m J j x) _
    -- Build explicit bijection `e : outAux ⊕ outSym ≃ inSym ⊕ inAux`
    have hout_diff : ∀ (k : Fin (2 * m + 1)),
        l ≤ pieceStepOrd p m J (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else up) j k →
        ¬ l ≤ pieceStepOrd p m J up j k →
        ∃ (hgt : m < k.val),
          l ≤ exchPieceVal F t a b cls m J C c false ⟨k.val - (m + 1), by have := k.isLt; omega⟩ (j + 1) j s ∧
          ¬ l ≤ exchPieceVal F t a b cls m J C c false ⟨k.val - (m + 1), by have := k.isLt; omega⟩ j j s := by
      intro k hk hnot
      rw [ite_eq_left hc] at hk
      rw [hup_eq] at hnot
      unfold pieceStepOrd at hk hnot
      by_cases h1 : k.val < m
      · simp only [h1, ↓reduceDIte] at hk hnot; exact absurd hk hnot
      · by_cases h2 : m < k.val
        · simp only [h1, h2, ↓reduceDIte] at hk hnot
          refine ⟨h2, ?_, ?_⟩
          · rw [hinAux_iff]; exact hk
          · rw [houtAux_iff]; exact hnot
        · simp only [h1, h2, ↓reduceDIte] at hk hnot; exact absurd hk hnot
    let e : (outAux ⊕ outSym) ≃ (inSym ⊕ inAux) :=
      { toFun := fun q => match q with
          | Sum.inl x =>
            Sum.inr ⟨x.1, by rw [hinAux_iff]; exact (houtAux_iff x.1 ▸ x.2).trans (hmono x.1)⟩
          | Sum.inr k =>
            if hk : l ≤ pieceStepOrd p m J up j k.1 then Sum.inl ⟨k.1, hk⟩
            else
              have hd := hout_diff k.1 k.2 hk
              Sum.inr ⟨⟨k.1.val - (m + 1), by have := k.1.isLt; have := hd.1; omega⟩, hd.2.1⟩
        invFun := fun q => match q with
          | Sum.inl k =>
            Sum.inr ⟨k.1, by
              rw [ite_eq_left hc]
              set kv : Fin (2 * m + 1) := k.1
              have hk : l ≤ pieceStepOrd p m J up j kv := k.2
              rw [hup_eq] at hk
              change l ≤ pieceStepOrd p m J (j + 1) j kv
              unfold pieceStepOrd at hk ⊢
              by_cases h1 : kv.val < m
              · simpa only [h1, ↓reduceDIte] using hk
              · by_cases h2 : m < kv.val
                · simp only [h1, h2, ↓reduceDIte] at hk ⊢; exact hk.trans (hmono _)
                · simpa only [h1, h2, ↓reduceDIte] using hk⟩
          | Sum.inr x =>
            if hx : l ≤ exchPieceVal F t a b cls m J C c false x.1 j j s then
              Sum.inl ⟨x.1, hx⟩
            else
              Sum.inr ⟨plusIndex x.1, by
                rw [ite_eq_left hc, pieceStepOrd_plusIndex, ← hinAux_iff]
                exact x.2⟩
        left_inv := fun q => by
          rcases q with x | k
          · dsimp only
            rw [dite_eq_left x.2]
          · dsimp only
            by_cases hk : l ≤ pieceStepOrd p m J up j k.1
            · simp [hk]
            · simp only [hk, ↓reduceDIte]
              have hd := hout_diff k.1 k.2 hk
              rw [dite_eq_right hd.2.2]
              congr 1; apply Subtype.ext; apply Fin.ext
              simp only [plusIndex]; have := hd.1; omega
        right_inv := fun q => by
          rcases q with k | x
          · simp [k.2]
          · dsimp only
            by_cases hx : l ≤ exchPieceVal F t a b cls m J C c false x.1 j j s
            · simp [hx]
            · simp only [hx, ↓reduceDIte]
              have hnot : ¬ l ≤ pieceStepOrd p m J up j (plusIndex x.1) := by
                rw [hup_eq, pieceStepOrd_plusIndex, ← houtAux_iff]; exact hx
              rw [dite_eq_right hnot]
              congr 1; apply Subtype.ext; apply Fin.ext
              simp only [plusIndex]; omega }
    -- Define `T.submatrix id e = fromBlocks 1 (-B) 0 1` where `B x k = if k.1 = plusIndex x.1 then 1 else 0`!
    let B : Matrix outAux outSym E := Matrix.of fun x k => if k.1 = plusIndex x.1 then 1 else 0
    let U : Matrix (outAux ⊕ outSym) (outAux ⊕ outSym) E := Matrix.fromBlocks 1 (-B) 0 1
    let U_inv : Matrix (outAux ⊕ outSym) (outAux ⊕ outSym) E := Matrix.fromBlocks 1 B 0 1
    let T : Matrix (outAux ⊕ outSym) (inSym ⊕ inAux) E := U.submatrix id e.symm
    let T_inv : Matrix (inSym ⊕ inAux) (outAux ⊕ outSym) E := U_inv.submatrix e.symm id
    have hUU : U * U_inv = 1 := by
      dsimp only [U, U_inv]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
    have hU'U : U_inv * U = 1 := by
      dsimp only [U, U_inv]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
    refine ⟨e, T, T_inv, ?_, ?_, ?_, ?_, ?_⟩
    · ext a b
      simp only [T, T_inv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      rw [← Equiv.sum_comp e]
      simpa [Matrix.mul_apply] using congrFun (congrFun hUU a) b
    · ext a b
      simp only [T, T_inv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using
        congrFun (congrFun hU'U (e.symm a)) (e.symm b)
    · have hsub : T.submatrix id e = U := by ext a b; simp [T]
      rw [hsub]
      dsimp only [U]
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
    · -- Upper block vanishing: `outAux` row (`0`) vs `Sum.inr col` column (`1`)
      intro q col hlt
      rcases q with x | k
      · rcases col with y | col
        · exfalso; simp at hlt
        · rw [hEM, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type]
          have hT_l : ∀ x' : outAux, T (Sum.inl x) (e (Sum.inl x')) = if x = x' then 1 else 0 := fun x' => by
            simp [T, U, Matrix.one_apply]
          have hT_r : ∀ k' : outSym, T (Sum.inl x) (e (Sum.inr k')) = if k'.1 = plusIndex x.1 then -1 else 0 := fun k' => by
            by_cases h : k'.1 = plusIndex x.1 <;> simp [T, U, B, h]
          have hsum1 : ∑ x' : outAux, T (Sum.inl x) (e (Sum.inl x')) *
              (Matrix.fromBlocks (0 : Matrix inSym (Fin m) E)
                (Matrix.of fun k col => S_cls (cls s) k.1 col)
                (stdRows Subtype.val)
                (Matrix.of fun x col => S_cls c (plusIndex x.1) col)) (e (Sum.inl x')) (Sum.inr col) =
              S_cls c (plusIndex x.1) col := by
            simp_rw [hT_l]
            rw [Finset.sum_eq_single x]
            · simp [e]
            · intro x' _ hx'; simp [hx'.symm]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          have hkx_old : l ≤ pieceStepOrd p m J up j (plusIndex x.1) := by
            rw [hup_eq, pieceStepOrd_plusIndex, ← houtAux_iff]; exact x.2
          have hkx_new : l ≤ pieceStepOrd p m J (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else up) j (plusIndex x.1) := by
            rw [ite_eq_left hc, pieceStepOrd_plusIndex]
            exact (houtAux_iff x.1 ▸ x.2).trans (hmono x.1)
          let kx : outSym := ⟨plusIndex x.1, hkx_new⟩
          have hsum2 : ∑ k' : outSym, T (Sum.inl x) (e (Sum.inr k')) *
              (Matrix.fromBlocks (0 : Matrix inSym (Fin m) E)
                (Matrix.of fun k col => S_cls (cls s) k.1 col)
                (stdRows Subtype.val)
                (Matrix.of fun x col => S_cls c (plusIndex x.1) col)) (e (Sum.inr k')) (Sum.inr col) =
              - S_cls c (plusIndex x.1) col := by
            simp_rw [hT_r]
            rw [Finset.sum_eq_single kx]
            · have hekx : e (Sum.inr kx) = Sum.inl ⟨plusIndex x.1, hkx_old⟩ := by
                simp [e, kx, hkx_old]
              rw [hekx]
              have hS_eq : S_cls (cls s) (plusIndex x.1) col = S_cls c (plusIndex x.1) col := by rw [hcs]
              simp [kx, hS_eq]
            · intro k' _ hk'
              have hne : k'.1 ≠ plusIndex x.1 := fun h => hk' (Subtype.ext h)
              simp [hne]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [hsum1, hsum2, add_neg_cancel]
      · rcases col with y | col <;> (exfalso; simp at hlt)
    · -- Diagonal block equality
      intro q col heq
      rcases q with x | k <;> rcases col with y | col
      · -- `outAux` vs `Fin m`
        rw [hEM, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type]
        have hsum1 : ∑ x' : outAux, T (Sum.inl x) (e (Sum.inl x')) *
            (Matrix.fromBlocks (0 : Matrix inSym (Fin m) E)
              (Matrix.of fun k col => S_cls (cls s) k.1 col)
              (stdRows Subtype.val)
              (Matrix.of fun x col => S_cls c (plusIndex x.1) col)) (e (Sum.inl x')) (Sum.inl y) =
            if x.1 = y then 1 else 0 := by
          rw [Finset.sum_eq_single x]
          · have hTx : T (Sum.inl x) (e (Sum.inl x)) = 1 := by simp [T, U]
            rw [hTx, one_mul]
            simp [e, stdRows]
          · intro x' _ hx'; simp [T, U, hx'.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hsum2 : ∑ k' : outSym, T (Sum.inl x) (e (Sum.inr k')) *
            (Matrix.fromBlocks (0 : Matrix inSym (Fin m) E)
              (Matrix.of fun k col => S_cls (cls s) k.1 col)
              (stdRows Subtype.val)
              (Matrix.of fun x col => S_cls c (plusIndex x.1) col)) (e (Sum.inr k')) (Sum.inl y) = 0 := by
          refine Finset.sum_eq_zero fun k' _ => ?_
          by_cases hk : k'.1 = plusIndex x.1
          · have hkx_old : l ≤ pieceStepOrd p m J up j k'.1 := by
              rw [hk, hup_eq, pieceStepOrd_plusIndex, ← houtAux_iff]; exact x.2
            have hek : e (Sum.inr k') = Sum.inl ⟨k'.1, hkx_old⟩ := by simp [e, hkx_old]
            rw [hek]; simp
          · simp [T, U, B, hk]
        rw [hsum1, hsum2, add_zero]
        simp [E_out, stdRows]
      · exfalso; simp at heq
      · exfalso; simp at heq
      · -- `outSym` vs `Fin (2 * m + 1)`
        rw [hEM, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type]
        have hsum1 : ∑ x' : outAux, T (Sum.inr k) (e (Sum.inl x')) *
            (Matrix.fromBlocks (0 : Matrix inSym (Fin m) E)
              (Matrix.of fun k col => S_cls (cls s) k.1 col)
              (stdRows Subtype.val)
              (Matrix.of fun x col => S_cls c (plusIndex x.1) col)) (e (Sum.inl x')) (Sum.inr col) = 0 :=
          Finset.sum_eq_zero fun x' _ => by simp [T, U]
        rw [hsum1, zero_add, Finset.sum_eq_single k]
        · have hTk : T (Sum.inr k) (e (Sum.inr k)) = 1 := by simp [T, U]
          rw [hTk, one_mul]
          dsimp only [e]
          by_cases hk : l ≤ pieceStepOrd p m J up j k.1
          · simp [hk, E_out]
          · have hd := hout_diff k.1 k.2 hk
            have hek : e (Sum.inr k) = Sum.inr ⟨⟨k.1.val - (m + 1), by have := k.1.isLt; have := hd.1; omega⟩, hd.2.1⟩ := by
              simp [e, hk]
            rw [hek]
            have hp_eq : plusIndex ⟨k.1.val - (m + 1), by have := k.1.isLt; have := hd.1; omega⟩ = k.1 :=
              Fin.ext (by simp only [plusIndex]; have := hd.1; omega)
            have hS_eq : S_cls c k.1 col = S_cls (cls s) k.1 col :=
              congrFun (congrFun (congrArg S_cls hcs.symm) k.1) col
            simp [hp_eq, E_out, hS_eq]
        · intro k' _ hk'; simp [T, U, hk'.symm]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · -- Case 2: outside-class (`¬ (a s.2 ≠ 0 ∧ cls s = c)`)
    have hinAux_iff : ∀ x : Fin m,
        exchPieceVal F t a b cls m J C c false x (j + 1) j s = p.center m - p.width m J j := fun x => by
      have h := congrFun (order_formula t a b cls J C c s false (j + 1) j) x
      simpa [p, hc] using h
    have houtAux_iff : ∀ x : Fin m,
        exchPieceVal F t a b cls m J C c false x j j s = p.center m - p.width m J j := fun x => by
      have h := congrFun (order_formula t a b cls J C c s false j j) x
      simpa [p, hc] using h
    let eSym : outSym ≃ inSym :=
      { toFun := fun k => ⟨k.1, by simpa [hc] using k.2⟩
        invFun := fun k => ⟨k.1, by simpa [hc] using k.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    let eAux : outAux ≃ inAux :=
      { toFun := fun x => ⟨x.1, by
          have hx : l ≤ exchPieceVal F t a b cls m J C c false x.1 j j s := x.2
          rw [houtAux_iff] at hx; rw [hinAux_iff]; exact hx⟩
        invFun := fun x => ⟨x.1, by
          have hx : l ≤ exchPieceVal F t a b cls m J C c false x.1 (j + 1) j s := x.2
          rw [hinAux_iff] at hx; rw [houtAux_iff]; exact hx⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    let e : (outAux ⊕ outSym) ≃ (inSym ⊕ inAux) :=
      (Equiv.sumCongr eAux eSym).trans (Equiv.sumComm _ _)
    by_cases hl : l ≤ p.center m - p.width m J j
    · -- Subcase 2b: `l ≤ center - width`, so ALL `Fin (2*m+1)` sym rows are active!
      have hallSym : ∀ k : Fin (2 * m + 1), l ≤ pieceStepOrd p m J up j k := fun k =>
        pieceStepOrd_ge_of_le_sub_width p m J up j hl k
      let C_mat : Matrix outAux outSym E :=
        Matrix.of fun x k => (incInjectMat (S_cls c) * S_inv (cls s)) x.1 k.1
      let U : Matrix (outAux ⊕ outSym) (outAux ⊕ outSym) E := Matrix.fromBlocks 1 (-C_mat) 0 1
      let U_inv : Matrix (outAux ⊕ outSym) (outAux ⊕ outSym) E := Matrix.fromBlocks 1 C_mat 0 1
      let T : Matrix (outAux ⊕ outSym) (inSym ⊕ inAux) E := U.submatrix id e.symm
      let T_inv : Matrix (inSym ⊕ inAux) (outAux ⊕ outSym) E := U_inv.submatrix e.symm id
      have hUU : U * U_inv = 1 := by
        dsimp only [U, U_inv]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
      have hU'U : U_inv * U = 1 := by
        dsimp only [U, U_inv]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
      refine ⟨e, T, T_inv, ?_, ?_, ?_, ?_, ?_⟩
      · ext a b
        simp only [T, T_inv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
        rw [← Equiv.sum_comp e]
        simpa [Matrix.mul_apply] using congrFun (congrFun hUU a) b
      · ext a b
        simp only [T, T_inv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
        simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using
          congrFun (congrFun hU'U (e.symm a)) (e.symm b)
      · have hsub : T.submatrix id e = U := by ext a b; simp [T]
        rw [hsub]; dsimp only [U]
        rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
      · intro q col hlt
        rcases q with x | k
        · rcases col with y | col
          · exfalso; simp at hlt
          · rw [hEM, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type]
            have hsum1 : ∑ x' : outAux, T (Sum.inl x) (e (Sum.inl x')) *
                (Matrix.fromBlocks (0 : Matrix inSym (Fin m) E)
                  (Matrix.of fun k col => S_cls (cls s) k.1 col)
                  (stdRows Subtype.val)
                  (Matrix.of fun x col => S_cls c (plusIndex x.1) col)) (e (Sum.inl x')) (Sum.inr col) =
                S_cls c (plusIndex x.1) col := by
              rw [Finset.sum_eq_single x]
              · simp [T, U, e, eAux]
              · intro x' _ hx'; simp [T, U, hx'.symm]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            let eFull : Fin (2 * m + 1) ≃ outSym :=
              { toFun := fun k => ⟨k, by simpa [hc] using hallSym k⟩
                invFun := Subtype.val
                left_inv := fun _ => rfl
                right_inv := fun _ => Subtype.ext rfl }
            have hsum2 : ∑ k' : outSym, T (Sum.inl x) (e (Sum.inr k')) *
                (Matrix.fromBlocks (0 : Matrix inSym (Fin m) E)
                  (Matrix.of fun k col => S_cls (cls s) k.1 col)
                  (stdRows Subtype.val)
                  (Matrix.of fun x col => S_cls c (plusIndex x.1) col)) (e (Sum.inr k')) (Sum.inr col) =
                - S_cls c (plusIndex x.1) col := by
              rw [← Equiv.sum_comp eFull]
              have hterm : ∀ k : Fin (2 * m + 1),
                  T (Sum.inl x) (e (Sum.inr (eFull k))) *
                    (Matrix.fromBlocks (0 : Matrix inSym (Fin m) E)
                      (Matrix.of fun k col => S_cls (cls s) k.1 col)
                      (stdRows Subtype.val)
                      (Matrix.of fun x col => S_cls c (plusIndex x.1) col)) (e (Sum.inr (eFull k))) (Sum.inr col) =
                  - ((incInjectMat (S_cls c) * S_inv (cls s)) x.1 k * S_cls (cls s) k col) := fun k => by
                simp [T, U, C_mat, e, eSym, eFull]
              simp_rw [hterm, Finset.sum_neg_distrib]
              congr 1
              have hmul := congrFun (congrFun (Matrix.mul_assoc (incInjectMat (S_cls c)) (S_inv (cls s)) (S_cls (cls s))) x.1) col
              rw [hS_inv_mul (cls s), Matrix.mul_one] at hmul
              simpa [Matrix.mul_apply, incInjectMat] using hmul
            rw [hsum1, hsum2, add_neg_cancel]
        · rcases col with y | col <;> (exfalso; simp at hlt)
      · intro q col heq
        rcases q with x | k <;> rcases col with y | col
        · rw [hEM, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type]
          have hsum2 : ∑ k' : outSym, T (Sum.inl x) (e (Sum.inr k')) *
              (Matrix.fromBlocks (0 : Matrix inSym (Fin m) E)
                (Matrix.of fun k col => S_cls (cls s) k.1 col)
                (stdRows Subtype.val)
                (Matrix.of fun x col => S_cls c (plusIndex x.1) col)) (e (Sum.inr k')) (Sum.inl y) = 0 :=
            Finset.sum_eq_zero fun k' _ => by simp [e]
          rw [hsum2, add_zero, Finset.sum_eq_single x]
          · simp [T, U, e, eAux, E_out, stdRows]
          · intro x' _ hx'; simp [T, U, hx'.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · exfalso; simp at heq
        · exfalso; simp at heq
        · rw [hEM, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type]
          have hsum1 : ∑ x' : outAux, T (Sum.inr k) (e (Sum.inl x')) *
              (Matrix.fromBlocks (0 : Matrix inSym (Fin m) E)
                (Matrix.of fun k col => S_cls (cls s) k.1 col)
                (stdRows Subtype.val)
                (Matrix.of fun x col => S_cls c (plusIndex x.1) col)) (e (Sum.inl x')) (Sum.inr col) = 0 :=
            Finset.sum_eq_zero fun x' _ => by simp [T, U]
          rw [hsum1, zero_add, Finset.sum_eq_single k]
          · simp [T, U, e, eSym, E_out]
          · intro k' _ hk'; simp [T, U, hk'.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · -- Subcase 2a: `¬ (l ≤ center - width)`, so `inAux` and `outAux` are EMPTY!
      have houtAux_empty : IsEmpty outAux := ⟨fun x => hl (houtAux_iff x.1 ▸ x.2)⟩
      let T : Matrix (outAux ⊕ outSym) (inSym ⊕ inAux) E := (1 : Matrix _ _ E).submatrix id e.symm
      let T_inv : Matrix (inSym ⊕ inAux) (outAux ⊕ outSym) E := (1 : Matrix _ _ E).submatrix e.symm id
      refine ⟨e, T, T_inv, ?_, ?_, ?_, ?_, ?_⟩
      · ext a b
        simp only [T, T_inv, Matrix.mul_apply, Matrix.submatrix_apply]
        rw [← Equiv.sum_comp e, Finset.sum_eq_single a]
        · simp [Matrix.one_apply]
        · intro c _ hca; simp [Matrix.one_apply, hca.symm]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · ext a b
        simp only [T, T_inv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
        rw [Finset.sum_eq_single (e.symm a)]
        · simp [e.symm.injective.eq_iff]
        · intro c _ hca; simp [hca.symm]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have hsub : T.submatrix id e = 1 := by
          ext a b
          rw [Matrix.submatrix_apply]
          dsimp only [T]
          rw [Matrix.submatrix_apply, id_eq, id_eq, Equiv.symm_apply_apply]
        rw [hsub, Matrix.det_one]
      · intro q col hlt
        rcases q with x | k
        · exact houtAux_empty.elim x
        · rcases col with y | col <;> (exfalso; simp at hlt)
      · intro q col heq
        rcases q with x | k
        · exact houtAux_empty.elim x
        · rcases col with y | col
          · exfalso; simp at heq
          · rw [hEM, Matrix.mul_apply, ← Equiv.sum_comp e, Finset.sum_eq_single (Sum.inr k)]
            · have hTk : T (Sum.inr k) (e (Sum.inr k)) = 1 := by
                dsimp only [T]
                rw [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply, Matrix.one_apply_eq]
              rw [hTk, one_mul]
              simp [e, eSym, E_out]
            · intro q' _ hq'; simp [T, hq'.symm]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Single-step `LevelTri` for `symDecMat (S_inv c)` with exact determinant `±1`! -/
theorem symDecMat_levelTri {E : Type*} [Field E] {F : CyclotomicFieldData} {N m J : ℕ}
    {Cls : Type} [DecidableEq Cls]
    (t a b : Fin N → ℕ) (cls : F.G × Fin N → Cls) (C : Finset F.G)
    (S_cls S_inv : Cls → Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E)
    (hS_mul : ∀ c, S_cls c * S_inv c = 1)
    (j : ℕ) (c : Cls) (s : F.G × Fin N) (down : ℕ)
    (hdn : a s.2 ≠ 0 ∧ cls s = c → down = j) (l : ℝ) :
    let p := data t a b C s
    let inSym := {k : Fin (2 * m + 1) // l ≤ pieceStepOrd p m J (j + 1) down k}
    let outSym := {k : Fin (2 * m + 1) // l ≤ pieceStepOrd p m J (j + 1) (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else down) k}
    let inAux := {x : Fin m // l ≤ exchPieceVal F t a b cls m J C c true x (j + 1) (j + 1) s}
    let outAux := {x : Fin m // l ≤ exchPieceVal F t a b cls m J C c true x j (j + 1) s}
    let E_in : Matrix (inSym ⊕ inAux) (Fin (2 * m + 1) ⊕ Fin m) E :=
      Matrix.fromBlocks (Matrix.of fun k col => S_cls (cls s) k.1 col) 0 0 (stdRows Subtype.val)
    let E_out : Matrix (outSym ⊕ outAux) (Fin (2 * m + 1) ⊕ Fin m) E :=
      Matrix.fromBlocks (Matrix.of fun k col => S_cls (cls s) k.1 col) 0 0 (stdRows Subtype.val)
    ∃ d : E, (d = 1 ∨ d = -1) ∧
      LevelTri (symDecMat (S_inv c))
        (Sum.elim (fun _ => (0 : ℤ)) (fun _ => (1 : ℤ)))
        (Sum.elim (fun _ => (0 : ℤ)) (fun _ => (1 : ℤ)))
        E_in E_out d := by
  intro p inSym outSym inAux outAux E_in E_out
  have hEM : E_in * symDecMat (S_inv c) =
      Matrix.fromBlocks (Matrix.of fun k col => S_cls (cls s) k.1 col)
        (Matrix.of fun k x => - (S_cls (cls s) * decProjMat (S_inv c)) k.1 x)
        (0 : Matrix inAux (Fin (2 * m + 1)) E)
        (stdRows Subtype.val) := by
    dsimp only [E_in, symDecMat]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add]
    congr 1
    ext k x
    simp [Matrix.mul_apply, Matrix.neg_apply, Finset.sum_neg_distrib]
  by_cases hc : a s.2 ≠ 0 ∧ cls s = c
  · -- Case 1: in-class (`cls s = c`, `down = j`)
    have hdn_eq : down = j := hdn hc
    have hcs : cls s = c := hc.2
    have hprod_proj : ∀ (k : Fin (2 * m + 1)) (x : Fin m),
        (S_cls (cls s) * decProjMat (S_inv c)) k x = if k = minusIndex x then 1 else 0 := fun k x => by
      rw [hcs]
      have h1 := congrFun (congrFun (hS_mul c) k) (minusIndex x)
      simpa [Matrix.mul_apply, decProjMat, Matrix.one_apply] using h1
    have hinAux_iff : ∀ x : Fin m,
        exchPieceVal F t a b cls m J C c true x (j + 1) (j + 1) s = p.below m J (j + 1) x := fun x => by
      have h := congrFun (order_formula t a b cls J C c s true (j + 1) (j + 1)) x
      simpa [p, hc] using h
    have houtAux_iff : ∀ x : Fin m,
        exchPieceVal F t a b cls m J C c true x j (j + 1) s = p.below m J j x := fun x => by
      have h := congrFun (order_formula t a b cls J C c s true j (j + 1)) x
      simpa [p, hc] using h
    have hanti : ∀ x : Fin m, p.below m J (j + 1) x ≤ p.below m J j x := fun x =>
      sub_le_sub_left (p.ramp_mono m J j x) _
    have hin_diff : ∀ (k : Fin (2 * m + 1)),
        l ≤ pieceStepOrd p m J (j + 1) down k →
        ¬ l ≤ pieceStepOrd p m J (j + 1) (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else down) k →
        ∃ (hlt : k.val < m),
          l ≤ exchPieceVal F t a b cls m J C c true ⟨m - (k.val + 1), by omega⟩ j (j + 1) s ∧
          ¬ l ≤ exchPieceVal F t a b cls m J C c true ⟨m - (k.val + 1), by omega⟩ (j + 1) (j + 1) s := by
      intro k hk hnot
      rw [ite_eq_left hc] at hnot
      rw [hdn_eq] at hk
      unfold pieceStepOrd at hk hnot
      by_cases h1 : k.val < m
      · simp only [h1, ↓reduceDIte] at hk hnot
        refine ⟨h1, ?_, ?_⟩
        · rw [houtAux_iff]; exact hk
        · rw [hinAux_iff]; exact hnot
      · split_ifs at hk hnot <;> exact absurd hk hnot
    let e : (outSym ⊕ outAux) ≃ (inSym ⊕ inAux) :=
      { toFun := fun q => match q with
          | Sum.inl k =>
            Sum.inl ⟨k.1, by
              set kv : Fin (2 * m + 1) := k.1
              have hk : l ≤ pieceStepOrd p m J (j + 1) (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else down) kv := k.2
              rw [ite_eq_left hc] at hk
              change l ≤ pieceStepOrd p m J (j + 1) down kv
              rw [hdn_eq]; unfold pieceStepOrd at hk ⊢
              by_cases h1 : kv.val < m
              · simp only [h1, ↓reduceDIte] at hk ⊢; exact hk.trans (hanti _)
              · by_cases h2 : m < kv.val
                · simpa only [h1, h2, ↓reduceDIte] using hk
                · simpa only [h1, h2, ↓reduceDIte] using hk⟩
          | Sum.inr x =>
            if hx : l ≤ exchPieceVal F t a b cls m J C c true x.1 (j + 1) (j + 1) s then
              Sum.inr ⟨x.1, hx⟩
            else
              Sum.inl ⟨minusIndex x.1, by
                rw [hdn_eq, pieceStepOrd_minusIndex, ← houtAux_iff]; exact x.2⟩
        invFun := fun q => match q with
          | Sum.inl k =>
            if hk : l ≤ pieceStepOrd p m J (j + 1) (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else down) k.1 then
              Sum.inl ⟨k.1, hk⟩
            else
              have hd := hin_diff k.1 k.2 hk
              Sum.inr ⟨⟨m - (k.1.val + 1), by have := hd.1; omega⟩, hd.2.1⟩
          | Sum.inr x =>
            Sum.inr ⟨x.1, by rw [houtAux_iff]; exact (hinAux_iff x.1 ▸ x.2).trans (hanti x.1)⟩
        left_inv := fun q => by
          rcases q with k | x
          · simp [k.2]
          · dsimp only
            by_cases hx : l ≤ exchPieceVal F t a b cls m J C c true x.1 (j + 1) (j + 1) s
            · simp [hx]
            · simp only [hx, ↓reduceDIte]
              have hnot : ¬ l ≤ pieceStepOrd p m J (j + 1) (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else down) (minusIndex x.1) := by
                rw [ite_eq_left hc, pieceStepOrd_minusIndex, ← hinAux_iff]; exact hx
              rw [dite_eq_right hnot]
              congr 1; apply Subtype.ext; apply Fin.ext
              simp only [minusIndex]; have := x.1.isLt; omega
        right_inv := fun q => by
          rcases q with k | x
          · dsimp only
            by_cases hk : l ≤ pieceStepOrd p m J (j + 1) (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else down) k.1
            · simp [hk]
            · simp only [hk, ↓reduceDIte]
              have hd := hin_diff k.1 k.2 hk
              rw [dite_eq_right hd.2.2]
              congr 1; apply Subtype.ext; apply Fin.ext
              simp only [minusIndex]; have := hd.1; omega
          · simp [x.2] }
    let B : Matrix outSym outAux E := Matrix.of fun k x => if k.1 = minusIndex x.1 then 1 else 0
    let sgn : outAux → E := fun x =>
      if l ≤ exchPieceVal F t a b cls m J C c true x.1 (j + 1) (j + 1) s then 1 else -1
    let D : Matrix outAux outAux E := Matrix.diagonal sgn
    have hD_sq : D * D = 1 := by
      ext a b
      simp only [D, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, sgn]
      by_cases hab : a = b
      · subst hab; split_ifs <;> simp
      · simp [hab]
    let U : Matrix (outSym ⊕ outAux) (outSym ⊕ outAux) E := Matrix.fromBlocks 1 B 0 D
    let U_inv : Matrix (outSym ⊕ outAux) (outSym ⊕ outAux) E := Matrix.fromBlocks 1 (-(B * D)) 0 D
    let T : Matrix (outSym ⊕ outAux) (inSym ⊕ inAux) E := U.submatrix id e.symm
    let T_inv : Matrix (inSym ⊕ inAux) (outSym ⊕ outAux) E := U_inv.submatrix e.symm id
    have hUU : U * U_inv = 1 := by
      dsimp only [U, U_inv]
      rw [Matrix.fromBlocks_multiply]
      simp [hD_sq, Matrix.fromBlocks_one]
    have hU'U : U_inv * U = 1 := by
      dsimp only [U, U_inv]
      rw [Matrix.fromBlocks_multiply]
      have hbd : -(B * D) * D = -B := by rw [Matrix.neg_mul, Matrix.mul_assoc, hD_sq, Matrix.mul_one]
      simp [hD_sq, hbd, Matrix.fromBlocks_one]
    have hU_det : U.det = ∏ x : outAux, sgn x := by
      dsimp only [U, D]
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_diagonal]
    have hdet_pm : (∏ x : outAux, sgn x) = 1 ∨ (∏ x : outAux, sgn x) = -1 :=
      prod_pm_one Finset.univ sgn fun x _ => by dsimp only [sgn]; split_ifs <;> simp
    refine ⟨∏ x : outAux, sgn x, hdet_pm, e, T, T_inv, ?_, ?_, ?_, ?_, ?_⟩
    · ext a b
      simp only [T, T_inv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      rw [← Equiv.sum_comp e]
      simpa [Matrix.mul_apply] using congrFun (congrFun hUU a) b
    · ext a b
      simp only [T, T_inv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using
        congrFun (congrFun hU'U (e.symm a)) (e.symm b)
    · have hsub : T.submatrix id e = U := by ext a b; simp [T]
      rw [hsub, hU_det]
    · -- Upper block vanishing: `outSym k` (`0`) vs `Sum.inr y` (`1`)
      intro q col hlt
      rcases q with k | x
      · rcases col with col | y
        · exfalso; simp at hlt
        · rw [hEM, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type]
          have hsum1 : ∑ k' : outSym, T (Sum.inl k) (e (Sum.inl k')) *
              (Matrix.fromBlocks (Matrix.of fun k col => S_cls (cls s) k.1 col)
                (Matrix.of fun k x => - (S_cls (cls s) * decProjMat (S_inv c)) k.1 x)
                (0 : Matrix inAux (Fin (2 * m + 1)) E) (stdRows Subtype.val)) (e (Sum.inl k')) (Sum.inr y) =
              - (if k.1 = minusIndex y then 1 else 0) := by
            rw [Finset.sum_eq_single k]
            · have hTk : T (Sum.inl k) (e (Sum.inl k)) = 1 := by simp [T, U]
              rw [hTk, one_mul]
              simp [e, hprod_proj]
            · intro k' _ hk'; simp [T, U, hk'.symm]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          by_cases hky : k.1 = minusIndex y
          · have hy_new : l ≤ exchPieceVal F t a b cls m J C c true y (j + 1) (j + 1) s := by
              set kv : Fin (2 * m + 1) := k.1
              have hk : l ≤ pieceStepOrd p m J (j + 1) (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else down) kv := k.2
              rw [ite_eq_left hc, hky, pieceStepOrd_minusIndex] at hk
              rw [hinAux_iff]; exact hk
            have hy_old : l ≤ exchPieceVal F t a b cls m J C c true y j (j + 1) s := by
              rw [houtAux_iff]; exact (hinAux_iff y ▸ hy_new).trans (hanti y)
            let y_out : outAux := ⟨y, hy_old⟩
            have hsum2 : ∑ x' : outAux, T (Sum.inl k) (e (Sum.inr x')) *
                (Matrix.fromBlocks (Matrix.of fun k col => S_cls (cls s) k.1 col)
                  (Matrix.of fun k x => - (S_cls (cls s) * decProjMat (S_inv c)) k.1 x)
                  (0 : Matrix inAux (Fin (2 * m + 1)) E) (stdRows Subtype.val)) (e (Sum.inr x')) (Sum.inr y) = 1 := by
              rw [Finset.sum_eq_single y_out]
              · have hTy : T (Sum.inl k) (e (Sum.inr y_out)) = 1 := by
                  simp [T, U, B, y_out, hky]
                have hey : e (Sum.inr y_out) = Sum.inr ⟨y, hy_new⟩ := by simp [e, y_out, hy_new]
                rw [hTy, one_mul, hey]; simp [stdRows]
              · intro x' _ hx'
                have hne : k.1 ≠ minusIndex x'.1 := fun h =>
                  hx' (Subtype.ext (minusIndex_injective (hky.symm.trans h)).symm)
                simp [T, U, B, hne]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            rw [hsum1, hsum2, ite_eq_left hky]; ring
          · have hsum2 : ∑ x' : outAux, T (Sum.inl k) (e (Sum.inr x')) *
                (Matrix.fromBlocks (Matrix.of fun k col => S_cls (cls s) k.1 col)
                  (Matrix.of fun k x => - (S_cls (cls s) * decProjMat (S_inv c)) k.1 x)
                  (0 : Matrix inAux (Fin (2 * m + 1)) E) (stdRows Subtype.val)) (e (Sum.inr x')) (Sum.inr y) = 0 := by
              refine Finset.sum_eq_zero fun x' _ => ?_
              by_cases hkx' : k.1 = minusIndex x'.1
              · have hx'_new : l ≤ exchPieceVal F t a b cls m J C c true x'.1 (j + 1) (j + 1) s := by
                  set kv : Fin (2 * m + 1) := k.1
                  have hk : l ≤ pieceStepOrd p m J (j + 1) (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else down) kv := k.2
                  rw [ite_eq_left hc, hkx', pieceStepOrd_minusIndex] at hk
                  rw [hinAux_iff]; exact hk
                have hex' : e (Sum.inr x') = Sum.inr ⟨x'.1, hx'_new⟩ := by simp [e, hx'_new]
                have hne_y : x'.1 ≠ y := fun h => hky (hkx'.trans (congrArg minusIndex h))
                rw [hex']; simp [stdRows, hne_y]
              · simp [T, U, B, hkx']
            rw [hsum1, hsum2, ite_eq_right hky]; simp
      · rcases col with col | y <;> (exfalso; simp at hlt)
    · -- Diagonal block equality
      intro q col heq
      rcases q with k | x <;> rcases col with col | y
      · -- `outSym k` vs `Fin (2*m+1)`
        rw [hEM, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type]
        have hsum1 : ∑ k' : outSym, T (Sum.inl k) (e (Sum.inl k')) *
            (Matrix.fromBlocks (Matrix.of fun k col => S_cls (cls s) k.1 col)
              (Matrix.of fun k x => - (S_cls (cls s) * decProjMat (S_inv c)) k.1 x)
              (0 : Matrix inAux (Fin (2 * m + 1)) E) (stdRows Subtype.val)) (e (Sum.inl k')) (Sum.inl col) =
            S_cls (cls s) k.1 col := by
          rw [Finset.sum_eq_single k]
          · have hTk : T (Sum.inl k) (e (Sum.inl k)) = 1 := by simp [T, U]
            rw [hTk, one_mul]
            simp [e]
          · intro k' _ hk'; simp [T, U, hk'.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hsum2 : ∑ x' : outAux, T (Sum.inl k) (e (Sum.inr x')) *
            (Matrix.fromBlocks (Matrix.of fun k col => S_cls (cls s) k.1 col)
              (Matrix.of fun k x => - (S_cls (cls s) * decProjMat (S_inv c)) k.1 x)
              (0 : Matrix inAux (Fin (2 * m + 1)) E) (stdRows Subtype.val)) (e (Sum.inr x')) (Sum.inl col) = 0 := by
          refine Finset.sum_eq_zero fun x' _ => ?_
          by_cases hkx' : k.1 = minusIndex x'.1
          · have hx'_new : l ≤ exchPieceVal F t a b cls m J C c true x'.1 (j + 1) (j + 1) s := by
              set kv : Fin (2 * m + 1) := k.1
              have hk : l ≤ pieceStepOrd p m J (j + 1) (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else down) kv := k.2
              rw [ite_eq_left hc, hkx', pieceStepOrd_minusIndex] at hk
              rw [hinAux_iff]; exact hk
            have hex' : e (Sum.inr x') = Sum.inr ⟨x'.1, hx'_new⟩ := by simp [e, hx'_new]
            rw [hex']; simp
          · simp [T, U, B, hkx']
        rw [hsum1, hsum2, add_zero]; simp [E_out]
      · exfalso; simp at heq
      · exfalso; simp at heq
      · -- `outAux x` vs `Fin m`
        rw [hEM, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type]
        have hsum1 : ∑ k' : outSym, T (Sum.inr x) (e (Sum.inl k')) *
            (Matrix.fromBlocks (Matrix.of fun k col => S_cls (cls s) k.1 col)
              (Matrix.of fun k x => - (S_cls (cls s) * decProjMat (S_inv c)) k.1 x)
              (0 : Matrix inAux (Fin (2 * m + 1)) E) (stdRows Subtype.val)) (e (Sum.inl k')) (Sum.inr y) = 0 :=
          Finset.sum_eq_zero fun k' _ => by simp [T, U]
        rw [hsum1, zero_add, Finset.sum_eq_single x]
        · have hTx : T (Sum.inr x) (e (Sum.inr x)) = sgn x := by simp [T, U, D]
          rw [hTx]
          by_cases hx : l ≤ exchPieceVal F t a b cls m J C c true x.1 (j + 1) (j + 1) s
          · have hex : e (Sum.inr x) = Sum.inr ⟨x.1, hx⟩ := by simp [e, hx]
            have hsgn : sgn x = 1 := by simp [sgn, hx]
            rw [hex, hsgn]
            simp [E_out, stdRows]
          · have hex : e (Sum.inr x) = Sum.inl ⟨minusIndex x.1, by
                rw [hdn_eq, pieceStepOrd_minusIndex, ← houtAux_iff]; exact x.2⟩ := by
              simp [e, hx]
            have hsgn : sgn x = -1 := by simp [sgn, hx]
            rw [hex, hsgn]
            simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, hprod_proj,
              minusIndex_injective.eq_iff, E_out, Matrix.fromBlocks_apply₂₂, stdRows]
            by_cases hxy : x.1 = y <;> simp [hxy]
        · intro x' _ hx'; simp [T, U, D, hx'.symm]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · -- Case 2: outside-class (`¬ (a s.2 ≠ 0 ∧ cls s = c)`)
    have hinAux_iff : ∀ x : Fin m,
        exchPieceVal F t a b cls m J C c true x (j + 1) (j + 1) s = p.center m + p.width m J (j + 1) := fun x => by
      have h := congrFun (order_formula t a b cls J C c s true (j + 1) (j + 1)) x
      simpa [p, hc] using h
    have houtAux_iff : ∀ x : Fin m,
        exchPieceVal F t a b cls m J C c true x j (j + 1) s = p.center m + p.width m J (j + 1) := fun x => by
      have h := congrFun (order_formula t a b cls J C c s true j (j + 1)) x
      simpa [p, hc] using h
    let eSym : outSym ≃ inSym :=
      { toFun := fun k => ⟨k.1, by simpa [hc] using k.2⟩
        invFun := fun k => ⟨k.1, by simpa [hc] using k.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    let eAux : outAux ≃ inAux :=
      { toFun := fun x => ⟨x.1, by
          have hx : l ≤ exchPieceVal F t a b cls m J C c true x.1 j (j + 1) s := x.2
          rw [houtAux_iff] at hx; rw [hinAux_iff]; exact hx⟩
        invFun := fun x => ⟨x.1, by
          have hx : l ≤ exchPieceVal F t a b cls m J C c true x.1 (j + 1) (j + 1) s := x.2
          rw [hinAux_iff] at hx; rw [houtAux_iff]; exact hx⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    let e : (outSym ⊕ outAux) ≃ (inSym ⊕ inAux) := Equiv.sumCongr eSym eAux
    by_cases hl : l ≤ p.center m + p.width m J (j + 1)
    · -- Subcase 2b: ALL `Fin m` aux rows are active!
      let eFull : Fin m ≃ outAux :=
        { toFun := fun x => ⟨x, by rw [houtAux_iff]; exact hl⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => Subtype.ext rfl }
      let C_mat : Matrix outSym outAux E :=
        Matrix.of fun k x => (S_cls (cls s) * decProjMat (S_inv c)) k.1 x.1
      let U : Matrix (outSym ⊕ outAux) (outSym ⊕ outAux) E := Matrix.fromBlocks 1 C_mat 0 1
      let U_inv : Matrix (outSym ⊕ outAux) (outSym ⊕ outAux) E := Matrix.fromBlocks 1 (-C_mat) 0 1
      let T : Matrix (outSym ⊕ outAux) (inSym ⊕ inAux) E := U.submatrix id e.symm
      let T_inv : Matrix (inSym ⊕ inAux) (outSym ⊕ outAux) E := U_inv.submatrix e.symm id
      have hUU : U * U_inv = 1 := by
        dsimp only [U, U_inv]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
      have hU'U : U_inv * U = 1 := by
        dsimp only [U, U_inv]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
      refine ⟨1, Or.inl rfl, e, T, T_inv, ?_, ?_, ?_, ?_, ?_⟩
      · ext a b
        simp only [T, T_inv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
        rw [← Equiv.sum_comp e]
        simpa [Matrix.mul_apply] using congrFun (congrFun hUU a) b
      · ext a b
        simp only [T, T_inv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
        simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using
          congrFun (congrFun hU'U (e.symm a)) (e.symm b)
      · have hsub : T.submatrix id e = U := by ext a b; simp [T]
        rw [hsub]; dsimp only [U]
        rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
      · intro q col hlt
        rcases q with k | x
        · rcases col with col | y
          · exfalso; simp at hlt
          · rw [hEM, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type]
            have hsum1 : ∑ k' : outSym, T (Sum.inl k) (e (Sum.inl k')) *
                (Matrix.fromBlocks (Matrix.of fun k col => S_cls (cls s) k.1 col)
                  (Matrix.of fun k x => - (S_cls (cls s) * decProjMat (S_inv c)) k.1 x)
                  (0 : Matrix inAux (Fin (2 * m + 1)) E) (stdRows Subtype.val)) (e (Sum.inl k')) (Sum.inr y) =
                - (S_cls (cls s) * decProjMat (S_inv c)) k.1 y := by
              rw [Finset.sum_eq_single k]
              · simp [T, U, e, eSym]
              · intro k' _ hk'; simp [T, U, hk'.symm]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            have hsum2 : ∑ x' : outAux, T (Sum.inl k) (e (Sum.inr x')) *
                (Matrix.fromBlocks (Matrix.of fun k col => S_cls (cls s) k.1 col)
                  (Matrix.of fun k x => - (S_cls (cls s) * decProjMat (S_inv c)) k.1 x)
                  (0 : Matrix inAux (Fin (2 * m + 1)) E) (stdRows Subtype.val)) (e (Sum.inr x')) (Sum.inr y) =
                (S_cls (cls s) * decProjMat (S_inv c)) k.1 y := by
              rw [Finset.sum_eq_single (eFull y)]
              · simp [T, U, C_mat, e, eAux, eFull, stdRows]
              · intro x' _ hx'
                have hne : x'.1 ≠ y := fun h => hx' (Subtype.ext h)
                simp [e, eAux, stdRows, hne]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            rw [hsum1, hsum2, neg_add_cancel]
        · rcases col with col | y <;> (exfalso; simp at hlt)
      · intro q col heq
        rcases q with k | x <;> rcases col with col | y
        · rw [hEM, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type]
          have hsum2 : ∑ x' : outAux, T (Sum.inl k) (e (Sum.inr x')) *
              (Matrix.fromBlocks (Matrix.of fun k col => S_cls (cls s) k.1 col)
                (Matrix.of fun k x => - (S_cls (cls s) * decProjMat (S_inv c)) k.1 x)
                (0 : Matrix inAux (Fin (2 * m + 1)) E) (stdRows Subtype.val)) (e (Sum.inr x')) (Sum.inl col) = 0 :=
            Finset.sum_eq_zero fun x' _ => by simp [e]
          rw [hsum2, add_zero, Finset.sum_eq_single k]
          · simp [T, U, e, eSym, E_out]
          · intro k' _ hk'; simp [T, U, hk'.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · exfalso; simp at heq
        · exfalso; simp at heq
        · rw [hEM, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type]
          have hsum1 : ∑ k' : outSym, T (Sum.inr x) (e (Sum.inl k')) *
              (Matrix.fromBlocks (Matrix.of fun k col => S_cls (cls s) k.1 col)
                (Matrix.of fun k x => - (S_cls (cls s) * decProjMat (S_inv c)) k.1 x)
                (0 : Matrix inAux (Fin (2 * m + 1)) E) (stdRows Subtype.val)) (e (Sum.inl k')) (Sum.inr y) = 0 :=
            Finset.sum_eq_zero fun k' _ => by simp [T, U]
          rw [hsum1, zero_add, Finset.sum_eq_single x]
          · simp [T, U, e, eAux, E_out, stdRows]
          · intro x' _ hx'; simp [T, U, hx'.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · -- Subcase 2a: `center + width < l`, so BOTH `inSym`/`outSym` AND `inAux`/`outAux` are EMPTY!
      push Not at hl
      have hin_empty : IsEmpty (inSym ⊕ inAux) := ⟨fun q => match q with
        | Sum.inl k => (pieceStepOrd_lt_of_add_width_lt p m J (j + 1) down hl k.1).not_ge k.2
        | Sum.inr x => hl.not_ge (hinAux_iff x.1 ▸ x.2)⟩
      have hout_empty : IsEmpty (outSym ⊕ outAux) := ⟨fun q => match q with
        | Sum.inl k => (pieceStepOrd_lt_of_add_width_lt p m J (j + 1) _ hl k.1).not_ge k.2
        | Sum.inr x => hl.not_ge (houtAux_iff x.1 ▸ x.2)⟩
      exact ⟨1, Or.inl rfl, LevelTri.ofEmpty _ _ hin_empty hout_empty _ _ _⟩

/-- Coordinate index type for a component exchange schedule of length `L`. -/
abbrev ExchIdx (m L : ℕ) := Fin (2 * m + 1) ⊕ (Fin L × Fin m)

/-- Output block ordering on `ExchIdx m ks.length`:
increases (`d = false`) come strictly before `0` (`-(ks.length) + i`), symmetric block is at `0`,
decreases (`d = true`) come strictly after `0` (`+(ks.length) - i`). -/
def exchOrd {Cls : Type} {m : ℕ} (ks : List (Keys Cls)) : ExchIdx m ks.length → ℤ
  | Sum.inl _ => 0
  | Sum.inr (i, _) =>
    if (ks.get i).2.1 then (ks.length : ℤ) - (i.val : ℤ)
    else -(ks.length : ℤ) + (i.val : ℤ)

lemma exchOrd_bounds {Cls : Type} {m : ℕ} (ks : List (Keys Cls)) (q : ExchIdx m ks.length) :
    -(ks.length : ℤ) ≤ exchOrd ks q ∧ exchOrd ks q ≤ (ks.length : ℤ) := by
  rcases q with k | ⟨i, x⟩
  · simp [exchOrd]
  · dsimp only [exchOrd]
    have hi := i.isLt
    split_ifs <;> omega

lemma exchOrd_cons_tail {Cls : Type} {m : ℕ} (key : Keys Cls) (ks : List (Keys Cls))
    (q : ExchIdx m ks.length) :
    exchOrd (key :: ks) (match q with | Sum.inl k => Sum.inl k | Sum.inr (i, x) => Sum.inr (i.succ, x)) =
      exchOrd ks q := by
  rcases q with k | ⟨i, x⟩
  · rfl
  · simp only [exchOrd, List.length_cons, List.get_eq_getElem, List.getElem_cons_succ, Fin.val_succ]
    split_ifs <;> push_cast <;> omega

/-- Order-level transition step matching `FilteredExchange.Transition`. -/
def OrdStep {F : CyclotomicFieldData} {N : ℕ} {Cls : Type} [DecidableEq Cls]
    (t a b : Fin N → ℕ) (cls : F.G × Fin N → Cls) (m J : ℕ) (C : Finset F.G)
    (key : Keys Cls) (U V : F.G × Fin N → Fin (2 * m + 1) → ℝ) : Prop :=
  let (j, d, c) := key
  ∀ s : F.G × Fin N,
    if d then
      ∃ down : ℕ, (a s.2 ≠ 0 ∧ cls s = c → down = j) ∧
        U s = pieceStepOrd (data t a b C s) m J (j + 1) down ∧
        V s = pieceStepOrd (data t a b C s) m J (j + 1) (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else down)
    else
      ∃ up : ℕ, (a s.2 ≠ 0 ∧ cls s = c → up = j) ∧
        U s = pieceStepOrd (data t a b C s) m J up j ∧
        V s = pieceStepOrd (data t a b C s) m J (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else up) j

/-- Full schedule `OrdStep` path from constant `center` to `target`! -/
theorem interlaced_ordPath {F : CyclotomicFieldData} {N m J : ℕ} {Cls : Type} [DecidableEq Cls]
    (t a b : Fin N → ℕ) (cls : F.G × Fin N → Cls) (C : Finset F.G)
    (hJ : 1 ≤ J) (hab : ∀ i, a i ≤ b i)
    (cs : List Cls) (hn : cs.Nodup) (hs : cs.toFinset = markedClassesIn F a cls C) :
    Path (OrdStep t a b cls m J C)
      (fun s _ => (data t a b C s).center m)
      ((List.range J).flatMap (roundKeys cs))
      (fun s k => (data t a b C s).target k) := by
  let bnd (j : ℕ) : F.G × Fin N → Fin (2 * m + 1) → ℝ :=
    fun s k => pieceStepOrd (data t a b C s) m J j j k
  let ph (j : ℕ) (dec : Bool) (D : Finset Cls) : F.G × Fin N → Fin (2 * m + 1) → ℝ :=
    fun s k =>
      let u := if a s.2 ≠ 0 ∧ cls s ∈ D then j + 1 else j
      if dec then pieceStepOrd (data t a b C s) m J (j + 1) u k
      else pieceStepOrd (data t a b C s) m J u j k
  have htrans : ∀ j d D c, c ∉ D → OrdStep t a b cls m J C (j, d, c) (ph j d D) (ph j d (insert c D)) := by
    intro j d D c hc s
    let u := if a s.2 ≠ 0 ∧ cls s ∈ D then j + 1 else j
    have hu : a s.2 ≠ 0 ∧ cls s = c → u = j := fun h => by simp [u, h.2, hc]
    have hi : (if a s.2 ≠ 0 ∧ cls s ∈ insert c D then j + 1 else j) =
        (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else u) := by
      by_cases hz : a s.2 = 0
      · simp [u, hz]
      by_cases he : cls s = c <;> simp [u, hz, he]
    cases d
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨u, hu, funext fun k => by dsimp only [ph]; simp [u],
        funext fun k => by dsimp only [ph]; simp only [Bool.false_eq_true, ↓reduceIte, hi]⟩
    · simp only [↓reduceIte]
      exact ⟨u, hu, funext fun k => by dsimp only [ph]; simp [u],
        funext fun k => by dsimp only [ph]; simp only [↓reduceIte, hi]⟩
  have hph_comp : ∀ j d, ph j d (markedClassesIn F a cls C) =
      fun s k => pieceStepOrd (data t a b C s) m J (j + 1) (if d then j + 1 else j) k := by
    intro j d
    funext s k
    by_cases hm : a s.2 ≠ 0 ∧ cls s ∈ markedClassesIn F a cls C
    · cases d <;> simp [ph, hm]
    · have hzero : (data t a b C s).a = 0 := by
        by_cases hsc : s.1 ∈ C
        · by_cases ha : a s.2 = 0
          · simp [data, hsc, ha]
          · exact (hm ⟨ha, Finset.mem_image.mpr ⟨s, by simp [hsc, ha], rfl⟩⟩).elim
        · simp [data, hsc]
      have hz : ∀ r x, (data t a b C s).ramp m J r x = 0 := fun r x => by
        simp [Piece.ramp, hzero, min_eq_left ((data t a b C s).width_nonneg m J r)]
      have he : ∀ u₁ d₁ u₂ d₂, pieceStepOrd (data t a b C s) m J u₁ d₁ k =
          pieceStepOrd (data t a b C s) m J u₂ d₂ k := fun u₁ d₁ u₂ d₂ => by
        unfold pieceStepOrd Piece.above Piece.below; simp only [hz]
      cases d <;> simp only [ph, ite_eq_right hm, Bool.false_eq_true, ↓reduceIte] <;> exact he _ _ _ _
  have hround : ∀ j, Path (OrdStep t a b cls m J C) (bnd j) (roundKeys cs j) (bnd (j + 1)) := fun j => by
    have hup := path_finset (ph j false) (fun c => (j, false, c)) (htrans j false) (List.nodup_reverse.mpr hn)
    rw [List.reverse_reverse, List.toFinset_reverse, hs, hph_comp] at hup
    have hdn := path_finset (ph j true) (fun c => (j, true, c)) (htrans j true) (List.nodup_reverse.mpr hn)
    rw [List.reverse_reverse, List.toFinset_reverse, hs, hph_comp] at hdn
    have hup0 : ph j false ∅ = bnd j := by funext s k; simp [ph, bnd]
    have hdn0 : ph j true ∅ = fun s k => pieceStepOrd (data t a b C s) m J (j + 1) j k := by
      funext s k; simp [ph]
    rw [hup0] at hup; rw [hdn0] at hdn
    exact hup.append hdn
  have hfull := path_range bnd (roundKeys cs) hround J
  have hstart : bnd 0 = fun s _ => (data t a b C s).center m :=
    funext fun s => funext fun k => pieceStepOrd_zero _ m J k
  have hfin : bnd J = fun s k => (data t a b C s).target k :=
    funext fun s => funext fun k => pieceStepOrd_finish _ m J hJ
      (by by_cases hsc : s.1 ∈ C <;> simp [data, hsc, hab]) k
  rwa [hstart, hfin] at hfull

/-- Explicit auxiliary order profile for step `key = (j, d, c)` (`src = true` for input, `false` for output). -/
def keyAuxOrd {F : CyclotomicFieldData} {N : ℕ} {Cls : Type} [DecidableEq Cls]
    (t a b : Fin N → ℕ) (cls : F.G × Fin N → Cls) (m J : ℕ) (C : Finset F.G)
    (src : Bool) (key : Keys Cls) (x : Fin m) (s : F.G × Fin N) : ℝ :=
  exchPieceVal F t a b cls m J C key.2.2 key.2.1 x (if src then key.1 + 1 else key.1)
    (if key.2.1 then key.1 + 1 else key.1) s

/-- 2-block right refinement: if `M₁ : Matrix I (A ⊕ B) E` triangularizes to `(A < B)` with
output basis `fromBlocks E_A 0 0 E_B` (det `d₁`), and `M₂ : Matrix B B' E` triangularizes `E_B`
into blocks `blk₂ : B' → ℤ` all strictly greater than `c₀` (det `d₂`), then
`M₁ * fromBlocks 1 0 0 M₂` triangularizes into `Sum.elim (fun _ => c₀) blk₂` with det `d₂ * d₁`! -/
lemma LevelTri.composeRightBlock {E : Type*} [Field E] {I A B B' : Type*}
    [Fintype I] [Fintype A] [Fintype B] [Fintype B']
    [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq B']
    {inAct actA actB actB' : Type*}
    [Fintype inAct] [Fintype actA] [Fintype actB] [Fintype actB']
    [DecidableEq inAct] [DecidableEq actA] [DecidableEq actB] [DecidableEq actB']
    {M₁ : Matrix I (A ⊕ B) E} {E_in : Matrix inAct I E}
    {E_A : Matrix actA A E} {E_B : Matrix actB B E} {d₁ : E}
    (h₁ : LevelTri M₁ (Sum.elim (fun _ => (0 : ℤ)) (fun _ => (1 : ℤ)))
      (Sum.elim (fun _ => (0 : ℤ)) (fun _ => (1 : ℤ)))
      E_in (Matrix.fromBlocks E_A 0 0 E_B) d₁)
    {M₂ : Matrix B B' E} {blk₂ : B' → ℤ} {outBlk₂ : actB' → ℤ}
    {E_B' : Matrix actB' B' E} {d₂ : E}
    (h₂ : LevelTri M₂ blk₂ outBlk₂ E_B E_B' d₂)
    {c₀ : ℤ} (hc₀_col : ∀ b', c₀ < blk₂ b') (hc₀_out : ∀ j, c₀ < outBlk₂ j) :
    LevelTri (M₁ * Matrix.fromBlocks (1 : Matrix A A E) 0 0 M₂)
      (Sum.elim (fun _ => c₀) blk₂) (Sum.elim (fun _ => c₀) outBlk₂)
      E_in (Matrix.fromBlocks E_A 0 0 E_B') (d₂ * d₁) := by
  obtain ⟨e₁, T₁, T₁_inv, hT₁, hT₁', hdet₁, hup₁, hdiag₁⟩ := h₁
  obtain ⟨e₂, T₂, T₂_inv, hT₂, hT₂', hdet₂, hup₂, hdiag₂⟩ := h₂
  let S₂ : Matrix (actA ⊕ actB') (actA ⊕ actB) E := Matrix.fromBlocks 1 0 0 T₂
  let S₂_inv : Matrix (actA ⊕ actB) (actA ⊕ actB') E := Matrix.fromBlocks 1 0 0 T₂_inv
  let e_mid : (actA ⊕ actB') ≃ (actA ⊕ actB) := Equiv.sumCongr (Equiv.refl actA) e₂
  let e_tot : (actA ⊕ actB') ≃ inAct := e_mid.trans e₁
  have hSS : S₂ * S₂_inv = 1 := by
    dsimp only [S₂, S₂_inv]; rw [Matrix.fromBlocks_multiply]; simp [hT₂, Matrix.fromBlocks_one]
  have hS'S : S₂_inv * S₂ = 1 := by
    dsimp only [S₂, S₂_inv]; rw [Matrix.fromBlocks_multiply]; simp [hT₂', Matrix.fromBlocks_one]
  let A₁ : Matrix (actA ⊕ actB) (A ⊕ B) E := T₁ * (E_in * M₁)
  have hprod : (S₂ * T₁) * (E_in * (M₁ * Matrix.fromBlocks (1 : Matrix A A E) 0 0 M₂)) =
      S₂ * (A₁ * Matrix.fromBlocks (1 : Matrix A A E) 0 0 M₂) := by
    dsimp only [A₁]; simp only [Matrix.mul_assoc]
  refine ⟨e_tot, S₂ * T₁, T₁_inv * S₂_inv, ?_, ?_, ?_, ?_, ?_⟩
  · calc (S₂ * T₁) * (T₁_inv * S₂_inv) = S₂ * (T₁ * T₁_inv) * S₂_inv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hT₁, Matrix.mul_one, hSS]
  · calc (T₁_inv * S₂_inv) * (S₂ * T₁) = T₁_inv * (S₂_inv * S₂) * T₁ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS'S, Matrix.mul_one, hT₁']
  · have hsub : (S₂ * T₁).submatrix id e_tot =
        (Matrix.fromBlocks (1 : Matrix actA actA E) 0 0 (T₂.submatrix id e₂)) *
        ((T₁.submatrix id e₁).reindex e_mid.symm e_mid.symm) := by
      ext x y
      simp only [S₂, e_tot, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.reindex_apply,
        Equiv.trans_apply]
      rw [← Equiv.sum_comp e_mid, Fintype.sum_sum_type, Fintype.sum_sum_type]
      rcases x with x | x <;> simp [e_mid, Matrix.one_apply]
    rw [hsub, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, hdet₂,
      Matrix.det_reindex_self, hdet₁]
  · intro q col hlt
    rw [hprod]
    rcases q with a | j <;> rcases col with ca | cb
    · exfalso; simp at hlt
    · -- `Sum.inl a` vs `Sum.inr cb`: `A₁ (Sum.inl a) (Sum.inr b) = 0` for all `b : B`!
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h0r : ∑ b : actB, S₂ (Sum.inl a) (Sum.inr b) *
          (A₁ * Matrix.fromBlocks (1 : Matrix A A E) 0 0 M₂) (Sum.inr b) (Sum.inr cb) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [S₂]
      rw [h0r, add_zero, Finset.sum_eq_single a]
      · simp only [S₂, Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq, one_mul,
          Matrix.mul_apply, Fintype.sum_sum_type]
        have h0a : ∑ x : A, A₁ (Sum.inl a) (Sum.inl x) *
            Matrix.fromBlocks (1 : Matrix A A E) 0 0 M₂ (Sum.inl x) (Sum.inr cb) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp
        have h0b : ∑ y : B, A₁ (Sum.inl a) (Sum.inr y) *
            Matrix.fromBlocks (1 : Matrix A A E) 0 0 M₂ (Sum.inr y) (Sum.inr cb) = 0 :=
          Finset.sum_eq_zero fun y _ => by
            rw [show A₁ (Sum.inl a) (Sum.inr y) = 0 from hup₁ (Sum.inl a) (Sum.inr y) (by simp), zero_mul]
        rw [h0a, h0b, add_zero]
      · intro a' _ ha'; simp [S₂, ha'.symm]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · exfalso; simp only [Sum.elim_inr, Sum.elim_inl] at hlt; exact (hc₀_out j).not_gt hlt
    · -- `Sum.inr j` vs `Sum.inr cb`, `outBlk₂ j < blk₂ cb`
      simp only [Sum.elim_inr] at hlt
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h0l : ∑ a : actA, S₂ (Sum.inr j) (Sum.inl a) *
          (A₁ * Matrix.fromBlocks (1 : Matrix A A E) 0 0 M₂) (Sum.inl a) (Sum.inr cb) = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [S₂]
      rw [h0l, zero_add]
      have heq : (∑ b : actB, S₂ (Sum.inr j) (Sum.inr b) *
          (A₁ * Matrix.fromBlocks (1 : Matrix A A E) 0 0 M₂) (Sum.inr b) (Sum.inr cb)) =
          (T₂ * (E_B * M₂)) j cb := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [S₂, Matrix.fromBlocks_apply₂₂]
        congr 1
        rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
        have h0a : ∑ x : A, A₁ (Sum.inr b) (Sum.inl x) *
            Matrix.fromBlocks (1 : Matrix A A E) 0 0 M₂ (Sum.inl x) (Sum.inr cb) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp
        rw [h0a, zero_add]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Matrix.fromBlocks_apply₂₂]
        rw [show A₁ (Sum.inr b) (Sum.inr y) = E_B b y from by
          simpa using hdiag₁ (Sum.inr b) (Sum.inr y) rfl]
      rw [heq]; exact hup₂ j cb hlt
  · intro q col heq
    rw [hprod]
    rcases q with a | j <;> rcases col with ca | cb
    · -- `Sum.inl a` vs `Sum.inl ca`
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h0r : ∑ b : actB, S₂ (Sum.inl a) (Sum.inr b) *
          (A₁ * Matrix.fromBlocks (1 : Matrix A A E) 0 0 M₂) (Sum.inr b) (Sum.inl ca) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [S₂]
      rw [h0r, add_zero, Finset.sum_eq_single a]
      · simp only [S₂, Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq, one_mul,
          Matrix.mul_apply, Fintype.sum_sum_type]
        have h0b : ∑ y : B, A₁ (Sum.inl a) (Sum.inr y) *
            Matrix.fromBlocks (1 : Matrix A A E) 0 0 M₂ (Sum.inr y) (Sum.inl ca) = 0 :=
          Finset.sum_eq_zero fun y _ => by simp
        rw [h0b, add_zero, Finset.sum_eq_single ca]
        · simp only [Matrix.one_apply_eq, mul_one]
          simpa using hdiag₁ (Sum.inl a) (Sum.inl ca) rfl
        · intro x _ hx; simp [hx]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro a' _ ha'; simp [S₂, ha'.symm]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · exfalso; simp only [Sum.elim_inl, Sum.elim_inr] at heq; exact (hc₀_col cb).ne heq
    · exfalso; simp only [Sum.elim_inr, Sum.elim_inl] at heq; exact (hc₀_out j).ne' heq
    · -- `Sum.inr j` vs `Sum.inr cb`, `outBlk₂ j = blk₂ cb`
      simp only [Sum.elim_inr] at heq
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h0l : ∑ a : actA, S₂ (Sum.inr j) (Sum.inl a) *
          (A₁ * Matrix.fromBlocks (1 : Matrix A A E) 0 0 M₂) (Sum.inl a) (Sum.inr cb) = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [S₂]
      rw [h0l, zero_add]
      have heq' : (∑ b : actB, S₂ (Sum.inr j) (Sum.inr b) *
          (A₁ * Matrix.fromBlocks (1 : Matrix A A E) 0 0 M₂) (Sum.inr b) (Sum.inr cb)) =
          (T₂ * (E_B * M₂)) j cb := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [S₂, Matrix.fromBlocks_apply₂₂]
        congr 1
        rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
        have h0a : ∑ x : A, A₁ (Sum.inr b) (Sum.inl x) *
            Matrix.fromBlocks (1 : Matrix A A E) 0 0 M₂ (Sum.inl x) (Sum.inr cb) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp
        rw [h0a, zero_add]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Matrix.fromBlocks_apply₂₂]
        rw [show A₁ (Sum.inr b) (Sum.inr y) = E_B b y from by
          simpa using hdiag₁ (Sum.inr b) (Sum.inr y) rfl]
      rw [heq', hdiag₂ j cb heq]; simp

/-- 2-block left refinement: dual of `composeRightBlock` when `M₂ : Matrix A A' E` refines the
first block `A` into `blk₂ : A' → ℤ` strictly below `c₀`! -/
lemma LevelTri.composeLeftBlock {E : Type*} [Field E] {I A A' B : Type*}
    [Fintype I] [Fintype A] [Fintype A'] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq A'] [DecidableEq B]
    {inAct actA actA' actB : Type*}
    [Fintype inAct] [Fintype actA] [Fintype actA'] [Fintype actB]
    [DecidableEq inAct] [DecidableEq actA] [DecidableEq actA'] [DecidableEq actB]
    {M₁ : Matrix I (A ⊕ B) E} {E_in : Matrix inAct I E}
    {E_A : Matrix actA A E} {E_B : Matrix actB B E} {d₁ : E}
    (h₁ : LevelTri M₁ (Sum.elim (fun _ => (0 : ℤ)) (fun _ => (1 : ℤ)))
      (Sum.elim (fun _ => (0 : ℤ)) (fun _ => (1 : ℤ)))
      E_in (Matrix.fromBlocks E_A 0 0 E_B) d₁)
    {M₂ : Matrix A A' E} {blk₂ : A' → ℤ} {outBlk₂ : actA' → ℤ}
    {E_A' : Matrix actA' A' E} {d₂ : E}
    (h₂ : LevelTri M₂ blk₂ outBlk₂ E_A E_A' d₂)
    {c₀ : ℤ} (hc₀_col : ∀ a', blk₂ a' < c₀) (hc₀_out : ∀ j, outBlk₂ j < c₀) :
    LevelTri (M₁ * Matrix.fromBlocks M₂ 0 0 (1 : Matrix B B E))
      (Sum.elim blk₂ (fun _ => c₀)) (Sum.elim outBlk₂ (fun _ => c₀))
      E_in (Matrix.fromBlocks E_A' 0 0 E_B) (d₂ * d₁) := by
  obtain ⟨e₁, T₁, T₁_inv, hT₁, hT₁', hdet₁, hup₁, hdiag₁⟩ := h₁
  obtain ⟨e₂, T₂, T₂_inv, hT₂, hT₂', hdet₂, hup₂, hdiag₂⟩ := h₂
  let S₂ : Matrix (actA' ⊕ actB) (actA ⊕ actB) E := Matrix.fromBlocks T₂ 0 0 1
  let S₂_inv : Matrix (actA ⊕ actB) (actA' ⊕ actB) E := Matrix.fromBlocks T₂_inv 0 0 1
  let e_mid : (actA' ⊕ actB) ≃ (actA ⊕ actB) := Equiv.sumCongr e₂ (Equiv.refl actB)
  let e_tot : (actA' ⊕ actB) ≃ inAct := e_mid.trans e₁
  have hSS : S₂ * S₂_inv = 1 := by
    dsimp only [S₂, S₂_inv]; rw [Matrix.fromBlocks_multiply]; simp [hT₂, Matrix.fromBlocks_one]
  have hS'S : S₂_inv * S₂ = 1 := by
    dsimp only [S₂, S₂_inv]; rw [Matrix.fromBlocks_multiply]; simp [hT₂', Matrix.fromBlocks_one]
  let A₁ : Matrix (actA ⊕ actB) (A ⊕ B) E := T₁ * (E_in * M₁)
  have hprod : (S₂ * T₁) * (E_in * (M₁ * Matrix.fromBlocks M₂ 0 0 (1 : Matrix B B E))) =
      S₂ * (A₁ * Matrix.fromBlocks M₂ 0 0 (1 : Matrix B B E)) := by
    dsimp only [A₁]; simp only [Matrix.mul_assoc]
  refine ⟨e_tot, S₂ * T₁, T₁_inv * S₂_inv, ?_, ?_, ?_, ?_, ?_⟩
  · calc (S₂ * T₁) * (T₁_inv * S₂_inv) = S₂ * (T₁ * T₁_inv) * S₂_inv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hT₁, Matrix.mul_one, hSS]
  · calc (T₁_inv * S₂_inv) * (S₂ * T₁) = T₁_inv * (S₂_inv * S₂) * T₁ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS'S, Matrix.mul_one, hT₁']
  · have hsub : (S₂ * T₁).submatrix id e_tot =
        (Matrix.fromBlocks (T₂.submatrix id e₂) 0 0 (1 : Matrix actB actB E)) *
        ((T₁.submatrix id e₁).reindex e_mid.symm e_mid.symm) := by
      ext x y
      simp only [S₂, e_tot, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.reindex_apply,
        Equiv.trans_apply]
      rw [← Equiv.sum_comp e_mid, Fintype.sum_sum_type, Fintype.sum_sum_type]
      rcases x with x | x <;> simp [e_mid, Matrix.one_apply]
    rw [hsub, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, hdet₂,
      Matrix.det_reindex_self, hdet₁]
  · intro q col hlt
    rw [hprod]
    rcases q with j | b <;> rcases col with ca | cb
    · -- `Sum.inl j` vs `Sum.inl ca`, `outBlk₂ j < blk₂ ca`
      simp only [Sum.elim_inl] at hlt
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h0r : ∑ b : actB, S₂ (Sum.inl j) (Sum.inr b) *
          (A₁ * Matrix.fromBlocks M₂ 0 0 (1 : Matrix B B E)) (Sum.inr b) (Sum.inl ca) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [S₂]
      rw [h0r, add_zero]
      have heq : (∑ a : actA, S₂ (Sum.inl j) (Sum.inl a) *
          (A₁ * Matrix.fromBlocks M₂ 0 0 (1 : Matrix B B E)) (Sum.inl a) (Sum.inl ca)) =
          (T₂ * (E_A * M₂)) j ca := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [S₂, Matrix.fromBlocks_apply₁₁]
        congr 1
        rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
        have h0b : ∑ y : B, A₁ (Sum.inl a) (Sum.inr y) *
            Matrix.fromBlocks M₂ 0 0 (1 : Matrix B B E) (Sum.inr y) (Sum.inl ca) = 0 :=
          Finset.sum_eq_zero fun y _ => by simp
        rw [h0b, add_zero]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Matrix.fromBlocks_apply₁₁]
        rw [show A₁ (Sum.inl a) (Sum.inl x) = E_A a x from by
          simpa using hdiag₁ (Sum.inl a) (Sum.inl x) rfl]
      rw [heq]; exact hup₂ j ca hlt
    · -- `Sum.inl j` vs `Sum.inr cb`: `A₁ (Sum.inl a) (Sum.inr y) = 0`!
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h0r : ∑ b : actB, S₂ (Sum.inl j) (Sum.inr b) *
          (A₁ * Matrix.fromBlocks M₂ 0 0 (1 : Matrix B B E)) (Sum.inr b) (Sum.inr cb) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [S₂]
      rw [h0r, add_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      have h0 : (A₁ * Matrix.fromBlocks M₂ 0 0 (1 : Matrix B B E)) (Sum.inl a) (Sum.inr cb) = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        have h0a : ∑ x : A, A₁ (Sum.inl a) (Sum.inl x) *
            Matrix.fromBlocks M₂ 0 0 (1 : Matrix B B E) (Sum.inl x) (Sum.inr cb) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp
        rw [h0a, zero_add, Finset.sum_eq_single cb]
        · rw [show A₁ (Sum.inl a) (Sum.inr cb) = 0 from hup₁ (Sum.inl a) (Sum.inr cb) (by simp), zero_mul]
        · intro y _ hy; simp [hy]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [h0, mul_zero]
    · exfalso; simp only [Sum.elim_inr, Sum.elim_inl] at hlt; exact (hc₀_col ca).not_gt hlt
    · exfalso; simp at hlt
  · intro q col heq
    rw [hprod]
    rcases q with j | b <;> rcases col with ca | cb
    · simp only [Sum.elim_inl] at heq
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h0r : ∑ b : actB, S₂ (Sum.inl j) (Sum.inr b) *
          (A₁ * Matrix.fromBlocks M₂ 0 0 (1 : Matrix B B E)) (Sum.inr b) (Sum.inl ca) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [S₂]
      rw [h0r, add_zero]
      have heq' : (∑ a : actA, S₂ (Sum.inl j) (Sum.inl a) *
          (A₁ * Matrix.fromBlocks M₂ 0 0 (1 : Matrix B B E)) (Sum.inl a) (Sum.inl ca)) =
          (T₂ * (E_A * M₂)) j ca := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [S₂, Matrix.fromBlocks_apply₁₁]
        congr 1
        rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
        have h0b : ∑ y : B, A₁ (Sum.inl a) (Sum.inr y) *
            Matrix.fromBlocks M₂ 0 0 (1 : Matrix B B E) (Sum.inr y) (Sum.inl ca) = 0 :=
          Finset.sum_eq_zero fun y _ => by simp
        rw [h0b, add_zero]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Matrix.fromBlocks_apply₁₁]
        rw [show A₁ (Sum.inl a) (Sum.inl x) = E_A a x from by
          simpa using hdiag₁ (Sum.inl a) (Sum.inl x) rfl]
      rw [heq', hdiag₂ j ca heq]; simp
    · exfalso; simp only [Sum.elim_inl, Sum.elim_inr] at heq; exact (hc₀_out j).ne heq
    · exfalso; simp only [Sum.elim_inr, Sum.elim_inl] at heq; exact (hc₀_col ca).ne' heq
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h0l : ∑ a : actA, S₂ (Sum.inr b) (Sum.inl a) *
          (A₁ * Matrix.fromBlocks M₂ 0 0 (1 : Matrix B B E)) (Sum.inl a) (Sum.inr cb) = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [S₂]
      rw [h0l, zero_add, Finset.sum_eq_single b]
      · simp only [S₂, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, one_mul,
          Matrix.mul_apply, Fintype.sum_sum_type]
        have h0a : ∑ x : A, A₁ (Sum.inr b) (Sum.inl x) *
            Matrix.fromBlocks M₂ 0 0 (1 : Matrix B B E) (Sum.inl x) (Sum.inr cb) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp
        rw [h0a, zero_add, Finset.sum_eq_single cb]
        · simp only [Matrix.one_apply_eq, mul_one]
          simpa using hdiag₁ (Sum.inr b) (Sum.inr cb) rfl
        · intro y _ hy; simp [hy]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro b' _ hb'; simp [S₂, hb'.symm]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- 2-block parallel product `fromBlocks M₁ 0 0 M₂` with independent block orders `blk₁, blk₂`. -/
lemma LevelTri.fromBlocksDiag {E : Type*} [Field E] {I₁ I₂ J₁ J₂ α : Type*}
    [Fintype I₁] [Fintype I₂] [Fintype J₁] [Fintype J₂]
    [DecidableEq I₁] [DecidableEq I₂] [DecidableEq J₁] [DecidableEq J₂] [LinearOrder α]
    {inAct₁ inAct₂ outAct₁ outAct₂ : Type*}
    [Fintype inAct₁] [Fintype inAct₂] [Fintype outAct₁] [Fintype outAct₂]
    [DecidableEq inAct₁] [DecidableEq inAct₂] [DecidableEq outAct₁] [DecidableEq outAct₂]
    {M₁ : Matrix I₁ J₁ E} {M₂ : Matrix I₂ J₂ E}
    {blk₁ : J₁ → α} {blk₂ : J₂ → α} {outBlk₁ : outAct₁ → α} {outBlk₂ : outAct₂ → α}
    {E_in₁ : Matrix inAct₁ I₁ E} {E_in₂ : Matrix inAct₂ I₂ E}
    {E_out₁ : Matrix outAct₁ J₁ E} {E_out₂ : Matrix outAct₂ J₂ E}
    {d₁ d₂ : E}
    (h₁ : LevelTri M₁ blk₁ outBlk₁ E_in₁ E_out₁ d₁)
    (h₂ : LevelTri M₂ blk₂ outBlk₂ E_in₂ E_out₂ d₂) :
    LevelTri (Matrix.fromBlocks M₁ 0 0 M₂) (Sum.elim blk₁ blk₂) (Sum.elim outBlk₁ outBlk₂)
      (Matrix.fromBlocks E_in₁ 0 0 E_in₂) (Matrix.fromBlocks E_out₁ 0 0 E_out₂) (d₁ * d₂) := by
  obtain ⟨e₁, T₁, T₁_inv, hT₁, hT₁', hdet₁, hup₁, hdiag₁⟩ := h₁
  obtain ⟨e₂, T₂, T₂_inv, hT₂, hT₂', hdet₂, hup₂, hdiag₂⟩ := h₂
  have hprod : Matrix.fromBlocks T₁ 0 0 T₂ *
      (Matrix.fromBlocks E_in₁ 0 0 E_in₂ * Matrix.fromBlocks M₁ 0 0 M₂) =
      Matrix.fromBlocks (T₁ * (E_in₁ * M₁)) 0 0 (T₂ * (E_in₂ * M₂)) := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp
  refine ⟨Equiv.sumCongr e₁ e₂, Matrix.fromBlocks T₁ 0 0 T₂, Matrix.fromBlocks T₁_inv 0 0 T₂_inv,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.fromBlocks_multiply]; simp [hT₁, hT₂, Matrix.fromBlocks_one]
  · rw [Matrix.fromBlocks_multiply]; simp [hT₁', hT₂', Matrix.fromBlocks_one]
  · have hsub : (Matrix.fromBlocks T₁ 0 0 T₂).submatrix id (Equiv.sumCongr e₁ e₂) =
        Matrix.fromBlocks (T₁.submatrix id e₁) 0 0 (T₂.submatrix id e₂) := by
      ext a b; rcases a with a | a <;> rcases b with b | b <;> simp
    rw [hsub, Matrix.det_fromBlocks_zero₂₁, hdet₁, hdet₂]
  · intro q col hlt
    rw [hprod]
    rcases q with j | j <;> rcases col with col | col
    · exact hup₁ j col hlt
    · simp
    · simp
    · exact hup₂ j col hlt
  · intro q col heq
    rw [hprod]
    rcases q with j | j <;> rcases col with col | col
    · exact hdiag₁ j col heq
    · simp
    · simp
    · exact hdiag₂ j col heq

/-- Congruence helper for `LevelTri` avoiding `DecidableEq`/`Fintype` instance clashes in `convert`. -/
lemma LevelTri.congr {E : Type*} [Field E] {I J α : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [LinearOrder α]
    {M M' : Matrix I J E} {blk blk' : J → α}
    {inAct outAct : Type*} [Fintype inAct] [Fintype outAct]
    [DecidableEq inAct] [DecidableEq outAct]
    {outBlk outBlk' : outAct → α}
    {E_in E_in' : Matrix inAct I E} {E_out E_out' : Matrix outAct J E} {d d' : E}
    (hM : M = M') (hblk : blk = blk') (hout : outBlk = outBlk')
    (hEin : E_in = E_in') (hEout : E_out = E_out') (hd : d = d')
    (h : LevelTri M blk outBlk E_in E_out d) :
    LevelTri M' blk' outBlk' E_in' E_out' d' := by
  subst hM hblk hout hEin hEout hd; exact h

/-- **Full component exchange matrix** built inductively along any `OrdStep` path `ks`:
invertible over `E`, uniform Euclidean operator norm `≤ 4 ^ ks.length`, and exact `±1` level
transition determinants at every `(s, l)`! -/
theorem exists_componentExchangeMat {E : Type*} [Field E] {F : CyclotomicFieldData} {N m J : ℕ}
    {Cls : Type} [DecidableEq Cls]
    (t a b : Fin N → ℕ) (cls : F.G × Fin N → Cls) (C : Finset F.G)
    (S_cls S_inv : Cls → Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E)
    (hS_mul : ∀ c, S_cls c * S_inv c = 1)
    (hS_inv_mul : ∀ c, S_inv c * S_cls c = 1)
    (hS_norm : ∀ (τ : E →+* ℂ) c, OpNormLe 1 1 ((S_cls c).map τ) 2)
    (hS_inv_norm : ∀ (τ : E →+* ℂ) c, OpNormLe 1 1 ((S_inv c).map τ) 2)
    (ks : List (Keys Cls))
    {U V : F.G × Fin N → Fin (2 * m + 1) → ℝ}
    (hpath : Path (OrdStep t a b cls m J C) U ks V) :
    ∃ (M M_inv : Matrix (ExchIdx m ks.length) (ExchIdx m ks.length) E),
      M * M_inv = 1 ∧ M_inv * M = 1 ∧
      (∀ τ : E →+* ℂ, OpNormLe 1 1 (M.map τ) ((4 : ℝ) ^ ks.length)) ∧
      (∀ (s : F.G × Fin N) (l : ℝ),
        let inAct := {k : Fin (2 * m + 1) // l ≤ U s k} ⊕
          {ix : Fin ks.length × Fin m // l ≤ keyAuxOrd t a b cls m J C true (ks.get ix.1) ix.2 s}
        let outAct := {k : Fin (2 * m + 1) // l ≤ V s k} ⊕
          {ix : Fin ks.length × Fin m // l ≤ keyAuxOrd t a b cls m J C false (ks.get ix.1) ix.2 s}
        let E_in : Matrix inAct (ExchIdx m ks.length) E :=
          Matrix.fromBlocks (Matrix.of fun k col => S_cls (cls s) k.1 col) 0 0 (stdRows Subtype.val)
        let E_out : Matrix outAct (ExchIdx m ks.length) E :=
          Matrix.fromBlocks (Matrix.of fun k col => S_cls (cls s) k.1 col) 0 0 (stdRows Subtype.val)
        ∃ d : E, (d = 1 ∨ d = -1) ∧
          LevelTri M (exchOrd ks) (Sum.elim (fun _ => (0 : ℤ)) (fun ix => exchOrd ks (Sum.inr ix.1)))
            E_in E_out d) := by
  induction ks generalizing U with
  | nil =>
    change U = V at hpath
    subst hpath
    refine ⟨1, 1, Matrix.one_mul 1, Matrix.one_mul 1, fun τ => ?_, fun s l => ?_⟩
    · have h1 : (1 : Matrix (ExchIdx m 0) (ExchIdx m 0) E).map τ =
          (1 : Matrix (ExchIdx m 0) (ExchIdx m 0) ℂ) := by
        ext i j; simp [Matrix.one_apply]
      change OpNormLe 1 1 ((1 : Matrix (ExchIdx m 0) (ExchIdx m 0) E).map τ) ((4 : ℝ) ^ 0)
      rw [h1, pow_zero]
      exact OpNormLe.id
    · intro inAct outAct E_in E_out
      have hEmIn : IsEmpty {ix : Fin [].length × Fin m // l ≤ keyAuxOrd t a b cls m J C true ([].get ix.1) ix.2 s} :=
        ⟨fun ix => Fin.elim0 ix.1.1⟩
      have hEmOut : IsEmpty {ix : Fin [].length × Fin m // l ≤ keyAuxOrd t a b cls m J C false ([].get ix.1) ix.2 s} :=
        ⟨fun ix => Fin.elim0 ix.1.1⟩
      let eAct : inAct ≃ outAct := Equiv.sumCongr (Equiv.refl _) (Equiv.equivOfIsEmpty _ _)
      have hid := LevelTri.ofId (exchOrd [])
        (Sum.elim (fun _ => (0 : ℤ)) (fun ix => exchOrd [] (Sum.inr ix.1))) E_in (by
          intro j col hlt
          rcases j with k | ix
          · rcases col with col | ⟨i, _⟩
            · exfalso; simp [exchOrd] at hlt
            · exact Fin.elim0 i
          · exact Fin.elim0 ix.1.1)
      refine ⟨1, Or.inl rfl, (hid.reindexAct (Equiv.refl _) eAct).congr rfl rfl ?_ rfl ?_ rfl⟩
      · funext q
        rcases q with k | ix
        · rfl
        · exact Fin.elim0 ix.1.1
      · ext q col
        rcases q with k | ix
        · rcases col with col | ⟨i, _⟩
          · rfl
          · exact Fin.elim0 i
        · exact Fin.elim0 ix.1.1
  | cons key ks ih =>
    obtain ⟨W, hstep, hrest⟩ := hpath
    obtain ⟨M₂, M₂_inv, hM₂, hM₂', hM₂_norm, hM₂_tri⟩ := ih hrest
    rcases key with ⟨j, d, c⟩
    -- Input split equivalence `ExchIdx m (ks.length + 1) ≃ (Fin (2*m+1) ⊕ Fin m) ⊕ (Fin ks.length × Fin m)`
    let eInSplit : ExchIdx m (ks.length + 1) ≃ (Fin (2 * m + 1) ⊕ Fin m) ⊕ (Fin ks.length × Fin m) :=
      { toFun := fun q => match q with
          | Sum.inl k => Sum.inl (Sum.inl k)
          | Sum.inr (i, x) =>
            Fin.cases (Sum.inl (Sum.inr x)) (fun i' => Sum.inr (i', x)) i
        invFun := fun q => match q with
          | Sum.inl (Sum.inl k) => Sum.inl k
          | Sum.inl (Sum.inr x) => Sum.inr (0, x)
          | Sum.inr (i', x) => Sum.inr (i'.succ, x)
        left_inv := fun q => by
          rcases q with k | ⟨i, x⟩
          · rfl
          · refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun q => by
          rcases q with (k | x) | ⟨i', x⟩ <;> rfl }
    cases d
    · -- Increase step (`d = false`): `head_aux` moves to `inl` (rank `-(ks.length + 1) < exchOrd ks`)
      let eMid : (Fin m ⊕ Fin (2 * m + 1)) ⊕ (Fin ks.length × Fin m) ≃ Fin m ⊕ ExchIdx m ks.length :=
        Equiv.sumAssoc (Fin m) (Fin (2 * m + 1)) (Fin ks.length × Fin m)
      let eOutSplit : (Fin m ⊕ ExchIdx m ks.length) ≃ ExchIdx m (ks.length + 1) :=
        { toFun := fun q => match q with
            | Sum.inl x => Sum.inr (0, x)
            | Sum.inr (Sum.inl k) => Sum.inl k
            | Sum.inr (Sum.inr (i', x)) => Sum.inr (i'.succ, x)
          invFun := fun q => match q with
            | Sum.inl k => Sum.inr (Sum.inl k)
            | Sum.inr (i, x) => Fin.cases (Sum.inl x) (fun i' => Sum.inr (Sum.inr (i', x))) i
          left_inv := fun q => by rcases q with x | (k | ⟨i', x⟩) <;> rfl
          right_inv := fun q => by
            rcases q with k | ⟨i, x⟩
            · rfl
            · refine Fin.cases rfl (fun _ => rfl) i }
      let M₁_raw : Matrix ((Fin (2 * m + 1) ⊕ Fin m) ⊕ (Fin ks.length × Fin m))
          ((Fin m ⊕ Fin (2 * m + 1)) ⊕ (Fin ks.length × Fin m)) E :=
        Matrix.fromBlocks (symIncMat (S_cls c)) 0 0 1
      let M₁_raw_inv : Matrix ((Fin m ⊕ Fin (2 * m + 1)) ⊕ (Fin ks.length × Fin m))
          ((Fin (2 * m + 1) ⊕ Fin m) ⊕ (Fin ks.length × Fin m)) E :=
        Matrix.fromBlocks (symIncMatInv (S_cls c)) 0 0 1
      let M₁ : Matrix (ExchIdx m (ks.length + 1)) (Fin m ⊕ ExchIdx m ks.length) E :=
        M₁_raw.reindex eInSplit.symm eMid
      let M₁_inv : Matrix (Fin m ⊕ ExchIdx m ks.length) (ExchIdx m (ks.length + 1)) E :=
        M₁_raw_inv.reindex eMid eInSplit.symm
      let M_tail : Matrix (Fin m ⊕ ExchIdx m ks.length) (Fin m ⊕ ExchIdx m ks.length) E :=
        Matrix.fromBlocks 1 0 0 M₂
      let M_tail_inv : Matrix (Fin m ⊕ ExchIdx m ks.length) (Fin m ⊕ ExchIdx m ks.length) E :=
        Matrix.fromBlocks 1 0 0 M₂_inv
      let M : Matrix (ExchIdx m (ks.length + 1)) (ExchIdx m (ks.length + 1)) E :=
        (M₁ * M_tail).submatrix id eOutSplit.symm
      let M_inv : Matrix (ExchIdx m (ks.length + 1)) (ExchIdx m (ks.length + 1)) E :=
        (M_tail_inv * M₁_inv).submatrix eOutSplit.symm id
      have hM₁_mul : M₁ * M₁_inv = 1 := by
        dsimp only [M₁, M₁_inv]
        rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
        have hraw : M₁_raw * M₁_raw_inv = 1 := by
          dsimp only [M₁_raw, M₁_raw_inv]; rw [Matrix.fromBlocks_multiply]
          simp [symIncMat_mul_inv, Matrix.fromBlocks_one]
        rw [hraw]; ext a b; simp [Matrix.one_apply]
      have hM₁_inv_mul : M₁_inv * M₁ = 1 := by
        dsimp only [M₁, M₁_inv]
        rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
        have hraw : M₁_raw_inv * M₁_raw = 1 := by
          dsimp only [M₁_raw, M₁_raw_inv]; rw [Matrix.fromBlocks_multiply]
          simp [symIncMatInv_mul, Matrix.fromBlocks_one]
        rw [hraw]; ext a b; simp [Matrix.one_apply]
      have hMt_mul : M_tail * M_tail_inv = 1 := by
        dsimp only [M_tail, M_tail_inv]; rw [Matrix.fromBlocks_multiply]
        simp [hM₂, Matrix.fromBlocks_one]
      have hMt_inv_mul : M_tail_inv * M_tail = 1 := by
        dsimp only [M_tail, M_tail_inv]; rw [Matrix.fromBlocks_multiply]
        simp [hM₂', Matrix.fromBlocks_one]
      refine ⟨M, M_inv, ?_, ?_, ?_, ?_⟩
      · dsimp only [M, M_inv]
        rw [Matrix.submatrix_mul_equiv]
        have h1 : (M₁ * M_tail) * (M_tail_inv * M₁_inv) = 1 := by
          calc (M₁ * M_tail) * (M_tail_inv * M₁_inv)
              = M₁ * (M_tail * M_tail_inv) * M₁_inv := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hMt_mul, Matrix.mul_one, hM₁_mul]
        rw [h1]; ext a b; simp [Matrix.one_apply]
      · dsimp only [M, M_inv]
        have h1 : (M_tail_inv * M₁_inv) * (M₁ * M_tail) = 1 := by
          calc (M_tail_inv * M₁_inv) * (M₁ * M_tail)
              = M_tail_inv * (M₁_inv * M₁) * M_tail := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hM₁_inv_mul, Matrix.mul_one, hMt_inv_mul]
        ext a b
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
        have h2 := congrFun (congrFun h1 (eOutSplit.symm a)) (eOutSplit.symm b)
        simpa [Matrix.mul_apply, Matrix.one_apply, eOutSplit.symm.injective.eq_iff] using h2
      · intro τ
        have hM₁_norm : OpNormLe 1 1 (M₁.map τ) 4 := by
          have hraw : OpNormLe 1 1 (M₁_raw.map τ) 4 := by
            have h1 := OpNormLe.fromBlocks_diag PosSemidef.one PosSemidef.one
              (symIncMat_opNormLe (hS_norm τ c)) (OpNormLe.id (I := Fin ks.length × Fin m) (Q := 1))
            have hmax : max (4 : ℝ) 1 = 4 := max_eq_left (by norm_num)
            have hblk1 : Matrix.fromBlocks (1 : Matrix (Fin (2 * m + 1) ⊕ Fin m) _ ℂ) 0 0
                (1 : Matrix (Fin ks.length × Fin m) _ ℂ) = 1 := Matrix.fromBlocks_one
            have hblk2 : Matrix.fromBlocks (1 : Matrix (Fin m ⊕ Fin (2 * m + 1)) _ ℂ) 0 0
                (1 : Matrix (Fin ks.length × Fin m) _ ℂ) = 1 := Matrix.fromBlocks_one
            have hmap : M₁_raw.map τ = Matrix.fromBlocks ((symIncMat (S_cls c)).map τ) 0 0 1 := by
              ext a b; rcases a with a | a <;> rcases b with b | b <;> simp [M₁_raw, Matrix.one_apply]
            rw [hblk1, hblk2, hmax, ← hmap] at h1
            exact h1
          have hre := hraw.reindex eInSplit.symm eMid
          have h1 : (1 : Matrix _ _ ℂ).reindex eInSplit.symm eInSplit.symm = 1 := by ext a b; simp [Matrix.one_apply]
          have h2 : (1 : Matrix _ _ ℂ).reindex eMid eMid = 1 := by ext a b; simp [Matrix.one_apply]
          have hm : (M₁_raw.map τ).reindex eInSplit.symm eMid = M₁.map τ := by ext a b; simp [M₁]
          rwa [h1, h2, hm] at hre
        have hMt_norm : OpNormLe 1 1 (M_tail.map τ) ((4 : ℝ) ^ ks.length) := by
          have h1 := OpNormLe.fromBlocks_diag PosSemidef.one PosSemidef.one
            (OpNormLe.id (I := Fin m) (Q := 1)) (hM₂_norm τ)
          have hmax : max (1 : ℝ) ((4 : ℝ) ^ ks.length) = (4 : ℝ) ^ ks.length :=
            max_eq_right (one_le_pow₀ (by norm_num))
          have hblk : Matrix.fromBlocks (1 : Matrix (Fin m) _ ℂ) 0 0
              (1 : Matrix (ExchIdx m ks.length) _ ℂ) = 1 := Matrix.fromBlocks_one
          have hmap : M_tail.map τ = Matrix.fromBlocks 1 0 0 (M₂.map τ) := by
            ext a b; rcases a with a | a <;> rcases b with b | b <;> simp [M_tail, Matrix.one_apply]
          rw [hblk, hmax, ← hmap] at h1
          exact h1
        have hcomp := hM₁_norm.comp hMt_norm
        rw [← Matrix.map_mul] at hcomp
        have hre := hcomp.reindex (Equiv.refl _) eOutSplit
        have h1 : (1 : Matrix (ExchIdx m (ks.length + 1)) (ExchIdx m (ks.length + 1)) ℂ).reindex
            (Equiv.refl _) (Equiv.refl _) = 1 := by ext a b; rfl
        have h2 : (1 : Matrix _ _ ℂ).reindex eOutSplit eOutSplit = 1 := by
          ext a b; simp [Matrix.reindex_apply, Matrix.one_apply, eOutSplit.symm.injective.eq_iff]
        have hm : ((M₁ * M_tail).map τ).reindex (Equiv.refl _) eOutSplit = M.map τ := by
          ext a b; rfl
        rw [h1, h2, hm] at hre
        exact hre.mono PosSemidef.one (le_of_eq (pow_succ' (4 : ℝ) ks.length).symm)
      · -- Level triangularization at `(s, l)` via `fromBlocksDiag` + `composeRightBlock`!
        intro s l
        obtain ⟨up, hup, hU_eq, hW_eq⟩ := by simpa using hstep s
        have hstep_tri := symIncMat_levelTri (J := J) t a b cls C S_cls S_inv hS_inv_mul j c s up (fun h => hup h.1 h.2) l
        obtain ⟨d₂, hd₂_pm, hrest_tri⟩ := hM₂_tri s l
        let inSym := {k : Fin (2 * m + 1) // l ≤ U s k}
        let midSym := {k : Fin (2 * m + 1) // l ≤ W s k}
        let headInAux := {x : Fin m // l ≤ keyAuxOrd t a b cls m J C true (j, false, c) x s}
        let headOutAux := {x : Fin m // l ≤ keyAuxOrd t a b cls m J C false (j, false, c) x s}
        let tailInAux := {ix : Fin ks.length × Fin m // l ≤ keyAuxOrd t a b cls m J C true (ks.get ix.1) ix.2 s}
        let tailOutAux := {ix : Fin ks.length × Fin m // l ≤ keyAuxOrd t a b cls m J C false (ks.get ix.1) ix.2 s}
        let outSym := {k : Fin (2 * m + 1) // l ≤ V s k}
        let inAct := inSym ⊕ {ix : Fin (ks.length + 1) × Fin m //
          l ≤ keyAuxOrd t a b cls m J C true (((j, false, c) :: ks).get ix.1) ix.2 s}
        let outAct := outSym ⊕ {ix : Fin (ks.length + 1) × Fin m //
          l ≤ keyAuxOrd t a b cls m J C false (((j, false, c) :: ks).get ix.1) ix.2 s}
        have hstep_tri' : LevelTri (symIncMat (S_cls c))
            (Sum.elim (fun _ => (0 : ℤ)) (fun _ => (1 : ℤ)))
            (Sum.elim (fun _ => (0 : ℤ)) (fun _ => (1 : ℤ)))
            (Matrix.fromBlocks (Matrix.of fun (k : inSym) col => S_cls (cls s) k.1 col) 0 0 (stdRows Subtype.val) :
              Matrix (inSym ⊕ headInAux) (Fin (2 * m + 1) ⊕ Fin m) E)
            (Matrix.fromBlocks (stdRows Subtype.val) 0 0 (Matrix.of fun (k : midSym) col => S_cls (cls s) k.1 col) :
              Matrix (headOutAux ⊕ midSym) (Fin m ⊕ Fin (2 * m + 1)) E) 1 := by
          have h1 : ∀ k, U s k = pieceStepOrd (data t a b C s) m J up j k := fun k => congrFun hU_eq k
          have h2 : ∀ k, W s k = pieceStepOrd (data t a b C s) m J (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else up) j k :=
            fun k => congrFun hW_eq k
          let eIS : {k : Fin (2 * m + 1) // l ≤ pieceStepOrd (data t a b C s) m J up j k} ≃ inSym :=
            { toFun := fun k => ⟨k.1, by rw [h1]; exact k.2⟩
              invFun := fun k => ⟨k.1, by rw [← h1]; exact k.2⟩
              left_inv := fun _ => Subtype.ext rfl
              right_inv := fun _ => Subtype.ext rfl }
          let eMS : {k : Fin (2 * m + 1) // l ≤ pieceStepOrd (data t a b C s) m J (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else up) j k} ≃ midSym :=
            { toFun := fun k => ⟨k.1, by rw [h2]; exact k.2⟩
              invFun := fun k => ⟨k.1, by rw [← h2]; exact k.2⟩
              left_inv := fun _ => Subtype.ext rfl
              right_inv := fun _ => Subtype.ext rfl }
          let eHAIn : {x : Fin m // l ≤ exchPieceVal F t a b cls m J C c false x (j + 1) j s} ≃ headInAux :=
            { toFun := fun x => ⟨x.1, x.2⟩
              invFun := fun x => ⟨x.1, x.2⟩
              left_inv := fun _ => Subtype.ext rfl
              right_inv := fun _ => Subtype.ext rfl }
          let eHAOut : {x : Fin m // l ≤ exchPieceVal F t a b cls m J C c false x j j s} ≃ headOutAux :=
            { toFun := fun x => ⟨x.1, x.2⟩
              invFun := fun x => ⟨x.1, x.2⟩
              left_inv := fun _ => Subtype.ext rfl
              right_inv := fun _ => Subtype.ext rfl }
          exact (hstep_tri.reindexAct (Equiv.sumCongr eIS eHAIn) (Equiv.sumCongr eHAOut eMS)).congr rfl rfl
            (funext fun q => by rcases q with x | k <;> rfl)
            (by ext q col; rcases q with k | x <;> rcases col with col | y <;> rfl)
            (by ext q col; rcases q with x | k <;> rcases col with y | col <;> rfl) rfl
        have htail_id : LevelTri (1 : Matrix (Fin ks.length × Fin m) (Fin ks.length × Fin m) E)
            (fun _ => (1 : ℤ)) (fun _ : tailInAux => (1 : ℤ)) (stdRows Subtype.val) (stdRows Subtype.val) 1 :=
          LevelTri.ofId _ _ _ (fun _ _ hlt => absurd hlt (lt_irrefl _))
        have hM₁_raw_tri := hstep_tri'.fromBlocksDiag htail_id
        rw [mul_one] at hM₁_raw_tri
        let eInAct : ((inSym ⊕ headInAux) ⊕ tailInAux) ≃ inAct :=
          { toFun := fun q => match q with
              | Sum.inl (Sum.inl k) => Sum.inl k
              | Sum.inl (Sum.inr x) => Sum.inr ⟨(0, x.1), by simpa using x.2⟩
              | Sum.inr ix => Sum.inr ⟨(ix.1.1.succ, ix.1.2), by simpa using ix.2⟩
            invFun := fun q => match q with
              | Sum.inl k => Sum.inl (Sum.inl k)
              | Sum.inr ⟨(i, x), h⟩ =>
                if h0 : i.val = 0 then
                  Sum.inl (Sum.inr ⟨x, by
                    have hi0 : i = 0 := Fin.ext h0; rw [hi0] at h; simpa using h⟩)
                else
                  let i' : Fin ks.length := ⟨i.val - 1, by have := i.isLt; omega⟩
                  Sum.inr ⟨(i', x), by
                    have hi' : i = i'.succ := Fin.ext (by simp [i']; omega)
                    rw [hi'] at h; simpa using h⟩
            left_inv := fun q => by
              rcases q with (k | x) | ⟨⟨i', x⟩, h⟩
              · rfl
              · simp
              · simp
            right_inv := fun q => by
              rcases q with k | ⟨⟨i, x⟩, h⟩
              · rfl
              · dsimp only; split_ifs with h0 <;> dsimp only
                · congr 1; apply Subtype.ext; exact Prod.ext (Fin.ext h0.symm) rfl
                · congr 1; apply Subtype.ext; exact Prod.ext (Fin.ext (by simp; omega)) rfl }
        let eMidAct : ((headOutAux ⊕ midSym) ⊕ tailInAux) ≃ (headOutAux ⊕ (midSym ⊕ tailInAux)) :=
          Equiv.sumAssoc headOutAux midSym tailInAux
        have hM₁_tri : LevelTri M₁
            (Sum.elim (fun _ => (0 : ℤ)) (fun _ => (1 : ℤ)))
            (Sum.elim (fun _ => (0 : ℤ)) (fun _ => (1 : ℤ)))
            (Matrix.fromBlocks (Matrix.of fun (k : inSym) col => S_cls (cls s) k.1 col) 0 0 (stdRows Subtype.val) :
              Matrix inAct (ExchIdx m (ks.length + 1)) E)
            (Matrix.fromBlocks (stdRows Subtype.val) 0 0
              (Matrix.fromBlocks (Matrix.of fun (k : midSym) col => S_cls (cls s) k.1 col) 0 0 (stdRows Subtype.val)) :
              Matrix (headOutAux ⊕ (midSym ⊕ tailInAux)) (Fin m ⊕ ExchIdx m ks.length) E) 1 := by
          refine ((hM₁_raw_tri.reindex eInSplit.symm eMid).reindexAct eInAct eMidAct).congr rfl
            (funext fun col => by rcases col with x | (k | ⟨i', x⟩) <;> rfl)
            (funext fun q => by rcases q with x | (k | ix) <;> rfl) ?_ ?_ rfl
          · ext q col
            rcases q with k | ⟨⟨i, x⟩, h⟩ <;> rcases col with col | ⟨i', y⟩
            · rfl
            · cases i' using Fin.cases <;> rfl
            · cases i using Fin.cases <;> simp [eInAct, eInSplit]
            · cases i using Fin.cases with
              | zero => cases i' using Fin.cases <;> simp [eInAct, eInSplit, stdRows, (Fin.succ_ne_zero _).symm]
              | succ i₁ => cases i' using Fin.cases <;>
                  simp [eInAct, eInSplit, stdRows, Fin.succ_ne_zero, (Fin.succ_injective _).eq_iff]
          · ext q col
            rcases q with x | (k | ix) <;> rcases col with y | (col | ⟨i', y'⟩) <;>
              simp [eMidAct, eMid, stdRows]
        let c₀ : ℤ := -((ks.length + 1 : ℕ) : ℤ)
        have hcomp := hM₁_tri.composeRightBlock hrest_tri
          (c₀ := c₀)
          (fun b' => by have hb := (exchOrd_bounds ks b').1; dsimp only [c₀]; push_cast; omega)
          (fun q => by
            rcases q with k | ix
            · dsimp only [c₀, Sum.elim_inl]; push_cast; omega
            · have hb := (exchOrd_bounds ks (Sum.inr ix.1)).1; dsimp only [c₀, Sum.elim_inr]; push_cast; omega)
        rw [mul_one] at hcomp
        let eOutAct : (headOutAux ⊕ (outSym ⊕ tailOutAux)) ≃ outAct :=
          { toFun := fun q => match q with
              | Sum.inl x => Sum.inr ⟨(0, x.1), by simpa using x.2⟩
              | Sum.inr (Sum.inl k) => Sum.inl k
              | Sum.inr (Sum.inr ix) => Sum.inr ⟨(ix.1.1.succ, ix.1.2), by simpa using ix.2⟩
            invFun := fun q => match q with
              | Sum.inl k => Sum.inr (Sum.inl k)
              | Sum.inr ⟨(i, x), h⟩ =>
                if h0 : i.val = 0 then
                  Sum.inl ⟨x, by
                    have hi0 : i = 0 := Fin.ext h0; rw [hi0] at h; simpa using h⟩
                else
                  let i' : Fin ks.length := ⟨i.val - 1, by have := i.isLt; omega⟩
                  Sum.inr (Sum.inr ⟨(i', x), by
                    have hi' : i = i'.succ := Fin.ext (by simp [i']; omega)
                    rw [hi'] at h; simpa using h⟩)
            left_inv := fun q => by
              rcases q with x | (k | ⟨⟨i', x⟩, h⟩)
              · simp
              · rfl
              · simp
            right_inv := fun q => by
              rcases q with k | ⟨⟨i, x⟩, h⟩
              · rfl
              · dsimp only; split_ifs with h0 <;> dsimp only
                · congr 1; apply Subtype.ext; exact Prod.ext (Fin.ext h0.symm) rfl
                · congr 1; apply Subtype.ext; exact Prod.ext (Fin.ext (by simp; omega)) rfl }
        refine ⟨d₂, hd₂_pm, ?_⟩
        refine ((hcomp.reindex (Equiv.refl _) eOutSplit).reindexAct (Equiv.refl _) eOutAct).congr
          (by ext a b; rfl) ?_ ?_ (by ext a b; rfl) ?_ rfl
        · funext col
          rcases col with k | ⟨i, x⟩
          · rfl
          · cases i using Fin.cases with
            | zero => simp [eOutSplit, exchOrd, c₀]
            | succ i' =>
              have hct := exchOrd_cons_tail (j, false, c) ks (Sum.inr (i', x))
              simpa [eOutSplit] using hct.symm
        · funext q
          rcases q with k | ⟨⟨i, x⟩, h⟩
          · rfl
          · cases i using Fin.cases with
            | zero => simp [eOutAct, exchOrd, c₀]
            | succ i' =>
              have hct := exchOrd_cons_tail (j, false, c) ks (Sum.inr (i', x))
              simpa [eOutAct] using hct.symm
        · ext q col
          rcases q with k | ⟨⟨i, x⟩, h⟩ <;> rcases col with col | ⟨i', y⟩
          · rfl
          · cases i' using Fin.cases <;> rfl
          · cases i using Fin.cases <;> simp [eOutAct, eOutSplit]
          · cases i using Fin.cases with
            | zero => cases i' using Fin.cases <;> simp [eOutAct, eOutSplit, stdRows, (Fin.succ_ne_zero _).symm]
            | succ i₁ => cases i' using Fin.cases <;>
                simp [eOutAct, eOutSplit, stdRows, Fin.succ_ne_zero, (Fin.succ_injective _).eq_iff]
    · -- Decrease step (`d = true`): `head_aux` moves to `inr` (rank `+(ks.length + 1) > exchOrd ks`)
      let eMid : (Fin (2 * m + 1) ⊕ Fin m) ⊕ (Fin ks.length × Fin m) ≃ ExchIdx m ks.length ⊕ Fin m :=
        { toFun := fun q => match q with
            | Sum.inl (Sum.inl k) => Sum.inl (Sum.inl k)
            | Sum.inl (Sum.inr x) => Sum.inr x
            | Sum.inr ix => Sum.inl (Sum.inr ix)
          invFun := fun q => match q with
            | Sum.inl (Sum.inl k) => Sum.inl (Sum.inl k)
            | Sum.inl (Sum.inr ix) => Sum.inr ix
            | Sum.inr x => Sum.inl (Sum.inr x)
          left_inv := fun q => by rcases q with (k | x) | ix <;> rfl
          right_inv := fun q => by rcases q with (k | ix) | x <;> rfl }
      let eOutSplit : (ExchIdx m ks.length ⊕ Fin m) ≃ ExchIdx m (ks.length + 1) :=
        { toFun := fun q => match q with
            | Sum.inl (Sum.inl k) => Sum.inl k
            | Sum.inl (Sum.inr (i', x)) => Sum.inr (i'.succ, x)
            | Sum.inr x => Sum.inr (0, x)
          invFun := fun q => match q with
            | Sum.inl k => Sum.inl (Sum.inl k)
            | Sum.inr (i, x) => Fin.cases (Sum.inr x) (fun i' => Sum.inl (Sum.inr (i', x))) i
          left_inv := fun q => by rcases q with (k | ⟨i', x⟩) | x <;> rfl
          right_inv := fun q => by
            rcases q with k | ⟨i, x⟩
            · rfl
            · refine Fin.cases rfl (fun _ => rfl) i }
      let M₁_raw : Matrix ((Fin (2 * m + 1) ⊕ Fin m) ⊕ (Fin ks.length × Fin m))
          ((Fin (2 * m + 1) ⊕ Fin m) ⊕ (Fin ks.length × Fin m)) E :=
        Matrix.fromBlocks (symDecMat (S_inv c)) 0 0 1
      let M₁_raw_inv : Matrix ((Fin (2 * m + 1) ⊕ Fin m) ⊕ (Fin ks.length × Fin m))
          ((Fin (2 * m + 1) ⊕ Fin m) ⊕ (Fin ks.length × Fin m)) E :=
        Matrix.fromBlocks (symDecMatInv (S_inv c)) 0 0 1
      let M₁ : Matrix (ExchIdx m (ks.length + 1)) (ExchIdx m ks.length ⊕ Fin m) E :=
        M₁_raw.reindex eInSplit.symm eMid
      let M₁_inv : Matrix (ExchIdx m ks.length ⊕ Fin m) (ExchIdx m (ks.length + 1)) E :=
        M₁_raw_inv.reindex eMid eInSplit.symm
      let M_tail : Matrix (ExchIdx m ks.length ⊕ Fin m) (ExchIdx m ks.length ⊕ Fin m) E :=
        Matrix.fromBlocks M₂ 0 0 1
      let M_tail_inv : Matrix (ExchIdx m ks.length ⊕ Fin m) (ExchIdx m ks.length ⊕ Fin m) E :=
        Matrix.fromBlocks M₂_inv 0 0 1
      let M : Matrix (ExchIdx m (ks.length + 1)) (ExchIdx m (ks.length + 1)) E :=
        (M₁ * M_tail).submatrix id eOutSplit.symm
      let M_inv : Matrix (ExchIdx m (ks.length + 1)) (ExchIdx m (ks.length + 1)) E :=
        (M_tail_inv * M₁_inv).submatrix eOutSplit.symm id
      have hM₁_mul : M₁ * M₁_inv = 1 := by
        dsimp only [M₁, M₁_inv]
        rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
        have hraw : M₁_raw * M₁_raw_inv = 1 := by
          dsimp only [M₁_raw, M₁_raw_inv]; rw [Matrix.fromBlocks_multiply]
          simp [symDecMat_mul_inv, Matrix.fromBlocks_one]
        rw [hraw]; ext a b; simp [Matrix.one_apply]
      have hM₁_inv_mul : M₁_inv * M₁ = 1 := by
        dsimp only [M₁, M₁_inv]
        rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
        have hraw : M₁_raw_inv * M₁_raw = 1 := by
          dsimp only [M₁_raw, M₁_raw_inv]; rw [Matrix.fromBlocks_multiply]
          simp [symDecMatInv_mul, Matrix.fromBlocks_one]
        rw [hraw]; ext a b; simp [Matrix.one_apply]
      have hMt_mul : M_tail * M_tail_inv = 1 := by
        dsimp only [M_tail, M_tail_inv]; rw [Matrix.fromBlocks_multiply]
        simp [hM₂, Matrix.fromBlocks_one]
      have hMt_inv_mul : M_tail_inv * M_tail = 1 := by
        dsimp only [M_tail, M_tail_inv]; rw [Matrix.fromBlocks_multiply]
        simp [hM₂', Matrix.fromBlocks_one]
      refine ⟨M, M_inv, ?_, ?_, ?_, ?_⟩
      · dsimp only [M, M_inv]
        rw [Matrix.submatrix_mul_equiv]
        have h1 : (M₁ * M_tail) * (M_tail_inv * M₁_inv) = 1 := by
          calc (M₁ * M_tail) * (M_tail_inv * M₁_inv)
              = M₁ * (M_tail * M_tail_inv) * M₁_inv := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hMt_mul, Matrix.mul_one, hM₁_mul]
        rw [h1]; ext a b; simp [Matrix.one_apply]
      · dsimp only [M, M_inv]
        have h1 : (M_tail_inv * M₁_inv) * (M₁ * M_tail) = 1 := by
          calc (M_tail_inv * M₁_inv) * (M₁ * M_tail)
              = M_tail_inv * (M₁_inv * M₁) * M_tail := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hM₁_inv_mul, Matrix.mul_one, hMt_inv_mul]
        ext a b
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
        have h2 := congrFun (congrFun h1 (eOutSplit.symm a)) (eOutSplit.symm b)
        simpa [Matrix.mul_apply, Matrix.one_apply, eOutSplit.symm.injective.eq_iff] using h2
      · intro τ
        have hM₁_norm : OpNormLe 1 1 (M₁.map τ) 4 := by
          have hraw : OpNormLe 1 1 (M₁_raw.map τ) 4 := by
            have h1 := OpNormLe.fromBlocks_diag PosSemidef.one PosSemidef.one
              (symDecMat_opNormLe (hS_inv_norm τ c)) (OpNormLe.id (I := Fin ks.length × Fin m) (Q := 1))
            have hmax : max (4 : ℝ) 1 = 4 := max_eq_left (by norm_num)
            have hblk : Matrix.fromBlocks (1 : Matrix (Fin (2 * m + 1) ⊕ Fin m) _ ℂ) 0 0
                (1 : Matrix (Fin ks.length × Fin m) _ ℂ) = 1 := Matrix.fromBlocks_one
            have hmap : M₁_raw.map τ = Matrix.fromBlocks ((symDecMat (S_inv c)).map τ) 0 0 1 := by
              ext a b; rcases a with a | a <;> rcases b with b | b <;> simp [M₁_raw, Matrix.one_apply]
            rw [hblk, hmax, ← hmap] at h1
            exact h1
          have hre := hraw.reindex eInSplit.symm eMid
          have h1 : (1 : Matrix _ _ ℂ).reindex eInSplit.symm eInSplit.symm = 1 := by ext a b; simp [Matrix.one_apply]
          have h2 : (1 : Matrix _ _ ℂ).reindex eMid eMid = 1 := by ext a b; simp [Matrix.one_apply]
          have hm : (M₁_raw.map τ).reindex eInSplit.symm eMid = M₁.map τ := by ext a b; simp [M₁]
          rwa [h1, h2, hm] at hre
        have hMt_norm : OpNormLe 1 1 (M_tail.map τ) ((4 : ℝ) ^ ks.length) := by
          have h1 := OpNormLe.fromBlocks_diag PosSemidef.one PosSemidef.one
            (hM₂_norm τ) (OpNormLe.id (I := Fin m) (Q := 1))
          have hmax : max ((4 : ℝ) ^ ks.length) 1 = (4 : ℝ) ^ ks.length :=
            max_eq_left (one_le_pow₀ (by norm_num))
          have hblk : Matrix.fromBlocks (1 : Matrix (ExchIdx m ks.length) _ ℂ) 0 0
              (1 : Matrix (Fin m) _ ℂ) = 1 := Matrix.fromBlocks_one
          have hmap : M_tail.map τ = Matrix.fromBlocks (M₂.map τ) 0 0 1 := by
            ext a b; rcases a with a | a <;> rcases b with b | b <;> simp [M_tail, Matrix.one_apply]
          rw [hblk, hmax, ← hmap] at h1
          exact h1
        have hcomp := hM₁_norm.comp hMt_norm
        rw [← Matrix.map_mul] at hcomp
        have hre := hcomp.reindex (Equiv.refl _) eOutSplit
        have h1 : (1 : Matrix (ExchIdx m (ks.length + 1)) (ExchIdx m (ks.length + 1)) ℂ).reindex
            (Equiv.refl _) (Equiv.refl _) = 1 := by ext a b; rfl
        have h2 : (1 : Matrix _ _ ℂ).reindex eOutSplit eOutSplit = 1 := by
          ext a b; simp [Matrix.reindex_apply, Matrix.one_apply, eOutSplit.symm.injective.eq_iff]
        have hm : ((M₁ * M_tail).map τ).reindex (Equiv.refl _) eOutSplit = M.map τ := by
          ext a b; rfl
        rw [h1, h2, hm] at hre
        exact hre.mono PosSemidef.one (le_of_eq (pow_succ' (4 : ℝ) ks.length).symm)
      · -- Level triangularization at `(s, l)` via `fromBlocksDiag` + `composeLeftBlock`!
        intro s l
        obtain ⟨down, hdn, hU_eq, hW_eq⟩ := by simpa using hstep s
        obtain ⟨d₁, hd₁_pm, hstep_tri⟩ := symDecMat_levelTri (J := J) t a b cls C S_cls S_inv hS_mul j c s down (fun h => hdn h.1 h.2) l
        obtain ⟨d₂, hd₂_pm, hrest_tri⟩ := hM₂_tri s l
        let inSym := {k : Fin (2 * m + 1) // l ≤ U s k}
        let midSym := {k : Fin (2 * m + 1) // l ≤ W s k}
        let headInAux := {x : Fin m // l ≤ keyAuxOrd t a b cls m J C true (j, true, c) x s}
        let headOutAux := {x : Fin m // l ≤ keyAuxOrd t a b cls m J C false (j, true, c) x s}
        let tailInAux := {ix : Fin ks.length × Fin m // l ≤ keyAuxOrd t a b cls m J C true (ks.get ix.1) ix.2 s}
        let tailOutAux := {ix : Fin ks.length × Fin m // l ≤ keyAuxOrd t a b cls m J C false (ks.get ix.1) ix.2 s}
        let outSym := {k : Fin (2 * m + 1) // l ≤ V s k}
        let inAct := inSym ⊕ {ix : Fin (ks.length + 1) × Fin m //
          l ≤ keyAuxOrd t a b cls m J C true (((j, true, c) :: ks).get ix.1) ix.2 s}
        let outAct := outSym ⊕ {ix : Fin (ks.length + 1) × Fin m //
          l ≤ keyAuxOrd t a b cls m J C false (((j, true, c) :: ks).get ix.1) ix.2 s}
        have hstep_tri' : LevelTri (symDecMat (S_inv c))
            (Sum.elim (fun _ => (0 : ℤ)) (fun _ => (1 : ℤ)))
            (Sum.elim (fun _ => (0 : ℤ)) (fun _ => (1 : ℤ)))
            (Matrix.fromBlocks (Matrix.of fun (k : inSym) col => S_cls (cls s) k.1 col) 0 0 (stdRows Subtype.val) :
              Matrix (inSym ⊕ headInAux) (Fin (2 * m + 1) ⊕ Fin m) E)
            (Matrix.fromBlocks (Matrix.of fun (k : midSym) col => S_cls (cls s) k.1 col) 0 0 (stdRows Subtype.val) :
              Matrix (midSym ⊕ headOutAux) (Fin (2 * m + 1) ⊕ Fin m) E) d₁ := by
          have h1 : ∀ k, U s k = pieceStepOrd (data t a b C s) m J (j + 1) down k := fun k => congrFun hU_eq k
          have h2 : ∀ k, W s k = pieceStepOrd (data t a b C s) m J (j + 1) (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else down) k :=
            fun k => congrFun hW_eq k
          let eIS : {k : Fin (2 * m + 1) // l ≤ pieceStepOrd (data t a b C s) m J (j + 1) down k} ≃ inSym :=
            { toFun := fun k => ⟨k.1, by rw [h1]; exact k.2⟩
              invFun := fun k => ⟨k.1, by rw [← h1]; exact k.2⟩
              left_inv := fun _ => Subtype.ext rfl
              right_inv := fun _ => Subtype.ext rfl }
          let eMS : {k : Fin (2 * m + 1) // l ≤ pieceStepOrd (data t a b C s) m J (j + 1) (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else down) k} ≃ midSym :=
            { toFun := fun k => ⟨k.1, by rw [h2]; exact k.2⟩
              invFun := fun k => ⟨k.1, by rw [← h2]; exact k.2⟩
              left_inv := fun _ => Subtype.ext rfl
              right_inv := fun _ => Subtype.ext rfl }
          let eHAIn : {x : Fin m // l ≤ exchPieceVal F t a b cls m J C c true x (j + 1) (j + 1) s} ≃ headInAux :=
            { toFun := fun x => ⟨x.1, x.2⟩
              invFun := fun x => ⟨x.1, x.2⟩
              left_inv := fun _ => Subtype.ext rfl
              right_inv := fun _ => Subtype.ext rfl }
          let eHAOut : {x : Fin m // l ≤ exchPieceVal F t a b cls m J C c true x j (j + 1) s} ≃ headOutAux :=
            { toFun := fun x => ⟨x.1, x.2⟩
              invFun := fun x => ⟨x.1, x.2⟩
              left_inv := fun _ => Subtype.ext rfl
              right_inv := fun _ => Subtype.ext rfl }
          exact (hstep_tri.reindexAct (Equiv.sumCongr eIS eHAIn) (Equiv.sumCongr eMS eHAOut)).congr rfl rfl
            (funext fun q => by rcases q with k | x <;> rfl)
            (by ext q col; rcases q with k | x <;> rcases col with col | y <;> rfl)
            (by ext q col; rcases q with k | x <;> rcases col with col | y <;> rfl) rfl
        have htail_id : LevelTri (1 : Matrix (Fin ks.length × Fin m) (Fin ks.length × Fin m) E)
            (fun _ => (0 : ℤ)) (fun _ : tailInAux => (0 : ℤ)) (stdRows Subtype.val) (stdRows Subtype.val) 1 :=
          LevelTri.ofId _ _ _ (fun _ _ hlt => absurd hlt (lt_irrefl _))
        have hM₁_raw_tri := hstep_tri'.fromBlocksDiag htail_id
        rw [mul_one] at hM₁_raw_tri
        let eInAct : ((inSym ⊕ headInAux) ⊕ tailInAux) ≃ inAct :=
          { toFun := fun q => match q with
              | Sum.inl (Sum.inl k) => Sum.inl k
              | Sum.inl (Sum.inr x) => Sum.inr ⟨(0, x.1), by simpa using x.2⟩
              | Sum.inr ix => Sum.inr ⟨(ix.1.1.succ, ix.1.2), by simpa using ix.2⟩
            invFun := fun q => match q with
              | Sum.inl k => Sum.inl (Sum.inl k)
              | Sum.inr ⟨(i, x), h⟩ =>
                if h0 : i.val = 0 then
                  Sum.inl (Sum.inr ⟨x, by
                    have hi0 : i = 0 := Fin.ext h0; rw [hi0] at h; simpa using h⟩)
                else
                  let i' : Fin ks.length := ⟨i.val - 1, by have := i.isLt; omega⟩
                  Sum.inr ⟨(i', x), by
                    have hi' : i = i'.succ := Fin.ext (by simp [i']; omega)
                    rw [hi'] at h; simpa using h⟩
            left_inv := fun q => by
              rcases q with (k | x) | ⟨⟨i', x⟩, h⟩
              · rfl
              · simp
              · simp
            right_inv := fun q => by
              rcases q with k | ⟨⟨i, x⟩, h⟩
              · rfl
              · dsimp only; split_ifs with h0 <;> dsimp only
                · congr 1; apply Subtype.ext; exact Prod.ext (Fin.ext h0.symm) rfl
                · congr 1; apply Subtype.ext; exact Prod.ext (Fin.ext (by simp; omega)) rfl }
        let eMidAct : ((midSym ⊕ headOutAux) ⊕ tailInAux) ≃ ((midSym ⊕ tailInAux) ⊕ headOutAux) :=
          { toFun := fun q => match q with
              | Sum.inl (Sum.inl k) => Sum.inl (Sum.inl k)
              | Sum.inl (Sum.inr x) => Sum.inr x
              | Sum.inr ix => Sum.inl (Sum.inr ix)
            invFun := fun q => match q with
              | Sum.inl (Sum.inl k) => Sum.inl (Sum.inl k)
              | Sum.inl (Sum.inr ix) => Sum.inr ix
              | Sum.inr x => Sum.inl (Sum.inr x)
            left_inv := fun q => by rcases q with (k | x) | ix <;> rfl
            right_inv := fun q => by rcases q with (k | ix) | x <;> rfl }
        have hM₁_tri : LevelTri M₁
            (Sum.elim (fun _ => (0 : ℤ)) (fun _ => (1 : ℤ)))
            (Sum.elim (fun _ => (0 : ℤ)) (fun _ => (1 : ℤ)))
            (Matrix.fromBlocks (Matrix.of fun (k : inSym) col => S_cls (cls s) k.1 col) 0 0 (stdRows Subtype.val) :
              Matrix inAct (ExchIdx m (ks.length + 1)) E)
            (Matrix.fromBlocks
              (Matrix.fromBlocks (Matrix.of fun (k : midSym) col => S_cls (cls s) k.1 col) 0 0 (stdRows Subtype.val))
              0 0 (stdRows Subtype.val) :
              Matrix ((midSym ⊕ tailInAux) ⊕ headOutAux) (ExchIdx m ks.length ⊕ Fin m) E) d₁ := by
          refine ((hM₁_raw_tri.reindex eInSplit.symm eMid).reindexAct eInAct eMidAct).congr rfl
            (funext fun col => by rcases col with (k | ⟨i', x⟩) | x <;> rfl)
            (funext fun q => by rcases q with (k | ix) | x <;> rfl) ?_ ?_ rfl
          · ext q col
            rcases q with k | ⟨⟨i, x⟩, h⟩ <;> rcases col with col | ⟨i', y⟩
            · rfl
            · cases i' using Fin.cases <;> rfl
            · cases i using Fin.cases <;> simp [eInAct, eInSplit]
            · cases i using Fin.cases with
              | zero => cases i' using Fin.cases <;> simp [eInAct, eInSplit, stdRows, (Fin.succ_ne_zero _).symm]
              | succ i₁ => cases i' using Fin.cases <;>
                  simp [eInAct, eInSplit, stdRows, Fin.succ_ne_zero, (Fin.succ_injective _).eq_iff]
          · ext q col
            rcases q with (k | ix) | x <;> rcases col with (col | ⟨i', y'⟩) | y <;>
              simp [eMidAct, eMid, stdRows]
        let c₀ : ℤ := ((ks.length + 1 : ℕ) : ℤ)
        have hcomp := hM₁_tri.composeLeftBlock hrest_tri
          (c₀ := c₀)
          (fun a' => by have hb := (exchOrd_bounds ks a').2; dsimp only [c₀]; push_cast; omega)
          (fun q => by
            rcases q with k | ix
            · dsimp only [c₀, Sum.elim_inl]; push_cast; omega
            · have hb := (exchOrd_bounds ks (Sum.inr ix.1)).2; dsimp only [c₀, Sum.elim_inr]; push_cast; omega)
        let eOutAct : ((outSym ⊕ tailOutAux) ⊕ headOutAux) ≃ outAct :=
          { toFun := fun q => match q with
              | Sum.inl (Sum.inl k) => Sum.inl k
              | Sum.inl (Sum.inr ix) => Sum.inr ⟨(ix.1.1.succ, ix.1.2), by simpa using ix.2⟩
              | Sum.inr x => Sum.inr ⟨(0, x.1), by simpa using x.2⟩
            invFun := fun q => match q with
              | Sum.inl k => Sum.inl (Sum.inl k)
              | Sum.inr ⟨(i, x), h⟩ =>
                if h0 : i.val = 0 then
                  Sum.inr ⟨x, by
                    have hi0 : i = 0 := Fin.ext h0; rw [hi0] at h; simpa using h⟩
                else
                  let i' : Fin ks.length := ⟨i.val - 1, by have := i.isLt; omega⟩
                  Sum.inl (Sum.inr ⟨(i', x), by
                    have hi' : i = i'.succ := Fin.ext (by simp [i']; omega)
                    rw [hi'] at h; simpa using h⟩)
            left_inv := fun q => by
              rcases q with (k | ⟨⟨i', x⟩, h⟩) | x
              · rfl
              · simp
              · simp
            right_inv := fun q => by
              rcases q with k | ⟨⟨i, x⟩, h⟩
              · rfl
              · dsimp only; split_ifs with h0 <;> dsimp only
                · congr 1; apply Subtype.ext; exact Prod.ext (Fin.ext h0.symm) rfl
                · congr 1; apply Subtype.ext; exact Prod.ext (Fin.ext (by simp; omega)) rfl }
        refine ⟨d₂ * d₁, mul_pm_one hd₂_pm hd₁_pm, ?_⟩
        refine ((hcomp.reindex (Equiv.refl _) eOutSplit).reindexAct (Equiv.refl _) eOutAct).congr
          (by ext a b; rfl) ?_ ?_ (by ext a b; rfl) ?_ rfl
        · funext col
          rcases col with k | ⟨i, x⟩
          · rfl
          · cases i using Fin.cases with
            | zero => simp [eOutSplit, exchOrd, c₀]
            | succ i' =>
              have hct := exchOrd_cons_tail (j, true, c) ks (Sum.inr (i', x))
              simpa [eOutSplit] using hct.symm
        · funext q
          rcases q with k | ⟨⟨i, x⟩, h⟩
          · rfl
          · cases i using Fin.cases with
            | zero => simp [eOutAct, exchOrd, c₀]
            | succ i' =>
              have hct := exchOrd_cons_tail (j, true, c) ks (Sum.inr (i', x))
              simpa [eOutAct] using hct.symm
        · ext q col
          rcases q with k | ⟨⟨i, x⟩, h⟩ <;> rcases col with col | ⟨i', y⟩
          · rfl
          · cases i' using Fin.cases <;> rfl
          · cases i using Fin.cases <;> simp [eOutAct, eOutSplit]
          · cases i using Fin.cases with
            | zero => cases i' using Fin.cases <;> simp [eOutAct, eOutSplit, stdRows, (Fin.succ_ne_zero _).symm]
            | succ i₁ => cases i' using Fin.cases <;>
                simp [eOutAct, eOutSplit, stdRows, Fin.succ_ne_zero, (Fin.succ_injective _).eq_iff]

end SymmetricExchangeMatrices

end TwoBand.Height.MetricFlag
