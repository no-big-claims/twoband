import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Localization.Integer
import OAI.NumberTheory.Beal.Calibration.LatticeApproximation

/-!
# Realizing the dual form by integral weighted frames (§8.6)

For the frame bound in `eq:Dframe`, subtract the packet Gram matrix from the desired
Hermitian matrix and take its positive semidefinite square root. Conjugation compatibility
allows simultaneous rounding at all embeddings, both for the residual rows and for the
packet scalars after clearing denominators. The resulting normalized graph forms converge
on every column and, by polarization, entrywise. Gram determinants then give the limits
of quotient log volumes, log lengths and flag charges. The log cost estimates include the
mean over all embeddings. Here `c i` represents the offset `Bᵢ/e` in `eq:Dscale`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Volume

open Filter NumberField Matrix
open scoped Classical ComplexConjugate Topology MatrixOrder ComplexOrder

variable {E : Type*} [Field E]
variable {I ι : Type*} [Fintype I] [Fintype ι]

/-- Row applied to a column at the indicated embedding. -/
def frameRow (σ : E →+* ℂ) (L : ι → E) (y : ι → ℂ) : ℂ :=
  ∑ j, σ (L j) * y j

/-- Packet contribution to the limit graph form. -/
def framePacketSq (σ : E →+* ℂ) (t : I → ℝ) (L : I → ι → E) (y : ι → ℂ) : ℝ :=
  ∑ i, t i ^ 2 * ‖frameRow σ (L i) y‖ ^ 2

/-- Graph form after adding the rounded residual rows and all the coordinate rows.
The latter account for the second copy of the Euclidean term. -/
def frameGraphSq (σ : E →+* ℂ) (c : I → ℝ) (L : I → ι → E)
    (a : I → 𝓞 E) (A : Matrix ι ι (𝓞 E)) (y : ι → ℂ) : ℝ :=
  (2 * ∑ j, ‖y j‖ ^ 2) + (∑ i, ‖∑ j, σ (A i j) * y j‖ ^ 2) +
    ∑ i, Real.exp (-2 * c i) * ‖σ (a i) * frameRow σ (L i) y‖ ^ 2

section SquareRoot

private lemma gram_value (B : Matrix I ι ℂ) (y : ι → ℂ) :
    (star y ⬝ᵥ ((Bᴴ * B) *ᵥ y)).re = ∑ i, ‖(B *ᵥ y) i‖ ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma psd_of_real_part_nonneg {M : Matrix ι ι ℂ} (hm : M.IsHermitian)
    (h : ∀ y, 0 ≤ (star y ⬝ᵥ M *ᵥ y).re) : M.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg hm
  intro y
  refine Complex.nonneg_iff.mpr ⟨h y, ?_⟩
  have hh := congrArg Complex.im (hm.star_dotProduct_mulVec_comm y y)
  rw [Complex.star_def, Complex.conj_im] at hh
  linarith

private def weightedMatrix (σ : E →+* ℂ) (t : I → ℝ) (L : I → ι → E) : Matrix I ι ℂ :=
  Matrix.of fun i j => (t i : ℂ) * σ (L i j)

private lemma weightedMatrix_gram (σ : E →+* ℂ) (t : I → ℝ) (L : I → ι → E)
    (y : ι → ℂ) :
    let B := weightedMatrix σ t L
    (star y ⬝ᵥ ((Bᴴ * B) *ᵥ y)).re = framePacketSq σ t L y := by
  intro B
  rw [gram_value]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hBi : (B *ᵥ y) i = (t i : ℂ) * frameRow σ (L i) y := by
    simp [B, weightedMatrix, mulVec, dotProduct, frameRow, Finset.mul_sum, mul_assoc]
  rw [hBi, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The semidefinite residual in §8.6 has a positive semidefinite factor respecting
conjugation, including at the real embeddings and for singular residual matrices. -/
theorem exists_frame_square_root (t : (E →+* ℂ) → I → ℝ) (L : I → ι → E)
    (G : (E →+* ℂ) → Matrix ι ι ℂ)
    (ht : ∀ σ i, t (star σ) i = t σ i)
    (hG : ∀ σ, (G σ).IsHermitian)
    (hGc : ∀ σ i j, G (star σ) i j = conj (G σ i j))
    (hframe : ∀ σ y, framePacketSq σ (t σ) L y ≤ (star y ⬝ᵥ (G σ) *ᵥ y).re) :
    ∃ B : (E →+* ℂ) → Matrix ι ι ℂ, (∀ σ, (B σ).PosSemidef) ∧
      (∀ σ i j, B (star σ) i j = conj (B σ i j)) ∧
      ∀ σ y, (∑ i, ‖(B σ *ᵥ y) i‖ ^ 2) + framePacketSq σ (t σ) L y =
        (star y ⬝ᵥ (G σ) *ᵥ y).re := by
  let W (σ : E →+* ℂ) := weightedMatrix σ (t σ) L
  let R (σ : E →+* ℂ) := G σ - (W σ)ᴴ * W σ
  have hval (σ : E →+* ℂ) (y : ι → ℂ) :
      (star y ⬝ᵥ (R σ) *ᵥ y).re =
        (star y ⬝ᵥ (G σ) *ᵥ y).re - framePacketSq σ (t σ) L y := by
    unfold R W
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, weightedMatrix_gram]
  have hpsd (σ : E →+* ℂ) : (R σ).PosSemidef := by
    apply psd_of_real_part_nonneg ((hG σ).sub (isHermitian_conjTranspose_mul_self (W σ)))
    intro y
    rw [hval]
    exact sub_nonneg.mpr (hframe σ y)
  have hc (σ : E →+* ℂ) : R (star σ) = (R σ)ᵀ := by
    have hcW (i : I) (j : ι) : W (star σ) i j = conj (W σ i j) := by
      simp [W, weightedMatrix, ht]
    ext i j : 1
    rw [transpose_apply, ← (hpsd σ).isHermitian.apply j i]
    simp [R, Matrix.mul_apply, hGc, hcW]
  let B (σ : E →+* ℂ) := CFC.sqrt (R σ)
  have hb (σ : E →+* ℂ) : (B σ).PosSemidef :=
    (CFC.sqrt_nonneg (R σ)).posSemidef
  have hsq (σ : E →+* ℂ) : B σ * B σ = R σ :=
    CFC.sqrt_mul_sqrt_self _ (hpsd σ).nonneg
  refine ⟨B, hb, ?_, ?_⟩
  · intro σ i j
    have hB : B (star σ) = (B σ)ᵀ := by
      apply CFC.sqrt_unique _ (hb σ).transpose.nonneg
      rw [← transpose_mul, hsq, hc]
    rw [hB, transpose_apply]
    exact ((hb σ).isHermitian.apply j i).symm
  · intro σ y
    rw [← gram_value, (hb σ).isHermitian.eq, hsq, hval, sub_add_cancel]

end SquareRoot

section Rounding

variable [NumberField E]

private lemma normalized_rounding_tendsto {x : ℝ → ℂ} {v : ℂ} {C : ℝ}
    (h : ∀ H, ‖x H - Real.exp H * v‖ ≤ C) :
    Tendsto (fun H => Real.exp (-H) * x H) atTop (𝓝 v) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const C
  rw [zero_mul] at ht
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro H
  have he : (Real.exp (-H) : ℂ) * (Real.exp H : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  rw [show (Real.exp (-H) : ℂ) * x H - v = Real.exp (-H) * (x H - Real.exp H * v) by
        rw [mul_sub, ← mul_assoc, he, one_mul], norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (h H) (Real.exp_pos _).le

omit [Fintype ι] in
/-- Entrywise simultaneous lattice rounding of the residual matrices. A single bound
works for every height, entry, and embedding. -/
theorem exists_frame_matrix_rounding (B : (E →+* ℂ) → Matrix ι ι ℂ)
    (hc : ∀ σ i j, B (star σ) i j = conj (B σ i j)) :
    ∃ (A : ℝ → Matrix ι ι (𝓞 E)) (C : ℝ),
      (∀ H σ i j, ‖σ (A H i j) - Real.exp H * B σ i j‖ ≤ C) ∧
      ∀ σ i j, Tendsto (fun H => (Real.exp (-H) : ℂ) * σ (A H i j)) atTop (𝓝 (B σ i j)) := by
  obtain ⟨C, hC⟩ := OAI.NumberTheory.Beal.ArchApprox.rounding (K := E)
  choose x hx using fun (H : ℝ) (i j : ι) =>
    hC (fun σ => Real.exp H * B σ i j) (by simp [hc, -Complex.ofReal_exp])
  exact ⟨fun H => Matrix.of (x H), C, fun H σ i j => hx H i j σ,
    fun σ i j => normalized_rounding_tendsto (fun H => hx H i j σ)⟩

/-- Simultaneous scaling of all packet rows, including clearing their denominators
and the bounded error in `eq:Dscale`. The bound can depend on the embedding. -/
theorem exists_frame_scalars (t : (E →+* ℂ) → I → ℝ) (c : I → ℝ) (L : I → ι → E)
    (ht : ∀ σ i, t (star σ) i = t σ i) (hpos : ∀ σ i, 0 < t σ i) :
    ∃ (a : ℝ → I → 𝓞 E) (C : (E →+* ℂ) → ℝ),
      (∀ H i j, ∃ z : 𝓞 E, (z : E) = (a H i : E) * L i j) ∧
      (∀ᶠ H in atTop, ∀ i, a H i ≠ 0) ∧
      (∀ H σ i, ‖σ (a H i) - (Real.exp (H + c i) : ℂ) * t σ i‖ ≤ C σ) ∧
      ∀ σ i, Tendsto (fun H => (Real.exp (-H - c i) : ℂ) * σ (a H i)) atTop
        (𝓝 (t σ i : ℂ)) := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 E)) (fun ij : I × ι => L ij.1 ij.2)
  choose z hz using hd
  let D (σ : E →+* ℂ) := σ (d.val : E)
  have hD (σ : E →+* ℂ) : D σ ≠ 0 :=
    (map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.coe_ne_zero d))
  let v (σ : E →+* ℂ) (i : I) := (Real.exp (c i) : ℂ) * t σ i / D σ
  obtain ⟨C, hC⟩ := OAI.NumberTheory.Beal.ArchApprox.rounding (K := E)
  choose x hx using fun (H : ℝ) (i : I) =>
    hC (fun σ => Real.exp H * v σ i) (by simp [v, ht, D, -Complex.ofReal_exp])
  let a (H : ℝ) (i : I) := x H i * d.val
  have he (H : ℝ) (σ : E →+* ℂ) (i : I) :
      σ (a H i) = σ (x H i) * D σ := by
    change σ (algebraMap (𝓞 E) E (x H i * d.val)) = _
    rw [map_mul, map_mul]
  have htend (σ : E →+* ℂ) (i : I) :
      Tendsto (fun H => (Real.exp (-H - c i) : ℂ) * σ (a H i)) atTop (𝓝 (t σ i : ℂ)) := by
    have hu : Tendsto (fun H => (Real.exp (-H) : ℂ) * σ (x H i)) atTop (𝓝 (v σ i)) :=
      normalized_rounding_tendsto fun H => hx H i σ
    have hw := (hu.mul_const (D σ)).mul_const (Real.exp (-c i) : ℂ)
    have hv : v σ i * D σ * (Real.exp (-c i) : ℂ) = (t σ i : ℂ) := by
      unfold v
      rw [div_mul_cancel₀ _ (hD σ), mul_right_comm, ← Complex.ofReal_mul,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
    rw [hv] at hw
    refine hw.congr' (.of_forall fun H => ?_)
    dsimp only
    rw [he, sub_eq_add_neg, Real.exp_add, Complex.ofReal_mul]
    ring
  refine ⟨a, fun σ => C * ‖D σ‖, ?_, ?_, ?_, htend⟩
  · intro H i j
    refine ⟨x H i * z (i, j), ?_⟩
    have hzij : (z (i, j) : E) = (d.val : E) * L i j := hz (i, j)
    change algebraMap (𝓞 E) E (x H i * z (i, j)) =
      algebraMap (𝓞 E) E (x H i * d.val) * L i j
    rw [map_mul, map_mul, mul_assoc]
    exact congrArg (fun w : E => (x H i : E) * w) hzij
  · apply eventually_all.mpr
    intro i
    let σ := Classical.arbitrary (E →+* ℂ)
    have hn : (t σ i : ℂ) ≠ 0 := by exact_mod_cast (hpos σ i).ne'
    filter_upwards [(htend σ i).eventually_ne hn] with H hH
    intro hzero
    simp [hzero] at hH
  · intro H σ i
    have hv : (Real.exp (H + c i) : ℂ) * t σ i = Real.exp H * v σ i * D σ := by
      unfold v
      rw [Real.exp_add, Complex.ofReal_mul, mul_assoc _ (_ / _) _, div_mul_cancel₀ _ (hD σ),
        mul_assoc]
    rw [he, hv, ← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hx H i σ) (norm_nonneg _)

end Rounding

section Convergence

private lemma exp_neg_two (x : ℝ) : Real.exp (-2 * x) = Real.exp (-x) ^ 2 := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private lemma packet_term_tendsto {a : ℝ → ℂ} {c t : ℝ}
    (h : Tendsto (fun H => (Real.exp (-H - c) : ℂ) * a H) atTop (𝓝 (t : ℂ)))
    (v : ℂ) :
    Tendsto (fun H => Real.exp (-2 * H) * (Real.exp (-2 * c) * ‖a H * v‖ ^ 2))
      atTop (𝓝 (t ^ 2 * ‖v‖ ^ 2)) := by
  have hh := (h.mul_const v).norm.pow 2
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hh
  refine hh.congr' (.of_forall fun H => ?_)
  dsimp only
  rw [mul_assoc, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    sub_eq_add_neg, Real.exp_add, mul_pow, exp_neg_two, exp_neg_two, mul_assoc]

private lemma matrix_term_tendsto {A : ℝ → ι → ℂ} {B : ι → ℂ}
    (h : ∀ j, Tendsto (fun H => (Real.exp (-H) : ℂ) * A H j) atTop (𝓝 (B j)))
    (y : ι → ℂ) :
    Tendsto (fun H => Real.exp (-2 * H) * ‖∑ j, A H j * y j‖ ^ 2)
      atTop (𝓝 (‖∑ j, B j * y j‖ ^ 2)) := by
  have hh := (tendsto_finsetSum Finset.univ fun j _ => (h j).mul_const (y j)).norm.pow 2
  refine hh.congr' (.of_forall fun H => ?_)
  dsimp only
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, exp_neg_two]

/-- Columnwise convergence of the normalized graph forms. This holds for any choice
of rounded coefficients satisfying the indicated scalar and matrix limits. -/
theorem tendsto_frameGraphSq (σ : E →+* ℂ) (t c : I → ℝ) (L : I → ι → E)
    (a : ℝ → I → 𝓞 E) (A : ℝ → Matrix ι ι (𝓞 E)) (B : Matrix ι ι ℂ)
    (ha : ∀ i, Tendsto (fun H => (Real.exp (-H - c i) : ℂ) * σ (a H i)) atTop
      (𝓝 (t i : ℂ)))
    (hA : ∀ i j, Tendsto (fun H => (Real.exp (-H) : ℂ) * σ (A H i j)) atTop (𝓝 (B i j)))
    (y : ι → ℂ) :
    Tendsto (fun H => Real.exp (-2 * H) * frameGraphSq σ c L (a H) (A H) y)
      atTop (𝓝 ((∑ i, ‖(B *ᵥ y) i‖ ^ 2) + framePacketSq σ t L y)) := by
  have h0 := (Real.tendsto_exp_neg_atTop_nhds_zero.pow 2).mul_const (2 * ∑ j, ‖y j‖ ^ 2)
  rw [zero_pow (by decide : 2 ≠ 0), zero_mul] at h0
  have h1 := tendsto_finsetSum Finset.univ fun i _ =>
    matrix_term_tendsto (A := fun H j => σ (A H i j)) (B := B i) (hA i) y
  have h2 := tendsto_finsetSum Finset.univ fun i _ =>
    packet_term_tendsto (a := fun H => σ (a H i)) (ha i) (frameRow σ (L i) y)
  have hh := (h0.add h1).add h2
  rw [zero_add] at hh
  refine hh.congr' (.of_forall fun H => ?_)
  dsimp only [frameGraphSq]
  rw [mul_add, mul_add, Finset.mul_sum _ _ (Real.exp (-2 * H)),
    Finset.mul_sum _ _ (Real.exp (-2 * H)), exp_neg_two H]

/-- Realization in §8.6 for arbitrary finite packet and coordinate sets. For every
embedding the graph norm squared, divided by `exp(2H)`, tends to the prescribed
Hermitian form on each column. The integral data work simultaneously at all embeddings.
This includes an empty packet set. -/
theorem exists_weighted_frame_realization [NumberField E] (t : (E →+* ℂ) → I → ℝ)
    (c : I → ℝ) (L : I → ι → E) (G : (E →+* ℂ) → Matrix ι ι ℂ)
    (ht : ∀ σ i, t (star σ) i = t σ i) (hpos : ∀ σ i, 0 < t σ i)
    (hG : ∀ σ, (G σ).IsHermitian)
    (hGc : ∀ σ i j, G (star σ) i j = conj (G σ i j))
    (hframe : ∀ σ y, framePacketSq σ (t σ) L y ≤ (star y ⬝ᵥ (G σ) *ᵥ y).re) :
    ∃ (a : ℝ → I → 𝓞 E) (A : ℝ → Matrix ι ι (𝓞 E)),
      (∀ H i j, ∃ z : 𝓞 E, (z : E) = (a H i : E) * L i j) ∧
      (∀ᶠ H in atTop, ∀ i, a H i ≠ 0) ∧
      (∀ σ i, Tendsto (fun H => (Real.exp (-H - c i) : ℂ) * σ (a H i)) atTop
        (𝓝 (t σ i : ℂ))) ∧
      ∀ σ y, Tendsto (fun H => Real.exp (-2 * H) * frameGraphSq σ c L (a H) (A H) y)
        atTop (𝓝 (star y ⬝ᵥ (G σ) *ᵥ y).re) := by
  obtain ⟨B, _, hc, hb⟩ := exists_frame_square_root t L G ht hG hGc hframe
  obtain ⟨A, _, _, hA⟩ := exists_frame_matrix_rounding B hc
  obtain ⟨a, _, hint, hne, _, ha⟩ := exists_frame_scalars t c L ht hpos
  refine ⟨a, A, hint, hne, ha, fun σ y => ?_⟩
  rw [← hb σ y]
  exact tendsto_frameGraphSq σ (t σ) c L a A (B σ) (ha σ) (hA σ) y

end Convergence

/-! ## Polarization and determinant limits -/

section Polarization

private def polarEntry (i j : ι) (q : (ι → ℂ) → ℝ) : ℂ :=
  let u : ι → ℂ := Pi.single i 1
  let v : ι → ℂ := Pi.single j 1
  ((q (u + v) - q u - q v) / 2 : ℝ) +
    ((q u + q v - q (u + Complex.I • v)) / 2 : ℝ) * Complex.I

private lemma polarEntry_eq (i j : ι) {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    polarEntry i j (fun y => (star y ⬝ᵥ M *ᵥ y).re) = M i j := by
  have hji : M j i = conj (M i j) := (hM.apply j i).symm
  unfold polarEntry
  simp only [star_add, star_smul, Pi.star_single, star_one, mulVec_add, mulVec_smul,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    mulVec_single_one, single_dotProduct, one_mul, col_apply, smul_eq_mul, hji,
    Complex.star_def, Complex.conj_I]
  apply Complex.ext <;> simp <;> ring

/-- Convergence on columns implies convergence in the finite-dimensional space
of Hermitian matrices, with no positivity assumption. -/
theorem tendsto_hermitian_of_columns {α : Type*} {l : Filter α} {M : α → Matrix ι ι ℂ}
    {G : Matrix ι ι ℂ} (hM : ∀ a, (M a).IsHermitian) (hG : G.IsHermitian)
    (h : ∀ y, Tendsto (fun a => (star y ⬝ᵥ M a *ᵥ y).re) l
      (𝓝 (star y ⬝ᵥ G *ᵥ y).re)) : Tendsto M l (𝓝 G) := by
  have ht : Tendsto (fun a y => (star y ⬝ᵥ M a *ᵥ y).re) l
      (𝓝 (fun y => (star y ⬝ᵥ G *ᵥ y).re)) := tendsto_pi_nhds.mpr h
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have hc : Continuous (polarEntry i j) := by unfold polarEntry; fun_prop
  have hh := (hc.tendsto _).comp ht
  simp only [Function.comp_def, polarEntry_eq i j hG, polarEntry_eq i j (hM _)] at hh
  exact hh

end Polarization

section GraphMatrix

/-- Hermitian column matrix of `frameGraphSq`. -/
def frameGraphMatrix (σ : E →+* ℂ) (c : I → ℝ) (L : I → ι → E)
    (a : I → 𝓞 E) (A : Matrix ι ι (𝓞 E)) : Matrix ι ι ℂ :=
  let X := Matrix.of fun i j => σ (A i j)
  let W := weightedMatrix σ (fun i => Real.exp (-c i)) (fun i j => (a i : E) * L i j)
  (1 + 1) + Xᴴ * X + Wᴴ * W

theorem frameGraphMatrix_posDef (σ : E →+* ℂ) (c : I → ℝ) (L : I → ι → E)
    (a : I → 𝓞 E) (A : Matrix ι ι (𝓞 E)) : (frameGraphMatrix σ c L a A).PosDef :=
  ((PosDef.one.add PosDef.one).add_posSemidef (posSemidef_conjTranspose_mul_self _)).add_posSemidef
    (posSemidef_conjTranspose_mul_self _)

theorem frameGraphMatrix_apply (σ : E →+* ℂ) (c : I → ℝ) (L : I → ι → E)
    (a : I → 𝓞 E) (A : Matrix ι ι (𝓞 E)) (y : ι → ℂ) :
    (star y ⬝ᵥ frameGraphMatrix σ c L a A *ᵥ y).re = frameGraphSq σ c L a A y := by
  have he : (star y ⬝ᵥ y).re = ∑ j, ‖y j‖ ^ 2 := by
    simpa only [conjTranspose_one, Matrix.one_mul, one_mulVec] using
      gram_value (1 : Matrix ι ι ℂ) y
  dsimp only [frameGraphMatrix, frameGraphSq]
  simp only [add_mulVec, one_mulVec, dotProduct_add, Complex.add_re, he,
    weightedMatrix_gram]
  rw [gram_value, ← two_mul]
  congr 1
  unfold framePacketSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [exp_neg_two]
  simp [frameRow, Finset.mul_sum, mul_assoc]

/-- Entrywise convergence of the normalized graph matrix in §8.6. -/
theorem tendsto_frameGraphMatrix (σ : E →+* ℂ) (c : I → ℝ) (L : I → ι → E)
    (a : ℝ → I → 𝓞 E) (A : ℝ → Matrix ι ι (𝓞 E)) {G : Matrix ι ι ℂ}
    (hG : G.IsHermitian) (h : ∀ y, Tendsto
      (fun H => Real.exp (-2 * H) * frameGraphSq σ c L (a H) (A H) y)
      atTop (𝓝 (star y ⬝ᵥ G *ᵥ y).re)) :
    Tendsto (fun H => (Real.exp (-2 * H) : ℂ) • frameGraphMatrix σ c L (a H) (A H))
      atTop (𝓝 G) := by
  refine tendsto_hermitian_of_columns (fun H =>
    (frameGraphMatrix_posDef σ c L (a H) (A H)).isHermitian.smul
      (show IsSelfAdjoint (Real.exp (-2 * H) : ℂ) by
        rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal])) hG ?_
  intro y
  simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_im,
    Complex.ofReal_re, zero_mul, sub_zero, frameGraphMatrix_apply] using h y

end GraphMatrix

section GramLimits

/-- Log volume of independent rows `P` in the dual of the column metric `G`.
Differences for successive prefixes give the log Gram–Schmidt lengths. -/
def frameLogGram (G : Matrix ι ι ℂ) (P : Matrix I ι ℂ) : ℝ :=
  Real.log ‖(P * G⁻¹ * Pᴴ).det‖ / 2

/-- The dual Gram determinant is continuous at a positive definite column metric. -/
theorem tendsto_frame_gram_det {α : Type*} {l : Filter α} {M : α → Matrix ι ι ℂ}
    {G : Matrix ι ι ℂ} (hG : G.PosDef) (h : Tendsto M l (𝓝 G)) (P : Matrix I ι ℂ) :
    Tendsto (fun a => (P * (M a)⁻¹ * Pᴴ).det) l (𝓝 (P * G⁻¹ * Pᴴ).det) := by
  have hi : ContinuousAt (fun m : Matrix ι ι ℂ => m⁻¹) G := by
    apply continuousAt_matrix_inv
    simp only [show (Ring.inverse : ℂ → ℂ) = Inv.inv by funext z; exact Ring.inverse_eq_inv z]
    exact continuousAt_inv₀ hG.det_pos.ne'
  have hc : Continuous (fun X : Matrix ι ι ℂ => (P * X * Pᴴ).det) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_det
  exact (hc.tendsto G⁻¹).comp (hi.tendsto.comp h)

theorem tendsto_frameLogGram {α : Type*} {l : Filter α} {M : α → Matrix ι ι ℂ}
    {G : Matrix ι ι ℂ} (hG : G.PosDef) (h : Tendsto M l (𝓝 G))
    {P : Matrix I ι ℂ} (hP : LinearIndependent ℂ P.row) :
    Tendsto (fun a => frameLogGram (M a) P) l (𝓝 (frameLogGram G P)) := by
  have hp := hG.inv.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff.mpr hP)
  exact ((tendsto_frame_gram_det hG h P).norm.log
    (norm_ne_zero_iff.mpr hp.det_pos.ne')).div_const 2

/-- Exact change of log row volume when normalizing the column form. -/
theorem frameLogGram_normalize {G : Matrix ι ι ℂ} (hG : G.PosDef)
    {P : Matrix I ι ℂ} (hP : LinearIndependent ℂ P.row) (H : ℝ) :
    frameLogGram ((Real.exp (-2 * H) : ℂ) • G) P =
      frameLogGram G P + (Fintype.card I : ℝ) * H := by
  let c : ℂ := Real.exp (-2 * H)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  let _ : Invertible c := invertibleOfNonzero hc
  have hdet := (hG.inv.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff.mpr hP)).det_pos
  unfold frameLogGram
  rw [Matrix.inv_smul _ c ((Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit), invOf_eq_inv,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.det_smul, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (pow_ne_zero _ (inv_ne_zero hc)))
      (norm_ne_zero_iff.mpr hdet.ne'), norm_pow, Real.log_pow, norm_inv, Real.log_inv]
  unfold c
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp]
  ring

/-- Log row volume has a slope of `-card I` in the unnormalized graph metric. -/
theorem tendsto_frameLogGram_scaled {M : ℝ → Matrix ι ι ℂ}
    {G : Matrix ι ι ℂ} (hM : ∀ H, (M H).PosDef) (hG : G.PosDef)
    (h : Tendsto (fun H => (Real.exp (-2 * H) : ℂ) • M H) atTop (𝓝 G))
    {P : Matrix I ι ℂ} (hP : LinearIndependent ℂ P.row) :
    Tendsto (fun H => frameLogGram (M H) P + (Fintype.card I : ℝ) * H)
      atTop (𝓝 (frameLogGram G P)) := by
  simpa only [frameLogGram_normalize (hM _) hP] using tendsto_frameLogGram hG h hP

/-- For nested row prefixes `P` and `Q`, their log-volume difference gives the
log volume of the quotient. A one-row increment gives a log Gram–Schmidt length. -/
theorem tendsto_frameLogGram_difference {J : Type*} [Fintype J] {M : ℝ → Matrix ι ι ℂ}
    {G : Matrix ι ι ℂ} (hM : ∀ H, (M H).PosDef) (hG : G.PosDef)
    (h : Tendsto (fun H => (Real.exp (-2 * H) : ℂ) • M H) atTop (𝓝 G))
    {P : Matrix I ι ℂ} {Q : Matrix J ι ℂ} (hP : LinearIndependent ℂ P.row)
    (hQ : LinearIndependent ℂ Q.row) :
    Tendsto (fun H => frameLogGram (M H) Q - frameLogGram (M H) P +
        ((Fintype.card J : ℝ) - Fintype.card I) * H)
      atTop (𝓝 (frameLogGram G Q - frameLogGram G P)) := by
  refine ((tendsto_frameLogGram_scaled hM hG h hQ).sub
    (tendsto_frameLogGram_scaled hM hG h hP)).congr' (.of_forall fun H => ?_)
  dsimp only
  ring

end GramLimits

section LogCost

/-- The embeddingwise logarithmic asymptotic from `eq:Dscale`, with the offset
written separately for use in the determinant cost. -/
theorem tendsto_frame_log_scalar {a : ℝ → ℂ} {c t : ℝ} (ht : 0 < t)
    (h : Tendsto (fun H => (Real.exp (-H - c) : ℂ) * a H) atTop (𝓝 (t : ℂ))) :
    Tendsto (fun H => Real.log ‖a H‖ - H - c) atTop (𝓝 (Real.log t)) := by
  have hn := h.norm
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at hn
  refine (hn.log ht.ne').congr' ?_
  filter_upwards [hn.eventually_ne ht.ne'] with H hH
  have ha : a H ≠ 0 := by
    intro he
    simp [he] at hH
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr ha), Real.log_exp]
  ring

variable [NumberField E]

omit [Fintype I] in
/-- The average log-scaling asymptotic over all embeddings, for each packet. -/
theorem tendsto_frame_log_mean {t : (E →+* ℂ) → I → ℝ} {a : ℝ → I → 𝓞 E} {c : I → ℝ}
    (ht : ∀ σ i, 0 < t σ i)
    (h : ∀ σ i, Tendsto (fun H => (Real.exp (-H - c i) : ℂ) * σ (a H i))
      atTop (𝓝 (t σ i : ℂ))) (i : I) :
    Tendsto (fun H => (∑ σ : E →+* ℂ, Real.log ‖σ (a H i)‖) /
        (Fintype.card (E →+* ℂ) : ℝ) - H - c i)
      atTop (𝓝 ((∑ σ : E →+* ℂ, Real.log (t σ i)) / (Fintype.card (E →+* ℂ) : ℝ))) := by
  have hs := tendsto_finsetSum Finset.univ fun σ _ =>
    tendsto_frame_log_scalar (a := fun H => σ (a H i)) (ht σ i) (h σ i)
  have hn : (Fintype.card (E →+* ℂ) : ℝ) ≠ 0 := by positivity
  refine (hs.div_const (Fintype.card (E →+* ℂ) : ℝ)).congr' (.of_forall fun H => ?_)
  dsimp only
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  field_simp

omit [Fintype I] in
/-- The same asymptotic keeping the offset in the limit. -/
theorem tendsto_frame_log_mean_offset {t : (E →+* ℂ) → I → ℝ} {a : ℝ → I → 𝓞 E} {c : I → ℝ}
    (ht : ∀ σ i, 0 < t σ i)
    (h : ∀ σ i, Tendsto (fun H => (Real.exp (-H - c i) : ℂ) * σ (a H i))
      atTop (𝓝 (t σ i : ℂ))) (i : I) :
    Tendsto (fun H => (∑ σ : E →+* ℂ, Real.log ‖σ (a H i)‖) /
        (Fintype.card (E →+* ℂ) : ℝ) - H)
      atTop (𝓝 (c i + (∑ σ : E →+* ℂ, Real.log (t σ i)) / (Fintype.card (E →+* ℂ) : ℝ))) := by
  simpa only [add_sub_cancel] using (tendsto_frame_log_mean ht h i).const_add (c i)

/-- Full change of the integrated log determinant, after removal of its linear
term in the graph scale. -/
theorem tendsto_frame_log_cost {t : (E →+* ℂ) → I → ℝ} {a : ℝ → I → 𝓞 E} {c : I → ℝ}
    (ht : ∀ σ i, 0 < t σ i)
    (h : ∀ σ i, Tendsto (fun H => (Real.exp (-H - c i) : ℂ) * σ (a H i))
      atTop (𝓝 (t σ i : ℂ))) (R : I → ℝ) :
    Tendsto (fun H => -(∑ i, R i * ((∑ σ : E →+* ℂ, Real.log ‖σ (a H i)‖) /
        (Fintype.card (E →+* ℂ) : ℝ))) + H * (∑ i, R i))
      atTop (𝓝 (-(∑ i, R i * c i) - ∑ i, R i *
        ((∑ σ : E →+* ℂ, Real.log (t σ i)) / (Fintype.card (E →+* ℂ) : ℝ)))) := by
  have hs := tendsto_finsetSum Finset.univ fun i _ =>
    (tendsto_frame_log_mean ht h i).const_mul (R i)
  refine (tendsto_const_nhds.sub hs).congr' (.of_forall fun H => ?_)
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end LogCost

section Quotients

/-- A row prefix of length `baseRank`, extended by a block of `rank` rows, at each
embedding. Taking `rank = 1` models a single step in Gram–Schmidt. -/
structure FrameQuotient (κ ι : Type*) where
  baseRank : ℕ
  rank : ℕ
  rows : κ → Matrix (Fin (baseRank + rank)) ι ℂ
  independent : ∀ σ, LinearIndependent ℂ (rows σ).row

namespace FrameQuotient

variable {κ : Type*} [Fintype κ]

/-- Restrict the full row matrix to its initial segment. -/
def initial (F : FrameQuotient κ ι) (σ : κ) : Matrix (Fin F.baseRank) ι ℂ :=
  (F.rows σ).submatrix (Fin.castAdd F.rank) id

omit [Fintype κ] [Fintype ι] in
lemma independent_initial (F : FrameQuotient κ ι) (σ : κ) :
    LinearIndependent ℂ (F.initial σ).row :=
  (F.independent σ).comp (Fin.castAdd F.rank) (Fin.castAdd_injective _ _)

/-- Mean log volume of the quotient in the row metric dual to `G`. -/
def logVolume (F : FrameQuotient κ ι) (G : κ → Matrix ι ι ℂ) : ℝ :=
  (∑ σ, (frameLogGram (G σ) (F.rows σ) - frameLogGram (G σ) (F.initial σ))) /
    (Fintype.card κ : ℝ)

variable [Nonempty κ] {M : ℝ → κ → Matrix ι ι ℂ} {G : κ → Matrix ι ι ℂ}

/-- The correction for a quotient of rank `r` is exactly `rH`. -/
theorem tendsto_logVolume (F : FrameQuotient κ ι) (hM : ∀ H σ, (M H σ).PosDef)
    (hG : ∀ σ, (G σ).PosDef)
    (h : ∀ σ, Tendsto (fun H => (Real.exp (-2 * H) : ℂ) • M H σ) atTop (𝓝 (G σ))) :
    Tendsto (fun H => F.logVolume (M H) + F.rank * H) atTop (𝓝 (F.logVolume G)) := by
  have hs := tendsto_finsetSum Finset.univ fun σ _ =>
    tendsto_frameLogGram_difference (M := fun H => M H σ)
      (fun H => hM H σ) (hG σ) (h σ) (F.independent_initial σ) (F.independent σ)
  have hn : (Fintype.card κ : ℝ) ≠ 0 := by positivity
  refine (hs.div_const (Fintype.card κ : ℝ)).congr' (.of_forall fun H => ?_)
  dsimp only [logVolume]
  simp only [Fintype.card_fin, Nat.cast_add, add_sub_cancel_left,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  field_simp

/-- In a flag charge the height corrections cancel. For successive one-row
increments the hypothesis reduces to `∑ j, w j = 0`. -/
theorem tendsto_charge (F : I → FrameQuotient κ ι) (w : I → ℝ)
    (hw : ∑ j, w j * (F j).rank = 0) (hM : ∀ H σ, (M H σ).PosDef)
    (hG : ∀ σ, (G σ).PosDef)
    (h : ∀ σ, Tendsto (fun H => (Real.exp (-2 * H) : ℂ) • M H σ) atTop (𝓝 (G σ))) :
    Tendsto (fun H => ∑ j, w j * (F j).logVolume (M H))
      atTop (𝓝 (∑ j, w j * (F j).logVolume G)) := by
  have hs := tendsto_finsetSum Finset.univ fun j _ =>
    ((F j).tendsto_logVolume hM hG h).const_mul (w j)
  refine hs.congr' (.of_forall fun H => ?_)
  dsimp only
  simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, hw, zero_mul,
    add_zero]

end FrameQuotient
end Quotients

end TwoBand.Volume
