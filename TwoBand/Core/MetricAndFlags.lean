import TwoBand.Height.LocalLayers
import OAI.NumberTheory.Transcendence.Arith.Place.Below
import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas

/-!
# Core · Hermitian Metrics, Unimodular Flags, Heights, and Local Contacts

Generic extraction of the metric, flag, height, and local contact layer:
1. Arbitrary determinant-1 real `2 × 2` metric `L : Matrix (Fin 2) (Fin 2) ℝ`:
   `rowNormSq`, `metricNormSq`, `norm_det_le_metricNorm`, `hMetric`, `hMetric_smul`,
   `hMetric_primitive_int`.
2. Specialized determinant-1 hexagonal metric `hexMat` and `hHex := hMetric hexMat`:
   `hexMat_det`, `hexMat_mul_transpose`, `hexNormSq`, `hexInner`, `hexInner_mark_coeffs_eq_zero`,
   `hexNormSq_mark_embed`, `norm_det_le_hexNorm`.
3. Unimodular integer flags `UnimodFlag`, `coordFlag0`, `coordFlag1`, `flagSix`, `completeToSL2`.
4. Projective local contact `localContact`, product-formula height inequality
   `sum_localContact_le_hMetric_add` / `sum_localContact_le_hHex_add`, `localContact_unimodFlag`.
5. Local degree weight sum `sum_weight_pPlaces` and Galois invariance `weight_comap_aut`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Core

open scoped BigOperators Classical Matrix Real
open NumberField OAI.NumberTheory.Transcendence.Arith

/-! ## Section 1 · General Determinant-1 Metric `L` and Projective Height `hMetric` -/

/-- Squared Euclidean norm `‖z 0‖² + ‖z 1‖²` on `ℂ²`. -/
def rowNormSq (z : Fin 2 → ℂ) : ℝ := ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2

/-- Squared Hermitian norm `‖z L‖₂²` induced by a real `2 × 2` factor `L`. -/
def metricNormSq (L : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℂ) : ℝ :=
  rowNormSq (z ᵥ* L.map Complex.ofReal)

lemma metricNormSq_nonneg (L : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℂ) :
    0 ≤ metricNormSq L z := by
  unfold metricNormSq rowNormSq; positivity

lemma metricNormSq_pos {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det ≠ 0)
    {z : Fin 2 → ℂ} (hz : z ≠ 0) : 0 < metricNormSq L z := by
  have hnn := metricNormSq_nonneg L z
  refine lt_of_le_of_ne hnn fun h0 => hz ?_
  have hsq0 : ‖(z ᵥ* L.map Complex.ofReal) 0‖ ^ 2 + ‖(z ᵥ* L.map Complex.ofReal) 1‖ ^ 2 = 0 := h0.symm
  have hw0 : (z ᵥ* L.map Complex.ofReal) 0 = 0 := by
    have : ‖(z ᵥ* L.map Complex.ofReal) 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖(z ᵥ* L.map Complex.ofReal) 1‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  have hw1 : (z ᵥ* L.map Complex.ofReal) 1 = 0 := by
    have : ‖(z ᵥ* L.map Complex.ofReal) 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖(z ᵥ* L.map Complex.ofReal) 0‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  have hw : z ᵥ* L.map Complex.ofReal = 0 := by
    funext j; fin_cases j <;> assumption
  have hdetC : (L.map Complex.ofReal).det ≠ 0 := by
    have hmap : (L.map Complex.ofReal).det = (L.det : ℂ) := by
      change (Complex.ofRealHom.mapMatrix L).det = _
      rw [← RingHom.map_det]; rfl
    rw [hmap]
    exact Complex.ofReal_ne_zero.mpr hL
  have hmul := congrArg (fun v => v ᵥ* (L.map Complex.ofReal)⁻¹) hw
  rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetC), Matrix.vecMul_one] at hmul
  exact hmul

lemma metricNormSq_smul (L : Matrix (Fin 2) (Fin 2) ℝ) (c : ℂ) (z : Fin 2 → ℂ) :
    metricNormSq L (c • z) = ‖c‖ ^ 2 * metricNormSq L z := by
  unfold metricNormSq rowNormSq
  rw [Matrix.smul_vecMul]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  ring

/-- Hadamard determinant inequality for any determinant-1 real metric factor `L`:
`‖det !![x; y]‖ ≤ ‖x L‖₂ * ‖y L‖₂`. -/
theorem norm_det_le_metricNorm {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1)
    (x y : Fin 2 → ℂ) :
    ‖x 0 * y 1 - x 1 * y 0‖ ≤ Real.sqrt (metricNormSq L x) * Real.sqrt (metricNormSq L y) := by
  let x' : Fin 2 → ℂ := x ᵥ* L.map Complex.ofReal
  let y' : Fin 2 → ℂ := y ᵥ* L.map Complex.ofReal
  have hdet : x' 0 * y' 1 - x' 1 * y' 0 = x 0 * y 1 - x 1 * y 0 := by
    have hd : ((L.det : ℝ) : ℂ) = 1 := by rw [hL, Complex.ofReal_one]
    have hmat : x' 0 * y' 1 - x' 1 * y' 0 = (x 0 * y 1 - x 1 * y 0) * ((L.det : ℝ) : ℂ) := by
      simp only [x', y', Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.det_fin_two, Complex.ofReal_sub, Complex.ofReal_mul]
      ring
    rw [hmat, hd, mul_one]
  rw [← hdet, ← Real.sqrt_mul (metricNormSq_nonneg L x)]
  refine Real.le_sqrt_of_sq_le ?_
  change ‖x' 0 * y' 1 - x' 1 * y' 0‖ ^ 2 ≤ (‖x' 0‖ ^ 2 + ‖x' 1‖ ^ 2) * (‖y' 0‖ ^ 2 + ‖y' 1‖ ^ 2)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  nlinarith [sq_nonneg ((x' 0).re * (y' 0).re + (x' 0).im * (y' 0).im +
      (x' 1).re * (y' 1).re + (x' 1).im * (y' 1).im),
    sq_nonneg ((x' 0).im * (y' 0).re - (x' 0).re * (y' 0).im +
      (x' 1).im * (y' 1).re - (x' 1).re * (y' 1).im)]

/-- Global projective height relative to a real `2 × 2` metric factor `L`:
`h_L([X]) = (1/[K:ℚ]) ∑_{σ:K→ℂ} log ‖σ(X) L‖₂ + ∑_{v fin} n_v log max_j |X_j|_v`. -/
def hMetric (L : Matrix (Fin 2) (Fin 2) ℝ) {K : Type*} [Field K] [NumberField K]
    (X : Fin 2 → K) : ℝ :=
  (𝔼 σ : K →+* ℂ, (1 / 2 : ℝ) * Real.log (metricNormSq L (fun j => σ (X j)))) +
    ∑ᶠ v : FinPlace K, v.place.weight * Real.log (max (v.abv (X 0)) (v.abv (X 1)))

lemma max_abv_pos_of_ne_zero {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) {X : Fin 2 → K} (hX : X ≠ 0) :
    0 < max (v.abv (X 0)) (v.abv (X 1)) := by
  by_contra hle
  push Not at hle
  have h0 : v.abv (X 0) = 0 := le_antisymm ((le_max_left _ _).trans hle) (v.abv.nonneg _)
  have h1 : v.abv (X 1) = 0 := le_antisymm ((le_max_right _ _).trans hle) (v.abv.nonneg _)
  apply hX
  funext j
  fin_cases j
  · exact v.abv.eq_zero.mp h0
  · exact v.abv.eq_zero.mp h1

lemma hasFiniteSupport_fin_log_max {K : Type*} [Field K] [NumberField K]
    {X : Fin 2 → K} (hX : X ≠ 0) :
    Function.HasFiniteSupport
      (fun v : FinPlace K => v.place.weight * Real.log (max (v.abv (X 0)) (v.abv (X 1)))) := by
  have hfin : ∀ j : Fin 2, X j ≠ 0 → Set.Finite {v : FinPlace K | v.abv (X j) ≠ 1} := fun j hj => by
    have hm := Place.hasFiniteMulSupport hj
    exact hm.preimage Place.fin_injective.injOn
  have hsub : Function.support
      (fun v : FinPlace K => v.place.weight * Real.log (max (v.abv (X 0)) (v.abv (X 1)))) ⊆
      (if h0 : X 0 ≠ 0 then {v : FinPlace K | v.abv (X 0) ≠ 1} else ∅) ∪
      (if h1 : X 1 ≠ 0 then {v : FinPlace K | v.abv (X 1) ≠ 1} else ∅) := by
    intro v hv
    simp only [Function.mem_support, ne_eq] at hv
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    have hmax1 : max (v.abv (X 0)) (v.abv (X 1)) = 1 := by
      by_cases h0 : X 0 = 0
      · have h1 : X 1 ≠ 0 := by
          intro h1; apply hX; funext j; fin_cases j <;> assumption
        have hv1 : v.abv (X 1) = 1 := by
          have := hnot.2; simp [h1] at this; exact this
        simp [h0, hv1]
      · have hv0 : v.abv (X 0) = 1 := by
          have := hnot.1; simp [h0] at this; exact this
        by_cases h1 : X 1 = 0
        · simp [h1, hv0]
        · have hv1 : v.abv (X 1) = 1 := by
            have := hnot.2; simp [h1] at this; exact this
          simp [hv0, hv1]
    exact hv (by simp [hmax1])
  refine Set.Finite.subset (Set.Finite.union ?_ ?_) hsub
  · split_ifs with h0
    · exact hfin 0 h0
    · exact Set.finite_empty
  · split_ifs with h1
    · exact hfin 1 h1
    · exact Set.finite_empty

/-- Projective invariance `hMetric L (c • X) = hMetric L X` for `det L ≠ 0`, `c ≠ 0`, `X ≠ 0`. -/
theorem hMetric_smul {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det ≠ 0)
    {K : Type*} [Field K] [NumberField K]
    {X : Fin 2 → K} (hX : X ≠ 0) {c : K} (hc : c ≠ 0) :
    hMetric L (c • X) = hMetric L X := by
  unfold hMetric
  have harch :
      (𝔼 σ : K →+* ℂ, (1 / 2 : ℝ) * Real.log (metricNormSq L (fun j => σ ((c • X) j)))) =
      (𝔼 σ : K →+* ℂ, (1 / 2 : ℝ) * Real.log (metricNormSq L (fun j => σ (X j)))) +
        (𝔼 σ : K →+* ℂ, Real.log ‖σ c‖) := by
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun σ _ => ?_
    have hvec : (fun j : Fin 2 => σ ((c • X) j)) = σ c • (fun j => σ (X j)) := by
      funext j; simp
    have hpos_x : 0 < metricNormSq L (fun j => σ (X j)) := by
      apply metricNormSq_pos hL
      intro h0
      apply hX
      funext j
      exact σ.injective ((congrFun h0 j).trans (map_zero σ).symm)
    have hpos_c : 0 < ‖σ c‖ := norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hc)
    rw [hvec, metricNormSq_smul, Real.log_mul (pow_pos hpos_c 2).ne' hpos_x.ne', Real.log_pow]
    push_cast; ring
  have hfin_supp_c : Function.HasFiniteSupport (fun v : FinPlace K => v.place.weight * Real.log (v.abv c)) := by
    have hm := Place.hasFiniteMulSupport hc
    refine (hm.preimage Place.fin_injective.injOn).subset fun v hv => ?_
    simp only [Function.mem_support, ne_eq] at hv
    intro h1
    change v.abv c = 1 at h1
    exact hv (by rw [h1, Real.log_one, mul_zero])
  have hfin :
      (∑ᶠ v : FinPlace K, v.place.weight * Real.log (max (v.abv ((c • X) 0)) (v.abv ((c • X) 1)))) =
      (∑ᶠ v : FinPlace K, v.place.weight * Real.log (max (v.abv (X 0)) (v.abv (X 1)))) +
        ∑ᶠ v : FinPlace K, v.place.weight * Real.log (v.abv c) := by
    rw [← finsum_add_distrib (hasFiniteSupport_fin_log_max hX) hfin_supp_c]
    refine finsum_congr fun v => ?_
    have hc_pos : 0 < v.abv c := v.abv.pos hc
    have hmax_pos : 0 < max (v.abv (X 0)) (v.abv (X 1)) := max_abv_pos_of_ne_zero v hX
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← mul_max_of_nonneg _ _ hc_pos.le]
    rw [Real.log_mul hc_pos.ne' hmax_pos.ne']
    ring
  have hprod :
      (𝔼 σ : K →+* ℂ, Real.log ‖σ c‖) +
        ∑ᶠ v : FinPlace K, v.place.weight * Real.log (v.abv c) = 0 := by
    have hinf_eq : (𝔼 σ : K →+* ℂ, Real.log ‖σ c‖) =
        ∑ᶠ v : Place K, if v.base = none then v.weight * Real.log (v.abv c) else 0 := by
      have h := Emb.expect_place (K := K) none (fun v => Real.log (v.abv c))
      rw [← h]; rfl
    have hsupp_all : Function.HasFiniteSupport (fun v : Place K => v.weight * Real.log (v.abv c)) := by
      refine (Place.hasFiniteMulSupport hc).subset fun v hv => ?_
      simp only [Function.mem_support, ne_eq] at hv
      intro h1
      change v.abv c = 1 at h1
      exact hv (by rw [h1, Real.log_one, mul_zero])
    have hfin_eq : (∑ᶠ v : FinPlace K, v.place.weight * Real.log (v.abv c)) =
        ∑ᶠ v : Place K, if v.base ≠ none then v.weight * Real.log (v.abv c) else 0 := by
      have hsub_supp : Function.HasFiniteSupport
          (fun v : Place K => if v.base ≠ none then v.weight * Real.log (v.abv c) else 0) :=
        hsupp_all.subset fun v hv => by
          simp only [Function.mem_support, ne_eq] at hv ⊢
          intro h0; exact hv (by simp [h0])
      rw [Place.finsum_split hsub_supp]
      have hinf0 : (∑ w : InfinitePlace K,
          if (Place.inf w).base ≠ none then (Place.inf w).weight * Real.log ((Place.inf w).abv c) else 0) = 0 := by
        simp
      rw [hinf0, zero_add]
      refine finsum_congr fun v => ?_
      simp
    have hpf := Place.product_formula c
    have hsupp1 : Function.HasFiniteSupport
        (fun v : Place K => if v.base = none then v.weight * Real.log (v.abv c) else 0) :=
      hsupp_all.subset fun v hv => by
        simp only [Function.mem_support, ne_eq] at hv ⊢
        intro h0; exact hv (by simp [h0])
    have hsupp2 : Function.HasFiniteSupport
        (fun v : Place K => if v.base ≠ none then v.weight * Real.log (v.abv c) else 0) :=
      hsupp_all.subset fun v hv => by
        simp only [Function.mem_support, ne_eq] at hv ⊢
        intro h0; exact hv (by simp [h0])
    rw [hinf_eq, hfin_eq, ← finsum_add_distrib hsupp1 hsupp2]
    calc ∑ᶠ v : Place K,
          ((if v.base = none then v.weight * Real.log (v.abv c) else 0) +
           (if v.base ≠ none then v.weight * Real.log (v.abv c) else 0))
        = ∑ᶠ v : Place K, v.weight * Real.log (v.abv c) := by
          refine finsum_congr fun v => ?_
          by_cases h : v.base = none <;> simp [h]
      _ = 0 := hpf
  rw [harch, hfin]
  linarith

/-- Exact `hMetric L` height of any primitive integer row `(a, b) ∈ ℤ²` (`IsCoprime a b`):
`hMetric L (a, b) = (1/2) * log (metricNormSq L ![(a : ℂ), (b : ℂ)])`. -/
theorem hMetric_primitive_int (L : Matrix (Fin 2) (Fin 2) ℝ)
    {K : Type*} [Field K] [NumberField K] {a b : ℤ} (hcop : IsCoprime a b) :
    hMetric L (K := K) ![(a : K), (b : K)] =
      (1 / 2 : ℝ) * Real.log (metricNormSq L ![(a : ℂ), (b : ℂ)]) := by
  unfold hMetric
  have hfin0 : ∀ v : FinPlace K, max (v.abv (a : K)) (v.abv (b : K)) = 1 := by
    intro v
    apply le_antisymm
    · exact max_le (v.abv_le_one (a : 𝓞 K)) (v.abv_le_one (b : 𝓞 K))
    · obtain ⟨u, w, huw⟩ := hcop
      have huwK : (u : K) * (a : K) + (w : K) * (b : K) = 1 := by exact_mod_cast huw
      have h1 : (1 : ℝ) = v.abv ((u : K) * (a : K) + (w : K) * (b : K)) := by
        rw [huwK, map_one]
      rw [h1]
      refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        exact (mul_le_of_le_one_left (v.abv.nonneg _) (v.abv_le_one (u : 𝓞 K))).trans
          (le_max_left _ _)
      · rw [map_mul]
        exact (mul_le_of_le_one_left (v.abv.nonneg _) (v.abv_le_one (w : 𝓞 K))).trans
          (le_max_right _ _)
  have hfin_zero :
      (∑ᶠ v : FinPlace K, v.place.weight * Real.log (max (v.abv (a : K)) (v.abv (b : K)))) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    rw [hfin0 v, Real.log_one, mul_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hfin_zero, add_zero]
  have hconst : ∀ σ : K →+* ℂ,
      (1 / 2 : ℝ) * Real.log (metricNormSq L (fun j : Fin 2 => σ (![(a : K), (b : K)] j))) =
        (1 / 2 : ℝ) * Real.log (metricNormSq L ![(a : ℂ), (b : ℂ)]) := by
    intro σ
    have hvec : (fun j : Fin 2 => σ (![(a : K), (b : K)] j)) = ![(a : ℂ), (b : ℂ)] := by
      funext j; fin_cases j <;> simp
    rw [hvec]
  simp_rw [hconst]
  exact Finset.expect_const (Finset.univ_nonempty (α := K →+* ℂ)) _

/-! ## Section 2 · Determinant-1 Hexagonal Hermitian Metric `hexMat` and `hHex` -/

/-- Explicit real 2×2 hexagonal metric factor `L` with `det L = 1` and
`L * Lᵀ = (2 / √3) * !![1, 1/2; 1/2, 1]`. -/
def hexMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt (2 / Real.sqrt 3), 0;
     Real.sqrt (2 / Real.sqrt 3) / 2, Real.sqrt (Real.sqrt 3 / 2)]

lemma hexMat_det : hexMat.det = 1 := by
  rw [hexMat, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_mul, sub_zero]
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt 3)]
  have h : 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 := by
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h3]
  rw [h, Real.sqrt_one]

lemma hexMat_mul_transpose :
    hexMat * hexMatᵀ = (2 / Real.sqrt 3) • !![(1 : ℝ), 1 / 2; 1 / 2, 1] := by
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have ha : Real.sqrt (2 / Real.sqrt 3) ^ 2 = 2 / Real.sqrt 3 :=
    Real.sq_sqrt (by positivity)
  have hc : Real.sqrt (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 / 2 :=
    Real.sq_sqrt (by positivity)
  ext i j
  fin_cases i <;> fin_cases j <;>
    rw [Matrix.mul_apply, Fin.sum_univ_two] <;>
    dsimp [hexMat, Matrix.transpose_apply, smul_eq_mul]
  · linear_combination ha
  · linear_combination ha / 2
  · linear_combination ha / 2
  · have hsum : (2 / Real.sqrt 3) / 4 + Real.sqrt 3 / 2 = 2 / Real.sqrt 3 := by
      field_simp [h3pos.ne']; linarith [h3sq]
    linear_combination ha / 4 + hc + hsum

/-- Squared hexagonal norm `‖z L_hex‖₂²` on `ℂ²`. -/
abbrev hexNormSq (z : Fin 2 → ℂ) : ℝ := metricNormSq hexMat z

/-- Hexagonal Hermitian inner product `⟨v L_hex, w L_hex⟩` on `ℂ²`. -/
def hexInner (v w : Fin 2 → ℂ) : ℂ :=
  (v ᵥ* hexMat.map Complex.ofReal) ⬝ᵥ star (w ᵥ* hexMat.map Complex.ofReal)

/-- Global hexagonal projective height `hHex := hMetric hexMat`. -/
abbrev hHex {K : Type*} [Field K] [NumberField K] (X : Fin 2 → K) : ℝ :=
  hMetric hexMat X

lemma hexNormSq_eq (z : Fin 2 → ℂ) :
    hexNormSq z = (2 / Real.sqrt 3) * (‖z 0‖ ^ 2 + (z 0 * starRingEnd ℂ (z 1)).re + ‖z 1‖ ^ 2) := by
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  set a : ℝ := Real.sqrt (2 / Real.sqrt 3)
  set c : ℝ := Real.sqrt (Real.sqrt 3 / 2)
  have ha : a ^ 2 = 2 / Real.sqrt 3 := Real.sq_sqrt (by positivity)
  have hc : c ^ 2 = Real.sqrt 3 / 2 := Real.sq_sqrt (by positivity)
  have hcomb : a ^ 2 / 4 + c ^ 2 = 2 / Real.sqrt 3 := by
    rw [ha, hc]; field_simp [h3pos.ne']; linarith [h3sq]
  have hv0 : (z ᵥ* hexMat.map Complex.ofReal) 0 = z 0 * (a : ℂ) + z 1 * ((a / 2 : ℝ) : ℂ) := by
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hexMat, a]
  have hv1 : (z ᵥ* hexMat.map Complex.ofReal) 1 = z 1 * (c : ℂ) := by
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hexMat, c]
  unfold hexNormSq metricNormSq rowNormSq
  rw [hv0, hv1, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  linear_combination
    ((z 0).re ^ 2 + (z 0).im ^ 2 + (z 0).re * (z 1).re + (z 0).im * (z 1).im) * ha +
    ((z 1).re ^ 2 + (z 1).im ^ 2) * hcomb

lemma hexNormSq_nonneg (z : Fin 2 → ℂ) : 0 ≤ hexNormSq z := metricNormSq_nonneg hexMat z

lemma hexNormSq_pos {z : Fin 2 → ℂ} (hz : z ≠ 0) : 0 < hexNormSq z :=
  metricNormSq_pos (by rw [hexMat_det]; exact one_ne_zero) hz

lemma hexNormSq_smul (c : ℂ) (z : Fin 2 → ℂ) : hexNormSq (c • z) = ‖c‖ ^ 2 * hexNormSq z :=
  metricNormSq_smul hexMat c z

lemma hexNormSq_int (a b : ℤ) :
    hexNormSq ![(a : ℂ), (b : ℂ)] =
      (2 / Real.sqrt 3) * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) := by
  rw [hexNormSq_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_intCast, map_intCast,
    ← Int.cast_mul, Complex.intCast_re, sq_abs]

private lemma complex_root_zeta_re_im {ζ : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ζ.re = -(1 / 2 : ℝ) ∧ ζ.im ^ 2 = 3 / 4 := by
  have hsq : (2 * ζ + 1) ^ 2 = -3 := by linear_combination 4 * hζ
  have hre := congrArg Complex.re hsq
  have him := congrArg Complex.im hsq
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
    Complex.im_ofNat] at hre him
  have him_prod : (2 * ζ.re + 1) * (2 * ζ.im) = 0 := by linarith
  have h2re : 2 * ζ.re + 1 = 0 := by
    rcases mul_eq_zero.mp him_prod with h1 | h2
    · exact h1
    · exfalso; nlinarith
  exact ⟨by linarith, by nlinarith⟩

/-- Orthogonality of `(1, ζ)` and `(-1, -ζ²)` in the hexagonal Hermitian metric. -/
theorem hexInner_mark_coeffs_eq_zero {ζ : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    hexInner ![1, ζ] ![-1, -ζ ^ 2] = 0 := by
  obtain ⟨hre, _⟩ := complex_root_zeta_re_im hζ
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  set a : ℝ := Real.sqrt (2 / Real.sqrt 3)
  set c : ℝ := Real.sqrt (Real.sqrt 3 / 2)
  have ha : a ^ 2 = 2 / Real.sqrt 3 := Real.sq_sqrt (by positivity)
  have hc : c ^ 2 = Real.sqrt 3 / 2 := Real.sq_sqrt (by positivity)
  have hcomb : a ^ 2 / 4 + c ^ 2 = 2 / Real.sqrt 3 := by
    rw [ha, hc]; field_simp [h3pos.ne']; linarith [h3sq]
  have hζ2 : ζ ^ 2 = -(ζ + 1) := by linear_combination hζ
  have hstar_ζ : starRingEnd ℂ ζ = -(ζ + 1) := by
    apply Complex.ext
    · simp only [Complex.conj_re, Complex.neg_re, Complex.add_re, Complex.one_re]; linarith
    · simp only [Complex.conj_im, Complex.neg_im, Complex.add_im, Complex.one_im]; ring
  have hstar_ζ2 : starRingEnd ℂ (ζ ^ 2) = ζ := by
    rw [hζ2, map_neg, map_add, map_one, hstar_ζ]; ring
  unfold hexInner
  simp only [dotProduct, Matrix.vecMul, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
    hexMat, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_mul, map_neg, map_one,
    Complex.ofReal_zero, Complex.conj_ofReal, hstar_ζ2]
  change (1 * (a : ℂ) + ζ * ((a / 2 : ℝ) : ℂ)) * (-1 * (a : ℂ) + -ζ * ((a / 2 : ℝ) : ℂ)) +
      (1 * 0 + ζ * (c : ℂ)) * (-1 * 0 + -ζ * (c : ℂ)) = 0
  have hrew : (1 * (a : ℂ) + ζ * ((a / 2 : ℝ) : ℂ)) * (-1 * (a : ℂ) + -ζ * ((a / 2 : ℝ) : ℂ)) +
      (1 * 0 + ζ * (c : ℂ)) * (-1 * 0 + -ζ * (c : ℂ)) =
      -((a : ℂ) ^ 2) * (1 + ζ) - ((a : ℂ) ^ 2 / 4 + (c : ℂ) ^ 2) * ζ ^ 2 := by
    push_cast; ring
  rw [hrew]
  have haC : (a : ℂ) ^ 2 = ((2 / Real.sqrt 3 : ℝ) : ℂ) := by exact_mod_cast ha
  have hcombC : (a : ℂ) ^ 2 / 4 + (c : ℂ) ^ 2 = ((2 / Real.sqrt 3 : ℝ) : ℂ) := by
    exact_mod_cast hcomb
  rw [hcombC, haC]
  linear_combination -((2 / Real.sqrt 3 : ℝ) : ℂ) * hζ

lemma hexNormSq_mark_coeff0 {ζ : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    hexNormSq ![1, ζ] = Real.sqrt 3 := by
  obtain ⟨hre, him⟩ := complex_root_zeta_re_im hζ
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [hexNormSq_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_one, one_pow, one_mul,
    Complex.conj_re, Complex.sq_norm, Complex.normSq_apply]
  have hval : 1 + ζ.re + (ζ.re * ζ.re + ζ.im * ζ.im) = 3 / 2 := by nlinarith
  rw [hval]
  field_simp [h3pos.ne']
  linarith [h3sq]

lemma hexNormSq_mark_coeff1 {ζ : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    hexNormSq ![-1, -ζ ^ 2] = Real.sqrt 3 := by
  have hζ2 : (ζ ^ 2) ^ 2 + ζ ^ 2 + 1 = 0 := by
    have h3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
    linear_combination ζ * h3 + hζ
  have hneg : ![-1, -ζ ^ 2] = (-1 : ℂ) • ![1, ζ ^ 2] := by
    funext j; fin_cases j <;> simp
  rw [hneg, hexNormSq_smul, norm_neg, norm_one, one_pow, one_mul, hexNormSq_mark_coeff0 hζ2]

theorem hexNormSq_mark_embed {ζ u : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    hexNormSq ![1 - u, ζ - ζ ^ 2 * u] = Real.sqrt 3 * (1 + ‖u‖ ^ 2) := by
  obtain ⟨hre, him⟩ := complex_root_zeta_re_im hζ
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hζ2 : ζ ^ 2 = -(ζ + 1) := by linear_combination hζ
  rw [hexNormSq_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hζ2, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
  have hinner :
      (1 - u.re) * (1 - u.re) + (0 - u.im) * (0 - u.im) +
        ((1 - u.re) * (ζ.re - (-(ζ.re + 1) * u.re - -(ζ.im + 0) * u.im)) -
          (0 - u.im) * -(ζ.im - (-(ζ.re + 1) * u.im + -(ζ.im + 0) * u.re))) +
        ((ζ.re - (-(ζ.re + 1) * u.re - -(ζ.im + 0) * u.im)) *
          (ζ.re - (-(ζ.re + 1) * u.re - -(ζ.im + 0) * u.im)) +
         (ζ.im - (-(ζ.re + 1) * u.im + -(ζ.im + 0) * u.re)) *
          (ζ.im - (-(ζ.re + 1) * u.im + -(ζ.im + 0) * u.re))) =
      (3 / 2) * (1 + (u.re * u.re + u.im * u.im)) := by
    have h1 : ζ.re = -(1 / 2 : ℝ) := hre
    rw [h1]
    linear_combination (1 + 2 * u.re + u.re ^ 2 + u.im ^ 2) * him
  rw [hinner]
  have h3frac : 2 / Real.sqrt 3 * (3 / 2 : ℝ) = Real.sqrt 3 := by
    field_simp [h3pos.ne']; linarith [h3sq]
  calc 2 / Real.sqrt 3 * (3 / 2 * (1 + (u.re * u.re + u.im * u.im)))
      = (2 / Real.sqrt 3 * (3 / 2)) * (1 + (u.re * u.re + u.im * u.im)) := by ring
    _ = Real.sqrt 3 * (1 + (u.re * u.re + u.im * u.im)) := by rw [h3frac]

theorem norm_det_le_hexNorm (x y : Fin 2 → ℂ) :
    ‖x 0 * y 1 - x 1 * y 0‖ ≤ Real.sqrt (hexNormSq x) * Real.sqrt (hexNormSq y) :=
  norm_det_le_metricNorm hexMat_det x y

theorem hHex_smul {K : Type*} [Field K] [NumberField K]
    {X : Fin 2 → K} (hX : X ≠ 0) {c : K} (hc : c ≠ 0) :
    hHex (c • X) = hHex X :=
  hMetric_smul (by rw [hexMat_det]; exact one_ne_zero) hX hc

theorem hHex_primitive_int {K : Type*} [Field K] [NumberField K]
    {a b : ℤ} (hcop : IsCoprime a b) :
    hHex (K := K) ![(a : K), (b : K)] =
      (1 / 2 : ℝ) * Real.log ((2 / Real.sqrt 3) * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2)) := by
  rw [hHex, hMetric_primitive_int hexMat hcop, ← hexNormSq, hexNormSq_int]

/-! ## Section 3 · Unimodular Integer Flags and Standard Flag Families -/

/-- An integer unimodular flag `(α, β) ∈ SL₂(ℤ)`. -/
structure UnimodFlag where
  α : Fin 2 → ℤ
  β : Fin 2 → ℤ
  det_eq : α 0 * β 1 - α 1 * β 0 = 1

namespace UnimodFlag

variable (F : UnimodFlag)

def alphaK (K : Type*) [Ring K] : Fin 2 → K := fun j => (F.α j : K)
def betaK (K : Type*) [Ring K] : Fin 2 → K := fun j => (F.β j : K)

def toMatrix (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  !![(F.α 0 : R), (F.α 1 : R); (F.β 0 : R), (F.β 1 : R)]

def pivot {R : Type*} [Ring R] (z : Fin 2 → R) : R :=
  z 0 * (F.β 1 : R) - z 1 * (F.β 0 : R)

def cross {R : Type*} [Ring R] (z : Fin 2 → R) : R :=
  (F.α 0 : R) * z 1 - (F.α 1 : R) * z 0

def slope {R : Type*} [Field R] (z : Fin 2 → R) : R :=
  F.cross z / F.pivot z

lemma isCoprime_alpha : IsCoprime (F.α 0) (F.α 1) :=
  ⟨F.β 1, -F.β 0, by linarith [F.det_eq]⟩

lemma det_cast (R : Type*) [CommRing R] :
    (F.α 0 : R) * (F.β 1 : R) - (F.α 1 : R) * (F.β 0 : R) = 1 := by
  have h := congrArg (Int.cast (R := R)) F.det_eq
  simpa using h

lemma toMatrix_det (R : Type*) [CommRing R] : (F.toMatrix R).det = 1 := by
  unfold toMatrix
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  exact F.det_cast R

lemma alphaK_ne_zero (K : Type*) [CommRing K] [Nontrivial K] : F.alphaK K ≠ 0 := by
  intro h0
  have hdet := F.det_cast K
  have hα0 : (F.α 0 : K) = 0 := congrFun h0 0
  have hα1 : (F.α 1 : K) = 0 := congrFun h0 1
  rw [hα0, hα1, zero_mul, zero_mul, sub_zero] at hdet
  exact zero_ne_one hdet

lemma coords {R : Type*} [CommRing R] (z : Fin 2 → R) (j : Fin 2) :
    z j = F.pivot z * (F.α j : R) + F.cross z * (F.β j : R) := by
  unfold pivot cross
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · linear_combination -z 0 * F.det_cast R
  · linear_combination -z 1 * F.det_cast R

lemma map_pivot {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (z : Fin 2 → R) :
    f (F.pivot z) = F.pivot (fun j => f (z j)) := by
  simp [pivot]

lemma map_cross {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (z : Fin 2 → R) :
    f (F.cross z) = F.cross (fun j => f (z j)) := by
  simp [cross]

lemma map_slope {R S : Type*} [Field R] [Field S] (f : R →+* S) (z : Fin 2 → R) :
    f (F.slope z) = F.slope (fun j => f (z j)) := by
  rw [slope, map_div₀, map_cross, map_pivot, slope]

lemma max_abv_eq_pivot {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) {z : Fin 2 → K} (hp : F.pivot z ≠ 0) (ht : v.abv (F.slope z) ≤ 1) :
    max (v.abv (z 0)) (v.abv (z 1)) = v.abv (F.pivot z) := by
  have hcross_le : v.abv (F.cross z) ≤ v.abv (F.pivot z) := by
    have hmul : F.cross z = F.pivot z * F.slope z := (mul_div_cancel₀ _ hp).symm
    rw [hmul, map_mul]
    exact mul_le_of_le_one_right (v.abv.nonneg _) ht
  apply le_antisymm
  · refine max_le ?_ ?_
    · rw [F.coords z 0]
      refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
      · rw [map_mul]; exact mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one (F.α 0 : 𝓞 K))
      · rw [map_mul]; exact (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one (F.β 0 : 𝓞 K))).trans hcross_le
    · rw [F.coords z 1]
      refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
      · rw [map_mul]; exact mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one (F.α 1 : 𝓞 K))
      · rw [map_mul]; exact (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one (F.β 1 : 𝓞 K))).trans hcross_le
  · unfold pivot
    rw [sub_eq_add_neg]
    refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one (F.β 1 : 𝓞 K))).trans
        (le_max_left _ _)
    · rw [v.abv.map_neg, map_mul]
      exact (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one (F.β 0 : 𝓞 K))).trans
        (le_max_right _ _)

lemma hMetric_alphaK_eq_archAvg (L : Matrix (Fin 2) (Fin 2) ℝ)
    {E K : Type*} [Field E] [NumberField E] [Field K] [NumberField K] :
    (∑ σ : E →+* ℂ, Real.log (Real.sqrt
      (‖((F.toMatrix E).map σ * L.map Complex.ofReal) 0 0‖ ^ 2 +
       ‖((F.toMatrix E).map σ * L.map Complex.ofReal) 0 1‖ ^ 2))) /
      (Fintype.card (E →+* ℂ) : ℝ) =
    hMetric L (F.alphaK K) := by
  have hvec : F.alphaK K = ![(F.α 0 : K), (F.α 1 : K)] := by
    funext j; fin_cases j <;> rfl
  have hterm : ∀ σ : E →+* ℂ,
      Real.log (Real.sqrt
        (‖((F.toMatrix E).map σ * L.map Complex.ofReal) 0 0‖ ^ 2 +
         ‖((F.toMatrix E).map σ * L.map Complex.ofReal) 0 1‖ ^ 2)) =
      (1 / 2 : ℝ) * Real.log (metricNormSq L ![(F.α 0 : ℂ), (F.α 1 : ℂ)]) := fun σ => by
    have hnorm : ‖((F.toMatrix E).map σ * L.map Complex.ofReal) 0 0‖ ^ 2 +
        ‖((F.toMatrix E).map σ * L.map Complex.ofReal) 0 1‖ ^ 2 =
        metricNormSq L ![(F.α 0 : ℂ), (F.α 1 : ℂ)] := by
      unfold metricNormSq rowNormSq
      have heq : ∀ j : Fin 2,
          ((F.toMatrix E).map σ * L.map Complex.ofReal) 0 j =
          (![(F.α 0 : ℂ), (F.α 1 : ℂ)] ᵥ* L.map Complex.ofReal) j := fun j => by
        simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.map_apply, toMatrix,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, map_intCast]
      rw [heq 0, heq 1]
    rw [hnorm, Real.log_sqrt (metricNormSq_nonneg L _)]
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (E →+* ℂ) : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hcard, hvec, hMetric_primitive_int L F.isCoprime_alpha]

end UnimodFlag

/-- Complete any nonzero vector `x : Fin 2 → E` over a field `E` to a unimodular matrix
`P ∈ SL₂(E)` whose first row is `x`. -/
def completeToSL2 {E : Type*} [Field E] (x : Fin 2 → E) (hx : x ≠ 0) :
    { P : Matrix (Fin 2) (Fin 2) E // P.det = 1 ∧ ∀ j : Fin 2, P 0 j = x j } :=
  if h0 : x 0 ≠ 0 then
    ⟨!![x 0, x 1; 0, (x 0)⁻¹], by
      rw [Matrix.det_fin_two]
      simp [mul_inv_cancel₀ h0],
      fun j => by fin_cases j <;> simp⟩
  else
    have h1 : x 1 ≠ 0 := by
      intro h1
      apply hx
      funext j
      fin_cases j
      · exact not_not.mp h0
      · exact h1
    ⟨!![x 0, x 1; -(x 1)⁻¹, 0], by
      rw [Matrix.det_fin_two]
      simp [mul_inv_cancel₀ h1],
      fun j => by fin_cases j <;> simp⟩

/-- Standard coordinate flags `(1, 0), (0, 1)` and `(0, 1), (-1, 0)`. -/
def coordFlag0 : UnimodFlag := ⟨![1, 0], ![0, 1], by decide⟩
def coordFlag1 : UnimodFlag := ⟨![0, 1], ![-1, 0], by decide⟩

/-- The six primitive rational flags of the hexagonal lattice:
indices `0, 1, 2` are the short class (twice height `h₀ = log(2/√3)`) and
indices `3, 4, 5` are the long class (twice height `h₁ = log(2√3)`). -/
def flagSix : Fin 6 → UnimodFlag
  | ⟨0, _⟩ => ⟨![0, 1], ![-1, 0], by decide⟩
  | ⟨1, _⟩ => ⟨![1, -1], ![0, 1], by decide⟩
  | ⟨2, _⟩ => ⟨![1, 0], ![0, 1], by decide⟩
  | ⟨3, _⟩ => ⟨![2, -1], ![-1, 1], by decide⟩
  | ⟨4, _⟩ => ⟨![1, 1], ![0, 1], by decide⟩
  | ⟨5, _⟩ => ⟨![1, -2], ![0, 1], by decide⟩

lemma hHex_flagSix_short (K : Type*) [Field K] [NumberField K] {j : Fin 6} (hj : j.val < 3) :
    hHex ((flagSix j).alphaK K) = (1 / 2 : ℝ) * TwoBand.Height.h0_const := by
  have hvec : (flagSix j).alphaK K = ![((flagSix j).α 0 : K), ((flagSix j).α 1 : K)] := by
    funext i; fin_cases i <;> rfl
  rw [hvec, hHex_primitive_int (flagSix j).isCoprime_alpha]
  fin_cases j <;> simp_all [flagSix, TwoBand.Height.h0_const]

lemma hHex_flagSix_long (K : Type*) [Field K] [NumberField K] {j : Fin 6} (hj : 3 ≤ j.val) :
    hHex ((flagSix j).alphaK K) = (1 / 2 : ℝ) * TwoBand.Height.h1_const := by
  have hvec : (flagSix j).alphaK K = ![((flagSix j).α 0 : K), ((flagSix j).α 1 : K)] := by
    funext i; fin_cases i <;> rfl
  rw [hvec, hHex_primitive_int (flagSix j).isCoprime_alpha]
  have h3 : (2 / Real.sqrt 3) * (3 : ℝ) = 2 * Real.sqrt 3 := by
    have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    field_simp [h3pos.ne']; linarith [h3sq]
  fin_cases j
  · simp at hj
  · simp at hj
  · simp at hj
  · simp only [flagSix, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat, Int.cast_neg,
      Int.cast_one, TwoBand.Height.h1_const]
    have hq : (2 : ℝ) ^ 2 + 2 * -1 + (-1) ^ 2 = 3 := by norm_num
    rw [hq, h3]
  · simp only [flagSix, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one,
      TwoBand.Height.h1_const]
    have hq : (1 : ℝ) ^ 2 + 1 * 1 + 1 ^ 2 = 3 := by norm_num
    rw [hq, h3]
  · simp only [flagSix, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, TwoBand.Height.h1_const]
    have hq : (1 : ℝ) ^ 2 + 1 * -2 + (-2) ^ 2 = 3 := by norm_num
    rw [hq, h3]

lemma hHex_flagSix_lt_one (K : Type*) [Field K] [NumberField K] (j : Fin 6) :
    hHex ((flagSix j).alphaK K) < 1 := by
  have hlog2sqrt3 : Real.log (2 * Real.sqrt 3) < 2 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    have h1 : (2 * Real.sqrt 3) ^ 2 < (Real.exp 2) ^ 2 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        nlinarith
      have hsq : (2 * Real.sqrt 3) ^ 2 = 12 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      rw [hsq]
      nlinarith
    nlinarith [Real.exp_pos 2, show (0 : ℝ) < 2 * Real.sqrt 3 by positivity]
  by_cases hj : j.val < 3
  · rw [hHex_flagSix_short K hj, TwoBand.Height.h0_const]
    have hlt : 2 / Real.sqrt 3 < 2 * Real.sqrt 3 := by
      have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_lt_iff₀ h3pos]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have := Real.log_lt_log (by positivity) hlt
    linarith
  · rw [hHex_flagSix_long K (by omega), TwoBand.Height.h1_const]
    linarith

/-! ## Section 4 · Local Contact and Product-Formula Height Inequality -/

/-- Local projective contact `log max_j |X_j|_v + log max_j |Y_j|_v - log |det(X, Y)|_v`. -/
def localContact {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) (X Y : Fin 2 → K) : ℝ :=
  Real.log (max (v.abv (X 0)) (v.abv (X 1))) +
  Real.log (max (v.abv (Y 0)) (v.abv (Y 1))) -
  Real.log (v.abv (X 0 * Y 1 - X 1 * Y 0))

lemma localContact_nonneg {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) {X Y : Fin 2 → K} (hdet : X 0 * Y 1 - X 1 * Y 0 ≠ 0) :
    0 ≤ localContact v X Y := by
  have hX : X ≠ 0 := fun h => hdet (by simp [h])
  have hY : Y ≠ 0 := fun h => hdet (by simp [h])
  have hmX := max_abv_pos_of_ne_zero v hX
  have hmY := max_abv_pos_of_ne_zero v hY
  have hd_pos : 0 < v.abv (X 0 * Y 1 - X 1 * Y 0) := v.abv.pos hdet
  have hle : v.abv (X 0 * Y 1 - X 1 * Y 0) ≤
      max (v.abv (X 0)) (v.abv (X 1)) * max (v.abv (Y 0)) (v.abv (Y 1)) := by
    rw [sub_eq_add_neg]
    refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (v.abv.nonneg _) hmX.le
    · rw [v.abv.map_neg, map_mul]
      exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (v.abv.nonneg _) hmX.le
  unfold localContact
  have hlog := Real.log_le_log hd_pos hle
  rw [Real.log_mul hmX.ne' hmY.ne'] at hlog
  linarith

/-- Product-formula contact-height bound for any determinant-1 metric `L`:
`∑_{v fin} n_v * localContact v X Y ≤ hMetric L X + hMetric L Y`. -/
theorem sum_localContact_le_hMetric_add {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1)
    {K : Type*} [Field K] [NumberField K]
    {X Y : Fin 2 → K} (hdet : X 0 * Y 1 - X 1 * Y 0 ≠ 0) :
    (∑ᶠ v : FinPlace K, v.place.weight * localContact v X Y) ≤ hMetric L X + hMetric L Y := by
  have hL_ne : L.det ≠ 0 := by rw [hL]; exact one_ne_zero
  have hX : X ≠ 0 := fun h => hdet (by simp [h])
  have hY : Y ≠ 0 := fun h => hdet (by simp [h])
  set D : K := X 0 * Y 1 - X 1 * Y 0
  have hsuppX := hasFiniteSupport_fin_log_max hX
  have hsuppY := hasFiniteSupport_fin_log_max hY
  have hsuppD : Function.HasFiniteSupport (fun v : FinPlace K => v.place.weight * Real.log (v.abv D)) := by
    refine ((Place.hasFiniteMulSupport hdet).preimage Place.fin_injective.injOn).subset fun v hv => ?_
    simp only [Function.mem_support, ne_eq] at hv
    intro h1
    change v.abv D = 1 at h1
    exact hv (by rw [h1, Real.log_one, mul_zero])
  have hsplit : (∑ᶠ v : FinPlace K, v.place.weight * localContact v X Y) =
      (∑ᶠ v : FinPlace K, v.place.weight * Real.log (max (v.abv (X 0)) (v.abv (X 1)))) +
      (∑ᶠ v : FinPlace K, v.place.weight * Real.log (max (v.abv (Y 0)) (v.abv (Y 1)))) -
      (∑ᶠ v : FinPlace K, v.place.weight * Real.log (v.abv D)) := by
    have h1 : ∀ v : FinPlace K,
        v.place.weight * localContact v X Y =
          (v.place.weight * Real.log (max (v.abv (X 0)) (v.abv (X 1))) +
           v.place.weight * Real.log (max (v.abv (Y 0)) (v.abv (Y 1)))) -
          v.place.weight * Real.log (v.abv D) := fun v => by unfold localContact; ring
    simp_rw [h1]
    have hsuppXY : Function.HasFiniteSupport
        (fun v : FinPlace K =>
          v.place.weight * Real.log (max (v.abv (X 0)) (v.abv (X 1))) +
          v.place.weight * Real.log (max (v.abv (Y 0)) (v.abv (Y 1)))) :=
      hsuppX.add hsuppY
    rw [finsum_sub_distrib hsuppXY hsuppD, finsum_add_distrib hsuppX hsuppY]
  have hprod :
      (𝔼 σ : K →+* ℂ, Real.log ‖σ D‖) +
        ∑ᶠ v : FinPlace K, v.place.weight * Real.log (v.abv D) = 0 := by
    have hinf_eq : (𝔼 σ : K →+* ℂ, Real.log ‖σ D‖) =
        ∑ᶠ v : Place K, if v.base = none then v.weight * Real.log (v.abv D) else 0 := by
      have h := Emb.expect_place (K := K) none (fun v => Real.log (v.abv D))
      rw [← h]; rfl
    have hsupp_all : Function.HasFiniteSupport (fun v : Place K => v.weight * Real.log (v.abv D)) := by
      refine (Place.hasFiniteMulSupport hdet).subset fun v hv => ?_
      simp only [Function.mem_support, ne_eq] at hv
      intro h1; change v.abv D = 1 at h1; exact hv (by rw [h1, Real.log_one, mul_zero])
    have hfin_eq : (∑ᶠ v : FinPlace K, v.place.weight * Real.log (v.abv D)) =
        ∑ᶠ v : Place K, if v.base ≠ none then v.weight * Real.log (v.abv D) else 0 := by
      have hsub_supp : Function.HasFiniteSupport
          (fun v : Place K => if v.base ≠ none then v.weight * Real.log (v.abv D) else 0) :=
        hsupp_all.subset fun v hv => by
          simp only [Function.mem_support, ne_eq] at hv ⊢
          intro h0; exact hv (by simp [h0])
      rw [Place.finsum_split hsub_supp]
      have hinf0 : (∑ w : InfinitePlace K,
          if (Place.inf w).base ≠ none then (Place.inf w).weight * Real.log ((Place.inf w).abv D) else 0) = 0 := by
        simp
      rw [hinf0, zero_add]
      refine finsum_congr fun v => ?_; simp
    have hsupp1 : Function.HasFiniteSupport
        (fun v : Place K => if v.base = none then v.weight * Real.log (v.abv D) else 0) :=
      hsupp_all.subset fun v hv => by
        simp only [Function.mem_support, ne_eq] at hv ⊢; intro h0; exact hv (by simp [h0])
    have hsupp2 : Function.HasFiniteSupport
        (fun v : Place K => if v.base ≠ none then v.weight * Real.log (v.abv D) else 0) :=
      hsupp_all.subset fun v hv => by
        simp only [Function.mem_support, ne_eq] at hv ⊢; intro h0; exact hv (by simp [h0])
    rw [hinf_eq, hfin_eq, ← finsum_add_distrib hsupp1 hsupp2]
    calc _ = ∑ᶠ v : Place K, v.weight * Real.log (v.abv D) := by
            refine finsum_congr fun v => ?_; by_cases h : v.base = none <;> simp [h]
      _ = 0 := Place.product_formula D
  have harch_le : (𝔼 σ : K →+* ℂ, Real.log ‖σ D‖) ≤
      (𝔼 σ : K →+* ℂ, (1 / 2 : ℝ) * Real.log (metricNormSq L (fun j => σ (X j)))) +
      (𝔼 σ : K →+* ℂ, (1 / 2 : ℝ) * Real.log (metricNormSq L (fun j => σ (Y j)))) := by
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun σ _ => ?_
    have hD_pos : 0 < ‖σ D‖ := norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hdet)
    have hX_pos : 0 < metricNormSq L (fun j => σ (X j)) := metricNormSq_pos hL_ne fun h0 =>
      hX (funext fun j => σ.injective ((congrFun h0 j).trans (map_zero σ).symm))
    have hY_pos : 0 < metricNormSq L (fun j => σ (Y j)) := metricNormSq_pos hL_ne fun h0 =>
      hY (funext fun j => σ.injective ((congrFun h0 j).trans (map_zero σ).symm))
    have hhad := norm_det_le_metricNorm hL (fun j => σ (X j)) (fun j => σ (Y j))
    have hD_eq : σ D = σ (X 0) * σ (Y 1) - σ (X 1) * σ (Y 0) := by
      simp [D]
    rw [← hD_eq] at hhad
    have hlog := Real.log_le_log hD_pos hhad
    rw [Real.log_mul (Real.sqrt_pos.mpr hX_pos).ne' (Real.sqrt_pos.mpr hY_pos).ne',
      Real.log_sqrt hX_pos.le, Real.log_sqrt hY_pos.le] at hlog
    linarith
  rw [hsplit]
  unfold hMetric
  linarith

theorem sum_localContact_le_hHex_add {K : Type*} [Field K] [NumberField K]
    {X Y : Fin 2 → K} (hdet : X 0 * Y 1 - X 1 * Y 0 ≠ 0) :
    (∑ᶠ v : FinPlace K, v.place.weight * localContact v X Y) ≤ hHex X + hHex Y :=
  sum_localContact_le_hMetric_add hexMat_det hdet

lemma localContact_unimodFlag {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) (F : UnimodFlag) {X : Fin 2 → K}
    (hp : F.pivot X ≠ 0) (hc : F.cross X ≠ 0) (ht : v.abv (F.slope X) ≤ 1) :
    localContact v X (F.alphaK K) = -Real.log (v.abv (F.slope X)) := by
  unfold localContact
  have hmaxX := F.max_abv_eq_pivot v hp ht
  have hmaxA : max (v.abv (F.alphaK K 0)) (v.abv (F.alphaK K 1)) = 1 := by
    apply le_antisymm
    · exact max_le (v.abv_le_one (F.α 0 : 𝓞 K)) (v.abv_le_one (F.α 1 : 𝓞 K))
    · obtain ⟨u, w, huw⟩ := F.isCoprime_alpha
      have huwK : (u : K) * (F.α 0 : K) + (w : K) * (F.α 1 : K) = 1 := by exact_mod_cast huw
      have h1 : (1 : ℝ) = v.abv ((u : K) * (F.α 0 : K) + (w : K) * (F.α 1 : K)) := by
        rw [huwK, map_one]
      rw [h1]
      refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        exact (mul_le_of_le_one_left (v.abv.nonneg _) (v.abv_le_one (u : 𝓞 K))).trans
          (le_max_left _ _)
      · rw [map_mul]
        exact (mul_le_of_le_one_left (v.abv.nonneg _) (v.abv_le_one (w : 𝓞 K))).trans
          (le_max_right _ _)
  have hdet_eq : X 0 * F.alphaK K 1 - X 1 * F.alphaK K 0 = -F.cross X := by
    unfold UnimodFlag.alphaK UnimodFlag.cross; ring
  rw [hmaxX, hmaxA, Real.log_one, add_zero, hdet_eq, v.abv.map_neg, UnimodFlag.slope, map_div₀,
    Real.log_div (v.abv.pos hc).ne' (v.abv.pos hp).ne']
  ring

/-! ## Section 5 · Local Degree Weight Sum Above a Prime -/

/-- Total normalized local degree above any prime `p` equals `1`. -/
theorem sum_weight_pPlaces {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    ∑ v ∈ pPlaces K p, v.place.weight = 1 := by
  let p' : Nat.Primes := ⟨p, Fact.out⟩
  have hexp := Emb.expect_place (K := K) (some p') (fun _ => (1 : ℝ))
  have hlhs : (𝔼 _σ : K →+* closureAt (some p'), (1 : ℝ)) = 1 :=
    Finset.expect_const (Finset.univ_nonempty (α := K →+* closureAt (some p'))) 1
  rw [hlhs] at hexp
  have hsupp : Function.HasFiniteSupport
      (fun v : Place K => if v.base = some p' then v.weight * 1 else 0) := by
    have hfin : Set.Finite (Place.fin '' ((pPlaces K p : Finset (FinPlace K)) : Set (FinPlace K))) :=
      (pPlaces K p).finite_toSet.image Place.fin
    refine hfin.subset fun v hv => ?_
    simp only [Function.mem_support, ne_eq] at hv
    cases v with
    | inf u => simp at hv
    | fin u =>
      have hbase : u.resPrime = p' := by
        by_contra hne
        exact hv (by simp [hne])
      exact ⟨u, by simp [mem_pPlaces, hbase, p'], rfl⟩
  rw [Place.finsum_split hsupp] at hexp
  have hinf0 : (∑ w : InfinitePlace K,
      if (Place.inf w).base = some p' then (Place.inf w).weight * 1 else 0) = 0 := by simp
  rw [hinf0, zero_add] at hexp
  have hfin_eq : (∑ᶠ v : FinPlace K, if (Place.fin v).base = some p' then (Place.fin v).weight * 1 else 0) =
      ∑ v ∈ pPlaces K p, v.place.weight := by
    rw [finsum_eq_sum_of_support_subset _ (s := pPlaces K p)]
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hres : v.resPrime = p' := Subtype.ext (mem_pPlaces.mp hv)
      simp [hres]
    · intro v hv
      simp only [Function.mem_support, ne_eq] at hv
      have hres : v.resPrime = p' := by
        by_contra hne
        exact hv (by simp [hne])
      simp [mem_pPlaces, hres, p']
  linarith

/-- Comapping a finite place by a Galois automorphism preserves its normalized weight. -/
lemma weight_comap_aut {K : Type*} [Field K] [NumberField K]
    (g : K ≃ₐ[ℚ] K) (v : FinPlace K) :
    (v.comap g.toRingHom).place.weight = v.place.weight := by
  have hdeg : v.place.deg = (v.place.comap g.toRingHom).deg * v.place.relDeg g.toRingHom :=
    Place.deg_eq (i := g.toRingHom) rfl
  rw [Place.relDeg_equiv g.toRingEquiv, mul_one, Place.comap_fin] at hdeg
  change ((v.comap g.toRingHom).place.deg : ℝ) / (Module.finrank ℚ K : ℝ) =
    (v.place.deg : ℝ) / (Module.finrank ℚ K : ℝ)
  rw [← hdeg]

end TwoBand.Core
