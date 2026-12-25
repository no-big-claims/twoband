import TwoBand.Height.MetricFlag

/-!
# Metric Flag Presentation Assembly (§9.6 / §8.6)

Assembles the concrete invertible frame matrix `M : Matrix pres.ιP (Fin (2 * m + 1) ⊕ pres.ιH) E`
from any `SymPresentationResult F P t a b cls m J K` and unimodular class representatives
`P_cls : Cls → SL₂(E)` over a number field `E`:

1. **Section 1**: Uniform `m`- and `X`-independent operator norm constant `Λ_unif F N J K`,
   `pieceMass` integration formulas, `‖det(symPowMat n P)‖ = 1`, and upper-triangular suffix
   inversion (`upperTri_suffix_inv`, `LevelTri.refineStdBlock`).
2. **Section 2**: Exact 3-stage `blockRefine` algebraic assembly of `M_raw` over any field `E`
   (Layer 1: source scalar flags; Layer 2: parallel component exchange flags; Layer 3: simultaneous
   sink scalar flags and component-sum merge) with exact `± sFactor` level determinants.
3. **Section 3**: Right-multiplication by `fromBlocks W₀ 0 0 1`, upper-triangular suffix reduction
   to exact monomial leading rows `symPowMat (2 * m) (P_cls c)`, uniform admissibility in
   `symTotalColMetric (2 * m) pres.ιH L`, exact step-function determinant `D_mult`, integrated
   determinant bound `D_mult_int ≤ L_inf + 1`, and exact `L_inf` height identity (`MetricFlagResult`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Height.MetricFlag

open scoped BigOperators Classical Matrix Real ComplexConjugate ComplexOrder MatrixOrder
open NumberField MeasureTheory
open TwoBand.Volume
open TwoBand.Height
open TwoBand.Height.ScalarRouting
open TwoBand.Height.FilteredExchange
open TwoBand.Height.Presentation

/-! ## Section 1 · Uniform Norm Bound, Piece Masses, and Algebraic Helpers -/

section AssemblyHelpers

/-- Uniform `m`- and `X`-independent Euclidean frame norm bound for the full 4-layer
metric-flag presentation (`Λ_unif F N J K ≥ 2`, hence `1 ≤ Λ_unif` and `2 ≤ Λ_unif ^ 2`). -/
def Λ_unif (F : CyclotomicFieldData) (N J K : ℕ) : ℝ :=
  2 * Real.sqrt (1 + (Fintype.card F.G : ℝ)) *
    (2 : ℝ) ^ (4 + 6 * K) *
    (4 : ℝ) ^ (2 * J * Fintype.card F.G * N) *
    (2 : ℝ) ^ (4 + 6 * K)

lemma Λ_unif_ge_two (F : CyclotomicFieldData) (N J K : ℕ) : 2 ≤ Λ_unif F N J K := by
  unfold Λ_unif
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + (Fintype.card F.G : ℝ)) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card F.G)]))
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 + 6 * K) := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ (4 : ℝ) ^ (2 * J * Fintype.card F.G * N) := one_le_pow₀ (by norm_num)
  have h12 : (1 : ℝ) ≤ Real.sqrt (1 + (Fintype.card F.G : ℝ)) * (2 : ℝ) ^ (4 + 6 * K) :=
    one_le_mul_of_one_le_of_one_le h1 h2
  have h123 : (1 : ℝ) ≤ Real.sqrt (1 + (Fintype.card F.G : ℝ)) * (2 : ℝ) ^ (4 + 6 * K) *
      (4 : ℝ) ^ (2 * J * Fintype.card F.G * N) :=
    one_le_mul_of_one_le_of_one_le h12 h3
  have h1234 : (1 : ℝ) ≤ Real.sqrt (1 + (Fintype.card F.G : ℝ)) * (2 : ℝ) ^ (4 + 6 * K) *
      (4 : ℝ) ^ (2 * J * Fintype.card F.G * N) * (2 : ℝ) ^ (4 + 6 * K) :=
    one_le_mul_of_one_le_of_one_le h123 h2
  linarith

lemma Λ_unif_ge_one (F : CyclotomicFieldData) (N J K : ℕ) : 1 ≤ Λ_unif F N J K :=
  (by norm_num : (1 : ℝ) ≤ 2).trans (Λ_unif_ge_two F N J K)

lemma Λ_unif_sq_ge_two (F : CyclotomicFieldData) (N J K : ℕ) : 2 ≤ (Λ_unif F N J K) ^ 2 := by
  have h := Λ_unif_ge_two F N J K
  nlinarith

lemma card_conjComponents_le (F : CyclotomicFieldData) :
    (conjComponents F).card ≤ Fintype.card F.G := by
  unfold conjComponents
  exact Finset.card_image_le.trans (by simp)

lemma card_conjComponents_pos (F : CyclotomicFieldData) :
    0 < (conjComponents F).card :=
  Finset.card_pos.mpr ⟨conjComponent F 1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

lemma schedule_length_le {F : CyclotomicFieldData} {N J : ℕ} {Cls : Type} [DecidableEq Cls]
    (C : ↥(conjComponents F)) (a : Fin N → ℕ) (cls : F.G × Fin N → Cls) :
    (FilteredExchange.schedule C a cls J).length ≤ 2 * J * Fintype.card F.G * N := by
  unfold FilteredExchange.schedule
  rw [List.length_flatMap]
  have hlen : ∀ j ∈ List.range J,
      (roundKeys (markedClassesIn F a cls C.val).toList j).length =
        2 * (markedClassesIn F a cls C.val).card := by
    intro j _
    simp [roundKeys, Finset.length_toList, two_mul]
  rw [List.map_congr_left hlen, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  have hsub : markedClassesIn F a cls C.val ⊆ Finset.image cls Finset.univ := by
    intro c hc
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image_of_mem cls (Finset.mem_univ s)
  have hcard : (markedClassesIn F a cls C.val).card ≤ Fintype.card F.G * N := by
    calc (markedClassesIn F a cls C.val).card
        ≤ (Finset.image cls Finset.univ).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (F.G × Fin N)).card := Finset.card_image_le
      _ = Fintype.card F.G * N := by simp [Fintype.card_prod]
  calc J * (2 * (markedClassesIn F a cls C.val).card)
      = 2 * J * (markedClassesIn F a cls C.val).card := by ring
    _ ≤ 2 * J * (Fintype.card F.G * N) := Nat.mul_le_mul_left _ hcard
    _ = 2 * J * Fintype.card F.G * N := by ring

/-- Reciprocal mass `∫_{ℓ_i}^{r_i} du / u² = 1/ℓ_i - 1/r_i` of core piece `i`. -/
def pieceMass {N : ℕ} (P : CorePartition N) (i : Fin N) : ℝ :=
  1 / P.ℓ i - 1 / P.r i

lemma pieceMass_pos {N : ℕ} (P : CorePartition N) (i : Fin N) : 0 < pieceMass P i := by
  unfold pieceMass
  have hℓ : 0 < P.ℓ i := P.ℓ_pos i
  have hlt : P.ℓ i < P.r i := (P.hcore i).2.1
  have h1 : 1 / P.r i < 1 / P.ℓ i := one_div_lt_one_div_of_lt hℓ hlt
  linarith

lemma integral_indicator_Ico_div_sq {N : ℕ} (P : CorePartition N) (i : Fin N) (c : ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), (Set.Ico (P.ℓ i) (P.r i)).indicator (fun _ => c) u / u ^ 2 =
      c * pieceMass P i := by
  have hℓ : 0 < P.ℓ i := P.ℓ_pos i
  have hlt : P.ℓ i < P.r i := (P.hcore i).2.1
  have hr : 0 < P.r i := hℓ.trans hlt
  have hrew : (fun u : ℝ => (Set.Ico (P.ℓ i) (P.r i)).indicator (fun _ => c) u / u ^ 2) =
      (Set.Ico (P.ℓ i) (P.r i)).indicator (fun u => c / u ^ 2) := by
    ext u; by_cases hu : u ∈ Set.Ico (P.ℓ i) (P.r i) <;> simp [hu]
  rw [hrew, setIntegral_indicator measurableSet_Ico]
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ico (P.ℓ i) (P.r i) = Set.Ico (P.ℓ i) (P.r i) :=
    Set.inter_eq_right.mpr fun u hu => lt_of_lt_of_le hℓ hu.1
  rw [hinter, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlt.le]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ => -c * u⁻¹) (f' := fun u : ℝ => c / u ^ 2) (a := P.ℓ i) (b := P.r i)
    (fun u hu => by
      rw [Set.uIcc_of_le hlt.le] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hℓ hu.1
      have hd : HasDerivAt (fun x : ℝ => x⁻¹) (-(u ^ 2)⁻¹) u := by
        simpa [sq] using hasDerivAt_inv hu_pos.ne'
      have hd2 := hd.const_mul (-c)
      convert hd2 using 1
      field_simp [hu_pos.ne'])
    (ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hlt.le]
      exact continuousOn_const.div (continuousOn_pow 2) fun u hu =>
        pow_ne_zero 2 (lt_of_lt_of_le hℓ hu.1).ne'))
  rw [hftc]
  unfold pieceMass
  field_simp [hℓ.ne', hr.ne']
  ring

lemma integrableOn_indicator_Ico_div_sq {N : ℕ} (P : CorePartition N) (i : Fin N) (c : ℝ) :
    IntegrableOn (fun u : ℝ => (Set.Ico (P.ℓ i) (P.r i)).indicator (fun _ => c) u / u ^ 2)
      (Set.Ioi (0 : ℝ)) volume := by
  have hℓ : 0 < P.ℓ i := P.ℓ_pos i
  have hrew : (fun u : ℝ => (Set.Ico (P.ℓ i) (P.r i)).indicator (fun _ => c) u / u ^ 2) =
      (Set.Ico (P.ℓ i) (P.r i)).indicator (fun u => c / u ^ 2) := by
    ext u; by_cases hu : u ∈ Set.Ico (P.ℓ i) (P.r i) <;> simp [hu]
  rw [hrew, integrableOn_indicator_iff measurableSet_Ico]
  have hinter : Set.Ico (P.ℓ i) (P.r i) ∩ Set.Ioi (0 : ℝ) = Set.Ico (P.ℓ i) (P.r i) :=
    Set.inter_eq_left.mpr fun u hu => lt_of_lt_of_le hℓ hu.1
  rw [hinter]
  have hcont : ContinuousOn (fun u : ℝ => c / u ^ 2) (Set.Icc (P.ℓ i) (P.r i)) :=
    continuousOn_const.div (continuousOn_pow 2) fun u hu =>
      pow_ne_zero 2 (lt_of_lt_of_le hℓ hu.1).ne'
  exact (hcont.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self

lemma R_int_traceStep_eq {N : ℕ} (P : CorePartition N) (t : Fin N → ℕ) :
    (R_int (fun u => (SymPresentationResult.traceStep P t u : ℂ))).re =
      ∑ i : Fin N, (t i : ℝ) * pieceMass P i := by
  unfold R_int SymPresentationResult.traceStep
  have hrew : (fun u : ℝ => ((∑ i : Fin N, (Set.Ico (P.ℓ i) (P.r i)).indicator (fun _ => (t i : ℝ)) u : ℝ) : ℂ) /
      (u : ℂ) ^ 2) =
      fun u : ℝ => (((∑ i : Fin N, (Set.Ico (P.ℓ i) (P.r i)).indicator (fun _ => (t i : ℝ)) u / u ^ 2 : ℝ)) : ℂ) := by
    ext u
    rw [← Finset.sum_div]
    push_cast
    rfl
  rw [hrew, integral_complex_ofReal, Complex.ofReal_re,
    integral_finsetSum _ fun i _ => integrableOn_indicator_Ico_div_sq P i (t i : ℝ)]
  exact Finset.sum_congr rfl fun i _ => integral_indicator_Ico_div_sq P i (t i : ℝ)

/-- Every unimodular `P ∈ SL₂(ℂ)` induces a unit-determinant symmetric power matrix
`‖(symPowMat n P).det‖ = 1`. -/
lemma norm_det_symPowMat_eq_one (n : ℕ) (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : ‖P.det‖ = 1) :
    ‖(symPowMat n P).det‖ = 1 := by
  have hL : (1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := Matrix.det_one
  have hfg := frameLogGram_symPowPrefix n (n + 1) le_rfl P 1 hP hL
  have hpref_eq : symPowPrefix n (n + 1) le_rfl P = (symPowMat n P).submatrix Fin.rev id := by
    ext i j
    simp only [symPowPrefix, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    congr 1
    exact Fin.ext (by simp [Fin.rev])
  have hdet_ne : (symPowMat n P).det ≠ 0 := by
    have hPne : P.det ≠ 0 := fun h0 => by rw [h0, norm_zero] at hP; norm_num at hP
    have hmul : symPowMat n P * symPowMat n P⁻¹ = 1 := by
      rw [← symPowMat_mul, Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hPne), symPowMat_one]
    intro h0
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hsum_G : ∑ i : Fin (n + 1),
      symGSLogLen n (Real.log (Real.sqrt (‖(P * (1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) 0 0‖ ^ 2 +
        ‖(P * (1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) 0 1‖ ^ 2))) ⟨n - i.val, by omega⟩ =
      G_sym n := by
    have h1 : ∀ i : Fin (n + 1), (⟨n - i.val, by omega⟩ : Fin (n + 1)) = Fin.revPerm i :=
      fun i => Fin.ext (by simp [Fin.revPerm, Fin.rev])
    simp_rw [h1]
    exact (Equiv.sum_comp Fin.revPerm (fun k => symGSLogLen n _ k)).trans (sum_symGSLogLen_eq_G_sym n _)
  dsimp only at hfg
  rw [hsum_G, hpref_eq] at hfg
  -- Compute `frameLogGram (symColMetric n 1) ((symPowMat n P).submatrix Fin.rev id)` directly
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (symPowMat n P).submatrix Fin.rev id
  have hM_norm_det : ‖M.det‖ = ‖(symPowMat n P).det‖ := by
    change ‖((symPowMat n P).submatrix Fin.revPerm id).det‖ = _
    rw [Matrix.det_permute, norm_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign Fin.revPerm) with h | h <;> rw [h] <;> simp
  have hG_pos : (symColMetric n 1).PosDef := symColMetric_posDef n hL
  have hG_inv_det_ne : ((symColMetric n 1)⁻¹).det ≠ 0 := by
    have h1 : (symColMetric n 1) * (symColMetric n 1)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG_pos.isUnit)
    intro h0
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h2
    exact zero_ne_one h2
  have hdet_gram : (M * (symColMetric n 1)⁻¹ * Mᴴ).det =
      M.det * ((symColMetric n 1)⁻¹).det * star M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  have hfg_M : frameLogGram (symColMetric n 1) M =
      Real.log ‖(symPowMat n P).det‖ + G_sym n := by
    have hinv_eq : ∀ (d1 d2 : DecidableEq (Fin (n + 1))) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
        (@Matrix.inv (Fin (n + 1)) ℂ _ d1 _).inv A = (@Matrix.inv (Fin (n + 1)) ℂ _ d2 _).inv A := fun d1 d2 _ => by
      have : d1 = d2 := Subsingleton.elim d1 d2; subst this; rfl
    have hdet_eq : ∀ (d1 d2 : DecidableEq (Fin (n + 1))) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
        @Matrix.det (Fin (n + 1)) d1 _ ℂ _ A = @Matrix.det (Fin (n + 1)) d2 _ ℂ _ A := fun d1 d2 _ => by
      have : d1 = d2 := Subsingleton.elim d1 d2; subst this; rfl
    have hG1 := frameLogGram_symColMetric_one n 1 hL
    have hdet1 : ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * (symColMetric n 1)⁻¹ *
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ).det = ((symColMetric n 1)⁻¹).det := by
      simp
    unfold frameLogGram at hG1 ⊢
    rw [hdet_eq _ (inferInstance : DecidableEq (Fin (n + 1))),
      hinv_eq _ (inferInstance : DecidableEq (Fin (n + 1)))] at hG1 ⊢
    rw [hdet_gram, norm_mul, norm_mul, norm_star, hM_norm_det, mul_right_comm, ← sq]
    rw [Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr hdet_ne)) (norm_ne_zero_iff.mpr hG_inv_det_ne),
      Real.log_pow, Nat.cast_ofNat]
    rw [hdet1] at hG1
    linarith [hG1]
  have hlog0 : Real.log ‖(symPowMat n P).det‖ = 0 := by linarith
  exact (Real.log_eq_zero.mp hlog0).resolve_left (norm_pos_iff.mpr hdet_ne).ne' |>.resolve_right
    (by linarith [norm_pos_iff.mpr hdet_ne])

lemma symTargetProfile_mono {F : CyclotomicFieldData} {N : ℕ} (P : CorePartition N)
    (t a : Fin N → ℕ) (m : ℕ) (g : F.G) (u : ℝ) {k₁ k₂ : Fin (2 * m + 1)} (hk : k₁ ≤ k₂) :
    symTargetProfile F P t a m k₁ g u ≤ symTargetProfile F P t a m k₂ g u := by
  unfold symTargetProfile slotProfileOfPieces
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hu : u ∈ Set.Ico (P.ℓ i) (P.r i)
  · simp only [Set.indicator_of_mem hu]
    have hk' : (k₁.val : ℝ) ≤ (k₂.val : ℝ) := Nat.cast_le.mpr hk
    have ha0 : (0 : ℝ) ≤ (a i : ℝ) := Nat.cast_nonneg _
    nlinarith
  · simp [Set.indicator_of_notMem hu]

lemma symTargetProfile_eq_nat {F : CyclotomicFieldData} {N : ℕ} (P : CorePartition N)
    {t a : Fin N → ℕ} (ha : ∀ i, a i ≤ 2 * t i) (m : ℕ) (k : Fin (2 * m + 1))
    (g : F.G) {u : ℝ} {i : Fin N} (hi : Inside P u i) :
    symTargetProfile F P t a m k g u = ((m * (2 * t i - a i) + k.val * a i : ℕ) : ℝ) := by
  unfold symTargetProfile
  rw [eval_core _ g u i hi]
  have hle : a i ≤ 2 * t i := ha i
  have hcast : ((2 * t i - a i : ℕ) : ℝ) = 2 * (t i : ℝ) - (a i : ℝ) := by
    rw [Nat.cast_sub hle]; push_cast; rfl
  push_cast [hcast]
  ring

/-- Upper-triangular principal submatrix on an upward-closed suffix `S = {k // p k}` is invertible,
with inverse determinant `∏ k : S, (U k.1 k.1)⁻¹`, and left-multiplying `(U * A)[S, :]` by its
inverse recovers `A[S, :]` verbatim. -/
lemma upperTri_suffix_inv {E : Type*} [Field E] {r : ℕ}
    (U : Matrix (Fin r) (Fin r) E)
    (hU_up : ∀ i j : Fin r, j < i → U i j = 0)
    (hU_diag : ∀ i : Fin r, U i i ≠ 0)
    (p : Fin r → Prop) (hp_up : ∀ i j : Fin r, p i → i ≤ j → p j) :
    let S := {k : Fin r // p k}
    ∃ (U_S U_S_inv : Matrix S S E),
      U_S * U_S_inv = 1 ∧ U_S_inv * U_S = 1 ∧
      U_S_inv.det = ∏ k : S, (U k.1 k.1)⁻¹ ∧
      ∀ A : Matrix (Fin r) (Fin r) E,
        U_S_inv * (Matrix.of fun (k : S) col => (U * A) k.1 col) =
          Matrix.of fun (k : S) col => A k.1 col := by
  intro S
  let U_S : Matrix S S E := Matrix.of fun i j => U i.1 j.1
  have hU_S_up : U_S.BlockTriangular id := fun i j hji =>
    hU_up i.1 j.1 hji
  have hU_S_det : U_S.det = ∏ k : S, U k.1 k.1 := by
    rw [Matrix.det_of_isUpperTriangular hU_S_up]
    rfl
  have hU_S_det_ne : U_S.det ≠ 0 := by
    rw [hU_S_det]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => hU_diag k.1
  have hunit : IsUnit U_S.det := isUnit_iff_ne_zero.mpr hU_S_det_ne
  refine ⟨U_S, U_S⁻¹, Matrix.mul_nonsing_inv U_S hunit, Matrix.nonsing_inv_mul U_S hunit, ?_, ?_⟩
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hU_S_det, Finset.prod_inv_distrib]
  · intro A
    have hfac : (Matrix.of fun (k : S) col => (U * A) k.1 col) =
        U_S * (Matrix.of fun (k : S) col => A k.1 col) := by
      ext k col
      simp only [Matrix.of_apply, Matrix.mul_apply, U_S]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r => p j)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin r => ¬ p j), U k.1 j * A j col = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hnot : ¬ p j := (Finset.mem_filter.mp hj).2
          have hlt : j < k.1 := lt_of_not_ge fun hge => hnot (hp_up k.1 j k.2 hge)
          rw [hU_up k.1 j hlt, zero_mul]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hfac, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul U_S hunit, Matrix.one_mul]

/-- Refine the block order of a `LevelTri` when `E_out` already vanishes on off-diagonal
sub-blocks within each coarse block! -/
lemma LevelTri.refineStdBlock {E : Type*} [Field E] {I J α β : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [LinearOrder α] [LinearOrder β]
    {M : Matrix I J E} {blk : J → α} {blk' : J → β}
    {inAct outAct : Type*} [Fintype inAct] [Fintype outAct]
    [DecidableEq inAct] [DecidableEq outAct]
    {outBlk : outAct → α} {outBlk' : outAct → β}
    {E_in : Matrix inAct I E} {E_out : Matrix outAct J E} {d : E}
    (hlt : ∀ j col, outBlk' j < blk' col → outBlk j < blk col ∨ (outBlk j = blk col ∧ E_out j col = 0))
    (heq : ∀ j col, outBlk' j = blk' col → outBlk j = blk col)
    (h : LevelTri M blk outBlk E_in E_out d) :
    LevelTri M blk' outBlk' E_in E_out d := by
  obtain ⟨e, T, T_inv, hTT, hTT', hdet, hup, hdiag⟩ := h
  refine ⟨e, T, T_inv, hTT, hTT', hdet, ?_, ?_⟩
  · intro j col hlt'
    rcases hlt j col hlt' with h1 | ⟨h1, h2⟩
    · exact hup j col h1
    · rw [hdiag j col h1, h2]
  · intro j col heq'
    exact hdiag j col (heq j col heq')

/-- Right-multiply a `LevelTri` matrix `M : Matrix I (J₁ ⊕ J₂) E` by a block-diagonal matrix
`fromBlocks W 0 0 1` when `blk` assigns all `Sum.inl _` to a single block `b₀` and every
`Sum.inr _` to a block `≠ b₀`. -/
lemma LevelTri.mulRightLeftBlock {E : Type*} [Field E] {I J₁ J₂ α : Type*}
    [Fintype I] [Fintype J₁] [Fintype J₂] [DecidableEq I] [DecidableEq J₁] [DecidableEq J₂]
    [LinearOrder α]
    {M : Matrix I (J₁ ⊕ J₂) E} {blk : J₁ ⊕ J₂ → α} {b₀ : α}
    (hblk_l : ∀ col : J₁, blk (Sum.inl col) = b₀)
    (hblk_r : ∀ col : J₂, blk (Sum.inr col) ≠ b₀)
    {inAct outAct₁ outAct₂ : Type*}
    [Fintype inAct] [Fintype outAct₁] [Fintype outAct₂]
    [DecidableEq inAct] [DecidableEq outAct₁] [DecidableEq outAct₂]
    {outBlk : outAct₁ ⊕ outAct₂ → α}
    (hout_l : ∀ j : outAct₁, outBlk (Sum.inl j) = b₀)
    (hout_r : ∀ j : outAct₂, outBlk (Sum.inr j) ≠ b₀)
    {E_in : Matrix inAct I E}
    {E₁ : Matrix outAct₁ J₁ E} {E₂ : Matrix outAct₂ J₂ E} {d : E}
    (W : Matrix J₁ J₁ E)
    (h : LevelTri M blk outBlk E_in (Matrix.fromBlocks E₁ 0 0 E₂) d) :
    LevelTri (M * Matrix.fromBlocks W 0 0 (1 : Matrix J₂ J₂ E)) blk outBlk E_in
      (Matrix.fromBlocks (E₁ * W) 0 0 E₂) d := by
  obtain ⟨e, T, T_inv, hTT, hTT', hdet, hup, hdiag⟩ := h
  let A : Matrix (outAct₁ ⊕ outAct₂) (J₁ ⊕ J₂) E := T * (E_in * M)
  let B : Matrix (J₁ ⊕ J₂) (J₁ ⊕ J₂) E := Matrix.fromBlocks W 0 0 (1 : Matrix J₂ J₂ E)
  have hassoc : T * (E_in * (M * B)) = A * B := by
    dsimp only [A]; simp only [Matrix.mul_assoc]
  refine ⟨e, T, T_inv, hTT, hTT', hdet, ?_, ?_⟩
  · intro j col hlt
    change (T * (E_in * (M * B))) j col = 0
    rw [hassoc, Matrix.mul_apply, Fintype.sum_sum_type]
    rcases col with col₁ | col₂
    · have h0r : ∑ y : J₂, A j (Sum.inr y) * B (Sum.inr y) (Sum.inl col₁) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp [B]
      rw [h0r, add_zero]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hlt_x : outBlk j < blk (Sum.inl x) := by rw [hblk_l x, ← hblk_l col₁]; exact hlt
      rw [show A j (Sum.inl x) = 0 from hup j (Sum.inl x) hlt_x, zero_mul]
    · have h0l : ∑ x : J₁, A j (Sum.inl x) * B (Sum.inl x) (Sum.inr col₂) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp [B]
      rw [h0l, zero_add, Finset.sum_eq_single col₂]
      · simp only [B, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, mul_one]
        exact hup j (Sum.inr col₂) hlt
      · intro y _ hy; simp [B, hy]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · intro j col heq
    change (T * (E_in * (M * B))) j col = _
    rw [hassoc, Matrix.mul_apply, Fintype.sum_sum_type]
    rcases j with j₁ | j₂ <;> rcases col with col₁ | col₂
    · have h0r : ∑ y : J₂, A (Sum.inl j₁) (Sum.inr y) * B (Sum.inr y) (Sum.inl col₁) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp [B]
      rw [h0r, add_zero, Matrix.fromBlocks_apply₁₁, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hEqx : outBlk (Sum.inl j₁) = blk (Sum.inl x) := (hout_l j₁).trans (hblk_l x).symm
      rw [show A (Sum.inl j₁) (Sum.inl x) = Matrix.fromBlocks E₁ 0 0 E₂ (Sum.inl j₁) (Sum.inl x)
        from hdiag (Sum.inl j₁) (Sum.inl x) hEqx]
      simp [B]
    · exfalso; exact hblk_r col₂ ((hout_l j₁).symm.trans heq).symm
    · exfalso; exact hout_r j₂ (heq.trans (hblk_l col₁))
    · have h0l : ∑ x : J₁, A (Sum.inr j₂) (Sum.inl x) * B (Sum.inl x) (Sum.inr col₂) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp [B]
      rw [h0l, zero_add, Finset.sum_eq_single col₂]
      · simp only [B, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, mul_one]
        simpa using hdiag (Sum.inr j₂) (Sum.inr col₂) heq
      · intro y _ hy; simp [B, hy]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot

end AssemblyHelpers

/-! ## Section 2 · Algebraic Global Flag Assembly (`exists_raw_flag_matrix`) -/

section RawFlagAssembly

/-- Sort any finite type `ι` along an injective key `f : ι → α` into `Fin (Fintype.card ι)`,
preserving strict order `<` and equality `=`. -/
lemma sortInjectiveToFin {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α]
    (f : ι → α) (hf : Function.Injective f) :
    ∃ e : Fin (Fintype.card ι) ≃ ι,
      ∀ a b : Fin (Fintype.card ι), a < b ↔ f (e a) < f (e b) := by
  let S : Finset α := Finset.univ.image f
  have hcard : S.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  let o : Fin (Fintype.card ι) ≃o S := S.orderIsoOfFin hcard
  let toS : ι → S := fun x => ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
  have hbij : Function.Bijective toS := by
    refine ⟨fun x y h => hf (congrArg Subtype.val h), fun ⟨y, hy⟩ => ?_⟩
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x, rfl⟩
  let eS : ι ≃ S := Equiv.ofBijective toS hbij
  let e : Fin (Fintype.card ι) ≃ ι := o.toEquiv.trans eS.symm
  refine ⟨e, fun a b => ?_⟩
  have hfe : ∀ k : Fin (Fintype.card ι), f (e k) = (o k).1 := fun k => by
    have h1 : toS (e k) = o k := eS.apply_symm_apply (o k)
    exact congrArg Subtype.val h1
  rw [hfe a, hfe b]
  exact o.lt_iff_lt.symm

/-- Bijection between index sets of equal profile multisets (`bag p = bag q`). -/
lemma equivOfBagEq {G I J : Type} [Fintype I] [Fintype J]
    {p : I → ScalarRouting.Profile G} {q : J → ScalarRouting.Profile G}
    (h : ScalarRouting.bag p = ScalarRouting.bag q) :
    ∃ e : I ≃ J, ∀ i, q (e i) = p i := by
  have hc : ∀ y, Fintype.card {i // p i = y} = Fintype.card {j // q j = y} := fun y => by
    rw [← count_bag, ← count_bag, h]
  exact ⟨Equiv.ofFiberEquiv fun y => Fintype.equivOfCardEq (hc y), Equiv.ofFiberEquiv_map _⟩

/-- Conjugation component subtype of `F`. -/
abbrev CompType (F : CyclotomicFieldData) := ↥(conjComponents F)

/-- Index set for all source jobs across all conjugation components (`ExchAll`). -/
abbrev SrcIdx (F : CyclotomicFieldData) {N : ℕ} {Cls : Type} [DecidableEq Cls]
    (a : Fin N → ℕ) (cls : F.G × Fin N → Cls) (m J : ℕ) :=
  (C : CompType F) × ExchIdx m (FilteredExchange.schedule C a cls J).length

/-- Index set for all sink jobs across all conjugation components. -/
abbrev SnkIdx (F : CyclotomicFieldData) {N : ℕ} {Cls : Type} [DecidableEq Cls]
    (a : Fin N → ℕ) (cls : F.G × Fin N → Cls) (m J : ℕ) :=
  (C : CompType F) × (Fin (FilteredExchange.schedule C a cls J).length × Fin m)

/-- Map a `SrcIdx` index to its corresponding `Presentation.Job`. -/
def srcJobOf {F : CyclotomicFieldData} {N m J : ℕ} {Cls : Type} [DecidableEq Cls]
    {a : Fin N → ℕ} {cls : F.G × Fin N → Cls} :
    SrcIdx F a cls m J → Presentation.Job a cls m J
  | ⟨C, Sum.inl k⟩ => Sum.inl (k, C)
  | ⟨C, Sum.inr (i, x)⟩ =>
    jobKey C ((FilteredExchange.schedule C a cls J).get i)
      (key_valid C (List.get_mem _ i)) true x

/-- Map a `SnkIdx` index to its corresponding `Presentation.Job`. -/
def snkJobOf {F : CyclotomicFieldData} {N m J : ℕ} {Cls : Type} [DecidableEq Cls]
    {a : Fin N → ℕ} {cls : F.G × Fin N → Cls} :
    SnkIdx F a cls m J → Presentation.Job a cls m J
  | ⟨C, (i, x)⟩ =>
    jobKey C ((FilteredExchange.schedule C a cls J).get i)
      (key_valid C (List.get_mem _ i)) false x

lemma srcJobOf_src {F : CyclotomicFieldData} {N m J : ℕ} {Cls : Type} [DecidableEq Cls]
    {a : Fin N → ℕ} {cls : F.G × Fin N → Cls} (q : SrcIdx F a cls m J) :
    Presentation.src (srcJobOf q) = true := by
  rcases q with ⟨C, k | ⟨i, x⟩⟩ <;> rfl

lemma snkJobOf_src {F : CyclotomicFieldData} {N m J : ℕ} {Cls : Type} [DecidableEq Cls]
    {a : Fin N → ℕ} {cls : F.G × Fin N → Cls} (q : SnkIdx F a cls m J) :
    Presentation.src (snkJobOf q) = false := by
  rcases q with ⟨C, ⟨i, x⟩⟩; rfl

/-- Target profile of source job `q`. -/
def srcTarget {F : CyclotomicFieldData} {N m J : ℕ} {Cls : Type} [DecidableEq Cls]
    (P : CorePartition N) (t a b : Fin N → ℕ) (cls : F.G × Fin N → Cls) :
    SrcIdx F a cls m J → ScalarRouting.Profile F.G
  | ⟨C, Sum.inl _⟩ => Presentation.init F P t m C.val
  | ⟨C, Sum.inr (i, x)⟩ =>
    exchangeOrder P t a b cls J C.val true ((FilteredExchange.schedule C a cls J).get i) x

/-- Target profile of sink job `q`. -/
def snkTarget {F : CyclotomicFieldData} {N m J : ℕ} {Cls : Type} [DecidableEq Cls]
    (P : CorePartition N) (t a b : Fin N → ℕ) (cls : F.G × Fin N → Cls) :
    SnkIdx F a cls m J → ScalarRouting.Profile F.G
  | ⟨C, (i, x)⟩ =>
    exchangeOrder P t a b cls J C.val false ((FilteredExchange.schedule C a cls J).get i) x

lemma order_srcJobOf {F : CyclotomicFieldData} {N m J : ℕ} {Cls : Type} [DecidableEq Cls]
    (P : CorePartition N) (t a b : Fin N → ℕ) (cls : F.G × Fin N → Cls)
    (q : SrcIdx F a cls m J) :
    Presentation.order P t b (srcJobOf q) = srcTarget P t a b cls q := by
  rcases q with ⟨C, k | ⟨i, x⟩⟩ <;> rfl

lemma order_snkJobOf {F : CyclotomicFieldData} {N m J : ℕ} {Cls : Type} [DecidableEq Cls]
    (P : CorePartition N) (t a b : Fin N → ℕ) (cls : F.G × Fin N → Cls)
    (q : SnkIdx F a cls m J) :
    Presentation.order P t b (snkJobOf q) = snkTarget P t a b cls q := by
  rcases q with ⟨C, ⟨i, x⟩⟩; rfl

lemma exchOrd_inr_ne_zero {Cls : Type} {m : ℕ} (ks : List (Keys Cls))
    (ix : Fin ks.length × Fin m) :
    exchOrd ks (Sum.inr ix) ≠ 0 := by
  rcases ix with ⟨i, x⟩
  unfold exchOrd
  dsimp only
  have hi := i.isLt
  split_ifs <;> omega

/-- Globally injective nonzero integer block label for each sink job `q : SnkIdx`,
preserving `exchOrd` within each conjugation component `C`. -/
def snkBlk {F : CyclotomicFieldData} {N m J : ℕ} {Cls : Type} [DecidableEq Cls]
    {a : Fin N → ℕ} {cls : F.G × Fin N → Cls}
    (eC : Fin (conjComponents F).card ≃ CompType F) (q : SnkIdx F a cls m J) : ℤ :=
  let r : ℤ := exchOrd (FilteredExchange.schedule q.1 a cls J) (Sum.inr q.2)
  let stride : ℤ := (((conjComponents F).card * m + 2 : ℕ) : ℤ)
  let tag : ℤ := (((eC.symm q.1).val * m + q.2.2.val + 1 : ℕ) : ℤ)
  if r < 0 then r * stride - tag else r * stride + tag

lemma snkBlk_lt_zero_iff {F : CyclotomicFieldData} {N m J : ℕ} {Cls : Type} [DecidableEq Cls]
    {a : Fin N → ℕ} {cls : F.G × Fin N → Cls}
    (eC : Fin (conjComponents F).card ≃ CompType F) (q : SnkIdx F a cls m J) :
    snkBlk eC q < 0 ↔ exchOrd (FilteredExchange.schedule q.1 a cls J) (Sum.inr q.2) < 0 := by
  unfold snkBlk
  dsimp only
  set r : ℤ := exchOrd (FilteredExchange.schedule q.1 a cls J) (Sum.inr q.2)
  have hne : r ≠ 0 := exchOrd_inr_ne_zero _ q.2
  have htag_pos : (1 : ℤ) ≤ (((eC.symm q.1).val * m + q.2.2.val + 1 : ℕ) : ℤ) := by
    exact_mod_cast (by omega : 1 ≤ (eC.symm q.1).val * m + q.2.2.val + 1)
  have hstride_pos : (2 : ℤ) ≤ (((conjComponents F).card * m + 2 : ℕ) : ℤ) := by
    exact_mod_cast (by omega : 2 ≤ (conjComponents F).card * m + 2)
  split_ifs with hr
  · exact ⟨fun _ => hr, fun _ => by nlinarith⟩
  · have hr_pos : 1 ≤ r := by omega
    exact ⟨fun h => by exfalso; nlinarith, fun h => absurd h hr⟩

lemma snkBlk_ne_zero {F : CyclotomicFieldData} {N m J : ℕ} {Cls : Type} [DecidableEq Cls]
    {a : Fin N → ℕ} {cls : F.G × Fin N → Cls}
    (eC : Fin (conjComponents F).card ≃ CompType F) (q : SnkIdx F a cls m J) :
    snkBlk eC q ≠ 0 := by
  unfold snkBlk
  dsimp only
  set r : ℤ := exchOrd (FilteredExchange.schedule q.1 a cls J) (Sum.inr q.2)
  have hne : r ≠ 0 := exchOrd_inr_ne_zero _ q.2
  have htag_pos : (1 : ℤ) ≤ (((eC.symm q.1).val * m + q.2.2.val + 1 : ℕ) : ℤ) := by
    exact_mod_cast (by omega : 1 ≤ (eC.symm q.1).val * m + q.2.2.val + 1)
  have hstride_pos : (2 : ℤ) ≤ (((conjComponents F).card * m + 2 : ℕ) : ℤ) := by
    exact_mod_cast (by omega : 2 ≤ (conjComponents F).card * m + 2)
  split_ifs with hr
  · nlinarith
  · have hr_pos : 1 ≤ r := by omega
    nlinarith

lemma snkBlk_injective {F : CyclotomicFieldData} {N m J : ℕ} {Cls : Type} [DecidableEq Cls]
    {a : Fin N → ℕ} {cls : F.G × Fin N → Cls}
    (eC : Fin (conjComponents F).card ≃ CompType F) :
    Function.Injective (snkBlk (a := a) (cls := cls) (m := m) (J := J) eC) := by
  rintro ⟨C₁, ⟨i₁, x₁⟩⟩ ⟨C₂, ⟨i₂, x₂⟩⟩ heq
  have hlt_iff : exchOrd (FilteredExchange.schedule C₁ a cls J) (Sum.inr (i₁, x₁)) < 0 ↔
      exchOrd (FilteredExchange.schedule C₂ a cls J) (Sum.inr (i₂, x₂)) < 0 := by
    rw [← snkBlk_lt_zero_iff eC ⟨C₁, (i₁, x₁)⟩, ← snkBlk_lt_zero_iff eC ⟨C₂, (i₂, x₂)⟩, heq]
  unfold snkBlk at heq
  dsimp only at heq
  set r₁ : ℤ := exchOrd (FilteredExchange.schedule C₁ a cls J) (Sum.inr (i₁, x₁))
  set r₂ : ℤ := exchOrd (FilteredExchange.schedule C₂ a cls J) (Sum.inr (i₂, x₂))
  set stride : ℤ := (((conjComponents F).card * m + 2 : ℕ) : ℤ)
  set tag₁ : ℤ := (((eC.symm C₁).val * m + x₁.val + 1 : ℕ) : ℤ)
  set tag₂ : ℤ := (((eC.symm C₂).val * m + x₂.val + 1 : ℕ) : ℤ)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun h0 => by have := x₁.isLt; omega)
  have htag1_lt : tag₁ < stride := by
    dsimp only [tag₁, stride]
    have h1 : (eC.symm C₁).val + 1 ≤ (conjComponents F).card := (eC.symm C₁).isLt
    have h2 : (eC.symm C₁).val * m + x₁.val + 1 < (conjComponents F).card * m + 2 := by
      have h3 : (eC.symm C₁).val * m + m ≤ (conjComponents F).card * m := by
        simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right m h1
      have := x₁.isLt; omega
    exact_mod_cast h2
  have htag2_lt : tag₂ < stride := by
    dsimp only [tag₂, stride]
    have h1 : (eC.symm C₂).val + 1 ≤ (conjComponents F).card := (eC.symm C₂).isLt
    have h2 : (eC.symm C₂).val * m + x₂.val + 1 < (conjComponents F).card * m + 2 := by
      have h3 : (eC.symm C₂).val * m + m ≤ (conjComponents F).card * m := by
        simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right m h1
      have := x₂.isLt; omega
    exact_mod_cast h2
  have htag1_pos : (1 : ℤ) ≤ tag₁ := by
    dsimp only [tag₁]; exact_mod_cast (by omega : 1 ≤ (eC.symm C₁).val * m + x₁.val + 1)
  have htag2_pos : (1 : ℤ) ≤ tag₂ := by
    dsimp only [tag₂]; exact_mod_cast (by omega : 1 ≤ (eC.symm C₂).val * m + x₂.val + 1)
  have hr_tag : r₁ = r₂ ∧ tag₁ = tag₂ := by
    by_cases hr1 : r₁ < 0
    · have hr2 : r₂ < 0 := hlt_iff.mp hr1
      simp only [hr1, hr2, ↓reduceIte] at heq
      have hr_eq : r₁ = r₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      exact ⟨hr_eq, by rw [hr_eq] at heq; linarith⟩
    · have hr2 : ¬ r₂ < 0 := fun h => hr1 (hlt_iff.mpr h)
      simp only [hr1, hr2, ↓reduceIte] at heq
      have hr_eq : r₁ = r₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      exact ⟨hr_eq, by rw [hr_eq] at heq; linarith⟩
  have hnat_tag : (eC.symm C₁).val * m + x₁.val = (eC.symm C₂).val * m + x₂.val := by
    have h1 := hr_tag.2; dsimp only [tag₁, tag₂] at h1; omega
  have hC_val : (eC.symm C₁).val = (eC.symm C₂).val := by
    have hx1 := x₁.isLt; have hx2 := x₂.isLt
    have hq1 : ((eC.symm C₁).val * m + x₁.val) / m = (eC.symm C₁).val := by
      rw [mul_comm _ m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hx1, add_zero]
    have hq2 : ((eC.symm C₂).val * m + x₂.val) / m = (eC.symm C₂).val := by
      rw [mul_comm _ m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hx2, add_zero]
    rw [← hq1, ← hq2, hnat_tag]
  have hC_eq : C₁ = C₂ := eC.symm.injective (Fin.ext hC_val)
  subst hC_eq
  have hx_eq : x₁ = x₂ := Fin.ext (by rw [hC_val] at hnat_tag; omega)
  subst hx_eq
  have hi_eq : i₁ = i₂ := by
    have hr_eq := hr_tag.1
    dsimp only [r₁, r₂, exchOrd] at hr_eq
    have hlt1 := i₁.isLt; have hlt2 := i₂.isLt
    split_ifs at hr_eq with h1 h2
    · exact Fin.ext (by omega)
    · exfalso; omega
    · exfalso; omega
    · exact Fin.ext (by omega)
  subst hi_eq
  rfl

/-- Component-level refined block order `compBlk eC C`: `0` on `SymC`, `snkBlk eC ⟨C, ix⟩` on `ix`. -/
def compBlk {F : CyclotomicFieldData} {N m J : ℕ} {Cls : Type} [DecidableEq Cls]
    {a : Fin N → ℕ} {cls : F.G × Fin N → Cls}
    (eC : Fin (conjComponents F).card ≃ CompType F) (C : CompType F) :
    ExchIdx m (FilteredExchange.schedule C a cls J).length → ℤ
  | Sum.inl _ => 0
  | Sum.inr ix => snkBlk eC ⟨C, ix⟩

lemma compBlk_refine_lt {F : CyclotomicFieldData} {N m J : ℕ} {Cls : Type} [DecidableEq Cls]
    {a : Fin N → ℕ} {cls : F.G × Fin N → Cls}
    (eC : Fin (conjComponents F).card ≃ CompType F) (C : CompType F)
    (p q : ExchIdx m (FilteredExchange.schedule C a cls J).length)
    (hlt : compBlk eC C p < compBlk eC C q) :
    exchOrd (FilteredExchange.schedule C a cls J) p <
      exchOrd (FilteredExchange.schedule C a cls J) q ∨
    (exchOrd (FilteredExchange.schedule C a cls J) p =
      exchOrd (FilteredExchange.schedule C a cls J) q ∧
      ∃ ix jx, p = Sum.inr ix ∧ q = Sum.inr jx ∧ ix ≠ jx) := by
  rcases p with kp | ⟨ip, xp⟩ <;> rcases q with kq | ⟨iq, xq⟩
  · exfalso; exact (lt_irrefl (0 : ℤ)) hlt
  · left
    have hq_pos : 0 < exchOrd (FilteredExchange.schedule C a cls J) (Sum.inr (iq, xq)) := by
      have hnot : ¬ exchOrd (FilteredExchange.schedule C a cls J) (Sum.inr (iq, xq)) < 0 :=
        fun h => by have := (snkBlk_lt_zero_iff eC ⟨C, (iq, xq)⟩).mpr h; dsimp only [compBlk] at hlt; omega
      have hne := exchOrd_inr_ne_zero (FilteredExchange.schedule C a cls J) (iq, xq)
      omega
    simpa [exchOrd] using hq_pos
  · left
    have hp_neg : exchOrd (FilteredExchange.schedule C a cls J) (Sum.inr (ip, xp)) < 0 :=
      (snkBlk_lt_zero_iff eC ⟨C, (ip, xp)⟩).mp hlt
    simpa [exchOrd] using hp_neg
  · set rp := exchOrd (FilteredExchange.schedule C a cls J) (Sum.inr (ip, xp))
    set rq := exchOrd (FilteredExchange.schedule C a cls J) (Sum.inr (iq, xq))
    have hne_ix : (ip, xp) ≠ (iq, xq) := fun h => by
      rw [h] at hlt; exact (lt_irrefl _) hlt
    by_cases heq : rp = rq
    · exact Or.inr ⟨heq, (ip, xp), (iq, xq), rfl, rfl, hne_ix⟩
    · left
      by_contra hnot
      have hgt : rq < rp := lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm heq)
      dsimp only [compBlk, snkBlk] at hlt
      set stride : ℤ := (((conjComponents F).card * m + 2 : ℕ) : ℤ)
      set tagp : ℤ := (((eC.symm C).val * m + xp.val + 1 : ℕ) : ℤ)
      set tagq : ℤ := (((eC.symm C).val * m + xq.val + 1 : ℕ) : ℤ)
      have htagp_pos : (1 : ℤ) ≤ tagp := by
        dsimp only [tagp]; exact_mod_cast (by omega : 1 ≤ (eC.symm C).val * m + xp.val + 1)
      have htagq_pos : (1 : ℤ) ≤ tagq := by
        dsimp only [tagq]; exact_mod_cast (by omega : 1 ≤ (eC.symm C).val * m + xq.val + 1)
      have htagp_lt : tagp < stride := by
        dsimp only [tagp, stride]
        have h1 : (eC.symm C).val + 1 ≤ (conjComponents F).card := (eC.symm C).isLt
        have h2 : (eC.symm C).val * m + xp.val + 1 < (conjComponents F).card * m + 2 := by
          have h3 : (eC.symm C).val * m + m ≤ (conjComponents F).card * m := by
            simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right m h1
          have := xp.isLt; omega
        exact_mod_cast h2
      have htagq_lt : tagq < stride := by
        dsimp only [tagq, stride]
        have h1 : (eC.symm C).val + 1 ≤ (conjComponents F).card := (eC.symm C).isLt
        have h2 : (eC.symm C).val * m + xq.val + 1 < (conjComponents F).card * m + 2 := by
          have h3 : (eC.symm C).val * m + m ≤ (conjComponents F).card * m := by
            simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right m h1
          have := xq.isLt; omega
        exact_mod_cast h2
      change (if rp < 0 then rp * stride - tagp else rp * stride + tagp) <
        (if rq < 0 then rq * stride - tagq else rq * stride + tagq) at hlt
      split_ifs at hlt with hp hq <;> nlinarith

lemma compBlk_refine_eq {F : CyclotomicFieldData} {N m J : ℕ} {Cls : Type} [DecidableEq Cls]
    {a : Fin N → ℕ} {cls : F.G × Fin N → Cls}
    (eC : Fin (conjComponents F).card ≃ CompType F) (C : CompType F)
    (p q : ExchIdx m (FilteredExchange.schedule C a cls J).length)
    (heq : compBlk eC C p = compBlk eC C q) :
    exchOrd (FilteredExchange.schedule C a cls J) p =
      exchOrd (FilteredExchange.schedule C a cls J) q := by
  rcases p with kp | ix <;> rcases q with kq | jx
  · rfl
  · exfalso; exact snkBlk_ne_zero eC ⟨C, jx⟩ heq.symm
  · exfalso; exact snkBlk_ne_zero eC ⟨C, ix⟩ heq
  · have h := snkBlk_injective eC heq
    have hij : ix = jx := by simpa using h
    rw [hij]

/-- Canonical equivalence `Unit ⊕ Fin n ≃ Fin (1 + n)` mapping `inl () ↦ 0` and `inr i ↦ i.succ`. -/
def unitSumFinEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (1 + n) where
  toFun
    | Sum.inl () => ⟨0, by omega⟩
    | Sum.inr i => ⟨i.val + 1, by have := i.isLt; omega⟩
  invFun j :=
    if h : j.val = 0 then Sum.inl ()
    else Sum.inr ⟨j.val - 1, by have := j.isLt; omega⟩
  left_inv q := by
    rcases q with ⟨⟩ | i
    · simp
    · simp
  right_inv j := by
    dsimp only
    split_ifs with h
    · exact Fin.ext h.symm
    · exact Fin.ext (by dsimp only; omega)

lemma append_optProf_some_unitSum {G : Type} {n : ℕ} (target : ScalarRouting.Profile G)
    (rOut : Fin n → ScalarRouting.Profile G) (q : Unit ⊕ Fin n) :
    Fin.append (optProf (some target)) rOut (Fin.cast (by simp [optDim] : 1 + n = optDim (some target) + n)
      (unitSumFinEquiv n q)) = Sum.elim (fun _ => target) rOut q := by
  rcases q with ⟨⟩ | i
  · rw [show Fin.cast (by simp [optDim] : 1 + n = optDim (some target) + n) (unitSumFinEquiv n (Sum.inl ())) =
        Fin.castAdd n (⟨0, by simp [optDim]⟩ : Fin (optDim (some target))) from Fin.ext rfl,
      Fin.append_left]
    rfl
  · rw [show Fin.cast (by simp [optDim] : 1 + n = optDim (some target) + n) (unitSumFinEquiv n (Sum.inr i)) =
        Fin.natAdd (optDim (some target)) i from Fin.ext (by simp [unitSumFinEquiv, optDim]; omega),
      Fin.append_right]
    rfl

lemma append_optProf_none_finCongr {G : Type} {n : ℕ} (pIn : Fin n → ScalarRouting.Profile G)
    (i : Fin n) :
    Fin.append (optProf (none : Option (ScalarRouting.Profile G))) pIn
      (Fin.cast (by simp [optDim] : n = optDim (none : Option (ScalarRouting.Profile G)) + n) i) =
      pIn i := by
  rw [show Fin.cast (by simp [optDim] : n = optDim (none : Option (ScalarRouting.Profile G)) + n) i =
      Fin.natAdd (optDim (none : Option (ScalarRouting.Profile G))) i from
        Fin.ext (by simp only [Fin.val_natAdd, optDim, zero_add]; rfl),
    Fin.append_right]

/-- Algebraic matrix realization of a single **source** scalar plan `empty → line target`,
reindexed to `Fin nP → Unit ⊕ Fin nR` with arbitrary positive strictly-increasing residue block IDs. -/
lemma raw_src_op_mat {E G : Type} [Field E] {P R : Multiset (ScalarRouting.Profile G)}
    {target : ScalarRouting.Profile G} {C_pkt : ℕ}
    (hplan : ScalarRouting.Plan (ScalarRouting.empty E G) P (ScalarRouting.line E target) R)
    (hcard : P.card ≤ C_pkt) :
    ∃ (nP nR : ℕ) (pIn : Fin nP → ScalarRouting.Profile G) (rOut : Fin nR → ScalarRouting.Profile G)
      (M : Matrix (Fin nP) (Unit ⊕ Fin nR) E) (M_inv : Matrix (Unit ⊕ Fin nR) (Fin nP) E),
      ScalarRouting.bag pIn = P ∧ ScalarRouting.bag rOut = R ∧ nR ≤ C_pkt ∧
      M * M_inv = 1 ∧ M_inv * M = 1 ∧
      (∀ τ : E →+* ℂ, OpNormLe 1 1 (M.map τ) ((2 : ℝ) ^ C_pkt)) ∧
      (∀ (g : G) (u l : ℝ) (rBlk : Fin nR → ℤ), (∀ r, 0 < rBlk r) → StrictMono rBlk →
        ∃ d : E, (d = 1 ∨ d = -1) ∧
          LevelTri M (Sum.elim (fun _ => (0 : ℤ)) rBlk)
            (Sum.elim (fun _ => (0 : ℤ)) (fun r => rBlk r.1))
            (stdRows (Subtype.val : {p : Fin nP // l ≤ pIn p g u} → Fin nP))
            (stdRows (Sum.map (Subtype.val : {_z : Unit // l ≤ target g u} → Unit)
              (Subtype.val : {r : Fin nR // l ≤ rOut r g u} → Fin nR)))
            d) := by
  obtain ⟨nP, nR, c, hdim, pIn, rOut, hp, hr, hc, ⟨F⟩⟩ :=
    ScalarFlagMatrix.metric_of_plan hplan none (some target) rfl rfl
  have hnP_card : nP = P.card := by
    have h1 := congrArg Multiset.card hp
    simpa [ScalarRouting.bag] using h1
  have hnR_le : nR ≤ C_pkt := by
    simp only [optDim] at hdim; omega
  have hc_le : c ≤ C_pkt := by
    simp only [Option.isNone_none, Option.isSome_some, and_self, ↓reduceIte] at hc; omega
  let eIn : Fin (optDim (none : Option (ScalarRouting.Profile G)) + nP) ≃ Fin nP :=
    finCongr (zero_add nP)
  let eOut : Fin (optDim (none : Option (ScalarRouting.Profile G)) + nP) ≃ Unit ⊕ Fin nR :=
    (finCongr hdim).trans (unitSumFinEquiv nR).symm
  let M : Matrix (Fin nP) (Unit ⊕ Fin nR) E := F.M.reindex eIn eOut
  let M_inv : Matrix (Unit ⊕ Fin nR) (Fin nP) E := F.M_inv.reindex eOut eIn
  refine ⟨nP, nR, pIn, rOut, M, M_inv, hp, hr, hnR_le, ?_, ?_, ?_, ?_⟩
  · dsimp only [M, M_inv]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, F.h_mul]
    ext a b; simp [Matrix.one_apply]
  · dsimp only [M, M_inv]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, F.h_inv_mul]
    ext a b; simp [Matrix.one_apply]
  · intro τ
    have h1 := (F.h_norm τ).reindex eIn eOut
    have hI : (1 : Matrix (Fin (optDim (none : Option (ScalarRouting.Profile G)) + nP)) _ ℂ).reindex eIn eIn = 1 := by
      ext a b; simp [Matrix.reindex_apply, Matrix.one_apply, eIn.symm.injective.eq_iff]
    have hJ : (1 : Matrix (Fin (optDim (none : Option (ScalarRouting.Profile G)) + nP)) _ ℂ).reindex eOut eOut = 1 := by
      ext a b; simp [Matrix.reindex_apply, Matrix.one_apply, eOut.symm.injective.eq_iff]
    have hm : (F.M.map τ).reindex eIn eOut = M.map τ := by ext a b; rfl
    rw [hI, hJ, hm] at h1
    exact h1.mono Matrix.PosSemidef.one (pow_le_pow_right₀ (by norm_num) hc_le)
  · intro g u l rBlk hr_pos hr_mono
    obtain ⟨d, hd_pm, htri⟩ := LevelTri.ofScalarFlag F g u l
    let φ : Fin (optDim (none : Option (ScalarRouting.Profile G)) + nP) → ℤ :=
      fun idx => Sum.elim (fun _ => (0 : ℤ)) rBlk (eOut idx)
    have hφ_strict : StrictMono φ := by
      intro a b hab
      have hφ_eq : ∀ idx : Fin (optDim (none : Option (ScalarRouting.Profile G)) + nP),
          φ idx = if h : idx.val = 0 then (0 : ℤ)
            else rBlk ⟨idx.val - 1, by
              have hlt := idx.isLt; simp only [optDim] at hdim hlt; omega⟩ := fun idx => by
        dsimp only [φ, eOut, Equiv.trans_apply, finCongr_apply]
        change Sum.elim (fun _ => (0 : ℤ)) rBlk (if h : idx.val = 0 then Sum.inl ()
          else Sum.inr ⟨idx.val - 1, _⟩) = _
        split_ifs <;> rfl
      rw [hφ_eq a, hφ_eq b]
      have hab' : a.val < b.val := hab
      split_ifs with ha hb
      · exfalso; omega
      · exact hr_pos _
      · exfalso; omega
      · exact hr_mono (by show a.val - 1 < b.val - 1; omega)
    have hrel := htri.relabel φ (fun _ _ h => hφ_strict.lt_iff_lt.mp h) (fun _ _ h => hφ_strict.injective h)
    have hre := hrel.reindex eIn eOut
    have hin_prof : ∀ p : Fin nP, Fin.append (optProf none) pIn (eIn.symm p) = pIn p := fun p =>
      append_optProf_none_finCongr pIn p
    let eInAct : {i : Fin (optDim (none : Option (ScalarRouting.Profile G)) + nP) //
        l ≤ Fin.append (optProf none) pIn i g u} ≃ {p : Fin nP // l ≤ pIn p g u} :=
      Equiv.subtypeEquiv eIn fun i => by
        have h1 := hin_prof (eIn i); rw [eIn.symm_apply_apply] at h1; rw [h1]
    have hout_prof : ∀ q : Unit ⊕ Fin nR,
        (Fin.append (optProf (some target)) rOut ∘ Fin.cast hdim) (eOut.symm q) =
          Sum.elim (fun _ => target) rOut q := fun q => by
      have h1 : Fin.cast hdim (eOut.symm q) =
          Fin.cast (by simp [optDim] : 1 + nR = optDim (some target) + nR) (unitSumFinEquiv nR q) :=
        Fin.ext rfl
      change Fin.append (optProf (some target)) rOut (Fin.cast hdim (eOut.symm q)) = _
      rw [h1]
      exact append_optProf_some_unitSum target rOut q
    let eOutAct : {j : Fin (optDim (none : Option (ScalarRouting.Profile G)) + nP) //
        l ≤ (Fin.append (optProf (some target)) rOut ∘ Fin.cast hdim) j g u} ≃
        ({_z : Unit // l ≤ target g u} ⊕ {r : Fin nR // l ≤ rOut r g u}) :=
      (Equiv.subtypeEquiv (q := fun x : Unit ⊕ Fin nR => l ≤ Sum.elim (fun _ => target) rOut x g u)
        eOut fun j => by
          have h1 := hout_prof (eOut j); rw [eOut.symm_apply_apply] at h1
          change (l ≤ (Fin.append (optProf (some target)) rOut ∘ Fin.cast hdim) j g u) ↔ _
          rw [h1]).trans
        { toFun := fun q => match q with
            | ⟨Sum.inl u, h⟩ => Sum.inl ⟨u, h⟩
            | ⟨Sum.inr r, h⟩ => Sum.inr ⟨r, h⟩
          invFun := fun q => match q with
            | Sum.inl ⟨u, h⟩ => ⟨Sum.inl u, h⟩
            | Sum.inr ⟨r, h⟩ => ⟨Sum.inr r, h⟩
          left_inv := fun ⟨q, h⟩ => by cases q <;> rfl
          right_inv := fun q => by rcases q with ⟨u, h⟩ | ⟨r, h⟩ <;> rfl }
    refine ⟨d, hd_pm, (hre.reindexAct eInAct eOutAct).congr rfl ?_ ?_ ?_ ?_ rfl⟩
    · funext col; simp [φ]
    · funext q
      rcases q with ⟨⟨⟩, h⟩ | ⟨r, h⟩ <;> simp [φ, eOutAct]
    · ext p col
      simp [stdRows, eInAct, eIn.symm.injective.eq_iff]
    · ext q col
      rcases q with ⟨⟨⟩, h⟩ | ⟨r, h⟩ <;> rcases col with ⟨⟩ | col <;>
        simp [stdRows, eOutAct, eOut.symm.injective.eq_iff]

/-- Algebraic matrix realization of a single **sink** scalar plan `line target → line 0`,
reindexed to `Unit ⊕ Fin nP → Fin (1 + nR)` with output block order `Fin.val`. -/
lemma raw_snk_op_mat {E G : Type} [Field E] {P R : Multiset (ScalarRouting.Profile G)}
    {target : ScalarRouting.Profile G} {C_pkt : ℕ}
    (hplan : ScalarRouting.Plan (ScalarRouting.line E target) P (ScalarRouting.line E 0) R)
    (hcard : P.card ≤ C_pkt) :
    ∃ (nP nR : ℕ) (pIn : Fin nP → ScalarRouting.Profile G) (rOut : Fin nR → ScalarRouting.Profile G)
      (M : Matrix (Unit ⊕ Fin nP) (Fin (1 + nR)) E) (M_inv : Matrix (Fin (1 + nR)) (Unit ⊕ Fin nP) E),
      ScalarRouting.bag pIn = P ∧ ScalarRouting.bag rOut = R ∧
      M * M_inv = 1 ∧ M_inv * M = 1 ∧
      (∀ τ : E →+* ℂ, OpNormLe 1 1 (M.map τ) ((2 : ℝ) ^ C_pkt)) ∧
      (∀ (g : G) (u l : ℝ),
        ∃ d : E, (d = 1 ∨ d = -1) ∧
          LevelTri M (fun r : Fin (1 + nR) => r.val)
            (fun r : {r : Fin (1 + nR) // l ≤ Fin.append ![0] rOut r g u} => r.1.val)
            (stdRows (Sum.map (Subtype.val : {_z : Unit // l ≤ target g u} → Unit)
              (Subtype.val : {p : Fin nP // l ≤ pIn p g u} → Fin nP)))
            (stdRows (Subtype.val : {r : Fin (1 + nR) // l ≤ Fin.append ![0] rOut r g u} → Fin (1 + nR)))
            d) := by
  obtain ⟨nP, nR, c, hdim, pIn, rOut, hp, hr, hc, ⟨F⟩⟩ :=
    ScalarFlagMatrix.metric_of_plan hplan (some target) (some 0) rfl rfl
  have hc_le : c ≤ C_pkt := by
    simp at hc; omega
  let eIn : Fin (optDim (some target) + nP) ≃ Unit ⊕ Fin nP :=
    (unitSumFinEquiv nP).symm
  let eOut : Fin (optDim (some target) + nP) ≃ Fin (1 + nR) :=
    finCongr hdim
  let M : Matrix (Unit ⊕ Fin nP) (Fin (1 + nR)) E := F.M.reindex eIn eOut
  let M_inv : Matrix (Fin (1 + nR)) (Unit ⊕ Fin nP) E := F.M_inv.reindex eOut eIn
  refine ⟨nP, nR, pIn, rOut, M, M_inv, hp, hr, ?_, ?_, ?_, ?_⟩
  · dsimp only [M, M_inv]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, F.h_mul]
    ext a b; simp [Matrix.one_apply]
  · dsimp only [M, M_inv]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, F.h_inv_mul]
    ext a b; simp [Matrix.one_apply]
  · intro τ
    have h1 := (F.h_norm τ).reindex eIn eOut
    have hI : (1 : Matrix (Fin (optDim (some target) + nP)) _ ℂ).reindex eIn eIn = 1 := by
      ext a b; simp [Matrix.reindex_apply, Matrix.one_apply, eIn.symm.injective.eq_iff]
    have hJ : (1 : Matrix (Fin (optDim (some target) + nP)) _ ℂ).reindex eOut eOut = 1 := by
      ext a b; simp [Matrix.reindex_apply, Matrix.one_apply, eOut.symm.injective.eq_iff]
    have hm : (F.M.map τ).reindex eIn eOut = M.map τ := by ext a b; rfl
    rw [hI, hJ, hm] at h1
    exact h1.mono Matrix.PosSemidef.one (pow_le_pow_right₀ (by norm_num) hc_le)
  · intro g u l
    obtain ⟨d, hd_pm, htri⟩ := LevelTri.ofScalarFlag F g u l
    have hrel := htri.relabel (Fin.val : Fin (optDim (some target) + nP) → ℕ)
      (fun _ _ h => h) (fun _ _ h => Fin.ext h)
    have hre := hrel.reindex eIn eOut
    have hin_prof : ∀ q : Unit ⊕ Fin nP,
        Fin.append (optProf (some target)) pIn (eIn.symm q) =
          Sum.elim (fun _ => target) pIn q := fun q =>
      append_optProf_some_unitSum target pIn q
    let eInAct : {i : Fin (optDim (some target) + nP) //
        l ≤ Fin.append (optProf (some target)) pIn i g u} ≃
        ({_z : Unit // l ≤ target g u} ⊕ {p : Fin nP // l ≤ pIn p g u}) :=
      (Equiv.subtypeEquiv (q := fun x : Unit ⊕ Fin nP => l ≤ Sum.elim (fun _ => target) pIn x g u)
        eIn fun i => by
          have h1 := hin_prof (eIn i); rw [eIn.symm_apply_apply] at h1; rw [h1]).trans
        { toFun := fun q => match q with
            | ⟨Sum.inl u, h⟩ => Sum.inl ⟨u, h⟩
            | ⟨Sum.inr p, h⟩ => Sum.inr ⟨p, h⟩
          invFun := fun q => match q with
            | Sum.inl ⟨u, h⟩ => ⟨Sum.inl u, h⟩
            | Sum.inr ⟨p, h⟩ => ⟨Sum.inr p, h⟩
          left_inv := fun ⟨q, h⟩ => by cases q <;> rfl
          right_inv := fun q => by rcases q with ⟨u, h⟩ | ⟨p, h⟩ <;> rfl }
    have hout_prof : ∀ r : Fin (1 + nR),
        (Fin.append (optProf (some (0 : ScalarRouting.Profile G))) rOut ∘ Fin.cast hdim) (eOut.symm r) =
          Fin.append ![0] rOut r := fun r => by
      have h1 : Fin.cast hdim (eOut.symm r) = r := Fin.ext rfl
      change Fin.append (optProf (some (0 : ScalarRouting.Profile G))) rOut (Fin.cast hdim (eOut.symm r)) = _
      rw [h1]
      congr 1; ext i; fin_cases i; rfl
    let eOutAct : {j : Fin (optDim (some target) + nP) //
        l ≤ (Fin.append (optProf (some (0 : ScalarRouting.Profile G))) rOut ∘ Fin.cast hdim) j g u} ≃
        {r : Fin (1 + nR) // l ≤ Fin.append ![0] rOut r g u} :=
      Equiv.subtypeEquiv eOut fun j => by
        have h1 := hout_prof (eOut j); rw [eOut.symm_apply_apply] at h1; rw [h1]
    refine ⟨d, hd_pm, (hre.reindexAct eInAct eOutAct).congr rfl ?_ ?_ ?_ ?_ rfl⟩
    · funext col; rfl
    · funext r; rfl
    · ext q col
      rcases q with ⟨⟨⟩, h⟩ | ⟨p, h⟩ <;> rcases col with ⟨⟩ | col <;>
        simp [stdRows, eInAct, eIn.symm.injective.eq_iff]
    · ext r col
      simp [stdRows, eOutAct, eOut.symm.injective.eq_iff]

/-- Full component exchange matrix on conjugation component `C`, with standard-basis input rows
(`stdRows`), refined injective block order `compBlk eC C`, and exact `± sFacC` level determinants
at every `(g, u)` and every `l > 0`. -/
lemma raw_component_exch_mat {E : Type} [Field E] {F : CyclotomicFieldData} {N m J : ℕ}
    {Cls : Type} [DecidableEq Cls]
    (P : CorePartition N) (t a b : Fin N → ℕ) (cls : F.G × Fin N → Cls)
    (hJ : 1 ≤ J) (hab : ∀ i, a i ≤ b i)
    (eC : Fin (conjComponents F).card ≃ CompType F) (C : CompType F)
    (S_cls S_inv : Cls → Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E)
    (hS_mul : ∀ c, S_cls c * S_inv c = 1)
    (hS_inv_mul : ∀ c, S_inv c * S_cls c = 1)
    (hS_norm : ∀ (τ : E →+* ℂ) c, OpNormLe 1 1 ((S_cls c).map τ) 2)
    (hS_inv_norm : ∀ (τ : E →+* ℂ) c, OpNormLe 1 1 ((S_inv c).map τ) 2) :
    let ks := FilteredExchange.schedule C a cls J
    ∃ (M_C M_C_inv : Matrix (ExchIdx m ks.length) (ExchIdx m ks.length) E),
      M_C * M_C_inv = 1 ∧ M_C_inv * M_C = 1 ∧
      (∀ τ : E →+* ℂ, OpNormLe 1 1 (M_C.map τ) ((4 : ℝ) ^ (2 * J * Fintype.card F.G * N))) ∧
      (∀ (g : F.G) (u l : ℝ), 0 < l →
        let inAct := {_k : Fin (2 * m + 1) // l ≤ Presentation.init F P t m C.val g u} ⊕
          {ix : Fin ks.length × Fin m //
            l ≤ exchangeOrder P t a b cls J C.val true (ks.get ix.1) ix.2 g u}
        let outSym := {k : Fin (2 * m + 1) //
            l ≤ if g ∈ C.val then symTargetProfile F P t a m k g u else 0}
        let outAux := {ix : Fin ks.length × Fin m //
            l ≤ exchangeOrder P t a b cls J C.val false (ks.get ix.1) ix.2 g u}
        let leadSym : Matrix outSym (Fin (2 * m + 1)) E :=
          if hi : ∃ i, Inside P u i then
            Matrix.of fun k col => S_cls (cls (g, hi.choose)) k.1 col
          else 0
        let sFacC : E :=
          if hi : ∃ i, Inside P u i then
            if g ∈ C.val ∧ l ≤ (2 * m * t hi.choose : ℝ) then
              (S_cls (cls (g, hi.choose))).det
            else 1
          else 1
        ∃ sgn : E, (sgn = 1 ∨ sgn = -1) ∧
          LevelTri M_C (compBlk eC C)
            (Sum.elim (fun _ => (0 : ℤ)) (fun ix => snkBlk eC ⟨C, ix.1⟩))
            (stdRows (Sum.map Subtype.val Subtype.val) : Matrix inAct (ExchIdx m ks.length) E)
            (Matrix.fromBlocks leadSym 0 0 (stdRows Subtype.val) :
              Matrix (outSym ⊕ outAux) (ExchIdx m ks.length) E)
            (sgn * sFacC)) := by
  intro ks
  have hpath := interlaced_ordPath (m := m) t a b cls C.val hJ hab
    (markedClassesIn F a cls C.val).toList (Finset.nodup_toList _) (Finset.toList_toFinset _)
  obtain ⟨M_C, M_C_inv, hMM, hM'M, hM_norm, hM_tri⟩ :=
    exists_componentExchangeMat t a b cls C.val S_cls S_inv hS_mul hS_inv_mul hS_norm hS_inv_norm ks hpath
  refine ⟨M_C, M_C_inv, hMM, hM'M, fun τ =>
    (hM_norm τ).mono Matrix.PosSemidef.one (pow_le_pow_right₀ (by norm_num) (schedule_length_le C a cls)), ?_⟩
  intro g u l hl_pos inAct outSym outAux leadSym sFacC
  by_cases hi : ∃ i, Inside P u i
  · let i₀ := hi.choose
    have hi₀ : Inside P u i₀ := hi.choose_spec
    let s₀ : F.G × Fin N := (g, i₀)
    obtain ⟨sgn, hsgn_pm, htri0⟩ := hM_tri s₀ l
    have hinit_eq : Presentation.init F P t m C.val g u = (data t a b C.val s₀).center m := by
      unfold Presentation.init
      rw [eval_core _ g u i₀ hi₀]
      by_cases hg : g ∈ C.val <;> simp [data, s₀, hg, Piece.center]
    have haux_eq : ∀ (src : Bool) (ix : Fin ks.length × Fin m),
        exchangeOrder P t a b cls J C.val src (ks.get ix.1) ix.2 g u =
          keyAuxOrd t a b cls m J C.val src (ks.get ix.1) ix.2 s₀ := fun src ix => by
      unfold exchangeOrder Presentation.exch keyAuxOrd exchPieceVal
      rw [eval_core _ g u i₀ hi₀]
    have htgt_eq : ∀ k : Fin (2 * m + 1),
        (if g ∈ C.val then symTargetProfile F P t a m k g u else 0) =
          (data t a b C.val s₀).target k := fun k => by
      by_cases hg : g ∈ C.val
      · simp only [hg, ↓reduceIte, symTargetProfile, eval_core _ g u i₀ hi₀]
        simp [data, s₀, hg, Piece.target, Piece.center]
      · simp [hg, data, s₀, Piece.target, Piece.center]
    let eInS : {k : Fin (2 * m + 1) // l ≤ (data t a b C.val s₀).center m} ≃
        {k : Fin (2 * m + 1) // l ≤ Presentation.init F P t m C.val g u} :=
      { toFun := fun k => ⟨k.1, by rw [hinit_eq]; exact k.2⟩
        invFun := fun k => ⟨k.1, by rw [← hinit_eq]; exact k.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    let eInA : {ix : Fin ks.length × Fin m // l ≤ keyAuxOrd t a b cls m J C.val true (ks.get ix.1) ix.2 s₀} ≃
        {ix : Fin ks.length × Fin m // l ≤ exchangeOrder P t a b cls J C.val true (ks.get ix.1) ix.2 g u} :=
      { toFun := fun ix => ⟨ix.1, by rw [haux_eq]; exact ix.2⟩
        invFun := fun ix => ⟨ix.1, by rw [← haux_eq]; exact ix.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    let eOutS : {k : Fin (2 * m + 1) // l ≤ (data t a b C.val s₀).target k} ≃ outSym :=
      { toFun := fun k => ⟨k.1, by rw [htgt_eq]; exact k.2⟩
        invFun := fun k => ⟨k.1, by rw [← htgt_eq]; exact k.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    let eOutA : {ix : Fin ks.length × Fin m // l ≤ keyAuxOrd t a b cls m J C.val false (ks.get ix.1) ix.2 s₀} ≃ outAux :=
      { toFun := fun ix => ⟨ix.1, by rw [haux_eq]; exact ix.2⟩
        invFun := fun ix => ⟨ix.1, by rw [← haux_eq]; exact ix.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    have htri1 : LevelTri M_C (exchOrd ks)
        (Sum.elim (fun _ => (0 : ℤ)) (fun ix : outAux => exchOrd ks (Sum.inr ix.1)))
        (Matrix.fromBlocks (Matrix.of fun (k : {k : Fin (2 * m + 1) // l ≤ Presentation.init F P t m C.val g u}) col =>
          S_cls (cls s₀) k.1 col) 0 0 (stdRows Subtype.val) : Matrix inAct (ExchIdx m ks.length) E)
        (Matrix.fromBlocks leadSym 0 0 (stdRows Subtype.val) : Matrix (outSym ⊕ outAux) (ExchIdx m ks.length) E)
        sgn := by
      refine (htri0.reindexAct (Equiv.sumCongr eInS eInA) (Equiv.sumCongr eOutS eOutA)).congr
        rfl rfl (funext fun q => by rcases q with k | ix <;> rfl) ?_ ?_ rfl
      · ext q col; rcases q with k | ix <;> rcases col with col | jx <;> rfl
      · ext q col
        rcases q with k | ix <;> rcases col with col | jx
        · simp [leadSym, hi, i₀, s₀, eOutS]
        · rfl
        · rfl
        · rfl
    have htri2 : LevelTri M_C (compBlk eC C)
        (Sum.elim (fun _ => (0 : ℤ)) (fun ix : outAux => snkBlk eC ⟨C, ix.1⟩))
        (Matrix.fromBlocks (Matrix.of fun (k : {k : Fin (2 * m + 1) // l ≤ Presentation.init F P t m C.val g u}) col =>
          S_cls (cls s₀) k.1 col) 0 0 (stdRows Subtype.val) : Matrix inAct (ExchIdx m ks.length) E)
        (Matrix.fromBlocks leadSym 0 0 (stdRows Subtype.val) : Matrix (outSym ⊕ outAux) (ExchIdx m ks.length) E)
        sgn := by
      refine htri1.refineStdBlock ?_ ?_
      · intro j col hlt
        let jIdx : ExchIdx m ks.length := Sum.elim (fun k => Sum.inl k.1) (fun ix => Sum.inr ix.1) j
        have hlt' : compBlk eC C jIdx < compBlk eC C col := by
          rcases j with k | ix <;> exact hlt
        rcases compBlk_refine_lt eC C jIdx col hlt' with h1 | ⟨h1, ix, jx, hjx, hcolx, hne⟩
        · left; rcases j with k | ix' <;> exact h1
        · right
          rcases j with k | ix'
          · exfalso; exact Sum.inl_ne_inr hjx
          · have hix_eq : ix'.1 = ix := Sum.inr.inj hjx
            subst hcolx
            refine ⟨h1, ?_⟩
            simp [stdRows, hix_eq, hne]
      · intro j col heq
        let jIdx : ExchIdx m ks.length := Sum.elim (fun k => Sum.inl k.1) (fun ix => Sum.inr ix.1) j
        have heq' : compBlk eC C jIdx = compBlk eC C col := by
          rcases j with k | ix <;> exact heq
        have h1 := compBlk_refine_eq eC C jIdx col heq'
        rcases j with k | ix <;> exact h1
    have hEstd : (stdRows (Sum.map Subtype.val Subtype.val) : Matrix inAct (ExchIdx m ks.length) E) =
        Matrix.fromBlocks (stdRows Subtype.val) 0 0 (stdRows Subtype.val) := by
      ext q col; rcases q with k | ix <;> rcases col with col | jx <;> simp [stdRows]
    by_cases hact : g ∈ C.val ∧ l ≤ (2 * m * t i₀ : ℝ)
    · have hsfac : sFacC = (S_cls (cls s₀)).det := by simp [sFacC, hi, i₀, s₀, hact]
      have hfull : ∀ k : Fin (2 * m + 1), l ≤ Presentation.init F P t m C.val g u := fun k => by
        rw [hinit_eq]; simp [data, s₀, hact.1, Piece.center, hact.2]
      let eFull : {k : Fin (2 * m + 1) // l ≤ Presentation.init F P t m C.val g u} ≃ Fin (2 * m + 1) :=
        { toFun := Subtype.val
          invFun := fun k => ⟨k, hfull k⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => rfl }
      let C_mat : Matrix inAct inAct E :=
        Matrix.fromBlocks ((S_cls (cls s₀)).reindex eFull.symm eFull.symm) 0 0 1
      let C_inv : Matrix inAct inAct E :=
        Matrix.fromBlocks ((S_inv (cls s₀)).reindex eFull.symm eFull.symm) 0 0 1
      have hCC : C_mat * C_inv = 1 := by
        dsimp only [C_mat, C_inv]
        rw [Matrix.fromBlocks_multiply]
        have h1 : (S_cls (cls s₀)).reindex eFull.symm eFull.symm *
            (S_inv (cls s₀)).reindex eFull.symm eFull.symm = 1 := by
          rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hS_mul]
          ext a b; simp [Matrix.one_apply, eFull.injective.eq_iff]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, h1]
        exact Matrix.fromBlocks_one
      have hC'C : C_inv * C_mat = 1 := by
        dsimp only [C_mat, C_inv]
        rw [Matrix.fromBlocks_multiply]
        have h1 : (S_inv (cls s₀)).reindex eFull.symm eFull.symm *
            (S_cls (cls s₀)).reindex eFull.symm eFull.symm = 1 := by
          rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hS_inv_mul]
          ext a b; simp [Matrix.one_apply, eFull.injective.eq_iff]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, h1]
        exact Matrix.fromBlocks_one
      have hC_det : C_mat.det = sFacC := by
        rw [hsfac]; dsimp only [C_mat]
        rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_reindex_self]
      have hE_eq : (Matrix.fromBlocks
          (Matrix.of fun (k : {k : Fin (2 * m + 1) // l ≤ Presentation.init F P t m C.val g u}) col =>
            S_cls (cls s₀) k.1 col) 0 0 (stdRows Subtype.val) : Matrix inAct (ExchIdx m ks.length) E) =
          C_mat * (stdRows (Sum.map Subtype.val Subtype.val) : Matrix inAct (ExchIdx m ks.length) E) := by
        rw [hEstd]
        dsimp only [C_mat]
        rw [Matrix.fromBlocks_multiply]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
        congr 1
        ext k col
        simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_symm, stdRows, eFull, Equiv.coe_fn_mk]
        rw [Finset.sum_eq_single ⟨col, hfull col⟩]
        · simp
        · intro x _ hx
          have hne : x.1 ≠ col := fun h => hx (Subtype.ext h)
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      refine ⟨sgn, hsgn_pm, ?_⟩
      rw [← hC_det]
      exact htri2.changeInBasis C_mat C_inv hCC hC'C hE_eq
    · have hsfac : sFacC = 1 := by simp [sFacC, hi, i₀, hact]
      have hinS_empty : IsEmpty {k : Fin (2 * m + 1) // l ≤ Presentation.init F P t m C.val g u} :=
        ⟨fun k => by
          have hk := k.2; rw [hinit_eq] at hk
          by_cases hg : g ∈ C.val
          · have hnot : ¬ l ≤ (2 * m * t i₀ : ℝ) := fun h => hact ⟨hg, h⟩
            simp [data, s₀, hg, Piece.center] at hk
            exact hnot (by exact_mod_cast hk)
          · simp [data, s₀, hg, Piece.center] at hk
            linarith⟩
      have hE_eq : (Matrix.fromBlocks
          (Matrix.of fun (k : {k : Fin (2 * m + 1) // l ≤ Presentation.init F P t m C.val g u}) col =>
            S_cls (cls s₀) k.1 col) 0 0 (stdRows Subtype.val) : Matrix inAct (ExchIdx m ks.length) E) =
          (stdRows (Sum.map Subtype.val Subtype.val) : Matrix inAct (ExchIdx m ks.length) E) := by
        rw [hEstd]
        ext q col
        rcases q with k | ix
        · exact hinS_empty.elim k
        · rcases col with col | jx <;> rfl
      refine ⟨sgn, hsgn_pm, htri2.congr rfl rfl rfl hE_eq rfl (by rw [hsfac, mul_one])⟩
  · have hnot : ∀ i : Fin N, u ∉ Set.Ico (P.ℓ i) (P.r i) := fun i h => hi ⟨i, h⟩
    have hin_empty : IsEmpty inAct := ⟨fun q => by
      rcases q with ⟨k, hk⟩ | ⟨ix, hix⟩
      · simp [Presentation.init, slotProfileOfPieces, hnot] at hk; linarith
      · simp [exchangeOrder, Presentation.exch, slotProfileOfPieces, hnot] at hix; linarith⟩
    have hout_empty : IsEmpty (outSym ⊕ outAux) := ⟨fun q => by
      rcases q with ⟨k, hk⟩ | ⟨ix, hix⟩
      · have h0 : symTargetProfile F P t a m k g u = 0 := by
          simp [symTargetProfile, slotProfileOfPieces, hnot]
        rw [h0, ite_self] at hk
        linarith
      · simp [exchangeOrder, Presentation.exch, slotProfileOfPieces, hnot] at hix; linarith⟩
    have hsfac : sFacC = 1 := by simp [sFacC, hi]
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [hsfac, mul_one]
    exact LevelTri.ofEmpty M_C (compBlk eC C) hin_empty hout_empty _ _ _

/-- Component-sum merge `LevelTri` wrapper at any positive level `l > 0`:
for any `(g, u)`, active symmetric rows live solely in the unique conjugation component
`C₀ = conjComponent F g`, so `sumComponentsMat` transfers them with determinant `1` into
`Sum.inr` (block `(nC - 1) * (2 * m + 1)`), while the kernel block `Sum.inl` is empty at `l > 0`
with distinct sub-block keys `< (nC - 1) * (2 * m + 1)`. -/
lemma raw_merge_levelTri {E : Type} [Field E] {F : CyclotomicFieldData} {N m : ℕ}
    {Cls : Type} [DecidableEq Cls]
    (P : CorePartition N) (t a : Fin N → ℕ) (cls : F.G × Fin N → Cls)
    (eC : Fin (conjComponents F).card ≃ CompType F)
    (S_cls : Cls → Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E)
    (g : F.G) (u l : ℝ) (hl : 0 < l) :
    let nC := (conjComponents F).card
    let inSym := {p : Fin nC × Fin (2 * m + 1) //
      l ≤ if g ∈ (eC p.1).val then symTargetProfile F P t a m p.2 g u else 0}
    let outKer := {_p : Fin (nC - 1) × Fin (2 * m + 1) // l ≤ (0 : ℝ)}
    let outSym := {k : Fin (2 * m + 1) // l ≤ symTargetProfile F P t a m k g u}
    let leadRaw : Fin (2 * m + 1) → Fin (2 * m + 1) → E :=
      if hi : ∃ i, Inside P u i then S_cls (cls (g, hi.choose)) else 0
    let E_in : Matrix inSym (Fin nC × Fin (2 * m + 1)) E :=
      Matrix.of fun p col => if p.1.1 = col.1 then leadRaw p.1.2 col.2 else 0
    let E_out : Matrix (outKer ⊕ outSym) ((Fin (nC - 1) × Fin (2 * m + 1)) ⊕ Fin (2 * m + 1)) E :=
      Matrix.fromBlocks (stdRows Subtype.val) 0 0 (Matrix.of fun k col => leadRaw k.1 col)
    let blk : (Fin (nC - 1) × Fin (2 * m + 1)) ⊕ Fin (2 * m + 1) → ℕ :=
      Sum.elim (fun p => p.1.val * (2 * m + 1) + p.2.val) (fun _ => (nC - 1) * (2 * m + 1))
    let outBlk : outKer ⊕ outSym → ℕ :=
      Sum.elim (fun p => p.1.1.val * (2 * m + 1) + p.1.2.val) (fun _ => (nC - 1) * (2 * m + 1))
    LevelTri (sumComponentsMat E nC (2 * m + 1)) blk outBlk E_in E_out 1 := by
  intro nC inSym outKer outSym leadRaw E_in E_out blk outBlk
  let C₀ : CompType F := ⟨conjComponent F g, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let c₀ : Fin nC := eC.symm C₀
  have hmem_iff : ∀ c : Fin nC, g ∈ (eC c).val ↔ c = c₀ := fun c => by
    rw [mem_conjComponent_iff_eq F (eC c).property]
    constructor
    · intro h
      have hC : eC c = C₀ := Subtype.ext h.symm
      exact eC.injective (hC.trans (eC.apply_symm_apply C₀).symm)
    · intro h; subst h; rw [eC.apply_symm_apply]
  have houtKer_empty : IsEmpty outKer := ⟨fun p => hl.not_ge p.2⟩
  let eIn : outSym ≃ inSym :=
    { toFun := fun k => ⟨(c₀, k.1), by simp [(hmem_iff c₀).mpr rfl, k.2]⟩
      invFun := fun p => ⟨p.1.2, by
        have hp := p.2
        by_cases hc : p.1.1 = c₀
        · simpa [(hmem_iff p.1.1).mpr hc] using hp
        · simp [(hmem_iff p.1.1).not.mpr hc] at hp; linarith⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun p => by
        apply Subtype.ext
        have hc : p.1.1 = c₀ := by
          by_contra hne
          have hp := p.2; simp [(hmem_iff p.1.1).not.mpr hne] at hp; linarith
        exact Prod.ext hc.symm rfl }
  let eOut : outSym ≃ outKer ⊕ outSym :=
    { toFun := Sum.inr
      invFun := fun q => match q with | Sum.inl p => houtKer_empty.elim p | Sum.inr k => k
      left_inv := fun _ => rfl
      right_inv := fun q => by
        rcases q with p | k
        · exact houtKer_empty.elim p
        · rfl }
  have hbase := sumComponentsMat_levelTri E (n := nC) (r := 2 * m + 1) c₀
    (Matrix.of fun (k : outSym) col => leadRaw k.1 col)
  have hre : LevelTri (sumComponentsMat E nC (2 * m + 1))
      (Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1))
      ((fun _ : outSym => (1 : ℤ)) ∘ eOut.symm) E_in E_out 1 :=
    (hbase.reindexAct eIn eOut).congr rfl rfl rfl
      (by
        ext p col
        have hc : p.1.1 = c₀ := by
          by_contra hne
          have hp := p.2; simp [(hmem_iff p.1.1).not.mpr hne] at hp; linarith
        simp [E_in, eIn, hc, eq_comm])
      (by
        ext q col
        rcases q with p | k
        · exact houtKer_empty.elim p
        · rcases col with ⟨c', k'⟩ | col <;> simp [E_out, eOut])
      rfl
  refine hre.refineStdBlock ?_ ?_
  · intro j col hlt
    rcases j with p | k
    · exact houtKer_empty.elim p
    · rcases col with ⟨c', k'⟩ | col
      · exfalso
        have hc' := c'.isLt; have hk' := k'.isLt
        have hle : c'.val * (2 * m + 1) + k'.val < (nC - 1) * (2 * m + 1) := by
          have h1 : (c'.val + 1) * (2 * m + 1) ≤ (nC - 1) * (2 * m + 1) :=
            Nat.mul_le_mul_right _ hc'
          have h2 : (c'.val + 1) * (2 * m + 1) = c'.val * (2 * m + 1) + (2 * m + 1) := by ring
          omega
        simp only [outBlk, blk, Sum.elim_inl, Sum.elim_inr] at hlt
        omega
      · exfalso; simp only [outBlk, blk, Sum.elim_inr] at hlt; omega
  · intro j col heq
    rcases j with p | k
    · exact houtKer_empty.elim p
    · rcases col with ⟨c', k'⟩ | col
      · exfalso
        have hc' := c'.isLt; have hk' := k'.isLt
        have hlt : c'.val * (2 * m + 1) + k'.val < (nC - 1) * (2 * m + 1) := by
          have h1 : (c'.val + 1) * (2 * m + 1) ≤ (nC - 1) * (2 * m + 1) :=
            Nat.mul_le_mul_right _ hc'
          have h2 : (c'.val + 1) * (2 * m + 1) = c'.val * (2 * m + 1) + (2 * m + 1) := by ring
          omega
        simp only [outBlk, blk, Sum.elim_inl, Sum.elim_inr] at heq
        omega
      · simp [eOut]

/-- Multiset accounting: the source and sink packet index families together realize `bag pres.q_pkt`. -/
lemma bag_pkt_eq {F : CyclotomicFieldData} {N m J : ℕ} {Cls : Type} [DecidableEq Cls]
    {P : CorePartition N} {t a b : Fin N → ℕ} {cls : F.G × Fin N → Cls}
    {ιP ιH : Type} [Fintype ιP] [Fintype ιH]
    {q : ιP → ScalarRouting.Profile F.G} {r : ιH → ScalarRouting.Profile F.G}
    (R : Presentation.Routes F P t a b cls m J q r)
    {nP_src : SrcIdx F a cls m J → ℕ} {pIn_src : ∀ q, Fin (nP_src q) → ScalarRouting.Profile F.G}
    (hp_src : ∀ q, ScalarRouting.bag (pIn_src q) = R.packets (srcJobOf q))
    {nP_snk : SnkIdx F a cls m J → ℕ} {pIn_snk : ∀ q, Fin (nP_snk q) → ScalarRouting.Profile F.G}
    (hp_snk : ∀ q, ScalarRouting.bag (pIn_snk q) = R.packets (snkJobOf q)) :
    ScalarRouting.bag q =
      ScalarRouting.bag (Sum.elim (fun p : (q : SrcIdx F a cls m J) × Fin (nP_src q) => pIn_src p.1 p.2)
        (fun p : (q : SnkIdx F a cls m J) × Fin (nP_snk q) => pIn_snk p.1 p.2)) := by
  rw [(exact_totals R).1]
  unfold ScalarRouting.bag
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hsrc_sum :
      (∑ p : (q : SrcIdx F a cls m J) × Fin (nP_src q), ({pIn_src p.1 p.2} : Multiset _)) =
        ∑ q : SrcIdx F a cls m J, R.packets (srcJobOf q) := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun q _ => hp_src q
  have hsnk_sum :
      (∑ p : (q : SnkIdx F a cls m J) × Fin (nP_snk q), ({pIn_snk p.1 p.2} : Multiset _)) =
        ∑ q : SnkIdx F a cls m J, R.packets (snkJobOf q) := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun q _ => hp_snk q
  rw [hsrc_sum, hsnk_sum, Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  unfold componentPackets incoming
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← sum_get (FilteredExchange.schedule C a cls J) (costs C R.packets false)]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hk := key_valid C (List.get_mem (FilteredExchange.schedule C a cls J) i)
      simp only [costs, select, hk, ↓reduceDIte]
      rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hk := key_valid C (List.get_mem (FilteredExchange.schedule C a cls J) i)
    simp only [costs, select, hk, ↓reduceDIte]
    rfl

/-- Multiset accounting: the merge kernel, sink residues, and source residues together realize
`bag pres.q_sc`. -/
lemma bag_res_eq {F : CyclotomicFieldData} {N m J : ℕ} {Cls : Type} [DecidableEq Cls]
    {P : CorePartition N} {t a b : Fin N → ℕ} {cls : F.G × Fin N → Cls}
    {ιP ιH : Type} [Fintype ιP] [Fintype ιH]
    {q : ιP → ScalarRouting.Profile F.G} {r : ιH → ScalarRouting.Profile F.G}
    (R : Presentation.Routes F P t a b cls m J q r)
    {nR_src : SrcIdx F a cls m J → ℕ} {rOut_src : ∀ q, Fin (nR_src q) → ScalarRouting.Profile F.G}
    (hr_src : ∀ q, ScalarRouting.bag (rOut_src q) = R.residues (srcJobOf q))
    {nR_snk : SnkIdx F a cls m J → ℕ} {rOut_snk : ∀ q, Fin (nR_snk q) → ScalarRouting.Profile F.G}
    (hr_snk : ∀ q, ScalarRouting.bag (rOut_snk q) = R.residues (snkJobOf q)) :
    let nC := (conjComponents F).card
    ScalarRouting.bag r =
      ScalarRouting.bag (Sum.elim (fun _ : Fin (nC - 1) × Fin (2 * m + 1) => (0 : ScalarRouting.Profile F.G))
        (Sum.elim (fun p : (q : SnkIdx F a cls m J) × Fin (1 + nR_snk q) =>
            Fin.append ![0] (rOut_snk p.1) p.2)
          (fun p : (q : SrcIdx F a cls m J) × Fin (nR_src q) => rOut_src p.1 p.2))) := by
  intro nC
  rw [(exact_totals R).2]
  unfold ScalarRouting.bag
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hker : ∑ _ : Fin (nC - 1) × Fin (2 * m + 1), ({(0 : ScalarRouting.Profile F.G)} : Multiset _) =
      ((nC - 1) * symRank (2 * m)) • ({(0 : ScalarRouting.Profile F.G)} : Multiset _) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, symRank]
  have hsnk_each : ∀ q : SnkIdx F a cls m J,
      ∑ i : Fin (1 + nR_snk q), ({Fin.append ![0] (rOut_snk q) i} : Multiset (ScalarRouting.Profile F.G)) =
        {0} + R.residues (snkJobOf q) := fun q => by
    rw [← hr_snk q]
    unfold ScalarRouting.bag
    rw [← Equiv.sum_comp (unitSumFinEquiv (nR_snk q)), Fintype.sum_sum_type]
    have h0 : ∑ x : Unit, ({Fin.append ![0] (rOut_snk q) (unitSumFinEquiv (nR_snk q) (Sum.inl x))} :
        Multiset (ScalarRouting.Profile F.G)) = {0} := by
      rw [Fintype.sum_unique]; rfl
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : unitSumFinEquiv (nR_snk q) (Sum.inr i) = Fin.natAdd 1 i := Fin.ext (by simp [unitSumFinEquiv]; omega)
    rw [h1, Fin.append_right]
  have hsnk_sum :
      (∑ p : (q : SnkIdx F a cls m J) × Fin (1 + nR_snk q),
          ({Fin.append ![0] (rOut_snk p.1) p.2} : Multiset _)) =
        ∑ q : SnkIdx F a cls m J, ({0} + R.residues (snkJobOf q)) := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun q _ => hsnk_each q
  have hsrc_sum :
      (∑ p : (q : SrcIdx F a cls m J) × Fin (nR_src q), ({rOut_src p.1 p.2} : Multiset _)) =
        ∑ q : SrcIdx F a cls m J, R.residues (srcJobOf q) := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun q _ => hr_src q
  rw [hker, hsnk_sum, hsrc_sum, Fintype.sum_sigma, Fintype.sum_sigma, add_comm]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  unfold componentResidues incoming
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← sum_get (FilteredExchange.schedule C a cls J) (remaining C R.residues)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hk := key_valid C (List.get_mem (FilteredExchange.schedule C a cls J) i)
    simp only [remaining, select, hk, ↓reduceDIte]
    rfl
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hk := key_valid C (List.get_mem (FilteredExchange.schedule C a cls J) i)
    simp only [costs, select, hk, ↓reduceDIte]
    rfl

private def sigmaReindex {α β : Type*} (e : α ≃ β) (P : β → Type*) :
    ((a : α) × P (e a)) ≃ ((b : β) × P b) where
  toFun p := ⟨e p.1, p.2⟩
  invFun q := ⟨e.symm q.1, cast (congrArg P (e.apply_symm_apply q.1).symm) q.2⟩
  left_inv := fun ⟨a, p⟩ => Sigma.ext (e.symm_apply_apply a) (cast_heq _ p)
  right_inv := fun ⟨b, q⟩ => Sigma.ext (e.apply_symm_apply b) (cast_heq _ q)

private lemma sigmaReindex_symm_fst {α β : Type*} (e : α ≃ β) (P : β → Type*)
    (b : β) (q : P b) : ((sigmaReindex e P).symm ⟨b, q⟩).1 = e.symm b := rfl

private lemma sigmaReindex_symm_apply {α β γ : Type*} (e : α ≃ β) (P : β → Type*)
    (f : ∀ x : β, P x → γ) (b : β) (q : P b) :
    f (e ((sigmaReindex e P).symm ⟨b, q⟩).1) ((sigmaReindex e P).symm ⟨b, q⟩).2 = f b q := by
  dsimp only [sigmaReindex, Equiv.coe_fn_symm_mk]
  have h : ∀ (b' : β) (hb : b = b'), f b' (cast (congrArg P hb) q) = f b q := by
    rintro _ rfl; rfl
  exact h _ (e.apply_symm_apply b).symm

private lemma sigmaReindex_symm_pair {α β γ : Type*} (e : α ≃ β) (P Q : β → Type*)
    (f : ∀ x : β, P x → Q x → γ) (b : β) (p : P b) (q : Q b) :
    f (e ((sigmaReindex e P).symm ⟨b, p⟩).1) ((sigmaReindex e P).symm ⟨b, p⟩).2
      ((sigmaReindex e Q).symm ⟨b, q⟩).2 = f b p q := by
  dsimp only [sigmaReindex, Equiv.coe_fn_symm_mk]
  have h : ∀ (b' : β) (hb : b = b'),
      f b' (cast (congrArg P hb) p) (cast (congrArg Q hb) q) = f b p q := by
    rintro _ rfl; rfl
  exact h _ (e.apply_symm_apply b).symm

private lemma sigmaReindex_dite_eq {α β E : Type*} [DecidableEq α] [Zero E]
    (e : α ≃ β) (P Q : β → Type*) (f : ∀ x : β, P x → Q x → E)
    (b : β) (p : P b) (q : Q b) :
    (fun (u : (a : α) × P (e a)) (v : (a : α) × Q (e a)) =>
      if h : u.1 = v.1 then f (e u.1) u.2 (h ▸ v.2) else 0)
      ((sigmaReindex e P).symm ⟨b, p⟩) ((sigmaReindex e Q).symm ⟨b, q⟩) = f b p q := by
  dsimp only
  split_ifs with h
  · exact sigmaReindex_symm_pair e P Q f b p q
  · exact absurd rfl h

private lemma sigmaReindex_dite_ne {α β E : Type*} [DecidableEq α] [Zero E]
    (e : α ≃ β) (P Q : β → Type*) (f : ∀ x : β, P x → Q x → E)
    (b₁ b₂ : β) (hne : b₁ ≠ b₂) (p : P b₁) (q : Q b₂) :
    (fun (u : (a : α) × P (e a)) (v : (a : α) × Q (e a)) =>
      if h : u.1 = v.1 then f (e u.1) u.2 (h ▸ v.2) else 0)
      ((sigmaReindex e P).symm ⟨b₁, p⟩) ((sigmaReindex e Q).symm ⟨b₂, q⟩) = 0 := by
  dsimp only
  split_ifs with h
  · exact absurd (e.symm.injective h) hne
  · rfl

private lemma LevelTri.congrDec {E I J α inAct outAct : Type*} [Field E]
    [Fintype I] [Fintype J] [Fintype inAct] [Fintype outAct] [LinearOrder α]
    {dI₁ dI₂ : DecidableEq I} {dJ₁ dJ₂ : DecidableEq J}
    {dIn₁ dIn₂ : DecidableEq inAct} {dOut₁ dOut₂ : DecidableEq outAct}
    {M M' : Matrix I J E} {blk blk' : J → α} {outBlk outBlk' : outAct → α}
    {E_in E_in' : Matrix inAct I E} {E_out E_out' : Matrix outAct J E} {d d' : E}
    (hM : M = M') (hblk : blk = blk') (hout : outBlk = outBlk')
    (hEin : E_in = E_in') (hEout : E_out = E_out') (hd : d = d')
    (h : @LevelTri E _ I J α _ _ dI₁ dJ₁ _ M blk inAct outAct _ _ dIn₁ dOut₁ outBlk E_in E_out d) :
    @LevelTri E _ I J α _ _ dI₂ dJ₂ _ M' blk' inAct outAct _ _ dIn₂ dOut₂ outBlk' E_in' E_out' d' := by
  have := Subsingleton.elim dI₁ dI₂
  have := Subsingleton.elim dJ₁ dJ₂
  have := Subsingleton.elim dIn₁ dIn₂
  have := Subsingleton.elim dOut₁ dOut₂
  subst_vars
  exact h

set_option maxHeartbeats 800000 in
/-- Stage 2+3 assembly: combines the parallel component exchanges `M_C` (on `SrcIdx`) with the
pass-through identity on `SnkPktIdx`, refined simultaneously by `sumComponentsMat` on the merged
symmetric fiber and `M_snk q` on every sink fiber `q : SnkIdx`. -/
private lemma stage23_assembly {E : Type} [Field E] {F : CyclotomicFieldData} {N m J K : ℕ}
    {Cls : Type} [DecidableEq Cls]
    (P : CorePartition N) (t a b : Fin N → ℕ) (cls : F.G × Fin N → Cls)
    (hJ : 1 ≤ J) (hab : ∀ i, a i ≤ b i)
    (eC : Fin (conjComponents F).card ≃ CompType F)
    (S_cls S_inv : Cls → Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E)
    (hS_mul : ∀ c, S_cls c * S_inv c = 1)
    (hS_inv_mul : ∀ c, S_inv c * S_cls c = 1)
    (hS_norm : ∀ (τ : E →+* ℂ) c, OpNormLe 1 1 ((S_cls c).map τ) 2)
    (hS_inv_norm : ∀ (τ : E →+* ℂ) c, OpNormLe 1 1 ((S_inv c).map τ) 2)
    (nP_snk nR_snk : SnkIdx F a cls m J → ℕ)
    (pIn_snk : ∀ q, Fin (nP_snk q) → ScalarRouting.Profile F.G)
    (rOut_snk : ∀ q, Fin (nR_snk q) → ScalarRouting.Profile F.G)
    (M_snk : ∀ q, Matrix (Unit ⊕ Fin (nP_snk q)) (Fin (1 + nR_snk q)) E)
    (M_snk_inv : ∀ q, Matrix (Fin (1 + nR_snk q)) (Unit ⊕ Fin (nP_snk q)) E)
    (hM_snk_mul : ∀ q, M_snk q * M_snk_inv q = 1)
    (hM_snk_inv_mul : ∀ q, M_snk_inv q * M_snk q = 1)
    (hM_snk_norm : ∀ q (τ : E →+* ℂ), OpNormLe 1 1 ((M_snk q).map τ) ((2 : ℝ) ^ (4 + 6 * K)))
    (hM_snk_tri : ∀ q (g : F.G) (u l : ℝ),
      ∃ d : E, (d = 1 ∨ d = -1) ∧
        LevelTri (M_snk q) (fun r : Fin (1 + nR_snk q) => r.val)
          (fun r : {r : Fin (1 + nR_snk q) // l ≤ Fin.append ![0] (rOut_snk q) r g u} => r.1.val)
          (stdRows (Sum.map (Subtype.val : {_z : Unit // l ≤ snkTarget P t a b cls q g u} → Unit)
            (Subtype.val : {p : Fin (nP_snk q) // l ≤ pIn_snk q p g u} → Fin (nP_snk q))))
          (stdRows (Subtype.val : {r : Fin (1 + nR_snk q) // l ≤ Fin.append ![0] (rOut_snk q) r g u} →
            Fin (1 + nR_snk q)))
          d) :
    let nC := (conjComponents F).card
    let SrcI := SrcIdx F a cls m J
    let SnkI := SnkIdx F a cls m J
    let SnkPktI := (q : SnkI) × Fin (nP_snk q)
    let MergeKerI := Fin (nC - 1) × Fin (2 * m + 1)
    let SnkResI := (q : SnkI) × Fin (1 + nR_snk q)
    let Res23 := MergeKerI ⊕ SnkResI
    let α₂ := Fin (Fintype.card (Unit ⊕ SnkI))
    ∃ (M23 : Matrix (SrcI ⊕ SnkPktI) (Fin (2 * m + 1) ⊕ Res23) E)
      (M23_inv : Matrix (Fin (2 * m + 1) ⊕ Res23) (SrcI ⊕ SnkPktI) E)
      (blkKey23 : Option Res23 → Lex (α₂ × ℕ)),
      Function.Injective blkKey23 ∧
      M23 * M23_inv = 1 ∧ M23_inv * M23 = 1 ∧
      (∀ τ : E →+* ℂ, OpNormLe 1 1 (M23.map τ)
        ((4 : ℝ) ^ (2 * J * Fintype.card F.G * N) *
          (Real.sqrt (1 + (Fintype.card F.G : ℝ)) * (2 : ℝ) ^ (4 + 6 * K)))) ∧
      (∀ (g : F.G) (u l : ℝ), 0 < l →
        let inAct := {q : SrcI // l ≤ srcTarget P t a b cls q g u} ⊕
          {p : SnkPktI // l ≤ pIn_snk p.1 p.2 g u}
        let outSym := {k : Fin (2 * m + 1) // l ≤ symTargetProfile F P t a m k g u}
        let outRes := {h : Res23 // l ≤ Sum.elim (fun _ : MergeKerI => (0 : ScalarRouting.Profile F.G))
          (fun p : SnkResI => Fin.append ![0] (rOut_snk p.1) p.2) h g u}
        let leadRaw : Matrix outSym (Fin (2 * m + 1)) E :=
          if hi : ∃ i, Inside P u i then
            Matrix.of fun k col => S_cls (cls (g, hi.choose)) k.1 col
          else 0
        let sFactor : E :=
          if hi : ∃ i, Inside P u i then
            if l ≤ (2 * m * t hi.choose : ℝ) then
              (S_cls (cls (g, hi.choose))).det
            else 1
          else 1
        ∃ sgn : E, (sgn = 1 ∨ sgn = -1) ∧
          LevelTri M23
            (Sum.elim (fun _ => blkKey23 none) (fun h => blkKey23 (some h)))
            (Sum.elim (fun _ => blkKey23 none) (fun h => blkKey23 (some h.1)))
            (stdRows (Sum.map Subtype.val Subtype.val) : Matrix inAct (SrcI ⊕ SnkPktI) E)
            (Matrix.fromBlocks leadRaw 0 0 (stdRows Subtype.val) :
              Matrix (outSym ⊕ outRes) (Fin (2 * m + 1) ⊕ Res23) E)
            (sgn * sFactor)) := by
  intro nC SrcI SnkI SnkPktI MergeKerI SnkResI Res23 α₂
  have hnC_pos : 0 < nC := card_conjComponents_pos F
  have hnC_le : nC ≤ Fintype.card F.G := card_conjComponents_le F
  -- Step 1: Parallel component exchange matrices on `CompType F`
  have hMC_all : ∀ C : CompType F,
      ∃ (M_C M_C_inv : Matrix (ExchIdx m (FilteredExchange.schedule C a cls J).length)
          (ExchIdx m (FilteredExchange.schedule C a cls J).length) E),
        M_C * M_C_inv = 1 ∧ M_C_inv * M_C = 1 ∧
        (∀ τ : E →+* ℂ, OpNormLe 1 1 (M_C.map τ) ((4 : ℝ) ^ (2 * J * Fintype.card F.G * N))) ∧
        (∀ (g : F.G) (u l : ℝ), 0 < l →
          let ks := FilteredExchange.schedule C a cls J
          let inAct := {_k : Fin (2 * m + 1) // l ≤ Presentation.init F P t m C.val g u} ⊕
            {ix : Fin ks.length × Fin m //
              l ≤ exchangeOrder P t a b cls J C.val true (ks.get ix.1) ix.2 g u}
          let outSym := {k : Fin (2 * m + 1) //
              l ≤ if g ∈ C.val then symTargetProfile F P t a m k g u else 0}
          let outAux := {ix : Fin ks.length × Fin m //
              l ≤ exchangeOrder P t a b cls J C.val false (ks.get ix.1) ix.2 g u}
          let leadSym : Matrix outSym (Fin (2 * m + 1)) E :=
            if hi : ∃ i, Inside P u i then
              Matrix.of fun k col => S_cls (cls (g, hi.choose)) k.1 col
            else 0
          let sFacC : E :=
            if hi : ∃ i, Inside P u i then
              if g ∈ C.val ∧ l ≤ (2 * m * t hi.choose : ℝ) then
                (S_cls (cls (g, hi.choose))).det
              else 1
            else 1
          ∃ sgn : E, (sgn = 1 ∨ sgn = -1) ∧
            LevelTri M_C (compBlk eC C)
              (Sum.elim (fun _ => (0 : ℤ)) (fun ix => snkBlk eC ⟨C, ix.1⟩))
              (stdRows (Sum.map Subtype.val Subtype.val) : Matrix inAct (ExchIdx m ks.length) E)
              (Matrix.fromBlocks leadSym 0 0 (stdRows Subtype.val) :
                Matrix (outSym ⊕ outAux) (ExchIdx m ks.length) E)
              (sgn * sFacC)) := fun C =>
    raw_component_exch_mat P t a b cls hJ hab eC C S_cls S_inv hS_mul hS_inv_mul hS_norm hS_inv_norm
  choose M_C M_C_inv hMC_mul hMC_inv_mul hMC_norm hMC_tri using hMC_all
  -- Step 2: Sorted coarse block index `α₂ ≃ Unit ⊕ SnkI`
  let blk2Key : Unit ⊕ SnkI → ℤ := Sum.elim (fun _ => (0 : ℤ)) (snkBlk eC)
  have hblk2Key_inj : Function.Injective blk2Key := by
    rintro (⟨⟩ | q₁) (⟨⟩ | q₂) h
    · rfl
    · exact absurd h.symm (snkBlk_ne_zero eC q₂)
    · exact absurd h (snkBlk_ne_zero eC q₁)
    · exact congrArg Sum.inr (snkBlk_injective eC h)
  obtain ⟨eBlk2, heBlk2_lt⟩ := sortInjectiveToFin blk2Key hblk2Key_inj
  -- Coarse block map on `SrcI ⊕ SnkPktI`
  let blk2Raw : SrcI ⊕ SnkPktI → Unit ⊕ SnkI
    | Sum.inl ⟨_, Sum.inl _⟩ => Sum.inl ()
    | Sum.inl ⟨C, Sum.inr ix⟩ => Sum.inr ⟨C, ix⟩
    | Sum.inr ⟨q, _⟩ => Sum.inr q
  let blk2 : SrcI ⊕ SnkPktI → α₂ := fun c => eBlk2.symm (blk2Raw c)
  have hblk2_eq : ∀ c, eBlk2 (blk2 c) = blk2Raw c := fun c => eBlk2.apply_symm_apply _
  have hblk2_comp : ∀ (C : CompType F) (x : ExchIdx m (FilteredExchange.schedule C a cls J).length),
      blk2Key (eBlk2 (blk2 (Sum.inl ⟨C, x⟩))) = compBlk eC C x := fun C x => by
    rcases x with k | ix <;> simp [hblk2_eq, blk2Raw, blk2Key, compBlk]
  -- Stage 2 matrix `M2`
  let M2 : Matrix (SrcI ⊕ SnkPktI) (SrcI ⊕ SnkPktI) E :=
    Matrix.fromBlocks (Matrix.blockDiagonal' M_C) 0 0 1
  let M2_inv : Matrix (SrcI ⊕ SnkPktI) (SrcI ⊕ SnkPktI) E :=
    Matrix.fromBlocks (Matrix.blockDiagonal' M_C_inv) 0 0 1
  have hM2_mul : M2 * M2_inv = 1 := by
    dsimp only [M2, M2_inv]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rw [← Matrix.blockDiagonal'_mul]
    have h1 : (fun C : CompType F => M_C C * M_C_inv C) = 1 := funext hMC_mul
    rw [h1, Matrix.blockDiagonal'_one]
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
  have hM2_inv_mul : M2_inv * M2 = 1 := by
    dsimp only [M2, M2_inv]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rw [← Matrix.blockDiagonal'_mul]
    have h1 : (fun C : CompType F => M_C_inv C * M_C C) = 1 := funext hMC_inv_mul
    rw [h1, Matrix.blockDiagonal'_one]
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
  -- Step 3: Stage 3 fiber definitions over `x : Unit ⊕ SnkI`
  let In3_raw : Unit ⊕ SnkI → Type
    | Sum.inl () => Fin nC × Fin (2 * m + 1)
    | Sum.inr q => Unit ⊕ Fin (nP_snk q)
  let J3_raw : Unit ⊕ SnkI → Type
    | Sum.inl () => MergeKerI ⊕ Fin (2 * m + 1)
    | Sum.inr q => Fin (1 + nR_snk q)
  let _ : ∀ x, Fintype (In3_raw x) := fun x => match x with
    | Sum.inl () => inferInstanceAs (Fintype (Fin nC × Fin (2 * m + 1)))
    | Sum.inr q => inferInstanceAs (Fintype (Unit ⊕ Fin (nP_snk q)))
  let _ : ∀ x, DecidableEq (In3_raw x) := fun x => match x with
    | Sum.inl () => inferInstanceAs (DecidableEq (Fin nC × Fin (2 * m + 1)))
    | Sum.inr q => inferInstanceAs (DecidableEq (Unit ⊕ Fin (nP_snk q)))
  let _ : ∀ x, Fintype (J3_raw x) := fun x => match x with
    | Sum.inl () => inferInstanceAs (Fintype (MergeKerI ⊕ Fin (2 * m + 1)))
    | Sum.inr q => inferInstanceAs (Fintype (Fin (1 + nR_snk q)))
  let _ : ∀ x, DecidableEq (J3_raw x) := fun x => match x with
    | Sum.inl () => inferInstanceAs (DecidableEq (MergeKerI ⊕ Fin (2 * m + 1)))
    | Sum.inr q => inferInstanceAs (DecidableEq (Fin (1 + nR_snk q)))
  let fib2Equiv : ∀ x : Unit ⊕ SnkI, {c : SrcI ⊕ SnkPktI // blk2Raw c = x} ≃ In3_raw x
    | Sum.inl () =>
      { toFun := fun ⟨c, hc⟩ => match c, hc with
          | Sum.inl ⟨C, Sum.inl k⟩, _ => (eC.symm C, k)
          | Sum.inl ⟨_, Sum.inr _⟩, hc => nomatch hc
          | Sum.inr _, hc => nomatch hc
        invFun := fun p => ⟨Sum.inl ⟨eC p.1, Sum.inl p.2⟩, rfl⟩
        left_inv := fun ⟨c, hc⟩ => by
          rcases c with ⟨C, k | ix⟩ | ⟨q, p⟩
          · apply Subtype.ext; dsimp only; congr 1
            generalize hC : eC (eC.symm C) = C'
            have hEq : C' = C := hC ▸ eC.apply_symm_apply C
            subst hEq; rfl
          · exact nomatch hc
          · exact nomatch hc
        right_inv := fun ⟨c, k⟩ => Prod.ext (eC.symm_apply_apply c) rfl }
    | Sum.inr q =>
      { toFun := fun ⟨c, hc⟩ => match c, hc with
          | Sum.inl ⟨_, Sum.inl _⟩, hc => nomatch hc
          | Sum.inl ⟨_, Sum.inr _⟩, _ => Sum.inl ()
          | Sum.inr ⟨q', p⟩, hc => Sum.inr (cast (congrArg (fun r => Fin (nP_snk r)) (Sum.inr.inj hc)) p)
        invFun := fun y => match y with
          | Sum.inl () => ⟨Sum.inl ⟨q.1, Sum.inr q.2⟩, rfl⟩
          | Sum.inr p => ⟨Sum.inr ⟨q, p⟩, rfl⟩
        left_inv := fun ⟨c, hc⟩ => by
          rcases c with ⟨C, k | ix⟩ | ⟨q', p⟩
          · exact nomatch hc
          · have hq : (⟨C, ix⟩ : SnkI) = q := Sum.inr.inj hc
            subst hq; rfl
          · have hq : q' = q := Sum.inr.inj hc
            subst hq; rfl
        right_inv := fun y => by rcases y with ⟨⟩ | p <;> rfl }
  let eFib2 : ∀ a : α₂, {c : SrcI ⊕ SnkPktI // blk2 c = a} ≃ In3_raw (eBlk2 a) := fun a =>
    (Equiv.subtypeEquivRight fun c => by
      constructor
      · intro h; rw [← h, hblk2_eq]
      · intro h; exact eBlk2.injective (by rw [hblk2_eq, h])).trans (fib2Equiv (eBlk2 a))
  let M3_raw : ∀ x : Unit ⊕ SnkI, Matrix (In3_raw x) (J3_raw x) E
    | Sum.inl () => sumComponentsMat E nC (2 * m + 1)
    | Sum.inr q => M_snk q
  let M3_raw_inv : ∀ x : Unit ⊕ SnkI, Matrix (J3_raw x) (In3_raw x) E
    | Sum.inl () => sumComponentsMatInv E nC (2 * m + 1)
    | Sum.inr q => M_snk_inv q
  let J3 : α₂ → Type := fun a => J3_raw (eBlk2 a)
  let M3 : ∀ a : α₂, Matrix {c : SrcI ⊕ SnkPktI // blk2 c = a} (J3 a) E := fun a =>
    (M3_raw (eBlk2 a)).reindex (eFib2 a).symm (Equiv.refl _)
  let M3_inv : ∀ a : α₂, Matrix (J3 a) {c : SrcI ⊕ SnkPktI // blk2 c = a} E := fun a =>
    (M3_raw_inv (eBlk2 a)).reindex (Equiv.refl _) (eFib2 a).symm
  have hM3_mul : ∀ a, M3 a * M3_inv a = 1 := fun a => by
    dsimp only [M3, M3_inv]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have hm : M3_raw (eBlk2 a) * M3_raw_inv (eBlk2 a) = 1 := by
      cases hx : eBlk2 a with
      | inl u => cases u; exact sumComponentsMat_mul_inv E hnC_pos
      | inr q => exact hM_snk_mul q
    rw [hm]; ext i j; simp [Matrix.one_apply]
  have hM3_inv_mul : ∀ a, M3_inv a * M3 a = 1 := fun a => by
    dsimp only [M3, M3_inv]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have hm : M3_raw_inv (eBlk2 a) * M3_raw (eBlk2 a) = 1 := by
      cases hx : eBlk2 a with
      | inl u => cases u; exact sumComponentsMatInv_mul E hnC_pos
      | inr q => exact hM_snk_inv_mul q
    rw [hm]; ext i j; simp [Matrix.one_apply]
  -- Column equivalence `((a : α₂) × J3 a) ≃ Fin (2 * m + 1) ⊕ Res23`
  let eJ3 : ((x : Unit ⊕ SnkI) × J3_raw x) ≃ Fin (2 * m + 1) ⊕ Res23 :=
    { toFun := fun ⟨x, j⟩ => match x, j with
        | Sum.inl (), Sum.inl p => Sum.inr (Sum.inl p)
        | Sum.inl (), Sum.inr k => Sum.inl k
        | Sum.inr q, r => Sum.inr (Sum.inr ⟨q, r⟩)
      invFun := fun y => match y with
        | Sum.inl k => ⟨Sum.inl (), Sum.inr k⟩
        | Sum.inr (Sum.inl p) => ⟨Sum.inl (), Sum.inl p⟩
        | Sum.inr (Sum.inr ⟨q, r⟩) => ⟨Sum.inr q, r⟩
      left_inv := fun ⟨x, j⟩ => by
        rcases x with ⟨⟩ | q
        · rcases j with p | k <;> rfl
        · rfl
      right_inv := fun y => by
        rcases y with k | (p | ⟨q, r⟩) <;> rfl }
  let eOut23 : ((a : α₂) × J3 a) ≃ Fin (2 * m + 1) ⊕ Res23 :=
    (sigmaReindex eBlk2 J3_raw).trans eJ3
  let M23_raw : Matrix (SrcI ⊕ SnkPktI) ((a : α₂) × J3 a) E := M2 * blockRefineMat blk2 M3
  let M23_raw_inv : Matrix ((a : α₂) × J3 a) (SrcI ⊕ SnkPktI) E := blockRefineMatInv blk2 M3_inv * M2_inv
  let M23 : Matrix (SrcI ⊕ SnkPktI) (Fin (2 * m + 1) ⊕ Res23) E :=
    M23_raw.reindex (Equiv.refl _) eOut23
  let M23_inv : Matrix (Fin (2 * m + 1) ⊕ Res23) (SrcI ⊕ SnkPktI) E :=
    M23_raw_inv.reindex eOut23 (Equiv.refl _)
  -- Block key on `Option Res23`
  let blk3_raw : ∀ x : Unit ⊕ SnkI, J3_raw x → ℕ
    | Sum.inl () => Sum.elim (fun p : MergeKerI => p.1.val * (2 * m + 1) + p.2.val)
        (fun _ => (nC - 1) * (2 * m + 1))
    | Sum.inr _ => fun r => r.val
  let blkKey23 : Option Res23 → Lex (α₂ × ℕ)
    | none => toLex (eBlk2.symm (Sum.inl ()), (nC - 1) * (2 * m + 1))
    | some (Sum.inl p) => toLex (eBlk2.symm (Sum.inl ()), p.1.val * (2 * m + 1) + p.2.val)
    | some (Sum.inr ⟨q, r⟩) => toLex (eBlk2.symm (Sum.inr q), r.val)
  have hblkKey23_inj : Function.Injective blkKey23 := by
    have hker_lt : ∀ p : MergeKerI, p.1.val * (2 * m + 1) + p.2.val < (nC - 1) * (2 * m + 1) := fun p => by
      have h1 : (p.1.val + 1) * (2 * m + 1) ≤ (nC - 1) * (2 * m + 1) := Nat.mul_le_mul_right _ p.1.isLt
      have h2 : (p.1.val + 1) * (2 * m + 1) = p.1.val * (2 * m + 1) + (2 * m + 1) := by ring
      have h3 := p.2.isLt; omega
    rintro (h₁ | (p₁ | ⟨q₁, r₁⟩)) (h₂ | (p₂ | ⟨q₂, r₂⟩)) heq
    · rfl
    · exfalso; have h := Prod.mk.inj (congrArg ofLex heq); have := hker_lt p₂; omega
    · exfalso; have h := Prod.mk.inj (congrArg ofLex heq)
      have h' := eBlk2.symm.injective h.1; exact nomatch h'
    · exfalso; have h := Prod.mk.inj (congrArg ofLex heq); have := hker_lt p₁; omega
    · have h := Prod.mk.inj (congrArg ofLex heq)
      have h2m_pos : 0 < 2 * m + 1 := by omega
      have hq : p₁.1.val = p₂.1.val := by
        have hp1 : (p₁.1.val * (2 * m + 1) + p₁.2.val) / (2 * m + 1) = p₁.1.val := by
          rw [mul_comm p₁.1.val (2 * m + 1), Nat.mul_add_div h2m_pos, Nat.div_eq_of_lt p₁.2.isLt, add_zero]
        have hp2 : (p₂.1.val * (2 * m + 1) + p₂.2.val) / (2 * m + 1) = p₂.1.val := by
          rw [mul_comm p₂.1.val (2 * m + 1), Nat.mul_add_div h2m_pos, Nat.div_eq_of_lt p₂.2.isLt, add_zero]
        rw [← hp1, ← hp2, h.2]
      have hr : p₁.2.val = p₂.2.val := by rw [hq] at h; omega
      exact congrArg (some ∘ Sum.inl) (Prod.ext (Fin.ext hq) (Fin.ext hr))
    · exfalso; have h := Prod.mk.inj (congrArg ofLex heq)
      have h' := eBlk2.symm.injective h.1; exact nomatch h'
    · exfalso; have h := Prod.mk.inj (congrArg ofLex heq)
      have h' := eBlk2.symm.injective h.1; exact nomatch h'
    · exfalso; have h := Prod.mk.inj (congrArg ofLex heq)
      have h' := eBlk2.symm.injective h.1; exact nomatch h'
    · have h := Prod.mk.inj (congrArg ofLex heq)
      have hq : q₁ = q₂ := Sum.inr.inj (eBlk2.symm.injective h.1)
      subst hq
      have hr : r₁ = r₂ := Fin.ext h.2
      subst hr; rfl
  refine ⟨M23, M23_inv, blkKey23, hblkKey23_inj, ?_, ?_, ?_, ?_⟩
  · -- `M23 * M23_inv = 1`
    dsimp only [M23, M23_inv]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have hmul : M23_raw * M23_raw_inv = 1 := by
      calc M2 * blockRefineMat blk2 M3 * (blockRefineMatInv blk2 M3_inv * M2_inv)
          = M2 * (blockRefineMat blk2 M3 * blockRefineMatInv blk2 M3_inv) * M2_inv := by
            simp only [Matrix.mul_assoc]
        _ = M2 * 1 * M2_inv := by rw [blockRefineMat_mul_inv blk2 M3 M3_inv hM3_mul]
        _ = 1 := by rw [Matrix.mul_one, hM2_mul]
    rw [hmul]; ext i j; simp [Matrix.one_apply]
  · -- `M23_inv * M23 = 1`
    dsimp only [M23, M23_inv]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have hmul : M23_raw_inv * M23_raw = 1 := by
      dsimp only [M23_raw, M23_raw_inv]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc M2_inv, hM2_inv_mul, Matrix.one_mul,
        blockRefineMatInv_mul blk2 M3 M3_inv hM3_inv_mul]
    rw [hmul]; ext i j; simp [Matrix.one_apply]
  · -- Operator norm bound
    intro τ
    have h2_norm : OpNormLe 1 1 (M2.map τ) ((4 : ℝ) ^ (2 * J * Fintype.card F.G * N)) := by
      have hdiag : OpNormLe 1 1 ((Matrix.blockDiagonal' M_C).map τ)
          ((4 : ℝ) ^ (2 * J * Fintype.card F.G * N)) :=
        blockDiagonal'_opNormLe M_C τ (by positivity) fun C => hMC_norm C τ
      have hone : OpNormLe (1 : Matrix SnkPktI SnkPktI ℂ) 1 ((1 : Matrix SnkPktI SnkPktI E).map τ)
          ((4 : ℝ) ^ (2 * J * Fintype.card F.G * N)) := by
        have hid : (1 : Matrix SnkPktI SnkPktI E).map τ = 1 := by
          ext i j; simp [Matrix.one_apply]
        rw [hid]
        exact OpNormLe.id.mono Matrix.PosSemidef.one (one_le_pow₀ (by norm_num))
      have hfb := OpNormLe.fromBlocks_diag Matrix.PosSemidef.one Matrix.PosSemidef.one hdiag hone
      have hmap : M2.map τ = Matrix.fromBlocks ((Matrix.blockDiagonal' M_C).map τ) 0 0
          ((1 : Matrix SnkPktI SnkPktI E).map τ) := by
        ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [M2, Matrix.one_apply]
      have h1_fb : Matrix.fromBlocks (1 : Matrix SrcI SrcI ℂ) 0 0 (1 : Matrix SnkPktI SnkPktI ℂ) = 1 := by
        ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
      rw [h1_fb, max_self] at hfb
      rwa [hmap]
    have h3_norm : OpNormLe 1 1 ((blockRefineMat blk2 M3).map τ)
        (Real.sqrt (1 + (Fintype.card F.G : ℝ)) * (2 : ℝ) ^ (4 + 6 * K)) := by
      refine blockRefineMat_opNormLe blk2 M3 τ (by positivity) fun a => ?_
      have hraw : OpNormLe 1 1 ((M3_raw (eBlk2 a)).map τ)
          (Real.sqrt (1 + (Fintype.card F.G : ℝ)) * (2 : ℝ) ^ (4 + 6 * K)) := by
        cases hx : eBlk2 a with
        | inl u =>
          cases u
          have hs := sumComponentsMat_opNormLe E (r := 2 * m + 1) hnC_pos τ
          have hle : Real.sqrt (1 + (nC : ℝ)) ≤
              Real.sqrt (1 + (Fintype.card F.G : ℝ)) * (2 : ℝ) ^ (4 + 6 * K) := by
            have h1 : Real.sqrt (1 + (nC : ℝ)) ≤ Real.sqrt (1 + (Fintype.card F.G : ℝ)) :=
              Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_left hnC_le 1)
            have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 + 6 * K) := one_le_pow₀ (by norm_num)
            nlinarith [Real.sqrt_nonneg (1 + (Fintype.card F.G : ℝ))]
          exact hs.mono Matrix.PosSemidef.one hle
        | inr q =>
          have hle : (2 : ℝ) ^ (4 + 6 * K) ≤
              Real.sqrt (1 + (Fintype.card F.G : ℝ)) * (2 : ℝ) ^ (4 + 6 * K) := by
            have h1 : (1 : ℝ) ≤ Real.sqrt (1 + (Fintype.card F.G : ℝ)) :=
              Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt
                (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card F.G)]))
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (4 + 6 * K)]
          exact (hM_snk_norm q τ).mono Matrix.PosSemidef.one hle
      have hre := hraw.reindex (eFib2 a).symm (Equiv.refl _)
      have hI : (1 : Matrix (In3_raw (eBlk2 a)) (In3_raw (eBlk2 a)) ℂ).reindex (eFib2 a).symm (eFib2 a).symm = 1 := by
        ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
      have hJ' : (1 : Matrix (J3 a) (J3 a) ℂ).reindex (Equiv.refl _) (Equiv.refl _) = 1 := by
        ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
      have hm : ((M3_raw (eBlk2 a)).map τ).reindex (eFib2 a).symm (Equiv.refl _) = (M3 a).map τ := by
        ext i j; rfl
      rwa [hI, hJ', hm] at hre
    have hcomp := OpNormLe.comp h2_norm h3_norm
    have hmap_mul : M23_raw.map τ = M2.map τ * (blockRefineMat blk2 M3).map τ := by
      dsimp only [M23_raw]; rw [Matrix.map_mul]
    rw [← hmap_mul] at hcomp
    have hre := hcomp.reindex (Equiv.refl _) eOut23
    have hI : (1 : Matrix (SrcI ⊕ SnkPktI) (SrcI ⊕ SnkPktI) ℂ).reindex (Equiv.refl _) (Equiv.refl _) = 1 := by
      ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
    have hJ' : (1 : Matrix ((a : α₂) × J3 a) ((a : α₂) × J3 a) ℂ).reindex eOut23 eOut23 = 1 := by
      ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
    have hm : (M23_raw.map τ).reindex (Equiv.refl _) eOut23 = M23.map τ := by ext i j; rfl
    rwa [hI, hJ', hm] at hre
  · -- LevelTri at `(g, u, l > 0)`
    intro g u l hl_pos inAct outSym outRes leadRaw sFactor
    -- 1. Build `LevelTri` for `M2` with coarse blocks `blk2 : SrcI ⊕ SnkPktI → α₂`
    choose sgn_C hsgn_C_pm htri_C using fun C => hMC_tri C g u l hl_pos
    let sFacC : CompType F → E := fun C =>
      if hi : ∃ i, Inside P u i then
        if g ∈ C.val ∧ l ≤ (2 * m * t hi.choose : ℝ) then
          (S_cls (cls (g, hi.choose))).det
        else 1
      else 1
    let inActC : CompType F → Type := fun C =>
      {_k : Fin (2 * m + 1) // l ≤ Presentation.init F P t m C.val g u} ⊕
      {ix : Fin (FilteredExchange.schedule C a cls J).length × Fin m //
        l ≤ exchangeOrder P t a b cls J C.val true ((FilteredExchange.schedule C a cls J).get ix.1) ix.2 g u}
    let outSymC : CompType F → Type := fun C =>
      {k : Fin (2 * m + 1) // l ≤ if g ∈ C.val then symTargetProfile F P t a m k g u else 0}
    let outAuxC : CompType F → Type := fun C =>
      {ix : Fin (FilteredExchange.schedule C a cls J).length × Fin m //
        l ≤ exchangeOrder P t a b cls J C.val false ((FilteredExchange.schedule C a cls J).get ix.1) ix.2 g u}
    let leadSymC : ∀ C, Matrix (outSymC C) (Fin (2 * m + 1)) E := fun C =>
      if hi : ∃ i, Inside P u i then Matrix.of fun k col => S_cls (cls (g, hi.choose)) k.1 col else 0
    have htri_C_rel : ∀ C : CompType F,
        LevelTri (M_C C)
          (fun x => blk2 (Sum.inl ⟨C, x⟩))
          (Sum.elim (fun _ : outSymC C => eBlk2.symm (Sum.inl ()))
            (fun ix : outAuxC C => eBlk2.symm (Sum.inr ⟨C, ix.1⟩)))
          (stdRows (Sum.map Subtype.val Subtype.val) : Matrix (inActC C) _ E)
          (Matrix.fromBlocks (leadSymC C) 0 0 (stdRows Subtype.val))
          (sgn_C C * sFacC C) := fun C => by
      refine (htri_C C).refineStdBlock ?_ ?_
      · intro j col hlt
        left
        rw [heBlk2_lt, hblk2_comp] at hlt
        rcases j with k | ix <;> simpa [blk2Key] using hlt
      · intro j col heq
        have h1 : blk2Key (eBlk2 (Sum.elim (fun _ : outSymC C => eBlk2.symm (Sum.inl ()))
            (fun ix : outAuxC C => eBlk2.symm (Sum.inr ⟨C, ix.1⟩)) j)) =
            blk2Key (eBlk2 (blk2 (Sum.inl ⟨C, col⟩))) := congrArg (blk2Key ∘ eBlk2) heq
        rw [hblk2_comp] at h1
        rcases j with k | ix <;> simpa [blk2Key] using h1
    have htri_par := LevelTri.ofParallel M_C (fun q : SrcI => blk2 (Sum.inl q))
      (fun C => Sum.elim (fun _ : outSymC C => eBlk2.symm (Sum.inl ()))
        (fun ix : outAuxC C => eBlk2.symm (Sum.inr ⟨C, ix.1⟩)))
      (fun C => (stdRows (Sum.map Subtype.val Subtype.val) : Matrix (inActC C) _ E))
      (fun C => Matrix.fromBlocks (leadSymC C) 0 0 (stdRows Subtype.val))
      (fun C => sgn_C C * sFacC C) htri_C_rel
    have htri_id : LevelTri (1 : Matrix SnkPktI SnkPktI E)
        (fun p : SnkPktI => blk2 (Sum.inr p))
        (fun p : {p : SnkPktI // l ≤ pIn_snk p.1 p.2 g u} => blk2 (Sum.inr p.1))
        (stdRows Subtype.val) (stdRows Subtype.val) 1 :=
      LevelTri.ofId _ _ _ fun j col hlt => by
        have hne : j.1 ≠ col := fun h => by subst h; exact lt_irrefl _ hlt
        simp [stdRows, hne]
    have htri_M2_raw := LevelTri.fromBlocksDiag htri_par htri_id
    -- Reindex active input rows of `M2` to `inAct`
    let eIn2 : ((C : CompType F) × inActC C) ⊕ {p : SnkPktI // l ≤ pIn_snk p.1 p.2 g u} ≃ inAct :=
      Equiv.sumCongr
        { toFun := fun ⟨C, x⟩ => match x with
            | Sum.inl k => ⟨⟨C, Sum.inl k.1⟩, k.2⟩
            | Sum.inr ix => ⟨⟨C, Sum.inr ix.1⟩, ix.2⟩
          invFun := fun ⟨⟨C, x⟩, hx⟩ => match x, hx with
            | Sum.inl k, hx => ⟨C, Sum.inl ⟨k, hx⟩⟩
            | Sum.inr ix, hx => ⟨C, Sum.inr ⟨ix, hx⟩⟩
          left_inv := fun ⟨C, x⟩ => by rcases x with ⟨k, hk⟩ | ⟨ix, hix⟩ <;> rfl
          right_inv := fun ⟨⟨C, x⟩, hx⟩ => by rcases x with k | ix <;> rfl }
        (Equiv.refl _)
    let midAct := ((C : CompType F) × (outSymC C ⊕ outAuxC C)) ⊕
      {p : SnkPktI // l ≤ pIn_snk p.1 p.2 g u}
    let midBlk : midAct → α₂ :=
      Sum.elim (fun q => Sum.elim (fun _ => eBlk2.symm (Sum.inl ()))
          (fun ix => eBlk2.symm (Sum.inr ⟨q.1, ix.1⟩)) q.2)
        (fun p => blk2 (Sum.inr p.1))
    let E_mid : Matrix midAct (SrcI ⊕ SnkPktI) E :=
      Matrix.fromBlocks
        (Matrix.blockDiagonal' fun C => Matrix.fromBlocks (leadSymC C) 0 0 (stdRows Subtype.val))
        0 0 (stdRows Subtype.val)
    have hdet_M2 : (∏ C : CompType F, sgn_C C * sFacC C) * 1 =
        (∏ C : CompType F, sgn_C C) * sFactor := by
      rw [mul_one, Finset.prod_mul_distrib]
      congr 1
      let C₀ : CompType F := ⟨conjComponent F g, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      rw [Finset.prod_eq_single C₀]
      · have hg0 : g ∈ C₀.val := (mem_conjComponent_iff F g g).mpr (Relation.EqvGen.refl g)
        by_cases hi : ∃ i, Inside P u i
        · by_cases hl' : l ≤ (2 * m * t hi.choose : ℝ)
          · simp [sFacC, sFactor, hi, hg0, hl']
          · simp [sFacC, sFactor, hi, hl']
        · simp [sFacC, sFactor, hi]
      · intro C _ hne
        have hnot : g ∉ C.val := fun hg =>
          hne (Subtype.ext ((mem_conjComponent_iff_eq F C.property g).mp hg).symm)
        dsimp only [sFacC]
        split_ifs with hi hmem
        · exact absurd hmem.1 hnot
        · rfl
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have htri_M2_dec : LevelTri M2 (Sum.elim (fun q : SrcI => blk2 (Sum.inl q)) (fun p : SnkPktI => blk2 (Sum.inr p)))
        midBlk
        (Matrix.fromBlocks (Matrix.blockDiagonal' fun C => (stdRows (Sum.map Subtype.val Subtype.val) : Matrix (inActC C) _ E))
          0 0 (stdRows Subtype.val))
        E_mid ((∏ C : CompType F, sgn_C C * sFacC C) * 1) :=
      LevelTri.congrDec rfl rfl rfl rfl rfl rfl htri_M2_raw
    have htri_M2 : LevelTri M2 blk2 midBlk
        (stdRows (Sum.map Subtype.val Subtype.val) : Matrix inAct (SrcI ⊕ SnkPktI) E)
        E_mid ((∏ C : CompType F, sgn_C C) * sFactor) :=
      (htri_M2_dec.reindexAct eIn2 (Equiv.refl _)).congr rfl
        (by funext c; rcases c with q | p <;> rfl)
        rfl
        (by
          have heIn2_inl_k : ∀ C k hx,
              eIn2.symm (Sum.inl ⟨⟨C, Sum.inl k⟩, hx⟩) = Sum.inl ⟨C, Sum.inl ⟨k, hx⟩⟩ := fun _ _ _ => rfl
          have heIn2_inl_ix : ∀ C ix hx,
              eIn2.symm (Sum.inl ⟨⟨C, Sum.inr ix⟩, hx⟩) = Sum.inl ⟨C, Sum.inr ⟨ix, hx⟩⟩ := fun _ _ _ => rfl
          have heIn2_inr : ∀ p, eIn2.symm (Sum.inr p) = Sum.inr p := fun _ => rfl
          ext p col
          rcases p with ⟨⟨C, k | ix⟩, hx⟩ | ⟨p, hp⟩ <;> rcases col with ⟨C', k' | ix'⟩ | col
          · simp only [Matrix.submatrix_apply, id_eq, heIn2_inl_k, Matrix.fromBlocks_apply₁₁,
              Matrix.blockDiagonal'_apply, stdRows, Matrix.of_apply, Sum.map_inl]
            by_cases hC : C = C'
            · subst hC
              by_cases hk : k = k'
              · subst hk; simp
              · simp [hk]; rintro ⟨⟩; exact hk rfl
            · simp [hC]; rintro ⟨⟩; exact hC rfl
          · simp only [Matrix.submatrix_apply, id_eq, heIn2_inl_k, Matrix.fromBlocks_apply₁₁,
              Matrix.blockDiagonal'_apply, stdRows, Matrix.of_apply, Sum.map_inl]
            by_cases hC : C = C'
            · subst hC; simp; rintro ⟨⟩
            · simp [hC]; rintro ⟨⟩
          · simp [Matrix.submatrix_apply, heIn2_inl_k, stdRows]
          · simp only [Matrix.submatrix_apply, id_eq, heIn2_inl_ix, Matrix.fromBlocks_apply₁₁,
              Matrix.blockDiagonal'_apply, stdRows, Matrix.of_apply, Sum.map_inr]
            by_cases hC : C = C'
            · subst hC; simp; rintro ⟨⟩
            · simp [hC]; rintro ⟨⟩
          · simp only [Matrix.submatrix_apply, id_eq, heIn2_inl_ix, Matrix.fromBlocks_apply₁₁,
              Matrix.blockDiagonal'_apply, stdRows, Matrix.of_apply, Sum.map_inr]
            by_cases hC : C = C'
            · subst hC
              by_cases hix : ix = ix'
              · subst hix; simp
              · simp [hix]; rintro ⟨⟩; exact hix rfl
            · simp [hC]; rintro ⟨⟩; exact hC rfl
          · simp [Matrix.submatrix_apply, heIn2_inl_ix, stdRows]
          · simp [Matrix.submatrix_apply, heIn2_inr, stdRows]
          · simp [Matrix.submatrix_apply, heIn2_inr, stdRows]
          · by_cases hpc : p = col <;> simp [Matrix.submatrix_apply, heIn2_inr, stdRows, hpc])
        (by ext m col; rfl)
        hdet_M2
    -- 2. Stage 3 fiber triangularizations over `α₂`
    choose d_snk hd_snk_pm htri_snk using fun q => hM_snk_tri q g u l
    let outAct3_raw : Unit ⊕ SnkI → Type
      | Sum.inl () => {_p : MergeKerI // l ≤ (0 : ℝ)} ⊕ outSym
      | Sum.inr q => {r : Fin (1 + nR_snk q) // l ≤ Fin.append ![0] (rOut_snk q) r g u}
    let _ : ∀ x, Fintype (outAct3_raw x) := fun x => match x with
      | Sum.inl () => inferInstanceAs (Fintype ({_p : MergeKerI // l ≤ (0 : ℝ)} ⊕ outSym))
      | Sum.inr q => inferInstanceAs (Fintype {r : Fin (1 + nR_snk q) // l ≤ Fin.append ![0] (rOut_snk q) r g u})
    let _ : ∀ x, DecidableEq (outAct3_raw x) := fun x => match x with
      | Sum.inl () => inferInstanceAs (DecidableEq ({_p : MergeKerI // l ≤ (0 : ℝ)} ⊕ outSym))
      | Sum.inr q => inferInstanceAs (DecidableEq {r : Fin (1 + nR_snk q) // l ≤ Fin.append ![0] (rOut_snk q) r g u})
    let outBlk3_raw : ∀ x : Unit ⊕ SnkI, outAct3_raw x → ℕ
      | Sum.inl () => Sum.elim (fun p => p.1.1.val * (2 * m + 1) + p.1.2.val)
          (fun _ => (nC - 1) * (2 * m + 1))
      | Sum.inr _ => fun r => r.1.val
    let E_out3_raw : ∀ x : Unit ⊕ SnkI, Matrix (outAct3_raw x) (J3_raw x) E
      | Sum.inl () => Matrix.fromBlocks (stdRows Subtype.val) 0 0 leadRaw
      | Sum.inr _ => stdRows Subtype.val
    let d3_raw : Unit ⊕ SnkI → E
      | Sum.inl () => 1
      | Sum.inr q => d_snk q
    have hd3_pm : ∀ a : α₂, d3_raw (eBlk2 a) = 1 ∨ d3_raw (eBlk2 a) = -1 := fun a => by
      cases hx : eBlk2 a with
      | inl u => cases u; exact Or.inl rfl
      | inr q => exact hd_snk_pm q
    have hfib3 : ∀ a₂ : α₂,
        LevelTri (M3 a₂) (blk3_raw (eBlk2 a₂)) (outBlk3_raw (eBlk2 a₂))
          (Matrix.of fun (m : {m : midAct // midBlk m = a₂}) (c : {c : SrcI ⊕ SnkPktI // blk2 c = a₂}) =>
            E_mid m.1 c.1)
          (E_out3_raw (eBlk2 a₂)) (d3_raw (eBlk2 a₂)) := by
      suffices h : ∀ (x : Unit ⊕ SnkI) (a₂ : α₂) (hx : eBlk2 a₂ = x),
          LevelTri ((M3_raw x).reindex ((eFib2 a₂).trans (Equiv.cast (congrArg In3_raw hx))).symm (Equiv.refl _))
            (blk3_raw x) (outBlk3_raw x)
            (Matrix.of fun (m : {m : midAct // midBlk m = a₂}) (c : {c : SrcI ⊕ SnkPktI // blk2 c = a₂}) =>
              E_mid m.1 c.1)
            (E_out3_raw x) (d3_raw x) by
        intro a₂
        exact (h (eBlk2 a₂) a₂ rfl).congr (by ext i j; rfl) rfl rfl rfl rfl rfl
      intro x a₂ hx
      let eFib2_x : {c : SrcI ⊕ SnkPktI // blk2 c = a₂} ≃ In3_raw x :=
        (eFib2 a₂).trans (Equiv.cast (congrArg In3_raw hx))
      have hfib_apply : ∀ (c : {c : SrcI ⊕ SnkPktI // blk2 c = a₂}),
          eFib2_x c = fib2Equiv x ⟨c.1, by rw [← hblk2_eq, c.2, hx]⟩ := by
        cases hx; intro c; rfl
      cases x with
      | inl u =>
        cases u
        have ha : a₂ = eBlk2.symm (Sum.inl ()) := eBlk2.injective (by rw [hx, eBlk2.apply_symm_apply])
        have hbase := raw_merge_levelTri P t a cls eC S_cls g u l hl_pos
        have hre := hbase.reindex eFib2_x.symm (Equiv.refl _)
        let inSymMerge := {p : Fin nC × Fin (2 * m + 1) //
          l ≤ if g ∈ (eC p.1).val then symTargetProfile F P t a m p.2 g u else 0}
        let eMidInl : inSymMerge ≃ {m : midAct // midBlk m = a₂} :=
          { toFun := fun p => ⟨Sum.inl ⟨eC p.1.1, Sum.inl ⟨p.1.2, p.2⟩⟩, by
              dsimp only [midBlk]; exact ha.symm⟩
            invFun := fun ⟨m, hm⟩ => match m, hm with
              | Sum.inl ⟨C, Sum.inl k⟩, _ => ⟨(eC.symm C, k.1), by simpa [eC.apply_symm_apply] using k.2⟩
              | Sum.inl ⟨C, Sum.inr ix⟩, hm =>
                False.elim (by
                  have h1 : eBlk2 (midBlk (Sum.inl ⟨C, Sum.inr ix⟩)) = eBlk2 a₂ := congrArg eBlk2 hm
                  simp only [hx, midBlk, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply] at h1
                  exact nomatch h1)
              | Sum.inr p, hm =>
                False.elim (by
                  have h1 : eBlk2 (midBlk (Sum.inr p)) = eBlk2 a₂ := congrArg eBlk2 hm
                  simp only [hx, midBlk, Sum.elim_inr, hblk2_eq, blk2Raw] at h1
                  exact nomatch h1)
            left_inv := fun p => by
              apply Subtype.ext; exact Prod.ext (eC.symm_apply_apply p.1.1) rfl
            right_inv := fun ⟨m, hm⟩ => by
              rcases m with ⟨C, k | ix⟩ | p
              · apply Subtype.ext; dsimp only; congr 1
                refine Sigma.ext (eC.apply_symm_apply C) ?_
                have haux : ∀ (C' : CompType F) (_hC : C' = C)
                    (hk' : l ≤ if g ∈ C'.val then symTargetProfile F P t a m k.1 g u else 0),
                    (Sum.inl ⟨k.1, hk'⟩ : outSymC C' ⊕ outAuxC C') ≍
                      (Sum.inl k : outSymC C ⊕ outAuxC C) := by
                  rintro _ rfl _; rfl
                exact haux _ (eC.apply_symm_apply C) _
              · exfalso
                have h1 : eBlk2 (midBlk (Sum.inl ⟨C, Sum.inr ix⟩)) = eBlk2 a₂ := congrArg eBlk2 hm
                simp only [hx, midBlk, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply] at h1
                exact nomatch h1
              · exfalso
                have h1 : eBlk2 (midBlk (Sum.inr p)) = eBlk2 a₂ := congrArg eBlk2 hm
                simp only [hx, midBlk, Sum.elim_inr, hblk2_eq, blk2Raw] at h1
                exact nomatch h1 }
        refine (hre.reindexAct eMidInl (Equiv.refl _)).congr rfl rfl rfl ?_ ?_ rfl
        · ext m c
          rcases m with ⟨m, hm⟩
          rcases c with ⟨c, hc⟩
          have hc' : blk2Raw c = Sum.inl () := by rw [← hblk2_eq, hc, hx]
          rcases c with ⟨C', k' | ix'⟩ | p'
          · rcases m with ⟨C, k | ix⟩ | p
            · have hfib_val : eFib2_x ⟨Sum.inl ⟨C', Sum.inl k'⟩, hc⟩ = (eC.symm C', k') :=
                hfib_apply ⟨Sum.inl ⟨C', Sum.inl k'⟩, hc⟩
              simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_symm, Matrix.of_apply, E_mid,
                eMidInl, Equiv.coe_fn_symm_mk, hfib_val, Matrix.fromBlocks_apply₁₁,
                Matrix.blockDiagonal'_apply]
              by_cases hC : C = C'
              · subst hC
                by_cases hi : ∃ i, Inside P u i <;>
                  simp [leadSymC, hi]
              · have hne : eC.symm C ≠ eC.symm C' := fun h => hC (eC.symm.injective h)
                simp [hC, hne]
            · exfalso
              have h1 : eBlk2 (midBlk (Sum.inl ⟨C, Sum.inr ix⟩)) = eBlk2 a₂ := congrArg eBlk2 hm
              simp only [hx, midBlk, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply] at h1
              exact nomatch h1
            · exfalso
              have h1 : eBlk2 (midBlk (Sum.inr p)) = eBlk2 a₂ := congrArg eBlk2 hm
              simp only [hx, midBlk, Sum.elim_inr, hblk2_eq, blk2Raw] at h1
              exact nomatch h1
          · exact nomatch hc'
          · exact nomatch hc'
        · ext q col
          rcases q with p | k <;> rcases col with p' | col
          · exact False.elim (hl_pos.not_ge p.2)
          · exact False.elim (hl_pos.not_ge p.2)
          · simp [E_out3_raw]
          · by_cases hi : ∃ i, Inside P u i <;> simp [E_out3_raw, leadRaw, hi]
      | inr q =>
        have ha : a₂ = eBlk2.symm (Sum.inr q) := eBlk2.injective (by rw [hx, eBlk2.apply_symm_apply])
        have hbase := htri_snk q
        have hre := hbase.reindex eFib2_x.symm (Equiv.refl _)
        let inSnk := {_z : Unit // l ≤ snkTarget P t a b cls q g u} ⊕
          {p : Fin (nP_snk q) // l ≤ pIn_snk q p g u}
        let eMidInr : inSnk ≃ {m : midAct // midBlk m = a₂} :=
          { toFun := fun y => match y with
              | Sum.inl ⟨(), hu⟩ => ⟨Sum.inl ⟨q.1, Sum.inr ⟨q.2, hu⟩⟩, by
                  dsimp only [midBlk]; exact ha.symm⟩
              | Sum.inr ⟨p, hp⟩ => ⟨Sum.inr ⟨⟨q, p⟩, hp⟩, by
                  dsimp only [midBlk, blk2, blk2Raw]; exact ha.symm⟩
            invFun := fun ⟨m, hm⟩ => match m, hm with
              | Sum.inl ⟨C, Sum.inl k⟩, hm =>
                False.elim (by
                  have h1 : eBlk2 (midBlk (Sum.inl ⟨C, Sum.inl k⟩)) = eBlk2 a₂ := congrArg eBlk2 hm
                  simp only [hx, midBlk, Sum.elim_inl, Equiv.apply_symm_apply] at h1
                  exact nomatch h1)
              | Sum.inl ⟨C, Sum.inr ix⟩, hm =>
                have hq : (⟨C, ix.1⟩ : SnkI) = q := by
                  have h1 : eBlk2 (midBlk (Sum.inl ⟨C, Sum.inr ix⟩)) = eBlk2 a₂ := congrArg eBlk2 hm
                  simp only [hx, midBlk, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply] at h1
                  exact Sum.inr.inj h1
                Sum.inl ⟨(), by
                  have hix := ix.2
                  change l ≤ snkTarget P t a b cls ⟨C, ix.1⟩ g u at hix
                  rwa [hq] at hix⟩
              | Sum.inr ⟨⟨q', p⟩, hp⟩, hm =>
                have hq : q' = q := by
                  have h1 : eBlk2 (midBlk (Sum.inr ⟨⟨q', p⟩, hp⟩)) = eBlk2 a₂ := congrArg eBlk2 hm
                  simp only [hx, midBlk, Sum.elim_inr, hblk2_eq, blk2Raw] at h1
                  exact Sum.inr.inj h1
                Sum.inr ⟨cast (congrArg (fun r => Fin (nP_snk r)) hq) p, by
                  subst hq; exact hp⟩
            left_inv := fun y => by
              rcases y with ⟨⟨⟩, hu⟩ | ⟨p, hp⟩
              · rfl
              · rfl
            right_inv := fun ⟨m, hm⟩ => by
              rcases m with ⟨C, k | ⟨ix, hix⟩⟩ | ⟨⟨q', p⟩, hp⟩
              · exfalso
                have h1 : eBlk2 (midBlk (Sum.inl ⟨C, Sum.inl k⟩)) = eBlk2 a₂ := congrArg eBlk2 hm
                simp only [hx, midBlk, Sum.elim_inl, Equiv.apply_symm_apply] at h1
                exact nomatch h1
              · have hq : (⟨C, ix⟩ : SnkI) = q := by
                  have h1 : eBlk2 (midBlk (Sum.inl ⟨C, Sum.inr ⟨ix, hix⟩⟩)) = eBlk2 a₂ := congrArg eBlk2 hm
                  simp only [hx, midBlk, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply] at h1
                  exact Sum.inr.inj h1
                apply Subtype.ext
                rcases q with ⟨Cq, ixq⟩
                cases hq
                rfl
              · have hq : q' = q := by
                  have h1 : eBlk2 (midBlk (Sum.inr ⟨⟨q', p⟩, hp⟩)) = eBlk2 a₂ := congrArg eBlk2 hm
                  simp only [hx, midBlk, Sum.elim_inr, hblk2_eq, blk2Raw] at h1
                  exact Sum.inr.inj h1
                apply Subtype.ext
                subst hq
                rfl }
        refine (hre.reindexAct eMidInr (Equiv.refl _)).congr rfl rfl rfl ?_ rfl rfl
        · ext m c
          rcases m with ⟨m, hm⟩
          rcases c with ⟨c, hc⟩
          have hc' : blk2Raw c = Sum.inr q := by rw [← hblk2_eq, hc, hx]
          have h1 : eBlk2 (midBlk m) = Sum.inr q := by rw [hm, hx]
          rcases m with ⟨C, k | ⟨ix, hix⟩⟩ | ⟨⟨q', p⟩, hp⟩
          · simp only [midBlk, Sum.elim_inl, Equiv.apply_symm_apply] at h1; exact nomatch h1
          · simp only [midBlk, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply] at h1
            have hq : (⟨C, ix⟩ : SnkI) = q := Sum.inr.inj h1
            rcases q with ⟨Cq, ixq⟩; cases hq
            rcases c with ⟨C', k' | ix'⟩ | ⟨q'', p''⟩
            · exact nomatch hc'
            · have hq' : (⟨C', ix'⟩ : SnkI) = ⟨C, ix⟩ := Sum.inr.inj hc'
              cases hq'
              have hfib : eFib2_x ⟨Sum.inl ⟨C, Sum.inr ix⟩, hc⟩ = Sum.inl () :=
                hfib_apply ⟨Sum.inl ⟨C, Sum.inr ix⟩, hc⟩
              simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_symm, Matrix.of_apply, E_mid,
                eMidInr, Equiv.coe_fn_symm_mk, hfib, stdRows, Sum.map_inl,
                Matrix.fromBlocks_apply₁₁, Matrix.blockDiagonal'_apply, ↓reduceDIte, cast_eq,
                Matrix.fromBlocks_apply₂₂]
            · have hq'' : q'' = ⟨C, ix⟩ := Sum.inr.inj hc'
              subst hq''
              have hfib : eFib2_x ⟨Sum.inr ⟨⟨C, ix⟩, p''⟩, hc⟩ = Sum.inr p'' :=
                hfib_apply ⟨Sum.inr ⟨⟨C, ix⟩, p''⟩, hc⟩
              simp [Matrix.submatrix_apply, Equiv.symm_symm, E_mid, eMidInr, hfib, stdRows]
          · simp only [midBlk, Sum.elim_inr, hblk2_eq, blk2Raw] at h1
            have hq : q' = q := Sum.inr.inj h1
            subst hq
            rcases c with ⟨C', k' | ix'⟩ | ⟨q'', p''⟩
            · exact nomatch hc'
            · have hq' : (⟨C', ix'⟩ : SnkI) = q' := Sum.inr.inj hc'
              rcases q' with ⟨Cq, ixq⟩; cases hq'
              have hfib : eFib2_x ⟨Sum.inl ⟨C', Sum.inr ix'⟩, hc⟩ = Sum.inl () :=
                hfib_apply ⟨Sum.inl ⟨C', Sum.inr ix'⟩, hc⟩
              simp [Matrix.submatrix_apply, Equiv.symm_symm, E_mid, eMidInr, hfib, stdRows]
            · have hq'' : q'' = q' := Sum.inr.inj hc'
              subst hq''
              have hfib : eFib2_x ⟨Sum.inr ⟨q'', p''⟩, hc⟩ = Sum.inr p'' :=
                hfib_apply ⟨Sum.inr ⟨q'', p''⟩, hc⟩
              by_cases hpp : p = p''
              · subst hpp
                simp [Matrix.submatrix_apply, Equiv.symm_symm, E_mid, eMidInr, hfib, stdRows]
              · simp [Matrix.submatrix_apply, Equiv.symm_symm, E_mid, eMidInr, hfib, stdRows, hpp]
                rintro ⟨⟩; exact hpp rfl
    -- 3. Apply `LevelTri.blockRefine` and reindex columns by `eOut23`
    have htri_23_raw := LevelTri.blockRefine htri_M2 M3 (fun a₂ => blk3_raw (eBlk2 a₂))
      (fun a₂ => outBlk3_raw (eBlk2 a₂)) (fun a₂ => E_out3_raw (eBlk2 a₂))
      (fun a₂ => d3_raw (eBlk2 a₂)) hfib3
    -- Reindex active output rows `((a₂ : α₂) × outAct3_raw (eBlk2 a₂)) ≃ outSym ⊕ outRes`
    let eOutAct3_x : ((x : Unit ⊕ SnkI) × outAct3_raw x) ≃ outSym ⊕ outRes :=
      { toFun := fun ⟨x, j⟩ => match x, j with
          | Sum.inl (), Sum.inl ⟨p, hp⟩ => Sum.inr ⟨Sum.inl p, hp⟩
          | Sum.inl (), Sum.inr k => Sum.inl k
          | Sum.inr q, ⟨r, hr⟩ => Sum.inr ⟨Sum.inr ⟨q, r⟩, hr⟩
        invFun := fun y => match y with
          | Sum.inl k => ⟨Sum.inl (), Sum.inr k⟩
          | Sum.inr ⟨Sum.inl p, hp⟩ => ⟨Sum.inl (), Sum.inl ⟨p, hp⟩⟩
          | Sum.inr ⟨Sum.inr ⟨q, r⟩, hr⟩ => ⟨Sum.inr q, ⟨r, hr⟩⟩
        left_inv := fun ⟨x, j⟩ => by
          rcases x with ⟨⟩ | q
          · rcases j with ⟨p, hp⟩ | k <;> rfl
          · rcases j with ⟨r, hr⟩; rfl
        right_inv := fun y => by
          rcases y with k | ⟨p | ⟨q, r⟩, h⟩ <;> rfl }
    let eOutAct23 : ((a₂ : α₂) × outAct3_raw (eBlk2 a₂)) ≃ outSym ⊕ outRes :=
      (sigmaReindex eBlk2 outAct3_raw).trans eOutAct3_x
    have hsgn_pm : ((∏ a₂ : α₂, d3_raw (eBlk2 a₂)) * (∏ C : CompType F, sgn_C C)) = 1 ∨
        ((∏ a₂ : α₂, d3_raw (eBlk2 a₂)) * (∏ C : CompType F, sgn_C C)) = -1 := by
      have h1 := prod_pm_one Finset.univ (fun a₂ : α₂ => d3_raw (eBlk2 a₂)) (fun a₂ _ => hd3_pm a₂)
      have h2 := prod_pm_one Finset.univ sgn_C (fun C _ => hsgn_C_pm C)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
    refine ⟨(∏ a₂ : α₂, d3_raw (eBlk2 a₂)) * (∏ C : CompType F, sgn_C C), hsgn_pm, ?_⟩
    have hre := (htri_23_raw.reindex (Equiv.refl _) eOut23).reindexAct (Equiv.refl _) eOutAct23
    refine hre.congr rfl ?_ ?_ (by ext p col; rfl) ?_ (by ring)
    · funext y
      rcases y with k | (p | ⟨q, r⟩)
      · change toLex (((sigmaReindex eBlk2 J3_raw).symm ⟨Sum.inl (), Sum.inr k⟩).1,
          blk3_raw (eBlk2 ((sigmaReindex eBlk2 J3_raw).symm ⟨Sum.inl (), Sum.inr k⟩).1)
            ((sigmaReindex eBlk2 J3_raw).symm ⟨Sum.inl (), Sum.inr k⟩).2) = _
        rw [sigmaReindex_symm_apply eBlk2 J3_raw blk3_raw]; rfl
      · change toLex (((sigmaReindex eBlk2 J3_raw).symm ⟨Sum.inl (), Sum.inl p⟩).1,
          blk3_raw (eBlk2 ((sigmaReindex eBlk2 J3_raw).symm ⟨Sum.inl (), Sum.inl p⟩).1)
            ((sigmaReindex eBlk2 J3_raw).symm ⟨Sum.inl (), Sum.inl p⟩).2) = _
        rw [sigmaReindex_symm_apply eBlk2 J3_raw blk3_raw]; rfl
      · change toLex (((sigmaReindex eBlk2 J3_raw).symm ⟨Sum.inr q, r⟩).1,
          blk3_raw (eBlk2 ((sigmaReindex eBlk2 J3_raw).symm ⟨Sum.inr q, r⟩).1)
            ((sigmaReindex eBlk2 J3_raw).symm ⟨Sum.inr q, r⟩).2) = _
        rw [sigmaReindex_symm_apply eBlk2 J3_raw blk3_raw]; rfl
    · funext y
      rcases y with k | ⟨p | ⟨q, r⟩, h⟩
      · change toLex (((sigmaReindex eBlk2 outAct3_raw).symm ⟨Sum.inl (), Sum.inr k⟩).1,
          outBlk3_raw (eBlk2 ((sigmaReindex eBlk2 outAct3_raw).symm ⟨Sum.inl (), Sum.inr k⟩).1)
            ((sigmaReindex eBlk2 outAct3_raw).symm ⟨Sum.inl (), Sum.inr k⟩).2) = _
        rw [sigmaReindex_symm_apply eBlk2 outAct3_raw outBlk3_raw]; rfl
      · change toLex (((sigmaReindex eBlk2 outAct3_raw).symm ⟨Sum.inl (), Sum.inl ⟨p, h⟩⟩).1,
          outBlk3_raw (eBlk2 ((sigmaReindex eBlk2 outAct3_raw).symm ⟨Sum.inl (), Sum.inl ⟨p, h⟩⟩).1)
            ((sigmaReindex eBlk2 outAct3_raw).symm ⟨Sum.inl (), Sum.inl ⟨p, h⟩⟩).2) = _
        rw [sigmaReindex_symm_apply eBlk2 outAct3_raw outBlk3_raw]; rfl
      · change toLex (((sigmaReindex eBlk2 outAct3_raw).symm ⟨Sum.inr q, ⟨r, h⟩⟩).1,
          outBlk3_raw (eBlk2 ((sigmaReindex eBlk2 outAct3_raw).symm ⟨Sum.inr q, ⟨r, h⟩⟩).1)
            ((sigmaReindex eBlk2 outAct3_raw).symm ⟨Sum.inr q, ⟨r, h⟩⟩).2) = _
        rw [sigmaReindex_symm_apply eBlk2 outAct3_raw outBlk3_raw]; rfl
    · ext j col
      rcases j with k | ⟨p | ⟨q, r⟩, h⟩ <;> rcases col with k' | (p' | ⟨q', r'⟩)
      · simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, eOutAct23, eOut23,
          Equiv.symm_trans_apply, eOutAct3_x, eJ3, Equiv.coe_fn_symm_mk]
        exact sigmaReindex_dite_eq eBlk2 outAct3_raw J3_raw E_out3_raw (Sum.inl ()) (Sum.inr k) (Sum.inr k')
      · simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, eOutAct23, eOut23,
          Equiv.symm_trans_apply, eOutAct3_x, eJ3, Equiv.coe_fn_symm_mk]
        exact sigmaReindex_dite_eq eBlk2 outAct3_raw J3_raw E_out3_raw (Sum.inl ()) (Sum.inr k) (Sum.inl p')
      · simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, eOutAct23, eOut23,
          Equiv.symm_trans_apply, eOutAct3_x, eJ3, Equiv.coe_fn_symm_mk]
        exact sigmaReindex_dite_ne eBlk2 outAct3_raw J3_raw E_out3_raw (Sum.inl ()) (Sum.inr q')
          (by intro h'; exact nomatch h') (Sum.inr k) r'
      · exfalso; exact hl_pos.not_ge h
      · exfalso; exact hl_pos.not_ge h
      · exfalso; exact hl_pos.not_ge h
      · simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, eOutAct23, eOut23,
          Equiv.symm_trans_apply, eOutAct3_x, eJ3, Equiv.coe_fn_symm_mk]
        exact sigmaReindex_dite_ne eBlk2 outAct3_raw J3_raw E_out3_raw (Sum.inr q) (Sum.inl ())
          (by intro h'; exact nomatch h') ⟨r, h⟩ (Sum.inr k')
      · simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, eOutAct23, eOut23,
          Equiv.symm_trans_apply, eOutAct3_x, eJ3, Equiv.coe_fn_symm_mk]
        exact sigmaReindex_dite_ne eBlk2 outAct3_raw J3_raw E_out3_raw (Sum.inr q) (Sum.inl ())
          (by intro h'; exact nomatch h') ⟨r, h⟩ (Sum.inl p')
      · simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, eOutAct23, eOut23,
          Equiv.symm_trans_apply, eOutAct3_x, eJ3, Equiv.coe_fn_symm_mk]
        by_cases hq : q = q'
        · subst hq
          refine (sigmaReindex_dite_eq eBlk2 outAct3_raw J3_raw E_out3_raw (Sum.inr q) ⟨r, h⟩ r').trans ?_
          by_cases hr : r = r'
          · subst hr; simp [E_out3_raw, stdRows]
          · simp [E_out3_raw, stdRows, hr]; rintro ⟨⟩; exact hr rfl
        · refine (sigmaReindex_dite_ne eBlk2 outAct3_raw J3_raw E_out3_raw (Sum.inr q) (Sum.inr q')
            (by intro h'; exact hq (Sum.inr.inj h')) ⟨r, h⟩ r').trans ?_
          simp [stdRows]; rintro ⟨⟩; exact hq rfl

set_option maxHeartbeats 800000 in
/-- **Full Algebraic Global Flag Assembly (`exists_raw_flag_matrix`):**
Assembles the invertible raw global flag matrix
`M_raw : Matrix pres.ιP (Fin (2 * m + 1) ⊕ pres.ιH) E`
from any `SymPresentationResult F P t a b cls m J K` and unimodular transition matrices
`S_cls, S_inv : Cls → GL_{2m+1}(E)` of Euclidean operator norm `≤ 2`, with:
- uniform `m`- and `X`-independent operator norm bound
  `√(1 + |G|) * 2^(4+6K) * 4^(2 J |G| N) * 2^(4+6K)`,
- global block ordering `blockEquiv : Fin (1 + |ιH|) ≃ Option ιH`, and
- exact `LevelTri` triangularization at every `(g, u, l > 0)` with determinant `± sFactor`
  and leading symmetric rows `S_cls (cls (g, i₀))`. -/
theorem exists_raw_flag_matrix {E : Type} [Field E] {F : CyclotomicFieldData} {N m J K : ℕ}
    {Cls : Type} [DecidableEq Cls]
    {P : CorePartition N} {t a b : Fin N → ℕ} {cls : F.G × Fin N → Cls}
    (hJ : 1 ≤ J) (hab : ∀ i, a i ≤ b i)
    (pres : SymPresentationResult F P t a b cls m J K)
    (S_cls S_inv : Cls → Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E)
    (hS_mul : ∀ c, S_cls c * S_inv c = 1)
    (hS_inv_mul : ∀ c, S_inv c * S_cls c = 1)
    (hS_norm : ∀ (τ : E →+* ℂ) c, OpNormLe 1 1 ((S_cls c).map τ) 2)
    (hS_inv_norm : ∀ (τ : E →+* ℂ) c, OpNormLe 1 1 ((S_inv c).map τ) 2) :
    ∃ (M_raw : Matrix pres.ιP (Fin (2 * m + 1) ⊕ pres.ιH) E)
      (M_raw_inv : Matrix (Fin (2 * m + 1) ⊕ pres.ιH) pres.ιP E)
      (blockEquiv : Fin (1 + Fintype.card pres.ιH) ≃ Option pres.ιH),
      M_raw * M_raw_inv = 1 ∧
      M_raw_inv * M_raw = 1 ∧
      (∀ τ : E →+* ℂ, OpNormLe 1 1 (M_raw.map τ)
        (Real.sqrt (1 + (Fintype.card F.G : ℝ)) *
          (2 : ℝ) ^ (4 + 6 * K) *
          (4 : ℝ) ^ (2 * J * Fintype.card F.G * N) *
          (2 : ℝ) ^ (4 + 6 * K))) ∧
      (∀ (g : F.G) (u l : ℝ), 0 < l →
        let inAct := {p : pres.ιP // l ≤ pres.q_pkt p g u}
        let outSym := {k : Fin (2 * m + 1) // l ≤ symTargetProfile F P t a m k g u}
        let outRes := {h : pres.ιH // l ≤ pres.q_sc h g u}
        let leadRaw : Matrix outSym (Fin (2 * m + 1)) E :=
          if hi : ∃ i, Inside P u i then
            Matrix.of fun k col => S_cls (cls (g, hi.choose)) k.1 col
          else 0
        let sFactor : E :=
          if hi : ∃ i, Inside P u i then
            if l ≤ (2 * m * t hi.choose : ℝ) then
              (S_cls (cls (g, hi.choose))).det
            else 1
          else 1
        let colBlk : Fin (2 * m + 1) ⊕ pres.ιH → Fin (1 + Fintype.card pres.ιH) :=
          Sum.elim (fun _ => blockEquiv.symm none) (fun h => blockEquiv.symm (some h))
        let outBlk : outSym ⊕ outRes → Fin (1 + Fintype.card pres.ιH) :=
          Sum.elim (fun _ => blockEquiv.symm none) (fun h => blockEquiv.symm (some h.1))
        ∃ sgn : E, (sgn = 1 ∨ sgn = -1) ∧
          LevelTri M_raw colBlk outBlk
            (stdRows (Subtype.val : inAct → pres.ιP))
            (Matrix.fromBlocks leadRaw 0 0 (stdRows (Subtype.val : outRes → pres.ιH)))
            (sgn * sFactor)) := by
  let nC := (conjComponents F).card
  let eC : Fin nC ≃ CompType F :=
    (finCongr (Fintype.card_coe (conjComponents F)).symm).trans (Fintype.equivFin (CompType F)).symm
  let SrcI := SrcIdx F a cls m J
  let SnkI := SnkIdx F a cls m J
  -- Step 1: Realize every source and sink scalar plan via `raw_src_op_mat` and `raw_snk_op_mat`
  have hsrc_all : ∀ q : SrcI,
      ∃ (nP nR : ℕ) (pIn : Fin nP → ScalarRouting.Profile F.G) (rOut : Fin nR → ScalarRouting.Profile F.G)
        (M : Matrix (Fin nP) (Unit ⊕ Fin nR) E) (M_inv : Matrix (Unit ⊕ Fin nR) (Fin nP) E),
        ScalarRouting.bag pIn = pres.routes.packets (srcJobOf q) ∧
        ScalarRouting.bag rOut = pres.routes.residues (srcJobOf q) ∧
        nR ≤ 4 + 6 * K ∧
        M * M_inv = 1 ∧ M_inv * M = 1 ∧
        (∀ τ : E →+* ℂ, OpNormLe 1 1 (M.map τ) ((2 : ℝ) ^ (4 + 6 * K))) ∧
        (∀ (g : F.G) (u l : ℝ) (rBlk : Fin nR → ℤ),
          (∀ r, 0 < rBlk r) → StrictMono rBlk →
          ∃ d : E, (d = 1 ∨ d = -1) ∧
            LevelTri M (Sum.elim (fun _ => (0 : ℤ)) rBlk)
              (Sum.elim (fun _ : {_z : Unit // l ≤ srcTarget P t a b cls q g u} => (0 : ℤ))
                (fun r : {r : Fin nR // l ≤ rOut r g u} => rBlk r.1))
              (stdRows (Subtype.val : {p : Fin nP // l ≤ pIn p g u} → Fin nP))
              (stdRows (Sum.map (Subtype.val : {_z : Unit // l ≤ srcTarget P t a b cls q g u} → Unit)
                (Subtype.val : {r : Fin nR // l ≤ rOut r g u} → Fin nR)))
              d) := fun q => by
    have hplan : ScalarRouting.Plan (ScalarRouting.empty E F.G) (pres.routes.packets (srcJobOf q))
        (ScalarRouting.line E (srcTarget P t a b cls q)) (pres.routes.residues (srcJobOf q)) := by
      simpa [srcJobOf_src q, order_srcJobOf P t a b cls q] using pres.routes.routed (srcJobOf q) E
    exact raw_src_op_mat hplan (pres.hroutes_card (srcJobOf q))
  choose nP_src nR_src pIn_src rOut_src M_src M_src_inv hp_src hr_src hnR_src_le
    hM_src_mul hM_src_inv_mul hM_src_norm hM_src_tri using hsrc_all
  have hsnk_all : ∀ q : SnkI,
      ∃ (nP nR : ℕ) (pIn : Fin nP → ScalarRouting.Profile F.G) (rOut : Fin nR → ScalarRouting.Profile F.G)
        (M : Matrix (Unit ⊕ Fin nP) (Fin (1 + nR)) E) (M_inv : Matrix (Fin (1 + nR)) (Unit ⊕ Fin nP) E),
        ScalarRouting.bag pIn = pres.routes.packets (snkJobOf q) ∧
        ScalarRouting.bag rOut = pres.routes.residues (snkJobOf q) ∧
        M * M_inv = 1 ∧ M_inv * M = 1 ∧
        (∀ τ : E →+* ℂ, OpNormLe 1 1 (M.map τ) ((2 : ℝ) ^ (4 + 6 * K))) ∧
        (∀ (g : F.G) (u l : ℝ),
          ∃ d : E, (d = 1 ∨ d = -1) ∧
            LevelTri M (fun r : Fin (1 + nR) => r.val)
              (fun r : {r : Fin (1 + nR) // l ≤ Fin.append ![0] rOut r g u} => r.1.val)
              (stdRows (Sum.map (Subtype.val : {_z : Unit // l ≤ snkTarget P t a b cls q g u} → Unit)
                (Subtype.val : {p : Fin nP // l ≤ pIn p g u} → Fin nP)))
              (stdRows (Subtype.val : {r : Fin (1 + nR) // l ≤ Fin.append ![0] rOut r g u} → Fin (1 + nR)))
              d) := fun q => by
    have hplan : ScalarRouting.Plan (ScalarRouting.line E (snkTarget P t a b cls q))
        (pres.routes.packets (snkJobOf q))
        (ScalarRouting.line E 0) (pres.routes.residues (snkJobOf q)) := by
      simpa [snkJobOf_src q, order_snkJobOf P t a b cls q] using pres.routes.routed (snkJobOf q) E
    exact raw_snk_op_mat hplan (pres.hroutes_card (snkJobOf q))
  choose nP_snk nR_snk pIn_snk rOut_snk M_snk M_snk_inv hp_snk hr_snk
    hM_snk_mul hM_snk_inv_mul hM_snk_norm hM_snk_tri using hsnk_all
  -- Step 2: Assemble Stage 2+3 via `stage23_assembly`
  let SrcPktI := (q : SrcI) × Fin (nP_src q)
  let SnkPktI := (q : SnkI) × Fin (nP_snk q)
  let SrcResI := (q : SrcI) × Fin (nR_src q)
  let MergeKerI := Fin (nC - 1) × Fin (2 * m + 1)
  let SnkResI := (q : SnkI) × Fin (1 + nR_snk q)
  let Res23 := MergeKerI ⊕ SnkResI
  let α₂ := Fin (Fintype.card (Unit ⊕ SnkI))
  obtain ⟨M23, M23_inv, blkKey23, hblkKey23_inj, hM23_mul, hM23_inv_mul, hM23_norm, hM23_tri⟩ :=
    stage23_assembly (K := K) P t a b cls hJ hab eC S_cls S_inv hS_mul hS_inv_mul hS_norm hS_inv_norm
      nP_snk nR_snk pIn_snk rOut_snk M_snk M_snk_inv hM_snk_mul hM_snk_inv_mul hM_snk_norm hM_snk_tri
  -- Step 3: Build Stage 1 (`M1`) and coarse block order `α₁ ≃ Unit ⊕ SrcResI`
  let Mid1I := ((q : SrcI) × (Unit ⊕ Fin (nR_src q))) ⊕ SnkPktI
  let M1 : Matrix (SrcPktI ⊕ SnkPktI) Mid1I E :=
    Matrix.fromBlocks (Matrix.blockDiagonal' M_src) 0 0 1
  let M1_inv : Matrix Mid1I (SrcPktI ⊕ SnkPktI) E :=
    Matrix.fromBlocks (Matrix.blockDiagonal' M_src_inv) 0 0 1
  have hM1_mul : M1 * M1_inv = 1 := by
    dsimp only [M1, M1_inv]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rw [← Matrix.blockDiagonal'_mul]
    have h1 : (fun q : SrcI => M_src q * M_src_inv q) = 1 := funext hM_src_mul
    rw [h1, Matrix.blockDiagonal'_one]
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
  have hM1_inv_mul : M1_inv * M1 = 1 := by
    dsimp only [M1, M1_inv]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rw [← Matrix.blockDiagonal'_mul]
    have h1 : (fun q : SrcI => M_src_inv q * M_src q) = 1 := funext hM_src_inv_mul
    rw [h1, Matrix.blockDiagonal'_one]
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
  let eSrc : SrcI ≃ Fin (Fintype.card SrcI) := Fintype.equivFin SrcI
  let B_src : ℕ := 4 + 6 * K + 1
  let blk1Key : Unit ⊕ SrcResI → ℤ
    | Sum.inl () => 0
    | Sum.inr ⟨q, r⟩ => 1 + (((eSrc q).val * B_src + r.val : ℕ) : ℤ)
  have hblk1Key_inj : Function.Injective blk1Key := by
    rintro (⟨⟩ | ⟨q₁, r₁⟩) (⟨⟩ | ⟨q₂, r₂⟩) h
    · rfl
    · dsimp only [blk1Key] at h; omega
    · dsimp only [blk1Key] at h; omega
    · dsimp only [blk1Key] at h
      have hnat : (eSrc q₁).val * B_src + r₁.val = (eSrc q₂).val * B_src + r₂.val := by omega
      have hr1 : r₁.val < B_src := lt_of_lt_of_le r₁.isLt (Nat.le_succ_of_le (hnR_src_le q₁))
      have hr2 : r₂.val < B_src := lt_of_lt_of_le r₂.isLt (Nat.le_succ_of_le (hnR_src_le q₂))
      have hB_pos : 0 < B_src := by dsimp only [B_src]; omega
      have hq_val : (eSrc q₁).val = (eSrc q₂).val := by
        have h1 : ((eSrc q₁).val * B_src + r₁.val) / B_src = (eSrc q₁).val := by
          rw [mul_comm (eSrc q₁).val B_src, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hr1, add_zero]
        have h2 : ((eSrc q₂).val * B_src + r₂.val) / B_src = (eSrc q₂).val := by
          rw [mul_comm (eSrc q₂).val B_src, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hr2, add_zero]
        rw [← h1, ← h2, hnat]
      have hq : q₁ = q₂ := eSrc.injective (Fin.ext hq_val)
      subst hq
      have hr : r₁ = r₂ := Fin.ext (by rw [hq_val] at hnat; omega)
      subst hr; rfl
  let α₁ := Fin (Fintype.card (Unit ⊕ SrcResI))
  obtain ⟨eBlk1, heBlk1_lt⟩ := sortInjectiveToFin blk1Key hblk1Key_inj
  let blk1Raw : Mid1I → Unit ⊕ SrcResI
    | Sum.inl ⟨_, Sum.inl ()⟩ => Sum.inl ()
    | Sum.inl ⟨q, Sum.inr r⟩ => Sum.inr ⟨q, r⟩
    | Sum.inr _ => Sum.inl ()
  let blk1 : Mid1I → α₁ := fun c => eBlk1.symm (blk1Raw c)
  have hblk1_eq : ∀ c, eBlk1 (blk1 c) = blk1Raw c := fun c => eBlk1.apply_symm_apply _
  -- Step 4: Stage 1 refinement fibers over `x : Unit ⊕ SrcResI`
  let In1_raw : Unit ⊕ SrcResI → Type
    | Sum.inl () => SrcI ⊕ SnkPktI
    | Sum.inr _ => Unit
  let J1_raw : Unit ⊕ SrcResI → Type
    | Sum.inl () => Fin (2 * m + 1) ⊕ Res23
    | Sum.inr _ => Unit
  let _ : ∀ x, Fintype (In1_raw x) := fun x => match x with
    | Sum.inl () => inferInstanceAs (Fintype (SrcI ⊕ SnkPktI))
    | Sum.inr _ => inferInstanceAs (Fintype Unit)
  let _ : ∀ x, DecidableEq (In1_raw x) := fun x => match x with
    | Sum.inl () => inferInstanceAs (DecidableEq (SrcI ⊕ SnkPktI))
    | Sum.inr _ => inferInstanceAs (DecidableEq Unit)
  let _ : ∀ x, Fintype (J1_raw x) := fun x => match x with
    | Sum.inl () => inferInstanceAs (Fintype (Fin (2 * m + 1) ⊕ Res23))
    | Sum.inr _ => inferInstanceAs (Fintype Unit)
  let _ : ∀ x, DecidableEq (J1_raw x) := fun x => match x with
    | Sum.inl () => inferInstanceAs (DecidableEq (Fin (2 * m + 1) ⊕ Res23))
    | Sum.inr _ => inferInstanceAs (DecidableEq Unit)
  let fib1Equiv : ∀ x : Unit ⊕ SrcResI, {c : Mid1I // blk1Raw c = x} ≃ In1_raw x
    | Sum.inl () =>
      { toFun := fun ⟨c, hc⟩ => match c, hc with
          | Sum.inl ⟨q, Sum.inl ()⟩, _ => Sum.inl q
          | Sum.inl ⟨_, Sum.inr _⟩, hc => nomatch hc
          | Sum.inr p, _ => Sum.inr p
        invFun := fun y => match y with
          | Sum.inl q => ⟨Sum.inl ⟨q, Sum.inl ()⟩, rfl⟩
          | Sum.inr p => ⟨Sum.inr p, rfl⟩
        left_inv := fun ⟨c, hc⟩ => by
          rcases c with ⟨q, ⟨⟩ | r⟩ | p
          · rfl
          · exact nomatch hc
          · rfl
        right_inv := fun y => by rcases y with q | p <;> rfl }
    | Sum.inr sr =>
      { toFun := fun _ => ()
        invFun := fun _ => ⟨Sum.inl ⟨sr.1, Sum.inr sr.2⟩, rfl⟩
        left_inv := fun ⟨c, hc⟩ => by
          rcases c with ⟨q, ⟨⟩ | r⟩ | p
          · exact nomatch hc
          · have hsr : (⟨q, r⟩ : SrcResI) = sr := Sum.inr.inj hc
            rcases sr with ⟨qs, rs⟩; cases hsr; rfl
          · exact nomatch hc
        right_inv := fun u => by cases u; rfl }
  let eFib1 : ∀ a : α₁, {c : Mid1I // blk1 c = a} ≃ In1_raw (eBlk1 a) := fun a =>
    (Equiv.subtypeEquivRight fun c => by
      constructor
      · intro h; rw [← h, hblk1_eq]
      · intro h; exact eBlk1.injective (by rw [hblk1_eq, h])).trans (fib1Equiv (eBlk1 a))
  let M1ref_raw : ∀ x : Unit ⊕ SrcResI, Matrix (In1_raw x) (J1_raw x) E
    | Sum.inl () => M23
    | Sum.inr _ => 1
  let M1ref_raw_inv : ∀ x : Unit ⊕ SrcResI, Matrix (J1_raw x) (In1_raw x) E
    | Sum.inl () => M23_inv
    | Sum.inr _ => 1
  let J1 : α₁ → Type := fun a => J1_raw (eBlk1 a)
  let M1ref : ∀ a : α₁, Matrix {c : Mid1I // blk1 c = a} (J1 a) E := fun a =>
    (M1ref_raw (eBlk1 a)).reindex (eFib1 a).symm (Equiv.refl _)
  let M1ref_inv : ∀ a : α₁, Matrix (J1 a) {c : Mid1I // blk1 c = a} E := fun a =>
    (M1ref_raw_inv (eBlk1 a)).reindex (Equiv.refl _) (eFib1 a).symm
  have hM1ref_mul : ∀ a, M1ref a * M1ref_inv a = 1 := fun a => by
    dsimp only [M1ref, M1ref_inv]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have hm : M1ref_raw (eBlk1 a) * M1ref_raw_inv (eBlk1 a) = 1 := by
      cases hx : eBlk1 a with
      | inl u => cases u; exact hM23_mul
      | inr sr => exact Matrix.one_mul 1
    rw [hm]; ext i j; simp [Matrix.one_apply]
  have hM1ref_inv_mul : ∀ a, M1ref_inv a * M1ref a = 1 := fun a => by
    dsimp only [M1ref, M1ref_inv]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have hm : M1ref_raw_inv (eBlk1 a) * M1ref_raw (eBlk1 a) = 1 := by
      cases hx : eBlk1 a with
      | inl u => cases u; exact hM23_inv_mul
      | inr sr => exact Matrix.one_mul 1
    rw [hm]; ext i j; simp [Matrix.one_apply]
  -- Step 5: Compose `M123_raw = M1 * blockRefineMat blk1 M1ref`, reindex via `bag_pkt_eq` and `bag_res_eq`
  let eJ1 : ((x : Unit ⊕ SrcResI) × J1_raw x) ≃ Fin (2 * m + 1) ⊕ (Res23 ⊕ SrcResI) :=
    { toFun := fun ⟨x, j⟩ => match x, j with
        | Sum.inl (), Sum.inl k => Sum.inl k
        | Sum.inl (), Sum.inr r23 => Sum.inr (Sum.inl r23)
        | Sum.inr sr, () => Sum.inr (Sum.inr sr)
      invFun := fun y => match y with
        | Sum.inl k => ⟨Sum.inl (), Sum.inl k⟩
        | Sum.inr (Sum.inl r23) => ⟨Sum.inl (), Sum.inr r23⟩
        | Sum.inr (Sum.inr sr) => ⟨Sum.inr sr, ()⟩
      left_inv := fun ⟨x, j⟩ => by
        rcases x with ⟨⟩ | sr
        · rcases j with k | r23 <;> rfl
        · cases j; rfl
      right_inv := fun y => by
        rcases y with k | (r23 | sr) <;> rfl }
  let eOut123 : ((a : α₁) × J1 a) ≃ Fin (2 * m + 1) ⊕ (Res23 ⊕ SrcResI) :=
    (sigmaReindex eBlk1 J1_raw).trans eJ1
  obtain ⟨ePkt, hePkt⟩ := equivOfBagEq (bag_pkt_eq pres.routes hp_src hp_snk)
  obtain ⟨eRes0, heRes0⟩ := equivOfBagEq (bag_res_eq pres.routes hr_src hr_snk)
  let eRes : pres.ιH ≃ Res23 ⊕ SrcResI := eRes0.trans (Equiv.sumAssoc MergeKerI SnkResI SrcResI).symm
  have heRes : ∀ h : pres.ιH,
      Sum.elim (Sum.elim (fun _ : MergeKerI => (0 : ScalarRouting.Profile F.G))
          (fun p : SnkResI => Fin.append ![0] (rOut_snk p.1) p.2))
        (fun p : SrcResI => rOut_src p.1 p.2) (eRes h) = pres.q_sc h := fun h => by
    have h0 := heRes0 h
    dsimp only [eRes, Equiv.trans_apply]
    cases h0' : eRes0 h with
    | inl p => rw [h0'] at h0; exact h0
    | inr x =>
      cases x with
      | inl sr2 => rw [h0'] at h0; exact h0
      | inr sr1 => rw [h0'] at h0; exact h0
  let eCol : ((a : α₁) × J1 a) ≃ Fin (2 * m + 1) ⊕ pres.ιH :=
    eOut123.trans (Equiv.sumCongr (Equiv.refl _) eRes.symm)
  let M123_raw : Matrix (SrcPktI ⊕ SnkPktI) ((a : α₁) × J1 a) E := M1 * blockRefineMat blk1 M1ref
  let M123_raw_inv : Matrix ((a : α₁) × J1 a) (SrcPktI ⊕ SnkPktI) E :=
    blockRefineMatInv blk1 M1ref_inv * M1_inv
  let M_raw : Matrix pres.ιP (Fin (2 * m + 1) ⊕ pres.ιH) E := M123_raw.reindex ePkt.symm eCol
  let M_raw_inv : Matrix (Fin (2 * m + 1) ⊕ pres.ιH) pres.ιP E := M123_raw_inv.reindex eCol ePkt.symm
  -- Step 6: Global injective block key on `Option pres.ιH` sorted into `Fin (1 + Fintype.card pres.ιH)`
  let blk1ref_raw : ∀ x : Unit ⊕ SrcResI, J1_raw x → Lex (α₂ × ℕ)
    | Sum.inl () => Sum.elim (fun _ => blkKey23 none) (fun h => blkKey23 (some h))
    | Sum.inr _ => fun _ => blkKey23 none
  let finalKey : Option pres.ιH → Lex (α₁ × Lex (α₂ × ℕ))
    | none => toLex (eBlk1.symm (Sum.inl ()), blkKey23 none)
    | some h => match eRes h with
        | Sum.inl r23 => toLex (eBlk1.symm (Sum.inl ()), blkKey23 (some r23))
        | Sum.inr sr => toLex (eBlk1.symm (Sum.inr sr), blkKey23 none)
  have hfinalKey_inj : Function.Injective finalKey := by
    intro x y heq
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some h₂ =>
        dsimp only [finalKey] at heq
        cases hy : eRes h₂ with
        | inl r23 =>
          rw [hy] at heq
          have h2 := (Prod.mk.inj (congrArg ofLex heq)).2
          exact nomatch (hblkKey23_inj h2)
        | inr sr =>
          rw [hy] at heq
          have h1 := eBlk1.symm.injective (Prod.mk.inj (congrArg ofLex heq)).1
          exact nomatch h1
    | some h₁ =>
      cases y with
      | none =>
        dsimp only [finalKey] at heq
        cases hx : eRes h₁ with
        | inl r23 =>
          rw [hx] at heq
          have h2 := (Prod.mk.inj (congrArg ofLex heq)).2
          exact nomatch (hblkKey23_inj h2)
        | inr sr =>
          rw [hx] at heq
          have h1 := eBlk1.symm.injective (Prod.mk.inj (congrArg ofLex heq)).1
          exact nomatch h1
      | some h₂ =>
        dsimp only [finalKey] at heq
        cases hx : eRes h₁ with
        | inl r₁ =>
          rw [hx] at heq
          cases hy : eRes h₂ with
          | inl r₂ =>
            rw [hy] at heq
            have hr : r₁ = r₂ := Option.some.inj (hblkKey23_inj (Prod.mk.inj (congrArg ofLex heq)).2)
            exact congrArg some (eRes.injective (by rw [hx, hy, hr]))
          | inr sr₂ =>
            rw [hy] at heq
            have h1 := eBlk1.symm.injective (Prod.mk.inj (congrArg ofLex heq)).1
            exact nomatch h1
        | inr sr₁ =>
          rw [hx] at heq
          cases hy : eRes h₂ with
          | inl r₂ =>
            rw [hy] at heq
            have h1 := eBlk1.symm.injective (Prod.mk.inj (congrArg ofLex heq)).1
            exact nomatch h1
          | inr sr₂ =>
            rw [hy] at heq
            have hsr : sr₁ = sr₂ := Sum.inr.inj (eBlk1.symm.injective (Prod.mk.inj (congrArg ofLex heq)).1)
            exact congrArg some (eRes.injective (by rw [hx, hy, hsr]))
  obtain ⟨eBlock0, heBlock0_lt⟩ := sortInjectiveToFin finalKey hfinalKey_inj
  let hcardOpt : 1 + Fintype.card pres.ιH = Fintype.card (Option pres.ιH) := by
    rw [Fintype.card_option, add_comm]
  let blockEquiv : Fin (1 + Fintype.card pres.ιH) ≃ Option pres.ιH :=
    (finCongr hcardOpt).trans eBlock0
  have hblock_lt : ∀ a b : Fin (1 + Fintype.card pres.ιH),
      a < b ↔ finalKey (blockEquiv a) < finalKey (blockEquiv b) := fun a b => by
    simpa [blockEquiv] using heBlock0_lt (finCongr hcardOpt a) (finCongr hcardOpt b)
  refine ⟨M_raw, M_raw_inv, blockEquiv, ?_, ?_, ?_, ?_⟩
  · -- `M_raw * M_raw_inv = 1`
    dsimp only [M_raw, M_raw_inv]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have hmul : M123_raw * M123_raw_inv = 1 := by
      dsimp only [M123_raw, M123_raw_inv]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (blockRefineMat blk1 M1ref),
        blockRefineMat_mul_inv blk1 M1ref M1ref_inv hM1ref_mul, Matrix.one_mul, hM1_mul]
    rw [hmul]; ext i j; simp [Matrix.one_apply]
  · -- `M_raw_inv * M_raw = 1`
    dsimp only [M_raw, M_raw_inv]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have hmul : M123_raw_inv * M123_raw = 1 := by
      dsimp only [M123_raw, M123_raw_inv]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc M1_inv, hM1_inv_mul, Matrix.one_mul,
        blockRefineMatInv_mul blk1 M1ref M1ref_inv hM1ref_inv_mul]
    rw [hmul]; ext i j; simp [Matrix.one_apply]
  · -- Operator norm bound
    intro τ
    have h1_norm : OpNormLe 1 1 (M1.map τ) ((2 : ℝ) ^ (4 + 6 * K)) := by
      have hdiag : OpNormLe 1 1 ((Matrix.blockDiagonal' M_src).map τ) ((2 : ℝ) ^ (4 + 6 * K)) :=
        blockDiagonal'_opNormLe M_src τ (by positivity) fun q => hM_src_norm q τ
      have hone : OpNormLe (1 : Matrix SnkPktI SnkPktI ℂ) 1 ((1 : Matrix SnkPktI SnkPktI E).map τ)
          ((2 : ℝ) ^ (4 + 6 * K)) := by
        have hid : (1 : Matrix SnkPktI SnkPktI E).map τ = 1 := by ext i j; simp [Matrix.one_apply]
        rw [hid]
        exact OpNormLe.id.mono Matrix.PosSemidef.one (one_le_pow₀ (by norm_num))
      have hfb := OpNormLe.fromBlocks_diag Matrix.PosSemidef.one Matrix.PosSemidef.one hdiag hone
      have hmap : M1.map τ = Matrix.fromBlocks ((Matrix.blockDiagonal' M_src).map τ) 0 0
          ((1 : Matrix SnkPktI SnkPktI E).map τ) := by
        ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [M1, Matrix.one_apply]
      have h1_fb : Matrix.fromBlocks (1 : Matrix SrcPktI SrcPktI ℂ) 0 0 (1 : Matrix SnkPktI SnkPktI ℂ) = 1 := by
        ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
      have h1_fb_out : Matrix.fromBlocks
          (1 : Matrix ((q : SrcI) × (Unit ⊕ Fin (nR_src q))) ((q : SrcI) × (Unit ⊕ Fin (nR_src q))) ℂ) 0 0
          (1 : Matrix SnkPktI SnkPktI ℂ) = 1 := by
        ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
      rw [h1_fb, h1_fb_out, max_self] at hfb
      rwa [hmap]
    let C23 : ℝ := (4 : ℝ) ^ (2 * J * Fintype.card F.G * N) *
      (Real.sqrt (1 + (Fintype.card F.G : ℝ)) * (2 : ℝ) ^ (4 + 6 * K))
    have hC23_ge1 : (1 : ℝ) ≤ C23 := by
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (2 * J * Fintype.card F.G * N) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ Real.sqrt (1 + (Fintype.card F.G : ℝ)) :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt
          (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card F.G)]))
      have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 + 6 * K) := one_le_pow₀ (by norm_num)
      exact one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le h2 h3)
    have href_norm : OpNormLe 1 1 ((blockRefineMat blk1 M1ref).map τ) C23 := by
      refine blockRefineMat_opNormLe blk1 M1ref τ (by linarith) fun a => ?_
      have hraw : OpNormLe 1 1 ((M1ref_raw (eBlk1 a)).map τ) C23 := by
        cases hx : eBlk1 a with
        | inl u => cases u; exact hM23_norm τ
        | inr sr =>
          have hid : (1 : Matrix Unit Unit E).map τ = 1 := by ext i j; simp
          dsimp only [M1ref_raw]; rw [hid]
          exact OpNormLe.id.mono Matrix.PosSemidef.one hC23_ge1
      have hre := hraw.reindex (eFib1 a).symm (Equiv.refl _)
      have hI : (1 : Matrix (In1_raw (eBlk1 a)) (In1_raw (eBlk1 a)) ℂ).reindex (eFib1 a).symm (eFib1 a).symm = 1 := by
        ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
      have hJ' : (1 : Matrix (J1 a) (J1 a) ℂ).reindex (Equiv.refl _) (Equiv.refl _) = 1 := by
        ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
      have hm : ((M1ref_raw (eBlk1 a)).map τ).reindex (eFib1 a).symm (Equiv.refl _) = (M1ref a).map τ := by
        ext i j; rfl
      rwa [hI, hJ', hm] at hre
    have hcomp := OpNormLe.comp h1_norm href_norm
    have hmap_mul : M123_raw.map τ = M1.map τ * (blockRefineMat blk1 M1ref).map τ := by
      dsimp only [M123_raw]; rw [Matrix.map_mul]
    rw [← hmap_mul] at hcomp
    have hre := hcomp.reindex ePkt.symm eCol
    have hI : (1 : Matrix (SrcPktI ⊕ SnkPktI) (SrcPktI ⊕ SnkPktI) ℂ).reindex ePkt.symm ePkt.symm = 1 := by
      ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
    have hJ' : (1 : Matrix ((a : α₁) × J1 a) ((a : α₁) × J1 a) ℂ).reindex eCol eCol = 1 := by
      ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
    have hm : (M123_raw.map τ).reindex ePkt.symm eCol = M_raw.map τ := by ext i j; rfl
    rw [hI, hJ', hm] at hre
    exact hre.mono Matrix.PosSemidef.one (le_of_eq (by dsimp only [C23]; ring))
  · -- LevelTri at `(g, u, l > 0)`
    intro g u l hl_pos inAct outSym outRes leadRaw sFactor colBlk outBlk
    -- 1. Build `LevelTri` for `M1` with coarse blocks `blk1 : Mid1I → α₁`
    have hrBlk_spec : ∀ q : SrcI,
        ∃ d : E, (d = 1 ∨ d = -1) ∧
          LevelTri (M_src q)
            (fun x : Unit ⊕ Fin (nR_src q) => blk1 (Sum.inl ⟨q, x⟩))
            (Sum.elim (fun _ : {_z : Unit // l ≤ srcTarget P t a b cls q g u} => eBlk1.symm (Sum.inl ()))
              (fun r : {r : Fin (nR_src q) // l ≤ rOut_src q r g u} => eBlk1.symm (Sum.inr ⟨q, r.1⟩)))
            (stdRows (Subtype.val : {p : Fin (nP_src q) // l ≤ pIn_src q p g u} → Fin (nP_src q)))
            (stdRows (Sum.map (Subtype.val : {_z : Unit // l ≤ srcTarget P t a b cls q g u} → Unit)
              (Subtype.val : {r : Fin (nR_src q) // l ≤ rOut_src q r g u} → Fin (nR_src q))))
            d := fun q => by
      let rBlk : Fin (nR_src q) → ℤ := fun r => blk1Key (Sum.inr ⟨q, r⟩)
      have hr_pos : ∀ r, 0 < rBlk r := fun r => by dsimp only [rBlk, blk1Key]; omega
      have hr_mono : StrictMono rBlk := fun r₁ r₂ hlt => by
        dsimp only [rBlk, blk1Key]
        have hlt' : r₁.val < r₂.val := hlt
        omega
      obtain ⟨d, hd_pm, htri0⟩ := hM_src_tri q g u l rBlk hr_pos hr_mono
      refine ⟨d, hd_pm, htri0.refineStdBlock ?_ ?_⟩
      · intro j col hlt
        left
        rw [heBlk1_lt] at hlt
        rcases j with ⟨⟨⟩, hj⟩ | ⟨r, hr⟩ <;> rcases col with ⟨⟩ | col
        · simp [blk1, blk1Raw, blk1Key] at hlt
        · simp [blk1, blk1Raw, blk1Key, rBlk] at hlt ⊢; exact hlt
        · simp [blk1, blk1Raw, blk1Key, rBlk] at hlt ⊢; exact hlt
        · simp [blk1, blk1Raw, blk1Key, rBlk] at hlt ⊢; exact hlt
      · intro j col heq
        have h1 := congrArg (blk1Key ∘ eBlk1) heq
        rcases j with ⟨⟨⟩, hj⟩ | ⟨r, hr⟩ <;> rcases col with ⟨⟩ | col
        · simp
        · simp [blk1, blk1Raw, blk1Key, rBlk] at h1 ⊢; exact h1
        · simp [blk1, blk1Raw, blk1Key, rBlk] at h1 ⊢; exact h1
        · simp [blk1, blk1Raw, blk1Key, rBlk] at h1 ⊢; exact h1
    choose d_src hd_src_pm htri_src using hrBlk_spec
    have htri_src_par := LevelTri.ofParallel M_src
      (fun p : (q : SrcI) × (Unit ⊕ Fin (nR_src q)) => blk1 (Sum.inl p))
      (fun q => Sum.elim (fun _ : {_z : Unit // l ≤ srcTarget P t a b cls q g u} => eBlk1.symm (Sum.inl ()))
        (fun r : {r : Fin (nR_src q) // l ≤ rOut_src q r g u} => eBlk1.symm (Sum.inr ⟨q, r.1⟩)))
      (fun q => (stdRows (Subtype.val : {p : Fin (nP_src q) // l ≤ pIn_src q p g u} → Fin (nP_src q))))
      (fun q => (stdRows (Sum.map (Subtype.val : {_z : Unit // l ≤ srcTarget P t a b cls q g u} → Unit)
        (Subtype.val : {r : Fin (nR_src q) // l ≤ rOut_src q r g u} → Fin (nR_src q)))))
      d_src htri_src
    have htri_snk_id : LevelTri (1 : Matrix SnkPktI SnkPktI E)
        (fun p : SnkPktI => blk1 (Sum.inr p))
        (fun p : {p : SnkPktI // l ≤ pIn_snk p.1 p.2 g u} => blk1 (Sum.inr p.1))
        (stdRows Subtype.val) (stdRows Subtype.val) 1 :=
      LevelTri.ofId _ _ _ fun j col hlt => by
        have hne : j.1 ≠ col := fun h => by subst h; exact lt_irrefl _ hlt
        simp [stdRows, hne]
    have htri_M1_raw := LevelTri.fromBlocksDiag htri_src_par htri_snk_id
    let inAct1 := {p : SrcPktI // l ≤ pIn_src p.1 p.2 g u} ⊕ {p : SnkPktI // l ≤ pIn_snk p.1 p.2 g u}
    let eIn1 : ((q : SrcI) × {p : Fin (nP_src q) // l ≤ pIn_src q p g u}) ⊕
        {p : SnkPktI // l ≤ pIn_snk p.1 p.2 g u} ≃ inAct1 :=
      Equiv.sumCongr
        { toFun := fun ⟨q, ⟨p, hp⟩⟩ => ⟨⟨q, p⟩, hp⟩
          invFun := fun ⟨⟨q, p⟩, hp⟩ => ⟨q, ⟨p, hp⟩⟩
          left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        (Equiv.refl _)
    let midAct1 := ((q : SrcI) × ({_z : Unit // l ≤ srcTarget P t a b cls q g u} ⊕
        {r : Fin (nR_src q) // l ≤ rOut_src q r g u})) ⊕
      {p : SnkPktI // l ≤ pIn_snk p.1 p.2 g u}
    let midBlk1 : midAct1 → α₁ :=
      Sum.elim (fun p => Sum.elim (fun _ => eBlk1.symm (Sum.inl ()))
          (fun r => eBlk1.symm (Sum.inr ⟨p.1, r.1⟩)) p.2)
        (fun p => blk1 (Sum.inr p.1))
    let E_mid1 : Matrix midAct1 Mid1I E :=
      Matrix.fromBlocks
        (Matrix.blockDiagonal' fun q =>
          stdRows (Sum.map (Subtype.val : {_z : Unit // l ≤ srcTarget P t a b cls q g u} → Unit)
            (Subtype.val : {r : Fin (nR_src q) // l ≤ rOut_src q r g u} → Fin (nR_src q))))
        0 0 (stdRows Subtype.val)
    have htri_M1_dec : LevelTri M1
        (Sum.elim (fun p : (q : SrcI) × (Unit ⊕ Fin (nR_src q)) => blk1 (Sum.inl p))
          (fun p : SnkPktI => blk1 (Sum.inr p)))
        midBlk1
        (Matrix.fromBlocks
          (Matrix.blockDiagonal' fun q =>
            (stdRows (Subtype.val : {p : Fin (nP_src q) // l ≤ pIn_src q p g u} → Fin (nP_src q))))
          0 0 (stdRows Subtype.val))
        E_mid1 ((∏ q : SrcI, d_src q) * 1) :=
      LevelTri.congrDec rfl rfl rfl rfl rfl rfl htri_M1_raw
    have htri_M1 : LevelTri M1 blk1 midBlk1
        (stdRows (Sum.map Subtype.val Subtype.val) : Matrix inAct1 (SrcPktI ⊕ SnkPktI) E)
        E_mid1 (∏ q : SrcI, d_src q) :=
      (htri_M1_dec.reindexAct eIn1 (Equiv.refl _)).congr rfl
        (by funext c; rcases c with p | p <;> rfl)
        rfl
        (by
          have heIn1_inl : ∀ q p hp, eIn1.symm (Sum.inl ⟨⟨q, p⟩, hp⟩) = Sum.inl ⟨q, ⟨p, hp⟩⟩ :=
            fun _ _ _ => rfl
          have heIn1_inr : ∀ p, eIn1.symm (Sum.inr p) = Sum.inr p := fun _ => rfl
          ext p col
          rcases p with ⟨⟨q, p⟩, hp⟩ | ⟨p, hp⟩ <;> rcases col with ⟨q', p'⟩ | col
          · simp only [Matrix.submatrix_apply, id_eq, heIn1_inl, Matrix.fromBlocks_apply₁₁,
              Matrix.blockDiagonal'_apply, stdRows, Matrix.of_apply]
            by_cases hq : q = q'
            · subst hq
              by_cases hpp : p = p'
              · subst hpp; simp
              · simp [hpp]; rintro ⟨⟩; exact hpp rfl
            · simp [hq]; rintro ⟨⟩; exact hq rfl
          · simp [Matrix.submatrix_apply, heIn1_inl, stdRows]
          · simp [Matrix.submatrix_apply, heIn1_inr, stdRows]
          · by_cases hpc : p = col <;> simp [Matrix.submatrix_apply, heIn1_inr, stdRows, hpc])
        rfl (mul_one _)
    -- 2. Stage 1 refinement fibers over `α₁`
    obtain ⟨sgn23, hsgn23_pm, htri23⟩ := hM23_tri g u l hl_pos
    let outRes23 := {h : Res23 // l ≤ Sum.elim (fun _ : MergeKerI => (0 : ScalarRouting.Profile F.G))
      (fun p : SnkResI => Fin.append ![0] (rOut_snk p.1) p.2) h g u}
    let outAct1_raw : Unit ⊕ SrcResI → Type
      | Sum.inl () => outSym ⊕ outRes23
      | Sum.inr sr => {_z : Unit // l ≤ rOut_src sr.1 sr.2 g u}
    let _ : ∀ x, Fintype (outAct1_raw x) := fun x => match x with
      | Sum.inl () => inferInstanceAs (Fintype (outSym ⊕ outRes23))
      | Sum.inr sr => inferInstanceAs (Fintype {_z : Unit // l ≤ rOut_src sr.1 sr.2 g u})
    let _ : ∀ x, DecidableEq (outAct1_raw x) := fun x => match x with
      | Sum.inl () => inferInstanceAs (DecidableEq (outSym ⊕ outRes23))
      | Sum.inr sr => inferInstanceAs (DecidableEq {_z : Unit // l ≤ rOut_src sr.1 sr.2 g u})
    let outBlk1ref_raw : ∀ x : Unit ⊕ SrcResI, outAct1_raw x → Lex (α₂ × ℕ)
      | Sum.inl () => Sum.elim (fun _ => blkKey23 none) (fun h => blkKey23 (some h.1))
      | Sum.inr _ => fun _ => blkKey23 none
    let E_out1ref_raw : ∀ x : Unit ⊕ SrcResI, Matrix (outAct1_raw x) (J1_raw x) E
      | Sum.inl () => Matrix.fromBlocks leadRaw 0 0 (stdRows Subtype.val)
      | Sum.inr _ => stdRows Subtype.val
    let d1ref_raw : Unit ⊕ SrcResI → E
      | Sum.inl () => sgn23 * sFactor
      | Sum.inr _ => 1
    have hfib1 : ∀ a₁ : α₁,
        LevelTri (M1ref a₁) (blk1ref_raw (eBlk1 a₁)) (outBlk1ref_raw (eBlk1 a₁))
          (Matrix.of fun (m : {m : midAct1 // midBlk1 m = a₁}) (c : {c : Mid1I // blk1 c = a₁}) =>
            E_mid1 m.1 c.1)
          (E_out1ref_raw (eBlk1 a₁)) (d1ref_raw (eBlk1 a₁)) := by
      suffices h : ∀ (x : Unit ⊕ SrcResI) (a₁ : α₁) (hx : eBlk1 a₁ = x),
          LevelTri ((M1ref_raw x).reindex ((eFib1 a₁).trans (Equiv.cast (congrArg In1_raw hx))).symm (Equiv.refl _))
            (blk1ref_raw x) (outBlk1ref_raw x)
            (Matrix.of fun (m : {m : midAct1 // midBlk1 m = a₁}) (c : {c : Mid1I // blk1 c = a₁}) =>
              E_mid1 m.1 c.1)
            (E_out1ref_raw x) (d1ref_raw x) by
        intro a₁
        exact (h (eBlk1 a₁) a₁ rfl).congr (by ext i j; rfl) rfl rfl rfl rfl rfl
      intro x a₁ hx
      let eFib1_x : {c : Mid1I // blk1 c = a₁} ≃ In1_raw x :=
        (eFib1 a₁).trans (Equiv.cast (congrArg In1_raw hx))
      have hfib_apply : ∀ (c : {c : Mid1I // blk1 c = a₁}),
          eFib1_x c = fib1Equiv x ⟨c.1, by rw [← hblk1_eq, c.2, hx]⟩ := by
        cases hx; intro c; rfl
      cases x with
      | inl u =>
        cases u
        have ha : a₁ = eBlk1.symm (Sum.inl ()) := eBlk1.injective (by rw [hx, eBlk1.apply_symm_apply])
        have hre := htri23.reindex eFib1_x.symm (Equiv.refl _)
        let inAct23 := {q : SrcI // l ≤ srcTarget P t a b cls q g u} ⊕
          {p : SnkPktI // l ≤ pIn_snk p.1 p.2 g u}
        let eMid1Inl : inAct23 ≃ {m : midAct1 // midBlk1 m = a₁} :=
          { toFun := fun y => match y with
              | Sum.inl ⟨q, hq⟩ => ⟨Sum.inl ⟨q, Sum.inl ⟨(), hq⟩⟩, by dsimp only [midBlk1]; exact ha.symm⟩
              | Sum.inr p => ⟨Sum.inr p, by dsimp only [midBlk1, blk1, blk1Raw]; exact ha.symm⟩
            invFun := fun ⟨m, hm⟩ => match m, hm with
              | Sum.inl ⟨q, Sum.inl u'⟩, _ => Sum.inl ⟨q, u'.2⟩
              | Sum.inl ⟨q, Sum.inr r⟩, hm =>
                False.elim (by
                  have h1 : eBlk1 (midBlk1 (Sum.inl ⟨q, Sum.inr r⟩)) = eBlk1 a₁ := congrArg eBlk1 hm
                  simp only [hx, midBlk1, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply] at h1
                  exact nomatch h1)
              | Sum.inr p, _ => Sum.inr p
            left_inv := fun y => by rcases y with ⟨q, hq⟩ | p <;> rfl
            right_inv := fun ⟨m, hm⟩ => by
              rcases m with ⟨q, ⟨⟨⟩, hq⟩ | r⟩ | p
              · rfl
              · exfalso
                have h1 : eBlk1 (midBlk1 (Sum.inl ⟨q, Sum.inr r⟩)) = eBlk1 a₁ := congrArg eBlk1 hm
                simp only [hx, midBlk1, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply] at h1
                exact nomatch h1
              · rfl }
        refine (hre.reindexAct eMid1Inl (Equiv.refl _)).congr rfl rfl rfl ?_ rfl rfl
        · ext m c
          rcases m with ⟨m, hm⟩
          rcases c with ⟨c, hc⟩
          have hc' : blk1Raw c = Sum.inl () := by rw [← hblk1_eq, hc, hx]
          have h1 : eBlk1 (midBlk1 m) = Sum.inl () := by rw [hm, hx]
          rcases c with ⟨q', ⟨⟩ | r'⟩ | p'
          · have hfib : eFib1_x ⟨Sum.inl ⟨q', Sum.inl ()⟩, hc⟩ = Sum.inl q' :=
              hfib_apply ⟨Sum.inl ⟨q', Sum.inl ()⟩, hc⟩
            rcases m with ⟨q, ⟨⟨⟩, hq⟩ | r⟩ | ⟨p, hp⟩
            · by_cases hqq : q = q'
              · subst hqq
                simp [Matrix.submatrix_apply, Equiv.symm_symm, E_mid1, eMid1Inl, hfib, stdRows]
              · simp [Matrix.submatrix_apply, Equiv.symm_symm, E_mid1, eMid1Inl, hfib, stdRows,
                  Matrix.blockDiagonal'_apply, hqq]
            · simp only [midBlk1, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply] at h1; exact nomatch h1
            · simp [Matrix.submatrix_apply, Equiv.symm_symm, E_mid1, eMid1Inl, hfib, stdRows]
          · exact nomatch hc'
          · have hfib : eFib1_x ⟨Sum.inr p', hc⟩ = Sum.inr p' :=
              hfib_apply ⟨Sum.inr p', hc⟩
            rcases m with ⟨q, ⟨⟨⟩, hq⟩ | r⟩ | ⟨p, hp⟩
            · simp [Matrix.submatrix_apply, Equiv.symm_symm, E_mid1, eMid1Inl, hfib, stdRows]
            · simp only [midBlk1, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply] at h1; exact nomatch h1
            · simp [Matrix.submatrix_apply, Equiv.symm_symm, E_mid1, eMid1Inl, hfib, stdRows]
      | inr sr =>
        have ha : a₁ = eBlk1.symm (Sum.inr sr) := eBlk1.injective (by rw [hx, eBlk1.apply_symm_apply])
        have hbase : LevelTri (1 : Matrix Unit Unit E)
            (fun _ : Unit => blkKey23 none)
            (fun _ : {_z : Unit // l ≤ rOut_src sr.1 sr.2 g u} => blkKey23 none)
            (stdRows Subtype.val) (stdRows Subtype.val) 1 :=
          LevelTri.ofId _ _ _ fun _ _ hlt => absurd hlt (lt_irrefl _)
        have hre := hbase.reindex eFib1_x.symm (Equiv.refl _)
        let eMid1Inr : {_z : Unit // l ≤ rOut_src sr.1 sr.2 g u} ≃ {m : midAct1 // midBlk1 m = a₁} :=
          { toFun := fun ⟨(), hr⟩ => ⟨Sum.inl ⟨sr.1, Sum.inr ⟨sr.2, hr⟩⟩, by
              dsimp only [midBlk1]; exact ha.symm⟩
            invFun := fun ⟨m, hm⟩ => match m, hm with
              | Sum.inl ⟨q, Sum.inl k⟩, hm =>
                False.elim (by
                  have h1 : eBlk1 (midBlk1 (Sum.inl ⟨q, Sum.inl k⟩)) = eBlk1 a₁ := congrArg eBlk1 hm
                  simp only [hx, midBlk1, Sum.elim_inl, Equiv.apply_symm_apply] at h1
                  exact nomatch h1)
              | Sum.inl ⟨q, Sum.inr ⟨r, hr⟩⟩, hm =>
                have hsr : (⟨q, r⟩ : SrcResI) = sr := by
                  have h1 : eBlk1 (midBlk1 (Sum.inl ⟨q, Sum.inr ⟨r, hr⟩⟩)) = eBlk1 a₁ := congrArg eBlk1 hm
                  simp only [hx, midBlk1, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply] at h1
                  exact Sum.inr.inj h1
                ⟨(), by rcases sr with ⟨qs, rs⟩; cases hsr; exact hr⟩
              | Sum.inr p, hm =>
                False.elim (by
                  have h1 : eBlk1 (midBlk1 (Sum.inr p)) = eBlk1 a₁ := congrArg eBlk1 hm
                  simp only [hx, midBlk1, Sum.elim_inr, hblk1_eq, blk1Raw] at h1
                  exact nomatch h1)
            left_inv := fun ⟨⟨⟩, hr⟩ => rfl
            right_inv := fun ⟨m, hm⟩ => by
              rcases m with ⟨q, k | ⟨r, hr⟩⟩ | p
              · exfalso
                have h1 : eBlk1 (midBlk1 (Sum.inl ⟨q, Sum.inl k⟩)) = eBlk1 a₁ := congrArg eBlk1 hm
                simp only [hx, midBlk1, Sum.elim_inl, Equiv.apply_symm_apply] at h1
                exact nomatch h1
              · have hsr : (⟨q, r⟩ : SrcResI) = sr := by
                  have h1 : eBlk1 (midBlk1 (Sum.inl ⟨q, Sum.inr ⟨r, hr⟩⟩)) = eBlk1 a₁ := congrArg eBlk1 hm
                  simp only [hx, midBlk1, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply] at h1
                  exact Sum.inr.inj h1
                apply Subtype.ext; rcases sr with ⟨qs, rs⟩; cases hsr; rfl
              · exfalso
                have h1 : eBlk1 (midBlk1 (Sum.inr p)) = eBlk1 a₁ := congrArg eBlk1 hm
                simp only [hx, midBlk1, Sum.elim_inr, hblk1_eq, blk1Raw] at h1
                exact nomatch h1 }
        refine (hre.reindexAct eMid1Inr (Equiv.refl _)).congr rfl rfl rfl ?_ rfl rfl
        · ext m c
          rcases m with ⟨m, hm⟩
          rcases c with ⟨c, hc⟩
          have hc' : blk1Raw c = Sum.inr sr := by rw [← hblk1_eq, hc, hx]
          have h1 : eBlk1 (midBlk1 m) = Sum.inr sr := by rw [hm, hx]
          rcases c with ⟨q', ⟨⟩ | r'⟩ | p'
          · exact nomatch hc'
          · have hsr' : (⟨q', r'⟩ : SrcResI) = sr := Sum.inr.inj hc'
            rcases sr with ⟨qs, rs⟩; cases hsr'
            rcases m with ⟨q, k | ⟨r, hr⟩⟩ | p
            · simp only [midBlk1, Sum.elim_inl, Equiv.apply_symm_apply] at h1; exact nomatch h1
            · simp only [midBlk1, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply] at h1
              have hsr : (⟨q, r⟩ : SrcResI) = ⟨q', r'⟩ := Sum.inr.inj h1
              cases hsr
              have hfib : eFib1_x ⟨Sum.inl ⟨q', Sum.inr r'⟩, hc⟩ = () :=
                hfib_apply ⟨Sum.inl ⟨q', Sum.inr r'⟩, hc⟩
              simp [Matrix.submatrix_apply, Equiv.symm_symm, E_mid1, eMid1Inr, hfib, stdRows]
            · simp only [midBlk1, Sum.elim_inr, hblk1_eq, blk1Raw] at h1; exact nomatch h1
          · exact nomatch hc'
    -- 3. Apply `LevelTri.blockRefine`, reindex to `(pres.ιP, Fin (2*m+1) ⊕ pres.ιH)`, relabel to `blockEquiv`
    have htri_123 := LevelTri.blockRefine htri_M1 M1ref (fun a => blk1ref_raw (eBlk1 a))
      (fun a => outBlk1ref_raw (eBlk1 a)) (fun a => E_out1ref_raw (eBlk1 a))
      (fun a => d1ref_raw (eBlk1 a)) hfib1
    have hprod_d1ref : (∏ a : α₁, d1ref_raw (eBlk1 a)) = sgn23 * sFactor := by
      rw [Finset.prod_eq_single (eBlk1.symm (Sum.inl ()))]
      · simp [d1ref_raw]
      · intro a _ hne
        cases hx : eBlk1 a with
        | inl u => cases u; exact absurd (eBlk1.injective (by rw [hx, eBlk1.apply_symm_apply])) hne
        | inr sr => simp [d1ref_raw]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    -- Reindex input active rows `inAct1 ≃ inAct` via `ePkt`
    let eInFinalTo : inAct1 → inAct := fun y => match y with
      | Sum.inl ⟨p, hp⟩ => ⟨ePkt.symm (Sum.inl p), by
          have h := hePkt (ePkt.symm (Sum.inl p))
          rw [ePkt.apply_symm_apply] at h; simpa [← h] using hp⟩
      | Sum.inr ⟨p, hp⟩ => ⟨ePkt.symm (Sum.inr p), by
          have h := hePkt (ePkt.symm (Sum.inr p))
          rw [ePkt.apply_symm_apply] at h; simpa [← h] using hp⟩
    let eInFinalInv : ∀ (p : pres.ιP) (_hp : l ≤ pres.q_pkt p g u) (z : SrcPktI ⊕ SnkPktI),
        ePkt p = z → inAct1
      | p, hp, Sum.inl q, hpe => Sum.inl ⟨q, by have h := hePkt p; rw [hpe] at h; simpa [← h] using hp⟩
      | p, hp, Sum.inr q, hpe => Sum.inr ⟨q, by have h := hePkt p; rw [hpe] at h; simpa [← h] using hp⟩
    let eInFinal : inAct1 ≃ inAct :=
      { toFun := eInFinalTo
        invFun := fun ⟨p, hp⟩ => eInFinalInv p hp (ePkt p) rfl
        left_inv := fun y => by
          rcases y with ⟨p, hp⟩ | ⟨p, hp⟩
          · dsimp only [eInFinalTo]
            have haux : ∀ (hp' : l ≤ pres.q_pkt (ePkt.symm (Sum.inl p)) g u)
                (z : SrcPktI ⊕ SnkPktI) (hz : ePkt (ePkt.symm (Sum.inl p)) = z),
                eInFinalInv (ePkt.symm (Sum.inl p)) hp' z hz = Sum.inl ⟨p, hp⟩ := by
              intro hp' z hz
              have hq : z = Sum.inl p := hz.symm.trans (ePkt.apply_symm_apply _)
              subst hq; rfl
            exact haux _ (ePkt (ePkt.symm (Sum.inl p))) rfl
          · dsimp only [eInFinalTo]
            have haux : ∀ (hp' : l ≤ pres.q_pkt (ePkt.symm (Sum.inr p)) g u)
                (z : SrcPktI ⊕ SnkPktI) (hz : ePkt (ePkt.symm (Sum.inr p)) = z),
                eInFinalInv (ePkt.symm (Sum.inr p)) hp' z hz = Sum.inr ⟨p, hp⟩ := by
              intro hp' z hz
              have hq : z = Sum.inr p := hz.symm.trans (ePkt.apply_symm_apply _)
              subst hq; rfl
            exact haux _ (ePkt (ePkt.symm (Sum.inr p))) rfl
        right_inv := fun ⟨p, hp⟩ => by
          dsimp only
          have haux : ∀ (z : SrcPktI ⊕ SnkPktI) (hz : ePkt p = z),
              eInFinalTo (eInFinalInv p hp z hz) = ⟨p, hp⟩ := by
            rintro (q | q) hz
            · apply Subtype.ext; exact ePkt.injective (by rw [ePkt.apply_symm_apply, hz])
            · apply Subtype.ext; exact ePkt.injective (by rw [ePkt.apply_symm_apply, hz])
          exact haux (ePkt p) rfl }
    have heInFinal_symm_inl : ∀ (p : pres.ιP) (hp : l ≤ pres.q_pkt p g u) (q : SrcPktI)
        (hpe : ePkt p = Sum.inl q),
        ∃ hq, eInFinal.symm ⟨p, hp⟩ = Sum.inl ⟨q, hq⟩ := fun p hp q hpe => by
      have hq : l ≤ pIn_src q.1 q.2 g u := by
        have h := hePkt p; rw [hpe] at h; simpa [← h] using hp
      refine ⟨hq, ?_⟩
      change eInFinalInv p hp (ePkt p) rfl = Sum.inl ⟨q, hq⟩
      have haux : ∀ (z : SrcPktI ⊕ SnkPktI) (hz : ePkt p = z),
          z = Sum.inl q → eInFinalInv p hp z hz = Sum.inl ⟨q, hq⟩ := by
        rintro _ _ rfl; rfl
      exact haux (ePkt p) rfl hpe
    have heInFinal_symm_inr : ∀ (p : pres.ιP) (hp : l ≤ pres.q_pkt p g u) (q : SnkPktI)
        (hpe : ePkt p = Sum.inr q),
        ∃ hq, eInFinal.symm ⟨p, hp⟩ = Sum.inr ⟨q, hq⟩ := fun p hp q hpe => by
      have hq : l ≤ pIn_snk q.1 q.2 g u := by
        have h := hePkt p; rw [hpe] at h; simpa [← h] using hp
      refine ⟨hq, ?_⟩
      change eInFinalInv p hp (ePkt p) rfl = Sum.inr ⟨q, hq⟩
      have haux : ∀ (z : SrcPktI ⊕ SnkPktI) (hz : ePkt p = z),
          z = Sum.inr q → eInFinalInv p hp z hz = Sum.inr ⟨q, hq⟩ := by
        rintro _ _ rfl; rfl
      exact haux (ePkt p) rfl hpe
    -- Reindex output active rows `((a : α₁) × outAct1_raw (eBlk1 a)) ≃ outSym ⊕ outRes` via `eRes`
    let eOutAct1To : ((x : Unit ⊕ SrcResI) × outAct1_raw x) → outSym ⊕ outRes := fun ⟨x, j⟩ =>
      match x, j with
      | Sum.inl (), Sum.inl k => Sum.inl k
      | Sum.inl (), Sum.inr ⟨r23, hr⟩ => Sum.inr ⟨eRes.symm (Sum.inl r23), by
          have h := heRes (eRes.symm (Sum.inl r23))
          rw [eRes.apply_symm_apply] at h; simpa [← h] using hr⟩
      | Sum.inr sr, u' => Sum.inr ⟨eRes.symm (Sum.inr sr), by
          have h := heRes (eRes.symm (Sum.inr sr))
          rw [eRes.apply_symm_apply] at h; simpa [← h] using u'.2⟩
    let eOutAct1Inv : ∀ (h : pres.ιH) (_hh : l ≤ pres.q_sc h g u) (z : Res23 ⊕ SrcResI),
        eRes h = z → (x : Unit ⊕ SrcResI) × outAct1_raw x
      | h, hh, Sum.inl r23, hre =>
        ⟨Sum.inl (), Sum.inr ⟨r23, by have h0 := heRes h; rw [hre] at h0; simpa [← h0] using hh⟩⟩
      | h, hh, Sum.inr sr, hre =>
        ⟨Sum.inr sr, ⟨(), by have h0 := heRes h; rw [hre] at h0; simpa [← h0] using hh⟩⟩
    let eOutAct1_x : ((x : Unit ⊕ SrcResI) × outAct1_raw x) ≃ outSym ⊕ outRes :=
      { toFun := eOutAct1To
        invFun := fun y => match y with
          | Sum.inl k => ⟨Sum.inl (), Sum.inl k⟩
          | Sum.inr ⟨h, hh⟩ => eOutAct1Inv h hh (eRes h) rfl
        left_inv := fun ⟨x, j⟩ => by
          rcases x with ⟨⟩ | sr
          · rcases j with k | ⟨r23, hr⟩
            · rfl
            · dsimp only [eOutAct1To]
              have haux : ∀ (hh' : l ≤ pres.q_sc (eRes.symm (Sum.inl r23)) g u)
                  (z : Res23 ⊕ SrcResI) (hz : eRes (eRes.symm (Sum.inl r23)) = z),
                  eOutAct1Inv (eRes.symm (Sum.inl r23)) hh' z hz = ⟨Sum.inl (), Sum.inr ⟨r23, hr⟩⟩ := by
                intro hh' z hz
                have hq : z = Sum.inl r23 := hz.symm.trans (eRes.apply_symm_apply _)
                subst hq; rfl
              exact haux _ (eRes (eRes.symm (Sum.inl r23))) rfl
          · rcases j with ⟨⟨⟩, hr⟩
            dsimp only [eOutAct1To]
            have haux : ∀ (hh' : l ≤ pres.q_sc (eRes.symm (Sum.inr sr)) g u)
                (z : Res23 ⊕ SrcResI) (hz : eRes (eRes.symm (Sum.inr sr)) = z),
                eOutAct1Inv (eRes.symm (Sum.inr sr)) hh' z hz = ⟨Sum.inr sr, ⟨(), hr⟩⟩ := by
              intro hh' z hz
              have hq : z = Sum.inr sr := hz.symm.trans (eRes.apply_symm_apply _)
              subst hq; rfl
            exact haux _ (eRes (eRes.symm (Sum.inr sr))) rfl
        right_inv := fun y => by
          rcases y with k | ⟨h, hh⟩
          · rfl
          · dsimp only
            have haux : ∀ (z : Res23 ⊕ SrcResI) (hz : eRes h = z),
                eOutAct1To (eOutAct1Inv h hh z hz) = Sum.inr ⟨h, hh⟩ := by
              rintro (r23 | sr) hz
              · apply congrArg Sum.inr; apply Subtype.ext
                exact eRes.injective (by rw [eRes.apply_symm_apply, hz])
              · apply congrArg Sum.inr; apply Subtype.ext
                exact eRes.injective (by rw [eRes.apply_symm_apply, hz])
            exact haux (eRes h) rfl }
    have heOutAct1_symm_inl : ∀ (h : pres.ιH) (hh : l ≤ pres.q_sc h g u) (r23 : Res23)
        (hre : eRes h = Sum.inl r23),
        ∃ hr, eOutAct1_x.symm (Sum.inr ⟨h, hh⟩) = ⟨Sum.inl (), Sum.inr ⟨r23, hr⟩⟩ :=
      fun h hh r23 hre => by
        have hr : l ≤ Sum.elim (fun _ : MergeKerI => (0 : ScalarRouting.Profile F.G))
            (fun p : SnkResI => Fin.append ![0] (rOut_snk p.1) p.2) r23 g u := by
          have h0 := heRes h; rw [hre] at h0; simpa [← h0] using hh
        refine ⟨hr, ?_⟩
        change eOutAct1Inv h hh (eRes h) rfl = ⟨Sum.inl (), Sum.inr ⟨r23, hr⟩⟩
        have haux : ∀ (z : Res23 ⊕ SrcResI) (hz : eRes h = z),
            z = Sum.inl r23 → eOutAct1Inv h hh z hz = ⟨Sum.inl (), Sum.inr ⟨r23, hr⟩⟩ := by
          rintro _ _ rfl; rfl
        exact haux (eRes h) rfl hre
    have heOutAct1_symm_inr : ∀ (h : pres.ιH) (hh : l ≤ pres.q_sc h g u) (sr : SrcResI)
        (hre : eRes h = Sum.inr sr),
        ∃ hr, eOutAct1_x.symm (Sum.inr ⟨h, hh⟩) = ⟨Sum.inr sr, ⟨(), hr⟩⟩ :=
      fun h hh sr hre => by
        have hr : l ≤ rOut_src sr.1 sr.2 g u := by
          have h0 := heRes h; rw [hre] at h0; simpa [← h0] using hh
        refine ⟨hr, ?_⟩
        change eOutAct1Inv h hh (eRes h) rfl = ⟨Sum.inr sr, ⟨(), hr⟩⟩
        have haux : ∀ (z : Res23 ⊕ SrcResI) (hz : eRes h = z),
            z = Sum.inr sr → eOutAct1Inv h hh z hz = ⟨Sum.inr sr, ⟨(), hr⟩⟩ := by
          rintro _ _ rfl; rfl
        exact haux (eRes h) rfl hre
    let eOutActFinal : ((a₁ : α₁) × outAct1_raw (eBlk1 a₁)) ≃ outSym ⊕ outRes :=
      (sigmaReindex eBlk1 outAct1_raw).trans eOutAct1_x
    have hsgn_final_pm : (sgn23 * ∏ q : SrcI, d_src q) = 1 ∨ (sgn23 * ∏ q : SrcI, d_src q) = -1 := by
      have h1 := prod_pm_one Finset.univ d_src (fun q _ => hd_src_pm q)
      rcases hsgn23_pm with hs | hs <;> rcases h1 with h1 | h1 <;> rw [hs, h1] <;> norm_num
    refine ⟨sgn23 * ∏ q : SrcI, d_src q, hsgn_final_pm, ?_⟩
    have hre := (htri_123.reindex ePkt.symm eCol).reindexAct eInFinal eOutActFinal
    have heCol_symm_inl : ∀ k : Fin (2 * m + 1),
        eCol.symm (Sum.inl k) = (sigmaReindex eBlk1 J1_raw).symm ⟨Sum.inl (), Sum.inl k⟩ :=
      fun _ => rfl
    have heCol_symm_inr : ∀ h : pres.ιH,
        eCol.symm (Sum.inr h) = (sigmaReindex eBlk1 J1_raw).symm (eJ1.symm (Sum.inr (eRes h))) :=
      fun _ => rfl
    have hkey_col : ∀ col : Fin (2 * m + 1) ⊕ pres.ιH,
        (fun p : (a₁ : α₁) × J1 a₁ => toLex (p.1, blk1ref_raw (eBlk1 p.1) p.2)) (eCol.symm col) =
          finalKey (blockEquiv (colBlk col)) := fun col => by
      rcases col with k | h
      · rw [heCol_symm_inl]
        dsimp only
        rw [sigmaReindex_symm_apply eBlk1 J1_raw blk1ref_raw]
        simp only [colBlk, Sum.elim_inl, Equiv.apply_symm_apply, finalKey, blk1ref_raw]
        rfl
      · rw [heCol_symm_inr]
        simp only [colBlk, Sum.elim_inr, Equiv.apply_symm_apply, finalKey]
        cases hre_h : eRes h with
        | inl r23 =>
          have h2 : eJ1.symm (Sum.inr (Sum.inl r23)) = ⟨Sum.inl (), Sum.inr r23⟩ := rfl
          rw [h2, sigmaReindex_symm_apply eBlk1 J1_raw blk1ref_raw]; rfl
        | inr sr =>
          have h2 : eJ1.symm (Sum.inr (Sum.inr sr)) = ⟨Sum.inr sr, ()⟩ := rfl
          rw [h2, sigmaReindex_symm_apply eBlk1 J1_raw blk1ref_raw]; rfl
    have hkey_out : ∀ j : outSym ⊕ outRes,
        (fun q : (a₁ : α₁) × outAct1_raw (eBlk1 a₁) => toLex (q.1, outBlk1ref_raw (eBlk1 q.1) q.2))
          (eOutActFinal.symm j) = finalKey (blockEquiv (outBlk j)) := fun j => by
      rcases j with k | ⟨h, hh⟩
      · have h1 : eOutActFinal.symm (Sum.inl k) =
            (sigmaReindex eBlk1 outAct1_raw).symm ⟨Sum.inl (), Sum.inl k⟩ := rfl
        rw [h1]
        dsimp only
        rw [sigmaReindex_symm_apply eBlk1 outAct1_raw outBlk1ref_raw]
        simp only [outBlk, Sum.elim_inl, Equiv.apply_symm_apply, finalKey, outBlk1ref_raw]
        rfl
      · simp only [eOutActFinal, Equiv.symm_trans_apply, outBlk, Sum.elim_inr,
          Equiv.apply_symm_apply, finalKey]
        cases hre_h : eRes h with
        | inl r23 =>
          obtain ⟨hr, hsymm⟩ := heOutAct1_symm_inl h hh r23 hre_h
          rw [hsymm, sigmaReindex_symm_apply eBlk1 outAct1_raw outBlk1ref_raw]; rfl
        | inr sr =>
          obtain ⟨hr, hsymm⟩ := heOutAct1_symm_inr h hh sr hre_h
          rw [hsymm, sigmaReindex_symm_apply eBlk1 outAct1_raw outBlk1ref_raw]; rfl
    have hre' : LevelTri M_raw
        (fun col => finalKey (blockEquiv (colBlk col)))
        (fun j => finalKey (blockEquiv (outBlk j)))
        (stdRows (Subtype.val : inAct → pres.ιP))
        (Matrix.fromBlocks leadRaw 0 0 (stdRows (Subtype.val : outRes → pres.ιH)))
        ((sgn23 * ∏ q : SrcI, d_src q) * sFactor) :=
      hre.congr rfl (funext hkey_col) (funext hkey_out)
        (by
          ext ⟨p, hp⟩ col
          simp only [Matrix.submatrix_apply, id_eq, stdRows, Matrix.of_apply, Equiv.symm_symm]
          have hiff : p = col ↔ ePkt p = ePkt col := ePkt.injective.eq_iff.symm
          cases hpe : ePkt p with
          | inl q =>
            obtain ⟨hq, hsymm⟩ := heInFinal_symm_inl p hp q hpe
            rw [hsymm]
            cases hce : ePkt col with
            | inl q' => simp [hiff, hpe, hce]
            | inr q' => simp [hiff, hpe, hce]
          | inr q =>
            obtain ⟨hq, hsymm⟩ := heInFinal_symm_inr p hp q hpe
            rw [hsymm]
            cases hce : ePkt col with
            | inl q' => simp [hiff, hpe, hce]
            | inr q' => simp [hiff, hpe, hce])
        (by
          ext j col
          rcases j with k | ⟨h, hh⟩ <;> rcases col with k' | h'
          · simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, heCol_symm_inl,
              eOutActFinal, Equiv.symm_trans_apply]
            have h1 : eOutAct1_x.symm (Sum.inl k) = ⟨Sum.inl (), Sum.inl k⟩ := rfl
            rw [h1]
            exact sigmaReindex_dite_eq eBlk1 outAct1_raw J1_raw E_out1ref_raw (Sum.inl ()) (Sum.inl k) (Sum.inl k')
          · simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, heCol_symm_inr,
              eOutActFinal, Equiv.symm_trans_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
            have h1 : eOutAct1_x.symm (Sum.inl k) = ⟨Sum.inl (), Sum.inl k⟩ := rfl
            rw [h1]
            cases hre' : eRes h' with
            | inl r23 =>
              have h2 : eJ1.symm (Sum.inr (Sum.inl r23)) = ⟨Sum.inl (), Sum.inr r23⟩ := rfl
              rw [h2]
              exact sigmaReindex_dite_eq eBlk1 outAct1_raw J1_raw E_out1ref_raw (Sum.inl ()) (Sum.inl k) (Sum.inr r23)
            | inr sr =>
              have h2 : eJ1.symm (Sum.inr (Sum.inr sr)) = ⟨Sum.inr sr, ()⟩ := rfl
              rw [h2]
              exact sigmaReindex_dite_ne eBlk1 outAct1_raw J1_raw E_out1ref_raw (Sum.inl ()) (Sum.inr sr)
                (by intro h; exact nomatch h) (Sum.inl k) ()
          · simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, heCol_symm_inl,
              eOutActFinal, Equiv.symm_trans_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
            cases hre_h : eRes h with
            | inl r23 =>
              obtain ⟨hr, hsymm⟩ := heOutAct1_symm_inl h hh r23 hre_h
              rw [hsymm]
              exact sigmaReindex_dite_eq eBlk1 outAct1_raw J1_raw E_out1ref_raw (Sum.inl ()) (Sum.inr ⟨r23, hr⟩) (Sum.inl k')
            | inr sr =>
              obtain ⟨hr, hsymm⟩ := heOutAct1_symm_inr h hh sr hre_h
              rw [hsymm]
              exact sigmaReindex_dite_ne eBlk1 outAct1_raw J1_raw E_out1ref_raw (Sum.inr sr) (Sum.inl ())
                (by intro h; exact nomatch h) ⟨(), hr⟩ (Sum.inl k')
          · simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, heCol_symm_inr,
              eOutActFinal, Equiv.symm_trans_apply, Matrix.fromBlocks_apply₂₂, stdRows]
            have hiff : h = h' ↔ eRes h = eRes h' := eRes.injective.eq_iff.symm
            cases hre_h : eRes h with
            | inl r23 =>
              obtain ⟨hr, hsymm⟩ := heOutAct1_symm_inl h hh r23 hre_h
              rw [hsymm]
              cases hre_h' : eRes h' with
              | inl r23' =>
                have h2 : eJ1.symm (Sum.inr (Sum.inl r23')) = ⟨Sum.inl (), Sum.inr r23'⟩ := rfl
                rw [h2]
                refine (sigmaReindex_dite_eq eBlk1 outAct1_raw J1_raw E_out1ref_raw (Sum.inl ()) (Sum.inr ⟨r23, hr⟩) (Sum.inr r23')).trans ?_
                simp [E_out1ref_raw, stdRows, hiff, hre_h, hre_h']
              | inr sr' =>
                have h2 : eJ1.symm (Sum.inr (Sum.inr sr')) = ⟨Sum.inr sr', ()⟩ := rfl
                rw [h2]
                refine (sigmaReindex_dite_ne eBlk1 outAct1_raw J1_raw E_out1ref_raw (Sum.inl ()) (Sum.inr sr')
                  (by intro h; exact nomatch h) (Sum.inr ⟨r23, hr⟩) ()).trans ?_
                simp [hiff, hre_h, hre_h']
            | inr sr =>
              obtain ⟨hr, hsymm⟩ := heOutAct1_symm_inr h hh sr hre_h
              rw [hsymm]
              cases hre_h' : eRes h' with
              | inl r23' =>
                have h2 : eJ1.symm (Sum.inr (Sum.inl r23')) = ⟨Sum.inl (), Sum.inr r23'⟩ := rfl
                rw [h2]
                refine (sigmaReindex_dite_ne eBlk1 outAct1_raw J1_raw E_out1ref_raw (Sum.inr sr) (Sum.inl ())
                  (by intro h; exact nomatch h) ⟨(), hr⟩ (Sum.inr r23')).trans ?_
                simp [hiff, hre_h, hre_h']
              | inr sr' =>
                have h2 : eJ1.symm (Sum.inr (Sum.inr sr')) = ⟨Sum.inr sr', ()⟩ := rfl
                rw [h2]
                by_cases hsr : sr = sr'
                · subst hsr
                  refine (sigmaReindex_dite_eq eBlk1 outAct1_raw J1_raw E_out1ref_raw (Sum.inr sr) ⟨(), hr⟩ ()).trans ?_
                  simp [E_out1ref_raw, stdRows, hiff, hre_h, hre_h']
                · refine (sigmaReindex_dite_ne eBlk1 outAct1_raw J1_raw E_out1ref_raw (Sum.inr sr) (Sum.inr sr')
                    (by intro h; exact hsr (Sum.inr.inj h)) ⟨(), hr⟩ ()).trans ?_
                  simp [hiff, hre_h, hre_h', hsr])
        (by rw [hprod_d1ref]; ring)
    refine hre'.refineStdBlock ?_ ?_
    · intro j col hlt; exact Or.inl ((hblock_lt _ _).mp hlt)
    · intro j col heq; rw [heq]

end RawFlagAssembly

/-! ## Section 3 · Metric Flag Presentation Result (`exists_metric_flag_presentation`) -/

section MetricFlagPresentation

/-- Complete metric-flag presentation over a number field `E` for a given
`SymPresentationResult F P t a b cls m J K`, unimodular real metric `L_mat ∈ SL₂(ℝ)`, and
unimodular class representatives `P_cls : Cls → SL₂(E)`:
exposes the invertible frame matrix `M`, uniform admissibility in `symTotalColMetric (2*m) pres.ιH L_mat`,
exact monomial-leading `LevelTri` triangularization at every `(g, u, l > 0)`, exact piece-constant
determinant `D_piece` matching `∏_{b=1}^{B_top} detAt g u b` up to sign for all `B_top ≥ Z_max`,
step-function `D_mult`, integrated determinant bound `D_mult_int ≤ L_inf + 1`, and exact `L_inf`
height identity. -/
structure MetricFlagResult (E : Type) [Field E] [NumberField E]
    (F : CyclotomicFieldData) {N m J K : ℕ} {Cls : Type} [DecidableEq Cls]
    (P : CorePartition N) (t a b : Fin N → ℕ) (cls : F.G × Fin N → Cls)
    (pres : SymPresentationResult F P t a b cls m J K)
    (L_mat : Matrix (Fin 2) (Fin 2) ℝ)
    (P_cls : Cls → Matrix (Fin 2) (Fin 2) E) where
  M : Matrix pres.ιP (Fin (2 * m + 1) ⊕ pres.ιH) E
  M_inv : Matrix (Fin (2 * m + 1) ⊕ pres.ιH) pres.ιP E
  h_mul : M * M_inv = 1
  h_inv_mul : M_inv * M = 1
  h_opNorm : ∀ τ : E →+* ℂ,
    OpNormLe 1 (symTotalColMetric (2 * m) pres.ιH L_mat)⁻¹ (M.map τ) (Λ_unif F N J K)
  h_admissible : ∀ (τ : E →+* ℂ) (y : Fin (2 * m + 1) ⊕ pres.ιH → ℂ),
    framePacketSq τ (fun _ => Real.exp (-Real.log (Λ_unif F N J K))) M y ≤
      (star y ⬝ᵥ (symTotalColMetric (2 * m) pres.ιH L_mat) *ᵥ y).re
  blockEquiv : Fin (1 + Fintype.card pres.ιH) ≃ Option pres.ιH
  detAt : F.G → ℝ → ℝ → E
  levelTri : ∀ (g : F.G) (u l : ℝ), 0 < l →
    let inAct := {p : pres.ιP // l ≤ pres.q_pkt p g u}
    let outSym := {k : Fin (2 * m + 1) // l ≤ symTargetProfile F P t a m k g u}
    let outRes := {h : pres.ιH // l ≤ pres.q_sc h g u}
    let leadMono : Matrix outSym (Fin (2 * m + 1)) E :=
      if hi : ∃ i, Inside P u i then
        Matrix.of fun k col => symPowMat (2 * m) (P_cls (cls (g, hi.choose))) k.1 col
      else 0
    let colBlk : Fin (2 * m + 1) ⊕ pres.ιH → Fin (1 + Fintype.card pres.ιH) :=
      Sum.elim (fun _ => blockEquiv.symm none) (fun h => blockEquiv.symm (some h))
    let outBlk : outSym ⊕ outRes → Fin (1 + Fintype.card pres.ιH) :=
      Sum.elim (fun _ => blockEquiv.symm none) (fun h => blockEquiv.symm (some h.1))
    LevelTri M colBlk outBlk
      (stdRows (Subtype.val : inAct → pres.ιP))
      (Matrix.fromBlocks leadMono 0 0 (stdRows (Subtype.val : outRes → pres.ιH)))
      (detAt g u l)
  Z_max : ℕ
  D_piece : F.G → Fin N → E
  hD_piece_ne : ∀ g i, D_piece g i ≠ 0
  hdetAt_prod_piece : ∀ (B_top : ℕ), Z_max ≤ B_top → ∀ (g : F.G) (u : ℝ) (i : Fin N), Inside P u i →
    (∏ b ∈ Finset.Icc 1 B_top, detAt g u (b : ℝ)) = D_piece g i ∨
    (∏ b ∈ Finset.Icc 1 B_top, detAt g u (b : ℝ)) = -D_piece g i
  hdetAt_prod_outside : ∀ (B_top : ℕ), Z_max ≤ B_top → ∀ (g : F.G) (u : ℝ), (¬ ∃ i, Inside P u i) →
    (∏ b ∈ Finset.Icc 1 B_top, detAt g u (b : ℝ)) = 1 ∨
    (∏ b ∈ Finset.Icc 1 B_top, detAt g u (b : ℝ)) = -1
  D_mult : F.G → ℝ → ℝ
  hD_mult_def : ∀ g u, D_mult g u = ∑ i : Fin N,
    (Set.Ico (P.ℓ i) (P.r i)).indicator
      (fun _ => (∑ τ : E →+* ℂ, Real.log ‖τ (D_piece g i)‖) / (Fintype.card (E →+* ℂ) : ℝ)) u
  hD_mult_eq_prod : ∀ (B_top : ℕ), Z_max ≤ B_top → ∀ (g : F.G) (u : ℝ),
    D_mult g u =
      (∑ τ : E →+* ℂ, Real.log ‖τ (∏ b ∈ Finset.Icc 1 B_top, detAt g u (b : ℝ))‖) /
        (Fintype.card (E →+* ℂ) : ℝ)
  D_mult_int : ℝ
  hD_mult_int_eq : D_mult_int = ∑ g : F.G, ∑ i : Fin N,
    ((∑ τ : E →+* ℂ, Real.log ‖τ (D_piece g i)‖) / (Fintype.card (E →+* ℂ) : ℝ)) * pieceMass P i
  markLogNorm : Cls → ℝ
  hmarkLogNorm_def : ∀ c, markLogNorm c =
    (∑ τ : E →+* ℂ, Real.log (Real.sqrt
      (‖((P_cls c).map τ * L_mat.map Complex.ofReal) 0 0‖ ^ 2 +
       ‖((P_cls c).map τ * L_mat.map Complex.ofReal) 0 1‖ ^ 2))) /
      (Fintype.card (E →+* ℂ) : ℝ)
  markLogNormInt : ℝ
  hmarkLogNormInt_def : markLogNormInt =
    (∑ g : F.G, ∑ i : Fin N, (a i : ℝ) * markLogNorm (cls (g, i)) * pieceMass P i) /
      (Fintype.card F.G : ℝ)
  L_inf : ℝ
  hL_inf_id :
    L_inf - (Fintype.card F.G : ℝ) *
      ((2 * m : ℝ) * (R_int (fun u => (SymPresentationResult.traceStep P t u : ℂ))).re) *
      G_sym (2 * m) =
    (Fintype.card F.G : ℝ) * (dynkinIndex (2 * m) : ℝ) * markLogNormInt
  hD_mult_le : D_mult_int ≤ L_inf + 1

/-- **Main Metric Flag Presentation Theorem (`exists_metric_flag_presentation`):**
Constructs a complete `MetricFlagResult` over any number field `E` from any
`SymPresentationResult F P t a b cls m J K` (`J ≥ 1`, `a i ≤ b i`, `a i ≤ 2 * t i`),
any unimodular real metric `L_mat ∈ SL₂(ℝ)`, and any unimodular class representatives
`P_cls : Cls → SL₂(E)`. -/
theorem exists_metric_flag_presentation (E : Type) [Field E] [NumberField E]
    (F : CyclotomicFieldData) {N m J K : ℕ} {Cls : Type} [DecidableEq Cls]
    (P : CorePartition N) (t a b : Fin N → ℕ) (cls : F.G × Fin N → Cls)
    (hJ : 1 ≤ J) (hab : ∀ i, a i ≤ b i) (ha_le_2t : ∀ i, a i ≤ 2 * t i)
    (pres : SymPresentationResult F P t a b cls m J K)
    (L_mat : Matrix (Fin 2) (Fin 2) ℝ) (hL : L_mat.det = 1)
    (P_cls : Cls → Matrix (Fin 2) (Fin 2) E) (hP : ∀ c, (P_cls c).det = 1) :
    Nonempty (MetricFlagResult E F P t a b cls pres L_mat P_cls) := by
  -- Step 1: Choose approximation tolerance `ε > 0` small enough for BOTH `(1+ε)^2 ≤ 2` and `|D_mult_int - L_inf| ≤ 1`
  let C_err : ℝ := (Fintype.card F.G : ℝ) *
    ∑ i : Fin N, 3 * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) * (t i : ℝ) * pieceMass P i
  have hC_err_nn : 0 ≤ C_err := by
    refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => ?_)
    have hm := (pieceMass_pos P i).le
    positivity
  let ε : ℝ := min (1 / 4) (1 / (C_err + 1))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_quarter : ε ≤ 1 / 4 := min_le_left _ _
  have hε_le_inv : ε ≤ 1 / (C_err + 1) := min_le_right _ _
  have h1eps_le_two : 1 + ε ≤ 2 := by linarith
  have h1eps_sq_le_two : (1 + ε) * (1 + ε) ≤ 2 := by nlinarith
  -- Step 2: Construct approximate upper-triangular orthonormal bases at `P₀ = 1` and every `P_cls c`
  let Q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ := symQuotMetricMat (2 * m) L_mat
  have hQ_inv : Q * Qᴴ = (symColMetric (2 * m) L_mat)⁻¹ := (symColMetric_inv (2 * m) hL).symm
  obtain ⟨U₀, hU₀_up, hU₀_diag, hU₀_norm, hU₀_log⟩ :=
    exists_approx_upper_monomial_basis E (2 * m) L_mat hL (1 : Matrix (Fin 2) (Fin 2) E) Matrix.det_one hε_pos
  have hW₀_eq : U₀ * symPowMat (2 * m) (1 : Matrix (Fin 2) (Fin 2) E) = U₀ := by
    rw [symPowMat_one, Matrix.mul_one]
  let W₀ : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E := U₀
  have hU₀_det : W₀.det = ∏ k : Fin (2 * m + 1), U₀ k k := by
    have hup : U₀.BlockTriangular id := fun i j hji => hU₀_up i j hji
    exact Matrix.det_of_isUpperTriangular hup
  have hW₀_det_ne : W₀.det ≠ 0 := by
    rw [hU₀_det]; exact Finset.prod_ne_zero_iff.mpr fun k _ => hU₀_diag k
  have hW₀_mul : W₀ * W₀⁻¹ = 1 := Matrix.mul_nonsing_inv W₀ (isUnit_iff_ne_zero.mpr hW₀_det_ne)
  have hW₀_inv_mul : W₀⁻¹ * W₀ = 1 := Matrix.nonsing_inv_mul W₀ (isUnit_iff_ne_zero.mpr hW₀_det_ne)
  have hcls_all : ∀ c : Cls,
      ∃ U_c : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E,
        (∀ i j : Fin (2 * m + 1), j < i → U_c i j = 0) ∧
        (∀ i : Fin (2 * m + 1), U_c i i ≠ 0) ∧
        (∀ τ : E →+* ℂ,
          let W := U_c * symPowMat (2 * m) (P_cls c)
          OpNormLe 1 (Q * Qᴴ) (W.map τ) (1 + ε) ∧
          OpNormLe (Q * Qᴴ) 1 ((W.map τ)⁻¹) (1 + ε)) ∧
        (∀ (τ : E →+* ℂ) (k : Fin (2 * m + 1)),
          let r : ℝ := Real.sqrt (‖((P_cls c).map τ * L_mat.map Complex.ofReal) 0 0‖ ^ 2 +
            ‖((P_cls c).map τ * L_mat.map Complex.ofReal) 0 1‖ ^ 2)
          |- Real.log ‖τ (U_c k k)‖ - symGSLogLen (2 * m) (Real.log r) k| < ε) := fun c =>
    exists_approx_upper_monomial_basis E (2 * m) L_mat hL (P_cls c) (hP c) hε_pos
  choose U_cls hU_up hU_diag hU_norm hU_log using hcls_all
  let W_cls : Cls → Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E :=
    fun c => U_cls c * symPowMat (2 * m) (P_cls c)
  have hsym_det_ne : ∀ c : Cls, (symPowMat (2 * m) (P_cls c)).det ≠ 0 := fun c => by
    have hmul : symPowMat (2 * m) (P_cls c) * symPowMat (2 * m) (P_cls c)⁻¹ = 1 := by
      rw [← symPowMat_mul, Matrix.mul_nonsing_inv _ (by rw [hP c]; exact isUnit_one), symPowMat_one]
    intro h0
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hU_det : ∀ c : Cls, (U_cls c).det = ∏ k : Fin (2 * m + 1), U_cls c k k := fun c =>
    Matrix.det_of_isUpperTriangular (fun i j hji => hU_up c i j hji)
  have hW_det_ne : ∀ c : Cls, (W_cls c).det ≠ 0 := fun c => by
    dsimp only [W_cls]
    rw [Matrix.det_mul, hU_det c]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => hU_diag c k) (hsym_det_ne c)
  have hW_mul : ∀ c, W_cls c * (W_cls c)⁻¹ = 1 := fun c =>
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hW_det_ne c))
  have hW_inv_mul : ∀ c, (W_cls c)⁻¹ * W_cls c = 1 := fun c =>
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hW_det_ne c))
  -- Transition matrices `S_cls c = W_cls c * W₀⁻¹`, `S_inv c = W₀ * (W_cls c)⁻¹`
  let S_cls : Cls → Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E := fun c => W_cls c * W₀⁻¹
  let S_inv : Cls → Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E := fun c => W₀ * (W_cls c)⁻¹
  have hS_mul : ∀ c, S_cls c * S_inv c = 1 := fun c => by
    calc W_cls c * W₀⁻¹ * (W₀ * (W_cls c)⁻¹)
        = W_cls c * (W₀⁻¹ * W₀) * (W_cls c)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW₀_inv_mul, Matrix.mul_one, hW_mul c]
  have hS_inv_mul : ∀ c, S_inv c * S_cls c = 1 := fun c => by
    calc W₀ * (W_cls c)⁻¹ * (W_cls c * W₀⁻¹)
        = W₀ * ((W_cls c)⁻¹ * W_cls c) * W₀⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW_inv_mul c, Matrix.mul_one, hW₀_mul]
  have hmap_inv : ∀ (τ : E →+* ℂ) (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E),
      A.det ≠ 0 → (A⁻¹).map τ = (A.map τ)⁻¹ := fun τ A hdet => by
    have hmul : A.map τ * (A⁻¹).map τ = 1 := by
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)]
      ext i j; simp [Matrix.one_apply]
    have hdetτ : (A.map τ).det ≠ 0 := by
      change (τ.mapMatrix A).det ≠ 0
      rw [← RingHom.map_det τ A]
      exact (map_ne_zero_iff τ τ.injective).mpr hdet
    have hmul2 : (A.map τ)⁻¹ * (A.map τ * (A⁻¹).map τ) = (A.map τ)⁻¹ * 1 := congrArg ((A.map τ)⁻¹ * ·) hmul
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetτ),
      Matrix.one_mul, Matrix.mul_one] at hmul2
    exact hmul2
  have hS_norm : ∀ (τ : E →+* ℂ) c, OpNormLe 1 1 ((S_cls c).map τ) 2 := fun τ c => by
    have h1 := (hU_norm c τ).1
    have h2 : OpNormLe (Q * Qᴴ) 1 ((W₀.map τ)⁻¹) (1 + ε) := by
      have h0 := (hU₀_norm τ).2
      rwa [hW₀_eq] at h0
    have hcomp := OpNormLe.comp h1 h2
    have hmap : (S_cls c).map τ = (W_cls c).map τ * (W₀.map τ)⁻¹ := by
      dsimp only [S_cls]
      rw [Matrix.map_mul, hmap_inv τ W₀ hW₀_det_ne]
    rw [← hmap] at hcomp
    exact hcomp.mono Matrix.PosSemidef.one h1eps_sq_le_two
  have hS_inv_norm : ∀ (τ : E →+* ℂ) c, OpNormLe 1 1 ((S_inv c).map τ) 2 := fun τ c => by
    have h1 : OpNormLe 1 (Q * Qᴴ) (W₀.map τ) (1 + ε) := by
      have h0 := (hU₀_norm τ).1
      rwa [hW₀_eq] at h0
    have h2 := (hU_norm c τ).2
    have hcomp := OpNormLe.comp h1 h2
    have hmap : (S_inv c).map τ = W₀.map τ * ((W_cls c).map τ)⁻¹ := by
      dsimp only [S_inv]
      rw [Matrix.map_mul, hmap_inv τ (W_cls c) (hW_det_ne c)]
    rw [← hmap] at hcomp
    exact hcomp.mono Matrix.PosSemidef.one h1eps_sq_le_two
  -- Step 3: Assemble `M_raw` via `exists_raw_flag_matrix` and right-multiply by `fromBlocks W₀ 0 0 1`
  obtain ⟨M_raw, M_raw_inv, blockEquiv, hM_raw_mul, hM_raw_inv_mul, hM_raw_norm, hM_raw_tri⟩ :=
    exists_raw_flag_matrix hJ hab pres S_cls S_inv hS_mul hS_inv_mul hS_norm hS_inv_norm
  let B₀ : Matrix (Fin (2 * m + 1) ⊕ pres.ιH) (Fin (2 * m + 1) ⊕ pres.ιH) E :=
    Matrix.fromBlocks W₀ 0 0 1
  let B₀_inv : Matrix (Fin (2 * m + 1) ⊕ pres.ιH) (Fin (2 * m + 1) ⊕ pres.ιH) E :=
    Matrix.fromBlocks W₀⁻¹ 0 0 1
  have hB₀_mul : B₀ * B₀_inv = 1 := by
    dsimp only [B₀, B₀_inv]; rw [Matrix.fromBlocks_multiply]
    simp [hW₀_mul, Matrix.fromBlocks_one]
  have hB₀_inv_mul : B₀_inv * B₀ = 1 := by
    dsimp only [B₀, B₀_inv]; rw [Matrix.fromBlocks_multiply]
    simp [hW₀_inv_mul, Matrix.fromBlocks_one]
  let M : Matrix pres.ιP (Fin (2 * m + 1) ⊕ pres.ιH) E := M_raw * B₀
  let M_inv : Matrix (Fin (2 * m + 1) ⊕ pres.ιH) pres.ιP E := B₀_inv * M_raw_inv
  have hM_mul : M * M_inv = 1 := by
    calc M_raw * B₀ * (B₀_inv * M_raw_inv)
        = M_raw * (B₀ * B₀_inv) * M_raw_inv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hB₀_mul, Matrix.mul_one, hM_raw_mul]
  have hM_inv_mul : M_inv * M = 1 := by
    calc B₀_inv * M_raw_inv * (M_raw * B₀)
        = B₀_inv * (M_raw_inv * M_raw) * B₀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hM_raw_inv_mul, Matrix.mul_one, hB₀_inv_mul]
  have hM_opNorm : ∀ τ : E →+* ℂ,
      OpNormLe 1 (symTotalColMetric (2 * m) pres.ιH L_mat)⁻¹ (M.map τ) (Λ_unif F N J K) := fun τ => by
    have hW₀_n : OpNormLe 1 (symColMetric (2 * m) L_mat)⁻¹ (W₀.map τ) 2 := by
      have h0 := (hU₀_norm τ).1
      rw [hW₀_eq, hQ_inv] at h0
      exact h0.mono Matrix.PosSemidef.one h1eps_le_two
    have h1_n : OpNormLe (1 : Matrix pres.ιH pres.ιH ℂ) 1 ((1 : Matrix pres.ιH pres.ιH E).map τ) 2 := by
      have hid : (1 : Matrix pres.ιH pres.ιH E).map τ = 1 := by ext i j; simp [Matrix.one_apply]
      rw [hid]; exact OpNormLe.id.mono Matrix.PosSemidef.one (by norm_num)
    have hB₀_n := OpNormLe.fromBlocks_diag Matrix.PosSemidef.one Matrix.PosSemidef.one hW₀_n h1_n
    have hmapB : B₀.map τ = Matrix.fromBlocks (W₀.map τ) 0 0 ((1 : Matrix pres.ιH pres.ιH E).map τ) := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [B₀, Matrix.one_apply]
    have h1_fb : Matrix.fromBlocks (1 : Matrix (Fin (2 * m + 1)) _ ℂ) 0 0 (1 : Matrix pres.ιH _ ℂ) = 1 :=
      Matrix.fromBlocks_one
    have hinv_eq : Matrix.fromBlocks (symColMetric (2 * m) L_mat)⁻¹ 0 0 (1 : Matrix pres.ιH pres.ιH ℂ) =
        (symTotalColMetric (2 * m) pres.ιH L_mat)⁻¹ := by
      symm
      apply Matrix.inv_eq_right_inv
      dsimp only [symTotalColMetric]
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
      rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (symColMetric_posDef (2 * m) hL).isUnit)]
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
    rw [h1_fb, max_self, hinv_eq, ← hmapB] at hB₀_n
    have hcomp := OpNormLe.comp (hM_raw_norm τ) hB₀_n
    have hmapM : M.map τ = M_raw.map τ * B₀.map τ := by dsimp only [M]; rw [Matrix.map_mul]
    rw [← hmapM] at hcomp
    exact hcomp.mono Matrix.PosSemidef.one (le_of_eq (by unfold Λ_unif; ring))
  have hM_admissible : ∀ (τ : E →+* ℂ) (y : Fin (2 * m + 1) ⊕ pres.ιH → ℂ),
      framePacketSq τ (fun _ => Real.exp (-Real.log (Λ_unif F N J K))) M y ≤
        (star y ⬝ᵥ (symTotalColMetric (2 * m) pres.ιH L_mat) *ᵥ y).re := fun τ y => by
    have hpos : 0 < Λ_unif F N J K := lt_of_lt_of_le (by norm_num) (Λ_unif_ge_two F N J K)
    have h := frame_admissible_of_opNormLe (symTotalColMetric_posDef (2 * m) pres.ιH hL) hpos
      (hM_opNorm τ) y
    simpa [framePacketSq, frameRow, Matrix.mulVec, dotProduct] using h
  -- Step 4: LevelTri with exact monomial leading rows via `mulRightLeftBlock` + `upperTri_suffix_inv` + `changeOutBasis`
  have htri_all : ∀ (g : F.G) (u l : ℝ), 0 < l →
      let inAct := {p : pres.ιP // l ≤ pres.q_pkt p g u}
      let outSym := {k : Fin (2 * m + 1) // l ≤ symTargetProfile F P t a m k g u}
      let outRes := {h : pres.ιH // l ≤ pres.q_sc h g u}
      let leadMono : Matrix outSym (Fin (2 * m + 1)) E :=
        if hi : ∃ i, Inside P u i then
          Matrix.of fun k col => symPowMat (2 * m) (P_cls (cls (g, hi.choose))) k.1 col
        else 0
      let colBlk : Fin (2 * m + 1) ⊕ pres.ιH → Fin (1 + Fintype.card pres.ιH) :=
        Sum.elim (fun _ => blockEquiv.symm none) (fun h => blockEquiv.symm (some h))
      let outBlk : outSym ⊕ outRes → Fin (1 + Fintype.card pres.ιH) :=
        Sum.elim (fun _ => blockEquiv.symm none) (fun h => blockEquiv.symm (some h.1))
      let sFactor : E :=
        if hi : ∃ i, Inside P u i then
          if l ≤ (2 * m * t hi.choose : ℝ) then (S_cls (cls (g, hi.choose))).det else 1
        else 1
      let uFactor : E :=
        if hi : ∃ i, Inside P u i then
          ∏ k : outSym, (U_cls (cls (g, hi.choose)) k.1 k.1)⁻¹
        else 1
      ∃ sgn : E, (sgn = 1 ∨ sgn = -1) ∧
        LevelTri M colBlk outBlk
          (stdRows (Subtype.val : inAct → pres.ιP))
          (Matrix.fromBlocks leadMono 0 0 (stdRows (Subtype.val : outRes → pres.ιH)))
          (sgn * (sFactor * uFactor)) := by
    intro g u l hl_pos inAct outSym outRes leadMono colBlk outBlk sFactor uFactor
    obtain ⟨sgn, hsgn_pm, hraw⟩ := hM_raw_tri g u l hl_pos
    have hmulW := LevelTri.mulRightLeftBlock
      (b₀ := blockEquiv.symm none)
      (fun _ => rfl)
      (fun h heq => by
        have h' : (some h : Option pres.ιH) = none := blockEquiv.symm.injective heq
        exact Option.some_ne_none h h')
      (fun _ => rfl)
      (fun h heq => by
        have h' : (some h.1 : Option pres.ιH) = none := blockEquiv.symm.injective heq
        exact Option.some_ne_none h.1 h')
      W₀ hraw
    refine ⟨sgn, hsgn_pm, ?_⟩
    by_cases hi : ∃ i, Inside P u i
    · let i₀ := hi.choose
      let c := cls (g, i₀)
      obtain ⟨U_S, U_S_inv, hUS_mul, hUS_inv_mul, hUS_det, hUS_act⟩ :=
        upperTri_suffix_inv (U_cls c) (hU_up c) (hU_diag c)
          (fun k => l ≤ symTargetProfile F P t a m k g u)
          (fun k₁ k₂ hk₁ hle => hk₁.trans (symTargetProfile_mono P t a m g u hle))
      let C_out : Matrix (outSym ⊕ outRes) (outSym ⊕ outRes) E := Matrix.fromBlocks U_S_inv 0 0 1
      let C_out_inv : Matrix (outSym ⊕ outRes) (outSym ⊕ outRes) E := Matrix.fromBlocks U_S 0 0 1
      have hCC : C_out * C_out_inv = 1 := by
        dsimp only [C_out, C_out_inv]; rw [Matrix.fromBlocks_multiply]
        simp [hUS_inv_mul, Matrix.fromBlocks_one]
      have hC'C : C_out_inv * C_out = 1 := by
        dsimp only [C_out, C_out_inv]; rw [Matrix.fromBlocks_multiply]
        simp [hUS_mul, Matrix.fromBlocks_one]
      have hC_diag : ∀ x y : outSym ⊕ outRes, outBlk x ≠ outBlk y → C_out x y = 0 := by
        intro x y hne
        rcases x with k | h <;> rcases y with k' | h'
        · exact absurd rfl hne
        · simp [C_out]
        · simp [C_out]
        · have hh : h ≠ h' := fun heq => hne (by rw [heq])
          simp [C_out, hh]
      have hC_det : C_out.det = uFactor := by
        dsimp only [C_out, uFactor]
        rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, dite_eq_left hi, hUS_det]
      have hSW : (Matrix.of fun (k : outSym) col => S_cls c k.1 col) * W₀ =
          Matrix.of fun (k : outSym) col => (U_cls c * symPowMat (2 * m) (P_cls c)) k.1 col := by
        ext k col
        simp only [Matrix.mul_apply, Matrix.of_apply]
        have h1 : (S_cls c * W₀) k.1 col = (U_cls c * symPowMat (2 * m) (P_cls c)) k.1 col := by
          dsimp only [S_cls, W_cls]
          rw [Matrix.mul_assoc, hW₀_inv_mul, Matrix.mul_one]
        simpa [Matrix.mul_apply] using h1
      have hEout_eq : C_out * Matrix.fromBlocks
            ((if hi' : ∃ i, Inside P u i then Matrix.of fun (k : outSym) col => S_cls (cls (g, hi'.choose)) k.1 col else 0) * W₀)
            0 0 (stdRows Subtype.val) =
          Matrix.fromBlocks leadMono 0 0 (stdRows Subtype.val) := by
        dsimp only [C_out, leadMono]
        rw [dite_eq_left hi, dite_eq_left hi, Matrix.fromBlocks_multiply]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
        congr 1
        rw [hSW]
        exact hUS_act (symPowMat (2 * m) (P_cls c))
      have hchg := hmulW.changeOutBasis C_out C_out_inv hCC hC'C hC_diag hEout_eq.symm
      refine hchg.congr rfl rfl rfl rfl rfl ?_
      rw [hC_det]; ring
    · -- Outside core: `leadRaw = 0`, `leadMono = 0`, `uFactor = 1`
      have hE_eq : Matrix.fromBlocks
            ((if hi' : ∃ i, Inside P u i then Matrix.of fun (k : outSym) col => S_cls (cls (g, hi'.choose)) k.1 col else 0) * W₀)
            0 0 (stdRows (Subtype.val : outRes → pres.ιH)) =
          Matrix.fromBlocks leadMono 0 0 (stdRows (Subtype.val : outRes → pres.ιH)) := by
        dsimp only [leadMono]
        rw [dite_eq_right hi, dite_eq_right hi, Matrix.zero_mul]
      have hu1 : uFactor = 1 := by dsimp only [uFactor]; rw [dite_eq_right hi]
      exact hmulW.congr rfl rfl rfl rfl hE_eq (by rw [hu1, mul_one])
  -- Package `sgnAt` and `detAt`
  let sgnAt : F.G → ℝ → ℝ → E := fun g u l =>
    if hl : 0 < l then (htri_all g u l hl).choose else 1
  have hsgnAt_pm : ∀ g u l, sgnAt g u l = 1 ∨ sgnAt g u l = -1 := fun g u l => by
    dsimp only [sgnAt]
    by_cases hl : 0 < l
    · rw [dite_eq_left hl]; exact (htri_all g u l hl).choose_spec.1
    · rw [dite_eq_right hl]; exact Or.inl rfl
  have inside_unique : ∀ {u : ℝ} {i j : Fin N}, Inside P u i → Inside P u j → i = j := fun hi hj => by
    by_contra hne
    rcases P.hdisj _ _ hne with h1 | h2
    · exact not_lt.mpr (h1.trans hj.1) hi.2
    · exact not_lt.mpr (h2.trans hi.1) hj.2
  let sFactorAt : F.G → ℝ → ℝ → E := fun g u l =>
    if hi : ∃ i, Inside P u i then
      if l ≤ (2 * m * t hi.choose : ℝ) then (S_cls (cls (g, hi.choose))).det else 1
    else 1
  let uFactorAt : F.G → ℝ → ℝ → E := fun g u l =>
    if hi : ∃ i, Inside P u i then
      ∏ k : {k : Fin (2 * m + 1) // l ≤ symTargetProfile F P t a m k g u},
        (U_cls (cls (g, hi.choose)) k.1 k.1)⁻¹
    else 1
  let detAt : F.G → ℝ → ℝ → E := fun g u l =>
    sgnAt g u l * (sFactorAt g u l * uFactorAt g u l)
  -- Step 5: `Z_max`, `D_piece`, exact finite products over `b ∈ Icc 1 B_top`
  let Z_max : ℕ := Finset.univ.sup (fun i : Fin N => 2 * m * t i + 2 * m * a i)
  let D_piece : F.G → Fin N → E := fun g i =>
    (S_cls (cls (g, i))).det ^ (2 * m * t i) *
      ∏ k : Fin (2 * m + 1), (U_cls (cls (g, i)) k k)⁻¹ ^ (m * (2 * t i - a i) + k.val * a i)
  have hD_piece_ne : ∀ g i, D_piece g i ≠ 0 := fun g i => by
    dsimp only [D_piece]
    have hSdet_ne : (S_cls (cls (g, i))).det ≠ 0 := by
      dsimp only [S_cls]
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact mul_ne_zero (hW_det_ne _) (inv_ne_zero hW₀_det_ne)
    exact mul_ne_zero (pow_ne_zero _ hSdet_ne)
      (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (inv_ne_zero (hU_diag _ k)))
  have hdetAt_prod_piece : ∀ (B_top : ℕ), Z_max ≤ B_top → ∀ (g : F.G) (u : ℝ) (i : Fin N),
      Inside P u i →
      (∏ b ∈ Finset.Icc 1 B_top, detAt g u (b : ℝ)) = D_piece g i ∨
      (∏ b ∈ Finset.Icc 1 B_top, detAt g u (b : ℝ)) = -D_piece g i := by
    intro B_top hB g u i hi
    have hex : ∃ j, Inside P u j := ⟨i, hi⟩
    have hchoose : hex.choose = i := inside_unique hex.choose_spec hi
    have hprod_split : (∏ b ∈ Finset.Icc 1 B_top, detAt g u (b : ℝ)) =
        (∏ b ∈ Finset.Icc 1 B_top, sgnAt g u (b : ℝ)) *
        ((∏ b ∈ Finset.Icc 1 B_top, sFactorAt g u (b : ℝ)) *
         (∏ b ∈ Finset.Icc 1 B_top, uFactorAt g u (b : ℝ))) := by
      simp only [detAt, Finset.prod_mul_distrib]
    have h2mt_le : 2 * m * t i ≤ B_top := by
      have h1 : 2 * m * t i + 2 * m * a i ≤ Z_max :=
        Finset.le_sup (f := fun j : Fin N => 2 * m * t j + 2 * m * a j) (Finset.mem_univ i)
      omega
    have hs_prod : (∏ b ∈ Finset.Icc 1 B_top, sFactorAt g u (b : ℝ)) =
        (S_cls (cls (g, i))).det ^ (2 * m * t i) := by
      have hterm : ∀ b ∈ Finset.Icc 1 B_top,
          sFactorAt g u (b : ℝ) = if b ≤ 2 * m * t i then (S_cls (cls (g, i))).det else 1 := by
        intro b _
        dsimp only [sFactorAt]
        rw [dite_eq_left hex, hchoose]
        have hiff : ((b : ℝ) ≤ (2 * m * t i : ℝ)) ↔ b ≤ 2 * m * t i := by exact_mod_cast Iff.rfl
        simp only [hiff]
      rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const]
      congr 1
      have hfilt : (Finset.Icc 1 B_top).filter (fun b => b ≤ 2 * m * t i) = Finset.Icc 1 (2 * m * t i) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt, Nat.card_Icc]; omega
    have hu_prod : (∏ b ∈ Finset.Icc 1 B_top, uFactorAt g u (b : ℝ)) =
        ∏ k : Fin (2 * m + 1), (U_cls (cls (g, i)) k k)⁻¹ ^ (m * (2 * t i - a i) + k.val * a i) := by
      have hterm : ∀ b ∈ Finset.Icc 1 B_top,
          uFactorAt g u (b : ℝ) =
            ∏ k : Fin (2 * m + 1),
              if b ≤ m * (2 * t i - a i) + k.val * a i then (U_cls (cls (g, i)) k k)⁻¹ else 1 := by
        intro b _
        dsimp only [uFactorAt]
        rw [dite_eq_left hex, hchoose]
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_bij (fun k _ => k.1)
          (fun k _ => by
            have hk := k.2
            rw [symTargetProfile_eq_nat P ha_le_2t m k.1 g hi] at hk
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact_mod_cast hk⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun k hk => by
            have hle : b ≤ m * (2 * t i - a i) + k.val * a i := (Finset.mem_filter.mp hk).2
            refine ⟨⟨k, ?_⟩, Finset.mem_univ _, rfl⟩
            rw [symTargetProfile_eq_nat P ha_le_2t m k g hi]
            exact_mod_cast hle)
          (fun _ _ => rfl)
      rw [Finset.prod_congr rfl hterm, Finset.prod_comm]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1
      have hord_le : m * (2 * t i - a i) + k.val * a i ≤ B_top := by
        have h1 : 2 * m * t i + 2 * m * a i ≤ Z_max :=
          Finset.le_sup (f := fun j : Fin N => 2 * m * t j + 2 * m * a j) (Finset.mem_univ i)
        have h2 : m * (2 * t i - a i) ≤ 2 * m * t i := by
          have : 2 * t i - a i ≤ 2 * t i := Nat.sub_le _ _
          calc m * (2 * t i - a i) ≤ m * (2 * t i) := Nat.mul_le_mul_left m this
            _ = 2 * m * t i := by ring
        have h3 : k.val * a i ≤ 2 * m * a i := Nat.mul_le_mul_right (a i) (Nat.lt_succ_iff.mp k.isLt)
        omega
      have hfilt : (Finset.Icc 1 B_top).filter (fun b => b ≤ m * (2 * t i - a i) + k.val * a i) =
          Finset.Icc 1 (m * (2 * t i - a i) + k.val * a i) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt, Nat.card_Icc]; omega
    rw [hprod_split, hs_prod, hu_prod]
    rcases prod_pm_one (Finset.Icc 1 B_top) (fun b => sgnAt g u (b : ℝ)) (fun b _ => hsgnAt_pm g u (b : ℝ))
      with h1 | h1 <;> simp [h1, D_piece]
  have hdetAt_prod_outside : ∀ (B_top : ℕ), Z_max ≤ B_top → ∀ (g : F.G) (u : ℝ),
      (¬ ∃ i, Inside P u i) →
      (∏ b ∈ Finset.Icc 1 B_top, detAt g u (b : ℝ)) = 1 ∨
      (∏ b ∈ Finset.Icc 1 B_top, detAt g u (b : ℝ)) = -1 := by
    intro B_top _ g u hnot
    have hterm : ∀ b ∈ Finset.Icc 1 B_top, detAt g u (b : ℝ) = sgnAt g u (b : ℝ) := fun b _ => by
      simp [detAt, sFactorAt, uFactorAt, hnot]
    rw [Finset.prod_congr rfl hterm]
    exact prod_pm_one _ _ fun b _ => hsgnAt_pm g u (b : ℝ)
  -- Step 6: `D_mult`, `D_mult_int`, `markLogNorm`, `L_inf`, and `D_mult_int ≤ L_inf + 1`
  let D_mult : F.G → ℝ → ℝ := fun g u => ∑ i : Fin N,
    (Set.Ico (P.ℓ i) (P.r i)).indicator
      (fun _ => (∑ τ : E →+* ℂ, Real.log ‖τ (D_piece g i)‖) / (Fintype.card (E →+* ℂ) : ℝ)) u
  have hD_mult_eq_prod : ∀ (B_top : ℕ), Z_max ≤ B_top → ∀ (g : F.G) (u : ℝ),
      D_mult g u =
        (∑ τ : E →+* ℂ, Real.log ‖τ (∏ b ∈ Finset.Icc 1 B_top, detAt g u (b : ℝ))‖) /
          (Fintype.card (E →+* ℂ) : ℝ) := by
    intro B_top hB g u
    by_cases hi : ∃ i, Inside P u i
    · obtain ⟨i, hi⟩ := hi
      have hsum_single : D_mult g u =
          (∑ τ : E →+* ℂ, Real.log ‖τ (D_piece g i)‖) / (Fintype.card (E →+* ℂ) : ℝ) := by
        dsimp only [D_mult]
        rw [Finset.sum_eq_single i]
        · exact Set.indicator_of_mem hi _
        · intro j _ hne
          have hnot : u ∉ Set.Ico (P.ℓ j) (P.r j) := fun hj => hne (inside_unique hj hi)
          exact Set.indicator_of_notMem hnot _
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hsum_single]
      rcases hdetAt_prod_piece B_top hB g u i hi with h1 | h1 <;> simp [h1]
    · have hsum_zero : D_mult g u = 0 := by
        dsimp only [D_mult]
        refine Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (fun hj => hi ⟨j, hj⟩) _
      rw [hsum_zero]
      rcases hdetAt_prod_outside B_top hB g u hi with h1 | h1 <;> simp [h1]
  let D_mult_int : ℝ := ∑ g : F.G, ∑ i : Fin N,
    ((∑ τ : E →+* ℂ, Real.log ‖τ (D_piece g i)‖) / (Fintype.card (E →+* ℂ) : ℝ)) * pieceMass P i
  let markLogNorm : Cls → ℝ := fun c =>
    (∑ τ : E →+* ℂ, Real.log (Real.sqrt
      (‖((P_cls c).map τ * L_mat.map Complex.ofReal) 0 0‖ ^ 2 +
       ‖((P_cls c).map τ * L_mat.map Complex.ofReal) 0 1‖ ^ 2))) /
      (Fintype.card (E →+* ℂ) : ℝ)
  let markLogNormInt : ℝ :=
    (∑ g : F.G, ∑ i : Fin N, (a i : ℝ) * markLogNorm (cls (g, i)) * pieceMass P i) /
      (Fintype.card F.G : ℝ)
  let L_inf : ℝ :=
    (Fintype.card F.G : ℝ) *
      ((2 * m : ℝ) * (R_int (fun u => (SymPresentationResult.traceStep P t u : ℂ))).re) *
      G_sym (2 * m) +
    (Fintype.card F.G : ℝ) * (dynkinIndex (2 * m) : ℝ) * markLogNormInt
  have hL_inf_id :
      L_inf - (Fintype.card F.G : ℝ) *
        ((2 * m : ℝ) * (R_int (fun u => (SymPresentationResult.traceStep P t u : ℂ))).re) *
        G_sym (2 * m) =
      (Fintype.card F.G : ℝ) * (dynkinIndex (2 * m) : ℝ) * markLogNormInt := by
    dsimp only [L_inf]; ring
  -- Bound `D_mult_int ≤ L_inf + 1` via `sum_symOrder_mul_symGSLogLen` and `sum_symGSLogLen_eq_G_sym`
  have hD_mult_le : D_mult_int ≤ L_inf + 1 := by
    have hE_card_pos : (0 : ℝ) < (Fintype.card (E →+* ℂ) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hG_card_pos : (0 : ℝ) < (Fintype.card F.G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    -- Per-embedding bound for `Real.log ‖τ (S_cls c).det‖`
    have hlogS_bound : ∀ (τ : E →+* ℂ) (c : Cls),
        |Real.log ‖τ ((S_cls c).det)‖| ≤ 2 * ((2 * m + 1 : ℕ) : ℝ) * ε := by
      intro τ c
      have hPτ : ‖((P_cls c).map τ).det‖ = 1 := by
        have h1 : ((P_cls c).map τ).det = 1 := by
          change (τ.mapMatrix (P_cls c)).det = 1
          rw [← RingHom.map_det τ (P_cls c), hP c, map_one]
        rw [h1, norm_one]
      have hsym_norm1 : ‖τ ((symPowMat (2 * m) (P_cls c)).det)‖ = 1 := by
        have h1 : τ ((symPowMat (2 * m) (P_cls c)).det) = (symPowMat (2 * m) ((P_cls c).map τ)).det := by
          have hm : (symPowMat (2 * m) (P_cls c)).map τ = symPowMat (2 * m) ((P_cls c).map τ) :=
            symPowMat_map τ (2 * m) (P_cls c)
          rw [← hm]; exact RingHom.map_det τ (symPowMat (2 * m) (P_cls c))
        rw [h1]
        exact norm_det_symPowMat_eq_one (2 * m) ((P_cls c).map τ) hPτ
      have hS_norm_det : ‖τ ((S_cls c).det)‖ =
          (∏ k : Fin (2 * m + 1), ‖τ (U_cls c k k)‖) / (∏ k : Fin (2 * m + 1), ‖τ (U₀ k k)‖) := by
        dsimp only [S_cls, W_cls]
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
          hU_det c, hU₀_det, map_mul, map_mul, map_inv₀, map_prod, map_prod,
          norm_mul, norm_mul, norm_inv, norm_prod, norm_prod, hsym_norm1, mul_one, div_eq_mul_inv]
      have hU_ne_zero : ∀ k : Fin (2 * m + 1), ‖τ (U_cls c k k)‖ ≠ 0 := fun k =>
        norm_ne_zero_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr (hU_diag c k))
      have hU₀_ne_zero : ∀ k : Fin (2 * m + 1), ‖τ (U₀ k k)‖ ≠ 0 := fun k =>
        norm_ne_zero_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr (hU₀_diag k))
      have hlogS_eq : Real.log ‖τ ((S_cls c).det)‖ =
          ∑ k : Fin (2 * m + 1), Real.log ‖τ (U_cls c k k)‖ -
            ∑ k : Fin (2 * m + 1), Real.log ‖τ (U₀ k k)‖ := by
        rw [hS_norm_det, Real.log_div (Finset.prod_ne_zero_iff.mpr fun k _ => hU_ne_zero k)
          (Finset.prod_ne_zero_iff.mpr fun k _ => hU₀_ne_zero k),
          Real.log_prod (fun k _ => hU_ne_zero k), Real.log_prod (fun k _ => hU₀_ne_zero k)]
      let logRc : ℝ := Real.log (Real.sqrt
        (‖((P_cls c).map τ * L_mat.map Complex.ofReal) 0 0‖ ^ 2 +
         ‖((P_cls c).map τ * L_mat.map Complex.ofReal) 0 1‖ ^ 2))
      let logR₀ : ℝ := Real.log (Real.sqrt
        (‖((1 : Matrix (Fin 2) (Fin 2) E).map τ * L_mat.map Complex.ofReal) 0 0‖ ^ 2 +
         ‖((1 : Matrix (Fin 2) (Fin 2) E).map τ * L_mat.map Complex.ofReal) 0 1‖ ^ 2))
      have hrew : Real.log ‖τ ((S_cls c).det)‖ =
          (∑ k : Fin (2 * m + 1), (-Real.log ‖τ (U₀ k k)‖ - symGSLogLen (2 * m) logR₀ k)) -
          (∑ k : Fin (2 * m + 1), (-Real.log ‖τ (U_cls c k k)‖ - symGSLogLen (2 * m) logRc k)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_symGSLogLen_eq_G_sym,
          sum_symGSLogLen_eq_G_sym, Finset.sum_neg_distrib, Finset.sum_neg_distrib, hlogS_eq]
        ring
      rw [hrew]
      have h1 : |∑ k : Fin (2 * m + 1), (-Real.log ‖τ (U₀ k k)‖ - symGSLogLen (2 * m) logR₀ k)| ≤
          ((2 * m + 1 : ℕ) : ℝ) * ε := by
        calc |∑ k : Fin (2 * m + 1), (-Real.log ‖τ (U₀ k k)‖ - symGSLogLen (2 * m) logR₀ k)|
            ≤ ∑ k : Fin (2 * m + 1), |-Real.log ‖τ (U₀ k k)‖ - symGSLogLen (2 * m) logR₀ k| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin (2 * m + 1), ε := Finset.sum_le_sum fun k _ => (hU₀_log τ k).le
          _ = ((2 * m + 1 : ℕ) : ℝ) * ε := by simp
      have h2 : |∑ k : Fin (2 * m + 1), (-Real.log ‖τ (U_cls c k k)‖ - symGSLogLen (2 * m) logRc k)| ≤
          ((2 * m + 1 : ℕ) : ℝ) * ε := by
        calc |∑ k : Fin (2 * m + 1), (-Real.log ‖τ (U_cls c k k)‖ - symGSLogLen (2 * m) logRc k)|
            ≤ ∑ k : Fin (2 * m + 1), |-Real.log ‖τ (U_cls c k k)‖ - symGSLogLen (2 * m) logRc k| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin (2 * m + 1), ε := Finset.sum_le_sum fun k _ => (hU_log c τ k).le
          _ = ((2 * m + 1 : ℕ) : ℝ) * ε := by simp
      have htri := abs_sub_le
        (∑ k : Fin (2 * m + 1), (-Real.log ‖τ (U₀ k k)‖ - symGSLogLen (2 * m) logR₀ k)) 0
        (∑ k : Fin (2 * m + 1), (-Real.log ‖τ (U_cls c k k)‖ - symGSLogLen (2 * m) logRc k))
      simp only [sub_zero, zero_sub, abs_neg] at htri
      linarith
    -- Per-(τ, g, i) upper bound on `Real.log ‖τ (D_piece g i)‖`
    have hpiece_τ : ∀ (τ : E →+* ℂ) (g : F.G) (i : Fin N),
        let c := cls (g, i)
        let logRc : ℝ := Real.log (Real.sqrt
          (‖((P_cls c).map τ * L_mat.map Complex.ofReal) 0 0‖ ^ 2 +
           ‖((P_cls c).map τ * L_mat.map Complex.ofReal) 0 1‖ ^ 2))
        Real.log ‖τ (D_piece g i)‖ ≤
          (dynkinIndex (2 * m) : ℝ) * (a i : ℝ) * logRc +
          ((2 * m : ℕ) : ℝ) * (t i : ℝ) * G_sym (2 * m) +
          3 * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) * (t i : ℝ) * ε := by
      intro τ g i c logRc
      have hSdet_ne : ‖τ ((S_cls c).det)‖ ≠ 0 := by
        dsimp only [S_cls]
        rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact norm_ne_zero_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr
          (mul_ne_zero (hW_det_ne c) (inv_ne_zero hW₀_det_ne)))
      have hU_ne : ∀ k : Fin (2 * m + 1), ‖τ (U_cls c k k)‖ ≠ 0 := fun k =>
        norm_ne_zero_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr (hU_diag c k))
      have hlogD : Real.log ‖τ (D_piece g i)‖ =
          ((2 * m * t i : ℕ) : ℝ) * Real.log ‖τ ((S_cls c).det)‖ +
          ∑ k : Fin (2 * m + 1),
            symOrder (2 * m) (t i : ℝ) (a i : ℝ) k * (-Real.log ‖τ (U_cls c k k)‖) := by
        dsimp only [D_piece]
        rw [map_mul, map_pow, map_prod, norm_mul, norm_pow, norm_prod,
          Real.log_mul (pow_ne_zero _ hSdet_ne) (Finset.prod_ne_zero_iff.mpr fun k _ => by
            rw [map_pow, map_inv₀, norm_pow, norm_inv]
            exact pow_ne_zero _ (inv_ne_zero (hU_ne k))),
          Real.log_pow, Real.log_prod (fun k _ => by
            rw [map_pow, map_inv₀, norm_pow, norm_inv]
            exact pow_ne_zero _ (inv_ne_zero (hU_ne k)))]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_pow, map_inv₀, norm_pow, norm_inv, Real.log_pow, Real.log_inv]
        congr 1
        have hle : a i ≤ 2 * t i := ha_le_2t i
        have hcast : ((2 * t i - a i : ℕ) : ℝ) = 2 * (t i : ℝ) - (a i : ℝ) := by
          rw [Nat.cast_sub hle]; push_cast; rfl
        unfold symOrder
        push_cast [hcast]
        ring
      have hord_nn : ∀ k : Fin (2 * m + 1), 0 ≤ symOrder (2 * m) (t i : ℝ) (a i : ℝ) k := fun k => by
        have hle : a i ≤ 2 * t i := ha_le_2t i
        have hcast : ((2 * t i - a i : ℕ) : ℝ) = 2 * (t i : ℝ) - (a i : ℝ) := by
          rw [Nat.cast_sub hle]; push_cast; rfl
        have heq : symOrder (2 * m) (t i : ℝ) (a i : ℝ) k =
            ((m * (2 * t i - a i) + k.val * a i : ℕ) : ℝ) := by
          unfold symOrder; push_cast [hcast]; ring
        rw [heq]; exact Nat.cast_nonneg _
      have hsum_ord : ∑ k : Fin (2 * m + 1), symOrder (2 * m) (t i : ℝ) (a i : ℝ) k =
          ((2 * m + 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) * (t i : ℝ) := by
        have hrew : ∀ k : Fin (2 * m + 1),
            symOrder (2 * m) (t i : ℝ) (a i : ℝ) k =
              ((2 * m : ℕ) : ℝ) * (t i : ℝ) + (a i : ℝ) * ((k.val : ℝ) - ((2 * m : ℕ) : ℝ) / 2) := fun k => by
          unfold symOrder; push_cast; ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hzero : ∑ k : Fin (2 * m + 1), ((k.val : ℝ) - ((2 * m : ℕ) : ℝ) / 2) = 0 := by
          have h1 := sum_centered_eq_zero (2 * m)
          have h2 : ∑ k : Fin (2 * m + 1), ((k.val : ℝ) - ((2 * m : ℕ) : ℝ) / 2) =
              (1 / 2) * ∑ k : Fin (2 * m + 1), (2 * (k.val : ℝ) - ((2 * m : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [h2, h1, mul_zero]
        rw [hzero, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hterm1 : ((2 * m * t i : ℕ) : ℝ) * Real.log ‖τ ((S_cls c).det)‖ ≤
          2 * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) * (t i : ℝ) * ε := by
        have h1 := (le_abs_self _).trans (hlogS_bound τ c)
        have h2 : ((2 * m * t i : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) * (t i : ℝ) := by push_cast; ring
        rw [h2]
        have hnn : (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ) * (t i : ℝ) := by positivity
        nlinarith
      have hterm2 : ∑ k : Fin (2 * m + 1),
            symOrder (2 * m) (t i : ℝ) (a i : ℝ) k * (-Real.log ‖τ (U_cls c k k)‖) ≤
          (dynkinIndex (2 * m) : ℝ) * (a i : ℝ) * logRc +
            ((2 * m : ℕ) : ℝ) * (t i : ℝ) * G_sym (2 * m) +
            ((2 * m + 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) * (t i : ℝ) * ε := by
        have hstep : ∀ k : Fin (2 * m + 1),
            symOrder (2 * m) (t i : ℝ) (a i : ℝ) k * (-Real.log ‖τ (U_cls c k k)‖) ≤
            symOrder (2 * m) (t i : ℝ) (a i : ℝ) k * (symGSLogLen (2 * m) logRc k + ε) := fun k => by
          have hk := (abs_sub_le_iff.mp (hU_log c τ k).le).1
          exact mul_le_mul_of_nonneg_left (by linarith) (hord_nn k)
        calc ∑ k : Fin (2 * m + 1), symOrder (2 * m) (t i : ℝ) (a i : ℝ) k * (-Real.log ‖τ (U_cls c k k)‖)
            ≤ ∑ k : Fin (2 * m + 1), symOrder (2 * m) (t i : ℝ) (a i : ℝ) k *
                (symGSLogLen (2 * m) logRc k + ε) := Finset.sum_le_sum fun k _ => hstep k
          _ = (∑ k : Fin (2 * m + 1), symOrder (2 * m) (t i : ℝ) (a i : ℝ) k * symGSLogLen (2 * m) logRc k) +
              (∑ k : Fin (2 * m + 1), symOrder (2 * m) (t i : ℝ) (a i : ℝ) k) * ε := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = (dynkinIndex (2 * m) : ℝ) * (a i : ℝ) * logRc +
              ((2 * m : ℕ) : ℝ) * (t i : ℝ) * G_sym (2 * m) +
              ((2 * m + 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) * (t i : ℝ) * ε := by
              rw [sum_symOrder_mul_symGSLogLen (2 * m) (t i : ℝ) (a i : ℝ) logRc, hsum_ord]
      rw [hlogD]
      linarith
    -- Average over `τ`, multiply by `pieceMass P i > 0`, sum over `(g, i)`
    have hpiece_avg : ∀ (g : F.G) (i : Fin N),
        (∑ τ : E →+* ℂ, Real.log ‖τ (D_piece g i)‖) / (Fintype.card (E →+* ℂ) : ℝ) ≤
          (dynkinIndex (2 * m) : ℝ) * (a i : ℝ) * markLogNorm (cls (g, i)) +
          ((2 * m : ℕ) : ℝ) * (t i : ℝ) * G_sym (2 * m) +
          3 * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) * (t i : ℝ) * ε := by
      intro g i
      rw [div_le_iff₀ hE_card_pos]
      calc ∑ τ : E →+* ℂ, Real.log ‖τ (D_piece g i)‖
          ≤ ∑ τ : E →+* ℂ, ((dynkinIndex (2 * m) : ℝ) * (a i : ℝ) *
              Real.log (Real.sqrt
                (‖((P_cls (cls (g, i))).map τ * L_mat.map Complex.ofReal) 0 0‖ ^ 2 +
                 ‖((P_cls (cls (g, i))).map τ * L_mat.map Complex.ofReal) 0 1‖ ^ 2)) +
              ((2 * m : ℕ) : ℝ) * (t i : ℝ) * G_sym (2 * m) +
              3 * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) * (t i : ℝ) * ε) :=
            Finset.sum_le_sum fun τ _ => hpiece_τ τ g i
        _ = ((dynkinIndex (2 * m) : ℝ) * (a i : ℝ) * markLogNorm (cls (g, i)) +
              ((2 * m : ℕ) : ℝ) * (t i : ℝ) * G_sym (2 * m) +
              3 * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) * (t i : ℝ) * ε) *
              (Fintype.card (E →+* ℂ) : ℝ) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, markLogNorm]
            field_simp [hE_card_pos.ne']
    have hsum_bound : D_mult_int ≤ L_inf + C_err * ε := by
      have hsum_le : D_mult_int ≤ ∑ g : F.G, ∑ i : Fin N,
          (((dynkinIndex (2 * m) : ℝ) * (a i : ℝ) * markLogNorm (cls (g, i)) +
            ((2 * m : ℕ) : ℝ) * (t i : ℝ) * G_sym (2 * m) +
            3 * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) * (t i : ℝ) * ε) * pieceMass P i) := by
        dsimp only [D_mult_int]
        refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hpiece_avg g i) (pieceMass_pos P i).le
      have hrhs_eq : (∑ g : F.G, ∑ i : Fin N,
          (((dynkinIndex (2 * m) : ℝ) * (a i : ℝ) * markLogNorm (cls (g, i)) +
            ((2 * m : ℕ) : ℝ) * (t i : ℝ) * G_sym (2 * m) +
            3 * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) * (t i : ℝ) * ε) * pieceMass P i)) =
          L_inf + C_err * ε := by
        have hsplit : ∀ g : F.G, (∑ i : Fin N,
            (((dynkinIndex (2 * m) : ℝ) * (a i : ℝ) * markLogNorm (cls (g, i)) +
              ((2 * m : ℕ) : ℝ) * (t i : ℝ) * G_sym (2 * m) +
              3 * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) * (t i : ℝ) * ε) * pieceMass P i)) =
            (dynkinIndex (2 * m) : ℝ) * (∑ i : Fin N, (a i : ℝ) * markLogNorm (cls (g, i)) * pieceMass P i) +
            ((2 * m : ℝ) * (∑ i : Fin N, (t i : ℝ) * pieceMass P i)) * G_sym (2 * m) +
            (∑ i : Fin N, 3 * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) * (t i : ℝ) * pieceMass P i) * ε := by
          intro g
          simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
          congr 1
          · congr 1
            · refine Finset.sum_congr rfl fun i _ => by ring
            · refine Finset.sum_congr rfl fun i _ => by push_cast; ring
          · refine Finset.sum_congr rfl fun i _ => by ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        dsimp only [L_inf, markLogNormInt, C_err]
        rw [R_int_traceStep_eq P t]
        field_simp [hG_card_pos.ne']
        ring
      linarith
    have hCerr_eps : C_err * ε ≤ 1 := by
      calc C_err * ε ≤ C_err * (1 / (C_err + 1)) := mul_le_mul_of_nonneg_left hε_le_inv hC_err_nn
        _ ≤ 1 := by
          rw [mul_one_div, div_le_one (by linarith)]
          linarith
    linarith
  exact ⟨{
    M := M
    M_inv := M_inv
    h_mul := hM_mul
    h_inv_mul := hM_inv_mul
    h_opNorm := hM_opNorm
    h_admissible := hM_admissible
    blockEquiv := blockEquiv
    detAt := detAt
    levelTri := fun g u l hl => by
      have hspec := (htri_all g u l hl).choose_spec.2
      simpa [detAt, sgnAt, hl, sFactorAt, uFactorAt] using hspec
    Z_max := Z_max
    D_piece := D_piece
    hD_piece_ne := hD_piece_ne
    hdetAt_prod_piece := hdetAt_prod_piece
    hdetAt_prod_outside := hdetAt_prod_outside
    D_mult := D_mult
    hD_mult_def := fun _ _ => rfl
    hD_mult_eq_prod := hD_mult_eq_prod
    D_mult_int := D_mult_int
    hD_mult_int_eq := rfl
    markLogNorm := markLogNorm
    hmarkLogNorm_def := fun _ => rfl
    markLogNormInt := markLogNormInt
    hmarkLogNormInt_def := rfl
    L_inf := L_inf
    hL_inf_id := hL_inf_id
    hD_mult_le := hD_mult_le
  }⟩

end MetricFlagPresentation

end TwoBand.Height.MetricFlag
