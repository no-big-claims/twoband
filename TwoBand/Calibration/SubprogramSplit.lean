import TwoBand.Calibration.PropC6

/-!
# Subprogram Moments, Marker Split, and Product-Environment Bridges for Theorem C (§§7.1, 7.4–7.6)

Standalone support module imported by `TwoBand.Calibration.TheoremC`, containing:

1. **Section 1 (`chebotarev_split_primes_dyadic_uniform`, `exists_basis_embedding_bounds`, `gsDist_ge_of_isUnit_det`)**:
   - Uniform dyadic completely split unramified prime extraction for growing prime counts `m(l) = O(l²)`.
   - Explicit integral basis embedding norm equivalence (`d_bas`, `hbas_to`, `hbas_from`) for `shadow_small_of_packet`.
   - Hadamard lower bound on `gsDist` for unimodular matrices `M ∈ GL_n(𝓞 K)` (for `hdom_fresh` / `hdom_fresh_U`).
2. **Section 2 (`subprogram_nominal_moment`, `subNominalLength_selected_decomp`)**:
   - Sharp quadratic-mean (RMS) bound on any truncated `subprogram` of length `g₀ ≤ L`, plus exact
     selected-level split `subNominalLength = oldNominalLen + leafWeight`.
3. **Section 3 (`subprogram_marker_split`, `old_marks_fee_le`)**:
   - Exact `Row.sum_flattened` decomposition of `before (finishAt (subprogram ... (g₀ + 1)) ...) T_M`
     into `T_old_marks + T_curr_marks` with explicit old-marker index type `OldIdx`, global finite
     old-band set `allOldBands` (`card ≤ C_old * G`), exact nominal log-length sum `ℓ_old α p`,
     frequency lower bound `≥ κ₀ * exp G`, polylog length upper bound `≤ W`, and old-marker fee bound.
4. **Section 4 (`bg_prod_net_add`, `unimodular_*_read_eq`, `matCost_eq_bg_net_*`)**:
   - Product additivity of `Background.net`, unimodular invariance of uniform-height prefix/basal taps,
     and exact identification of `matCost` on `𝒟 = (X, Z)` with `bg_X.net` (pure test) and `bg_XZ.net`
     (mixed test).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.TheoremC

open scoped BigOperators Classical Matrix Real Topology ComplexConjugate
open Filter Real NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Beal.Width
open TwoBand.Volume
open TwoBand.Calibration
open TwoBand.Calibration.Period
open TwoBand.Calibration.Period.Schedule
open TwoBand.Calibration.Period.Schedule.CorrectedRoute
open TwoBand.Calibration.FullCalibration
open TwoBand.Calibration.TensorSweep
open TwoBand.Calibration.TensorSelection

/-! ## Section 1 · Uniform Dyadic Primes, Integral Basis Equivalence & Gram-Schmidt Lower Bound -/

section FieldHelpers

variable {K : Type} [Field K] [NumberField K]

/-- **Uniform dyadic completely split unramified primes (`chebotarev_split_primes_dyadic_uniform`)**:
from `hCheb : ChebotarevResult K`, extracts field-only constants `c' > 0` and `X₀ ≥ 2` such that for
ANY prime count `m : ℕ`, ANY finite excluded set `S : Finset ℕ`, and ANY `Q ≥ max X₀ (S.sup id + 1)`
with `(1 + exp (-c' * √(log Q))) ^ m ≤ 2`, there exist `m` pairwise distinct (strictly increasing)
completely split unramified primes `Q_pr j ∈ (Q, 2Q]` outside `S`. -/
theorem chebotarev_split_primes_dyadic_uniform [IsGalois ℚ K] (hCheb : ChebotarevResult K) :
    ∃ (c' X₀ : ℝ), 0 < c' ∧ 2 ≤ X₀ ∧
      ∀ (m : ℕ) (S : Finset ℕ) (Q : ℝ),
        max X₀ (((S.sup id : ℕ) : ℝ) + 1) ≤ Q →
        (1 + Real.exp (-c' * Real.sqrt (Real.log Q))) ^ m ≤ 2 →
        ∃ Q_pr : Fin m → Nat.Primes,
          Function.Injective Q_pr ∧
          (∀ j, (Q_pr j).val ∉ S) ∧
          (∀ j, Q < ((Q_pr j).val : ℝ) ∧ ((Q_pr j).val : ℝ) ≤ 2 * Q) ∧
          (∀ j, IsSplitUnramified K (Q_pr j)) := by
  obtain ⟨c', hc', hsplit⟩ := hCheb.split_prime_exists
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hsplit
  refine ⟨c', max 2 X₁, hc', le_max_left _ _, ?_⟩
  intro m S Q hQ hpow
  have hQ_ge2 : 2 ≤ Q := (le_max_left 2 X₁).trans ((le_max_left _ _).trans hQ)
  have hQ_geX1 : X₁ ≤ Q := (le_max_right 2 X₁).trans ((le_max_left _ _).trans hQ)
  have hQ_gtS : ((S.sup id : ℕ) : ℝ) + 1 ≤ Q := (le_max_right _ _).trans hQ
  have hQ_pos : 0 < Q := by linarith only [hQ_ge2]
  have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg (by linarith only [hQ_ge2])
  let δ : ℝ := Real.exp (-c' * Real.sqrt (Real.log Q))
  have hδ_pos : 0 < δ := Real.exp_pos _
  -- Build a strictly increasing sequence `p_k ∈ (Q, Q * (1 + δ)^(k+1)]` by induction on `k`.
  have hbuild : ∀ k : ℕ, k ≤ m →
      ∃ seq : Fin k → Nat.Primes,
        StrictMono (fun j : Fin k => (seq j).val) ∧
        (∀ j, Q < ((seq j).val : ℝ)) ∧
        (∀ j, ((seq j).val : ℝ) ≤ Q * (1 + δ) ^ (j.val + 1)) ∧
        (∀ j, IsSplitUnramified K (seq j)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨seq, hmono, hgtQ, hle, hsp⟩ := ih (Nat.le_of_succ_le hk)
      let X_cur : ℝ := if h0 : k = 0 then Q else ((seq ⟨k - 1, by omega⟩).val : ℝ)
      have hX_geQ : Q ≤ X_cur := by
        dsimp only [X_cur]; split_ifs with h0
        · exact le_rfl
        · exact (hgtQ ⟨k - 1, by omega⟩).le
      have hX_le : X_cur ≤ Q * (1 + δ) ^ k := by
        dsimp only [X_cur]; split_ifs with h0
        · subst h0; simp
        · have h := hle ⟨k - 1, by omega⟩
          have hk1 : k - 1 + 1 = k := by omega
          simpa only [hk1] using h
      obtain ⟨p_new, hp_gt, hp_le, hp_sp⟩ := hX₁ X_cur (hQ_geX1.trans hX_geQ)
      have hlog_mono : Real.log Q ≤ Real.log X_cur := Real.log_le_log hQ_pos hX_geQ
      have hδ_cur : Real.exp (-c' * Real.sqrt (Real.log X_cur)) ≤ δ :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hlog_mono)
          (neg_nonpos.mpr hc'.le))
      have hp_le_pow : ((p_new.val : ℝ)) ≤ Q * (1 + δ) ^ (k + 1) := by
        calc (p_new.val : ℝ) ≤ X_cur * (1 + Real.exp (-c' * Real.sqrt (Real.log X_cur))) := hp_le
          _ ≤ (Q * (1 + δ) ^ k) * (1 + δ) :=
            mul_le_mul hX_le (by linarith only [hδ_cur]) (by positivity) (by positivity)
          _ = Q * (1 + δ) ^ (k + 1) := by rw [pow_succ]; ring
      let seq' : Fin (k + 1) → Nat.Primes := Fin.snoc seq p_new
      refine ⟨seq', ?_, ?_, ?_, ?_⟩
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro hij; exfalso; exact absurd hij (not_lt.mpr (Fin.le_last j))
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · intro _
            simp only [seq', Fin.snoc_castSucc, Fin.snoc_last]
            have hle_last : (seq i').val ≤ (seq ⟨k - 1, by omega⟩).val := by
              by_cases hEq : i'.val = k - 1
              · have hlast_fin : i' = ⟨k - 1, by omega⟩ := Fin.ext hEq
                exact le_of_eq (congrArg (fun idx => (seq idx).val) hlast_fin)
              · exact (hmono (show i' < ⟨k - 1, by omega⟩ from by
                  change i'.val < k - 1; have := i'.isLt; omega)).le
            have hlt_R : ((seq i').val : ℝ) < (p_new.val : ℝ) := by
              have hk0 : k ≠ 0 := by have := i'.isLt; omega
              have hXeq : X_cur = ((seq ⟨k - 1, by omega⟩).val : ℝ) := dite_eq_right hk0
              have hleR : ((seq i').val : ℝ) ≤ ((seq ⟨k - 1, by omega⟩).val : ℝ) := by
                exact_mod_cast hle_last
              linarith only [hleR, hXeq, hp_gt]
            exact_mod_cast hlt_R
          · intro hij
            simp only [seq', Fin.snoc_castSucc]
            exact hmono (Fin.castSucc_lt_castSucc_iff.mp hij)
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [seq', Fin.snoc_last]; exact lt_of_le_of_lt hX_geQ hp_gt
        · simp only [seq', Fin.snoc_castSucc]; exact hgtQ j'
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simpa only [seq', Fin.snoc_last, Fin.val_last] using hp_le_pow
        · simpa only [seq', Fin.snoc_castSucc, Fin.val_castSucc] using hle j'
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simpa only [seq', Fin.snoc_last] using hp_sp
        · simpa only [seq', Fin.snoc_castSucc] using hsp j'
  obtain ⟨seq, hmono, hgtQ, hle, hsp⟩ := hbuild m le_rfl
  refine ⟨seq, fun i j h => hmono.injective (congrArg Subtype.val h), ?_, ?_, hsp⟩
  · intro j hmem
    have hleS : (seq j).val ≤ S.sup id := Finset.le_sup (f := id) hmem
    have hleSR : ((seq j).val : ℝ) ≤ ((S.sup id : ℕ) : ℝ) := by exact_mod_cast hleS
    linarith only [hgtQ j, hQ_gtS, hleSR]
  · intro j
    refine ⟨hgtQ j, (hle j).trans ?_⟩
    have hpow_j : (1 + δ) ^ (j.val + 1) ≤ (1 + δ) ^ m :=
      pow_le_pow_right₀ (by linarith only [hδ_pos]) j.isLt
    calc Q * (1 + δ) ^ (j.val + 1) ≤ Q * (1 + δ) ^ m :=
          mul_le_mul_of_nonneg_left hpow_j hQ_pos.le
      _ ≤ Q * 2 := mul_le_mul_of_nonneg_left hpow hQ_pos.le
      _ = 2 * Q := mul_comm Q 2

/-- **Integral basis indexed by `K →+* ℂ` with explicit embedding equivalence constant `d_bas ≥ 0`**:
discharges `bas`, `hd_bas`, `hbas_to`, `hbas_from` of `TensorSweep.shadow_small_of_packet` for
EVERY number field `K`. -/
theorem exists_basis_embedding_bounds (K : Type) [Field K] [NumberField K] :
    ∃ (bas : Module.Basis (K →+* ℂ) ℤ (𝓞 K)) (d_bas : ℝ), 0 ≤ d_bas ∧
      (∀ (x : 𝓞 K) (r : ℝ), (∀ ρ : K →+* ℂ, ‖ρ (x : K)‖ ≤ Real.exp r) →
        ∀ s : K →+* ℂ, |(bas.equivFun x s : ℝ)| ≤ Real.exp (r + d_bas)) ∧
      (∀ (x : 𝓞 K) (r : ℝ), (∀ s : K →+* ℂ, |(bas.equivFun x s : ℝ)| ≤ Real.exp r) →
        ∀ ρ : K →+* ℂ, ‖ρ (x : K)‖ ≤ Real.exp (r + d_bas)) := by
  let b := NumberField.RingOfIntegers.basis K
  let ιB := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let d : ℕ := Module.finrank ℚ K
  have hcard_B : Fintype.card ιB = d := by
    have h1 := NumberField.RingOfIntegers.rank K
    have h2 : Module.finrank ℤ (𝓞 K) = Fintype.card ιB := Module.finrank_eq_card_basis b
    omega
  have hcard_E : Fintype.card (K →+* ℂ) = d := NumberField.Embeddings.card K ℂ
  let eBE : ιB ≃ (K →+* ℂ) := Fintype.equivOfCardEq (hcard_B.trans hcard_E.symm)
  let bas : Module.Basis (K →+* ℂ) ℤ (𝓞 K) := b.reindex eBE
  let bQ : Module.Basis (K →+* ℂ) ℚ K := (NumberField.integralBasis K).reindex eBE
  have hbQ_eq : ∀ s : K →+* ℂ, bQ s = (bas s : K) := fun s => by
    simp only [bQ, bas, Module.Basis.reindex_apply]
    exact NumberField.integralBasis_apply K (eBE.symm s)
  let eAlg : (K →+* ℂ) ≃ (K →ₐ[ℚ] ℂ) :=
    { toFun := RingHom.toRatAlgHom
      invFun := AlgHom.toRingHom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let A_mat : Matrix (K →+* ℂ) (K →+* ℂ) ℂ := Matrix.of fun ρ s => ρ (bas s : K)
  have hdet_ne : A_mat.det ≠ 0 := by
    have hnz : (Algebra.discr ℚ bQ : ℂ) ≠ 0 := by
      exact_mod_cast Algebra.discr_not_zero_of_basis ℚ bQ
    have hmul : (A_matᵀ * A_mat).det = (Algebra.discr ℚ bQ : ℂ) := by
      have hT : ∀ i j : K →+* ℂ, (A_matᵀ * A_mat) i j =
          ((Algebra.traceMatrix ℚ bQ).map (algebraMap ℚ ℂ)) i j := fun i j => by
        rw [Algebra.traceMatrix_eq_embeddingsMatrix_mul_trans ℚ ℂ bQ, Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_equiv eAlg (by simp) fun ρ _ => ?_
        simp only [Matrix.transpose_apply, A_mat, Matrix.of_apply, Algebra.embeddingsMatrix_apply,
          eAlg, hbQ_eq]
        rfl
      have hmat_eq : A_matᵀ * A_mat = (algebraMap ℚ ℂ).mapMatrix (Algebra.traceMatrix ℚ bQ) :=
        Matrix.ext hT
      rw [hmat_eq, ← RingHom.map_det, ← Algebra.discr_def]
      rfl
    intro h0
    rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul] at hmul
    exact hnz hmul.symm
  let A_inv : Matrix (K →+* ℂ) (K →+* ℂ) ℂ := A_mat⁻¹
  have hinv_mul : A_inv * A_mat = 1 := Matrix.nonsing_inv_mul A_mat (isUnit_iff_ne_zero.mpr hdet_ne)
  let C_to : ℝ := 1 + ∑ s : K →+* ℂ, ∑ ρ : K →+* ℂ, ‖A_inv s ρ‖
  let C_from : ℝ := 1 + ∑ ρ : K →+* ℂ, ∑ s : K →+* ℂ, ‖A_mat ρ s‖
  have hC_ge1 : 1 ≤ max C_to C_from := by
    have hnn : 0 ≤ ∑ s : K →+* ℂ, ∑ ρ : K →+* ℂ, ‖A_inv s ρ‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    exact le_max_of_le_left (by dsimp only [C_to]; linarith only [hnn])
  let d_bas : ℝ := Real.log (max C_to C_from)
  have hd_bas : 0 ≤ d_bas := Real.log_nonneg hC_ge1
  have hvec (x : 𝓞 K) (ρ : K →+* ℂ) :
      ρ (x : K) = ∑ s : K →+* ℂ, A_mat ρ s * (bas.equivFun x s : ℂ) := by
    have hx : x = ∑ s : K →+* ℂ, bas.equivFun x s • bas s := (bas.sum_equivFun x).symm
    have hxK : (x : K) = ∑ s : K →+* ℂ, (bas.equivFun x s : K) * (bas s : K) := by
      have h1 := congrArg (algebraMap (𝓞 K) K) hx
      simp only [map_sum, zsmul_eq_mul] at h1
      exact h1
    rw [hxK, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, map_intCast, mul_comm]
    rfl
  refine ⟨bas, d_bas, hd_bas, ?_, ?_⟩
  · intro x r hr s
    have hci : (bas.equivFun x s : ℂ) = ∑ ρ : K →+* ℂ, A_inv s ρ * ρ (x : K) := by
      simp_rw [hvec x, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm (t : K →+* ℂ) :
          ∑ ρ : K →+* ℂ, A_inv s ρ * (A_mat ρ t * (bas.equivFun x t : ℂ)) =
          (A_inv * A_mat) s t * (bas.equivFun x t : ℂ) := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun ρ _ => by ring
      simp_rw [hterm, hinv_mul, Matrix.one_apply]
      simp
    have hsum_nn : 0 ≤ ∑ ρ : K →+* ℂ, ‖A_inv s ρ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hsum_le : ∑ ρ : K →+* ℂ, ‖A_inv s ρ‖ ≤ C_to := by
      have h1 : ∑ ρ : K →+* ℂ, ‖A_inv s ρ‖ ≤ ∑ t : K →+* ℂ, ∑ ρ : K →+* ℂ, ‖A_inv t ρ‖ :=
        Finset.single_le_sum (fun t _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ s)
      dsimp only [C_to]; linarith only [h1]
    have hnorm : |(bas.equivFun x s : ℝ)| ≤ C_to * Real.exp r := by
      rw [← Complex.norm_intCast, hci]
      calc ‖∑ ρ : K →+* ℂ, A_inv s ρ * ρ (x : K)‖
          ≤ ∑ ρ : K →+* ℂ, ‖A_inv s ρ * ρ (x : K)‖ := norm_sum_le _ _
        _ = ∑ ρ : K →+* ℂ, ‖A_inv s ρ‖ * ‖ρ (x : K)‖ :=
            Finset.sum_congr rfl fun ρ _ => norm_mul _ _
        _ ≤ ∑ ρ : K →+* ℂ, ‖A_inv s ρ‖ * Real.exp r :=
            Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (hr ρ) (norm_nonneg _)
        _ = (∑ ρ : K →+* ℂ, ‖A_inv s ρ‖) * Real.exp r := (Finset.sum_mul _ _ _).symm
        _ ≤ C_to * Real.exp r := mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le
    calc |(bas.equivFun x s : ℝ)| ≤ C_to * Real.exp r := hnorm
      _ ≤ max C_to C_from * Real.exp r := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ = Real.exp (r + d_bas) := by
          rw [Real.exp_add, Real.exp_log (zero_lt_one.trans_le hC_ge1), mul_comm]
  · intro x r hr ρ
    have hsum_le : ∑ s : K →+* ℂ, ‖A_mat ρ s‖ ≤ C_from := by
      have h1 : ∑ s : K →+* ℂ, ‖A_mat ρ s‖ ≤ ∑ τ : K →+* ℂ, ∑ s : K →+* ℂ, ‖A_mat τ s‖ :=
        Finset.single_le_sum (fun τ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ ρ)
      dsimp only [C_from]; linarith only [h1]
    have hnorm : ‖ρ (x : K)‖ ≤ C_from * Real.exp r := by
      rw [hvec x ρ]
      calc ‖∑ s : K →+* ℂ, A_mat ρ s * (bas.equivFun x s : ℂ)‖
          ≤ ∑ s : K →+* ℂ, ‖A_mat ρ s * (bas.equivFun x s : ℂ)‖ := norm_sum_le _ _
        _ = ∑ s : K →+* ℂ, ‖A_mat ρ s‖ * |(bas.equivFun x s : ℝ)| :=
            Finset.sum_congr rfl fun s _ => by rw [norm_mul, Complex.norm_intCast]
        _ ≤ ∑ s : K →+* ℂ, ‖A_mat ρ s‖ * Real.exp r :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hr s) (norm_nonneg _)
        _ = (∑ s : K →+* ℂ, ‖A_mat ρ s‖) * Real.exp r := (Finset.sum_mul _ _ _).symm
        _ ≤ C_from * Real.exp r := mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le
    calc ‖ρ (x : K)‖ ≤ C_from * Real.exp r := hnorm
      _ ≤ max C_to C_from * Real.exp r := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
      _ = Real.exp (r + d_bas) := by
          rw [Real.exp_add, Real.exp_log (zero_lt_one.trans_le hC_ge1), mul_comm]

end FieldHelpers

/-! ## Section 2 · Subprogram Quadratic-Mean (RMS) Estimate (`C1:rms`) -/

section SubprogramRms

variable {K : Type} [Field K] [NumberField K]

private lemma absorb_digits_sub {P x y s z r : ℝ} (hP : 1 ≤ P) (hxy : y ≤ x) (hz : 0 ≤ z) :
    P * Real.exp (x + s + z) + Real.exp r ≤
      Real.exp (Real.log P + x + s + z + Real.exp (r - y) * Real.exp (-s)) := by
  let E := Real.exp (r - y) * Real.exp (-s)
  have hp := zero_lt_one.trans_le hP
  have h1 : Real.exp r ≤ (P * Real.exp (x + s + z)) * E := by
    unfold E
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith only [hxy, hz])).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le hP)
  rw [Real.exp_add (Real.log P + x + s + z),
    show Real.log P + x + s + z = Real.log P + (x + s + z) by ring,
    Real.exp_add (Real.log P), Real.exp_log hp]
  calc P * Real.exp (x + s + z) + Real.exp r
      ≤ P * Real.exp (x + s + z) + P * Real.exp (x + s + z) * E := add_le_add le_rfl h1
    _ = P * Real.exp (x + s + z) * (E + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp E) (by positivity)

/-- **Sharp quadratic-mean (RMS) bound on any truncated `subprogram` of length `g₀ ≤ L`**:
direct truncated analogue of `NominalWidth.nominal_moment` (`C1:rms`, `spectral-main.tex` L8709). -/
theorem subprogram_nominal_moment
    {k e L J M R D : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ η : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)} {I : Sector}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I) (n : ℕ)
    (shift : LeafPath tree → ℝ) (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k + 1))
    {g₀ : ℕ} (hg₀ : g₀ ≤ L) (p : LeafPath tree)
    (hε : 2 * ε ≤ 1) (hC : 0 ≤ C₀) (hL : (L : ℝ) = G)
    (hscale : ε = Real.exp (-((Real.log G) ^ 2))) (hW : W = ((k : ℝ) + 2) * (Real.log G) ^ 8)
    (hw : G ^ 90 ≤ a.width n) :
    let xs := subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree) shift candidate symbol g₀
    let Ω := p.share * a.width n + subNominalLength U symbol g₀ hg₀ p / (e : ℝ)
    packetRms (finishAt xs (rawState a ta n)) (fun j => (p, j)) ≤
      Real.exp (Ω + sphereTerm K + a.ε + momentError K k e C₀ p G) := by
  intro xs Ω
  let row : Fin a.q → LeafPath tree × Fin a.q := fun j => (p, j)
  have hmask : ∀ r ∈ xs, ∀ f i, r.active f (row i) ↔ r.active f (row 0) := by
    intro r hr f i
    have hr_prog : r ∈ program U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree) shift candidate symbol :=
      List.mem_of_mem_take hr
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hr_prog
    rfl
  have hsteps : (costSteps xs : ℝ) ≤ maxSteps (LeafPath tree × Fin e) k e G := by
    refine (Nat.cast_le.mpr (costSteps_le xs)).trans ?_
    rw [Nat.cast_mul, subprogram_length U _ _ _ _ hg₀]
    have hgG : (g₀ : ℝ) ≤ G := by rw [← hL]; exact_mod_cast hg₀
    exact mul_le_mul_of_nonneg_right hgG (Nat.cast_nonneg _)
  have hw0 : 0 ≤ W + 1 :=
    (U.Z.p (some 0)).toRawSplit.lp_pos.le.trans ((prime_limits U hε).2 0)
  have hc : 0 ≤ Real.log 2 + C₀ + Real.log (digitConstant K) + (W + 1) :=
    add_nonneg (add_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) hC)
      (Real.log_nonneg (one_le_digitConstant K))) hw0
  have hrms1 :
      packetRms (finishAt xs (rawState a ta n)) row ≤
        ((signedProduct xs (p, 0)).natAbs : ℝ) * packetRms (rawState a ta n) row +
          Real.exp (maxSteps (LeafPath tree × Fin e) k e G *
            (Real.log 2 + C₀ + Real.log (digitConstant K) + (W + 1))) := by
    refine (finishAt_rms_sharp xs (rawState a ta n) row 0 hmask hε hC).trans ?_
    exact add_le_add le_rfl ((sub_le_self _ (Nat.cast_nonneg _)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsteps hc)))
  let P_val : ℝ := ((signedProduct xs (p, 0)).natAbs : ℝ)
  have hP1 : 1 ≤ P_val := by unfold P_val; exact_mod_cast signedProduct_pos xs (p, 0)
  have hrms2 :
      packetRms (finishAt xs (rawState a ta n)) row ≤
        Real.exp (Real.log P_val + p.share * a.width n + sphereTerm K + a.ε +
          rmsError K k e C₀ p G) := by
    refine hrms1.trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left (raw_rms a ta n p) (Nat.cast_nonneg _)) le_rfl).trans ?_
    have habs := absorb_digits_sub hP1 (mul_le_mul_of_nonneg_left hw p.share_pos.le) a.hε.le
      (s := sphereTerm K)
      (r := maxSteps (LeafPath tree × Fin e) k e G * (Real.log 2 + C₀ + Real.log (digitConstant K) + (W + 1)))
    refine habs.trans (le_of_eq ?_)
    congr 1; unfold rmsError; rw [hW]
  have hlogP := (log_signedProduct_subprogram_bounds U
    (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree) shift candidate symbol hg₀ hL hscale (p, 0)).2
  refine hrms2.trans (Real.exp_le_exp.mpr ?_)
  dsimp only [Ω, momentError, P_val]
  linarith only [hlogP]

/-- Exact nominal old-marker log-length on leaf `p` through selected stage `g₀ < L`
(all `g₀` earlier levels plus the constant one-level filler length at `l_sel`), independent of the
symbol at `l_sel`! -/
def oldNominalLen
    {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (symbol : Fin L → Fin (k + 1)) (g₀ : ℕ) (hg₀ : g₀ < L) (p : LeafPath tree) : ℝ :=
  ((g₀ + 1 : ℕ) : ℝ) * oneLevelFillerLength U p +
    ∑ j : Fin g₀, ∑ j_e : Fin e,
      ∑ D ∈ A (p, j_e) (symbol (levelOf L ⟨j.val, lt_trans j.isLt hg₀⟩)).val, D.len

/-- Per-leaf sum of `patternOfSlots` lengths equals `leafWeight slots i p`. -/
lemma patternOfSlots_leaf_sum_len {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k e : ℕ}
    (σ : Fin e ≃ Gal(K/ℚ)) (slots : ι_s → MarkingSlot K tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (i : Fin k) (p : LeafPath tree) :
    (∑ j_e : Fin e, ∑ D ∈ patternOfSlots σ slots (p, j_e) (i.val + 1), D.len) =
      leafWeight slots i p := by
  have hterm (j_e : Fin e) :
      (∑ D ∈ patternOfSlots σ slots (p, j_e) (i.val + 1), D.len) =
        ∑ u ∈ Finset.univ.filter (fun u : ι_s => (slots u).g = σ j_e ∧ (slots u).marked i p = true),
          (slots u).band.len := by
    unfold patternOfSlots
    dsimp only
    rw [dite_eq_left ⟨Nat.succ_pos i.val, i.isLt⟩, Finset.sum_image]
    · congr 1
    · intro u₁ hu₁ u₂ hu₂ heq
      by_contra hne
      have hg_eq : (slots u₁).g = (slots u₂).g :=
        (Finset.mem_filter.mp hu₁).2.1.trans (Finset.mem_filter.mp hu₂).2.1.symm
      have hdis := hdisj u₁ u₂ hne hg_eq
      have hlo_eq : (slots u₁).band.lo = (slots u₂).band.lo := congrArg Band.lo heq
      exact Set.disjoint_left.mp hdis (slots u₁).band.lo_mem (hlo_eq ▸ (slots u₂).band.lo_mem)
  simp_rw [hterm]
  rw [← Finset.sum_biUnion]
  · unfold leafWeight
    rw [← Finset.sum_filter]
    congr 1
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    constructor
    · rintro ⟨_, _, hm⟩; exact hm
    · intro hm; exact ⟨σ.symm (slots u).g, (σ.apply_symm_apply _).symm, hm⟩
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    exact hne (σ.injective ((Finset.mem_filter.mp hu₁).2.1.symm.trans (Finset.mem_filter.mp hu₂).2.1))

/-- Exact selected-level split of `subNominalLength`:
- for `symbol l_sel = i + 1` (`i : Fin k`), `subNominalLength = oldNominalLen + leafWeight slots i p`;
- for `symbol l_sel = 0`, `subNominalLength = oldNominalLen`. -/
theorem subNominalLength_selected_decomp
    {ι_s : Type*} [Fintype ι_s] {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {σ : Fin e ≃ Gal(K/ℚ)}
    (slots : ι_s → MarkingSlot K tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (U : CorrectedAssembly (patternOfSlots σ slots) k L J bad (fun a => runAut (σ a.2)) σ
      M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (symbol : Fin L → Fin (k + 1)) {g₀ : ℕ} (hg₀ : g₀ < L) (p : LeafPath tree) :
    subNominalLength U symbol (g₀ + 1) hg₀ p =
      oldNominalLen U symbol g₀ hg₀ p +
        if h : 0 < (symbol (levelOf L ⟨g₀, hg₀⟩)).val then
          leafWeight slots ⟨(symbol (levelOf L ⟨g₀, hg₀⟩)).val - 1, by
            have := (symbol (levelOf L ⟨g₀, hg₀⟩)).isLt; omega⟩ p
        else 0 := by
  unfold subNominalLength oldNominalLen
  rw [Fin.sum_univ_castSucc, add_assoc]
  congr 1
  congr 1
  dsimp only [Fin.val_last]
  split_ifs with h
  · let i : Fin k := ⟨(symbol (levelOf L ⟨g₀, hg₀⟩)).val - 1, by
      have := (symbol (levelOf L ⟨g₀, hg₀⟩)).isLt; omega⟩
    have hval : (symbol (levelOf L ⟨g₀, hg₀⟩)).val = i.val + 1 := by dsimp only [i]; omega
    exact (Finset.sum_congr rfl fun j_e _ => by rw [hval]).trans
      (patternOfSlots_leaf_sum_len σ slots hdisj i p)
  · have hval : (symbol (levelOf L ⟨g₀, hg₀⟩)).val = 0 := by omega
    rw [hval]
    refine Finset.sum_eq_zero fun j_e _ => ?_
    simp [patternOfSlots]

end SubprogramRms

/-! ## Section 3 · Exact Subprogram Marker Split (`T_old_marks + T_curr_marks`) -/

section SubprogramMarkerSplit

variable {K : Type} [Field K] [NumberField K]

/-- `logBand x u ε` equals `enlargeBand ε hε (logBand x u 0)` for `u > 0` and `ε ≥ 0`. -/
lemma logBand_eq_enlargeBand {x u ε : ℝ} (hu : 0 < u) (hε : 0 ≤ ε) :
    logBand x u ε = enlargeBand ε hε (logBand x u 0) := by
  apply Band.ext
  · rw [logBand_lo x hu hε]
    change Real.exp (x - ε) = Real.exp (-ε) * (logBand x u 0).lo
    rw [logBand_lo x hu le_rfl, sub_zero, ← Real.exp_add]
    congr 1; ring
  · rw [logBand_hi x hu hε]
    change Real.exp (x + u + ε) = Real.exp ε * (logBand x u 0).hi
    rw [logBand_hi x hu le_rfl, add_zero, ← Real.exp_add]
    congr 1; ring

/-- Exact additive sum of any marker functional over `(r.result xs a).R y` for `xs.Nodup`, via `Row.sum_flattened`. -/
lemma sum_result_markers {F Y Z : Type} [Fintype F] [Fintype Y] [AddCommMonoid Z]
    {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u₀ v₀ τ ξ W G ε}
    (r : CorrectedRoute U Y) (xs : List (RunKey F k e)) (hnodup : xs.Nodup)
    (a : MarkerState K Y) (y : Y) (f : Marker K → Z) :
    ∑ z : Fin ((r.result xs a).R y).n, f (((r.result xs a).R y).old z) =
      (∑ z : Fin (a.R y).n, f ((a.R y).old z)) +
        (∑ key ∈ xs.toFinset, if r.active key.1.1 y then f ⟨(g key.1.1).toRingHom, r.single key⟩ else 0) +
        ∑ j_e : Fin e, ∑ idx ∈ Finset.range
          (assigned U.Z.P U.Z.t r.level r.candidate r.symbol.val r.source r.shift ε y j_e).n,
            f ⟨(runAut (σ j_e)).toRingHom,
              (assigned U.Z.P U.Z.t r.level r.candidate r.symbol.val r.source r.shift ε y j_e).D idx⟩ := by
  induction xs generalizing a with
  | nil =>
    simp only [CorrectedRoute.result, List.toFinset_nil, Finset.sum_empty, add_zero]
    change ∑ z, f (((r.prepare none a).R y).flattened z) = _
    rw [Row.sum_flattened]
    rfl
  | cons key xs ih =>
    rw [List.nodup_cons] at hnodup
    have hnotmem : key ∉ xs.toFinset := by simpa only [List.mem_toFinset] using hnodup.1
    change ∑ z : Fin ((r.result xs (r.After a key)).R y).n, f (((r.result xs (r.After a key)).R y).old z) = _
    rw [List.toFinset_cons, Finset.sum_insert hnotmem, ih hnodup.2 (r.After a key)]
    have hafter :
        ∑ z : Fin ((r.After a key).R y).n, f (((r.After a key).R y).old z) =
        (∑ z : Fin (a.R y).n, f ((a.R y).old z)) +
          if r.active key.1.1 y then f ⟨(g key.1.1).toRingHom, r.single key⟩ else 0 := by
      change ∑ z, f (((r.prepare (some key) a).R y).flattened z) = _
      rw [Row.sum_flattened]
      congr 1
      change ∑ j : Fin (if r.active key.1.1 y then 1 else 0),
          ∑ _i ∈ ({0} : Finset ℕ), f ⟨(g key.1.1).toRingHom, r.single key⟩ = _
      by_cases hact : r.active key.1.1 y
      · simp [hact]
      · simp [hact]
    rw [hafter]
    ac_rfl

/-- Exact additive sum of any marker functional across one completed level `atLevel U ... l`
on leaf `(p, d)` (`shift p = log p.share`): splits cleanly into:
1. the old markers of `a`,
2. ALL fillers `fi ∈ (U.Z.P (p, j_e)).pieces e k` (independent of `symbol l` and `candidate l`!),
3. the pattern tiles `D ∈ A (p, j_e) (symbol l).val` at `t (l, .inl (candidate l)) + θ + log D.lo`! -/
lemma sum_atLevel_endAt_markers {Y Z : Type} [Fintype Y] [AddCommMonoid Z]
    {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (leaf : Y → LeafPath tree) (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k + 1))
    (l : Fin L) (a : MarkerState K Y) (y : Y) (hε : 0 ≤ ε) (f : Marker K → Z) :
    let r := atLevel U leaf (fun p => Real.log p.share) candidate symbol l
    let κ_l : ℝ := Real.exp (U.Z.t (l, .inl (candidate l)) + θ)
    ∑ z : Fin ((r.endAt a).R y).n, f (((r.endAt a).R y).old z) =
      (∑ z : Fin (a.R y).n, f ((a.R y).old z)) +
        (∑ j_e : Fin e, ∑ fi ∈ (U.Z.P (leaf y, j_e)).pieces e k,
          f ⟨(runAut (σ j_e)).toRingHom,
            enlargeBand ε hε (logBand (Schedule.start U.Z.P U.Z.t l (leaf y, j_e) fi +
              Real.log (leaf y).share) ((U.Z.P (leaf y, j_e)).width fi) 0)⟩) +
        (∑ j_e : Fin e, ∑ D ∈ A (leaf y, j_e) (symbol l).val,
          f ⟨(runAut (σ j_e)).toRingHom,
            enlargeBand ε hε ((D.scale κ_l (Real.exp_pos _)).scale (leaf y).share (leaf y).share_pos)⟩) := by
  intro r κ_l
  have hnodup : r.order.Nodup := (U.ordered_level r.level r.symbol).choose_spec.1
  have hres := sum_result_markers r r.order hnodup a y f
  change ∑ z : Fin ((r.result r.order a).R y).n, f (((r.result r.order a).R y).old z) = _
  rw [hres, r.order_set]
  have hs_le : (symbol l).val ≤ k := Nat.le_of_lt_succ (symbol l).isLt
  have hact_iff (f_p : LeafPath tree × Fin e) : r.active f_p y ↔ f_p.1 = leaf y := by
    constructor
    · rintro ⟨j_e, hj⟩; exact (congrArg Prod.fst hj).symm
    · intro h; refine ⟨f_p.2, Prod.ext h.symm rfl⟩
  -- Rewrite the singleton sum over `runSet` into `∑ j_e, ∑ fi ∈ remaining ...`.
  have hsing_eq :
      (∑ key ∈ runSet (LeafPath tree × Fin e) k e (symbol l).val,
        if r.active key.1.1 y then f ⟨(runAut (σ key.1.1.2)).toRingHom, r.single key⟩ else 0) =
      ∑ j_e : Fin e, ∑ fi ∈ remaining U.Z.P e (symbol l).val (leaf y, j_e),
        f ⟨(runAut (σ j_e)).toRingHom,
          enlargeBand ε hε (logBand (Schedule.start U.Z.P U.Z.t l (leaf y, j_e) fi +
            Real.log (leaf y).share) ((U.Z.P (leaf y, j_e)).width fi) 0)⟩ := by
    unfold runSet
    rw [Finset.sum_product, Finset.sum_product, Fintype.sum_prod_type]
    have hcollapse :
        (∑ p : LeafPath tree, ∑ j_e : Fin e,
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => (symbol l).val ≤ i.val),
            ∑ q : Fin e,
              if r.active (p, j_e) y then
                f ⟨(runAut (σ j_e)).toRingHom, r.single (((p, j_e), i), q)⟩
              else 0) =
        ∑ j_e : Fin e,
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => (symbol l).val ≤ i.val),
            ∑ q : Fin e,
              f ⟨(runAut (σ j_e)).toRingHom, r.single (((leaf y, j_e), i), q)⟩ := by
      have hterm (p : LeafPath tree) :
          (∑ j_e : Fin e, ∑ i ∈ Finset.univ.filter (fun i : Fin k => (symbol l).val ≤ i.val),
            ∑ q : Fin e,
              if r.active (p, j_e) y then
                f ⟨(runAut (σ j_e)).toRingHom, r.single (((p, j_e), i), q)⟩
              else 0) =
          if p = leaf y then
            ∑ j_e : Fin e, ∑ i ∈ Finset.univ.filter (fun i : Fin k => (symbol l).val ≤ i.val),
              ∑ q : Fin e, f ⟨(runAut (σ j_e)).toRingHom, r.single (((leaf y, j_e), i), q)⟩
          else 0 := by
        by_cases hp : p = leaf y
        · subst hp
          rw [ite_eq_left rfl]
          refine Finset.sum_congr rfl fun j_e _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun q _ => ?_
          rw [ite_eq_left ((hact_iff (leaf y, j_e)).mpr rfl)]
        · rw [ite_eq_right hp]
          refine Finset.sum_eq_zero fun j_e _ => Finset.sum_eq_zero fun i _ =>
            Finset.sum_eq_zero fun q _ => ?_
          rw [ite_eq_right (mt (hact_iff (p, j_e)).mp hp)]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hcollapse]
    refine Finset.sum_congr rfl fun j_e _ => ?_
    rw [← Finset.sum_product']
    refine Finset.sum_nbij
      (fun iq : Fin k × Fin e => (Sum.inr (iq.1.val, iq.2) : Filler e))
      ?_ ?_ ?_ ?_
    · intro iq hiq
      rw [mem_remaining]
      have hmem := (Finset.mem_product.mp hiq).1
      exact ⟨(iq.1.val, iq.2), rfl, (Finset.mem_filter.mp hmem).2, iq.1.isLt⟩
    · intro a₁ _ a₂ _ h
      have h1 := Sum.inr.inj h
      exact Prod.ext (Fin.ext (Prod.mk.inj h1).1) (Prod.mk.inj h1).2
    · intro fi hfi
      obtain ⟨rp, rfl, hge, hlt⟩ := (mem_remaining (P := U.Z.P) (leaf y, j_e) fi).mp hfi
      refine ⟨(⟨rp.1, hlt⟩, rp.2), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hge⟩, Finset.mem_univ _⟩, rfl⟩
    · intro iq hiq
      have hfi : (Sum.inr (iq.1.val, iq.2) : Filler e) ∈ (U.Z.P (leaf y, j_e)).pieces e k := by
        have hrem : (Sum.inr (iq.1.val, iq.2) : Filler e) ∈ remaining U.Z.P e (symbol l).val (leaf y, j_e) := by
          rw [mem_remaining]
          exact ⟨(iq.1.val, iq.2), rfl, (Finset.mem_filter.mp (Finset.mem_product.mp hiq).1).2, iq.1.isLt⟩
        exact (Finset.mem_sdiff.mp hrem).1
      have hw_pos : 0 < (U.Z.P (leaf y, j_e)).width (.inr (iq.1.val, iq.2)) :=
        ((U.Z.P (leaf y, j_e)).piece_bounds U.Z.placed.degree le_rfl _ hfi).1
      have hstart : Schedule.start U.Z.P U.Z.t l (leaf y, j_e) (.inr (iq.1.val, iq.2)) =
          U.Z.t (l, .inr ⟨(leaf y, j_e), ⟨.inr (iq.1.val, iq.2), hfi⟩⟩) := dite_eq_left hfi
      have hband : r.single (((leaf y, j_e), iq.1), iq.2) =
          enlargeBand ε hε (logBand (Schedule.start U.Z.P U.Z.t l (leaf y, j_e) (.inr (iq.1.val, iq.2)) +
            Real.log (leaf y).share) ((U.Z.P (leaf y, j_e)).width (.inr (iq.1.val, iq.2))) 0) := by
        rw [hstart]
        change logBand (U.Z.t (l, .inr ⟨(leaf y, j_e), ⟨.inr (iq.1.val, iq.2), hfi⟩⟩) +
            Real.log (leaf y).share) ((U.Z.P (leaf y, j_e)).width (.inr (iq.1.val, iq.2))) ε = _
        exact logBand_eq_enlargeBand hw_pos hε
      rw [hband]
  -- Rewrite the completion sum over `assigned` into pattern tiles + active filler tiles!
  have hcomp_eq :
      (∑ j_e : Fin e, ∑ idx ∈ Finset.range
          (assigned U.Z.P U.Z.t r.level r.candidate r.symbol.val r.source r.shift ε y j_e).n,
        f ⟨(runAut (σ j_e)).toRingHom,
          (assigned U.Z.P U.Z.t r.level r.candidate r.symbol.val r.source r.shift ε y j_e).D idx⟩) =
      (∑ j_e : Fin e, ∑ fi ∈ (U.Z.P (leaf y, j_e)).pieces e (symbol l).val,
        f ⟨(runAut (σ j_e)).toRingHom,
          enlargeBand ε hε (logBand (Schedule.start U.Z.P U.Z.t l (leaf y, j_e) fi +
            Real.log (leaf y).share) ((U.Z.P (leaf y, j_e)).width fi) 0)⟩) +
      (∑ j_e : Fin e, ∑ D ∈ A (leaf y, j_e) (symbol l).val,
        f ⟨(runAut (σ j_e)).toRingHom,
          enlargeBand ε hε ((D.scale κ_l (Real.exp_pos _)).scale (leaf y).share (leaf y).share_pos)⟩) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j_e _ => ?_
    change ∑ idx ∈ Finset.range
        ((U.Z.P (leaf y, j_e)).completion (symbol l).val (U.Z.t (l, .inl (candidate l)))
          (Schedule.start U.Z.P U.Z.t l (leaf y, j_e)) (Real.log (leaf y).share) ε).n,
        f ⟨(runAut (σ j_e)).toRingHom,
          ((U.Z.P (leaf y, j_e)).completion (symbol l).val (U.Z.t (l, .inl (candidate l)))
            (Schedule.start U.Z.P U.Z.t l (leaf y, j_e)) (Real.log (leaf y).share) ε).D idx⟩ = _
    unfold TilingPlan.completion
    rw [BandFamily.sum_enc _ _ (fun D => f ⟨(runAut (σ j_e)).toRingHom, D⟩)]
    rw [TilingPlan.tiles, Finset.sum_disjSum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun fi hfi => ?_
      have hfi_k : fi ∈ (U.Z.P (leaf y, j_e)).pieces e k :=
        (U.Z.P (leaf y, j_e)).pieces_mono e hs_le hfi
      have hw_pos : 0 < (U.Z.P (leaf y, j_e)).width fi :=
        ((U.Z.P (leaf y, j_e)).piece_bounds U.Z.placed.degree le_rfl _ hfi_k).1
      change f ⟨(runAut (σ j_e)).toRingHom,
        logBand (Schedule.start U.Z.P U.Z.t l (leaf y, j_e) fi + Real.log (leaf y).share)
          ((U.Z.P (leaf y, j_e)).width fi) ε⟩ = _
      rw [logBand_eq_enlargeBand hw_pos hε]
    · have hact := U.Z.actual (leaf y, j_e) (symbol l).val hs_le
      rw [hact.1]
      refine (Finset.sum_image ?_).trans (Finset.sum_congr rfl fun D hD => ?_)
      · exact Finset.card_image_iff.mp (hact.1 ▸ hact.2.2.1)
      · have hlen_eq : ((U.Z.P (leaf y, j_e)).size (symbol l).val (.inl (θ + Real.log D.lo) : Tile e)) = D.len :=
          hact.2.1 D hD
        have hband_eq :
            logBand (placedStart (U.Z.t (l, .inl (candidate l)))
                (Schedule.start U.Z.P U.Z.t l (leaf y, j_e)) (.inl (θ + Real.log D.lo) : Tile e) +
                Real.log (leaf y).share)
              ((U.Z.P (leaf y, j_e)).size (symbol l).val (.inl (θ + Real.log D.lo) : Tile e)) ε =
            enlargeBand ε hε ((D.scale κ_l (Real.exp_pos _)).scale (leaf y).share (leaf y).share_pos) := by
          rw [hlen_eq]
          apply Band.ext
          · rw [logBand_lo _ (Band.len_pos D) hε]
            change Real.exp (U.Z.t (l, .inl (candidate l)) + (θ + Real.log D.lo) + Real.log (leaf y).share - ε) =
              Real.exp (-ε) * ((leaf y).share * (Real.exp (U.Z.t (l, .inl (candidate l)) + θ) * D.lo))
            rw [show U.Z.t (l, .inl (candidate l)) + (θ + Real.log D.lo) + Real.log (leaf y).share - ε =
                (-ε) + (Real.log (leaf y).share + ((U.Z.t (l, .inl (candidate l)) + θ) + Real.log D.lo)) by ring,
              Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (leaf y).share_pos, Real.exp_log D.pos]
          · rw [logBand_hi _ (Band.len_pos D) hε, Band.len_eq]
            change Real.exp (U.Z.t (l, .inl (candidate l)) + (θ + Real.log D.lo) + Real.log (leaf y).share +
                (Real.log D.hi - Real.log D.lo) + ε) =
              Real.exp ε * ((leaf y).share * (Real.exp (U.Z.t (l, .inl (candidate l)) + θ) * D.hi))
            rw [show U.Z.t (l, .inl (candidate l)) + (θ + Real.log D.lo) + Real.log (leaf y).share +
                (Real.log D.hi - Real.log D.lo) + ε =
                ε + (Real.log (leaf y).share + ((U.Z.t (l, .inl (candidate l)) + θ) + Real.log D.hi)) by ring,
              Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (leaf y).share_pos, Real.exp_log D.hi_pos]
        change f ⟨(runAut (σ j_e)).toRingHom, _⟩ = _
        rw [hband_eq]
  -- Combine `remaining` + `pieces e (symbol l)` = `pieces e k`!
  have hfill_comb :
      (∑ j_e : Fin e, ∑ fi ∈ remaining U.Z.P e (symbol l).val (leaf y, j_e),
        f ⟨(runAut (σ j_e)).toRingHom,
          enlargeBand ε hε (logBand (Schedule.start U.Z.P U.Z.t l (leaf y, j_e) fi +
            Real.log (leaf y).share) ((U.Z.P (leaf y, j_e)).width fi) 0)⟩) +
      (∑ j_e : Fin e, ∑ fi ∈ (U.Z.P (leaf y, j_e)).pieces e (symbol l).val,
        f ⟨(runAut (σ j_e)).toRingHom,
          enlargeBand ε hε (logBand (Schedule.start U.Z.P U.Z.t l (leaf y, j_e) fi +
            Real.log (leaf y).share) ((U.Z.P (leaf y, j_e)).width fi) 0)⟩) =
      ∑ j_e : Fin e, ∑ fi ∈ (U.Z.P (leaf y, j_e)).pieces e k,
        f ⟨(runAut (σ j_e)).toRingHom,
          enlargeBand ε hε (logBand (Schedule.start U.Z.P U.Z.t l (leaf y, j_e) fi +
            Real.log (leaf y).share) ((U.Z.P (leaf y, j_e)).width fi) 0)⟩ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j_e _ => ?_
    have hsub := (U.Z.P (leaf y, j_e)).pieces_mono e hs_le
    rw [remaining, Finset.sum_sdiff hsub]
  change (∑ z : Fin (a.R y).n, f ((a.R y).old z)) +
      (∑ key ∈ runSet (LeafPath tree × Fin e) k e (symbol l).val,
        if r.active key.1.1 y then f ⟨(runAut (σ key.1.1.2)).toRingHom, r.single key⟩ else 0) + _ = _
  rw [hsing_eq, hcomp_eq, ← add_assoc, add_assoc (∑ z : Fin (a.R y).n, _), hfill_comb]

/-- Nominal old-marker index type for a packet at stage `g₀ < L` on leaf `p`, depending ONLY on
`(U, symbol_earlier, p)` (completely independent of the symbol at the selected level `l_sel`!). -/
def SubOldIdx
    {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (symbol : Fin L → Fin (k + 1)) (g₀ : ℕ) (hg₀ : g₀ < L) (p : LeafPath tree) : Type :=
  (Σ _j : Fin (g₀ + 1), Σ j_e : Fin e, {fi : Filler e // fi ∈ (U.Z.P (p, j_e)).pieces e k}) ⊕
  (Σ j : Fin g₀, Σ j_e : Fin e,
    {D : Band // D ∈ A (p, j_e) (symbol (levelOf L ⟨j.val, lt_trans j.isLt hg₀⟩)).val})

noncomputable instance SubOldIdx.fintype
    {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (symbol : Fin L → Fin (k + 1)) (g₀ : ℕ) (hg₀ : g₀ < L) (p : LeafPath tree) :
    Fintype (SubOldIdx U symbol g₀ hg₀ p) := by
  unfold SubOldIdx; infer_instance

/-- Galois automorphism label of an old marker `o : SubOldIdx`. -/
def subOldGal
    {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (symbol : Fin L → Fin (k + 1)) (g₀ : ℕ) (hg₀ : g₀ < L) (p : LeafPath tree)
    (o : SubOldIdx U symbol g₀ hg₀ p) : Gal(K / ℚ) :=
  match o with
  | .inl ⟨_, j_e, _⟩ => σ j_e
  | .inr ⟨_, j_e, _⟩ => σ j_e

/-- Nominal band (in absolute frequency, BEFORE `ε`-enlargement) of an old marker `o : SubOldIdx`. -/
def subOldBandNom
    {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k + 1)) (g₀ : ℕ) (hg₀ : g₀ < L)
    (p : LeafPath tree) (o : SubOldIdx U symbol g₀ hg₀ p) : Band :=
  match o with
  | .inl ⟨j, j_e, fi⟩ =>
    let l := levelOf L ⟨j.val, Nat.lt_of_lt_of_le j.isLt hg₀⟩
    logBand (Schedule.start U.Z.P U.Z.t l (p, j_e) fi.1 + Real.log p.share)
      ((U.Z.P (p, j_e)).width fi.1) 0
  | .inr ⟨j, _, D⟩ =>
    let l := levelOf L ⟨j.val, lt_trans j.isLt hg₀⟩
    (D.1.scale (Real.exp (U.Z.t (l, .inl (candidate l)) + θ)) (Real.exp_pos _)).scale
      p.share p.share_pos

/-- **Master Subprogram Marker Decomposition (`sum_subprogram_markers_split`)**:
for ANY `g₀ < L` and ANY `AddCommMonoid Z`, summing `f` over all markers in
`(finishAt (subprogram ... (g₀ + 1)) (rawState a ta n)).R (p, d)` splits EXACTLY into:
1. the old markers indexed by `o : SubOldIdx U symbol g₀ hg₀ p`, with band
   `enlargeBand ε hε (subOldBandNom U candidate symbol g₀ hg₀ p o)`, PLUS
2. the current pattern markers at `l_sel = levelOf L ⟨g₀, hg₀⟩` (`D ∈ patternOfSlots σ slots (p, j_e) (symbol l_sel).val`)! -/
theorem sum_subprogram_markers_split {Z : Type} [AddCommMonoid Z]
    {ι_s : Type*} [Fintype ι_s] {k e L J M R D : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ η : ℝ}
    {bad : Finset ℕ} {tree : GateTree} {σ : Fin e ≃ Gal(K/ℚ)} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (U : CorrectedAssembly (patternOfSlots σ slots) k L J bad (fun a => runAut (σ a.2)) σ
      M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I) (n : ℕ)
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k + 1))
    {g₀ : ℕ} (hg₀ : g₀ < L) (hε : 0 ≤ ε) (p : LeafPath tree) (d : Fin a.q)
    (f : Marker K → Z) :
    let x' := finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
      (fun q => Real.log q.share) candidate symbol (g₀ + 1)) (rawState a ta n)
    let l_sel := levelOf L ⟨g₀, hg₀⟩
    let κ₀ := Real.exp (U.Z.t (l_sel, .inl (candidate l_sel)) + θ)
    ∑ z : Fin (x'.R (p, d)).n, f ((x'.R (p, d)).old z) =
      (∑ o : SubOldIdx U symbol g₀ hg₀ p,
        f ⟨(runAut (subOldGal U symbol g₀ hg₀ p o)).toRingHom,
          enlargeBand ε hε (subOldBandNom U candidate symbol g₀ hg₀ p o)⟩) +
      if h : 0 < (symbol l_sel).val then
        ∑ u ∈ Finset.univ.filter (fun u : ι_s =>
            (slots u).marked ⟨(symbol l_sel).val - 1, by
              have := (symbol l_sel).isLt; omega⟩ p = true),
          f ⟨(runAut (slots u).g).toRingHom,
            enlargeBand ε hε (((slots u).band.scale κ₀ (Real.exp_pos _)).scale p.share p.share_pos)⟩
      else 0 := by
  intro x' l_sel κ₀
  -- First prove the general `m ≤ L` induction on `m` for `subprogram ... m`!
  have hind : ∀ (m : ℕ) (hm : m ≤ L),
      let xm := finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun q => Real.log q.share) candidate symbol m) (rawState a ta n)
      ∑ z : Fin (xm.R (p, d)).n, f ((xm.R (p, d)).old z) =
        (∑ j : Fin m, ∑ j_e : Fin e, ∑ fi ∈ (U.Z.P (p, j_e)).pieces e k,
          f ⟨(runAut (σ j_e)).toRingHom,
            enlargeBand ε hε (logBand (Schedule.start U.Z.P U.Z.t
              (levelOf L ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) (p, j_e) fi + Real.log p.share)
              ((U.Z.P (p, j_e)).width fi) 0)⟩) +
        (∑ j : Fin m, ∑ j_e : Fin e,
          ∑ B ∈ patternOfSlots σ slots (p, j_e)
            (symbol (levelOf L ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)).val,
          f ⟨(runAut (σ j_e)).toRingHom,
            enlargeBand ε hε ((B.scale
              (Real.exp (U.Z.t (levelOf L ⟨j.val, lt_of_lt_of_le j.isLt hm⟩,
                .inl (candidate (levelOf L ⟨j.val, lt_of_lt_of_le j.isLt hm⟩))) + θ))
              (Real.exp_pos _)).scale p.share p.share_pos)⟩) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [subprogram, finishAt, rawState]
      rfl
    | succ m ih =>
      intro hm
      have hm_lt : m < L := Nat.lt_of_succ_le hm
      dsimp only
      rw [subprogram_succ U _ _ candidate symbol hm_lt, finishAt_append_singleton,
        sum_atLevel_endAt_markers U Prod.fst candidate symbol (levelOf L ⟨m, hm_lt⟩) _ (p, d) hε f,
        ih (Nat.le_of_succ_le hm)]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      ac_rfl
  have hm := hind (g₀ + 1) hg₀
  dsimp only at hm
  rw [hm]
  conv_lhs => rhs; rw [Fin.sum_univ_castSucc (n := g₀)]
  -- Match the first two sums with `SubOldIdx` and the last term with `slots`!
  have hold_eq :
      (∑ o : SubOldIdx U symbol g₀ hg₀ p,
        f ⟨(runAut (subOldGal U symbol g₀ hg₀ p o)).toRingHom,
          enlargeBand ε hε (subOldBandNom U candidate symbol g₀ hg₀ p o)⟩) =
      (∑ j : Fin (g₀ + 1), ∑ j_e : Fin e, ∑ fi ∈ (U.Z.P (p, j_e)).pieces e k,
        f ⟨(runAut (σ j_e)).toRingHom,
          enlargeBand ε hε (logBand (Schedule.start U.Z.P U.Z.t
            (levelOf L ⟨j.val, Nat.lt_of_lt_of_le j.isLt hg₀⟩) (p, j_e) fi + Real.log p.share)
            ((U.Z.P (p, j_e)).width fi) 0)⟩) +
      (∑ j : Fin g₀, ∑ j_e : Fin e,
        ∑ B ∈ patternOfSlots σ slots (p, j_e)
          (symbol (levelOf L ⟨j.val, lt_trans j.isLt hg₀⟩)).val,
        f ⟨(runAut (σ j_e)).toRingHom,
          enlargeBand ε hε ((B.scale
            (Real.exp (U.Z.t (levelOf L ⟨j.val, lt_trans j.isLt hg₀⟩,
              .inl (candidate (levelOf L ⟨j.val, lt_trans j.isLt hg₀⟩))) + θ))
            (Real.exp_pos _)).scale p.share p.share_pos)⟩) := by
    unfold SubOldIdx
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j_e _ => ?_
      exact Finset.sum_coe_sort ((U.Z.P (p, j_e)).pieces e k) (fun fi =>
        f ⟨(runAut (σ j_e)).toRingHom,
          enlargeBand ε hε (logBand (Schedule.start U.Z.P U.Z.t
            (levelOf L ⟨j.val, Nat.lt_of_lt_of_le j.isLt hg₀⟩) (p, j_e) fi + Real.log p.share)
            ((U.Z.P (p, j_e)).width fi) 0)⟩)
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j_e _ => ?_
      exact Finset.sum_coe_sort
        (patternOfSlots σ slots (p, j_e) (symbol (levelOf L ⟨j.val, lt_trans j.isLt hg₀⟩)).val)
        (fun B => f ⟨(runAut (σ j_e)).toRingHom,
          enlargeBand ε hε ((B.scale
            (Real.exp (U.Z.t (levelOf L ⟨j.val, lt_trans j.isLt hg₀⟩,
              .inl (candidate (levelOf L ⟨j.val, lt_trans j.isLt hg₀⟩))) + θ))
            (Real.exp_pos _)).scale p.share p.share_pos)⟩)
  have hcurr_eq :
      (∑ j_e : Fin e, ∑ B ∈ patternOfSlots σ slots (p, j_e) (symbol l_sel).val,
        f ⟨(runAut (σ j_e)).toRingHom,
          enlargeBand ε hε ((B.scale κ₀ (Real.exp_pos _)).scale p.share p.share_pos)⟩) =
      if h : 0 < (symbol l_sel).val then
        ∑ u ∈ Finset.univ.filter (fun u : ι_s =>
            (slots u).marked ⟨(symbol l_sel).val - 1, by
              have := (symbol l_sel).isLt; omega⟩ p = true),
          f ⟨(runAut (slots u).g).toRingHom,
            enlargeBand ε hε (((slots u).band.scale κ₀ (Real.exp_pos _)).scale p.share p.share_pos)⟩
      else 0 := by
    split_ifs with h
    · let i : Fin k := ⟨(symbol l_sel).val - 1, by have := (symbol l_sel).isLt; omega⟩
      have hsval : (symbol l_sel).val = i.val + 1 := by dsimp only [i]; omega
      have hterm (j_e : Fin e) :
          (∑ B ∈ patternOfSlots σ slots (p, j_e) (symbol l_sel).val,
            f ⟨(runAut (σ j_e)).toRingHom,
              enlargeBand ε hε ((B.scale κ₀ (Real.exp_pos _)).scale p.share p.share_pos)⟩) =
          ∑ u ∈ Finset.univ.filter (fun u : ι_s => (slots u).g = σ j_e ∧ (slots u).marked i p = true),
            f ⟨(runAut (slots u).g).toRingHom,
              enlargeBand ε hε (((slots u).band.scale κ₀ (Real.exp_pos _)).scale p.share p.share_pos)⟩ := by
        rw [hsval]
        unfold patternOfSlots
        dsimp only
        rw [dite_eq_left ⟨Nat.succ_pos i.val, i.isLt⟩, Finset.sum_image]
        · refine Finset.sum_congr rfl fun u hu => ?_
          rw [(Finset.mem_filter.mp hu).2.1]
        · intro u₁ hu₁ u₂ hu₂ heq
          by_contra hne
          have hg_eq : (slots u₁).g = (slots u₂).g :=
            (Finset.mem_filter.mp hu₁).2.1.trans (Finset.mem_filter.mp hu₂).2.1.symm
          have hdis := hdisj u₁ u₂ hne hg_eq
          have hlo_eq : (slots u₁).band.lo = (slots u₂).band.lo := congrArg Band.lo heq
          exact Set.disjoint_left.mp hdis (slots u₁).band.lo_mem (hlo_eq ▸ (slots u₂).band.lo_mem)
      simp_rw [hterm]
      rw [← Finset.sum_biUnion]
      · congr 1
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        constructor
        · rintro ⟨_, _, hm⟩; exact hm
        · intro hm; exact ⟨σ.symm (slots u).g, (σ.apply_symm_apply _).symm, hm⟩
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        have hg1 := (Finset.mem_filter.mp hu₁).2.1
        have hg2 := (Finset.mem_filter.mp hu₂).2.1
        exact hne (σ.injective (hg1.symm.trans hg2))
    · have hsval : (symbol l_sel).val = 0 := by omega
      rw [hsval]
      refine Finset.sum_eq_zero fun j_e _ => by simp [patternOfSlots]
  rw [hold_eq, add_assoc]
  congr 1
  congr 1

/-- **Quantitative properties of `SubOldIdx` / `subOldBandNom`**:
1. Exact nominal log-length sum `∑ o, (subOldBandNom ... o).len = oldNominalLen U symbol g₀ hg₀ p`.
2. Frequency lower bound: under `log p.share + 2 * G ≤ W + 3 * G - θ` (i.e. `θ - log p.share ≤ W + G`),
   EVERY old nominal band has `κ₀ * exp G ≤ (subOldBandNom ... o).lo` (and its `ε`-enlargement has
   `κ₀ * exp (G - ε) ≤ lo`).
3. Polylog length upper bound: EVERY old nominal band has `.len ≤ W` (and positive lower bound `d_min`).
4. Global finite old-band set `allOldBands` (independent of `symbol`!) of cardinality `≤ C_old * L`. -/
theorem subOldBandNom_properties
    {ι_s : Type*} [Fintype ι_s] {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ}
    {bad : Finset ℕ} {tree : GateTree} {σ : Fin e ≃ Gal(K/ℚ)}
    (slots : ι_s → MarkingSlot K tree k)
    (U : CorrectedAssembly (patternOfSlots σ slots) k L J bad (fun a => runAut (σ a.2)) σ
      M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (candidate : Fin L → Fin J) {g₀ : ℕ} (hg₀ : g₀ < L)
    (hslot_lo : ∀ u : ι_s, 0 ≤ θ + Real.log (slots u).band.lo)
    (hslot_len : ∀ u : ι_s, (slots u).band.len ≤ W)
    (hgap_sh : ∀ p : LeafPath tree, θ - Real.log p.share ≤ W + 2 * G) :
    let l_sel := levelOf L ⟨g₀, hg₀⟩
    let κ₀ := Real.exp (U.Z.t (l_sel, .inl (candidate l_sel)) + θ)
    (∀ (symbol : Fin L → Fin (k + 1)) (p : LeafPath tree),
      (∑ o : SubOldIdx U symbol g₀ hg₀ p, (subOldBandNom U candidate symbol g₀ hg₀ p o).len) =
        oldNominalLen U symbol g₀ hg₀ p) ∧
    (∀ (symbol : Fin L → Fin (k + 1)) (p : LeafPath tree) (o : SubOldIdx U symbol g₀ hg₀ p),
      κ₀ * Real.exp G ≤ (subOldBandNom U candidate symbol g₀ hg₀ p o).lo ∧
      (subOldBandNom U candidate symbol g₀ hg₀ p o).len ≤ W) ∧
    ∃ allOld : Finset Band,
      (∀ (symbol : Fin L → Fin (k + 1)) (p : LeafPath tree) (o : SubOldIdx U symbol g₀ hg₀ p),
        subOldBandNom U candidate symbol g₀ hg₀ p o ∈ allOld) ∧
      (allOld.card : ℝ) ≤
        ((g₀ + 1 : ℕ) : ℝ) *
          (∑ p : LeafPath tree, ∑ j_e : Fin e,
            (((U.Z.P (p, j_e)).pieces e k).card +
              ∑ s : Fin (k + 1), (patternOfSlots σ slots (p, j_e) s.val).card : ℕ)) := by
  intro l_sel κ₀
  have he_pos : 0 < e := U.Z.placed.degree
  have hlen_fill (l : Fin L) (p : LeafPath tree) (j_e : Fin e)
      (fi : Filler e) (hfi : fi ∈ (U.Z.P (p, j_e)).pieces e k) :
      (logBand (Schedule.start U.Z.P U.Z.t l (p, j_e) fi + Real.log p.share)
        ((U.Z.P (p, j_e)).width fi) 0).len = (U.Z.P (p, j_e)).width fi := by
    have hw_pos : 0 < (U.Z.P (p, j_e)).width fi :=
      ((U.Z.P (p, j_e)).piece_bounds he_pos le_rfl fi hfi).1
    rw [logBand_len _ hw_pos le_rfl, mul_zero, add_zero]
  have hsum_fill (p : LeafPath tree) (j_e : Fin e) :
      (∑ fi ∈ (U.Z.P (p, j_e)).pieces e k, (U.Z.P (p, j_e)).width fi) =
        (U.Z.P (p, j_e)).free k := by
    rw [TilingPlan.pieces, Finset.sum_disjSum]
    change (∑ a ∈ (U.Z.P (p, j_e)).strip.cuts, ((U.Z.P (p, j_e)).strip.edge a - a)) +
      ∑ r ∈ runParts e k, runWidth (U.Z.P (p, j_e)).free e r.1 = (U.Z.P (p, j_e)).free k
    rw [(U.Z.P (p, j_e)).strip.total, run_sum _ _ he_pos, (U.Z.P (p, j_e)).free_zero]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Exact sum of nominal log-lengths = `oldNominalLen U symbol g₀ hg₀ p`.
    intro symbol p
    unfold SubOldIdx oldNominalLen oneLevelFillerLength
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
    congr 1
    · have hterm (j : Fin (g₀ + 1)) :
          (∑ x : Σ j_e : Fin e, {fi : Filler e // fi ∈ (U.Z.P (p, j_e)).pieces e k},
            (subOldBandNom U candidate symbol g₀ hg₀ p (.inl ⟨j, x⟩)).len) =
          ∑ j_e : Fin e, (U.Z.P (p, j_e)).free k := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun j_e _ => ?_
        dsimp only [subOldBandNom]
        rw [Finset.sum_coe_sort ((U.Z.P (p, j_e)).pieces e k) (fun fi =>
          (logBand (Schedule.start U.Z.P U.Z.t
            (levelOf L ⟨j.val, Nat.lt_of_lt_of_le j.isLt hg₀⟩) (p, j_e) fi + Real.log p.share)
            ((U.Z.P (p, j_e)).width fi) 0).len)]
        calc ∑ fi ∈ (U.Z.P (p, j_e)).pieces e k,
              (logBand (Schedule.start U.Z.P U.Z.t
                (levelOf L ⟨j.val, Nat.lt_of_lt_of_le j.isLt hg₀⟩) (p, j_e) fi + Real.log p.share)
                ((U.Z.P (p, j_e)).width fi) 0).len
            = ∑ fi ∈ (U.Z.P (p, j_e)).pieces e k, (U.Z.P (p, j_e)).width fi :=
              Finset.sum_congr rfl fun fi hfi => hlen_fill _ p j_e fi hfi
          _ = (U.Z.P (p, j_e)).free k := hsum_fill p j_e
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j_e _ => ?_
      dsimp only [subOldBandNom]
      rw [Finset.sum_coe_sort
        (patternOfSlots σ slots (p, j_e) (symbol (levelOf L ⟨j.val, lt_trans j.isLt hg₀⟩)).val)
        (fun D => ((D.scale (Real.exp (U.Z.t (levelOf L ⟨j.val, lt_trans j.isLt hg₀⟩,
            .inl (candidate (levelOf L ⟨j.val, lt_trans j.isLt hg₀⟩))) + θ)) (Real.exp_pos _)).scale
            p.share p.share_pos).len)]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [Band.len_scale, Band.len_scale]
  · -- 2. Frequency lower bound `κ₀ * exp G ≤ lo` and length upper bound `len ≤ W`.
    intro symbol p o
    cases o with
    | inl x =>
      rcases x with ⟨j, j_e, ⟨fi, hfi⟩⟩
      let l := levelOf L ⟨j.val, Nat.lt_of_lt_of_le j.isLt hg₀⟩
      have hw_bd := (U.Z.P (p, j_e)).piece_bounds he_pos le_rfl fi hfi
      have hstart : Schedule.start U.Z.P U.Z.t l (p, j_e) fi =
          U.Z.t (l, .inr ⟨(p, j_e), ⟨fi, hfi⟩⟩) := dite_eq_left hfi
      have hidx_lt : U.Z.placed.idx (l_sel, .inl (candidate l_sel)) <
          U.Z.placed.idx (l, .inr ⟨(p, j_e), ⟨fi, hfi⟩⟩) := by
        by_cases hj : j.val = g₀
        · have hl_eq : l = l_sel := by
            dsimp only [l, l_sel, levelOf]; apply Fin.ext; simp [hj]
          rw [hl_eq]
          exact U.Z.placed.order.first l_sel (candidate l_sel) _
        · have hlt : l_sel < l := by
            dsimp only [l, l_sel, levelOf]
            change L - 1 - g₀ < L - 1 - j.val
            have := j.isLt; omega
          exact U.Z.placed.order.level l_sel l _ _ hlt
      have hgap := U.Z.placed.slots.gap _ _ hidx_lt
      constructor
      · dsimp only [subOldBandNom]
        rw [logBand_lo _ hw_bd.1 le_rfl, sub_zero, hstart]
        dsimp only [κ₀]
        rw [← Real.exp_add, Real.exp_le_exp]
        have hsh := hgap_sh p
        linarith only [hgap, hsh]
      · dsimp only [subOldBandNom]
        rw [logBand_len _ hw_bd.1 le_rfl, mul_zero, add_zero]
        have hRk := U.Z.placed.fit k le_rfl
        linarith only [hw_bd.2.1, hw_bd.2.2, hRk]
    | inr x =>
      rcases x with ⟨j, j_e, ⟨D, hD⟩⟩
      let l := levelOf L ⟨j.val, lt_trans j.isLt hg₀⟩
      have hlt : l_sel < l := by
        dsimp only [l, l_sel, levelOf]
        change L - 1 - g₀ < L - 1 - j.val
        have := j.isLt; omega
      have hidx_lt : U.Z.placed.idx (l_sel, .inl (candidate l_sel)) <
          U.Z.placed.idx (l, .inl (candidate l)) :=
        U.Z.placed.order.level l_sel l _ _ hlt
      have hgap := U.Z.placed.slots.gap _ _ hidx_lt
      -- Retrieve the slot `u` witnessing `D ∈ patternOfSlots σ slots (p, j_e) s`.
      have hD_slot : ∃ u : ι_s, D = (slots u).band := by
        have hs := (symbol l).val
        cases hs_eq : (symbol l).val with
        | zero =>
          rw [hs_eq] at hD; simp [patternOfSlots] at hD
        | succ m =>
          rw [hs_eq] at hD
          unfold patternOfSlots at hD
          dsimp only at hD
          split_ifs at hD with hlt_k
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hD
            exact ⟨u, rfl⟩
          · simp at hD
      obtain ⟨u, rfl⟩ := hD_slot
      constructor
      · dsimp only [subOldBandNom]
        simp only [Band.lo_scale]
        dsimp only [κ₀]
        rw [← Real.exp_log p.share_pos, ← Real.exp_log (slots u).band.pos,
          ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have hlo_u := hslot_lo u
        have hsh := hgap_sh p
        linarith only [hgap, hlo_u, hsh]
      · dsimp only [subOldBandNom]
        rw [Band.len_scale, Band.len_scale]
        exact hslot_len u
  · -- 3. Global finite set `allOld` independent of `symbol` with `card ≤ (g₀ + 1) * C`.
    let S_fill : Finset Band :=
      Finset.univ.biUnion fun j : Fin (g₀ + 1) =>
        Finset.univ.biUnion fun p : LeafPath tree =>
          Finset.univ.biUnion fun j_e : Fin e =>
            ((U.Z.P (p, j_e)).pieces e k).image fun fi =>
              logBand (Schedule.start U.Z.P U.Z.t
                (levelOf L ⟨j.val, Nat.lt_of_lt_of_le j.isLt hg₀⟩) (p, j_e) fi + Real.log p.share)
                ((U.Z.P (p, j_e)).width fi) 0
    let S_pat : Finset Band :=
      Finset.univ.biUnion fun j : Fin g₀ =>
        Finset.univ.biUnion fun p : LeafPath tree =>
          Finset.univ.biUnion fun j_e : Fin e =>
            Finset.univ.biUnion fun s : Fin (k + 1) =>
              (patternOfSlots σ slots (p, j_e) s.val).image fun D =>
                (D.scale (Real.exp (U.Z.t (levelOf L ⟨j.val, lt_trans j.isLt hg₀⟩,
                  .inl (candidate (levelOf L ⟨j.val, lt_trans j.isLt hg₀⟩))) + θ)) (Real.exp_pos _)).scale
                  p.share p.share_pos
    refine ⟨S_fill ∪ S_pat, ?_, ?_⟩
    · intro symbol p o
      cases o with
      | inl x =>
        rcases x with ⟨j, j_e, ⟨fi, hfi⟩⟩
        refine Finset.mem_union_left _ ?_
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨j_e, Finset.mem_univ _,
              Finset.mem_image.mpr ⟨fi, hfi, rfl⟩⟩⟩⟩
      | inr x =>
        rcases x with ⟨j, j_e, ⟨D, hD⟩⟩
        refine Finset.mem_union_right _ ?_
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨j_e, Finset.mem_univ _,
              Finset.mem_biUnion.mpr ⟨symbol (levelOf L ⟨j.val, lt_trans j.isLt hg₀⟩),
                Finset.mem_univ _, Finset.mem_image.mpr ⟨D, hD, rfl⟩⟩⟩⟩⟩
    · have hc_fill : S_fill.card ≤ (g₀ + 1) * ∑ p : LeafPath tree, ∑ j_e : Fin e,
          ((U.Z.P (p, j_e)).pieces e k).card := by
        calc S_fill.card
            ≤ ∑ j : Fin (g₀ + 1), (Finset.univ.biUnion fun p : LeafPath tree =>
                Finset.univ.biUnion fun j_e : Fin e =>
                  ((U.Z.P (p, j_e)).pieces e k).image _).card := Finset.card_biUnion_le
          _ ≤ ∑ _j : Fin (g₀ + 1), ∑ p : LeafPath tree, ∑ j_e : Fin e,
                ((U.Z.P (p, j_e)).pieces e k).card :=
              Finset.sum_le_sum fun j _ =>
                Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ =>
                  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j_e _ => Finset.card_image_le))
          _ = (g₀ + 1) * ∑ p : LeafPath tree, ∑ j_e : Fin e, ((U.Z.P (p, j_e)).pieces e k).card := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hc_pat : S_pat.card ≤ (g₀ + 1) * ∑ p : LeafPath tree, ∑ j_e : Fin e,
          ∑ s : Fin (k + 1), (patternOfSlots σ slots (p, j_e) s.val).card := by
        calc S_pat.card
            ≤ ∑ j : Fin g₀, (Finset.univ.biUnion fun p : LeafPath tree =>
                Finset.univ.biUnion fun j_e : Fin e =>
                  Finset.univ.biUnion fun s : Fin (k + 1) =>
                    (patternOfSlots σ slots (p, j_e) s.val).image _).card := Finset.card_biUnion_le
          _ ≤ ∑ _j : Fin g₀, ∑ p : LeafPath tree, ∑ j_e : Fin e,
                ∑ s : Fin (k + 1), (patternOfSlots σ slots (p, j_e) s.val).card :=
              Finset.sum_le_sum fun j _ =>
                Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ =>
                  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j_e _ =>
                    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => Finset.card_image_le)))
          _ = g₀ * ∑ p : LeafPath tree, ∑ j_e : Fin e,
                ∑ s : Fin (k + 1), (patternOfSlots σ slots (p, j_e) s.val).card := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ (g₀ + 1) * ∑ p : LeafPath tree, ∑ j_e : Fin e,
                ∑ s : Fin (k + 1), (patternOfSlots σ slots (p, j_e) s.val).card :=
              Nat.mul_le_mul_right _ (Nat.le_succ g₀)
      have hc_tot : (S_fill ∪ S_pat).card ≤
          (g₀ + 1) * ∑ p : LeafPath tree, ∑ j_e : Fin e,
            (((U.Z.P (p, j_e)).pieces e k).card +
              ∑ s : Fin (k + 1), (patternOfSlots σ slots (p, j_e) s.val).card) := by
        calc (S_fill ∪ S_pat).card ≤ S_fill.card + S_pat.card := Finset.card_union_le _ _
          _ ≤ (g₀ + 1) * (∑ p, ∑ j_e, ((U.Z.P (p, j_e)).pieces e k).card) +
              (g₀ + 1) * (∑ p, ∑ j_e, ∑ s : Fin (k + 1), (patternOfSlots σ slots (p, j_e) s.val).card) :=
              Nat.add_le_add hc_fill hc_pat
          _ = _ := by
              rw [← Nat.mul_add]
              congr 1
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p _ => (Finset.sum_add_distrib).symm
      exact_mod_cast hc_tot

/-- Universal `Test.fee` bound for ANY finite sum of pure old markers with frequency `≥ M_old > 0`,
band length `≥ d_min > 0`, and signal norm `≤ exp H_sig`. -/
lemma sum_old_markers_fee_le {X ι : Type} [Finite X] [Nonempty X] [Fintype ι] {A : Env X}
    (I_s : ι → Sector) (z : ι → X → 𝓞 K) (hz : ∀ o, A.Typed (I_s o) (z o))
    (D : ι → Band) (T : ℝ) {M_old d_min H_sig : ℝ}
    (hM_old : 0 < M_old) (hd_min : 0 < d_min) (hH_sig : 0 ≤ H_sig)
    (hlo : ∀ o, M_old ≤ (D o).lo)
    (hlen : ∀ o, d_min ≤ (D o).len)
    (hsig : ∀ o (ρ : K →+* ℂ) x, Real.log (max 1 ‖ρ (z o x : K)‖) ≤ H_sig) :
    (∑ o : ι, Test.win (Win.marker (I_s o) (z o) (hz o)) (D o) T).fee ≤
      (1 / M_old) * (∑ o : ι, (I_s o).mass) * TwoBand.Calibration.Period.markerSize d_min H_sig := by
  let _ := Fintype.ofFinite X
  rw [map_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun o _ => ?_
  simp only [Test.win, Test.fee_run, Cmd.fee]
  have hw : (D o).width ≤ 1 / M_old :=
    (sub_le_self _ (one_div_pos.mpr (D o).hi_pos).le).trans
      (one_div_le_one_div_of_le hM_old (hlo o))
  have hpsi : psi ((D o).lo / (D o).hi) ≤ 1 - Real.log (1 - Real.exp (-d_min)) / 2 :=
    TwoBand.Calibration.Period.psi_bound hd_min (hlen o)
  have hrms : (Win.marker (I_s o) (z o) (hz o)).rms ≤ H_sig + Real.log 2 / 2 := by
    simpa only [Function.comp_def, RingHom.id_apply] using
      TwoBand.Calibration.Period.rms_marker_le (hz o) (RingHom.id (𝓞 K)) hH_sig (hsig o)
  have hm_nn : 0 ≤ TwoBand.Calibration.Period.markerSize d_min H_sig :=
    TwoBand.Calibration.Period.markerSize_nonneg hd_min hH_sig
  have hm_bd : psi ((D o).lo / (D o).hi) + (Win.marker (I_s o) (z o) (hz o)).rms ≤
      TwoBand.Calibration.Period.markerSize d_min H_sig :=
    (le_max_right 0 _).trans (max_le hm_nn (add_le_add hpsi hrms))
  calc (Win.marker (I_s o) (z o) (hz o)).cut.I.mass * (D o).width *
        (psi ((D o).lo / (D o).hi) + (Win.marker (I_s o) (z o) (hz o)).rms)
      ≤ (I_s o).mass * (D o).width * TwoBand.Calibration.Period.markerSize d_min H_sig := by
        change (I_s o).mass * (D o).width * _ ≤ _
        exact mul_le_mul_of_nonneg_left hm_bd (mul_nonneg (I_s o).mass_pos.le (D o).width_pos.le)
    _ ≤ (I_s o).mass * (1 / M_old) * TwoBand.Calibration.Period.markerSize d_min H_sig :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hw (I_s o).mass_pos.le) hm_nn
    _ = 1 / M_old * ((I_s o).mass * TwoBand.Calibration.Period.markerSize d_min H_sig) := by ring

end SubprogramMarkerSplit

/-! ## Section 4 · Product-Environment Additivity & Unimodular Tap Equivalences -/

section ProductAndUnimodular

variable {K : Type} [Field K] [NumberField K]

/-- Product background `bg_X × bg_Z` on `A_X.prod A_Z`. -/
def bgProd {X Z : Type} [Finite X] [Nonempty X] [Finite Z] [Nonempty Z]
    {A_X : Env X} {A_Z : Env Z} (bg_X : Background A_X) (bg_Z : Background A_Z) :
    Background (A_X.prod A_Z) :=
  (bg_X.pull Env.local_fst).join (bg_Z.pull Env.local_snd)

lemma bgProd_approx {X Z : Type} [Finite X] [Nonempty X] [Finite Z] [Nonempty Z]
    {A_X : Env X} {A_Z : Env Z} {bg_X : Background A_X} {bg_Z : Background A_Z}
    (hX : bg_X.Approx K) (hZ : bg_Z.Approx K) :
    (bgProd bg_X bg_Z).Approx K :=
  (hX.pull Env.local_fst).join (hZ.pull Env.local_snd)

/-- Exact product additivity of `Background.net` for independent tests `T_X` on `A_X` and `T_Z` on `A_Z`! -/
theorem bgProd_net_add [Profiles] {v : FinPlace K} {κ : ℝ} {b : TestPrice K} (hb : b.At v κ)
    {X Z : Type} [Finite X] [Nonempty X] [Finite Z] [Nonempty Z]
    {A_X : Env X} {A_Z : Env Z} {bg_X : Background A_X} {bg_Z : Background A_Z}
    (hX : bg_X.Approx K) (hZ : bg_Z.Approx K)
    (T_X : Test K A_X) (T_Z : Test K A_Z) :
    (bgProd bg_X bg_Z).net b (T_X.pull Env.local_fst + T_Z.pull Env.local_snd) =
      bg_X.net b T_X + bg_Z.net b T_Z := by
  have hXZ : (bgProd bg_X bg_Z).Approx K := bgProd_approx hX hZ
  have hlab (L : ScaledModel v κ) :
      ((T_X.pull Env.local_fst + T_Z.pull Env.local_snd).read L ⊔ (bgProd bg_X bg_Z).read L.series).cost -
        ((bgProd bg_X bg_Z).read L.series).cost =
      ((T_X.read L ⊔ bg_X.read L.series).cost - (bg_X.read L.series).cost) +
      ((T_Z.read L ⊔ bg_Z.read L.series).cost - (bg_Z.read L.series).cost) := by
    have hbg_eq : (bgProd bg_X bg_Z).read L.series =
        (bg_X.read L.series).comap (fun _ => Prod.fst) ⊔
        (bg_Z.read L.series).comap (fun _ => Prod.snd) := rfl
    have htot_eq :
        (T_X.pull Env.local_fst + T_Z.pull Env.local_snd).read L ⊔ (bgProd bg_X bg_Z).read L.series =
        (T_X.read L ⊔ bg_X.read L.series).comap (fun _ => Prod.fst) ⊔
        (T_Z.read L ⊔ bg_Z.read L.series).comap (fun _ => Prod.snd) := by
      rw [Test.read_add, Test.read_pull, Test.read_pull, hbg_eq,
        Read.comap_sup (.of_forall fun _ => Env.local_fst),
        Read.comap_sup (.of_forall fun _ => Env.local_snd)]
      ac_rfl
    rw [htot_eq, hbg_eq, Read.cost_prod, Read.cost_prod]
    abel
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    have he : 0 < ε / 6 := by positivity
    obtain ⟨aXZ, haXZ⟩ := hXZ _ he
    obtain ⟨aX, haX⟩ := hX _ he
    obtain ⟨aZ, haZ⟩ := hZ _ he
    have ht :
        (b.cost ((T_X.pull Env.local_fst + T_Z.pull Env.local_snd) + aXZ) - b.cost aXZ) ≤
        (b.cost (T_X + aX) - b.cost aX) + (b.cost (T_Z + aZ) - b.cost aZ) + ε / 2 := by
      transfer_price hb
      intro L
      have hL := hlab L
      rw [← Background.const_net hXZ, ← Background.const_net hX, ← Background.const_net hZ,
        ← map_add] at hL
      have hEq : (bgProd bg_X bg_Z).net L.testPrice (T_X.pull Env.local_fst + T_Z.pull Env.local_snd) =
          bg_X.net L.testPrice T_X + bg_Z.net L.testPrice T_Z :=
        le_antisymm ((Asymptotic.const_le (u := L.U)).mp hL.le) ((Asymptotic.const_le (u := L.U)).mp hL.ge)
      have h1 := (abs_le.mp (Background.net_close L.testPrice_at haXZ
        (T_X.pull Env.local_fst + T_Z.pull Env.local_snd))).1
      have h2 := (abs_le.mp (Background.net_close L.testPrice_at haX T_X)).2
      have h3 := (abs_le.mp (Background.net_close L.testPrice_at haZ T_Z)).2
      linarith only [hEq, h1, h2, h3]
    have h1 := (abs_le.mp (Background.net_close hb haXZ
      (T_X.pull Env.local_fst + T_Z.pull Env.local_snd))).2
    have h2 := (abs_le.mp (Background.net_close hb haX T_X)).1
    have h3 := (abs_le.mp (Background.net_close hb haZ T_Z)).1
    linarith only [ht, h1, h2, h3]
  · apply le_of_forall_pos_le_add
    intro ε hε
    have he : 0 < ε / 6 := by positivity
    obtain ⟨aXZ, haXZ⟩ := hXZ _ he
    obtain ⟨aX, haX⟩ := hX _ he
    obtain ⟨aZ, haZ⟩ := hZ _ he
    have ht :
        (b.cost (T_X + aX) - b.cost aX) + (b.cost (T_Z + aZ) - b.cost aZ) ≤
        (b.cost ((T_X.pull Env.local_fst + T_Z.pull Env.local_snd) + aXZ) - b.cost aXZ) + ε / 2 := by
      transfer_price hb
      intro L
      have hL := hlab L
      rw [← Background.const_net hXZ, ← Background.const_net hX, ← Background.const_net hZ,
        ← map_add] at hL
      have hEq : (bgProd bg_X bg_Z).net L.testPrice (T_X.pull Env.local_fst + T_Z.pull Env.local_snd) =
          bg_X.net L.testPrice T_X + bg_Z.net L.testPrice T_Z :=
        le_antisymm ((Asymptotic.const_le (u := L.U)).mp hL.le) ((Asymptotic.const_le (u := L.U)).mp hL.ge)
      have h1 := (abs_le.mp (Background.net_close L.testPrice_at haXZ
        (T_X.pull Env.local_fst + T_Z.pull Env.local_snd))).2
      have h2 := (abs_le.mp (Background.net_close L.testPrice_at haX T_X)).1
      have h3 := (abs_le.mp (Background.net_close L.testPrice_at haZ T_Z)).1
      linarith only [hEq, h1, h2, h3]
    have h1 := (abs_le.mp (Background.net_close hb haXZ
      (T_X.pull Env.local_fst + T_Z.pull Env.local_snd))).1
    have h2 := (abs_le.mp (Background.net_close hb haX T_X)).2
    have h3 := (abs_le.mp (Background.net_close hb haZ T_Z)).2
    linarith only [ht, h1, h2, h3]

omit [NumberField K] in
/-- Finite-sum closure of `World.HasTapMod`. -/
lemma hasTapMod_finset_sum {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {W : World L} {J : Type} {c : Cut} {h : ℝ} {m : ℕ}
    (s : Finset J) (hne : s.Nonempty) (f : J → W.Val (fun _ => 𝓞 K))
    (hf : ∀ i ∈ s, W.HasTapMod c h m (f i)) :
    W.HasTapMod c h m (fun a w => ∑ i ∈ s, f i a w) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | cons a s ha ih =>
    by_cases hs : s.Nonempty
    · have h1 := hf a (Finset.mem_cons_self a s)
      have h2 := ih hs (fun i hi => hf i (Finset.mem_cons_of_mem hi))
      have hfun : (fun a' w => ∑ i ∈ Finset.cons a s ha, f i a' w) =
          (f a) + (fun a' w => ∑ i ∈ s, f i a' w) := by
        funext a' w; exact Finset.sum_cons ha
      rw [hfun]
      exact h1.add h2
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      have hfun : (fun a' w => ∑ i ∈ Finset.cons a ∅ ha, f i a' w) = f a := by
        funext a' w; simp
      rw [hfun]
      exact hf a (Finset.mem_cons_self a ∅)

omit [NumberField K] in
/-- Helper: `HasTapMod c h m` for all entries of a unimodular linear transform `M *ᵥ v`
implies `HasTapMod c h m` for every entry of `v`! -/
lemma hasTapMod_of_unimodular_mulVec {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {W : World L} {J : Type} [Fintype J] [DecidableEq J] {c : Cut} {h : ℝ} {m : ℕ}
    (M : Matrix J J (𝓞 K)) (hdet : IsUnit M.det)
    (v : J → W.Val (fun _ => 𝓞 K))
    (hM : ∀ i : J, W.HasTapMod c h m (fun a w => ∑ j : J, M i j * v j a w)) (j₀ : J) :
    W.HasTapMod c h m (v j₀) := by
  let M_inv : Matrix J J (𝓞 K) := M⁻¹
  have hmul : M_inv * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hlin : v j₀ = fun a w => ∑ i : J, M_inv j₀ i * (∑ j : J, M i j * v j a w) := by
    funext a w
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (j : J) : (∑ i : J, M_inv j₀ i * (M i j * v j a w)) =
        (M_inv * M) j₀ j * v j a w := by
      rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    simp_rw [hterm, hmul, Matrix.one_apply]
    simp
  rw [hlin]
  refine hasTapMod_finset_sum Finset.univ ⟨j₀, Finset.mem_univ j₀⟩
    (fun i a w => M_inv j₀ i * (∑ j : J, M i j * v j a w)) ?_
  intro i _
  exact (hM i).mul_left (M_inv j₀ i)

/-- **Uniform-height prefix tap invariance under unimodular priming `M_rest ∈ GL(Rest, 𝓞 K)`**:
tapping `M_rest *ᵥ X_raw` mod `P_L` at uniform height `T_P` has the EXACT SAME `Read` as tapping
`X_raw` mod `P_L` at uniform height `T_P`! -/
theorem unimodular_pref_read_eq [Profiles] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    {X Rest : Type} [Finite X] [Nonempty X] [Fintype Rest] [Nonempty Rest] {A : Env X} {I : Sector}
    (M_rest : Matrix Rest Rest (𝓞 K)) (hdet : IsUnit M_rest.det)
    (x_raw : Rest → X → 𝓞 K) (hx : ∀ β, A.Typed I (x_raw β))
    (P_L : ℕ) (T_P : ℝ) :
    let x_pr (α : Rest) (z : X) : 𝓞 K := ∑ β : Rest, M_rest α β * x_raw β z
    have hpr : ∀ α, A.Typed I (x_pr α) := fun α _ _ h =>
      Finset.sum_congr rfl fun β _ => congrArg (M_rest α β * ·) (hx β h)
    (∑ α : Rest, Test.tap ⟨Cut.full I, x_pr α, hpr α, P_L⟩ T_P).read L =
    (∑ β : Rest, Test.tap ⟨Cut.full I, x_raw β, hx β, P_L⟩ T_P).read L := by
  intro x_pr hpr
  have hle : ∀ (N_mat : Matrix Rest Rest (𝓞 K)) (u_sig w_sig : Rest → X → 𝓞 K)
      (hu : ∀ β, A.Typed I (u_sig β)) (hw : ∀ α, A.Typed I (w_sig α)),
      (∀ α z, w_sig α z = ∑ β : Rest, N_mat α β * u_sig β z) →
      (∑ α : Rest, Test.tap ⟨Cut.full I, w_sig α, hw α, P_L⟩ T_P).read L ≤
      (∑ β : Rest, Test.tap ⟨Cut.full I, u_sig β, hu β, P_L⟩ T_P).read L := by
    intro N_mat u_sig w_sig hu hw hrel
    rw [Test.read_sum, Test.read_sum]
    refine Finset.sup_le fun α _ => Read.le_iff.mpr fun W z hz => ?_
    rw [World.sees_finset_sup] at hz
    rw [Test.read_tap, Tap.sees_read]
    refine ⟨hz.1, ?_⟩
    have hfun : (fun a w => w_sig α (z a w)) = fun a w => ∑ β : Rest, N_mat α β * u_sig β (z a w) :=
      funext fun a => funext fun w => hrel α (z a w)
    rw [hfun]
    refine hasTapMod_finset_sum Finset.univ Finset.univ_nonempty
      (fun β a w => N_mat α β * u_sig β (z a w)) fun β _ => ?_
    have hβ := hz.2 β (Finset.mem_univ β)
    rw [Test.read_tap, Tap.sees_read] at hβ
    exact hβ.2.mul_left (N_mat α β)
  refine le_antisymm (hle M_rest x_raw x_pr hx hpr (fun _ _ => rfl)) ?_
  refine hle M_rest⁻¹ x_pr x_raw hpr hx fun β z => ?_
  dsimp only [x_pr]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm (γ : Rest) : (∑ α : Rest, M_rest⁻¹ β α * (M_rest α γ * x_raw γ z)) =
      (M_rest⁻¹ * M_rest) β γ * x_raw γ z := by
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ => (mul_assoc _ _ _).symm
  simp_rw [hterm, Matrix.nonsing_inv_mul M_rest hdet, Matrix.one_apply]
  simp

/-- **Pure-test basal redundancy**: for ANY unimodular `M₀ ∈ GL_n(𝓞 K)` and `∀ i, 0 ≤ h i`,
tapping `M₀ *ᵥ X'` at heights `d + h i` ALREADY implies tapping `X'` at height `d`, so adding
`T_basal_X` leaves `Read` unchanged! -/
theorem unimodular_pure_read_eq [Profiles] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    {X : Type} [Finite X] [Nonempty X] {n : ℕ} {A : Env X} {I : Sector}
    (M₀ : Matrix (Fin n) (Fin n) (𝓞 K)) (hdet : IsUnit M₀.det)
    (x_pr : Fin n → X → 𝓞 K) (hx : ∀ j, A.Typed I (x_pr j))
    (d : ℝ) (h : Fin n → ℝ) (hh : ∀ i, 0 ≤ h i) :
    let y_row (i : Fin n) (z : X) : 𝓞 K := ∑ j : Fin n, M₀ i j * x_pr j z
    have hy : ∀ i, A.Typed I (y_row i) := fun i _ _ h0 =>
      Finset.sum_congr rfl fun j _ => congrArg (M₀ i j * ·) (hx j h0)
    ((∑ j : Fin n, Test.tap ⟨Cut.full I, x_pr j, hx j, 0⟩ d) +
     (∑ i : Fin n, Test.tap ⟨Cut.full I, y_row i, hy i, 0⟩ (d + h i))).read L =
    (∑ i : Fin n, Test.tap ⟨Cut.full I, y_row i, hy i, 0⟩ (d + h i)).read L := by
  intro y_row hy
  rw [Test.read_add]
  refine sup_eq_right.mpr ?_
  rw [Test.read_sum, Test.read_sum]
  refine Finset.sup_le fun j₀ _ => Read.le_iff.mpr fun W z hz => ?_
  rw [World.sees_finset_sup] at hz
  rw [Test.read_tap, Tap.sees_read]
  refine ⟨hz.1, ?_⟩
  refine hasTapMod_of_unimodular_mulVec M₀ hdet (fun j a w => x_pr j (z a w)) (fun i => ?_) j₀
  have hi := hz.2 i (Finset.mem_univ i)
  rw [Test.read_tap, Tap.sees_read] at hi
  exact hi.2.mono (by linarith only [hh i])

/-- **Mixed-test `X`-basal redundancy**: for ANY unimodular `M₀ ∈ GL_n(𝓞 K)` and `∀ i, 0 ≤ h i`,
tapping `Z'` at height `d` and `M₀ *ᵥ (X' + Z')` at heights `d + h i` ALREADY implies tapping `X'`
at height `d`, so adding `T_basal_X` leaves `Read` unchanged! -/
theorem unimodular_mixed_read_eq [Profiles] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    {X Z : Type} [Finite X] [Nonempty X] [Finite Z] [Nonempty Z]
    {n : ℕ} {A_X : Env X} {A_Z : Env Z} {I : Sector}
    (M₀ : Matrix (Fin n) (Fin n) (𝓞 K)) (hdet : IsUnit M₀.det)
    (x_pr : Fin n → X → 𝓞 K) (hx : ∀ j, A_X.Typed I (x_pr j))
    (z_pr : Fin n → Z → 𝓞 K) (hz : ∀ j, A_Z.Typed I (z_pr j))
    (d : ℝ) (h : Fin n → ℝ) (hh : ∀ i, 0 ≤ h i) :
    let xz_row (i : Fin n) (w : X × Z) : 𝓞 K := ∑ j : Fin n, M₀ i j * (x_pr j w.1 + z_pr j w.2)
    have hxz : ∀ i, (A_X.prod A_Z).Typed I (xz_row i) := fun i _ _ h0 =>
      Finset.sum_congr rfl fun j _ =>
        congrArg (M₀ i j * ·) (congrArg₂ (· + ·) (hx j h0.1) (hz j h0.2))
    let T_bX : Test K (A_X.prod A_Z) :=
      (∑ j : Fin n, Test.tap ⟨Cut.full I, x_pr j, hx j, 0⟩ d).pull Env.local_fst
    let T_bZ : Test K (A_X.prod A_Z) :=
      (∑ j : Fin n, Test.tap ⟨Cut.full I, z_pr j, hz j, 0⟩ d).pull Env.local_snd
    let T_mix : Test K (A_X.prod A_Z) :=
      ∑ i : Fin n, Test.tap ⟨Cut.full I, xz_row i, hxz i, 0⟩ (d + h i)
    (T_bX + T_bZ + T_mix).read L = (T_bZ + T_mix).read L := by
  intro xz_row hxz T_bX T_bZ T_mix
  rw [Test.read_add, Test.read_add, sup_assoc, ← Test.read_add]
  refine sup_eq_right.mpr ?_
  dsimp only [T_bX]
  rw [Test.read_pull, Test.read_sum, Read.comap_finset_sup (.of_forall fun _ => Env.local_fst)]
  refine Finset.sup_le fun j₀ _ => Read.le_iff.mpr fun W w hw => ?_
  rw [Test.read_add, World.sees_sup] at hw
  have hmix := hw.2
  have hbZ := hw.1
  rw [Test.read_sum, World.sees_finset_sup] at hmix
  dsimp only [T_bZ] at hbZ
  rw [Test.read_pull, Test.read_sum, Read.comap_finset_sup (.of_forall fun _ => Env.local_snd),
    World.sees_finset_sup] at hbZ
  refine (World.sees_comap (.of_forall fun _ => Env.local_fst)).mpr ⟨hmix.1, ?_⟩
  rw [Test.read_tap, Tap.sees_read]
  refine ⟨hmix.1.map (.of_forall fun _ => Env.local_fst), ?_⟩
  have hsum_tap : W.HasTapMod (Cut.full I) d 0 (fun a t => x_pr j₀ (w a t).1 + z_pr j₀ (w a t).2) := by
    refine hasTapMod_of_unimodular_mulVec M₀ hdet (fun j a t => x_pr j (w a t).1 + z_pr j (w a t).2)
      (fun i => ?_) j₀
    have hi := hmix.2 i (Finset.mem_univ i)
    rw [Test.read_tap, Tap.sees_read] at hi
    exact hi.2.mono (by linarith only [hh i])
  have hz_tap : W.HasTapMod (Cut.full I) d 0 (fun a t => z_pr j₀ (w a t).2) := by
    have hj := hbZ.2 j₀ (Finset.mem_univ j₀)
    have hj' := ((World.sees_comap (.of_forall fun _ => Env.local_snd)).mp hj).2
    rw [Test.read_tap, Tap.sees_read] at hj'
    exact hj'.2
  have hsub := hsum_tap.sub hz_tap
  have hfun : ((fun a t => x_pr j₀ (w a t).1 + z_pr j₀ (w a t).2) - fun a t => z_pr j₀ (w a t).2) =
      (fun a t => x_pr j₀ (w a t).1) := by
    funext a t
    exact add_sub_cancel_right _ _
  rwa [hfun] at hsub

/-- **Same-`Read` invariance of `Background.net`**:
if two tests `m₁, m₂ : Test K A` have identical `Read` in every `ScaledModel v κ` (`∀ L, m₁.read L = m₂.read L`),
then `R.net b m₁ = R.net b m₂` for any `b.At v κ` and `R.Approx K`! -/
theorem background_net_eq_of_read_eq [Profiles] {v : FinPlace K} {κ : ℝ} {b : TestPrice K}
    (hb : b.At v κ) {X : Type} [Finite X] [Nonempty X] {A : Env X} {R : Background A}
    (hR : R.Approx K) {m₁ m₂ : Test K A}
    (hread : ∀ L : ScaledModel v κ, m₁.read L = m₂.read L) :
    R.net b m₁ = R.net b m₂ := by
  refine le_antisymm ?_ ?_
  · have h := Background.transfer hb hR hR (m := m₁) (n := m₂) (D := 0) (E := 0) fun L => by
      rw [hread L]
    linarith only [h]
  · have h := Background.transfer hb hR hR (m := m₂) (n := m₁) (D := 0) (E := 0) fun L => by
      rw [hread L]
    linarith only [h]

/-- **Isomorphism invariance of `Background.net` (`env_iso_net_eq`)**:
if `e : X₁ ≃ X₂` is an `Env.IsIso` between `A₁` and `A₂` intertwining backgrounds `R₁, R₂` and
tests `m₁, m₂` (`m₁.read L = (m₂.read L).comap (fun _ => e)` and `R₁.read L = (R₂.read L).comap (fun _ => e)`),
then `R₁.net b m₁ = R₂.net b m₂`! -/
theorem background_net_eq_of_iso [Profiles] {v : FinPlace K} {κ : ℝ} {b : TestPrice K}
    (hb : b.At v κ) {X₁ X₂ : Type} [Finite X₁] [Nonempty X₁] [Finite X₂] [Nonempty X₂]
    {A₁ : Env X₁} {A₂ : Env X₂} {R₁ : Background A₁} {R₂ : Background A₂}
    (hR₁ : R₁.Approx K) (hR₂ : R₂.Approx K)
    (e : X₁ ≃ X₂) (hiso : A₁.IsIso A₂ e)
    (hR_eq : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u),
      R₁.read L = (R₂.read L).comap (B := fun _ => A₁) (fun _ => e))
    {m₁ : Test K A₁} {m₂ : Test K A₂}
    (hm_eq : ∀ L : ScaledModel v κ, m₁.read L = (m₂.read L).comap (B := fun _ => A₁) (fun _ => e)) :
    R₁.net b m₁ = R₂.net b m₂ := by
  have hloc : A₁.Local A₂ e := fun I x x' h => (hiso I x x').mp h
  have hlab (L : ScaledModel v κ) :
      (m₁.read L ⊔ R₁.read L.series).cost - (R₁.read L.series).cost =
      (m₂.read L ⊔ R₂.read L.series).cost - (R₂.read L.series).cost := by
    rw [hm_eq L, hR_eq L.series, ← Read.comap_sup (.of_forall fun _ => hloc),
      Read.cost_comap (.of_forall fun _ => hiso),
      Read.cost_comap (.of_forall fun _ => hiso)]
  refine le_antisymm ?_ ?_
  · have h := Background.transfer hb hR₁ hR₂ (m := m₁) (n := m₂) (D := 0) (E := 0) fun L => by
      rw [hlab L]
    linarith only [h]
  · have h := Background.transfer hb hR₂ hR₁ (m := m₂) (n := m₁) (D := 0) (E := 0) fun L => by
      rw [hlab L]
    linarith only [h]

end ProductAndUnimodular

/-! ## Section 5 · Uniform-Scale Background Approximants, Scaled Jet Supply & `EnvSplitXZ` -/

section UniformScaleAndEnvSplit

private lemma sup_prod_univ {α β γ : Type*} [Fintype α] [Fintype β] [SemilatticeSup γ] [OrderBot γ]
    (f : α × β → γ) :
    (Finset.univ.sup f) = Finset.univ.sup fun a => Finset.univ.sup fun b => f (a, b) := by
  refine le_antisymm (Finset.sup_le fun p _ => ?_) (Finset.sup_le fun a _ => Finset.sup_le fun b _ => ?_)
  · exact le_trans (Finset.le_sup (f := fun b => f (p.1, b)) (Finset.mem_univ p.2))
      (Finset.le_sup (f := fun a => Finset.univ.sup fun b => f (a, b)) (Finset.mem_univ p.1))
  · exact Finset.le_sup (f := f) (Finset.mem_univ (a, b))

private lemma sup_sum_univ {α β γ : Type*} [Fintype α] [Fintype β] [SemilatticeSup γ] [OrderBot γ]
    (f : α ⊕ β → γ) :
    (Finset.univ.sup f) = (Finset.univ.sup fun a => f (.inl a)) ⊔ (Finset.univ.sup fun b => f (.inr b)) := by
  refine le_antisymm (Finset.sup_le fun s _ => ?_) (sup_le (Finset.sup_le fun a _ => ?_) (Finset.sup_le fun b _ => ?_))
  · cases s with
    | inl a => exact le_sup_of_le_left (Finset.le_sup (f := fun a => f (.inl a)) (Finset.mem_univ a))
    | inr b => exact le_sup_of_le_right (Finset.le_sup (f := fun b => f (.inr b)) (Finset.mem_univ b))
  · exact Finset.le_sup (f := f) (Finset.mem_univ (Sum.inl a))
  · exact Finset.le_sup (f := f) (Finset.mem_univ (Sum.inr b))

private lemma sup_equiv_univ {α β γ : Type*} [Fintype α] [Fintype β] [SemilatticeSup γ] [OrderBot γ]
    (e : α ≃ β) (f : α → γ) (g : β → γ) (h : ∀ a, f a = g (e a)) :
    (Finset.univ.sup f) = Finset.univ.sup g := by
  refine le_antisymm (Finset.sup_le fun a _ => ?_) (Finset.sup_le fun b _ => ?_)
  · rw [h a]; exact Finset.le_sup (f := g) (Finset.mem_univ (e a))
  · have h1 : g b = f (e.symm b) := by rw [h, e.apply_symm_apply]
    rw [h1]; exact Finset.le_sup (f := f) (Finset.mem_univ (e.symm b))

private lemma sup_sup_univ {α γ : Type*} [Fintype α] [SemilatticeSup γ] [OrderBot γ]
    (f g : α → γ) :
    (Finset.univ.sup f) ⊔ (Finset.univ.sup g) = Finset.univ.sup fun a => f a ⊔ g a := by
  refine le_antisymm (sup_le (Finset.sup_le fun a _ => ?_) (Finset.sup_le fun a _ => ?_))
    (Finset.sup_le fun a _ => sup_le_sup (Finset.le_sup (f := f) (Finset.mem_univ a))
      (Finset.le_sup (f := g) (Finset.mem_univ a)))
  · exact le_trans le_sup_left (Finset.le_sup (f := fun a => f a ⊔ g a) (Finset.mem_univ a))
  · exact le_trans le_sup_right (Finset.le_sup (f := fun a => f a ⊔ g a) (Finset.mem_univ a))

private lemma sup_comm_univ {α β γ : Type*} [Fintype α] [Fintype β] [SemilatticeSup γ] [OrderBot γ]
    (f : α → β → γ) :
    (Finset.univ.sup fun a => Finset.univ.sup fun b => f a b) =
      Finset.univ.sup fun b => Finset.univ.sup fun a => f a b :=
  Finset.sup_comm Finset.univ Finset.univ f

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
/-- Scaling a `Background.grid` scales all tap heights linearly. -/
lemma grid_scale {X : Type} {A : Env X} {I : Sector}
    {f : X → 𝓞 K} (hf : A.Typed I f) (m : ℕ) (S : Finset Sector) (d : Sector → ℝ) (s : ℝ) :
    (TwoBand.Calibration.Period.Background.grid hf m S d).scale s =
      TwoBand.Calibration.Period.Background.grid hf m S (fun J => s * d J) := by
  unfold TwoBand.Calibration.Period.Background.grid
  rw [map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  change (if h : J ≤ I then Test.tap ⟨⟨I, J, h⟩, f, hf, m⟩ (d J) else 0).scale s =
    if h : J ≤ I then Test.tap ⟨⟨I, J, h⟩, f, hf, m⟩ (s * d J) else 0
  split_ifs with h
  · exact Test.scale_run s _ _
  · exact map_zero _

/-- Uniform-scale finite tap approximation for a single tilted plane background:
ONE fixed `a : Test K A` with `a.Taps` whose scaling `a.scale s` is `(s * ε)`-close to
`plane A (s • p) g` simultaneously for EVERY `s ≥ 0`! -/
theorem approx_plane_uniform_scale {X Z : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
    {g : X → Z} (hg : A.Typed I g) (p : Plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Test K A, a.Taps ∧
      ∀ s : ℝ, 0 ≤ s → (TwoBand.Calibration.Period.Background.plane A (s • p) g).Close (a.scale s) (s * ε) := by
  obtain ⟨m, hm, f, hf, he⟩ := TwoBand.Calibration.exists_plane_code K hg
  let G := ModO K m
  let c := I.mass * Real.log (Nat.card G)
  let δ := ε / (|c| + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hb : I.mass * δ * Real.log (Nat.card G) ≤ ε := by
    rw [mul_comm I.mass, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one))
      hδ.le).trans_eq (div_mul_cancel₀ _ (by positivity))
  obtain ⟨S, d, hs, hd⟩ := TwoBand.Calibration.Period.plane_grid I p hδ
  refine ⟨TwoBand.Calibration.Period.Background.grid hf m S d,
    TwoBand.Calibration.Period.Background.grid_taps hf m S d, fun s hs_nn => ?_⟩
  have hhd_s : ∀ J ∈ S, 0 ≤ s * d J ∧ ∀ r ∈ J,
      temp r (s • p) ≤ s * d J ∧ s * d J ≤ max (temp r (s • p)) 0 + s * δ := by
    intro J hJ
    refine ⟨mul_nonneg hs_nn (hd J hJ).1, fun r hr => ?_⟩
    have htemp : temp r (s • p) = s * temp r p := by
      unfold temp; simp; ring
    rw [htemp]
    refine ⟨mul_le_mul_of_nonneg_left ((hd J hJ).2 r hr).1 hs_nn, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left ((hd J hJ).2 r hr).2 hs_nn
    rw [mul_add, mul_max_of_nonneg _ _ hs_nn, mul_zero] at hmul
    exact hmul
  have hb_s : I.mass * (s * δ) * Real.log (Nat.card G) ≤ s * ε := by
    calc I.mass * (s * δ) * Real.log (Nat.card G)
        = s * (I.mass * δ * Real.log (Nat.card G)) := by ring
      _ ≤ s * ε := mul_le_mul_of_nonneg_left hb hs_nn
  have hgrid_s := grid_scale hf m S d s
  have hread {w : FinPlace K} {α : ℝ} (L : ScaledModel w α) :
      (TwoBand.Calibration.Period.Background.plane A (s • p) g).read L.series ≤
        (TwoBand.Calibration.Period.Background.grid hf m S (fun J => s * d J)).read L ∧
      ((TwoBand.Calibration.Period.Background.grid hf m S (fun J => s * d J)).read L).UB
        ((TwoBand.Calibration.Period.Background.plane A (s • p) g).read L.series)
        (Asymptotic.const L.U (s * ε)) := by
    have hu := TwoBand.Calibration.Period.plane_sandwich (L := L.series) (X := fun _ => G)
      (mul_nonneg hs_nn hδ.le) hs hhd_s
    have ht : ∀ᶠ _ in L.U.toFilter, A.Typed I (modO m ∘ f) := .of_forall fun _ => hf.post _
    simp only [TwoBand.Calibration.Period.Background.plane,
      TwoBand.Calibration.Period.Background.grid_read hf m hs,
      TwoBand.Calibration.tap_eq_of_fibers (A := A) (h := modO m ∘ f) L.series (s • p) he]
    exact ⟨TwoBand.Calibration.Period.plane_read_le hu.1 ht,
      (TwoBand.Calibration.Period.plane_read_ub (mul_nonneg hs_nn hδ.le) hu.2 ht).weaken
        (Asymptotic.const_le.mpr hb_s)⟩
  refine ⟨⟨(Test.all_scale _ _ s).mpr (TwoBand.Calibration.Period.Background.grid_taps hf m S d),
      fun L => hgrid_s ▸ (hread L).1⟩,
    fun L => hgrid_s ▸ (hread L).2⟩

/-- **Uniform-scale finite tap approximation for any `ShadowChain` background**:
ONE fixed `a : Test K (A.prod B)` with `a.Taps` whose scaling `a.scale s` is `(s * ε)`-close to
`Period.background C s` simultaneously for EVERY `s ≥ 0`! -/
theorem approx_background_uniform_scale {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y} (C : TwoBand.Calibration.ShadowChain A Y B) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Test K (A.prod B), a.Taps ∧
      ∀ s : ℝ, 0 ≤ s → (TwoBand.Calibration.Period.background C s).Close (a.scale s) (s * ε) := by
  induction C generalizing ε with
  | nil =>
    refine ⟨0, by simp [Test.Taps], fun s hs => ?_⟩
    rw [map_zero]
    refine ⟨⟨by simp [Test.Taps], fun _ => bot_le⟩, fun L => ?_⟩
    rw [Test.read_zero]
    exact (Read.le_iff_ub_zero.mp le_rfl).weaken (Asymptotic.const_nonneg.mpr (mul_nonneg hs hε.le))
  | step C J I p g hg hinj δ hδ ih =>
    rename_i V Z _ _ _ _ E W
    let reassoc : X × (V × Z) → (X × V) × Z := fun z => ((z.1, z.2.1), z.2.2)
    have hl : (A.prod (E.prod (Env.atom J Z))).Local ((A.prod E).prod (Env.atom J Z)) reassoc :=
      fun _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    obtain ⟨a₁, ha₁_taps, ha₁⟩ := ih (half_pos hε)
    obtain ⟨a₂, ha₂_taps, ha₂⟩ := approx_plane_uniform_scale (K := K) hg p (half_pos hε)
    let a : Test K (A.prod (E.prod (Env.atom J Z))) :=
      (a₁.pull (E := (A.prod E).prod (Env.atom J Z)) Env.local_fst + a₂).pull hl
    refine ⟨a, TwoBand.Calibration.Period.pull_taps hl
        ((Test.all_add ..).mpr ⟨TwoBand.Calibration.Period.pull_taps Env.local_fst ha₁_taps, ha₂_taps⟩),
      fun s hs => ?_⟩
    have ha_s : a.scale s =
        ((a₁.scale s).pull (E := (A.prod E).prod (Env.atom J Z)) Env.local_fst + a₂.scale s).pull hl := by
      dsimp only [a]
      rw [← Test.pull_scale, map_add, ← Test.pull_scale]
    rw [ha_s]
    have h1 := ha₁ s hs
    have h2 := ha₂ s hs
    have hpull_ub {w : FinPlace K} {α : ℝ} (L : ScaledModel w α) :
        (((a₁.scale s).pull (E := (A.prod E).prod (Env.atom J Z)) Env.local_fst +
            a₂.scale s).pull hl).read L
          |>.UB ((TwoBand.Calibration.Period.background (C.step J I p g hg hinj δ hδ) s).read L.series)
          (Asymptotic.const L.U (s * ε)) := by
      rw [Test.read_pull, Test.read_add, Test.read_pull]
      have hcomb := ((h1.2 L).comap (.of_forall fun _ => Env.local_fst)).sup (h2.2 L)
      rw [← map_add, show s * (ε / 2) + s * (ε / 2) = s * ε by ring] at hcomb
      exact hcomb.comap (.of_forall fun _ => hl)
    have hpull_le {w : FinPlace K} {α : ℝ} (L : ScaledModel w α) :
        (TwoBand.Calibration.Period.background (C.step J I p g hg hinj δ hδ) s).read L.series ≤
          (((a₁.scale s).pull (E := (A.prod E).prod (Env.atom J Z)) Env.local_fst +
            a₂.scale s).pull hl).read L := by
      rw [Test.read_pull, Test.read_add, Test.read_pull]
      exact Read.comap_mono (.of_forall fun _ => hl)
        (sup_le_sup (Read.comap_mono (.of_forall fun _ => Env.local_fst) (h1.1.2 L)) (h2.1.2 L))
    exact ⟨⟨TwoBand.Calibration.Period.pull_taps hl
        ((Test.all_add ..).mpr ⟨TwoBand.Calibration.Period.pull_taps Env.local_fst h1.1.1, h2.1.1⟩),
      hpull_le⟩, hpull_ub⟩

/-- **Scaled marker jet supply (`thm:C(1)` at arbitrary background scale `s ≥ 0`)**:
generalizes `lem_C1_marker_finished` to ANY background scale `s ≥ 0` and takes direct leaf
`RealizesProfile` hypotheses (supplied directly by `T_curr_marks_X.scale s_M` without needing
old markers!). -/
theorem lem_C1_marker_finished_scaled [Profiles] {Y : Type} [Fintype Y] {Z : Type} [Fintype Z]
    {tree : GateTree} {D_step : ℕ} {η : ℝ} {I : Sector}
    (a : TreeAlphabet K tree D_step) (ta : TreeAngle tree η I)
    {H : ℝ} (x' : TwoBand.Calibration.Period.MarkerState K Y)
    (idx : Z → LeafPath tree → Fin a.q → Y)
    (hsec : ∀ j p d, (x'.R (idx j p d)).I = ta.leafSec p)
    (rb : TwoBand.Calibration.Period.Original x'.R a.δ ta idx (fun _ => a.S.M) H)
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} [L.WindowLaws]
    {P : Prism v.resPrime K} {b : Budget v.resPrime} {T : Frame L.series P b}
    (hReady : Ready T) {m : ℕ} (hm : m ≤ b.shifts) (τ : Gal(K/ℚ))
    {s : ℝ} (hs : 0 ≤ s)
    (W : World L.series) (z : W.Val (fun _ => x'.X × rb.U))
    (hsee_ch : W.Sees (rb.C.read L.series s) z)
    (j₀ : Z) (marked : LeafPath tree → Bool)
    (hord : 2 * (∑ p : LeafPath tree, if marked p then 1 else 0) ≤ b.n)
    (D : Band) {ε : ℝ} (hε_tree : 2 * (tree.height : ℝ) * η ≤ ε)
    {T_top : ℝ} (hT0 : 0 ≤ T_top) (hTH : T_top / 3 ^ tree.height ≤ s * H)
    (hen : D.hi * T_top ≤ b.energy)
    (hprof : ∀ p, marked p = true → ∀ d : Fin a.q,
      L.RealizesProfile W (.full (ta.leafSec p))
        (rise 0 T_top (enlargeBand ε (le_trans (by have := ta.η_pos; positivity) hε_tree)
          (D.scale (p.share * freq v κ m)
            (mul_pos (by unfold LeafPath.share; positivity) (freq_pos hReady.pos))) : Set ℝ))
        (fun i w => (runAut τ⁻¹) ((x'.R (idx j₀ p d)).z (z i w).1))) :
    ∀ k : Fin a.q,
      W.Has (T.jet I (m, emb v τ) (∑ p : LeafPath tree, if marked p then 1 else 0)
        (Strip.rect b D (T_top / 3 ^ tree.height))).raw
        (T.push W (fun i w => rb.out (z i w) (j₀, k))) := by
  have hη_pos : 0 < η := ta.η_pos
  have hη_small : η ≤ 1 / 10 := ta.η_small
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε_tree
  let D_leaf (p : LeafPath tree) : Band :=
    enlargeBand ε hε0 (D.scale (p.share * freq v κ m)
      (mul_pos (by unfold LeafPath.share; positivity) (freq_pos hReady.pos)))
  let f_prof (p : LeafPath tree) : ℝ → ℝ := rise 0 T_top (D_leaf p : Set ℝ)
  have hch_j0 := (rb.projects j₀).2 L.series s W z hsee_ch
  exact lem_C1_marker
    (TwoBand.Calibration.Period.input_typed a.δ x'.R (idx j₀) a.S.M ta (hsec j₀))
    (rb.packet j₀).realizes hReady hm τ hs W
    (fun i w => ((z i w).1, rb.proj j₀ (z i w).2)) hch_j0
    hη_pos hη_small marked hord D hε_tree hT0 hTH hen
    f_prof
    (fun p _ => (D_leaf p).window_up 0 T_top)
    (fun p _ r hr => by
      dsimp only [f_prof, rise]
      have hr' : r ∈ (D_leaf p : Set ℝ) := hr
      rw [ite_eq_left hr']
      exact le_max_right _ _)
    (fun p hp k => by
      have hrad : Profile.Radial 0 (f_prof p) := ((D_leaf p).window_up 0 T_top).toRadial
      have hterm (d : Fin a.q) :
          L.RealizesProfile W (.full (ta.leafSec p)) (f_prof p)
            ((runAut τ⁻¹ (a.S.M p k d)) •
              fun i w => runAut τ⁻¹ ((x'.R (idx j₀ p d)).z (z i w).1)) :=
        (hprof p hp d).smul hrad (runAut τ⁻¹ (a.S.M p k d))
      have hsum := ScaledModel.RealizesProfile.sum (s := Finset.univ) (fun d _ => hterm d)
      refine hsum.congr (.of_forall fun i => funext fun w => ?_)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        TwoBand.Calibration.Period.input, Matrix.mulVec, dotProduct]
      change ∑ d : Fin a.q, (runAut τ⁻¹) (a.S.M p k d) *
          (runAut τ⁻¹) ((x'.R (idx j₀ p d)).z (z i w).1) =
        τ⁻¹ • ∑ d : Fin a.q, a.S.M p k d * (x'.R (idx j₀ p d)).z (z i w).1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      change (runAut τ⁻¹) (a.S.M p k d) * (runAut τ⁻¹) ((x'.R (idx j₀ p d)).z (z i w).1) =
        (runAut τ⁻¹) (a.S.M p k d * (x'.R (idx j₀ p d)).z (z i w).1)
      rw [map_mul])

/-- Primed-output corollary of `lem_C1_marker_finished_scaled` (`thm:C(1)` at arbitrary `s ≥ 0`). -/
theorem lem_C1_marker_finished_primed_scaled [Profiles] {Y : Type} [Fintype Y] {Z : Type} [Fintype Z]
    {tree : GateTree} {D_step : ℕ} {η : ℝ} {I : Sector}
    (a : TreeAlphabet K tree D_step) (ta : TreeAngle tree η I)
    {H : ℝ} (x' : TwoBand.Calibration.Period.MarkerState K Y)
    (idx : Z → LeafPath tree → Fin a.q → Y)
    (hsec : ∀ j p d, (x'.R (idx j p d)).I = ta.leafSec p)
    (rb : TwoBand.Calibration.Period.Original x'.R a.δ ta idx (fun _ => a.S.M) H)
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} [L.WindowLaws]
    {P : Prism v.resPrime K} {b : Budget v.resPrime} {T : Frame L.series P b}
    (hReady : Ready T) {m : ℕ} (hm : m ≤ b.shifts) (τ : Gal(K/ℚ))
    {s : ℝ} (hs : 0 ≤ s)
    (W : World L.series) (z : W.Val (fun _ => x'.X × rb.U))
    (hsee_ch : W.Sees (rb.C.read L.series s) z)
    (s_set : Finset Z) (c : Z → 𝓞 K) (marked : LeafPath tree → Bool)
    (hord : 2 * (∑ p : LeafPath tree, if marked p then 1 else 0) ≤ b.n)
    (D : Band) {ε : ℝ} (hε_tree : 2 * (tree.height : ℝ) * η ≤ ε)
    {T_top : ℝ} (hT0 : 0 ≤ T_top) (hTH : T_top / 3 ^ tree.height ≤ s * H)
    (hen : D.hi * T_top ≤ b.energy)
    (hprof : ∀ j ∈ s_set, ∀ p, marked p = true → ∀ d : Fin a.q,
      L.RealizesProfile W (.full (ta.leafSec p))
        (rise 0 T_top (enlargeBand ε (le_trans (by have := ta.η_pos; positivity) hε_tree)
          (D.scale (p.share * freq v κ m)
            (mul_pos (by unfold LeafPath.share; positivity) (freq_pos hReady.pos))) : Set ℝ))
        (fun i w => (runAut τ⁻¹) ((x'.R (idx j p d)).z (z i w).1)))
    (k : Fin a.q) :
    W.Has (T.jet I (m, emb v τ) (∑ p : LeafPath tree, if marked p then 1 else 0)
      (Strip.rect b D (T_top / 3 ^ tree.height))).raw
      (T.push W (fun i w => ∑ j ∈ s_set, c j * rb.out (z i w) (j, k))) :=
  lem_C1_marker_primed T s_set c (fun j i w k' => rb.out (z i w) (j, k'))
    (fun j hj => lem_C1_marker_finished_scaled a ta x' idx hsec rb hReady hm τ hs W z hsee_ch
      j marked hord D hε_tree hT0 hTH hen (hprof j hj)) k

/-- **Background-net prefix extension shortfall (`thm:C(5)` intermediate probes)**:
lifts `TreeShadow.reserve_prefix_shortfall` from `b.cost` to `R.net b` for ANY `R.Approx K`! -/
theorem reserve_prefix_shortfall_net [Profiles] {v : FinPlace K} {κ : ℝ} {b : TestPrice K}
    (hb : b.At v κ)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} {R : Background A} (hR : R.Approx K)
    {I : Type} [Fintype I] (c : Cut) (x : I → X → 𝓞 K) (hx : ∀ i, A.Typed c.I (x i))
    (d : I → ℝ) (T_P : ℝ) (hd : ∀ i, d i ≤ T_P)
    {M₀ M_mid M₁ : ℕ} (h0m : M₀ ∣ M_mid) (hm1 : M_mid ∣ M₁) (hM₁ : M₁ ≠ 0)
    (base : Test K A)
    (hbase_d : ∀ (L : ScaledModel v κ) i,
      (Read.tapMod c (d i) M_mid (x i) : Read L.series (fun _ => A)) ≤ base.read L)
    (hbase_d1 : ∀ (L : ScaledModel v κ) i,
      (Read.tapMod c (d i) M₁ (x i) : Read L.series (fun _ => A)) ≤ base.read L)
    (hbase_m0 : ∀ (L : ScaledModel v κ) i,
      (Read.tapMod c T_P M₀ (x i) : Read L.series (fun _ => A)) ≤ base.read L) :
    let tapQ : Test K A := ∑ i : I, Test.tap ⟨c, x i, hx i, M_mid⟩ T_P
    let tapF : Test K A := ∑ i : I, Test.tap ⟨c, x i, hx i, M₁⟩ T_P
    let ℓQ : ℝ := ∑ i : I, c.J.mass * (T_P - d i) * (Module.finrank ℚ K * (Real.log M_mid - Real.log M₀))
    let ℓF : ℝ := ∑ i : I, c.J.mass * (T_P - d i) * (Module.finrank ℚ K * (Real.log M₁ - Real.log M₀))
    0 ≤ ℓQ - (R.net b (base + tapQ) - R.net b base) ∧
      ℓQ - (R.net b (base + tapQ) - R.net b base) ≤ ℓF - (R.net b (base + tapF) - R.net b base) := by
  intro tapQ tapF ℓQ ℓF
  have hstep (ε : ℝ) (hε : 0 < ε) :
      -(ε) ≤ ℓQ - (R.net b (base + tapQ) - R.net b base) ∧
      ℓQ - (R.net b (base + tapQ) - R.net b base) ≤
        ℓF - (R.net b (base + tapF) - R.net b base) + ε := by
    have he : 0 < ε / 4 := by positivity
    obtain ⟨a, ha⟩ := hR _ he
    have hsh := reserve_prefix_shortfall hb c x hx d T_P hd h0m hm1 hM₁ (base + a)
      (fun L i => (hbase_d L i).trans (by rw [Test.read_add]; exact le_sup_left))
      (fun L i => (hbase_d1 L i).trans (by rw [Test.read_add]; exact le_sup_left))
      (fun L i => (hbase_m0 L i).trans (by rw [Test.read_add]; exact le_sup_left))
    dsimp only at hsh
    have h1 := abs_le.mp (Background.net_close hb ha base)
    have h2 := abs_le.mp (Background.net_close hb ha (base + tapQ))
    have h3 := abs_le.mp (Background.net_close hb ha (base + tapF))
    have hassocQ : base + a + tapQ = base + tapQ + a := by abel
    have hassocF : base + a + tapF = base + tapF + a := by abel
    rw [hassocQ, hassocF] at hsh
    dsimp only [ℓQ, ℓF]
    exact ⟨by linarith only [hsh.1, h1.1, h2.2, hε], by linarith only [hsh.2, h2.1, h3.2, hε]⟩
  refine ⟨?_, le_of_forall_pos_le_add (fun ε hε => (hstep ε hε).2)⟩
  have hneg : -(ℓQ - (R.net b (base + tapQ) - R.net b base)) ≤ 0 :=
    le_of_forall_pos_le_add fun ε hε => by linarith only [(hstep ε hε).1]
  linarith only [hneg]

/-- Exact `Read` equality between `Test.tap ⟨Cut.full I, f, hf, P_L⟩ T_P` (`0 < P_L`) and
`Read.tap (up T_P) (fun _ x => modO P_L (f x))`. -/
lemma test_tap_full_mod_read [Profiles] {v : FinPlace K} {κ : ℝ} (S : ScaledModel v κ)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
    {f : X → 𝓞 K} (hf : A.Typed I f) {P_L : ℕ} [NeZero P_L] (T_P : ℝ) :
    (Test.tap (⟨Cut.full I, f, hf, P_L⟩ : Tap K A) T_P).read S =
      Read.tap (up T_P) (fun _ x => modO P_L (f x)) := by
  change (Test.tap (⟨⟨I, I, le_rfl⟩, f, hf, P_L⟩ : Tap K A) T_P).read S = _
  rw [TwoBand.Calibration.test_tap_mask S le_rfl hf P_L T_P, Probe.mask_self]
  refine Read.ext fun W x hx => ?_
  have htyped := hf.post (modO P_L)
  rw [World.sees_read (.of_forall fun _ => htyped), World.has_tap, World.sees_tap]
  exact and_congr_right fun _ => and_iff_right (hx.typed (.of_forall fun _ => htyped))

/-- Exact `Read` equality between `Test.tap ⟨Cut.full I, f, hf, 0⟩ d` and
`Read.tap (up d) (fun _ x => f x)` (using a finite separating modulus `m₀ > 0` from the `ℤ`-basis
of `𝓞 K`!). -/
lemma test_tap_full_exact_read [Profiles] {v : FinPlace K} {κ : ℝ} (S : ScaledModel v κ)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
    {f : X → 𝓞 K} (hf : A.Typed I f) (d : ℝ) :
    (Test.tap (⟨Cut.full I, f, hf, 0⟩ : Tap K A) d).read S =
      Read.tap (up d) (fun _ x => f x) := by
  let _ := Fintype.ofFinite X
  let b := NumberField.RingOfIntegers.basis K
  let m₀ : ℕ := 1 + ∑ p : X × X, ∑ i, (b.repr (f p.1 - f p.2) i).natAbs
  have hm₀_pos : 0 < m₀ := Nat.add_pos_left Nat.zero_lt_one _
  have _ : NeZero m₀ := ⟨hm₀_pos.ne'⟩
  have hfib : ∀ x₁ x₂ : X, modO m₀ (f x₁) = modO m₀ (f x₂) ↔ f x₁ = f x₂ := by
    intro x₁ x₂
    refine ⟨fun h => ?_, fun h => congrArg (modO m₀) h⟩
    have h0 : modO m₀ (f x₁ - f x₂) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨q, hq⟩ := modO_eq_zero.mp h0
    have hcoord : ∀ i, b.repr (f x₁ - f x₂) i = 0 := by
      intro i
      have hdiv : (m₀ : ℤ) ∣ b.repr (f x₁ - f x₂) i := by
        refine ⟨b.repr q i, ?_⟩
        have hq' : f x₁ - f x₂ = (m₀ : ℤ) • q := by
          rw [hq, zsmul_eq_mul, Int.cast_natCast]
        rw [hq', map_smul, Finsupp.smul_apply, smul_eq_mul]
      have hnat_div : m₀ ∣ (b.repr (f x₁ - f x₂) i).natAbs := by
        exact_mod_cast Int.natAbs_dvd_natAbs.mpr hdiv
      have hlt : (b.repr (f x₁ - f x₂) i).natAbs < m₀ := by
        have h1 : (b.repr (f x₁ - f x₂) i).natAbs ≤ ∑ j, (b.repr (f x₁ - f x₂) j).natAbs :=
          Finset.single_le_sum (f := fun j => (b.repr (f x₁ - f x₂) j).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have h2 : (∑ j, (b.repr (f x₁ - f x₂) j).natAbs) ≤
            ∑ p : X × X, ∑ j, (b.repr (f p.1 - f p.2) j).natAbs :=
          Finset.single_le_sum (f := fun p : X × X => ∑ j, (b.repr (f p.1 - f p.2) j).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (x₁, x₂))
        dsimp only [m₀]; omega
      have h0_nat : (b.repr (f x₁ - f x₂) i).natAbs = 0 :=
        Nat.eq_zero_of_dvd_of_lt hnat_div hlt
      exact Int.natAbs_eq_zero.mp h0_nat
    have hrepr0 : b.repr (f x₁ - f x₂) = 0 := by ext i; exact hcoord i
    exact sub_eq_zero.mp (b.repr.injective (hrepr0.trans (map_zero b.repr).symm))
  have hfib_eq : Read.tap (L := S.series) (A := fun _ => A) (up d) (fun _ x => f x) =
      Read.tap (up d) (fun _ x => modO m₀ (f x)) :=
    TwoBand.Calibration.tap_eq_of_fibers (A := A) (g := f) (h := modO m₀ ∘ f)
      S.series (up d) (fun x₁ x₂ => (hfib x₁ x₂).symm)
  rw [Test.read_tap, Tap.read]
  refine le_antisymm (Read.tapMod_le_tap hf) ?_
  rw [hfib_eq, ← test_tap_full_mod_read S hf (P_L := m₀) d, Test.read_tap, Tap.read]
  exact Read.tapMod_dvd hf (dvd_zero m₀)

/-- `uniformAverage` of a coordinate function on `(piMarkerState pkt).X × U` equals its
`uniformAverage` on the single factor `(pkt w₀).X`. -/
theorem uniformAverage_pi_prod_eq {Word Y U : Type} [Fintype Word] [Nonempty Word] [Fintype Y]
    [Finite U] [Nonempty U]
    (pkt : Word → TwoBand.Calibration.Period.MarkerState K Y)
    (w₀ : Word) (f : (pkt w₀).X → ℝ) :
    uniformAverage (fun z : (piMarkerState pkt).X × U => f (z.1 w₀)) = uniformAverage f := by
  change uniformAverage (fun z : (∀ w : Word, (pkt w).X) × U => f (z.1 w₀)) = uniformAverage f
  rw [uniformAverage_fst (f := fun x : ∀ w : Word, (pkt w).X => f (x w₀))]
  let _ : ∀ w, Fintype (pkt w).X := fun w => Fintype.ofFinite (pkt w).X
  let _ : Fintype ((piMarkerState pkt).X) := Pi.instFintype
  have h1 := uniformAverage_eq (fun x : ∀ w : Word, (pkt w).X => f (x w₀))
  have h2 := uniformAverage_eq f
  rw [h1, h2]
  -- Split `∀ w : Word, (pkt w).X` via `Equiv.piSplitAt w₀`!
  let e_sp := Equiv.piSplitAt w₀ (fun w : Word => (pkt w).X)
  rw [Fintype.expect_equiv e_sp (fun x : ∀ w : Word, (pkt w).X => f (x w₀))
    (fun p : (pkt w₀).X × (∀ w : {w : Word // w ≠ w₀}, (pkt w.1).X) => f p.1)
    (fun _ => rfl)]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp only [Fintype.expect_const]

/-- **Exact `matCost` ↔ `bg_X.net` bridge on a split `X` (or `Z`) block**:
for any `pkt_X : (Fin n × Rest) → MarkerState K (LeafPath tree × Fin m_row)`, `run_X`,
unimodular `M_rest : Matrix Rest Rest (𝓞 K)`, and unimodular `M₀ : Matrix (Fin n) (Fin n) (𝓞 K)`,
with primed outputs `x_prime i α d w = ∑ β, M_rest α β * rb_X.out w ((i, β), d)`,
EVERY pure test `T_base_X + T_row_pure M₀` (and `T_base_X` itself, and prior `T_marks_X + T_pref_X`)
has IDENTICAL `Read` (hence identical `bg_X.net b` at EVERY `b.At v κ`!) to the corresponding
`Period.before + Period.outputs (matOutputs ...)` test! -/
theorem env_X_read_identities [Profiles]
    {n m_row q : ℕ} [NeZero q] [Nonempty (Fin n)] {Rest : Type} [Fintype Rest] [Nonempty Rest]
    {I : Sector} {tree : GateTree} {η : ℝ} {δ : 𝓞 K} {ta : TreeAngle tree η I} {H : ℝ}
    (pkt_X : (Fin n × Rest) → TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin m_row))
    (B_X : (Fin n × Rest) → LeafPath tree → Matrix (Fin q) (Fin m_row) (𝓞 K))
    (run_X : ∀ w, TwoBand.Calibration.Period.Run (pkt_X w).A δ ta H
      (TwoBand.Calibration.Period.input δ (pkt_X w).R (fun p d => (p, d)) (B_X w)))
    (M_rest : Matrix Rest Rest (𝓞 K)) (hdet_rest : IsUnit M_rest.det)
    (T_M : ℝ) :
    let arr_X := piMarkerState pkt_X
    let rb_X : TwoBand.Calibration.Period.Original arr_X.R δ ta (fun w p d => (w, p, d)) B_X H :=
      (family_of_runs run_X).choose
    let A_X : Env (arr_X.X × rb_X.U) := arr_X.A.prod rb_X.E
    let x_prime (i : Fin n) (α : Rest) (d : Fin q) (w : arr_X.X × rb_X.U) : 𝓞 K :=
      ∑ β : Rest, M_rest α β * rb_X.out w ((i, β), d)
    let hx_pr : ∀ i α d, A_X.Typed I (x_prime i α d) := fun i α d _ _ h =>
      Finset.sum_congr rfl fun β _ =>
        congrArg (M_rest α β * ·) (congrFun (rb_X.typed h) ((i, β), d))
    let T_marks_X : Test K A_X := (TwoBand.Calibration.Period.before arr_X.R T_M).pull Env.local_fst
    let T_pref_X (P_L : ℕ) (T_P : ℝ) : Test K A_X :=
      ∑ i : Fin n, ∑ α : Rest, ∑ d : Fin q, Test.tap ⟨Cut.full I, x_prime i α d, hx_pr i α d, P_L⟩ T_P
    let T_basal_X (d_α : Rest → ℝ) : Test K A_X :=
      ∑ i : Fin n, ∑ α : Rest, ∑ d : Fin q, Test.tap ⟨Cut.full I, x_prime i α d, hx_pr i α d, 0⟩ (d_α α)
    let T_base_X (P_L : ℕ) (T_P : ℝ) (d_α : Rest → ℝ) : Test K A_X :=
      T_marks_X + T_pref_X P_L T_P + T_basal_X d_α
    -- 1. Pure test `T_base_X + T_row_pure M₀` matches `before + matOutputs (M₀ ⊗ M_rest)`.
    (∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
        (M₀ : Matrix (Fin n) (Fin n) (𝓞 K)), IsUnit M₀.det →
        ∀ {P_L : ℕ} [NeZero P_L] (T_P : ℝ) (d_α : Rest → ℝ) (h : Fin n → ℝ), (∀ i, 0 ≤ h i) →
      let y_row (i : Fin n) (α : Rest) (d : Fin q) (w : arr_X.X × rb_X.U) : 𝓞 K :=
        ∑ j : Fin n, M₀ i j * x_prime j α d w
      let hy : ∀ i α d, A_X.Typed I (y_row i α d) := fun i α d _ _ h0 =>
        Finset.sum_congr rfl fun j _ => congrArg (M₀ i j * ·) (hx_pr j α d h0)
      let T_row_pure : Test K A_X :=
        ∑ i : Fin n, ∑ α : Rest, ∑ d : Fin q,
          Test.tap ⟨Cut.full I, y_row i α d, hy i α d, 0⟩ (d_α α + h i)
      let M_full : Matrix (Fin n × Rest) (Fin n × Rest) (𝓞 K) :=
        Matrix.of fun w₁ w₂ => M₀ w₁.1 w₂.1 * M_rest w₁.2 w₂.2
      (T_base_X P_L T_P d_α + T_row_pure).read L =
        (T_marks_X + TwoBand.Calibration.Period.outputs
          (matOutputs M_full P_L (fun w => d_α w.2 + h w.1) T_P) rb_X.typed).read L) ∧
    -- 2. Base test `T_base_X` matches `before + matOutputs (1 ⊗ M_rest)` at `h = 0`.
    (∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
        {P_L : ℕ} [NeZero P_L] (T_P : ℝ) (d_α : Rest → ℝ),
      let M_1 : Matrix (Fin n × Rest) (Fin n × Rest) (𝓞 K) :=
        Matrix.of fun w₁ w₂ => (1 : Matrix (Fin n) (Fin n) (𝓞 K)) w₁.1 w₂.1 * M_rest w₁.2 w₂.2
      (T_base_X P_L T_P d_α).read L =
        (T_marks_X + TwoBand.Calibration.Period.outputs
          (matOutputs M_1 P_L (fun w => d_α w.2) T_P) rb_X.typed).read L) ∧
    -- 3. Prior test `T_marks_X + T_pref_X` matches `before + fullOutputs P_L 0 T_P`.
    (∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
        {P_L : ℕ} [NeZero P_L] (T_P : ℝ),
      (T_marks_X + T_pref_X P_L T_P).read L =
        (T_marks_X + TwoBand.Calibration.Period.outputs
          (fullOutputs P_L 0 T_P) rb_X.typed).read L) := by
  intro arr_X rb_X A_X x_prime hx_pr T_marks_X T_pref_X T_basal_X T_base_X
  -- Shared prefix read equality `T_pref_X P_L T_P` = `outputs (prefixOutput)`!
  have hpref_eq {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) {P_L : ℕ} [NeZero P_L] (T_P : ℝ) :
      (T_pref_X P_L T_P).read L =
        (∑ jk : (Fin n × Rest) × Fin q, (prefixOutput (K := K) P_L jk.1 jk.2 T_P).test rb_X.typed).read L := by
    have hraw (i : Fin n) (d : Fin q) :
        (∑ α : Rest, Test.tap ⟨Cut.full I, x_prime i α d, hx_pr i α d, P_L⟩ T_P).read L =
        (∑ β : Rest, Test.tap ⟨Cut.full I, (fun w => rb_X.out w ((i, β), d)),
          (fun _ _ h => congrFun (rb_X.typed h) ((i, β), d)), P_L⟩ T_P).read L :=
      unimodular_pref_read_eq L M_rest hdet_rest
        (fun β w => rb_X.out w ((i, β), d)) (fun β _ _ h => congrFun (rb_X.typed h) ((i, β), d)) P_L T_P
    dsimp only [T_pref_X]
    rw [Test.read_sum, Test.read_sum]
    rw [sup_prod_univ (f := fun jk : (Fin n × Rest) × Fin q =>
          ((prefixOutput (K := K) P_L jk.1 jk.2 T_P).test rb_X.typed).read L),
      sup_prod_univ (f := fun w : Fin n × Rest =>
          Finset.univ.sup fun d : Fin q => ((prefixOutput (K := K) P_L w d T_P).test rb_X.typed).read L)]
    refine Finset.sup_congr rfl fun i _ => ?_
    rw [Test.read_sum]
    simp_rw [Test.read_sum]
    rw [sup_comm_univ (α := Rest) (β := Fin q), sup_comm_univ (α := Rest) (β := Fin q)]
    refine Finset.sup_congr rfl fun d _ => ?_
    have h1 := hraw i d
    rw [Test.read_sum, Test.read_sum] at h1
    rw [h1]
    refine Finset.sup_congr rfl fun β _ =>
      (test_tap_full_mod_read (A := A_X) L (fun _ _ h => congrFun (rb_X.typed h) ((i, β), d)) T_P).trans
        (TwoBand.Calibration.Period.Output.test_read (prefixOutput (K := K) P_L (i, β) d T_P) rb_X.typed L).symm
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Pure test `T_base_X + T_row_pure M₀`
    intro v κ L M₀ hdet₀ P_L _ T_P d_α h hh y_row hy T_row_pure M_full
    have hbas_red : (T_basal_X d_α + T_row_pure).read L = T_row_pure.read L := by
      dsimp only [T_basal_X, T_row_pure]
      rw [Test.read_add]
      simp_rw [Test.read_sum]
      have hcomm1 : (Finset.univ.sup fun i : Fin n => Finset.univ.sup fun α : Rest => Finset.univ.sup fun d : Fin q =>
            (Test.tap ⟨Cut.full I, x_prime i α d, hx_pr i α d, 0⟩ (d_α α)).read L) =
          Finset.univ.sup fun α : Rest => Finset.univ.sup fun d : Fin q => Finset.univ.sup fun i : Fin n =>
            (Test.tap ⟨Cut.full I, x_prime i α d, hx_pr i α d, 0⟩ (d_α α)).read L := by
        rw [Finset.sup_comm _ _ _]; refine Finset.sup_congr rfl fun α _ => Finset.sup_comm _ _ _
      have hcomm2 : (Finset.univ.sup fun i : Fin n => Finset.univ.sup fun α : Rest => Finset.univ.sup fun d : Fin q =>
            (Test.tap ⟨Cut.full I, y_row i α d, hy i α d, 0⟩ (d_α α + h i)).read L) =
          Finset.univ.sup fun α : Rest => Finset.univ.sup fun d : Fin q => Finset.univ.sup fun i : Fin n =>
            (Test.tap ⟨Cut.full I, y_row i α d, hy i α d, 0⟩ (d_α α + h i)).read L := by
        rw [Finset.sup_comm _ _ _]; refine Finset.sup_congr rfl fun α _ => Finset.sup_comm _ _ _
      rw [hcomm1, hcomm2, sup_sup_univ]
      refine Finset.sup_congr rfl fun α _ => ?_
      rw [sup_sup_univ]
      refine Finset.sup_congr rfl fun d _ => ?_
      have hpure := unimodular_pure_read_eq L M₀ hdet₀ (fun j w => x_prime j α d w)
        (fun j => hx_pr j α d) (d_α α) h hh
      dsimp only at hpure
      rw [Test.read_add, Test.read_sum, Test.read_sum] at hpure
      exact hpure
    have hrow_mat : T_row_pure.read L =
        (∑ jk : (Fin n × Rest) × Fin q,
          (matOutputs M_full P_L (fun w => d_α w.2 + h w.1) T_P (.inl jk)).test rb_X.typed).read L := by
      dsimp only [T_row_pure]
      rw [Test.read_sum, Test.read_sum,
        sup_prod_univ (f := fun jk : (Fin n × Rest) × Fin q =>
          ((matOutputs M_full P_L (fun w => d_α w.2 + h w.1) T_P (.inl jk)).test rb_X.typed).read L),
        sup_prod_univ (f := fun w : Fin n × Rest =>
          Finset.univ.sup fun d : Fin q =>
            ((matOutputs M_full P_L (fun w => d_α w.2 + h w.1) T_P (.inl (w, d))).test rb_X.typed).read L)]
      refine Finset.sup_congr rfl fun i _ => ?_
      rw [Test.read_sum]
      refine Finset.sup_congr rfl fun α _ => ?_
      rw [Test.read_sum]
      refine Finset.sup_congr rfl fun d _ => ?_
      rw [test_tap_full_exact_read L, TwoBand.Calibration.Period.Output.test_read]
      congr 1
      funext _ w
      dsimp only [y_row, x_prime, matOutputs, M_full]
      change (∑ j : Fin n, M₀ i j * ∑ β : Rest, M_rest α β * rb_X.out w ((j, β), d)) =
        ∑ ν : Fin n × Rest, M₀ i ν.1 * M_rest α ν.2 * rb_X.out w (ν, d)
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => (mul_assoc _ _ _).symm
    dsimp only [T_base_X]
    rw [Test.read_add, Test.read_add, Test.read_add, sup_assoc, sup_assoc,
      ← Test.read_add (t := T_basal_X d_α) (t' := T_row_pure), hbas_red, hrow_mat, hpref_eq L T_P]
    rw [Test.read_add, TwoBand.Calibration.Period.outputs, Fintype.sum_sum_type, Test.read_add]
    exact congrArg (T_marks_X.read L ⊔ ·) (sup_comm _ _)
  · -- Part 2: Base test `T_base_X`
    intro v κ L P_L _ T_P d_α M_1
    have hbas_eq : (T_basal_X d_α).read L =
        (∑ jk : (Fin n × Rest) × Fin q,
          (matOutputs M_1 P_L (fun w => d_α w.2) T_P (.inl jk)).test rb_X.typed).read L := by
      dsimp only [T_basal_X]
      rw [Test.read_sum, Test.read_sum,
        sup_prod_univ (f := fun jk : (Fin n × Rest) × Fin q =>
          ((matOutputs M_1 P_L (fun w => d_α w.2) T_P (.inl jk)).test rb_X.typed).read L),
        sup_prod_univ (f := fun w : Fin n × Rest =>
          Finset.univ.sup fun d : Fin q =>
            ((matOutputs M_1 P_L (fun w => d_α w.2) T_P (.inl (w, d))).test rb_X.typed).read L)]
      refine Finset.sup_congr rfl fun i _ => ?_
      rw [Test.read_sum]
      refine Finset.sup_congr rfl fun α _ => ?_
      rw [Test.read_sum]
      refine Finset.sup_congr rfl fun d _ => ?_
      rw [test_tap_full_exact_read L, TwoBand.Calibration.Period.Output.test_read]
      congr 1
      funext _ w
      dsimp only [x_prime, matOutputs, M_1]
      change (∑ β : Rest, M_rest α β * rb_X.out w ((i, β), d)) =
        ∑ ν : Fin n × Rest, (1 : Matrix (Fin n) (Fin n) (𝓞 K)) i ν.1 * M_rest α ν.2 * rb_X.out w (ν, d)
      rw [Fintype.sum_prod_type]
      symm
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun β _ => by simp
      · intro j _ hji; exact Finset.sum_eq_zero fun β _ => by simp [hji.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    dsimp only [T_base_X]
    rw [Test.read_add, Test.read_add, hpref_eq L T_P, hbas_eq, Test.read_add,
      TwoBand.Calibration.Period.outputs, Fintype.sum_sum_type, Test.read_add, sup_assoc]
    exact congrArg (T_marks_X.read L ⊔ ·) (sup_comm _ _)
  · -- Part 3: Prior test `T_marks_X + T_pref_X`
    intro v κ L P_L _ T_P
    rw [Test.read_add, Test.read_add, hpref_eq L T_P, TwoBand.Calibration.Period.outputs,
      Fintype.sum_sum_type, Test.read_add]
    have hlit_bot : (∑ jk : (Fin n × Rest) × Fin q,
        (fullOutputs (K := K) P_L 0 T_P (.inl jk)).test rb_X.typed).read L = ⊥ := by
      rw [Test.read_sum]
      refine le_bot_iff.mp (Finset.sup_le fun jk _ => ?_)
      rw [TwoBand.Calibration.Period.Output.test_read]
      change Read.tap (up (0 : ℝ)) _ ≤ ⊥
      rw [up_zero, Read.tap_zero]
    rw [hlit_bot, bot_sup_eq]
    rfl

set_option maxHeartbeats 1600000 in
/-- **Exact `𝒟 = (X, Z)` pure & mixed `matCost` ↔ `bg_X.net` / `(bgProd bg_X bg_Z).net` bridge**:
splits `arr_D`/`rb_D` on `Fin (n + n) × Rest` into independent `X` (`Fin.castAdd n`) and `Z`
(`Fin.natAdd n`) blocks and proves BOTH exact difference identities:
1. Pure test (`fromBlocks M₀ 0 0 1 ⊗ M_rest` minus `1 ⊗ M_rest`):
   `((n + n : ℕ) : ℝ) * (matCost arr_D ... - matCost arr_D ... 1) = (bg_X.net P.C (T_base_X + T_row_pure) - bg_X.net P.C T_base_X) / denom`.
2. Mixed test (`fromBlocks M₀ M₀ 0 1 ⊗ M_rest` minus `1 ⊗ M_rest`):
   `((n + n : ℕ) : ℝ) * (matCost arr_D ... - matCost arr_D ... 1) = ((bgProd bg_X bg_Z).net P.C (T_base_X.pull fst + T_base_Z.pull snd + T_row_mixed) - (bg_X.net P.C T_base_X + bg_Z.net P.C T_base_Z)) / denom`. -/
theorem env_D_split_XZ_diffs [Profiles]
    {n m_row q : ℕ} [NeZero q] [Nonempty (Fin n)] [Nonempty (Fin (n + n))]
    {Rest : Type} [Fintype Rest] [Nonempty Rest]
    {I : Sector} {tree : GateTree} {η : ℝ} {δ : 𝓞 K} {ta : TreeAngle tree η I} {H : ℝ}
    (pkt_D : (Fin (n + n) × Rest) → TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin m_row))
    (B_D : (Fin (n + n) × Rest) → LeafPath tree → Matrix (Fin q) (Fin m_row) (𝓞 K))
    (run_D : ∀ w, TwoBand.Calibration.Period.Run (pkt_D w).A δ ta H
      (TwoBand.Calibration.Period.input δ (pkt_D w).R (fun p d => (p, d)) (B_D w)))
    (M_rest : Matrix Rest Rest (𝓞 K)) (hdet_rest : IsUnit M_rest.det)
    (P : WindowPrice.System K) (T_M : ℝ) :
    let arr_D := piMarkerState pkt_D
    let rb_D : TwoBand.Calibration.Period.Original arr_D.R δ ta (fun w p d => (w, p, d)) B_D H :=
      (family_of_runs run_D).choose
    let pkt_X (w : Fin n × Rest) := pkt_D (Fin.castAdd n w.1, w.2)
    let pkt_Z (w : Fin n × Rest) := pkt_D (Fin.natAdd n w.1, w.2)
    let B_X (w : Fin n × Rest) := B_D (Fin.castAdd n w.1, w.2)
    let B_Z (w : Fin n × Rest) := B_D (Fin.natAdd n w.1, w.2)
    let run_X (w : Fin n × Rest) : TwoBand.Calibration.Period.Run (pkt_X w).A δ ta H
        (TwoBand.Calibration.Period.input δ (pkt_X w).R (fun p d => (p, d)) (B_X w)) :=
      run_D (Fin.castAdd n w.1, w.2)
    let run_Z (w : Fin n × Rest) : TwoBand.Calibration.Period.Run (pkt_Z w).A δ ta H
        (TwoBand.Calibration.Period.input δ (pkt_Z w).R (fun p d => (p, d)) (B_Z w)) :=
      run_D (Fin.natAdd n w.1, w.2)
    let arr_X := piMarkerState pkt_X
    let arr_Z := piMarkerState pkt_Z
    let rb_X : TwoBand.Calibration.Period.Original arr_X.R δ ta (fun w p d => (w, p, d)) B_X H :=
      (family_of_runs run_X).choose
    let rb_Z : TwoBand.Calibration.Period.Original arr_Z.R δ ta (fun w p d => (w, p, d)) B_Z H :=
      (family_of_runs run_Z).choose
    let A_X : Env (arr_X.X × rb_X.U) := arr_X.A.prod rb_X.E
    let A_Z : Env (arr_Z.X × rb_Z.U) := arr_Z.A.prod rb_Z.E
    let bg_X : Background A_X := TwoBand.Calibration.Period.background rb_X.C 1
    let bg_Z : Background A_Z := TwoBand.Calibration.Period.background rb_Z.C 1
    let x_prime (i : Fin n) (α : Rest) (d : Fin q) (w : arr_X.X × rb_X.U) : 𝓞 K :=
      ∑ β : Rest, M_rest α β * rb_X.out w ((i, β), d)
    let z_prime (i : Fin n) (α : Rest) (d : Fin q) (w : arr_Z.X × rb_Z.U) : 𝓞 K :=
      ∑ β : Rest, M_rest α β * rb_Z.out w ((i, β), d)
    let hx_pr : ∀ i α d, A_X.Typed I (x_prime i α d) := fun i α d _ _ h =>
      Finset.sum_congr rfl fun β _ =>
        congrArg (M_rest α β * ·) (congrFun (rb_X.typed h) ((i, β), d))
    let hz_pr : ∀ i α d, A_Z.Typed I (z_prime i α d) := fun i α d _ _ h =>
      Finset.sum_congr rfl fun β _ =>
        congrArg (M_rest α β * ·) (congrFun (rb_Z.typed h) ((i, β), d))
    let T_base_X (P_L : ℕ) (T_P : ℝ) (d_α : Rest → ℝ) : Test K A_X :=
      (TwoBand.Calibration.Period.before arr_X.R T_M).pull Env.local_fst +
      (∑ i : Fin n, ∑ α : Rest, ∑ d : Fin q, Test.tap ⟨Cut.full I, x_prime i α d, hx_pr i α d, P_L⟩ T_P) +
      (∑ i : Fin n, ∑ α : Rest, ∑ d : Fin q, Test.tap ⟨Cut.full I, x_prime i α d, hx_pr i α d, 0⟩ (d_α α))
    let T_base_Z (P_L : ℕ) (T_P : ℝ) (d_α : Rest → ℝ) : Test K A_Z :=
      (TwoBand.Calibration.Period.before arr_Z.R T_M).pull Env.local_fst +
      (∑ i : Fin n, ∑ α : Rest, ∑ d : Fin q, Test.tap ⟨Cut.full I, z_prime i α d, hz_pr i α d, P_L⟩ T_P) +
      (∑ i : Fin n, ∑ α : Rest, ∑ d : Fin q, Test.tap ⟨Cut.full I, z_prime i α d, hz_pr i α d, 0⟩ (d_α α))
    let M_D_full (M_D : Matrix (Fin (n + n)) (Fin (n + n)) (𝓞 K)) :
        Matrix (Fin (n + n) × Rest) (Fin (n + n) × Rest) (𝓞 K) :=
      Matrix.of fun w₁ w₂ => M_D w₁.1 w₂.1 * M_rest w₁.2 w₂.2
    let denom : ℝ := (Fintype.card Rest : ℝ) * (q : ℝ) * I.mass
    -- 1. Pure test difference identity:
    (∀ (M₀ : Matrix (Fin n) (Fin n) (𝓞 K)), IsUnit M₀.det →
        ∀ {P_L : ℕ} [NeZero P_L] (T_P : ℝ) (d_α : Rest → ℝ) (h : Fin n → ℝ), (∀ i, 0 ≤ h i) →
      let M_pure : Matrix (Fin (n + n)) (Fin (n + n)) (𝓞 K) :=
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀ 0 0 1)
      let h_pad : Fin (n + n) → ℝ := fun idx =>
        match finSumFinEquiv.symm idx with | .inl i => h i | .inr _ => 0
      let y_row (i : Fin n) (α : Rest) (d : Fin q) (w : arr_X.X × rb_X.U) : 𝓞 K :=
        ∑ j : Fin n, M₀ i j * x_prime j α d w
      let hy : ∀ i α d, A_X.Typed I (y_row i α d) := fun i α d _ _ h0 =>
        Finset.sum_congr rfl fun j _ => congrArg (M₀ i j * ·) (hx_pr j α d h0)
      let T_row_pure : Test K A_X :=
        ∑ i : Fin n, ∑ α : Rest, ∑ d : Fin q,
          Test.tap ⟨Cut.full I, y_row i α d, hy i α d, 0⟩ (d_α α + h i)
      ((n + n : ℕ) : ℝ) *
          (matCost arr_D (fun w p d => (w, p, d)) B_D rb_D P T_M
              (M_D_full M_pure) P_L T_P (fun w => d_α w.2 + h_pad w.1) -
           matCost arr_D (fun w p d => (w, p, d)) B_D rb_D P T_M
              (M_D_full 1) P_L T_P (fun w => d_α w.2)) =
        (bg_X.net P.C (T_base_X P_L T_P d_α + T_row_pure) - bg_X.net P.C (T_base_X P_L T_P d_α)) / denom) ∧
    -- 2. Mixed test difference identity:
    (∀ (M₀ : Matrix (Fin n) (Fin n) (𝓞 K)), IsUnit M₀.det →
        ∀ {P_L : ℕ} [NeZero P_L] (T_P : ℝ) (d_α : Rest → ℝ) (h : Fin n → ℝ), (∀ i, 0 ≤ h i) →
      let M_mix : Matrix (Fin (n + n)) (Fin (n + n)) (𝓞 K) :=
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀ M₀ 0 1)
      let h_pad : Fin (n + n) → ℝ := fun idx =>
        match finSumFinEquiv.symm idx with | .inl i => h i | .inr _ => 0
      let xz_row (i : Fin n) (α : Rest) (d : Fin q) (w : (arr_X.X × rb_X.U) × (arr_Z.X × rb_Z.U)) : 𝓞 K :=
        ∑ j : Fin n, M₀ i j * (x_prime j α d w.1 + z_prime j α d w.2)
      let hxz : ∀ i α d, (A_X.prod A_Z).Typed I (xz_row i α d) := fun i α d _ _ h0 =>
        Finset.sum_congr rfl fun j _ =>
          congrArg (M₀ i j * ·) (congrArg₂ (· + ·) (hx_pr j α d h0.1) (hz_pr j α d h0.2))
      let T_row_mixed : Test K (A_X.prod A_Z) :=
        ∑ i : Fin n, ∑ α : Rest, ∑ d : Fin q,
          Test.tap ⟨Cut.full I, xz_row i α d, hxz i α d, 0⟩ (d_α α + h i)
      ((n + n : ℕ) : ℝ) *
          (matCost arr_D (fun w p d => (w, p, d)) B_D rb_D P T_M
              (M_D_full M_mix) P_L T_P (fun w => d_α w.2 + h_pad w.1) -
           matCost arr_D (fun w p d => (w, p, d)) B_D rb_D P T_M
              (M_D_full 1) P_L T_P (fun w => d_α w.2)) =
        ((bgProd bg_X bg_Z).net P.C
            ((T_base_X P_L T_P d_α).pull Env.local_fst +
             (T_base_Z P_L T_P d_α).pull Env.local_snd + T_row_mixed) -
          (bg_X.net P.C (T_base_X P_L T_P d_α) + bg_Z.net P.C (T_base_Z P_L T_P d_α))) / denom) := by
  intro arr_D rb_D pkt_X pkt_Z B_X B_Z run_X run_Z arr_X arr_Z rb_X rb_Z A_X A_Z bg_X bg_Z
    x_prime z_prime hx_pr hz_pr T_base_X T_base_Z M_D_full denom
  have hX_id := env_X_read_identities pkt_X B_X run_X M_rest hdet_rest T_M
  have hZ_id := env_X_read_identities pkt_Z B_Z run_Z M_rest hdet_rest T_M
  obtain ⟨e_D, _, hiso_D, hout_D, hread_D⟩ := (family_of_runs run_D).choose_spec
  obtain ⟨e_X, _, hiso_X, hout_X, hread_X⟩ := (family_of_runs run_X).choose_spec
  obtain ⟨e_Z, _, hiso_Z, hout_Z, hread_Z⟩ := (family_of_runs run_Z).choose_spec
  -- Build the exact `Env.IsIso` `φ : arr_D.X × rb_D.U ≃ (arr_X.X × rb_X.U) × (arr_Z.X × rb_Z.U)`!
  let φ : arr_D.X × rb_D.U ≃ (arr_X.X × rb_X.U) × (arr_Z.X × rb_Z.U) :=
    { toFun := fun z =>
        ((fun w => z.1 (Fin.castAdd n w.1, w.2), e_X.symm fun w => e_D z.2 (Fin.castAdd n w.1, w.2)),
         (fun w => z.1 (Fin.natAdd n w.1, w.2), e_Z.symm fun w => e_D z.2 (Fin.natAdd n w.1, w.2)))
      invFun := fun p =>
        (fun w =>
          Fin.addCases (motive := fun i => (pkt_D (i, w.2)).X)
            (fun i => p.1.1 (i, w.2)) (fun i => p.2.1 (i, w.2)) w.1,
         e_D.symm fun w =>
          Fin.addCases (motive := fun i => (run_D (i, w.2)).U)
            (fun i => e_X p.1.2 (i, w.2)) (fun i => e_Z p.2.2 (i, w.2)) w.1)
      left_inv := fun z => by
        apply Prod.ext
        · funext ⟨i, α⟩
          exact Fin.addCases (motive := fun i =>
              Fin.addCases (motive := fun i => (pkt_D (i, α)).X)
                (fun j => z.1 (Fin.castAdd n j, α)) (fun j => z.1 (Fin.natAdd n j, α)) i = z.1 (i, α))
            (fun j => Fin.addCases_left j) (fun j => Fin.addCases_right j) i
        · apply e_D.injective
          rw [e_D.apply_symm_apply]
          funext ⟨i, α⟩
          exact Fin.addCases (motive := fun i =>
              Fin.addCases (motive := fun i => (run_D (i, α)).U)
                (fun j => e_X (e_X.symm fun w => e_D z.2 (Fin.castAdd n w.1, w.2)) (j, α))
                (fun j => e_Z (e_Z.symm fun w => e_D z.2 (Fin.natAdd n w.1, w.2)) (j, α)) i = e_D z.2 (i, α))
            (fun j => by rw [Fin.addCases_left, e_X.apply_symm_apply])
            (fun j => by rw [Fin.addCases_right, e_Z.apply_symm_apply]) i
      right_inv := fun p => by
        apply Prod.ext <;> apply Prod.ext
        · funext ⟨i, α⟩; dsimp only; exact Fin.addCases_left i
        · apply e_X.injective; rw [e_X.apply_symm_apply]; funext ⟨i, α⟩
          dsimp only; rw [e_D.apply_symm_apply]; exact Fin.addCases_left i
        · funext ⟨i, α⟩; dsimp only; exact Fin.addCases_right i
        · apply e_Z.injective; rw [e_Z.apply_symm_apply]; funext ⟨i, α⟩
          dsimp only; rw [e_D.apply_symm_apply]; exact Fin.addCases_right i }
  have hφ_iso : (arr_D.A.prod rb_D.E).IsIso (A_X.prod A_Z) φ := by
    intro I' z₁ z₂
    constructor
    · rintro ⟨h1, h2⟩
      have h2' := (hiso_D I' z₁.2 z₂.2).mp h2
      refine ⟨⟨fun w => h1 _, (hiso_X I' _ _).mpr fun w => ?_⟩,
        ⟨fun w => h1 _, (hiso_Z I' _ _).mpr fun w => ?_⟩⟩
      · change (run_X w).E.rel I' (e_X (e_X.symm _) w) (e_X (e_X.symm _) w)
        rw [e_X.apply_symm_apply, e_X.apply_symm_apply]
        exact h2' _
      · change (run_Z w).E.rel I' (e_Z (e_Z.symm _) w) (e_Z (e_Z.symm _) w)
        rw [e_Z.apply_symm_apply, e_Z.apply_symm_apply]
        exact h2' _
    · rintro ⟨⟨hX1, hX2⟩, ⟨hZ1, hZ2⟩⟩
      have hX2' := (hiso_X I' _ _).mp hX2
      have hZ2' := (hiso_Z I' _ _).mp hZ2
      refine ⟨fun ⟨i, α⟩ => ?_, (hiso_D I' z₁.2 z₂.2).mpr fun ⟨i, α⟩ => ?_⟩
      · exact Fin.addCases (motive := fun i => (pkt_D (i, α)).A.rel I' (z₁.1 (i, α)) (z₂.1 (i, α)))
          (fun j => hX1 (j, α)) (fun j => hZ1 (j, α)) i
      · refine Fin.addCases (motive := fun i => (run_D (i, α)).E.rel I' (e_D z₁.2 (i, α)) (e_D z₂.2 (i, α)))
          (fun j => ?_) (fun j => ?_) i
        · have h1 := hX2' (j, α)
          change (run_X (j, α)).E.rel I' (e_X (e_X.symm _) (j, α)) (e_X (e_X.symm _) (j, α)) at h1
          rw [e_X.apply_symm_apply, e_X.apply_symm_apply] at h1
          exact h1
        · have h1 := hZ2' (j, α)
          change (run_Z (j, α)).E.rel I' (e_Z (e_Z.symm _) (j, α)) (e_Z (e_Z.symm _) (j, α)) at h1
          rw [e_Z.apply_symm_apply, e_Z.apply_symm_apply] at h1
          exact h1
  have hφ_loc : (arr_D.A.prod rb_D.E).Local (A_X.prod A_Z) φ := fun I' x y h => (hφ_iso I' x y).mp h
  have hφ1_loc : (arr_D.A.prod rb_D.E).Local A_X (fun z => (φ z).1) :=
    fun I' x y h => ((hφ_iso I' x y).mp h).1
  have hφ2_loc : (arr_D.A.prod rb_D.E).Local A_Z (fun z => (φ z).2) :=
    fun I' x y h => ((hφ_iso I' x y).mp h).2
  -- Intertwining of `rb_D.out` with `rb_X.out` / `rb_Z.out`:
  have hout_X_phi (z : arr_D.X × rb_D.U) (w : Fin n × Rest) (d : Fin q) :
      rb_D.out z ((Fin.castAdd n w.1, w.2), d) = rb_X.out (φ z).1 (w, d) := by
    refine (hout_D z (Fin.castAdd n w.1, w.2) d).trans ?_
    refine Eq.trans ?_ (hout_X (φ z).1 w d).symm
    dsimp only [φ, Equiv.coe_fn_mk, run_X]
    rw [e_X.apply_symm_apply]
  have hout_Z_phi (z : arr_D.X × rb_D.U) (w : Fin n × Rest) (d : Fin q) :
      rb_D.out z ((Fin.natAdd n w.1, w.2), d) = rb_Z.out (φ z).2 (w, d) := by
    refine (hout_D z (Fin.natAdd n w.1, w.2) d).trans ?_
    refine Eq.trans ?_ (hout_Z (φ z).2 w d).symm
    dsimp only [φ, Equiv.coe_fn_mk, run_Z]
    rw [e_Z.apply_symm_apply]
  -- Intertwining of `rb_D.C.read L 1` with `(bgProd bg_X bg_Z).read L`:
  have hR_eq {ι : Type} {u : Ultrafilter ι} (L : Series u) :
      (TwoBand.Calibration.Period.background rb_D.C 1).read L =
        ((bgProd bg_X bg_Z).read L).comap (B := fun _ => arr_D.A.prod rb_D.E) (fun _ => φ) := by
    refine (hread_D L 1).trans ?_
    symm
    change (((rb_X.C.read L 1).comap (fun _ => Prod.fst) ⊔
      (rb_Z.C.read L 1).comap (fun _ => Prod.snd)).comap
      (B := fun _ => arr_D.A.prod rb_D.E) (fun _ => φ)) = _
    rw [Read.comap_sup (.of_forall fun _ => hφ_loc),
      Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hφ_loc),
      Read.comap_comap (.of_forall fun _ => Env.local_snd) (.of_forall fun _ => hφ_loc)]
    have h1 : (rb_X.C.read L 1).comap (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (φ z).1) =
        (Finset.univ.sup fun j : Fin n × Rest =>
          ((run_X j).C.read L 1).comap (B := fun _ => A_X) (fun _ z => (z.1 j, e_X z.2 j))).comap
          (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (φ z).1) :=
      congrArg (fun R : Read L (fun _ => A_X) =>
        R.comap (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (φ z).1)) (hread_X L 1)
    have h2 : (rb_Z.C.read L 1).comap (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (φ z).2) =
        (Finset.univ.sup fun j : Fin n × Rest =>
          ((run_Z j).C.read L 1).comap (B := fun _ => A_Z) (fun _ z => (z.1 j, e_Z z.2 j))).comap
          (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (φ z).2) :=
      congrArg (fun R : Read L (fun _ => A_Z) =>
        R.comap (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (φ z).2)) (hread_Z L 1)
    rw [h1, h2, Read.comap_finset_sup (.of_forall fun _ => hφ1_loc),
      Read.comap_finset_sup (.of_forall fun _ => hφ2_loc)]
    symm
    have hcomp_X (w : Fin n × Rest) :
        (((run_X w).C.read L 1).comap (B := fun _ => A_X) (fun _ z => (z.1 w, e_X z.2 w))).comap
          (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (φ z).1) =
        ((run_D (Fin.castAdd n w.1, w.2)).C.read L 1).comap (B := fun _ => arr_D.A.prod rb_D.E)
          (fun _ z => (z.1 (Fin.castAdd n w.1, w.2), e_D z.2 (Fin.castAdd n w.1, w.2))) := by
      have hl : A_X.Local ((pkt_X w).A.prod (run_X w).E) (fun z => (z.1 w, e_X z.2 w)) :=
        fun I' x y h => ⟨h.1 w, ((hiso_X I' x.2 y.2).mp h.2) w⟩
      rw [Read.comap_comap (.of_forall fun _ => hl) (.of_forall fun _ => hφ1_loc)]
      congr 1; funext _ z; exact Prod.ext rfl (congrFun (e_X.apply_symm_apply _) w)
    have hcomp_Z (w : Fin n × Rest) :
        (((run_Z w).C.read L 1).comap (B := fun _ => A_Z) (fun _ z => (z.1 w, e_Z z.2 w))).comap
          (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (φ z).2) =
        ((run_D (Fin.natAdd n w.1, w.2)).C.read L 1).comap (B := fun _ => arr_D.A.prod rb_D.E)
          (fun _ z => (z.1 (Fin.natAdd n w.1, w.2), e_D z.2 (Fin.natAdd n w.1, w.2))) := by
      have hl : A_Z.Local ((pkt_Z w).A.prod (run_Z w).E) (fun z => (z.1 w, e_Z z.2 w)) :=
        fun I' x y h => ⟨h.1 w, ((hiso_Z I' x.2 y.2).mp h.2) w⟩
      rw [Read.comap_comap (.of_forall fun _ => hl) (.of_forall fun _ => hφ2_loc)]
      congr 1; funext _ z; exact Prod.ext rfl (congrFun (e_Z.apply_symm_apply _) w)
    simp_rw [hcomp_X, hcomp_Z]
    -- Split `Finset.univ : Finset (Fin (n + n) × Rest)` into `castAdd` and `natAdd`!
    refine (sup_prod_univ (f := fun w : Fin (n + n) × Rest =>
        ((run_D w).C.read L 1).comap (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (z.1 w, e_D z.2 w)))).trans ?_
    rw [sup_equiv_univ finSumFinEquiv.symm _
        (fun s : Fin n ⊕ Fin n => Finset.univ.sup fun α : Rest =>
          ((run_D (finSumFinEquiv s, α)).C.read L 1).comap (B := fun _ => arr_D.A.prod rb_D.E)
            (fun _ z => (z.1 (finSumFinEquiv s, α), e_D z.2 (finSumFinEquiv s, α))))
        (fun i => by
          have hi := finSumFinEquiv.apply_symm_apply i
          revert hi; generalize finSumFinEquiv (finSumFinEquiv.symm i) = j; rintro rfl; rfl),
      sup_sum_univ,
      sup_prod_univ (f := fun w : Fin n × Rest =>
        ((run_D (Fin.castAdd n w.1, w.2)).C.read L 1).comap (B := fun _ => arr_D.A.prod rb_D.E)
          (fun _ z => (z.1 (Fin.castAdd n w.1, w.2), e_D z.2 (Fin.castAdd n w.1, w.2)))),
      sup_prod_univ (f := fun w : Fin n × Rest =>
        ((run_D (Fin.natAdd n w.1, w.2)).C.read L 1).comap (B := fun _ => arr_D.A.prod rb_D.E)
          (fun _ z => (z.1 (Fin.natAdd n w.1, w.2), e_D z.2 (Fin.natAdd n w.1, w.2))))]
    congr 1
  -- Intertwining of `before arr_D.R T_M` with `before arr_X.R T_M` and `before arr_Z.R T_M`:
  have hbef_eq {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) :
      ((TwoBand.Calibration.Period.before arr_D.R T_M).pull (E := arr_D.A.prod rb_D.E) Env.local_fst).read L =
        ((((TwoBand.Calibration.Period.before arr_X.R T_M).pull (E := A_X) Env.local_fst).pull (E := A_X.prod A_Z) Env.local_fst +
         ((TwoBand.Calibration.Period.before arr_Z.R T_M).pull (E := A_Z) Env.local_fst).pull (E := A_X.prod A_Z) Env.local_snd).read L).comap
          (B := fun _ => arr_D.A.prod rb_D.E) (fun _ => φ) := by
    rw [Test.read_pull, before_piMarkerState_read, Read.comap_finset_sup (.of_forall fun _ => Env.local_fst),
      Test.read_add, Test.read_pull, Test.read_pull, Test.read_pull, Test.read_pull,
      before_piMarkerState_read, before_piMarkerState_read,
      Read.comap_sup (.of_forall fun _ => hφ_loc),
      Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hφ_loc),
      Read.comap_comap (.of_forall fun _ => Env.local_snd) (.of_forall fun _ => hφ_loc),
      Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hφ1_loc),
      Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hφ2_loc),
      Read.comap_finset_sup (.of_forall fun _ => fun _ _ _ h => (hφ1_loc h).1),
      Read.comap_finset_sup (.of_forall fun _ => fun _ _ _ h => (hφ2_loc h).1)]
    have hcx (w : Fin n × Rest) :
        (((TwoBand.Calibration.Period.before (pkt_X w).R T_M).read L).comap
            (B := fun _ => arr_X.A) (fun _ x => x w)).comap
          (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (φ z).1.1) =
        (((TwoBand.Calibration.Period.before (pkt_D (Fin.castAdd n w.1, w.2)).R T_M).read L).comap
            (B := fun _ => arr_D.A) (fun _ x => x (Fin.castAdd n w.1, w.2))).comap
          (B := fun _ => arr_D.A.prod rb_D.E) (fun _ => Prod.fst) := by
      have hl1 : arr_X.A.Local (pkt_X w).A (fun x => x w) := fun _ _ _ h => h w
      have hl2 : arr_D.A.Local (pkt_D (Fin.castAdd n w.1, w.2)).A (fun x => x (Fin.castAdd n w.1, w.2)) :=
        fun _ _ _ h => h _
      rw [Read.comap_comap (.of_forall fun _ => hl1) (.of_forall fun _ => fun _ _ _ h => (hφ1_loc h).1),
        Read.comap_comap (.of_forall fun _ => hl2) (.of_forall fun _ => Env.local_fst)]
      rfl
    have hcz (w : Fin n × Rest) :
        (((TwoBand.Calibration.Period.before (pkt_Z w).R T_M).read L).comap
            (B := fun _ => arr_Z.A) (fun _ x => x w)).comap
          (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (φ z).2.1) =
        (((TwoBand.Calibration.Period.before (pkt_D (Fin.natAdd n w.1, w.2)).R T_M).read L).comap
            (B := fun _ => arr_D.A) (fun _ x => x (Fin.natAdd n w.1, w.2))).comap
          (B := fun _ => arr_D.A.prod rb_D.E) (fun _ => Prod.fst) := by
      have hl1 : arr_Z.A.Local (pkt_Z w).A (fun x => x w) := fun _ _ _ h => h w
      have hl2 : arr_D.A.Local (pkt_D (Fin.natAdd n w.1, w.2)).A (fun x => x (Fin.natAdd n w.1, w.2)) :=
        fun _ _ _ h => h _
      rw [Read.comap_comap (.of_forall fun _ => hl1) (.of_forall fun _ => fun _ _ _ h => (hφ2_loc h).1),
        Read.comap_comap (.of_forall fun _ => hl2) (.of_forall fun _ => Env.local_fst)]
      rfl
    refine Eq.trans ?_ (congrArg₂ (· ⊔ ·)
      (Finset.sup_congr rfl fun w _ => (hcx w).symm)
      (Finset.sup_congr rfl fun w _ => (hcz w).symm))
    refine (sup_prod_univ (f := fun w : Fin (n + n) × Rest =>
          (((TwoBand.Calibration.Period.before (pkt_D w).R T_M).read L).comap
            (B := fun _ => arr_D.A) (fun _ x => x w)).comap
          (B := fun _ => arr_D.A.prod rb_D.E) (fun _ => Prod.fst))).trans ?_
    rw [sup_equiv_univ finSumFinEquiv.symm _
        (fun s : Fin n ⊕ Fin n => Finset.univ.sup fun α : Rest =>
          (((TwoBand.Calibration.Period.before (pkt_D (finSumFinEquiv s, α)).R T_M).read L).comap
            (B := fun _ => arr_D.A) (fun _ x => x (finSumFinEquiv s, α))).comap
          (B := fun _ => arr_D.A.prod rb_D.E) (fun _ => Prod.fst))
        (fun i => by
          have hi := finSumFinEquiv.apply_symm_apply i
          revert hi; generalize finSumFinEquiv (finSumFinEquiv.symm i) = j; rintro rfl; rfl),
      sup_sum_univ,
      sup_prod_univ (f := fun w : Fin n × Rest =>
          (((TwoBand.Calibration.Period.before (pkt_D (Fin.castAdd n w.1, w.2)).R T_M).read L).comap
            (B := fun _ => arr_D.A) (fun _ x => x (Fin.castAdd n w.1, w.2))).comap
          (B := fun _ => arr_D.A.prod rb_D.E) (fun _ => Prod.fst)),
      sup_prod_univ (f := fun w : Fin n × Rest =>
          (((TwoBand.Calibration.Period.before (pkt_D (Fin.natAdd n w.1, w.2)).R T_M).read L).comap
            (B := fun _ => arr_D.A) (fun _ x => x (Fin.natAdd n w.1, w.2))).comap
          (B := fun _ => arr_D.A.prod rb_D.E) (fun _ => Prod.fst))]
    congr 1
  -- Normalization helper: `((n + n : ℕ) : ℝ) / (Fintype.card (Fin (n + n) × Rest) * q * I.mass) = 1 / denom`!
  have hcard_D : (Fintype.card (Fin (n + n) × Rest) : ℝ) * (q : ℝ) * I.mass =
      ((n + n : ℕ) : ℝ) * denom := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; dsimp only [denom]; ring
  have hnn_pos : (0 : ℝ) < ((n + n : ℕ) : ℝ) := by
    have hn : 0 < n := (Fintype.card_pos_iff.mpr inferInstance).trans_eq (Fintype.card_fin n)
    exact_mod_cast Nat.add_pos_left hn n
  have hcancel_D (a b_val : ℝ) :
      ((n + n : ℕ) : ℝ) * ((a - b_val) / (((n + n : ℕ) : ℝ) * denom)) = (a - b_val) / denom := by
    field_simp [hnn_pos.ne']
  -- Shared base-test identity for `M_D_full 1` on `arr_D` = `bg_X.net P.C T_base_X + bg_Z.net P.C T_base_Z`!
  have hbase_D_eq {P_L : ℕ} [NeZero P_L] (T_P : ℝ) (d_α : Rest → ℝ) :
      TwoBand.Calibration.Period.relative rb_D (TwoBand.Calibration.Period.before arr_D.R T_M)
        (TwoBand.Calibration.Period.outputs
          (matOutputs (M_D_full 1) P_L (fun w => d_α w.2) T_P) rb_D.typed) P.C =
      bg_X.net P.C (T_base_X P_L T_P d_α) + bg_Z.net P.C (T_base_Z P_L T_P d_α) := by
    rw [← bgProd_net_add P.C_transfer (TwoBand.Calibration.Period.approx_background rb_X.C 1)
      (TwoBand.Calibration.Period.approx_background rb_Z.C 1)]
    refine background_net_eq_of_iso P.C_transfer
      (TwoBand.Calibration.Period.approx_background rb_D.C 1)
      (bgProd_approx (TwoBand.Calibration.Period.approx_background rb_X.C 1)
        (TwoBand.Calibration.Period.approx_background rb_Z.C 1))
      φ hφ_iso hR_eq fun L => ?_
    have hX1 : (T_base_X P_L T_P d_α).read L =
        ((TwoBand.Calibration.Period.before arr_X.R T_M).pull (E := A_X) Env.local_fst +
         TwoBand.Calibration.Period.outputs
           (matOutputs (Matrix.of fun w₁ w₂ : Fin n × Rest =>
             (1 : Matrix (Fin n) (Fin n) (𝓞 K)) w₁.1 w₂.1 * M_rest w₁.2 w₂.2) P_L (fun w => d_α w.2) T_P)
           rb_X.typed).read L := hX_id.2.1 L T_P d_α
    have hZ1 : (T_base_Z P_L T_P d_α).read L =
        ((TwoBand.Calibration.Period.before arr_Z.R T_M).pull (E := A_Z) Env.local_fst +
         TwoBand.Calibration.Period.outputs
           (matOutputs (Matrix.of fun w₁ w₂ : Fin n × Rest =>
             (1 : Matrix (Fin n) (Fin n) (𝓞 K)) w₁.1 w₂.1 * M_rest w₁.2 w₂.2) P_L (fun w => d_α w.2) T_P)
           rb_Z.typed).read L := hZ_id.2.1 L T_P d_α
    rw [Test.read_add, hbef_eq L]
    conv_rhs =>
      rw [Test.read_add, Test.read_pull, Test.read_pull, hX1, hZ1,
        Test.read_add, Test.read_add,
        Read.comap_sup (.of_forall fun _ => Env.local_fst),
        Read.comap_sup (.of_forall fun _ => Env.local_snd),
        Read.comap_sup (.of_forall fun _ => hφ_loc)]
    have hrearr :
        (((TwoBand.Calibration.Period.before arr_X.R T_M).pull (E := A_X) Env.local_fst).pull (E := A_X.prod A_Z) Env.local_fst +
         ((TwoBand.Calibration.Period.before arr_Z.R T_M).pull (E := A_Z) Env.local_fst).pull (E := A_X.prod A_Z) Env.local_snd).read L =
        (((TwoBand.Calibration.Period.before arr_X.R T_M).pull (E := A_X) Env.local_fst).read L).comap (B := fun _ => A_X.prod A_Z) (fun _ => Prod.fst) ⊔
        (((TwoBand.Calibration.Period.before arr_Z.R T_M).pull (E := A_Z) Env.local_fst).read L).comap (B := fun _ => A_X.prod A_Z) (fun _ => Prod.snd) := by
      rw [Test.read_add]; simp only [Test.read_pull]
    rw [hrearr, Read.comap_sup (.of_forall fun _ => hφ_loc)]
    have hout_eq :
        (TwoBand.Calibration.Period.outputs (matOutputs (M_D_full 1) P_L (fun w => d_α w.2) T_P) rb_D.typed).read L =
        (((TwoBand.Calibration.Period.outputs
            (matOutputs (Matrix.of fun w₁ w₂ : Fin n × Rest =>
              (1 : Matrix (Fin n) (Fin n) (𝓞 K)) w₁.1 w₂.1 * M_rest w₁.2 w₂.2) P_L (fun w => d_α w.2) T_P)
            rb_X.typed).read L).comap (B := fun _ => A_X.prod A_Z) (fun _ => Prod.fst)).comap
            (B := fun _ => arr_D.A.prod rb_D.E) (fun _ => φ) ⊔
        (((TwoBand.Calibration.Period.outputs
            (matOutputs (Matrix.of fun w₁ w₂ : Fin n × Rest =>
              (1 : Matrix (Fin n) (Fin n) (𝓞 K)) w₁.1 w₂.1 * M_rest w₁.2 w₂.2) P_L (fun w => d_α w.2) T_P)
            rb_Z.typed).read L).comap (B := fun _ => A_X.prod A_Z) (fun _ => Prod.snd)).comap
            (B := fun _ => arr_D.A.prod rb_D.E) (fun _ => φ) := by
      rw [Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hφ_loc),
        Read.comap_comap (.of_forall fun _ => Env.local_snd) (.of_forall fun _ => hφ_loc)]
      unfold TwoBand.Calibration.Period.outputs
      simp_rw [Fintype.sum_sum_type, Test.read_add, Test.read_sum]
      rw [Read.comap_sup (.of_forall fun _ => hφ1_loc), Read.comap_sup (.of_forall fun _ => hφ2_loc),
        Read.comap_finset_sup (.of_forall fun _ => hφ1_loc),
        Read.comap_finset_sup (.of_forall fun _ => hφ1_loc),
        Read.comap_finset_sup (.of_forall fun _ => hφ2_loc),
        Read.comap_finset_sup (.of_forall fun _ => hφ2_loc)]
      -- Match both exact (`inl`) and prefix (`inr`) outputs by splitting `Fin (n + n)`!
      have hsplit_out (F : (Fin (n + n) × Rest) × Fin q → Read L.series (fun _ => arr_D.A.prod rb_D.E)) :
          (Finset.univ.sup F) =
            (Finset.univ.sup fun jk : (Fin n × Rest) × Fin q => F ((Fin.castAdd n jk.1.1, jk.1.2), jk.2)) ⊔
            (Finset.univ.sup fun jk : (Fin n × Rest) × Fin q => F ((Fin.natAdd n jk.1.1, jk.1.2), jk.2)) := by
        rw [sup_prod_univ (f := F),
          sup_prod_univ (f := fun w : Fin (n + n) × Rest => Finset.univ.sup fun d => F (w, d)),
          sup_equiv_univ finSumFinEquiv.symm _
            (fun s : Fin n ⊕ Fin n => Finset.univ.sup fun α : Rest =>
              Finset.univ.sup fun d : Fin q => F ((finSumFinEquiv s, α), d))
            (fun i => by
          have hi := finSumFinEquiv.apply_symm_apply i
          revert hi; generalize finSumFinEquiv (finSumFinEquiv.symm i) = j; rintro rfl; rfl),
          sup_sum_univ,
          sup_prod_univ (f := fun jk : (Fin n × Rest) × Fin q => F ((Fin.castAdd n jk.1.1, jk.1.2), jk.2)),
          sup_prod_univ (f := fun w : Fin n × Rest => Finset.univ.sup fun d => F ((Fin.castAdd n w.1, w.2), d)),
          sup_prod_univ (f := fun jk : (Fin n × Rest) × Fin q => F ((Fin.natAdd n jk.1.1, jk.1.2), jk.2)),
          sup_prod_univ (f := fun w : Fin n × Rest => Finset.univ.sup fun d => F ((Fin.natAdd n w.1, w.2), d))]
        rfl
      rw [hsplit_out, hsplit_out]
      have hinl_X (jk : (Fin n × Rest) × Fin q) :
          ((matOutputs (M_D_full 1) P_L (fun w => d_α w.2) T_P (.inl ((Fin.castAdd n jk.1.1, jk.1.2), jk.2))).test rb_D.typed).read L =
          (((matOutputs (Matrix.of fun w₁ w₂ : Fin n × Rest =>
              (1 : Matrix (Fin n) (Fin n) (𝓞 K)) w₁.1 w₂.1 * M_rest w₁.2 w₂.2) P_L (fun w => d_α w.2) T_P (.inl jk)).test rb_X.typed).read L).comap
            (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (φ z).1) := by
        rw [TwoBand.Calibration.Period.Output.test_read, TwoBand.Calibration.Period.Output.test_read,
          Read.comap_tap (.of_forall fun _ => hφ1_loc)]
        congr 1; funext _ z
        dsimp only [matOutputs, M_D_full]
        change (∑ ν : Fin (n + n) × Rest,
          (1 : Matrix (Fin (n + n)) (Fin (n + n)) (𝓞 K)) (Fin.castAdd n jk.1.1) ν.1 * M_rest jk.1.2 ν.2 * rb_D.out z (ν, jk.2)) =
          ∑ ν : Fin n × Rest,
          (1 : Matrix (Fin n) (Fin n) (𝓞 K)) jk.1.1 ν.1 * M_rest jk.1.2 ν.2 * rb_X.out (φ z).1 (ν, jk.2)
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (Fin.castAdd n jk.1.1)]
        · symm; rw [Finset.sum_eq_single jk.1.1]
          · refine Finset.sum_congr rfl fun β _ => by
              rw [Matrix.one_apply_eq, Matrix.one_apply_eq, one_mul, hout_X_phi z (jk.1.1, β) jk.2]
          · intro j _ hj; exact Finset.sum_eq_zero fun β _ => by
              rw [Matrix.one_apply_ne hj.symm, zero_mul, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro j _ hj; exact Finset.sum_eq_zero fun β _ => by
            rw [Matrix.one_apply_ne hj.symm, zero_mul, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hinl_Z (jk : (Fin n × Rest) × Fin q) :
          ((matOutputs (M_D_full 1) P_L (fun w => d_α w.2) T_P (.inl ((Fin.natAdd n jk.1.1, jk.1.2), jk.2))).test rb_D.typed).read L =
          (((matOutputs (Matrix.of fun w₁ w₂ : Fin n × Rest =>
              (1 : Matrix (Fin n) (Fin n) (𝓞 K)) w₁.1 w₂.1 * M_rest w₁.2 w₂.2) P_L (fun w => d_α w.2) T_P (.inl jk)).test rb_Z.typed).read L).comap
            (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (φ z).2) := by
        rw [TwoBand.Calibration.Period.Output.test_read, TwoBand.Calibration.Period.Output.test_read,
          Read.comap_tap (.of_forall fun _ => hφ2_loc)]
        congr 1; funext _ z
        dsimp only [matOutputs, M_D_full]
        change (∑ ν : Fin (n + n) × Rest,
          (1 : Matrix (Fin (n + n)) (Fin (n + n)) (𝓞 K)) (Fin.natAdd n jk.1.1) ν.1 * M_rest jk.1.2 ν.2 * rb_D.out z (ν, jk.2)) =
          ∑ ν : Fin n × Rest,
          (1 : Matrix (Fin n) (Fin n) (𝓞 K)) jk.1.1 ν.1 * M_rest jk.1.2 ν.2 * rb_Z.out (φ z).2 (ν, jk.2)
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (Fin.natAdd n jk.1.1)]
        · symm; rw [Finset.sum_eq_single jk.1.1]
          · refine Finset.sum_congr rfl fun β _ => by
              rw [Matrix.one_apply_eq, Matrix.one_apply_eq, one_mul, hout_Z_phi z (jk.1.1, β) jk.2]
          · intro j _ hj; exact Finset.sum_eq_zero fun β _ => by
              rw [Matrix.one_apply_ne hj.symm, zero_mul, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro j _ hj; exact Finset.sum_eq_zero fun β _ => by
            rw [Matrix.one_apply_ne hj.symm, zero_mul, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hinr_X (jk : (Fin n × Rest) × Fin q) :
          ((matOutputs (M_D_full 1) P_L (fun w => d_α w.2) T_P (.inr ((Fin.castAdd n jk.1.1, jk.1.2), jk.2))).test rb_D.typed).read L =
          (((matOutputs (Matrix.of fun w₁ w₂ : Fin n × Rest =>
              (1 : Matrix (Fin n) (Fin n) (𝓞 K)) w₁.1 w₂.1 * M_rest w₁.2 w₂.2) P_L (fun w => d_α w.2) T_P (.inr jk)).test rb_X.typed).read L).comap
            (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (φ z).1) := by
        rw [TwoBand.Calibration.Period.Output.test_read, TwoBand.Calibration.Period.Output.test_read,
          Read.comap_tap (.of_forall fun _ => hφ1_loc)]
        congr 1; funext _ z
        exact congrArg (modO P_L) (hout_X_phi z jk.1 jk.2)
      have hinr_Z (jk : (Fin n × Rest) × Fin q) :
          ((matOutputs (M_D_full 1) P_L (fun w => d_α w.2) T_P (.inr ((Fin.natAdd n jk.1.1, jk.1.2), jk.2))).test rb_D.typed).read L =
          (((matOutputs (Matrix.of fun w₁ w₂ : Fin n × Rest =>
              (1 : Matrix (Fin n) (Fin n) (𝓞 K)) w₁.1 w₂.1 * M_rest w₁.2 w₂.2) P_L (fun w => d_α w.2) T_P (.inr jk)).test rb_Z.typed).read L).comap
            (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (φ z).2) := by
        rw [TwoBand.Calibration.Period.Output.test_read, TwoBand.Calibration.Period.Output.test_read,
          Read.comap_tap (.of_forall fun _ => hφ2_loc)]
        congr 1; funext _ z
        exact congrArg (modO P_L) (hout_Z_phi z jk.1 jk.2)
      simp_rw [hinl_X, hinl_Z, hinr_X, hinr_Z]
      ac_rfl
    rw [hout_eq, Read.comap_sup (.of_forall fun _ => hφ_loc), Read.comap_sup (.of_forall fun _ => hφ_loc)]
    ac_rfl
  refine ⟨?_, ?_⟩
  · -- Part 1: Pure test difference
    intro M₀ hdet₀ P_L _ T_P d_α h hh M_pure h_pad y_row hy T_row_pure
    have hrel_pure :
        TwoBand.Calibration.Period.relative rb_D (TwoBand.Calibration.Period.before arr_D.R T_M)
          (TwoBand.Calibration.Period.outputs
            (matOutputs (M_D_full M_pure) P_L (fun w => d_α w.2 + h_pad w.1) T_P) rb_D.typed) P.C =
        bg_X.net P.C (T_base_X P_L T_P d_α + T_row_pure) + bg_Z.net P.C (T_base_Z P_L T_P d_α) := by
      rw [← bgProd_net_add P.C_transfer (TwoBand.Calibration.Period.approx_background rb_X.C 1)
        (TwoBand.Calibration.Period.approx_background rb_Z.C 1)]
      refine background_net_eq_of_iso P.C_transfer
        (TwoBand.Calibration.Period.approx_background rb_D.C 1)
        (bgProd_approx (TwoBand.Calibration.Period.approx_background rb_X.C 1)
          (TwoBand.Calibration.Period.approx_background rb_Z.C 1))
        φ hφ_iso hR_eq fun L => ?_
      have hXp : (T_base_X P_L T_P d_α + T_row_pure).read L =
          ((TwoBand.Calibration.Period.before arr_X.R T_M).pull (E := A_X) Env.local_fst +
           TwoBand.Calibration.Period.outputs
             (matOutputs (Matrix.of fun w₁ w₂ : Fin n × Rest => M₀ w₁.1 w₂.1 * M_rest w₁.2 w₂.2)
               P_L (fun w => d_α w.2 + h w.1) T_P) rb_X.typed).read L :=
        hX_id.1 L M₀ hdet₀ T_P d_α h hh
      have hZ1 : (T_base_Z P_L T_P d_α).read L =
          ((TwoBand.Calibration.Period.before arr_Z.R T_M).pull (E := A_Z) Env.local_fst +
           TwoBand.Calibration.Period.outputs
             (matOutputs (Matrix.of fun w₁ w₂ : Fin n × Rest =>
               (1 : Matrix (Fin n) (Fin n) (𝓞 K)) w₁.1 w₂.1 * M_rest w₁.2 w₂.2)
               P_L (fun w => d_α w.2) T_P) rb_Z.typed).read L := hZ_id.2.1 L T_P d_α
      rw [Test.read_add, hbef_eq L]
      conv_rhs =>
        rw [Test.read_add, Test.read_pull, Test.read_pull, hXp, hZ1,
          Test.read_add, Test.read_add,
          Read.comap_sup (.of_forall fun _ => Env.local_fst),
          Read.comap_sup (.of_forall fun _ => Env.local_snd),
          Read.comap_sup (.of_forall fun _ => hφ_loc)]
      have hrearr :
          (((TwoBand.Calibration.Period.before arr_X.R T_M).pull (E := A_X) Env.local_fst).pull (E := A_X.prod A_Z) Env.local_fst +
           ((TwoBand.Calibration.Period.before arr_Z.R T_M).pull (E := A_Z) Env.local_fst).pull (E := A_X.prod A_Z) Env.local_snd).read L =
          (((TwoBand.Calibration.Period.before arr_X.R T_M).pull (E := A_X) Env.local_fst).read L).comap (B := fun _ => A_X.prod A_Z) (fun _ => Prod.fst) ⊔
          (((TwoBand.Calibration.Period.before arr_Z.R T_M).pull (E := A_Z) Env.local_fst).read L).comap (B := fun _ => A_X.prod A_Z) (fun _ => Prod.snd) := by
        rw [Test.read_add]; simp only [Test.read_pull]
      rw [hrearr, Read.comap_sup (.of_forall fun _ => hφ_loc)]
      have hout_eq :
          (TwoBand.Calibration.Period.outputs
              (matOutputs (M_D_full M_pure) P_L (fun w => d_α w.2 + h_pad w.1) T_P) rb_D.typed).read L =
          (((TwoBand.Calibration.Period.outputs
              (matOutputs (Matrix.of fun w₁ w₂ : Fin n × Rest => M₀ w₁.1 w₂.1 * M_rest w₁.2 w₂.2)
                P_L (fun w => d_α w.2 + h w.1) T_P) rb_X.typed).read L).comap (B := fun _ => A_X.prod A_Z) (fun _ => Prod.fst)).comap
              (B := fun _ => arr_D.A.prod rb_D.E) (fun _ => φ) ⊔
          (((TwoBand.Calibration.Period.outputs
              (matOutputs (Matrix.of fun w₁ w₂ : Fin n × Rest =>
                (1 : Matrix (Fin n) (Fin n) (𝓞 K)) w₁.1 w₂.1 * M_rest w₁.2 w₂.2)
                P_L (fun w => d_α w.2) T_P) rb_Z.typed).read L).comap (B := fun _ => A_X.prod A_Z) (fun _ => Prod.snd)).comap
              (B := fun _ => arr_D.A.prod rb_D.E) (fun _ => φ) := by
        rw [Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hφ_loc),
          Read.comap_comap (.of_forall fun _ => Env.local_snd) (.of_forall fun _ => hφ_loc)]
        unfold TwoBand.Calibration.Period.outputs
        simp_rw [Fintype.sum_sum_type, Test.read_add, Test.read_sum]
        rw [Read.comap_sup (.of_forall fun _ => hφ1_loc), Read.comap_sup (.of_forall fun _ => hφ2_loc),
          Read.comap_finset_sup (.of_forall fun _ => hφ1_loc),
          Read.comap_finset_sup (.of_forall fun _ => hφ1_loc),
          Read.comap_finset_sup (.of_forall fun _ => hφ2_loc),
          Read.comap_finset_sup (.of_forall fun _ => hφ2_loc)]
        have hsplit_out (F : (Fin (n + n) × Rest) × Fin q → Read L.series (fun _ => arr_D.A.prod rb_D.E)) :
            (Finset.univ.sup F) =
              (Finset.univ.sup fun jk : (Fin n × Rest) × Fin q => F ((Fin.castAdd n jk.1.1, jk.1.2), jk.2)) ⊔
              (Finset.univ.sup fun jk : (Fin n × Rest) × Fin q => F ((Fin.natAdd n jk.1.1, jk.1.2), jk.2)) := by
          rw [sup_prod_univ (f := F),
            sup_prod_univ (f := fun w : Fin (n + n) × Rest => Finset.univ.sup fun d => F (w, d)),
            sup_equiv_univ finSumFinEquiv.symm _
              (fun s : Fin n ⊕ Fin n => Finset.univ.sup fun α : Rest =>
                Finset.univ.sup fun d : Fin q => F ((finSumFinEquiv s, α), d))
              (fun i => by
          have hi := finSumFinEquiv.apply_symm_apply i
          revert hi; generalize finSumFinEquiv (finSumFinEquiv.symm i) = j; rintro rfl; rfl),
            sup_sum_univ,
            sup_prod_univ (f := fun jk : (Fin n × Rest) × Fin q => F ((Fin.castAdd n jk.1.1, jk.1.2), jk.2)),
            sup_prod_univ (f := fun w : Fin n × Rest => Finset.univ.sup fun d => F ((Fin.castAdd n w.1, w.2), d)),
            sup_prod_univ (f := fun jk : (Fin n × Rest) × Fin q => F ((Fin.natAdd n jk.1.1, jk.1.2), jk.2)),
            sup_prod_univ (f := fun w : Fin n × Rest => Finset.univ.sup fun d => F ((Fin.natAdd n w.1, w.2), d))]
          rfl
        rw [hsplit_out, hsplit_out]
        have hinl_X (jk : (Fin n × Rest) × Fin q) :
            ((matOutputs (M_D_full M_pure) P_L (fun w => d_α w.2 + h_pad w.1) T_P
                (.inl ((Fin.castAdd n jk.1.1, jk.1.2), jk.2))).test rb_D.typed).read L =
            (((matOutputs (Matrix.of fun w₁ w₂ : Fin n × Rest => M₀ w₁.1 w₂.1 * M_rest w₁.2 w₂.2)
                P_L (fun w => d_α w.2 + h w.1) T_P (.inl jk)).test rb_X.typed).read L).comap
              (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (φ z).1) := by
          rw [TwoBand.Calibration.Period.Output.test_read, TwoBand.Calibration.Period.Output.test_read,
            Read.comap_tap (.of_forall fun _ => hφ1_loc)]
          have hh_eq : d_α jk.1.2 + h_pad (Fin.castAdd n jk.1.1) = d_α jk.1.2 + h jk.1.1 := by
            dsimp only [h_pad]; rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
          dsimp only [matOutputs]
          rw [hh_eq]
          congr 1; funext _ z
          dsimp only [M_D_full, M_pure]
          change (∑ ν : Fin (n + n) × Rest,
            Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀ 0 0 1)
              (Fin.castAdd n jk.1.1) ν.1 * M_rest jk.1.2 ν.2 * rb_D.out z (ν, jk.2)) =
            ∑ ν : Fin n × Rest, M₀ jk.1.1 ν.1 * M_rest jk.1.2 ν.2 * rb_X.out (φ z).1 (ν, jk.2)
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
            Fintype.sum_equiv finSumFinEquiv.symm _
              (fun s : Fin n ⊕ Fin n => ∑ β : Rest,
                Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀ 0 0 1)
                  (Fin.castAdd n jk.1.1) (finSumFinEquiv s) * M_rest jk.1.2 β *
                rb_D.out z ((finSumFinEquiv s, β), jk.2))
              (fun j => by simp only [Equiv.apply_symm_apply]),
            Fintype.sum_sum_type]
          have hL_i : finSumFinEquiv.symm (Fin.castAdd n jk.1.1) = .inl jk.1.1 := by
            rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
          have hzero : (∑ j : Fin n, ∑ β : Rest,
              Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀ 0 0 1)
                (Fin.castAdd n jk.1.1) (finSumFinEquiv (.inr j)) * M_rest jk.1.2 β *
              rb_D.out z ((finSumFinEquiv (.inr j), β), jk.2)) = 0 := by
            refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun β _ => ?_
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hL_i,
              Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul]
          rw [hzero, add_zero]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
          rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hL_i,
            Matrix.fromBlocks_apply₁₁, finSumFinEquiv_apply_left, hout_X_phi z (j, β) jk.2]
        have hinl_Z (jk : (Fin n × Rest) × Fin q) :
            ((matOutputs (M_D_full M_pure) P_L (fun w => d_α w.2 + h_pad w.1) T_P
                (.inl ((Fin.natAdd n jk.1.1, jk.1.2), jk.2))).test rb_D.typed).read L =
            (((matOutputs (Matrix.of fun w₁ w₂ : Fin n × Rest =>
                (1 : Matrix (Fin n) (Fin n) (𝓞 K)) w₁.1 w₂.1 * M_rest w₁.2 w₂.2)
                P_L (fun w => d_α w.2) T_P (.inl jk)).test rb_Z.typed).read L).comap
              (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (φ z).2) := by
          rw [TwoBand.Calibration.Period.Output.test_read, TwoBand.Calibration.Period.Output.test_read,
            Read.comap_tap (.of_forall fun _ => hφ2_loc)]
          have hh_eq : d_α jk.1.2 + h_pad (Fin.natAdd n jk.1.1) = d_α jk.1.2 := by
            dsimp only [h_pad]; rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply, add_zero]
          dsimp only [matOutputs]
          rw [hh_eq]
          congr 1; funext _ z
          dsimp only [M_D_full, M_pure]
          change (∑ ν : Fin (n + n) × Rest,
            Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀ 0 0 1)
              (Fin.natAdd n jk.1.1) ν.1 * M_rest jk.1.2 ν.2 * rb_D.out z (ν, jk.2)) =
            ∑ ν : Fin n × Rest,
              (1 : Matrix (Fin n) (Fin n) (𝓞 K)) jk.1.1 ν.1 * M_rest jk.1.2 ν.2 * rb_Z.out (φ z).2 (ν, jk.2)
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
            Fintype.sum_equiv finSumFinEquiv.symm _
              (fun s : Fin n ⊕ Fin n => ∑ β : Rest,
                Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀ 0 0 1)
                  (Fin.natAdd n jk.1.1) (finSumFinEquiv s) * M_rest jk.1.2 β *
                rb_D.out z ((finSumFinEquiv s, β), jk.2))
              (fun j => by simp only [Equiv.apply_symm_apply]),
            Fintype.sum_sum_type]
          have hR_i : finSumFinEquiv.symm (Fin.natAdd n jk.1.1) = .inr jk.1.1 := by
            rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
          have hzero : (∑ j : Fin n, ∑ β : Rest,
              Matrix.reindex finSumFinEquiv finSumFinEquiv
                (Matrix.fromBlocks M₀ 0 0 (1 : Matrix (Fin n) (Fin n) (𝓞 K)))
                (Fin.natAdd n jk.1.1) (finSumFinEquiv (.inl j)) * M_rest jk.1.2 β *
              rb_D.out z ((finSumFinEquiv (.inl j), β), jk.2)) = 0 := by
            refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun β _ => ?_
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hR_i,
              Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul]
          rw [hzero, zero_add]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
          rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hR_i,
            Matrix.fromBlocks_apply₂₂, finSumFinEquiv_apply_right, hout_Z_phi z (j, β) jk.2]
        have hinr_X (jk : (Fin n × Rest) × Fin q) :
            ((matOutputs (M_D_full M_pure) P_L (fun w => d_α w.2 + h_pad w.1) T_P
                (.inr ((Fin.castAdd n jk.1.1, jk.1.2), jk.2))).test rb_D.typed).read L =
            (((matOutputs (Matrix.of fun w₁ w₂ : Fin n × Rest => M₀ w₁.1 w₂.1 * M_rest w₁.2 w₂.2)
                P_L (fun w => d_α w.2 + h w.1) T_P (.inr jk)).test rb_X.typed).read L).comap
              (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (φ z).1) := by
          rw [TwoBand.Calibration.Period.Output.test_read, TwoBand.Calibration.Period.Output.test_read,
            Read.comap_tap (.of_forall fun _ => hφ1_loc)]
          congr 1; funext _ z; exact congrArg (modO P_L) (hout_X_phi z jk.1 jk.2)
        have hinr_Z (jk : (Fin n × Rest) × Fin q) :
            ((matOutputs (M_D_full M_pure) P_L (fun w => d_α w.2 + h_pad w.1) T_P
                (.inr ((Fin.natAdd n jk.1.1, jk.1.2), jk.2))).test rb_D.typed).read L =
            (((matOutputs (Matrix.of fun w₁ w₂ : Fin n × Rest =>
                (1 : Matrix (Fin n) (Fin n) (𝓞 K)) w₁.1 w₂.1 * M_rest w₁.2 w₂.2)
                P_L (fun w => d_α w.2) T_P (.inr jk)).test rb_Z.typed).read L).comap
              (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (φ z).2) := by
          rw [TwoBand.Calibration.Period.Output.test_read, TwoBand.Calibration.Period.Output.test_read,
            Read.comap_tap (.of_forall fun _ => hφ2_loc)]
          congr 1; funext _ z; exact congrArg (modO P_L) (hout_Z_phi z jk.1 jk.2)
        simp_rw [hinl_X, hinl_Z, hinr_X, hinr_Z]
        ac_rfl
      rw [hout_eq, Read.comap_sup (.of_forall fun _ => hφ_loc), Read.comap_sup (.of_forall fun _ => hφ_loc)]
      ac_rfl
    unfold matCost TwoBand.Calibration.Period.normalized
    rw [hcard_D, hrel_pure, hbase_D_eq T_P d_α]
    have hsub :
        ((bg_X.net P.C (T_base_X P_L T_P d_α + T_row_pure) + bg_Z.net P.C (T_base_Z P_L T_P d_α) -
            TwoBand.Calibration.Period.budget arr_D.R T_M) / (((n + n : ℕ) : ℝ) * denom) -
          (Module.finrank ℚ K : ℝ) * Real.log (P_L : ℝ) * T_P) -
        ((bg_X.net P.C (T_base_X P_L T_P d_α) + bg_Z.net P.C (T_base_Z P_L T_P d_α) -
            TwoBand.Calibration.Period.budget arr_D.R T_M) / (((n + n : ℕ) : ℝ) * denom) -
          (Module.finrank ℚ K : ℝ) * Real.log (P_L : ℝ) * T_P) =
        (bg_X.net P.C (T_base_X P_L T_P d_α + T_row_pure) - bg_X.net P.C (T_base_X P_L T_P d_α)) /
          (((n + n : ℕ) : ℝ) * denom) := by ring
    rw [hsub, hcancel_D]
  · -- Part 2: Mixed test difference
    intro M₀ hdet₀ P_L _ T_P d_α h hh M_mix h_pad xz_row hxz T_row_mixed
    have hrel_mix :
        TwoBand.Calibration.Period.relative rb_D (TwoBand.Calibration.Period.before arr_D.R T_M)
          (TwoBand.Calibration.Period.outputs
            (matOutputs (M_D_full M_mix) P_L (fun w => d_α w.2 + h_pad w.1) T_P) rb_D.typed) P.C =
        (bgProd bg_X bg_Z).net P.C
          ((T_base_X P_L T_P d_α).pull Env.local_fst +
           (T_base_Z P_L T_P d_α).pull Env.local_snd + T_row_mixed) := by
      refine background_net_eq_of_iso P.C_transfer
        (TwoBand.Calibration.Period.approx_background rb_D.C 1)
        (bgProd_approx (TwoBand.Calibration.Period.approx_background rb_X.C 1)
          (TwoBand.Calibration.Period.approx_background rb_Z.C 1))
        φ hφ_iso hR_eq fun L => ?_
      -- Step 1: Drop `T_basal_X.pull fst` on `A_X.prod A_Z` using `unimodular_mixed_read_eq`!
      let T_bX : Test K (A_X.prod A_Z) :=
        (∑ i : Fin n, ∑ α : Rest, ∑ d : Fin q,
          Test.tap ⟨Cut.full I, x_prime i α d, hx_pr i α d, 0⟩ (d_α α)).pull Env.local_fst
      let T_bZ : Test K (A_X.prod A_Z) :=
        (∑ i : Fin n, ∑ α : Rest, ∑ d : Fin q,
          Test.tap ⟨Cut.full I, z_prime i α d, hz_pr i α d, 0⟩ (d_α α)).pull Env.local_snd
      have hmix_drop : (T_bX + T_bZ + T_row_mixed).read L = (T_bZ + T_row_mixed).read L := by
        dsimp only [T_bX, T_bZ, T_row_mixed]
        rw [Test.read_add, Test.read_add, Test.read_add, Test.read_pull, Test.read_pull]
        simp_rw [Test.read_sum]
        rw [Read.comap_finset_sup (.of_forall fun _ => Env.local_fst),
          Read.comap_finset_sup (.of_forall fun _ => Env.local_snd)]
        simp_rw [Read.comap_finset_sup (.of_forall fun _ => Env.local_fst),
          Read.comap_finset_sup (.of_forall fun _ => Env.local_snd)]
        have hcomm (F : Fin n → Rest → Fin q → Read L.series (fun _ => A_X.prod A_Z)) :
            (Finset.univ.sup fun i => Finset.univ.sup fun α => Finset.univ.sup fun d => F i α d) =
            Finset.univ.sup fun α => Finset.univ.sup fun d => Finset.univ.sup fun i => F i α d := by
          rw [Finset.sup_comm _ _ _]; refine Finset.sup_congr rfl fun α _ => Finset.sup_comm _ _ _
        rw [hcomm, hcomm, hcomm, sup_sup_univ, sup_sup_univ, sup_sup_univ]
        refine Finset.sup_congr rfl fun α _ => ?_
        rw [sup_sup_univ, sup_sup_univ, sup_sup_univ]
        refine Finset.sup_congr rfl fun d _ => ?_
        have hm := unimodular_mixed_read_eq L M₀ hdet₀
          (fun j w => x_prime j α d w) (fun j => hx_pr j α d)
          (fun j w => z_prime j α d w) (fun j => hz_pr j α d) (d_α α) h hh
        dsimp only at hm
        rw [Test.read_add, Test.read_add, Test.read_add, Test.read_pull, Test.read_pull,
          Test.read_sum, Test.read_sum, Test.read_sum,
          Read.comap_finset_sup (.of_forall fun _ => Env.local_fst),
          Read.comap_finset_sup (.of_forall fun _ => Env.local_snd)] at hm
        exact hm
      -- Step 2: Combine `hbef_eq`, `hpref_eq`, `T_bZ`, and `T_row_mixed`!
      have hT_rhs :
          ((T_base_X P_L T_P d_α).pull Env.local_fst +
           (T_base_Z P_L T_P d_α).pull Env.local_snd + T_row_mixed).read L =
          (((TwoBand.Calibration.Period.before arr_X.R T_M).pull Env.local_fst).pull Env.local_fst +
           ((TwoBand.Calibration.Period.before arr_Z.R T_M).pull Env.local_fst).pull Env.local_snd).read L ⊔
          ((∑ i : Fin n, ∑ α : Rest, ∑ d : Fin q, Test.tap ⟨Cut.full I, x_prime i α d, hx_pr i α d, P_L⟩ T_P).read L).comap
              (fun _ => Prod.fst) ⊔
          ((∑ i : Fin n, ∑ α : Rest, ∑ d : Fin q, Test.tap ⟨Cut.full I, z_prime i α d, hz_pr i α d, P_L⟩ T_P).read L).comap
              (fun _ => Prod.snd) ⊔
          (T_bZ + T_row_mixed).read L := by
        dsimp only [T_base_X]
        dsimp only [T_base_Z]
        simp only [map_add, Test.read_add]
        have hdrop : (T_bX.read L ⊔ T_bZ.read L) ⊔ T_row_mixed.read L = T_bZ.read L ⊔ T_row_mixed.read L := by
          rw [← Test.read_add, ← Test.read_add, hmix_drop, Test.read_add]
        have hstep_gen (a₁ a₂ a₃ b₁ b₂ b₃ c : Read L.series (fun _ => A_X.prod A_Z)) :
            (((a₁ ⊔ a₂) ⊔ a₃) ⊔ ((b₁ ⊔ b₂) ⊔ b₃)) ⊔ c =
            (((a₁ ⊔ b₁) ⊔ a₂) ⊔ b₂) ⊔ ((a₃ ⊔ b₃) ⊔ c) := by ac_rfl
        change ((((((TwoBand.Calibration.Period.before arr_X.R T_M).pull (E := A_X) Env.local_fst).pull (E := A_X.prod A_Z) Env.local_fst).read L ⊔
              ((∑ i, ∑ α, ∑ d, Test.tap ⟨Cut.full I, x_prime i α d, hx_pr i α d, P_L⟩ T_P).pull (E := A_X.prod A_Z) Env.local_fst).read L) ⊔
              T_bX.read L) ⊔
             (((((TwoBand.Calibration.Period.before arr_Z.R T_M).pull (E := A_Z) Env.local_fst).pull (E := A_X.prod A_Z) Env.local_snd).read L ⊔
              ((∑ i, ∑ α, ∑ d, Test.tap ⟨Cut.full I, z_prime i α d, hz_pr i α d, P_L⟩ T_P).pull (E := A_X.prod A_Z) Env.local_snd).read L) ⊔
              T_bZ.read L)) ⊔ T_row_mixed.read L = _
        rw [hstep_gen, hdrop,
          Test.read_pull (t := ∑ i : Fin n, ∑ α : Rest, ∑ d : Fin q,
            Test.tap ⟨Cut.full I, x_prime i α d, hx_pr i α d, P_L⟩ T_P),
          Test.read_pull (t := ∑ i : Fin n, ∑ α : Rest, ∑ d : Fin q,
            Test.tap ⟨Cut.full I, z_prime i α d, hz_pr i α d, P_L⟩ T_P)]
      rw [hT_rhs, Test.read_add, hbef_eq L,
        Read.comap_sup (.of_forall fun _ => hφ_loc),
        Read.comap_sup (.of_forall fun _ => hφ_loc),
        Read.comap_sup (.of_forall fun _ => hφ_loc),
        Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hφ_loc),
        Read.comap_comap (.of_forall fun _ => Env.local_snd) (.of_forall fun _ => hφ_loc),
        sup_assoc, sup_assoc]
      congr 1
      -- Match outputs of `M_D_full M_mix` with `pref_X ⊔ pref_Z ⊔ T_bZ ⊔ T_row_mixed`!
      -- Replace `pref_X` and `pref_Z` with unprimed `prefixOutput` reads via `hX_id.2.2` / `unimodular_pref_read_eq`!
      have hpref_X :
          (∑ i : Fin n, ∑ α : Rest, ∑ d : Fin q, Test.tap ⟨Cut.full I, x_prime i α d, hx_pr i α d, P_L⟩ T_P).read L =
          (∑ jk : (Fin n × Rest) × Fin q, (prefixOutput (K := K) P_L jk.1 jk.2 T_P).test rb_X.typed).read L := by
        rw [Test.read_sum, Test.read_sum,
          sup_prod_univ (f := fun jk : (Fin n × Rest) × Fin q =>
            ((prefixOutput (K := K) P_L jk.1 jk.2 T_P).test rb_X.typed).read L),
          sup_prod_univ (f := fun w : Fin n × Rest =>
            Finset.univ.sup fun d : Fin q => ((prefixOutput (K := K) P_L w d T_P).test rb_X.typed).read L)]
        refine Finset.sup_congr rfl fun i _ => ?_
        rw [Test.read_sum]; simp_rw [Test.read_sum]
        rw [sup_comm_univ (α := Rest) (β := Fin q), sup_comm_univ (α := Rest) (β := Fin q)]
        refine Finset.sup_congr rfl fun d _ => ?_
        have hu := unimodular_pref_read_eq L M_rest hdet_rest
          (fun β w => rb_X.out w ((i, β), d)) (fun β _ _ h => congrFun (rb_X.typed h) ((i, β), d)) P_L T_P
        dsimp only at hu
        rw [Test.read_sum, Test.read_sum] at hu
        refine hu.trans ?_
        refine Finset.sup_congr rfl fun β _ =>
          (test_tap_full_mod_read (A := A_X) L (fun _ _ h => congrFun (rb_X.typed h) ((i, β), d)) T_P).trans
            (TwoBand.Calibration.Period.Output.test_read (prefixOutput (K := K) P_L (i, β) d T_P) rb_X.typed L).symm
      have hpref_Z :
          (∑ i : Fin n, ∑ α : Rest, ∑ d : Fin q, Test.tap ⟨Cut.full I, z_prime i α d, hz_pr i α d, P_L⟩ T_P).read L =
          (∑ jk : (Fin n × Rest) × Fin q, (prefixOutput (K := K) P_L jk.1 jk.2 T_P).test rb_Z.typed).read L := by
        rw [Test.read_sum, Test.read_sum,
          sup_prod_univ (f := fun jk : (Fin n × Rest) × Fin q =>
            ((prefixOutput (K := K) P_L jk.1 jk.2 T_P).test rb_Z.typed).read L),
          sup_prod_univ (f := fun w : Fin n × Rest =>
            Finset.univ.sup fun d : Fin q => ((prefixOutput (K := K) P_L w d T_P).test rb_Z.typed).read L)]
        refine Finset.sup_congr rfl fun i _ => ?_
        rw [Test.read_sum]; simp_rw [Test.read_sum]
        rw [sup_comm_univ (α := Rest) (β := Fin q), sup_comm_univ (α := Rest) (β := Fin q)]
        refine Finset.sup_congr rfl fun d _ => ?_
        have hu := unimodular_pref_read_eq L M_rest hdet_rest
          (fun β w => rb_Z.out w ((i, β), d)) (fun β _ _ h => congrFun (rb_Z.typed h) ((i, β), d)) P_L T_P
        dsimp only at hu
        rw [Test.read_sum, Test.read_sum] at hu
        refine hu.trans ?_
        refine Finset.sup_congr rfl fun β _ =>
          (test_tap_full_mod_read (A := A_Z) L (fun _ _ h => congrFun (rb_Z.typed h) ((i, β), d)) T_P).trans
            (TwoBand.Calibration.Period.Output.test_read (prefixOutput (K := K) P_L (i, β) d T_P) rb_Z.typed L).symm
      rw [hpref_X, hpref_Z, Test.read_add, Read.comap_sup (.of_forall fun _ => hφ_loc)]
      unfold TwoBand.Calibration.Period.outputs
      simp_rw [Fintype.sum_sum_type, Test.read_add, Test.read_sum]
      have hsplit_out (F : (Fin (n + n) × Rest) × Fin q → Read L.series (fun _ => arr_D.A.prod rb_D.E)) :
          (Finset.univ.sup F) =
            (Finset.univ.sup fun jk : (Fin n × Rest) × Fin q => F ((Fin.castAdd n jk.1.1, jk.1.2), jk.2)) ⊔
            (Finset.univ.sup fun jk : (Fin n × Rest) × Fin q => F ((Fin.natAdd n jk.1.1, jk.1.2), jk.2)) := by
        rw [sup_prod_univ (f := F),
          sup_prod_univ (f := fun w : Fin (n + n) × Rest => Finset.univ.sup fun d => F (w, d)),
          sup_equiv_univ finSumFinEquiv.symm _
            (fun s : Fin n ⊕ Fin n => Finset.univ.sup fun α : Rest =>
              Finset.univ.sup fun d : Fin q => F ((finSumFinEquiv s, α), d))
            (fun i => by
          have hi := finSumFinEquiv.apply_symm_apply i
          revert hi; generalize finSumFinEquiv (finSumFinEquiv.symm i) = j; rintro rfl; rfl),
          sup_sum_univ,
          sup_prod_univ (f := fun jk : (Fin n × Rest) × Fin q => F ((Fin.castAdd n jk.1.1, jk.1.2), jk.2)),
          sup_prod_univ (f := fun w : Fin n × Rest => Finset.univ.sup fun d => F ((Fin.castAdd n w.1, w.2), d)),
          sup_prod_univ (f := fun jk : (Fin n × Rest) × Fin q => F ((Fin.natAdd n jk.1.1, jk.1.2), jk.2)),
          sup_prod_univ (f := fun w : Fin n × Rest => Finset.univ.sup fun d => F ((Fin.natAdd n w.1, w.2), d))]
        rfl
      rw [hsplit_out, hsplit_out]
      -- Match each of the 4 blocks: `inl_X ↔ T_row_mixed`, `inl_Z ↔ T_bZ`, `inr_X ↔ pref_X`, `inr_Z ↔ pref_Z`!
      have hblock_mix :
          (Finset.univ.sup fun jk : (Fin n × Rest) × Fin q =>
            ((matOutputs (M_D_full M_mix) P_L (fun w => d_α w.2 + h_pad w.1) T_P
              (.inl ((Fin.castAdd n jk.1.1, jk.1.2), jk.2))).test rb_D.typed).read L) =
          (T_row_mixed.read L).comap (B := fun _ => arr_D.A.prod rb_D.E) (fun _ => φ) := by
        dsimp only [T_row_mixed]
        rw [Test.read_sum, Read.comap_finset_sup (.of_forall fun _ => hφ_loc),
          sup_prod_univ (f := fun jk : (Fin n × Rest) × Fin q =>
            ((matOutputs (M_D_full M_mix) P_L (fun w => d_α w.2 + h_pad w.1) T_P
              (.inl ((Fin.castAdd n jk.1.1, jk.1.2), jk.2))).test rb_D.typed).read L),
          sup_prod_univ (f := fun w : Fin n × Rest => Finset.univ.sup fun d : Fin q =>
            ((matOutputs (M_D_full M_mix) P_L (fun w => d_α w.2 + h_pad w.1) T_P
              (.inl ((Fin.castAdd n w.1, w.2), d))).test rb_D.typed).read L)]
        refine Finset.sup_congr rfl fun i _ => ?_
        rw [Test.read_sum, Read.comap_finset_sup (.of_forall fun _ => hφ_loc)]
        refine Finset.sup_congr rfl fun α _ => ?_
        rw [Test.read_sum, Read.comap_finset_sup (.of_forall fun _ => hφ_loc)]
        refine Finset.sup_congr rfl fun d _ => ?_
        rw [TwoBand.Calibration.Period.Output.test_read, test_tap_full_exact_read L,
          Read.comap_tap (.of_forall fun _ => hφ_loc)]
        have hh_eq : d_α α + h_pad (Fin.castAdd n i) = d_α α + h i := by
          dsimp only [h_pad]; rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
        dsimp only [matOutputs]
        rw [hh_eq]
        congr 1; funext _ z
        dsimp only [M_D_full, M_mix, xz_row, x_prime, z_prime, Matrix.of_apply]
        change (∑ ν : Fin (n + n) × Rest,
          Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀ M₀ 0 1)
            (Fin.castAdd n i) ν.1 * M_rest α ν.2 * rb_D.out z (ν, d)) = _
        rw [Fintype.sum_prod_type,
          Fintype.sum_equiv finSumFinEquiv.symm _
            (fun s : Fin n ⊕ Fin n => ∑ β : Rest,
              Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀ M₀ 0 1)
                (Fin.castAdd n i) (finSumFinEquiv s) * M_rest α β *
              rb_D.out z ((finSumFinEquiv s, β), d))
            (fun j => by simp only [Equiv.apply_symm_apply]),
          Fintype.sum_sum_type, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        have hL_i : finSumFinEquiv.symm (Fin.castAdd n i) = .inl i := by
          rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply, hL_i,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          hout_X_phi z (j, β) d, hout_Z_phi z (j, β) d]
        ring
      have hblock_bZ :
          (Finset.univ.sup fun jk : (Fin n × Rest) × Fin q =>
            ((matOutputs (M_D_full M_mix) P_L (fun w => d_α w.2 + h_pad w.1) T_P
              (.inl ((Fin.natAdd n jk.1.1, jk.1.2), jk.2))).test rb_D.typed).read L) =
          (T_bZ.read L).comap (B := fun _ => arr_D.A.prod rb_D.E) (fun _ => φ) := by
        dsimp only [T_bZ]
        rw [Test.read_pull, Read.comap_comap (.of_forall fun _ => Env.local_snd) (.of_forall fun _ => hφ_loc),
          Test.read_sum, Read.comap_finset_sup (.of_forall fun _ => hφ2_loc),
          sup_prod_univ (f := fun jk : (Fin n × Rest) × Fin q =>
            ((matOutputs (M_D_full M_mix) P_L (fun w => d_α w.2 + h_pad w.1) T_P
              (.inl ((Fin.natAdd n jk.1.1, jk.1.2), jk.2))).test rb_D.typed).read L),
          sup_prod_univ (f := fun w : Fin n × Rest => Finset.univ.sup fun d : Fin q =>
            ((matOutputs (M_D_full M_mix) P_L (fun w => d_α w.2 + h_pad w.1) T_P
              (.inl ((Fin.natAdd n w.1, w.2), d))).test rb_D.typed).read L)]
        refine Finset.sup_congr rfl fun i _ => ?_
        rw [Test.read_sum, Read.comap_finset_sup (.of_forall fun _ => hφ2_loc)]
        refine Finset.sup_congr rfl fun α _ => ?_
        rw [Test.read_sum, Read.comap_finset_sup (.of_forall fun _ => hφ2_loc)]
        refine Finset.sup_congr rfl fun d _ => ?_
        rw [TwoBand.Calibration.Period.Output.test_read, test_tap_full_exact_read L,
          Read.comap_tap (.of_forall fun _ => hφ2_loc)]
        have hh_eq : d_α α + h_pad (Fin.natAdd n i) = d_α α := by
          dsimp only [h_pad]; rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply, add_zero]
        dsimp only [matOutputs]
        rw [hh_eq]
        congr 1; funext _ z
        dsimp only [M_D_full, M_mix, z_prime, Matrix.of_apply]
        change (∑ ν : Fin (n + n) × Rest,
          Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀ M₀ 0 1)
            (Fin.natAdd n i) ν.1 * M_rest α ν.2 * rb_D.out z (ν, d)) = _
        rw [Fintype.sum_prod_type,
          Fintype.sum_equiv finSumFinEquiv.symm _
            (fun s : Fin n ⊕ Fin n => ∑ β : Rest,
              Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀ M₀ 0 1)
                (Fin.natAdd n i) (finSumFinEquiv s) * M_rest α β *
              rb_D.out z ((finSumFinEquiv s, β), d))
            (fun j => by simp only [Equiv.apply_symm_apply]),
          Fintype.sum_sum_type]
        have hR_i : finSumFinEquiv.symm (Fin.natAdd n i) = .inr i := by
          rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
        have hzero : (∑ j : Fin n, ∑ β : Rest,
            Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀ M₀ 0 1)
              (Fin.natAdd n i) (finSumFinEquiv (.inl j)) * M_rest α β *
            rb_D.out z ((finSumFinEquiv (.inl j), β), d)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun β _ => ?_
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hR_i,
            Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul]
        rw [hzero, zero_add, Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun β _ => ?_
          rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hR_i,
            Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, one_mul,
            finSumFinEquiv_apply_right, hout_Z_phi z (i, β) d]
        · intro j _ hj; exact Finset.sum_eq_zero fun β _ => by
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hR_i,
              Matrix.fromBlocks_apply₂₂, Matrix.one_apply_ne hj.symm, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hblock_pX :
          (Finset.univ.sup fun jk : (Fin n × Rest) × Fin q =>
            ((matOutputs (M_D_full M_mix) P_L (fun w => d_α w.2 + h_pad w.1) T_P
              (.inr ((Fin.castAdd n jk.1.1, jk.1.2), jk.2))).test rb_D.typed).read L) =
          (Finset.univ.sup fun jk : (Fin n × Rest) × Fin q =>
            ((prefixOutput (K := K) P_L jk.1 jk.2 T_P).test rb_X.typed).read L).comap
            (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (φ z).1) := by
        rw [Read.comap_finset_sup (.of_forall fun _ => hφ1_loc)]
        refine Finset.sup_congr rfl fun jk _ => ?_
        rw [TwoBand.Calibration.Period.Output.test_read, TwoBand.Calibration.Period.Output.test_read,
          Read.comap_tap (.of_forall fun _ => hφ1_loc)]
        congr 1; funext _ z; exact congrArg (modO P_L) (hout_X_phi z jk.1 jk.2)
      have hblock_pZ :
          (Finset.univ.sup fun jk : (Fin n × Rest) × Fin q =>
            ((matOutputs (M_D_full M_mix) P_L (fun w => d_α w.2 + h_pad w.1) T_P
              (.inr ((Fin.natAdd n jk.1.1, jk.1.2), jk.2))).test rb_D.typed).read L) =
          (Finset.univ.sup fun jk : (Fin n × Rest) × Fin q =>
            ((prefixOutput (K := K) P_L jk.1 jk.2 T_P).test rb_Z.typed).read L).comap
            (B := fun _ => arr_D.A.prod rb_D.E) (fun _ z => (φ z).2) := by
        rw [Read.comap_finset_sup (.of_forall fun _ => hφ2_loc)]
        refine Finset.sup_congr rfl fun jk _ => ?_
        rw [TwoBand.Calibration.Period.Output.test_read, TwoBand.Calibration.Period.Output.test_read,
          Read.comap_tap (.of_forall fun _ => hφ2_loc)]
        congr 1; funext _ z; exact congrArg (modO P_L) (hout_Z_phi z jk.1 jk.2)
      rw [hblock_mix, hblock_bZ, hblock_pX, hblock_pZ]
      have h4 (a b c d : Read L.series (fun _ => arr_D.A.prod rb_D.E)) :
          (a ⊔ b) ⊔ (c ⊔ d) = c ⊔ (d ⊔ (b ⊔ a)) := by ac_rfl
      exact h4 _ _ _ _
    unfold matCost TwoBand.Calibration.Period.normalized
    rw [hcard_D, hrel_mix, hbase_D_eq T_P d_α]
    have hsub :
        (((bgProd bg_X bg_Z).net P.C
              ((T_base_X P_L T_P d_α).pull Env.local_fst +
               (T_base_Z P_L T_P d_α).pull Env.local_snd + T_row_mixed) -
            TwoBand.Calibration.Period.budget arr_D.R T_M) / (((n + n : ℕ) : ℝ) * denom) -
          (Module.finrank ℚ K : ℝ) * Real.log (P_L : ℝ) * T_P) -
        ((bg_X.net P.C (T_base_X P_L T_P d_α) + bg_Z.net P.C (T_base_Z P_L T_P d_α) -
            TwoBand.Calibration.Period.budget arr_D.R T_M) / (((n + n : ℕ) : ℝ) * denom) -
          (Module.finrank ℚ K : ℝ) * Real.log (P_L : ℝ) * T_P) =
        ((bgProd bg_X bg_Z).net P.C
            ((T_base_X P_L T_P d_α).pull Env.local_fst +
             (T_base_Z P_L T_P d_α).pull Env.local_snd + T_row_mixed) -
          (bg_X.net P.C (T_base_X P_L T_P d_α) + bg_Z.net P.C (T_base_Z P_L T_P d_α))) /
          (((n + n : ℕ) : ℝ) * denom) := by ring
    rw [hsub, hcancel_D]

end UniformScaleAndEnvSplit

end TwoBand.Calibration.TheoremC

