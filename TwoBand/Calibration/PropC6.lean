import TwoBand.Calibration.TwoFlagPolarCold

/-!
# Theorem C · Calibration of Packet Systems (`spectral-main.tex` §§7.1, 7.6)

Imports `TwoBand.Calibration.TwoFlagPolarCold` (which transitively imports `FullCalibration`,
`TensorSweep`, `TensorSelection`, and `TwoFlagPolar`) and completes Bridge 2:
1. **Section 1 (`lem_C6_reverse_uniform`, `candMatchData_of_reverse`, `c6_polar_cancel`,
   `c6_uniform_of_cand_bound`, `prop_C6_bases`)**: uniform field-only constant `C_K`,
   two-flag polarization (`polarize_two_flags_cold`), candidate averaging, pigeonhole selection,
   and simplex concavity (`simplex_interior_uniform_of_point`) proving uniform two-sided base
   calibration (`eq:C6-bases`, `spectral-main.tex` §7.6).
2. **Section 2 (`subprogram_nominal_moment`, `subprogram_marker_split`)**: sharp RMS moment
   bound and exact current/old marker decomposition on truncated subprograms `subprogram ... (g₀ + 1)`.
3. **Section 3 (`CalibratedSystem`, `thm_C`, `thm_C_E0`, `thm_C_cyclotomic`)**: full Theorem C
   (`spectral-main.tex` §7.1) parameterized over arbitrary `P : WindowPrice.System K` and
   `hCheb : ChebotarevResult K`, exposing all Bridge 3A/3B hooks for `CalibratedGraphs.lean`,
   together with immediate unconditional instantiations on `E0 a` and every cyclotomic join
   `K = K₀(ζ_M)` (`EM k M = E0 k (ζ_M)`).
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
open TwoBand.Volume
open TwoBand.Calibration
open TwoBand.Calibration.Period
open TwoBand.Calibration.Period.Schedule
open TwoBand.Calibration.Period.Schedule.CorrectedRoute
open TwoBand.Calibration.FullCalibration
open TwoBand.Calibration.TensorSweep
open TwoBand.Calibration.TensorSelection

/-! ## Section 1 · Proposition `prop:C6-bases` (`spectral-main.tex` §7.6 L11362–11677) -/

section PropC6Bases

variable {K : Type} [Field K] [NumberField K]

/-- Candidate index `c + 1 : Fin J` for `c : Fin (J - 1)`. -/
private def candIdx {J : ℕ} (c : Fin (J - 1)) : Fin J :=
  ⟨c.val + 1, Nat.lt_sub_iff_add_lt.mp c.isLt⟩

/-- Base candidate index `0 : Fin J` for `2 ≤ J`. -/
private def candBase {J : ℕ} (hJ_ge : 2 ≤ J) : Fin J :=
  ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hJ_ge⟩

set_option maxHeartbeats 800000 in
/-- **Field-uniform reverse-row lemma (`lem_C6_reverse_uniform`)**:
same statement as `lem_C6_reverse` with the field-only constant `C_K ≥ 1` hoisted outside ALL
dimensions `(n, p, k)`, matrix `M`, bounds `(B_M, S_min, S_max, Q_lo)`, and primes `Q_pr`. -/
theorem lem_C6_reverse_uniform (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ (C_K : ℝ), 1 ≤ C_K ∧
      ∀ {n p k : ℕ}
        (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (𝓞 K)), IsUnit M →
        ∀ {B_M S_min S_max : ℝ}, 1 ≤ B_M →
        (∀ (ρ : K →+* ℂ) i j, ‖ρ (M i j : K)‖ ≤ B_M) →
        ∀ (S : Fin (n + 1) → ℝ),
        0 < S_min → 1 ≤ S_max →
        (∀ j, S_min ≤ S j ∧ S j ≤ S_max) →
        ∀ (keep : Fin p → Fin (n + 1)) (drop : Fin k → Fin (n + 1)),
        (∀ j, (∃ i, keep i = j) ∨ ∃ i, drop i = j) →
        ∀ (Q_pr : Fin (n + 1) → Nat.Primes),
        Function.Injective Q_pr →
        (∀ j, IsSplitUnramified K (Q_pr j)) →
        ∀ {Q_lo : ℝ}, 1 ≤ Q_lo →
        (∀ j, Q_lo ≤ ((Q_pr j).val : ℝ) ∧ ((Q_pr j).val : ℝ) ≤ 2 * Q_lo) →
        (∀ j, Module.finrank ℚ K * (n + 1) + 1 ≤ (Q_pr j).val) →
        let N := n + 1
        let e := Module.finrank ℚ K
        let b₀ := e * N + 1
        let D_max : ℝ := (N.factorial : ℝ) * B_M ^ N
        let C_gs : ℝ := Real.sqrt N * S_min⁻¹ * D_max ^ e
        let B_A : ℝ := Real.sqrt N * B_M * S_max
        let ε_gs : ℝ := C_gs * (N * C_K * B_A + Real.sqrt (k + 1) * (b₀ : ℝ)) / Q_lo
        let B_R : ℝ := 2 * Q_lo * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)
        let B_bord : ℝ := max B_R ((2 * Q_lo) ^ N)
        let B_H_raw : ℝ := (C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (C_K * B_bord) ^ (N + 1))) *
            D_max ^ (e - 1) * ((N : ℝ) * B_M + 1) + B_R * (N : ℝ) * B_M + (b₀ : ℝ) + 1
        ∃ (R : Matrix (Fin N) (Fin N) (𝓞 K))
          (U : Fin (k + 1) → Fin N → Fin b₀)
          (x_row : Fin N ⊕ Unit → 𝓞 K),
          R.IsLowerTriangular ∧
          (∀ j, R j j = (Q_pr j).val) ∧
          (∀ (ρ : K →+* ℂ) i j, ‖ρ (R i j : K)‖ ≤ B_R) ∧
          (∀ (j : Fin N) (v : FinPlace K), v ∈ pPlaces K (Q_pr j).val →
            Submodule.span (𝓞 K ⧸ v.asIdeal)
              (Set.range fun i => ((R * M).map (Ideal.Quotient.mk v.asIdeal)).col (keep i)) ⊔
            Submodule.span (𝓞 K ⧸ v.asIdeal)
              (Set.range fun r i => ((U r i).val : 𝓞 K ⧸ v.asIdeal)) = ⊤) ∧
          (∀ (j : Fin N) (v : FinPlace K), v ∈ pPlaces K (Q_pr j).val →
            ResidueSpans R (fun i => (U 0 i).val) v.asIdeal) ∧
          let e_cols : ((Fin N ⊕ Unit) ⊕ Fin k) ≃ Fin (N + (k + 1)) :=
            ((Equiv.sumAssoc (Fin N) Unit (Fin k)).trans
              (Equiv.sumCongr (Equiv.refl (Fin N)) (unitSumFinEquiv k))).trans finSumFinEquiv
          let e_rows : ((Fin N ⊕ Unit) ⊕ Fin k) ≃ Fin (N + (k + 1)) :=
            ((Equiv.sumAssoc (Fin N) Unit (Fin k)).trans
              (Equiv.sumCongr Fin.revPerm (unitSumFinEquiv k))).trans finSumFinEquiv
          let H_rev : Matrix (Fin (N + (k + 1))) (Fin (N + (k + 1))) (𝓞 K) :=
            Matrix.reindex e_rows e_cols (reverseBasis R M (fun r i => (U r i).val) x_row)
          IsUnit H_rev.det ∧
          (∀ (j : Fin N) (l : Fin N),
            H_rev (finSumFinEquiv (.inl j.rev)) (finSumFinEquiv (.inl l)) = (R * M) j l) ∧
          (∀ (j : Fin N) (r : Fin (k + 1)),
            H_rev (finSumFinEquiv (.inl j.rev)) (finSumFinEquiv (.inr r)) = (U r j).val) ∧
          (∀ (ρ : K →+* ℂ) a b, ‖ρ (H_rev a b : K)‖ ≤ B_H_raw) ∧
          (5 * Real.sqrt N * ε_gs ≤ 1 / 2 →
            let S_ext : Fin (N + (k + 1)) → ℝ := fun idx =>
              match finSumFinEquiv.symm idx with
              | .inl l => S l
              | .inr _ => 1
            ∀ j : Fin N,
              |gammaJ H_rev S_ext (finSumFinEquiv (.inl j.rev)) -
                (gammaJ M S j + (e : ℝ) * Real.log ((Q_pr j).val : ℝ))| ≤
              10 * (e : ℝ) * Real.sqrt N * ε_gs) := by
  obtain ⟨C_r, hC_r⟩ := OAI.NumberTheory.Beal.ArchApprox.rounding (K := K)
  obtain ⟨C_b, hC_b1, hrev_bd⟩ := reverseBorder_bounded K
  let C_K : ℝ := max (max C_r C_b) 1
  have hC_K1 : 1 ≤ C_K := le_max_right _ _
  have hC_r_le : C_r ≤ C_K := (le_max_left _ _).trans (le_max_left _ _)
  have hC_b_le : C_b ≤ C_K := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C_K, hC_K1, ?_⟩
  intro n p k M hM B_M S_min S_max hB_M hM_bd S hS_min hS_max1 hS_bd keep drop cover Q_pr hQ_inj hQ_split Q_lo hQ_lo hQ_bd hQ_large N e b₀ D_max C_gs B_A ε_gs B_R B_bord B_H_raw
  have hN_pos : 1 ≤ N := Nat.succ_pos n
  have hN_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  have hsqrtN_ge1 : 1 ≤ Real.sqrt N := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _), one_pow]; exact hN_r
  have hS_pos : ∀ l, 0 < S l := fun l => hS_min.trans_le (hS_bd l).1
  have hD_ge1 : 1 ≤ D_max :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos N) (one_le_pow₀ hB_M)
  -- Step 1: Extract Gram-Schmidt coefficients `c_gs ρ j i` for `i < j`, conjugate-symmetric and bounded!
  have hinv_all (ρ : K →+* ℂ) := inv_entry_bound_of_isUnit M hM hB_M hM_bd ρ
  have hex_c (ρ : K →+* ℂ) (j : Fin N) :=
    exists_unique_gsVec_coeffs (M.map fun x => ρ (x : K)) (hinv_all ρ).1.ne_zero S hS_pos j
  choose c_gs hc_spec hc_uniq using hex_c
  -- Conjugate symmetry of `c_gs`:
  have hc_conj (ρ : K →+* ℂ) (j : Fin N) (i : {i : Fin N // i < j}) :
      c_gs (star ρ) j i = conj (c_gs ρ j i) := by
    have hmap_conj : (M.map fun x => (star ρ) (x : K)) = (M.map fun x => ρ (x : K)).map conj := by
      ext r l; rfl
    have h1 : gsVec (M.map fun x => (star ρ) (x : K)) S j =
        scaledRow (M.map fun x => (star ρ) (x : K)) S j +
        ∑ l : {i : Fin N // i < j}, conj (c_gs ρ j l) • scaledRow (M.map fun x => (star ρ) (x : K)) S l.1 := by
      rw [hmap_conj, gsVec_conj, hc_spec ρ j]
      ext m
      simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, map_add, map_sum, map_mul, scaledRow,
        Matrix.map_apply, Complex.conj_ofReal]
      rfl
    exact congrFun (hc_uniq (star ρ) j (fun l => conj (c_gs ρ j l)) h1).symm i
  -- Row-vector norm lower bound via `(M.map ρ)⁻¹`:
  have hrow_lower (ρ : K →+* ℂ) (v : Fin N → ℂ) (l : Fin N) :
      ‖v l‖ ≤ C_gs * ‖∑ i : Fin N, v i • scaledRow (M.map fun x => ρ (x : K)) S i‖ := by
    let M_ρ : Matrix (Fin N) (Fin N) ℂ := M.map fun x => ρ (x : K)
    let w : EuclideanSpace ℂ (Fin N) := ∑ i : Fin N, v i • scaledRow M_ρ S i
    have hw_coord (m : Fin N) : w m = (v ᵥ* M_ρ) m * (S m : ℂ) := by
      simp only [w, scaledRow, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, Matrix.vecMul, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hv_eq : v l = ∑ m : Fin N, (w m / (S m : ℂ)) * M_ρ⁻¹ m l := by
      have h1 := congrFun (show v = (v ᵥ* M_ρ) ᵥ* M_ρ⁻¹ by
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M_ρ (hinv_all ρ).1, Matrix.vecMul_one]) l
      conv_lhs => rw [h1]
      simp only [Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hw_coord m, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (hS_pos m).ne')]
      rfl
    rw [hv_eq]
    have hsum_w : (∑ m : Fin N, ‖w m‖) ≤ Real.sqrt N * ‖w‖ := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun _ => (1 : ℝ)) (fun m => ‖w m‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      have hnorm_sq : ∑ m : Fin N, ‖w m‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rw [hnorm_sq] at hcs
      have hsq : (∑ m : Fin N, ‖w m‖) ^ 2 ≤ (Real.sqrt N * ‖w‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact hcs
      nlinarith [Finset.sum_nonneg (s := Finset.univ) (f := fun m : Fin N => ‖w m‖) (fun _ _ => norm_nonneg _),
        mul_nonneg (Real.sqrt_nonneg N) (norm_nonneg w)]
    calc ‖∑ m : Fin N, (w m / (S m : ℂ)) * M_ρ⁻¹ m l‖
        ≤ ∑ m : Fin N, ‖(w m / (S m : ℂ)) * M_ρ⁻¹ m l‖ := norm_sum_le _ _
      _ ≤ ∑ m : Fin N, (‖w m‖ / S_min) * D_max ^ e := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hS_pos m)]
          exact mul_le_mul (div_le_div_of_nonneg_left (norm_nonneg _) hS_min (hS_bd m).1)
            ((hinv_all ρ).2.2 m l) (norm_nonneg _) (div_nonneg (norm_nonneg _) hS_min.le)
      _ = (∑ m : Fin N, ‖w m‖) * (S_min⁻¹ * D_max ^ e) := by
          simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.sum_mul]
      _ ≤ (Real.sqrt N * ‖w‖) * (S_min⁻¹ * D_max ^ e) :=
          mul_le_mul_of_nonneg_right hsum_w (by positivity)
      _ = C_gs * ‖w‖ := by dsimp only [C_gs]; ring
  have hrow_norm_le (ρ : K →+* ℂ) (i : Fin N) :
      ‖scaledRow (M.map fun x => ρ (x : K)) S i‖ ≤ B_A := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ l : Fin N, ‖scaledRow (M.map fun x => ρ (x : K)) S i l‖ ^ 2 ≤ (N : ℝ) * (B_M * S_max) ^ 2 := by
      calc ∑ l : Fin N, ‖scaledRow (M.map fun x => ρ (x : K)) S i l‖ ^ 2
          ≤ ∑ _l : Fin N, (B_M * S_max) ^ 2 := by
            refine Finset.sum_le_sum fun l _ => ?_
            simp only [scaledRow, WithLp.ofLp_toLp, Matrix.map_apply, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (hS_pos l)]
            exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (hS_pos l).le)
              (mul_le_mul (hM_bd ρ i l) (hS_bd l).2 (hS_pos l).le (zero_le_one.trans hB_M)) 2
        _ = (N : ℝ) * (B_M * S_max) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hBM_nn : 0 ≤ B_M := zero_le_one.trans hB_M
    have hSmax_nn : 0 ≤ S_max := zero_le_one.trans hS_max1
    calc Real.sqrt (∑ l : Fin N, ‖scaledRow (M.map fun x => ρ (x : K)) S i l‖ ^ 2)
        ≤ Real.sqrt ((N : ℝ) * (B_M * S_max) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt N * (B_M * S_max) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (mul_nonneg hBM_nn hSmax_nn)]
      _ = B_A := by dsimp only [B_A]; ring
  have hgs_norm_le (ρ : K →+* ℂ) (j : Fin N) :
      ‖gsVec (M.map fun x => ρ (x : K)) S j‖ ≤ B_A := by
    have hle : ‖gsVec (M.map fun x => ρ (x : K)) S j‖ ≤ ‖scaledRow (M.map fun x => ρ (x : K)) S j‖ := by
      let p_vec := (prevRowSpan (M.map fun x => ρ (x : K)) S j).starProjection
        (scaledRow (M.map fun x => ρ (x : K)) S j)
      have horth : inner ℂ (gsVec (M.map fun x => ρ (x : K)) S j) p_vec = 0 :=
        inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp
          (Submodule.sub_starProjection_mem_orthogonal _) _ (Submodule.starProjection_apply_mem _ _))
      have hadd : scaledRow (M.map fun x => ρ (x : K)) S j =
          gsVec (M.map fun x => ρ (x : K)) S j + p_vec := by
        unfold gsVec p_vec; abel
      have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (gsVec (M.map fun x => ρ (x : K)) S j) p_vec horth
      rw [← hadd] at hsq
      nlinarith [norm_nonneg (gsVec (M.map fun x => ρ (x : K)) S j),
        norm_nonneg (scaledRow (M.map fun x => ρ (x : K)) S j), sq_nonneg ‖p_vec‖]
    exact hle.trans (hrow_norm_le ρ j)
  have hgs_bounds (ρ : K →+* ℂ) (j : Fin N) :
      1 ≤ C_gs * ‖gsVec (M.map fun x => ρ (x : K)) S j‖ ∧
      ∀ i : {i : Fin N // i < j}, ‖c_gs ρ j i‖ ≤ C_gs * B_A := by
    let v : Fin N → ℂ := fun l => if h : l < j then c_gs ρ j ⟨l, h⟩ else if l = j then 1 else 0
    have hv_eq : ∑ l : Fin N, v l • scaledRow (M.map fun x => ρ (x : K)) S l =
        gsVec (M.map fun x => ρ (x : K)) S j := by
      rw [hc_spec ρ j, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hjv : v j = 1 := by simp [v]
      rw [hjv, one_smul]
      congr 1
      have hsub_eq :
          ∑ l ∈ Finset.univ.erase j, v l • scaledRow (M.map fun x => ρ (x : K)) S l =
          ∑ l ∈ (Finset.univ.filter fun l : Fin N => l < j), v l • scaledRow (M.map fun x => ρ (x : K)) S l := by
        symm
        refine Finset.sum_subset (fun l hl => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hl).2.ne, Finset.mem_univ _⟩) ?_
        intro l hl hnot
        have hne : l ≠ j := (Finset.mem_erase.mp hl).1
        have hnotlt : ¬ l < j := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [v, hnotlt, hne]
      rw [hsub_eq]
      symm
      refine Finset.sum_nbij (fun i : {i : Fin N // i < j} => i.1)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun l hl => ⟨⟨l, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => by simp [v, i.2])
    constructor
    · have h1 := hrow_lower ρ v j
      rw [hv_eq] at h1
      simpa [v] using h1
    · intro i
      have h1 := hrow_lower ρ v i.1
      rw [hv_eq] at h1
      have hvi : v i.1 = c_gs ρ j i := by simp [v, i.2]
      rw [hvi] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hgs_norm_le ρ j) (by positivity))
  -- Step 2: Round `Q_j * c_gs ρ j i` to `R j i ∈ 𝓞 K` for `i < j`, set `R j j = Q_j` and `R j i = 0` for `j < i`.
  have hex_r (j : Fin N) (i : {i : Fin N // i < j}) :
      ∃ r : 𝓞 K, ∀ ρ : K →+* ℂ, ‖ρ (r : K) - ((Q_pr j).val : ℂ) * c_gs ρ j i‖ ≤ C_K := by
    obtain ⟨r, hr⟩ := hC_r (fun ρ => ((Q_pr j).val : ℂ) * c_gs ρ j i) fun ρ => by
      rw [hc_conj ρ j i, map_mul, map_natCast]
    exact ⟨r, fun ρ => (hr ρ).trans hC_r_le⟩
  choose r_sub hr_sub using hex_r
  let R : Matrix (Fin N) (Fin N) (𝓞 K) := Matrix.of fun j i =>
    if h : i < j then r_sub j ⟨i, h⟩ else if i = j then ((Q_pr j).val : 𝓞 K) else 0
  have hR_tri : R.IsLowerTriangular := by
    intro j i hji
    have hnotlt : ¬ i < j := not_lt.mpr hji.le
    have hne : i ≠ j := ne_of_gt hji
    simp [R, hnotlt, hne]
  have hR_diag (j : Fin N) : R j j = (Q_pr j).val := by simp [R]
  have hR_bd (ρ : K →+* ℂ) (j i : Fin N) : ‖ρ (R j i : K)‖ ≤ B_R := by
    have hC_gs_nn : 0 ≤ C_gs := by positivity
    have hB_A_nn : 0 ≤ B_A := by positivity
    by_cases hlt : i < j
    · simp only [R, Matrix.of_apply, dite_eq_left hlt]
      have h1 := hr_sub j ⟨i, hlt⟩ ρ
      have h2 := (hgs_bounds ρ j).2 ⟨i, hlt⟩
      have h3 : ‖ρ (r_sub j ⟨i, hlt⟩ : K)‖ ≤ ‖((Q_pr j).val : ℂ) * c_gs ρ j ⟨i, hlt⟩‖ + C_K := by
        calc ‖ρ (r_sub j ⟨i, hlt⟩ : K)‖
            = ‖(ρ (r_sub j ⟨i, hlt⟩ : K) - ((Q_pr j).val : ℂ) * c_gs ρ j ⟨i, hlt⟩) +
                ((Q_pr j).val : ℂ) * c_gs ρ j ⟨i, hlt⟩‖ := by ring_nf
          _ ≤ ‖ρ (r_sub j ⟨i, hlt⟩ : K) - ((Q_pr j).val : ℂ) * c_gs ρ j ⟨i, hlt⟩‖ +
                ‖((Q_pr j).val : ℂ) * c_gs ρ j ⟨i, hlt⟩‖ := norm_add_le _ _
          _ ≤ C_K + ‖((Q_pr j).val : ℂ) * c_gs ρ j ⟨i, hlt⟩‖ := add_le_add h1 le_rfl
          _ = _ := add_comm _ _
      rw [norm_mul, Complex.norm_natCast] at h3
      have h4 : ((Q_pr j).val : ℝ) * ‖c_gs ρ j ⟨i, hlt⟩‖ ≤ 2 * Q_lo * (C_gs * B_A) :=
        mul_le_mul (hQ_bd j).2 h2 (norm_nonneg _) (by positivity)
      dsimp only [B_R]
      nlinarith [Nat.cast_nonneg (α := ℝ) b₀]
    · by_cases heq : i = j
      · simp only [R, Matrix.of_apply, dite_eq_right hlt, ite_eq_left heq, map_natCast,
          Complex.norm_natCast]
        have hQ2 := (hQ_bd j).2
        dsimp only [B_R]
        nlinarith [mul_nonneg hC_gs_nn hB_A_nn, Nat.cast_nonneg (α := ℝ) b₀]
      · simp only [R, Matrix.of_apply, dite_eq_right hlt, ite_eq_right heq, map_zero, norm_zero]
        dsimp only [B_R]; positivity
  -- Step 3: Residue ranks and bounded unimodular completion via `split_primes_ideal_factorization` + `Unimodular`!
  obtain ⟨hmax, hcop, hchar, hcard_ι, hinf⟩ := split_primes_ideal_factorization Q_pr hQ_inj hQ_split
  let ι := Σ j : Fin N, {v : FinPlace K // v ∈ pPlaces K (Q_pr j).val}
  let I_id (u : ι) : Ideal (𝓞 K) := u.2.1.asIdeal
  let _ : ∀ u : ι, (I_id u).IsMaximal := hmax
  let _ : ∀ u : ι, CharP (𝓞 K ⧸ I_id u) (Q_pr u.1).val := hchar
  have hb₀_gt : Fintype.card ι < b₀ := by dsimp only [b₀, e, N]; rw [hcard_ι]; omega
  obtain ⟨U, hU_rk1, hU_rk2, _⟩ := reverse_ranks_and_completion I_id hcop hb₀_gt
    (fun j => (Q_pr j).val) (fun j => (Q_pr j).property)
    (fun i j h => hQ_inj (Subtype.ext h)) hQ_large (fun u => u.1) R M hR_tri hR_diag hM hinf
    keep drop cover
  -- Obtain bounded completing row `y_bord` for `reverseBorder R (U 0)` via `reverseBorder_bounded`!
  have hR_det_nat : R.det = ((∏ j : Fin N, (Q_pr j).val : ℕ) : 𝓞 K) := by
    rw [R.det_of_isLowerTriangular hR_tri]
    simp_rw [hR_diag, Nat.cast_prod]
  have hD_pos : 0 < ∏ j : Fin N, (Q_pr j).val :=
    Finset.prod_pos fun j _ => (Q_pr j).property.pos
  have hD_le_bord : ((∏ j : Fin N, (Q_pr j).val : ℕ) : ℝ) ≤ B_bord := by
    calc ((∏ j : Fin N, (Q_pr j).val : ℕ) : ℝ)
        = ∏ j : Fin N, ((Q_pr j).val : ℝ) := Nat.cast_prod _ _
      _ ≤ ∏ _j : Fin N, (2 * Q_lo) := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => (hQ_bd j).2)
      _ = (2 * Q_lo) ^ N := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ B_bord := le_max_right _ _
  have hR_bd_bord (ρ : K →+* ℂ) (i j : Fin N) : ‖ρ (R i j : K)‖ ≤ B_bord :=
    (hR_bd ρ i j).trans (le_max_left _ _)
  have hU0_bd_bord (ρ : K →+* ℂ) (i : Fin N) : ‖ρ (((U 0 i).val : 𝓞 K) : K)‖ ≤ B_bord := by
    have h1 : ‖ρ (((U 0 i).val : 𝓞 K) : K)‖ ≤ (b₀ : ℝ) := by
      simp only [map_natCast, Complex.norm_natCast]
      exact_mod_cast (U 0 i).isLt.le
    have hb_le : (b₀ : ℝ) ≤ B_R := by dsimp only [B_R]; nlinarith [show 0 ≤ C_gs * B_A by positivity]
    exact h1.trans (hb_le.trans (le_max_left _ _))
  have hex_bord : ∃ x, (reverseBorder R (fun i => ((U 0 i).val : 𝓞 K)) x).det = 1 :=
    reverseBorder_unimodular R (fun i => ((U 0 i).val : 𝓞 K)) I_id hcop
      (by simpa only [R.det_of_isLowerTriangular hR_tri, hR_diag] using hinf) hU_rk2
  obtain ⟨y_bord, hy_det, hy_bd⟩ := hrev_bd R (fun i => ((U 0 i).val : 𝓞 K)) B_bord
    hD_pos hR_det_nat hD_le_bord hR_bd_bord hU0_bd_bord hex_bord
  -- Rescale `y_bord` by `(M.det)⁻¹` to get exact determinant 1 for `reverseBasis R M U x_row`!
  obtain ⟨d_M, hd_M⟩ := M.isUnit_iff_isUnit_det.mp hM
  let x_row : Fin N ⊕ Unit → 𝓞 K := (↑d_M⁻¹ : 𝓞 K) • y_bord
  have hx_det : (reverseBasis R M (fun r i => ((U r i).val : 𝓞 K)) x_row).det = 1 := by
    rw [reverseBasis_det, reverseBorder, Matrix.det_updateRow_smul]
    unfold reverseBorder at hy_det
    rw [hy_det, mul_one, ← hd_M, Units.inv_mul]
  have hd_inv_bd (ρ : K →+* ℂ) : ‖ρ ((↑d_M⁻¹ : 𝓞 K) : K)‖ ≤ D_max ^ (e - 1) := by
    have hmul1 : ρ ((↑d_M⁻¹ : 𝓞 K) : K) * ρ ((↑d_M : 𝓞 K) : K) = 1 := by
      rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
    have hdet_eq : (M.map fun x => ρ (x : K)).det = ρ ((↑d_M : 𝓞 K) : K) := by
      change ((ρ.comp (algebraMap (𝓞 K) K)).mapMatrix M).det = _
      rw [← RingHom.map_det, hd_M]; rfl
    have hinv_eq : ‖ρ ((↑d_M⁻¹ : 𝓞 K) : K)‖ = ‖(M.map fun x => ρ (x : K)).det‖⁻¹ := by
      rw [hdet_eq]
      have hne : ρ ((↑d_M : 𝓞 K) : K) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmul1; exact zero_ne_one hmul1
      have h1 : ρ ((↑d_M⁻¹ : 𝓞 K) : K) = (ρ ((↑d_M : 𝓞 K) : K))⁻¹ := eq_inv_of_mul_eq_one_left hmul1
      rw [h1, norm_inv]
    rw [hinv_eq]
    exact (hinv_all ρ).2.1
  have hy_bd_CK (ρ : K →+* ℂ) (i : Fin N ⊕ Unit) :
      ‖ρ (y_bord i : K)‖ ≤ C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (C_K * B_bord) ^ (N + 1)) := by
    have hB_nn : 0 ≤ B_bord := (by dsimp only [B_R]; positivity : 0 ≤ B_R).trans (le_max_left _ _)
    have h1 := hy_bd ρ i
    have h2 : C_b * B_bord ≤ C_K * B_bord := mul_le_mul_of_nonneg_right hC_b_le hB_nn
    have h3 : (C_b * B_bord) ^ (N + 1) ≤ (C_K * B_bord) ^ (N + 1) :=
      pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hC_b1) hB_nn) h2 (N + 1)
    have h4 : ((N + 1).factorial : ℝ) * (C_b * B_bord) ^ (N + 1) ≤
        ((N + 1).factorial : ℝ) * (C_K * B_bord) ^ (N + 1) :=
      mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    linarith
  have hx_bd (ρ : K →+* ℂ) (i : Fin N ⊕ Unit) :
      ‖ρ (x_row i : K)‖ ≤ (C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (C_K * B_bord) ^ (N + 1))) *
        D_max ^ (e - 1) := by
    have hmul_x : ρ (x_row i : K) = ρ ((↑d_M⁻¹ : 𝓞 K) : K) * ρ (y_bord i : K) := by
      change ρ (algebraMap (𝓞 K) K ((↑d_M⁻¹ : 𝓞 K) * y_bord i)) = _
      rw [map_mul, map_mul]
    rw [hmul_x, norm_mul, mul_comm]
    exact mul_le_mul (hy_bd_CK ρ i) (hd_inv_bd ρ) (norm_nonneg _) (by
      have hB_nn : 0 ≤ B_bord := (by dsimp only [B_R]; positivity : 0 ≤ B_R).trans (le_max_left _ _)
      positivity)
  -- Package `R, U, x_row` and check every remaining property of `H_rev`!
  refine ⟨R, U, x_row, hR_tri, hR_diag, hR_bd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j v hv; exact hU_rk1 ⟨j, ⟨v, hv⟩⟩
  · intro j v hv; exact hU_rk2 ⟨j, ⟨v, hv⟩⟩
  · -- `IsUnit H_rev.det`:
    let e_cols : ((Fin N ⊕ Unit) ⊕ Fin k) ≃ Fin (N + (k + 1)) :=
      ((Equiv.sumAssoc (Fin N) Unit (Fin k)).trans
        (Equiv.sumCongr (Equiv.refl (Fin N)) (unitSumFinEquiv k))).trans finSumFinEquiv
    let e_rows : ((Fin N ⊕ Unit) ⊕ Fin k) ≃ Fin (N + (k + 1)) :=
      ((Equiv.sumAssoc (Fin N) Unit (Fin k)).trans
        (Equiv.sumCongr Fin.revPerm (unitSumFinEquiv k))).trans finSumFinEquiv
    change IsUnit (Matrix.reindex e_rows e_cols (reverseBasis R M (fun r i => (U r i).val) x_row)).det
    have hre : Matrix.reindex e_rows e_cols (reverseBasis R M (fun r i => (U r i).val) x_row) =
        (Matrix.reindex e_cols e_cols (reverseBasis R M (fun r i => (U r i).val) x_row)).submatrix
          (e_rows.symm.trans e_cols) id := by
      ext a b
      simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hre, Matrix.det_permute (e_rows.symm.trans e_cols), Matrix.det_reindex_self, hx_det, mul_one]
    exact (Equiv.Perm.sign (e_rows.symm.trans e_cols)).isUnit.map (Int.castRingHom (𝓞 K))
  · -- `H_rev (inl j.rev) (inl l) = (R * M) j l`:
    intro j l
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
      Equiv.symm_apply_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
      Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_rev, Equiv.refl_symm, Equiv.refl_apply,
      Equiv.sumAssoc_symm_apply_inl]
    exact reverseBasis_main R M (fun r i => ((U r i).val : 𝓞 K)) x_row j l
  · -- `H_rev (inl j.rev) (inr r) = (U r j).val`:
    intro j r
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
      Equiv.symm_apply_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_rev]
    refine Fin.cases ?_ (fun r' => ?_) r
    · simp only [unitSumFinEquiv_symm_zero, Equiv.sumAssoc_symm_apply_inr_inl]
      exact reverseBasis_first R M (fun r i => ((U r i).val : 𝓞 K)) x_row j
    · simp only [unitSumFinEquiv_symm_succ, Equiv.sumAssoc_symm_apply_inr_inr]
      exact reverseBasis_remaining R M (fun r i => ((U r i).val : 𝓞 K)) x_row j r'
  · -- Entry bound `∀ ρ a b, ‖ρ (H_rev a b)‖ ≤ B_H_raw`:
    intro ρ a b
    let e_cols : ((Fin N ⊕ Unit) ⊕ Fin k) ≃ Fin (N + (k + 1)) :=
      ((Equiv.sumAssoc (Fin N) Unit (Fin k)).trans
        (Equiv.sumCongr (Equiv.refl (Fin N)) (unitSumFinEquiv k))).trans finSumFinEquiv
    let e_rows : ((Fin N ⊕ Unit) ⊕ Fin k) ≃ Fin (N + (k + 1)) :=
      ((Equiv.sumAssoc (Fin N) Unit (Fin k)).trans
        (Equiv.sumCongr Fin.revPerm (unitSumFinEquiv k))).trans finSumFinEquiv
    change ‖ρ ((reverseBasis R M (fun r i => ((U r i).val : 𝓞 K)) x_row) (e_rows.symm a) (e_cols.symm b) : K)‖ ≤ B_H_raw
    have hB_bord_nn : 0 ≤ B_bord := (by dsimp only [B_R]; positivity : 0 ≤ B_R).trans (le_max_left _ _)
    have hB_R_nn : 0 ≤ B_R := by dsimp only [B_R]; positivity
    have hBM_nn : 0 ≤ B_M := zero_le_one.trans hB_M
    have hX_bd_nn : 0 ≤ (C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (C_K * B_bord) ^ (N + 1))) *
        D_max ^ (e - 1) := by positivity
    have hRM_bd (i j : Fin N) : ‖ρ (((R * M) i j : 𝓞 K) : K)‖ ≤ B_R * (N : ℝ) * B_M := by
      have hsum_m : ρ (((R * M) i j : 𝓞 K) : K) = ∑ l : Fin N, ρ (R i l : K) * ρ (M l j : K) := by
        change ρ (algebraMap (𝓞 K) K ((R * M) i j)) = _
        rw [Matrix.mul_apply, map_sum, map_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [map_mul, map_mul]
      rw [hsum_m]
      calc ‖∑ l : Fin N, ρ (R i l : K) * ρ (M l j : K)‖
          ≤ ∑ l : Fin N, ‖ρ (R i l : K)‖ * ‖ρ (M l j : K)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => by rw [norm_mul])
        _ ≤ ∑ _l : Fin N, B_R * B_M := Finset.sum_le_sum fun l _ =>
            mul_le_mul (hR_bd ρ i l) (hM_bd ρ l j) (norm_nonneg _) hB_R_nn
        _ = B_R * (N : ℝ) * B_M := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hU_bd (r : Fin (k + 1)) (i : Fin N) : ‖ρ (((U r i).val : 𝓞 K) : K)‖ ≤ (b₀ : ℝ) := by
      simp only [map_natCast, Complex.norm_natCast]; exact_mod_cast (U r i).isLt.le
    rcases e_rows.symm a with (i | ⟨⟩) | r₁ <;> rcases e_cols.symm b with (j | ⟨⟩) | r₂
    · rw [reverseBasis_main]
      have h1 := hRM_bd i j
      dsimp only [B_H_raw]; nlinarith [mul_nonneg hX_bd_nn (show 0 ≤ (N : ℝ) * B_M + 1 by positivity), Nat.cast_nonneg (α := ℝ) b₀]
    · rw [reverseBasis_first]
      have h1 := hU_bd 0 i
      dsimp only [B_H_raw]
      nlinarith [mul_nonneg hX_bd_nn (show 0 ≤ (N : ℝ) * B_M + 1 by positivity),
        mul_nonneg hB_R_nn (mul_nonneg (Nat.cast_nonneg N) hBM_nn)]
    · rw [reverseBasis_remaining]
      have h1 := hU_bd r₂.succ i
      dsimp only [B_H_raw]
      nlinarith [mul_nonneg hX_bd_nn (show 0 ≤ (N : ℝ) * B_M + 1 by positivity),
        mul_nonneg hB_R_nn (mul_nonneg (Nat.cast_nonneg N) hBM_nn)]
    · -- Bottom row of `reverseBorder` multiplied by `M`: `∑ l, x_row (.inl l) * M l j`
      have hent : reverseBasis R M (fun r i => ((U r i).val : 𝓞 K)) x_row (.inl (.inr ())) (.inl (.inl j)) =
          ∑ l : Fin N, x_row (.inl l) * M l j := by
        simp [reverseBasis, Matrix.mul_apply, Fintype.sum_sum_type]
      have hsum_x : ρ ((reverseBasis R M (fun r i => ((U r i).val : 𝓞 K)) x_row (.inl (.inr ())) (.inl (.inl j)) : 𝓞 K) : K) =
          ∑ l : Fin N, ρ (x_row (.inl l) : K) * ρ (M l j : K) := by
        change ρ (algebraMap (𝓞 K) K _) = _
        rw [hent, map_sum, map_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [map_mul, map_mul]
      rw [hsum_x]
      calc ‖∑ l : Fin N, ρ (x_row (.inl l) : K) * ρ (M l j : K)‖
          ≤ ∑ l : Fin N, ‖ρ (x_row (.inl l) : K)‖ * ‖ρ (M l j : K)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => by rw [norm_mul])
        _ ≤ ∑ _l : Fin N, ((C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (C_K * B_bord) ^ (N + 1))) *
              D_max ^ (e - 1)) * B_M :=
            Finset.sum_le_sum fun l _ => mul_le_mul (hx_bd ρ (.inl l)) (hM_bd ρ l j) (norm_nonneg _) hX_bd_nn
        _ = ((C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (C_K * B_bord) ^ (N + 1))) *
              D_max ^ (e - 1)) * ((N : ℝ) * B_M) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ B_H_raw := by
            dsimp only [B_H_raw]
            have h1 : 0 ≤ B_R * (N : ℝ) * B_M := mul_nonneg (mul_nonneg hB_R_nn (Nat.cast_nonneg N)) hBM_nn
            have h2 := mul_add ((C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (C_K * B_bord) ^ (N + 1))) *
              D_max ^ (e - 1)) ((N : ℝ) * B_M) 1
            linarith [hX_bd_nn, h1, h2, Nat.cast_nonneg (α := ℝ) b₀]
    · have hent : reverseBasis R M (fun r i => ((U r i).val : 𝓞 K)) x_row (.inl (.inr ())) (.inl (.inr ())) =
          x_row (.inr ()) := by
        simp [reverseBasis, Matrix.mul_apply, Fintype.sum_sum_type]
      rw [hent]
      have h1 := hx_bd ρ (.inr ())
      dsimp only [B_H_raw]
      nlinarith [mul_nonneg hX_bd_nn (mul_nonneg (Nat.cast_nonneg N) hBM_nn),
        mul_nonneg hB_R_nn (mul_nonneg (Nat.cast_nonneg N) hBM_nn),
        Nat.cast_nonneg (α := ℝ) b₀]
    · have hent : reverseBasis R M (fun r i => ((U r i).val : 𝓞 K)) x_row (.inl (.inr ())) (.inr r₂) = 0 := rfl
      rw [hent]; simp only [map_zero, norm_zero]; dsimp only [B_H_raw]; positivity
    · have hent : reverseBasis R M (fun r i => ((U r i).val : 𝓞 K)) x_row (.inr r₁) (.inl (.inl j)) = 0 := rfl
      rw [hent]; simp only [map_zero, norm_zero]; dsimp only [B_H_raw]; positivity
    · have hent : reverseBasis R M (fun r i => ((U r i).val : 𝓞 K)) x_row (.inr r₁) (.inl (.inr ())) = 0 := rfl
      rw [hent]; simp only [map_zero, norm_zero]; dsimp only [B_H_raw]; positivity
    · have hent : reverseBasis R M (fun r i => ((U r i).val : 𝓞 K)) x_row (.inr r₁) (.inr r₂) =
          (1 : Matrix (Fin k) (Fin k) (𝓞 K)) r₁ r₂ := rfl
      rw [hent, Matrix.one_apply]
      split_ifs
      · simp only [map_one, norm_one]; dsimp only [B_H_raw]
        nlinarith [mul_nonneg hX_bd_nn (show 0 ≤ (N : ℝ) * B_M + 1 by positivity),
          mul_nonneg hB_R_nn (mul_nonneg (Nat.cast_nonneg N) hBM_nn),
          Nat.cast_nonneg (α := ℝ) b₀]
      · simp only [map_zero, norm_zero]; dsimp only [B_H_raw]; positivity
  · -- Step 4: Reverse-order Gram-Schmidt log-residual approximation (`eq:C6-reverse-gamma`)!
    intro hsmall S_ext j
    let e_cols : ((Fin N ⊕ Unit) ⊕ Fin k) ≃ Fin (N + (k + 1)) :=
      ((Equiv.sumAssoc (Fin N) Unit (Fin k)).trans
        (Equiv.sumCongr (Equiv.refl (Fin N)) (unitSumFinEquiv k))).trans finSumFinEquiv
    let e_rows : ((Fin N ⊕ Unit) ⊕ Fin k) ≃ Fin (N + (k + 1)) :=
      ((Equiv.sumAssoc (Fin N) Unit (Fin k)).trans
        (Equiv.sumCongr Fin.revPerm (unitSumFinEquiv k))).trans finSumFinEquiv
    let H_rev : Matrix (Fin (N + (k + 1))) (Fin (N + (k + 1))) (𝓞 K) :=
      Matrix.reindex e_rows e_cols (reverseBasis R M (fun r i => ((U r i).val : 𝓞 K)) x_row)
    have hH_main (j' l : Fin N) :
        H_rev (finSumFinEquiv (.inl j'.rev)) (finSumFinEquiv (.inl l)) = (R * M) j' l := by
      simp only [H_rev, e_rows, e_cols, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
        Sum.map_inl, Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_rev, Equiv.refl_symm,
        Equiv.refl_apply, Equiv.sumAssoc_symm_apply_inl]
      exact reverseBasis_main R M (fun r i => ((U r i).val : 𝓞 K)) x_row j' l
    have hH_U (j' : Fin N) (r : Fin (k + 1)) :
        H_rev (finSumFinEquiv (.inl j'.rev)) (finSumFinEquiv (.inr r)) = (U r j').val := by
      simp only [H_rev, e_rows, e_cols, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.map_inr, Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_rev]
      refine Fin.cases ?_ (fun r' => ?_) r
      · simp only [unitSumFinEquiv_symm_zero, Equiv.sumAssoc_symm_apply_inr_inl]
        exact reverseBasis_first R M (fun r i => ((U r i).val : 𝓞 K)) x_row j'
      · simp only [unitSumFinEquiv_symm_succ, Equiv.sumAssoc_symm_apply_inr_inr]
        exact reverseBasis_remaining R M (fun r i => ((U r i).val : 𝓞 K)) x_row j' r'
    -- Pointwise embedding bound:
    have hpt (ρ : K →+* ℂ) :
        |Real.log (gsDist (H_rev.map fun x => ρ (x : K)) S_ext (finSumFinEquiv (.inl j.rev))) -
          (Real.log (gsDist (M.map fun x => ρ (x : K)) S j) + Real.log ((Q_pr j).val : ℝ))| ≤
        10 * Real.sqrt N * ε_gs := by
      let M_ρ : Matrix (Fin N) (Fin N) ℂ := M.map fun x => ρ (x : K)
      let H_ρ : Matrix (Fin (N + (k + 1))) (Fin (N + (k + 1))) ℂ := H_rev.map fun x => ρ (x : K)
      have hgs_pos (i : Fin N) : 0 < gsDist M_ρ S i := by
        have h1 := (hgs_bounds ρ i).1
        have hC_pos : 0 < C_gs := by positivity
        unfold gsDist; nlinarith
      -- Orthonormal target vectors `u i` (normalized `gsVec M_ρ S i.rev` padded by 0) and scaled rows `w i`!
      let u_vec (i : Fin N) : EuclideanSpace ℂ (Fin (N + (k + 1))) :=
        WithLp.toLp 2 fun idx =>
          match finSumFinEquiv.symm idx with
          | .inl l => ((gsDist M_ρ S i.rev : ℂ)⁻¹) * gsVec M_ρ S i.rev l
          | .inr _ => 0
      let sc (i : Fin N) : ℝ := ((Q_pr i.rev).val : ℝ) * gsDist M_ρ S i.rev
      have hsc_pos (i : Fin N) : 0 < sc i :=
        mul_pos (Nat.cast_pos.mpr (Q_pr i.rev).property.pos) (hgs_pos i.rev)
      let w_vec (i : Fin N) : EuclideanSpace ℂ (Fin (N + (k + 1))) :=
        ((sc i : ℂ)⁻¹) • scaledRow H_ρ S_ext (finSumFinEquiv (.inl i))
      have hu_orth : Orthonormal ℂ u_vec := by
        rw [orthonormal_iff_ite]
        intro i₁ i₂
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, u_vec, Pi.star_apply]
        rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
        simp only [Equiv.symm_apply_apply, star_zero, mul_zero, Finset.sum_const_zero, add_zero]
        have hfac :
            ∑ l : Fin N,
              (((gsDist M_ρ S i₂.rev : ℂ)⁻¹) * gsVec M_ρ S i₂.rev l) *
                star (((gsDist M_ρ S i₁.rev : ℂ)⁻¹) * gsVec M_ρ S i₁.rev l) =
            ((gsDist M_ρ S i₁.rev : ℂ)⁻¹ * (gsDist M_ρ S i₂.rev : ℂ)⁻¹) *
              inner ℂ (gsVec M_ρ S i₁.rev) (gsVec M_ρ S i₂.rev) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [star_mul', star_inv₀, RCLike.star_def, Complex.conj_ofReal, Pi.star_apply]
          ring
        rw [hfac]
        by_cases heq : i₁ = i₂
        · subst heq
          rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K]
          change ((gsDist M_ρ S i₁.rev : ℂ)⁻¹ * (gsDist M_ρ S i₁.rev : ℂ)⁻¹) *
            ((gsDist M_ρ S i₁.rev : ℂ) ^ 2) = 1
          have hne : (gsDist M_ρ S i₁.rev : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hgs_pos i₁.rev).ne'
          field_simp [hne]
        · rw [ite_eq_right heq]
          have hne_rev : i₁.rev ≠ i₂.rev := fun h => heq (Fin.rev_injective h)
          have hin0 : inner ℂ (gsVec M_ρ S i₁.rev) (gsVec M_ρ S i₂.rev) = 0 := by
            rcases lt_or_gt_of_ne hne_rev with hlt | hgt
            · have hmem : gsVec M_ρ S i₁.rev ∈ prevRowSpan M_ρ S i₂.rev := by
                unfold gsVec
                refine Submodule.sub_mem _ (Submodule.subset_span ⟨⟨i₁.rev, hlt⟩, Set.mem_univ _, rfl⟩) ?_
                exact (Submodule.span_mono (by
                  rintro _ ⟨⟨a, ha⟩, -, rfl⟩
                  exact ⟨⟨a, ha.trans hlt⟩, Set.mem_univ _, rfl⟩))
                  (Submodule.starProjection_apply_mem _ _)
              exact (Submodule.mem_orthogonal _ _).mp
                (Submodule.sub_starProjection_mem_orthogonal (K := prevRowSpan M_ρ S i₂.rev) _) _ hmem
            · have hmem : gsVec M_ρ S i₂.rev ∈ prevRowSpan M_ρ S i₁.rev := by
                unfold gsVec
                refine Submodule.sub_mem _ (Submodule.subset_span ⟨⟨i₂.rev, hgt⟩, Set.mem_univ _, rfl⟩) ?_
                exact (Submodule.span_mono (by
                  rintro _ ⟨⟨a, ha⟩, -, rfl⟩
                  exact ⟨⟨a, ha.trans hgt⟩, Set.mem_univ _, rfl⟩))
                  (Submodule.starProjection_apply_mem _ _)
              exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp
                (Submodule.sub_starProjection_mem_orthogonal (K := prevRowSpan M_ρ S i₁.rev) _) _ hmem)
          rw [hin0, mul_zero]
      -- Bound `‖w_vec i - u_vec i‖ ≤ ε_gs`!
      have hw_close (i : Fin N) : ‖w_vec i - u_vec i‖ ≤ ε_gs := by
        let j' := i.rev
        let diff_vec : EuclideanSpace ℂ (Fin (N + (k + 1))) :=
          scaledRow H_ρ S_ext (finSumFinEquiv (.inl i)) -
            (((Q_pr j').val : ℂ) • WithLp.toLp 2 fun idx =>
              match finSumFinEquiv.symm idx with
              | .inl l => gsVec M_ρ S j' l
              | .inr _ => 0)
        have hwu : w_vec i - u_vec i = ((sc i : ℂ)⁻¹) • diff_vec := by
          ext idx
          simp only [w_vec, u_vec, diff_vec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            sc, Complex.ofReal_mul, Complex.ofReal_natCast]
          cases finSumFinEquiv.symm idx with
          | inl l =>
            have hqne : ((Q_pr i.rev).val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Q_pr i.rev).property.ne_zero
            have hgne : (gsDist M_ρ S i.rev : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hgs_pos i.rev).ne'
            dsimp only [j']
            field_simp [hqne, hgne]
          | inr r => simp
        -- Split `diff_vec` into `Fin N` part (`diff_L`) and `Fin (k + 1)` part (`diff_R`)!
        let diff_L : EuclideanSpace ℂ (Fin N) :=
          ∑ a : {a : Fin N // a < j'}, (ρ (R j' a.1 : K) - ((Q_pr j').val : ℂ) * c_gs ρ j' a) •
            scaledRow M_ρ S a.1
        have hdiff_inl (l : Fin N) : diff_vec (finSumFinEquiv (.inl l)) = diff_L l := by
          have hgs_eq : gsVec M_ρ S j' = scaledRow M_ρ S j' +
              ∑ a : {a : Fin N // a < j'}, c_gs ρ j' a • scaledRow M_ρ S a.1 := hc_spec ρ j'
          simp only [diff_vec, diff_L, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, scaledRow,
            Equiv.symm_apply_apply, H_ρ, Matrix.map_apply,
            show i = j'.rev from (Fin.rev_rev i).symm, hH_main j' l, Matrix.mul_apply,
            hgs_eq, PiLp.add_apply, Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul]
          -- Show `∑ a : Fin N, ρ (R j' a) * M_ρ a l = Q_j' * M_ρ j' l + ∑_{a < j'} ρ (R j' a) * M_ρ a l`!
          have hsum_R :
              (∑ a : Fin N, ρ (R j' a : K) * ρ (M a l : K)) =
                ((Q_pr j').val : ℂ) * ρ (M j' l : K) +
                ∑ a : {a : Fin N // a < j'}, ρ (R j' a.1 : K) * ρ (M a.1 l : K) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j'), hR_diag j']
            have hq_cast : ρ (((Q_pr j').val : 𝓞 K) : K) = ((Q_pr j').val : ℂ) := by
              change ρ (algebraMap (𝓞 K) K ((Q_pr j').val : 𝓞 K)) = _
              rw [map_natCast, map_natCast]
            rw [hq_cast]
            congr 1
            have hfilt :
                ∑ a ∈ Finset.univ.erase j', ρ (R j' a : K) * ρ (M a l : K) =
                ∑ a ∈ Finset.univ.filter (fun a : Fin N => a < j'), ρ (R j' a : K) * ρ (M a l : K) := by
              symm
              refine Finset.sum_subset (fun a ha => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ha).2.ne, Finset.mem_univ _⟩) ?_
              intro a ha hnot
              have hne : a ≠ j' := (Finset.mem_erase.mp ha).1
              have hgt : j' < a := lt_of_le_of_ne (not_lt.mp fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) hne.symm
              have hR0 : R j' a = 0 := hR_tri hgt
              rw [hR0]; simp only [map_zero, zero_mul]
            rw [hfilt]
            symm
            refine Finset.sum_nbij (fun a : {a : Fin N // a < j'} => a.1)
              (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          have hS_l : S_ext (finSumFinEquiv (.inl l)) = S l := by simp [S_ext]
          rw [hS_l]
          have hmap_sum :
              (ρ ((∑ a : Fin N, R j' a * M a l : 𝓞 K) : K)) =
                ∑ a : Fin N, ρ (R j' a : K) * ρ (M a l : K) := by
            change ρ (algebraMap (𝓞 K) K _) = _
            rw [map_sum, map_sum]
            exact Finset.sum_congr rfl fun a _ => by rw [map_mul, map_mul]
          rw [hmap_sum, hsum_R]
          simp only [M_ρ, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_add,
            Finset.sum_mul, Finset.mul_sum, sub_mul]
          rw [mul_assoc, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
        have hdiff_inr (r : Fin (k + 1)) : diff_vec (finSumFinEquiv (.inr r)) = ((U r j').val : ℂ) := by
          simp only [diff_vec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, scaledRow,
            Equiv.symm_apply_apply, H_ρ, Matrix.map_apply,
            show i = j'.rev from (Fin.rev_rev i).symm, hH_U j' r, S_ext, Complex.ofReal_one,
            mul_one, mul_zero, sub_zero, map_natCast]
        have hnorm_L : ‖diff_L‖ ≤ (N : ℝ) * C_K * B_A := by
          calc ‖diff_L‖
              ≤ ∑ a : {a : Fin N // a < j'}, ‖(ρ (R j' a.1 : K) - ((Q_pr j').val : ℂ) * c_gs ρ j' a) •
                  scaledRow M_ρ S a.1‖ := norm_sum_le _ _
            _ ≤ ∑ _a : {a : Fin N // a < j'}, C_K * B_A := by
                refine Finset.sum_le_sum fun a _ => ?_
                rw [norm_smul]
                have hR_sub : R j' a.1 = r_sub j' a := by simp [R, a.2]
                rw [hR_sub]
                exact mul_le_mul (hr_sub j' a ρ) (hrow_norm_le ρ a.1) (norm_nonneg _) (zero_le_one.trans hC_K1)
            _ = (Fintype.card {a : Fin N // a < j'} : ℝ) * (C_K * B_A) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ ≤ (N : ℝ) * (C_K * B_A) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hle : Fintype.card {a : Fin N // a < j'} ≤ N := by
                  simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun a : Fin N => a < j')
                exact_mod_cast hle
            _ = (N : ℝ) * C_K * B_A := by ring
        have hnorm_diff : ‖diff_vec‖ ≤ (N : ℝ) * C_K * B_A + Real.sqrt (k + 1) * (b₀ : ℝ) := by
          have hsq : ‖diff_vec‖ ^ 2 ≤ ‖diff_L‖ ^ 2 + ((k + 1 : ℕ) : ℝ) * (b₀ : ℝ) ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
              ← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
            have hL : ∑ l : Fin N, ‖diff_vec (finSumFinEquiv (.inl l))‖ ^ 2 = ‖diff_L‖ ^ 2 := by
              simp_rw [hdiff_inl]
              rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            have hR : ∑ r : Fin (k + 1), ‖diff_vec (finSumFinEquiv (.inr r))‖ ^ 2 ≤
                ((k + 1 : ℕ) : ℝ) * (b₀ : ℝ) ^ 2 := by
              calc ∑ r : Fin (k + 1), ‖diff_vec (finSumFinEquiv (.inr r))‖ ^ 2
                  ≤ ∑ _r : Fin (k + 1), (b₀ : ℝ) ^ 2 := by
                    refine Finset.sum_le_sum fun r _ => ?_
                    rw [hdiff_inr r, Complex.norm_natCast]
                    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (U r j').isLt.le) 2
                _ = ((k + 1 : ℕ) : ℝ) * (b₀ : ℝ) ^ 2 := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            linarith
          have hsq2 : ‖diff_vec‖ ^ 2 ≤ ((N : ℝ) * C_K * B_A + Real.sqrt (k + 1) * (b₀ : ℝ)) ^ 2 := by
            have h1 : ‖diff_L‖ ^ 2 ≤ ((N : ℝ) * C_K * B_A) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm_L 2
            have h2 : ((k + 1 : ℕ) : ℝ) * (b₀ : ℝ) ^ 2 = (Real.sqrt (k + 1) * (b₀ : ℝ)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
            nlinarith [mul_nonneg (show 0 ≤ (N : ℝ) * C_K * B_A by positivity)
              (show 0 ≤ Real.sqrt (k + 1) * (b₀ : ℝ) by positivity)]
          nlinarith [norm_nonneg diff_vec,
            show 0 ≤ (N : ℝ) * C_K * B_A + Real.sqrt (k + 1) * (b₀ : ℝ) by positivity]
        rw [hwu, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hsc_pos i)]
        have hsc_inv : (sc i)⁻¹ ≤ C_gs / Q_lo := by
          have h1 : Q_lo / C_gs ≤ sc i := by
            have hgs1 := (hgs_bounds ρ j').1
            have hQ1 := (hQ_bd j').1
            have hC_pos : 0 < C_gs := by positivity
            rw [div_le_iff₀ hC_pos]
            dsimp only [sc, gsDist]
            nlinarith
          rw [inv_le_iff_one_le_mul₀ (hsc_pos i)]
          have hC_pos : 0 < C_gs := by positivity
          calc (1 : ℝ) = (C_gs / Q_lo) * (Q_lo / C_gs) := by field_simp [hC_pos.ne', (zero_lt_one.trans_le hQ_lo).ne']
            _ ≤ (C_gs / Q_lo) * sc i := mul_le_mul_of_nonneg_left h1 (by positivity)
        calc (sc i)⁻¹ * ‖diff_vec‖
            ≤ (C_gs / Q_lo) * ((N : ℝ) * C_K * B_A + Real.sqrt (k + 1) * (b₀ : ℝ)) :=
              mul_le_mul hsc_inv hnorm_diff (norm_nonneg _) (by positivity)
          _ = ε_gs := by dsimp only [ε_gs]; ring
      -- Relate `gsDist H_ρ S_ext (inl j.rev)` to `sc j.rev * ‖w_vec j.rev - proj_{prev} (w_vec j.rev)‖`!
      let c_sc : Fin (N + (k + 1)) → ℝ := fun idx =>
        match finSumFinEquiv.symm idx with
        | .inl i => (sc i)⁻¹
        | .inr _ => 1
      have hc_sc_pos (idx : Fin (N + (k + 1))) : 0 < c_sc idx := by
        dsimp only [c_sc]; cases finSumFinEquiv.symm idx with
        | inl i => exact inv_pos.mpr (hsc_pos i)
        | inr _ => exact zero_lt_one
      have hscale := gsDist_row_scale H_ρ S_ext c_sc hc_sc_pos (finSumFinEquiv (.inl j.rev))
      let H_sc : Matrix (Fin (N + (k + 1))) (Fin (N + (k + 1))) ℂ :=
        Matrix.of fun idx l => (c_sc idx : ℂ) * H_ρ idx l
      have hprev_eq :
          prevRowSpan H_sc S_ext (finSumFinEquiv (.inl j.rev)) =
          Submodule.span ℂ (Set.range fun i : {i : Fin N // i < j.rev} => w_vec i.1) := by
        apply le_antisymm
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨⟨idx, hidx⟩, -, rfl⟩
          have hlt : idx.val < j.rev.val := hidx
          let i : Fin N := ⟨idx.val, hlt.trans j.rev.isLt⟩
          have hidx_eq : idx = finSumFinEquiv (.inl i) := Fin.ext rfl
          have hrow_eq : scaledRow H_sc S_ext idx = w_vec i := by
            rw [hidx_eq]
            ext m
            simp [H_sc, scaledRow, w_vec, c_sc, mul_assoc]
          dsimp only
          rw [hrow_eq]
          exact Submodule.subset_span ⟨⟨i, hlt⟩, rfl⟩
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨⟨i, hi⟩, rfl⟩
          have hlt : finSumFinEquiv (m := N) (n := k + 1) (.inl i) <
              finSumFinEquiv (m := N) (n := k + 1) (.inl j.rev) := hi
          have hrow_eq : w_vec i = scaledRow H_sc S_ext (finSumFinEquiv (.inl i)) := by
            ext m
            simp [H_sc, scaledRow, w_vec, c_sc, mul_assoc]
          dsimp only
          rw [hrow_eq]
          exact Submodule.subset_span ⟨⟨finSumFinEquiv (.inl i), hlt⟩, Set.mem_univ _, rfl⟩
      have hrow_jrev : scaledRow H_sc S_ext (finSumFinEquiv (.inl j.rev)) = w_vec j.rev := by
        ext m; simp [H_sc, scaledRow, w_vec, c_sc, mul_assoc]
      have hgs_eq :
          gsDist H_ρ S_ext (finSumFinEquiv (.inl j.rev)) =
            sc j.rev * ‖w_vec j.rev -
              (Submodule.span ℂ (Set.range fun i : {i : Fin N // i < j.rev} => w_vec i.1)).starProjection
                (w_vec j.rev)‖ := by
        have hc_j : c_sc (finSumFinEquiv (.inl j.rev)) = (sc j.rev)⁻¹ := by simp [c_sc]
        have hgs_sc : gsDist H_sc S_ext (finSumFinEquiv (.inl j.rev)) =
            ‖w_vec j.rev -
              (Submodule.span ℂ (Set.range fun i : {i : Fin N // i < j.rev} => w_vec i.1)).starProjection
                (w_vec j.rev)‖ := by
          unfold gsDist gsVec
          congr 1
          rw [hrow_jrev]
          congr 1
          have hproj : ∀ (U₁ U₂ : Submodule ℂ (EuclideanSpace ℂ (Fin (N + (k + 1)))))
              [U₁.HasOrthogonalProjection] [U₂.HasOrthogonalProjection],
              U₁ = U₂ → U₁.starProjection (w_vec j.rev) = U₂.starProjection (w_vec j.rev) := by
            intro U₁ U₂ _ _ hU
            subst hU
            rfl
          exact hproj _ _ hprev_eq
        change gsDist H_sc S_ext (finSumFinEquiv (.inl j.rev)) = _ at hscale
        rw [hc_j, hgs_sc] at hscale
        calc gsDist H_ρ S_ext (finSumFinEquiv (.inl j.rev))
            = sc j.rev * ((sc j.rev)⁻¹ * gsDist H_ρ S_ext (finSumFinEquiv (.inl j.rev))) := by
              rw [mul_inv_cancel_left₀ (hsc_pos j.rev).ne']
          _ = sc j.rev * _ := by rw [← hscale]
      -- Apply `gsDist_near_orthonormal` + `abs_log_le_two_mul_of_abs_sub_one`!
      have hnear := gsDist_near_orthonormal hN_pos u_vec w_vec hu_orth
        (by dsimp only [ε_gs]; positivity) hw_close (by linarith) j.rev
      have hres_pos : 0 < ‖w_vec j.rev -
          (Submodule.span ℂ (Set.range fun i : {i : Fin N // i < j.rev} => w_vec i.1)).starProjection
            (w_vec j.rev)‖ := by
        have hlo := (abs_le.mp hnear).1; linarith
      have hlog_eq :
          Real.log (gsDist H_ρ S_ext (finSumFinEquiv (.inl j.rev))) -
            (Real.log (gsDist M_ρ S j) + Real.log ((Q_pr j).val : ℝ)) =
          Real.log ‖w_vec j.rev -
            (Submodule.span ℂ (Set.range fun i : {i : Fin N // i < j.rev} => w_vec i.1)).starProjection
              (w_vec j.rev)‖ := by
        rw [hgs_eq, Real.log_mul (hsc_pos j.rev).ne' hres_pos.ne']
        have hsc_j : sc j.rev = ((Q_pr j).val : ℝ) * gsDist M_ρ S j := by simp [sc]
        rw [hsc_j, Real.log_mul (Nat.cast_ne_zero.mpr (Q_pr j).property.ne_zero) (hgs_pos j).ne']
        ring
      rw [hlog_eq]
      have hlog_bd := abs_log_le_two_mul_of_abs_sub_one hsmall hnear
      linarith
    -- Sum `hpt ρ` over all `e` embeddings `ρ : K →+* ℂ`!
    have hsum_eq :
        gammaJ H_rev S_ext (finSumFinEquiv (.inl j.rev)) -
          (gammaJ M S j + (e : ℝ) * Real.log ((Q_pr j).val : ℝ)) =
        ∑ ρ : K →+* ℂ,
          (Real.log (gsDist (H_rev.map fun x => ρ (x : K)) S_ext (finSumFinEquiv (.inl j.rev))) -
            (Real.log (gsDist (M.map fun x => ρ (x : K)) S j) + Real.log ((Q_pr j).val : ℝ))) := by
      unfold gammaJ
      dsimp only [e]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Embeddings.card, nsmul_eq_mul]
    rw [hsum_eq]
    calc |∑ ρ : K →+* ℂ, _|
        ≤ ∑ ρ : K →+* ℂ, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ρ : K →+* ℂ, (10 * Real.sqrt N * ε_gs) := Finset.sum_le_sum fun ρ _ => hpt ρ
      _ = 10 * (e : ℝ) * Real.sqrt N * ε_gs := by
          rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul]; dsimp only [e]; ring


private lemma fullSelAlphabet_sym_inl {k N k_x : ℕ} (𝒜_D : TensorAlphabet k)
    (ord_D : Fin N ≃ 𝒜_D.Letter) (x : Fin N) :
    (fullSelAlphabet 𝒜_D ord_D k_x).sym
      ((Equiv.refl (Fin (N + (k_x + 1))) :
        Fin (N + (k_x + 1)) ≃ (fullSelAlphabet 𝒜_D ord_D k_x).Letter)
        (finSumFinEquiv (.inl x))) = 𝒜_D.sym (ord_D x) := by
  change (match finSumFinEquiv.symm (finSumFinEquiv (m := N) (n := k_x + 1) (.inl x)) with
    | .inl i => 𝒜_D.sym (ord_D i) | .inr _ => 0) = 𝒜_D.sym (ord_D x)
  rw [Equiv.symm_apply_apply]

private lemma fullSelAlphabet_sym_inr {k N k_x : ℕ} (𝒜_D : TensorAlphabet k)
    (ord_D : Fin N ≃ 𝒜_D.Letter) (r : Fin (k_x + 1)) :
    (fullSelAlphabet 𝒜_D ord_D k_x).sym
      ((Equiv.refl (Fin (N + (k_x + 1))) :
        Fin (N + (k_x + 1)) ≃ (fullSelAlphabet 𝒜_D ord_D k_x).Letter)
        (finSumFinEquiv (.inr r))) = 0 := by
  change (match finSumFinEquiv.symm (finSumFinEquiv (m := N) (n := k_x + 1) (.inr r)) with
    | .inl i => 𝒜_D.sym (ord_D i) | .inr _ => 0) = 0
  rw [Equiv.symm_apply_apply]

private lemma fullSelAlphabet_isRes_inl {k N k_x : ℕ} (𝒜_D : TensorAlphabet k)
    (ord_D : Fin N ≃ 𝒜_D.Letter) (x : Fin N) :
    (fullSelAlphabet 𝒜_D ord_D k_x).isRes
      ((Equiv.refl (Fin (N + (k_x + 1))) :
        Fin (N + (k_x + 1)) ≃ (fullSelAlphabet 𝒜_D ord_D k_x).Letter)
        (finSumFinEquiv (.inl x))) = 𝒜_D.isRes (ord_D x) := by
  change (match finSumFinEquiv.symm (finSumFinEquiv (m := N) (n := k_x + 1) (.inl x)) with
    | .inl i => 𝒜_D.isRes (ord_D i) | .inr _ => false) = 𝒜_D.isRes (ord_D x)
  rw [Equiv.symm_apply_apply]

private lemma fullSelAlphabet_factorScale {ι_s : Type*} [Fintype ι_s] {tree : GateTree}
    {k N k_x : ℕ} (slots : ι_s → MarkingSlot K tree k)
    (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter) (D₀ : ℝ) :
    factorScale slots (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _) true D₀ =
    fun idx => match finSumFinEquiv.symm idx with
      | .inl l => factorScale slots 𝒜_D ord_D true D₀ l
      | .inr _ => 1 := by
  have hfn (r₁ r₂ : Bool) (s₁ s₂ : Fin (k + 1)) (hr : r₁ = r₂) (hs : s₁ = s₂) :
      (if r₁ = true then Real.exp (-D₀)
        else if true = true ∧ 0 < s₁.val then
          Real.exp ((if h : 0 < s₁.val then rowWeight slots ⟨s₁.val - 1, by omega⟩ else 0) /
            (Module.finrank ℚ K : ℝ))
        else 1) =
      (if r₂ = true then Real.exp (-D₀)
        else if true = true ∧ 0 < s₂.val then
          Real.exp ((if h : 0 < s₂.val then rowWeight slots ⟨s₂.val - 1, by omega⟩ else 0) /
            (Module.finrank ℚ K : ℝ))
        else 1) := by subst hr; subst hs; rfl
  funext idx
  rcases h : finSumFinEquiv.symm idx with l | r
  · have hidx : idx = finSumFinEquiv (.inl l) := (Equiv.symm_apply_eq finSumFinEquiv).mp h
    subst hidx
    unfold factorScale letterPatternLen
    exact hfn _ _ _ _ (fullSelAlphabet_isRes_inl 𝒜_D ord_D l) (fullSelAlphabet_sym_inl 𝒜_D ord_D l)
  · have hidx : idx = finSumFinEquiv (.inr r) := (Equiv.symm_apply_eq finSumFinEquiv).mp h
    subst hidx
    unfold factorScale letterPatternLen
    have his : (fullSelAlphabet 𝒜_D ord_D k_x).isRes
        ((Equiv.refl (Fin (N + (k_x + 1))) :
          Fin (N + (k_x + 1)) ≃ (fullSelAlphabet 𝒜_D ord_D k_x).Letter)
          (finSumFinEquiv (.inr r))) = false := by
      change (match finSumFinEquiv.symm (finSumFinEquiv (m := N) (n := k_x + 1) (.inr r)) with
        | .inl i => 𝒜_D.isRes (ord_D i) | .inr _ => false) = false
      rw [Equiv.symm_apply_apply]
    exact (hfn _ false _ 0 his (fullSelAlphabet_sym_inr 𝒜_D ord_D r)).trans (by simp)

set_option maxHeartbeats 600000 in
/-- **Single-candidate reverse-basis + matching assembly (`candMatchData_of_reverse`)**:
from the field-uniform `lem_C6_reverse_uniform` constant `C_K`, `jet_layer_matching_bounded`,
`res_place_matching_lifted`, and `reverse_factorPivotCount_zero`, constructs a complete
`CandMatchData` together with `hU_rk`, uniform entry bounds `B_H_raw` and `B_V`, exact jet/residue
depth gains, reverse Gram-Schmidt approximation, and zero reverse pivot counts. -/
theorem candMatchData_of_reverse [IsGalois ℚ K]
    {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k N k_x p_b : ℕ} (hN_pos : 0 < N)
    (slots : ι_s → MarkingSlot K tree k)
    (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter)
    (e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N)
    (hkeep_blank : ∀ j : Fin p_b, 𝒜_D.sym (ord_D (e_xd (.inr j))) = 0)
    (M_c : Matrix (Fin N) (Fin N) (𝓞 K)) (hdet_c : IsUnit M_c.det)
    {C_K B_M S_min S_max D₀ Q_lo : ℝ} (hC_K1 : 1 ≤ C_K) (hB_M : 1 ≤ B_M)
    (hM_bd : ∀ (ρ : K →+* ℂ) i j, ‖ρ (M_c i j : K)‖ ≤ B_M)
    (hS_min : 0 < S_min) (hS_max1 : 1 ≤ S_max)
    (hS_bd : ∀ j : Fin N,
      S_min ≤ factorScale slots 𝒜_D ord_D true D₀ j ∧
      factorScale slots 𝒜_D ord_D true D₀ j ≤ S_max)
    (Q_pr : Fin N → Nat.Primes) (hQ_inj : Function.Injective Q_pr)
    (hQ_split : ∀ j, IsSplitUnramified K (Q_pr j))
    (hQ_lo : 1 ≤ Q_lo)
    (hQ_bd : ∀ j, Q_lo ≤ ((Q_pr j).val : ℝ) ∧ ((Q_pr j).val : ℝ) ≤ 2 * Q_lo)
    (hQ_large : ∀ j, Module.finrank ℚ K * N + 1 ≤ (Q_pr j).val)
    (hrev :
      ∀ {n p k' : ℕ}
        (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (𝓞 K)), IsUnit M →
        ∀ {B_M' S_min' S_max' : ℝ}, 1 ≤ B_M' →
        (∀ (ρ : K →+* ℂ) i j, ‖ρ (M i j : K)‖ ≤ B_M') →
        ∀ (S : Fin (n + 1) → ℝ),
        0 < S_min' → 1 ≤ S_max' →
        (∀ j, S_min' ≤ S j ∧ S j ≤ S_max') →
        ∀ (keep : Fin p → Fin (n + 1)) (drop : Fin k' → Fin (n + 1)),
        (∀ j, (∃ i, keep i = j) ∨ ∃ i, drop i = j) →
        ∀ (Q_pr' : Fin (n + 1) → Nat.Primes),
        Function.Injective Q_pr' →
        (∀ j, IsSplitUnramified K (Q_pr' j)) →
        ∀ {Q_lo' : ℝ}, 1 ≤ Q_lo' →
        (∀ j, Q_lo' ≤ ((Q_pr' j).val : ℝ) ∧ ((Q_pr' j).val : ℝ) ≤ 2 * Q_lo') →
        (∀ j, Module.finrank ℚ K * (n + 1) + 1 ≤ (Q_pr' j).val) →
        let N' := n + 1
        let e := Module.finrank ℚ K
        let b₀ := e * N' + 1
        let D_max : ℝ := (N'.factorial : ℝ) * B_M' ^ N'
        let C_gs : ℝ := Real.sqrt N' * S_min'⁻¹ * D_max ^ e
        let B_A : ℝ := Real.sqrt N' * B_M' * S_max'
        let ε_gs : ℝ := C_gs * (N' * C_K * B_A + Real.sqrt (k' + 1) * (b₀ : ℝ)) / Q_lo'
        let B_R : ℝ := 2 * Q_lo' * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)
        let B_bord : ℝ := max B_R ((2 * Q_lo') ^ N')
        let B_H_raw : ℝ := (C_K * B_bord + (1 + ((N' + 1).factorial : ℝ) * (C_K * B_bord) ^ (N' + 1))) *
            D_max ^ (e - 1) * ((N' : ℝ) * B_M' + 1) + B_R * (N' : ℝ) * B_M' + (b₀ : ℝ) + 1
        ∃ (R : Matrix (Fin N') (Fin N') (𝓞 K))
          (U : Fin (k' + 1) → Fin N' → Fin b₀)
          (x_row : Fin N' ⊕ Unit → 𝓞 K),
          R.IsLowerTriangular ∧
          (∀ j, R j j = (Q_pr' j).val) ∧
          (∀ (ρ : K →+* ℂ) i j, ‖ρ (R i j : K)‖ ≤ B_R) ∧
          (∀ (j : Fin N') (v : FinPlace K), v ∈ pPlaces K (Q_pr' j).val →
            Submodule.span (𝓞 K ⧸ v.asIdeal)
              (Set.range fun i => ((R * M).map (Ideal.Quotient.mk v.asIdeal)).col (keep i)) ⊔
            Submodule.span (𝓞 K ⧸ v.asIdeal)
              (Set.range fun r i => ((U r i).val : 𝓞 K ⧸ v.asIdeal)) = ⊤) ∧
          (∀ (j : Fin N') (v : FinPlace K), v ∈ pPlaces K (Q_pr' j).val →
            ResidueSpans R (fun i => (U 0 i).val) v.asIdeal) ∧
          let e_cols : ((Fin N' ⊕ Unit) ⊕ Fin k') ≃ Fin (N' + (k' + 1)) :=
            ((Equiv.sumAssoc (Fin N') Unit (Fin k')).trans
              (Equiv.sumCongr (Equiv.refl (Fin N')) (unitSumFinEquiv k'))).trans finSumFinEquiv
          let e_rows : ((Fin N' ⊕ Unit) ⊕ Fin k') ≃ Fin (N' + (k' + 1)) :=
            ((Equiv.sumAssoc (Fin N') Unit (Fin k')).trans
              (Equiv.sumCongr Fin.revPerm (unitSumFinEquiv k'))).trans finSumFinEquiv
          let H_rev : Matrix (Fin (N' + (k' + 1))) (Fin (N' + (k' + 1))) (𝓞 K) :=
            Matrix.reindex e_rows e_cols (reverseBasis R M (fun r i => (U r i).val) x_row)
          IsUnit H_rev.det ∧
          (∀ (j : Fin N') (l : Fin N'),
            H_rev (finSumFinEquiv (.inl j.rev)) (finSumFinEquiv (.inl l)) = (R * M) j l) ∧
          (∀ (j : Fin N') (r : Fin (k' + 1)),
            H_rev (finSumFinEquiv (.inl j.rev)) (finSumFinEquiv (.inr r)) = (U r j).val) ∧
          (∀ (ρ : K →+* ℂ) a b, ‖ρ (H_rev a b : K)‖ ≤ B_H_raw) ∧
          (5 * Real.sqrt N' * ε_gs ≤ 1 / 2 →
            let S_ext : Fin (N' + (k' + 1)) → ℝ := fun idx =>
              match finSumFinEquiv.symm idx with
              | .inl l => S l
              | .inr _ => 1
            ∀ j : Fin N',
              |gammaJ H_rev S_ext (finSumFinEquiv (.inl j.rev)) -
                (gammaJ M S j + (e : ℝ) * Real.log ((Q_pr' j).val : ℝ))| ≤
              10 * (e : ℝ) * Real.sqrt N' * ε_gs))
    (h : Fin N → ℝ) (H : ℝ) (hseq : Antitone h) (hlo : ∀ i, 0 ≤ h i) (hhi : ∀ i, h i ≤ H) :
    let e := Module.finrank ℚ K
    let b₀ := e * N + 1
    let D_max : ℝ := (N.factorial : ℝ) * B_M ^ N
    let C_gs : ℝ := Real.sqrt N * S_min⁻¹ * D_max ^ e
    let B_A : ℝ := Real.sqrt N * B_M * S_max
    let ε_gs : ℝ := C_gs * ((N : ℝ) * C_K * B_A + Real.sqrt (k_x + 1) * (b₀ : ℝ)) / Q_lo
    let B_R : ℝ := 2 * Q_lo * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)
    let B_bord : ℝ := max B_R ((2 * Q_lo) ^ N)
    let B_H_raw : ℝ := (C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (C_K * B_bord) ^ (N + 1))) *
        D_max ^ (e - 1) * ((N : ℝ) * B_M + 1) + B_R * (N : ℝ) * B_M + (b₀ : ℝ) + 1
    let B_RM : ℝ := B_R * (N : ℝ) * B_M
    let B_adj : ℝ := (N.factorial : ℝ) * B_RM ^ N
    let B_v : ℝ := (2 * (N : ℝ)) * ((N : ℝ) * (N.factorial : ℝ) * B_adj ^ (N + 1)) * B_adj
    let B_V : ℝ := (N : ℝ) * B_v * (B_RM + (b₀ : ℝ))
    ∃ cd : CandMatchData slots 𝒜_D ord_D e_xd h H,
      cd.M_c = M_c ∧
      cd.Q_pr = Q_pr ∧
      (∀ (ρ : K →+* ℂ) a b, ‖ρ (cd.H_rev a b : K)‖ ≤ B_H_raw) ∧
      (∀ (j₀ : Fin N) (v : FinPlace K), v ∈ pPlaces K (Q_pr j₀).val →
        Submodule.span (OAI.NumberTheory.Beal.Width.Res v)
          (Set.range fun u_col : Fin (p_b + (k_x + 1)) =>
            ((reverseUMatrix e_xd cd.R_c cd.M_c cd.U_c).map
              (OAI.NumberTheory.Beal.Width.Res.red v)).col u_col) = ⊤) ∧
      1 ≤ B_V ∧
      (∀ (u : ι_s) (lay_idx : Fin tree.numLeaves) (ρ : K →+* ℂ)
        (i : Fin N) (u_col : Fin (p_b + (k_x + 1))),
        ‖ρ ((∑ j : Fin N, cd.v_int u lay_idx i j *
          reverseUMatrix e_xd cd.R_c cd.M_c cd.U_c j u_col : 𝓞 K) : K)‖ ≤ B_V) ∧
      (∀ (u : ι_s) (lay_idx : Fin tree.numLeaves),
        ∑ i : Fin N, (cd.w_jet u lay_idx i - h i) / 2 =
          (∑ j : Fin N,
            (lastPivot (factorPivotSpace (slots u) 𝒜_D ord_D true (lay_idx.val + 1) M_c) j : ℝ) *
              (H - h j)) / 2) ∧
      (∀ (j₀ : Fin N) (v : {v : FinPlace K // v ∈ pPlaces K (cd.Q_pr j₀).val}),
        ∑ i : Fin N, (cd.w_res j₀ v i - h i) / 2 = (H - h j₀) / 2) ∧
      (∀ j : Fin N,
        factorPivotCount slots (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _) true
          cd.H_rev (finSumFinEquiv (.inl j.rev)) = 0) ∧
      (5 * Real.sqrt N * ε_gs ≤ 1 / 2 →
        ∀ j : Fin N,
          |gammaJ cd.H_rev
              (factorScale slots (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _) true D₀)
              (finSumFinEquiv (.inl j.rev)) -
            (gammaJ M_c (factorScale slots 𝒜_D ord_D true D₀) j +
              (e : ℝ) * Real.log ((Q_pr j).val : ℝ))| ≤
          10 * (e : ℝ) * Real.sqrt N * ε_gs) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.sub_add_cancel hN_pos).symm⟩
  intro e b₀ D_max C_gs B_A ε_gs B_R B_bord B_H_raw B_RM B_adj B_v B_V
  let S : Fin (n + 1) → ℝ := factorScale slots 𝒜_D ord_D true D₀
  let keep : Fin p_b → Fin (n + 1) := fun l => e_xd (.inr l)
  let drop : Fin k_x → Fin (n + 1) := fun i => e_xd (.inl i)
  have hcover : ∀ j : Fin (n + 1), (∃ i, keep i = j) ∨ ∃ i, drop i = j := fun j => by
    cases hj : e_xd.symm j with
    | inl i => exact Or.inr ⟨i, by simpa [drop] using ((Equiv.symm_apply_eq e_xd).mp hj).symm⟩
    | inr l => exact Or.inl ⟨l, by simpa [keep] using ((Equiv.symm_apply_eq e_xd).mp hj).symm⟩
  have hM_unit : IsUnit M_c := (Matrix.isUnit_iff_isUnit_det M_c).mpr hdet_c
  obtain ⟨R_c, U_fin, x_row, hR_tri, hR_diag, hR_bd, hU_span, _,
      hH_det, hH_inl, hH_inr, hH_bd, hgamma⟩ :=
    hrev M_c hM_unit hB_M hM_bd S hS_min hS_max1 hS_bd keep drop hcover
      Q_pr hQ_inj hQ_split hQ_lo hQ_bd hQ_large
  let e_cols : ((Fin (n + 1) ⊕ Unit) ⊕ Fin k_x) ≃ Fin ((n + 1) + (k_x + 1)) :=
    ((Equiv.sumAssoc (Fin (n + 1)) Unit (Fin k_x)).trans
      (Equiv.sumCongr (Equiv.refl (Fin (n + 1))) (unitSumFinEquiv k_x))).trans finSumFinEquiv
  let e_rows : ((Fin (n + 1) ⊕ Unit) ⊕ Fin k_x) ≃ Fin ((n + 1) + (k_x + 1)) :=
    ((Equiv.sumAssoc (Fin (n + 1)) Unit (Fin k_x)).trans
      (Equiv.sumCongr Fin.revPerm (unitSumFinEquiv k_x))).trans finSumFinEquiv
  let H_rev : Matrix (Fin ((n + 1) + (k_x + 1))) (Fin ((n + 1) + (k_x + 1))) (𝓞 K) :=
    Matrix.reindex e_rows e_cols (reverseBasis R_c M_c (fun r i => (U_fin r i).val) x_row)
  let U_c : Fin (k_x + 1) → Fin (n + 1) → 𝓞 K := fun r j => ((U_fin r j).val : 𝓞 K)
  have hN_r : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hBR_ge1 : 1 ≤ B_R := by
    have h0 : 0 ≤ 2 * Q_lo * (C_gs * B_A + 1) := by
      have : 0 ≤ D_max := by dsimp only [D_max]; positivity
      have : 0 ≤ C_gs := by dsimp only [C_gs]; positivity
      have : 0 ≤ B_A := by dsimp only [B_A]; positivity
      positivity
    have hb0 : (0 : ℝ) ≤ (b₀ : ℝ) := Nat.cast_nonneg _
    dsimp only [B_R]
    linarith only [h0, hC_K1, hb0]
  have hBRM_ge1 : 1 ≤ B_RM := by
    dsimp only [B_RM]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hBR_ge1 hN_r) hB_M
  have hRM_bd (ρ : K →+* ℂ) (i j : Fin (n + 1)) :
      ‖ρ (((R_c * M_c) i j : 𝓞 K) : K)‖ ≤ B_RM := by
    have hsum_m : ρ (((R_c * M_c) i j : 𝓞 K) : K) =
        ∑ l : Fin (n + 1), ρ (R_c i l : K) * ρ (M_c l j : K) := by
      change ρ (algebraMap (𝓞 K) K ((R_c * M_c) i j)) = _
      rw [Matrix.mul_apply, map_sum, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, map_mul]
    rw [hsum_m]
    calc ‖∑ l : Fin (n + 1), ρ (R_c i l : K) * ρ (M_c l j : K)‖
        ≤ ∑ l : Fin (n + 1), ‖ρ (R_c i l : K)‖ * ‖ρ (M_c l j : K)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => by rw [norm_mul])
      _ ≤ ∑ _l : Fin (n + 1), B_R * B_M :=
          Finset.sum_le_sum fun l _ =>
            mul_le_mul (hR_bd ρ i l) (hM_bd ρ l j) (norm_nonneg _) (zero_le_one.trans hBR_ge1)
      _ = B_RM := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [B_RM]; ring
  have hR_diag_ne (j : Fin (n + 1)) : R_c j j ≠ 0 := by
    rw [hR_diag j]
    exact Nat.cast_ne_zero.mpr (Q_pr j).property.ne_zero
  have hjet_ex (u : ι_s) (lay_idx : Fin tree.numLeaves) :=
    jet_layer_matching_bounded (slots u) 𝒜_D ord_D (lay_idx.val + 1) M_c R_c
      hdet_c hR_tri hR_diag_ne hBRM_ge1 hRM_bd h H hseq hlo hhi
  choose v_int w_jet c_mk c_av hw_jet hv_tri hcav_jet hdecomp_jet hv_bd hgain_jet using hjet_ex
  have hres_ex (j₀ : Fin (n + 1)) (v : {v : FinPlace K // v ∈ pPlaces K (Q_pr j₀).val}) :=
    res_place_matching_lifted R_c hR_tri Q_pr hQ_inj hR_diag j₀ v.1 v.2 h H hseq hlo hhi
  choose v_res w_res v_ker v_av hw_res hv_res_tri hker_res hav_res hdecomp_res hgain_res using hres_ex
  let cd : CandMatchData slots 𝒜_D ord_D e_xd h H :=
    { M_c := M_c
      hdet_c := hdet_c
      Q_pr := Q_pr
      hQ_inj := hQ_inj
      R_c := R_c
      hR_tri := hR_tri
      hR_diag := hR_diag
      U_c := U_c
      H_rev := H_rev
      hH_det := hH_det
      hH_inl := hH_inl
      hH_inr := hH_inr
      v_int := v_int
      w_jet := w_jet
      c_mk := c_mk
      c_av := c_av
      hw_jet := hw_jet
      hv_tri := hv_tri
      hcav_jet := hcav_jet
      hdecomp_jet := hdecomp_jet
      v_res := v_res
      w_res := w_res
      v_ker := v_ker
      v_av := v_av
      hw_res := hw_res
      hv_res_tri := hv_res_tri
      hker_res := hker_res
      hav_res := hav_res
      hdecomp_res := hdecomp_res }
  have hU_rk_rev (j₀ : Fin (n + 1)) (v : FinPlace K) (hv : v ∈ pPlaces K (Q_pr j₀).val) :
      Submodule.span (OAI.NumberTheory.Beal.Width.Res v)
        (Set.range fun u_col : Fin (p_b + (k_x + 1)) =>
          ((reverseUMatrix e_xd R_c M_c U_c).map
            (OAI.NumberTheory.Beal.Width.Res.red v)).col u_col) = ⊤ := by
    have hsp := hU_span j₀ v hv
    rw [← Submodule.span_union] at hsp
    have hset_eq :
        (Set.range fun u_col : Fin (p_b + (k_x + 1)) =>
          ((reverseUMatrix e_xd R_c M_c U_c).map
            (Ideal.Quotient.mk v.asIdeal)).col u_col) =
        (Set.range fun i : Fin p_b =>
          ((R_c * M_c).map (Ideal.Quotient.mk v.asIdeal)).col (keep i)) ∪
        (Set.range fun (r : Fin (k_x + 1)) (i : Fin (n + 1)) =>
          ((U_fin r i).val : 𝓞 K ⧸ v.asIdeal)) := by
      ext col
      simp only [Set.mem_union]
      constructor
      · rintro ⟨u_col, rfl⟩
        cases hu : finSumFinEquiv.symm u_col with
        | inl l =>
          left; refine ⟨l, funext fun j => ?_⟩
          simp only [Matrix.col_apply, Matrix.map_apply, reverseUMatrix, Matrix.of_apply, hu, keep]
        | inr r =>
          right; refine ⟨r, funext fun j => ?_⟩
          simp only [Matrix.col_apply, Matrix.map_apply, reverseUMatrix, Matrix.of_apply, hu, U_c,
            map_natCast]
      · rintro (⟨l, rfl⟩ | ⟨r, rfl⟩)
        · refine ⟨finSumFinEquiv (.inl l), funext fun j => ?_⟩
          simp only [Matrix.col_apply, Matrix.map_apply, reverseUMatrix, Matrix.of_apply,
            Equiv.symm_apply_apply, keep]
        · refine ⟨finSumFinEquiv (.inr r), funext fun j => ?_⟩
          simp only [Matrix.col_apply, Matrix.map_apply, reverseUMatrix, Matrix.of_apply,
            Equiv.symm_apply_apply, U_c, map_natCast]
    show Submodule.span (𝓞 K ⧸ v.asIdeal)
      (Set.range fun u_col : Fin (p_b + (k_x + 1)) =>
        ((reverseUMatrix e_xd R_c M_c U_c).map
          (Ideal.Quotient.mk v.asIdeal)).col u_col) = ⊤
    rw [hset_eq]
    exact hsp
  have hBV_ge1 : 1 ≤ B_V := by
    have hBadj1 : 1 ≤ B_adj :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos (n + 1))
        (one_le_pow₀ hBRM_ge1)
    have hBv1 : 1 ≤ B_v := by
      have h2N : (1 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by linarith only [hN_r]
      have hmid : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) * B_adj ^ (n + 1 + 1) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hN_r (by exact_mod_cast Nat.factorial_pos (n + 1)))
          (one_le_pow₀ hBadj1)
      dsimp only [B_v]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2N hmid) hBadj1
    have hsum1 : (1 : ℝ) ≤ B_RM + (b₀ : ℝ) := by linarith only [hBRM_ge1, Nat.cast_nonneg (α := ℝ) b₀]
    dsimp only [B_V]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN_r hBv1) hsum1
  have hrevU_bd (ρ : K →+* ℂ) (j : Fin (n + 1)) (u_col : Fin (p_b + (k_x + 1))) :
      ‖ρ (reverseUMatrix e_xd R_c M_c U_c j u_col : K)‖ ≤ B_RM + (b₀ : ℝ) := by
    dsimp only [reverseUMatrix]
    rw [Matrix.of_apply]
    cases finSumFinEquiv.symm u_col with
    | inl l =>
      exact (hRM_bd ρ j (e_xd (.inr l))).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _))
    | inr r =>
      dsimp only [U_c]
      simp only [map_natCast, Complex.norm_natCast]
      have hle : ((U_fin r j).val : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast (U_fin r j).isLt.le
      linarith only [hle, hBRM_ge1]
  have hV_bd : ∀ (u : ι_s) (lay_idx : Fin tree.numLeaves) (ρ : K →+* ℂ)
      (i : Fin (n + 1)) (u_col : Fin (p_b + (k_x + 1))),
      ‖ρ ((∑ j : Fin (n + 1), v_int u lay_idx i j *
        reverseUMatrix e_xd R_c M_c U_c j u_col : 𝓞 K) : K)‖ ≤ B_V := by
    intro u lay_idx ρ i u_col
    have hmap : ρ ((∑ j : Fin (n + 1), v_int u lay_idx i j *
        reverseUMatrix e_xd R_c M_c U_c j u_col : 𝓞 K) : K) =
        ∑ j : Fin (n + 1), ρ (v_int u lay_idx i j : K) *
          ρ (reverseUMatrix e_xd R_c M_c U_c j u_col : K) := by
      change ρ (algebraMap (𝓞 K) K _) = _
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_mul]
    rw [hmap]
    have hBv_nn : 0 ≤ B_v := by
      have : 0 ≤ B_adj := by dsimp only [B_adj]; positivity
      dsimp only [B_v]; positivity
    calc ‖∑ j : Fin (n + 1), ρ (v_int u lay_idx i j : K) *
            ρ (reverseUMatrix e_xd R_c M_c U_c j u_col : K)‖
        ≤ ∑ j : Fin (n + 1), ‖ρ (v_int u lay_idx i j : K)‖ *
            ‖ρ (reverseUMatrix e_xd R_c M_c U_c j u_col : K)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_mul])
      _ ≤ ∑ _j : Fin (n + 1), B_v * (B_RM + (b₀ : ℝ)) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul (hv_bd u lay_idx ρ i j) (hrevU_bd ρ j u_col) (norm_nonneg _) hBv_nn
      _ = B_V := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [B_V]; ring
  have hpiv_zero (j : Fin (n + 1)) :
      factorPivotCount slots (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _) true
        H_rev (finSumFinEquiv (.inl j.rev)) = 0 := by
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp
      (by rw [split_prime_card_pPlaces (hQ_split j)]; exact Module.finrank_pos)
    have hsp0 :
        Submodule.span (OAI.NumberTheory.Beal.Width.Res v₀)
          (Set.range fun i : Fin p_b =>
            ((R_c * M_c).map (OAI.NumberTheory.Beal.Width.Res.red v₀)).col (keep i)) ⊔
        Submodule.span (OAI.NumberTheory.Beal.Width.Res v₀)
          (Set.range fun (r : Fin (k_x + 1)) (i : Fin (n + 1)) =>
            OAI.NumberTheory.Beal.Width.Res.red v₀ (U_c r i)) = ⊤ := by
      have hsp := hU_span j v₀ hv₀
      have hU_eq : (fun (r : Fin (k_x + 1)) (i : Fin (n + 1)) =>
          Ideal.Quotient.mk v₀.asIdeal (U_c r i)) =
          (fun (r : Fin (k_x + 1)) (i : Fin (n + 1)) => ((U_fin r i).val : 𝓞 K ⧸ v₀.asIdeal)) := by
        funext r i
        simp only [U_c, map_natCast]
      show Submodule.span (𝓞 K ⧸ v₀.asIdeal)
          (Set.range fun i : Fin p_b =>
            ((R_c * M_c).map (Ideal.Quotient.mk v₀.asIdeal)).col (keep i)) ⊔
        Submodule.span (𝓞 K ⧸ v₀.asIdeal)
          (Set.range fun (r : Fin (k_x + 1)) (i : Fin (n + 1)) =>
            Ideal.Quotient.mk v₀.asIdeal (U_c r i)) = ⊤
      rw [hU_eq]
      exact hsp
    exact reverse_factorPivotCount_zero slots (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _)
      keep (fun i => (fullSelAlphabet_sym_inl 𝒜_D ord_D (keep i)).trans (hkeep_blank i))
      (fun r => fullSelAlphabet_sym_inr 𝒜_D ord_D r)
      H_rev hH_det R_c M_c U_c hH_inl hH_inr v₀ hsp0 j
  refine ⟨cd, rfl, rfl, hH_bd, hU_rk_rev, hBV_ge1, hV_bd, hgain_jet, hgain_res, hpiv_zero, ?_⟩
  intro hsmall j
  have hgam := hgamma hsmall j
  refine le_trans (le_of_eq ?_) hgam
  congr 1; congr 1; congr 1
  rw [fullSelAlphabet_factorScale (k_x := k_x) slots 𝒜_D ord_D D₀]
  funext idx
  cases finSumFinEquiv.symm idx <;> rfl

/-- **Pure real-algebraic cancellation core for `prop:C6-bases` (`c6_polar_cancel`)**:
combines `polarize_two_flags_cold` (averaged over `l_idx : Fin L_star`) with the `𝒰`-shift,
`Y₀`-shift, midpoint-shift, reverse-flag selected upper bound, and `sum_gamma_sub_pivot`,
canceling EVERY `b_L`, `m_Z_D * e * D₀`, `gammaJ`, `J_j`, and `e * log Q_pr` term identically. -/
theorem c6_polar_cancel {J_act L_star N k_x p_b : ℕ} [NeZero J_act] [NeZero L_star]
    {e_deg D₀ H u_step A_G D_base R_G ε_gs err_sel m_Z_D m_Z_U : ℝ}
    (h : Fin N → ℝ) (hlo : ∀ j, 0 ≤ h j)
    (b_L : Fin L_star → ℝ)
    (gamma_D J_D logQ : Fin J_act → Fin N → ℝ)
    (I_D shift_Y0 rev_inc mid_inc shift_U : Fin J_act → Fin L_star → ℝ)
    (hsum_gp : ∀ c : Fin J_act,
      ∑ j : Fin N, (gamma_D c j - J_D c j) = -e_deg * D₀ * m_Z_D)
    (hpol : ∀ l_idx : Fin L_star,
      2 * (shift_U ⟨0, NeZero.pos J_act⟩ l_idx -
            u_step * (((p_b + (k_x + 1) : ℕ) : ℝ) * b_L l_idx - m_Z_U * e_deg * D₀ +
              ((p_b + (k_x + 1) : ℕ) : ℝ) * R_G)) +
        (𝔼 c : Fin J_act, ∑ j : Fin N, (H - h j) * (J_D c j + e_deg * logQ c j)) ≤
      𝔼 c : Fin J_act, (I_D c l_idx + shift_Y0 c l_idx + rev_inc c l_idx - 2 * mid_inc c l_idx))
    (hshift_U : ∀ l_idx : Fin L_star,
      |shift_U ⟨0, NeZero.pos J_act⟩ l_idx -
        u_step * (((p_b + (k_x + 1) : ℕ) : ℝ) * b_L l_idx - m_Z_U * e_deg * D₀)| ≤
      ((p_b + (k_x + 1) : ℕ) : ℝ) * (8 * A_G / D_base * u_step))
    (hshift_Y0 : ∀ c l_idx,
      |shift_Y0 c l_idx - H * (((k_x + 1 : ℕ) : ℝ) * b_L l_idx)| ≤
      ((k_x + 1 : ℕ) : ℝ) * (8 * A_G / D_base * H))
    (hshift_mid : ∀ c l_idx,
      |mid_inc c l_idx - (H / 2) * (((N + (k_x + 1) : ℕ) : ℝ) * b_L l_idx - m_Z_D * e_deg * D₀)| ≤
      ((N + (k_x + 1) : ℕ) : ℝ) * (8 * A_G / D_base * (H / 2)))
    (hrev_up : ∀ c : Fin J_act,
      (𝔼 l_idx : Fin L_star, rev_inc c l_idx) ≤
      (𝔼 l_idx : Fin L_star, ∑ j : Fin N, (H - h j) *
        (b_L l_idx + gamma_D c j + e_deg * logQ c j + 10 * e_deg * Real.sqrt N * ε_gs)) +
      ((N + (k_x + 1) : ℕ) : ℝ) * err_sel)
    (hε_gs_nn : 0 ≤ 10 * e_deg * Real.sqrt N * ε_gs) :
    let Pi_D (c : Fin J_act) (l_idx : Fin L_star) : ℝ :=
      ∑ j : Fin N, h j * (b_L l_idx + gamma_D c j - J_D c j)
    let err_pol : ℝ :=
      2 * (((p_b + (k_x + 1) : ℕ) : ℝ) * (8 * A_G / D_base * u_step + u_step * R_G)) +
        (((N + (k_x + 1) : ℕ) : ℝ) + ((k_x + 1 : ℕ) : ℝ)) * (8 * A_G / D_base * H) +
        H * (N : ℝ) * (10 * e_deg * Real.sqrt N * ε_gs) +
        ((N + (k_x + 1) : ℕ) : ℝ) * err_sel
    (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star, (Pi_D c l_idx - I_D c l_idx)) ≤ err_pol := by
  intro Pi_D err_pol
  have hpol_avg :
      (𝔼 l_idx : Fin L_star,
        2 * (shift_U ⟨0, NeZero.pos J_act⟩ l_idx -
              u_step * (((p_b + (k_x + 1) : ℕ) : ℝ) * b_L l_idx - m_Z_U * e_deg * D₀ +
                ((p_b + (k_x + 1) : ℕ) : ℝ) * R_G))) +
      (𝔼 c : Fin J_act, ∑ j : Fin N, (H - h j) * (J_D c j + e_deg * logQ c j)) ≤
      (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star, I_D c l_idx) +
      (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star, shift_Y0 c l_idx) +
      (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star, rev_inc c l_idx) -
      2 * (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star, mid_inc c l_idx) := by
    have havg := Finset.expect_le_expect (s := (Finset.univ : Finset (Fin L_star)))
      (fun l_idx _ => hpol l_idx)
    rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty] at havg
    have hrhs_eq :
        (𝔼 l_idx : Fin L_star, 𝔼 c : Fin J_act,
          (I_D c l_idx + shift_Y0 c l_idx + rev_inc c l_idx - 2 * mid_inc c l_idx)) =
        (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star, I_D c l_idx) +
        (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star, shift_Y0 c l_idx) +
        (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star, rev_inc c l_idx) -
        2 * (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star, mid_inc c l_idx) := by
      rw [Finset.expect_comm]
      simp_rw [Finset.expect_sub_distrib, Finset.expect_add_distrib, Finset.mul_expect]
    rw [← hrhs_eq]
    exact havg
  have hU_lo :
      -(2 * (((p_b + (k_x + 1) : ℕ) : ℝ) * (8 * A_G / D_base * u_step + u_step * R_G))) ≤
      𝔼 l_idx : Fin L_star,
        2 * (shift_U ⟨0, NeZero.pos J_act⟩ l_idx -
              u_step * (((p_b + (k_x + 1) : ℕ) : ℝ) * b_L l_idx - m_Z_U * e_deg * D₀ +
                ((p_b + (k_x + 1) : ℕ) : ℝ) * R_G)) := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (Fin L_star))) Finset.univ_nonempty
      (-(2 * (((p_b + (k_x + 1) : ℕ) : ℝ) * (8 * A_G / D_base * u_step + u_step * R_G))))]
    refine Finset.expect_le_expect fun l_idx _ => ?_
    have h1 := (abs_le.mp (hshift_U l_idx)).1
    linarith only [h1]
  have hY0_up (c : Fin J_act) :
      (𝔼 l_idx : Fin L_star, shift_Y0 c l_idx) ≤
      (𝔼 l_idx : Fin L_star, H * (((k_x + 1 : ℕ) : ℝ) * b_L l_idx)) +
      ((k_x + 1 : ℕ) : ℝ) * (8 * A_G / D_base * H) := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (Fin L_star))) Finset.univ_nonempty
      (((k_x + 1 : ℕ) : ℝ) * (8 * A_G / D_base * H)), ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun l_idx _ => ?_
    have h1 := (abs_le.mp (hshift_Y0 c l_idx)).2
    linarith only [h1]
  have hmid_lo (c : Fin J_act) :
      (𝔼 l_idx : Fin L_star, H * (((N + (k_x + 1) : ℕ) : ℝ) * b_L l_idx - m_Z_D * e_deg * D₀)) -
        ((N + (k_x + 1) : ℕ) : ℝ) * (8 * A_G / D_base * H) ≤
      2 * (𝔼 l_idx : Fin L_star, mid_inc c l_idx) := by
    rw [Finset.mul_expect (f := fun l_idx => mid_inc c l_idx),
      ← Finset.expect_const (s := (Finset.univ : Finset (Fin L_star))) Finset.univ_nonempty
        (((N + (k_x + 1) : ℕ) : ℝ) * (8 * A_G / D_base * H)),
      ← Finset.expect_sub_distrib]
    refine Finset.expect_le_expect fun l_idx _ => ?_
    have h1 := (abs_le.mp (hshift_mid c l_idx)).1
    linarith only [h1]
  have hrev_split (c : Fin J_act) :
      (𝔼 l_idx : Fin L_star, ∑ j : Fin N, (H - h j) *
        (b_L l_idx + gamma_D c j + e_deg * logQ c j + 10 * e_deg * Real.sqrt N * ε_gs)) ≤
      (𝔼 l_idx : Fin L_star, ∑ j : Fin N, (H - h j) *
        (b_L l_idx + gamma_D c j + e_deg * logQ c j)) +
        H * (N : ℝ) * (10 * e_deg * Real.sqrt N * ε_gs) := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (Fin L_star))) Finset.univ_nonempty
      (H * (N : ℝ) * (10 * e_deg * Real.sqrt N * ε_gs)), ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun l_idx _ => ?_
    have hterm :
        (∑ j : Fin N, (H - h j) *
          (b_L l_idx + gamma_D c j + e_deg * logQ c j + 10 * e_deg * Real.sqrt N * ε_gs)) =
        (∑ j : Fin N, (H - h j) * (b_L l_idx + gamma_D c j + e_deg * logQ c j)) +
          (∑ j : Fin N, (H - h j) * (10 * e_deg * Real.sqrt N * ε_gs)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hterm]
    refine add_le_add le_rfl ?_
    calc ∑ j : Fin N, (H - h j) * (10 * e_deg * Real.sqrt N * ε_gs)
        ≤ ∑ _j : Fin N, H * (10 * e_deg * Real.sqrt N * ε_gs) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (by linarith only [hlo j]) hε_gs_nn
      _ = H * (N : ℝ) * (10 * e_deg * Real.sqrt N * ε_gs) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hcancel_pt (c : Fin J_act) (l_idx : Fin L_star) :
      H * (((k_x + 1 : ℕ) : ℝ) * b_L l_idx) +
        (∑ j : Fin N, (H - h j) * (b_L l_idx + gamma_D c j + e_deg * logQ c j)) -
        H * (((N + (k_x + 1) : ℕ) : ℝ) * b_L l_idx - m_Z_D * e_deg * D₀) -
        (∑ j : Fin N, (H - h j) * (J_D c j + e_deg * logQ c j)) =
      - Pi_D c l_idx := by
    have hN_add : ((N + (k_x + 1) : ℕ) : ℝ) = (N : ℝ) + ((k_x + 1 : ℕ) : ℝ) := by push_cast; ring
    have hdiff :
        (∑ j : Fin N, (H - h j) * (b_L l_idx + gamma_D c j + e_deg * logQ c j)) -
        (∑ j : Fin N, (H - h j) * (J_D c j + e_deg * logQ c j)) =
        H * ((N : ℝ) * b_L l_idx + ∑ j : Fin N, (gamma_D c j - J_D c j)) - Pi_D c l_idx := by
      rw [← Finset.sum_sub_distrib]
      have h1 :
          ∑ j : Fin N, ((H - h j) * (b_L l_idx + gamma_D c j + e_deg * logQ c j) -
            (H - h j) * (J_D c j + e_deg * logQ c j)) =
          ∑ j : Fin N, (H * (b_L l_idx + (gamma_D c j - J_D c j)) -
            h j * (b_L l_idx + gamma_D c j - J_D c j)) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hgp := hsum_gp c
    rw [hN_add]
    have hrearr :
        H * (((k_x + 1 : ℕ) : ℝ) * b_L l_idx) +
          (∑ j : Fin N, (H - h j) * (b_L l_idx + gamma_D c j + e_deg * logQ c j)) -
          H * (((N : ℝ) + ((k_x + 1 : ℕ) : ℝ)) * b_L l_idx - m_Z_D * e_deg * D₀) -
          (∑ j : Fin N, (H - h j) * (J_D c j + e_deg * logQ c j)) =
        H * (((k_x + 1 : ℕ) : ℝ) * b_L l_idx) +
          ((∑ j : Fin N, (H - h j) * (b_L l_idx + gamma_D c j + e_deg * logQ c j)) -
           (∑ j : Fin N, (H - h j) * (J_D c j + e_deg * logQ c j))) -
          H * (((N : ℝ) + ((k_x + 1 : ℕ) : ℝ)) * b_L l_idx - m_Z_D * e_deg * D₀) := by ring
    rw [hrearr, hdiff, hgp]
    ring
  have hY0_avg :
      (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star, shift_Y0 c l_idx) ≤
      (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star, H * (((k_x + 1 : ℕ) : ℝ) * b_L l_idx)) +
        ((k_x + 1 : ℕ) : ℝ) * (8 * A_G / D_base * H) := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (Fin J_act))) Finset.univ_nonempty
      (((k_x + 1 : ℕ) : ℝ) * (8 * A_G / D_base * H)), ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun c _ => hY0_up c
  have hmid_avg :
      (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star,
        H * (((N + (k_x + 1) : ℕ) : ℝ) * b_L l_idx - m_Z_D * e_deg * D₀)) -
        ((N + (k_x + 1) : ℕ) : ℝ) * (8 * A_G / D_base * H) ≤
      2 * (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star, mid_inc c l_idx) := by
    rw [Finset.mul_expect (f := fun c => 𝔼 l_idx : Fin L_star, mid_inc c l_idx),
      ← Finset.expect_const (s := (Finset.univ : Finset (Fin J_act))) Finset.univ_nonempty
        (((N + (k_x + 1) : ℕ) : ℝ) * (8 * A_G / D_base * H)),
      ← Finset.expect_sub_distrib]
    exact Finset.expect_le_expect fun c _ => hmid_lo c
  have hrev_avg :
      (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star, rev_inc c l_idx) ≤
      (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star, ∑ j : Fin N, (H - h j) *
        (b_L l_idx + gamma_D c j + e_deg * logQ c j)) +
        H * (N : ℝ) * (10 * e_deg * Real.sqrt N * ε_gs) +
        ((N + (k_x + 1) : ℕ) : ℝ) * err_sel := by
    rw [add_assoc,
      ← Finset.expect_const (s := (Finset.univ : Finset (Fin J_act))) Finset.univ_nonempty
        (H * (N : ℝ) * (10 * e_deg * Real.sqrt N * ε_gs) + ((N + (k_x + 1) : ℕ) : ℝ) * err_sel),
      ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun c _ => ?_
    have h1 := hrev_up c
    have h2 := hrev_split c
    linarith only [h1, h2]
  have hcancel_avg :
      (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star, H * (((k_x + 1 : ℕ) : ℝ) * b_L l_idx)) +
        (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star, ∑ j : Fin N, (H - h j) *
          (b_L l_idx + gamma_D c j + e_deg * logQ c j)) -
        (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star,
          H * (((N + (k_x + 1) : ℕ) : ℝ) * b_L l_idx - m_Z_D * e_deg * D₀)) -
        (𝔼 c : Fin J_act, ∑ j : Fin N, (H - h j) * (J_D c j + e_deg * logQ c j)) =
      -(𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star, Pi_D c l_idx) := by
    have hconst_J (c : Fin J_act) :
        (∑ j : Fin N, (H - h j) * (J_D c j + e_deg * logQ c j)) =
        𝔼 _l_idx : Fin L_star, (∑ j : Fin N, (H - h j) * (J_D c j + e_deg * logQ c j)) :=
      (Finset.expect_const Finset.univ_nonempty _).symm
    conv_lhs =>
      arg 2
      arg 2
      ext c
      rw [hconst_J c]
    have hexp_neg : ∀ {ι : Type} [Fintype ι] (f : ι → ℝ), -(𝔼 i : ι, f i) = 𝔼 i : ι, (-f i) := by
      intro ι _ f
      rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.sum_neg_distrib, neg_div]
    rw [← Finset.expect_add_distrib, ← Finset.expect_sub_distrib, ← Finset.expect_sub_distrib,
      hexp_neg (f := fun c : Fin J_act => 𝔼 l_idx : Fin L_star, Pi_D c l_idx)]
    refine Finset.expect_congr rfl fun c _ => ?_
    rw [← Finset.expect_add_distrib, ← Finset.expect_sub_distrib, ← Finset.expect_sub_distrib,
      hexp_neg (f := fun l_idx : Fin L_star => Pi_D c l_idx)]
    exact Finset.expect_congr rfl fun l_idx _ => hcancel_pt c l_idx
  have hgoal_eq :
      (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star, (Pi_D c l_idx - I_D c l_idx)) =
      (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star, Pi_D c l_idx) -
      (𝔼 c : Fin J_act, 𝔼 l_idx : Fin L_star, I_D c l_idx) := by
    simp_rw [Finset.expect_sub_distrib]
  rw [hgoal_eq]
  dsimp only [err_pol]
  linarith only [hpol_avg, hU_lo, hY0_avg, hmid_avg, hrev_avg, hcancel_avg]

/-- **Candidate selection & barycentric simplex uniformity (`c6_uniform_of_cand_bound`)**:
maximizes over the finite set `S_M = {M ∈ GL_N(𝓞 K) | ∀ ρ i j, ‖ρ (M i j)‖ ≤ B_M}`,
pigeonholes `c_sel : Fin J_act`, and applies `simplex_interior_uniform_of_point`. -/
theorem c6_uniform_of_cand_bound {J_act N : ℕ} [NeZero J_act]
    {B_M h_star : ℝ} (hB_M : 1 ≤ B_M) (hh_star : 0 < h_star)
    (D_cand : Fin J_act → Matrix (Fin N) (Fin N) (𝓞 K) → (Fin N → ℝ) → ℝ)
    (hconc : ∀ c M, IsUnit M.det → (∀ (ρ : K →+* ℂ) i j, ‖ρ (M i j : K)‖ ≤ B_M) →
      ∀ h₁ h₂ : Fin N → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((∀ i, h₁ i ≤ h_star) ∧ Antitone h₁ ∧ ∀ i, 0 ≤ h₁ i) →
        ((∀ i, h₂ i ≤ h_star) ∧ Antitone h₂ ∧ ∀ i, 0 ≤ h₂ i) →
        (1 - t) * D_cand c M h₁ + t * D_cand c M h₂ ≤
          D_cand c M (fun i => (1 - t) * h₁ i + t * h₂ i))
    {ε_up ε_pol : ℝ}
    (hlo : ∀ c M, IsUnit M.det → (∀ (ρ : K →+* ℂ) i j, ‖ρ (M i j : K)‖ ≤ B_M) →
      ∀ h' : Fin N → ℝ, ((∀ i, h' i ≤ h_star) ∧ Antitone h' ∧ ∀ i, 0 ≤ h' i) →
        -ε_up ≤ D_cand c M h')
    (havg_max : ∀ M_ch : Fin J_act → Matrix (Fin N) (Fin N) (𝓞 K),
      (∀ c, IsUnit (M_ch c).det ∧ ∀ (ρ : K →+* ℂ) i j, ‖ρ ((M_ch c) i j : K)‖ ≤ B_M) →
      (𝔼 c : Fin J_act, D_cand c (M_ch c)
        (fun i : Fin N => h_star * ((N - i.val : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))) ≤ ε_pol) :
    ∃ c_sel : Fin J_act,
      ∀ (M : Matrix (Fin N) (Fin N) (𝓞 K)),
        IsUnit M.det → (∀ (ρ : K →+* ℂ) i j, ‖ρ (M i j : K)‖ ≤ B_M) →
        ∀ h' : Fin N → ℝ, ((∀ i, h' i ≤ h_star) ∧ Antitone h' ∧ ∀ i, 0 ≤ h' i) →
          -ε_up ≤ D_cand c_sel M h' ∧
          D_cand c_sel M h' ≤ ((N + 1 : ℕ) : ℝ) * ε_pol + (N : ℝ) * ε_up := by
  let S_set : Set (Matrix (Fin N) (Fin N) (𝓞 K)) :=
    {M | IsUnit M ∧ ∀ (ρ : K →+* ℂ) i j, ‖ρ (M i j : K)‖ ≤ B_M}
  have hfin : S_set.Finite := finite_bounded_matrices N B_M
  let S_fin : Finset (Matrix (Fin N) (Fin N) (𝓞 K)) := hfin.toFinset
  have h1_mem : (1 : Matrix (Fin N) (Fin N) (𝓞 K)) ∈ S_fin := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨isUnit_one, fun ρ i j => ?_⟩
    rw [Matrix.one_apply]
    split_ifs
    · simp only [map_one, norm_one]; exact hB_M
    · simp only [map_zero, norm_zero]; exact zero_le_one.trans hB_M
  have hS_ne : S_fin.Nonempty := ⟨1, h1_mem⟩
  let h_int : Fin N → ℝ := fun i => h_star * ((N - i.val : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hex_max (c : Fin J_act) :
      ∃ M ∈ S_fin, ∀ M' ∈ S_fin, D_cand c M' h_int ≤ D_cand c M h_int :=
    Finset.exists_max_image S_fin (fun M => D_cand c M h_int) hS_ne
  choose M_max hM_mem hM_ge using hex_max
  have hM_spec (c : Fin J_act) :
      IsUnit (M_max c).det ∧ ∀ (ρ : K →+* ℂ) i j, ‖ρ ((M_max c) i j : K)‖ ≤ B_M := by
    have hmem := hfin.mem_toFinset.mp (hM_mem c)
    exact ⟨(Matrix.isUnit_iff_isUnit_det _).mp hmem.1, hmem.2⟩
  have havg := havg_max M_max hM_spec
  have hex_c : ∃ c_sel : Fin J_act, D_cand c_sel (M_max c_sel) h_int ≤ ε_pol := by
    by_contra hall
    push Not at hall
    have hlt : ε_pol < 𝔼 c : Fin J_act, D_cand c (M_max c) h_int := by
      rw [← Finset.expect_const (s := (Finset.univ : Finset (Fin J_act))) Finset.univ_nonempty ε_pol]
      exact Finset.expect_lt_expect (fun c _ => (hall c).le)
        ⟨⟨0, NeZero.pos J_act⟩, Finset.mem_univ _, hall ⟨0, NeZero.pos J_act⟩⟩
    linarith only [havg, hlt]
  obtain ⟨c_sel, hc_sel⟩ := hex_c
  refine ⟨c_sel, fun M hdet hbd h' hh' => ?_⟩
  have hM_in : M ∈ S_fin := hfin.mem_toFinset.mpr ⟨(Matrix.isUnit_iff_isUnit_det M).mpr hdet, hbd⟩
  have hint_M : D_cand c_sel M h_int ≤ ε_pol := (hM_ge c_sel M hM_in).trans hc_sel
  exact simplex_interior_uniform_of_point hh_star (D_cand c_sel M)
    (hconc c_sel M hdet hbd) (hlo c_sel M hdet hbd) hint_M h' hh'

/-- Splitting `tensorCost` on `polFacFull ... (fromBlocks M_D 0 0 1)` with `d_rest + (h_D ⊕ h_Y0)`
into the exact `𝒟` matrix cost plus the `Y₀` matrix cost via `matCost_sigma_decomp`. -/
lemma polFacFull_block_split [Profiles]
    {L N k_x : ℕ} {I : Sector} {tree : GateTree} {η : ℝ} {q n : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle tree η I} {H T_M T_P : ℝ}
    (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (p_sel : Fin L) (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    [Nonempty (Fin N)]
    (pkt : (∀ p : Fin L, Fin (updateSize n_p p_sel (N + (k_x + 1)) p)) →
      TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin n))
    (B_f : (∀ p : Fin L, Fin (updateSize n_p p_sel (N + (k_x + 1)) p)) →
      LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    (run : ∀ ν, TwoBand.Calibration.Period.Run (pkt ν).A δ ta H
      (TwoBand.Calibration.Period.input δ (pkt ν).R (fun p d => (p, d)) (B_f ν)))
    (P : WindowPrice.System K) (P_L : ℕ)
    (M_D : Matrix (Fin N) (Fin N) (𝓞 K))
    (d_rest : (∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)) → ℝ)
    (h_D : Fin N → ℝ) (h_Y0 : Fin (k_x + 1) → ℝ) :
    let n_full := updateSize n_p p_sel (N + (k_x + 1))
    let Word_full := ∀ p : Fin L, Fin (n_full p)
    let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
    let arr := piMarkerState pkt
    let idx := fun (ν : Word_full) p d => (ν, p, d)
    let rb : TwoBand.Calibration.Period.Original arr.R δ ta idx B_f H :=
      (family_of_runs run).choose
    let M_sel : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) (𝓞 K) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M_D 0 0 1)
    let d_all (ν : Word_full) : ℝ :=
      d_rest (polRestOf n_p p_sel ν) +
        match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with
        | .inl i => h_D i
        | .inr r => h_Y0 r
    let embed_D (w : Fin N × Rest) : Word_full :=
      insWord n_p p_sel (finSumFinEquiv (.inl w.1)) w.2
    let embed_Y0 (w : Fin (k_x + 1) × Rest) : Word_full :=
      insWord n_p p_sel (finSumFinEquiv (.inr w.1)) w.2
    let arr_D := piMarkerState (fun w => pkt (embed_D w))
    let rb_D : TwoBand.Calibration.Period.Original arr_D.R δ ta (fun w p d => (w, p, d))
        (fun w => B_f (embed_D w)) H :=
      (family_of_runs fun w => run (embed_D w)).choose
    let arr_Y0 := piMarkerState (fun w => pkt (embed_Y0 w))
    let rb_Y0 : TwoBand.Calibration.Period.Original arr_Y0.R δ ta (fun w p d => (w, p, d))
        (fun w => B_f (embed_Y0 w)) H :=
      (family_of_runs fun w => run (embed_Y0 w)).choose
    let M_D_full : Matrix (Fin N × Rest) (Fin N × Rest) (𝓞 K) :=
      Matrix.of fun w₁ w₂ => M_D w₁.1 w₂.1 * ∏ p : {p : Fin L // p ≠ p_sel}, M_fac p.1 (w₁.2 p) (w₂.2 p)
    let M_Y0_full : Matrix (Fin (k_x + 1) × Rest) (Fin (k_x + 1) × Rest) (𝓞 K) :=
      Matrix.of fun w₁ w₂ => (if w₁.1 = w₂.1 then (1 : 𝓞 K) else 0) *
        ∏ p : {p : Fin L // p ≠ p_sel}, M_fac p.1 (w₁.2 p) (w₂.2 p)
    ((N + (k_x + 1) : ℕ) : ℝ) *
        tensorCost arr idx B_f rb P T_M (polFacFull n_p p_sel M_fac M_sel) P_L T_P d_all =
      (N : ℝ) * matCost arr_D (fun w p d => (w, p, d)) (fun w => B_f (embed_D w)) rb_D
        P T_M M_D_full P_L T_P (fun w => d_rest w.2 + h_D w.1) +
      ((k_x + 1 : ℕ) : ℝ) * matCost arr_Y0 (fun w p d => (w, p, d)) (fun w => B_f (embed_Y0 w)) rb_Y0
        P T_M M_Y0_full P_L T_P (fun w => d_rest w.2 + h_Y0 w.1) := by
  intro n_full Word_full Rest arr idx rb M_sel d_all embed_D embed_Y0
    arr_D rb_D arr_Y0 rb_Y0 M_D_full M_Y0_full
  have _ : Nonempty Rest := ⟨fun p => Classical.arbitrary _⟩
  let A_bool : Bool → Type := fun b => match b with
    | true => Fin N × Rest
    | false => Fin (k_x + 1) × Rest
  let _ : ∀ b, Fintype (A_bool b) := fun b => match b with
    | true => inferInstanceAs (Fintype (Fin N × Rest))
    | false => inferInstanceAs (Fintype (Fin (k_x + 1) × Rest))
  let _ : ∀ b, Nonempty (A_bool b) := fun b => match b with
    | true => inferInstanceAs (Nonempty (Fin N × Rest))
    | false => inferInstanceAs (Nonempty (Fin (k_x + 1) × Rest))
  let e_bool : Word_full ≃ Σ b : Bool, A_bool b :=
    { toFun := fun ν =>
        match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with
        | .inl i => ⟨true, (i, polRestOf n_p p_sel ν)⟩
        | .inr r => ⟨false, (r, polRestOf n_p p_sel ν)⟩
      invFun := fun s =>
        match s with
        | ⟨true, w⟩ => embed_D w
        | ⟨false, w⟩ => embed_Y0 w
      left_inv := fun ν => by
        dsimp only
        cases hs : finSumFinEquiv.symm (polSelOf n_p p_sel ν) with
        | inl i =>
          have hsel : polSelOf n_p p_sel ν = finSumFinEquiv (.inl i) :=
            (Equiv.symm_apply_eq finSumFinEquiv).mp hs
          funext p
          by_cases hp : p = p_sel
          · subst hp
            simp only [embed_D, insWord, ↓reduceDIte]
            have h1 := congrArg (finCongr (by simp [updateSize]) :
              Fin (updateSize n_p p (N + (k_x + 1)) p) ≃ Fin (N + (k_x + 1))).symm hsel
            simpa only [polSelOf, Equiv.symm_apply_apply] using h1.symm
          · simp only [embed_D, insWord, dite_eq_right hp, polRestOf, Equiv.symm_apply_apply]
        | inr r =>
          have hsel : polSelOf n_p p_sel ν = finSumFinEquiv (.inr r) :=
            (Equiv.symm_apply_eq finSumFinEquiv).mp hs
          funext p
          by_cases hp : p = p_sel
          · subst hp
            simp only [embed_Y0, insWord, ↓reduceDIte]
            have h1 := congrArg (finCongr (by simp [updateSize]) :
              Fin (updateSize n_p p (N + (k_x + 1)) p) ≃ Fin (N + (k_x + 1))).symm hsel
            simpa only [polSelOf, Equiv.symm_apply_apply] using h1.symm
          · simp only [embed_Y0, insWord, dite_eq_right hp, polRestOf, Equiv.symm_apply_apply]
      right_inv := fun s => by
        rcases s with ⟨b, w⟩
        cases b
        · change (match finSumFinEquiv.symm (polSelOf n_p p_sel (embed_Y0 w)) with
            | .inl i => (⟨true, (i, polRestOf n_p p_sel (embed_Y0 w))⟩ : Σ b : Bool, A_bool b)
            | .inr r => ⟨false, (r, polRestOf n_p p_sel (embed_Y0 w))⟩) = ⟨false, w⟩
          have hs1 : polSelOf n_p p_sel (embed_Y0 w) = finSumFinEquiv (.inr w.1) :=
            insWord_self n_p p_sel _ _
          rw [hs1, Equiv.symm_apply_apply, polRestOf_insWord]
        · change (match finSumFinEquiv.symm (polSelOf n_p p_sel (embed_D w)) with
            | .inl i => (⟨true, (i, polRestOf n_p p_sel (embed_D w))⟩ : Σ b : Bool, A_bool b)
            | .inr r => ⟨false, (r, polRestOf n_p p_sel (embed_D w))⟩) = ⟨true, w⟩
          have hs1 : polSelOf n_p p_sel (embed_D w) = finSumFinEquiv (.inl w.1) :=
            insWord_self n_p p_sel _ _
          rw [hs1, Equiv.symm_apply_apply, polRestOf_insWord] }
  have hblock : ∀ (b₁ b₂ : Bool) (w₁ : A_bool b₁) (w₂ : A_bool b₂), b₁ ≠ b₂ →
      tensorMat (polFacFull n_p p_sel M_fac M_sel)
        (e_bool.symm ⟨b₁, w₁⟩) (e_bool.symm ⟨b₂, w₂⟩) = 0 := by
    intro b₁ b₂ w₁ w₂ hne
    unfold tensorMat
    simp only [Matrix.of_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ p_sel) ?_
    simp only [polFacFull, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm]
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · change M_sel (polSelOf n_p p_sel (embed_Y0 w₁)) (polSelOf n_p p_sel (embed_D w₂)) = 0
      rw [show polSelOf n_p p_sel (embed_Y0 w₁) = finSumFinEquiv (.inr w₁.1) from insWord_self ..,
        show polSelOf n_p p_sel (embed_D w₂) = finSumFinEquiv (.inl w₂.1) from insWord_self ..]
      simp [M_sel, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks]
    · change M_sel (polSelOf n_p p_sel (embed_D w₁)) (polSelOf n_p p_sel (embed_Y0 w₂)) = 0
      rw [show polSelOf n_p p_sel (embed_D w₁) = finSumFinEquiv (.inl w₁.1) from insWord_self ..,
        show polSelOf n_p p_sel (embed_Y0 w₂) = finSumFinEquiv (.inr w₂.1) from insWord_self ..]
      simp [M_sel, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks]
    · exact absurd rfl hne
  have hdec := matCost_sigma_decomp e_bool pkt B_f run P T_M
    (tensorMat (polFacFull n_p p_sel M_fac M_sel)) hblock P_L T_P d_all
  dsimp only at hdec
  rw [Fintype.sum_bool] at hdec
  have hcardR_pos : (0 : ℝ) < (Fintype.card Rest : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardW : (Fintype.card Word_full : ℝ) = ((N + (k_x + 1) : ℕ) : ℝ) * (Fintype.card Rest : ℝ) := by
    have hc : Fintype.card Word_full = (N + (k_x + 1)) * Fintype.card Rest := by
      rw [Fintype.card_congr e_bool, Fintype.card_sigma, Fintype.sum_bool]
      have h1 : Fintype.card (A_bool true) = N * Fintype.card Rest := by
        change Fintype.card (Fin N × Rest) = _; rw [Fintype.card_prod, Fintype.card_fin]
      have h2 : Fintype.card (A_bool false) = (k_x + 1) * Fintype.card Rest := by
        change Fintype.card (Fin (k_x + 1) × Rest) = _; rw [Fintype.card_prod, Fintype.card_fin]
      rw [h1, h2, ← Nat.add_mul]
    exact_mod_cast hc
  have hcardT : (Fintype.card (A_bool true) : ℝ) = (N : ℝ) * (Fintype.card Rest : ℝ) := by
    have hc : Fintype.card (A_bool true) = N * Fintype.card Rest := by
      change Fintype.card (Fin N × Rest) = _; rw [Fintype.card_prod, Fintype.card_fin]
    exact_mod_cast hc
  have hcardF : (Fintype.card (A_bool false) : ℝ) = ((k_x + 1 : ℕ) : ℝ) * (Fintype.card Rest : ℝ) := by
    have hc : Fintype.card (A_bool false) = (k_x + 1) * Fintype.card Rest := by
      change Fintype.card (Fin (k_x + 1) × Rest) = _; rw [Fintype.card_prod, Fintype.card_fin]
    exact_mod_cast hc
  have hM_true :
      (Matrix.of fun w₁ w₂ : A_bool true =>
        tensorMat (polFacFull n_p p_sel M_fac M_sel) (e_bool.symm ⟨true, w₁⟩) (e_bool.symm ⟨true, w₂⟩)) =
        M_D_full := by
    refine Matrix.ext fun w₁ w₂ => ?_
    change tensorMat (polFacFull n_p p_sel M_fac M_sel) (embed_D w₁) (embed_D w₂) = M_D_full w₁ w₂
    unfold tensorMat
    simp only [Matrix.of_apply, M_D_full]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p_sel)]
    congr 1
    · simp only [polFacFull, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      change M_sel (polSelOf n_p p_sel (embed_D w₁)) (polSelOf n_p p_sel (embed_D w₂)) = M_D w₁.1 w₂.1
      rw [show polSelOf n_p p_sel (embed_D w₁) = finSumFinEquiv (.inl w₁.1) from insWord_self ..,
        show polSelOf n_p p_sel (embed_D w₂) = finSumFinEquiv (.inl w₂.1) from insWord_self ..]
      simp [M_sel, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks]
    · symm
      refine Finset.prod_nbij (fun p : {p : Fin L // p ≠ p_sel} => p.1)
        (fun p _ => Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun p hp => ⟨⟨p, (Finset.mem_erase.mp hp).1⟩, Finset.mem_univ _, rfl⟩)
        (fun p _ => ?_)
      simp only [polFacFull, dite_eq_right p.2, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      change M_fac p.1 (w₁.2 p) (w₂.2 p) =
        M_fac p.1 (polRestOf n_p p_sel (embed_D w₁) p) (polRestOf n_p p_sel (embed_D w₂) p)
      rw [polRestOf_insWord, polRestOf_insWord]
  have hM_false :
      (Matrix.of fun w₁ w₂ : A_bool false =>
        tensorMat (polFacFull n_p p_sel M_fac M_sel) (e_bool.symm ⟨false, w₁⟩) (e_bool.symm ⟨false, w₂⟩)) =
        M_Y0_full := by
    refine Matrix.ext fun w₁ w₂ => ?_
    change tensorMat (polFacFull n_p p_sel M_fac M_sel) (embed_Y0 w₁) (embed_Y0 w₂) = M_Y0_full w₁ w₂
    unfold tensorMat
    simp only [Matrix.of_apply, M_Y0_full]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p_sel)]
    congr 1
    · simp only [polFacFull, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      change M_sel (polSelOf n_p p_sel (embed_Y0 w₁)) (polSelOf n_p p_sel (embed_Y0 w₂)) = _
      rw [show polSelOf n_p p_sel (embed_Y0 w₁) = finSumFinEquiv (.inr w₁.1) from insWord_self ..,
        show polSelOf n_p p_sel (embed_Y0 w₂) = finSumFinEquiv (.inr w₂.1) from insWord_self ..]
      simp [M_sel, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks, Matrix.one_apply]
    · symm
      refine Finset.prod_nbij (fun p : {p : Fin L // p ≠ p_sel} => p.1)
        (fun p _ => Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun p hp => ⟨⟨p, (Finset.mem_erase.mp hp).1⟩, Finset.mem_univ _, rfl⟩)
        (fun p _ => ?_)
      simp only [polFacFull, dite_eq_right p.2, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      change M_fac p.1 (w₁.2 p) (w₂.2 p) =
        M_fac p.1 (polRestOf n_p p_sel (embed_Y0 w₁) p) (polRestOf n_p p_sel (embed_Y0 w₂) p)
      rw [polRestOf_insWord, polRestOf_insWord]
  have hd_true : (fun w : A_bool true => d_all (e_bool.symm ⟨true, w⟩)) =
      fun w : Fin N × Rest => d_rest w.2 + h_D w.1 := by
    funext w
    change d_rest (polRestOf n_p p_sel (embed_D w)) +
      (match finSumFinEquiv.symm (polSelOf n_p p_sel (embed_D w)) with | .inl i => h_D i | .inr r => h_Y0 r) = _
    rw [polRestOf_insWord,
      show polSelOf n_p p_sel (embed_D w) = finSumFinEquiv (.inl w.1) from insWord_self ..,
      Equiv.symm_apply_apply]
  have hd_false : (fun w : A_bool false => d_all (e_bool.symm ⟨false, w⟩)) =
      fun w : Fin (k_x + 1) × Rest => d_rest w.2 + h_Y0 w.1 := by
    funext w
    change d_rest (polRestOf n_p p_sel (embed_Y0 w)) +
      (match finSumFinEquiv.symm (polSelOf n_p p_sel (embed_Y0 w)) with | .inl i => h_D i | .inr r => h_Y0 r) = _
    rw [polRestOf_insWord,
      show polSelOf n_p p_sel (embed_Y0 w) = finSumFinEquiv (.inr w.1) from insWord_self ..,
      Equiv.symm_apply_apply]
  rw [hcardW, hcardT, hcardF, hM_true, hM_false, hd_true, hd_false] at hdec
  rw [← matCost_eq_tensorCost]
  have hdec' :
      ((N + (k_x + 1) : ℕ) : ℝ) * (Fintype.card Rest : ℝ) *
        matCost arr idx B_f rb P T_M (tensorMat (polFacFull n_p p_sel M_fac M_sel)) P_L T_P d_all =
      (N : ℝ) * (Fintype.card Rest : ℝ) *
        matCost arr_D (fun w p d => (w, p, d)) (fun w => B_f (embed_D w)) rb_D
          P T_M M_D_full P_L T_P (fun w => d_rest w.2 + h_D w.1) +
      ((k_x + 1 : ℕ) : ℝ) * (Fintype.card Rest : ℝ) *
        matCost arr_Y0 (fun w p d => (w, p, d)) (fun w => B_f (embed_Y0 w)) rb_Y0
          P T_M M_Y0_full P_L T_P (fun w => d_rest w.2 + h_Y0 w.1) := hdec
  apply mul_right_cancel₀ hcardR_pos.ne'
  linarith only [hdec']

set_option maxHeartbeats 1200000 in
/-- **Proposition `prop:C6-bases` (`spectral-main.tex` §7.6 L11362–11677)**:
uniform two-sided base calibration on the selected factor `𝒟`!
Extracts a single candidate `c_sel : Fin (J - 1)` such that for **EVERY** unimodular matrix
`M_D ∈ GL_N(𝓞 K)` with `∀ ρ i j, ‖ρ (M_D i j)‖ ≤ B_M` and **EVERY** ordered depth vector
`h' ∈ Δ(h_*)` (`h_* ≥ h'_0 ≥ ... ≥ h'_{N-1} ≥ 0`):
`-ε_up ≤ 𝔼 l_idx, (Pi_D l_idx - I_D l_idx) ≤ (N + 1) * ε_pol + N * ε_up`! -/
theorem prop_C6_bases [Profiles] [IsGalois ℚ K]
    {ι_s : Type*} [Fintype ι_s] {k e L J L_star M R D : ℕ}
    [NeZero L_star]
    {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ}
    {bad : Finset ℕ} {tree : GateTree} {σ : Fin e ≃ Gal(K/ℚ)} {η : ℝ} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (U : CorrectedAssembly (patternOfSlots σ slots) k L J bad (fun a => runAut (σ a.2)) σ
      M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (he_eq : e = Module.finrank ℚ K)
    (hL_pos : 0 < L) (hJ_ge : 2 ≤ J) (hW : 0 < W)
    (hW_lt : W < Real.log ((U.Z.p none).v.resPrime.val : ℝ))
    (hdiscr : ‖(discr K : ℂ_[(U.Z.p none).v.resPrime])‖ = 1)
    (hε_tree : 2 * (tree.height : ℝ) * η ≤ ε)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (ord : ∀ p : Fin L, Fin (n_p p) ≃ (𝒜 p).Letter)
    (r₀ Δ_n : ℕ) (hΔ : Δ_n * L ≤ r₀) {g₀ : ℕ} (hg₀ : g₀ < L)
    (cand_prev : Fin L → Fin J)
    {N k_x p_b : ℕ} [Nonempty (Fin N)] [Nonempty (Fin k_x)]
    (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter) (e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N)
    (hkeep_blank : ∀ j : Fin p_b, 𝒜_D.sym (ord_D (e_xd (.inr j))) = 0)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (hdet : ∀ p, IsUnit (M_fac p).det)
    {B_fac : ℝ} (hB_fac : 1 ≤ B_fac)
    (hM_fac_bd : ∀ p i l (ρ : K →+* ℂ), ‖ρ ((M_fac p i l : 𝓞 K) : K)‖ ≤ B_fac)
    (hcramer_fac : ∀ p : Fin L,
      (((n_p p).factorial : ℝ) * B_fac ^ (n_p p)) ^ (Module.finrank ℚ K) <
        ((U.Z.p none).v.resPrime.val : ℝ))
    (hcramer_U_sel :
      (((p_b + (k_x + 1)).factorial : ℝ) * B_fac ^ (p_b + (k_x + 1))) ^ (Module.finrank ℚ K) <
        ((U.Z.p none).v.resPrime.val : ℝ))
    {C_K B_M S_min S_max Q_lo h_star : ℝ}
    (hC_K1 : 1 ≤ C_K) (hB_M : 1 ≤ B_M) (hS_min : 0 < S_min) (hS_max1 : 1 ≤ S_max)
    (hQ_lo : 1 ≤ Q_lo) (hh_star : 0 < h_star)
    (hS_bd : ∀ j : Fin N,
      let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
      S_min ≤ factorScale slots 𝒜_D ord_D true D₀ j ∧
      factorScale slots 𝒜_D ord_D true D₀ j ≤ S_max)
    (Q_pr : Fin (J - 1) → Fin N → Nat.Primes)
    (hQ_joint_inj : Function.Injective (fun cj : Fin (J - 1) × Fin N => Q_pr cj.1 cj.2))
    (hQ_split : ∀ c j, IsSplitUnramified K (Q_pr c j))
    (hQ_ne_sweep : ∀ c j, Q_pr c j ≠ (U.Z.p none).v.resPrime)
    (hQ_bd : ∀ c j, Q_lo ≤ ((Q_pr c j).val : ℝ) ∧ ((Q_pr c j).val : ℝ) ≤ 2 * Q_lo)
    (hQ_large : ∀ c j, Module.finrank ℚ K * N + 1 ≤ (Q_pr c j).val)
    (hrev :
      ∀ {n p k' : ℕ}
        (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (𝓞 K)), IsUnit M →
        ∀ {B_M' S_min' S_max' : ℝ}, 1 ≤ B_M' →
        (∀ (ρ : K →+* ℂ) i j, ‖ρ (M i j : K)‖ ≤ B_M') →
        ∀ (S : Fin (n + 1) → ℝ),
        0 < S_min' → 1 ≤ S_max' →
        (∀ j, S_min' ≤ S j ∧ S j ≤ S_max') →
        ∀ (keep : Fin p → Fin (n + 1)) (drop : Fin k' → Fin (n + 1)),
        (∀ j, (∃ i, keep i = j) ∨ ∃ i, drop i = j) →
        ∀ (Q_pr' : Fin (n + 1) → Nat.Primes),
        Function.Injective Q_pr' →
        (∀ j, IsSplitUnramified K (Q_pr' j)) →
        ∀ {Q_lo' : ℝ}, 1 ≤ Q_lo' →
        (∀ j, Q_lo' ≤ ((Q_pr' j).val : ℝ) ∧ ((Q_pr' j).val : ℝ) ≤ 2 * Q_lo') →
        (∀ j, Module.finrank ℚ K * (n + 1) + 1 ≤ (Q_pr' j).val) →
        let N' := n + 1
        let e_d := Module.finrank ℚ K
        let b₀ := e_d * N' + 1
        let D_max : ℝ := (N'.factorial : ℝ) * B_M' ^ N'
        let C_gs : ℝ := Real.sqrt N' * S_min'⁻¹ * D_max ^ e_d
        let B_A : ℝ := Real.sqrt N' * B_M' * S_max'
        let ε_gs : ℝ := C_gs * (N' * C_K * B_A + Real.sqrt (k' + 1) * (b₀ : ℝ)) / Q_lo'
        let B_R : ℝ := 2 * Q_lo' * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)
        let B_bord : ℝ := max B_R ((2 * Q_lo') ^ N')
        let B_H_raw : ℝ := (C_K * B_bord + (1 + ((N' + 1).factorial : ℝ) * (C_K * B_bord) ^ (N' + 1))) *
            D_max ^ (e_d - 1) * ((N' : ℝ) * B_M' + 1) + B_R * (N' : ℝ) * B_M' + (b₀ : ℝ) + 1
        ∃ (R : Matrix (Fin N') (Fin N') (𝓞 K))
          (U : Fin (k' + 1) → Fin N' → Fin b₀)
          (x_row : Fin N' ⊕ Unit → 𝓞 K),
          R.IsLowerTriangular ∧
          (∀ j, R j j = (Q_pr' j).val) ∧
          (∀ (ρ : K →+* ℂ) i j, ‖ρ (R i j : K)‖ ≤ B_R) ∧
          (∀ (j : Fin N') (v : FinPlace K), v ∈ pPlaces K (Q_pr' j).val →
            Submodule.span (𝓞 K ⧸ v.asIdeal)
              (Set.range fun i => ((R * M).map (Ideal.Quotient.mk v.asIdeal)).col (keep i)) ⊔
            Submodule.span (𝓞 K ⧸ v.asIdeal)
              (Set.range fun r i => ((U r i).val : 𝓞 K ⧸ v.asIdeal)) = ⊤) ∧
          (∀ (j : Fin N') (v : FinPlace K), v ∈ pPlaces K (Q_pr' j).val →
            ResidueSpans R (fun i => (U 0 i).val) v.asIdeal) ∧
          let e_cols : ((Fin N' ⊕ Unit) ⊕ Fin k') ≃ Fin (N' + (k' + 1)) :=
            ((Equiv.sumAssoc (Fin N') Unit (Fin k')).trans
              (Equiv.sumCongr (Equiv.refl (Fin N')) (unitSumFinEquiv k'))).trans finSumFinEquiv
          let e_rows : ((Fin N' ⊕ Unit) ⊕ Fin k') ≃ Fin (N' + (k' + 1)) :=
            ((Equiv.sumAssoc (Fin N') Unit (Fin k')).trans
              (Equiv.sumCongr Fin.revPerm (unitSumFinEquiv k'))).trans finSumFinEquiv
          let H_rev : Matrix (Fin (N' + (k' + 1))) (Fin (N' + (k' + 1))) (𝓞 K) :=
            Matrix.reindex e_rows e_cols (reverseBasis R M (fun r i => (U r i).val) x_row)
          IsUnit H_rev.det ∧
          (∀ (j : Fin N') (l : Fin N'),
            H_rev (finSumFinEquiv (.inl j.rev)) (finSumFinEquiv (.inl l)) = (R * M) j l) ∧
          (∀ (j : Fin N') (r : Fin (k' + 1)),
            H_rev (finSumFinEquiv (.inl j.rev)) (finSumFinEquiv (.inr r)) = (U r j).val) ∧
          (∀ (ρ : K →+* ℂ) a b, ‖ρ (H_rev a b : K)‖ ≤ B_H_raw) ∧
          (5 * Real.sqrt N' * ε_gs ≤ 1 / 2 →
            let S_ext : Fin (N' + (k' + 1)) → ℝ := fun idx =>
              match finSumFinEquiv.symm idx with
              | .inl l => S l
              | .inr _ => 1
            ∀ j : Fin N',
              |gammaJ H_rev S_ext (finSumFinEquiv (.inl j.rev)) -
                (gammaJ M S j + (e_d : ℝ) * Real.log ((Q_pr' j).val : ℝ))| ≤
              10 * (e_d : ℝ) * Real.sqrt N' * ε_gs))
    (hsmall_gs :
      let e_d := Module.finrank ℚ K
      let b₀ := e_d * N + 1
      let D_max : ℝ := (N.factorial : ℝ) * B_M ^ N
      let C_gs : ℝ := Real.sqrt N * S_min⁻¹ * D_max ^ e_d
      let B_A : ℝ := Real.sqrt N * B_M * S_max
      let ε_gs : ℝ := C_gs * ((N : ℝ) * C_K * B_A + Real.sqrt (k_x + 1) * (b₀ : ℝ)) / Q_lo
      5 * Real.sqrt N * ε_gs ≤ 1 / 2)
    (hcramer_V :
      let e_d := Module.finrank ℚ K
      let b₀ := e_d * N + 1
      let D_max : ℝ := (N.factorial : ℝ) * B_M ^ N
      let C_gs : ℝ := Real.sqrt N * S_min⁻¹ * D_max ^ e_d
      let B_A : ℝ := Real.sqrt N * B_M * S_max
      let B_R : ℝ := 2 * Q_lo * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)
      let B_RM : ℝ := B_R * (N : ℝ) * B_M
      let B_adj : ℝ := (N.factorial : ℝ) * B_RM ^ N
      let B_v : ℝ := (2 * (N : ℝ)) * ((N : ℝ) * (N.factorial : ℝ) * B_adj ^ (N + 1)) * B_adj
      let B_V : ℝ := (N : ℝ) * B_v * (B_RM + (b₀ : ℝ))
      (((p_b + (k_x + 1)).factorial : ℝ) * B_V ^ (p_b + (k_x + 1))) ^ e_d <
        ((U.Z.p none).v.resPrime.val : ℝ))
    (d_rest : (∀ p : {p : Fin L // p ≠ ⟨g₀, hg₀⟩}, Fin (n_p p.1)) → ℝ)
    (hd_nn : ∀ α, 0 ≤ d_rest α)
    (hd_rest_anti : ∀ α₁ α₂, (∀ p, α₁ p ≤ α₂ p) → d_rest α₂ ≤ d_rest α₁)
    {T_P : ℝ} (hd_H : ∀ α, d_rest α + h_star ≤ T_P)
    (hTP_H : T_P ≤ G ^ 250) (hTP_top : 3 ^ tree.height * T_P ≤ G ^ 300)
    (P_L : Fin L_star → ℕ)
    (hPL_pos : ∀ l_idx, 0 < P_L l_idx)
    (hPL_ps : ∀ l_idx, (P_L l_idx).Coprime (U.Z.p none).v.resPrime.val)
    (hPL_Q : ∀ l_idx c j, (P_L l_idx).Coprime (Q_pr c j).val)
    (run_full :
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let n_full := updateSize n_p p_sel (N + (k_x + 1))
      let 𝒜_full := updateAlph 𝒜 p_sel (fullSelAlphabet 𝒜_D ord_D k_x)
      let ord_full := updateOrd 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _)
      ∀ (c : Fin (J - 1)) (ν : ∀ p : Fin L, Fin (n_full p)),
        let cand := Function.update cand_prev (levelOf L p_sel) (candIdx c)
        let symOf : Fin L → Fin (k + 1) :=
          fun l => (𝒜_full (levelOf L l)).sym (ord_full (levelOf L l) (ν (levelOf L l)))
        let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
          (𝒜_full p).isRes (ord_full p (ν p)) = true).card
        let x_ν := finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
          (fun p => Real.log p.share) cand symOf (g₀ + 1)) (rawState a ta r_ν)
        TwoBand.Calibration.Period.Run x_ν.A a.δ ta (G ^ 250)
          (TwoBand.Calibration.Period.input a.δ x_ν.R (fun p d => (p, d)) a.S.M))
    (run_U :
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let n_U := updateSize n_p p_sel (p_b + (k_x + 1))
      let 𝒜_U := updateAlph 𝒜 p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank)
      let ord_U := updateOrd 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
      let cand_base := Function.update cand_prev (levelOf L p_sel) (candBase hJ_ge)
      ∀ ν : (∀ p : Fin L, Fin (n_U p)),
        let symOf : Fin L → Fin (k + 1) :=
          fun l => (𝒜_U (levelOf L l)).sym (ord_U (levelOf L l) (ν (levelOf L l)))
        let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
          (𝒜_U p).isRes (ord_U p (ν p)) = true).card
        let x_ν := finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
          (fun p => Real.log p.share) cand_base symOf (g₀ + 1)) (rawState a ta r_ν)
        TwoBand.Calibration.Period.Run x_ν.A a.δ ta (G ^ 250)
          (TwoBand.Calibration.Period.input a.δ x_ν.R (fun p d => (p, d)) a.S.M))
    (hrun_agree : ∀ (c : Fin (J - 1))
      (ν_U : ∀ p : Fin L, Fin (updateSize n_p ⟨g₀, hg₀⟩ (p_b + (k_x + 1)) p)),
      HEq (run_full c ((wordFullSplitEquiv n_p ⟨g₀, hg₀⟩ e_xd).symm (.inr ν_U))) (run_U ν_U))
    {R_sh : ℝ}
    (hrun_U_bd :
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let n_U := updateSize n_p p_sel (p_b + (k_x + 1))
      let 𝒜_U := updateAlph 𝒜 p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank)
      let ord_U := updateOrd 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
      ∀ (ν : ∀ p : Fin L, Fin (n_U p)) z k_q (ρ : K →+* ℂ),
        let symOf : Fin L → Fin (k + 1) :=
          fun l => (𝒜_U (levelOf L l)).sym (ord_U (levelOf L l) (ν (levelOf L l)))
        let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
          (𝒜_U p).isRes (ord_U p (ν p)) = true).card
        ‖ρ (((run_U ν).y z).coeff k_q : K)‖ ≤
          exp (a.width r_ν + (∑ p : LeafPath tree, subNominalLength U symOf (g₀ + 1) hg₀ p) / (e : ℝ) + R_sh))
    (hdom_fresh_U : ∀ (l_idx : Fin L_star),
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let n_U := updateSize n_p p_sel (p_b + (k_x + 1))
      let 𝒜_U := updateAlph 𝒜 p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank)
      let ord_U := updateOrd 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
      let M_fac_U := polFacU (p_b := p_b) (k_x := k_x) n_p p_sel M_fac
      ∀ (ν : ∀ p : Fin L, Fin (n_U p)) (ρ : K →+* ℂ),
        let W₀ : ℝ := a.width r₀
        let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
        let Λ : ℝ := ((g₀ + 1 : ℕ) : ℝ) * ∑ p : LeafPath tree, oneLevelFillerLength U p
        let D_ρ := W₀ + Λ / (e : ℝ) +
          ∑ p : Fin L, Real.log (gsDist ((M_fac_U p).map fun x => ρ (x : K))
            (factorScale slots (𝒜_U p) (ord_U p) (decide (p.val < g₀ + 1)) D₀) (ν p))
        let M_crt_all : ℕ := (U.Z.p none).v.resPrime.val ^ tree.numLeaves *
          ∏ c : Fin (J - 1), ∏ j₀ : Fin N, (Q_pr c j₀).val ^ (Module.finrank ℚ K)
        2 * digitConstant K * (M_crt_all : ℝ) ≤ exp (D_ρ - Real.log (P_L l_idx : ℝ) + R_sh) ∧
        0 ≤ D_ρ - Real.log (P_L l_idx : ℝ) + R_sh + Real.log 2)
    (P : WindowPrice.System K)
    {A_G D_base err_sel : ℝ}
    (hsel_upper :
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let n_full := updateSize n_p p_sel (N + (k_x + 1))
      let 𝒜_full := updateAlph 𝒜 p_sel (fullSelAlphabet 𝒜_D ord_D k_x)
      let ord_full := updateOrd 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _)
      let Word_full := ∀ p : Fin L, Fin (n_full p)
      let pkt_full (c : Fin (J - 1)) (ν : Word_full) :=
        let cand := Function.update cand_prev (levelOf L p_sel) (candIdx c)
        finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
          (fun p => Real.log p.share) cand
          (fun l => (𝒜_full (levelOf L l)).sym (ord_full (levelOf L l) (ν (levelOf L l)))) (g₀ + 1))
          (rawState a ta (r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
            (𝒜_full p).isRes (ord_full p (ν p)) = true).card))
      let arr_full (c : Fin (J - 1)) := piMarkerState (pkt_full c)
      let rb_full (c : Fin (J - 1)) : TwoBand.Calibration.Period.Original (arr_full c).R a.δ ta
          (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (G ^ 250) :=
        (family_of_runs (run_full c)).choose
      let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
      let e_d := Module.finrank ℚ K
      let b₀ := e_d * N + 1
      let D_max : ℝ := (N.factorial : ℝ) * B_M ^ N
      let C_gs : ℝ := Real.sqrt N * S_min⁻¹ * D_max ^ e_d
      let B_A : ℝ := Real.sqrt N * B_M * S_max
      let B_R : ℝ := 2 * Q_lo * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)
      let B_bord : ℝ := max B_R ((2 * Q_lo) ^ N)
      let B_H_raw : ℝ := (C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (C_K * B_bord) ^ (N + 1))) *
          D_max ^ (e_d - 1) * ((N : ℝ) * B_M + 1) + B_R * (N : ℝ) * B_M + (b₀ : ℝ) + 1
      ∀ (c : Fin (J - 1)) (M_sel : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) (𝓞 K)),
        IsUnit M_sel.det → (∀ (ρ : K →+* ℂ) a b, ‖ρ (M_sel a b : K)‖ ≤ B_H_raw) →
        ∀ (h_sel : Fin (N + (k_x + 1)) → ℝ),
          ((∀ i, h_sel i ≤ h_star) ∧ Antitone h_sel ∧ ∀ i, 0 ≤ h_sel i) →
          (𝔼 l_idx : Fin L_star,
            (tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
                (polFacFull n_p p_sel M_fac M_sel) (P_L l_idx) T_P
                (fun ν => d_rest (polRestOf n_p p_sel ν) + h_sel (polSelOf n_p p_sel ν)) -
             predictedCost slots 𝒜_full n_full ord_full (fun p => decide (p.val < g₀ + 1))
                (a.width r₀) (Real.log (P_L l_idx : ℝ)) D₀ (polFacFull n_p p_sel M_fac M_sel)
                (fun ν => d_rest (polRestOf n_p p_sel ν) + h_sel (polSelOf n_p p_sel ν)))) ≤
          (𝔼 l_idx : Fin L_star,
            (tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
                (polFacFull n_p p_sel M_fac 1) (P_L l_idx) T_P
                (fun ν => d_rest (polRestOf n_p p_sel ν)) -
             predictedCost slots 𝒜_full n_full ord_full (fun p => decide (p.val < g₀ + 1))
                (a.width r₀) (Real.log (P_L l_idx : ℝ)) D₀ (polFacFull n_p p_sel M_fac 1)
                (fun ν => d_rest (polRestOf n_p p_sel ν)))) + err_sel)
    (hshift_U_bd :
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let n_U := updateSize n_p p_sel (p_b + (k_x + 1))
      let 𝒜_U := updateAlph 𝒜 p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank)
      let ord_U := updateOrd 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
      let Word_U := ∀ p : Fin L, Fin (n_U p)
      let cand_base := Function.update cand_prev (levelOf L p_sel) (candBase hJ_ge)
      let pkt_U (ν : Word_U) :=
        finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
          (fun p => Real.log p.share) cand_base
          (fun l => (𝒜_U (levelOf L l)).sym (ord_U (levelOf L l) (ν (levelOf L l)))) (g₀ + 1))
          (rawState a ta (r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
            (𝒜_U p).isRes (ord_U p (ν p)) = true).card))
      let arr_U := piMarkerState pkt_U
      let rb_U : TwoBand.Calibration.Period.Original arr_U.R a.δ ta
          (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (G ^ 250) :=
        (family_of_runs run_U).choose
      let u_step : ℝ := h_star / (2 * ((J - 1 : ℕ) : ℝ))
      let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
      let m_Z_U : ℝ := ((Finset.univ.filter fun c : Fin (n_U p_sel) =>
        (𝒜_U p_sel).isRes (ord_U p_sel c) = true).card : ℝ)
      ∀ l_idx : Fin L_star,
        let b_L : ℝ :=
          (Module.finrank ℚ K : ℝ) * (a.width r₀ - Real.log (P_L l_idx : ℝ)) -
            (Module.finrank ℚ K : ℝ) * D₀ *
              ∑ p ∈ Finset.univ.erase p_sel,
                (((Finset.univ.filter fun c : Fin (n_p p) => (𝒜 p).isRes (ord p c) = true).card : ℝ) /
                  (n_p p : ℝ))
        |((p_b + (k_x + 1) : ℕ) : ℝ) *
            (tensorCost arr_U (fun ν p d => (ν, p, d)) (fun _ => a.S.M) rb_U P (G ^ 300)
                (polFacU n_p p_sel M_fac) (P_L l_idx) T_P
                (fun ν => d_rest (polRestOf n_p p_sel ν) + h_star / 2 + u_step) -
             tensorCost arr_U (fun ν p d => (ν, p, d)) (fun _ => a.S.M) rb_U P (G ^ 300)
                (polFacU n_p p_sel M_fac) (P_L l_idx) T_P
                (fun ν => d_rest (polRestOf n_p p_sel ν) + h_star / 2)) -
          u_step * (((p_b + (k_x + 1) : ℕ) : ℝ) * b_L - m_Z_U * (Module.finrank ℚ K : ℝ) * D₀)| ≤
        ((p_b + (k_x + 1) : ℕ) : ℝ) * (8 * A_G / D_base * u_step))
    (hshift_mid_bd :
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let n_full := updateSize n_p p_sel (N + (k_x + 1))
      let 𝒜_full := updateAlph 𝒜 p_sel (fullSelAlphabet 𝒜_D ord_D k_x)
      let ord_full := updateOrd 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _)
      let Word_full := ∀ p : Fin L, Fin (n_full p)
      let pkt_full (c : Fin (J - 1)) (ν : Word_full) :=
        let cand := Function.update cand_prev (levelOf L p_sel) (candIdx c)
        finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
          (fun p => Real.log p.share) cand
          (fun l => (𝒜_full (levelOf L l)).sym (ord_full (levelOf L l) (ν (levelOf L l)))) (g₀ + 1))
          (rawState a ta (r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
            (𝒜_full p).isRes (ord_full p (ν p)) = true).card))
      let arr_full (c : Fin (J - 1)) := piMarkerState (pkt_full c)
      let rb_full (c : Fin (J - 1)) : TwoBand.Calibration.Period.Original (arr_full c).R a.δ ta
          (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (G ^ 250) :=
        (family_of_runs (run_full c)).choose
      let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
      let m_Z_D : ℝ := ((Finset.univ.filter fun c : Fin N => 𝒜_D.isRes (ord_D c) = true).card : ℝ)
      ∀ (c : Fin (J - 1)) (l_idx : Fin L_star),
        let b_L : ℝ :=
          (Module.finrank ℚ K : ℝ) * (a.width r₀ - Real.log (P_L l_idx : ℝ)) -
            (Module.finrank ℚ K : ℝ) * D₀ *
              ∑ p ∈ Finset.univ.erase p_sel,
                (((Finset.univ.filter fun c : Fin (n_p p) => (𝒜 p).isRes (ord p c) = true).card : ℝ) /
                  (n_p p : ℝ))
        |((N + (k_x + 1) : ℕ) : ℝ) *
            (tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
                (polFacFull n_p p_sel M_fac 1) (P_L l_idx) T_P
                (fun ν => d_rest (polRestOf n_p p_sel ν) + h_star / 2) -
             tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
                (polFacFull n_p p_sel M_fac 1) (P_L l_idx) T_P
                (fun ν => d_rest (polRestOf n_p p_sel ν))) -
          (h_star / 2) * (((N + (k_x + 1) : ℕ) : ℝ) * b_L - m_Z_D * (Module.finrank ℚ K : ℝ) * D₀)| ≤
        ((N + (k_x + 1) : ℕ) : ℝ) * (8 * A_G / D_base * (h_star / 2)))
    (hshift_Y0_bd :
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let n_full := updateSize n_p p_sel (N + (k_x + 1))
      let 𝒜_full := updateAlph 𝒜 p_sel (fullSelAlphabet 𝒜_D ord_D k_x)
      let ord_full := updateOrd 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _)
      let Word_full := ∀ p : Fin L, Fin (n_full p)
      let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
      let pkt_full (c : Fin (J - 1)) (ν : Word_full) :=
        let cand := Function.update cand_prev (levelOf L p_sel) (candIdx c)
        finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
          (fun p => Real.log p.share) cand
          (fun l => (𝒜_full (levelOf L l)).sym (ord_full (levelOf L l) (ν (levelOf L l)))) (g₀ + 1))
          (rawState a ta (r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
            (𝒜_full p).isRes (ord_full p (ν p)) = true).card))
      let embed_Y0 (w : Fin (k_x + 1) × Rest) : Word_full :=
        insWord n_p p_sel (finSumFinEquiv (.inr w.1)) w.2
      let arr_Y0 (c : Fin (J - 1)) := piMarkerState (fun w => pkt_full c (embed_Y0 w))
      let rb_Y0 (c : Fin (J - 1)) : TwoBand.Calibration.Period.Original (arr_Y0 c).R a.δ ta
          (fun w p d => (w, p, d)) (fun _ => a.S.M) (G ^ 250) :=
        (family_of_runs fun w => run_full c (embed_Y0 w)).choose
      let M_Y0_full : Matrix (Fin (k_x + 1) × Rest) (Fin (k_x + 1) × Rest) (𝓞 K) :=
        Matrix.of fun w₁ w₂ => (if w₁.1 = w₂.1 then (1 : 𝓞 K) else 0) *
          ∏ p : {p : Fin L // p ≠ p_sel}, M_fac p.1 (w₁.2 p) (w₂.2 p)
      let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
      ∀ (c : Fin (J - 1)) (l_idx : Fin L_star),
        let b_L : ℝ :=
          (Module.finrank ℚ K : ℝ) * (a.width r₀ - Real.log (P_L l_idx : ℝ)) -
            (Module.finrank ℚ K : ℝ) * D₀ *
              ∑ p ∈ Finset.univ.erase p_sel,
                (((Finset.univ.filter fun c : Fin (n_p p) => (𝒜 p).isRes (ord p c) = true).card : ℝ) /
                  (n_p p : ℝ))
        |((k_x + 1 : ℕ) : ℝ) *
            (matCost (arr_Y0 c) (fun w p d => (w, p, d)) (fun _ => a.S.M) (rb_Y0 c) P (G ^ 300)
                M_Y0_full (P_L l_idx) T_P (fun w => d_rest w.2 + h_star) -
             matCost (arr_Y0 c) (fun w p d => (w, p, d)) (fun _ => a.S.M) (rb_Y0 c) P (G ^ 300)
                M_Y0_full (P_L l_idx) T_P (fun w => d_rest w.2)) -
          h_star * (((k_x + 1 : ℕ) : ℝ) * b_L)| ≤
        ((k_x + 1 : ℕ) : ℝ) * (8 * A_G / D_base * h_star)) :
    let p_sel : Fin L := ⟨g₀, hg₀⟩
    let n_full := updateSize n_p p_sel (N + (k_x + 1))
    let 𝒜_full := updateAlph 𝒜 p_sel (fullSelAlphabet 𝒜_D ord_D k_x)
    let ord_full := updateOrd 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _)
    let Word_full := ∀ p : Fin L, Fin (n_full p)
    let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
    let pkt_full (c : Fin (J - 1)) (ν : Word_full) :=
      let cand := Function.update cand_prev (levelOf L p_sel) (candIdx c)
      finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) cand
        (fun l => (𝒜_full (levelOf L l)).sym (ord_full (levelOf L l) (ν (levelOf L l)))) (g₀ + 1))
        (rawState a ta (r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
          (𝒜_full p).isRes (ord_full p (ν p)) = true).card))
    let embed_D (w : Fin N × Rest) : Word_full :=
      insWord n_p p_sel (finSumFinEquiv (.inl w.1)) w.2
    let arr_D (c : Fin (J - 1)) := piMarkerState (fun w => pkt_full c (embed_D w))
    let rb_D (c : Fin (J - 1)) : TwoBand.Calibration.Period.Original (arr_D c).R a.δ ta
        (fun w p d => (w, p, d)) (fun _ => a.S.M) (G ^ 250) :=
      (family_of_runs fun w => run_full c (embed_D w)).choose
    let M_D_full (M_D : Matrix (Fin N) (Fin N) (𝓞 K)) : Matrix (Fin N × Rest) (Fin N × Rest) (𝓞 K) :=
      Matrix.of fun w₁ w₂ => M_D w₁.1 w₂.1 * ∏ p : {p : Fin L // p ≠ p_sel}, M_fac p.1 (w₁.2 p) (w₂.2 p)
    let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
    let b_L (l_idx : Fin L_star) : ℝ :=
      (Module.finrank ℚ K : ℝ) * (a.width r₀ - Real.log (P_L l_idx : ℝ)) -
        (Module.finrank ℚ K : ℝ) * D₀ *
          ∑ p ∈ Finset.univ.erase p_sel,
            (((Finset.univ.filter fun c : Fin (n_p p) => (𝒜 p).isRes (ord p c) = true).card : ℝ) /
              (n_p p : ℝ))
    let e_d := Module.finrank ℚ K
    let b₀ := e_d * N + 1
    let D_max : ℝ := (N.factorial : ℝ) * B_M ^ N
    let C_gs : ℝ := Real.sqrt N * S_min⁻¹ * D_max ^ e_d
    let B_A : ℝ := Real.sqrt N * B_M * S_max
    let ε_gs : ℝ := C_gs * ((N : ℝ) * C_K * B_A + Real.sqrt (k_x + 1) * (b₀ : ℝ)) / Q_lo
    let u_step : ℝ := h_star / (2 * ((J - 1 : ℕ) : ℝ))
    let R_G : ℝ := (e_d : ℝ) * (R_sh + Real.log 2 + 7)
    let ε_up : ℝ := ((N + (k_x + 1) : ℕ) : ℝ) * err_sel
    let ε_pol : ℝ :=
      2 * (((p_b + (k_x + 1) : ℕ) : ℝ) * (8 * A_G / D_base * u_step + u_step * R_G)) +
        (((N + (k_x + 1) : ℕ) : ℝ) + ((k_x + 1 : ℕ) : ℝ)) * (8 * A_G / D_base * h_star) +
        h_star * (N : ℝ) * (10 * (e_d : ℝ) * Real.sqrt N * ε_gs) + ε_up
    ∃ c_sel : Fin (J - 1),
      ∀ (M_D : Matrix (Fin N) (Fin N) (𝓞 K)),
        IsUnit M_D.det → (∀ (ρ : K →+* ℂ) i j, ‖ρ (M_D i j : K)‖ ≤ B_M) →
        ∀ (h' : Fin N → ℝ), ((∀ i, h' i ≤ h_star) ∧ Antitone h' ∧ ∀ i, 0 ≤ h' i) →
          let I_D (l_idx : Fin L_star) : ℝ :=
            (N : ℝ) *
              (matCost (arr_D c_sel) (fun w p d => (w, p, d)) (fun _ => a.S.M) (rb_D c_sel) P (G ^ 300)
                  (M_D_full M_D) (P_L l_idx) T_P (fun w => d_rest w.2 + h' w.1) -
               matCost (arr_D c_sel) (fun w p d => (w, p, d)) (fun _ => a.S.M) (rb_D c_sel) P (G ^ 300)
                  (M_D_full 1) (P_L l_idx) T_P (fun w => d_rest w.2))
          let Pi_D (l_idx : Fin L_star) : ℝ :=
            ∑ j : Fin N, h' j *
              (b_L l_idx + gammaJ M_D (factorScale slots 𝒜_D ord_D true D₀) j -
                factorPivotCount slots 𝒜_D ord_D true M_D j)
          (-ε_up) ≤ (𝔼 l_idx : Fin L_star, (Pi_D l_idx - I_D l_idx)) ∧
          (𝔼 l_idx : Fin L_star, (Pi_D l_idx - I_D l_idx)) ≤
            ((N + 1 : ℕ) : ℝ) * ε_pol + (N : ℝ) * ε_up := by
  intro p_sel n_full 𝒜_full ord_full Word_full Rest pkt_full embed_D arr_D rb_D M_D_full
    D₀ b_L e_d b₀ D_max C_gs B_A ε_gs u_step R_G ε_up ε_pol
  have hN_pos : 0 < N := (Fintype.card_pos_iff.mpr inferInstance).trans_eq (Fintype.card_fin N)
  have _ : NeZero (J - 1) := ⟨by omega⟩
  let arr_full (c : Fin (J - 1)) := piMarkerState (pkt_full c)
  let rb_full (c : Fin (J - 1)) : TwoBand.Calibration.Period.Original (arr_full c).R a.δ ta
      (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (G ^ 250) :=
    (family_of_runs (run_full c)).choose
  let I_D_of (c : Fin (J - 1)) (M_D : Matrix (Fin N) (Fin N) (𝓞 K)) (h' : Fin N → ℝ)
      (l_idx : Fin L_star) : ℝ :=
    (N : ℝ) *
      (matCost (arr_D c) (fun w p d => (w, p, d)) (fun _ => a.S.M) (rb_D c) P (G ^ 300)
          (M_D_full M_D) (P_L l_idx) T_P (fun w => d_rest w.2 + h' w.1) -
       matCost (arr_D c) (fun w p d => (w, p, d)) (fun _ => a.S.M) (rb_D c) P (G ^ 300)
          (M_D_full 1) (P_L l_idx) T_P (fun w => d_rest w.2))
  let Pi_D_of (M_D : Matrix (Fin N) (Fin N) (𝓞 K)) (h' : Fin N → ℝ) (l_idx : Fin L_star) : ℝ :=
    ∑ j : Fin N, h' j *
      (b_L l_idx + gammaJ M_D (factorScale slots 𝒜_D ord_D true D₀) j -
        factorPivotCount slots 𝒜_D ord_D true M_D j)
  let D_cand (c : Fin (J - 1)) (M_D : Matrix (Fin N) (Fin N) (𝓞 K)) (h' : Fin N → ℝ) : ℝ :=
    𝔼 l_idx : Fin L_star, (Pi_D_of M_D h' l_idx - I_D_of c M_D h' l_idx)
  -- Shared `b_L` equality on `n_full` vs `n_p`!
  have hbL_full_eq (l_idx : Fin L_star) :
      ((Module.finrank ℚ K : ℝ) * (a.width r₀ - Real.log (P_L l_idx : ℝ)) -
        (Module.finrank ℚ K : ℝ) * D₀ *
          ∑ p ∈ Finset.univ.erase p_sel,
            (((Finset.univ.filter fun c : Fin (n_full p) =>
              (𝒜_full p).isRes (ord_full p c) = true).card : ℝ) / (n_full p : ℝ))) =
      b_L l_idx := by
    dsimp only [b_L]
    congr 2
    refine Finset.sum_congr rfl fun p hp => ?_
    have hne : p ≠ p_sel := (Finset.mem_erase.mp hp).1
    have hnp_eq : n_full p = n_p p := by simp [n_full, updateSize, hne]
    congr 1
    · congr 1
      have hres_eq (c : Fin (n_full p)) :
          (𝒜_full p).isRes (ord_full p c) = (𝒜 p).isRes (ord p ((finCongr hnp_eq) c)) :=
        updateAlph_isRes_ne 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _) hne c
      refine Finset.card_bij (fun c _ => (finCongr hnp_eq) c)
        (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hres_eq c]; exact (Finset.mem_filter.mp hc).2⟩)
        (fun _ _ _ _ h => (finCongr hnp_eq).injective h)
        (fun c hc => ⟨(finCongr hnp_eq).symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hres_eq, Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hc).2⟩,
          Equiv.apply_symm_apply _ _⟩)
    · exact_mod_cast hnp_eq
  -- Helper: identity `I_D_of c M_D h' l_idx = (N + (k_x + 1)) * (tc_full(fromBlocks M_D 0 0 1, d_rest + (h' ⊕ 0)) - tc_full(1, d_rest))`!
  have hID_eq_full (c : Fin (J - 1)) (M_D : Matrix (Fin N) (Fin N) (𝓞 K))
      (h' : Fin N → ℝ) (l_idx : Fin L_star) :
      I_D_of c M_D h' l_idx =
      ((N + (k_x + 1) : ℕ) : ℝ) *
        (tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
            (polFacFull n_p p_sel M_fac
              (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M_D 0 0 1)))
            (P_L l_idx) T_P
            (fun ν => d_rest (polRestOf n_p p_sel ν) +
              match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with
              | .inl i => h' i
              | .inr _ => 0) -
         tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
            (polFacFull n_p p_sel M_fac 1) (P_L l_idx) T_P
            (fun ν => d_rest (polRestOf n_p p_sel ν))) := by
    have hsp1 := polFacFull_block_split n_p p_sel M_fac (pkt_full c) (fun _ => a.S.M) (run_full c)
      P (P_L l_idx) M_D d_rest h' (fun _ => 0) (T_M := G ^ 300) (T_P := T_P)
    have hsp0 := polFacFull_block_split n_p p_sel M_fac (pkt_full c) (fun _ => a.S.M) (run_full c)
      P (P_L l_idx) 1 d_rest (fun _ => 0) (fun _ => 0) (T_M := G ^ 300) (T_P := T_P)
    have h1_mat : Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) (𝓞 K)) 0 0 (1 : Matrix (Fin (k_x + 1)) (Fin (k_x + 1)) (𝓞 K))) = 1 := by
      ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_one, Matrix.one_apply]
    have hd0 : (fun ν : Word_full => d_rest (polRestOf n_p p_sel ν) +
        match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl _ => (0 : ℝ) | .inr _ => 0) =
        fun ν => d_rest (polRestOf n_p p_sel ν) := by
      funext ν; cases finSumFinEquiv.symm (polSelOf n_p p_sel ν) <;> simp
    have hd0D : (fun w : Fin N × Rest => d_rest w.2 + (0 : ℝ)) = fun w => d_rest w.2 := by
      funext w; simp
    dsimp only at hsp1 hsp0
    rw [h1_mat, hd0, hd0D] at hsp0
    dsimp only [I_D_of, arr_full, rb_full, arr_D, rb_D, M_D_full]
    linarith only [hsp1, hsp0]
  -- Concavity of `D_cand c M_D` on `Δ(h_*)`!
  have hconc : ∀ c M_D, IsUnit M_D.det → (∀ (ρ : K →+* ℂ) i j, ‖ρ (M_D i j : K)‖ ≤ B_M) →
      ∀ h₁ h₂ : Fin N → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((∀ i, h₁ i ≤ h_star) ∧ Antitone h₁ ∧ ∀ i, 0 ≤ h₁ i) →
        ((∀ i, h₂ i ≤ h_star) ∧ Antitone h₂ ∧ ∀ i, 0 ≤ h₂ i) →
        (1 - t) * D_cand c M_D h₁ + t * D_cand c M_D h₂ ≤
          D_cand c M_D (fun i => (1 - t) * h₁ i + t * h₂ i) := by
    intro c M_D _ _ h₁ h₂ t ht _ _
    dsimp only [D_cand]
    rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun l_idx _ => ?_
    have hPi_aff :
        (1 - t) * Pi_D_of M_D h₁ l_idx + t * Pi_D_of M_D h₂ l_idx =
        Pi_D_of M_D (fun i => (1 - t) * h₁ i + t * h₂ i) l_idx := by
      dsimp only [Pi_D_of]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hI_conv :
        I_D_of c M_D (fun i => (1 - t) * h₁ i + t * h₂ i) l_idx ≤
        (1 - t) * I_D_of c M_D h₁ l_idx + t * I_D_of c M_D h₂ l_idx := by
      rw [hID_eq_full c M_D (fun i => (1 - t) * h₁ i + t * h₂ i) l_idx,
        hID_eq_full c M_D h₁ l_idx, hID_eq_full c M_D h₂ l_idx]
      let M_fwd : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) (𝓞 K) :=
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M_D 0 0 1)
      let d₁ (ν : Word_full) : ℝ := d_rest (polRestOf n_p p_sel ν) +
        match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl i => h₁ i | .inr _ => 0
      let d₂ (ν : Word_full) : ℝ := d_rest (polRestOf n_p p_sel ν) +
        match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl i => h₂ i | .inr _ => 0
      have hd_comb :
          (fun ν : Word_full => d_rest (polRestOf n_p p_sel ν) +
            match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with
            | .inl i => (1 - t) * h₁ i + t * h₂ i
            | .inr _ => 0) =
          fun ν => (1 - t) * d₁ ν + t * d₂ ν := by
        funext ν
        dsimp only [d₁, d₂]
        cases finSumFinEquiv.symm (polSelOf n_p p_sel ν) <;> ring
      have hconv := tensorCost_convex_comb (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M)
        (rb_full c) P (G ^ 300) (polFacFull n_p p_sel M_fac M_fwd) (P_L l_idx) T_P ht d₁ d₂
      have hN_nn : (0 : ℝ) ≤ ((N + (k_x + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hconv hN_nn
      rw [hd_comb]
      linarith only [hmul]
    linarith only [hPi_aff, hI_conv]
  -- Lower bound `-ε_up ≤ D_cand c M_D h'` via `hsel_upper` + `predictedCost_block_diff`!
  have hlo : ∀ c M_D, IsUnit M_D.det → (∀ (ρ : K →+* ℂ) i j, ‖ρ (M_D i j : K)‖ ≤ B_M) →
      ∀ h' : Fin N → ℝ, ((∀ i, h' i ≤ h_star) ∧ Antitone h' ∧ ∀ i, 0 ≤ h' i) →
        -ε_up ≤ D_cand c M_D h' := by
    intro c M_D hdet_D hbd_D h' hh'
    let M_fwd : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) (𝓞 K) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M_D 0 0 1)
    let h_pad : Fin (N + (k_x + 1)) → ℝ := fun idx =>
      match finSumFinEquiv.symm idx with
      | .inl i => h' i
      | .inr _ => 0
    have hdet_fwd : IsUnit M_fwd.det := by
      have h1 : M_fwd.det = M_D.det := by
        simp [M_fwd]
      rw [h1]; exact hdet_D
    have hbd_fwd : ∀ (ρ : K →+* ℂ) a_i b_i, ‖ρ (M_fwd a_i b_i : K)‖ ≤
        (C_K * max (2 * Q_lo * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)) ((2 * Q_lo) ^ N) +
          (1 + ((N + 1).factorial : ℝ) *
            (C_K * max (2 * Q_lo * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)) ((2 * Q_lo) ^ N)) ^ (N + 1))) *
          D_max ^ (e_d - 1) * ((N : ℝ) * B_M + 1) +
          (2 * Q_lo * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)) * (N : ℝ) * B_M + (b₀ : ℝ) + 1 := by
      intro ρ a_i b_i
      have hBM_le : B_M ≤
          (C_K * max (2 * Q_lo * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)) ((2 * Q_lo) ^ N) +
            (1 + ((N + 1).factorial : ℝ) *
              (C_K * max (2 * Q_lo * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)) ((2 * Q_lo) ^ N)) ^ (N + 1))) *
            D_max ^ (e_d - 1) * ((N : ℝ) * B_M + 1) +
            (2 * Q_lo * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)) * (N : ℝ) * B_M + (b₀ : ℝ) + 1 := by
        have hD_nn : 0 ≤ D_max := by dsimp only [D_max]; positivity
        have hC_nn : 0 ≤ C_gs := by dsimp only [C_gs]; positivity
        have hBA_nn : 0 ≤ B_A := by dsimp only [B_A]; positivity
        have hBR1 : 1 ≤ 2 * Q_lo * (C_gs * B_A + 1) + C_K + (b₀ : ℝ) := by
          have h0 : 0 ≤ 2 * Q_lo * (C_gs * B_A + 1) := by positivity
          have hb0 : (0 : ℝ) ≤ (b₀ : ℝ) := Nat.cast_nonneg _
          linarith only [h0, hC_K1, hb0]
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
        have h1 : B_M ≤ (2 * Q_lo * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)) * (N : ℝ) * B_M := by
          have := one_le_mul_of_one_le_of_one_le hBR1 hN1
          nlinarith only [this, hB_M]
        have h2 : 0 ≤ (C_K * max (2 * Q_lo * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)) ((2 * Q_lo) ^ N) +
            (1 + ((N + 1).factorial : ℝ) *
              (C_K * max (2 * Q_lo * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)) ((2 * Q_lo) ^ N)) ^ (N + 1))) *
            D_max ^ (e_d - 1) * ((N : ℝ) * B_M + 1) := by
          have : 0 ≤ max (2 * Q_lo * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)) ((2 * Q_lo) ^ N) :=
            (zero_le_one.trans hBR1).trans (le_max_left _ _)
          positivity
        have hb0 : (0 : ℝ) ≤ (b₀ : ℝ) := Nat.cast_nonneg _
        linarith only [h1, h2, hb0]
      have hle_BM : ‖ρ (M_fwd a_i b_i : K)‖ ≤ B_M := by
        dsimp only [M_fwd]
        rw [Matrix.reindex_apply, Matrix.submatrix_apply]
        cases finSumFinEquiv.symm a_i with
        | inl i =>
          cases finSumFinEquiv.symm b_i with
          | inl j => exact hbd_D ρ i j
          | inr _ =>
            simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, map_zero, norm_zero]
            exact zero_le_one.trans hB_M
        | inr r₁ =>
          cases finSumFinEquiv.symm b_i with
          | inl _ =>
            simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, map_zero, norm_zero]
            exact zero_le_one.trans hB_M
          | inr r₂ =>
            simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
            split_ifs
            · simp only [map_one, norm_one]; exact hB_M
            · simp only [map_zero, norm_zero]; exact zero_le_one.trans hB_M
      exact hle_BM.trans hBM_le
    have hh_pad : (∀ i, h_pad i ≤ h_star) ∧ Antitone h_pad ∧ ∀ i, 0 ≤ h_pad i := by
      refine ⟨fun idx => ?_, fun idx₁ idx₂ hle => ?_, fun idx => ?_⟩
      · dsimp only [h_pad]; cases finSumFinEquiv.symm idx with
        | inl i => exact hh'.1 i
        | inr _ => exact hh_star.le
      · dsimp only [h_pad]
        cases h1 : finSumFinEquiv.symm idx₁ with
        | inl i₁ =>
          cases h2 : finSumFinEquiv.symm idx₂ with
          | inl i₂ =>
            have h1' : idx₁ = finSumFinEquiv (.inl i₁) := (Equiv.symm_apply_eq finSumFinEquiv).mp h1
            have h2' : idx₂ = finSumFinEquiv (.inl i₂) := (Equiv.symm_apply_eq finSumFinEquiv).mp h2
            rw [h1', h2'] at hle
            exact hh'.2.1 (show i₁ ≤ i₂ from hle)
          | inr _ => exact hh'.2.2 i₁
        | inr r₁ =>
          cases h2 : finSumFinEquiv.symm idx₂ with
          | inl i₂ =>
            have h1' : idx₁ = finSumFinEquiv (.inr r₁) := (Equiv.symm_apply_eq finSumFinEquiv).mp h1
            have h2' : idx₂ = finSumFinEquiv (.inl i₂) := (Equiv.symm_apply_eq finSumFinEquiv).mp h2
            rw [h1', h2'] at hle
            have : N + r₁.val ≤ i₂.val := hle
            omega
          | inr _ => exact le_rfl
      · dsimp only [h_pad]; cases finSumFinEquiv.symm idx with
        | inl i => exact hh'.2.2 i
        | inr _ => exact le_rfl
    have hsel := hsel_upper c M_fwd hdet_fwd hbd_fwd h_pad hh_pad
    have hpred_diff (l_idx : Fin L_star) :
        ((N + (k_x + 1) : ℕ) : ℝ) *
          (predictedCost slots 𝒜_full n_full ord_full (fun p => decide (p.val < g₀ + 1))
              (a.width r₀) (Real.log (P_L l_idx : ℝ)) D₀ (polFacFull n_p p_sel M_fac M_fwd)
              (fun ν => d_rest (polRestOf n_p p_sel ν) + h_pad (polSelOf n_p p_sel ν)) -
           predictedCost slots 𝒜_full n_full ord_full (fun p => decide (p.val < g₀ + 1))
              (a.width r₀) (Real.log (P_L l_idx : ℝ)) D₀ (polFacFull n_p p_sel M_fac 1)
              (fun ν => d_rest (polRestOf n_p p_sel ν))) =
        Pi_D_of M_D h' l_idx := by
      have hn_sel : n_full p_sel = N + (k_x + 1) := by simp [n_full, updateSize]
      have hpbd := predictedCost_block_diff slots 𝒜_full n_full ord_full hg₀ hn_sel
        𝒜_D ord_D
        (fun i => by
          have h := updateAlph_isRes_self 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x)
            (Equiv.refl _) ((finSumFinEquiv.trans (finCongr hn_sel).symm) (.inl i))
          have harg : (finCongr (by simp [updateSize]) : Fin (updateSize n_p p_sel (N + (k_x + 1)) p_sel) ≃ Fin (N + (k_x + 1)))
              ((finSumFinEquiv.trans (finCongr hn_sel).symm) (.inl i)) = finSumFinEquiv (.inl i) := by
            apply Fin.ext; rfl
          rw [harg] at h
          exact (fullSelAlphabet_isRes_inl (k_x := k_x) 𝒜_D ord_D i).symm.trans h.symm)
        (fun i => by
          have h := updateAlph_sym_self 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x)
            (Equiv.refl _) ((finSumFinEquiv.trans (finCongr hn_sel).symm) (.inl i))
          have harg : (finCongr (by simp [updateSize]) : Fin (updateSize n_p p_sel (N + (k_x + 1)) p_sel) ≃ Fin (N + (k_x + 1)))
              ((finSumFinEquiv.trans (finCongr hn_sel).symm) (.inl i)) = finSumFinEquiv (.inl i) := by
            apply Fin.ext; rfl
          rw [harg] at h
          exact (fullSelAlphabet_sym_inl (k_x := k_x) 𝒜_D ord_D i).symm.trans h.symm)
        (a.width r₀) (Real.log (P_L l_idx : ℝ)) D₀
        (polFacFull n_p p_sel M_fac 1)
        (fun p => by
          dsimp only [polFacFull]; split_ifs with hp
          · simp
          · simpa only [Matrix.det_reindex_self] using hdet p)
        M_D hdet_D
        (fun ν => d_rest (polRestOf n_p p_sel ν))
        (fun ν₁ ν₂ hne => congrArg d_rest (funext fun p => by
          dsimp only [polRestOf]; rw [hne p.1 p.2]))
        h'
      dsimp only at hpbd
      have hM_ext_eq :
          Function.update (polFacFull n_p p_sel M_fac 1) p_sel
            (Matrix.reindex (finSumFinEquiv.trans (finCongr hn_sel).symm)
              (finSumFinEquiv.trans (finCongr hn_sel).symm) (Matrix.fromBlocks M_D 0 0 1)) =
          polFacFull n_p p_sel M_fac M_fwd := by
        funext p
        by_cases hp : p = p_sel
        · subst hp
          rw [Function.update_self]
          simp only [polFacFull, ↓reduceDIte, M_fwd]
          ext i j
          simp [Matrix.reindex_apply, Matrix.submatrix_apply]
        · rw [Function.update_of_ne hp]
          simp only [polFacFull, dite_eq_right hp]
      have hM_bas_eq :
          Function.update (polFacFull (N := N) (k_x := k_x) n_p p_sel M_fac 1) p_sel 1 =
          polFacFull (N := N) (k_x := k_x) n_p p_sel M_fac 1 := by
        funext p
        by_cases hp : p = p_sel
        · subst hp
          rw [Function.update_self]
          simp only [polFacFull, ↓reduceDIte]
          ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
        · rw [Function.update_of_ne hp]
      rw [hM_ext_eq, hM_bas_eq, hbL_full_eq l_idx,
        show (n_full p_sel : ℝ) = ((N + (k_x + 1) : ℕ) : ℝ) by exact_mod_cast hn_sel] at hpbd
      refine Eq.trans ?_ hpbd
      congr 1; congr 1; congr 1
      funext ν
      dsimp only [h_pad, polSelOf]
      simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
      cases (finSumFinEquiv (m := N) (n := k_x + 1)).symm ((finCongr hn_sel) (ν ⟨g₀, hg₀⟩)) <;> rfl
    have hN_nn : (0 : ℝ) ≤ ((N + (k_x + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hsel hN_nn
    rw [mul_add, Finset.mul_expect, Finset.mul_expect] at hmul
    have hdiff_exp :
        (𝔼 l_idx : Fin L_star, (I_D_of c M_D h' l_idx - Pi_D_of M_D h' l_idx)) ≤ ε_up := by
      have h1 :
          (𝔼 l_idx : Fin L_star, (I_D_of c M_D h' l_idx - Pi_D_of M_D h' l_idx)) =
          (𝔼 l_idx : Fin L_star, ((N + (k_x + 1) : ℕ) : ℝ) *
            (tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
                (polFacFull n_p p_sel M_fac M_fwd) (P_L l_idx) T_P
                (fun ν => d_rest (polRestOf n_p p_sel ν) + h_pad (polSelOf n_p p_sel ν)) -
             predictedCost slots 𝒜_full n_full ord_full (fun p => decide (p.val < g₀ + 1))
                (a.width r₀) (Real.log (P_L l_idx : ℝ)) D₀ (polFacFull n_p p_sel M_fac M_fwd)
                (fun ν => d_rest (polRestOf n_p p_sel ν) + h_pad (polSelOf n_p p_sel ν)))) -
          (𝔼 l_idx : Fin L_star, ((N + (k_x + 1) : ℕ) : ℝ) *
            (tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
                (polFacFull n_p p_sel M_fac 1) (P_L l_idx) T_P
                (fun ν => d_rest (polRestOf n_p p_sel ν)) -
             predictedCost slots 𝒜_full n_full ord_full (fun p => decide (p.val < g₀ + 1))
                (a.width r₀) (Real.log (P_L l_idx : ℝ)) D₀ (polFacFull n_p p_sel M_fac 1)
                (fun ν => d_rest (polRestOf n_p p_sel ν)))) := by
        rw [← Finset.expect_sub_distrib]
        refine Finset.expect_congr rfl fun l_idx _ => ?_
        have hI := hID_eq_full c M_D h' l_idx
        have hP := hpred_diff l_idx
        linarith only [hI, hP]
      rw [h1]
      dsimp only [ε_up]
      linarith only [hmul]
    have hneg : D_cand c M_D h' = -(𝔼 l_idx : Fin L_star, (I_D_of c M_D h' l_idx - Pi_D_of M_D h' l_idx)) := by
      dsimp only [D_cand]
      rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, ← neg_div, ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun l_idx _ => by ring
    linarith only [hdiff_exp, hneg]
  -- Apply `c6_uniform_of_cand_bound`!
  refine c6_uniform_of_cand_bound hB_M hh_star D_cand hconc hlo ?_
  intro M_ch hM_ch
  let h_int : Fin N → ℝ := fun i => h_star * ((N - i.val : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hh_int_lo (i : Fin N) : 0 ≤ h_int i := by dsimp only [h_int]; positivity
  have hh_int_hi (i : Fin N) : h_int i ≤ h_star := by
    dsimp only [h_int]
    rw [mul_div_assoc]
    refine mul_le_of_le_one_right hh_star.le ?_
    rw [div_le_one (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))]
    exact_mod_cast (by omega : N - i.val ≤ N + 1)
  have hh_int_anti : Antitone h_int := fun i₁ i₂ hle => by
    dsimp only [h_int]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hh_star.le) (by positivity)
    exact_mod_cast Nat.sub_le_sub_left hle N
  -- Extract `CandMatchData` for each `c : Fin (J - 1)` from `candMatchData_of_reverse`!
  have hcand (c : Fin (J - 1)) :=
    candMatchData_of_reverse hN_pos slots 𝒜_D ord_D e_xd hkeep_blank (M_ch c) (hM_ch c).1
      hC_K1 hB_M (hM_ch c).2 hS_min hS_max1 hS_bd (Q_pr c)
      (fun j₁ j₂ h => congrArg Prod.snd (hQ_joint_inj (a₁ := (c, j₁)) (a₂ := (c, j₂)) h))
      (hQ_split c) hQ_lo (hQ_bd c) (hQ_large c) hrev h_int h_star hh_int_anti hh_int_lo hh_int_hi
  choose cd hcd_M hcd_Q hcd_Hbd hcd_Urk hBV_ge1 hcd_Vbd hcd_gjet hcd_gres hcd_piv0 hcd_gamma using hcand
  -- Apply `polarize_two_flags_cold` at each `l_idx : Fin L_star`!
  have hQ_cd_inj : Function.Injective (fun cj : Fin (J - 1) × Fin N => (cd cj.1).Q_pr cj.2) := by
    intro a₁ a₂ h; simp only [hcd_Q] at h; exact hQ_joint_inj h
  have hpol_cold (l_idx : Fin L_star) :=
    polarize_two_flags_cold slots hdisj U he_eq hL_pos hJ_ge hW hW_lt hdiscr hε_tree
      a ta 𝒜 n_p ord r₀ Δ_n hΔ g₀ hg₀ cand_prev 𝒜_D ord_D e_xd hkeep_blank M_fac hdet
      hB_fac hM_fac_bd hcramer_fac hcramer_U_sel h_int h_star hh_int_anti hh_int_lo hh_int_hi
      cd hQ_cd_inj (fun c j => by rw [hcd_Q c]; exact hQ_split c j)
      (fun c j => by rw [hcd_Q c]; exact hQ_ne_sweep c j)
      (fun c j₀ v hv => by rw [hcd_Q c] at hv; exact hcd_Urk c j₀ v hv)
      (hBV_ge1 ⟨0, NeZero.pos (J - 1)⟩) hcd_Vbd hcramer_V
      (fun c u lay_idx => by rw [hcd_M c]; exact hcd_gjet c u lay_idx)
      (fun c j₀ v => hcd_gres c j₀ v)
      d_rest hd_nn hd_rest_anti hd_H hTP_H hTP_top (hPL_pos l_idx) (hPL_ps l_idx)
      (fun c j => by rw [hcd_Q c]; exact hPL_Q l_idx c j)
      run_full run_U hrun_agree hrun_U_bd
      (by
        dsimp only
        intro ν ρ
        have hdom := hdom_fresh_U l_idx
        have hM_eq : (∏ c : Fin (J - 1), ∏ j₀ : Fin N, ((cd c).Q_pr j₀).val ^ Module.finrank ℚ K) =
            (∏ c : Fin (J - 1), ∏ j₀ : Fin N, (Q_pr c j₀).val ^ Module.finrank ℚ K) := by
          refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun j₀ _ => ?_
          rw [hcd_Q c]
        dsimp only at hdom ⊢
        rw [hM_eq]
        exact hdom ν ρ)
      P
  -- Assemble the `c6_polar_cancel` inputs!
  let n_U := updateSize n_p p_sel (p_b + (k_x + 1))
  let 𝒜_U := updateAlph 𝒜 p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank)
  let ord_U := updateOrd 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
  let Word_U := ∀ p : Fin L, Fin (n_U p)
  let cand_base := Function.update cand_prev (levelOf L p_sel) (candBase hJ_ge)
  let pkt_U (ν : Word_U) :=
    finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
      (fun p => Real.log p.share) cand_base
      (fun l => (𝒜_U (levelOf L l)).sym (ord_U (levelOf L l) (ν (levelOf L l)))) (g₀ + 1))
      (rawState a ta (r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
        (𝒜_U p).isRes (ord_U p (ν p)) = true).card))
  let arr_U := piMarkerState pkt_U
  let rb_U : TwoBand.Calibration.Period.Original arr_U.R a.δ ta
      (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (G ^ 250) :=
    (family_of_runs run_U).choose
  let embed_Y0 (w : Fin (k_x + 1) × Rest) : Word_full :=
    insWord n_p p_sel (finSumFinEquiv (.inr w.1)) w.2
  let arr_Y0 (c : Fin (J - 1)) := piMarkerState (fun w => pkt_full c (embed_Y0 w))
  let rb_Y0 (c : Fin (J - 1)) : TwoBand.Calibration.Period.Original (arr_Y0 c).R a.δ ta
      (fun w p d => (w, p, d)) (fun _ => a.S.M) (G ^ 250) :=
    (family_of_runs fun w => run_full c (embed_Y0 w)).choose
  let M_Y0_full : Matrix (Fin (k_x + 1) × Rest) (Fin (k_x + 1) × Rest) (𝓞 K) :=
    Matrix.of fun w₁ w₂ => (if w₁.1 = w₂.1 then (1 : 𝓞 K) else 0) *
      ∏ p : {p : Fin L // p ≠ p_sel}, M_fac p.1 (w₁.2 p) (w₂.2 p)
  let m_Z_D : ℝ := ((Finset.univ.filter fun c : Fin N => 𝒜_D.isRes (ord_D c) = true).card : ℝ)
  let m_Z_U : ℝ := ((Finset.univ.filter fun c : Fin (n_U p_sel) =>
    (𝒜_U p_sel).isRes (ord_U p_sel c) = true).card : ℝ)
  let d_rev (ν : Word_full) : ℝ := d_rest (polRestOf n_p p_sel ν) +
    match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl i => h_star - h_int i.rev | .inr _ => 0
  let d_mid (ν : Word_full) : ℝ := d_rest (polRestOf n_p p_sel ν) + h_star / 2
  let shift_Y0 (c : Fin (J - 1)) (l_idx : Fin L_star) : ℝ :=
    ((k_x + 1 : ℕ) : ℝ) *
      (matCost (arr_Y0 c) (fun w p d => (w, p, d)) (fun _ => a.S.M) (rb_Y0 c) P (G ^ 300)
          M_Y0_full (P_L l_idx) T_P (fun w => d_rest w.2 + h_star) -
       matCost (arr_Y0 c) (fun w p d => (w, p, d)) (fun _ => a.S.M) (rb_Y0 c) P (G ^ 300)
          M_Y0_full (P_L l_idx) T_P (fun w => d_rest w.2))
  let rev_inc (c : Fin (J - 1)) (l_idx : Fin L_star) : ℝ :=
    ((N + (k_x + 1) : ℕ) : ℝ) *
      (tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
          (polFacFull n_p p_sel M_fac (cd c).H_rev) (P_L l_idx) T_P d_rev -
       tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
          (polFacFull n_p p_sel M_fac 1) (P_L l_idx) T_P (fun ν => d_rest (polRestOf n_p p_sel ν)))
  let mid_inc (c : Fin (J - 1)) (l_idx : Fin L_star) : ℝ :=
    ((N + (k_x + 1) : ℕ) : ℝ) *
      (tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
          (polFacFull n_p p_sel M_fac 1) (P_L l_idx) T_P d_mid -
       tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
          (polFacFull n_p p_sel M_fac 1) (P_L l_idx) T_P (fun ν => d_rest (polRestOf n_p p_sel ν)))
  let shift_U (_ : Fin (J - 1)) (l_idx : Fin L_star) : ℝ :=
    ((p_b + (k_x + 1) : ℕ) : ℝ) *
      (tensorCost arr_U (fun ν p d => (ν, p, d)) (fun _ => a.S.M) rb_U P (G ^ 300)
          (polFacU n_p p_sel M_fac) (P_L l_idx) T_P
          (fun ν => d_rest (polRestOf n_p p_sel ν) + h_star / 2 + u_step) -
       tensorCost arr_U (fun ν p d => (ν, p, d)) (fun _ => a.S.M) rb_U P (G ^ 300)
          (polFacU n_p p_sel M_fac) (P_L l_idx) T_P
          (fun ν => d_rest (polRestOf n_p p_sel ν) + h_star / 2))
  -- Verify `hrev_up c` from `hsel_upper` + `predictedCost_block_diff` + `hcd_piv0` + `hcd_gamma`!
  have hrev_up (c : Fin (J - 1)) :
      (𝔼 l_idx : Fin L_star, rev_inc c l_idx) ≤
      (𝔼 l_idx : Fin L_star, ∑ j : Fin N, (h_star - h_int j) *
        (b_L l_idx + gammaJ (M_ch c) (factorScale slots 𝒜_D ord_D true D₀) j +
          (e_d : ℝ) * Real.log ((Q_pr c j).val : ℝ) + 10 * (e_d : ℝ) * Real.sqrt N * ε_gs)) +
      ((N + (k_x + 1) : ℕ) : ℝ) * err_sel := by
    let h_rev : Fin (N + (k_x + 1)) → ℝ := fun idx =>
      match finSumFinEquiv.symm idx with
      | .inl i => h_star - h_int i.rev
      | .inr _ => 0
    have hh_rev : (∀ i, h_rev i ≤ h_star) ∧ Antitone h_rev ∧ ∀ i, 0 ≤ h_rev i := by
      refine ⟨fun idx => ?_, fun idx₁ idx₂ hle => ?_, fun idx => ?_⟩
      · dsimp only [h_rev]; cases finSumFinEquiv.symm idx with
        | inl i => linarith only [hh_int_lo i.rev]
        | inr _ => exact hh_star.le
      · dsimp only [h_rev]
        cases h1 : finSumFinEquiv.symm idx₁ with
        | inl i₁ =>
          cases h2 : finSumFinEquiv.symm idx₂ with
          | inl i₂ =>
            have h1' : idx₁ = finSumFinEquiv (.inl i₁) := (Equiv.symm_apply_eq finSumFinEquiv).mp h1
            have h2' : idx₂ = finSumFinEquiv (.inl i₂) := (Equiv.symm_apply_eq finSumFinEquiv).mp h2
            rw [h1', h2'] at hle
            have hrev_le : i₂.rev ≤ i₁.rev := by
              have : i₁.val ≤ i₂.val := hle
              change N - (i₂.val + 1) ≤ N - (i₁.val + 1); omega
            linarith only [hh_int_anti hrev_le]
          | inr _ => linarith only [hh_int_hi i₁.rev]
        | inr r₁ =>
          cases h2 : finSumFinEquiv.symm idx₂ with
          | inl i₂ =>
            have h1' : idx₁ = finSumFinEquiv (.inr r₁) := (Equiv.symm_apply_eq finSumFinEquiv).mp h1
            have h2' : idx₂ = finSumFinEquiv (.inl i₂) := (Equiv.symm_apply_eq finSumFinEquiv).mp h2
            rw [h1', h2'] at hle
            have : N + r₁.val ≤ i₂.val := hle; omega
          | inr _ => exact le_rfl
      · dsimp only [h_rev]; cases finSumFinEquiv.symm idx with
        | inl i => linarith only [hh_int_hi i.rev]
        | inr _ => exact le_rfl
    have hsel_c := hsel_upper c (cd c).H_rev (cd c).hH_det (hcd_Hbd c) h_rev hh_rev
    have hpred_rev (l_idx : Fin L_star) :
        ((N + (k_x + 1) : ℕ) : ℝ) *
          (predictedCost slots 𝒜_full n_full ord_full (fun p => decide (p.val < g₀ + 1))
              (a.width r₀) (Real.log (P_L l_idx : ℝ)) D₀ (polFacFull n_p p_sel M_fac (cd c).H_rev) d_rev -
           predictedCost slots 𝒜_full n_full ord_full (fun p => decide (p.val < g₀ + 1))
              (a.width r₀) (Real.log (P_L l_idx : ℝ)) D₀ (polFacFull n_p p_sel M_fac 1)
              (fun ν => d_rest (polRestOf n_p p_sel ν))) =
        ∑ j : Fin N, (h_star - h_int j) *
          (b_L l_idx + gammaJ (cd c).H_rev
            (factorScale slots (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _) true D₀)
            (finSumFinEquiv (.inl j.rev))) := by
      have hn_sel0 : n_full p_sel = (N + (k_x + 1)) + 0 := by simp [n_full, updateSize]
      have hpbd := predictedCost_block_diff slots 𝒜_full n_full ord_full hg₀ hn_sel0
        (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _)
        (fun i => by
          have h := updateAlph_isRes_self 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x)
            (Equiv.refl _) ((finSumFinEquiv.trans (finCongr hn_sel0).symm) (.inl i))
          refine (?_ : (fullSelAlphabet 𝒜_D ord_D k_x).isRes ((Equiv.refl _) i) = _).trans h.symm
          rfl)
        (fun i => by
          have h := updateAlph_sym_self 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x)
            (Equiv.refl _) ((finSumFinEquiv.trans (finCongr hn_sel0).symm) (.inl i))
          refine (?_ : (fullSelAlphabet 𝒜_D ord_D k_x).sym ((Equiv.refl _) i) = _).trans h.symm
          rfl)
        (a.width r₀) (Real.log (P_L l_idx : ℝ)) D₀
        (polFacFull n_p p_sel M_fac 1)
        (fun p => by
          dsimp only [polFacFull]; split_ifs with hp
          · simp
          · simpa only [Matrix.det_reindex_self] using hdet p)
        (cd c).H_rev (cd c).hH_det
        (fun ν => d_rest (polRestOf n_p p_sel ν))
        (fun ν₁ ν₂ hne => congrArg d_rest (funext fun p => by
          dsimp only [polRestOf]; rw [hne p.1 p.2]))
        h_rev
      dsimp only at hpbd
      have hM_ext_eq :
          Function.update (polFacFull n_p p_sel M_fac 1) p_sel
            (Matrix.reindex (finSumFinEquiv.trans (finCongr hn_sel0).symm)
              (finSumFinEquiv.trans (finCongr hn_sel0).symm) (Matrix.fromBlocks (cd c).H_rev 0 0 1)) =
          polFacFull n_p p_sel M_fac (cd c).H_rev := by
        funext p
        by_cases hp : p = p_sel
        · subst hp
          rw [Function.update_self]
          simp only [polFacFull, ↓reduceDIte]
          ext i j
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
            Equiv.symm_symm, finCongr_apply]
          have hn_sel' : n_full p_sel = N + (k_x + 1) := by simp [n_full, updateSize]
          have hi : ((finSumFinEquiv (m := N + (k_x + 1)) (n := 0)).symm
              (Fin.cast hn_sel0 i)) = .inl (Fin.cast hn_sel' i) := by
            cases h : (finSumFinEquiv (m := N + (k_x + 1)) (n := 0)).symm (Fin.cast hn_sel0 i) with
            | inl a =>
              congr 1; apply Fin.ext
              have h1 := congrArg (finSumFinEquiv (m := N + (k_x + 1)) (n := 0)) h
              rw [Equiv.apply_symm_apply] at h1
              exact congrArg Fin.val h1.symm
            | inr b => exact b.elim0
          have hj : ((finSumFinEquiv (m := N + (k_x + 1)) (n := 0)).symm
              (Fin.cast hn_sel0 j)) = .inl (Fin.cast hn_sel' j) := by
            cases h : (finSumFinEquiv (m := N + (k_x + 1)) (n := 0)).symm (Fin.cast hn_sel0 j) with
            | inl a =>
              congr 1; apply Fin.ext
              have h1 := congrArg (finSumFinEquiv (m := N + (k_x + 1)) (n := 0)) h
              rw [Equiv.apply_symm_apply] at h1
              exact congrArg Fin.val h1.symm
            | inr b => exact b.elim0
          rw [hi, hj]; rfl
        · rw [Function.update_of_ne hp]
          simp only [polFacFull, dite_eq_right hp]
      have hM_bas_eq :
          Function.update (polFacFull (N := N) (k_x := k_x) n_p p_sel M_fac 1) p_sel 1 =
          polFacFull (N := N) (k_x := k_x) n_p p_sel M_fac 1 := by
        funext p
        by_cases hp : p = p_sel
        · subst hp
          rw [Function.update_self]
          simp only [polFacFull, ↓reduceDIte]
          ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
        · rw [Function.update_of_ne hp]
      rw [hM_ext_eq, hM_bas_eq, hbL_full_eq l_idx,
        show (n_full p_sel : ℝ) = ((N + (k_x + 1) : ℕ) : ℝ) by exact_mod_cast hn_sel0] at hpbd
      have hpbd' :
          ((N + (k_x + 1) : ℕ) : ℝ) *
            (predictedCost slots 𝒜_full n_full ord_full (fun p => decide (p.val < g₀ + 1))
                (a.width r₀) (Real.log (P_L l_idx : ℝ)) D₀ (polFacFull n_p p_sel M_fac (cd c).H_rev) d_rev -
             predictedCost slots 𝒜_full n_full ord_full (fun p => decide (p.val < g₀ + 1))
                (a.width r₀) (Real.log (P_L l_idx : ℝ)) D₀ (polFacFull n_p p_sel M_fac 1)
                (fun ν => d_rest (polRestOf n_p p_sel ν))) =
          ∑ i : Fin (N + (k_x + 1)), h_rev i *
            (b_L l_idx + gammaJ (cd c).H_rev
                (factorScale slots (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _) true D₀) i -
              factorPivotCount slots (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _) true
                (cd c).H_rev i) := by
        refine Eq.trans ?_ hpbd
        congr 1; congr 1; congr 1
        funext ν
        have h1 : (finSumFinEquiv.trans (finCongr hn_sel0).symm).symm (ν ⟨g₀, hg₀⟩) =
            .inl (polSelOf n_p p_sel ν) := by
          simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
          cases h : (finSumFinEquiv (m := N + (k_x + 1)) (n := 0)).symm ((finCongr hn_sel0) (ν ⟨g₀, hg₀⟩)) with
          | inl a =>
            congr 1; apply Fin.ext
            have h' := congrArg (finSumFinEquiv (m := N + (k_x + 1)) (n := 0)) h
            rw [Equiv.apply_symm_apply] at h'
            exact congrArg Fin.val h'.symm
          | inr b => exact b.elim0
        rw [h1]
      rw [hpbd', ← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
      have hright0 : ∑ r : Fin (k_x + 1), h_rev (finSumFinEquiv (.inr r)) *
          (b_L l_idx + gammaJ (cd c).H_rev
            (factorScale slots (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _) true D₀)
            (finSumFinEquiv (.inr r)) -
           factorPivotCount slots (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _) true
            (cd c).H_rev (finSumFinEquiv (.inr r))) = 0 :=
        Finset.sum_eq_zero fun r _ => by simp [h_rev]
      rw [hright0, add_zero]
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.revPerm_apply, h_rev, Equiv.symm_apply_apply, Fin.rev_rev, hcd_piv0 c j, sub_zero]
    have hN_nn : (0 : ℝ) ≤ ((N + (k_x + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hsel_c hN_nn
    rw [mul_add, Finset.mul_expect, Finset.mul_expect] at hmul
    have hstep1 :
        (𝔼 l_idx : Fin L_star, rev_inc c l_idx) ≤
        (𝔼 l_idx : Fin L_star, ∑ j : Fin N, (h_star - h_int j) *
          (b_L l_idx + gammaJ (cd c).H_rev
            (factorScale slots (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _) true D₀)
            (finSumFinEquiv (.inl j.rev)))) +
        ((N + (k_x + 1) : ℕ) : ℝ) * err_sel := by
      have hrearr :
          (𝔼 l_idx : Fin L_star, rev_inc c l_idx) -
          (𝔼 l_idx : Fin L_star, ∑ j : Fin N, (h_star - h_int j) *
            (b_L l_idx + gammaJ (cd c).H_rev
              (factorScale slots (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _) true D₀)
              (finSumFinEquiv (.inl j.rev)))) =
          (𝔼 l_idx : Fin L_star, ((N + (k_x + 1) : ℕ) : ℝ) *
            (tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
                (polFacFull n_p p_sel M_fac (cd c).H_rev) (P_L l_idx) T_P d_rev -
             predictedCost slots 𝒜_full n_full ord_full (fun p => decide (p.val < g₀ + 1))
                (a.width r₀) (Real.log (P_L l_idx : ℝ)) D₀ (polFacFull n_p p_sel M_fac (cd c).H_rev) d_rev)) -
          (𝔼 l_idx : Fin L_star, ((N + (k_x + 1) : ℕ) : ℝ) *
            (tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
                (polFacFull n_p p_sel M_fac 1) (P_L l_idx) T_P
                (fun ν => d_rest (polRestOf n_p p_sel ν)) -
             predictedCost slots 𝒜_full n_full ord_full (fun p => decide (p.val < g₀ + 1))
                (a.width r₀) (Real.log (P_L l_idx : ℝ)) D₀ (polFacFull n_p p_sel M_fac 1)
                (fun ν => d_rest (polRestOf n_p p_sel ν)))) := by
        rw [← Finset.expect_sub_distrib, ← Finset.expect_sub_distrib]
        refine Finset.expect_congr rfl fun l_idx _ => ?_
        have hpr := hpred_rev l_idx
        dsimp only [rev_inc]
        linarith only [hpr]
      linarith only [hmul, hrearr]
    have hstep2 :
        (𝔼 l_idx : Fin L_star, ∑ j : Fin N, (h_star - h_int j) *
          (b_L l_idx + gammaJ (cd c).H_rev
            (factorScale slots (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _) true D₀)
            (finSumFinEquiv (.inl j.rev)))) ≤
        (𝔼 l_idx : Fin L_star, ∑ j : Fin N, (h_star - h_int j) *
          (b_L l_idx + gammaJ (M_ch c) (factorScale slots 𝒜_D ord_D true D₀) j +
            (e_d : ℝ) * Real.log ((Q_pr c j).val : ℝ) + 10 * (e_d : ℝ) * Real.sqrt N * ε_gs)) := by
      refine Finset.expect_le_expect fun l_idx _ => Finset.sum_le_sum fun j _ => ?_
      have hgam := (abs_le.mp (hcd_gamma c hsmall_gs j)).2
      exact mul_le_mul_of_nonneg_left (by linarith only [hgam]) (by linarith only [hh_int_hi j])
    linarith only [hstep1, hstep2]
  -- Verify `hpol` for `c6_polar_cancel` from `hpol_cold` + `polFacFull_block_split`!
  have hpol_in (l_idx : Fin L_star) :
      2 * (shift_U ⟨0, NeZero.pos (J - 1)⟩ l_idx -
            u_step * (((p_b + (k_x + 1) : ℕ) : ℝ) * b_L l_idx - m_Z_U * (e_d : ℝ) * D₀ +
              ((p_b + (k_x + 1) : ℕ) : ℝ) * R_G)) +
        (𝔼 c : Fin (J - 1), ∑ j : Fin N, (h_star - h_int j) *
          (factorPivotCount slots 𝒜_D ord_D true (M_ch c) j + (e_d : ℝ) * Real.log ((Q_pr c j).val : ℝ))) ≤
      𝔼 c : Fin (J - 1), (I_D_of c (M_ch c) h_int l_idx + shift_Y0 c l_idx + rev_inc c l_idx - 2 * mid_inc c l_idx) := by
    have hp := hpol_cold l_idx
    dsimp only at hp
    have hlhs_eq :
        (𝔼 c : Fin (J - 1), ∑ j : Fin N, (h_star - h_int j) *
          (factorPivotCount slots 𝒜_D ord_D true (cd c).M_c j +
            (Module.finrank ℚ K : ℝ) * Real.log (((cd c).Q_pr j).val : ℝ))) =
        (𝔼 c : Fin (J - 1), ∑ j : Fin N, (h_star - h_int j) *
          (factorPivotCount slots 𝒜_D ord_D true (M_ch c) j +
            (e_d : ℝ) * Real.log ((Q_pr c j).val : ℝ))) :=
      Finset.expect_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by rw [hcd_M c, hcd_Q c]
    have hrhs_eq :
        (𝔼 c : Fin (J - 1), ((N + (k_x + 1) : ℕ) : ℝ) *
          (tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
              (polFacFull n_p p_sel M_fac
                (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (cd c).M_c 0 0 1)))
              (P_L l_idx) T_P
              (fun ν => d_rest (polRestOf n_p p_sel ν) +
                match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl i => h_int i | .inr _ => h_star) +
           tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
              (polFacFull n_p p_sel M_fac (cd c).H_rev) (P_L l_idx) T_P d_rev -
           2 * tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
              (polFacFull n_p p_sel M_fac 1) (P_L l_idx) T_P d_mid)) =
        𝔼 c : Fin (J - 1),
          (I_D_of c (M_ch c) h_int l_idx + shift_Y0 c l_idx + rev_inc c l_idx - 2 * mid_inc c l_idx) := by
      refine Finset.expect_congr rfl fun c _ => ?_
      rw [hcd_M c]
      have hsp_fwd := polFacFull_block_split n_p p_sel M_fac (pkt_full c) (fun _ => a.S.M) (run_full c)
        P (P_L l_idx) (M_ch c) d_rest h_int (fun _ => h_star) (T_M := G ^ 300) (T_P := T_P)
      have hsp_bas := polFacFull_block_split n_p p_sel M_fac (pkt_full c) (fun _ => a.S.M) (run_full c)
        P (P_L l_idx) 1 d_rest (fun _ => 0) (fun _ => 0) (T_M := G ^ 300) (T_P := T_P)
      have h1_mat : Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) (𝓞 K)) 0 0 (1 : Matrix (Fin (k_x + 1)) (Fin (k_x + 1)) (𝓞 K))) = 1 := by
        ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_one, Matrix.one_apply]
      have hd0 : (fun ν : Word_full => d_rest (polRestOf n_p p_sel ν) +
          match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl _ => (0 : ℝ) | .inr _ => 0) =
          fun ν => d_rest (polRestOf n_p p_sel ν) := by
        funext ν; cases finSumFinEquiv.symm (polSelOf n_p p_sel ν) <;> simp
      have hd0D : (fun w : Fin N × Rest => d_rest w.2 + (0 : ℝ)) = fun w => d_rest w.2 := by
        funext w; simp
      have hd0Y : (fun w : Fin (k_x + 1) × Rest => d_rest w.2 + (0 : ℝ)) = fun w => d_rest w.2 := by
        funext w; simp
      dsimp only at hsp_fwd hsp_bas
      rw [h1_mat, hd0, hd0D, hd0Y] at hsp_bas
      dsimp only [I_D_of, shift_Y0, rev_inc, mid_inc, arr_full, rb_full, arr_D, rb_D, arr_Y0, rb_Y0,
        M_D_full, M_Y0_full, d_rev, d_mid]
      linarith only [hsp_fwd, hsp_bas]
    rw [hlhs_eq] at hp
    refine le_trans (le_of_eq ?_) (hp.trans (le_of_eq hrhs_eq))
    dsimp only [shift_U, R_G, e_d, u_step, b_L, m_Z_U, D₀]
    congr 1; congr 1; congr 1; congr 1; congr 1
    ring
  have hε_gs_nn : 0 ≤ 10 * (e_d : ℝ) * Real.sqrt N * ε_gs := by
    have : 0 ≤ D_max := by dsimp only [D_max]; positivity
    have : 0 ≤ C_gs := by dsimp only [C_gs]; positivity
    have : 0 ≤ B_A := by dsimp only [B_A]; positivity
    have : 0 ≤ ε_gs := by dsimp only [ε_gs]; positivity
    positivity
  have hcan := c6_polar_cancel (J_act := J - 1) (L_star := L_star) (N := N) (k_x := k_x) (p_b := p_b)
    (e_deg := (e_d : ℝ)) (D₀ := D₀) (H := h_star) (u_step := u_step)
    (A_G := A_G) (D_base := D_base) (R_G := R_G) (ε_gs := ε_gs) (err_sel := err_sel)
    (m_Z_D := m_Z_D) (m_Z_U := m_Z_U)
    h_int hh_int_lo b_L
    (fun c j => gammaJ (M_ch c) (factorScale slots 𝒜_D ord_D true D₀) j)
    (fun c j => factorPivotCount slots 𝒜_D ord_D true (M_ch c) j)
    (fun c j => Real.log ((Q_pr c j).val : ℝ))
    (fun c l_idx => I_D_of c (M_ch c) h_int l_idx)
    shift_Y0 rev_inc mid_inc shift_U
    (fun c => sum_gamma_sub_pivot slots 𝒜_D ord_D true D₀ (hM_ch c).1)
    hpol_in hshift_U_bd hshift_Y0_bd hshift_mid_bd hrev_up hε_gs_nn
  exact hcan

end PropC6Bases

end TwoBand.Calibration.TheoremC
