import TwoBand.Calibration.SubprogramSplit

/-!
# Theorem C · Calibrated Packet System (`spectral-main.tex` §§7.1, 7.4–7.6)

Assembles **Theorem C (`thm:C`, `spectral-main.tex` L8750–8850 & L11681–11729)** on an arbitrary
window-price system `P : OAI.NumberTheory.Beal.WindowPrice.System K` from the already-compiled
calibration pipeline:
- `TwoBand.Calibration.FullCalibration` (`lem_C4_full`, §7.4)
- `TwoBand.Calibration.TensorSweep` (`growing_family_polylog`, `shadow_small_of_packet`, `tensor_uniform_calibration`)
- `TwoBand.Calibration.TensorSelection` (`prop_C5_discrepancy`, `basal_extension_lower`, `lem_C5_selection`,
  `prop_C5_selected_upper`, `prop_C5_selected_shift`, `reserve_thermal_agreement`, `reserve_prefix_extension`)
- `TwoBand.Calibration.PropC6` (`lem_C6_reverse_uniform`, `prop_C6_bases`)
- `TwoBand.Calibration.SubprogramSplit` (`chebotarev_split_primes_dyadic_uniform`, `exists_basis_embedding_bounds`,
  `subprogram_nominal_moment`, `sum_subprogram_markers_split`, `subOldBandNom_properties`,
  `sum_old_markers_fee_le`, `bgProd`, `approx_background_uniform_scale`,
  `lem_C1_marker_finished_scaled`, `lem_C1_marker_finished_primed_scaled`,
  `reserve_prefix_shortfall_net`, `env_X_read_identities`, `env_D_split_XZ_diffs`)

Main exports (in `namespace TwoBand.Calibration.TheoremC`):
1. `CalibratedSystem`: structured calibrated packet system exposing all environments, uniform-scale
   backgrounds, signals `x, x', z, z'`, leaf RMS bounds, explicit old/current marker splits, and
   all five assertions `(1)`–`(5)` of Theorem C.
2. `thm_C`: unconditional existence of `CalibratedSystem` for any Galois number field `K / ℚ`
   carrying `ChebotarevResult K`, arbitrary `P : WindowPrice.System K`, any `GateTree`, any
   slot family with same-label disjoint bands, and any integral row matrix `L_row` satisfying
   `IndepOnOrder` on every slot.
3. `thm_C_E0` and `thm_C_cyclotomic`: immediate specializations to `E0 a` and cyclotomic joins
   `K = K₀(ζ_M)` (including `EM k M = E0 k (ζ_M)`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.TheoremC

open Real Filter Topology NumberField Matrix
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets
open TwoBand.Calibration
open TwoBand.Calibration.Period
open TwoBand.Calibration.FullCalibration
open TwoBand.Calibration.TensorSweep
open TwoBand.Calibration.TensorSelection
open TwoBand.Calibration.Period.Schedule
open TwoBand.Calibration.Period.Schedule.CorrectedRoute
open TwoBand.Volume
open scoped BigOperators Classical OAI.NumberTheory.Beal.Jets

/-! ## Section 1 · `CalibratedSystem` Structure (`thm:C`, `spectral-main.tex` L8750–8850) -/

section CalibratedSystemDef

/-- Complete calibrated packet system returned by **Theorem C (`thm:C`)** on an arbitrary
`WindowPrice.System K`. Exposes all concrete `Env`, uniform-scale `Background`, leaf/primed
signals `(x, x', z, z')`, explicit old/current marker decompositions, sharp leaf RMS bounds,
and all five quantitative assertions `(1)`–`(5)` directly pluggable into Bridge 3B. -/
structure CalibratedSystem (K : Type) [Field K] [NumberField K] [Profiles] [IsGalois ℚ K]
    (P : WindowPrice.System K) (tree : GateTree) (k r : ℕ)
    {ι_s : Type*} [Fintype ι_s] (slots : ι_s → MarkingSlot K tree k)
    (L_row : Fin k → Fin r → 𝓞 K) (S_P : Finset Nat.Primes)
    (h_star slack : ℝ) (a_max : ℕ) (G : ℝ) where
  -- 1. Core index types, sectors, normalization, and scale parameters
  A_idx : Type
  [fintypeA : Fintype A_idx]
  [nonemptyA : Nonempty A_idx]
  b_batch : ℕ
  hb_pos : 0 < b_batch
  [neZeroB : NeZero b_batch]
  η : ℝ
  hη_pos : 0 < η
  hη_small : η ≤ 1 / 10
  I₀ : Sector
  ta : TreeAngle tree η I₀
  hleaf_mass_eq : ∀ p : LeafPath tree, (ta.leafSec p).mass = I₀.mass
  denom : ℝ
  hdenom_eq : denom = (Fintype.card A_idx : ℝ) * (b_batch : ℝ) * I₀.mass
  hdenom_pos : 0 < denom
  κ₀ : ℝ
  hκ₀_pos : 0 < κ₀
  ε : ℝ
  hε_pos : 0 < ε
  hε_eq : ε = Real.exp (-((Real.log G) ^ 2))
  hε_tree : 2 * (tree.height : ℝ) * η ≤ ε
  L_star : ℕ
  [neZeroL : NeZero L_star]
  hL_star_ge : a_max ≤ L_star
  hL_star_le : (L_star : ℝ) ≤ G ^ 50
  P_mod : ℕ → ℕ
  hP_mod_eq : ∀ l, P_mod l = (∏ p ∈ S_P, p.val) ^ (l + 1)
  hP_mod_pos : ∀ l, 0 < P_mod l
  hP_mod_supp : ∀ l (p : Nat.Primes), p.val ∣ P_mod l → p ∈ S_P
  hP_mod_dvd_pow : ∀ l (p : Nat.Primes), p ∈ S_P → p.val ^ (l + 1) ∣ P_mod l
  hP_mod_step : ∀ l a₀ (p : Nat.Primes), p ∈ S_P → P_mod l * p.val ^ a₀ ∣ P_mod (l + a₀)
  hP_mod_dvd : ∀ l a₀, P_mod l ∣ P_mod (l + a₀)
  T_M : ℝ
  T_P : ℝ
  H_orig : ℝ
  hT_M_pos : 0 < T_M
  hT_P_pos : 0 < T_P
  hH_orig_pos : 0 < H_orig
  hT_M_eq : T_M = G ^ 300
  hT_P_eq : T_P = G ^ 200
  hH_orig_eq : H_orig = G ^ 250
  hT_P_le_H : T_P ≤ H_orig
  hT_P_top : 3 ^ tree.height * T_P ≤ T_M
  hH_orig_top : 3 ^ tree.height * H_orig ≤ T_M
  W_α : A_idx → ℝ
  hW_α_ge : ∀ α, G ^ 90 ≤ W_α α
  hW_α_le : ∀ α, W_α α ≤ G ^ 102
  W_bar : ℝ
  hW_bar_eq : W_bar = 𝔼 α : A_idx, W_α α
  d_α : A_idx → ℝ
  hd_α_nn : ∀ α, 0 ≤ d_α α
  hd_α_ge : ∀ α, G ^ 6 ≤ d_α α
  hd_α_upper : ∀ α, d_α α ≤ G ^ 10
  hd_α_le : ∀ α, d_α α + h_star ≤ T_P
  d_bar : ℝ
  hd_bar_eq : d_bar = 𝔼 α : A_idx, d_α α
  ℓ_old : A_idx → LeafPath tree → ℝ
  hℓ_old_nn : ∀ α p, 0 ≤ ℓ_old α p
  hℓ_old_le : ∀ α p, ℓ_old α p ≤ G ^ 2
  b_L : ℕ → ℝ
  hb_L_eq : ∀ l, b_L l = (Module.finrank ℚ K : ℝ) * (W_bar - Real.log (P_mod l : ℝ))
  err : ℝ
  herr_nn : 0 ≤ err
  hε_decay : ε * G ^ 500 ≤ err
  -- 2. Independent environments and uniform-scale backgrounds
  EnvX_ty : Type
  [finiteX : Finite EnvX_ty]
  [nonemptyX : Nonempty EnvX_ty]
  EnvZ_ty : Type
  [finiteZ : Finite EnvZ_ty]
  [nonemptyZ : Nonempty EnvZ_ty]
  A_X : Env EnvX_ty
  A_Z : Env EnvZ_ty
  bg_X : ℝ → TwoBand.Calibration.Period.Background A_X
  bg_Z : ℝ → TwoBand.Calibration.Period.Background A_Z
  hbg_X_approx : ∀ s, (bg_X s).Approx K
  hbg_Z_approx : ∀ s, (bg_Z s).Approx K
  hbg_X_unif : ∀ δ > 0, ∃ a : Test K A_X, a.Taps ∧ ∀ s ≥ 0, (bg_X s).Close (a.scale s) (s * δ)
  hbg_Z_unif : ∀ δ > 0, ∃ a : Test K A_Z, a.Taps ∧ ∀ s ≥ 0, (bg_Z s).Close (a.scale s) (s * δ)
  -- 3. Leaf and primed signals, coordinate norms, and sharp leaf RMS bound
  x_leaf : Fin (k + r) → A_idx → LeafPath tree → Fin b_batch → EnvX_ty → 𝓞 K
  hx_leaf_typed : ∀ i α p d, A_X.Typed (ta.leafSec p) (x_leaf i α p d)
  z_leaf : Fin (k + r) → A_idx → LeafPath tree → Fin b_batch → EnvZ_ty → 𝓞 K
  hz_leaf_typed : ∀ i α p d, A_Z.Typed (ta.leafSec p) (z_leaf i α p d)
  x_prime : Fin (k + r) → A_idx → Fin b_batch → EnvX_ty → 𝓞 K
  hx_prime_typed : ∀ i α d, A_X.Typed I₀ (x_prime i α d)
  z_prime : Fin (k + r) → A_idx → Fin b_batch → EnvZ_ty → 𝓞 K
  hz_prime_typed : ∀ i α d, A_Z.Typed I₀ (z_prime i α d)
  H_norm : ℝ
  hH_norm_nn : 0 ≤ H_norm
  hH_norm_le : H_norm ≤ G ^ 105
  hx_leaf_norm : ∀ i α p d w (ρ : K →+* ℂ), ‖ρ (x_leaf i α p d w : K)‖ ≤ Real.exp H_norm
  hz_leaf_norm : ∀ i α p d w (ρ : K →+* ℂ), ‖ρ (z_leaf i α p d w : K)‖ ≤ Real.exp H_norm
  hx_prime_norm : ∀ i α d w (ρ : K →+* ℂ), ‖ρ (x_prime i α d w : K)‖ ≤ Real.exp H_norm
  hz_prime_norm : ∀ i α d w (ρ : K →+* ℂ), ‖ρ (z_prime i α d w : K)‖ ≤ Real.exp H_norm
  hx_rms : ∀ (i : Fin k) (α : A_idx) (p : LeafPath tree),
    (𝔼 d : Fin b_batch, 𝔼 ρ : K →+* ℂ,
      uniformAverage (fun w : EnvX_ty => ‖ρ (x_leaf (Fin.castAdd r i) α p d w : K)‖ ^ 2)) ≤
      (Real.exp (p.share * W_α α + (ℓ_old α p + leafWeight slots i p) / (Module.finrank ℚ K : ℝ) +
        OAI.NumberTheory.Beal.Width.sphereTerm K + slack + err)) ^ 2
  -- 4. Old-marker metadata and explicit `Test` decomposition
  OldIdx : A_idx → LeafPath tree → Type
  [fintypeOld : ∀ α p, Fintype (OldIdx α p)]
  old_g : ∀ α p, OldIdx α p → Gal(K/ℚ)
  old_D_nom : ∀ α p, OldIdx α p → Band
  allOldBands : Finset Band
  hallOld_mem : ∀ α p o, old_D_nom α p o ∈ allOldBands
  hallOld_card : (allOldBands.card : ℝ) ≤ G ^ 10
  hallOld_idx_card : ∀ α p, (Fintype.card (OldIdx α p) : ℝ) ≤ G ^ 10
  hallOld_freq : ∀ D ∈ allOldBands, κ₀ * Real.exp G ≤ D.lo
  hallOld_len : ∀ D ∈ allOldBands, D.len ≤ ((k : ℝ) + 2) * (Real.log G) ^ 8
  hold_sum_len : ∀ α p, (∑ o : OldIdx α p, (old_D_nom α p o).len) = ℓ_old α p
  T_old_marks_X : Test K A_X
  hT_old_marks_X_eq : T_old_marks_X =
    ∑ i : Fin (k + r), ∑ α : A_idx, ∑ p : LeafPath tree, ∑ d : Fin b_batch, ∑ o : OldIdx α p,
      Test.win (Win.marker (ta.leafSec p)
        (fun w => (runAut (old_g α p o)) (x_leaf i α p d w))
        (fun _ _ h => congrArg (runAut (old_g α p o)) (hx_leaf_typed i α p d h)))
        (enlargeBand ε hε_pos.le (old_D_nom α p o)) T_M
  T_curr_marks_X : Test K A_X
  hT_curr_marks_X_eq : T_curr_marks_X =
    ∑ i : Fin k, ∑ α : A_idx, ∑ p : LeafPath tree, ∑ d : Fin b_batch,
      ∑ u ∈ Finset.univ.filter (fun u : ι_s => (slots u).marked i p = true),
        Test.win (Win.marker (ta.leafSec p)
          (fun w => (runAut (slots u).g) (x_leaf (Fin.castAdd r i) α p d w))
          (fun _ _ h => congrArg (runAut (slots u).g) (hx_leaf_typed (Fin.castAdd r i) α p d h)))
          (enlargeBand ε hε_pos.le (((slots u).band.scale κ₀ hκ₀_pos).scale p.share p.share_pos)) T_M
  T_marks_X : Test K A_X
  hT_marks_X_eq : T_marks_X = T_old_marks_X + T_curr_marks_X
  hT_old_marks_X_fee : κ₀ * T_old_marks_X.fee / denom ≤ err
  T_marks_Z : Test K A_Z
  hT_marks_Z_eq : T_marks_Z =
    ∑ i : Fin (k + r), ∑ α : A_idx, ∑ p : LeafPath tree, ∑ d : Fin b_batch, ∑ o : OldIdx α p,
      Test.win (Win.marker (ta.leafSec p)
        (fun w => (runAut (old_g α p o)) (z_leaf i α p d w))
        (fun _ _ h => congrArg (runAut (old_g α p o)) (hz_leaf_typed i α p d h)))
        (enlargeBand ε hε_pos.le (old_D_nom α p o)) T_M
  hT_marks_Z_fee : κ₀ * T_marks_Z.fee / denom ≤ err
  T_pref_X : ℕ → Test K A_X
  hT_pref_X_eq : ∀ l, T_pref_X l =
    ∑ i : Fin (k + r), ∑ α : A_idx, ∑ d : Fin b_batch,
      Test.tap ⟨Cut.full I₀, x_prime i α d, hx_prime_typed i α d, P_mod l⟩ T_P
  T_basal_X : Test K A_X
  hT_basal_X_eq : T_basal_X =
    ∑ i : Fin (k + r), ∑ α : A_idx, ∑ d : Fin b_batch,
      Test.tap ⟨Cut.full I₀, x_prime i α d, hx_prime_typed i α d, 0⟩ (d_α α)
  T_base_X : ℕ → Test K A_X
  hT_base_X_eq : ∀ l, T_base_X l = T_marks_X + T_pref_X l + T_basal_X
  T_pref_Z : ℕ → Test K A_Z
  hT_pref_Z_eq : ∀ l, T_pref_Z l =
    ∑ i : Fin (k + r), ∑ α : A_idx, ∑ d : Fin b_batch,
      Test.tap ⟨Cut.full I₀, z_prime i α d, hz_prime_typed i α d, P_mod l⟩ T_P
  T_basal_Z : Test K A_Z
  hT_basal_Z_eq : T_basal_Z =
    ∑ i : Fin (k + r), ∑ α : A_idx, ∑ d : Fin b_batch,
      Test.tap ⟨Cut.full I₀, z_prime i α d, hz_prime_typed i α d, 0⟩ (d_α α)
  T_base_Z : ℕ → Test K A_Z
  hT_base_Z_eq : ∀ l, T_base_Z l = T_marks_Z + T_pref_Z l + T_basal_Z
  cap_old_marks : ℝ
  hcap_old_marks_eq : cap_old_marks =
    ∑ _i : Fin (k + r), ∑ α : A_idx, ∑ p : LeafPath tree, ∑ _d : Fin b_batch,
      (ta.leafSec p).mass * T_M * ∑ o : OldIdx α p, (enlargeBand ε hε_pos.le (old_D_nom α p o)).len
  cap_curr_marks : ℝ
  hcap_curr_marks_eq : cap_curr_marks =
    ∑ i : Fin k, ∑ _α : A_idx, ∑ p : LeafPath tree, ∑ _d : Fin b_batch,
      (ta.leafSec p).mass * T_M *
        ∑ u ∈ Finset.univ.filter (fun u : ι_s => (slots u).marked i p = true),
          (enlargeBand ε hε_pos.le (((slots u).band.scale κ₀ hκ₀_pos).scale p.share p.share_pos)).len
  -- 5. Theorem C (1): Marker jet supply on `x_prime` at arbitrary background scale `s ≥ 0`
  jet_supply_X_primed :
    ∀ {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} [L.WindowLaws]
      {Pr : Prism v.resPrime K} {b : Budget v.resPrime} {T : Frame L.series Pr b}
      (hReady : Ready T) {m : ℕ}, m ≤ b.shifts → ∀ (τ : Gal(K/ℚ)) {s : ℝ}, 0 ≤ s →
      ∀ (W : World L.series) (z : W.Val (fun _ => EnvX_ty)),
      W.Sees ((bg_X s).read L.series) z →
      ∀ {s_M : ℝ}, 0 ≤ s_M →
      W.Sees ((T_curr_marks_X.scale s_M).read L) z →
      ∀ (u : ι_s), (slots u).g = τ⁻¹ → ∀ (i : Fin k) (D : Band),
      D.scale (freq v κ m) (freq_pos hReady.pos) = (slots u).band.scale κ₀ hκ₀_pos →
      2 * (slots u).order i ≤ b.n →
      s_M * T_M / 3 ^ tree.height ≤ s * H_orig →
      ∀ (α : A_idx) (d : Fin b_batch),
        W.Has (T.jet I₀ (m, emb v τ) ((slots u).order i)
          (Strip.rect b D (s_M * T_M / 3 ^ tree.height))).raw
          (T.push W (fun i_u w => x_prime (Fin.castAdd r i) α d (z i_u w)))
  -- 6. Theorem C (2): Prior saturation on `X` and `Z`
  prior_sat_X : ∀ l < L_star + a_max,
    |(bg_X 1).net P.C (T_marks_X + T_pref_X l) / denom -
      ((cap_old_marks + cap_curr_marks) / denom +
        ((k + r : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * Real.log (P_mod l : ℝ) * T_P)| ≤ err
  prior_sat_Z : ∀ l < L_star + a_max,
    |(bg_Z 1).net P.C (T_marks_Z + T_pref_Z l) / denom -
      (cap_old_marks / denom +
        ((k + r : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * Real.log (P_mod l : ℝ) * T_P)| ≤ err
  -- 7. Theorem C (3): Pure test cost on difference forms `M_diff = [[I, -L_row], [0, I]]`
  pure_test_cost :
    let M_diff : Matrix (Fin (k + r)) (Fin (k + r)) (𝓞 K) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (diffFormMatrix L_row)
    ∀ (h_pure : Fin (k + r) → ℝ),
      ((∀ i, h_pure i ≤ h_star) ∧ Antitone h_pure ∧ ∀ i, 0 ≤ h_pure i) →
      let y_row (i : Fin (k + r)) (α : A_idx) (d : Fin b_batch) (w : EnvX_ty) : 𝓞 K :=
        ∑ j : Fin (k + r), M_diff i j * x_prime j α d w
      let hy : ∀ i α d, A_X.Typed I₀ (y_row i α d) := fun i α d _ _ h0 =>
        Finset.sum_congr rfl fun j _ => congrArg (M_diff i j * ·) (hx_prime_typed j α d h0)
      let T_row_pure : Test K A_X :=
        ∑ i : Fin (k + r), ∑ α : A_idx, ∑ d : Fin b_batch,
          Test.tap ⟨Cut.full I₀, y_row i α d, hy i α d, 0⟩ (d_α α + h_pure i)
      |𝔼 l : Fin L_star,
        (((bg_X 1).net P.C (T_base_X l.val + T_row_pure) -
            (bg_X 1).net P.C (T_base_X l.val)) / denom -
          (predictor M_diff (scaleX K (rowWeight slots)) (b_L l.val) h_pure -
            ∑ j : Fin r, h_pure (Fin.natAdd k j) * pivotWidth L_row slots j))| ≤ err
  -- 8. Theorem C (4): Mixed test cost uniformly over unimodular `M₀` with `‖ρ (M₀ i j)‖ ≤ G`
  mixed_test_cost :
    ∀ (M₀ : Matrix (Fin (k + r)) (Fin (k + r)) (𝓞 K)),
      IsUnit M₀.det → (∀ (ρ : K →+* ℂ) i j, ‖ρ (M₀ i j : K)‖ ≤ G) →
      ∀ (h_mix : Fin (k + r) → ℝ),
        ((∀ i, h_mix i ≤ h_star) ∧ Antitone h_mix ∧ ∀ i, 0 ≤ h_mix i) →
        let xz_row (i : Fin (k + r)) (α : A_idx) (d : Fin b_batch) (w : EnvX_ty × EnvZ_ty) : 𝓞 K :=
          ∑ j : Fin (k + r), M₀ i j * (x_prime j α d w.1 + z_prime j α d w.2)
        let hxz : ∀ i α d, (A_X.prod A_Z).Typed I₀ (xz_row i α d) := fun i α d _ _ h0 =>
          Finset.sum_congr rfl fun j _ =>
            congrArg (M₀ i j * ·) (congrArg₂ (· + ·) (hx_prime_typed j α d h0.1) (hz_prime_typed j α d h0.2))
        let T_row_mixed : Test K (A_X.prod A_Z) :=
          ∑ i : Fin (k + r), ∑ α : A_idx, ∑ d : Fin b_batch,
            Test.tap ⟨Cut.full I₀, xz_row i α d, hxz i α d, 0⟩ (d_α α + h_mix i)
        |𝔼 l : Fin L_star,
          (((bgProd (bg_X 1) (bg_Z 1)).net P.C
              ((T_base_X l.val).pull Env.local_fst + (T_base_Z l.val).pull Env.local_snd + T_row_mixed) -
            ((bg_X 1).net P.C (T_base_X l.val) + (bg_Z 1).net P.C (T_base_Z l.val))) / denom -
            predictor M₀ (scaleX K (rowWeight slots)) (b_L l.val) h_mix)| ≤ err
  -- 9. Theorem C (5): Reserve thermal agreement, prefix extension, and intermediate shortfall
  reserve_thermal : ∀ (v : FinPlace K), ∀ l < L_star + a_max,
    |(bg_Z 1).net P.C (T_base_Z l) - (bg_Z 1).net (P.W v κ₀) (T_base_Z l)| / denom ≤ err
  reserve_prefix_ext : ∀ (v : FinPlace K) (a₀ : ℕ), 1 ≤ a₀ → a₀ ≤ a_max →
    |𝔼 l : Fin L_star,
      (((bg_Z 1).net (P.W v κ₀) (T_base_Z (l.val + a₀)) -
          (bg_Z 1).net (P.W v κ₀) (T_base_Z l.val)) / denom -
        ((k + r : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) *
          Real.log ((P_mod (l.val + a₀) : ℝ) / (P_mod l.val : ℝ)) * (T_P - d_bar))| ≤ err
  reserve_shortfall : ∀ (v : FinPlace K) (l a₀ M_mid : ℕ),
    l + a₀ < L_star + a_max → P_mod l ∣ M_mid → M_mid ∣ P_mod (l + a₀) →
    let T_mid : Test K A_Z :=
      ∑ i : Fin (k + r), ∑ α : A_idx, ∑ d : Fin b_batch,
        Test.tap ⟨Cut.full I₀, z_prime i α d, hz_prime_typed i α d, M_mid⟩ T_P
    let ℓQ : ℝ := ((k + r : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) *
      Real.log ((M_mid : ℝ) / (P_mod l : ℝ)) * (T_P - d_bar)
    let ℓF : ℝ := ((k + r : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) *
      Real.log ((P_mod (l + a₀) : ℝ) / (P_mod l : ℝ)) * (T_P - d_bar)
    0 ≤ ℓQ - ((bg_Z 1).net (P.W v κ₀) (T_base_Z l + T_mid) - (bg_Z 1).net (P.W v κ₀) (T_base_Z l)) / denom ∧
    ℓQ - ((bg_Z 1).net (P.W v κ₀) (T_base_Z l + T_mid) - (bg_Z 1).net (P.W v κ₀) (T_base_Z l)) / denom ≤
      ℓF - ((bg_Z 1).net (P.W v κ₀) (T_base_Z (l + a₀)) - (bg_Z 1).net (P.W v κ₀) (T_base_Z l)) / denom

attribute [instance] CalibratedSystem.fintypeA CalibratedSystem.nonemptyA
  CalibratedSystem.neZeroB CalibratedSystem.neZeroL CalibratedSystem.finiteX
  CalibratedSystem.nonemptyX CalibratedSystem.finiteZ CalibratedSystem.nonemptyZ
  CalibratedSystem.fintypeOld

end CalibratedSystemDef

/-! ## Section 2 · Active Slot Filtering, Canonical Alphabet, & Block-Diagonal Pure Identities -/

section ActiveSlotsAndAlphabet

variable {K : Type} [Field K] [NumberField K]

/-- Subtype of active marking slots (those marking at least one `(i, p)`). -/
abbrev ActSlot {ι_s : Type*} {tree : GateTree} {k : ℕ}
    (slots : ι_s → MarkingSlot K tree k) : Type _ :=
  {u : ι_s // ∃ i p, (slots u).marked i p = true}

/-- Restriction of `slots` to active marking slots. -/
def actSlots {ι_s : Type*} {tree : GateTree} {k : ℕ}
    (slots : ι_s → MarkingSlot K tree k) : ActSlot slots → MarkingSlot K tree k :=
  fun u => slots u.1

lemma actSlots_disj {ι_s : Type*} {tree : GateTree} {k : ℕ}
    (slots : ι_s → MarkingSlot K tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ)) :
    ∀ u₁ u₂ : ActSlot slots, u₁ ≠ u₂ → (actSlots slots u₁).g = (actSlots slots u₂).g →
      Disjoint ((actSlots slots u₁).band : Set ℝ) ((actSlots slots u₂).band : Set ℝ) :=
  fun u₁ u₂ hne hg => hdisj u₁.1 u₂.1 (fun h => hne (Subtype.ext h)) hg

lemma patternOfSlots_actSlots {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k e : ℕ}
    (σ : Fin e ≃ Gal(K/ℚ)) (slots : ι_s → MarkingSlot K tree k) :
    patternOfSlots σ (actSlots slots) = patternOfSlots σ slots := by
  funext ⟨p, j_e⟩ s
  unfold patternOfSlots
  by_cases hs : 0 < s ∧ s ≤ k
  · rw [dite_eq_left hs, dite_eq_left hs]
    ext B
    constructor
    · intro hB
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨_, hg, hmk⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_image.mpr ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hg, hmk⟩⟩, rfl⟩
    · intro hB
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨_, hg, hmk⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_image.mpr ⟨⟨u, ⟨⟨s - 1, by omega⟩, p, hmk⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hg, hmk⟩⟩, rfl⟩
  · rw [dite_eq_right hs, dite_eq_right hs]

lemma patternOfSlots_zero {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k e : ℕ}
    (σ : Fin e ≃ Gal(K/ℚ)) (slots : ι_s → MarkingSlot K tree k)
    (l : LeafPath tree × Fin e) : patternOfSlots σ slots l 0 = ∅ := rfl

lemma patternOfSlots_apart {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k e : ℕ}
    (σ : Fin e ≃ Gal(K/ℚ)) (slots : ι_s → MarkingSlot K tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (l : LeafPath tree × Fin e) (s : ℕ) (_ : s ≤ k) :
    TwoBand.Calibration.Period.PatternInput.Apart (patternOfSlots σ slots l s) := by
  unfold TwoBand.Calibration.Period.PatternInput.Apart patternOfSlots
  by_cases hs : 0 < s ∧ s ≤ k
  · rw [dite_eq_left hs]
    intro D₁ hD₁ D₂ hD₂ hne
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hD₁)
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hD₂)
    obtain ⟨_, hg₁, _⟩ := Finset.mem_filter.mp hu₁
    obtain ⟨_, hg₂, _⟩ := Finset.mem_filter.mp hu₂
    exact hdisj u₁ u₂ (fun h => hne (by rw [h])) (hg₁.trans hg₂.symm)
  · rw [dite_eq_right hs]; simp

lemma sum_filter_actSlots {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k : ℕ}
    {Z : Type*} [AddCommMonoid Z] (slots : ι_s → MarkingSlot K tree k)
    (i : Fin k) (p : LeafPath tree) (f : MarkingSlot K tree k → Z) :
    (∑ u ∈ Finset.univ.filter (fun u : ActSlot slots => (actSlots slots u).marked i p = true),
      f (actSlots slots u)) =
    ∑ u ∈ Finset.univ.filter (fun u : ι_s => (slots u).marked i p = true), f (slots u) := by
  refine Finset.sum_bij (fun u _ => u.1)
    (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun u hu => ⟨⟨u, ⟨i, p, (Finset.mem_filter.mp hu).2⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩)
    (fun _ _ => rfl)

lemma leafWeight_actSlots {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k : ℕ}
    (slots : ι_s → MarkingSlot K tree k) (i : Fin k) (p : LeafPath tree) :
    leafWeight (actSlots slots) i p = leafWeight slots i p := by
  unfold leafWeight
  simpa only [Finset.sum_filter] using
    sum_filter_actSlots slots i p (fun s => s.band.len)

lemma rowWeight_actSlots {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k : ℕ}
    (slots : ι_s → MarkingSlot K tree k) :
    rowWeight (actSlots slots) = rowWeight slots := by
  funext i; unfold rowWeight
  exact Finset.sum_congr rfl fun p _ => leafWeight_actSlots slots i p

lemma pivotWidth_actSlots {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k r : ℕ}
    (L_row : Fin k → Fin r → 𝓞 K) (slots : ι_s → MarkingSlot K tree k) (j : Fin r) :
    pivotWidth L_row (actSlots slots) j = pivotWidth L_row slots j := by
  unfold pivotWidth
  symm
  refine Finset.sum_bij_ne_zero
    (fun u _ hne => ⟨u, by
      by_contra hall
      push Not at hall
      apply hne
      have hord0 : (slots u).order = 0 := by
        funext i; unfold MarkingSlot.order
        exact Finset.sum_eq_zero fun p _ => by simp [hall i p]
      have hsum0 : ∑ a ∈ Finset.Icc 1 tree.numLeaves,
          (pivotInd L_row (slots u).order a j : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have hpiv0 : pivotInd L_row (slots u).order a j = 0 := by
          unfold pivotInd
          have hbot : layerSpace L_row (slots u).order a = ⊥ := by
            unfold layerSpace
            rw [Submodule.span_eq_bot]
            rintro _ ⟨i, hi, rfl⟩
            have hi0 : (slots u).order i = 0 := congrFun hord0 i
            simp only [Set.mem_ofPred_eq, hi0] at hi
            omega
          rw [hbot, bot_inf_eq, bot_inf_eq, finrank_bot, Nat.sub_self]
        simp [hpiv0]
      simp [hsum0]⟩)
    (fun _ _ _ => Finset.mem_univ _)
    (fun _ _ _ _ _ _ h => congrArg Subtype.val h)
    (fun u _ hu => ⟨u.1, Finset.mem_univ _, hu, Subtype.ext rfl⟩)
    (fun _ _ _ => rfl)

lemma factorScale_actSlots {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k n : ℕ}
    (slots : ι_s → MarkingSlot K tree k) (𝒜 : TensorAlphabet k) (ord : Fin n ≃ 𝒜.Letter)
    (built : Bool) (D₀ : ℝ) :
    factorScale (actSlots slots) 𝒜 ord built D₀ = factorScale slots 𝒜 ord built D₀ := by
  funext c
  unfold factorScale
  split_ifs with h1 h2
  · rfl
  · congr 2
    unfold letterPatternLen
    rw [rowWeight_actSlots]
  · rfl

lemma actSlots_lo_nonneg {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k e L J M R : ℕ}
    {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ} {σ : Fin e ≃ Gal(K/ℚ)}
    (slots : ι_s → MarkingSlot K tree k)
    (U : CorrectedAssembly (patternOfSlots σ (actSlots slots)) k L J bad
      (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (u : ActSlot slots) :
    0 ≤ θ + Real.log (actSlots slots u).band.lo := by
  obtain ⟨i, p, hmk⟩ := u.2
  let j_e : Fin e := σ.symm (actSlots slots u).g
  have hD_mem : (actSlots slots u).band ∈
      patternOfSlots σ (actSlots slots) (p, j_e) (i.val + 1) := by
    unfold patternOfSlots
    have hi : 0 < i.val + 1 ∧ i.val + 1 ≤ k := ⟨Nat.succ_pos _, i.isLt⟩
    rw [dite_eq_left hi]
    have hi_eq : (⟨i.val + 1 - 1, by omega⟩ : Fin k) = i := Fin.ext (Nat.add_sub_cancel _ _)
    exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨(σ.apply_symm_apply _).symm, by rw [hi_eq]; exact hmk⟩⟩, rfl⟩
  have hex := (U.Z.actual (p, j_e) (i.val + 1) i.isLt).1
  have hst : θ + Real.log (actSlots slots u).band.lo ∈
      ((U.Z.P (p, j_e)).pat (i.val + 1)).starts := by
    rw [hex]; exact Finset.mem_image.mpr ⟨_, hD_mem, rfl⟩
  exact (((U.Z.P (p, j_e)).pat (i.val + 1)).bounds _ hst).1

/-- Canonical `2(k + r)`-letter alphabet `𝒜_D = (X, Z)` for Theorem C:
- `0 .. k - 1`: marked main letters (`sym = i + 1`, `isRes = false`)
- `k .. k + r - 1`: unmarked main letters (`sym = 0`, `isRes = false`)
- `k + r .. 2(k + r) - 1`: reserve letters (`sym = 0`, `isRes = true`). -/
def thmCAlphabetD (k r : ℕ) [NeZero (k + r)] : TensorAlphabet k where
  Letter := Fin ((k + r) + (k + r))
  fintype := inferInstance
  nonempty := ⟨⟨0, Nat.add_pos_left (NeZero.pos (k + r)) (k + r)⟩⟩
  sym := fun idx => if h : idx.val < k then ⟨idx.val + 1, by omega⟩ else 0
  isRes := fun idx => decide (k + r ≤ idx.val)
  res_sym := fun idx h => by
    have hge : k + r ≤ idx.val := decide_eq_true_eq.mp h
    exact dite_eq_right (by omega)

/-- Pure `X`-only alphabet of size `k + r` (top half of `thmCAlphabetD k r`). -/
def thmCAlphabetX (k r : ℕ) [NeZero (k + r)] : TensorAlphabet k where
  Letter := Fin (k + r)
  fintype := inferInstance
  nonempty := ⟨⟨0, NeZero.pos (k + r)⟩⟩
  sym := fun idx => if h : idx.val < k then ⟨idx.val + 1, by omega⟩ else 0
  isRes := fun _ => false
  res_sym := fun _ h => absurd h (by decide)

/-- Pure `Z`-only reserve alphabet of size `k + r` (bottom half of `thmCAlphabetD k r`). -/
def thmCAlphabetZ (k r : ℕ) [NeZero (k + r)] : TensorAlphabet k where
  Letter := Fin (k + r)
  fintype := inferInstance
  nonempty := ⟨⟨0, NeZero.pos (k + r)⟩⟩
  sym := fun _ => 0
  isRes := fun _ => true
  res_sym := fun _ _ => rfl

lemma thmCAlphabetD_factorScale_inl {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k r : ℕ}
    [NeZero (k + r)] (slots : ι_s → MarkingSlot K tree k) (D₀ : ℝ) (j : Fin (k + r)) :
    factorScale slots (thmCAlphabetD k r) (Equiv.refl _) true D₀ (finSumFinEquiv (.inl j)) =
      scaleX K (rowWeight slots) j := by
  unfold factorScale scaleX
  have hnotRes : ¬ ((thmCAlphabetD k r).isRes (finSumFinEquiv (.inl j)) = true) := by
    change ¬ (decide (k + r ≤ (Fin.castAdd (k + r) j).val) = true)
    rw [Fin.val_castAdd, decide_eq_true_eq]
    exact not_le.mpr j.isLt
  change (if (thmCAlphabetD k r).isRes (finSumFinEquiv (.inl j)) = true then Real.exp (-D₀)
    else if true = true ∧ 0 < ((thmCAlphabetD k r).sym (finSumFinEquiv (.inl j))).val then
      Real.exp (letterPatternLen slots (thmCAlphabetD k r) (finSumFinEquiv (.inl j)) / (Module.finrank ℚ K : ℝ))
    else 1) = _
  rw [ite_eq_right hnotRes]
  cases hj : finSumFinEquiv.symm j with
  | inl i =>
    have heq : j = Fin.castAdd r i := by
      have h := (Equiv.symm_apply_eq finSumFinEquiv).mp hj
      simpa [finSumFinEquiv_apply_left] using h
    subst heq
    have hsym : (thmCAlphabetD k r).sym (finSumFinEquiv (.inl (Fin.castAdd r i))) =
        ⟨i.val + 1, by omega⟩ := by
      change (if h : (Fin.castAdd (k + r) (Fin.castAdd r i)).val < k then
        (⟨(Fin.castAdd (k + r) (Fin.castAdd r i)).val + 1, by omega⟩ : Fin (k + 1)) else 0) = _
      rw [dite_eq_left (by simp [i.isLt])]
      apply Fin.ext; simp
    have hpos : true = true ∧ 0 < ((thmCAlphabetD k r).sym
        (finSumFinEquiv (.inl (Fin.castAdd r i)))).val := by
      rw [hsym]; exact ⟨rfl, Nat.succ_pos _⟩
    rw [ite_eq_left hpos]
    congr 2
    unfold letterPatternLen
    rw [dite_eq_left hpos.2]
    congr 1
    apply Fin.ext
    change ((thmCAlphabetD k r).sym (finSumFinEquiv (.inl (Fin.castAdd r i)))).val - 1 = i.val
    rw [hsym]
    exact Nat.add_sub_cancel _ _
  | inr j_r =>
    have heq : j = Fin.natAdd k j_r := by
      have h := (Equiv.symm_apply_eq finSumFinEquiv).mp hj
      simpa [finSumFinEquiv_apply_right] using h
    subst heq
    have hsym : (thmCAlphabetD k r).sym (finSumFinEquiv (.inl (Fin.natAdd k j_r))) = 0 := by
      change (if h : (Fin.castAdd (k + r) (Fin.natAdd k j_r)).val < k then _ else 0) = 0
      simp only [Fin.val_castAdd, Fin.val_natAdd]
      exact dite_eq_right (by omega)
    have hnpos : ¬ (true = true ∧ 0 < ((thmCAlphabetD k r).sym
        (finSumFinEquiv (.inl (Fin.natAdd k j_r)))).val) := by
      rw [hsym]; simp
    exact ite_eq_right hnpos

lemma thmCAlphabetD_factorScale_inr {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k r : ℕ}
    [NeZero (k + r)] (slots : ι_s → MarkingSlot K tree k) (D₀ : ℝ) (j : Fin (k + r)) :
    factorScale slots (thmCAlphabetD k r) (Equiv.refl _) true D₀ (finSumFinEquiv (.inr j)) =
      Real.exp (-D₀) := by
  unfold factorScale
  have hres : (thmCAlphabetD k r).isRes ((Equiv.refl _) (finSumFinEquiv (.inr j))) = true := by
    dsimp only [thmCAlphabetD, Equiv.refl_apply, finSumFinEquiv_apply_right, Fin.val_natAdd]
    exact decide_eq_true (Nat.le_add_right _ _)
  exact ite_eq_left hres

/-- Block-diagonal Gram-Schmidt distance identity: for `M_pure = fromBlocks M₀ 0 0 1`,
`gammaJ M_pure (S_X ⊕ S_Z) (inl j) = gammaJ M₀ S_X j`. -/
lemma gammaJ_fromBlocks_diag_inl {n : ℕ} (M₀ : Matrix (Fin n) (Fin n) (𝓞 K))
    (S_X S_Z : Fin n → ℝ) (j : Fin n) :
    let M_pure : Matrix (Fin (n + n)) (Fin (n + n)) (𝓞 K) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀ 0 0 1)
    let S_all : Fin (n + n) → ℝ := fun idx =>
      match finSumFinEquiv.symm idx with
      | .inl l => S_X l
      | .inr l => S_Z l
    gammaJ M_pure S_all (finSumFinEquiv (.inl j)) = gammaJ M₀ S_X j := by
  intro M_pure S_all
  unfold gammaJ
  refine Finset.sum_congr rfl fun ρ _ => congrArg Real.log ?_
  unfold gsDist
  -- Every scaled row `i < inl j` is supported strictly on `.inl l` and equals `scaledRow M₀ S_X`!
  let M₀_ρ : Matrix (Fin n) (Fin n) ℂ := M₀.map fun x => ρ (x : K)
  let M_ρ : Matrix (Fin (n + n)) (Fin (n + n)) ℂ := M_pure.map fun x => ρ (x : K)
  have hrow_inl (i : Fin n) (l : Fin n) :
      scaledRow M_ρ S_all (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl l)) =
        scaledRow M₀_ρ S_X i l := by
    simp only [scaledRow, M_ρ, M_pure, M₀_ρ, S_all, Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁]
  have hrow_inr (i : Fin n) (l : Fin n) :
      scaledRow M_ρ S_all (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inr l)) = 0 := by
    simp only [scaledRow, M_ρ, M_pure, Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, map_zero, zero_mul]
  -- Embed `EuclideanSpace ℂ (Fin n)` isometrically into `EuclideanSpace ℂ (Fin (n + n))` on `.inl`!
  let embL : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + n)) :=
    { toFun := fun v => WithLp.toLp 2 fun idx =>
        match finSumFinEquiv.symm idx with | .inl l => v l | .inr _ => 0
      map_add' := fun u v => by
        ext idx; simp only [PiLp.add_apply]; cases finSumFinEquiv.symm idx <;> simp
      map_smul' := fun c v => by
        ext idx; simp only [PiLp.smul_apply, RingHom.id_apply]; cases finSumFinEquiv.symm idx <;> simp
      norm_map' := fun v => by
        have hsq : ‖(WithLp.toLp 2 fun idx : Fin (n + n) =>
            match finSumFinEquiv.symm idx with | .inl l => v l | .inr _ => (0 : ℂ))‖ ^ 2 =
            ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            ← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
          simp only [Equiv.symm_apply_apply, norm_zero, zero_pow two_ne_zero,
            Finset.sum_const_zero, add_zero]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hemb_row (i : Fin n) :
      embL (scaledRow M₀_ρ S_X i) = scaledRow M_ρ S_all (finSumFinEquiv (.inl i)) := by
    ext idx
    dsimp only [embL, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    cases hidx : finSumFinEquiv.symm idx with
    | inl l =>
      have heq : idx = finSumFinEquiv (.inl l) := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx
      subst heq
      exact (hrow_inl i l).symm
    | inr l =>
      have heq : idx = finSumFinEquiv (.inr l) := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx
      subst heq
      exact (hrow_inr i l).symm
  have hspan : prevRowSpan M_ρ S_all (finSumFinEquiv (.inl j)) =
      (prevRowSpan M₀_ρ S_X j).map embL.toLinearMap := by
    unfold prevRowSpan
    rw [Submodule.map_span]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨⟨idx, hlt⟩, rfl⟩
      have hval : idx.val < j.val := hlt
      let i : Fin n := ⟨idx.val, hval.trans j.isLt⟩
      have hidx_eq : idx = finSumFinEquiv (.inl i) := Fin.ext rfl
      refine ⟨scaledRow M₀_ρ S_X i, ⟨⟨i, hval⟩, rfl⟩, ?_⟩
      dsimp only
      rw [hidx_eq]
      exact hemb_row i
    · rintro ⟨_, ⟨⟨i, hlt⟩, rfl⟩, rfl⟩
      exact ⟨⟨finSumFinEquiv (.inl i), hlt⟩, (hemb_row i).symm⟩
  -- Prove `‖gsVec M_ρ S_all (inl j)‖ = ‖gsVec M₀_ρ S_X j‖` via `starProjection`!
  have hgs_eq : ‖gsVec M_ρ S_all (finSumFinEquiv (.inl j))‖ = ‖gsVec M₀_ρ S_X j‖ := by
    let p₀ : EuclideanSpace ℂ (Fin n) := (prevRowSpan M₀_ρ S_X j).starProjection (scaledRow M₀_ρ S_X j)
    let p₁ : EuclideanSpace ℂ (Fin (n + n)) :=
      (prevRowSpan M_ρ S_all (finSumFinEquiv (.inl j))).starProjection
        (scaledRow M_ρ S_all (finSumFinEquiv (.inl j)))
    have hp₀_mem : embL p₀ ∈ prevRowSpan M_ρ S_all (finSumFinEquiv (.inl j)) := by
      rw [hspan]; exact Submodule.mem_map_of_mem (Submodule.starProjection_apply_mem _ _)
    have horth : ∀ w ∈ prevRowSpan M_ρ S_all (finSumFinEquiv (.inl j)),
        @inner ℂ _ _ (scaledRow M_ρ S_all (finSumFinEquiv (.inl j)) - embL p₀) w = 0 := by
      intro w hw
      rw [hspan] at hw
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hw
      change @inner ℂ _ _ (scaledRow M_ρ S_all (finSumFinEquiv (.inl j)) - embL p₀) (embL u) = 0
      rw [← hemb_row j, ← map_sub, embL.inner_map_map]
      rw [inner_eq_zero_symm]
      exact Submodule.inner_right_of_mem_orthogonal hu
        (Submodule.sub_starProjection_mem_orthogonal _)
    have hp_eq : p₁ = embL p₀ := by
      have hsub_mem : p₁ - embL p₀ ∈ prevRowSpan M_ρ S_all (finSumFinEquiv (.inl j)) :=
        Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) hp₀_mem
      have hsub_orth : p₁ - embL p₀ ∈ (prevRowSpan M_ρ S_all (finSumFinEquiv (.inl j)))ᗮ := by
        rw [show p₁ - embL p₀ = (scaledRow M_ρ S_all (finSumFinEquiv (.inl j)) - embL p₀) -
            (scaledRow M_ρ S_all (finSumFinEquiv (.inl j)) - p₁) by abel]
        exact Submodule.sub_mem _
          (Submodule.mem_orthogonal _ _ |>.mpr fun w hw => by rw [inner_eq_zero_symm]; exact horth w hw)
          (Submodule.sub_starProjection_mem_orthogonal _)
      have h0 : p₁ - embL p₀ = 0 :=
        inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hsub_mem hsub_orth)
      exact sub_eq_zero.mp h0
    unfold gsVec
    change ‖scaledRow M_ρ S_all (finSumFinEquiv (.inl j)) - p₁‖ = ‖scaledRow M₀_ρ S_X j - p₀‖
    rw [hp_eq, ← hemb_row j, ← map_sub, embL.norm_map]
  exact hgs_eq

/-- Block-diagonal pure pivot identity on `𝒜_D = (X, Z)`: for `M_pure = fromBlocks M_diff 0 0 1`,
`factorPivotCount slots 𝒜_D id true M_pure (inl j)` equals `0` on `j = inl i_k` and
`pivotWidth L_row slots j_r` on `j = inr j_r`! -/
lemma pure_block_pivot_identity {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k r : ℕ}
    [NeZero (k + r)] (L_row : Fin k → Fin r → 𝓞 K) (slots : ι_s → MarkingSlot K tree k)
    (hind : ∀ u : ι_s, IndepOnOrder L_row (slots u).order) :
    let M_diff : Matrix (Fin (k + r)) (Fin (k + r)) (𝓞 K) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (diffFormMatrix L_row)
    let M_pure : Matrix (Fin ((k + r) + (k + r))) (Fin ((k + r) + (k + r))) (𝓞 K) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M_diff 0 0 1)
    (∀ i : Fin k,
      factorPivotCount slots (thmCAlphabetD k r) (Equiv.refl _) true M_pure
        (finSumFinEquiv (.inl (finSumFinEquiv (.inl i)))) = 0) ∧
    (∀ j : Fin r,
      factorPivotCount slots (thmCAlphabetD k r) (Equiv.refl _) true M_pure
        (finSumFinEquiv (.inl (finSumFinEquiv (.inr j)))) = pivotWidth L_row slots j) := by
  intro M_diff M_pure
  -- Compare directly with `pure_test_pivot_identity` on `thmCAlphabetX k r`!
  have hX := pure_test_pivot_identity L_row slots hind (thmCAlphabetX k r) (Equiv.refl _)
    (fun i => by
      change (if h : (Fin.castAdd r i).val < k then
        (⟨(Fin.castAdd r i).val + 1, by omega⟩ : Fin (k + 1)) else 0) = _
      rw [dite_eq_left (by simp [i.isLt])]
      apply Fin.ext; simp)
    (fun j => by
      change (if h : (Fin.natAdd k j).val < k then
        (⟨(Fin.natAdd k j).val + 1, by omega⟩ : Fin (k + 1)) else 0) = 0
      exact dite_eq_right (by simp))
  -- Show `factorPivotCount` of `M_pure` on `𝒜_D` at `inl idx` equals `factorPivotCount` of `M_diff` on `𝒜_X` at `idx`!
  have hdet_diff : IsUnit M_diff.det := by
    have h1 : (diffFormMatrix L_row).det = 1 := by
      unfold diffFormMatrix; simp
    have h2 : M_diff.det = (diffFormMatrix L_row).det := Matrix.det_reindex_self _ _
    rw [h2, h1]; exact isUnit_one
  have hcmp (idx : Fin (k + r)) :
      factorPivotCount slots (thmCAlphabetD k r) (Equiv.refl _) true M_pure (finSumFinEquiv (.inl idx)) =
        factorPivotCount slots (thmCAlphabetX k r) (Equiv.refl _) true M_diff idx := by
    let n := k + r
    let M_diff_K : Matrix (Fin n) (Fin n) K := M_diff.map (algebraMap (𝓞 K) K)
    let M_pure_K : Matrix (Fin (n + n)) (Fin (n + n)) K := M_pure.map (algebraMap (𝓞 K) K)
    have hu_diff : IsUnit M_diff_K.det := by
      have hm : M_diff_K.det = algebraMap (𝓞 K) K M_diff.det := by
        change ((algebraMap (𝓞 K) K).mapMatrix M_diff).det = _; rw [← RingHom.map_det]
      rw [hm]; exact hdet_diff.map _
    have hMp_eq : M_pure_K = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M_diff_K 0 0 1) := by
      ext a b
      simp only [M_pure_K, M_pure, M_diff_K, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b <;> simp [Matrix.fromBlocks, Matrix.one_apply]
    have hMp_inv : M_pure_K⁻¹ = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M_diff_K⁻¹ 0 0 1) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hMp_eq]
      have hmul :
          Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M_diff_K 0 0 (1 : Matrix (Fin n) (Fin n) K)) *
            Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M_diff_K⁻¹ 0 0 (1 : Matrix (Fin n) (Fin n) K)) =
          Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks M_diff_K 0 0 (1 : Matrix (Fin n) (Fin n) K) *
              Matrix.fromBlocks M_diff_K⁻¹ 0 0 (1 : Matrix (Fin n) (Fin n) K)) := by
        simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      rw [hmul, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
        Matrix.mul_nonsing_inv M_diff_K hu_diff, Matrix.fromBlocks_one]
      ext a b; simp [Matrix.reindex_apply, Matrix.one_apply]
    have hMp_invT : M_pure_K⁻¹ᵀ = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M_diff_K⁻¹ᵀ 0 0 1) := by
      simp only [hMp_inv, Matrix.transpose_reindex, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        Matrix.transpose_one]
    unfold factorPivotCount
    refine Finset.sum_congr rfl fun u _ => congrArg ((slots u).band.len * ·) ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [lastPivot_eq, lastPivot_eq]
    congr 1
    refine propext ⟨?_, ?_⟩
    · rintro ⟨v, hv, hvan, hne⟩
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
      have hw_Z : ∀ l : Fin n, w (finSumFinEquiv (.inr l)) = 0 := by
        unfold markedSubspace at hw
        rw [ite_eq_left rfl] at hw
        refine Submodule.span_induction ?_ (fun _ => rfl)
          (fun _ _ _ _ hx hy l => by rw [Pi.add_apply, hx l, hy l, add_zero])
          (fun _ _ _ hx l => by rw [Pi.smul_apply, hx l, smul_zero]) hw
        rintro _ ⟨i0, hi0, rfl⟩ l
        refine Pi.single_eq_of_ne ?_ _
        rintro rfl
        have hpos : 0 < ((thmCAlphabetD k r).sym (finSumFinEquiv (.inr l))).val := hi0.1
        have hsym0 : (thmCAlphabetD k r).sym (finSumFinEquiv (.inr l)) = 0 := by
          dsimp only [thmCAlphabetD, finSumFinEquiv_apply_right, Fin.val_natAdd]
          exact dite_eq_right (by omega)
        rw [hsym0] at hpos; exact Nat.lt_irrefl 0 hpos
      let wX : Fin n → K := fun l => w (finSumFinEquiv (.inl l))
      have hwX_mem : wX ∈ markedSubspace (slots u) (thmCAlphabetX k r) (Equiv.refl _) true a := by
        unfold markedSubspace at hw ⊢
        rw [ite_eq_left rfl] at hw ⊢
        refine Submodule.span_induction
          (p := fun w' _ => (fun l : Fin n => w' (finSumFinEquiv (.inl l))) ∈
            Submodule.span K ((fun c : Fin n => Pi.single c (1 : K)) ''
              {c : Fin n | letterMarkedAt (slots u) (thmCAlphabetX k r) a ((Equiv.refl _) c)}))
          ?_ (by change (0 : Fin n → K) ∈ _; exact Submodule.zero_mem _)
          (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
          (fun c _ _ hx => Submodule.smul_mem _ c hx) hw
        rintro _ ⟨i0, hi0, rfl⟩
        cases hi : finSumFinEquiv.symm i0 with
        | inl l =>
          have heq : i0 = finSumFinEquiv (.inl l) := (Equiv.symm_apply_eq finSumFinEquiv).mp hi
          subst heq
          have hpi : (fun m : Fin n => Pi.single (M := fun _ : Fin (n + n) => K)
              (finSumFinEquiv (m := n) (n := n) (.inl l)) (1 : K)
              (finSumFinEquiv (m := n) (n := n) (.inl m))) = Pi.single l (1 : K) := by
            funext m; by_cases hm : m = l
            · subst hm; simp
            · rw [Pi.single_eq_of_ne (fun h => hm (Sum.inl.inj (finSumFinEquiv.injective h))),
                Pi.single_eq_of_ne hm]
          rw [hpi]
          refine Submodule.subset_span ⟨l, ?_, rfl⟩
          exact hi0
        | inr l =>
          have heq : i0 = finSumFinEquiv (.inr l) := (Equiv.symm_apply_eq finSumFinEquiv).mp hi
          subst heq
          have hpos : 0 < ((thmCAlphabetD k r).sym (finSumFinEquiv (.inr l))).val := hi0.1
          have hsym0 : (thmCAlphabetD k r).sym (finSumFinEquiv (.inr l)) = 0 := by
            dsimp only [thmCAlphabetD, finSumFinEquiv_apply_right, Fin.val_natAdd]
            exact dite_eq_right (by omega)
          rw [hsym0] at hpos; exact (Nat.lt_irrefl 0 hpos).elim
      have hmul_inl (l : Fin n) :
          (M_pure_K⁻¹ᵀ.mulVecLin w) (finSumFinEquiv (.inl l)) = (M_diff_K⁻¹ᵀ.mulVecLin wX) l := by
        change (M_pure_K⁻¹ᵀ *ᵥ w) (finSumFinEquiv (.inl l)) = (M_diff_K⁻¹ᵀ *ᵥ wX) l
        rw [hMp_invT]
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
        simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, wX]
      refine ⟨M_diff_K⁻¹ᵀ.mulVecLin wX, Submodule.mem_map_of_mem hwX_mem, ?_, ?_⟩
      · intro j' hj'; rw [← hmul_inl j']; exact hvan (finSumFinEquiv (.inl j')) hj'
      · rw [← hmul_inl idx]; exact hne
    · rintro ⟨v, hv, hvan, hne⟩
      obtain ⟨wX, hwX, rfl⟩ := Submodule.mem_map.mp hv
      let w : Fin (n + n) → K := fun idx' =>
        match finSumFinEquiv.symm idx' with | .inl l => wX l | .inr _ => 0
      have hw_mem : w ∈ markedSubspace (slots u) (thmCAlphabetD k r) (Equiv.refl _) true a := by
        unfold markedSubspace at hwX ⊢
        rw [ite_eq_left rfl] at hwX ⊢
        refine Submodule.span_induction
          (p := fun w' _ => (fun idx' : Fin (n + n) =>
              match finSumFinEquiv.symm idx' with | .inl l => w' l | .inr _ => (0 : K)) ∈
            Submodule.span K ((fun c : Fin (n + n) => Pi.single c (1 : K)) ''
              {c : Fin (n + n) | letterMarkedAt (slots u) (thmCAlphabetD k r) a ((Equiv.refl _) c)}))
          ?_ (by
            have h0 : (fun idx' : Fin (n + n) =>
                match finSumFinEquiv.symm idx' with | .inl l => (0 : Fin n → K) l | .inr _ => (0 : K)) = 0 := by
              funext idx'; cases finSumFinEquiv.symm idx' <;> rfl
            rw [h0]; exact Submodule.zero_mem _)
          (fun x y _ _ hx hy => by
            have hadd : (fun idx' : Fin (n + n) =>
                match finSumFinEquiv.symm idx' with | .inl l => (x + y) l | .inr _ => (0 : K)) =
                (fun idx' => match finSumFinEquiv.symm idx' with | .inl l => x l | .inr _ => (0 : K)) +
                (fun idx' => match finSumFinEquiv.symm idx' with | .inl l => y l | .inr _ => (0 : K)) := by
              funext idx'
              simp only [Pi.add_apply]
              cases finSumFinEquiv.symm idx'
              · rfl
              · exact (add_zero (0 : K)).symm
            rw [hadd]; exact Submodule.add_mem _ hx hy)
          (fun c x _ hx => by
            have hsm : (fun idx' : Fin (n + n) =>
                match finSumFinEquiv.symm idx' with | .inl l => (c • x) l | .inr _ => (0 : K)) =
                c • (fun idx' => match finSumFinEquiv.symm idx' with | .inl l => x l | .inr _ => (0 : K)) := by
              funext idx'
              simp only [Pi.smul_apply]
              cases finSumFinEquiv.symm idx'
              · rfl
              · exact (smul_zero c).symm
            rw [hsm]; exact Submodule.smul_mem _ c hx) hwX
        rintro _ ⟨l, hl, rfl⟩
        have hpi : (fun idx' : Fin (n + n) =>
            match finSumFinEquiv.symm idx' with | .inl m => Pi.single (M := fun _ => K) l (1 : K) m | .inr _ => 0) =
            Pi.single (finSumFinEquiv (.inl l)) (1 : K) := by
          funext idx'
          cases hi : finSumFinEquiv.symm idx' with
          | inl m =>
            have heq : idx' = finSumFinEquiv (.inl m) := (Equiv.symm_apply_eq finSumFinEquiv).mp hi
            subst heq
            dsimp only
            by_cases hm : m = l
            · subst hm; simp
            · rw [Pi.single_eq_of_ne hm, Pi.single_eq_of_ne (fun h => hm (Sum.inl.inj (finSumFinEquiv.injective h)))]
          | inr m =>
            have heq : idx' = finSumFinEquiv (.inr m) := (Equiv.symm_apply_eq finSumFinEquiv).mp hi
            subst heq
            dsimp only
            rw [Pi.single_eq_of_ne (fun h => by cases finSumFinEquiv.injective h)]
        rw [hpi]
        refine Submodule.subset_span ⟨finSumFinEquiv (.inl l), ?_, rfl⟩
        exact hl
      have hmul_inl (l : Fin n) :
          (M_pure_K⁻¹ᵀ.mulVecLin w) (finSumFinEquiv (.inl l)) = (M_diff_K⁻¹ᵀ.mulVecLin wX) l := by
        change (M_pure_K⁻¹ᵀ *ᵥ w) (finSumFinEquiv (.inl l)) = (M_diff_K⁻¹ᵀ *ᵥ wX) l
        rw [hMp_invT]
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
        simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, w]
      have hmul_inr (l : Fin n) :
          (M_pure_K⁻¹ᵀ.mulVecLin w) (finSumFinEquiv (.inr l)) = 0 := by
        change (M_pure_K⁻¹ᵀ *ᵥ w) (finSumFinEquiv (.inr l)) = 0
        rw [hMp_invT]
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
        simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, w, mul_zero]
      refine ⟨M_pure_K⁻¹ᵀ.mulVecLin w, Submodule.mem_map_of_mem hw_mem, ?_, ?_⟩
      · intro idx' hlt
        cases hi : finSumFinEquiv.symm idx' with
        | inl l =>
          have heq : idx' = finSumFinEquiv (.inl l) := (Equiv.symm_apply_eq finSumFinEquiv).mp hi
          subst heq; rw [hmul_inl l]; exact hvan l hlt
        | inr l =>
          have heq : idx' = finSumFinEquiv (.inr l) := (Equiv.symm_apply_eq finSumFinEquiv).mp hi
          subst heq; exact hmul_inr l
      · rw [hmul_inl idx]; exact hne
  exact ⟨fun i => (hcmp _).trans (hX.1 i), fun j => (hcmp _).trans (hX.2 j)⟩

/-! ### Unclipped Marker Jet Supply (`lem:C1-marker` without `D.hi * T_top ≤ b.energy`) -/

private lemma strip_gate_leaf_left_any {p : Nat.Primes} {b : Budget p}
    (a : OAI.NumberTheory.Beal.Angle) (D : Band) {h : ℝ} (hh : 0 ≤ h) :
    Strip.Gate a (Strip.rect b (a.leaf D) h) ⊥ (Strip.rect b D (h / 3)) := by
  intro r₁ r₂ r hr _ hr₁ _
  rw [Strip.bot_apply, mul_zero, add_zero]
  have hrect_out := (Strip.le_rect (b := b) (D := D) (by linarith only [hh] : 0 ≤ h / 3)).mp le_rfl
  by_cases hrD : r ∈ D
  · have hr₁_mem : r₁ ∈ a.leaf D := by
      have h1 : (1 - a.η) / 2 * D.lo ≤ (1 - a.η) / 2 * r :=
        mul_le_mul_of_nonneg_left hrD.1 (by linarith only [a.small])
      have h2 : (1 + a.η) / 2 * r < (1 + a.η) / 2 * D.hi :=
        mul_lt_mul_of_pos_left hrD.2 (by linarith only [a.pos])
      exact ⟨h1.trans hr₁.1, hr₁.2.trans_lt h2⟩
    have hr1_pos : 0 < r₁ := lt_of_lt_of_le (a.leaf D).pos hr₁_mem.1
    have hv1 : (Strip.rect b (a.leaf D) h) r₁ = min h (b.energy / r₁) := by
      change (Strip.clip b ((a.leaf D).up 0 h) _).val r₁ = _
      rw [Strip.clip_apply hr1_pos, Band.up_of_mem _ _ _ hr₁_mem, max_eq_right hh]
    rw [hv1]
    rcases le_total h (b.energy / r₁) with hle | hge
    · rw [min_eq_left hle]
      have hvo : (Strip.rect b D (h / 3)) r ≤ h / 3 := hrect_out.2 r hr
      have hr1_ge : r / 3 ≤ r₁ := by nlinarith [hr₁.1, a.small]
      calc r * (Strip.rect b D (h / 3)) r ≤ r * (h / 3) := mul_le_mul_of_nonneg_left hvo hr.le
        _ = (r / 3) * h := by ring
        _ ≤ r₁ * h := mul_le_mul_of_nonneg_right hr1_ge hh
    · rw [min_eq_right hge, mul_div_cancel₀ _ hr1_pos.ne']
      exact (Strip.rect b D (h / 3)).low hr
  · rw [hrect_out.1 hrD, mul_zero]
    have hr₁_nn : 0 ≤ r₁ := le_trans (mul_nonneg (by linarith only [a.small]) hr.le) hr₁.1
    exact mul_nonneg hr₁_nn (Strip.nonneg _ _)

private lemma strip_gate_leaf_right_any {p : Nat.Primes} {b : Budget p}
    (a : OAI.NumberTheory.Beal.Angle) (D : Band) {h : ℝ} (hh : 0 ≤ h) :
    Strip.Gate a ⊥ (Strip.rect b (a.leaf D) h) (Strip.rect b D (h / 3)) := by
  intro r₁ r₂ r hr _ _ hr₂
  rw [Strip.bot_apply, mul_zero, zero_add]
  have hrect_out := (Strip.le_rect (b := b) (D := D) (by linarith only [hh] : 0 ≤ h / 3)).mp le_rfl
  by_cases hrD : r ∈ D
  · have hr₂_mem : r₂ ∈ a.leaf D := by
      have h1 : (1 - a.η) / 2 * D.lo ≤ (1 - a.η) / 2 * r :=
        mul_le_mul_of_nonneg_left hrD.1 (by linarith only [a.small])
      have h2 : (1 + a.η) / 2 * r < (1 + a.η) / 2 * D.hi :=
        mul_lt_mul_of_pos_left hrD.2 (by linarith only [a.pos])
      exact ⟨h1.trans hr₂.1, hr₂.2.trans_lt h2⟩
    have hr2_pos : 0 < r₂ := lt_of_lt_of_le (a.leaf D).pos hr₂_mem.1
    have hv2 : (Strip.rect b (a.leaf D) h) r₂ = min h (b.energy / r₂) := by
      change (Strip.clip b ((a.leaf D).up 0 h) _).val r₂ = _
      rw [Strip.clip_apply hr2_pos, Band.up_of_mem _ _ _ hr₂_mem, max_eq_right hh]
    rw [hv2]
    rcases le_total h (b.energy / r₂) with hle | hge
    · rw [min_eq_left hle]
      have hvo : (Strip.rect b D (h / 3)) r ≤ h / 3 := hrect_out.2 r hr
      have hr2_ge : r / 3 ≤ r₂ := by nlinarith [hr₂.1, a.small]
      calc r * (Strip.rect b D (h / 3)) r ≤ r * (h / 3) := mul_le_mul_of_nonneg_left hvo hr.le
        _ = (r / 3) * h := by ring
        _ ≤ r₂ * h := mul_le_mul_of_nonneg_right hr2_ge hh
    · rw [min_eq_right hge, mul_div_cancel₀ _ hr2_pos.ne']
      exact (Strip.rect b D (h / 3)).low hr
  · rw [hrect_out.1 hrD, mul_zero]
    have hr₂_nn : 0 ≤ r₂ := le_trans (mul_nonneg (by linarith only [a.small]) hr.le) hr₂.1
    exact mul_nonneg hr₂_nn (Strip.nonneg _ _)

private theorem jet_propagate_unclipped {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {q : ℕ} [NeZero q] {δ : 𝓞 K}
    {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {H : ℝ} {leaf : (p : LeafPath t) → X → BatchRing K q δ}
    {Aux : Type} [Finite Aux] [Nonempty Aux] {auxEnv : Env Aux}
    {ch : ShadowChain A Aux auxEnv} {out : X × Aux → BatchRing K q δ}
    (hts : IsTreeShadow A δ ta H leaf ch out)
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
    {b : Budget v.resPrime} {P : Prism v.resPrime K} (T : Frame L.series P b)
    {slot : Slot v.resPrime K} (hslot : slot.1 ≤ b.shifts)
    {s : ℝ} (hs : 0 ≤ s) (W : World L.series) (z : W.Val (fun _ => X × Aux))
    (hz : W.Sees (ch.read L.series s) z)
    (hη_pos : 0 < η) (hη_lt : η < 1)
    (ord : LeafPath t → ℕ) (hord : 2 * (∑ l : LeafPath t, ord l) ≤ b.n)
    (D : Band) {h_root : ℝ} (hh0 : 0 ≤ h_root) (hhH : h_root ≤ s * H)
    (hleaf_jet : ∀ (l : LeafPath t) (k : Fin q),
      W.Has (T.jet (ta.leafSec l) slot (ord l)
        (Strip.rect b (leafBand hη_pos hη_lt l.depth D) (3 ^ l.depth * h_root))).raw
        (T.push W (fun i w => (leaf l (z i w).1).coeff k))) :
    ∀ k : Fin q,
      W.Has (T.jet sec slot (∑ l : LeafPath t, ord l) (Strip.rect b D h_root)).raw
        (T.push W (fun i w => (out (z i w)).coeff k)) := by
  induction hts generalizing D h_root with
  | leaf ta H leaf hleaf =>
    intro k
    cases ta
    have huniv : (Finset.univ : Finset (LeafPath .leaf)) = {.here} := by
      ext l; cases l; simp
    have hsum : ∑ l : LeafPath .leaf, ord l = ord .here := by rw [huniv, Finset.sum_singleton]
    have h0 := hleaf_jet .here k
    rw [hsum]
    simpa [TreeAngle.leafSec, LeafPath.depth, leafBand_zero] using h0
  | @node l r η' a hη tl tr hall H leaf AuxL' AuxR' Aux' _ _ _ _ _ _ auxEnvL' auxEnvR' auxEnv'
      chL' chR' ch' outL' outR' out' sl sr projL projR hout hseesL hseesR htap ihl ihr =>
    intro k
    set jL : ℕ := ∑ pl : LeafPath l, ord (.left pl)
    set jR : ℕ := ∑ pr : LeafPath r, ord (.right pr)
    have hsum_ord : ∑ pl : LeafPath (.node l r), ord pl = jL + jR := by
      rw [Fintype.sum_equiv (LeafPath.nodeEquiv l r) _
        (fun s => match s with | .inl pl => ord (.left pl) | .inr pr => ord (.right pr))
        (fun pl => by cases pl <;> rfl), Fintype.sum_sum_type]
    have hj : 2 * (jL + jR) ≤ b.n := by rwa [← hsum_ord]
    have h3h0 : 0 ≤ 3 * h_root := by linarith only [hh0]
    have h3hH : 3 * h_root ≤ s * (3 * H) := by linarith only [hhH]
    have hL_jet : ∀ i : Fin q,
        W.Has (T.jet a.left slot jL (Strip.rect b (a.leaf D) (3 * h_root))).raw
          (T.push W (fun i' w => (outL' ((z i' w).1, projL (z i' w).2)).coeff i)) :=
      ihl (fun i' w => ((z i' w).1, projL (z i' w).2)) (hseesL L.series hs W z hz)
        hη_pos hη_lt (fun pl => ord (.left pl)) (by omega) (a.leaf D) h3h0 h3hH
        (fun pl m => by
          have h0 := hleaf_jet (.left pl) m
          have hband : leafBand hη_pos hη_lt pl.depth (a.leaf D) =
              leafBand hη_pos hη_lt (pl.depth + 1) D := leafBand_leaf hη_pos hη_lt pl.depth D a hη
          have hht : (3 : ℝ) ^ pl.depth * (3 * h_root) = 3 ^ (pl.depth + 1) * h_root := by
            rw [pow_succ]; ring
          rw [hband, hht]
          exact h0)
    have hR_jet : ∀ j : Fin q,
        W.Has (T.jet a.right slot jR (Strip.rect b (a.leaf D) (3 * h_root))).raw
          (T.push W (fun i' w => (outR' ((z i' w).1, projR (z i' w).2)).coeff j)) :=
      ihr (fun i' w => ((z i' w).1, projR (z i' w).2)) (hseesR L.series hs W z hz)
        hη_pos hη_lt (fun pr => ord (.right pr)) (by omega) (a.leaf D) h3h0 h3hH
        (fun pr m => by
          have h0 := hleaf_jet (.right pr) m
          have hband : leafBand hη_pos hη_lt pr.depth (a.leaf D) =
              leafBand hη_pos hη_lt (pr.depth + 1) D := leafBand_leaf hη_pos hη_lt pr.depth D a hη
          have hht : (3 : ℝ) ^ pr.depth * (3 * h_root) = 3 ^ (pr.depth + 1) * h_root := by
            rw [pow_succ]; ring
          rw [hband, hht]
          exact h0)
    have hgateL : Strip.Gate a (Strip.rect b (a.leaf D) (3 * h_root)) ⊥ (Strip.rect b D h_root) := by
      have hg : Strip.Gate a (Strip.rect b (a.leaf D) (3 * h_root)) ⊥
          (Strip.rect b D ((3 * h_root) / 3)) :=
        strip_gate_leaf_left_any (b := b) a D h3h0
      rwa [mul_div_cancel_left₀ h_root (by norm_num : (3 : ℝ) ≠ 0)] at hg
    have hgateR : Strip.Gate a ⊥ (Strip.rect b (a.leaf D) (3 * h_root)) (Strip.rect b D h_root) := by
      have hg : Strip.Gate a ⊥ (Strip.rect b (a.leaf D) (3 * h_root))
          (Strip.rect b D ((3 * h_root) / 3)) :=
        strip_gate_leaf_right_any (b := b) a D h3h0
      rwa [mul_div_cancel_left₀ h_root (by norm_num : (3 : ℝ) ≠ 0)] at hg
    have hterm : ∀ i j : Fin q,
        W.Supplies (output a) (T.jet a.mid slot (jL + jR) (Strip.rect b D h_root))
          (T.push W (fun i' w => BatchRing.twist q δ k i j *
            ((outL' ((z i' w).1, projL (z i' w).2)).coeff i *
              (outR' ((z i' w).1, projR (z i' w).2)).coeff j))) := by
      intro i j
      have hmul := TwoBand.Jets.gate_add T (s := slot) hslot hj hgateL hgateR (hL_jet i) (hR_jet j)
      have hpush_mul : T.push W (fun i' w => (outL' ((z i' w).1, projL (z i' w).2)).coeff i) *
          T.push W (fun i' w => (outR' ((z i' w).1, projR (z i' w).2)).coeff j) =
          T.push W (fun i' w => (outL' ((z i' w).1, projL (z i' w).2)).coeff i *
            (outR' ((z i' w).1, projR (z i' w).2)).coeff j) :=
        (map_mul (T.push W) _ _).symm
      rw [hpush_mul] at hmul
      exact (hmul.mul_const (T.stable_jet a.mid slot (jL + jR) (Strip.rect b D h_root))
        (fun i' => T.global i' (BatchRing.twist q δ k i j))).congr
        (.of_forall fun i' => funext fun w => (map_mul (T.global i') _ _).symm)
    have hprod_sup :
        W.Supplies (output a) (T.jet a.mid slot (jL + jR) (Strip.rect b D h_root))
          (T.push W (fun i' w =>
            (outL' ((z i' w).1, projL (z i' w).2) * outR' ((z i' w).1, projR (z i' w).2)).coeff k)) := by
      have hsum_s :
          W.Supplies (output a) (T.jet a.mid slot (jL + jR) (Strip.rect b D h_root))
            (∑ i : Fin q, ∑ j : Fin q, T.push W (fun i' w => BatchRing.twist q δ k i j *
              ((outL' ((z i' w).1, projL (z i' w).2)).coeff i *
                (outR' ((z i' w).1, projR (z i' w).2)).coeff j))) :=
        Finset.sum_induction _
          (fun v => W.Supplies (output a) (T.jet a.mid slot (jL + jR) (Strip.rect b D h_root)) v)
          (fun _ _ h₁ h₂ => h₁.add h₂) World.has_zero fun i _ =>
          Finset.sum_induction _
            (fun v => W.Supplies (output a) (T.jet a.mid slot (jL + jR) (Strip.rect b D h_root)) v)
            (fun _ _ h₁ h₂ => h₁.add h₂) World.has_zero fun j _ => hterm i j
      have hsum_eq :
          (∑ i : Fin q, ∑ j : Fin q, T.push W (fun i' w => BatchRing.twist q δ k i j *
              ((outL' ((z i' w).1, projL (z i' w).2)).coeff i *
                (outR' ((z i' w).1, projR (z i' w).2)).coeff j))) =
          T.push W (fun i' w =>
            (outL' ((z i' w).1, projL (z i' w).2) * outR' ((z i' w).1, projR (z i' w).2)).coeff k) := by
        simp_rw [← map_sum]
        congr 1; funext i' w
        simp only [Finset.sum_apply, BatchRing.mul_coeff]
      rwa [hsum_eq] at hsum_s
    have hceil : (T.jet a.mid slot (jL + jR) (Strip.rect b D h_root)).raw ≤
        Probe.tap (up (s * H)) :=
      (T.ceil_jet a.mid slot (jL + jR)
        ((Strip.le_rect hh0).mp le_rfl).2).mono hhH
    have hty_out : W.Typed a.mid (T.push W (fun i' w => (out' (z i' w)).coeff k)) :=
      hz.assigns.typed (f := fun i' y => T.global i' ((out' y).coeff k))
        (.of_forall fun _ _ _ h => by dsimp only; rw [hout h])
    have hdiff_mask : W.Has (Probe.mask (I := a.all) a.mid 0 (up (s * H)))
        (T.push W (fun i' w => (outL' ((z i' w).1, projL (z i' w).2) *
            outR' ((z i' w).1, projR (z i' w).2)).coeff k) -
          T.push W (fun i' w => (out' (z i' w)).coeff k)) := by
      have hm := (htap L.series hs W z hz k).send (fun i' => (T.global i').toAddMonoidHom)
        (fun _ _ => by simp)
      exact hm.congr (.of_forall fun i' => funext fun w => by
        simp [Frame.push, Pi.sub_apply, map_sub])
    rw [hsum_ord]
    exact (World.has_focus_iff a.mid_le hceil hty_out hdiff_mask).mp hprod_sup

theorem lem_C1_marker_finished_primed_scaled_unclipped [Profiles]
    {Y : Type} [Fintype Y] {Z : Type} [Fintype Z]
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
    (hprof : ∀ j ∈ s_set, ∀ p, marked p = true → ∀ d : Fin a.q,
      L.RealizesProfile W (.full (ta.leafSec p))
        (rise 0 T_top (enlargeBand ε (le_trans (by have := ta.η_pos; positivity) hε_tree)
          (D.scale (p.share * freq v κ m)
            (mul_pos (by unfold LeafPath.share; positivity) (freq_pos hReady.pos))) : Set ℝ))
        (fun i w => (runAut τ⁻¹) ((x'.R (idx j p d)).z (z i w).1)))
    (k : Fin a.q) :
    W.Has (T.jet I (m, emb v τ) (∑ p : LeafPath tree, if marked p then 1 else 0)
      (Strip.rect b D (T_top / 3 ^ tree.height))).raw
      (T.push W (fun i w => ∑ j ∈ s_set, c j * rb.out (z i w) (j, k))) := by
  have hη_pos : 0 < η := ta.η_pos
  have hη_small : η ≤ 1 / 10 := ta.η_small
  have hη_lt : η < 1 := by linarith only [hη_small]
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε_tree
  have h3pow_pos : (0 : ℝ) < 3 ^ tree.height := by positivity
  have hh0 : 0 ≤ T_top / 3 ^ tree.height := div_nonneg hT0 h3pow_pos.le
  let D_leaf (p : LeafPath tree) : Band :=
    enlargeBand ε hε0 (D.scale (p.share * freq v κ m)
      (mul_pos (by unfold LeafPath.share; positivity) (freq_pos hReady.pos)))
  let f_prof (p : LeafPath tree) : ℝ → ℝ := rise 0 T_top (D_leaf p : Set ℝ)
  refine lem_C1_marker_primed T s_set c (fun j i w k' => rb.out (z i w) (j, k')) (fun j hj => ?_) k
  have hch_j := (rb.projects j).2 L.series s W z hsee_ch
  have hleaf_typed := TwoBand.Calibration.Period.input_typed a.δ x'.R (idx j) a.S.M ta (hsec j)
  refine jet_propagate_unclipped (rb.packet j).realizes T hm hs W
    (fun i w => ((z i w).1, rb.proj j (z i w).2)) hch_j hη_pos hη_lt
    (fun p => if marked p then 1 else 0) hord D hh0 hTH ?_
  intro p k'
  by_cases hmk : marked p = true
  · simp only [hmk, ↓reduceIte]
    have hε_l : 2 * (p.depth : ℝ) * η ≤ ε := by
      have hd : (p.depth : ℝ) ≤ (tree.height : ℝ) := Nat.cast_le.mpr p.depth_le_height
      nlinarith
    have hsub := leafBand_le_enlarge hη_pos hη_small p.depth D hε_l
    set g_l : Strip b := Strip.rect b (leafBand hη_pos hη_lt p.depth D)
      (3 ^ p.depth * (T_top / 3 ^ tree.height))
    have hgl_nonneg : 0 ≤ 3 ^ p.depth * (T_top / 3 ^ tree.height) := by positivity
    have hgl_le_T : 3 ^ p.depth * (T_top / 3 ^ tree.height) ≤ T_top := by
      have hpow : (3 : ℝ) ^ p.depth ≤ (3 : ℝ) ^ tree.height :=
        pow_le_pow_right₀ (by norm_num) p.depth_le_height
      calc 3 ^ p.depth * (T_top / 3 ^ tree.height)
          ≤ 3 ^ tree.height * (T_top / 3 ^ tree.height) := mul_le_mul_of_nonneg_right hpow hh0
        _ = T_top := mul_div_cancel₀ _ h3pow_pos.ne'
    have hreal : L.RealizesProfile W (.full (ta.leafSec p)) (f_prof p)
        (τ⁻¹ • (fun i w => (TwoBand.Calibration.Period.input a.δ x'.R (idx j) a.S.M p (z i w).1).coeff k')) := by
      have hrad : Profile.Radial 0 (f_prof p) := ((D_leaf p).window_up 0 T_top).toRadial
      have hterm (d : Fin a.q) :
          L.RealizesProfile W (.full (ta.leafSec p)) (f_prof p)
            ((runAut τ⁻¹ (a.S.M p k' d)) •
              fun i w => runAut τ⁻¹ ((x'.R (idx j p d)).z (z i w).1)) :=
        (hprof j hj p hmk d).smul hrad (runAut τ⁻¹ (a.S.M p k' d))
      have hsum := ScaledModel.RealizesProfile.sum (s := Finset.univ) (fun d _ => hterm d)
      refine hsum.congr (.of_forall fun i => funext fun w => ?_)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        TwoBand.Calibration.Period.input, Matrix.mulVec, dotProduct]
      change ∑ d : Fin a.q, (runAut τ⁻¹) (a.S.M p k' d) *
          (runAut τ⁻¹) ((x'.R (idx j p d)).z (z i w).1) =
        τ⁻¹ • ∑ d : Fin a.q, a.S.M p k' d * (x'.R (idx j p d)).z (z i w).1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      change (runAut τ⁻¹) (a.S.M p k' d) * (runAut τ⁻¹) ((x'.R (idx j p d)).z (z i w).1) =
        (runAut τ⁻¹) (a.S.M p k' d * (x'.R (idx j p d)).z (z i w).1)
      rw [map_mul]
    have hsup := hReady.of_realizesProfile hm hreal ((D_leaf p).window_up 0 T_top) (g := g_l) fun r hr => by
      have hrect := (Strip.le_rect (b := b) (D := leafBand hη_pos hη_lt p.depth D) hgl_nonneg).mp le_rfl
      by_cases hr_mem : r ∈ leafBand hη_pos hη_lt p.depth D
      · have hr_enl : r ∈ enlargeBand ε hε0 (D.scale ((1 / 2 : ℝ) ^ p.depth) (by positivity)) :=
          hsub hr_mem
        have hr_scaled : freq v κ m * r ∈ D_leaf p := by
          have hfpos := freq_pos (v := v) (m := m) hReady.pos
          constructor
          · change Real.exp (-ε) * (p.share * freq v κ m * D.lo) ≤ freq v κ m * r
            have hlo : Real.exp (-ε) * ((1 / 2 : ℝ) ^ p.depth * D.lo) ≤ r := hr_enl.1
            have hmul := mul_le_mul_of_nonneg_left hlo hfpos.le
            have heq : freq v κ m * (Real.exp (-ε) * ((1 / 2 : ℝ) ^ p.depth * D.lo)) =
                Real.exp (-ε) * (p.share * freq v κ m * D.lo) := by
              unfold LeafPath.share; ring
            linarith only [hmul, heq]
          · change freq v κ m * r < Real.exp ε * (p.share * freq v κ m * D.hi)
            have hhi : r < Real.exp ε * ((1 / 2 : ℝ) ^ p.depth * D.hi) := hr_enl.2
            have hmul := mul_lt_mul_of_pos_left hhi hfpos
            have heq : freq v κ m * (Real.exp ε * ((1 / 2 : ℝ) ^ p.depth * D.hi)) =
                Real.exp ε * (p.share * freq v κ m * D.hi) := by
              unfold LeafPath.share; ring
            linarith only [hmul, heq]
        have hdom : T_top ≤ f_prof p (freq v κ m * r) := by
          dsimp only [f_prof, rise]
          have hr' : freq v κ m * r ∈ (D_leaf p : Set ℝ) := hr_scaled
          rw [ite_eq_left hr']
          exact le_max_right _ _
        exact (hrect.2 r hr).trans (hgl_le_T.trans hdom)
      · rw [hrect.1 hr_mem]
        exact ((D_leaf p).window_up 0 T_top).le (mul_pos (freq_pos hReady.pos) hr)
    exact World.supplies_full.mp hsup
  · rw [ite_eq_right (fun h => absurd h hmk), T.jet_zero (ta.leafSec p) (s := (m, emb v τ)) hm,
      BProbe.raw_bot]
    exact World.has_tap.mpr
      ⟨hch_j.assigns.typed (f := fun i y => T.global i ((TwoBand.Calibration.Period.input a.δ x'.R (idx j) a.S.M p y.1).coeff k'))
          (.of_forall fun _ _ _ h => by dsimp only; rw [hleaf_typed p h.1]),
        hch_j.assigns.zero.map fun i y => T.global i ((TwoBand.Calibration.Period.input a.δ x'.R (idx j) a.S.M p y.1).coeff k')⟩

end ActiveSlotsAndAlphabet

/-! ## Section 3 · Asymptotic Parameter Bundle (`ThmCParams` & `exists_thmCParams`) -/

section AsymptoticParams

/-- Elementary helper: `C * x^d * exp (-c * (log x)^m) ≤ δ` eventually for `m ≥ 2`, `c > 0`, `δ > 0`. -/
private lemma eventually_pow_mul_exp_neg_log_pow (C : ℝ) (d m : ℕ) (hm : 2 ≤ m) {c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ l : ℕ in atTop, C * (l : ℝ) ^ d * Real.exp (-c * (Real.log (l : ℝ)) ^ m) ≤ δ := by
  have ht_top : Tendsto (fun l : ℕ => Real.log (l : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ l : ℕ in atTop, (1 : ℝ) ≤ Real.log (l : ℝ) :=
    ht_top.eventually (eventually_ge_atTop 1)
  have h2 : ∀ᶠ l : ℕ in atTop, (max 0 C + 1) / δ ≤ Real.exp (Real.log (l : ℝ)) := by
    have h := (Real.tendsto_exp_atTop.comp ht_top).eventually (eventually_ge_atTop ((max 0 C + 1) / δ))
    exact h
  have h3 : ∀ᶠ l : ℕ in atTop, ((d : ℝ) + 1) / c ≤ Real.log (l : ℝ) :=
    ht_top.eventually (eventually_ge_atTop (((d : ℝ) + 1) / c))
  filter_upwards [eventually_ge_atTop 1, h1, h2, h3] with l hl hlog1 hexp1 hlog_big
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  set t := Real.log (l : ℝ)
  have ht_pow : t ^ 2 ≤ t ^ m := pow_le_pow_right₀ hlog1 hm
  have hcm : ((d : ℝ) + 1) * t ≤ c * t ^ m := by
    have hmul : (d : ℝ) + 1 ≤ c * t := ((div_le_iff₀ hc).mp hlog_big).trans_eq (mul_comm t c)
    calc ((d : ℝ) + 1) * t ≤ (c * t) * t := mul_le_mul_of_nonneg_right hmul (by linarith only [hlog1])
      _ = c * t ^ 2 := by ring
      _ ≤ c * t ^ m := mul_le_mul_of_nonneg_left ht_pow hc.le
  have hpow_eq : (l : ℝ) ^ d = Real.exp ((d : ℝ) * t) := by
    rw [Real.exp_nat_mul, Real.exp_log hl_pos]
  have hC_le : C ≤ max 0 C + 1 := by linarith only [le_max_right (0 : ℝ) C]
  have hC_nn : 0 ≤ max 0 C + 1 := by linarith only [le_max_left (0 : ℝ) C]
  have hprod_le : (max 0 C + 1) * (l : ℝ) ^ d * Real.exp (-c * t ^ m) ≤ δ := by
    rw [hpow_eq, mul_assoc, ← Real.exp_add]
    have hexp_le : Real.exp ((d : ℝ) * t + -c * t ^ m) ≤ Real.exp (-t) :=
      Real.exp_le_exp.mpr (by linarith only [hcm])
    calc (max 0 C + 1) * Real.exp ((d : ℝ) * t + -c * t ^ m)
        ≤ (max 0 C + 1) * Real.exp (-t) := mul_le_mul_of_nonneg_left hexp_le hC_nn
      _ = (max 0 C + 1) / Real.exp t := by rw [Real.exp_neg, div_eq_mul_inv]
      _ ≤ δ := by
        rw [div_le_iff₀ (Real.exp_pos t)]
        exact ((div_le_iff₀ hδ).mp hexp1).trans_eq (mul_comm (Real.exp t) δ)
  calc C * (l : ℝ) ^ d * Real.exp (-c * t ^ m)
      ≤ (max 0 C + 1) * (l : ℝ) ^ d * Real.exp (-c * t ^ m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (by positivity)) (Real.exp_pos _).le
    _ ≤ δ := hprod_le

/-- Elementary helper: `C * (log l)^m ≤ (l : ℝ)^α` eventually for any `α > 0`. -/
private lemma eventually_log_pow_le_rpow (C : ℝ) (m : ℕ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ l : ℕ in atTop, C * (Real.log (l : ℝ)) ^ m ≤ (l : ℝ) ^ α := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have ht := (tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [ht.eventually (eventually_ge_atTop C)] with l hl
    simpa only [pow_zero, mul_one, Function.comp_apply] using hl
  · have hlo : (fun x : ℝ => (Real.log x) ^ m) =o[atTop] (fun x : ℝ => x ^ α) := by
      have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < α / (m : ℝ) by positivity)
      have hpow := h1.pow hm_pos
      have hbase : ∀ᶠ x : ℝ in atTop, (x ^ (α / (m : ℝ))) ^ m = x ^ α := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hx]),
          div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm_pos.ne')]
      refine hpow.trans_isBigO (Asymptotics.IsBigO.of_bound 1 ?_)
      filter_upwards [eventually_ge_atTop (1 : ℝ), hbase] with x hx hb
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hb]
    have hC_pos : 0 < max 1 |C| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hev : ∀ᶠ l : ℕ in atTop,
        ‖(Real.log (l : ℝ)) ^ m‖ ≤ 1 / max 1 |C| * ‖(l : ℝ) ^ α‖ :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (hlo.bound (show (0 : ℝ) < 1 / max 1 |C| by positivity))
    filter_upwards [eventually_ge_atTop 1, hev] with l hl hb
    have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hlog_nn : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg hl_ge1
    have hrp_nn : 0 ≤ (l : ℝ) ^ α := by positivity
    rw [Real.norm_of_nonneg (pow_nonneg hlog_nn m), Real.norm_of_nonneg hrp_nn] at hb
    have hC_le : C ≤ max 1 |C| := (le_abs_self C).trans (le_max_right _ _)
    calc C * (Real.log (l : ℝ)) ^ m ≤ max 1 |C| * (Real.log (l : ℝ)) ^ m :=
          mul_le_mul_of_nonneg_right hC_le (pow_nonneg hlog_nn m)
      _ ≤ max 1 |C| * (1 / max 1 |C| * (l : ℝ) ^ α) := mul_le_mul_of_nonneg_left hb hC_pos.le
      _ = (l : ℝ) ^ α := by field_simp [hC_pos.ne']

/-- Elementary helper: `C * (l : ℝ)^a ≤ (l : ℝ)^b` eventually whenever `a < b`. -/
private lemma eventually_rpow_le_rpow (C : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ l : ℕ in atTop, C * (l : ℝ) ^ a ≤ (l : ℝ) ^ b := by
  have hsub : 0 < b - a := sub_pos.mpr hab
  have ht := (tendsto_rpow_atTop hsub).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop (max 0 C))] with l hl hge
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hC_le : C ≤ (l : ℝ) ^ (b - a) := (le_max_right 0 C).trans hge
  calc C * (l : ℝ) ^ a ≤ (l : ℝ) ^ (b - a) * (l : ℝ) ^ a :=
        mul_le_mul_of_nonneg_right hC_le (by positivity)
    _ = (l : ℝ) ^ b := by rw [← Real.rpow_add hl_pos, sub_add_cancel]

/-- Elementary helper: `C * (l : ℝ)^d * exp (-c * (l : ℝ)^α) ≤ δ` eventually for `c, α, δ > 0`. -/
private lemma eventually_pow_mul_exp_neg_rpow (C : ℝ) (d : ℕ) {c α δ : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hδ : 0 < δ) :
    ∀ᶠ l : ℕ in atTop, C * (l : ℝ) ^ d * Real.exp (-c * (l : ℝ) ^ α) ≤ δ := by
  have hlog : ∀ᶠ l : ℕ in atTop,
      Real.log (max 1 (max 0 C / δ)) + (d : ℝ) * Real.log (l : ℝ) ≤ c * (l : ℝ) ^ α := by
    have h1 := eventually_log_pow_le_rpow (2 * (d : ℝ) / c) 1 hα
    have h2 : ∀ᶠ l : ℕ in atTop, 2 * Real.log (max 1 (max 0 C / δ)) / c ≤ (l : ℝ) ^ α :=
      ((tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
        (eventually_ge_atTop _)
    filter_upwards [h1, h2] with l hl1 hl2
    simp only [pow_one] at hl1
    have h1' : (d : ℝ) * Real.log (l : ℝ) ≤ (c / 2) * (l : ℝ) ^ α := by
      have := mul_le_mul_of_nonneg_left hl1 hc.le
      have heq : c * (2 * (d : ℝ) / c * Real.log (l : ℝ)) = 2 * ((d : ℝ) * Real.log (l : ℝ)) := by
        field_simp [hc.ne']
      linarith only [this, heq]
    have h2' : Real.log (max 1 (max 0 C / δ)) ≤ (c / 2) * (l : ℝ) ^ α := by
      have := mul_le_mul_of_nonneg_left hl2 hc.le
      have heq : c * (2 * Real.log (max 1 (max 0 C / δ)) / c) = 2 * Real.log (max 1 (max 0 C / δ)) := by
        field_simp [hc.ne']
      linarith only [this, heq]
    linarith only [h1', h2']
  filter_upwards [eventually_ge_atTop 1, hlog] with l hl hbd
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hmax1 : 1 ≤ max 1 (max 0 C / δ) := le_max_left _ _
  have hC_le : max 0 C / δ ≤ max 1 (max 0 C / δ) := le_max_right _ _
  have hpow : (l : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log (l : ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hl_pos]
  have h1 : max 1 (max 0 C / δ) * (l : ℝ) ^ d * Real.exp (-c * (l : ℝ) ^ α) ≤ 1 := by
    rw [hpow, ← Real.exp_log (zero_lt_one.trans_le hmax1), ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith only [hbd])
  have hC0 : C ≤ max 0 C := le_max_right _ _
  have hprod : max 0 C * (l : ℝ) ^ d * Real.exp (-c * (l : ℝ) ^ α) ≤ δ := by
    have h2 : (max 0 C / δ) * (l : ℝ) ^ d * Real.exp (-c * (l : ℝ) ^ α) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (by positivity))
        (Real.exp_pos _).le).trans h1
    have := mul_le_mul_of_nonneg_left h2 hδ.le
    have heq : δ * (max 0 C / δ * (l : ℝ) ^ d * Real.exp (-c * (l : ℝ) ^ α)) =
        max 0 C * (l : ℝ) ^ d * Real.exp (-c * (l : ℝ) ^ α) := by field_simp [hδ.ne']
    linarith only [this, heq]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0 (by positivity))
    (Real.exp_pos _).le).trans hprod

/-- All fixed and `l`-dependent parameters, schedules, alphabets, bases, and asymptotic inequalities
needed at a single large `l : ℕ` to construct `CalibratedSystem` for Theorem C. -/
structure ThmCParams (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (tree : GateTree) (k r : ℕ) [NeZero (k + r)]
    {ι_s : Type*} [Fintype ι_s] (slots : ι_s → MarkingSlot K tree k)
    (L_row : Fin k → Fin r → 𝓞 K) (S_P : Finset Nat.Primes)
    (h_star slack ε_tol : ℝ) (a_max l : ℕ) where
  -- Fixed field/schedule invariants
  e : ℕ
  he_eq : e = Module.finrank ℚ K
  σ : Fin e ≃ Gal(K/ℚ)
  D_prod : ℕ
  hD_prod_eq : D_prod = ∏ p ∈ S_P, p.val
  D_step : ℕ
  hD_step_eq : D_step = if 1 < D_prod then D_prod else 2
  hD_step_gt1 : 1 < D_step
  M_excl : ℕ
  hM_excl_eq : M_excl = D_step * (NumberField.discr K).natAbs
  hM_excl_pos : 0 < M_excl
  -- Schedule & alphabet constants
  R_sched : ℕ
  C_corr : ℝ
  θ : ℝ
  C_phase : ℝ
  δ_strip : ℝ
  d_min : ℝ
  hC_corr_nn : 0 ≤ C_corr
  hθ_pos : 0 < θ
  hθ_lt_C : θ < C_phase
  hδ_strip : 0 < δ_strip
  hd_min_pos : 0 < d_min
  H₀ : Polynomial ℝ
  D₁ : Polynomial ℝ
  D₂ : Polynomial ℝ
  hD₁_eq : D₁ = oldPoly K (patternOfSlots σ (actSlots slots)) k e R_sched C_corr d_min (tree.numLeaves : ℝ) H₀
  hD₂_eq : D₂ = freshPoly e (tree.numLeaves : ℝ)
  -- Integral basis & reverse-bordering constants
  bas : Module.Basis (K →+* ℂ) ℤ (𝓞 K)
  d_bas : ℝ
  hd_bas_nn : 0 ≤ d_bas
  hbas_to : ∀ (x : 𝓞 K) (r₀ : ℝ), (∀ ρ : K →+* ℂ, ‖ρ (x : K)‖ ≤ Real.exp r₀) →
    ∀ s : K →+* ℂ, |(bas.equivFun x s : ℝ)| ≤ Real.exp (r₀ + d_bas)
  hbas_from : ∀ (x : 𝓞 K) (r₀ : ℝ), (∀ s : K →+* ℂ, |(bas.equivFun x s : ℝ)| ≤ Real.exp r₀) →
    ∀ ρ : K →+* ℂ, ‖ρ (x : K)‖ ≤ Real.exp (r₀ + d_bas)
  C_K : ℝ
  hC_K1 : 1 ≤ C_K
  hrev :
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
            10 * (e_d : ℝ) * Real.sqrt N' * ε_gs)
  -- `l`-level schedule, alphabet, angle, primes, and bounds
  hl_ge : max 4 a_max ≤ l
  q_split : RawSplit K
  hq_gt_R : R_sched < q_split.v.resPrime.val
  hq_gt_M : M_excl < q_split.v.resPrime.val
  bad : Finset ℕ
  hbad_eq : bad = insert q_split.v.resPrime.val M_excl.primeFactors
  U : CorrectedAssembly (patternOfSlots σ (actSlots slots)) k l (l ^ 2) bad
    (fun a => runAut (σ a.2)) σ M_excl R_sched C_corr θ δ_strip
    ((Real.log (l : ℝ)) ^ 8) ((l : ℝ) ^ 6) (Real.exp (-((Real.log (l : ℝ)) ^ 2)) / 100)
    (Real.exp (-((Real.log (l : ℝ)) ^ 3))) (((k : ℝ) + 2) * (Real.log (l : ℝ)) ^ 8)
    (l : ℝ) (Real.exp (-((Real.log (l : ℝ)) ^ 2)))
  hPB : ProgramBounds U tree (tree.numLeaves : ℝ) H₀ D₁ D₂
  hSR : SizeRange U d_min (maxPeriod k (l : ℝ))
  a : TreeAlphabet K tree D_step
  ha_eps : a.ε = slack
  ha_H0 : ∀ n_r : ℕ, n_r ≤ l ^ 100 → a.width n_r + Real.log (max 1 (a.C + a.B)) ≤ H₀.eval (l : ℝ)
  ha_wide : ∀ c ≤ l, (l : ℝ) ^ 90 ≤ a.width (l ^ 100 - l ^ 2 * c) ∧
    a.width (l ^ 100 - l ^ 2 * c) ≤ (l : ℝ) ^ 102
  ta : TreeAngle tree (Real.exp (-((Real.log (l : ℝ)) ^ 4)))
    (sectorAt (Real.exp (-((Real.log (l : ℝ)) ^ 4))) 0)
  hε_tree : 2 * (tree.height : ℝ) * Real.exp (-((Real.log (l : ℝ)) ^ 4)) ≤
    Real.exp (-((Real.log (l : ℝ)) ^ 2))
  hε2 : 2 * Real.exp (-((Real.log (l : ℝ)) ^ 2)) ≤ 1
  hshift : ∀ p : LeafPath tree,
    ShiftOK C_phase (l : ℝ) (Real.exp (-((Real.log (l : ℝ)) ^ 2))) (Real.log p.share)
  hslot_len : ∀ u : ActSlot slots,
    (actSlots slots u).band.len ≤ ((k : ℝ) + 2) * (Real.log (l : ℝ)) ^ 8
  hgap_sh : ∀ p : LeafPath tree,
    θ - Real.log p.share ≤ ((k : ℝ) + 2) * (Real.log (l : ℝ)) ^ 8 + 2 * (l : ℝ)
  hW_lt : ((k : ℝ) + 2) * (Real.log (l : ℝ)) ^ 8 <
    Real.log ((U.Z.p none).v.resPrime.val : ℝ)
  hdiscr : ‖(discr K : ℂ_[(U.Z.p none).v.resPrime])‖ = 1
  hPL_ps : ∀ j < l + a_max, (D_prod ^ (j + 1)).Coprime (U.Z.p none).v.resPrime.val
  hPL_dvd : ∀ j < l + a_max, ∀ c ≤ l,
    D_prod ^ (j + 1) ∣ D_step ^ ((l ^ 100 - l ^ 2 * c) * tree.denom)
  -- Polarization primes `Q_pr`
  Q_pr : Fin (l ^ 2 - 1) → Fin ((k + r) + (k + r)) → Nat.Primes
  hQ_inj : Function.Injective (fun cj : Fin (l ^ 2 - 1) × Fin ((k + r) + (k + r)) => Q_pr cj.1 cj.2)
  hQ_split : ∀ c j, IsSplitUnramified K (Q_pr c j)
  hQ_ne_sweep : ∀ c j, Q_pr c j ≠ (U.Z.p none).v.resPrime
  hQ_bd : ∀ c j, Real.exp ((l : ℝ) ^ 3) ≤ ((Q_pr c j).val : ℝ) ∧
    ((Q_pr c j).val : ℝ) ≤ 2 * Real.exp ((l : ℝ) ^ 3)
  hQ_large : ∀ c j, Module.finrank ℚ K * ((k + r) + (k + r)) + 1 ≤ (Q_pr c j).val
  hPL_Q : ∀ j < l + a_max, ∀ c j₀, (D_prod ^ (j + 1)).Coprime (Q_pr c j₀).val
  -- Quantitative parameter bounds for `prop_C5_discrepancy`, `basal_extension_lower`, `prop_C6_bases`, and `thm:C(1)-(5)`
  B_M : ℝ
  hB_M_eq : B_M = max (l : ℝ) (1 + ∑ i : Fin k, ∑ j : Fin r, ∑ ρ : K →+* ℂ, ‖ρ (L_row i j : K)‖)
  S_min : ℝ
  hS_min_eq : S_min = Real.exp (-(((l ^ 2 * tree.denom : ℕ) : ℝ) * Real.log (D_step : ℝ)))
  S_max : ℝ
  hS_max_eq : S_max = Real.exp ((∑ i : Fin k, rowWeight slots i) / (Module.finrank ℚ K : ℝ))
  R_sh : ℝ
  hR_sh_eq : R_sh =
    (tree.numLeaves : ℝ) * (productError tree k e (l : ℝ) +
      (Real.log (max 1 (a.q : ℝ)) + 2 * Real.log (max 1 (a.C + a.B)) + Real.log 2 + d_bas)) +
    (tree.numInternal : ℝ) * (batchRingMulLog bas a.q a.δ + 2 * (100 * (Real.log (l : ℝ)) ^ 4)) + d_bas
  hR_sh_nn : 0 ≤ R_sh
  hdom_leaf : ∀ c ≤ l, ∀ p : LeafPath tree,
    maxSteps (LeafPath tree × Fin e) k e (l : ℝ) *
      (Real.log 2 + C_corr + Real.log (digitConstant K) +
        (((k : ℝ) + 2) * (Real.log (l : ℝ)) ^ 8 + 1)) ≤
      p.share * a.width (l ^ 100 - l ^ 2 * c)
  hrun_err_le : ∀ c ≤ l, ∀ (g₀ : ℕ) (hg₀ : g₀ ≤ l)
      (sym : Fin l → Fin (k + 1)),
    let S_log := a.width (l ^ 100 - l ^ 2 * c) +
      (∑ p : LeafPath tree, subNominalLength U sym g₀ hg₀ p) / (e : ℝ) + (R_sh - d_bas)
    ((tree.numInternal : ℝ) *
      (2 * SectorTap.fee (Nat.card (Fin a.q × (K →+* ℂ))) (3 ^ tree.height * (l : ℝ) ^ 250)
        2 S_log (100 * (Real.log (l : ℝ)) ^ 4))) /
      ((a.q : ℝ) * (sectorAt (Real.exp (-((Real.log (l : ℝ)) ^ 4))) 0).mass) ≤
      Real.exp (-((Real.log (l : ℝ)) ^ 4))
  hTP_top : 3 ^ tree.height * (l : ℝ) ^ 200 ≤ (l : ℝ) ^ 300
  hH_top : 3 ^ tree.height * (l : ℝ) ^ 250 ≤ (l : ℝ) ^ 300
  hD_base_upper : (l : ℝ) ^ 6 + (l : ℝ) * h_star ≤ (l : ℝ) ^ 10
  hD_base_hi : 2 * (l : ℝ) ^ 6 + (l : ℝ) * h_star +
    h_star * Real.sqrt (l : ℝ) * (Real.log (l : ℝ)) ^ 2 ≤ (l : ℝ) ^ 200
  hD_base_lo : h_star * Real.sqrt (l : ℝ) * (Real.log (l : ℝ)) ^ 2 ≤ (l : ℝ) ^ 6 / 2
  hD_base_shift : h_star ≤ (l : ℝ) ^ 6 / 4
  hallOld_card_bd :
    (l : ℝ) * (1 + ∑ p : LeafPath tree, ∑ j_e : Fin e,
      ((1 + ∑ s ∈ Finset.range (k + 1), (patternOfSlots σ (actSlots slots) (p, j_e) s).card) +
        k * e + ∑ s : Fin (k + 1), (patternOfSlots σ (actSlots slots) (p, j_e) s.val).card : ℝ)) ≤
      (l : ℝ) ^ 10
  -- `B_H_raw` and Cramer / GS / dominance bounds
  hsmall_gs :
    let N := (k + r) + (k + r)
    let k_x := if 0 < k then k else 1
    let e_d := Module.finrank ℚ K
    let b₀ := e_d * N + 1
    let D_max : ℝ := (N.factorial : ℝ) * B_M ^ N
    let C_gs : ℝ := Real.sqrt N * S_min⁻¹ * D_max ^ e_d
    let B_A : ℝ := Real.sqrt N * B_M * S_max
    let ε_gs : ℝ := C_gs * ((N : ℝ) * C_K * B_A + Real.sqrt (k_x + 1) * (b₀ : ℝ)) / Real.exp ((l : ℝ) ^ 3)
    5 * Real.sqrt N * ε_gs ≤ 1 / 2
  hcramer_H :
    let N := (k + r) + (k + r)
    let k_x := if 0 < k then k else 1
    let N_full := N + (k_x + 1)
    let e_d := Module.finrank ℚ K
    let b₀ := e_d * N + 1
    let D_max : ℝ := (N.factorial : ℝ) * B_M ^ N
    let C_gs : ℝ := Real.sqrt N * S_min⁻¹ * D_max ^ e_d
    let B_A : ℝ := Real.sqrt N * B_M * S_max
    let B_R : ℝ := 2 * Real.exp ((l : ℝ) ^ 3) * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)
    let B_bord : ℝ := max B_R ((2 * Real.exp ((l : ℝ) ^ 3)) ^ N)
    let B_H_raw : ℝ := (C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (C_K * B_bord) ^ (N + 1))) *
        D_max ^ (e_d - 1) * ((N : ℝ) * B_M + 1) + B_R * (N : ℝ) * B_M + (b₀ : ℝ) + 1
    ((N_full.factorial : ℝ) * B_H_raw ^ N_full) ^ e_d < ((U.Z.p none).v.resPrime.val : ℝ)
  hcramer_V :
    let N := (k + r) + (k + r)
    let k_x := if 0 < k then k else 1
    let p_b := N - k_x
    let e_d := Module.finrank ℚ K
    let b₀ := e_d * N + 1
    let D_max : ℝ := (N.factorial : ℝ) * B_M ^ N
    let C_gs : ℝ := Real.sqrt N * S_min⁻¹ * D_max ^ e_d
    let B_A : ℝ := Real.sqrt N * B_M * S_max
    let B_R : ℝ := 2 * Real.exp ((l : ℝ) ^ 3) * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)
    let B_RM : ℝ := B_R * (N : ℝ) * B_M
    let B_adj : ℝ := (N.factorial : ℝ) * B_RM ^ N
    let B_v : ℝ := (2 * (N : ℝ)) * ((N : ℝ) * (N.factorial : ℝ) * B_adj ^ (N + 1)) * B_adj
    let B_V : ℝ := (N : ℝ) * B_v * (B_RM + (b₀ : ℝ))
    (((p_b + (k_x + 1)).factorial : ℝ) * B_V ^ (p_b + (k_x + 1))) ^ e_d <
      ((U.Z.p none).v.resPrime.val : ℝ)
  hlog_BH_bd :
    let N := (k + r) + (k + r)
    let k_x := if 0 < k then k else 1
    let N_full := N + (k_x + 1)
    let e_d := Module.finrank ℚ K
    let b₀ := e_d * N + 1
    let D_max : ℝ := (N.factorial : ℝ) * B_M ^ N
    let C_gs : ℝ := Real.sqrt N * S_min⁻¹ * D_max ^ e_d
    let B_A : ℝ := Real.sqrt N * B_M * S_max
    let B_R : ℝ := 2 * Real.exp ((l : ℝ) ^ 3) * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)
    let B_bord : ℝ := max B_R ((2 * Real.exp ((l : ℝ) ^ 3)) ^ N)
    let B_H_raw : ℝ := (C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (C_K * B_bord) ^ (N + 1))) *
        D_max ^ (e_d - 1) * ((N : ℝ) * B_M + 1) + B_R * (N : ℝ) * B_M + (b₀ : ℝ) + 1
    let D₀ : ℝ := ((l ^ 2 * tree.denom : ℕ) : ℝ) * Real.log (D_step : ℝ)
    (l : ℝ) * (N_full : ℝ) * (e_d : ℝ) *
      (D₀ + Real.log (Real.sqrt N_full * B_H_raw * S_max) +
        Real.log ((N_full.factorial : ℝ) * B_H_raw ^ N_full)) ≤ (l : ℝ) ^ 80
  hM_crt_bd :
    let M_crt_all : ℕ := (U.Z.p none).v.resPrime.val ^ tree.numLeaves *
      ∏ c : Fin (l ^ 2 - 1), ∏ j₀ : Fin ((k + r) + (k + r)), (Q_pr c j₀).val ^ (Module.finrank ℚ K)
    2 * digitConstant K * (M_crt_all : ℝ) ≤ Real.exp ((l : ℝ) ^ 89)
  hPL_log_bd : ∀ j < l + a_max, Real.log ((D_prod ^ (j + 1) : ℕ) : ℝ) ≤ (l : ℝ) ^ 2
  hW_max_bd :
    let N := (k + r) + (k + r)
    let k_x := if 0 < k then k else 1
    let N_full := N + (k_x + 1)
    let e_d := Module.finrank ℚ K
    let b₀ := e_d * N + 1
    let D_max : ℝ := (N.factorial : ℝ) * B_M ^ N
    let C_gs : ℝ := Real.sqrt N * S_min⁻¹ * D_max ^ e_d
    let B_A : ℝ := Real.sqrt N * B_M * S_max
    let B_R : ℝ := 2 * Real.exp ((l : ℝ) ^ 3) * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)
    let B_bord : ℝ := max B_R ((2 * Real.exp ((l : ℝ) ^ 3)) ^ N)
    let B_H_raw : ℝ := (C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (C_K * B_bord) ^ (N + 1))) *
        D_max ^ (e_d - 1) * ((N : ℝ) * B_M + 1) + B_R * (N : ℝ) * B_M + (b₀ : ℝ) + 1
    (e_d : ℝ) * a.width (l ^ 100) +
      (l : ℝ) * (e_d : ℝ) * Real.log (Real.sqrt N_full * B_H_raw * S_max) ≤ (l : ℝ) ^ 104
  -- Master discrepancy, selection, polarization, fee, RMS, and total tolerance bounds
  hA_G_bd :
    let G := (l : ℝ)
    let t := Real.log G
    let e_d := Module.finrank ℚ K
    let b₀ := h_star * Real.sqrt G * t ^ 2
    let t_mgf := 1 / (h_star * Real.sqrt G)
    let r_mgf := 1 / Real.sqrt G
    let δ₀ := Real.exp (G * r_mgf ^ 2 - t_mgf * b₀) / t_mgf
    let R_G := (e_d : ℝ) * (R_sh + Real.log 2 + 7)
    (∀ c ≤ l,
      totalLoss (patternOfSlots σ (actSlots slots)) k e D₁ D₂ G +
        G ^ 200 * (e_d : ℝ) * a.width (l ^ 100 - l ^ 2 * c) *
          rawSatErr a (l ^ 100 - l ^ 2 * c) (Real.exp (-(t ^ 4))) +
        Real.exp (-G) + Real.exp (-(t ^ 4)) +
        δ₀ * G ^ 104 + (b₀ + δ₀) * R_G ≤ G ^ (2 / 3 : ℝ))
  hgap_sel : 2 * (l : ℝ) ^ (2 / 3 : ℝ) < (l : ℝ) * (l : ℝ) ^ (-(1 / 4 : ℝ))
  hδ_bas_le :
    2 * (totalLoss (patternOfSlots σ (actSlots slots)) k e D₁ D₂ (l : ℝ) +
      Real.exp (-(l : ℝ)) + 2 * Real.exp (-((Real.log (l : ℝ)) ^ 4))) ≤ (l : ℝ) ^ (-(1 / 4 : ℝ))
  hsub_old_le :
    ∀ (g₀ : ℕ) (hg₀ : g₀ < l) (sym : Fin l → Fin (k + 1)) (p : LeafPath tree),
      oldNominalLen U sym g₀ hg₀ p ≤ (l : ℝ) ^ 2
  hnorm_bd :
    let N := (k + r) + (k + r)
    let k_x := if 0 < k then k else 1
    let N_full := N + (k_x + 1)
    let e_d := Module.finrank ℚ K
    let b₀ := e_d * N + 1
    let D_max : ℝ := (N.factorial : ℝ) * B_M ^ N
    let C_gs : ℝ := Real.sqrt N * S_min⁻¹ * D_max ^ e_d
    let B_A : ℝ := Real.sqrt N * B_M * S_max
    let B_R : ℝ := 2 * Real.exp ((l : ℝ) ^ 3) * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)
    let B_bord : ℝ := max B_R ((2 * Real.exp ((l : ℝ) ^ 3)) ^ N)
    let B_H_raw : ℝ := (C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (C_K * B_bord) ^ (N + 1))) *
        D_max ^ (e_d - 1) * ((N : ℝ) * B_M + 1) + B_R * (N : ℝ) * B_M + (b₀ : ℝ) + 1
    (l : ℝ) ^ 102 + (l : ℝ) ^ 3 + R_sh + (l : ℝ) * Real.log (max 1 (N_full : ℝ)) +
      (l : ℝ) * Real.log (max 1 B_H_raw) + Real.log (2 * max 1 (a.C + a.B)) +
      productError tree k e (l : ℝ) ≤ (l : ℝ) ^ 105
  -- All final Theorem C error components bounded by `ε_tol`!
  herr_eps_decay : Real.exp (-((Real.log (l : ℝ)) ^ 2)) * (l : ℝ) ^ 500 ≤ ε_tol
  herr_moment : ∀ p : LeafPath tree, momentError K k e C_corr p (l : ℝ) ≤ ε_tol
  herr_prior : ∀ c ≤ l,
    ((k + r : ℕ) : ℝ) * (totalLoss (patternOfSlots σ (actSlots slots)) k e D₁ D₂ (l : ℝ) +
      (l : ℝ) ^ 200 * (Module.finrank ℚ K : ℝ) * a.width (l ^ 100 - l ^ 2 * c) *
        rawSatErr a (l ^ 100 - l ^ 2 * c) (Real.exp (-((Real.log (l : ℝ)) ^ 4))) +
      Real.exp (-(l : ℝ)) + Real.exp (-((Real.log (l : ℝ)) ^ 4))) ≤ ε_tol
  herr_pol_mix :
    let G := (l : ℝ)
    let N := (k + r) + (k + r)
    let k_x := if 0 < k then k else 1
    let p_b := N - k_x
    let e_d := Module.finrank ℚ K
    let b₀ := e_d * N + 1
    let D_max : ℝ := (N.factorial : ℝ) * B_M ^ N
    let C_gs : ℝ := Real.sqrt N * S_min⁻¹ * D_max ^ e_d
    let B_A : ℝ := Real.sqrt N * B_M * S_max
    let ε_gs : ℝ := C_gs * ((N : ℝ) * C_K * B_A + Real.sqrt (k_x + 1) * (b₀ : ℝ)) / Real.exp (G ^ 3)
    let u_step : ℝ := h_star / (2 * ((l ^ 2 - 1 : ℕ) : ℝ))
    let R_G : ℝ := (e_d : ℝ) * (R_sh + Real.log 2 + 7)
    let err_sel : ℝ := 2 * G ^ (-(1 / 4 : ℝ))
    let ε_up : ℝ := ((N + (k_x + 1) : ℕ) : ℝ) * err_sel
    let ε_pol : ℝ :=
      2 * (((p_b + (k_x + 1) : ℕ) : ℝ) * (8 * G ^ (2 / 3 : ℝ) / G ^ 6 * u_step + u_step * R_G)) +
        (((N + (k_x + 1) : ℕ) : ℝ) + ((k_x + 1 : ℕ) : ℝ)) * (8 * G ^ (2 / 3 : ℝ) / G ^ 6 * h_star) +
        h_star * (N : ℝ) * (10 * (e_d : ℝ) * Real.sqrt N * ε_gs) + ε_up
    let D₀ : ℝ := ((l ^ 2 * tree.denom : ℕ) : ℝ) * Real.log (D_step : ℝ)
    ((N + 1 : ℕ) : ℝ) * ε_pol + (N : ℝ) * ε_up +
      h_star * ((k + r : ℕ) : ℝ) * ((e_d : ℝ) / 2) * Real.log (1 + Real.exp (-2 * D₀)) ≤ ε_tol
  herr_therm_fee :
    let G := (l : ℝ)
    let e_d := Module.finrank ℚ K
    let C_old_raw : ℝ := 1 + ∑ p : LeafPath tree, ∑ j_e : Fin e,
      ((1 + ∑ s ∈ Finset.range (k + 1), (patternOfSlots σ (actSlots slots) (p, j_e) s).card) +
        k * e + ∑ s : Fin (k + 1), (patternOfSlots σ (actSlots slots) (p, j_e) s.val).card : ℝ)
    let N_old_bd : ℝ := G * C_old_raw
    let M_old_ratio : ℝ := Real.exp (-G + Real.exp (-((Real.log G) ^ 2)))
    let therm_bd : ℝ := M_old_ratio *
      (((k + r : ℕ) : ℝ) * (tree.numLeaves : ℝ) * N_old_bd *
        TwoBand.Calibration.Period.markerSize d_min (G ^ 105) * (e_d : ℝ))
    therm_bd ≤ ε_tol ∧
      2 * (a_max : ℝ) * ((k + r : ℕ) : ℝ) * G ^ (2 / 3 : ℝ) / G + 2 * therm_bd ≤ ε_tol

/-- Constant upper bound on the number of pieces per leaf/automorphism in any `Exact` tiling plan. -/
lemma tilingPlan_pieces_card_le {F : Type} [Fintype F] {k e : ℕ} {H : ℝ} {R : ℕ → ℝ}
    {A : F → ℕ → Finset Band} {θ : ℝ} {P : F → TilingPlan k H R}
    (hex : Exact A θ P) (f : F) :
    ((P f).pieces e k).card ≤ (1 + ∑ s ∈ Finset.range (k + 1), (A f s).card) + k * e := by
  rw [(P f).piece_count]
  refine Nat.add_le_add_right ((P f).cut_count.trans ?_) (k * e)
  exact Nat.add_le_add_left (Finset.sum_le_sum fun s hs => by
    have hle : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    exact (hex f s hle).2.2.1.le) 1

/-- Any integer not divisible by `p` is a unit in `ℂ_[p]` (`‖(z : ℂ_[p])‖ = 1`). -/
private lemma norm_intCast_padicComplex_eq_one (p : Nat.Primes) (z : ℤ)
    (h : ¬ (p.val : ℤ) ∣ z) : ‖(z : ℂ_[p])‖ = 1 := by
  have : Fact (Nat.Prime p.val) := ⟨p.property⟩
  have hle1 : ∀ n : ℤ, ‖(n : ℂ_[p])‖ ≤ 1 := fun n => by
    have hcast : ((n : OAI.NumberTheory.Transcendence.Arith.Local.integers ℂ_[p]) : ℂ_[p]) = (n : ℂ_[p]) :=
      map_intCast (OAI.NumberTheory.Transcendence.Arith.Local.integers ℂ_[p]).subtype n
    rw [← hcast]
    exact (n : OAI.NumberTheory.Transcendence.Arith.Local.integers ℂ_[p]).2
  have hp_lt : ‖(p.val : ℂ_[p])‖ < 1 := OAI.NumberTheory.Transcendence.Arith.Local.norm_p_lt_one p.val ℂ_[p]
  have hcop : IsCoprime (p.val : ℤ) z :=
    (Nat.prime_iff_prime_int.mp p.property).coprime_iff_not_dvd.mpr h
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : (1 : ℂ_[p]) = (a : ℂ_[p]) * (p.val : ℂ_[p]) + (b : ℂ_[p]) * (z : ℂ_[p]) := by
    exact_mod_cast hab.symm
  have hmax : (1 : ℝ) ≤ max ‖(a : ℂ_[p]) * (p.val : ℂ_[p])‖ ‖(b : ℂ_[p]) * (z : ℂ_[p])‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ_[p])‖ := norm_one.symm
      _ = ‖(a : ℂ_[p]) * (p.val : ℂ_[p]) + (b : ℂ_[p]) * (z : ℂ_[p])‖ := by rw [h1]
      _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _
  have hap : ‖(a : ℂ_[p]) * (p.val : ℂ_[p])‖ < 1 := by
    rw [norm_mul]
    calc ‖(a : ℂ_[p])‖ * ‖(p.val : ℂ_[p])‖ ≤ 1 * ‖(p.val : ℂ_[p])‖ :=
          mul_le_mul_of_nonneg_right (hle1 a) (norm_nonneg _)
      _ = ‖(p.val : ℂ_[p])‖ := one_mul _
      _ < 1 := hp_lt
  have hbz : (1 : ℝ) ≤ ‖(b : ℂ_[p]) * (z : ℂ_[p])‖ := by
    rcases le_max_iff.mp hmax with h' | h'
    · exfalso; linarith only [h', hap]
    · exact h'
  rw [norm_mul] at hbz
  have hz_ge : 1 ≤ ‖(z : ℂ_[p])‖ := by
    calc (1 : ℝ) ≤ ‖(b : ℂ_[p])‖ * ‖(z : ℂ_[p])‖ := hbz
      _ ≤ 1 * ‖(z : ℂ_[p])‖ := mul_le_mul_of_nonneg_right (hle1 b) (norm_nonneg _)
      _ = ‖(z : ℂ_[p])‖ := one_mul _
  exact le_antisymm (hle1 z) hz_ge

/-- Every valuation multiplicity `L.m i` in `Width.Low K D` is bounded by `D ^ [K:ℚ]`. -/
private lemma widthLow_m_le_pow {K : Type} [Field K] [NumberField K] {D : ℕ}
    (L : OAI.NumberTheory.Beal.Width.Low K D) (i : L.ι) :
    L.m i ≤ D ^ Module.finrank ℚ K := by
  have hfac := congrArg Ideal.absNorm L.factor
  rw [map_prod, Ideal.absNorm_span_singleton] at hfac
  have hD_norm : (Algebra.norm ℤ ((D : 𝓞 K) : 𝓞 K)).natAbs = D ^ Module.finrank ℚ K := by
    rw [show (D : 𝓞 K) = algebraMap ℤ (𝓞 K) (D : ℤ) from (map_natCast (algebraMap ℤ (𝓞 K)) D).symm,
      Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank K]
    simp [Int.natAbs_pow]
  rw [hD_norm] at hfac
  have hD_pos : 0 < D ^ Module.finrank ℚ K := pow_pos (zero_lt_one.trans L.gt) _
  have hdvd : Ideal.absNorm ((L.v i).asIdeal ^ L.m i) ∣ D ^ Module.finrank ℚ K := by
    rw [hfac]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  rw [map_pow] at hdvd
  have hle : Ideal.absNorm (L.v i).asIdeal ^ L.m i ≤ D ^ Module.finrank ℚ K :=
    Nat.le_of_dvd hD_pos hdvd
  have hnorm_ge2 : 2 ≤ Ideal.absNorm (L.v i).asIdeal := by
    rw [(L.v i).absNorm_eq]
    exact le_trans (L.v i).resPrime.property.two_le
      (Nat.le_self_pow (L.v i).f_pos.ne' (L.v i).resPrime.val)
  exact (Nat.le_of_lt Nat.lt_two_pow_self).trans ((Nat.pow_le_pow_left hnorm_ge2 (L.m i)).trans hle)

/-- From `Negligible ρ`, extract eventual `|ρ l| * l^d ≤ δ` for any `d : ℕ` and `δ > 0`. -/
private lemma eventually_neg_to_tol {ρ : ℝ → ℝ} (h : TwoBand.Calibration.Period.Negligible ρ)
    (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l : ℕ in atTop, |ρ (l : ℝ)| * (l : ℝ) ^ d ≤ δ := by
  have ht := (h d).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hev := ht.eventually (Metric.ball_mem_nhds 0 hδ)
  filter_upwards [eventually_ge_atTop 1, hev] with l _ hball
  rw [Real.dist_eq, sub_zero, Function.comp_apply, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ (l : ℝ) ^ d by positivity)] at hball
  exact hball.le

/-- Elementary upper bound on `(1 + x)^n - 1 ≤ n * (1 + x)^n * x` for `x ≥ 0`. -/
private lemma pow_one_add_sub_one_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (1 + x) ^ n - 1 ≤ (n : ℝ) * (1 + x) ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow_ge1 : (1 : ℝ) ≤ (1 + x) ^ n := one_le_pow₀ (by linarith only [hx])
    have hpow_le : (1 + x) ^ n ≤ (1 + x) ^ (n + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (by linarith only [hx])
    have h1 : (1 + x) ^ (n + 1) - 1 = (1 + x) ^ n * x + ((1 + x) ^ n - 1) := by
      rw [pow_succ]; ring
    rw [h1, Nat.cast_succ]
    calc (1 + x) ^ n * x + ((1 + x) ^ n - 1)
        ≤ (1 + x) ^ n * x + (n : ℝ) * (1 + x) ^ n * x := add_le_add le_rfl ih
      _ = ((n : ℝ) + 1) * (1 + x) ^ n * x := by ring
      _ ≤ ((n : ℝ) + 1) * (1 + x) ^ (n + 1) * x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hx

/-- Quantitative upper bound on `rawSatErr a r_ν η` in terms of `a.q`, `r_ν`, `D_step`, and `η`. -/
private lemma rawSatErr_le_explicit {K : Type} [Field K] [NumberField K]
    {tree : GateTree} {D_step : ℕ} (a : TreeAlphabet K tree D_step)
    {r_ν : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : 2 * η ≤ 1) :
    rawSatErr a r_ν η ≤
      12 * (tree.denom : ℝ) *
        (max (a.q : ℝ) ((r_ν : ℝ) * (tree.denom : ℝ) * ((D_step ^ Module.finrank ℚ K : ℕ) : ℝ) * (a.q : ℝ))) *
        ((tree.height : ℝ) * 2 ^ tree.height * (2 * η)) +
      5 * ((3 : ℝ) ^ tree.height - 1) * η +
      ((5 : ℝ) ^ tree.height - 1) * Real.sqrt 2 / Real.sqrt (a.q : ℝ) := by
  unfold rawSatErr
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  have hsup : ((Finset.univ.sup (a.rootLen r_ν) : ℕ) : ℝ) ≤
      max (a.q : ℝ) ((r_ν : ℝ) * (tree.denom : ℝ) * ((D_step ^ Module.finrank ℚ K : ℕ) : ℝ) * (a.q : ℝ)) := by
    have hnat : Finset.univ.sup (a.rootLen r_ν) ≤
        max a.q (r_ν * tree.denom * D_step ^ Module.finrank ℚ K * a.q) := by
      refine Finset.sup_le fun x _ => ?_
      cases x with
      | none =>
        change a.S.dTot ≤ _
        refine le_trans ?_ (le_max_left _ _)
        have := a.S.len; omega
      | some i =>
        change r_ν * tree.denom * a.L.m i * a.q ≤ _
        refine le_trans ?_ (le_max_right _ _)
        exact Nat.mul_le_mul_right a.q
          (Nat.mul_le_mul_left (r_ν * tree.denom) (widthLow_m_le_pow a.L i))
    have hR : ((Finset.univ.sup (a.rootLen r_ν) : ℕ) : ℝ) ≤
        ((max a.q (r_ν * tree.denom * D_step ^ Module.finrank ℚ K * a.q) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    refine hR.trans_eq ?_
    rw [Nat.cast_max]; simp only [Nat.cast_mul]
  have hpow : (1 + 2 * η) ^ tree.height - 1 ≤ (tree.height : ℝ) * 2 ^ tree.height * (2 * η) := by
    refine (pow_one_add_sub_one_le (by linarith only [hη0]) tree.height).trans ?_
    have h2 : (1 + 2 * η) ^ tree.height ≤ (2 : ℝ) ^ tree.height :=
      pow_le_pow_left₀ (by linarith only [hη0]) (by linarith only [hη1]) tree.height
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) (by linarith only [hη0])
  have hpow_nn : 0 ≤ (1 + 2 * η) ^ tree.height - 1 := by
    have : (1 : ℝ) ≤ (1 + 2 * η) ^ tree.height := one_le_pow₀ (by linarith only [hη0])
    linarith only [this]
  calc 12 * (tree.denom : ℝ) * ((Finset.univ.sup (a.rootLen r_ν) : ℕ) : ℝ) * ((1 + 2 * η) ^ tree.height - 1)
      ≤ 12 * (tree.denom : ℝ) *
          max (a.q : ℝ) ((r_ν : ℝ) * (tree.denom : ℝ) * ((D_step ^ Module.finrank ℚ K : ℕ) : ℝ) * (a.q : ℝ)) *
          ((1 + 2 * η) ^ tree.height - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup (by positivity)) hpow_nn
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

set_option maxHeartbeats 800000 in
/-- Unified eventual Cramer, GS-perturbation, norm, and polarization-error bounds for `ThmCParams`. -/
private lemma cramer_and_pol_bounds_eventually (K : Type) [Field K] [NumberField K]
    (tree : GateTree) (k r D_step : ℕ) (hD_step_gt1 : 1 < D_step)
    (B_M_const S_max C_K h_star ε_tol : ℝ)
    (hS_max1 : 1 ≤ S_max) (hC_K1 : 1 ≤ C_K) (hh_star : 0 < h_star) (hε_tol : 0 < ε_tol)
    (C_Rsh : ℝ) (hC_Rsh : 0 ≤ C_Rsh) :
    let N := (k + r) + (k + r)
    let k_x := if 0 < k then k else 1
    let p_b := N - k_x
    let N_full := N + (k_x + 1)
    let e_d := Module.finrank ℚ K
    let b₀ := e_d * N + 1
    ∀ᶠ l : ℕ in atTop,
      let G := (l : ℝ)
      let B_M := max G B_M_const
      let D₀ : ℝ := ((l ^ 2 * tree.denom : ℕ) : ℝ) * Real.log (D_step : ℝ)
      let S_min := Real.exp (-D₀)
      let D_max : ℝ := (N.factorial : ℝ) * B_M ^ N
      let C_gs : ℝ := Real.sqrt N * S_min⁻¹ * D_max ^ e_d
      let B_A : ℝ := Real.sqrt N * B_M * S_max
      let ε_gs : ℝ := C_gs * ((N : ℝ) * C_K * B_A + Real.sqrt (k_x + 1) * (b₀ : ℝ)) / Real.exp (G ^ 3)
      let B_R : ℝ := 2 * Real.exp (G ^ 3) * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)
      let B_bord : ℝ := max B_R ((2 * Real.exp (G ^ 3)) ^ N)
      let B_H_raw : ℝ := (C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (C_K * B_bord) ^ (N + 1))) *
          D_max ^ (e_d - 1) * ((N : ℝ) * B_M + 1) + B_R * (N : ℝ) * B_M + (b₀ : ℝ) + 1
      let B_RM : ℝ := B_R * (N : ℝ) * B_M
      let B_adj : ℝ := (N.factorial : ℝ) * B_RM ^ N
      let B_v : ℝ := (2 * (N : ℝ)) * ((N : ℝ) * (N.factorial : ℝ) * B_adj ^ (N + 1)) * B_adj
      let B_V : ℝ := (N : ℝ) * B_v * (B_RM + (b₀ : ℝ))
      let u_step : ℝ := h_star / (2 * ((l ^ 2 - 1 : ℕ) : ℝ))
      let R_G_hi : ℝ := (e_d : ℝ) * (C_Rsh * (Real.log G) ^ 4 + Real.log 2 + 7)
      let err_sel : ℝ := 2 * G ^ (-(1 / 4 : ℝ))
      let ε_up : ℝ := ((N + (k_x + 1) : ℕ) : ℝ) * err_sel
      let ε_pol_hi : ℝ :=
        2 * (((p_b + (k_x + 1) : ℕ) : ℝ) * (8 * G ^ (2 / 3 : ℝ) / G ^ 6 * u_step + u_step * R_G_hi)) +
          (((N + (k_x + 1) : ℕ) : ℝ) + ((k_x + 1 : ℕ) : ℝ)) * (8 * G ^ (2 / 3 : ℝ) / G ^ 6 * h_star) +
          h_star * (N : ℝ) * (10 * (e_d : ℝ) * Real.sqrt N * ε_gs) + ε_up
      5 * Real.sqrt N * ε_gs ≤ 1 / 2 ∧
      ((N_full.factorial : ℝ) * B_H_raw ^ N_full) ^ e_d < Real.exp (G ^ 6) ∧
      (((p_b + (k_x + 1)).factorial : ℝ) * B_V ^ (p_b + (k_x + 1))) ^ e_d < Real.exp (G ^ 6) ∧
      G * (N_full : ℝ) * (e_d : ℝ) *
        (D₀ + Real.log (Real.sqrt N_full * B_H_raw * S_max) +
          Real.log ((N_full.factorial : ℝ) * B_H_raw ^ N_full)) ≤ G ^ 80 ∧
      (e_d : ℝ) * G ^ 102 + G * (e_d : ℝ) * Real.log (Real.sqrt N_full * B_H_raw * S_max) ≤ G ^ 104 ∧
      G ^ 102 + G ^ 3 + C_Rsh * (Real.log G) ^ 4 + G * Real.log (max 1 (N_full : ℝ)) +
        G * Real.log (max 1 B_H_raw) + C_Rsh * (Real.log G) ^ 4 ≤ G ^ 105 ∧
      ((N + 1 : ℕ) : ℝ) * ε_pol_hi + (N : ℝ) * ε_up +
        h_star * ((k + r : ℕ) : ℝ) * ((e_d : ℝ) / 2) * Real.log (1 + Real.exp (-2 * D₀)) ≤ ε_tol := by
  intro N k_x p_b N_full e_d b₀
  have hlogD_pos : 0 < Real.log (D_step : ℝ) := Real.log_pos (by exact_mod_cast hD_step_gt1)
  have htd_pos : (0 : ℝ) < (tree.denom : ℝ) := by exact_mod_cast tree.denom_pos
  have he_pos : 0 < e_d := Module.finrank_pos
  -- Coarse polynomial/exponential dominating constants
  set c_D0 : ℝ := (tree.denom : ℝ) * Real.log (D_step : ℝ)
  have hc_D0_pos : 0 < c_D0 := mul_pos htd_pos hlogD_pos
  set C_gs0 : ℝ := Real.sqrt N * ((N.factorial : ℝ) ^ e_d)
  set C_eps0 : ℝ := C_gs0 * ((N : ℝ) * C_K * Real.sqrt N * S_max + Real.sqrt (k_x + 1) * (b₀ : ℝ))
  set C_BR0 : ℝ := 2 * (C_gs0 * (Real.sqrt N * S_max) + 1) + C_K + (b₀ : ℝ)
  set K_H : ℕ := (N + 1) * (N + 2) + 4
  set K_V : ℕ := (3 * N + 2) * (N + 2) + 8
  -- Collect all eventual inequalities
  have h1 : ∀ᶠ l : ℕ in atTop, B_M_const ≤ (l : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop B_M_const)
  have h_Cgs_exp : ∀ᶠ l : ℕ in atTop,
      (C_eps0 + C_BR0 + 1) * (l : ℝ) ^ (N * e_d + 2) * Real.exp (c_D0 * (l : ℝ) ^ 2) ≤
        Real.exp ((l : ℝ) ^ 3 / 4) := by
    have hpol := eventually_pow_mul_exp_neg_rpow (C_eps0 + C_BR0 + 1) (N * e_d + 2)
      (c := 1 / 8) (α := ((3 : ℕ) : ℝ)) (δ := 1) (by norm_num) (by norm_num) one_pos
    have h8 := eventually_rpow_le_rpow (8 * c_D0) (a := ((2 : ℕ) : ℝ)) (b := ((3 : ℕ) : ℝ)) (by norm_num)
    filter_upwards [eventually_ge_atTop 2, hpol, h8] with l hl hp hq
    rw [Real.rpow_natCast] at hp
    rw [Real.rpow_natCast, Real.rpow_natCast] at hq
    have hexp_le : Real.exp (c_D0 * (l : ℝ) ^ 2) ≤ Real.exp ((l : ℝ) ^ 3 / 8) :=
      Real.exp_le_exp.mpr (by linarith only [hq])
    have hmul := mul_le_mul_of_nonneg_right hp (Real.exp_pos ((l : ℝ) ^ 3 / 4)).le
    rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
    have hadd : -(1 / 8 : ℝ) * (l : ℝ) ^ 3 + (l : ℝ) ^ 3 / 4 = (l : ℝ) ^ 3 / 8 := by ring
    rw [hadd] at hmul
    calc (C_eps0 + C_BR0 + 1) * (l : ℝ) ^ (N * e_d + 2) * Real.exp (c_D0 * (l : ℝ) ^ 2)
        ≤ (C_eps0 + C_BR0 + 1) * (l : ℝ) ^ (N * e_d + 2) * Real.exp ((l : ℝ) ^ 3 / 8) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ Real.exp ((l : ℝ) ^ 3 / 4) := hmul
  have h_eps_small : ∀ᶠ l : ℕ in atTop,
      (5 * Real.sqrt N + 1) * Real.exp (-(3 / 4 : ℝ) * (l : ℝ) ^ 3) ≤ 1 / 2 := by
    have h := eventually_pow_mul_exp_neg_rpow (5 * Real.sqrt N + 1) 0
      (c := 3 / 4) (α := ((3 : ℕ) : ℝ)) (δ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    filter_upwards [h] with l hl
    rw [pow_zero, mul_one, Real.rpow_natCast] at hl
    exact hl
  have h_cram_consts : ∀ᶠ l : ℕ in atTop,
      (2 : ℝ) ^ N ≤ Real.exp ((l : ℝ) ^ 3) ∧
      (1 + ((N + 1).factorial : ℝ)) * C_K ^ (N + 1) * ((N.factorial : ℝ) ^ (e_d - 1)) *
        ((N : ℝ) + 2) * (l : ℝ) ^ (N * (e_d - 1) + 2) ≤ Real.exp ((l : ℝ) ^ 3) ∧
      (N_full.factorial : ℝ) ≤ Real.exp ((l : ℝ) ^ 3) ∧
      ((p_b + (k_x + 1)).factorial : ℝ) ≤ Real.exp ((l : ℝ) ^ 3) ∧
      (N : ℝ) * (2 * (N : ℝ)) * ((N : ℝ) * (N.factorial : ℝ)) * ((N.factorial : ℝ) ^ (N + 2)) *
        ((N : ℝ) + (b₀ : ℝ) + 2) * (l : ℝ) ^ (N * (N + 2) + 2) ≤ Real.exp ((l : ℝ) ^ 3) := by
    have hA := eventually_pow_mul_exp_neg_rpow ((2 : ℝ) ^ N) 0 (c := 1) (α := ((3 : ℕ) : ℝ)) (δ := 1)
      one_pos (by norm_num) one_pos
    have hB := eventually_pow_mul_exp_neg_rpow
      ((1 + ((N + 1).factorial : ℝ)) * C_K ^ (N + 1) * ((N.factorial : ℝ) ^ (e_d - 1)) * ((N : ℝ) + 2))
      (N * (e_d - 1) + 2) (c := 1) (α := ((3 : ℕ) : ℝ)) (δ := 1) one_pos (by norm_num) one_pos
    have hC := eventually_pow_mul_exp_neg_rpow (N_full.factorial : ℝ) 0 (c := 1) (α := ((3 : ℕ) : ℝ)) (δ := 1)
      one_pos (by norm_num) one_pos
    have hD := eventually_pow_mul_exp_neg_rpow ((p_b + (k_x + 1)).factorial : ℝ) 0
      (c := 1) (α := ((3 : ℕ) : ℝ)) (δ := 1) one_pos (by norm_num) one_pos
    have hE := eventually_pow_mul_exp_neg_rpow
      ((N : ℝ) * (2 * (N : ℝ)) * ((N : ℝ) * (N.factorial : ℝ)) * ((N.factorial : ℝ) ^ (N + 2)) *
        ((N : ℝ) + (b₀ : ℝ) + 2))
      (N * (N + 2) + 2) (c := 1) (α := ((3 : ℕ) : ℝ)) (δ := 1) one_pos (by norm_num) one_pos
    filter_upwards [hA, hB, hC, hD, hE] with l h1' h2' h3' h4' h5'
    have conv {X : ℝ} (hX : X * Real.exp (-1 * (l : ℝ) ^ ((3 : ℕ) : ℝ)) ≤ 1) : X ≤ Real.exp ((l : ℝ) ^ 3) := by
      rw [Real.rpow_natCast, neg_one_mul] at hX
      have := mul_le_mul_of_nonneg_right hX (Real.exp_pos ((l : ℝ) ^ 3)).le
      rwa [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
    refine ⟨conv (by simpa only [pow_zero, mul_one] using h1'),
      conv h2', conv (by simpa only [pow_zero, mul_one] using h3'),
      conv (by simpa only [pow_zero, mul_one] using h4'), conv h5'⟩
  have h_exp6 : ∀ᶠ l : ℕ in atTop,
      ((e_d : ℝ) * (1 + (N_full : ℝ) * (K_H : ℝ)) + 1) * (l : ℝ) ^ 3 < (l : ℝ) ^ 6 ∧
      ((e_d : ℝ) * (1 + ((p_b + (k_x + 1) : ℕ) : ℝ) * (K_V : ℝ)) + 1) * (l : ℝ) ^ 3 < (l : ℝ) ^ 6 := by
    have hA := eventually_rpow_le_rpow ((e_d : ℝ) * (1 + (N_full : ℝ) * (K_H : ℝ)) + 2)
      (a := ((3 : ℕ) : ℝ)) (b := ((6 : ℕ) : ℝ)) (by norm_num)
    have hB := eventually_rpow_le_rpow ((e_d : ℝ) * (1 + ((p_b + (k_x + 1) : ℕ) : ℝ) * (K_V : ℝ)) + 2)
      (a := ((3 : ℕ) : ℝ)) (b := ((6 : ℕ) : ℝ)) (by norm_num)
    filter_upwards [eventually_ge_atTop 2, hA, hB] with l hl ha hb
    have hG3 : (0 : ℝ) < (l : ℝ) ^ 3 := by positivity
    rw [Real.rpow_natCast, Real.rpow_natCast] at ha hb
    exact ⟨by nlinarith only [ha, hG3], by nlinarith only [hb, hG3]⟩
  have h_log_pows : ∀ᶠ l : ℕ in atTop,
      (l : ℝ) * (N_full : ℝ) * (e_d : ℝ) *
        (c_D0 * (l : ℝ) ^ 2 + (Real.log (max 1 (Real.sqrt N_full * S_max)) + (K_H : ℝ) * (l : ℝ) ^ 3) +
          (Real.log (max 1 (N_full.factorial : ℝ)) + (N_full : ℝ) * (K_H : ℝ) * (l : ℝ) ^ 3)) ≤ (l : ℝ) ^ 80 ∧
      (e_d : ℝ) * (l : ℝ) ^ 102 +
        (l : ℝ) * (e_d : ℝ) * (Real.log (max 1 (Real.sqrt N_full * S_max)) + (K_H : ℝ) * (l : ℝ) ^ 3) ≤ (l : ℝ) ^ 104 ∧
      (l : ℝ) ^ 102 + (l : ℝ) ^ 3 + 2 * C_Rsh * (Real.log (l : ℝ)) ^ 4 +
        (l : ℝ) * Real.log (max 1 (N_full : ℝ)) + (l : ℝ) * ((K_H : ℝ) * (l : ℝ) ^ 3) ≤ (l : ℝ) ^ 105 := by
    have hA := eventually_rpow_le_rpow
      ((N_full : ℝ) * (e_d : ℝ) * (c_D0 + Real.log (max 1 (Real.sqrt N_full * S_max)) + (K_H : ℝ) +
        Real.log (max 1 (N_full.factorial : ℝ)) + (N_full : ℝ) * (K_H : ℝ)))
      (a := ((4 : ℕ) : ℝ)) (b := ((80 : ℕ) : ℝ)) (by norm_num)
    have hB := eventually_rpow_le_rpow
      ((e_d : ℝ) + (e_d : ℝ) * (Real.log (max 1 (Real.sqrt N_full * S_max)) + (K_H : ℝ)))
      (a := ((102 : ℕ) : ℝ)) (b := ((104 : ℕ) : ℝ)) (by norm_num)
    have hC := eventually_rpow_le_rpow
      (3 + Real.log (max 1 (N_full : ℝ)) + (K_H : ℝ)) (a := ((102 : ℕ) : ℝ)) (b := ((105 : ℕ) : ℝ)) (by norm_num)
    have hD := eventually_log_pow_le_rpow (2 * C_Rsh) 4 (α := (1 : ℝ)) one_pos
    filter_upwards [eventually_ge_atTop 2, hA, hB, hC, hD] with l hl ha hb hc hd
    have hG1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
    rw [Real.rpow_natCast, Real.rpow_natCast] at ha hb hc
    rw [Real.rpow_one] at hd
    have hG2_le3 : (l : ℝ) ^ 2 ≤ (l : ℝ) ^ 3 := pow_le_pow_right₀ hG1 (by norm_num)
    have h1_le3 : (1 : ℝ) ≤ (l : ℝ) ^ 3 := one_le_pow₀ hG1
    have hG4_le102 : (l : ℝ) ^ 4 ≤ (l : ℝ) ^ 102 := pow_le_pow_right₀ hG1 (by norm_num)
    have hG3_le102 : (l : ℝ) ^ 3 ≤ (l : ℝ) ^ 102 := pow_le_pow_right₀ hG1 (by norm_num)
    have hG1_le102 : (l : ℝ) ≤ (l : ℝ) ^ 102 := by
      simpa only [pow_one] using pow_le_pow_right₀ hG1 (by norm_num : 1 ≤ 102)
    have hlog1 : 0 ≤ Real.log (max 1 (Real.sqrt N_full * S_max)) := Real.log_nonneg (le_max_left _ _)
    have hlog2 : 0 ≤ Real.log (max 1 (N_full.factorial : ℝ)) := Real.log_nonneg (le_max_left _ _)
    have hlog3 : 0 ≤ Real.log (max 1 (N_full : ℝ)) := Real.log_nonneg (le_max_left _ _)
    refine ⟨?_, ?_, ?_⟩
    · calc (l : ℝ) * (N_full : ℝ) * (e_d : ℝ) *
              (c_D0 * (l : ℝ) ^ 2 + (Real.log (max 1 (Real.sqrt N_full * S_max)) + (K_H : ℝ) * (l : ℝ) ^ 3) +
                (Real.log (max 1 (N_full.factorial : ℝ)) + (N_full : ℝ) * (K_H : ℝ) * (l : ℝ) ^ 3))
          ≤ (l : ℝ) * (N_full : ℝ) * (e_d : ℝ) *
              ((c_D0 + Real.log (max 1 (Real.sqrt N_full * S_max)) + (K_H : ℝ) +
                Real.log (max 1 (N_full.factorial : ℝ)) + (N_full : ℝ) * (K_H : ℝ)) * (l : ℝ) ^ 3) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith only [hG2_le3, h1_le3, hc_D0_pos, hlog1, hlog2]
        _ = ((N_full : ℝ) * (e_d : ℝ) * (c_D0 + Real.log (max 1 (Real.sqrt N_full * S_max)) + (K_H : ℝ) +
              Real.log (max 1 (N_full.factorial : ℝ)) + (N_full : ℝ) * (K_H : ℝ))) * (l : ℝ) ^ 4 := by ring
        _ ≤ (l : ℝ) ^ 80 := ha
    · calc (e_d : ℝ) * (l : ℝ) ^ 102 +
              (l : ℝ) * (e_d : ℝ) * (Real.log (max 1 (Real.sqrt N_full * S_max)) + (K_H : ℝ) * (l : ℝ) ^ 3)
          ≤ (e_d : ℝ) * (l : ℝ) ^ 102 +
              (e_d : ℝ) * (Real.log (max 1 (Real.sqrt N_full * S_max)) + (K_H : ℝ)) * (l : ℝ) ^ 102 := by
            refine add_le_add le_rfl ?_
            have hstep : (l : ℝ) * (Real.log (max 1 (Real.sqrt N_full * S_max)) + (K_H : ℝ) * (l : ℝ) ^ 3) ≤
                (Real.log (max 1 (Real.sqrt N_full * S_max)) + (K_H : ℝ)) * (l : ℝ) ^ 102 := by
              calc (l : ℝ) * (Real.log (max 1 (Real.sqrt N_full * S_max)) + (K_H : ℝ) * (l : ℝ) ^ 3)
                  ≤ (l : ℝ) * ((Real.log (max 1 (Real.sqrt N_full * S_max)) + (K_H : ℝ)) * (l : ℝ) ^ 3) := by
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    nlinarith only [h1_le3, hlog1]
                _ = (Real.log (max 1 (Real.sqrt N_full * S_max)) + (K_H : ℝ)) * (l : ℝ) ^ 4 := by ring
                _ ≤ (Real.log (max 1 (Real.sqrt N_full * S_max)) + (K_H : ℝ)) * (l : ℝ) ^ 102 :=
                    mul_le_mul_of_nonneg_left hG4_le102 (by positivity)
            nlinarith only [hstep]
        _ = ((e_d : ℝ) + (e_d : ℝ) * (Real.log (max 1 (Real.sqrt N_full * S_max)) + (K_H : ℝ))) * (l : ℝ) ^ 102 := by
            ring
        _ ≤ (l : ℝ) ^ 104 := hb
    · calc (l : ℝ) ^ 102 + (l : ℝ) ^ 3 + 2 * C_Rsh * (Real.log (l : ℝ)) ^ 4 +
              (l : ℝ) * Real.log (max 1 (N_full : ℝ)) + (l : ℝ) * ((K_H : ℝ) * (l : ℝ) ^ 3)
          ≤ (l : ℝ) ^ 102 + (l : ℝ) ^ 102 + (l : ℝ) ^ 102 +
              (l : ℝ) ^ 102 * Real.log (max 1 (N_full : ℝ)) + (K_H : ℝ) * (l : ℝ) ^ 102 := by
            have h1' : (l : ℝ) * ((K_H : ℝ) * (l : ℝ) ^ 3) = (K_H : ℝ) * (l : ℝ) ^ 4 := by ring
            rw [h1']
            nlinarith only [hG3_le102, hd, hG1_le102, hlog3, hG4_le102]
        _ = (3 + Real.log (max 1 (N_full : ℝ)) + (K_H : ℝ)) * (l : ℝ) ^ 102 := by ring
        _ ≤ (l : ℝ) ^ 105 := hc
  -- Polarization error terms all tend to 0!
  have h_pol_tol : ∀ᶠ l : ℕ in atTop,
      let G := (l : ℝ)
      let u_step : ℝ := h_star / (2 * ((l ^ 2 - 1 : ℕ) : ℝ))
      let R_G_hi : ℝ := (e_d : ℝ) * (C_Rsh * (Real.log G) ^ 4 + Real.log 2 + 7)
      let err_sel : ℝ := 2 * G ^ (-(1 / 4 : ℝ))
      let ε_up : ℝ := ((N + (k_x + 1) : ℕ) : ℝ) * err_sel
      let ε_pol_hi : ℝ :=
        2 * (((p_b + (k_x + 1) : ℕ) : ℝ) * (8 * G ^ (2 / 3 : ℝ) / G ^ 6 * u_step + u_step * R_G_hi)) +
          (((N + (k_x + 1) : ℕ) : ℝ) + ((k_x + 1 : ℕ) : ℝ)) * (8 * G ^ (2 / 3 : ℝ) / G ^ 6 * h_star) +
          h_star * (N : ℝ) * (10 * (e_d : ℝ) * Real.sqrt N * Real.exp (-(3 / 4 : ℝ) * G ^ 3)) + ε_up
      ((N + 1 : ℕ) : ℝ) * ε_pol_hi + (N : ℝ) * ε_up +
        h_star * ((k + r : ℕ) : ℝ) * ((e_d : ℝ) / 2) * Real.exp (-2 * c_D0 * G ^ 2) ≤ ε_tol := by
    have hC_pos : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
    -- Bound each of the 4 components by `ε_tol / 4`!
    have hT1 : ∀ᶠ l : ℕ in atTop,
        ((N + 1 : ℕ) : ℝ) *
          (2 * (((p_b + (k_x + 1) : ℕ) : ℝ) *
            (8 * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6 * (h_star / (l : ℝ) ^ 2) +
              (h_star / (l : ℝ) ^ 2) * ((e_d : ℝ) * (C_Rsh * (Real.log (l : ℝ)) ^ 4 + Real.log 2 + 7)))) +
          (((N + (k_x + 1) : ℕ) : ℝ) + ((k_x + 1 : ℕ) : ℝ)) *
            (8 * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6 * h_star)) ≤ ε_tol / 4 := by
      have hlog := eventually_log_pow_le_rpow 1 4 (α := (1 : ℝ)) one_pos
      have hpow := eventually_rpow_le_rpow
        ((4 / ε_tol) * ((N + 1 : ℕ) : ℝ) *
          (2 * ((p_b + (k_x + 1) : ℕ) : ℝ) * (8 * h_star + h_star * (e_d : ℝ) * (C_Rsh + Real.log 2 + 7)) +
           (((N + (k_x + 1) : ℕ) : ℝ) + ((k_x + 1 : ℕ) : ℝ)) * (8 * h_star)))
        (a := (0 : ℝ)) (b := (1 : ℝ)) zero_lt_one
      filter_upwards [eventually_ge_atTop 2, hlog, hpow] with l hl hlg hp
      have hG_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
      have hG_pos : (0 : ℝ) < (l : ℝ) := zero_lt_one.trans_le hG_ge1
      rw [one_mul, Real.rpow_one] at hlg
      rw [Real.rpow_zero, mul_one, Real.rpow_one] at hp
      have hG23 : (l : ℝ) ^ (2 / 3 : ℝ) ≤ (l : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hG_ge1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
      have hG6_ge : (l : ℝ) ^ 2 ≤ (l : ℝ) ^ 6 := pow_le_pow_right₀ hG_ge1 (by norm_num)
      have hdiv1 : (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6 ≤ 1 / (l : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hG_pos]
        calc (l : ℝ) ^ (2 / 3 : ℝ) * (l : ℝ) ≤ (l : ℝ) * (l : ℝ) :=
              mul_le_mul_of_nonneg_right hG23 hG_pos.le
          _ = (l : ℝ) ^ 2 := (sq (l : ℝ)).symm
          _ ≤ (l : ℝ) ^ 6 := hG6_ge
          _ = 1 * (l : ℝ) ^ 6 := (one_mul _).symm
      have hdiv2 : h_star / (l : ℝ) ^ 2 ≤ h_star :=
        div_le_self hh_star.le (one_le_pow₀ hG_ge1)
      have hRG_le : (e_d : ℝ) * (C_Rsh * (Real.log (l : ℝ)) ^ 4 + Real.log 2 + 7) ≤
          (e_d : ℝ) * (C_Rsh + Real.log 2 + 7) * (l : ℝ) := by
        have hlog2_nn : 0 ≤ Real.log 2 + 7 := by linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
        have : C_Rsh * (Real.log (l : ℝ)) ^ 4 + Real.log 2 + 7 ≤ (C_Rsh + Real.log 2 + 7) * (l : ℝ) := by
          nlinarith only [hlg, hG_ge1, hC_Rsh, hlog2_nn]
        have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg e_d)
        linarith only [this]
      have hterm1 : 8 * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6 * (h_star / (l : ℝ) ^ 2) +
          (h_star / (l : ℝ) ^ 2) * ((e_d : ℝ) * (C_Rsh * (Real.log (l : ℝ)) ^ 4 + Real.log 2 + 7)) ≤
          (8 * h_star + h_star * (e_d : ℝ) * (C_Rsh + Real.log 2 + 7)) / (l : ℝ) := by
        have ha : 8 * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6 * (h_star / (l : ℝ) ^ 2) ≤ 8 * h_star / (l : ℝ) := by
          rw [show 8 * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6 = 8 * ((l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6) by ring]
          calc 8 * ((l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6) * (h_star / (l : ℝ) ^ 2)
              ≤ 8 * (1 / (l : ℝ)) * h_star :=
                mul_le_mul (mul_le_mul_of_nonneg_left hdiv1 (by norm_num)) hdiv2 (by positivity) (by positivity)
            _ = 8 * h_star / (l : ℝ) := by ring
        have hb : (h_star / (l : ℝ) ^ 2) * ((e_d : ℝ) * (C_Rsh * (Real.log (l : ℝ)) ^ 4 + Real.log 2 + 7)) ≤
            h_star * (e_d : ℝ) * (C_Rsh + Real.log 2 + 7) / (l : ℝ) := by
          calc (h_star / (l : ℝ) ^ 2) * ((e_d : ℝ) * (C_Rsh * (Real.log (l : ℝ)) ^ 4 + Real.log 2 + 7))
              ≤ (h_star / (l : ℝ) ^ 2) * ((e_d : ℝ) * (C_Rsh + Real.log 2 + 7) * (l : ℝ)) :=
                mul_le_mul_of_nonneg_left hRG_le (by positivity)
            _ = h_star * (e_d : ℝ) * (C_Rsh + Real.log 2 + 7) / (l : ℝ) := by field_simp [hG_pos.ne']
        rw [add_div]; linarith only [ha, hb]
      have hterm2 : 8 * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6 * h_star ≤ 8 * h_star / (l : ℝ) := by
        rw [show 8 * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6 = 8 * ((l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6) by ring]
        calc 8 * ((l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6) * h_star
            ≤ 8 * (1 / (l : ℝ)) * h_star :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv1 (by norm_num)) hh_star.le
          _ = 8 * h_star / (l : ℝ) := by ring
      have htot :
          ((N + 1 : ℕ) : ℝ) *
            (2 * (((p_b + (k_x + 1) : ℕ) : ℝ) *
              (8 * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6 * (h_star / (l : ℝ) ^ 2) +
                (h_star / (l : ℝ) ^ 2) * ((e_d : ℝ) * (C_Rsh * (Real.log (l : ℝ)) ^ 4 + Real.log 2 + 7)))) +
            (((N + (k_x + 1) : ℕ) : ℝ) + ((k_x + 1 : ℕ) : ℝ)) *
              (8 * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6 * h_star)) ≤
          ((N + 1 : ℕ) : ℝ) *
            (2 * ((p_b + (k_x + 1) : ℕ) : ℝ) * (8 * h_star + h_star * (e_d : ℝ) * (C_Rsh + Real.log 2 + 7)) +
             (((N + (k_x + 1) : ℕ) : ℝ) + ((k_x + 1 : ℕ) : ℝ)) * (8 * h_star)) / (l : ℝ) := by
        rw [mul_div_assoc ((N + 1 : ℕ) : ℝ)]
        refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
        rw [add_div]
        refine add_le_add ?_ ?_
        · calc 2 * (((p_b + (k_x + 1) : ℕ) : ℝ) * _)
              ≤ 2 * (((p_b + (k_x + 1) : ℕ) : ℝ) *
                  ((8 * h_star + h_star * (e_d : ℝ) * (C_Rsh + Real.log 2 + 7)) / (l : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterm1 (Nat.cast_nonneg _)) (by norm_num)
            _ = _ := by ring
        · calc (((N + (k_x + 1) : ℕ) : ℝ) + ((k_x + 1 : ℕ) : ℝ)) * _
              ≤ (((N + (k_x + 1) : ℕ) : ℝ) + ((k_x + 1 : ℕ) : ℝ)) * (8 * h_star / (l : ℝ)) :=
                mul_le_mul_of_nonneg_left hterm2 (by positivity)
            _ = _ := by ring
      refine htot.trans ?_
      rw [div_le_iff₀ hG_pos]
      have hmul := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ ε_tol / 4 by positivity)
      have heq : ε_tol / 4 * ((4 / ε_tol) * (((N + 1 : ℕ) : ℝ) *
          (2 * ((p_b + (k_x + 1) : ℕ) : ℝ) * (8 * h_star + h_star * (e_d : ℝ) * (C_Rsh + Real.log 2 + 7)) +
           (((N + (k_x + 1) : ℕ) : ℝ) + ((k_x + 1 : ℕ) : ℝ)) * (8 * h_star)))) =
          ((N + 1 : ℕ) : ℝ) *
          (2 * ((p_b + (k_x + 1) : ℕ) : ℝ) * (8 * h_star + h_star * (e_d : ℝ) * (C_Rsh + Real.log 2 + 7)) +
           (((N + (k_x + 1) : ℕ) : ℝ) + ((k_x + 1 : ℕ) : ℝ)) * (8 * h_star)) := by field_simp [hε_tol.ne']
      linarith only [hmul, heq]
    have hT2 : ∀ᶠ l : ℕ in atTop,
        ((N + 1 : ℕ) : ℝ) * (h_star * (N : ℝ) * (10 * (e_d : ℝ) * Real.sqrt N *
          Real.exp (-(3 / 4 : ℝ) * (l : ℝ) ^ 3))) ≤ ε_tol / 4 := by
      have h := eventually_pow_mul_exp_neg_rpow
        (((N + 1 : ℕ) : ℝ) * h_star * (N : ℝ) * (10 * (e_d : ℝ) * Real.sqrt N)) 0
        (c := 3 / 4) (α := ((3 : ℕ) : ℝ)) (δ := ε_tol / 4) (by norm_num) (by norm_num) (by positivity)
      filter_upwards [h] with l hl
      rw [pow_zero, mul_one, Real.rpow_natCast] at hl
      linarith only [hl]
    have hT3 : ∀ᶠ l : ℕ in atTop,
        (((N + 1 : ℕ) : ℝ) + (N : ℝ)) * (((N + (k_x + 1) : ℕ) : ℝ) * (2 * (l : ℝ) ^ (-(1 / 4 : ℝ)))) ≤ ε_tol / 4 := by
      have h := eventually_rpow_le_rpow
        ((4 / ε_tol) * ((((N + 1 : ℕ) : ℝ) + (N : ℝ)) * ((N + (k_x + 1) : ℕ) : ℝ) * 2))
        (a := (0 : ℝ)) (b := (1 / 4 : ℝ)) (by norm_num)
      filter_upwards [eventually_ge_atTop 1, h] with l hl hge
      have hG_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
      rw [Real.rpow_zero, mul_one] at hge
      have hmul := mul_le_mul_of_nonneg_right hge (show (0 : ℝ) ≤ (ε_tol / 4) * (l : ℝ) ^ (-(1 / 4 : ℝ)) by positivity)
      have hinv : (l : ℝ) ^ (1 / 4 : ℝ) * ((ε_tol / 4) * (l : ℝ) ^ (-(1 / 4 : ℝ))) = ε_tol / 4 := by
        rw [mul_left_comm, ← Real.rpow_add hG_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      have hlhs : (4 / ε_tol) * ((((N + 1 : ℕ) : ℝ) + (N : ℝ)) * ((N + (k_x + 1) : ℕ) : ℝ) * 2) *
          ((ε_tol / 4) * (l : ℝ) ^ (-(1 / 4 : ℝ))) =
          (((N + 1 : ℕ) : ℝ) + (N : ℝ)) * (((N + (k_x + 1) : ℕ) : ℝ) * (2 * (l : ℝ) ^ (-(1 / 4 : ℝ)))) := by
        field_simp [hε_tol.ne']
      linarith only [hmul, hinv, hlhs]
    have hT4 : ∀ᶠ l : ℕ in atTop,
        h_star * ((k + r : ℕ) : ℝ) * ((e_d : ℝ) / 2) * Real.exp (-2 * c_D0 * (l : ℝ) ^ 2) ≤ ε_tol / 4 := by
      have h := eventually_pow_mul_exp_neg_rpow
        (h_star * ((k + r : ℕ) : ℝ) * ((e_d : ℝ) / 2)) 0
        (c := 2 * c_D0) (α := ((2 : ℕ) : ℝ)) (δ := ε_tol / 4) (by positivity) (by norm_num) (by positivity)
      filter_upwards [h] with l hl
      rw [pow_zero, mul_one, Real.rpow_natCast] at hl
      have heq : -(2 * c_D0) * (l : ℝ) ^ 2 = -2 * c_D0 * (l : ℝ) ^ 2 := by ring
      rw [heq] at hl; exact hl
    filter_upwards [eventually_ge_atTop 2, hT1, hT2, hT3, hT4] with l hl ht1 ht2 ht3 ht4
    have hl2 : (l : ℝ) ^ 2 ≤ 2 * ((l ^ 2 - 1 : ℕ) : ℝ) := by
      have hsub : 1 ≤ l ^ 2 := Nat.one_le_pow 2 l (by omega)
      have hcast : ((l ^ 2 - 1 : ℕ) : ℝ) = (l : ℝ) ^ 2 - 1 := by rw [Nat.cast_sub hsub]; simp
      rw [hcast]
      have hG2 : (4 : ℝ) ≤ (l : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
        nlinarith only [this]
      linarith only [hG2]
    have hu_le : h_star / (2 * ((l ^ 2 - 1 : ℕ) : ℝ)) ≤ h_star / (l : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left hh_star.le (by positivity) hl2
    have hRG_nn : 0 ≤ (e_d : ℝ) * (C_Rsh * (Real.log (l : ℝ)) ^ 4 + Real.log 2 + 7) := by
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hlogl : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l))
      positivity
    have hcomb1 : ((N + 1 : ℕ) : ℝ) *
        (2 * (((p_b + (k_x + 1) : ℕ) : ℝ) *
          (8 * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6 * (h_star / (2 * ((l ^ 2 - 1 : ℕ) : ℝ))) +
            (h_star / (2 * ((l ^ 2 - 1 : ℕ) : ℝ))) * ((e_d : ℝ) * (C_Rsh * (Real.log (l : ℝ)) ^ 4 + Real.log 2 + 7)))) +
        (((N + (k_x + 1) : ℕ) : ℝ) + ((k_x + 1 : ℕ) : ℝ)) *
          (8 * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6 * h_star)) ≤ ε_tol / 4 := by
      refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hu_le (by positivity))
          (mul_le_mul_of_nonneg_right hu_le hRG_nn)) (Nat.cast_nonneg _)) (by norm_num)) le_rfl) hC_pos.le) ht1
    dsimp only
    linarith only [hcomb1, ht2, ht3, ht4]
  -- Combine all bounds at a single large `l`!
  filter_upwards [eventually_ge_atTop 2, h1, h_Cgs_exp, h_eps_small, h_cram_consts,
    h_exp6, h_log_pows, h_pol_tol] with l hl hBM hCgs_e heps_s hcram hexp6 hlp hpol
  intro G B_M D₀ S_min D_max C_gs B_A ε_gs B_R B_bord B_H_raw B_RM B_adj B_v B_V
    u_step R_G_hi err_sel ε_up ε_pol_hi
  have hG_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
  have hG_pos : 0 < G := zero_lt_one.trans_le hG_ge1
  have hG3_pos : 0 < G ^ 3 := by positivity
  have hBM_eq : B_M = G := max_eq_left hBM
  have hD₀_eq : D₀ = c_D0 * G ^ 2 := by
    simp only [D₀, c_D0, Nat.cast_mul, Nat.cast_pow]; ring
  have hSmin_inv : S_min⁻¹ = Real.exp (c_D0 * G ^ 2) := by
    rw [show S_min = Real.exp (-D₀) from rfl, ← Real.exp_neg, neg_neg, hD₀_eq]
  have hDmax_eq : D_max = (N.factorial : ℝ) * G ^ N := by simp only [D_max, hBM_eq]
  have hCgs_eq : C_gs = C_gs0 * G ^ (N * e_d) * Real.exp (c_D0 * G ^ 2) := by
    simp only [C_gs, C_gs0, hSmin_inv, hDmax_eq, mul_pow, ← pow_mul]; ring
  have hBA_eq : B_A = Real.sqrt N * S_max * G := by simp only [B_A, hBM_eq]; ring
  have hG_le_pow : G ^ (N * e_d + 1) ≤ G ^ (N * e_d + 2) := pow_le_pow_right₀ hG_ge1 (by omega)
  have hG0_le_pow : G ^ (N * e_d) ≤ G ^ (N * e_d + 2) := pow_le_pow_right₀ hG_ge1 (by omega)
  have h1_le_pow : (1 : ℝ) ≤ G ^ (N * e_d + 2) := one_le_pow₀ hG_ge1
  have hexp_D0_ge1 : (1 : ℝ) ≤ Real.exp (c_D0 * G ^ 2) := Real.one_le_exp (by positivity)
  have hexp_G3_ge1 : (1 : ℝ) ≤ Real.exp (G ^ 3) := Real.one_le_exp (by positivity)
  have hexp_G34_ge1 : (1 : ℝ) ≤ Real.exp (G ^ 3 / 4) := Real.one_le_exp (by positivity)
  -- 1. `ε_gs ≤ exp (-(3/4) * G^3)`
  have heps_num : C_gs * ((N : ℝ) * C_K * B_A + Real.sqrt (k_x + 1) * (b₀ : ℝ)) ≤
      Real.exp (G ^ 3 / 4) := by
    have hlin : (N : ℝ) * C_K * B_A + Real.sqrt (k_x + 1) * (b₀ : ℝ) ≤
        ((N : ℝ) * C_K * Real.sqrt N * S_max + Real.sqrt (k_x + 1) * (b₀ : ℝ)) * G := by
      rw [hBA_eq]
      have h0 : 0 ≤ Real.sqrt (k_x + 1) * (b₀ : ℝ) := by positivity
      nlinarith only [hG_ge1, h0]
    rw [hCgs_eq]
    calc (C_gs0 * G ^ (N * e_d) * Real.exp (c_D0 * G ^ 2)) *
            ((N : ℝ) * C_K * B_A + Real.sqrt (k_x + 1) * (b₀ : ℝ))
        ≤ (C_gs0 * G ^ (N * e_d) * Real.exp (c_D0 * G ^ 2)) *
            (((N : ℝ) * C_K * Real.sqrt N * S_max + Real.sqrt (k_x + 1) * (b₀ : ℝ)) * G) :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = C_eps0 * G ^ (N * e_d + 1) * Real.exp (c_D0 * G ^ 2) := by
          dsimp only [C_eps0]; rw [pow_succ]; ring
      _ ≤ (C_eps0 + C_BR0 + 1) * G ^ (N * e_d + 2) * Real.exp (c_D0 * G ^ 2) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hG_le_pow (by positivity) (by positivity))
            (Real.exp_pos _).le
          have hBR_nn : 0 ≤ C_BR0 := by positivity
          linarith only [hBR_nn]
      _ ≤ Real.exp (G ^ 3 / 4) := hCgs_e
  have heps_le : ε_gs ≤ Real.exp (-(3 / 4 : ℝ) * G ^ 3) := by
    dsimp only [ε_gs]
    rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    have hadd : -(3 / 4 : ℝ) * G ^ 3 + G ^ 3 = G ^ 3 / 4 := by ring
    rw [hadd]; exact heps_num
  have hsmall_gs : 5 * Real.sqrt N * ε_gs ≤ 1 / 2 := by
    calc 5 * Real.sqrt N * ε_gs
        ≤ (5 * Real.sqrt N + 1) * Real.exp (-(3 / 4 : ℝ) * G ^ 3) :=
          mul_le_mul (by linarith) heps_le (by positivity) (by positivity)
      _ ≤ 1 / 2 := heps_s
  -- 2. `B_R ≤ exp (2 * G^3)` and `B_bord ≤ exp ((N + 2) * G^3)`
  have hBR_le : B_R ≤ Real.exp (2 * G ^ 3) := by
    have h1' : 2 * (C_gs * B_A + 1) + C_K + (b₀ : ℝ) ≤ Real.exp (G ^ 3 / 4) := by
      calc 2 * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)
          = 2 * (C_gs0 * (Real.sqrt N * S_max)) * G ^ (N * e_d + 1) * Real.exp (c_D0 * G ^ 2) +
              (2 + C_K + (b₀ : ℝ)) := by rw [hCgs_eq, hBA_eq, pow_succ]; ring
        _ ≤ 2 * (C_gs0 * (Real.sqrt N * S_max)) * G ^ (N * e_d + 2) * Real.exp (c_D0 * G ^ 2) +
              (2 + C_K + (b₀ : ℝ)) * G ^ (N * e_d + 2) * Real.exp (c_D0 * G ^ 2) := by
            refine add_le_add (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hG_le_pow (by positivity)) (Real.exp_pos _).le) ?_
            have hge1 : (1 : ℝ) ≤ G ^ (N * e_d + 2) * Real.exp (c_D0 * G ^ 2) :=
              one_le_mul_of_one_le_of_one_le h1_le_pow hexp_D0_ge1
            have hnn : 0 ≤ 2 + C_K + (b₀ : ℝ) := by positivity
            nlinarith only [hge1, hnn]
        _ = C_BR0 * G ^ (N * e_d + 2) * Real.exp (c_D0 * G ^ 2) := by dsimp only [C_BR0]; ring
        _ ≤ (C_eps0 + C_BR0 + 1) * G ^ (N * e_d + 2) * Real.exp (c_D0 * G ^ 2) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (Real.exp_pos _).le
            have h0 : 0 ≤ C_eps0 := by positivity
            linarith only [h0]
        _ ≤ Real.exp (G ^ 3 / 4) := hCgs_e
    have hBR_step : B_R ≤ Real.exp (G ^ 3) * (2 * (C_gs * B_A + 1) + C_K + (b₀ : ℝ)) := by
      dsimp only [B_R]
      have hnn : 0 ≤ C_K + (b₀ : ℝ) := by positivity
      nlinarith only [hexp_G3_ge1, hnn]
    calc B_R ≤ Real.exp (G ^ 3) * Real.exp (G ^ 3 / 4) :=
          hBR_step.trans (mul_le_mul_of_nonneg_left h1' (Real.exp_pos _).le)
      _ = Real.exp (G ^ 3 + G ^ 3 / 4) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (2 * G ^ 3) := Real.exp_le_exp.mpr (by linarith only [hG3_pos])
  have hBbord_le : B_bord ≤ Real.exp (((N + 2 : ℕ) : ℝ) * G ^ 3) := by
    dsimp only [B_bord]
    refine max_le (hBR_le.trans (Real.exp_le_exp.mpr (by
      have h2le : (2 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 N
      nlinarith only [h2le, hG3_pos]))) ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    calc (2 : ℝ) ^ N * Real.exp ((N : ℝ) * G ^ 3)
        ≤ Real.exp (G ^ 3) * Real.exp ((N : ℝ) * G ^ 3) :=
          mul_le_mul_of_nonneg_right hcram.1 (Real.exp_pos _).le
      _ = Real.exp ((1 + (N : ℝ)) * G ^ 3) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (((N + 2 : ℕ) : ℝ) * G ^ 3) := by
          refine Real.exp_le_exp.mpr ?_
          push_cast; nlinarith only [hG3_pos]
  -- 3. `B_H_raw ≤ exp (K_H * G^3)`
  have hBbord_ge1 : 1 ≤ B_bord := by
    refine le_trans ?_ (le_max_left _ _)
    dsimp only [B_R]; have h0 : 0 ≤ 2 * Real.exp (G ^ 3) * (C_gs * B_A + 1) + (b₀ : ℝ) := by positivity
    linarith only [hC_K1, h0]
  have hBH_le : B_H_raw ≤ Real.exp ((K_H : ℝ) * G ^ 3) := by
    have hCB_ge1 : 1 ≤ C_K * B_bord := one_le_mul_of_one_le_of_one_le hC_K1 hBbord_ge1
    have hCB_le_pow : C_K * B_bord ≤ (C_K * B_bord) ^ (N + 1) :=
      le_self_pow₀ hCB_ge1 (Nat.succ_ne_zero N)
    have h1_le_pow' : (1 : ℝ) ≤ (C_K * B_bord) ^ (N + 1) := one_le_pow₀ hCB_ge1
    have hfact_le : C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (C_K * B_bord) ^ (N + 1)) ≤
        (2 + ((N + 1).factorial : ℝ)) * (C_K * B_bord) ^ (N + 1) := by nlinarith only [hCB_le_pow, h1_le_pow']
    have hBH_poly : B_H_raw ≤
        3 * ((1 + ((N + 1).factorial : ℝ)) * C_K ^ (N + 1) * ((N.factorial : ℝ) ^ (e_d - 1)) *
          ((N : ℝ) + 2) * G ^ (N * (e_d - 1) + 2)) * B_bord ^ (N + 1) := by
      have hD_ge1 : (1 : ℝ) ≤ (N.factorial : ℝ) ^ (e_d - 1) :=
        one_le_pow₀ (by exact_mod_cast Nat.factorial_pos N)
      have hNBM : (N : ℝ) * B_M + 1 ≤ ((N : ℝ) + 2) * G := by rw [hBM_eq]; nlinarith only [hG_ge1]
      have h1st : (C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (C_K * B_bord) ^ (N + 1))) *
          D_max ^ (e_d - 1) * ((N : ℝ) * B_M + 1) ≤
          2 * ((1 + ((N + 1).factorial : ℝ)) * C_K ^ (N + 1) * ((N.factorial : ℝ) ^ (e_d - 1)) *
            ((N : ℝ) + 2) * G ^ (N * (e_d - 1) + 2)) * B_bord ^ (N + 1) := by
        have h2f : (2 + ((N + 1).factorial : ℝ)) ≤ 2 * (1 + ((N + 1).factorial : ℝ)) := by
          have : (0 : ℝ) ≤ ((N + 1).factorial : ℝ) := Nat.cast_nonneg _
          linarith only [this]
        have hGpow : G ^ (N * (e_d - 1)) * G ≤ G ^ (N * (e_d - 1) + 2) := by
          rw [← pow_succ]; exact pow_le_pow_right₀ hG_ge1 (by omega)
        have hDpow : D_max ^ (e_d - 1) = (N.factorial : ℝ) ^ (e_d - 1) * G ^ (N * (e_d - 1)) := by
          rw [hDmax_eq, mul_pow, ← pow_mul]
        calc (C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (C_K * B_bord) ^ (N + 1))) *
                D_max ^ (e_d - 1) * ((N : ℝ) * B_M + 1)
            ≤ ((2 + ((N + 1).factorial : ℝ)) * (C_K * B_bord) ^ (N + 1)) *
                ((N.factorial : ℝ) ^ (e_d - 1) * G ^ (N * (e_d - 1))) * (((N : ℝ) + 2) * G) := by
              rw [hDpow]
              exact mul_le_mul (mul_le_mul_of_nonneg_right hfact_le (by positivity)) hNBM
                (by positivity) (by positivity)
          _ ≤ 2 * ((1 + ((N + 1).factorial : ℝ)) * C_K ^ (N + 1) * ((N.factorial : ℝ) ^ (e_d - 1)) *
                ((N : ℝ) + 2) * (G ^ (N * (e_d - 1)) * G)) * B_bord ^ (N + 1) := by
              rw [mul_pow C_K B_bord]
              have hnn : 0 ≤ C_K ^ (N + 1) * B_bord ^ (N + 1) *
                  ((N.factorial : ℝ) ^ (e_d - 1) * G ^ (N * (e_d - 1))) * (((N : ℝ) + 2) * G) := by positivity
              have := mul_le_mul_of_nonneg_right h2f hnn
              linarith only [this]
          _ ≤ _ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGpow (by positivity)) (by norm_num))
                (by positivity)
      have h2nd : B_R * (N : ℝ) * B_M + (b₀ : ℝ) + 1 ≤
          ((1 + ((N + 1).factorial : ℝ)) * C_K ^ (N + 1) * ((N.factorial : ℝ) ^ (e_d - 1)) *
            ((N : ℝ) + 2) * G ^ (N * (e_d - 1) + 2)) * B_bord ^ (N + 1) := by
        have hBR_le_b : B_R ≤ B_bord := le_max_left _ _
        have hb0_le_BR : (b₀ : ℝ) ≤ B_R := by
          dsimp only [B_R]; have h0 : 0 ≤ 2 * Real.exp (G ^ 3) * (C_gs * B_A + 1) + C_K := by positivity
          linarith only [h0]
        have hB_le_p : B_bord ≤ B_bord ^ (N + 1) := le_self_pow₀ hBbord_ge1 (Nat.succ_ne_zero N)
        have hCK_ge1 : (1 : ℝ) ≤ C_K ^ (N + 1) := one_le_pow₀ hC_K1
        have hG1 : G ≤ G ^ (N * (e_d - 1) + 2) := by
          simpa only [pow_one] using pow_le_pow_right₀ hG_ge1 (by omega : 1 ≤ N * (e_d - 1) + 2)
        have h1f : (1 : ℝ) ≤ 1 + ((N + 1).factorial : ℝ) := by
          have : (0 : ℝ) ≤ ((N + 1).factorial : ℝ) := Nat.cast_nonneg _
          linarith only [this]
        have hcoeff_ge : ((N : ℝ) + 2) * G ≤
            (1 + ((N + 1).factorial : ℝ)) * C_K ^ (N + 1) * ((N.factorial : ℝ) ^ (e_d - 1)) *
              ((N : ℝ) + 2) * G ^ (N * (e_d - 1) + 2) := by
          have hge1 : (1 : ℝ) ≤ (1 + ((N + 1).factorial : ℝ)) * C_K ^ (N + 1) * ((N.factorial : ℝ) ^ (e_d - 1)) :=
            one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1f hCK_ge1) hD_ge1
          calc ((N : ℝ) + 2) * G ≤ 1 * (((N : ℝ) + 2) * G ^ (N * (e_d - 1) + 2)) := by
                rw [one_mul]; exact mul_le_mul_of_nonneg_left hG1 (by positivity)
            _ ≤ ((1 + ((N + 1).factorial : ℝ)) * C_K ^ (N + 1) * ((N.factorial : ℝ) ^ (e_d - 1))) *
                (((N : ℝ) + 2) * G ^ (N * (e_d - 1) + 2)) :=
                mul_le_mul_of_nonneg_right hge1 (by positivity)
            _ = _ := by ring
        calc B_R * (N : ℝ) * B_M + (b₀ : ℝ) + 1
            ≤ B_bord * (N : ℝ) * G + B_bord * G + B_bord * G := by
              rw [hBM_eq]
              have h1' : (b₀ : ℝ) ≤ B_bord * G :=
                (hb0_le_BR.trans hBR_le_b).trans (le_mul_of_one_le_right (by positivity) hG_ge1)
              have h2' : (1 : ℝ) ≤ B_bord * G := one_le_mul_of_one_le_of_one_le hBbord_ge1 hG_ge1
              have h3' : B_R * (N : ℝ) * G ≤ B_bord * (N : ℝ) * G :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBR_le_b (Nat.cast_nonneg N)) hG_pos.le
              linarith only [h1', h2', h3']
          _ = (((N : ℝ) + 2) * G) * B_bord := by ring
          _ ≤ ((1 + ((N + 1).factorial : ℝ)) * C_K ^ (N + 1) * ((N.factorial : ℝ) ^ (e_d - 1)) *
                ((N : ℝ) + 2) * G ^ (N * (e_d - 1) + 2)) * B_bord ^ (N + 1) :=
              mul_le_mul hcoeff_ge hB_le_p (by positivity) (by positivity)
      dsimp only [B_H_raw]; linarith only [h1st, h2nd]
    have h3_le : (3 : ℝ) ≤ Real.exp (G ^ 3) := by
      have hG2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      have hG3 : (8 : ℝ) ≤ G ^ 3 := by
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ G ^ 3 := pow_le_pow_left₀ (by norm_num) hG2 3
      linarith only [Real.add_one_le_exp (G ^ 3), hG3]
    calc B_H_raw
        ≤ 3 * Real.exp (G ^ 3) * (Real.exp (((N + 2 : ℕ) : ℝ) * G ^ 3)) ^ (N + 1) := by
          refine hBH_poly.trans ?_
          exact mul_le_mul (mul_le_mul_of_nonneg_left hcram.2.1 (by norm_num))
            (pow_le_pow_left₀ (by positivity) hBbord_le (N + 1)) (by positivity) (by positivity)
      _ ≤ Real.exp (G ^ 3) * Real.exp (G ^ 3) * Real.exp (((N + 1 : ℕ) : ℝ) * (((N + 2 : ℕ) : ℝ) * G ^ 3)) := by
          rw [← Real.exp_nat_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3_le (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp ((2 + ((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ)) * G ^ 3) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((K_H : ℝ) * G ^ 3) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by positivity))
          dsimp only [K_H]; push_cast; linarith
  -- 4. `B_V ≤ exp (K_V * G^3)`
  have hBR_ge1 : 1 ≤ B_R := by
    dsimp only [B_R]; have h0 : 0 ≤ 2 * Real.exp (G ^ 3) * (C_gs * B_A + 1) + (b₀ : ℝ) := by positivity
    linarith only [hC_K1, h0]
  have hBRM_nn : 0 ≤ B_RM := mul_nonneg (mul_nonneg (zero_le_one.trans hBR_ge1) (Nat.cast_nonneg N))
    (hBM_eq ▸ hG_pos.le)
  have hBadj_nn : 0 ≤ B_adj := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hBRM_nn N)
  have hBv_nn : 0 ≤ B_v := mul_nonneg (mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (pow_nonneg hBadj_nn (N + 1)))) hBadj_nn
  have hBV_nn : 0 ≤ B_V := mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hBv_nn)
    (add_nonneg hBRM_nn (Nat.cast_nonneg _))
  have hBH_ge1 : 1 ≤ B_H_raw := by
    dsimp only [B_H_raw]
    have hDmax_nn : 0 ≤ D_max := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hBM_eq ▸ hG_pos.le) N)
    have h0 : 0 ≤ (C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (C_K * B_bord) ^ (N + 1))) *
        D_max ^ (e_d - 1) * ((N : ℝ) * B_M + 1) + B_R * (N : ℝ) * B_M + (b₀ : ℝ) := by
      have h1' : 0 ≤ C_K * B_bord := mul_nonneg (zero_le_one.trans hC_K1) (zero_le_one.trans hBbord_ge1)
      have h2' : 0 ≤ (N : ℝ) * B_M + 1 := add_nonneg (mul_nonneg (Nat.cast_nonneg N) (hBM_eq ▸ hG_pos.le)) zero_le_one
      have h3' : 0 ≤ B_R * (N : ℝ) * B_M := mul_nonneg (mul_nonneg (zero_le_one.trans hBR_ge1) (Nat.cast_nonneg N)) (hBM_eq ▸ hG_pos.le)
      have h4' : 0 ≤ D_max ^ (e_d - 1) := pow_nonneg hDmax_nn _
      have h5' : 0 ≤ C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (C_K * B_bord) ^ (N + 1)) := by positivity
      exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg h5' h4') h2') h3') (Nat.cast_nonneg _)
    linarith only [h0]
  have hBH_pos : 0 < B_H_raw := zero_lt_one.trans_le hBH_ge1
  have hBH_nn : 0 ≤ B_H_raw := hBH_pos.le
  have hBV_le : B_V ≤ Real.exp ((K_V : ℝ) * G ^ 3) := by
    have hBRM_eq : B_RM = B_R * (N : ℝ) * G := by dsimp only [B_RM]; rw [hBM_eq]
    have hBRM_le : B_RM ≤ (N : ℝ) * G * Real.exp (2 * G ^ 3) := by
      rw [hBRM_eq]
      calc B_R * (N : ℝ) * G ≤ Real.exp (2 * G ^ 3) * (N : ℝ) * G :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBR_le (Nat.cast_nonneg N)) hG_pos.le
        _ = _ := by ring
    have hBadj_le : B_adj ≤ (N.factorial : ℝ) * ((N : ℝ) * G) ^ N * Real.exp ((2 * (N : ℝ)) * G ^ 3) := by
      dsimp only [B_adj]
      calc (N.factorial : ℝ) * B_RM ^ N
          ≤ (N.factorial : ℝ) * ((N : ℝ) * G * Real.exp (2 * G ^ 3)) ^ N :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBRM_nn hBRM_le N) (Nat.cast_nonneg _)
        _ = (N.factorial : ℝ) * ((N : ℝ) * G) ^ N * Real.exp ((2 * (N : ℝ)) * G ^ 3) := by
            rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc]; congr 2; ring
    have hBRM_plus : B_RM + (b₀ : ℝ) ≤ ((N : ℝ) + (b₀ : ℝ) + 2) * G * Real.exp (2 * G ^ 3) := by
      have hb0_le : (b₀ : ℝ) ≤ (b₀ : ℝ) * G * Real.exp (2 * G ^ 3) := by
        have hge1 : (1 : ℝ) ≤ G * Real.exp (2 * G ^ 3) :=
          one_le_mul_of_one_le_of_one_le hG_ge1 (Real.one_le_exp (by positivity))
        have h0 : 0 ≤ (b₀ : ℝ) := Nat.cast_nonneg _
        nlinarith only [hge1, h0]
      have h2nn : 0 ≤ 2 * G * Real.exp (2 * G ^ 3) := by positivity
      linarith only [hBRM_le, hb0_le, h2nn]
    have hNpow_le : ((N : ℝ) ^ (N * (N + 2))) ≤ Real.exp (((N : ℝ) * ((N + 2 : ℕ) : ℝ)) * G ^ 3) := by
      have hN_le_exp : (N : ℝ) ≤ Real.exp (G ^ 3) := by
        have h1 : (N : ℝ) ≤ ((N + 1).factorial : ℝ) := by
          have : N ≤ (N + 1).factorial := le_trans (Nat.le_succ N) (Nat.self_le_factorial (N + 1))
          exact_mod_cast this
        have h2 : ((N + 1).factorial : ℝ) ≤ (1 + ((N + 1).factorial : ℝ)) * C_K ^ (N + 1) *
            ((N.factorial : ℝ) ^ (e_d - 1)) * ((N : ℝ) + 2) * G ^ (N * (e_d - 1) + 2) := by
          have hCK : (1 : ℝ) ≤ C_K ^ (N + 1) := one_le_pow₀ hC_K1
          have hDf : (1 : ℝ) ≤ (N.factorial : ℝ) ^ (e_d - 1) :=
            one_le_pow₀ (by exact_mod_cast Nat.factorial_pos N)
          have hGp : (1 : ℝ) ≤ G ^ (N * (e_d - 1) + 2) := one_le_pow₀ hG_ge1
          have hN2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by
            have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; linarith only [this]
          have hge1 : (1 : ℝ) ≤ C_K ^ (N + 1) * ((N.factorial : ℝ) ^ (e_d - 1)) *
              ((N : ℝ) + 2) * G ^ (N * (e_d - 1) + 2) :=
            one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCK hDf) hN2) hGp
          have hf0 : 0 ≤ ((N + 1).factorial : ℝ) := Nat.cast_nonneg _
          calc ((N + 1).factorial : ℝ) ≤ (1 + ((N + 1).factorial : ℝ)) * 1 := by linarith only [hf0]
            _ ≤ (1 + ((N + 1).factorial : ℝ)) * (C_K ^ (N + 1) * ((N.factorial : ℝ) ^ (e_d - 1)) *
                  ((N : ℝ) + 2) * G ^ (N * (e_d - 1) + 2)) :=
                mul_le_mul_of_nonneg_left hge1 (by positivity)
            _ = _ := by ring
        exact (h1.trans h2).trans hcram.2.1
      have hcast : ((N : ℝ) * ((N + 2 : ℕ) : ℝ)) * G ^ 3 = ((N * (N + 2) : ℕ) : ℝ) * G ^ 3 := by
        push_cast; ring
      rw [hcast, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_exp (N * (N + 2))
    have hBadj_pow : B_adj ^ (N + 1) * B_adj = B_adj ^ (N + 2) := (pow_succ B_adj (N + 1)).symm
    have hBV_eq : B_V = (N : ℝ) * (2 * (N : ℝ)) * ((N : ℝ) * (N.factorial : ℝ)) *
        B_adj ^ (N + 2) * (B_RM + (b₀ : ℝ)) := by
      dsimp only [B_V, B_v]; rw [← hBadj_pow]; ring
    rw [hBV_eq]
    have hBadj_N2 : B_adj ^ (N + 2) ≤
        ((N.factorial : ℝ) ^ (N + 2)) * ((N : ℝ) ^ (N * (N + 2))) * (G ^ (N * (N + 2))) *
          Real.exp ((2 * (N : ℝ) * ((N + 2 : ℕ) : ℝ)) * G ^ 3) := by
      calc B_adj ^ (N + 2)
          ≤ ((N.factorial : ℝ) * ((N : ℝ) * G) ^ N * Real.exp ((2 * (N : ℝ)) * G ^ 3)) ^ (N + 2) :=
            pow_le_pow_left₀ hBadj_nn hBadj_le (N + 2)
        _ = ((N.factorial : ℝ) ^ (N + 2)) * (((N : ℝ) * G) ^ N) ^ (N + 2) *
              Real.exp ((2 * (N : ℝ) * ((N + 2 : ℕ) : ℝ)) * G ^ 3) := by
            rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        _ = _ := by rw [← pow_mul, mul_pow]; ring
    have hG_pow_le : G ^ (N * (N + 2)) * G ≤ G ^ (N * (N + 2) + 2) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hG_ge1 (by omega)
    calc (N : ℝ) * (2 * (N : ℝ)) * ((N : ℝ) * (N.factorial : ℝ)) * B_adj ^ (N + 2) * (B_RM + (b₀ : ℝ))
        ≤ (N : ℝ) * (2 * (N : ℝ)) * ((N : ℝ) * (N.factorial : ℝ)) *
            (((N.factorial : ℝ) ^ (N + 2)) * ((N : ℝ) ^ (N * (N + 2))) * (G ^ (N * (N + 2))) *
              Real.exp ((2 * (N : ℝ) * ((N + 2 : ℕ) : ℝ)) * G ^ 3)) *
            (((N : ℝ) + (b₀ : ℝ) + 2) * G * Real.exp (2 * G ^ 3)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hBadj_N2 (by positivity)) hBRM_plus
            (add_nonneg hBRM_nn (Nat.cast_nonneg _)) (by positivity)
      _ = ((N : ℝ) * (2 * (N : ℝ)) * ((N : ℝ) * (N.factorial : ℝ)) * ((N.factorial : ℝ) ^ (N + 2)) *
            ((N : ℝ) + (b₀ : ℝ) + 2) * (G ^ (N * (N + 2)) * G)) *
            ((N : ℝ) ^ (N * (N + 2))) *
            (Real.exp ((2 * (N : ℝ) * ((N + 2 : ℕ) : ℝ)) * G ^ 3) * Real.exp (2 * G ^ 3)) := by ring
      _ ≤ Real.exp (G ^ 3) * Real.exp (((N : ℝ) * ((N + 2 : ℕ) : ℝ)) * G ^ 3) *
            (Real.exp ((2 * (N : ℝ) * ((N + 2 : ℕ) : ℝ)) * G ^ 3) * Real.exp (2 * G ^ 3)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hNpow_le (by positivity) (by positivity)) (by positivity)
          exact (mul_le_mul_of_nonneg_left hG_pow_le (by positivity)).trans hcram.2.2.2.2
      _ = Real.exp ((1 + (N : ℝ) * ((N + 2 : ℕ) : ℝ) + 2 * (N : ℝ) * ((N + 2 : ℕ) : ℝ) + 2) * G ^ 3) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp ((K_V : ℝ) * G ^ 3) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by positivity))
          dsimp only [K_V]; push_cast; linarith
  -- 5. Cramer bounds for `H_rev` and `V_mat`!
  have hcramer_H : ((N_full.factorial : ℝ) * B_H_raw ^ N_full) ^ e_d < Real.exp (G ^ 6) := by
    calc ((N_full.factorial : ℝ) * B_H_raw ^ N_full) ^ e_d
        ≤ (Real.exp (G ^ 3) * (Real.exp ((K_H : ℝ) * G ^ 3)) ^ N_full) ^ e_d :=
          pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hBH_nn _))
            (mul_le_mul hcram.2.2.1 (pow_le_pow_left₀ hBH_nn hBH_le N_full) (pow_nonneg hBH_nn _) (Real.exp_pos _).le) e_d
      _ = Real.exp (((e_d : ℝ) * (1 + (N_full : ℝ) * (K_H : ℝ))) * G ^ 3) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
      _ < Real.exp (G ^ 6) := Real.exp_lt_exp.mpr (by linarith only [hexp6.1, hG3_pos])
  have hcramer_V : (((p_b + (k_x + 1)).factorial : ℝ) * B_V ^ (p_b + (k_x + 1))) ^ e_d < Real.exp (G ^ 6) := by
    calc (((p_b + (k_x + 1)).factorial : ℝ) * B_V ^ (p_b + (k_x + 1))) ^ e_d
        ≤ (Real.exp (G ^ 3) * (Real.exp ((K_V : ℝ) * G ^ 3)) ^ (p_b + (k_x + 1))) ^ e_d :=
          pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hBV_nn _))
            (mul_le_mul hcram.2.2.2.1 (pow_le_pow_left₀ hBV_nn hBV_le _) (pow_nonneg hBV_nn _) (Real.exp_pos _).le) e_d
      _ = Real.exp (((e_d : ℝ) * (1 + ((p_b + (k_x + 1) : ℕ) : ℝ) * (K_V : ℝ))) * G ^ 3) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
      _ < Real.exp (G ^ 6) := Real.exp_lt_exp.mpr (by linarith only [hexp6.2, hG3_pos])
  -- 6. Log bounds for `hlog_BH_bd`, `hW_max_bd`, `hnorm_bd`
  have hlog_BH : Real.log (max 1 B_H_raw) ≤ (K_H : ℝ) * G ^ 3 := by
    rw [max_eq_right hBH_ge1]
    exact (Real.log_le_log hBH_pos hBH_le).trans_eq (Real.log_exp _)
  have hlog_prod1 : Real.log (Real.sqrt N_full * B_H_raw * S_max) ≤
      Real.log (max 1 (Real.sqrt N_full * S_max)) + (K_H : ℝ) * G ^ 3 := by
    have hNf : 0 < N_full := by dsimp only [N_full]; omega
    have hpos : 0 < Real.sqrt N_full * B_H_raw * S_max :=
      mul_pos (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNf)) hBH_pos) (zero_lt_one.trans_le hS_max1)
    have hle : Real.sqrt N_full * B_H_raw * S_max ≤
        max 1 (Real.sqrt N_full * S_max) * Real.exp ((K_H : ℝ) * G ^ 3) := by
      calc Real.sqrt N_full * B_H_raw * S_max = (Real.sqrt N_full * S_max) * B_H_raw := by ring
        _ ≤ max 1 (Real.sqrt N_full * S_max) * Real.exp ((K_H : ℝ) * G ^ 3) :=
          mul_le_mul (le_max_right _ _) hBH_le hBH_nn (le_trans zero_le_one (le_max_left _ _))
    exact (Real.log_le_log hpos hle).trans_eq (by
      rw [Real.log_mul (lt_of_lt_of_le one_pos (le_max_left _ _)).ne' (Real.exp_pos _).ne', Real.log_exp])
  have hlog_prod2 : Real.log ((N_full.factorial : ℝ) * B_H_raw ^ N_full) ≤
      Real.log (max 1 (N_full.factorial : ℝ)) + (N_full : ℝ) * (K_H : ℝ) * G ^ 3 := by
    have hpos : 0 < (N_full.factorial : ℝ) * B_H_raw ^ N_full :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos N_full)) (pow_pos hBH_pos _)
    have hle : (N_full.factorial : ℝ) * B_H_raw ^ N_full ≤
        max 1 (N_full.factorial : ℝ) * Real.exp ((N_full : ℝ) * (K_H : ℝ) * G ^ 3) := by
      calc (N_full.factorial : ℝ) * B_H_raw ^ N_full
          ≤ max 1 (N_full.factorial : ℝ) * (Real.exp ((K_H : ℝ) * G ^ 3)) ^ N_full :=
            mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ hBH_nn hBH_le N_full)
              (pow_nonneg hBH_nn _) (le_trans zero_le_one (le_max_left _ _))
        _ = max 1 (N_full.factorial : ℝ) * Real.exp ((N_full : ℝ) * (K_H : ℝ) * G ^ 3) := by
            rw [← Real.exp_nat_mul]; congr 2; ring
    exact (Real.log_le_log hpos hle).trans_eq (by
      rw [Real.log_mul (lt_of_lt_of_le one_pos (le_max_left _ _)).ne' (Real.exp_pos _).ne', Real.log_exp])
  have hlog_bd : G * (N_full : ℝ) * (e_d : ℝ) *
      (D₀ + Real.log (Real.sqrt N_full * B_H_raw * S_max) +
        Real.log ((N_full.factorial : ℝ) * B_H_raw ^ N_full)) ≤ G ^ 80 := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_of_eq hD₀_eq) hlog_prod1) hlog_prod2)
      (by positivity)) hlp.1
  have hWmax_bd : (e_d : ℝ) * G ^ 102 + G * (e_d : ℝ) * Real.log (Real.sqrt N_full * B_H_raw * S_max) ≤ G ^ 104 :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog_prod1 (by positivity))).trans hlp.2.1
  have hnorm_bd : G ^ 102 + G ^ 3 + C_Rsh * (Real.log G) ^ 4 + G * Real.log (max 1 (N_full : ℝ)) +
      G * Real.log (max 1 B_H_raw) + C_Rsh * (Real.log G) ^ 4 ≤ G ^ 105 := by
    have h1' : G * Real.log (max 1 B_H_raw) ≤ G * ((K_H : ℝ) * G ^ 3) :=
      mul_le_mul_of_nonneg_left hlog_BH hG_pos.le
    linarith only [h1', hlp.2.2]
  -- 7. Polarization error bound!
  have hpol_bd : ((N + 1 : ℕ) : ℝ) * ε_pol_hi + (N : ℝ) * ε_up +
      h_star * ((k + r : ℕ) : ℝ) * ((e_d : ℝ) / 2) * Real.log (1 + Real.exp (-2 * D₀)) ≤ ε_tol := by
    have hlog_exp : Real.log (1 + Real.exp (-2 * D₀)) ≤ Real.exp (-2 * c_D0 * G ^ 2) := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + Real.exp (-2 * D₀) by positivity)
      have heq : -2 * D₀ = -2 * c_D0 * G ^ 2 := by rw [hD₀_eq]; ring
      rw [heq] at h1 ⊢; linarith only [h1]
    have hterm_eps : h_star * (N : ℝ) * (10 * (e_d : ℝ) * Real.sqrt N * ε_gs) ≤
        h_star * (N : ℝ) * (10 * (e_d : ℝ) * Real.sqrt N * Real.exp (-(3 / 4 : ℝ) * G ^ 3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heps_le (by positivity)) (by positivity)
    have hterm_log : h_star * ((k + r : ℕ) : ℝ) * ((e_d : ℝ) / 2) * Real.log (1 + Real.exp (-2 * D₀)) ≤
        h_star * ((k + r : ℕ) : ℝ) * ((e_d : ℝ) / 2) * Real.exp (-2 * c_D0 * G ^ 2) :=
      mul_le_mul_of_nonneg_left hlog_exp (by positivity)
    have h1' : ((N + 1 : ℕ) : ℝ) * ε_pol_hi ≤
        ((N + 1 : ℕ) : ℝ) *
          (2 * (((p_b + (k_x + 1) : ℕ) : ℝ) * (8 * G ^ (2 / 3 : ℝ) / G ^ 6 * u_step + u_step * R_G_hi)) +
            (((N + (k_x + 1) : ℕ) : ℝ) + ((k_x + 1 : ℕ) : ℝ)) * (8 * G ^ (2 / 3 : ℝ) / G ^ 6 * h_star) +
            h_star * (N : ℝ) * (10 * (e_d : ℝ) * Real.sqrt N * Real.exp (-(3 / 4 : ℝ) * G ^ 3)) + ε_up) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      dsimp only [ε_pol_hi]
      linarith only [hterm_eps]
    dsimp only at hpol
    linarith only [h1', hterm_log, hpol]
  exact ⟨hsmall_gs, hcramer_H, hcramer_V, hlog_bd, hWmax_bd, hnorm_bd, hpol_bd⟩

/-- Helper bounding `batchRingMulLog bas q δ` when `RingOfIntegers.basis K` coordinates of `δ`
are bounded by `M ≥ 1`. -/
private lemma batchRingMulLog_le_of_basis_bound {K : Type} [Field K] [NumberField K]
    (bas : Module.Basis (K →+* ℂ) ℤ (𝓞 K)) {d_bas : ℝ}
    (hbas_to : ∀ (x : 𝓞 K) (r₀ : ℝ), (∀ ρ : K →+* ℂ, ‖ρ (x : K)‖ ≤ Real.exp r₀) →
      ∀ s : K →+* ℂ, |(bas.equivFun x s : ℝ)| ≤ Real.exp (r₀ + d_bas))
    (q : ℕ) (δ : 𝓞 K) {M : ℝ} (hM1 : 1 ≤ M)
    (hδ : ∀ s, |((NumberField.RingOfIntegers.basis K).equivFun δ s : ℝ)| ≤ M) :
    let b0 := NumberField.RingOfIntegers.basis K
    let C_rb : ℝ := 1 + ∑ s, ∑ ρ : K →+* ℂ, ‖ρ ((b0 s : 𝓞 K) : K)‖
    let C_1 : ℝ := ∑ s : K →+* ℂ, |(bas.equivFun (1 : 𝓞 K) s : ℝ)|
    batchRingMulLog bas q δ ≤
      Real.log (max 1 (q : ℝ)) + 2 * Real.log (basisMulConst bas) +
      Real.log (max 1 ((Module.finrank ℚ K : ℝ) * (C_rb * Real.exp d_bas) + C_1)) + Real.log M := by
  intro b0 C_rb C_1
  have hCrb_ge1 : 1 ≤ C_rb := by
    dsimp only [C_rb]
    have h0 : 0 ≤ ∑ s, ∑ ρ : K →+* ℂ, ‖ρ ((b0 s : 𝓞 K) : K)‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [h0]
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hρ_bd : ∀ ρ : K →+* ℂ, ‖ρ (δ : K)‖ ≤ Real.exp (Real.log (C_rb * M)) := by
    intro ρ
    rw [Real.exp_log (mul_pos (zero_lt_one.trans_le hCrb_ge1) hM_pos)]
    have hrep : δ = ∑ s, (b0.repr δ s) • b0 s := (b0.sum_repr δ).symm
    have hmap : ρ (δ : K) = ∑ s, (b0.equivFun δ s : ℂ) * ρ ((b0 s : 𝓞 K) : K) := by
      conv_lhs => rw [hrep]
      rw [show ((∑ s, (b0.repr δ s) • b0 s : 𝓞 K) : K) = ∑ s, ((b0.repr δ s • b0 s : 𝓞 K) : K) from
          map_sum (algebraMap (𝓞 K) K) _ _,
        map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [zsmul_eq_mul, show ((((b0.repr δ s : 𝓞 K) * b0 s : 𝓞 K) : K)) =
          ((b0.repr δ s : ℤ) : K) * (b0 s : K) by push_cast; rfl, map_mul, map_intCast]
      simp [Module.Basis.equivFun_apply]
    rw [hmap]
    calc ‖∑ s, (b0.equivFun δ s : ℂ) * ρ ((b0 s : 𝓞 K) : K)‖
        ≤ ∑ s, ‖(b0.equivFun δ s : ℂ) * ρ ((b0 s : 𝓞 K) : K)‖ := norm_sum_le _ _
      _ = ∑ s, |(b0.equivFun δ s : ℝ)| * ‖ρ ((b0 s : 𝓞 K) : K)‖ :=
          Finset.sum_congr rfl fun s _ => by rw [norm_mul, Complex.norm_intCast]
      _ ≤ ∑ s, M * ‖ρ ((b0 s : 𝓞 K) : K)‖ :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hδ s) (norm_nonneg _)
      _ = (∑ s, ‖ρ ((b0 s : 𝓞 K) : K)‖) * M := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ C_rb * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM_pos.le
          have hsub : ∑ s, ‖ρ ((b0 s : 𝓞 K) : K)‖ ≤ ∑ s, ∑ ρ' : K →+* ℂ, ‖ρ' ((b0 s : 𝓞 K) : K)‖ :=
            Finset.sum_le_sum fun s _ =>
              Finset.single_le_sum (f := fun ρ' : K →+* ℂ => ‖ρ' ((b0 s : 𝓞 K) : K)‖)
                (fun _ _ => norm_nonneg _) (Finset.mem_univ ρ)
          dsimp only [C_rb]; linarith only [hsub]
  have hs_bd : ∀ s : K →+* ℂ, |(bas.equivFun δ s : ℝ)| ≤ (C_rb * Real.exp d_bas) * M := by
    intro s
    have h1 := hbas_to δ (Real.log (C_rb * M)) hρ_bd s
    rw [Real.exp_add, Real.exp_log (mul_pos (zero_lt_one.trans_le hCrb_ge1) hM_pos)] at h1
    linarith only [h1]
  have hsum_bd : ∑ s : K →+* ℂ, |(bas.equivFun δ s : ℝ)| + C_1 ≤
      max 1 ((Module.finrank ℚ K : ℝ) * (C_rb * Real.exp d_bas) + C_1) * M := by
    have hsum1 : ∑ s : K →+* ℂ, |(bas.equivFun δ s : ℝ)| ≤
        (Module.finrank ℚ K : ℝ) * (C_rb * Real.exp d_bas) * M := by
      calc ∑ s : K →+* ℂ, |(bas.equivFun δ s : ℝ)|
          ≤ ∑ _s : K →+* ℂ, (C_rb * Real.exp d_bas) * M := Finset.sum_le_sum fun s _ => hs_bd s
        _ = (Fintype.card (K →+* ℂ) : ℝ) * ((C_rb * Real.exp d_bas) * M) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (Module.finrank ℚ K : ℝ) * (C_rb * Real.exp d_bas) * M := by
            rw [NumberField.Embeddings.card K ℂ]; ring
    have hC1_nn : 0 ≤ C_1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hC1_le : C_1 ≤ C_1 * M := le_mul_of_one_le_right hC1_nn hM1
    calc ∑ s : K →+* ℂ, |(bas.equivFun δ s : ℝ)| + C_1
        ≤ ((Module.finrank ℚ K : ℝ) * (C_rb * Real.exp d_bas) + C_1) * M := by
          linarith only [hsum1, hC1_le]
      _ ≤ max 1 ((Module.finrank ℚ K : ℝ) * (C_rb * Real.exp d_bas) + C_1) * M :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hM_pos.le
  unfold batchRingMulLog
  have hlog_le :
      Real.log (max 1 (∑ s : K →+* ℂ, |(bas.equivFun δ s : ℝ)| + C_1)) ≤
        Real.log (max 1 ((Module.finrank ℚ K : ℝ) * (C_rb * Real.exp d_bas) + C_1)) + Real.log M := by
    have hpos_l : 0 < max 1 ((Module.finrank ℚ K : ℝ) * (C_rb * Real.exp d_bas) + C_1) :=
      lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [← Real.log_mul hpos_l.ne' hM_pos.ne']
    refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le ?_ hsum_bd)
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hM1
  dsimp only [C_1] at hlog_le ⊢
  have hlog_eq : (∑ s : K →+* ℂ, |(bas.equivFun δ s : ℝ)| + ∑ s : K →+* ℂ, |(bas.equivFun (1 : 𝓞 K) s : ℝ)|) =
      (@Finset.univ (K →+* ℂ) (Fintype.ofFinite _)).sum (fun s => |(bas.equivFun δ s : ℝ)|) +
      (@Finset.univ (K →+* ℂ) (Fintype.ofFinite _)).sum (fun s => |(bas.equivFun (1 : 𝓞 K) s : ℝ)|) := by
    congr 1 <;> exact congrArg (fun inst => @Finset.sum _ _ _ (@Finset.univ _ inst) _) (Subsingleton.elim _ _)
  rw [← hlog_eq]
  linarith only [hlog_le]

set_option maxHeartbeats 1200000 in
/-- **Master asymptotic parameter existence (`exists_thmCParams`)**:
for any Galois number field `K` with `hCheb : ChebotarevResult K`, gate tree `tree`, marking slots,
row matrix `L_row`, finite prime set `S_P`, and positive tolerances `(h_star, slack, ε_tol, a_max)`,
there exists a full `ThmCParams` bundle for all sufficiently large `l : ℕ`! -/
theorem exists_thmCParams (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (hCheb : ChebotarevResult K) (tree : GateTree) (k r : ℕ) [NeZero (k + r)]
    {ι_s : Type*} [Fintype ι_s] (slots : ι_s → MarkingSlot K tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (L_row : Fin k → Fin r → 𝓞 K) (S_P : Finset Nat.Primes)
    {h_star slack ε_tol : ℝ} (hh_star : 0 < h_star) (hslack : 0 < slack) (hε_tol : 0 < ε_tol)
    (a_max : ℕ) :
    ∀ᶠ l : ℕ in atTop, Nonempty (ThmCParams K tree k r slots L_row S_P h_star slack ε_tol a_max l) := by
  let e : ℕ := Module.finrank ℚ K
  have he_pos : 0 < e := Module.finrank_pos
  let σ : Fin e ≃ Gal(K/ℚ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank])
  let D_prod : ℕ := ∏ p ∈ S_P, p.val
  have hD_prod_pos : 0 < D_prod := Finset.prod_pos fun p _ => p.property.pos
  let D_step : ℕ := if 1 < D_prod then D_prod else 2
  have hD_step_gt1 : 1 < D_step := by dsimp only [D_step]; split_ifs with h <;> omega
  have hD_prod_dvd_step : D_prod ∣ D_step := by
    dsimp only [D_step]; split_ifs with h
    · exact dvd_rfl
    · have : D_prod = 1 := by omega
      rw [this]; exact one_dvd _
  let M_excl : ℕ := D_step * (NumberField.discr K).natAbs
  have hM_excl_pos : 0 < M_excl :=
    Nat.mul_pos (zero_lt_one.trans hD_step_gt1) (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  let hRW : RawWindows K := raw_windows_of_chebotarev hCheb
  obtain ⟨bas, d_bas, hd_bas_nn, hbas_to, hbas_from⟩ := exists_basis_embedding_bounds K
  obtain ⟨C_K, hC_K1, hrev⟩ := lem_C6_reverse_uniform K
  obtain ⟨c_ch, X₀_ch, hc_ch_pos, hX₀_ge2, hcheb_dyad⟩ := chebotarev_split_primes_dyadic_uniform hCheb
  obtain ⟨b_fam, H₀, Y_fam, B_lo, hb_fam_pos, hB_lo_nn, hfam⟩ :=
    growing_family_polylog K tree hD_step_gt1 hslack
  -- Schedule + size polynomials (inlining `controlled_placements` to retain `d_min` and `SizeRange`)
  obtain ⟨R_sched, C_corr, θ, C_phase, δ_strip, hC_corr_nn, hθ_pos, hθ_lt_C, hδ_strip, hgp⟩ :=
    growing_placements hRW M_excl hM_excl_pos (patternOfSlots σ (actSlots slots))
      (patternOfSlots_apart σ (actSlots slots) (actSlots_disj slots hdisj))
      (patternOfSlots_zero σ (actSlots slots))
  obtain ⟨d_min, hd_min_pos, hd_min_le, hd_min_raw⟩ :=
    marker_minimum (patternOfSlots σ (actSlots slots)) k hδ_strip
  let D₁ : Polynomial ℝ :=
    oldPoly K (patternOfSlots σ (actSlots slots)) k e R_sched C_corr d_min (tree.numLeaves : ℝ) H₀
  let D₂ : Polynomial ℝ := freshPoly e (tree.numLeaves : ℝ)
  have htot_neg : TwoBand.Calibration.Period.Negligible
      (totalLoss (patternOfSlots σ (actSlots slots)) k e D₁ D₂) :=
    totalLoss_negligible (patternOfSlots σ (actSlots slots)) k e D₁ D₂
  -- Fixed constants for `B_M`, `S_max`, `R_sh`, old bands, and patterns
  let B_M_const : ℝ := 1 + ∑ i : Fin k, ∑ j : Fin r, ∑ ρ : K →+* ℂ, ‖ρ (L_row i j : K)‖
  let S_max : ℝ := Real.exp ((∑ i : Fin k, rowWeight slots i) / (e : ℝ))
  have hband_nn : ∀ D : Band, 0 ≤ D.len := fun D =>
    (Real.log_pos ((one_lt_div D.pos).mpr D.lt)).le
  have hS_max1 : 1 ≤ S_max := Real.one_le_exp (div_nonneg
    (Finset.sum_nonneg fun i _ => by
      unfold rowWeight
      refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun u _ => ?_
      split_ifs <;> [exact hband_nn _; exact le_rfl])
    (Nat.cast_nonneg e))
  let b0 := NumberField.RingOfIntegers.basis K
  let C_rb : ℝ := 1 + ∑ s, ∑ ρ : K →+* ℂ, ‖ρ ((b0 s : 𝓞 K) : K)‖
  let C_1 : ℝ := ∑ s : K →+* ℂ, |(bas.equivFun (1 : 𝓞 K) s : ℝ)|
  let C_Rsh : ℝ :=
    (tree.numLeaves : ℝ) * (2 + Real.log (2 * (b_fam : ℝ)) + 2 * (Real.log (1 + (D_step : ℝ) ^ 2 + B_lo) + 2) +
      Real.log 2 + d_bas) +
    (tree.numInternal : ℝ) * (205 + Real.log (2 * (b_fam : ℝ)) + 2 * Real.log (basisMulConst bas) +
      Real.log (max 1 ((e : ℝ) * (C_rb * Real.exp d_bas) + C_1)) + Real.log ((D_step : ℝ) ^ 2)) +
    d_bas + 1
  have hC_Rsh_nn : 0 ≤ C_Rsh := by
    have h1 : 0 ≤ Real.log (2 * (b_fam : ℝ)) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ (b_fam : ℝ) := by exact_mod_cast hb_fam_pos
      linarith only [this])
    have h2 : 0 ≤ Real.log (1 + (D_step : ℝ) ^ 2 + B_lo) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ (D_step : ℝ) ^ 2 + B_lo := by positivity
      linarith only [this])
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h4 : 0 ≤ Real.log (basisMulConst bas) := Real.log_nonneg (one_le_basisMulConst bas)
    have h5 : 0 ≤ Real.log (max 1 ((e : ℝ) * (C_rb * Real.exp d_bas) + C_1)) := Real.log_nonneg (le_max_left _ _)
    have h6 : 0 ≤ Real.log ((D_step : ℝ) ^ 2) := Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hD_step_gt1.le))
    dsimp only [C_Rsh]; positivity
  -- Collect all eventual hypotheses!
  have hev_cram := cramer_and_pol_bounds_eventually K tree k r D_step hD_step_gt1
    B_M_const S_max C_K h_star ε_tol hS_max1 hC_K1 hh_star hε_tol C_Rsh hC_Rsh_nn
  have hev_gp := hgp σ
  have hev_dep := packet_depth tree he_pos
  have hev_split := growing_split hRW M_excl R_sched (max Y_fam 1)
  have hev_mom : ∀ᶠ l : ℕ in atTop, ∀ p : LeafPath tree,
      momentError K k e C_corr p (l : ℝ) ≤ ε_tol := by
    have h1 : ∀ p : LeafPath tree, ∀ᶠ l : ℕ in atTop, momentError K k e C_corr p (l : ℝ) ≤ ε_tol := fun p => by
      have hm := eventually_neg_to_tol (momentError_negligible K k e C_corr p) 0 hε_tol
      filter_upwards [hm] with l hl
      rw [pow_zero, mul_one] at hl
      exact (le_abs_self _).trans hl
    exact Filter.eventually_all.mpr h1
  have hev_prod_err : ∀ᶠ l : ℕ in atTop, productError tree k e (l : ℝ) ≤ 1 := by
    have h := eventually_neg_to_tol (productError_negligible tree k e) 0 one_pos
    filter_upwards [h] with l hl
    rw [pow_zero, mul_one] at hl
    exact (le_abs_self _).trans hl
  -- Fixed constants for patterns, slots, leaves, and old bands
  let C_pat_max : ℝ := ∑ p : LeafPath tree, ∑ j_e : Fin e, ∑ s : Fin (k + 1),
    ∑ D ∈ patternOfSlots σ (actSlots slots) (p, j_e) s.val, D.len
  have hC_pat_nn : 0 ≤ C_pat_max := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun D _ => hband_nn D
  let C_slot_max : ℝ := ∑ u : ActSlot slots, (actSlots slots u).band.len
  let C_share_min : ℝ := (1 / 2 : ℝ) ^ tree.height
  have hC_share_pos : 0 < C_share_min := by positivity
  let C_old_raw : ℝ := 1 + ∑ p : LeafPath tree, ∑ j_e : Fin e,
    ((1 + ∑ s ∈ Finset.range (k + 1), (patternOfSlots σ (actSlots slots) (p, j_e) s).card) +
      k * e + ∑ s : Fin (k + 1), (patternOfSlots σ (actSlots slots) (p, j_e) s.val).card : ℝ)
  have hC_old_nn : 0 ≤ C_old_raw :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      add_nonneg (add_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _))
        (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg e))) (Nat.cast_nonneg _))
  -- Eventual elementary/log/exp bounds grouped into 4 compact `∀ᶠ` facts
  have hev_basic : ∀ᶠ l : ℕ in atTop,
      let G := (l : ℝ)
      let t := Real.log G
      max 4 a_max ≤ l ∧
      1 ≤ t ∧
      16 * ((tree.height : ℝ) + 2) ^ 2 * Real.exp (-(t ^ 4)) ≤ 1 ∧
      2 * (tree.height : ℝ) * Real.exp (-(t ^ 4)) ≤ Real.exp (-(t ^ 2)) ∧
      2 * Real.exp (-(t ^ 2)) ≤ 1 ∧
      2 * Real.exp (-(t ^ 4)) ≤ 1 ∧
      (∀ p : LeafPath tree, ShiftOK C_phase G (Real.exp (-(t ^ 2))) (Real.log p.share)) ∧
      C_slot_max ≤ ((k : ℝ) + 2) * t ^ 8 ∧
      (∀ p : LeafPath tree, θ - Real.log p.share ≤ ((k : ℝ) + 2) * t ^ 8 + 2 * G) ∧
      ((k : ℝ) + 2) * t ^ 8 < G ^ 6 ∧
      Real.exp (-(t ^ 2)) * G ^ 500 ≤ ε_tol ∧
      3 ^ tree.height * G ^ 200 ≤ G ^ 300 ∧
      3 ^ tree.height * G ^ 250 ≤ G ^ 300 ∧
      G ^ 6 + G * h_star ≤ G ^ 10 ∧
      2 * G ^ 6 + G * h_star + h_star * Real.sqrt G * t ^ 2 ≤ G ^ 200 ∧
      h_star * Real.sqrt G * t ^ 2 ≤ G ^ 6 / 2 ∧
      h_star ≤ G ^ 6 / 4 ∧
      G * C_old_raw ≤ G ^ 10 ∧
      2 * G ^ (2 / 3 : ℝ) < G * G ^ (-(1 / 4 : ℝ)) ∧
      G * ((e : ℝ) * (((k : ℝ) + 2) * t ^ 8) + C_pat_max) ≤ G ^ 2 := by
    have ht_top : Tendsto (fun l : ℕ => Real.log (l : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hG_top : Tendsto (fun l : ℕ => (l : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hlog2 := ht_top.eventually (eventually_ge_atTop (2 : ℝ))
    have hta := eventually_pow_mul_exp_neg_log_pow (16 * ((tree.height : ℝ) + 2) ^ 2) 0 4 (by norm_num) one_pos one_pos
    have htr := eventually_pow_mul_exp_neg_log_pow (2 * (tree.height : ℝ)) 0 4 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) one_pos
    have hε2 := eventually_pow_mul_exp_neg_log_pow 2 0 2 (by norm_num) one_pos one_pos
    have hε500 := eventually_pow_mul_exp_neg_log_pow 1 500 2 (by norm_num) one_pos hε_tol
    have hslot := ht_top.eventually (eventually_ge_atTop (max 1 (C_slot_max / ((k : ℝ) + 2))))
    have hW6 := eventually_log_pow_le_rpow ((k : ℝ) + 2) 8 (α := ((5 : ℕ) : ℝ)) (by norm_num)
    have hsh : ∀ᶠ l : ℕ in atTop,
        ∀ p : LeafPath tree, C_phase - Real.log p.share + 1 ≤ 2 * (l : ℝ) ∧
          θ - Real.log p.share ≤ 2 * (l : ℝ) := by
      refine Filter.eventually_all.mpr fun p => ?_
      filter_upwards [eventually_ge_atTop 1,
        hG_top.eventually (eventually_ge_atTop (max (C_phase - Real.log p.share + 1) (θ - Real.log p.share)))] with l hl0 hl
      have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
      exact ⟨by linarith only [(le_max_left _ _).trans hl, hl_nn],
        by linarith only [(le_max_right _ _).trans hl, hl_nn]⟩
    have h3h := hG_top.eventually (eventually_ge_atTop ((3 : ℝ) ^ tree.height))
    have hD_up := eventually_rpow_le_rpow (1 + h_star) (a := ((6 : ℕ) : ℝ)) (b := ((10 : ℕ) : ℝ)) (by norm_num)
    have hD_hi := eventually_rpow_le_rpow (2 + h_star + h_star) (a := ((7 : ℕ) : ℝ)) (b := ((200 : ℕ) : ℝ)) (by norm_num)
    have hD_lo := eventually_log_pow_le_rpow (2 * h_star) 2 (α := (1 : ℝ)) one_pos
    have hD_sh := hG_top.eventually (eventually_ge_atTop (4 * h_star))
    have hold := eventually_rpow_le_rpow C_old_raw (a := ((1 : ℕ) : ℝ)) (b := ((10 : ℕ) : ℝ)) (by norm_num)
    have hgap := eventually_rpow_le_rpow 3 (a := (2 / 3 : ℝ)) (b := (3 / 4 : ℝ)) (by norm_num)
    have hsub := eventually_log_pow_le_rpow ((e : ℝ) * ((k : ℝ) + 2) + C_pat_max) 8 (α := (1 : ℝ)) one_pos
    filter_upwards [eventually_ge_atTop (max 4 a_max), hlog2, hta, htr, hε2, hε500, hslot, hW6,
      hsh, h3h, hD_up, hD_hi, hD_lo, hD_sh, hold, hgap, hsub] with
      l hl hlg2 hta' htr' hε2' hε500' hsl' hW6' hsh' h3h' hDup hDhi hDlo hDsh hold' hgap' hsub'
    have hG_ge4 : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast ((le_max_left 4 a_max).trans hl)
    have hG_ge1 : (1 : ℝ) ≤ (l : ℝ) := by linarith only [hG_ge4]
    have hG_pos : (0 : ℝ) < (l : ℝ) := by linarith only [hG_ge4]
    set t := Real.log (l : ℝ)
    have hlg1 : 1 ≤ t := by linarith only [hlg2]
    have ht_pow : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ hlg1 (by norm_num)
    have hta1 : 16 * ((tree.height : ℝ) + 2) ^ 2 * Real.exp (-(t ^ 4)) ≤ 1 := by
      simpa only [pow_zero, mul_one, neg_one_mul] using hta'
    have htr1 : 2 * (tree.height : ℝ) * Real.exp (-(t ^ 4)) ≤ Real.exp (-(t ^ 2)) := by
      rw [pow_zero, mul_one] at htr'
      have hmul := mul_le_mul_of_nonneg_right htr' (Real.exp_pos (-(t ^ 2))).le
      rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
      have h2t2 : 2 * t ^ 2 ≤ t ^ 4 := by
        have ht2 : 4 ≤ t ^ 2 := by nlinarith only [hlg2]
        have ht4 : t ^ 4 = t ^ 2 * t ^ 2 := by ring
        nlinarith only [ht2, ht4]
      have hexp : Real.exp (-(t ^ 4)) ≤ Real.exp (-(1 / 2 : ℝ) * t ^ 4 + -(t ^ 2)) :=
        Real.exp_le_exp.mpr (by linarith only [h2t2])
      exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans hmul
    have hε2_1 : 2 * Real.exp (-(t ^ 2)) ≤ 1 := by
      simpa only [pow_zero, mul_one, neg_one_mul] using hε2'
    have hε4_1 : 2 * Real.exp (-(t ^ 4)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ht_pow])) (by norm_num)).trans hε2_1
    have hsh_ok : ∀ p : LeafPath tree, ShiftOK C_phase (l : ℝ) (Real.exp (-(t ^ 2))) (Real.log p.share) := by
      intro p
      have hsh_le1 : p.share ≤ 1 := by
        unfold LeafPath.share
        exact pow_le_one₀ (by norm_num) (by norm_num)
      have hlog_le0 : Real.log p.share ≤ 0 := Real.log_nonpos p.share_pos.le hsh_le1
      refine ⟨by linarith only [hlog_le0, hθ_pos, hθ_lt_C], ?_⟩
      linarith only [(hsh' p).1, hε2_1]
    have hslot_le : C_slot_max ≤ ((k : ℝ) + 2) * t ^ 8 := by
      have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have h1 := (le_max_right (1 : ℝ) _).trans hsl'
      have h2 : C_slot_max ≤ ((k : ℝ) + 2) * t := ((div_le_iff₀ hk2_pos).mp h1).trans_eq (mul_comm t _)
      have h3 : t ≤ t ^ 8 := le_self_pow₀ hlg1 (by norm_num)
      exact h2.trans (mul_le_mul_of_nonneg_left h3 hk2_pos.le)
    have hgap_sh : ∀ p : LeafPath tree, θ - Real.log p.share ≤ ((k : ℝ) + 2) * t ^ 8 + 2 * (l : ℝ) := by
      intro p; have hnn : 0 ≤ ((k : ℝ) + 2) * t ^ 8 := by positivity
      linarith only [(hsh' p).2, hnn]
    have hW6_lt : ((k : ℝ) + 2) * t ^ 8 < (l : ℝ) ^ 6 := by
      rw [Real.rpow_natCast] at hW6'
      have hG5 : (l : ℝ) ^ 5 < (l : ℝ) ^ 6 := by
        rw [pow_succ]; nlinarith only [hG_ge4, show (0 : ℝ) < (l : ℝ) ^ 5 by positivity]
      exact lt_of_le_of_lt hW6' hG5
    have hε500_le : Real.exp (-(t ^ 2)) * (l : ℝ) ^ 500 ≤ ε_tol := by
      rw [one_mul, neg_one_mul] at hε500'
      linarith only [hε500']
    have h3h200 : 3 ^ tree.height * (l : ℝ) ^ 200 ≤ (l : ℝ) ^ 300 := by
      calc (3 : ℝ) ^ tree.height * (l : ℝ) ^ 200 ≤ (l : ℝ) * (l : ℝ) ^ 200 :=
            mul_le_mul_of_nonneg_right h3h' (by positivity)
        _ = (l : ℝ) ^ 201 := by rw [← pow_succ']
        _ ≤ (l : ℝ) ^ 300 := pow_le_pow_right₀ hG_ge1 (by norm_num)
    have h3h250 : 3 ^ tree.height * (l : ℝ) ^ 250 ≤ (l : ℝ) ^ 300 := by
      calc (3 : ℝ) ^ tree.height * (l : ℝ) ^ 250 ≤ (l : ℝ) * (l : ℝ) ^ 250 :=
            mul_le_mul_of_nonneg_right h3h' (by positivity)
        _ = (l : ℝ) ^ 251 := by rw [← pow_succ']
        _ ≤ (l : ℝ) ^ 300 := pow_le_pow_right₀ hG_ge1 (by norm_num)
    have hDup_le : (l : ℝ) ^ 6 + (l : ℝ) * h_star ≤ (l : ℝ) ^ 10 := by
      rw [Real.rpow_natCast, Real.rpow_natCast] at hDup
      have hG_le6 : (l : ℝ) ≤ (l : ℝ) ^ 6 := le_self_pow₀ hG_ge1 (by norm_num)
      nlinarith only [hDup, hG_le6, hh_star]
    have hsqrt_le : Real.sqrt (l : ℝ) ≤ (l : ℝ) := by
      rw [Real.sqrt_le_left hG_pos.le]; nlinarith only [hG_ge1]
    have hDlo_le : h_star * Real.sqrt (l : ℝ) * t ^ 2 ≤ (l : ℝ) ^ 6 / 2 := by
      rw [Real.rpow_one] at hDlo
      have hG2_le6 : (l : ℝ) ^ 2 ≤ (l : ℝ) ^ 6 := pow_le_pow_right₀ hG_ge1 (by norm_num)
      have hmul : 2 * (h_star * Real.sqrt (l : ℝ) * t ^ 2) ≤ (l : ℝ) ^ 2 := by
        calc 2 * (h_star * Real.sqrt (l : ℝ) * t ^ 2)
            = Real.sqrt (l : ℝ) * (2 * h_star * t ^ 2) := by ring
          _ ≤ (l : ℝ) * (l : ℝ) := mul_le_mul hsqrt_le hDlo (by positivity) hG_pos.le
          _ = (l : ℝ) ^ 2 := (sq _).symm
      linarith only [hmul, hG2_le6]
    have hDhi_le : 2 * (l : ℝ) ^ 6 + (l : ℝ) * h_star + h_star * Real.sqrt (l : ℝ) * t ^ 2 ≤ (l : ℝ) ^ 200 := by
      rw [Real.rpow_natCast, Real.rpow_natCast] at hDhi
      have hG_le7 : (l : ℝ) ≤ (l : ℝ) ^ 7 := le_self_pow₀ hG_ge1 (by norm_num)
      have h25 : 2 * (l : ℝ) ^ 6 + (l : ℝ) ^ 6 / 2 ≤ 2 * (l : ℝ) ^ 7 := by
        rw [pow_succ]; nlinarith only [hG_ge4, show (0 : ℝ) < (l : ℝ) ^ 6 by positivity]
      nlinarith only [hDhi, hDlo_le, h25, hG_le7, hh_star]
    have hDsh_le : h_star ≤ (l : ℝ) ^ 6 / 4 := by
      have hG_le6 : (l : ℝ) ≤ (l : ℝ) ^ 6 := le_self_pow₀ hG_ge1 (by norm_num)
      linarith only [hDsh, hG_le6]
    have hold_le : (l : ℝ) * C_old_raw ≤ (l : ℝ) ^ 10 := by
      rw [Real.rpow_natCast, Real.rpow_natCast, pow_one] at hold'
      linarith only [hold']
    have hgap_lt : 2 * (l : ℝ) ^ (2 / 3 : ℝ) < (l : ℝ) * (l : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have h34 : (l : ℝ) * (l : ℝ) ^ (-(1 / 4 : ℝ)) = (l : ℝ) ^ (3 / 4 : ℝ) := by
        calc (l : ℝ) * (l : ℝ) ^ (-(1 / 4 : ℝ))
            = (l : ℝ) ^ (1 : ℝ) * (l : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [Real.rpow_one]
          _ = (l : ℝ) ^ ((1 : ℝ) + -(1 / 4 : ℝ)) := (Real.rpow_add hG_pos _ _).symm
          _ = (l : ℝ) ^ (3 / 4 : ℝ) := by norm_num
      rw [h34]
      have hpos23 : (0 : ℝ) < (l : ℝ) ^ (2 / 3 : ℝ) := by positivity
      linarith only [hgap', hpos23]
    have hsub_le : (l : ℝ) * ((e : ℝ) * (((k : ℝ) + 2) * t ^ 8) + C_pat_max) ≤ (l : ℝ) ^ 2 := by
      rw [Real.rpow_one] at hsub'
      have ht8_ge1 : 1 ≤ t ^ 8 := one_le_pow₀ hlg1
      have h1 : (e : ℝ) * (((k : ℝ) + 2) * t ^ 8) + C_pat_max ≤ ((e : ℝ) * ((k : ℝ) + 2) + C_pat_max) * t ^ 8 := by
        nlinarith only [ht8_ge1, hC_pat_nn]
      calc (l : ℝ) * ((e : ℝ) * (((k : ℝ) + 2) * t ^ 8) + C_pat_max)
          ≤ (l : ℝ) * (((e : ℝ) * ((k : ℝ) + 2) + C_pat_max) * t ^ 8) :=
            mul_le_mul_of_nonneg_left h1 hG_pos.le
        _ ≤ (l : ℝ) * (l : ℝ) := mul_le_mul_of_nonneg_left hsub' hG_pos.le
        _ = (l : ℝ) ^ 2 := (sq _).symm
    exact ⟨hl, hlg1, hta1, htr1, hε2_1, hε4_1, hsh_ok, hslot_le, hgap_sh, hW6_lt,
      hε500_le, h3h200, h3h250, hDup_le, hDhi_le, hDlo_le, hDsh_le, hold_le, hgap_lt, hsub_le⟩
  -- Eventual bounds for widths, `rawSatErr`, `SectorTap.fee`, `Q_pr`, `M_crt_all`, `A_G`, `δ_bas`, `therm_bd`
  have hev_quant : ∀ᶠ l : ℕ in atTop,
      let G := (l : ℝ)
      let t := Real.log G
      let N := (k + r) + (k + r)
      let S_excl : Finset ℕ := M_excl.primeFactors ∪ Finset.range (e * N + 1)
      -- 1. Widths and leaf dominance
      (G ^ 90 ≤ ((((l ^ 100 - l ^ 3 : ℕ) * tree.denom : ℕ) : ℝ)) * Real.log (D_step : ℝ)) ∧
      ((t ^ 3 + 1) + ((l ^ 100 * tree.denom : ℕ) : ℝ) * Real.log (D_step : ℝ) ≤ G ^ 102) ∧
      (maxSteps (LeafPath tree × Fin e) k e G *
        (Real.log 2 + C_corr + Real.log (digitConstant K) + (((k : ℝ) + 2) * t ^ 8 + 1)) ≤
        C_share_min * G ^ 90) ∧
      -- 2. Sweep upper bound `log p_s ≤ 2 * G^6`
      (t ^ 8 + ((⌈G ^ 6 / t ^ 8⌉₊ : ℝ)) * excess k (t ^ 8) (G ^ 6) (Real.exp (-(t ^ 2)) / 100) +
        Real.exp (-(t ^ 3)) ≤ G ^ 6) ∧
      -- 3. `Q_pr` Chebotarev conditions + `M_crt_all` + `P_L` log bound
      (max X₀_ch (((S_excl.sup id : ℕ) : ℝ) + 1) ≤ Real.exp (G ^ 3)) ∧
      ((1 + Real.exp (-c_ch * Real.sqrt (Real.log (Real.exp (G ^ 3))))) ^ ((l ^ 2 - 1) * N) ≤ 2) ∧
      (2 * Real.exp (G ^ 3) < Real.exp (G ^ 6)) ∧
      (Real.log (2 * digitConstant K) + (tree.numLeaves : ℝ) * (2 * G ^ 6) +
        ((l ^ 2 - 1 : ℕ) : ℝ) * (N : ℝ) * (e : ℝ) * (Real.log 2 + G ^ 3) ≤ G ^ 89) ∧
      (2 * G * Real.log (max 1 (D_prod : ℝ)) ≤ G ^ 2) ∧
      -- 4. `hrun_err_le` numerator/denominator ratio bound
      (200 * (tree.numInternal : ℝ) * (e : ℝ) * (3 : ℝ) ^ tree.height * G ^ 250 *
        (G ^ 102 + (tree.numLeaves : ℝ) * G ^ 2 + C_Rsh * t ^ 4 + 22) *
        Real.exp (-23 * t ^ 4) ≤ Real.exp (-(t ^ 4))) ∧
      -- 5. `rawSatErr`, `hA_G_bd`, `hδ_bas_le`, `herr_prior`, `herr_therm_fee`
      (let raw_hi : ℝ :=
        12 * (tree.denom : ℝ) *
          (max ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ))
            (G ^ 100 * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ) * ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ)))) *
          ((tree.height : ℝ) * 2 ^ tree.height * (2 * Real.exp (-(t ^ 4)))) +
        5 * ((3 : ℝ) ^ tree.height - 1) * Real.exp (-(t ^ 4)) +
        ((5 : ℝ) ^ tree.height - 1) * Real.sqrt 2 / Real.sqrt (Real.exp (t ^ 2) * (b_fam : ℝ))
      let b₀ := h_star * Real.sqrt G * t ^ 2
      let t_mgf := 1 / (h_star * Real.sqrt G)
      let r_mgf := 1 / Real.sqrt G
      let δ₀ := Real.exp (G * r_mgf ^ 2 - t_mgf * b₀) / t_mgf
      let R_G_hi := (e : ℝ) * (C_Rsh * t ^ 4 + Real.log 2 + 7)
      totalLoss (patternOfSlots σ (actSlots slots)) k e D₁ D₂ G +
        G ^ 200 * (e : ℝ) * G ^ 102 * raw_hi +
        Real.exp (-G) + Real.exp (-(t ^ 4)) +
        δ₀ * G ^ 104 + (b₀ + δ₀) * R_G_hi ≤ G ^ (2 / 3 : ℝ) ∧
      2 * (totalLoss (patternOfSlots σ (actSlots slots)) k e D₁ D₂ G +
        Real.exp (-G) + 2 * Real.exp (-(t ^ 4))) ≤ G ^ (-(1 / 4 : ℝ)) ∧
      ((k + r : ℕ) : ℝ) * (totalLoss (patternOfSlots σ (actSlots slots)) k e D₁ D₂ G +
        G ^ 200 * (e : ℝ) * G ^ 102 * raw_hi +
        Real.exp (-G) + Real.exp (-(t ^ 4))) ≤ ε_tol ∧
      (let therm_bd := Real.exp (-G + Real.exp (-(t ^ 2))) *
        (((k + r : ℕ) : ℝ) * (tree.numLeaves : ℝ) * (G * C_old_raw) *
          TwoBand.Calibration.Period.markerSize d_min (G ^ 105) * (e : ℝ))
      therm_bd ≤ ε_tol ∧
        2 * (a_max : ℝ) * ((k + r : ℕ) : ℝ) * G ^ (2 / 3 : ℝ) / G + 2 * therm_bd ≤ ε_tol)) := by
    let N := (k + r) + (k + r)
    let S_excl : Finset ℕ := M_excl.primeFactors ∪ Finset.range (e * N + 1)
    have hlogD_pos : 0 < Real.log (D_step : ℝ) := Real.log_pos (by exact_mod_cast hD_step_gt1)
    have htd_pos : (0 : ℝ) < (tree.denom : ℝ) := by exact_mod_cast tree.denom_pos
    have hcD_pos : 0 < (tree.denom : ℝ) * Real.log (D_step : ℝ) := mul_pos htd_pos hlogD_pos
    have hG_top : Tendsto (fun l : ℕ => (l : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have ht_top : Tendsto (fun l : ℕ => Real.log (l : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp hG_top
    -- Sub-eventual 1: widths & leaf dominance
    have h1 : ∀ᶠ l : ℕ in atTop,
        ((l : ℝ) ^ 90 ≤ ((((l ^ 100 - l ^ 3 : ℕ) * tree.denom : ℕ) : ℝ)) * Real.log (D_step : ℝ)) ∧
        (((Real.log (l : ℝ)) ^ 3 + 1) + ((l ^ 100 * tree.denom : ℕ) : ℝ) * Real.log (D_step : ℝ) ≤ (l : ℝ) ^ 102) ∧
        (maxSteps (LeafPath tree × Fin e) k e (l : ℝ) *
          (Real.log 2 + C_corr + Real.log (digitConstant K) + (((k : ℝ) + 2) * (Real.log (l : ℝ)) ^ 8 + 1)) ≤
          C_share_min * (l : ℝ) ^ 90) := by
      have hA := eventually_rpow_le_rpow (2 / ((tree.denom : ℝ) * Real.log (D_step : ℝ)))
        (a := ((90 : ℕ) : ℝ)) (b := ((100 : ℕ) : ℝ)) (by norm_num)
      have hB := eventually_rpow_le_rpow (2 + (tree.denom : ℝ) * Real.log (D_step : ℝ))
        (a := ((100 : ℕ) : ℝ)) (b := ((102 : ℕ) : ℝ)) (by norm_num)
      have hC := eventually_log_pow_le_rpow 1 3 (α := (1 : ℝ)) one_pos
      have hD := eventually_log_pow_le_rpow
        ((((Fintype.card (LeafPath tree × Fin e) * k * e + 1 : ℕ) : ℝ) *
          (Real.log 2 + C_corr + Real.log (max 1 (digitConstant K)) + ((k : ℝ) + 3))) / C_share_min)
        8 (α := ((88 : ℕ) : ℝ)) (by norm_num)
      filter_upwards [eventually_ge_atTop 4, ht_top.eventually (eventually_ge_atTop (1 : ℝ)), hA, hB, hC, hD] with
        l hl hlg1 ha hb hc hd
      have hG_ge4 : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      have hG_ge1 : (1 : ℝ) ≤ (l : ℝ) := by linarith only [hG_ge4]
      rw [Real.rpow_natCast, Real.rpow_natCast] at ha hb
      rw [one_mul, Real.rpow_one] at hc
      rw [Real.rpow_natCast] at hd
      have hsub : l ^ 3 ≤ l ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hhalf : (l : ℝ) ^ 100 / 2 ≤ ((l ^ 100 - l ^ 3 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hsub, Nat.cast_pow, Nat.cast_pow]
        have h3_le : (l : ℝ) ^ 3 ≤ (l : ℝ) ^ 100 / 2 := by
          have h97 : (2 : ℝ) ≤ (l : ℝ) ^ 97 := by
            calc (2 : ℝ) ≤ (l : ℝ) := by linarith only [hG_ge4]
              _ ≤ (l : ℝ) ^ 97 := le_self_pow₀ hG_ge1 (by norm_num)
          have hmul : (l : ℝ) ^ 3 * 2 ≤ (l : ℝ) ^ 3 * (l : ℝ) ^ 97 :=
            mul_le_mul_of_nonneg_left h97 (by positivity)
          rw [← pow_add] at hmul
          have h100 : (l : ℝ) ^ (3 + 97) = (l : ℝ) ^ 100 := rfl
          linarith only [hmul, h100]
        linarith only [h3_le]
      have hw1 : (l : ℝ) ^ 90 ≤ ((((l ^ 100 - l ^ 3 : ℕ) * tree.denom : ℕ) : ℝ)) * Real.log (D_step : ℝ) := by
        rw [Nat.cast_mul, mul_assoc]
        have h1' : (l : ℝ) ^ 90 ≤ ((l : ℝ) ^ 100 / 2) * ((tree.denom : ℝ) * Real.log (D_step : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left ha (show 0 ≤ ((tree.denom : ℝ) * Real.log (D_step : ℝ)) / 2 by positivity)
          have heq : ((tree.denom : ℝ) * Real.log (D_step : ℝ)) / 2 *
              (2 / ((tree.denom : ℝ) * Real.log (D_step : ℝ)) * (l : ℝ) ^ 90) = (l : ℝ) ^ 90 := by
            field_simp [hcD_pos.ne']
          linarith only [hmul, heq]
        exact h1'.trans (mul_le_mul_of_nonneg_right hhalf hcD_pos.le)
      have hw2 : ((Real.log (l : ℝ)) ^ 3 + 1) + ((l ^ 100 * tree.denom : ℕ) : ℝ) * Real.log (D_step : ℝ) ≤ (l : ℝ) ^ 102 := by
        rw [Nat.cast_mul, Nat.cast_pow]
        have hG_le100 : (l : ℝ) ≤ (l : ℝ) ^ 100 := le_self_pow₀ hG_ge1 (by norm_num)
        have h1_le100 : (1 : ℝ) ≤ (l : ℝ) ^ 100 := one_le_pow₀ hG_ge1
        calc ((Real.log (l : ℝ)) ^ 3 + 1) + (l : ℝ) ^ 100 * (tree.denom : ℝ) * Real.log (D_step : ℝ)
            ≤ (l : ℝ) ^ 100 + (l : ℝ) ^ 100 + (l : ℝ) ^ 100 * ((tree.denom : ℝ) * Real.log (D_step : ℝ)) := by
              linarith only [hc, hG_le100, h1_le100]
          _ = (2 + (tree.denom : ℝ) * Real.log (D_step : ℝ)) * (l : ℝ) ^ 100 := by ring
          _ ≤ (l : ℝ) ^ 102 := hb
      have hw3 : maxSteps (LeafPath tree × Fin e) k e (l : ℝ) *
          (Real.log 2 + C_corr + Real.log (digitConstant K) + (((k : ℝ) + 2) * (Real.log (l : ℝ)) ^ 8 + 1)) ≤
          C_share_min * (l : ℝ) ^ 90 := by
        unfold maxSteps
        have ht8 : (1 : ℝ) ≤ (Real.log (l : ℝ)) ^ 8 := one_le_pow₀ hlg1
        have hdig : Real.log (digitConstant K) ≤ Real.log (max 1 (digitConstant K)) :=
          Real.log_le_log (zero_lt_one.trans_le (one_le_digitConstant K)) (le_max_right _ _)
        have hlog_nn : 0 ≤ Real.log 2 + C_corr + Real.log (max 1 (digitConstant K)) := by
          have h1' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          have h2' : 0 ≤ Real.log (max 1 (digitConstant K)) := Real.log_nonneg (le_max_left _ _)
          linarith only [h1', hC_corr_nn, h2']
        have hfac_le : Real.log 2 + C_corr + Real.log (digitConstant K) + (((k : ℝ) + 2) * (Real.log (l : ℝ)) ^ 8 + 1) ≤
            (Real.log 2 + C_corr + Real.log (max 1 (digitConstant K)) + ((k : ℝ) + 3)) * (Real.log (l : ℝ)) ^ 8 := by
          nlinarith only [hdig, ht8, hlog_nn]
        have hmul := mul_le_mul_of_nonneg_left hd hC_share_pos.le
        have heq : C_share_min * (((((Fintype.card (LeafPath tree × Fin e) * k * e + 1 : ℕ) : ℝ) *
            (Real.log 2 + C_corr + Real.log (max 1 (digitConstant K)) + ((k : ℝ) + 3))) / C_share_min) *
            (Real.log (l : ℝ)) ^ 8) =
            ((Fintype.card (LeafPath tree × Fin e) * k * e + 1 : ℕ) : ℝ) *
            (Real.log 2 + C_corr + Real.log (max 1 (digitConstant K)) + ((k : ℝ) + 3)) * (Real.log (l : ℝ)) ^ 8 := by
          field_simp [hC_share_pos.ne']
        have hstep_le : ((Fintype.card (LeafPath tree × Fin e) * k * e + 1 : ℕ) : ℝ) * (l : ℝ) *
            (Real.log 2 + C_corr + Real.log (digitConstant K) + (((k : ℝ) + 2) * (Real.log (l : ℝ)) ^ 8 + 1)) ≤
            (l : ℝ) * (C_share_min * (l : ℝ) ^ 88) := by
          calc ((Fintype.card (LeafPath tree × Fin e) * k * e + 1 : ℕ) : ℝ) * (l : ℝ) * _
              ≤ (l : ℝ) * (((Fintype.card (LeafPath tree × Fin e) * k * e + 1 : ℕ) : ℝ) *
                  (Real.log 2 + C_corr + Real.log (max 1 (digitConstant K)) + ((k : ℝ) + 3)) * (Real.log (l : ℝ)) ^ 8) := by
                have := mul_le_mul_of_nonneg_left hfac_le (by positivity : (0 : ℝ) ≤ ((Fintype.card (LeafPath tree × Fin e) * k * e + 1 : ℕ) : ℝ) * (l : ℝ))
                linarith only [this]
            _ ≤ (l : ℝ) * (C_share_min * (l : ℝ) ^ 88) :=
                mul_le_mul_of_nonneg_left (by linarith only [hmul, heq]) (by positivity)
        calc (l : ℝ) * ((Fintype.card (LeafPath tree × Fin e) * k * e + 1 : ℕ) : ℝ) *
              (Real.log 2 + C_corr + Real.log (digitConstant K) + (((k : ℝ) + 2) * (Real.log (l : ℝ)) ^ 8 + 1))
            ≤ C_share_min * (l : ℝ) ^ 89 := by rw [pow_succ']; linarith only [hstep_le]
          _ ≤ C_share_min * (l : ℝ) ^ 90 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG_ge1 (by norm_num)) hC_share_pos.le
      exact ⟨hw1, hw2, hw3⟩
    -- Sub-eventual 2: sweep upper bound, Chebotarev `Q_pr`, `M_crt_all`, `P_L` log bound
    have h2 : ∀ᶠ l : ℕ in atTop,
        let G := (l : ℝ)
        let t := Real.log G
        (t ^ 8 + ((⌈G ^ 6 / t ^ 8⌉₊ : ℝ)) * excess k (t ^ 8) (G ^ 6) (Real.exp (-(t ^ 2)) / 100) +
          Real.exp (-(t ^ 3)) ≤ G ^ 6) ∧
        (max X₀_ch (((S_excl.sup id : ℕ) : ℝ) + 1) ≤ Real.exp (G ^ 3)) ∧
        ((1 + Real.exp (-c_ch * Real.sqrt (Real.log (Real.exp (G ^ 3))))) ^ ((l ^ 2 - 1) * N) ≤ 2) ∧
        (2 * Real.exp (G ^ 3) < Real.exp (G ^ 6)) ∧
        (Real.log (2 * digitConstant K) + (tree.numLeaves : ℝ) * (2 * G ^ 6) +
          ((l ^ 2 - 1 : ℕ) : ℝ) * (N : ℝ) * (e : ℝ) * (Real.log 2 + G ^ 3) ≤ G ^ 89) ∧
        (2 * G * Real.log (max 1 (D_prod : ℝ)) ≤ G ^ 2) := by
      have hA := eventually_log_pow_le_rpow 2 8 (α := ((6 : ℕ) : ℝ)) (by norm_num)
      have hB := eventually_pow_mul_exp_neg_log_pow (4 * ((k + 1).factorial : ℝ)) 12 2 (by norm_num) one_pos one_pos
      have hC := hG_top.eventually (eventually_ge_atTop (max X₀_ch (((S_excl.sup id : ℕ) : ℝ) + 1)))
      have hD := eventually_pow_mul_exp_neg_rpow (N : ℝ) 2 (c := c_ch) (α := (3 / 2 : ℝ))
        (δ := Real.log 2) hc_ch_pos (by norm_num) (Real.log_pos (by norm_num))
      have hE := eventually_rpow_le_rpow
        (Real.log (max 1 (2 * digitConstant K)) + 2 * (tree.numLeaves : ℝ) + (N : ℝ) * (e : ℝ) * (Real.log 2 + 1))
        (a := ((6 : ℕ) : ℝ)) (b := ((89 : ℕ) : ℝ)) (by norm_num)
      have hF := hG_top.eventually (eventually_ge_atTop (2 * Real.log (max 1 (D_prod : ℝ))))
      filter_upwards [eventually_ge_atTop 4, ht_top.eventually (eventually_ge_atTop (1 : ℝ)),
        hA, hB, hC, hD, hE, hF] with l hl hlg1 ha hb hc hd he hf
      have hG_ge4 : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      have hG_ge1 : (1 : ℝ) ≤ (l : ℝ) := by linarith only [hG_ge4]
      have hG_pos : (0 : ℝ) < (l : ℝ) := by linarith only [hG_ge4]
      set t := Real.log (l : ℝ)
      rw [Real.rpow_natCast] at ha
      rw [Real.rpow_natCast, Real.rpow_natCast] at he
      have ht8_ge1 : (1 : ℝ) ≤ t ^ 8 := one_le_pow₀ hlg1
      have hceil_le : (⌈(l : ℝ) ^ 6 / t ^ 8⌉₊ : ℝ) ≤ 2 * (l : ℝ) ^ 6 := by
        have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (l : ℝ) ^ 6 / t ^ 8 by positivity)
        have hdiv : (l : ℝ) ^ 6 / t ^ 8 ≤ (l : ℝ) ^ 6 := div_le_self (by positivity) ht8_ge1
        have h1_le6 : (1 : ℝ) ≤ (l : ℝ) ^ 6 := one_le_pow₀ hG_ge1
        linarith only [hlt, hdiv, h1_le6]
      have hex_le : ((⌈(l : ℝ) ^ 6 / t ^ 8⌉₊ : ℝ)) * excess k (t ^ 8) ((l : ℝ) ^ 6) (Real.exp (-(t ^ 2)) / 100) ≤ 1 := by
        unfold excess
        rw [neg_one_mul] at hb
        rw [Nat.cast_mul]
        have h1 : (⌈(l : ℝ) ^ 6 / t ^ 8⌉₊ : ℝ) *
            (Real.exp (-(t ^ 2)) / 100 * ((⌈(l : ℝ) ^ 6 / t ^ 8⌉₊ : ℝ) * ((k + 1).factorial : ℝ))) ≤
            (4 * ((k + 1).factorial : ℝ)) * (l : ℝ) ^ 12 * Real.exp (-(t ^ 2)) := by
          have hsq : ((⌈(l : ℝ) ^ 6 / t ^ 8⌉₊ : ℝ)) ^ 2 ≤ 4 * (l : ℝ) ^ 12 := by
            calc ((⌈(l : ℝ) ^ 6 / t ^ 8⌉₊ : ℝ)) ^ 2 ≤ (2 * (l : ℝ) ^ 6) ^ 2 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) hceil_le 2
              _ = 4 * (l : ℝ) ^ 12 := by ring
          have hnn : 0 ≤ ((k + 1).factorial : ℝ) * Real.exp (-(t ^ 2)) := by positivity
          have h100 : Real.exp (-(t ^ 2)) / 100 ≤ Real.exp (-(t ^ 2)) := by
            linarith only [Real.exp_pos (-(t ^ 2))]
          calc ((⌈(l : ℝ) ^ 6 / t ^ 8⌉₊ : ℝ)) *
                (Real.exp (-(t ^ 2)) / 100 * ((⌈(l : ℝ) ^ 6 / t ^ 8⌉₊ : ℝ) * ((k + 1).factorial : ℝ)))
              ≤ ((⌈(l : ℝ) ^ 6 / t ^ 8⌉₊ : ℝ)) *
                  (Real.exp (-(t ^ 2)) * ((⌈(l : ℝ) ^ 6 / t ^ 8⌉₊ : ℝ) * ((k + 1).factorial : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h100 (by positivity)) (Nat.cast_nonneg _)
            _ = ((⌈(l : ℝ) ^ 6 / t ^ 8⌉₊ : ℝ)) ^ 2 * (((k + 1).factorial : ℝ) * Real.exp (-(t ^ 2))) := by ring
            _ ≤ (4 * (l : ℝ) ^ 12) * (((k + 1).factorial : ℝ) * Real.exp (-(t ^ 2))) :=
                mul_le_mul_of_nonneg_right hsq hnn
            _ = _ := by ring
        exact h1.trans hb
      have hsweep_up : t ^ 8 + ((⌈(l : ℝ) ^ 6 / t ^ 8⌉₊ : ℝ)) * excess k (t ^ 8) ((l : ℝ) ^ 6)
          (Real.exp (-(t ^ 2)) / 100) + Real.exp (-(t ^ 3)) ≤ (l : ℝ) ^ 6 := by
        have hexp_le1 : Real.exp (-(t ^ 3)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [show (0 : ℝ) ≤ t ^ 3 by positivity])
        have hG6_ge : (4 : ℝ) ≤ (l : ℝ) ^ 6 := hG_ge4.trans (le_self_pow₀ hG_ge1 (by norm_num))
        linarith only [ha, hex_le, hexp_le1, hG6_ge]
      have hQ_base : max X₀_ch (((S_excl.sup id : ℕ) : ℝ) + 1) ≤ Real.exp ((l : ℝ) ^ 3) := by
        have hG_le3 : (l : ℝ) ≤ (l : ℝ) ^ 3 := le_self_pow₀ hG_ge1 (by norm_num)
        exact hc.trans (hG_le3.trans (by linarith only [Real.add_one_le_exp ((l : ℝ) ^ 3)]))
      have hQ_pow : (1 + Real.exp (-c_ch * Real.sqrt (Real.log (Real.exp ((l : ℝ) ^ 3))))) ^ ((l ^ 2 - 1) * N) ≤ 2 := by
        rw [Real.log_exp]
        have hsqrt3 : Real.sqrt ((l : ℝ) ^ 3) = (l : ℝ) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hG_pos.le]; norm_num
        rw [hsqrt3]
        set δ := Real.exp (-c_ch * (l : ℝ) ^ (3 / 2 : ℝ))
        have h1d : 1 + δ ≤ Real.exp δ := by linarith only [Real.add_one_le_exp δ]
        calc (1 + δ) ^ ((l ^ 2 - 1) * N)
            ≤ (Real.exp δ) ^ ((l ^ 2 - 1) * N) := pow_le_pow_left₀ (by positivity) h1d _
          _ = Real.exp (((((l ^ 2 - 1) * N : ℕ) : ℝ)) * δ) := (Real.exp_nat_mul δ _).symm
          _ ≤ Real.exp (Real.log 2) := by
              refine Real.exp_le_exp.mpr ?_
              have hcard_le : ((((l ^ 2 - 1) * N : ℕ) : ℝ)) ≤ (N : ℝ) * (l : ℝ) ^ 2 := by
                have hnat : (l ^ 2 - 1) * N ≤ N * l ^ 2 := by
                  rw [Nat.mul_comm]; exact Nat.mul_le_mul_left N (Nat.sub_le _ _)
                exact_mod_cast hnat
              exact (mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le).trans hd
          _ = 2 := Real.exp_log (by norm_num)
      have h2exp3 : 2 * Real.exp ((l : ℝ) ^ 3) < Real.exp ((l : ℝ) ^ 6) := by
        have hG3_ge : (64 : ℝ) ≤ (l : ℝ) ^ 3 := by
          calc (64 : ℝ) = 4 ^ 3 := by norm_num
            _ ≤ (l : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hG_ge4 3
        have hG6_eq : (l : ℝ) ^ 6 = (l : ℝ) ^ 3 * (l : ℝ) ^ 3 := by ring
        have h2_lt : (2 : ℝ) < Real.exp ((l : ℝ) ^ 3) := by linarith only [Real.add_one_le_exp ((l : ℝ) ^ 3), hG3_ge]
        calc 2 * Real.exp ((l : ℝ) ^ 3) < Real.exp ((l : ℝ) ^ 3) * Real.exp ((l : ℝ) ^ 3) :=
              mul_lt_mul_of_pos_right h2_lt (Real.exp_pos _)
          _ = Real.exp (2 * (l : ℝ) ^ 3) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp ((l : ℝ) ^ 6) := Real.exp_le_exp.mpr (by nlinarith only [hG3_ge, hG6_eq])
      have hMcrt_log : Real.log (2 * digitConstant K) + (tree.numLeaves : ℝ) * (2 * (l : ℝ) ^ 6) +
          ((l ^ 2 - 1 : ℕ) : ℝ) * (N : ℝ) * (e : ℝ) * (Real.log 2 + (l : ℝ) ^ 3) ≤ (l : ℝ) ^ 89 := by
        have h1' : Real.log (2 * digitConstant K) ≤ Real.log (max 1 (2 * digitConstant K)) :=
          Real.log_le_log (mul_pos (by norm_num) (zero_lt_one.trans_le (one_le_digitConstant K))) (le_max_right _ _)
        have hlogm_nn : 0 ≤ Real.log (max 1 (2 * digitConstant K)) := Real.log_nonneg (le_max_left _ _)
        have h1_le6 : (1 : ℝ) ≤ (l : ℝ) ^ 6 := one_le_pow₀ hG_ge1
        have hG5_le6 : (l : ℝ) ^ 5 ≤ (l : ℝ) ^ 6 := pow_le_pow_right₀ hG_ge1 (by norm_num)
        have hG2_le6 : (l : ℝ) ^ 2 ≤ (l : ℝ) ^ 6 := pow_le_pow_right₀ hG_ge1 (by norm_num)
        have hsub_le : ((l ^ 2 - 1 : ℕ) : ℝ) ≤ (l : ℝ) ^ 2 := by exact_mod_cast Nat.sub_le (l ^ 2) 1
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have hterm3 : ((l ^ 2 - 1 : ℕ) : ℝ) * (N : ℝ) * (e : ℝ) * (Real.log 2 + (l : ℝ) ^ 3) ≤
            (N : ℝ) * (e : ℝ) * (Real.log 2 + 1) * (l : ℝ) ^ 6 := by
          calc ((l ^ 2 - 1 : ℕ) : ℝ) * (N : ℝ) * (e : ℝ) * (Real.log 2 + (l : ℝ) ^ 3)
              ≤ (l : ℝ) ^ 2 * (N : ℝ) * (e : ℝ) * (Real.log 2 + (l : ℝ) ^ 3) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsub_le (Nat.cast_nonneg N)) (Nat.cast_nonneg e)) (by positivity)
            _ = (N : ℝ) * (e : ℝ) * (Real.log 2 * (l : ℝ) ^ 2 + (l : ℝ) ^ 5) := by ring
            _ ≤ (N : ℝ) * (e : ℝ) * ((Real.log 2 + 1) * (l : ℝ) ^ 6) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                nlinarith only [hG2_le6, hG5_le6, hlog2_nn]
            _ = _ := by ring
        calc Real.log (2 * digitConstant K) + (tree.numLeaves : ℝ) * (2 * (l : ℝ) ^ 6) +
              ((l ^ 2 - 1 : ℕ) : ℝ) * (N : ℝ) * (e : ℝ) * (Real.log 2 + (l : ℝ) ^ 3)
            ≤ Real.log (max 1 (2 * digitConstant K)) * (l : ℝ) ^ 6 + 2 * (tree.numLeaves : ℝ) * (l : ℝ) ^ 6 +
              (N : ℝ) * (e : ℝ) * (Real.log 2 + 1) * (l : ℝ) ^ 6 := by
              nlinarith only [h1', hlogm_nn, h1_le6, hterm3]
          _ = (Real.log (max 1 (2 * digitConstant K)) + 2 * (tree.numLeaves : ℝ) +
                (N : ℝ) * (e : ℝ) * (Real.log 2 + 1)) * (l : ℝ) ^ 6 := by ring
          _ ≤ (l : ℝ) ^ 89 := he
      have hPL_bd : 2 * (l : ℝ) * Real.log (max 1 (D_prod : ℝ)) ≤ (l : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hf hG_pos.le
        linarith only [this, sq (l : ℝ)]
      exact ⟨hsweep_up, hQ_base, hQ_pow, h2exp3, hMcrt_log, hPL_bd⟩
    -- Sub-eventual 3: `hrun_err_le` + `hA_G_bd` + `hδ_bas_le` + `herr_prior` + `herr_therm_fee`
    have h3 : ∀ᶠ l : ℕ in atTop,
        let G := (l : ℝ)
        let t := Real.log G
        (200 * (tree.numInternal : ℝ) * (e : ℝ) * (3 : ℝ) ^ tree.height * G ^ 250 *
          (G ^ 102 + (tree.numLeaves : ℝ) * G ^ 2 + C_Rsh * t ^ 4 + 22) *
          Real.exp (-23 * t ^ 4) ≤ Real.exp (-(t ^ 4))) ∧
        (let raw_hi : ℝ :=
          12 * (tree.denom : ℝ) *
            (max ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ))
              (G ^ 100 * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ) * ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ)))) *
            ((tree.height : ℝ) * 2 ^ tree.height * (2 * Real.exp (-(t ^ 4)))) +
          5 * ((3 : ℝ) ^ tree.height - 1) * Real.exp (-(t ^ 4)) +
          ((5 : ℝ) ^ tree.height - 1) * Real.sqrt 2 / Real.sqrt (Real.exp (t ^ 2) * (b_fam : ℝ))
        let b₀ := h_star * Real.sqrt G * t ^ 2
        let t_mgf := 1 / (h_star * Real.sqrt G)
        let r_mgf := 1 / Real.sqrt G
        let δ₀ := Real.exp (G * r_mgf ^ 2 - t_mgf * b₀) / t_mgf
        let R_G_hi := (e : ℝ) * (C_Rsh * t ^ 4 + Real.log 2 + 7)
        totalLoss (patternOfSlots σ (actSlots slots)) k e D₁ D₂ G +
          G ^ 200 * (e : ℝ) * G ^ 102 * raw_hi +
          Real.exp (-G) + Real.exp (-(t ^ 4)) +
          δ₀ * G ^ 104 + (b₀ + δ₀) * R_G_hi ≤ G ^ (2 / 3 : ℝ) ∧
        2 * (totalLoss (patternOfSlots σ (actSlots slots)) k e D₁ D₂ G +
          Real.exp (-G) + 2 * Real.exp (-(t ^ 4))) ≤ G ^ (-(1 / 4 : ℝ)) ∧
        ((k + r : ℕ) : ℝ) * (totalLoss (patternOfSlots σ (actSlots slots)) k e D₁ D₂ G +
          G ^ 200 * (e : ℝ) * G ^ 102 * raw_hi +
          Real.exp (-G) + Real.exp (-(t ^ 4))) ≤ ε_tol ∧
        (let therm_bd := Real.exp (-G + Real.exp (-(t ^ 2))) *
          (((k + r : ℕ) : ℝ) * (tree.numLeaves : ℝ) * (G * C_old_raw) *
            TwoBand.Calibration.Period.markerSize d_min (G ^ 105) * (e : ℝ))
        therm_bd ≤ ε_tol ∧
          2 * (a_max : ℝ) * ((k + r : ℕ) : ℝ) * G ^ (2 / 3 : ℝ) / G + 2 * therm_bd ≤ ε_tol)) := by
      have hkr_pos : (0 : ℝ) < ((k + r : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos (k + r))
      set tol_s : ℝ := min (1 / 12) (ε_tol / (4 * ((k + r : ℕ) : ℝ)))
      have htol_s_pos : 0 < tol_s := lt_min (by norm_num) (by positivity)
      have hRun := eventually_pow_mul_exp_neg_log_pow
        (200 * (tree.numInternal : ℝ) * (e : ℝ) * (3 : ℝ) ^ tree.height * (1 + (tree.numLeaves : ℝ) + C_Rsh + 22))
        353 4 (by norm_num) (by norm_num : (0 : ℝ) < 22) one_pos
      have hTot := eventually_neg_to_tol htot_neg 1 htol_s_pos
      have hExpG := eventually_pow_mul_exp_neg_rpow 1 1 (c := 1) (α := (1 : ℝ)) (δ := tol_s) one_pos one_pos htol_s_pos
      have hExpT4 := eventually_pow_mul_exp_neg_log_pow 1 1 4 (by norm_num) one_pos htol_s_pos
      have hRaw1 := eventually_pow_mul_exp_neg_log_pow
        ((e : ℝ) * (12 * (tree.denom : ℝ) * (2 * (b_fam : ℝ) * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ)) *
          ((tree.height : ℝ) * 2 ^ tree.height * 2) + 5 * ((3 : ℝ) ^ tree.height - 1)))
        402 4 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < tol_s / 2)
      have hRaw2 := eventually_pow_mul_exp_neg_log_pow
        ((e : ℝ) * (((5 : ℝ) ^ tree.height - 1) * Real.sqrt 2 / Real.sqrt (b_fam : ℝ)))
        302 2 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < tol_s / 2)
      have hDel1 := eventually_pow_mul_exp_neg_log_pow (h_star * Real.exp 1) 105 2 (by norm_num) one_pos (by norm_num : (0 : ℝ) < 1 / 12)
      have hDel2 := eventually_pow_mul_exp_neg_log_pow (h_star * Real.exp 1 * (e : ℝ) * (C_Rsh + Real.log 2 + 7)) 2 2 (by norm_num) one_pos (by norm_num : (0 : ℝ) < 1 / 12)
      have hbRG := eventually_log_pow_le_rpow (2 * h_star * (e : ℝ) * (C_Rsh + Real.log 2 + 7)) 6 (α := (1 / 6 : ℝ)) (by norm_num)
      have hLogG := eventually_log_pow_le_rpow 1 4 (α := (1 : ℝ)) one_pos
      have hTherm := eventually_pow_mul_exp_neg_rpow
        (Real.exp 1 * ((k + r : ℕ) : ℝ) * (tree.numLeaves : ℝ) * C_old_raw * (e : ℝ) *
          (1 - Real.log (1 - Real.exp (-d_min)) / 2 + Real.log 2 / 2 + 1))
        106 (c := 1) (α := (1 : ℝ)) (δ := ε_tol / 4) one_pos one_pos (by positivity)
      have hPref := eventually_rpow_le_rpow
        ((4 / ε_tol) * (2 * (a_max : ℝ) * ((k + r : ℕ) : ℝ))) (a := (0 : ℝ)) (b := (1 / 3 : ℝ)) (by norm_num)
      filter_upwards [eventually_ge_atTop 4, ht_top.eventually (eventually_ge_atTop (2 : ℝ)),
        hRun, hTot, hExpG, hExpT4, hRaw1, hRaw2, hDel1, hDel2, hbRG, hLogG, hTherm, hPref] with
        l hl hlg2 hRun' hTot' hExpG' hExpT4' hRaw1' hRaw2' hDel1' hDel2' hbRG' hLogG' hTherm' hPref'
      have hG_ge4 : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      have hG_ge1 : (1 : ℝ) ≤ (l : ℝ) := by linarith only [hG_ge4]
      have hG_pos : (0 : ℝ) < (l : ℝ) := by linarith only [hG_ge4]
      set t := Real.log (l : ℝ)
      have hlg1 : 1 ≤ t := by linarith only [hlg2]
      rw [one_mul, Real.rpow_one] at hLogG'
      have hG23_ge1 : (1 : ℝ) ≤ (l : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hG_ge1 (by norm_num)
      -- 1. `hrun_err_le` ratio bound
      have hrun_ok : 200 * (tree.numInternal : ℝ) * (e : ℝ) * (3 : ℝ) ^ tree.height * (l : ℝ) ^ 250 *
          ((l : ℝ) ^ 102 + (tree.numLeaves : ℝ) * (l : ℝ) ^ 2 + C_Rsh * t ^ 4 + 22) *
          Real.exp (-23 * t ^ 4) ≤ Real.exp (-(t ^ 4)) := by
        have hS_le : (l : ℝ) ^ 102 + (tree.numLeaves : ℝ) * (l : ℝ) ^ 2 + C_Rsh * t ^ 4 + 22 ≤
            (1 + (tree.numLeaves : ℝ) + C_Rsh + 22) * (l : ℝ) ^ 103 := by
          have h102 : (l : ℝ) ^ 102 ≤ (l : ℝ) ^ 103 := pow_le_pow_right₀ hG_ge1 (by norm_num)
          have h2' : (l : ℝ) ^ 2 ≤ (l : ℝ) ^ 103 := pow_le_pow_right₀ hG_ge1 (by norm_num)
          have ht4 : t ^ 4 ≤ (l : ℝ) ^ 103 := hLogG'.trans (le_self_pow₀ hG_ge1 (by norm_num))
          have h1' : (1 : ℝ) ≤ (l : ℝ) ^ 103 := one_le_pow₀ hG_ge1
          nlinarith only [h102, h2', ht4, h1', hC_Rsh_nn]
        have hexp_split : Real.exp (-23 * t ^ 4) = Real.exp (-22 * t ^ 4) * Real.exp (-(t ^ 4)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_split, ← mul_assoc]
        refine (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le).trans (by rw [one_mul])
        calc 200 * (tree.numInternal : ℝ) * (e : ℝ) * (3 : ℝ) ^ tree.height * (l : ℝ) ^ 250 *
              ((l : ℝ) ^ 102 + (tree.numLeaves : ℝ) * (l : ℝ) ^ 2 + C_Rsh * t ^ 4 + 22) *
              Real.exp (-22 * t ^ 4)
            ≤ 200 * (tree.numInternal : ℝ) * (e : ℝ) * (3 : ℝ) ^ tree.height * (l : ℝ) ^ 250 *
              ((1 + (tree.numLeaves : ℝ) + C_Rsh + 22) * (l : ℝ) ^ 103) * Real.exp (-22 * t ^ 4) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_le (by positivity)) (Real.exp_pos _).le
          _ = 200 * (tree.numInternal : ℝ) * (e : ℝ) * (3 : ℝ) ^ tree.height *
              (1 + (tree.numLeaves : ℝ) + C_Rsh + 22) * (l : ℝ) ^ 353 * Real.exp (-22 * t ^ 4) := by ring
          _ ≤ 1 := hRun'
      -- 2. Individual error pieces bounded by `tol_s`
      have htot_le : totalLoss (patternOfSlots σ (actSlots slots)) k e D₁ D₂ (l : ℝ) ≤ tol_s / (l : ℝ) := by
        rw [pow_one] at hTot'
        rw [le_div_iff₀ hG_pos]
        exact (mul_le_mul_of_nonneg_right (le_abs_self _) hG_pos.le).trans hTot'
      have htot_s : totalLoss (patternOfSlots σ (actSlots slots)) k e D₁ D₂ (l : ℝ) ≤ tol_s :=
        htot_le.trans (div_le_self htol_s_pos.le hG_ge1)
      have hexpG_le : Real.exp (-(l : ℝ)) ≤ tol_s / (l : ℝ) := by
        rw [one_mul, pow_one, Real.rpow_one, neg_one_mul] at hExpG'
        rw [le_div_iff₀ hG_pos]; linarith only [hExpG']
      have hexpG_s : Real.exp (-(l : ℝ)) ≤ tol_s := hexpG_le.trans (div_le_self htol_s_pos.le hG_ge1)
      have hexpT4_le : Real.exp (-(t ^ 4)) ≤ tol_s / (l : ℝ) := by
        rw [one_mul, pow_one, neg_one_mul] at hExpT4'
        rw [le_div_iff₀ hG_pos]; linarith only [hExpT4']
      have hexpT4_s : Real.exp (-(t ^ 4)) ≤ tol_s := hexpT4_le.trans (div_le_self htol_s_pos.le hG_ge1)
      -- 3. `G^200 * e * G^102 * raw_hi ≤ tol_s`
      have hraw_s : (l : ℝ) ^ 200 * (e : ℝ) * (l : ℝ) ^ 102 *
          (12 * (tree.denom : ℝ) *
            (max ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ))
              ((l : ℝ) ^ 100 * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ) * ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ)))) *
            ((tree.height : ℝ) * 2 ^ tree.height * (2 * Real.exp (-(t ^ 4)))) +
          5 * ((3 : ℝ) ^ tree.height - 1) * Real.exp (-(t ^ 4)) +
          ((5 : ℝ) ^ tree.height - 1) * Real.sqrt 2 / Real.sqrt (Real.exp (t ^ 2) * (b_fam : ℝ))) ≤ tol_s := by
        have h1_le_exp : 1 ≤ Real.exp (t ^ 2) := Real.one_le_exp (by positivity)
        have hmax_le : max ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ))
            ((l : ℝ) ^ 100 * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ) * ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ))) ≤
            (l : ℝ) ^ 100 * (2 * (b_fam : ℝ) * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ)) * Real.exp (t ^ 2) := by
          have hge1 : (1 : ℝ) ≤ (l : ℝ) ^ 100 * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ) :=
            one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hG_ge1) (by exact_mod_cast tree.denom_pos))
              (by exact_mod_cast Nat.one_le_pow e D_step (zero_lt_one.trans hD_step_gt1))
          have h2e : Real.exp (t ^ 2) + 1 ≤ 2 * Real.exp (t ^ 2) := by linarith only [h1_le_exp]
          have hR : (l : ℝ) ^ 100 * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ) * ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ)) ≤
              (l : ℝ) ^ 100 * (2 * (b_fam : ℝ) * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ)) * Real.exp (t ^ 2) := by
            have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2e (Nat.cast_nonneg b_fam))
              (by positivity : (0 : ℝ) ≤ (l : ℝ) ^ 100 * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ))
            linarith only [this]
          exact max_le (le_trans (le_mul_of_one_le_left (by positivity) hge1) hR) hR
        have ht2_half : t ^ 2 - t ^ 4 ≤ -(1 / 2 : ℝ) * t ^ 4 := by
          have ht2 : 4 ≤ t ^ 2 := by nlinarith only [hlg2]
          have ht4 : t ^ 4 = t ^ 2 * t ^ 2 := by ring
          nlinarith only [ht2, ht4]
        have hexp_comb : Real.exp (t ^ 2) * Real.exp (-(t ^ 4)) ≤ Real.exp (-(1 / 2 : ℝ) * t ^ 4) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [ht2_half])
        have hexp_t4_half : Real.exp (-(t ^ 4)) ≤ Real.exp (-(1 / 2 : ℝ) * t ^ 4) :=
          Real.exp_le_exp.mpr (by linarith only [show (0 : ℝ) ≤ t ^ 4 by positivity])
        have hpart1 : (l : ℝ) ^ 200 * (e : ℝ) * (l : ℝ) ^ 102 *
            (12 * (tree.denom : ℝ) *
              (max ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ))
                ((l : ℝ) ^ 100 * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ) * ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ)))) *
              ((tree.height : ℝ) * 2 ^ tree.height * (2 * Real.exp (-(t ^ 4)))) +
            5 * ((3 : ℝ) ^ tree.height - 1) * Real.exp (-(t ^ 4))) ≤ tol_s / 2 := by
          have h3h_nn : (0 : ℝ) ≤ (3 : ℝ) ^ tree.height - 1 := by
            have : (1 : ℝ) ≤ (3 : ℝ) ^ tree.height := one_le_pow₀ (by norm_num); linarith only [this]
          have hG100 : (1 : ℝ) ≤ (l : ℝ) ^ 100 := one_le_pow₀ hG_ge1
          have hA1 : 12 * (tree.denom : ℝ) *
              (max ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ))
                ((l : ℝ) ^ 100 * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ) * ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ)))) *
              ((tree.height : ℝ) * 2 ^ tree.height * (2 * Real.exp (-(t ^ 4)))) ≤
              12 * (tree.denom : ℝ) * (2 * (b_fam : ℝ) * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ)) *
                ((tree.height : ℝ) * 2 ^ tree.height * 2) * (l : ℝ) ^ 100 * Real.exp (-(1 / 2 : ℝ) * t ^ 4) := by
            calc 12 * (tree.denom : ℝ) * _ * ((tree.height : ℝ) * 2 ^ tree.height * (2 * Real.exp (-(t ^ 4))))
                ≤ 12 * (tree.denom : ℝ) * ((l : ℝ) ^ 100 * (2 * (b_fam : ℝ) * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ)) * Real.exp (t ^ 2)) *
                    ((tree.height : ℝ) * 2 ^ tree.height * (2 * Real.exp (-(t ^ 4)))) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le (by positivity)) (by positivity)
              _ = 12 * (tree.denom : ℝ) * (2 * (b_fam : ℝ) * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ)) *
                    ((tree.height : ℝ) * 2 ^ tree.height * 2) * (l : ℝ) ^ 100 * (Real.exp (t ^ 2) * Real.exp (-(t ^ 4))) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hexp_comb (by positivity)
          have hA2 : 5 * ((3 : ℝ) ^ tree.height - 1) * Real.exp (-(t ^ 4)) ≤
              5 * ((3 : ℝ) ^ tree.height - 1) * (l : ℝ) ^ 100 * Real.exp (-(1 / 2 : ℝ) * t ^ 4) := by
            calc 5 * ((3 : ℝ) ^ tree.height - 1) * Real.exp (-(t ^ 4))
                ≤ 5 * ((3 : ℝ) ^ tree.height - 1) * Real.exp (-(1 / 2 : ℝ) * t ^ 4) :=
                  mul_le_mul_of_nonneg_left hexp_t4_half (by positivity)
              _ ≤ 5 * ((3 : ℝ) ^ tree.height - 1) * (l : ℝ) ^ 100 * Real.exp (-(1 / 2 : ℝ) * t ^ 4) := by
                  rw [mul_assoc (5 * ((3 : ℝ) ^ tree.height - 1))]
                  exact mul_le_mul_of_nonneg_left
                    (le_mul_of_one_le_left (Real.exp_pos _).le hG100) (by positivity)
          calc (l : ℝ) ^ 200 * (e : ℝ) * (l : ℝ) ^ 102 * _
              ≤ (l : ℝ) ^ 200 * (e : ℝ) * (l : ℝ) ^ 102 *
                  ((12 * (tree.denom : ℝ) * (2 * (b_fam : ℝ) * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ)) *
                    ((tree.height : ℝ) * 2 ^ tree.height * 2) + 5 * ((3 : ℝ) ^ tree.height - 1)) *
                    (l : ℝ) ^ 100 * Real.exp (-(1 / 2 : ℝ) * t ^ 4)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                linarith only [hA1, hA2]
            _ = (e : ℝ) * (12 * (tree.denom : ℝ) * (2 * (b_fam : ℝ) * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ)) *
                  ((tree.height : ℝ) * 2 ^ tree.height * 2) + 5 * ((3 : ℝ) ^ tree.height - 1)) *
                  (l : ℝ) ^ 402 * Real.exp (-(1 / 2 : ℝ) * t ^ 4) := by ring
            _ ≤ tol_s / 2 := hRaw1'
        have hpart2 : (l : ℝ) ^ 200 * (e : ℝ) * (l : ℝ) ^ 102 *
            (((5 : ℝ) ^ tree.height - 1) * Real.sqrt 2 / Real.sqrt (Real.exp (t ^ 2) * (b_fam : ℝ))) ≤ tol_s / 2 := by
          have hsqrt_eq : Real.sqrt (Real.exp (t ^ 2) * (b_fam : ℝ)) = Real.exp ((1 / 2 : ℝ) * t ^ 2) * Real.sqrt (b_fam : ℝ) := by
            rw [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 2; ring
          rw [hsqrt_eq]
          have hrew : (l : ℝ) ^ 200 * (e : ℝ) * (l : ℝ) ^ 102 *
              (((5 : ℝ) ^ tree.height - 1) * Real.sqrt 2 / (Real.exp ((1 / 2 : ℝ) * t ^ 2) * Real.sqrt (b_fam : ℝ))) =
              ((e : ℝ) * (((5 : ℝ) ^ tree.height - 1) * Real.sqrt 2 / Real.sqrt (b_fam : ℝ))) *
                (l : ℝ) ^ 302 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
            rw [show -(1 / 2 : ℝ) * t ^ 2 = -((1 / 2 : ℝ) * t ^ 2) by ring, Real.exp_neg]
            ring
          rw [hrew]; exact hRaw2'
        linarith only [hpart1, hpart2]
      -- 4. `δ₀` and `b₀ * R_G_hi` bounds
      set b₀ := h_star * Real.sqrt (l : ℝ) * t ^ 2
      set t_mgf := 1 / (h_star * Real.sqrt (l : ℝ))
      set r_mgf := 1 / Real.sqrt (l : ℝ)
      set δ₀ := Real.exp ((l : ℝ) * r_mgf ^ 2 - t_mgf * b₀) / t_mgf
      set R_G_hi := (e : ℝ) * (C_Rsh * t ^ 4 + Real.log 2 + 7)
      have hδ₀_eq : δ₀ = h_star * Real.exp 1 * Real.sqrt (l : ℝ) * Real.exp (-(t ^ 2)) := by
        have hsq : (l : ℝ) * r_mgf ^ 2 = 1 := by
          dsimp only [r_mgf]; rw [div_pow, one_pow, Real.sq_sqrt hG_pos.le, mul_one_div, div_self hG_pos.ne']
        have htb : t_mgf * b₀ = t ^ 2 := by
          dsimp only [t_mgf, b₀]
          have hne : h_star * Real.sqrt (l : ℝ) ≠ 0 := by positivity
          field_simp [hne]
        dsimp only [δ₀]
        rw [hsq, htb, sub_eq_add_neg, Real.exp_add, show t_mgf = (h_star * Real.sqrt (l : ℝ))⁻¹ from one_div _,
          div_inv_eq_mul]
        ring
      have hsqrt_le : Real.sqrt (l : ℝ) ≤ (l : ℝ) := by
        rw [Real.sqrt_le_left hG_pos.le]; nlinarith only [hG_ge1]
      have hδ104 : δ₀ * (l : ℝ) ^ 104 ≤ 1 / 12 := by
        rw [hδ₀_eq]
        rw [neg_one_mul] at hDel1'
        calc h_star * Real.exp 1 * Real.sqrt (l : ℝ) * Real.exp (-(t ^ 2)) * (l : ℝ) ^ 104
            ≤ h_star * Real.exp 1 * (l : ℝ) * Real.exp (-(t ^ 2)) * (l : ℝ) ^ 104 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) (Real.exp_pos _).le) (by positivity)
          _ = h_star * Real.exp 1 * (l : ℝ) ^ 105 * Real.exp (-(t ^ 2)) := by ring
          _ ≤ 1 / 12 := hDel1'
      have hRG_le : R_G_hi ≤ (e : ℝ) * (C_Rsh + Real.log 2 + 7) * t ^ 4 := by
        have ht4 : (1 : ℝ) ≤ t ^ 4 := one_le_pow₀ hlg1
        have hlog2 : 0 ≤ Real.log 2 + 7 := by linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
        have h1' : C_Rsh * t ^ 4 + Real.log 2 + 7 ≤ (C_Rsh + Real.log 2 + 7) * t ^ 4 := by nlinarith only [ht4, hlog2]
        have := mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg e)
        dsimp only [R_G_hi]; linarith only [this]
      have hδRG : δ₀ * R_G_hi ≤ 1 / 12 := by
        rw [hδ₀_eq]; rw [neg_one_mul] at hDel2'
        calc h_star * Real.exp 1 * Real.sqrt (l : ℝ) * Real.exp (-(t ^ 2)) * R_G_hi
            ≤ h_star * Real.exp 1 * (l : ℝ) * Real.exp (-(t ^ 2)) * ((e : ℝ) * (C_Rsh + Real.log 2 + 7) * t ^ 4) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) (Real.exp_pos _).le) hRG_le
                (by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); dsimp only [R_G_hi]; positivity) (by positivity)
          _ ≤ h_star * Real.exp 1 * (l : ℝ) * Real.exp (-(t ^ 2)) * ((e : ℝ) * (C_Rsh + Real.log 2 + 7) * (l : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogG' (by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity)) (by positivity)
          _ = h_star * Real.exp 1 * (e : ℝ) * (C_Rsh + Real.log 2 + 7) * (l : ℝ) ^ 2 * Real.exp (-(t ^ 2)) := by ring
          _ ≤ 1 / 12 := hDel2'
      have hb₀RG : b₀ * R_G_hi ≤ (l : ℝ) ^ (2 / 3 : ℝ) / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hbRG' (show (0 : ℝ) ≤ (l : ℝ) ^ (1 / 2 : ℝ) by positivity)
        have hrp : (l : ℝ) ^ (1 / 6 : ℝ) * (l : ℝ) ^ (1 / 2 : ℝ) = (l : ℝ) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add hG_pos]; norm_num
        rw [hrp] at hmul
        calc b₀ * R_G_hi ≤ (h_star * Real.sqrt (l : ℝ) * t ^ 2) * ((e : ℝ) * (C_Rsh + Real.log 2 + 7) * t ^ 4) :=
              mul_le_mul_of_nonneg_left hRG_le (by positivity)
          _ = (2 * h_star * (e : ℝ) * (C_Rsh + Real.log 2 + 7) * t ^ 6 * (l : ℝ) ^ (1 / 2 : ℝ)) / 2 := by
              rw [← Real.sqrt_eq_rpow]; ring
          _ ≤ (l : ℝ) ^ (2 / 3 : ℝ) / 2 := by linarith only [hmul]
      -- Assemble all 5 assertions of `h3`!
      have htol_12 : tol_s ≤ 1 / 12 := min_le_left _ _
      have htol_eps : ((k + r : ℕ) : ℝ) * tol_s ≤ ε_tol / 4 := by
        have h1' : tol_s ≤ ε_tol / (4 * ((k + r : ℕ) : ℝ)) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_left h1' hkr_pos.le
        have heq : ((k + r : ℕ) : ℝ) * (ε_tol / (4 * ((k + r : ℕ) : ℝ))) = ε_tol / 4 := by field_simp [hkr_pos.ne']
        linarith only [hmul, heq]
      set raw_hi : ℝ :=
        12 * (tree.denom : ℝ) *
          (max ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ))
            ((l : ℝ) ^ 100 * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ) * ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ)))) *
          ((tree.height : ℝ) * 2 ^ tree.height * (2 * Real.exp (-(t ^ 4)))) +
        5 * ((3 : ℝ) ^ tree.height - 1) * Real.exp (-(t ^ 4)) +
        ((5 : ℝ) ^ tree.height - 1) * Real.sqrt 2 / Real.sqrt (Real.exp (t ^ 2) * (b_fam : ℝ))
      have hA_G : totalLoss (patternOfSlots σ (actSlots slots)) k e D₁ D₂ (l : ℝ) +
          (l : ℝ) ^ 200 * (e : ℝ) * (l : ℝ) ^ 102 * raw_hi +
          Real.exp (-(l : ℝ)) + Real.exp (-(t ^ 4)) + δ₀ * (l : ℝ) ^ 104 + (b₀ + δ₀) * R_G_hi ≤ (l : ℝ) ^ (2 / 3 : ℝ) := by
        rw [add_mul]
        linarith only [htot_s, hraw_s, hexpG_s, hexpT4_s, hδ104, hδRG, hb₀RG, htol_12, hG23_ge1]
      have hδbas : 2 * (totalLoss (patternOfSlots σ (actSlots slots)) k e D₁ D₂ (l : ℝ) +
          Real.exp (-(l : ℝ)) + 2 * Real.exp (-(t ^ 4))) ≤ (l : ℝ) ^ (-(1 / 4 : ℝ)) := by
        have hinv_le : (l : ℝ)⁻¹ ≤ (l : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hG_ge1 (by norm_num)
        have hsum : 2 * (totalLoss (patternOfSlots σ (actSlots slots)) k e D₁ D₂ (l : ℝ) +
            Real.exp (-(l : ℝ)) + 2 * Real.exp (-(t ^ 4))) ≤ 8 * tol_s / (l : ℝ) := by
          have hdiv_add : 2 * (tol_s / (l : ℝ) + tol_s / (l : ℝ) + 2 * (tol_s / (l : ℝ))) = 8 * tol_s / (l : ℝ) := by ring
          linarith only [htot_le, hexpG_le, hexpT4_le, hdiv_add]
        calc 2 * (totalLoss (patternOfSlots σ (actSlots slots)) k e D₁ D₂ (l : ℝ) +
              Real.exp (-(l : ℝ)) + 2 * Real.exp (-(t ^ 4)))
            ≤ 8 * tol_s / (l : ℝ) := hsum
          _ ≤ 1 / (l : ℝ) := div_le_div_of_nonneg_right (by linarith only [htol_12]) hG_pos.le
          _ = (l : ℝ)⁻¹ := one_div _
          _ ≤ (l : ℝ) ^ (-(1 / 4 : ℝ)) := hinv_le
      have hprior : ((k + r : ℕ) : ℝ) * (totalLoss (patternOfSlots σ (actSlots slots)) k e D₁ D₂ (l : ℝ) +
          (l : ℝ) ^ 200 * (e : ℝ) * (l : ℝ) ^ 102 * raw_hi +
          Real.exp (-(l : ℝ)) + Real.exp (-(t ^ 4))) ≤ ε_tol := by
        have hsum : totalLoss (patternOfSlots σ (actSlots slots)) k e D₁ D₂ (l : ℝ) +
            (l : ℝ) ^ 200 * (e : ℝ) * (l : ℝ) ^ 102 * raw_hi +
            Real.exp (-(l : ℝ)) + Real.exp (-(t ^ 4)) ≤ 4 * tol_s := by
          linarith only [htot_s, hraw_s, hexpG_s, hexpT4_s]
        have := mul_le_mul_of_nonneg_left hsum hkr_pos.le
        linarith only [this, htol_eps]
      -- 5. Thermal & prefix extension error bounds
      have htherm_ok : Real.exp (-(l : ℝ) + Real.exp (-(t ^ 2))) *
          (((k + r : ℕ) : ℝ) * (tree.numLeaves : ℝ) * ((l : ℝ) * C_old_raw) *
            TwoBand.Calibration.Period.markerSize d_min ((l : ℝ) ^ 105) * (e : ℝ)) ≤ ε_tol / 4 := by
        have hexp_split : Real.exp (-(l : ℝ) + Real.exp (-(t ^ 2))) ≤ Real.exp 1 * Real.exp (-(l : ℝ)) := by
          rw [Real.exp_add, mul_comm]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (Real.exp_le_one_iff.mpr (by linarith only [show (0 : ℝ) ≤ t ^ 2 by positivity]))) (Real.exp_pos _).le
        have hms_le : TwoBand.Calibration.Period.markerSize d_min ((l : ℝ) ^ 105) ≤
            (1 - Real.log (1 - Real.exp (-d_min)) / 2 + Real.log 2 / 2 + 1) * (l : ℝ) ^ 105 := by
          unfold TwoBand.Calibration.Period.markerSize
          have h105 : (1 : ℝ) ≤ (l : ℝ) ^ 105 := one_le_pow₀ hG_ge1
          have he_lt : Real.exp (-d_min) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd_min_pos)
          have hl_np : Real.log (1 - Real.exp (-d_min)) ≤ 0 := Real.log_nonpos (sub_pos.mpr he_lt).le (sub_le_self 1 (Real.exp_pos _).le)
          have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          have hc_nn : 0 ≤ 1 - Real.log (1 - Real.exp (-d_min)) / 2 + Real.log 2 / 2 := by linarith only [hl_np, hlog2_nn]
          nlinarith only [h105, hc_nn]
        rw [Real.rpow_one, neg_one_mul] at hTherm'
        calc Real.exp (-(l : ℝ) + Real.exp (-(t ^ 2))) *
              (((k + r : ℕ) : ℝ) * (tree.numLeaves : ℝ) * ((l : ℝ) * C_old_raw) *
                TwoBand.Calibration.Period.markerSize d_min ((l : ℝ) ^ 105) * (e : ℝ))
            ≤ (Real.exp 1 * Real.exp (-(l : ℝ))) *
              (((k + r : ℕ) : ℝ) * (tree.numLeaves : ℝ) * ((l : ℝ) * C_old_raw) *
                ((1 - Real.log (1 - Real.exp (-d_min)) / 2 + Real.log 2 / 2 + 1) * (l : ℝ) ^ 105) * (e : ℝ)) := by
              have hpref_nn : 0 ≤ ((k + r : ℕ) : ℝ) * (tree.numLeaves : ℝ) * ((l : ℝ) * C_old_raw) :=
                mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                  (mul_nonneg hG_pos.le hC_old_nn)
              have hms_nn : 0 ≤ TwoBand.Calibration.Period.markerSize d_min ((l : ℝ) ^ 105) :=
                TwoBand.Calibration.Period.markerSize_nonneg hd_min_pos (pow_nonneg hG_pos.le 105)
              refine mul_le_mul hexp_split ?_
                (mul_nonneg (mul_nonneg hpref_nn hms_nn) (Nat.cast_nonneg e))
                (mul_nonneg (Real.exp_pos 1).le (Real.exp_pos _).le)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hms_le hpref_nn) (Nat.cast_nonneg e)
          _ = Real.exp 1 * ((k + r : ℕ) : ℝ) * (tree.numLeaves : ℝ) * C_old_raw * (e : ℝ) *
                (1 - Real.log (1 - Real.exp (-d_min)) / 2 + Real.log 2 / 2 + 1) * (l : ℝ) ^ 106 * Real.exp (-(l : ℝ)) := by ring
          _ ≤ ε_tol / 4 := hTherm'
      have hpref_ok : 2 * (a_max : ℝ) * ((k + r : ℕ) : ℝ) * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ≤ ε_tol / 2 := by
        rw [Real.rpow_zero, mul_one] at hPref'
        have hdiv_eq : (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) = ((l : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
          rw [div_eq_mul_inv, show (l : ℝ)⁻¹ = (l : ℝ) ^ (-(1 : ℝ)) from (Real.rpow_neg_one (l : ℝ)).symm,
            ← Real.rpow_add hG_pos, ← Real.rpow_neg hG_pos.le]; norm_num
        rw [mul_div_assoc, hdiv_eq]
        have hmul := mul_le_mul_of_nonneg_right hPref'
          (show 0 ≤ (ε_tol / 4) * ((l : ℝ) ^ (1 / 3 : ℝ))⁻¹ by positivity)
        have hcancel : (l : ℝ) ^ (1 / 3 : ℝ) * ((ε_tol / 4) * ((l : ℝ) ^ (1 / 3 : ℝ))⁻¹) = ε_tol / 4 := by
          rw [mul_left_comm, mul_inv_cancel₀ (by positivity : (l : ℝ) ^ (1 / 3 : ℝ) ≠ 0), mul_one]
        have hlhs : (4 / ε_tol) * (2 * (a_max : ℝ) * ((k + r : ℕ) : ℝ)) *
            ((ε_tol / 4) * ((l : ℝ) ^ (1 / 3 : ℝ))⁻¹) =
            2 * (a_max : ℝ) * ((k + r : ℕ) : ℝ) * ((l : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by field_simp [hε_tol.ne']
        linarith only [hmul, hcancel, hlhs, hε_tol]
      exact ⟨hrun_ok, hA_G, hδbas, hprior, by linarith only [htherm_ok, hε_tol], by linarith only [hpref_ok, htherm_ok]⟩
    filter_upwards [h1, h2, h3] with l hl1 hl2 hl3
    exact ⟨hl1.1, hl1.2.1, hl1.2.2, hl2.1, hl2.2.1, hl2.2.2.1, hl2.2.2.2.1, hl2.2.2.2.2.1,
      hl2.2.2.2.2.2, hl3.1, hl3.2⟩
  -- NOW assemble `ThmCParams` at every sufficiently large `l`!
  filter_upwards [hev_gp, hev_dep, hev_split, hev_cram, hev_mom, hev_prod_err, hev_basic, hev_quant] with
    l hgp_l hdep_l hsplit_l hcram_l hmom_l hpe_l hbas_l hq_l
  obtain ⟨hphase, hcut, hsel⟩ := hgp_l
  obtain ⟨hdep, hlo_u, hcap⟩ := hdep_l
  obtain ⟨q_split, hq_R, hq_M, hq_lo, hq_hi, hq_Y, hq_bad⟩ := hsplit_l
  obtain ⟨hl_ge, hlg1, hta_small, hε_tree, hε2, hε4, hshift, hslot_max, hgap_sh, hW6_lt,
    hε500, hTP_top, hH_top, hD_up, hD_hi, hD_lo, hD_sh, hold_card, hgap_sel, hsub_bound⟩ := hbas_l
  obtain ⟨hw_lo_base, hw_hi_base, hdom_base, hsweep_up, hQ_base, hQ_pow, h2exp3, hMcrt_log,
    hPL_log_base, hrun_ratio, hA_G_base, hδbas_base, hprior_base, htherm_base⟩ := hq_l
  have hG_ge4 : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast ((le_max_left 4 a_max).trans hl_ge)
  have hG_ge1 : (1 : ℝ) ≤ (l : ℝ) := by linarith only [hG_ge4]
  have hG_pos : (0 : ℝ) < (l : ℝ) := by linarith only [hG_ge4]
  have hl_pos : 0 < l := by have := (le_max_left 4 a_max).trans hl_ge; omega
  set G : ℝ := (l : ℝ)
  set t : ℝ := Real.log G
  -- Build `U` and `hPB` and `hSR`
  let bad : Finset ℕ := insert q_split.v.resPrime.val M_excl.primeFactors
  have hbad_le : ∀ p ∈ bad, Real.log (p : ℝ) ≤ t ^ 8 / 2 / (e : ℝ) :=
    fun p hp => (hq_bad p hp).trans hcut
  obtain ⟨U⟩ := hsel bad hbad_le (fun a => runAut (σ a.2))
  have hSR : SizeRange U d_min (maxPeriod k G) :=
    ⟨hd_min_pos, (le_min_iff.mp hd_min_le).1, (le_min_iff.mp hd_min_le).2.trans hlo_u, hd_min_raw,
      hphase.1.enlarge.le, maxPeriod_le_of_log k hG_ge1, by unfold maxPeriod; positivity, hC_corr_nn⟩
  have hPB : ProgramBounds U tree (tree.numLeaves : ℝ) H₀ D₁ D₂ :=
    ⟨hl_pos, rfl, hdep, hcap U, le_rfl, uniform_sizes hSR (Nat.cast_nonneg _) H₀⟩
  -- Build `a : TreeAlphabet K tree D_step`
  have hq_gt_D : D_step < q_split.v.resPrime.val :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right D_step (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))) hq_M
  let m_batch : ℕ := ⌈Real.exp (t ^ 2)⌉₊
  have hm_pos : 0 < m_batch := Nat.ceil_pos.mpr (Real.exp_pos _)
  obtain ⟨a, ha_q, ha_v0, ha_eps, ha_B, ha_C, ha_δ, ha_H0⟩ :=
    hfam l hl_pos q_split hq_gt_D ((le_max_left Y_fam 1).trans hq_Y) hq_hi m_batch hm_pos
  -- Build `ta : TreeAngle`
  let ta := TreeAngle.ofSmall tree (Real.exp_pos (-(t ^ 4))) hta_small
  -- Build `Q_pr : Fin (l^2 - 1) → Fin N → Nat.Primes`
  let N := (k + r) + (k + r)
  let S_excl : Finset ℕ := M_excl.primeFactors ∪ Finset.range (e * N + 1)
  obtain ⟨Q_flat, hQ_flat_inj, hQ_flat_out, hQ_flat_bd, hQ_flat_sp⟩ :=
    hcheb_dyad ((l ^ 2 - 1) * N) S_excl (Real.exp (G ^ 3)) hQ_base hQ_pow
  let e_Q : Fin (l ^ 2 - 1) × Fin N ≃ Fin ((l ^ 2 - 1) * N) := finProdFinEquiv
  let Q_pr : Fin (l ^ 2 - 1) → Fin N → Nat.Primes := fun c j => Q_flat (e_Q (c, j))
  -- Verify `log p_s ∈ [G^6, 2 * G^6]`
  have hps_lo : G ^ 6 ≤ Real.log ((U.Z.p none).v.resPrime.val : ℝ) := U.Z.sweep.1
  have hps_hi : Real.log ((U.Z.p none).v.resPrime.val : ℝ) ≤ 2 * G ^ 6 := by
    have hlt := U.Z.sweep.2
    change Real.log ((U.Z.p none).v.resPrime.val : ℝ) < _ at hlt
    linarith only [hlt, hsweep_up]
  have hps_exp_ge : Real.exp (G ^ 6) ≤ ((U.Z.p none).v.resPrime.val : ℝ) := by
    have hpos : (0 : ℝ) < ((U.Z.p none).v.resPrime.val : ℝ) :=
      Nat.cast_pos.mpr (U.Z.p none).v.resPrime.property.pos
    simpa only [Real.exp_log hpos] using Real.exp_le_exp.mpr hps_lo
  -- Verify `hdiscr`, `hPL_ps`, `hPL_dvd`, `hQ_*`
  have hdiscr : ‖(discr K : ℂ_[(U.Z.p none).v.resPrime])‖ = 1 := by
    refine norm_intCast_padicComplex_eq_one _ _ fun hdvd => ?_
    have hdvd_nat : (U.Z.p none).v.resPrime.val ∣ (NumberField.discr K).natAbs :=
      Int.natCast_dvd.mp hdvd
    have hdvd_M : (U.Z.p none).v.resPrime.val ∣ M_excl := dvd_mul_of_dvd_right hdvd_nat D_step
    have hmem : (U.Z.p none).v.resPrime.val ∈ M_excl.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨(U.Z.p none).v.resPrime.property, hdvd_M, hM_excl_pos.ne'⟩
    exact (U.Z.p none).outside (Finset.mem_insert_of_mem hmem)
  have hPL_ps : ∀ j < l + a_max, (D_prod ^ (j + 1)).Coprime (U.Z.p none).v.resPrime.val := by
    intro j _
    refine Nat.Coprime.pow_left _ ?_
    rw [Nat.coprime_comm, (U.Z.p none).v.resPrime.property.coprime_iff_not_dvd]
    intro hdvd
    have hdvd_M : (U.Z.p none).v.resPrime.val ∣ M_excl :=
      dvd_mul_of_dvd_left (hdvd.trans hD_prod_dvd_step) _
    exact (U.Z.p none).outside (Finset.mem_insert_of_mem
      (Nat.mem_primeFactors.mpr ⟨(U.Z.p none).v.resPrime.property, hdvd_M, hM_excl_pos.ne'⟩))
  have hPL_dvd : ∀ j < l + a_max, ∀ c ≤ l,
      D_prod ^ (j + 1) ∣ D_step ^ ((l ^ 100 - l ^ 2 * c) * tree.denom) := by
    intro j hj c hc
    refine (pow_dvd_pow_of_dvd hD_prod_dvd_step _).trans (Nat.pow_dvd_pow D_step ?_)
    have ha_le : a_max ≤ l := (le_max_right 4 a_max).trans hl_ge
    have hl4 : 4 ≤ l := (le_max_left 4 a_max).trans hl_ge
    have hc_le : l ^ 2 * c ≤ l ^ 3 := by
      calc l ^ 2 * c ≤ l ^ 2 * l := Nat.mul_le_mul_left _ hc
        _ = l ^ 3 := by ring
    have h4_le : 2 * l + l ^ 3 ≤ l ^ 100 := by
      have h1 : 2 * l ≤ l ^ 3 := by
        calc 2 * l ≤ l * l := Nat.mul_le_mul_right l (by omega)
          _ ≤ l * l * l := Nat.le_mul_of_pos_right _ (by omega)
          _ = l ^ 3 := by ring
      have h2 : 2 * l ^ 3 ≤ l ^ 4 := by
        calc 2 * l ^ 3 ≤ l * l ^ 3 := Nat.mul_le_mul_right _ (by omega)
          _ = l ^ 4 := by ring
      have h3 : l ^ 4 ≤ l ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have hle1 : j + 1 ≤ l ^ 100 - l ^ 2 * c := by omega
    exact hle1.trans (Nat.le_mul_of_pos_right _ tree.denom_pos)
  have hQ_ne_sweep : ∀ c j, Q_pr c j ≠ (U.Z.p none).v.resPrime := by
    intro c j heq
    have h1 := (hQ_flat_bd (e_Q (c, j))).2
    have h2 : ((Q_pr c j).val : ℝ) = ((U.Z.p none).v.resPrime.val : ℝ) := by
      exact_mod_cast congrArg Subtype.val heq
    linarith only [h1, h2, h2exp3, hps_exp_ge]
  have hQ_large : ∀ c j, Module.finrank ℚ K * N + 1 ≤ (Q_pr c j).val := by
    intro c j
    by_contra hlt
    push Not at hlt
    exact hQ_flat_out (e_Q (c, j)) (Finset.mem_union_right _ (Finset.mem_range.mpr hlt))
  have hPL_Q : ∀ j < l + a_max, ∀ c j₀, (D_prod ^ (j + 1)).Coprime (Q_pr c j₀).val := by
    intro j _ c j₀
    refine Nat.Coprime.pow_left _ ?_
    rw [Nat.coprime_comm, (Q_pr c j₀).property.coprime_iff_not_dvd]
    intro hdvd
    have hdvd_M : (Q_pr c j₀).val ∣ M_excl := dvd_mul_of_dvd_left (hdvd.trans hD_prod_dvd_step) _
    exact hQ_flat_out (e_Q (c, j₀)) (Finset.mem_union_left _
      (Nat.mem_primeFactors.mpr ⟨(Q_pr c j₀).property, hdvd_M, hM_excl_pos.ne'⟩))
  -- Verify `ha_wide`
  have hstart_le : Width.start q_split.v ≤ q_split.lp := by
    rw [split_start]
    exact div_le_self q_split.lp_pos.le (by
      have : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_pos
      linarith only [this])
  have ha_wide : ∀ c ≤ l, G ^ 90 ≤ a.width (l ^ 100 - l ^ 2 * c) ∧
      a.width (l ^ 100 - l ^ 2 * c) ≤ G ^ 102 := by
    intro c hc
    unfold TreeAlphabet.width
    rw [ha_v0]
    have hstart_nn : 0 ≤ Width.start q_split.v := by
      rw [split_start]; exact div_nonneg q_split.lp_pos.le (by positivity)
    have hc_le : l ^ 2 * c ≤ l ^ 3 := by
      calc l ^ 2 * c ≤ l ^ 2 * l := Nat.mul_le_mul_left _ hc
        _ = l ^ 3 := by ring
    have hsub_ge : l ^ 100 - l ^ 3 ≤ l ^ 100 - l ^ 2 * c := Nat.sub_le_sub_left hc_le _
    have hsub_le : l ^ 100 - l ^ 2 * c ≤ l ^ 100 := Nat.sub_le _ _
    have hlogD_nn : 0 ≤ Real.log (D_step : ℝ) := Real.log_nonneg (by exact_mod_cast hD_step_gt1.le)
    refine ⟨?_, ?_⟩
    · have h1 : ((((l ^ 100 - l ^ 3) * tree.denom : ℕ) : ℝ)) ≤
          ((((l ^ 100 - l ^ 2 * c) * tree.denom : ℕ) : ℝ)) := by
        exact_mod_cast Nat.mul_le_mul_right tree.denom hsub_ge
      have h2 := mul_le_mul_of_nonneg_right h1 hlogD_nn
      linarith only [hw_lo_base, h2, hstart_nn]
    · have h1 : ((((l ^ 100 - l ^ 2 * c) * tree.denom : ℕ) : ℝ)) ≤ (((l ^ 100 * tree.denom : ℕ) : ℝ)) := by
        exact_mod_cast Nat.mul_le_mul_right tree.denom hsub_le
      have h2 := mul_le_mul_of_nonneg_right h1 hlogD_nn
      linarith only [hstart_le, hq_hi, h2, hw_hi_base]
  -- Verify `R_sh ≤ C_Rsh * t^4` and `0 ≤ R_sh`
  set R_sh : ℝ :=
    (tree.numLeaves : ℝ) * (productError tree k e G +
      (Real.log (max 1 (a.q : ℝ)) + 2 * Real.log (max 1 (a.C + a.B)) + Real.log 2 + d_bas)) +
    (tree.numInternal : ℝ) * (batchRingMulLog bas a.q a.δ + 2 * (100 * t ^ 4)) + d_bas
  have hR_sh_nn : 0 ≤ R_sh := by
    have hpe_nn : 0 ≤ productError tree k e G := by unfold productError; positivity
    have h1 : 0 ≤ Real.log (max 1 (a.q : ℝ)) := Real.log_nonneg (le_max_left _ _)
    have h2 : 0 ≤ Real.log (max 1 (a.C + a.B)) := Real.log_nonneg (le_max_left _ _)
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h4 : 0 ≤ batchRingMulLog bas a.q a.δ := batchRingMulLog_nonneg bas a.q a.δ
    dsimp only [R_sh]; positivity
  have haq_ge : Real.exp (t ^ 2) * (b_fam : ℝ) ≤ (a.q : ℝ) := by
    rw [ha_q, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg b_fam)
  have haq_le : (a.q : ℝ) ≤ (Real.exp (t ^ 2) + 1) * (b_fam : ℝ) := by
    rw [ha_q, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (Real.exp_pos _).le).le (Nat.cast_nonneg b_fam)
  have hlog_aq : Real.log (max 1 (a.q : ℝ)) ≤ t ^ 2 + Real.log (2 * (b_fam : ℝ)) := by
    have haq_ge1 : (1 : ℝ) ≤ (a.q : ℝ) := by exact_mod_cast a.hq
    rw [max_eq_right haq_ge1]
    have h1_le : (1 : ℝ) ≤ Real.exp (t ^ 2) := Real.one_le_exp (by positivity)
    have hle : (a.q : ℝ) ≤ Real.exp (t ^ 2) * (2 * (b_fam : ℝ)) := by
      have : (Real.exp (t ^ 2) + 1) * (b_fam : ℝ) ≤ Real.exp (t ^ 2) * (2 * (b_fam : ℝ)) := by
        nlinarith only [h1_le, Nat.cast_nonneg (α := ℝ) b_fam]
      exact haq_le.trans this
    exact (Real.log_le_log (zero_lt_one.trans_le haq_ge1) hle).trans_eq (by
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp])
  have hlog_CB : Real.log (max 1 (a.C + a.B)) ≤ Real.log (1 + (D_step : ℝ) ^ 2 + B_lo) + t ^ 3 + 1 := by
    rw [ha_C, ha_B]
    have hp1 : (1 : ℝ) ≤ (q_split.v.resPrime.val : ℝ) := by exact_mod_cast q_split.v.resPrime.property.pos
    have hp_pos : (0 : ℝ) < (q_split.v.resPrime.val : ℝ) := zero_lt_one.trans_le hp1
    have hD1 : (1 : ℝ) ≤ (D_step : ℝ) := by exact_mod_cast hD_step_gt1.le
    have h2ws : 2 * Width.start q_split.v ≤ q_split.lp := by
      rw [split_start, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact div_le_self q_split.lp_pos.le (by exact_mod_cast he_pos)
    have hexp_ws : Real.exp (Width.start q_split.v) ^ 2 ≤ (q_split.v.resPrime.val : ℝ) := by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat]
      exact (Real.exp_le_exp.mpr h2ws).trans_eq (Real.exp_log hp_pos)
    have hm : Real.exp (Width.start q_split.v) ^ 2 ≤ 1 + (D_step : ℝ) ^ 2 * (q_split.v.resPrime.val : ℝ) :=
      hexp_ws.trans ((le_mul_of_one_le_left hp_pos.le (one_le_pow₀ hD1)).trans (le_add_of_nonneg_left zero_le_one))
    rw [max_eq_left hm]
    have hc : max 1 (1 + (D_step : ℝ) ^ 2 * (q_split.v.resPrime.val : ℝ) + B_lo) ≤
        (1 + (D_step : ℝ) ^ 2 + B_lo) * (q_split.v.resPrime.val : ℝ) := by
      have hh : B_lo ≤ B_lo * (q_split.v.resPrime.val : ℝ) := le_mul_of_one_le_right hB_lo_nn hp1
      have hu : 0 ≤ (D_step : ℝ) ^ 2 * (q_split.v.resPrime.val : ℝ) := by positivity
      apply max_le <;> linarith only [hh, hp1, hu, hB_lo_nn]
    have hlog := (Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) hc).trans_eq
      (Real.log_mul (by positivity) hp_pos.ne')
    change _ ≤ Real.log (1 + (D_step : ℝ) ^ 2 + B_lo) + q_split.lp at hlog
    linarith only [hlog, hq_hi]
  have hmul_log : batchRingMulLog bas a.q a.δ ≤
      t ^ 2 + Real.log (2 * (b_fam : ℝ)) + 2 * Real.log (basisMulConst bas) +
      Real.log (max 1 ((e : ℝ) * (C_rb * Real.exp d_bas) + C_1)) +
      Real.log ((D_step : ℝ) ^ 2) + 2 * (t ^ 3 + 1) := by
    have hM1 : (1 : ℝ) ≤ ((D_step ^ 2 * q_split.v.resPrime.val ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (pow_pos (zero_lt_one.trans hD_step_gt1) 2)
        (pow_pos q_split.v.resPrime.property.pos 2)
    have h1 := batchRingMulLog_le_of_basis_bound bas hbas_to a.q a.δ hM1 ha_δ
    have hlogM : Real.log ((D_step ^ 2 * q_split.v.resPrime.val ^ 2 : ℕ) : ℝ) ≤
        Real.log ((D_step : ℝ) ^ 2) + 2 * (t ^ 3 + 1) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
        Real.log_mul (by positivity) (by have := q_split.v.resPrime.property.pos; positivity),
        Real.log_pow (q_split.v.resPrime.val : ℝ) 2, Nat.cast_ofNat]
      change Real.log ((D_step : ℝ) ^ 2) + 2 * q_split.lp ≤ _
      linarith only [hq_hi]
    dsimp only at h1
    linarith only [h1, hlog_aq, hlogM]
  have hR_sh_le : R_sh ≤ C_Rsh * t ^ 4 := by
    have ht4 : (1 : ℝ) ≤ t ^ 4 := one_le_pow₀ hlg1
    have ht2_4 : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ hlg1 (by norm_num)
    have ht3_4 : t ^ 3 ≤ t ^ 4 := pow_le_pow_right₀ hlg1 (by norm_num)
    have hbf_ge1 : (1 : ℝ) ≤ (b_fam : ℝ) := by exact_mod_cast hb_fam_pos
    have hbf_log : 0 ≤ Real.log (2 * (b_fam : ℝ)) := Real.log_nonneg (by linarith only [hbf_ge1])
    have hleaf_part : productError tree k e G +
        (Real.log (max 1 (a.q : ℝ)) + 2 * Real.log (max 1 (a.C + a.B)) + Real.log 2 + d_bas) ≤
        (2 + Real.log (2 * (b_fam : ℝ)) + 2 * (Real.log (1 + (D_step : ℝ) ^ 2 + B_lo) + 2) + Real.log 2 + d_bas) * t ^ 4 := by
      have h1 : productError tree k e G + (Real.log (max 1 (a.q : ℝ)) + 2 * Real.log (max 1 (a.C + a.B)) + Real.log 2 + d_bas) ≤
          (1 + Real.log (2 * (b_fam : ℝ)) + 2 * (Real.log (1 + (D_step : ℝ) ^ 2 + B_lo) + 1) + Real.log 2 + d_bas) +
            t ^ 2 + 2 * t ^ 3 := by linarith only [hpe_l, hlog_aq, hlog_CB]
      have hc1 : 0 ≤ 1 + Real.log (2 * (b_fam : ℝ)) + 2 * (Real.log (1 + (D_step : ℝ) ^ 2 + B_lo) + 1) + Real.log 2 + d_bas := by
        have h2' : 0 ≤ Real.log (1 + (D_step : ℝ) ^ 2 + B_lo) := Real.log_nonneg (by linarith only [show (0 : ℝ) ≤ (D_step : ℝ) ^ 2 + B_lo by positivity])
        have h3' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        linarith only [hbf_log, h2', h3', hd_bas_nn]
      have h2 : (1 + Real.log (2 * (b_fam : ℝ)) + 2 * (Real.log (1 + (D_step : ℝ) ^ 2 + B_lo) + 1) + Real.log 2 + d_bas) +
            t ^ 2 + 2 * t ^ 3 ≤
          (1 + Real.log (2 * (b_fam : ℝ)) + 2 * (Real.log (1 + (D_step : ℝ) ^ 2 + B_lo) + 1) + Real.log 2 + d_bas + 3) * t ^ 4 := by
        nlinarith only [ht4, ht2_4, ht3_4, hc1]
      linarith only [h1, h2]
    have hint_part : batchRingMulLog bas a.q a.δ + 2 * (100 * t ^ 4) ≤
        (205 + Real.log (2 * (b_fam : ℝ)) + 2 * Real.log (basisMulConst bas) +
          Real.log (max 1 ((e : ℝ) * (C_rb * Real.exp d_bas) + C_1)) + Real.log ((D_step : ℝ) ^ 2)) * t ^ 4 := by
      have hc2 : 0 ≤ Real.log (2 * (b_fam : ℝ)) + 2 * Real.log (basisMulConst bas) +
          Real.log (max 1 ((e : ℝ) * (C_rb * Real.exp d_bas) + C_1)) + Real.log ((D_step : ℝ) ^ 2) := by
        have h2' : 0 ≤ Real.log (basisMulConst bas) := Real.log_nonneg (one_le_basisMulConst bas)
        have h3' : 0 ≤ Real.log (max 1 ((e : ℝ) * (C_rb * Real.exp d_bas) + C_1)) := Real.log_nonneg (le_max_left _ _)
        have h4' : 0 ≤ Real.log ((D_step : ℝ) ^ 2) := Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hD_step_gt1.le))
        linarith only [hbf_log, h2', h3', h4']
      have h1 : batchRingMulLog bas a.q a.δ + 2 * (100 * t ^ 4) ≤
          (Real.log (2 * (b_fam : ℝ)) + 2 * Real.log (basisMulConst bas) +
            Real.log (max 1 ((e : ℝ) * (C_rb * Real.exp d_bas) + C_1)) + Real.log ((D_step : ℝ) ^ 2) + 2) +
            t ^ 2 + 2 * t ^ 3 + 200 * t ^ 4 := by linarith only [hmul_log]
      nlinarith only [h1, ht4, ht2_4, ht3_4, hc2]
    dsimp only [R_sh, C_Rsh]
    have hL := mul_le_mul_of_nonneg_left hleaf_part (Nat.cast_nonneg tree.numLeaves)
    have hI := mul_le_mul_of_nonneg_left hint_part (Nat.cast_nonneg tree.numInternal)
    have hd1 : d_bas ≤ (d_bas + 1) * t ^ 4 := by nlinarith only [ht4, hd_bas_nn]
    linarith only [hL, hI, hd1]
  -- Verify `subNominalLength` and `oldNominalLen` upper bounds (`≤ G^2`)
  have hone_fill (p : LeafPath tree) : oneLevelFillerLength U p ≤ (e : ℝ) * (((k : ℝ) + 2) * t ^ 8) := by
    unfold oneLevelFillerLength
    calc ∑ j_e : Fin e, (U.Z.P (p, j_e)).free k
        ≤ ∑ _j_e : Fin e, (((k : ℝ) + 2) * t ^ 8) := by
          refine Finset.sum_le_sum fun j_e _ => ?_
          unfold TilingPlan.free
          have hmass_nn : 0 ≤ ((U.Z.P (p, j_e)).pat k).mass :=
            Finset.sum_nonneg fun a ha => ((U.Z.P (p, j_e)).pat k).pos a ha |>.le
          have hfit := U.Z.placed.fit k le_rfl
          linarith only [hmass_nn, hfit]
      _ = (e : ℝ) * (((k : ℝ) + 2) * t ^ 8) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpat_step (p : LeafPath tree) (s : Fin (k + 1)) :
      (∑ j_e : Fin e, ∑ D ∈ patternOfSlots σ (actSlots slots) (p, j_e) s.val, D.len) ≤ C_pat_max := by
    have h1 : (∑ j_e : Fin e, ∑ D ∈ patternOfSlots σ (actSlots slots) (p, j_e) s.val, D.len) ≤
        ∑ j_e : Fin e, ∑ s' : Fin (k + 1), ∑ D ∈ patternOfSlots σ (actSlots slots) (p, j_e) s'.val, D.len :=
      Finset.sum_le_sum fun j_e _ =>
        Finset.single_le_sum (f := fun s' : Fin (k + 1) =>
          ∑ D ∈ patternOfSlots σ (actSlots slots) (p, j_e) s'.val, D.len)
          (fun _ _ => Finset.sum_nonneg fun D _ => hband_nn D) (Finset.mem_univ s)
    exact h1.trans (Finset.single_le_sum (f := fun p' : LeafPath tree =>
      ∑ j_e : Fin e, ∑ s' : Fin (k + 1), ∑ D ∈ patternOfSlots σ (actSlots slots) (p', j_e) s'.val, D.len)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun D _ => hband_nn D) (Finset.mem_univ p))
  have hsub_nom_le (g₀ : ℕ) (hg₀ : g₀ ≤ l) (sym : Fin l → Fin (k + 1)) (p : LeafPath tree) :
      subNominalLength U sym g₀ hg₀ p ≤ G ^ 2 := by
    unfold subNominalLength
    have hgG : (g₀ : ℝ) ≤ G := by dsimp only [G]; exact_mod_cast hg₀
    calc (g₀ : ℝ) * oneLevelFillerLength U p +
          ∑ i : Fin g₀, ∑ j_e : Fin e, ∑ D ∈ patternOfSlots σ (actSlots slots) (p, j_e)
            (sym (levelOf l ⟨i.val, lt_of_lt_of_le i.isLt hg₀⟩)).val, D.len
        ≤ (g₀ : ℝ) * ((e : ℝ) * (((k : ℝ) + 2) * t ^ 8)) + ∑ _i : Fin g₀, C_pat_max :=
          add_le_add (mul_le_mul_of_nonneg_left (hone_fill p) (Nat.cast_nonneg g₀))
            (Finset.sum_le_sum fun i _ => hpat_step p _)
      _ = (g₀ : ℝ) * ((e : ℝ) * (((k : ℝ) + 2) * t ^ 8) + C_pat_max) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ G * ((e : ℝ) * (((k : ℝ) + 2) * t ^ 8) + C_pat_max) :=
          mul_le_mul_of_nonneg_right hgG (by positivity)
      _ ≤ G ^ 2 := hsub_bound
  have hold_nom_le (g₀ : ℕ) (hg₀ : g₀ < l) (sym : Fin l → Fin (k + 1)) (p : LeafPath tree) :
      oldNominalLen U sym g₀ hg₀ p ≤ G ^ 2 := by
    unfold oldNominalLen
    have hg1G : ((g₀ + 1 : ℕ) : ℝ) ≤ G := by dsimp only [G]; exact_mod_cast hg₀
    have hgG : (g₀ : ℝ) ≤ G := by dsimp only [G]; exact_mod_cast hg₀.le
    calc ((g₀ + 1 : ℕ) : ℝ) * oneLevelFillerLength U p +
          ∑ j : Fin g₀, ∑ j_e : Fin e, ∑ D ∈ patternOfSlots σ (actSlots slots) (p, j_e)
            (sym (levelOf l ⟨j.val, lt_trans j.isLt hg₀⟩)).val, D.len
        ≤ G * ((e : ℝ) * (((k : ℝ) + 2) * t ^ 8)) + ∑ _j : Fin g₀, C_pat_max :=
          add_le_add (mul_le_mul hg1G (hone_fill p) (by
            unfold oneLevelFillerLength
            refine Finset.sum_nonneg fun j_e _ => ?_
            have h0 : 0 < (U.Z.P (p, j_e)).free 0 := by
              unfold TilingPlan.free Pattern.mass
              rw [(U.Z.P (p, j_e)).blank, Finset.sum_empty, sub_zero, (U.Z.P (p, j_e)).first]
              exact (U.Z.P (p, j_e)).pos
            have hmono : ∀ m ≤ k, (U.Z.P (p, j_e)).free 0 ≤ (U.Z.P (p, j_e)).free m := by
              intro m hm
              induction m with
              | zero => exact le_rfl
              | succ m ihm =>
                exact (ihm (Nat.le_of_succ_le hm)).trans ((U.Z.P (p, j_e)).growth m hm).le
            exact h0.le.trans (hmono k le_rfl)) hG_pos.le)
            (Finset.sum_le_sum fun j _ => hpat_step p _)
      _ = G * ((e : ℝ) * (((k : ℝ) + 2) * t ^ 8)) + (g₀ : ℝ) * C_pat_max := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ G * ((e : ℝ) * (((k : ℝ) + 2) * t ^ 8) + C_pat_max) := by nlinarith only [hgG, hC_pat_nn]
      _ ≤ G ^ 2 := hsub_bound
  -- Verify `hrun_err_le`
  have hsec_mass : (sectorAt (Real.exp (-(t ^ 4))) 0).mass = Real.exp (-(t ^ 4)) ^ 2 / 100 := by
    have hη_pos : 0 < Real.exp (-(t ^ 4)) := Real.exp_pos _
    have hη_small : Real.exp (-(t ^ 4)) ≤ 1 / 10 := by
      have h4 : (4 : ℝ) ≤ ((tree.height : ℝ) + 2) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) tree.height]
      nlinarith only [hta_small, h4, hη_pos]
    have hc0 : |(0 : ℝ)| + (1 + Real.exp (-(t ^ 4))) * (Real.exp (-(t ^ 4)) ^ 2 / 100) ≤
        Real.sqrt (Real.exp (-(t ^ 4)) / 4) := by
      rw [abs_zero, zero_add, Real.le_sqrt (by positivity) (by positivity)]
      have h1 : (1 + Real.exp (-(t ^ 4))) * (Real.exp (-(t ^ 4)) ^ 2 / 100) ≤ Real.exp (-(t ^ 4)) / 4 := by
        have hsq : Real.exp (-(t ^ 4)) ^ 2 ≤ Real.exp (-(t ^ 4)) := by nlinarith only [hη_pos, hη_small]
        nlinarith only [hη_pos, hη_small, hsq]
      have h2 : (Real.exp (-(t ^ 4)) / 4) ^ 2 ≤ Real.exp (-(t ^ 4)) / 4 := by nlinarith only [hη_pos, hη_small]
      exact (pow_le_pow_left₀ (by positivity) h1 2).trans h2
    exact sectorAt_mass hη_pos hη_small hc0
  have hrun_err_le : ∀ c ≤ l, ∀ (g₀ : ℕ) (hg₀ : g₀ ≤ l) (sym : Fin l → Fin (k + 1)),
      let S_log := a.width (l ^ 100 - l ^ 2 * c) +
        (∑ p : LeafPath tree, subNominalLength U sym g₀ hg₀ p) / (e : ℝ) + (R_sh - d_bas)
      ((tree.numInternal : ℝ) *
        (2 * SectorTap.fee (Nat.card (Fin a.q × (K →+* ℂ))) (3 ^ tree.height * G ^ 250)
          2 S_log (100 * t ^ 4))) /
        ((a.q : ℝ) * (sectorAt (Real.exp (-(t ^ 4))) 0).mass) ≤ Real.exp (-(t ^ 4)) := by
    intro c hc g₀ hg₀ sym S_log
    have hS_le : S_log ≤ G ^ 102 + (tree.numLeaves : ℝ) * G ^ 2 + C_Rsh * t ^ 4 := by
      have hsum : (∑ p : LeafPath tree, subNominalLength U sym g₀ hg₀ p) / (e : ℝ) ≤ (tree.numLeaves : ℝ) * G ^ 2 := by
        have h1 : ∑ p : LeafPath tree, subNominalLength U sym g₀ hg₀ p ≤ (tree.numLeaves : ℝ) * G ^ 2 := by
          calc ∑ p : LeafPath tree, subNominalLength U sym g₀ hg₀ p
              ≤ ∑ _p : LeafPath tree, G ^ 2 := Finset.sum_le_sum fun p _ => hsub_nom_le g₀ hg₀ sym p
            _ = (Fintype.card (LeafPath tree) : ℝ) * G ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ = (tree.numLeaves : ℝ) * G ^ 2 := by rw [LeafPath.card_eq_numLeaves]
        exact (div_le_self (by
          have := (h1.trans_eq rfl); refine Finset.sum_nonneg fun p _ => ?_
          unfold subNominalLength
          refine add_nonneg (mul_nonneg (Nat.cast_nonneg g₀) ?_)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun D _ => hband_nn D)
          unfold oneLevelFillerLength
          refine Finset.sum_nonneg fun j_e _ => ?_
          have h0 : 0 < (U.Z.P (p, j_e)).free 0 := by
            unfold TilingPlan.free Pattern.mass
            rw [(U.Z.P (p, j_e)).blank, Finset.sum_empty, sub_zero, (U.Z.P (p, j_e)).first]
            exact (U.Z.P (p, j_e)).pos
          have hmono : ∀ m ≤ k, (U.Z.P (p, j_e)).free 0 ≤ (U.Z.P (p, j_e)).free m := by
            intro m hm; induction m with
            | zero => exact le_rfl
            | succ m ihm => exact (ihm (Nat.le_of_succ_le hm)).trans ((U.Z.P (p, j_e)).growth m hm).le
          exact h0.le.trans (hmono k le_rfl)) (by exact_mod_cast he_pos)).trans h1
      dsimp only [S_log]
      linarith only [(ha_wide c hc).2, hsum, hR_sh_le, hd_bas_nn]
    have hcard_eq : (Nat.card (Fin a.q × (K →+* ℂ)) : ℝ) = (a.q : ℝ) * (e : ℝ) := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_fin, NumberField.Embeddings.card K ℂ, Nat.cast_mul]
    unfold SectorTap.fee
    rw [hcard_eq, hsec_mass]
    have haq_pos : (0 : ℝ) < (a.q : ℝ) := Nat.cast_pos.mpr a.hq
    have hexp_simp : Real.exp (-(100 * t ^ 4) / 4) / (Real.exp (-(t ^ 4)) ^ 2 / 100) =
        100 * Real.exp (-23 * t ^ 4) := by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, div_div_eq_mul_div, mul_comm _ (100 : ℝ),
        mul_div_assoc, ← Real.exp_sub]
      congr 2; ring
    have heq : (tree.numInternal : ℝ) *
        (2 * (3 ^ tree.height * G ^ 250 * ((a.q : ℝ) * (e : ℝ)) * (S_log + 14 + 4 * 2) *
          Real.exp (-(100 * t ^ 4) / 4))) /
        ((a.q : ℝ) * (Real.exp (-(t ^ 4)) ^ 2 / 100)) =
        200 * (tree.numInternal : ℝ) * (e : ℝ) * (3 : ℝ) ^ tree.height * G ^ 250 *
          (S_log + 22) * Real.exp (-23 * t ^ 4) := by
      have hne1 : (a.q : ℝ) ≠ 0 := haq_pos.ne'
      have hne2 : Real.exp (-(t ^ 4)) ^ 2 / 100 ≠ 0 := by positivity
      calc (tree.numInternal : ℝ) *
              (2 * (3 ^ tree.height * G ^ 250 * ((a.q : ℝ) * (e : ℝ)) * (S_log + 14 + 4 * 2) *
                Real.exp (-(100 * t ^ 4) / 4))) /
              ((a.q : ℝ) * (Real.exp (-(t ^ 4)) ^ 2 / 100))
          = (2 * (tree.numInternal : ℝ) * (e : ℝ) * (3 : ℝ) ^ tree.height * G ^ 250 * (S_log + 22)) *
              (Real.exp (-(100 * t ^ 4) / 4) / (Real.exp (-(t ^ 4)) ^ 2 / 100)) := by
            field_simp [hne1, hne2]; ring
        _ = (2 * (tree.numInternal : ℝ) * (e : ℝ) * (3 : ℝ) ^ tree.height * G ^ 250 * (S_log + 22)) *
              (100 * Real.exp (-23 * t ^ 4)) := by rw [hexp_simp]
        _ = _ := by ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hS_le]) (by positivity)) (Real.exp_pos _).le).trans hrun_ratio
  -- Verify `hM_crt_bd`
  have hM_crt_bd :
      let M_crt_all : ℕ := (U.Z.p none).v.resPrime.val ^ tree.numLeaves *
        ∏ c : Fin (l ^ 2 - 1), ∏ j₀ : Fin N, (Q_pr c j₀).val ^ e
      2 * digitConstant K * (M_crt_all : ℝ) ≤ Real.exp (G ^ 89) := by
    intro M_crt_all
    have hM_pos : (0 : ℝ) < (M_crt_all : ℝ) := by
      dsimp only [M_crt_all]
      have h1 : 0 < (U.Z.p none).v.resPrime.val ^ tree.numLeaves := pow_pos (U.Z.p none).v.resPrime.property.pos _
      have h2 : 0 < ∏ c : Fin (l ^ 2 - 1), ∏ j₀ : Fin N, (Q_pr c j₀).val ^ e :=
        Finset.prod_pos fun c _ => Finset.prod_pos fun j₀ _ => pow_pos (Q_pr c j₀).property.pos _
      exact_mod_cast Nat.mul_pos h1 h2
    have hprod_pos : 0 < 2 * digitConstant K * (M_crt_all : ℝ) :=
      mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (one_le_digitConstant K))) hM_pos
    rw [← Real.exp_log hprod_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_mul (mul_pos (by norm_num) (zero_lt_one.trans_le (one_le_digitConstant K))).ne' hM_pos.ne']
    have hlog_M : Real.log (M_crt_all : ℝ) ≤ (tree.numLeaves : ℝ) * (2 * G ^ 6) +
        ((l ^ 2 - 1 : ℕ) : ℝ) * (N : ℝ) * (e : ℝ) * (Real.log 2 + G ^ 3) := by
      dsimp only [M_crt_all]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod,
        Real.log_mul (by have := (U.Z.p none).v.resPrime.property.pos; positivity)
          (Finset.prod_pos fun c _ => by
            rw [Nat.cast_prod]; exact Finset.prod_pos fun j₀ _ => by have := (Q_pr c j₀).property.pos; positivity).ne',
        Real.log_pow,
        Real.log_prod (fun c _ => by
          rw [Nat.cast_prod]; exact (Finset.prod_pos fun j₀ _ => by have := (Q_pr c j₀).property.pos; positivity).ne')]
      have hterm1 : (tree.numLeaves : ℝ) * Real.log ((U.Z.p none).v.resPrime.val : ℝ) ≤
          (tree.numLeaves : ℝ) * (2 * G ^ 6) :=
        mul_le_mul_of_nonneg_left hps_hi (Nat.cast_nonneg _)
      have hterm2 : ∑ c : Fin (l ^ 2 - 1), Real.log ((∏ j₀ : Fin N, (Q_pr c j₀).val ^ e : ℕ) : ℝ) ≤
          ((l ^ 2 - 1 : ℕ) : ℝ) * (N : ℝ) * (e : ℝ) * (Real.log 2 + G ^ 3) := by
        calc ∑ c : Fin (l ^ 2 - 1), Real.log ((∏ j₀ : Fin N, (Q_pr c j₀).val ^ e : ℕ) : ℝ)
            ≤ ∑ _c : Fin (l ^ 2 - 1), (N : ℝ) * (e : ℝ) * (Real.log 2 + G ^ 3) := by
              refine Finset.sum_le_sum fun c _ => ?_
              rw [Nat.cast_prod, Real.log_prod (fun j₀ _ => by have := (Q_pr c j₀).property.pos; positivity)]
              calc ∑ j₀ : Fin N, Real.log (((Q_pr c j₀).val ^ e : ℕ) : ℝ)
                  ≤ ∑ _j₀ : Fin N, (e : ℝ) * (Real.log 2 + G ^ 3) := by
                    refine Finset.sum_le_sum fun j₀ _ => ?_
                    rw [Nat.cast_pow, Real.log_pow]
                    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg e)
                    have hbd := (hQ_flat_bd (e_Q (c, j₀))).2
                    exact (Real.log_le_log (Nat.cast_pos.mpr (Q_pr c j₀).property.pos) hbd).trans_eq (by
                      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp])
                _ = (N : ℝ) * (e : ℝ) * (Real.log 2 + G ^ 3) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ = ((l ^ 2 - 1 : ℕ) : ℝ) * (N : ℝ) * (e : ℝ) * (Real.log 2 + G ^ 3) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      linarith only [hterm1, hterm2]
    linarith only [hlog_M, hMcrt_log]
  -- Verify `rawSatErr` upper bound for every `c ≤ l`
  have hraw_le (c : ℕ) (hc : c ≤ l) :
      rawSatErr a (l ^ 100 - l ^ 2 * c) (Real.exp (-(t ^ 4))) ≤
        12 * (tree.denom : ℝ) *
          (max ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ))
            (G ^ 100 * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ) * ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ)))) *
          ((tree.height : ℝ) * 2 ^ tree.height * (2 * Real.exp (-(t ^ 4)))) +
        5 * ((3 : ℝ) ^ tree.height - 1) * Real.exp (-(t ^ 4)) +
        ((5 : ℝ) ^ tree.height - 1) * Real.sqrt 2 / Real.sqrt (Real.exp (t ^ 2) * (b_fam : ℝ)) := by
    refine (rawSatErr_le_explicit a (Real.exp_pos _).le hε4).trans ?_
    have hr_le : ((l ^ 100 - l ^ 2 * c : ℕ) : ℝ) ≤ G ^ 100 := by
      have : l ^ 100 - l ^ 2 * c ≤ l ^ 100 := Nat.sub_le _ _
      dsimp only [G]; exact_mod_cast this
    have hmax_m : max (a.q : ℝ) (((l ^ 100 - l ^ 2 * c : ℕ) : ℝ) * (tree.denom : ℝ) *
          ((D_step ^ e : ℕ) : ℝ) * (a.q : ℝ)) ≤
        max ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ))
          (G ^ 100 * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ) * ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ))) :=
      max_le_max haq_le (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr_le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        haq_le (Nat.cast_nonneg a.q) (mul_nonneg (mul_nonneg (pow_nonneg hG_pos.le 100) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
    have hdiv_m : ((5 : ℝ) ^ tree.height - 1) * Real.sqrt 2 / Real.sqrt (a.q : ℝ) ≤
        ((5 : ℝ) ^ tree.height - 1) * Real.sqrt 2 / Real.sqrt (Real.exp (t ^ 2) * (b_fam : ℝ)) := by
      have h5_nn : 0 ≤ (5 : ℝ) ^ tree.height - 1 := by
        have : (1 : ℝ) ≤ (5 : ℝ) ^ tree.height := one_le_pow₀ (by norm_num); linarith only [this]
      exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt haq_ge)
    refine add_le_add (add_le_add ?_ le_rfl) hdiv_m
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_m (by positivity)) (by positivity)
  -- Package everything into `ThmCParams`!
  refine ⟨{
    e := e
    he_eq := rfl
    σ := σ
    D_prod := D_prod
    hD_prod_eq := rfl
    D_step := D_step
    hD_step_eq := rfl
    hD_step_gt1 := hD_step_gt1
    M_excl := M_excl
    hM_excl_eq := rfl
    hM_excl_pos := hM_excl_pos
    R_sched := R_sched
    C_corr := C_corr
    θ := θ
    C_phase := C_phase
    δ_strip := δ_strip
    d_min := d_min
    hC_corr_nn := hC_corr_nn
    hθ_pos := hθ_pos
    hθ_lt_C := hθ_lt_C
    hδ_strip := hδ_strip
    hd_min_pos := hd_min_pos
    H₀ := H₀
    D₁ := D₁
    D₂ := D₂
    hD₁_eq := rfl
    hD₂_eq := rfl
    bas := bas
    d_bas := d_bas
    hd_bas_nn := hd_bas_nn
    hbas_to := hbas_to
    hbas_from := hbas_from
    C_K := C_K
    hC_K1 := hC_K1
    hrev := hrev
    hl_ge := hl_ge
    q_split := q_split
    hq_gt_R := hq_R
    hq_gt_M := hq_M
    bad := bad
    hbad_eq := rfl
    U := U
    hPB := hPB
    hSR := hSR
    a := a
    ha_eps := ha_eps
    ha_H0 := ha_H0
    ha_wide := ha_wide
    ta := ta
    hε_tree := hε_tree
    hε2 := hε2
    hshift := hshift
    hslot_len := fun u => (Finset.single_le_sum (fun u' _ => hband_nn (actSlots slots u').band) (Finset.mem_univ u)).trans hslot_max
    hgap_sh := hgap_sh
    hW_lt := lt_of_lt_of_le hW6_lt hps_lo
    hdiscr := hdiscr
    hPL_ps := hPL_ps
    hPL_dvd := hPL_dvd
    Q_pr := Q_pr
    hQ_inj := fun _ _ h => e_Q.injective (hQ_flat_inj h)
    hQ_split := fun c j => hQ_flat_sp (e_Q (c, j))
    hQ_ne_sweep := hQ_ne_sweep
    hQ_bd := fun c j => ⟨(hQ_flat_bd (e_Q (c, j))).1.le, (hQ_flat_bd (e_Q (c, j))).2⟩
    hQ_large := hQ_large
    hPL_Q := hPL_Q
    B_M := max G B_M_const
    hB_M_eq := rfl
    S_min := Real.exp (-(((l ^ 2 * tree.denom : ℕ) : ℝ) * Real.log (D_step : ℝ)))
    hS_min_eq := rfl
    S_max := S_max
    hS_max_eq := rfl
    R_sh := R_sh
    hR_sh_eq := rfl
    hR_sh_nn := hR_sh_nn
    hdom_leaf := fun c hc p => by
      have hp_ge : C_share_min ≤ p.share := by
        unfold LeafPath.share C_share_min
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) p.depth_le_height
      exact hdom_base.trans (mul_le_mul hp_ge (ha_wide c hc).1 (by positivity) p.share_pos.le)
    hrun_err_le := hrun_err_le
    hTP_top := hTP_top
    hH_top := hH_top
    hD_base_upper := hD_up
    hD_base_hi := hD_hi
    hD_base_lo := hD_lo
    hD_base_shift := hD_sh
    hallOld_card_bd := hold_card
    hsmall_gs := hcram_l.1
    hcramer_H := hcram_l.2.1.trans_le hps_exp_ge
    hcramer_V := hcram_l.2.2.1.trans_le hps_exp_ge
    hlog_BH_bd := hcram_l.2.2.2.1
    hM_crt_bd := hM_crt_bd
    hPL_log_bd := fun j hj => by
      rw [Nat.cast_pow, Real.log_pow]
      have hj_le : ((j + 1 : ℕ) : ℝ) ≤ 2 * G := by
        have ha_le : a_max ≤ l := (le_max_right 4 a_max).trans hl_ge
        dsimp only [G]; exact_mod_cast (by omega : j + 1 ≤ 2 * l)
      have hlog_le : Real.log (D_prod : ℝ) ≤ Real.log (max 1 (D_prod : ℝ)) :=
        Real.log_le_log (Nat.cast_pos.mpr hD_prod_pos) (le_max_right _ _)
      have hlog_nn : 0 ≤ Real.log (max 1 (D_prod : ℝ)) := Real.log_nonneg (le_max_left _ _)
      exact (mul_le_mul hj_le hlog_le (Real.log_nonneg (by exact_mod_cast hD_prod_pos)) (by positivity)).trans hPL_log_base
    hW_max_bd := by
      have hw0 := (ha_wide 0 (Nat.zero_le l)).2
      simp only [mul_zero, Nat.sub_zero] at hw0
      have h1 := mul_le_mul_of_nonneg_left hw0 (Nat.cast_nonneg e)
      linarith only [h1, hcram_l.2.2.2.2.1]
    hA_G_bd := fun c hc => by
      have hw_le := (ha_wide c hc).2
      have hraw := hraw_le c hc
      set raw_hi : ℝ :=
        12 * (tree.denom : ℝ) *
          (max ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ))
            (G ^ 100 * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ) * ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ)))) *
          ((tree.height : ℝ) * 2 ^ tree.height * (2 * Real.exp (-(t ^ 4)))) +
        5 * ((3 : ℝ) ^ tree.height - 1) * Real.exp (-(t ^ 4)) +
        ((5 : ℝ) ^ tree.height - 1) * Real.sqrt 2 / Real.sqrt (Real.exp (t ^ 2) * (b_fam : ℝ))
      have hterm1 : G ^ 200 * (e : ℝ) * a.width (l ^ 100 - l ^ 2 * c) *
          rawSatErr a (l ^ 100 - l ^ 2 * c) (Real.exp (-(t ^ 4))) ≤
          G ^ 200 * (e : ℝ) * G ^ 102 * raw_hi :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw_le (by positivity)) hraw
          (rawSatErr_nonneg a _ (Real.exp_pos _).le) (by positivity)
      have hRG_le : (e : ℝ) * (R_sh + Real.log 2 + 7) ≤ (e : ℝ) * (C_Rsh * t ^ 4 + Real.log 2 + 7) :=
        mul_le_mul_of_nonneg_left (by linarith only [hR_sh_le]) (Nat.cast_nonneg e)
      have hterm2 := mul_le_mul_of_nonneg_left hRG_le (show 0 ≤ h_star * Real.sqrt G * t ^ 2 +
        Real.exp (G * (1 / Real.sqrt G) ^ 2 - 1 / (h_star * Real.sqrt G) * (h_star * Real.sqrt G * t ^ 2)) /
          (1 / (h_star * Real.sqrt G)) by positivity)
      dsimp only [G, t, e] at hterm1 hterm2 hA_G_base ⊢
      linarith only [hterm1, hterm2, hA_G_base]
    hgap_sel := hgap_sel
    hδ_bas_le := hδbas_base
    hsub_old_le := hold_nom_le
    hnorm_bd := by
      have hlog_2CB : Real.log (2 * max 1 (a.C + a.B)) + productError tree k e G ≤ C_Rsh * t ^ 4 := by
        rw [Real.log_mul (by norm_num) (lt_of_lt_of_le one_pos (le_max_left _ _)).ne']
        have h1 : Real.log 2 + Real.log (max 1 (a.C + a.B)) + productError tree k e G ≤
            Real.log 2 + (Real.log (1 + (D_step : ℝ) ^ 2 + B_lo) + t ^ 3 + 1) + 1 := by
          linarith only [hlog_CB, hpe_l]
        have h2 : (tree.numLeaves : ℝ) ≥ 1 := by
          have := tree.numLeaves_pos; exact_mod_cast this
        have hRsh_ge : Real.log 2 + (Real.log (1 + (D_step : ℝ) ^ 2 + B_lo) + t ^ 3 + 1) + 1 ≤ C_Rsh * t ^ 4 := by
          have ht4 : (1 : ℝ) ≤ t ^ 4 := one_le_pow₀ hlg1
          have ht3_4 : t ^ 3 ≤ t ^ 4 := pow_le_pow_right₀ hlg1 (by norm_num)
          have hlog_c : 0 ≤ Real.log (1 + (D_step : ℝ) ^ 2 + B_lo) := Real.log_nonneg (by linarith only [show (0 : ℝ) ≤ (D_step : ℝ) ^ 2 + B_lo by positivity])
          have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          have hC_ge : 2 + Real.log (1 + (D_step : ℝ) ^ 2 + B_lo) + Real.log 2 + 1 ≤ C_Rsh := by
            dsimp only [C_Rsh]
            have hbf1 : (1 : ℝ) ≤ (b_fam : ℝ) := by exact_mod_cast hb_fam_pos
            have hbf : 0 ≤ Real.log (2 * (b_fam : ℝ)) := Real.log_nonneg (by linarith only [hbf1])
            have hbm : 0 ≤ Real.log (basisMulConst bas) := Real.log_nonneg (one_le_basisMulConst bas)
            have hmx : 0 ≤ Real.log (max 1 ((e : ℝ) * (C_rb * Real.exp d_bas) + C_1)) := Real.log_nonneg (le_max_left _ _)
            have hds : 0 ≤ Real.log ((D_step : ℝ) ^ 2) := Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hD_step_gt1.le))
            have htermL : 2 + Real.log (1 + (D_step : ℝ) ^ 2 + B_lo) + Real.log 2 ≤
                (tree.numLeaves : ℝ) * (2 + Real.log (2 * (b_fam : ℝ)) + 2 * (Real.log (1 + (D_step : ℝ) ^ 2 + B_lo) + 2) +
                  Real.log 2 + d_bas) := by
              have hinner : 2 + Real.log (1 + (D_step : ℝ) ^ 2 + B_lo) + Real.log 2 ≤
                  2 + Real.log (2 * (b_fam : ℝ)) + 2 * (Real.log (1 + (D_step : ℝ) ^ 2 + B_lo) + 2) + Real.log 2 + d_bas := by
                linarith only [hbf, hlog_c, hd_bas_nn]
              exact hinner.trans (le_mul_of_one_le_left (by linarith only [hbf, hlog_c, hlog2, hd_bas_nn]) h2)
            have htermI : 0 ≤ (tree.numInternal : ℝ) * (205 + Real.log (2 * (b_fam : ℝ)) + 2 * Real.log (basisMulConst bas) +
                Real.log (max 1 ((e : ℝ) * (C_rb * Real.exp d_bas) + C_1)) + Real.log ((D_step : ℝ) ^ 2)) := by
              positivity
            linarith only [htermL, htermI, hd_bas_nn]
          nlinarith only [ht4, ht3_4, hlog_c, hlog2, hC_ge]
        linarith only [h1, hRsh_ge]
      linarith only [hR_sh_le, hlog_2CB, hcram_l.2.2.2.2.2.1]
    herr_eps_decay := hε500
    herr_moment := hmom_l
    herr_prior := fun c hc => by
      have hw_le := (ha_wide c hc).2
      have hraw := hraw_le c hc
      set raw_hi : ℝ :=
        12 * (tree.denom : ℝ) *
          (max ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ))
            (G ^ 100 * (tree.denom : ℝ) * ((D_step ^ e : ℕ) : ℝ) * ((Real.exp (t ^ 2) + 1) * (b_fam : ℝ)))) *
          ((tree.height : ℝ) * 2 ^ tree.height * (2 * Real.exp (-(t ^ 4)))) +
        5 * ((3 : ℝ) ^ tree.height - 1) * Real.exp (-(t ^ 4)) +
        ((5 : ℝ) ^ tree.height - 1) * Real.sqrt 2 / Real.sqrt (Real.exp (t ^ 2) * (b_fam : ℝ))
      have hterm : G ^ 200 * (e : ℝ) * a.width (l ^ 100 - l ^ 2 * c) *
          rawSatErr a (l ^ 100 - l ^ 2 * c) (Real.exp (-(t ^ 4))) ≤
          G ^ 200 * (e : ℝ) * G ^ 102 * raw_hi :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw_le (by positivity)) hraw
          (rawSatErr_nonneg a _ (Real.exp_pos _).le) (by positivity)
      have hmul : ((k + r : ℕ) : ℝ) * (totalLoss (patternOfSlots σ (actSlots slots)) k e D₁ D₂ G +
          G ^ 200 * (e : ℝ) * a.width (l ^ 100 - l ^ 2 * c) *
            rawSatErr a (l ^ 100 - l ^ 2 * c) (Real.exp (-(t ^ 4))) +
          Real.exp (-G) + Real.exp (-(t ^ 4))) ≤
          ((k + r : ℕ) : ℝ) * (totalLoss (patternOfSlots σ (actSlots slots)) k e D₁ D₂ G +
          G ^ 200 * (e : ℝ) * G ^ 102 * raw_hi + Real.exp (-G) + Real.exp (-(t ^ 4))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hterm]) (Nat.cast_nonneg (k + r))
      exact hmul.trans hprior_base
    herr_pol_mix := by
      have hRG_le : (e : ℝ) * (R_sh + Real.log 2 + 7) ≤ (e : ℝ) * (C_Rsh * t ^ 4 + Real.log 2 + 7) :=
        mul_le_mul_of_nonneg_left (by linarith only [hR_sh_le]) (Nat.cast_nonneg e)
      have hu_nn : 0 ≤ h_star / (2 * ((l ^ 2 - 1 : ℕ) : ℝ)) := by positivity
      have hstep : 2 * ((((N - (if 0 < k then k else 1)) + ((if 0 < k then k else 1) + 1) : ℕ) : ℝ) *
          (8 * G ^ (2 / 3 : ℝ) / G ^ 6 * (h_star / (2 * ((l ^ 2 - 1 : ℕ) : ℝ))) +
            (h_star / (2 * ((l ^ 2 - 1 : ℕ) : ℝ))) * ((e : ℝ) * (R_sh + Real.log 2 + 7)))) ≤
          2 * ((((N - (if 0 < k then k else 1)) + ((if 0 < k then k else 1) + 1) : ℕ) : ℝ) *
          (8 * G ^ (2 / 3 : ℝ) / G ^ 6 * (h_star / (2 * ((l ^ 2 - 1 : ℕ) : ℝ))) +
            (h_star / (2 * ((l ^ 2 - 1 : ℕ) : ℝ))) * ((e : ℝ) * (C_Rsh * t ^ 4 + Real.log 2 + 7)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hRG_le hu_nn))
          (Nat.cast_nonneg _)) (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (N + 1))
      have hpol_c := hcram_l.2.2.2.2.2.2
      dsimp only [G, t, e, N] at hmul hpol_c ⊢
      linarith only [hmul, hpol_c]
    herr_therm_fee := htherm_base
  }⟩



end AsymptoticParams

end TwoBand.Calibration.TheoremC
