import TwoBand.Volume.CalibratedGraphOldPrior
import TwoBand.Volume.CalibratedGraphExchange

/-!
# M3.10c · Bridge 3B Assembly (`calibrated_of_calibratedSystem` & Large-`G` Thresholds)

TheoremC-parametric final assembly for Bridge 3B (`TwoBand.Volume.CalibratedGraphs`):
depends ONLY on `TwoBand.Volume.CalibratedGraphOldPrior` and `TwoBand.Volume.CalibratedGraphExchange`
(no dependency on `TwoBand.Calibration.TheoremC`).

1. **Section 1 (`bgProd_close`, `calibrated_cold_raw_le`, `calibrated_of_calibratedSystem`)**:
   - Upgrades `calibrated_cold_le` from `Background.net` to raw `TestPrice.cost` brackets via
     `bgProd_close`, `Background.net_close`, and `cs.reserve_thermal`.
   - Assembles `VolumeIneq.Calibrated` from `Trial.average` of `Trial.ofAdmissible` (over
     `l : Fin cs.L_star`, place set `S.V_0 ∪ oldBandPlaces S cs`) and all six estimates
     (`fee_le`, `price_le`, `old_le`, `prior_le`, `exchange_le`, `cold_le`).
2. **Section 2 (Large-`G` Asymptotic Bounds & `exists_params_for_calibrated`)**:
   - Proves that for ANY `S : FrameGraphSetup pf a A` and ANY `ε_tgt > 0`, there exist
     `slack > 0`, `ε_err > 0`, and `G₀ ≥ 1` such that EVERY `CalibratedSystem` at scale
     `G ≥ G₀` with `cs.err ≤ ε_err` yields `Nonempty (Calibrated ... ε_tgt)`!
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Volume

open Real Filter Topology NumberField Matrix MeasureTheory
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.SpectralBound OAI.NumberTheory.Beal.Jets
open TwoBand.Archimedean TwoBand.Calibration TwoBand.Calibration.Period
open TwoBand.Calibration.Period.Schedule.CorrectedRoute TwoBand.Jets
open TwoBand.Height TwoBand.Height.MetricFlag TwoBand.Core
open TwoBand.Calibration.TheoremC
open scoped BigOperators Classical OAI.NumberTheory.Beal.Jets

local instance : Profiles := canonicalProfiles

/-! ## Section 1 · `bgProd_close`, `calibrated_cold_raw_le`, and `calibrated_of_calibratedSystem` -/

section AssemblyCore

private lemma asm_rearr_3 {M : Type*} [AddCommMonoid M] (a b c : M) :
    a + b + c = b + c + a := by ac_rfl

private lemma asm_rearr_5 {M : Type*} [AddCommMonoid M] (a b c d e : M) :
    a + b + c + d + e = (c + d + e) + (a + b) := by ac_rfl

/-- Product-background closeness: if `a_X` approximates `bg_X` within `δ_X` and `a_Z`
approximates `bg_Z` within `δ_Z`, then `a_X.pull fst + a_Z.pull snd` approximates
`bgProd bg_X bg_Z` within `δ_X + δ_Z`. -/
lemma bgProd_close {K X Z : Type} [Field K] [NumberField K]
    [Finite X] [Nonempty X] [Finite Z] [Nonempty Z]
    {A_X : Env X} {A_Z : Env Z}
    {bg_X : TwoBand.Calibration.Period.Background A_X}
    {bg_Z : TwoBand.Calibration.Period.Background A_Z}
    {a_X : Test K A_X} {a_Z : Test K A_Z} {δ_X δ_Z : ℝ}
    (hX : bg_X.Close a_X δ_X) (hZ : bg_Z.Close a_Z δ_Z) :
    (bgProd bg_X bg_Z).Close (a_X.pull Env.local_fst + a_Z.pull Env.local_snd) (δ_X + δ_Z) := by
  refine ⟨⟨(Test.all_add ..).mpr ⟨pull_taps Env.local_fst hX.1.1, pull_taps Env.local_snd hZ.1.1⟩, ?_⟩, ?_⟩
  · intro w α L
    rw [Test.read_add, Test.read_pull, Test.read_pull]
    exact sup_le_sup (Read.comap_mono (.of_forall fun _ => Env.local_fst) (hX.1.2 L))
      (Read.comap_mono (.of_forall fun _ => Env.local_snd) (hZ.1.2 L))
  · intro w α L
    rw [Test.read_add, Test.read_pull, Test.read_pull]
    have h := ((hX.2 L).comap (.of_forall fun _ => Env.local_fst)).sup
      ((hZ.2 L).comap (.of_forall fun _ => Env.local_snd))
    rw [← map_add] at h
    exact h

variable {spec : TwoBandSpec} {pf : PresentedFrame spec}
  {a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)}
  {A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M))}

/-- **Raw-cost `cold_le` bridge (`calibrated_cold_raw_le`):**
upgrades `calibrated_cold_le` from `Background.net` to raw `TestPrice.cost` brackets via
`bgProd_close`, `Background.net_close`, and `cs.reserve_thermal`. -/
theorem calibrated_cold_raw_le (S : FrameGraphSetup pf a A)
    {slack G δ_bg : ℝ} (hMG : S.M_max ≤ G)
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    (a_X : Test (EM spec.base pf.M) cs.A_X)
    (ha_X_close : (cs.bg_X 1).Close a_X δ_bg)
    (a_Z : Test (EM spec.base pf.M) cs.A_Z)
    (ha_Z_close : (cs.bg_Z 1).Close a_Z δ_bg) :
    let M_diff := frameMDiff pf S.L_pkt A
    let y_row (i : Fin (S.k_tot + S.r)) (α : cs.A_idx) (d : Fin cs.b_batch) (w : cs.EnvX_ty) : 𝓞 (EM spec.base pf.M) :=
      ∑ j : Fin (S.k_tot + S.r), M_diff i j * cs.x_prime j α d w
    let hy : ∀ i α d, cs.A_X.Typed cs.I₀ (y_row i α d) := fun i α d _ _ h0 =>
      Finset.sum_congr rfl fun j _ => congrArg (M_diff i j * ·) (cs.hx_prime_typed j α d h0)
    let T_row_base : Test (EM spec.base pf.M) cs.A_X :=
      ∑ i : Fin (S.k_tot + S.r), ∑ α : cs.A_idx, ∑ d : Fin cs.b_batch,
        Test.tap ⟨Cut.full cs.I₀, y_row i α d, hy i α d, 0⟩ (cs.d_α α + S.h_base i)
    let xz_row (v : FinPlace (EM spec.base pf.M)) (i : Fin (S.k_tot + S.r)) (α : cs.A_idx) (d : Fin cs.b_batch)
        (w : cs.EnvX_ty × cs.EnvZ_ty) : 𝓞 (EM spec.base pf.M) :=
      ∑ j : Fin (S.k_tot + S.r), frameMFlag pf S.L_pkt A v i j * (cs.x_prime j α d w.1 + cs.z_prime j α d w.2)
    let hxz (v : FinPlace (EM spec.base pf.M)) : ∀ i α d, (cs.A_X.prod cs.A_Z).Typed cs.I₀ (xz_row v i α d) :=
      fun i α d _ _ h0 =>
        Finset.sum_congr rfl fun j _ => congrArg (frameMFlag pf S.L_pkt A v i j * ·)
          (congrArg₂ (· + ·) (cs.hx_prime_typed j α d h0.1) (cs.hz_prime_typed j α d h0.2))
    let T_row_mixed (v : FinPlace (EM spec.base pf.M)) : Test (EM spec.base pf.M) (cs.A_X.prod cs.A_Z) :=
      ∑ i : Fin (S.k_tot + S.r), ∑ α : cs.A_idx, ∑ d : Fin cs.b_batch,
        Test.tap ⟨Cut.full cs.I₀, xz_row v i α d, hxz v i α d, 0⟩ (cs.d_α α + S.h_flag v i)
    let Y_mix (v : FinPlace (EM spec.base pf.M)) (l : Fin cs.L_star) : Test (EM spec.base pf.M) (cs.A_X.prod cs.A_Z) :=
      a_X.pull Env.local_fst + a_Z.pull Env.local_snd +
        (cs.T_base_X l.val).pull Env.local_fst + (cs.T_base_Z l.val).pull Env.local_snd + T_row_mixed v
    let cy_raw (v : FinPlace (EM spec.base pf.M)) (l : Fin cs.L_star) : ℝ :=
      (S.J_sys.sys.C.cost (Y_mix v l) -
        S.J_sys.sys.C.cost (a_X.pull Env.local_fst + a_Z.pull Env.local_snd)) / cs.denom
    let ct_raw (l : Fin cs.L_star) : ℝ :=
      (S.J_sys.sys.C.cost (a_X + cs.T_base_X l.val + T_row_base) -
        S.J_sys.sys.C.cost a_X) / cs.denom
    let tz_raw (v : FinPlace (EM spec.base pf.M)) (l : Fin cs.L_star) : ℝ :=
      ((S.J_sys.sys.W v cs.κ₀).cost (a_Z + cs.T_base_Z l.val) -
        (S.J_sys.sys.W v cs.κ₀).cost a_Z) / cs.denom
    let pivot : ℝ := (∑ v ∈ S.V_0, v.place.weight) *
      (∑ blk : Fin (frameNumBlocks pf), S.t_h blk * pf.X.price (pf.mfr.blockEquiv blk))
    (∑ v ∈ S.V_0, v.place.weight * 𝔼 l : Fin cs.L_star, (cy_raw v l - ct_raw l - tz_raw v l)) ≤
      (Fintype.card pf.F_data.G : ℝ) * pf.frame.flagCharge a A + pivot +
        (∑ v ∈ S.V_0, v.place.weight) * (3 * cs.err + 4 * δ_bg / cs.denom) := by
  intro M_diff y_row hy T_row_base xz_row hxz T_row_mixed Y_mix cy_raw ct_raw tz_raw pivot
  let P := S.J_sys.sys
  let cy_net (v : FinPlace (EM spec.base pf.M)) (l : Fin cs.L_star) : ℝ :=
    (bgProd (cs.bg_X 1) (cs.bg_Z 1)).net P.C
      ((cs.T_base_X l.val).pull Env.local_fst + (cs.T_base_Z l.val).pull Env.local_snd + T_row_mixed v) / cs.denom
  let ct_net (l : Fin cs.L_star) : ℝ :=
    (cs.bg_X 1).net P.C (cs.T_base_X l.val + T_row_base) / cs.denom
  let tz_C_net (l : Fin cs.L_star) : ℝ :=
    (cs.bg_Z 1).net P.C (cs.T_base_Z l.val) / cs.denom
  have hnet := calibrated_cold_le S hMG cs
  dsimp only at hnet
  have hprod_close := bgProd_close ha_X_close ha_Z_close
  have hper_vl : ∀ v ∈ S.V_0, ∀ l : Fin cs.L_star,
      (cy_raw v l - ct_raw l - tz_raw v l) ≤
        (cy_net v l - ct_net l - tz_C_net l) + (cs.err + 4 * δ_bg / cs.denom) := fun v _ l => by
    have hcy_close := abs_le.mp (Background.net_close P.C_transfer hprod_close
      ((cs.T_base_X l.val).pull Env.local_fst + (cs.T_base_Z l.val).pull Env.local_snd + T_row_mixed v))
    have hYmix_eq : ((cs.T_base_X l.val).pull Env.local_fst + (cs.T_base_Z l.val).pull Env.local_snd + T_row_mixed v) +
        (a_X.pull Env.local_fst + a_Z.pull Env.local_snd) = Y_mix v l :=
      (asm_rearr_5 _ _ _ _ _).symm
    rw [hYmix_eq] at hcy_close
    have hct_close := abs_le.mp (Background.net_close P.C_transfer ha_X_close (cs.T_base_X l.val + T_row_base))
    have hct_eq : cs.T_base_X l.val + T_row_base + a_X = a_X + cs.T_base_X l.val + T_row_base :=
      (asm_rearr_3 _ _ _).symm
    rw [hct_eq] at hct_close
    have htz_close := abs_le.mp (Background.net_close (P.W_transfer v cs.hκ₀_pos) ha_Z_close (cs.T_base_Z l.val))
    have htz_eq : cs.T_base_Z l.val + a_Z = a_Z + cs.T_base_Z l.val := add_comm _ _
    rw [htz_eq] at htz_close
    have hth := abs_le.mp ((div_le_iff₀ cs.hdenom_pos).mp
      (cs.reserve_thermal v l.val (Nat.lt_add_right S.a_max l.isLt)))
    have hth_mul : (cs.bg_Z 1).net P.C (cs.T_base_Z l.val) -
        (cs.bg_Z 1).net (P.W v cs.κ₀) (cs.T_base_Z l.val) ≤ cs.denom * cs.err := by
      linarith [hth.2]
    have hnum :
        (P.C.cost (Y_mix v l) - P.C.cost (a_X.pull Env.local_fst + a_Z.pull Env.local_snd)) -
        (P.C.cost (a_X + cs.T_base_X l.val + T_row_base) - P.C.cost a_X) -
        ((P.W v cs.κ₀).cost (a_Z + cs.T_base_Z l.val) - (P.W v cs.κ₀).cost a_Z) ≤
        ((bgProd (cs.bg_X 1) (cs.bg_Z 1)).net P.C
            ((cs.T_base_X l.val).pull Env.local_fst + (cs.T_base_Z l.val).pull Env.local_snd + T_row_mixed v) -
          (cs.bg_X 1).net P.C (cs.T_base_X l.val + T_row_base) -
          (cs.bg_Z 1).net P.C (cs.T_base_Z l.val)) + (cs.denom * cs.err + 4 * δ_bg) := by
      linarith [hcy_close.1, hct_close.2, htz_close.2, hth_mul]
    have hdiv := div_le_div_of_nonneg_right hnum cs.hdenom_pos.le
    have hLHS :
        ((P.C.cost (Y_mix v l) - P.C.cost (a_X.pull Env.local_fst + a_Z.pull Env.local_snd)) -
        (P.C.cost (a_X + cs.T_base_X l.val + T_row_base) - P.C.cost a_X) -
        ((P.W v cs.κ₀).cost (a_Z + cs.T_base_Z l.val) - (P.W v cs.κ₀).cost a_Z)) / cs.denom =
        cy_raw v l - ct_raw l - tz_raw v l := by
      dsimp only [cy_raw, ct_raw, tz_raw]; ring
    have hRHS :
        (((bgProd (cs.bg_X 1) (cs.bg_Z 1)).net P.C
            ((cs.T_base_X l.val).pull Env.local_fst + (cs.T_base_Z l.val).pull Env.local_snd + T_row_mixed v) -
          (cs.bg_X 1).net P.C (cs.T_base_X l.val + T_row_base) -
          (cs.bg_Z 1).net P.C (cs.T_base_Z l.val)) + (cs.denom * cs.err + 4 * δ_bg)) / cs.denom =
        (cy_net v l - ct_net l - tz_C_net l) + (cs.err + 4 * δ_bg / cs.denom) := by
      dsimp only [cy_net, ct_net, tz_C_net]
      have hne : cs.denom ≠ 0 := cs.hdenom_pos.ne'
      field_simp [hne]
    rw [hLHS, hRHS] at hdiv
    exact hdiv
  have hsum :
      (∑ v ∈ S.V_0, v.place.weight * 𝔼 l : Fin cs.L_star, (cy_raw v l - ct_raw l - tz_raw v l)) ≤
      (∑ v ∈ S.V_0, v.place.weight * 𝔼 l : Fin cs.L_star, (cy_net v l - ct_net l - tz_C_net l)) +
        (∑ v ∈ S.V_0, v.place.weight) * (cs.err + 4 * δ_bg / cs.denom) := by
    have havg : ∀ v ∈ S.V_0,
        (𝔼 l : Fin cs.L_star, (cy_raw v l - ct_raw l - tz_raw v l)) ≤
        (𝔼 l : Fin cs.L_star, (cy_net v l - ct_net l - tz_C_net l)) +
          (cs.err + 4 * δ_bg / cs.denom) := fun v hv => by
      have hle := Finset.expect_le_expect (s := Finset.univ) fun l _ => hper_vl v hv l
      rwa [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty] at hle
    have hle := Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (havg v hv) v.place.weight_pos.le
    refine hle.trans (le_of_eq ?_)
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  linarith [hsum, hnet]

/-- **Master `Calibrated` Constructor (`calibrated_of_calibratedSystem`):**
combines `Trial.average` of `Trial.ofAdmissible` (over `l : Fin cs.L_star`, place set
`S.V_0 ∪ oldBandPlaces S cs`) with all six Bridge 3B estimates (`fee_le`, `price_le`,
`old_le`, `prior_le`, `exchange_le`, `cold_raw_le`) into `Nonempty (VolumeIneq.Calibrated ... err_bound)`. -/
theorem calibrated_of_calibratedSystem (S : FrameGraphSetup pf a A)
    {slack G δ_bg err_bound : ℝ}
    (hG_ge1 : 1 ≤ G) (hδ_pos : 0 < δ_bg) (hMG : S.M_max ≤ G)
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    -- Hypotheses for `calibrated_filteredJetSupply`, `calibrated_fee_le`, `calibrated_price_le`
    (hdisj : ∀ j l, Archimedean.DisjointInteriors (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)))
    (hstrict : ∀ j l, ∀ b ∈ enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l), b.q < b.p)
    (hY_nonneg : ∀ (α : cs.A_idx) (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves),
      0 ≤ pf.pres.D.leafShare l * cs.W_α α +
        (cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l) + B_slot pf.F_data (pf.pres.d_leaf j l)) /
          (Fintype.card pf.F_data.G : ℝ) +
        OAI.NumberTheory.Beal.Width.sphereTerm (EM spec.base pf.M) + slack + cs.err)
    -- Hypotheses for `calibrated_old_le`
    (hA_ge2 : 2 ≤ Real.exp G / (S.c_max * S.fsp.u_max))
    (hS0_lt : ∀ q ∈ S.S_0, (q.val : ℝ) ≤ Real.exp G / (S.c_max * S.fsp.u_max))
    (hdiscr_lt : |(NumberField.discr (EM spec.base pf.M) : ℝ)| ≤ Real.exp G / (S.c_max * S.fsp.u_max))
    (hs_le1 : 1 / (S.c_min * S.fsp.u_min) ≤ cs.T_M)
    -- Hypotheses for `calibrated_prior_le`
    (hsM_le_sP : (3 : ℝ) ^ (dyadicGateTree pf.pres.D).height * (G ^ 60) / cs.T_M ≤ G ^ 60 / cs.T_P)
    (hsP_le1 : G ^ 60 / cs.T_P ≤ 1)
    (hstab_leaf : ∀ v ∈ S.V_0, ∀ (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) (m : Fin (S.K_p v)),
      @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
        (reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.dLeafNat i g j l) m).slot
        (fun a => ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.dLeafNat i g j l) m).order a : ℝ)) <
      ((S.D_k v m).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l)).lo *
        ((3 : ℝ) ^ (dyadicGateTree pf.pres.D).height * G ^ 60))
    (hstab_pkt : ∀ v ∈ S.V_0, ∀ (l : Fin cs.L_star) (j : pf.pres.ιP) (m : Fin (S.K_p v)),
      @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
        (reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).slot
        (fun a => ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).order a : ℝ)) +
      (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) *
        ∑ a : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
          ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).order a : ℝ) *
            ((v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).slot a).1)⁻¹ <
      (S.D_k v m).lo * G ^ 60)
    -- Hypothesis for `calibrated_exchange_le`
    (hstab_tri : ∀ v ∈ S.V_0, ∀ (l : Fin cs.L_star) (α : cs.A_idx) (m : Fin (S.K_p v)),
      (∑ i : Fin (Fintype.card pf.pres.ιP),
        @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
          (framePortalReqI S.fsp v (S.pieceAt v) m i).slot
          (fun a => ((framePortalReqI S.fsp v (S.pieceAt v) m i).order a : ℝ))) +
      (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) *
        (∑ i : Fin (Fintype.card pf.pres.ιP),
          ∑ a : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
            ((framePortalReqI S.fsp v (S.pieceAt v) m i).order a : ℝ) *
              ((v.resPrime.val : ℝ) ^ ((framePortalReqI S.fsp v (S.pieceAt v) m i).slot a).1)⁻¹) <
      (S.D_k v m).lo * ((cs.T_P - cs.d_α α) - S.U))
    -- Explicit bounds showing all six errors are `≤ err_bound`
    (herr_price : 2 * cs.err + 2 * δ_bg / cs.denom ≤ err_bound)
    (herr_fee :
      let e : ℝ := (Fintype.card pf.F_data.G : ℝ)
      let log2pie : ℝ := (1 / 2 : ℝ) * (1 + Real.log (2 * Real.pi))
      let Y_val (α : cs.A_idx) (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) : ℝ :=
        Real.exp (pf.pres.D.leafShare l * cs.W_α α +
          (cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l) + B_slot pf.F_data (pf.pres.d_leaf j l)) / e +
          D_E pf.F_data / 2 - log2pie + (slack + cs.err))
      let errFee_at (α : cs.A_idx) (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) : ℝ :=
        let J0 := leafScaledPieces S.fsp j l
        let Jeps := enlargeList cs.hε_pos.le J0
        let R0 := Archimedean.R J0
        let Rj := Archimedean.R Jeps
        let A0 := Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) J0
        let Aeps := Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) Jeps
        let lnom := Real.log (Y_val α j l)
        let tail_c := 1 / 2 + Archimedean.C_star * ((Jeps.length - 1 : ℕ) : ℝ)
        (|Rj - R0| * |lnom| + |Aeps - A0| + Rj * tail_c / Y_val α j l) + R0 * (slack + cs.err)
      cs.err + 𝔼 α : cs.A_idx, ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves, errFee_at α j l ≤ err_bound)
    (herr_old :
      let K_0 : ℝ := 1 / (S.c_min * S.fsp.u_min)
      let M_mert : ℝ := G ^ 10 * (((S.k_tot : ℝ) + 2) * (Real.log G) ^ 8 +
        Real.log ((S.c_max * S.fsp.u_max) / (S.c_min * S.fsp.u_min)) + S.C_mert)
      let H_ent : ℝ := cs.H_norm + Real.log (((S.k_tot + S.r : ℕ) : ℝ) * S.M_max)
      let C_oth : ℝ :=
        ((S.k_tot + S.r : ℕ) : ℝ) * G ^ 10 * (S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * cs.H_norm) +
        ((S.k_tot + S.r : ℕ) : ℝ) * (G ^ 10 + S.U) * (S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * H_ent)
      let err_echo : ℝ :=
        G ^ 10 * (S.C_echo * Real.exp (-S.hCheb.c * Real.sqrt (Real.log (Real.exp G / (S.c_max * S.fsp.u_max))))) *
          (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
            R_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l)
      let err_rem : ℝ := (K_0 / cs.T_M) * M_mert * (cs.err + δ_bg / cs.denom + C_oth)
      err_echo + err_rem ≤ err_bound)
    (herr_prior :
      let H_ent_mix : ℝ := cs.H_norm + Real.log (2 * ((S.k_tot + S.r : ℕ) : ℝ) * S.M_max)
      let C_oth_mix : ℝ :=
        2 * (((S.k_tot + S.r : ℕ) : ℝ) * G ^ 10 * (S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * cs.H_norm)) +
        ((S.k_tot + S.r : ℕ) : ℝ) * (G ^ 10 + S.U) * (S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * H_ent_mix)
      (∑ v ∈ S.V_0, v.place.weight) *
        ((G ^ 60 / cs.T_P) * (2 * cs.err + 2 * δ_bg / cs.denom + C_oth_mix)) ≤ err_bound)
    (herr_exchange :
      (∑ v ∈ S.V_0, v.place.weight) * (cs.err + 2 * δ_bg / cs.denom) ≤ err_bound)
    (herr_cold :
      (∑ v ∈ S.V_0, v.place.weight) * (3 * cs.err + 4 * δ_bg / cs.denom) ≤ err_bound) :
    Nonempty (Calibrated pf.X.volume
      (∑ h, pf.X.delta h * (pf.X.price h - (Fintype.card pf.F_data.G : ℝ) * pf.frame.blockVolume a A h))
      ((Fintype.card pf.F_data.G : ℝ) * pf.frame.flagCharge a A)
      (∑ i, pf.X.leafEnergySum i) (∑ i, pf.X.C_pkt i)
      (pf.X.D_mult_int - ∑ i, pf.X.R_pkt i * SymTransferInputs.FiniteFrame.meanLogScale a i)
      err_bound) := by
  let P := S.J_sys.sys
  obtain ⟨a_X, ha_X_taps, ha_X_close⟩ := cs.hbg_X_unif δ_bg hδ_pos
  obtain ⟨a_Z, ha_Z_taps, ha_Z_close⟩ := cs.hbg_Z_unif δ_bg hδ_pos
  have ha_X_1 : (cs.bg_X 1).Close a_X δ_bg := by
    simpa only [one_mul, Test.scale_one] using ha_X_close 1 zero_le_one
  have ha_Z_1 : (cs.bg_Z 1).Close a_Z δ_bg := by
    simpa only [one_mul, Test.scale_one] using ha_Z_close 1 zero_le_one
  let Y := frameFilteredSignals S.fsp cs.I₀ cs.x_prime cs.hx_prime_typed cs.d_α S.t_h
  let ιG := { t : Fin (Fintype.card pf.pres.ιP) × cs.A_idx × Fin pf.pres.D.numLeaves //
    0 < (leafScaledPieces S.fsp ((Fintype.equivFin pf.pres.ιP).symm t.1) t.2.2).length }
  let T_grp : Test (EM spec.base pf.M) cs.A_X :=
    ∑ t : ιG, (leafJointGroup S.fsp cs.hb_pos cs.ta cs.hleaf_mass_eq cs.x_leaf cs.hx_leaf_typed
      cs.hε_pos.le cs.T_M t.1.1 t.1.2.1 t.1.2.2 t.2 (hdisj _ _) (hstrict _ _)).test cs.κ₀ cs.hκ₀_pos
  let T_diff := frameDiffTest S.L_pkt A cs.I₀ cs.x_prime cs.hx_prime_typed cs.d_α S.U
  let T_base_trial (l : Fin cs.L_star) : Test (EM spec.base pf.M) cs.A_X :=
    a_X + cs.T_old_marks_X + T_grp + cs.T_pref_X l.val + cs.T_basal_X + T_diff
  let V_1 : Finset (FinPlace (EM spec.base pf.M)) := oldBandPlaces S cs
  let S_places : Finset (FinPlace (EM spec.base pf.M)) := S.V_0 ∪ V_1
  -- Extract per-`l` `archCost`, purity, `ModeRPFBound`, and `fee_le` bound
  have hfee_all : ∀ l : Fin cs.L_star, ∃ archCost : ℝ,
      (T_base_trial l).Pure ∧
      TwoBand.Volume.ModeRPFBound P cs.hκ₀_pos (T_base_trial l) archCost ∧
      archCost / cs.denom ≤
        cs.W_bar * (∑ j : pf.pres.ιP, pf.X.R_pkt j) +
          (∑ j : pf.pres.ιP, pf.X.leafEnergySum j) +
          (∑ j : pf.pres.ιP, ∑ l_f : Fin pf.pres.D.numLeaves,
            C_slot pf.F_data (pf.pres.d_leaf j l_f) / pf.pres.D.leafShare l_f) +
          (∑ j : pf.pres.ιP, ∑ l_f : Fin pf.pres.D.numLeaves,
            R_slot pf.F_data (pf.pres.d_leaf j l_f) *
              (𝔼 α : cs.A_idx, cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l_f)) /
              (pf.pres.D.leafShare l_f * (Fintype.card pf.F_data.G : ℝ))) +
          err_bound := fun l => by
    obtain ⟨archCost, hpure, hrpf, hle⟩ :=
      calibrated_fee_le S cs a_X ha_X_taps hdisj hstrict hY_nonneg l.val
    exact ⟨archCost, hpure, hrpf, by linarith [hle, herr_fee]⟩
  choose archCost hT_pure hRPF harch_le using hfee_all
  -- Build per-`l` `Trial` via `Trial.ofAdmissible` and average over `l : Fin cs.L_star`
  let trial_l (l : Fin cs.L_star) : Trial :=
    Trial.ofAdmissible S.hCheb P S.fsp.part S.fsp.hu_min S.part_lo_ge
      (frameBlocks S.fsp) (frameBlocks_partition S.fsp) (frameBlocks_isStable S.fsp)
      Y (T_base_trial l) (hT_pure l) S_places
      (fun blk => (S.flagSupport_subset_V_0 blk).trans Finset.subset_union_left)
      (fun j blk => add_nonneg (cs.hd_α_nn j.1) (S.ht_bounds blk).2.1)
      cs.hκ₀_pos zero_lt_one
      (calibrated_filteredJetSupply S cs a_X (fun s hs => (ha_X_close s hs).1) hdisj hstrict l.val)
      (hRPF l)
  have hL_pos : (0 : ℝ) < (cs.L_star : ℝ) := Nat.cast_pos.mpr (NeZero.pos cs.L_star)
  let w_avg : Fin cs.L_star → ℝ := fun _ => 1 / ((cs.L_star : ℝ) * cs.denom)
  have hw_nn : ∀ l : Fin cs.L_star, 0 ≤ w_avg l := fun _ => by
    have := cs.hdenom_pos; dsimp only [w_avg]; positivity
  let trial : Trial := Trial.average trial_l w_avg hw_nn
  have havg_eq : ∀ f : Fin cs.L_star → ℝ,
      (∑ l : Fin cs.L_star, w_avg l * f l) = 𝔼 l : Fin cs.L_star, (f l / cs.denom) := fun f => by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [w_avg]
    field_simp [hL_pos.ne', cs.hdenom_pos.ne']
  -- Row tests & raw cost brackets matching `calibrated_prior_le`, `calibrated_exchange_le`, `calibrated_cold_raw_le`
  let M_diff := frameMDiff pf S.L_pkt A
  let y_row (i : Fin (S.k_tot + S.r)) (α : cs.A_idx) (d : Fin cs.b_batch) (w : cs.EnvX_ty) : 𝓞 (EM spec.base pf.M) :=
    ∑ j : Fin (S.k_tot + S.r), M_diff i j * cs.x_prime j α d w
  let hy : ∀ i α d, cs.A_X.Typed cs.I₀ (y_row i α d) := fun i α d _ _ h0 =>
    Finset.sum_congr rfl fun j _ => congrArg (M_diff i j * ·) (cs.hx_prime_typed j α d h0)
  let T_row_base : Test (EM spec.base pf.M) cs.A_X :=
    ∑ i : Fin (S.k_tot + S.r), ∑ α : cs.A_idx, ∑ d : Fin cs.b_batch,
      Test.tap ⟨Cut.full cs.I₀, y_row i α d, hy i α d, 0⟩ (cs.d_α α + S.h_base i)
  let x_row (v : FinPlace (EM spec.base pf.M)) (i : Fin (S.k_tot + S.r)) (α : cs.A_idx) (d : Fin cs.b_batch)
      (w : cs.EnvX_ty) : 𝓞 (EM spec.base pf.M) :=
    ∑ j : Fin (S.k_tot + S.r), frameMFlag pf S.L_pkt A v i j * cs.x_prime j α d w
  let hx (v : FinPlace (EM spec.base pf.M)) : ∀ i α d, cs.A_X.Typed cs.I₀ (x_row v i α d) :=
    fun i α d _ _ h0 =>
      Finset.sum_congr rfl fun j _ => congrArg (frameMFlag pf S.L_pkt A v i j * ·) (cs.hx_prime_typed j α d h0)
  let T_row_flag (v : FinPlace (EM spec.base pf.M)) : Test (EM spec.base pf.M) cs.A_X :=
    ∑ i : Fin (S.k_tot + S.r), ∑ α : cs.A_idx, ∑ d : Fin cs.b_batch,
      Test.tap ⟨Cut.full cs.I₀, x_row v i α d, hx v i α d, 0⟩ (cs.d_α α + S.h_flag v i)
  let xz_row (v : FinPlace (EM spec.base pf.M)) (i : Fin (S.k_tot + S.r)) (α : cs.A_idx) (d : Fin cs.b_batch)
      (w : cs.EnvX_ty × cs.EnvZ_ty) : 𝓞 (EM spec.base pf.M) :=
    ∑ j : Fin (S.k_tot + S.r), frameMFlag pf S.L_pkt A v i j * (cs.x_prime j α d w.1 + cs.z_prime j α d w.2)
  let hxz (v : FinPlace (EM spec.base pf.M)) : ∀ i α d, (cs.A_X.prod cs.A_Z).Typed cs.I₀ (xz_row v i α d) :=
    fun i α d _ _ h0 =>
      Finset.sum_congr rfl fun j _ => congrArg (frameMFlag pf S.L_pkt A v i j * ·)
        (congrArg₂ (· + ·) (cs.hx_prime_typed j α d h0.1) (cs.hz_prime_typed j α d h0.2))
  let T_row_mixed (v : FinPlace (EM spec.base pf.M)) : Test (EM spec.base pf.M) (cs.A_X.prod cs.A_Z) :=
    ∑ i : Fin (S.k_tot + S.r), ∑ α : cs.A_idx, ∑ d : Fin cs.b_batch,
      Test.tap ⟨Cut.full cs.I₀, xz_row v i α d, hxz v i α d, 0⟩ (cs.d_α α + S.h_flag v i)
  let Y_mix (v : FinPlace (EM spec.base pf.M)) (l : Fin cs.L_star) : Test (EM spec.base pf.M) (cs.A_X.prod cs.A_Z) :=
    a_X.pull Env.local_fst + a_Z.pull Env.local_snd +
      (cs.T_base_X l.val).pull Env.local_fst + (cs.T_base_Z l.val).pull Env.local_snd + T_row_mixed v
  let cy_raw (v : FinPlace (EM spec.base pf.M)) (l : Fin cs.L_star) : ℝ :=
    (P.C.cost (Y_mix v l) - P.C.cost (a_X.pull Env.local_fst + a_Z.pull Env.local_snd)) / cs.denom
  let wy_raw (v : FinPlace (EM spec.base pf.M)) (l : Fin cs.L_star) : ℝ :=
    ((P.W v cs.κ₀).cost (Y_mix v l) - (P.W v cs.κ₀).cost (a_X.pull Env.local_fst + a_Z.pull Env.local_snd)) / cs.denom
  let ct_raw (l : Fin cs.L_star) : ℝ :=
    (P.C.cost (a_X + cs.T_base_X l.val + T_row_base) - P.C.cost a_X) / cs.denom
  let wt_raw (v : FinPlace (EM spec.base pf.M)) (l : Fin cs.L_star) : ℝ :=
    ((P.W v cs.κ₀).cost (a_X + cs.T_base_X l.val + T_row_flag v) - (P.W v cs.κ₀).cost a_X) / cs.denom
  let tz_raw (v : FinPlace (EM spec.base pf.M)) (l : Fin cs.L_star) : ℝ :=
    ((P.W v cs.κ₀).cost (a_Z + cs.T_base_Z l.val) - (P.W v cs.κ₀).cost a_Z) / cs.denom
  -- Exact saving identity on `S.V_0`: `trial_l` saving at `(v, l)` equals `ct_raw l - wt_raw v l`!
  have hbase_eq : T_row_base = T_diff + Y.taps0 :=
    frame_rowPure_eq_diff_add_taps0 S.fsp S.L_pkt A cs.I₀ cs.x_prime cs.hx_prime_typed cs.d_α S.t_h S.U
  have hflag_eq : ∀ v : FinPlace (EM spec.base pf.M),
      T_row_flag v = T_diff +
        Y.tapsFlag (fun blk => (frameBlocks S.fsp blk).flagMatrix v)
          (fun blk => (frameBlocks S.fsp blk).flagWeights v) := fun v =>
    frame_rowFlag_eq_diff_add_tapsFlag S.fsp S.L_pkt A cs.I₀ cs.x_prime cs.hx_prime_typed cs.d_α S.t_h S.U v
  have hcost_C : ∀ l : Fin cs.L_star,
      P.C.cost (T_base_trial l + Y.taps0) = P.C.cost (a_X + cs.T_base_X l.val + T_row_base) := fun l => by
    refine cold_cost_eq_of_read_eq P _ _ fun L => ?_
    have hgrp : cs.T_curr_marks_X.read L = T_grp.read L := by
      have h := read_sum_leafJointGroup_eq_T_curr_marks S.fsp cs.hb_pos cs.ta cs.hleaf_mass_eq
        cs.x_leaf cs.hx_leaf_typed cs.hκ₀_pos cs.hε_pos cs.hT_M_pos.le hdisj hstrict L
      dsimp only at h
      rwa [← cs.hT_curr_marks_X_eq] at h
    dsimp only [T_base_trial]
    rw [hbase_eq, cs.hT_base_X_eq l.val, cs.hT_marks_X_eq]
    simp only [Test.read_add, hgrp]
    ac_rfl
  have hcost_W : ∀ (v : FinPlace (EM spec.base pf.M)) (l : Fin cs.L_star),
      (P.W v cs.κ₀).cost (T_base_trial l +
          Y.tapsFlag (fun blk => (frameBlocks S.fsp blk).flagMatrix v)
            (fun blk => (frameBlocks S.fsp blk).flagWeights v)) =
        (P.W v cs.κ₀).cost (a_X + cs.T_base_X l.val + T_row_flag v) := fun v l => by
    refine warm_cost_eq_of_read_eq P cs.hκ₀_pos _ _ fun L => ?_
    have hgrp : cs.T_curr_marks_X.read L = T_grp.read L := by
      have h := read_sum_leafJointGroup_eq_T_curr_marks S.fsp cs.hb_pos cs.ta cs.hleaf_mass_eq
        cs.x_leaf cs.hx_leaf_typed cs.hκ₀_pos cs.hε_pos cs.hT_M_pos.le hdisj hstrict L
      dsimp only at h
      rwa [← cs.hT_curr_marks_X_eq] at h
    dsimp only [T_base_trial]
    rw [hflag_eq v, cs.hT_base_X_eq l.val, cs.hT_marks_X_eq]
    simp only [Test.read_add, hgrp]
    ac_rfl
  have hV0_term : ∀ (v : FinPlace (EM spec.base pf.M)) (l : Fin cs.L_star),
      (P.C.cost (T_base_trial l + Y.taps0) -
        (P.W v cs.κ₀).cost (T_base_trial l +
          Y.tapsFlag (fun blk => (frameBlocks S.fsp blk).flagMatrix v)
            (fun blk => (frameBlocks S.fsp blk).flagWeights v))) / cs.denom =
        (cy_raw v l - wy_raw v l) + (wy_raw v l - wt_raw v l - tz_raw v l) -
          (cy_raw v l - ct_raw l - tz_raw v l) := fun v l => by
    rw [hcost_C l, hcost_W v l]
    have haX_eq : (P.W v cs.κ₀).cost a_X = P.C.cost a_X := P.taps v cs.hκ₀_pos ha_X_taps
    dsimp only [cy_raw, wy_raw, ct_raw, wt_raw, tz_raw]
    rw [haX_eq]
    ring
  -- Assemble the `Calibrated` quantities
  let e : ℝ := (Fintype.card pf.F_data.G : ℝ)
  let mass : ℝ := ∑ j : pf.pres.ιP, pf.X.R_pkt j
  let logP : ℝ := 𝔼 l : Fin cs.L_star, Real.log (cs.P_mod l.val : ℝ)
  let leaf : ℝ := ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
    C_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l
  let old : ℝ := ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
    R_slot pf.F_data (pf.pres.d_leaf j l) *
      (𝔼 α : cs.A_idx, cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l)) /
      (pf.pres.D.leafShare l * e)
  let pivot : ℝ := (∑ v ∈ S.V_0, v.place.weight) *
    (∑ blk : Fin (frameNumBlocks pf), S.t_h blk * pf.X.price (pf.mfr.blockEquiv blk))
  let oldSaving : ℝ := ∑ v ∈ V_1, v.place.weight * 𝔼 l : Fin cs.L_star,
    (P.C.cost (T_base_trial l + Y.taps0) -
      (P.W v cs.κ₀).cost (T_base_trial l +
        Y.tapsFlag (fun blk => (frameBlocks S.fsp blk).flagMatrix v)
          (fun blk => (frameBlocks S.fsp blk).flagWeights v))) / cs.denom
  let prior : ℝ := ∑ v ∈ S.V_0, v.place.weight * 𝔼 l : Fin cs.L_star, (cy_raw v l - wy_raw v l)
  let exchange : ℝ := ∑ v ∈ S.V_0, v.place.weight * 𝔼 l : Fin cs.L_star, (wy_raw v l - wt_raw v l - tz_raw v l)
  let cold : ℝ := ∑ v ∈ S.V_0, v.place.weight * 𝔼 l : Fin cs.L_star, (cy_raw v l - ct_raw l - tz_raw v l)
  -- Verify `split`, `price_le`, `fee_le`, `old_le`, `prior_le`, `exchange_le`, `cold_le`
  have hsplit : trial.saving = oldSaving + (prior + exchange - cold) := by
    have hsav : trial.saving =
        ∑ v ∈ S_places, v.place.weight * 𝔼 l : Fin cs.L_star,
          (P.C.cost (T_base_trial l + Y.taps0) -
            (P.W v cs.κ₀).cost (T_base_trial l +
              Y.tapsFlag (fun blk => (frameBlocks S.fsp blk).flagMatrix v)
                (fun blk => (frameBlocks S.fsp blk).flagWeights v))) / cs.denom := by
      change (∑ l : Fin cs.L_star, w_avg l *
          ∑ v ∈ S_places, v.place.weight *
            (P.C.cost (T_base_trial l + Y.taps0) -
              (P.W v cs.κ₀).cost (T_base_trial l +
                Y.tapsFlag (fun blk => (frameBlocks S.fsp blk).flagMatrix v)
                  (fun blk => (frameBlocks S.fsp blk).flagWeights v)))) = _
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hcomm : (∑ l : Fin cs.L_star, w_avg l * (v.place.weight *
          (P.C.cost (T_base_trial l + Y.taps0) -
            (P.W v cs.κ₀).cost (T_base_trial l +
              Y.tapsFlag (fun blk => (frameBlocks S.fsp blk).flagMatrix v)
                (fun blk => (frameBlocks S.fsp blk).flagWeights v))))) =
          v.place.weight * ∑ l : Fin cs.L_star, w_avg l *
            (P.C.cost (T_base_trial l + Y.taps0) -
              (P.W v cs.κ₀).cost (T_base_trial l +
                Y.tapsFlag (fun blk => (frameBlocks S.fsp blk).flagMatrix v)
                  (fun blk => (frameBlocks S.fsp blk).flagWeights v))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      rw [hcomm, havg_eq]
    rw [hsav, Finset.sum_union (oldBandPlaces_disjoint_V0 S cs hS0_lt)]
    have hV0_split :
        (∑ v ∈ S.V_0, v.place.weight * 𝔼 l : Fin cs.L_star,
          (P.C.cost (T_base_trial l + Y.taps0) -
            (P.W v cs.κ₀).cost (T_base_trial l +
              Y.tapsFlag (fun blk => (frameBlocks S.fsp blk).flagMatrix v)
                (fun blk => (frameBlocks S.fsp blk).flagWeights v))) / cs.denom) =
        prior + exchange - cold := by
      have hsub : ∀ v ∈ S.V_0,
          v.place.weight * 𝔼 l : Fin cs.L_star,
            (P.C.cost (T_base_trial l + Y.taps0) -
              (P.W v cs.κ₀).cost (T_base_trial l +
                Y.tapsFlag (fun blk => (frameBlocks S.fsp blk).flagMatrix v)
                  (fun blk => (frameBlocks S.fsp blk).flagWeights v))) / cs.denom =
          v.place.weight * (𝔼 l : Fin cs.L_star, (cy_raw v l - wy_raw v l)) +
          v.place.weight * (𝔼 l : Fin cs.L_star, (wy_raw v l - wt_raw v l - tz_raw v l)) -
          v.place.weight * (𝔼 l : Fin cs.L_star, (cy_raw v l - ct_raw l - tz_raw v l)) := fun v _ => by
        rw [Finset.expect_congr rfl (fun l _ => hV0_term v l)]
        rw [Finset.expect_sub_distrib
            (f := fun l : Fin cs.L_star => (cy_raw v l - wy_raw v l) + (wy_raw v l - wt_raw v l - tz_raw v l))
            (g := fun l : Fin cs.L_star => cy_raw v l - ct_raw l - tz_raw v l),
          Finset.expect_add_distrib
            (f := fun l : Fin cs.L_star => cy_raw v l - wy_raw v l)
            (g := fun l : Fin cs.L_star => wy_raw v l - wt_raw v l - tz_raw v l)]
        ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hV0_split, add_comm]
  have hprice_le : trial.price ≤ -(cs.W_bar - logP) * mass +
      (∑ h, pf.X.delta h * (pf.X.price h - e * pf.frame.blockVolume a A h)) + err_bound := by
    have hp : trial.price = 𝔼 l : Fin cs.L_star,
        (P.C.cost (T_base_trial l + Y.tapsShift (fun blk => (frameBlocks S.fsp blk).delta)) -
          P.C.cost (T_base_trial l + Y.taps0)) / cs.denom := havg_eq _
    rw [hp]
    have hpr := calibrated_price_le S cs a_X ha_X_1 hdisj hstrict
    dsimp only at hpr
    linarith [hpr, herr_price]
  have hfee_le : trial.fee ≤ cs.W_bar * mass + (∑ i, pf.X.leafEnergySum i) + leaf + old + err_bound := by
    have hf : trial.fee = 𝔼 l : Fin cs.L_star, archCost l / cs.denom := havg_eq archCost
    rw [hf]
    have hle := Finset.expect_le_expect (s := Finset.univ) fun l _ => harch_le l
    rwa [Finset.expect_const Finset.univ_nonempty] at hle
  have hold_le : old - err_bound ≤ oldSaving := by
    have ho := calibrated_old_le S hG_ge1 hδ_pos.le cs a_X ha_X_taps ha_X_close hdisj hstrict
      hA_ge2 hS0_lt hdiscr_lt hs_le1
    dsimp only at ho
    linarith [ho, herr_old]
  have hprior_le : leaf + mass * logP - err_bound ≤ prior := by
    have hpr := calibrated_prior_le S hG_ge1 hδ_pos.le cs a_X ha_X_taps ha_X_close
      a_Z ha_Z_taps ha_Z_close hsM_le_sP hsP_le1 hstab_leaf hstab_pkt
    dsimp only at hpr
    linarith [hpr, herr_prior]
  have hexchange_le : pivot + pf.X.volume -
      (pf.X.D_mult_int - ∑ i, pf.X.R_pkt i * SymTransferInputs.FiniteFrame.meanLogScale a i) -
      (∑ i, pf.X.C_pkt i) - err_bound ≤ exchange := by
    have hex := calibrated_exchange_le S cs a_X ha_X_1 a_Z ha_Z_1 hstab_tri
    dsimp only at hex
    linarith [hex, herr_exchange]
  have hcold_le : cold ≤ e * pf.frame.flagCharge a A + pivot + err_bound := by
    have hcd := calibrated_cold_raw_le S hMG cs a_X ha_X_1 a_Z ha_Z_1
    dsimp only at hcd
    linarith [hcd, herr_cold]
  exact ⟨{
    trial := trial
    width := cs.W_bar
    mass := mass
    logP := logP
    leaf := leaf
    old := old
    pivot := pivot
    oldSaving := oldSaving
    prior := prior
    exchange := exchange
    cold := cold
    split := hsplit
    price_le := hprice_le
    fee_le := hfee_le
    old_le := hold_le
    prior_le := hprior_le
    exchange_le := hexchange_le
    cold_le := hcold_le
  }⟩

end AssemblyCore

/-! ## Section 2 · Large-`G` Asymptotic Bounds & `exists_params_for_calibrated` -/

section LargeGAsymptotics

private lemma tendsto_exp_neg_log_sq :
    Tendsto (fun G : ℝ => Real.exp (-((Real.log G) ^ 2))) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  refine Filter.tendsto_neg_atTop_atBot.comp ?_
  refine Filter.tendsto_atTop_mono' atTop ?_ Real.tendsto_log_atTop
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with G hG
  have h1 : (1 : ℝ) ≤ Real.log G := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log G := Real.log_le_log (Real.exp_pos 1) hG
  nlinarith

/-- Elementary upper bound: for any `c > 0` and `η > 0`, eventually `G ^ 10 * exp (-c * √(G / 2)) ≤ η`. -/
private lemma exists_pow10_exp_neg_sqrt_le {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∃ G₀ : ℝ, 1 ≤ G₀ ∧ ∀ G : ℝ, G₀ ≤ G →
      G ^ 10 * Real.exp (-c * Real.sqrt (G / 2)) ≤ η := by
  -- For `t = c * √(G / 2) > 0`, `exp t ≥ t ^ 21 / 21!`, so `G ^ 10 * exp (-t) ≤ 2^10 * 21! / (c^20 * t)`.
  let C : ℝ := (2 : ℝ) ^ 10 * (Nat.factorial 21 : ℝ) / c ^ 20
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  let G₀ : ℝ := max 1 (2 * ((C / (c * η)) ^ 2 + 1))
  refine ⟨G₀, le_max_left _ _, fun G hG => ?_⟩
  have hG_ge1 : 1 ≤ G := (le_max_left _ _).trans hG
  have hG_gt : 2 * ((C / (c * η)) ^ 2 + 1) ≤ G := (le_max_right _ _).trans hG
  let t : ℝ := c * Real.sqrt (G / 2)
  have hG2_pos : 0 < G / 2 := by linarith
  have ht_pos : 0 < t := mul_pos hc (Real.sqrt_pos.mpr hG2_pos)
  have ht_gt : C / η ≤ t := by
    have hsq_ge : (C / (c * η)) ^ 2 ≤ G / 2 := by linarith
    have hrt : C / (c * η) ≤ Real.sqrt (G / 2) := by
      have h1 := Real.sqrt_le_sqrt hsq_ge
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hmul := mul_le_mul_of_nonneg_left hrt hc.le
    have heq : c * (C / (c * η)) = C / η := by field_simp [hc.ne', hη.ne']
    linarith
  have hexp_ge : t ^ 21 / (Nat.factorial 21 : ℝ) ≤ Real.exp t :=
    Real.pow_div_factorial_le_exp t ht_pos.le 21
  have hG_eq : G = 2 * (t / c) ^ 2 := by
    dsimp only [t]
    have hsq : (c * Real.sqrt (G / 2) / c) ^ 2 = G / 2 := by
      rw [mul_div_cancel_left₀ _ hc.ne', Real.sq_sqrt hG2_pos.le]
    rw [hsq]; ring
  have hG10 : G ^ 10 = (2 : ℝ) ^ 10 / c ^ 20 * t ^ 20 := by
    rw [hG_eq]; ring
  rw [hG10, show -c * Real.sqrt (G / 2) = -t by dsimp only [t]; ring, Real.exp_neg]
  have hinv : (Real.exp t)⁻¹ ≤ (Nat.factorial 21 : ℝ) / t ^ 21 := by
    rw [inv_le_comm₀ (Real.exp_pos t) (by positivity)]
    simpa [div_eq_mul_inv] using hexp_ge
  have hstep : (2 : ℝ) ^ 10 / c ^ 20 * t ^ 20 * (Real.exp t)⁻¹ ≤ C / t := by
    calc (2 : ℝ) ^ 10 / c ^ 20 * t ^ 20 * (Real.exp t)⁻¹
        ≤ (2 : ℝ) ^ 10 / c ^ 20 * t ^ 20 * ((Nat.factorial 21 : ℝ) / t ^ 21) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = C / t := by
          dsimp only [C]
          have ht21 : t ^ 21 = t ^ 20 * t := by ring
          rw [ht21]
          field_simp [hc.ne', ht_pos.ne']
  have hCt : C / t ≤ η := by
    rw [div_le_iff₀ ht_pos]
    have h1 := (div_le_iff₀ hη).mp ht_gt
    linarith
  exact hstep.trans hCt

private lemma valDomainOC_natCast_nonneg {E : Type} [Field E] [NumberField E]
    (v : FinPlace E) {P : ℕ} (hP : P ≠ 0) :
    0 ≤ (valDomainOC v.resPrime).val (P : OC v.resPrime) := by
  rw [valDomainOC_natCast_eq_neg_log_abv v hP]
  have hle1 : v.abv (P : E) ≤ 1 := by
    have h := v.abv_le_one (P : 𝓞 E)
    simpa using h
  have hpos : 0 < v.abv (P : E) := v.abv.pos (Nat.cast_ne_zero.mpr hP)
  linarith [Real.log_nonpos hpos.le hle1]

/-- For `v ∈ S.V_0` and `l : Fin cs.L_star`, bounds `(valDomainOC v.resPrime).val (cs.P_mod l.val)`
linearly in `G ^ 50 + 1` with a `G`-independent constant. -/
private lemma valDomainOC_P_mod_le {spec : TwoBandSpec} {pf : PresentedFrame spec}
    {a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)}
    {A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M))}
    (S : FrameGraphSetup pf a A) {slack G : ℝ}
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    {v : FinPlace (EM spec.base pf.M)} (hv : v ∈ S.V_0) (l : Fin cs.L_star) :
    (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) ≤
      (G ^ 50 + 1) * Real.log ((∏ p ∈ S.S_0, p.val : ℕ) : ℝ) / v.place.weight := by
  have hsum := sum_placeWeight_valDomainOC_nat_eq_log S.S_0 S.V_0 rfl (cs.hP_mod_pos l.val).ne' (cs.hP_mod_supp l.val)
  have hsingle : v.place.weight * (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) ≤
      Real.log (cs.P_mod l.val : ℝ) := by
    rw [← hsum]
    exact Finset.single_le_sum
      (f := fun w : FinPlace (EM spec.base pf.M) => w.place.weight * (valDomainOC w.resPrime).val (cs.P_mod l.val : OC w.resPrime))
      (fun w _ => mul_nonneg w.place.weight_pos.le (valDomainOC_natCast_nonneg w (cs.hP_mod_pos l.val).ne')) hv
  have hprod_pos : 0 < ∏ p ∈ S.S_0, p.val := Finset.prod_pos fun p _ => p.property.pos
  have hlog_eq : Real.log (cs.P_mod l.val : ℝ) =
      ((l.val + 1 : ℕ) : ℝ) * Real.log ((∏ p ∈ S.S_0, p.val : ℕ) : ℝ) := by
    rw [cs.hP_mod_eq l.val, Nat.cast_pow, Real.log_pow]
  have hlog_nn : 0 ≤ Real.log ((∏ p ∈ S.S_0, p.val : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hprod_pos)
  have hl_le : ((l.val + 1 : ℕ) : ℝ) ≤ G ^ 50 + 1 := by
    have h1 : (l.val : ℝ) ≤ (cs.L_star : ℝ) := by exact_mod_cast l.isLt.le
    push_cast; linarith [cs.hL_star_le]
  have hlog_le : Real.log (cs.P_mod l.val : ℝ) ≤
      (G ^ 50 + 1) * Real.log ((∏ p ∈ S.S_0, p.val : ℕ) : ℝ) := by
    rw [hlog_eq]
    exact mul_le_mul_of_nonneg_right hl_le hlog_nn
  rw [le_div_iff₀ v.place.weight_pos]
  linarith

variable {spec : TwoBandSpec} {pf : PresentedFrame spec}
  {a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)}
  {A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M))}

private lemma exists_stab_thresholds (S : FrameGraphSetup pf a A) :
    ∃ G_stab : ℝ, 2 ≤ G_stab ∧
      ∀ {slack G : ℝ}, G_stab ≤ G →
        ∀ (cs : CalibratedSystem (EM spec.base pf.M)
            S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G),
          (∀ v ∈ S.V_0, ∀ (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) (m : Fin (S.K_p v)),
            @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
              (reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.dLeafNat i g j l) m).slot
              (fun a => ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.dLeafNat i g j l) m).order a : ℝ)) <
            ((S.D_k v m).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l)).lo *
              ((3 : ℝ) ^ (dyadicGateTree pf.pres.D).height * G ^ 60)) ∧
          (∀ v ∈ S.V_0, ∀ (l : Fin cs.L_star) (j : pf.pres.ιP) (m : Fin (S.K_p v)),
            @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
              (reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).slot
              (fun a => ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).order a : ℝ)) +
            (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) *
              ∑ a : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
                ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).order a : ℝ) *
                  ((v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).slot a).1)⁻¹ <
            (S.D_k v m).lo * G ^ 60) ∧
          (∀ v ∈ S.V_0, ∀ (l : Fin cs.L_star) (α : cs.A_idx) (m : Fin (S.K_p v)),
            (∑ i : Fin (Fintype.card pf.pres.ιP),
              @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
                (framePortalReqI S.fsp v (S.pieceAt v) m i).slot
                (fun a => ((framePortalReqI S.fsp v (S.pieceAt v) m i).order a : ℝ))) +
            (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) *
              (∑ i : Fin (Fintype.card pf.pres.ιP),
                ∑ a : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
                  ((framePortalReqI S.fsp v (S.pieceAt v) m i).order a : ℝ) *
                    ((v.resPrime.val : ℝ) ^ ((framePortalReqI S.fsp v (S.pieceAt v) m i).slot a).1)⁻¹) <
            (S.D_k v m).lo * ((cs.T_P - cs.d_α α) - S.U)) := by
  let C_S0_log : ℝ := Real.log ((∏ p ∈ S.S_0, p.val : ℕ) : ℝ)
  have hC_S0_log_nn : 0 ≤ C_S0_log :=
    Real.log_nonneg (by exact_mod_cast Finset.prod_pos fun p (_ : p ∈ S.S_0) => p.property.pos)
  -- Leaf stability threshold
  have hleaf_ex : ∃ G_leaf : ℝ, 1 ≤ G_leaf ∧
      ∀ v ∈ S.V_0, ∀ (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) (m : Fin (S.K_p v)),
        (|@pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
            (reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.dLeafNat i g j l) m).slot
            (fun a => ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.dLeafNat i g j l) m).order a : ℝ))| + 1) /
          (((S.D_k v m).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l)).lo *
            (3 : ℝ) ^ (dyadicGateTree pf.pres.D).height) ≤ G_leaf := by
    let f (v : FinPlace (EM spec.base pf.M)) (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) (m : Fin (S.K_p v)) : ℝ :=
      (|@pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
          (reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.dLeafNat i g j l) m).slot
          (fun a => ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.dLeafNat i g j l) m).order a : ℝ))| + 1) /
        (((S.D_k v m).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l)).lo *
          (3 : ℝ) ^ (dyadicGateTree pf.pres.D).height)
    have hf_nn : ∀ v j l m, 0 ≤ f v j l m := fun v j l m =>
      div_nonneg (by positivity)
        (mul_pos ((S.D_k v m).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l)).pos (by positivity)).le
    let g (v : FinPlace (EM spec.base pf.M)) : ℝ :=
      ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves, ∑ m : Fin (S.K_p v), f v j l m
    have hg_nn : ∀ v, 0 ≤ g v := fun v => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => hf_nn v j l m
    refine ⟨max 1 (∑ w ∈ S.V_0, g w), le_max_left _ _, fun v hv j l m => ?_⟩
    have h1 : f v j l m ≤ ∑ m' : Fin (S.K_p v), f v j l m' :=
      Finset.single_le_sum (f := f v j l) (fun m' _ => hf_nn v j l m') (Finset.mem_univ m)
    have h2 : (∑ m' : Fin (S.K_p v), f v j l m') ≤
        ∑ l' : Fin pf.pres.D.numLeaves, ∑ m' : Fin (S.K_p v), f v j l' m' :=
      Finset.single_le_sum (f := fun l' => ∑ m' : Fin (S.K_p v), f v j l' m')
        (fun l' _ => Finset.sum_nonneg fun m' _ => hf_nn v j l' m') (Finset.mem_univ l)
    have h3 : (∑ l' : Fin pf.pres.D.numLeaves, ∑ m' : Fin (S.K_p v), f v j l' m') ≤ g v :=
      Finset.single_le_sum (f := fun j' => ∑ l' : Fin pf.pres.D.numLeaves, ∑ m' : Fin (S.K_p v), f v j' l' m')
        (fun j' _ => Finset.sum_nonneg fun l' _ => Finset.sum_nonneg fun m' _ => hf_nn v j' l' m') (Finset.mem_univ j)
    have h4 : g v ≤ ∑ w ∈ S.V_0, g w := Finset.single_le_sum (f := g) (fun w _ => hg_nn w) hv
    exact h1.trans (h2.trans (h3.trans (h4.trans (le_max_right _ _))))
  -- Packet stability threshold
  have hpkt_ex : ∃ G_pkt : ℝ, 1 ≤ G_pkt ∧
      ∀ v ∈ S.V_0, ∀ (j : pf.pres.ιP) (m : Fin (S.K_p v)),
        ((|@pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
            (reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).slot
            (fun a => ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).order a : ℝ))| + 1) +
          (2 * C_S0_log / v.place.weight) *
            (∑ a : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
              ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).order a : ℝ) *
                ((v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).slot a).1)⁻¹)) /
          (S.D_k v m).lo ≤ G_pkt := by
    let f (v : FinPlace (EM spec.base pf.M)) (j : pf.pres.ιP) (m : Fin (S.K_p v)) : ℝ :=
      ((|@pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
          (reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).slot
          (fun a => ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).order a : ℝ))| + 1) +
        (2 * C_S0_log / v.place.weight) *
          (∑ a : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
            ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).order a : ℝ) *
              ((v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).slot a).1)⁻¹)) /
        (S.D_k v m).lo
    have hf_nn : ∀ v j m, 0 ≤ f v j m := fun v j m =>
      div_nonneg (add_nonneg (by positivity)
        (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hC_S0_log_nn) v.place.weight_pos.le)
          (Finset.sum_nonneg fun _ _ => by positivity))) (S.D_k v m).pos.le
    let g (v : FinPlace (EM spec.base pf.M)) : ℝ := ∑ j : pf.pres.ιP, ∑ m : Fin (S.K_p v), f v j m
    have hg_nn : ∀ v, 0 ≤ g v := fun v => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun m _ => hf_nn v j m
    refine ⟨max 1 (∑ w ∈ S.V_0, g w), le_max_left _ _, fun v hv j m => ?_⟩
    have h1 : f v j m ≤ ∑ m' : Fin (S.K_p v), f v j m' :=
      Finset.single_le_sum (f := f v j) (fun m' _ => hf_nn v j m') (Finset.mem_univ m)
    have h2 : (∑ m' : Fin (S.K_p v), f v j m') ≤ g v :=
      Finset.single_le_sum (f := fun j' => ∑ m' : Fin (S.K_p v), f v j' m')
        (fun j' _ => Finset.sum_nonneg fun m' _ => hf_nn v j' m') (Finset.mem_univ j)
    have h3 : g v ≤ ∑ w ∈ S.V_0, g w := Finset.single_le_sum (f := g) (fun w _ => hg_nn w) hv
    exact h1.trans (h2.trans (h3.trans (le_max_right _ _)))
  -- Triportal stability threshold
  have htri_ex : ∃ G_tri : ℝ, max 2 (4 * S.U + 4) ≤ G_tri ∧
      ∀ v ∈ S.V_0, ∀ (m : Fin (S.K_p v)),
        2 * ((|∑ i : Fin (Fintype.card pf.pres.ιP),
            @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
              (framePortalReqI S.fsp v (S.pieceAt v) m i).slot
              (fun a => ((framePortalReqI S.fsp v (S.pieceAt v) m i).order a : ℝ))| + 1) +
          (2 * C_S0_log / v.place.weight) *
            (∑ i : Fin (Fintype.card pf.pres.ιP),
              ∑ a : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
                ((framePortalReqI S.fsp v (S.pieceAt v) m i).order a : ℝ) *
                  ((v.resPrime.val : ℝ) ^ ((framePortalReqI S.fsp v (S.pieceAt v) m i).slot a).1)⁻¹)) /
          (S.D_k v m).lo ≤ G_tri := by
    let f (v : FinPlace (EM spec.base pf.M)) (m : Fin (S.K_p v)) : ℝ :=
      2 * ((|∑ i : Fin (Fintype.card pf.pres.ιP),
          @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
            (framePortalReqI S.fsp v (S.pieceAt v) m i).slot
            (fun a => ((framePortalReqI S.fsp v (S.pieceAt v) m i).order a : ℝ))| + 1) +
        (2 * C_S0_log / v.place.weight) *
          (∑ i : Fin (Fintype.card pf.pres.ιP),
            ∑ a : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
              ((framePortalReqI S.fsp v (S.pieceAt v) m i).order a : ℝ) *
                ((v.resPrime.val : ℝ) ^ ((framePortalReqI S.fsp v (S.pieceAt v) m i).slot a).1)⁻¹)) /
        (S.D_k v m).lo
    have hf_nn : ∀ v m, 0 ≤ f v m := fun v m =>
      div_nonneg (mul_nonneg (by norm_num) (add_nonneg (by positivity)
        (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hC_S0_log_nn) v.place.weight_pos.le)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)))) (S.D_k v m).pos.le
    let g (v : FinPlace (EM spec.base pf.M)) : ℝ := ∑ m : Fin (S.K_p v), f v m
    have hg_nn : ∀ v, 0 ≤ g v := fun v => Finset.sum_nonneg fun m _ => hf_nn v m
    refine ⟨max (max 2 (4 * S.U + 4)) (∑ w ∈ S.V_0, g w), le_max_left _ _, fun v hv m => ?_⟩
    have h1 : f v m ≤ g v := Finset.single_le_sum (f := f v) (fun m' _ => hf_nn v m') (Finset.mem_univ m)
    have h2 : g v ≤ ∑ w ∈ S.V_0, g w := Finset.single_le_sum (f := g) (fun w _ => hg_nn w) hv
    exact h1.trans (h2.trans (le_max_right _ _))
  obtain ⟨G_leaf, _, hG_leaf⟩ := hleaf_ex
  obtain ⟨G_pkt, _, hG_pkt⟩ := hpkt_ex
  obtain ⟨G_tri, hG_tri_lo, hG_tri⟩ := htri_ex
  let G_stab : ℝ := max G_leaf (max G_pkt G_tri)
  have hG_stab_ge2 : 2 ≤ G_stab :=
    (le_max_left _ _).trans (hG_tri_lo.trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨G_stab, hG_stab_ge2, fun {slack G} hG cs => ?_⟩
  have hG_ge2 : 2 ≤ G := hG_stab_ge2.trans hG
  have hG_ge1 : 1 ≤ G := by linarith
  have hG_leaf' : G_leaf ≤ G := (le_max_left _ _).trans hG
  have hG_pkt' : G_pkt ≤ G := ((le_max_left _ _).trans (le_max_right _ _)).trans hG
  have hG_tri' : G_tri ≤ G := ((le_max_right _ _).trans (le_max_right _ _)).trans hG
  have hG60_ge_G : G ≤ G ^ 60 := by
    calc G = G ^ 1 := (pow_one G).symm
      _ ≤ G ^ 60 := pow_le_pow_right₀ hG_ge1 (by norm_num)
  have hG50_add1 : G ^ 50 + 1 ≤ 2 * G ^ 50 := by
    have : (1 : ℝ) ≤ G ^ 50 := one_le_pow₀ hG_ge1; linarith
  have hG50_mul_G : G * G ^ 50 ≤ G ^ 60 := by
    calc G * G ^ 50 = G ^ 51 := by ring
      _ ≤ G ^ 60 := pow_le_pow_right₀ hG_ge1 (by norm_num)
  have hG51_200 : G * G ^ 50 ≤ G ^ 200 := by
    calc G * G ^ 50 = G ^ 51 := by ring
      _ ≤ G ^ 200 := pow_le_pow_right₀ hG_ge1 (by norm_num)
  refine ⟨fun v hv j l m => ?_, fun v hv l j m => ?_, fun v hv l α m => ?_⟩
  · have hden_pos : 0 < ((S.D_k v m).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l)).lo *
        (3 : ℝ) ^ (dyadicGateTree pf.pres.D).height :=
      mul_pos ((S.D_k v m).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l)).pos (by positivity)
    have hmul := (div_le_iff₀ hden_pos).mp ((hG_leaf v hv j l m).trans (hG_leaf'.trans hG60_ge_G))
    have hab := le_abs_self (@pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
      (reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.dLeafNat i g j l) m).slot
      (fun a => ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.dLeafNat i g j l) m).order a : ℝ)))
    linarith
  · have hlo_pos : 0 < (S.D_k v m).lo := (S.D_k v m).pos
    let S_ord : ℝ := ∑ a : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
      ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).order a : ℝ) *
        ((v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).slot a).1)⁻¹
    have hS_ord_nn : 0 ≤ S_ord := Finset.sum_nonneg fun _ _ => by positivity
    have hval_le : (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) ≤
        (2 * C_S0_log / v.place.weight) * G ^ 50 := by
      calc (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime)
          ≤ (G ^ 50 + 1) * C_S0_log / v.place.weight := valDomainOC_P_mod_le S cs hv l
        _ ≤ (2 * G ^ 50) * C_S0_log / v.place.weight :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hG50_add1 hC_S0_log_nn) v.place.weight_pos.le
        _ = (2 * C_S0_log / v.place.weight) * G ^ 50 := by ring
    let A_p : ℝ := |@pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
        (reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).slot
        (fun a => ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).order a : ℝ))| + 1
    have hA_p_pos : 0 < A_p := by dsimp only [A_p]; positivity
    have hmul : A_p + (2 * C_S0_log / v.place.weight) * S_ord ≤ G * (S.D_k v m).lo :=
      (div_le_iff₀ hlo_pos).mp ((hG_pkt v hv j m).trans hG_pkt')
    have h1 : A_p + (2 * C_S0_log / v.place.weight) * G ^ 50 * S_ord ≤
        (A_p + (2 * C_S0_log / v.place.weight) * S_ord) * G ^ 50 := by
      have hge1 : (1 : ℝ) ≤ G ^ 50 := one_le_pow₀ hG_ge1
      nlinarith
    have h2 : (A_p + (2 * C_S0_log / v.place.weight) * S_ord) * G ^ 50 ≤ (S.D_k v m).lo * G ^ 60 := by
      calc (A_p + (2 * C_S0_log / v.place.weight) * S_ord) * G ^ 50
          ≤ (G * (S.D_k v m).lo) * G ^ 50 := mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = (S.D_k v m).lo * (G * G ^ 50) := by ring
        _ ≤ (S.D_k v m).lo * G ^ 60 := mul_le_mul_of_nonneg_left hG50_mul_G hlo_pos.le
    have hab := le_abs_self (@pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
      (reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).slot
      (fun a => ((reqOfProfile (pf := pf) v (S.pieceAt v) (fun i g => S.fsp.qPktNat i g j) m).order a : ℝ)))
    have hvm := mul_le_mul_of_nonneg_right hval_le hS_ord_nn
    dsimp only [A_p] at h1 h2
    linarith
  · have hlo_pos : 0 < (S.D_k v m).lo := (S.D_k v m).pos
    have hTP_sub : (1 / 2 : ℝ) * G ^ 200 ≤ (cs.T_P - cs.d_α α) - S.U := by
      rw [cs.hT_P_eq]
      have hU_le : 4 * S.U + 4 ≤ G := ((le_max_right _ _).trans hG_tri_lo).trans hG_tri'
      have hG10 : G ^ 10 ≤ (1 / 4 : ℝ) * G ^ 200 := by
        have h1 : (4 : ℝ) ≤ G ^ 190 := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ G ^ 2 := pow_le_pow_left₀ (by norm_num) hG_ge2 2
            _ ≤ G ^ 190 := pow_le_pow_right₀ hG_ge1 (by norm_num)
        have h2 : 4 * G ^ 10 ≤ G ^ 190 * G ^ 10 := mul_le_mul_of_nonneg_right h1 (by positivity)
        have h3 : G ^ 190 * G ^ 10 = G ^ 200 := by ring
        linarith
      have hSU : S.U ≤ (1 / 4 : ℝ) * G ^ 200 := by
        have h1 : G ≤ G ^ 200 := by
          calc G = G ^ 1 := (pow_one G).symm
            _ ≤ G ^ 200 := pow_le_pow_right₀ hG_ge1 (by norm_num)
        linarith
      linarith [cs.hd_α_upper α]
    let S_ord : ℝ := ∑ i : Fin (Fintype.card pf.pres.ιP),
      ∑ a : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
        ((framePortalReqI S.fsp v (S.pieceAt v) m i).order a : ℝ) *
          ((v.resPrime.val : ℝ) ^ ((framePortalReqI S.fsp v (S.pieceAt v) m i).slot a).1)⁻¹
    have hS_ord_nn : 0 ≤ S_ord := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hval_le : (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime) ≤
        (2 * C_S0_log / v.place.weight) * G ^ 50 := by
      calc (valDomainOC v.resPrime).val (cs.P_mod l.val : OC v.resPrime)
          ≤ (G ^ 50 + 1) * C_S0_log / v.place.weight := valDomainOC_P_mod_le S cs hv l
        _ ≤ (2 * G ^ 50) * C_S0_log / v.place.weight :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hG50_add1 hC_S0_log_nn) v.place.weight_pos.le
        _ = (2 * C_S0_log / v.place.weight) * G ^ 50 := by ring
    let A_t : ℝ := |∑ i : Fin (Fintype.card pf.pres.ιP),
        @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
          (framePortalReqI S.fsp v (S.pieceAt v) m i).slot
          (fun a => ((framePortalReqI S.fsp v (S.pieceAt v) m i).order a : ℝ))| + 1
    have hA_t_pos : 0 < A_t := by dsimp only [A_t]; positivity
    have hmul : 2 * (A_t + (2 * C_S0_log / v.place.weight) * S_ord) ≤ G * (S.D_k v m).lo :=
      (div_le_iff₀ hlo_pos).mp ((hG_tri v hv m).trans hG_tri')
    have h1 : A_t + (2 * C_S0_log / v.place.weight) * G ^ 50 * S_ord ≤
        (A_t + (2 * C_S0_log / v.place.weight) * S_ord) * G ^ 50 := by
      have hge1 : (1 : ℝ) ≤ G ^ 50 := one_le_pow₀ hG_ge1
      nlinarith
    have h2 : (A_t + (2 * C_S0_log / v.place.weight) * S_ord) * G ^ 50 ≤
        (S.D_k v m).lo * ((1 / 2 : ℝ) * G ^ 200) := by
      have hhalf : A_t + (2 * C_S0_log / v.place.weight) * S_ord ≤ (1 / 2 : ℝ) * (G * (S.D_k v m).lo) := by linarith
      calc (A_t + (2 * C_S0_log / v.place.weight) * S_ord) * G ^ 50
          ≤ ((1 / 2 : ℝ) * (G * (S.D_k v m).lo)) * G ^ 50 := mul_le_mul_of_nonneg_right hhalf (by positivity)
        _ = (S.D_k v m).lo * ((1 / 2 : ℝ) * (G * G ^ 50)) := by ring
        _ ≤ (S.D_k v m).lo * ((1 / 2 : ℝ) * G ^ 200) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG51_200 (by norm_num)) hlo_pos.le
    have hab := le_abs_self (∑ i : Fin (Fintype.card pf.pres.ιP),
      @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
        (framePortalReqI S.fsp v (S.pieceAt v) m i).slot
        (fun a => ((framePortalReqI S.fsp v (S.pieceAt v) m i).order a : ℝ)))
    have hvm := mul_le_mul_of_nonneg_right hval_le hS_ord_nn
    have h3 : (S.D_k v m).lo * ((1 / 2 : ℝ) * G ^ 200) ≤ (S.D_k v m).lo * ((cs.T_P - cs.d_α α) - S.U) :=
      mul_le_mul_of_nonneg_left hTP_sub hlo_pos.le
    dsimp only [A_t] at h1 h2
    linarith

set_option maxHeartbeats 800000 in
/-- **Master Large-`G` Calibration Theorem (`exists_params_for_calibrated`):**
for any `S : FrameGraphSetup pf a A` and any target tolerance `ε_tgt > 0`, there exist
`slack > 0`, `ε_err > 0`, and `G₀ ≥ 1` such that EVERY `CalibratedSystem` at scale `G ≥ G₀`
with `cs.err ≤ ε_err` produces `Nonempty (Calibrated ... ε_tgt)`! -/
theorem exists_params_for_calibrated (S : FrameGraphSetup pf a A)
    {ε_tgt : ℝ} (hε_tgt : 0 < ε_tgt) :
    ∃ (slack ε_err G₀ : ℝ), 0 < slack ∧ 0 < ε_err ∧ 1 ≤ G₀ ∧
      ∀ {G : ℝ}, G₀ ≤ G →
        ∀ (cs : CalibratedSystem (EM spec.base pf.M)
            S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G),
          cs.err ≤ ε_err →
          Nonempty (Calibrated pf.X.volume
            (∑ h, pf.X.delta h * (pf.X.price h - (Fintype.card pf.F_data.G : ℝ) * pf.frame.blockVolume a A h))
            ((Fintype.card pf.F_data.G : ℝ) * pf.frame.flagCharge a A)
            (∑ i, pf.X.leafEnergySum i) (∑ i, pf.X.C_pkt i)
            (pf.X.D_mult_int - ∑ i, pf.X.R_pkt i * SymTransferInputs.FiniteFrame.meanLogScale a i)
            ε_tgt) := by
  let W_V0 : ℝ := ∑ v ∈ S.V_0, v.place.weight
  have hW_V0_nn : 0 ≤ W_V0 := Finset.sum_nonneg fun v _ => v.place.weight_pos.le
  let W_V0_p : ℝ := max 1 W_V0
  have hW_V0_p_pos : 0 < W_V0_p := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let e : ℝ := (Fintype.card pf.F_data.G : ℝ)
  have he_pos : 0 < e := by
    dsimp only [e]; exact Nat.cast_pos.mpr Fintype.card_pos
  let R_abs : ℝ := ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
    |Archimedean.R (leafScaledPieces S.fsp j l)|
  have hR_abs_nn : 0 ≤ R_abs := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let slack : ℝ := ε_tgt / (10 * (R_abs + 1))
  let ε_err : ℝ := min (ε_tgt / (10 * W_V0_p)) (ε_tgt / (10 * (R_abs + 1)))
  have hslack_pos : 0 < slack := by dsimp only [slack]; positivity
  have hε_err_pos : 0 < ε_err := lt_min (by positivity) (by positivity)
  have hε_err_W : ε_err ≤ ε_tgt / (10 * W_V0_p) := min_le_left _ _
  have hε_err_R : ε_err ≤ ε_tgt / (10 * (R_abs + 1)) := min_le_right _ _
  -- 1. Uniform enlargement threshold `ε₀ > 0` for `hdisj`, `hstrict`, `ε ≤ 1`, and `|Aeps - A0|`
  obtain ⟨ε₀, hε₀_pos, hε₀_spec⟩ := leafScaledPieces_enlarge_disjoint S.fsp
  have hev_eps_disj : ∀ᶠ G : ℝ in atTop, Real.exp (-((Real.log G) ^ 2)) < min 1 ε₀ :=
    tendsto_exp_neg_log_sq.eventually (gt_mem_nhds (lt_min zero_lt_one hε₀_pos))
  obtain ⟨G_eps1, hG_eps1⟩ := eventually_atTop.mp hev_eps_disj
  let N_jl : ℝ := (Fintype.card (pf.pres.ιP × Fin pf.pres.D.numLeaves) : ℝ) + 1
  have hN_jl_pos : 0 < N_jl := by dsimp only [N_jl]; positivity
  have hev_A_each : ∀ p : pf.pres.ιP × Fin pf.pres.D.numLeaves,
      ∀ᶠ G : ℝ in atTop,
        |Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M))
            (enlargeList (Real.exp_pos (-((Real.log G) ^ 2))).le (leafScaledPieces S.fsp p.1 p.2)) -
          Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) (leafScaledPieces S.fsp p.1 p.2)| ≤
          ε_tgt / (5 * N_jl) := fun p => by
    have ht1 : Tendsto (fun G : ℝ => (⟨Real.exp (-((Real.log G) ^ 2)), (Real.exp_pos _).le⟩ : {x : ℝ // 0 ≤ x}))
        atTop (𝓝 ⟨0, le_rfl⟩) :=
      tendsto_subtype_rng.mpr tendsto_exp_neg_log_sq
    have ht2 := (tendsto_A_avg_enlargeList (Archimedean.conjAction (K := EM spec.base pf.M))
      (leafScaledPieces S.fsp p.1 p.2)).comp ht1
    have hball := (Metric.tendsto_nhds.mp ht2) (ε_tgt / (5 * N_jl)) (by positivity)
    filter_upwards [hball] with G hG
    exact (Real.dist_eq _ _ ▸ hG).le
  have hev_A_all : ∀ᶠ G : ℝ in atTop, ∀ (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves),
      |Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M))
          (enlargeList (Real.exp_pos (-((Real.log G) ^ 2))).le (leafScaledPieces S.fsp j l)) -
        Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) (leafScaledPieces S.fsp j l)| ≤
        ε_tgt / (5 * N_jl) := by
    have hfin := Filter.eventually_all.mpr hev_A_each
    filter_upwards [hfin] with G hG j l
    exact hG (j, l)
  obtain ⟨G_A, hG_A⟩ := eventually_atTop.mp hev_A_all
  -- 2. Constants for `Y_val`, `|Rj - R0| * |lnom|`, and `Rj * tail_c / Y_val`
  let B_abs : ℝ := ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
    |B_slot pf.F_data (pf.pres.d_leaf j l)| / e
  have hB_abs_nn : 0 ≤ B_abs := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  let C_Y_const : ℝ := B_abs + |OAI.NumberTheory.Beal.Width.sphereTerm (EM spec.base pf.M)| + slack + ε_err + 1
  have hC_Y_pos : 0 < C_Y_const := by dsimp only [C_Y_const]; positivity
  let G_Y : ℝ := max 1 (2 * C_Y_const / S.c_min)
  let C_R_lip : ℝ := ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
    (2 * ∑ i : Fin (leafScaledPieces S.fsp j l).length,
      (((leafScaledPieces S.fsp j l).get i).p + ((leafScaledPieces S.fsp j l).get i).q))
  have hC_R_lip_nn : 0 ≤ C_R_lip := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      add_nonneg ((leafScaledPieces S.fsp _ _).get i).hp_pos.le ((leafScaledPieces S.fsp _ _).get i).hq_pos.le)
  let C_logY : ℝ := S.c_max + 1 / e + C_Y_const
  have hC_logY_pos : 0 < C_logY := by
    have := S.c_max_pos; dsimp only [C_logY]; positivity
  let G_Rlip : ℝ := max 1 (5 * (C_R_lip + 1) * C_logY * ε_err / ε_tgt)
  let C_tail : ℝ := ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
    (|Archimedean.R (leafScaledPieces S.fsp j l)| +
      2 * ∑ i : Fin (leafScaledPieces S.fsp j l).length,
        (((leafScaledPieces S.fsp j l).get i).p + ((leafScaledPieces S.fsp j l).get i).q)) *
    (1 / 2 + Archimedean.C_star * (((leafScaledPieces S.fsp j l).length - 1 : ℕ) : ℝ))
  have hC_tail_nn : 0 ≤ C_tail := by
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => mul_nonneg ?_ ?_
    · refine add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_))
      exact add_nonneg ((leafScaledPieces S.fsp j l).get i).hp_pos.le ((leafScaledPieces S.fsp j l).get i).hq_pos.le
    · have hCs : 0 ≤ Archimedean.C_star := by unfold Archimedean.C_star; positivity
      positivity
  let G_tail : ℝ := max 1 (10 * (C_tail + 1) / (S.c_min * ε_tgt))
  -- 3. Thresholds for `calibrated_old_le` (`hA_ge2`, `hS0_lt`, `hdiscr_lt`, `hs_le1`, `err_echo`, `err_rem`)
  let C_umax : ℝ := S.c_max * S.fsp.u_max
  have hC_umax_pos : 0 < C_umax := mul_pos S.c_max_pos (S.fsp.hu_min.trans S.fsp.hu_lt)
  let C_S0_max : ℝ := ((S.S_0.sup (fun q : Nat.Primes => q.val) : ℕ) : ℝ) + 1
  let C_discr : ℝ := |(NumberField.discr (EM spec.base pf.M) : ℝ)| + 1
  let G_old_hyp : ℝ := max (max 2 S.M_max)
    (max (Real.log (max 2 (max C_S0_max C_discr) * C_umax) + 1)
      (max (2 * |Real.log C_umax| + 1) (1 / (S.c_min * S.fsp.u_min))))
  let C_R_old : ℝ := ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
    |R_slot pf.F_data (pf.pres.d_leaf j l)| / pf.pres.D.leafShare l
  have hC_R_old_nn : 0 ≤ C_R_old := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun l _ =>
    div_nonneg (abs_nonneg _) (pf.pres.D.leafShare_pos l).le
  obtain ⟨G_echo, hG_echo_ge1, hG_echo⟩ :=
    exists_pow10_exp_neg_sqrt_le S.hCheb.c_pos (show 0 < ε_tgt / (2 * S.C_echo * (C_R_old + 1)) by
      have := S.hC_echo_pos; positivity)
  let K_0 : ℝ := 1 / (S.c_min * S.fsp.u_min)
  have hK_0_pos : 0 < K_0 := div_pos zero_lt_one (mul_pos S.c_min_pos S.fsp.hu_min)
  let C_mert_tot : ℝ := ((S.k_tot : ℝ) + 2) + |Real.log (C_umax / (S.c_min * S.fsp.u_min))| + S.C_mert
  have hC_mert_pos : 0 < C_mert_tot := by
    have := S.hC_mert_pos; dsimp only [C_mert_tot]; positivity
  let d_K : ℝ := (Module.finrank ℚ (EM spec.base pf.M) : ℝ)
  have hd_K_pos : 0 < d_K := Nat.cast_pos.mpr Module.finrank_pos
  have hkr_pos : 0 < S.k_tot + S.r := by
    have : 0 < frameRank pf := by unfold frameRank; omega
    dsimp only [FrameGraphSetup.k_tot, FrameGraphSetup.r]; omega
  let C_Hent : ℝ := 1 + |Real.log (((S.k_tot + S.r : ℕ) : ℝ) * S.M_max)| +
    |Real.log (2 * ((S.k_tot + S.r : ℕ) : ℝ) * S.M_max)|
  have hC_Hent_pos : 0 < C_Hent := by dsimp only [C_Hent]; positivity
  let C_oth_c : ℝ :=
    ((S.k_tot + S.r : ℕ) : ℝ) * (S.C_K + d_K) +
    ((S.k_tot + S.r : ℕ) : ℝ) * (1 + S.U) * (S.C_K + d_K * C_Hent)
  have hC_oth_pos : 0 < C_oth_c := by
    have := S.hCK_pos; have := S.hU_pos
    have hkrR : (0 : ℝ) < ((S.k_tot + S.r : ℕ) : ℝ) := Nat.cast_pos.mpr hkr_pos
    dsimp only [C_oth_c]; positivity
  let C_rem_tot : ℝ := K_0 * C_mert_tot * (ε_err + 1 + C_oth_c)
  have hC_rem_pos : 0 < C_rem_tot := by dsimp only [C_rem_tot]; positivity
  let G_rem : ℝ := max 1 (2 * C_rem_tot / ε_tgt)
  -- 4. Thresholds for `calibrated_prior_le` (`err_prior`, `hstab_leaf`, `hstab_pkt`) and `hstab_tri`
  let C_mix_c : ℝ :=
    2 * (((S.k_tot + S.r : ℕ) : ℝ) * (S.C_K + d_K)) +
    ((S.k_tot + S.r : ℕ) : ℝ) * (1 + S.U) * (S.C_K + d_K * C_Hent)
  have hC_mix_pos : 0 < C_mix_c := by
    have := S.hCK_pos; have := S.hU_pos
    have hkrR : (0 : ℝ) < ((S.k_tot + S.r : ℕ) : ℝ) := Nat.cast_pos.mpr hkr_pos
    dsimp only [C_mix_c]; positivity
  let C_prior_tot : ℝ := W_V0_p * (2 * ε_err + 2 + C_mix_c)
  let G_prior : ℝ := max 1 (C_prior_tot / ε_tgt)
  -- Uniform finite-family stability thresholds for `hstab_leaf`, `hstab_pkt`, `hstab_tri`
  obtain ⟨G_stab, _, hG_stab⟩ := exists_stab_thresholds S
  -- Master threshold `G₀`
  let G₀ : ℝ := max (max (max G_eps1 G_A) (max G_Y (max G_Rlip G_tail)))
    (max (max G_old_hyp (max G_echo G_rem)) (max G_prior G_stab))
  have hG₀_ge1 : 1 ≤ G₀ := by
    have h1 : 1 ≤ G_rem := le_max_left _ _
    exact h1.trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
  refine ⟨slack, ε_err, G₀, hslack_pos, hε_err_pos, hG₀_ge1, ?_⟩
  intro G hG cs hcs_err
  -- Extract individual threshold bounds from `G₀ ≤ G`
  have hG_eps1' : G_eps1 ≤ G := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hG
  have hG_A' : G_A ≤ G := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hG
  have hG_Y' : G_Y ≤ G := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hG
  have hG_Rlip' : G_Rlip ≤ G := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hG
  have hG_tail' : G_tail ≤ G := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hG
  have hG_old_hyp' : G_old_hyp ≤ G := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hG
  have hG_echo' : G_echo ≤ G := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))).trans hG
  have hG_rem' : G_rem ≤ G := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))).trans hG
  have hG_prior' : G_prior ≤ G := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hG
  have hG_stab' : G_stab ≤ G := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hG
  have hG_ge2 : 2 ≤ G := ((le_max_left _ _).trans (le_max_left _ _)).trans hG_old_hyp'
  have hG_ge1 : 1 ≤ G := by linarith
  have hG_pos : 0 < G := by linarith
  have hMG : S.M_max ≤ G := ((le_max_right _ _).trans (le_max_left _ _)).trans hG_old_hyp'
  -- Choose `δ_bg > 0` depending on `cs.denom` so `δ_bg / cs.denom ≤ min (ε_tgt / (10 * W_V0_p)) 1`
  let δ_bg : ℝ := min (cs.denom * ε_tgt / (10 * W_V0_p)) cs.denom
  have hδ_pos : 0 < δ_bg := lt_min (by have := cs.hdenom_pos; positivity) cs.hdenom_pos
  have hδ_div_le_eps : δ_bg / cs.denom ≤ ε_tgt / (10 * W_V0_p) := by
    rw [div_le_iff₀ cs.hdenom_pos]
    calc δ_bg ≤ cs.denom * ε_tgt / (10 * W_V0_p) := min_le_left _ _
      _ = ε_tgt / (10 * W_V0_p) * cs.denom := by ring
  have hδ_div_le1 : δ_bg / cs.denom ≤ 1 := by
    rw [div_le_one cs.hdenom_pos]; exact min_le_right _ _
  -- Check `hdisj`, `hstrict`, `cs.ε ≤ 1`
  have hε_lt : cs.ε < min 1 ε₀ := cs.hε_eq ▸ hG_eps1 G hG_eps1'
  have hε_le1 : cs.ε ≤ 1 := (lt_of_lt_of_le hε_lt (min_le_left _ _)).le
  have hε_lt_ε0 : cs.ε < ε₀ := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hdisj : ∀ j l, Archimedean.DisjointInteriors (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) :=
    fun j l => (hε₀_spec cs.ε cs.hε_pos.le hε_lt_ε0 j l).1
  have hstrict : ∀ j l, ∀ b ∈ enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l), b.q < b.p :=
    fun j l => (hε₀_spec cs.ε cs.hε_pos.le hε_lt_ε0 j l).2
  -- Check `Y_val` lower & upper log bounds + `hY_nonneg`
  have hB_single : ∀ (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves),
      |B_slot pf.F_data (pf.pres.d_leaf j l)| / e ≤ B_abs := fun j l => by
    have h1 : |B_slot pf.F_data (pf.pres.d_leaf j l)| / e ≤
        ∑ l' : Fin pf.pres.D.numLeaves, |B_slot pf.F_data (pf.pres.d_leaf j l')| / e :=
      Finset.single_le_sum (f := fun l' => |B_slot pf.F_data (pf.pres.d_leaf j l')| / e)
        (fun _ _ => by positivity) (Finset.mem_univ l)
    have h2 : (∑ l' : Fin pf.pres.D.numLeaves, |B_slot pf.F_data (pf.pres.d_leaf j l')| / e) ≤ B_abs :=
      Finset.single_le_sum (f := fun j' => ∑ l' : Fin pf.pres.D.numLeaves, |B_slot pf.F_data (pf.pres.d_leaf j' l')| / e)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ j)
    linarith
  have hG90_ge_G : G ≤ G ^ 90 := by
    calc G = G ^ 1 := (pow_one G).symm
      _ ≤ G ^ 90 := pow_le_pow_right₀ hG_ge1 (by norm_num)
  have hCY_le : C_Y_const ≤ (S.c_min / 2) * G ^ 90 := by
    have h1 : 2 * C_Y_const / S.c_min ≤ G := (le_max_right _ _).trans hG_Y'
    have h2 : 2 * C_Y_const ≤ S.c_min * G := by
      have := (div_le_iff₀ S.c_min_pos).mp h1; linarith
    have h3 : S.c_min * G ≤ S.c_min * G ^ 90 := mul_le_mul_of_nonneg_left hG90_ge_G S.c_min_pos.le
    linarith
  have hlogY_lo : ∀ (α : cs.A_idx) (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves),
      (S.c_min / 2) * G ^ 90 ≤
        pf.pres.D.leafShare l * cs.W_α α +
          (cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l) + B_slot pf.F_data (pf.pres.d_leaf j l)) / e +
          OAI.NumberTheory.Beal.Width.sphereTerm (EM spec.base pf.M) + slack + cs.err := fun α j l => by
    have h1 : S.c_min * G ^ 90 ≤ pf.pres.D.leafShare l * cs.W_α α :=
      mul_le_mul (S.c_min_le l) (cs.hW_α_ge α) (by positivity) (pf.pres.D.leafShare_pos l).le
    have h2 : 0 ≤ cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l) / e :=
      div_nonneg (cs.hℓ_old_nn α _) he_pos.le
    have h3 : -B_abs ≤ B_slot pf.F_data (pf.pres.d_leaf j l) / e := by
      have hab := abs_le.mp (show |B_slot pf.F_data (pf.pres.d_leaf j l) / e| ≤ B_abs by
        rw [abs_div, abs_of_pos he_pos]; exact hB_single j l)
      exact hab.1
    have h4 : -|OAI.NumberTheory.Beal.Width.sphereTerm (EM spec.base pf.M)| ≤
        OAI.NumberTheory.Beal.Width.sphereTerm (EM spec.base pf.M) := neg_abs_le _
    rw [add_div]
    linarith [h1, h2, h3, h4, hslack_pos, cs.herr_nn, hCY_le]
  have hY_nonneg : ∀ (α : cs.A_idx) (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves),
      0 ≤ pf.pres.D.leafShare l * cs.W_α α +
        (cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l) + B_slot pf.F_data (pf.pres.d_leaf j l)) / e +
        OAI.NumberTheory.Beal.Width.sphereTerm (EM spec.base pf.M) + slack + cs.err := fun α j l =>
    le_trans (by have := S.c_min_pos; positivity) (hlogY_lo α j l)
  -- Check `calibrated_old_le` hypotheses
  have hExp_ge : max 2 (max C_S0_max C_discr) ≤ Real.exp G / C_umax := by
    have h1 : Real.log (max 2 (max C_S0_max C_discr) * C_umax) ≤ G := by
      have := (le_max_left _ _).trans ((le_max_right _ _).trans hG_old_hyp')
      linarith
    have hpos_m : 0 < max 2 (max C_S0_max C_discr) * C_umax := by positivity
    rw [le_div_iff₀ hC_umax_pos]
    calc max 2 (max C_S0_max C_discr) * C_umax
        = Real.exp (Real.log (max 2 (max C_S0_max C_discr) * C_umax)) := (Real.exp_log hpos_m).symm
      _ ≤ Real.exp G := Real.exp_le_exp.mpr h1
  have hA_ge2 : 2 ≤ Real.exp G / (S.c_max * S.fsp.u_max) :=
    (le_max_left _ _).trans hExp_ge
  have hS0_lt : ∀ q ∈ S.S_0, (q.val : ℝ) ≤ Real.exp G / (S.c_max * S.fsp.u_max) := fun q hq => by
    have hq_le : (q.val : ℝ) ≤ C_S0_max := by
      have hsup : q.val ≤ S.S_0.sup (fun p : Nat.Primes => p.val) :=
        Finset.le_sup (f := fun p : Nat.Primes => p.val) hq
      have hsupR : (q.val : ℝ) ≤ ((S.S_0.sup (fun p : Nat.Primes => p.val) : ℕ) : ℝ) := by exact_mod_cast hsup
      linarith
    exact hq_le.trans (((le_max_left _ _).trans (le_max_right _ _)).trans hExp_ge)
  have hdiscr_lt : |(NumberField.discr (EM spec.base pf.M) : ℝ)| ≤ Real.exp G / (S.c_max * S.fsp.u_max) :=
    (show |(NumberField.discr (EM spec.base pf.M) : ℝ)| ≤ C_discr by linarith).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans hExp_ge)
  have hs_le1 : 1 / (S.c_min * S.fsp.u_min) ≤ cs.T_M := by
    rw [cs.hT_M_eq]
    have h1 : 1 / (S.c_min * S.fsp.u_min) ≤ G :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hG_old_hyp'
    exact h1.trans (by calc G = G ^ 1 := (pow_one G).symm
      _ ≤ G ^ 300 := pow_le_pow_right₀ hG_ge1 (by norm_num))
  -- Check `calibrated_prior_le` scale inequalities
  have hsM_le_sP : (3 : ℝ) ^ (dyadicGateTree pf.pres.D).height * (G ^ 60) / cs.T_M ≤ G ^ 60 / cs.T_P := by
    rw [div_le_div_iff₀ cs.hT_M_pos cs.hT_P_pos]
    have h := mul_le_mul_of_nonneg_right cs.hT_P_top (show 0 ≤ G ^ 60 by positivity)
    linarith
  have hsP_le1 : G ^ 60 / cs.T_P ≤ 1 := by
    rw [div_le_one cs.hT_P_pos, cs.hT_P_eq]
    exact pow_le_pow_right₀ hG_ge1 (by norm_num)
  -- Extract `hstab_leaf`, `hstab_pkt`, `hstab_tri` from `exists_stab_thresholds`
  obtain ⟨hstab_leaf, hstab_pkt, hstab_tri⟩ := hG_stab hG_stab' cs
  -- Check all 6 error bounds `≤ ε_tgt`!
  have hW_div : W_V0 / W_V0_p ≤ 1 := (div_le_one hW_V0_p_pos).mpr (le_max_right _ _)
  have h1_div : 1 / W_V0_p ≤ 1 := (div_le_one hW_V0_p_pos).mpr (le_max_left _ _)
  have hW_mul_eps : W_V0 * cs.err ≤ ε_tgt / 10 := by
    calc W_V0 * cs.err ≤ W_V0 * (ε_tgt / (10 * W_V0_p)) := mul_le_mul_of_nonneg_left (hcs_err.trans hε_err_W) hW_V0_nn
      _ = (W_V0 / W_V0_p) * (ε_tgt / 10) := by ring
      _ ≤ 1 * (ε_tgt / 10) := mul_le_mul_of_nonneg_right hW_div (by positivity)
      _ = ε_tgt / 10 := one_mul _
  have hW_mul_δ : W_V0 * (δ_bg / cs.denom) ≤ ε_tgt / 10 := by
    calc W_V0 * (δ_bg / cs.denom) ≤ W_V0 * (ε_tgt / (10 * W_V0_p)) := mul_le_mul_of_nonneg_left hδ_div_le_eps hW_V0_nn
      _ = (W_V0 / W_V0_p) * (ε_tgt / 10) := by ring
      _ ≤ 1 * (ε_tgt / 10) := mul_le_mul_of_nonneg_right hW_div (by positivity)
      _ = ε_tgt / 10 := one_mul _
  have hcs_err_10 : cs.err ≤ ε_tgt / 10 := by
    calc cs.err ≤ ε_tgt / (10 * W_V0_p) := hcs_err.trans hε_err_W
      _ = (1 / W_V0_p) * (ε_tgt / 10) := by ring
      _ ≤ 1 * (ε_tgt / 10) := mul_le_mul_of_nonneg_right h1_div (by positivity)
      _ = ε_tgt / 10 := one_mul _
  have hδ_div_10 : δ_bg / cs.denom ≤ ε_tgt / 10 := by
    calc δ_bg / cs.denom ≤ ε_tgt / (10 * W_V0_p) := hδ_div_le_eps
      _ = (1 / W_V0_p) * (ε_tgt / 10) := by ring
      _ ≤ 1 * (ε_tgt / 10) := mul_le_mul_of_nonneg_right h1_div (by positivity)
      _ = ε_tgt / 10 := one_mul _
  -- Error 1: `herr_price`
  have herr_price : 2 * cs.err + 2 * δ_bg / cs.denom ≤ ε_tgt := by
    have : 2 * δ_bg / cs.denom = 2 * (δ_bg / cs.denom) := by ring
    linarith
  -- Error 5 & 6: `herr_exchange`, `herr_cold`
  have herr_exchange : W_V0 * (cs.err + 2 * δ_bg / cs.denom) ≤ ε_tgt := by
    have : W_V0 * (cs.err + 2 * δ_bg / cs.denom) = W_V0 * cs.err + 2 * (W_V0 * (δ_bg / cs.denom)) := by ring
    linarith
  have herr_cold : W_V0 * (3 * cs.err + 4 * δ_bg / cs.denom) ≤ ε_tgt := by
    have : W_V0 * (3 * cs.err + 4 * δ_bg / cs.denom) = 3 * (W_V0 * cs.err) + 4 * (W_V0 * (δ_bg / cs.denom)) := by ring
    linarith
  -- Error 2: `herr_fee`
  have herr_fee :
      let log2pie : ℝ := (1 / 2 : ℝ) * (1 + Real.log (2 * Real.pi))
      let Y_val (α : cs.A_idx) (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) : ℝ :=
        Real.exp (pf.pres.D.leafShare l * cs.W_α α +
          (cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l) + B_slot pf.F_data (pf.pres.d_leaf j l)) / e +
          D_E pf.F_data / 2 - log2pie + (slack + cs.err))
      let errFee_at (α : cs.A_idx) (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) : ℝ :=
        let J0 := leafScaledPieces S.fsp j l
        let Jeps := enlargeList cs.hε_pos.le J0
        let R0 := Archimedean.R J0
        let Rj := Archimedean.R Jeps
        let A0 := Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) J0
        let Aeps := Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) Jeps
        let lnom := Real.log (Y_val α j l)
        let tail_c := 1 / 2 + Archimedean.C_star * ((Jeps.length - 1 : ℕ) : ℝ)
        (|Rj - R0| * |lnom| + |Aeps - A0| + Rj * tail_c / Y_val α j l) + R0 * (slack + cs.err)
      cs.err + 𝔼 α : cs.A_idx, ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves, errFee_at α j l ≤ ε_tgt := by
    intro log2pie Y_val errFee_at
    have hper_α : ∀ α : cs.A_idx,
        (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves, errFee_at α j l) ≤ 4 * ε_tgt / 5 := fun α => by
      have hlnom_bd : ∀ j l, 0 ≤ Real.log (Y_val α j l) ∧
          (S.c_min / 2) * G ^ 90 ≤ Real.log (Y_val α j l) ∧
          Real.log (Y_val α j l) ≤ C_logY * G ^ 102 := fun j l => by
        have hEq : Real.log (Y_val α j l) =
            pf.pres.D.leafShare l * cs.W_α α +
              (cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l) + B_slot pf.F_data (pf.pres.d_leaf j l)) / e +
              OAI.NumberTheory.Beal.Width.sphereTerm (EM spec.base pf.M) + slack + cs.err := by
          dsimp only [Y_val, log2pie]
          rw [Real.log_exp, sphereTerm_EM_eq pf]; ring
        rw [hEq]
        refine ⟨hY_nonneg α j l, hlogY_lo α j l, ?_⟩
        have h1 : pf.pres.D.leafShare l * cs.W_α α ≤ S.c_max * G ^ 102 :=
          mul_le_mul (S.le_c_max l) (cs.hW_α_le α) (by linarith [cs.hW_α_ge α, show (0 : ℝ) ≤ G ^ 90 by positivity]) S.c_max_pos.le
        have h2 : cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l) / e ≤ (1 / e) * G ^ 102 := by
          have hG2 : G ^ 2 ≤ G ^ 102 := pow_le_pow_right₀ hG_ge1 (by norm_num)
          calc cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l) / e ≤ G ^ 2 / e :=
                div_le_div_of_nonneg_right (cs.hℓ_old_le α _) he_pos.le
            _ = (1 / e) * G ^ 2 := by ring
            _ ≤ (1 / e) * G ^ 102 := mul_le_mul_of_nonneg_left hG2 (by positivity)
        have h3 : B_slot pf.F_data (pf.pres.d_leaf j l) / e ≤ B_abs := by
          have hab := abs_le.mp (show |B_slot pf.F_data (pf.pres.d_leaf j l) / e| ≤ B_abs by
            rw [abs_div, abs_of_pos he_pos]; exact hB_single j l)
          exact hab.2
        have h4 : OAI.NumberTheory.Beal.Width.sphereTerm (EM spec.base pf.M) ≤
            |OAI.NumberTheory.Beal.Width.sphereTerm (EM spec.base pf.M)| := le_abs_self _
        have h5 : C_Y_const ≤ C_Y_const * G ^ 102 :=
          le_mul_of_one_le_right hC_Y_pos.le (one_le_pow₀ hG_ge1)
        rw [add_div]
        have hsum_top : pf.pres.D.leafShare l * cs.W_α α +
            (cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l) / e + B_slot pf.F_data (pf.pres.d_leaf j l) / e) +
            OAI.NumberTheory.Beal.Width.sphereTerm (EM spec.base pf.M) + slack + cs.err ≤
            S.c_max * G ^ 102 + (1 / e) * G ^ 102 + C_Y_const * G ^ 102 := by
          dsimp only [C_Y_const] at h5 ⊢
          linarith only [h1, h2, h3, h4, h5, hcs_err]
        dsimp only [C_logY]
        linarith only [hsum_top]
      -- Split `∑ j, ∑ l, errFee_at α j l` into 4 sums
      have hsplit4 : (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves, errFee_at α j l) =
          (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
            |Archimedean.R (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) -
              Archimedean.R (leafScaledPieces S.fsp j l)| * |Real.log (Y_val α j l)|) +
          (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
            |Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M))
                (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) -
              Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) (leafScaledPieces S.fsp j l)|) +
          (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
            Archimedean.R (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) *
              (1 / 2 + Archimedean.C_star *
                (((enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)).length - 1 : ℕ) : ℝ)) /
              Y_val α j l) +
          (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
            Archimedean.R (leafScaledPieces S.fsp j l) * (slack + cs.err)) := by
        dsimp only [errFee_at]
        simp_rw [Finset.sum_add_distrib]
      rw [hsplit4]
      -- Sum 1: `|Rj - R0| * |lnom| ≤ ε_tgt / 5`
      have hS1 : (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
            |Archimedean.R (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) -
              Archimedean.R (leafScaledPieces S.fsp j l)| * |Real.log (Y_val α j l)|) ≤ ε_tgt / 5 := by
        have hle_sum : (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
            |Archimedean.R (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) -
              Archimedean.R (leafScaledPieces S.fsp j l)| * |Real.log (Y_val α j l)|) ≤
            C_R_lip * cs.ε * (C_logY * G ^ 102) := by
          dsimp only [C_R_lip]
          simp_rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
          have hlip := abs_R_enlargeList_sub_le (leafScaledPieces S.fsp j l) cs.hε_pos.le hε_le1
          have hab_lnom : |Real.log (Y_val α j l)| ≤ C_logY * G ^ 102 := by
            rw [abs_of_nonneg (hlnom_bd j l).1]; exact (hlnom_bd j l).2.2
          exact mul_le_mul hlip hab_lnom (abs_nonneg _) (mul_nonneg (by
            refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_)
            exact add_nonneg ((leafScaledPieces S.fsp j l).get i).hp_pos.le ((leafScaledPieces S.fsp j l).get i).hq_pos.le)
            cs.hε_pos.le)
        have hepsG : cs.ε * G ^ 102 ≤ ε_err / G := by
          have h1 : cs.ε * G ^ 102 * G ≤ cs.ε * G ^ 500 := by
            have hpow : G ^ 102 * G ≤ G ^ 500 := by
              calc G ^ 102 * G = G ^ 103 := by ring
                _ ≤ G ^ 500 := pow_le_pow_right₀ hG_ge1 (by norm_num)
            have hmul := mul_le_mul_of_nonneg_left hpow cs.hε_pos.le
            linarith only [hmul]
          rw [le_div_iff₀ hG_pos]
          exact h1.trans (cs.hε_decay.trans hcs_err)
        have hG_rlip_ge : 5 * (C_R_lip + 1) * C_logY * ε_err / ε_tgt ≤ G := (le_max_right _ _).trans hG_Rlip'
        have hbound : C_R_lip * C_logY * (ε_err / G) ≤ ε_tgt / 5 := by
          have h1 : 5 * (C_R_lip + 1) * C_logY * ε_err ≤ G * ε_tgt := (div_le_iff₀ hε_tgt).mp hG_rlip_ge
          have h2 : C_R_lip * C_logY * ε_err ≤ (C_R_lip + 1) * C_logY * ε_err := by
            have hnn : 0 ≤ C_logY * ε_err := mul_nonneg hC_logY_pos.le hε_err_pos.le
            linarith only [hnn]
          have h3 : C_R_lip * C_logY * (ε_err / G) = C_R_lip * C_logY * ε_err / G := by ring
          rw [h3, div_le_iff₀ hG_pos]; linarith only [h1, h2]
        calc _ ≤ C_R_lip * cs.ε * (C_logY * G ^ 102) := hle_sum
          _ = C_R_lip * C_logY * (cs.ε * G ^ 102) := by ring
          _ ≤ C_R_lip * C_logY * (ε_err / G) := mul_le_mul_of_nonneg_left hepsG (mul_nonneg hC_R_lip_nn hC_logY_pos.le)
          _ ≤ ε_tgt / 5 := hbound
      -- Sum 2: `|Aeps - A0| ≤ ε_tgt / 5`
      have hS2 : (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
            |Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M))
                (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) -
              Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) (leafScaledPieces S.fsp j l)|) ≤
            ε_tgt / 5 := by
        have hterm : ∀ j l,
            |Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M))
                (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) -
              Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) (leafScaledPieces S.fsp j l)| ≤
              ε_tgt / (5 * N_jl) := fun j l => by
          have h := hG_A G hG_A' j l
          have hcongr : ∀ {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y), x = y →
              enlargeList hx (leafScaledPieces S.fsp j l) = enlargeList hy (leafScaledPieces S.fsp j l) :=
            fun hx hy hxy => by subst hxy; rfl
          rwa [hcongr cs.hε_pos.le (Real.exp_pos _).le cs.hε_eq]
        have hsum_le : (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
            |Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M))
                (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) -
              Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) (leafScaledPieces S.fsp j l)|) ≤
            (Fintype.card (pf.pres.ιP × Fin pf.pres.D.numLeaves) : ℝ) * (ε_tgt / (5 * N_jl)) := by
          calc _ ≤ ∑ _j : pf.pres.ιP, ∑ _l : Fin pf.pres.D.numLeaves, (ε_tgt / (5 * N_jl)) :=
                Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hterm j l
            _ = (Fintype.card (pf.pres.ιP × Fin pf.pres.D.numLeaves) : ℝ) * (ε_tgt / (5 * N_jl)) := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]; ring
        have hcard_le : (Fintype.card (pf.pres.ιP × Fin pf.pres.D.numLeaves) : ℝ) / N_jl ≤ 1 := by
          rw [div_le_one hN_jl_pos]; dsimp only [N_jl]; linarith only []
        calc _ ≤ (Fintype.card (pf.pres.ιP × Fin pf.pres.D.numLeaves) : ℝ) * (ε_tgt / (5 * N_jl)) := hsum_le
          _ = ((Fintype.card (pf.pres.ιP × Fin pf.pres.D.numLeaves) : ℝ) / N_jl) * (ε_tgt / 5) := by ring
          _ ≤ 1 * (ε_tgt / 5) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = ε_tgt / 5 := one_mul _
      -- Sum 3: `Rj * tail_c / Y_val ≤ ε_tgt / 5`
      have hS3 : (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
            Archimedean.R (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) *
              (1 / 2 + Archimedean.C_star *
                (((enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)).length - 1 : ℕ) : ℝ)) /
              Y_val α j l) ≤ ε_tgt / 5 := by
        have hY_low : ∀ j l, (S.c_min / 2) * G ^ 90 ≤ Y_val α j l := fun j l => by
          have h1 := (hlnom_bd j l).2.1
          have h2 : Real.log (Y_val α j l) ≤ Y_val α j l := by
            have hle := Real.add_one_le_exp (Real.log (Y_val α j l))
            rw [Real.exp_log (Real.exp_pos _)] at hle
            linarith only [hle]
          exact h1.trans h2
        have hden_pos : 0 < (S.c_min / 2) * G ^ 90 := by have := S.c_min_pos; positivity
        have hsum_le : (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
            Archimedean.R (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) *
              (1 / 2 + Archimedean.C_star *
                (((enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)).length - 1 : ℕ) : ℝ)) /
              Y_val α j l) ≤ C_tail / ((S.c_min / 2) * G ^ 90) := by
          dsimp only [C_tail]
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun l _ => ?_
          have hR_bd : Archimedean.R (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) ≤
              |Archimedean.R (leafScaledPieces S.fsp j l)| +
                2 * ∑ i : Fin (leafScaledPieces S.fsp j l).length,
                  (((leafScaledPieces S.fsp j l).get i).p + ((leafScaledPieces S.fsp j l).get i).q) := by
            have hlip := abs_R_enlargeList_sub_le (leafScaledPieces S.fsp j l) cs.hε_pos.le hε_le1
            have hlip1 : |Archimedean.R (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) -
                Archimedean.R (leafScaledPieces S.fsp j l)| ≤
                2 * ∑ i : Fin (leafScaledPieces S.fsp j l).length,
                  (((leafScaledPieces S.fsp j l).get i).p + ((leafScaledPieces S.fsp j l).get i).q) := by
              refine hlip.trans ?_
              have hnn : 0 ≤ 2 * ∑ i : Fin (leafScaledPieces S.fsp j l).length,
                  (((leafScaledPieces S.fsp j l).get i).p + ((leafScaledPieces S.fsp j l).get i).q) :=
                mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
                  add_nonneg ((leafScaledPieces S.fsp j l).get i).hp_pos.le ((leafScaledPieces S.fsp j l).get i).hq_pos.le)
              calc _ ≤ _ * 1 := mul_le_mul_of_nonneg_left hε_le1 hnn
                _ = _ := mul_one _
            have htri := (abs_le.mp hlip1).2
            have hab := le_abs_self (Archimedean.R (leafScaledPieces S.fsp j l))
            linarith only [htri, hab]
          have hlen : (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)).length =
              (leafScaledPieces S.fsp j l).length := enlargeList_length _ _
          rw [hlen]
          have htc_nn : 0 ≤ 1 / 2 + Archimedean.C_star * (((leafScaledPieces S.fsp j l).length - 1 : ℕ) : ℝ) := by
            have hCs : 0 ≤ Archimedean.C_star := by unfold Archimedean.C_star; positivity
            positivity
          have hnum_le :
              Archimedean.R (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) *
                (1 / 2 + Archimedean.C_star * (((leafScaledPieces S.fsp j l).length - 1 : ℕ) : ℝ)) ≤
              (|Archimedean.R (leafScaledPieces S.fsp j l)| +
                2 * ∑ i : Fin (leafScaledPieces S.fsp j l).length,
                  (((leafScaledPieces S.fsp j l).get i).p + ((leafScaledPieces S.fsp j l).get i).q)) *
                (1 / 2 + Archimedean.C_star * (((leafScaledPieces S.fsp j l).length - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hR_bd htc_nn
          have hnum_rhs_nn : 0 ≤ (|Archimedean.R (leafScaledPieces S.fsp j l)| +
              2 * ∑ i : Fin (leafScaledPieces S.fsp j l).length,
                (((leafScaledPieces S.fsp j l).get i).p + ((leafScaledPieces S.fsp j l).get i).q)) *
              (1 / 2 + Archimedean.C_star * (((leafScaledPieces S.fsp j l).length - 1 : ℕ) : ℝ)) :=
            mul_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
              add_nonneg ((leafScaledPieces S.fsp j l).get i).hp_pos.le ((leafScaledPieces S.fsp j l).get i).hq_pos.le))) htc_nn
          calc _ ≤ _ / Y_val α j l := div_le_div_of_nonneg_right hnum_le (Real.exp_pos _).le
            _ ≤ _ / ((S.c_min / 2) * G ^ 90) := div_le_div_of_nonneg_left hnum_rhs_nn hden_pos (hY_low j l)
        have hG_tail_ge : 10 * (C_tail + 1) / (S.c_min * ε_tgt) ≤ G := (le_max_right _ _).trans hG_tail'
        have hbound : C_tail / ((S.c_min / 2) * G ^ 90) ≤ ε_tgt / 5 := by
          rw [div_le_iff₀ hden_pos]
          have h1 : 10 * (C_tail + 1) ≤ G * (S.c_min * ε_tgt) :=
            (div_le_iff₀ (mul_pos S.c_min_pos hε_tgt)).mp hG_tail_ge
          have h2 : G * (S.c_min * ε_tgt) ≤ G ^ 90 * (S.c_min * ε_tgt) :=
            mul_le_mul_of_nonneg_right hG90_ge_G (mul_pos S.c_min_pos hε_tgt).le
          linarith only [h1, h2]
        exact hsum_le.trans hbound
      -- Sum 4: `∑ R0 * (slack + cs.err) ≤ ε_tgt / 5`
      have hS4 : (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
            Archimedean.R (leafScaledPieces S.fsp j l) * (slack + cs.err)) ≤ ε_tgt / 5 := by
        have hsum_le : (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
            Archimedean.R (leafScaledPieces S.fsp j l) * (slack + cs.err)) ≤ R_abs * (slack + cs.err) := by
          dsimp only [R_abs]
          simp_rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg hslack_pos.le cs.herr_nn)
        have hse : slack + cs.err ≤ 2 * (ε_tgt / (10 * (R_abs + 1))) := by
          have h1 := hcs_err.trans hε_err_R
          dsimp only [slack]; linarith only [h1]
        have hR_div : R_abs / (R_abs + 1) ≤ 1 := by
          rw [div_le_one (by linarith only [hR_abs_nn])]; linarith only []
        calc _ ≤ R_abs * (slack + cs.err) := hsum_le
          _ ≤ R_abs * (2 * (ε_tgt / (10 * (R_abs + 1)))) := mul_le_mul_of_nonneg_left hse hR_abs_nn
          _ = (R_abs / (R_abs + 1)) * (ε_tgt / 5) := by
              have hne : R_abs + 1 ≠ 0 := by linarith only [hR_abs_nn]
              field_simp [hne]; ring
          _ ≤ 1 * (ε_tgt / 5) := mul_le_mul_of_nonneg_right hR_div (by positivity)
          _ = ε_tgt / 5 := one_mul _
      linarith only [hS1, hS2, hS3, hS4]
    have havg := Finset.expect_le_expect (s := Finset.univ) fun α _ => hper_α α
    rw [Finset.expect_const Finset.univ_nonempty] at havg
    linarith only [hcs_err_10, havg, hε_tgt]
  -- Error 3: `herr_old`
  have herr_old :
      let M_mert : ℝ := G ^ 10 * (((S.k_tot : ℝ) + 2) * (Real.log G) ^ 8 +
        Real.log ((S.c_max * S.fsp.u_max) / (S.c_min * S.fsp.u_min)) + S.C_mert)
      let H_ent : ℝ := cs.H_norm + Real.log (((S.k_tot + S.r : ℕ) : ℝ) * S.M_max)
      let C_oth : ℝ :=
        ((S.k_tot + S.r : ℕ) : ℝ) * G ^ 10 * (S.C_K + d_K * cs.H_norm) +
        ((S.k_tot + S.r : ℕ) : ℝ) * (G ^ 10 + S.U) * (S.C_K + d_K * H_ent)
      let err_echo : ℝ :=
        G ^ 10 * (S.C_echo * Real.exp (-S.hCheb.c * Real.sqrt (Real.log (Real.exp G / (S.c_max * S.fsp.u_max))))) *
          (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
            R_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l)
      let err_rem : ℝ := (K_0 / cs.T_M) * M_mert * (cs.err + δ_bg / cs.denom + C_oth)
      err_echo + err_rem ≤ ε_tgt := by
    intro M_mert H_ent C_oth err_echo err_rem
    -- Sub-bound A: `err_echo ≤ ε_tgt / 2`
    have hecho_le : err_echo ≤ ε_tgt / 2 := by
      have hlog_ge : G / 2 ≤ Real.log (Real.exp G / C_umax) := by
        rw [Real.log_div (Real.exp_pos G).ne' hC_umax_pos.ne', Real.log_exp]
        have h1 : 2 * |Real.log C_umax| + 1 ≤ G :=
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hG_old_hyp'
        linarith [le_abs_self (Real.log C_umax)]
      have hexp_le : Real.exp (-S.hCheb.c * Real.sqrt (Real.log (Real.exp G / C_umax))) ≤
          Real.exp (-S.hCheb.c * Real.sqrt (G / 2)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hlog_ge) (neg_nonpos.mpr S.hCheb.c_pos.le))
      have hRold_le : (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
            R_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l) ≤ C_R_old + 1 := by
        have h1 : (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
              R_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l) ≤ C_R_old := by
          dsimp only [C_R_old]
          exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
            div_le_div_of_nonneg_right (le_abs_self _) (pf.pres.D.leafShare_pos l).le
        linarith
      have hpt := hG_echo G hG_echo'
      have h1 : G ^ 10 * Real.exp (-S.hCheb.c * Real.sqrt (Real.log (Real.exp G / C_umax))) ≤
          ε_tgt / (2 * S.C_echo * (C_R_old + 1)) :=
        (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans hpt
      have hmul_nn : 0 ≤ G ^ 10 * (S.C_echo * Real.exp (-S.hCheb.c * Real.sqrt (Real.log (Real.exp G / C_umax)))) := by
        have := S.hC_echo_pos; positivity
      calc err_echo
          ≤ G ^ 10 * (S.C_echo * Real.exp (-S.hCheb.c * Real.sqrt (Real.log (Real.exp G / C_umax)))) *
              (C_R_old + 1) := mul_le_mul_of_nonneg_left hRold_le hmul_nn
        _ = (S.C_echo * (C_R_old + 1)) * (G ^ 10 * Real.exp (-S.hCheb.c * Real.sqrt (Real.log (Real.exp G / C_umax)))) := by ring
        _ ≤ (S.C_echo * (C_R_old + 1)) * (ε_tgt / (2 * S.C_echo * (C_R_old + 1))) :=
            mul_le_mul_of_nonneg_left h1 (by have := S.hC_echo_pos; positivity)
        _ = ε_tgt / 2 := by
            have hne1 : S.C_echo ≠ 0 := S.hC_echo_pos.ne'
            have hne2 : C_R_old + 1 ≠ 0 := by linarith
            field_simp [hne1, hne2]
    -- Sub-bound B: `err_rem ≤ ε_tgt / 2`
    have hrem_le : err_rem ≤ ε_tgt / 2 := by
      have hlogG_le : Real.log G ≤ G := by linarith [Real.log_le_sub_one_of_pos hG_pos]
      have hlogG_nn : 0 ≤ Real.log G := Real.log_nonneg hG_ge1
      have hM_le : M_mert ≤ C_mert_tot * G ^ 18 := by
        have hlog8 : (Real.log G) ^ 8 ≤ G ^ 8 := pow_le_pow_left₀ hlogG_nn hlogG_le 8
        have hG8 : (1 : ℝ) ≤ G ^ 8 := one_le_pow₀ hG_ge1
        have hinner : ((S.k_tot : ℝ) + 2) * (Real.log G) ^ 8 +
            Real.log (C_umax / (S.c_min * S.fsp.u_min)) + S.C_mert ≤ C_mert_tot * G ^ 8 := by
          have h1 : ((S.k_tot : ℝ) + 2) * (Real.log G) ^ 8 ≤ ((S.k_tot : ℝ) + 2) * G ^ 8 :=
            mul_le_mul_of_nonneg_left hlog8 (by positivity)
          have h2 : Real.log (C_umax / (S.c_min * S.fsp.u_min)) ≤ |Real.log (C_umax / (S.c_min * S.fsp.u_min))| :=
            le_abs_self _
          have h3 : (|Real.log (C_umax / (S.c_min * S.fsp.u_min))| + S.C_mert) * 1 ≤
              (|Real.log (C_umax / (S.c_min * S.fsp.u_min))| + S.C_mert) * G ^ 8 :=
            mul_le_mul_of_nonneg_left hG8 (by have := S.hC_mert_pos; positivity)
          dsimp only [C_mert_tot]; linarith
        calc M_mert ≤ G ^ 10 * (C_mert_tot * G ^ 8) := mul_le_mul_of_nonneg_left hinner (by positivity)
          _ = C_mert_tot * G ^ 18 := by ring
      have hHent_le : H_ent ≤ C_Hent * G ^ 105 := by
        have h1 : (1 : ℝ) ≤ G ^ 105 := one_le_pow₀ hG_ge1
        have h2 : Real.log (((S.k_tot + S.r : ℕ) : ℝ) * S.M_max) ≤
            |Real.log (((S.k_tot + S.r : ℕ) : ℝ) * S.M_max)| := le_abs_self _
        have h3 := le_mul_of_one_le_right (abs_nonneg (Real.log (((S.k_tot + S.r : ℕ) : ℝ) * S.M_max))) h1
        have h4 : 0 ≤ |Real.log (2 * ((S.k_tot + S.r : ℕ) : ℝ) * S.M_max)| * G ^ 105 := by positivity
        dsimp only [H_ent, C_Hent]
        linarith only [cs.hH_norm_le, h2, h3, h4]
      have hCoth_le : C_oth ≤ C_oth_c * G ^ 115 := by
        have hG105 : (1 : ℝ) ≤ G ^ 105 := one_le_pow₀ hG_ge1
        have hG10 : (1 : ℝ) ≤ G ^ 10 := one_le_pow₀ hG_ge1
        have h1 : S.C_K + d_K * cs.H_norm ≤ (S.C_K + d_K) * G ^ 105 := by
          have hCK := le_mul_of_one_le_right S.hCK_pos.le hG105
          have hHn := mul_le_mul_of_nonneg_left cs.hH_norm_le hd_K_pos.le
          linarith only [hCK, hHn]
        have h2 : S.C_K + d_K * H_ent ≤ (S.C_K + d_K * C_Hent) * G ^ 105 := by
          have hCK := le_mul_of_one_le_right S.hCK_pos.le hG105
          have hHn := mul_le_mul_of_nonneg_left hHent_le hd_K_pos.le
          linarith only [hCK, hHn]
        have h3 : G ^ 10 + S.U ≤ (1 + S.U) * G ^ 10 := by
          have hU := le_mul_of_one_le_right S.hU_pos.le hG10
          linarith only [hU]
        have ht1 : ((S.k_tot + S.r : ℕ) : ℝ) * G ^ 10 * (S.C_K + d_K * cs.H_norm) ≤
            ((S.k_tot + S.r : ℕ) : ℝ) * (S.C_K + d_K) * G ^ 115 := by
          calc _ ≤ ((S.k_tot + S.r : ℕ) : ℝ) * G ^ 10 * ((S.C_K + d_K) * G ^ 105) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = ((S.k_tot + S.r : ℕ) : ℝ) * (S.C_K + d_K) * G ^ 115 := by ring
        have hge1_kr : (1 : ℝ) ≤ ((S.k_tot + S.r : ℕ) : ℝ) * S.M_max := by
          have h1' : (1 : ℝ) ≤ ((S.k_tot + S.r : ℕ) : ℝ) := by exact_mod_cast hkr_pos
          exact one_le_mul_of_one_le_of_one_le h1' S.hM_max_ge
        have ht2 : ((S.k_tot + S.r : ℕ) : ℝ) * (G ^ 10 + S.U) * (S.C_K + d_K * H_ent) ≤
            ((S.k_tot + S.r : ℕ) : ℝ) * (1 + S.U) * (S.C_K + d_K * C_Hent) * G ^ 115 := by
          have h2b : 0 ≤ S.C_K + d_K * H_ent := by
            have hHnn : 0 ≤ H_ent := add_nonneg cs.hH_norm_nn (Real.log_nonneg hge1_kr)
            have := S.hCK_pos; positivity
          calc _ ≤ ((S.k_tot + S.r : ℕ) : ℝ) * ((1 + S.U) * G ^ 10) * ((S.C_K + d_K * C_Hent) * G ^ 105) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) h2 h2b (by have := S.hU_pos; positivity)
            _ = ((S.k_tot + S.r : ℕ) : ℝ) * (1 + S.U) * (S.C_K + d_K * C_Hent) * G ^ 115 := by ring
        dsimp only [C_oth, C_oth_c]; linarith only [ht1, ht2]
      have hbracket_le : cs.err + δ_bg / cs.denom + C_oth ≤ (ε_err + 1 + C_oth_c) * G ^ 115 := by
        have hG115 : (1 : ℝ) ≤ G ^ 115 := one_le_pow₀ hG_ge1
        have hle1 : cs.err + δ_bg / cs.denom ≤ ε_err + 1 := by linarith only [hcs_err, hδ_div_le1]
        have hle2 := le_mul_of_one_le_right (show 0 ≤ ε_err + 1 by linarith only [hε_err_pos]) hG115
        linarith only [hle1, hle2, hCoth_le]
      have hM_nn : 0 ≤ M_mert := by
        have hpos_ratio : 1 ≤ C_umax / (S.c_min * S.fsp.u_min) := by
          rw [one_le_div (mul_pos S.c_min_pos S.fsp.hu_min)]
          have hc : S.c_min ≤ S.c_max := (S.c_min_le ⟨0, FrameGraphSetup.numLeaves_pos_aux pf⟩).trans
            (S.le_c_max ⟨0, FrameGraphSetup.numLeaves_pos_aux pf⟩)
          exact mul_le_mul hc S.fsp.hu_lt.le S.fsp.hu_min.le S.c_max_pos.le
        have hlog_nn := Real.log_nonneg hpos_ratio
        have := S.hC_mert_pos; positivity
      have hbracket_nn : 0 ≤ cs.err + δ_bg / cs.denom + C_oth := by
        have hge1 : 1 ≤ ((S.k_tot + S.r : ℕ) : ℝ) * S.M_max := by
          have h1' : (1 : ℝ) ≤ ((S.k_tot + S.r : ℕ) : ℝ) := by exact_mod_cast hkr_pos
          exact one_le_mul_of_one_le_of_one_le h1' S.hM_max_ge
        have hHnn : 0 ≤ H_ent := add_nonneg cs.hH_norm_nn (Real.log_nonneg hge1)
        have := cs.herr_nn; have := cs.hdenom_pos; have := S.hCK_pos; have := S.hU_pos; have := cs.hH_norm_nn
        positivity
      have hrem_div : err_rem ≤ C_rem_tot / G := by
        dsimp only [err_rem]
        rw [cs.hT_M_eq]
        have h1 : (K_0 / G ^ 300) * M_mert * (cs.err + δ_bg / cs.denom + C_oth) ≤
            (K_0 / G ^ 300) * (C_mert_tot * G ^ 18) * ((ε_err + 1 + C_oth_c) * G ^ 115) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM_le (by positivity)) hbracket_le hbracket_nn (by positivity)
        have h2 : (K_0 / G ^ 300) * (C_mert_tot * G ^ 18) * ((ε_err + 1 + C_oth_c) * G ^ 115) =
            C_rem_tot / G ^ 167 := by
          dsimp only [C_rem_tot]
          have h300 : G ^ 300 = G ^ 18 * G ^ 115 * G ^ 167 := by ring
          rw [h300]; field_simp [hG_pos.ne']
        have h3 : C_rem_tot / G ^ 167 ≤ C_rem_tot / G :=
          div_le_div_of_nonneg_left hC_rem_pos.le hG_pos (by
            calc G = G ^ 1 := (pow_one G).symm
              _ ≤ G ^ 167 := pow_le_pow_right₀ hG_ge1 (by norm_num))
        exact h1.trans (h2.le.trans h3)
      have hG_rem_ge : 2 * C_rem_tot / ε_tgt ≤ G := (le_max_right _ _).trans hG_rem'
      have h4 : C_rem_tot / G ≤ ε_tgt / 2 := by
        rw [div_le_iff₀ hG_pos]
        have := (div_le_iff₀ hε_tgt).mp hG_rem_ge
        linarith
      exact hrem_div.trans h4
    linarith
  -- Error 4: `herr_prior`
  have herr_prior :
      let H_ent_mix : ℝ := cs.H_norm + Real.log (2 * ((S.k_tot + S.r : ℕ) : ℝ) * S.M_max)
      let C_oth_mix : ℝ :=
        2 * (((S.k_tot + S.r : ℕ) : ℝ) * G ^ 10 * (S.C_K + d_K * cs.H_norm)) +
        ((S.k_tot + S.r : ℕ) : ℝ) * (G ^ 10 + S.U) * (S.C_K + d_K * H_ent_mix)
      W_V0 * ((G ^ 60 / cs.T_P) * (2 * cs.err + 2 * δ_bg / cs.denom + C_oth_mix)) ≤ ε_tgt := by
    intro H_ent_mix C_oth_mix
    have hHent_le : H_ent_mix ≤ C_Hent * G ^ 105 := by
      have h1 : (1 : ℝ) ≤ G ^ 105 := one_le_pow₀ hG_ge1
      have h2 : Real.log (2 * ((S.k_tot + S.r : ℕ) : ℝ) * S.M_max) ≤
          |Real.log (2 * ((S.k_tot + S.r : ℕ) : ℝ) * S.M_max)| := le_abs_self _
      have h3 := le_mul_of_one_le_right (abs_nonneg (Real.log (2 * ((S.k_tot + S.r : ℕ) : ℝ) * S.M_max))) h1
      have h4 : 0 ≤ |Real.log (((S.k_tot + S.r : ℕ) : ℝ) * S.M_max)| * G ^ 105 := by positivity
      dsimp only [H_ent_mix, C_Hent]
      linarith only [cs.hH_norm_le, h2, h3, h4]
    have hge1_2kr : (1 : ℝ) ≤ 2 * ((S.k_tot + S.r : ℕ) : ℝ) * S.M_max := by
      have h1' : (1 : ℝ) ≤ ((S.k_tot + S.r : ℕ) : ℝ) := by exact_mod_cast hkr_pos
      have h2' : (1 : ℝ) ≤ ((S.k_tot + S.r : ℕ) : ℝ) * S.M_max := one_le_mul_of_one_le_of_one_le h1' S.hM_max_ge
      linarith only [h2']
    have hCmix_le : C_oth_mix ≤ C_mix_c * G ^ 115 := by
      have hG105 : (1 : ℝ) ≤ G ^ 105 := one_le_pow₀ hG_ge1
      have hG10 : (1 : ℝ) ≤ G ^ 10 := one_le_pow₀ hG_ge1
      have h1 : S.C_K + d_K * cs.H_norm ≤ (S.C_K + d_K) * G ^ 105 := by
        have hCK := le_mul_of_one_le_right S.hCK_pos.le hG105
        have hHn := mul_le_mul_of_nonneg_left cs.hH_norm_le hd_K_pos.le
        linarith only [hCK, hHn]
      have h2 : S.C_K + d_K * H_ent_mix ≤ (S.C_K + d_K * C_Hent) * G ^ 105 := by
        have hCK := le_mul_of_one_le_right S.hCK_pos.le hG105
        have hHn := mul_le_mul_of_nonneg_left hHent_le hd_K_pos.le
        linarith only [hCK, hHn]
      have h3 : G ^ 10 + S.U ≤ (1 + S.U) * G ^ 10 := by
        have hU := le_mul_of_one_le_right S.hU_pos.le hG10
        linarith only [hU]
      have ht1 : 2 * (((S.k_tot + S.r : ℕ) : ℝ) * G ^ 10 * (S.C_K + d_K * cs.H_norm)) ≤
          2 * (((S.k_tot + S.r : ℕ) : ℝ) * (S.C_K + d_K)) * G ^ 115 := by
        calc _ ≤ 2 * (((S.k_tot + S.r : ℕ) : ℝ) * G ^ 10 * ((S.C_K + d_K) * G ^ 105)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by norm_num)
          _ = 2 * (((S.k_tot + S.r : ℕ) : ℝ) * (S.C_K + d_K)) * G ^ 115 := by ring
      have ht2 : ((S.k_tot + S.r : ℕ) : ℝ) * (G ^ 10 + S.U) * (S.C_K + d_K * H_ent_mix) ≤
          ((S.k_tot + S.r : ℕ) : ℝ) * (1 + S.U) * (S.C_K + d_K * C_Hent) * G ^ 115 := by
        have h2b : 0 ≤ S.C_K + d_K * H_ent_mix := by
          have hHnn : 0 ≤ H_ent_mix := add_nonneg cs.hH_norm_nn (Real.log_nonneg hge1_2kr)
          have := S.hCK_pos; positivity
        calc _ ≤ ((S.k_tot + S.r : ℕ) : ℝ) * ((1 + S.U) * G ^ 10) * ((S.C_K + d_K * C_Hent) * G ^ 105) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) h2 h2b (by have := S.hU_pos; positivity)
          _ = ((S.k_tot + S.r : ℕ) : ℝ) * (1 + S.U) * (S.C_K + d_K * C_Hent) * G ^ 115 := by ring
      dsimp only [C_oth_mix, C_mix_c]; linarith only [ht1, ht2]
    have hbracket_le : 2 * cs.err + 2 * δ_bg / cs.denom + C_oth_mix ≤ (2 * ε_err + 2 + C_mix_c) * G ^ 115 := by
      have hG115 : (1 : ℝ) ≤ G ^ 115 := one_le_pow₀ hG_ge1
      have hle1 : 2 * cs.err + 2 * δ_bg / cs.denom ≤ 2 * ε_err + 2 := by
        have h2d : 2 * δ_bg / cs.denom = 2 * (δ_bg / cs.denom) := by ring
        linarith only [hcs_err, hδ_div_le1, h2d]
      have hle2 := le_mul_of_one_le_right (show 0 ≤ 2 * ε_err + 2 by linarith only [hε_err_pos]) hG115
      linarith only [hle1, hle2, hCmix_le]
    have hbracket_nn : 0 ≤ 2 * cs.err + 2 * δ_bg / cs.denom + C_oth_mix := by
      have hHnn : 0 ≤ H_ent_mix := add_nonneg cs.hH_norm_nn (Real.log_nonneg hge1_2kr)
      have := cs.herr_nn; have := cs.hdenom_pos; have := S.hCK_pos; have := S.hU_pos; have := cs.hH_norm_nn
      positivity
    rw [cs.hT_P_eq]
    have h1 : W_V0 * ((G ^ 60 / G ^ 200) * (2 * cs.err + 2 * δ_bg / cs.denom + C_oth_mix)) ≤
        W_V0_p * ((G ^ 60 / G ^ 200) * ((2 * ε_err + 2 + C_mix_c) * G ^ 115)) :=
      mul_le_mul (le_max_right _ _) (mul_le_mul_of_nonneg_left hbracket_le (by positivity))
        (mul_nonneg (by positivity) hbracket_nn) hW_V0_p_pos.le
    have h2 : W_V0_p * ((G ^ 60 / G ^ 200) * ((2 * ε_err + 2 + C_mix_c) * G ^ 115)) =
        C_prior_tot / G ^ 25 := by
      dsimp only [C_prior_tot]
      have h200 : G ^ 200 = G ^ 60 * G ^ 115 * G ^ 25 := by ring
      rw [h200]; field_simp [hG_pos.ne']
    have hC_prior_pos : 0 < C_prior_tot :=
      mul_pos hW_V0_p_pos (by linarith only [hε_err_pos, hC_mix_pos])
    have h3 : C_prior_tot / G ^ 25 ≤ C_prior_tot / G :=
      div_le_div_of_nonneg_left hC_prior_pos.le hG_pos (by
        calc G = G ^ 1 := (pow_one G).symm
          _ ≤ G ^ 25 := pow_le_pow_right₀ hG_ge1 (by norm_num))
    have hG_pr_ge : C_prior_tot / ε_tgt ≤ G := (le_max_right _ _).trans hG_prior'
    have h4 : C_prior_tot / G ≤ ε_tgt := by
      rw [div_le_iff₀ hG_pos]
      have hpr := (div_le_iff₀ hε_tgt).mp hG_pr_ge
      linarith only [hpr]
    exact h1.trans (h2.le.trans (h3.trans h4))
  exact calibrated_of_calibratedSystem S hG_ge1 hδ_pos hMG cs
    hdisj hstrict hY_nonneg hA_ge2 hS0_lt hdiscr_lt hs_le1 hsM_le_sP hsP_le1
    hstab_leaf hstab_pkt hstab_tri
    herr_price herr_fee herr_old herr_prior herr_exchange herr_cold

end LargeGAsymptotics

end TwoBand.Volume
