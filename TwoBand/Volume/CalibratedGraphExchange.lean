import TwoBand.Volume.CalibratedGraphCore

/-!
# M3.10b · Calibrated Graph Exchange Bridge (`eq:D5exchange`, `calibrated_exchange_le`)

TheoremC-parametric assembly of the local triportal exchange lower bound (`eq:D5exchange`,
`spectral-main.tex` L13372–13476) on top of `TwoBand.Volume.CalibratedGraphCore`:

1. **Section 1 · Structural Helpers (`S_0` membership, band containment, `frameMFlag` row sums,
   `L_pkt_flat` alignment, and tap/strip monotonicity)**.
2. **Section 2 · Modular Per-Place Lab Exchange**:
   - `triportal_cap_gain_eq`: instantiates `TwoBand.Jets.thm_B4_triportal` at height `H_α`,
   - `triportal_afford_ext_lab`: upgrades `Q_Z` to `T_ext` via `D5PriorExchange.triportal_sub_afford_ext`
     (parametric over arbitrary `M_probe, A_0_probe`),
   - `triportal_supply_QZ_lab`: supplies `Q_Z` from `T_mix` via `PortalBridge.gets_triportal_{M,A0,sub}`
     and `cs.jet_supply_X_primed`,
   - `per_place_exchange_lab`: assembles all 7 hypotheses of `ReducedDepths.prod_exchange_warm_lower`.
3. **Section 3 · Global Exchange Theorem (`calibrated_exchange_le`)**:
   transfers via `ReducedDepths.prod_exchange_warm_lower`, averages over `l : Fin cs.L_star`
   using `cs.reserve_prefix_ext` and `Background.net_close`, sums weighted by `v.place.weight`
   over `v ∈ S.V_0`, and closes with `CalibratedGraphPrep.sum_triportal_main_ge`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Volume

open Real Filter Topology NumberField Matrix MeasureTheory
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.SpectralBound OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Beal.Jets.FlagOverlap
open TwoBand.Archimedean TwoBand.Calibration TwoBand.Calibration.Period
open TwoBand.Calibration.Period.Schedule.CorrectedRoute TwoBand.Jets
open TwoBand.Height TwoBand.Height.MetricFlag TwoBand.Core
open TwoBand.Calibration.TheoremC
open scoped BigOperators Classical OAI.NumberTheory.Beal.Jets

local instance {p : Nat.Primes} : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun hu => by
    have h1 : ‖((p.val : OC p) : ℂ_[p])‖ = 1 :=
      OAI.NumberTheory.Transcendence.Arith.Local.isUnit_iff_norm.mp hu
    have h2 : ((p.val : OC p) : ℂ_[p]) = (p.val : ℂ_[p]) := map_natCast (OC p).subtype p.val
    rw [h2] at h1
    exact (OAI.NumberTheory.Transcendence.Arith.Local.norm_p_lt_one p.val ℂ_[p]).ne h1⟩

local instance : Profiles := canonicalProfiles

/-! ## Section 1 · Structural Helpers -/

section ExchangeHelpers

variable {spec : TwoBandSpec} {pf : PresentedFrame spec}
  {a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)}
  {A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M))}

private lemma mem_S0_of_mem_V0 (S : FrameGraphSetup pf a A)
    {v : FinPlace (EM spec.base pf.M)} (hv : v ∈ S.V_0) :
    v.resPrime ∈ S.S_0 := by
  obtain ⟨p, hpS, hvp⟩ := Finset.mem_biUnion.mp hv
  have hres : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hvp)
  rwa [hres]

private lemma D_k_hi_le_D0_hi (S : FrameGraphSetup pf a A)
    (v : FinPlace (EM spec.base pf.M)) (m : Fin (S.K_p v)) :
    (S.D_k v m).hi ≤ (S.D₀ v).hi := by
  by_contra hgt
  push Not at hgt
  have hlt_m : (S.D_k v m).lo < (S.D_k v m).hi := (S.D_k v m).lt
  let u : ℝ := (max (S.D₀ v).hi (S.D_k v m).lo + (S.D_k v m).hi) / 2
  have hu_mem : u ∈ (S.D_k v m : Set ℝ) := by
    refine ⟨?_, ?_⟩
    · dsimp only [u]; linarith [le_max_right (S.D₀ v).hi (S.D_k v m).lo]
    · dsimp only [u]; linarith [max_lt hgt hlt_m]
  have hu_D0 : u ∈ (S.D₀ v : Set ℝ) := by
    rw [← S.hD_union v]
    exact Set.mem_iUnion.mpr ⟨m, hu_mem⟩
  have hu_gt : (S.D₀ v).hi < u := by
    dsimp only [u]; linarith [le_max_left (S.D₀ v).hi (S.D_k v m).lo, max_lt hgt hlt_m]
  linarith [hu_D0.2]

private lemma strip_rect_mono_band {p : Nat.Primes} (b : Budget p)
    {D₁ D₂ : Band} (hsub : (D₁ : Set ℝ) ⊆ (D₂ : Set ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    Strip.rect b D₁ t ≤ Strip.rect b D₂ t := by
  obtain ⟨ho, hc⟩ := (Strip.le_rect (b := b) (D := D₁) ht).mp le_rfl
  refine (Strip.le_rect (b := b) (D := D₂) ht).mpr ⟨?_, hc⟩
  intro r hr
  exact ho (fun hm => hr (hsub hm))

private lemma tap_read_dvd_le {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) [L.WindowLaws]
    {X : Type} [Finite X] [Nonempty X] {E : Env X}
    (c : Cut) (x : X → 𝓞 K) (hx : E.Typed c.I x)
    {m₁ m₂ : ℕ} (hdvd : m₁ ∣ m₂) (h : ℝ) :
    (Test.tap ⟨c, x, hx, m₁⟩ h).read L ≤ (Test.tap ⟨c, x, hx, m₂⟩ h).read L := by
  rw [Read.le_iff]
  intro W z hsees
  rw [Test.read_tap, Tap.read, World.sees_tapMod hx] at hsees ⊢
  exact ⟨hsees.1, hsees.2.dvd hdvd⟩

private lemma S_L_pkt_symm_eq_L_pkt_flat (S : FrameGraphSetup pf a A)
    (i₀ : Fin (Fintype.card pf.pres.ιP)) (j_flat : Fin (frameTotalRank pf)) :
    S.L_pkt i₀ ((coldToFlatEquiv pf).symm j_flat) = L_pkt_flat a S.ha_int i₀ j_flat := by
  apply Subtype.ext
  change (S.L_pkt i₀ ((coldToFlatEquiv pf).symm j_flat) : EM spec.base pf.M) =
    (L_pkt_flat a S.ha_int i₀ j_flat : EM spec.base pf.M)
  rw [S.hL_pkt i₀ ((coldToFlatEquiv pf).symm j_flat), L_pkt_flat_coe, pf.hframe_rows]
  congr 1; congr 1
  rw [← frameFlatEquiv_coldToFlatEquiv, Equiv.apply_symm_apply]

/-- Subtuple coordinate map `Fin (k_p + r) → Fin (k_tot + r)` selecting the `|ιP|` marked packet
rows followed by the `r` bottom coordinates in `frameFlatEquiv` order. -/
private def exchangeSubIdx (S : FrameGraphSetup pf a A) :
    Fin (Fintype.card pf.pres.ιP + frameTotalRank pf) → Fin (S.k_tot + S.r) :=
  Fin.addCases (motive := fun _ => Fin (S.k_tot + S.r))
    (fun i₀ => Fin.castAdd S.r (Fin.castAdd (S.r + S.r) i₀))
    (fun j_flat => Fin.natAdd S.k_tot ((coldToFlatEquiv pf).symm j_flat))

/-- Complementary coordinate map `Fin (r + r) → Fin (k_tot + r)` selecting the `2r` auxiliary
zero-order rows. -/
private def exchangeOtherIdx (S : FrameGraphSetup pf a A) :
    Fin (S.r + S.r) → Fin (S.k_tot + S.r) :=
  fun u => Fin.castAdd S.r (Fin.natAdd (Fintype.card pf.pres.ιP) u)

private lemma frameMFlag_pkt_row_eq (S : FrameGraphSetup pf a A)
    (v : FinPlace (EM spec.base pf.M)) (i₀ : Fin (Fintype.card pf.pres.ιP))
    (vec : Fin (S.k_tot + S.r) → 𝓞 (EM spec.base pf.M)) :
    ∑ j : Fin (S.k_tot + S.r),
      frameMFlag pf S.L_pkt A v (Fin.castAdd S.r (Fin.castAdd (S.r + S.r) i₀)) j * vec j =
    vec (exchangeSubIdx S (Fin.castAdd (frameTotalRank pf) i₀)) -
      ∑ j_flat : Fin (frameTotalRank pf),
        L_pkt_flat a S.ha_int i₀ j_flat * vec (exchangeSubIdx S (Fin.natAdd (Fintype.card pf.pres.ιP) j_flat)) := by
  let i_tot : Fin S.k_tot := Fin.castAdd (S.r + S.r) i₀
  rw [Fin.sum_univ_add]
  have h1 : ∑ j : Fin S.k_tot,
      frameMFlag pf S.L_pkt A v (Fin.castAdd S.r i_tot) (Fin.castAdd S.r j) * vec (Fin.castAdd S.r j) =
      vec (Fin.castAdd S.r i_tot) := by
    simp [frameMFlag, Matrix.reindex_apply, Matrix.fromBlocks, Matrix.one_apply]
  have h2 : ∑ j : Fin S.r,
      frameMFlag pf S.L_pkt A v (Fin.castAdd S.r i_tot) (Fin.natAdd S.k_tot j) * vec (Fin.natAdd S.k_tot j) =
      -(∑ j_flat : Fin (frameTotalRank pf),
        L_pkt_flat a S.ha_int i₀ j_flat * vec (exchangeSubIdx S (Fin.natAdd (Fintype.card pf.pres.ιP) j_flat))) := by
    rw [← Finset.sum_neg_distrib]
    rw [← Equiv.sum_comp (coldToFlatEquiv pf).symm]
    refine Finset.sum_congr rfl fun j_flat _ => ?_
    simp only [frameMFlag, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.of_apply, neg_mul]
    congr 1
    have hL : frameAugRowMat pf S.L_pkt A i_tot ((coldToFlatEquiv pf).symm j_flat) =
        S.L_pkt i₀ ((coldToFlatEquiv pf).symm j_flat) := by
      dsimp only [frameAugRowMat, i_tot]
      have hcast : finCongr (Nat.add_assoc (Fintype.card pf.pres.ιP) (frameRank pf) (frameRank pf)).symm
          (Fin.castAdd (frameRank pf + frameRank pf) i₀) =
          Fin.castAdd (frameRank pf) (Fin.castAdd (frameRank pf) i₀) := Fin.ext rfl
      rw [hcast, augmentedPacketMatrix, Matrix.of_apply, Fin.addCases_left, Fin.addCases_left]
    rw [hL, S_L_pkt_symm_eq_L_pkt_flat S i₀ j_flat]
    dsimp only [exchangeSubIdx]
    rw [Fin.addCases_right]
  rw [h1, h2, ← sub_eq_add_neg]
  dsimp only [exchangeSubIdx, i_tot]
  rw [Fin.addCases_left]

private lemma frameMFlag_flag_row_eq (S : FrameGraphSetup pf a A)
    (v : FinPlace (EM spec.base pf.M)) (j_flat : Fin (frameTotalRank pf))
    (vec : Fin (S.k_tot + S.r) → 𝓞 (EM spec.base pf.M)) :
    ∑ j : Fin (S.k_tot + S.r),
      frameMFlag pf S.L_pkt A v (Fin.natAdd S.k_tot ((coldToFlatEquiv pf).symm j_flat)) j * vec j =
    ∑ l_flat : Fin (frameTotalRank pf),
      frameFlagMatFlat pf v j_flat l_flat *
        vec (exchangeSubIdx S (Fin.natAdd (Fintype.card pf.pres.ιP) l_flat)) := by
  let j_cold : Fin S.r := (coldToFlatEquiv pf).symm j_flat
  rw [Fin.sum_univ_add]
  have h1 : ∑ j : Fin S.k_tot,
      frameMFlag pf S.L_pkt A v (Fin.natAdd S.k_tot j_cold) (Fin.castAdd S.r j) * vec (Fin.castAdd S.r j) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [frameMFlag, Matrix.reindex_apply, Matrix.fromBlocks]
  have h2 : ∑ j : Fin S.r,
      frameMFlag pf S.L_pkt A v (Fin.natAdd S.k_tot j_cold) (Fin.natAdd S.k_tot j) * vec (Fin.natAdd S.k_tot j) =
      ∑ l_flat : Fin (frameTotalRank pf),
        frameFlagMatFlat pf v j_flat l_flat *
          vec (exchangeSubIdx S (Fin.natAdd (Fintype.card pf.pres.ιP) l_flat)) := by
    rw [← Equiv.sum_comp (coldToFlatEquiv pf).symm]
    refine Finset.sum_congr rfl fun l_flat _ => ?_
    simp only [frameMFlag, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂]
    rw [coldFlagMat_eq_submatrix_flat pf v, Matrix.submatrix_apply]
    dsimp only [j_cold, exchangeSubIdx]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Fin.addCases_right]
  rw [h1, zero_add, h2]

private lemma h_flag_coldSymm_eq_flat (S : FrameGraphSetup pf a A)
    (v : FinPlace (EM spec.base pf.M)) (j_flat : Fin (frameTotalRank pf)) :
    S.h_flag v (Fin.natAdd S.k_tot ((coldToFlatEquiv pf).symm j_flat)) =
      S.t_h (frameYBlock pf j_flat) + frameFlagWeightsFlat S.fsp v j_flat := by
  simp only [FrameGraphSetup.h_flag, Fin.addCases_right]
  rw [← frameYBlock_coldToFlatEquiv pf ((coldToFlatEquiv pf).symm j_flat),
    coldFlagWeight_eq_flat S.fsp v ((coldToFlatEquiv pf).symm j_flat),
    Equiv.apply_symm_apply]

private lemma sees_shifted_read_iff_gets {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X Y : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {A : ∀ i, Env (X i)} {I : Sector} {g : ∀ i, X i → Y i}
    (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (P : BProbe L I Y) (d : ℝ) (W : World L) (z : W.Val X) :
    W.Sees (((P.raw.shift (up d)).focus I 0).read (A := A) g) z ↔
      W.Assigns A z ∧ Gets W (Cut.full I) d P (fun i w => g i (z i w)) :=
  World.sees_read hg

/-- Helper converting a shifted/focused `downTuple`-pulled `BProbe.tap` reading back into
per-coordinate `HasTapMod` readings modulo `Q_mod` at height `d + H`. -/
private lemma hasTapMod_of_gets_downTuple_tap {K : Type} [Field K] [NumberField K]
    {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
    {α : Type} [Finite α] {c : Cut} {d H : ℝ} (hd : 0 ≤ d) (hH : 0 ≤ H)
    {Q_mod N_mod : ℕ} [NeZero Q_mod] [NeZero N_mod] (h_dvd : Q_mod ∣ N_mod)
    {x : α → W.Val (fun _ => 𝓞 K)}
    (hbasal : ∀ a : α, W.HasTapMod c d 0 (x a))
    (hgets : Gets W c d ((BProbe.tap H).pull (downTuple (K := K) (α := α) h_dvd))
      (reduceTuple N_mod W x)) :
    ∀ a : α, W.HasTapMod c (d + H) Q_mod (x a) := by
  rw [gets_pull hd (basal hbasal N_mod)] at hgets
  have hcomp : (fun i w => downTuple (K := K) (α := α) h_dvd i (reduceTuple N_mod W x i w)) =
      reduceTuple Q_mod W x := by
    funext i w a
    exact reduce_modO h_dvd (x a i w)
  rw [hcomp] at hgets
  unfold Gets at hgets
  rw [raw_tap hH, Probe.shift_tap, add_comm, ← up_add] at hgets
  have hpi : ∀ a : α, W.Has (Probe.mask c.J 0 (up (d + H))) (fun i w => modO Q_mod (x a i w)) :=
    (World.has_mask_pi (X := fun _ _ => ModO K Q_mod) c.le _).mp hgets
  intro a
  exact (World.hasTapMod_iff_mod (hbasal a).typed (hbasal a).floor).mpr (hpi a)

end ExchangeHelpers

/-! ## Section 2 · Modular Per-Place Lab Exchange -/

section PerPlaceExchange

variable {spec : TwoBandSpec} {pf : PresentedFrame spec}
  {a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)}
  {A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M))}

/-- Local triportal probe definitions at place `v`, lab `L`, budget `b`, moduli `(P_L, m', l_ex)`,
and height `H` (kept as `def`s rather than `abbrev`s so `isDefEq`/`whnf` stay fast). -/
private def triBPreSub {v : FinPlace (EM spec.base pf.M)} {κ : ℝ} (L : ScaledModel v κ)
    (I : Sector) (P_L m' : ℕ) [NeZero P_L] [NeZero m'] (H : ℝ) :
    BProbe L.series I (fun _ => Fin (Fintype.card pf.pres.ιP + frameTotalRank pf) → ModO (EM spec.base pf.M) (P_L * m')) :=
  (BProbe.tap H).pull (downTuple (dvd_mul_right P_L m'))

private def triMProbe (S : FrameGraphSetup pf a A) {v : FinPlace (EM spec.base pf.M)} {κ : ℝ}
    (L : ScaledModel v κ) [L.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)
    (I : Sector) (P_L m' : ℕ) [NeZero P_L] [NeZero m'] (hd_b : v.resPrime.val ^ b.n ∣ m') (H : ℝ) :
    BProbe L.series I (fun _ => Fin (Fintype.card pf.pres.ιP + frameTotalRank pf) → ModO (EM spec.base pf.M) (P_L * m')) :=
  let J_p (i : Fin (Fintype.card pf.pres.ιP)) :
      BProbe L.series I (fun _ => ModO (EM spec.base pf.M) (v.resPrime.val ^ b.n)) :=
    Finset.univ.sup fun m : Fin (S.K_p v) =>
      (Finset.univ.filter fun a_idx : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ) =>
          0 < (framePortalReqI S.fsp v (S.pieceAt v) m i).order a_idx).sup fun a_idx =>
        ((buildFrame L b hκ).jet I
          ((framePortalReqI S.fsp v (S.pieceAt v) m i).slot a_idx)
          ((framePortalReqI S.fsp v (S.pieceAt v) m i).order a_idx)
          (Strip.rect b (S.D_k v m) H)).pull (fun j => (Build.lit L b j).toAddMonoidHom)
  (Finset.univ.sup fun i : Fin (Fintype.card pf.pres.ιP) =>
    (J_p i).pull (fun _ => Pi.evalAddMonoidHom _ (Fin.castAdd (frameTotalRank pf) i))).pull
    (downTuple (hd_b.trans (dvd_mul_left m' P_L)))

private def triA0Probe (S : FrameGraphSetup pf a A) {v : FinPlace (EM spec.base pf.M)} {κ : ℝ}
    (L : ScaledModel v κ) (I : Sector) (P_L m' : ℕ) [NeZero P_L] [NeZero m'] :
    BProbe L.series I (fun _ => Fin (Fintype.card pf.pres.ιP + frameTotalRank pf) → ModO (EM spec.base pf.M) (P_L * m')) :=
  let w' : Fin (frameTotalRank pf) → ℝ := fun j => S.t_h (frameYBlock pf j) + frameFlagWeightsFlat S.fsp v j
  let w_all : Fin (Fintype.card pf.pres.ιP + frameTotalRank pf) → ℝ := Fin.addCases (fun _ => S.U) w'
  (Finset.univ.sup fun a_idx : Fin (Fintype.card pf.pres.ιP + frameTotalRank pf) =>
    (BProbe.tap (w_all a_idx)).pull (fun _ => Pi.evalAddMonoidHom _ a_idx)).pull
    (fun _ => portalCoord (L_pkt_flat a S.ha_int) (frameFlagMatFlat pf v) (P_L * m'))

private def triTExtProbe (S : FrameGraphSetup pf a A) {v : FinPlace (EM spec.base pf.M)} {κ : ℝ}
    (L : ScaledModel v κ) (I : Sector) (P_L m' l_ex : ℕ) [NeZero P_L] [NeZero m']
    (hl_div : v.resPrime.val ^ l_ex ∣ m') :
    BProbe L.series I (fun _ => Fin (Fintype.card pf.pres.ιP + frameTotalRank pf) → ModO (EM spec.base pf.M) (P_L * m')) :=
  (BProbe.tap S.U).pull (downTuple (mul_dvd_mul_left P_L hl_div))

private def triQProbe (S : FrameGraphSetup pf a A) {v : FinPlace (EM spec.base pf.M)} {κ : ℝ}
    (L : ScaledModel v κ) [L.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)
    (I : Sector) (P_L m' l_ex : ℕ) [NeZero P_L] [NeZero m']
    (hd_b : v.resPrime.val ^ b.n ∣ m') (hl_div : v.resPrime.val ^ l_ex ∣ m') (H : ℝ) :
    BProbe L.series I (fun _ => Fin (Fintype.card pf.pres.ιP + frameTotalRank pf) → ModO (EM spec.base pf.M) (P_L * m')) :=
  let bp := triBPreSub (pf := pf) L I P_L m' H
  ((bp ⊔ triMProbe S L hκ b I P_L m' hd_b H) ⊓ (bp ⊔ triA0Probe S L I P_L m')) ⊓
    (bp ⊔ triTExtProbe S L I P_L m' l_ex hl_div)

/-- Step 2a: Exact capacity gain `(triQProbe ...).cap - (triBPreSub ...).cap = Pi_v`
from `TwoBand.Jets.thm_B4_triportal`. -/
private lemma triportal_cap_gain_eq (S : FrameGraphSetup pf a A)
    {v : FinPlace (EM spec.base pf.M)} (hv : v ∈ S.V_0) {κ : ℝ} (hκ : 0 < κ)
    (L : ScaledModel v κ) (b : Budget v.resPrime) (I : Sector)
    (P_L m' : ℕ) [NeZero P_L] [NeZero m']
    (hd_b : v.resPrime.val ^ b.n ∣ m') (hl_div : v.resPrime.val ^ S.l_extra v ∣ m')
    {H : ℝ} (hU_le_H : S.U ≤ H) (hle_H : (S.D₀ v).hi * H ≤ b.energy)
    (hprec : ∀ (m : Fin (S.K_p v)) (i : Fin (Fintype.card pf.pres.ιP))
        (a_idx : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ)),
        0 < (framePortalReqI S.fsp v (S.pieceAt v) m i).order a_idx →
        ((framePortalReqI S.fsp v (S.pieceAt v) m i).slot a_idx).1 ≤ b.shifts ∧
        2 * (framePortalReqI S.fsp v (S.pieceAt v) m i).order a_idx ≤ b.n ∧
        ∃ n_p : ℕ, (framePortalReqI S.fsp v (S.pieceAt v) m i).order a_idx + n_p - 1 ≤ b.n ∧
          (v.resPrime.val : ℝ) ^ ((framePortalReqI S.fsp v (S.pieceAt v) m i).slot a_idx).1 *
            ((S.D_k v m).hi * H) ≤ (n_p : ℝ) * Real.log v.resPrime.val)
    (hstab : ∀ m : Fin (S.K_p v),
      (∑ i : Fin (Fintype.card pf.pres.ιP),
        @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
          (framePortalReqI S.fsp v (S.pieceAt v) m i).slot
          (fun a => ((framePortalReqI S.fsp v (S.pieceAt v) m i).order a : ℝ))) +
      (valDomainOC v.resPrime).val (P_L : OC v.resPrime) *
        (∑ i : Fin (Fintype.card pf.pres.ιP),
          ∑ a : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
            ((framePortalReqI S.fsp v (S.pieceAt v) m i).order a : ℝ) *
              ((v.resPrime.val : ℝ) ^ ((framePortalReqI S.fsp v (S.pieceAt v) m i).slot a).1)⁻¹) <
      (S.D_k v m).lo * (H - S.U)) :
    let L_row_f := L_pkt_flat a S.ha_int
    let B_h (blk : Fin (frameNumBlocks pf)) : ℝ :=
      ∑ m : Fin (S.K_p v), (totalOrder (framePortalReqLead S.fsp a S.ha_int S.hclearR v (S.pieceAt v) m blk) : ℝ) * (S.D_k v m).len
    let D_v_h (blk : Fin (frameNumBlocks pf)) : ℝ :=
      ∑ m : Fin (S.K_p v), ∫ u in (S.D_k v m : Set ℝ),
        localColength (framePortalReqLead S.fsp a S.ha_int S.hclearR v (S.pieceAt v) m blk)
          ((framePortal_triportal_hyps S.fsp a S.ha_ne S.ha_int S.hC_pos S.hclearSym S.hclearR v (S.pieceAt v) m).2.2.2.2.2.2.2.2.2.2.2.2 blk)
          (fun j => u * frameFlagWeightsFlat S.fsp v (frameFlatBlockEquiv S.fsp blk j).1) * u⁻¹ ∂logHaar
    let D_mult_v : ℝ :=
      ∑ m : Fin (S.K_p v), (S.D_k v m).width *
        ∑ τ ∈ framePortalSChg pf v (S.S_max v), ((v.resPrime.val : ℝ) ^ τ.1)⁻¹ *
          ∑ idx : Fin (framePortalBTop S.fsp),
            (valDomainOC v.resPrime).val
              (filteredRowDet (fun x y : {x : (_ : Fin (Fintype.card pf.pres.ιP)) ×
                  (Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ)) //
                  (reqGr (framePortalReqI S.fsp v (S.pieceAt v) m) L_row_f (frameFlagMatInvFlat pf v)).slot x = τ ∧
                  idx.1 + 1 ≤ (reqGr (framePortalReqI S.fsp v (S.pieceAt v) m) L_row_f (frameFlagMatInvFlat pf v)).order x} =>
                evOC (p := v.resPrime) (K := EM spec.base pf.M) τ.1 τ.2
                  (framePortalMChg S.fsp a S.hclearR v (S.pieceAt v) m x.1 y.1)))
    let C_v_sum : ℝ :=
      ∑ j : Fin (Fintype.card pf.pres.ιP), ∑ m : Fin (S.K_p v), (S.D_k v m).width *
        @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
          (framePortalReqI S.fsp v (S.pieceAt v) m j).slot
          (fun a => ((framePortalReqI S.fsp v (S.pieceAt v) m j).order a : ℝ))
    (triQProbe S L hκ b I P_L m' (S.l_extra v) hd_b hl_div H).cap -
        (triBPreSub (pf := pf) L I P_L m' H).cap =
      (∑ blk : Fin (frameNumBlocks pf), (S.t_h blk * B_h blk + D_v_h blk)) - D_mult_v - C_v_sum := by
  let _ : LinearOrder (Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ)) := S.instLO v
  have hhyps := fun m =>
    framePortal_triportal_hyps S.fsp a S.ha_ne S.ha_int S.hC_pos S.hclearSym S.hclearR v (S.pieceAt v) m
  have hD_union' : (⋃ m ∈ (Finset.univ : Finset (Fin (S.K_p v))), (S.D_k v m : Set ℝ)) = (S.D₀ v : Set ℝ) := by
    simpa using S.hD_union v
  exact thm_B4_triportal L hκ b I (S.hD₀ v) (S.D_k v) (S.hD_disj v) hD_union'
    (framePortalReqI S.fsp v (S.pieceAt v))
    (fun m => (hhyps m).1) (fun m => (hhyps m).2.1)
    (L_pkt_flat a S.ha_int) (frameFlagMatFlat pf v) (frameFlagMatInvFlat pf v)
    (frameFlagMatFlat_mul_inv pf v) (frameFlagMatInvFlat_mul pf v)
    (frameYBlock pf) (fun blk => (frameBlocks S.fsp blk).rank) (frameFlatBlockEquiv S.fsp)
    S.t_h (frameFlagWeightsFlat S.fsp v) S.hU_pos hU_le_H
    (fun j => (S.ht_flag_bounds v hv j).1) (fun j => (S.ht_flag_bounds v hv j).2)
    hle_H hprec P_L m' (S.l_extra v) hd_b hl_div
    (S.τSet v) (S.J_max v) (S.n_U v) (S.hJ_pos v) (S.hJ_cover v) (S.hn_U v) (S.hl_digits v)
    hstab
    (framePortalReqNew S.fsp a S.ha_int S.hclearR v (S.pieceAt v))
    (fun m => (hhyps m).2.2.1) (fun m => (hhyps m).2.2.2.1) (fun m => (hhyps m).2.2.2.2.1)
    (fun _ => framePortalSChg pf v (S.S_max v))
    (fun m => (hhyps m).2.2.2.2.2.1)
    (framePortalMChg S.fsp a S.hclearR v (S.pieceAt v))
    (fun m => (hhyps m).2.2.2.2.2.2.1) (fun m => (hhyps m).2.2.2.2.2.2.2.1)
    (fun _ _ => framePortalBTop S.fsp)
    (fun m => (hhyps m).2.2.2.2.2.2.2.2.1) (fun m => (hhyps m).2.2.2.2.2.2.2.2.2.1)
    (framePortalReqBlock S.fsp (S.pieceAt v))
    (fun m => (hhyps m).2.2.2.2.2.2.2.2.2.2.1)
    (framePortalReqLead S.fsp a S.ha_int S.hclearR v (S.pieceAt v))
    (fun m => (hhyps m).2.2.2.2.2.2.2.2.2.2.2.1) (fun m => (hhyps m).2.2.2.2.2.2.2.2.2.2.2.2)
    (S.hgap_U v hv) (S.hgap_blocks v hv)

/-- Step 2b: Extended-prefix `Afford` upgrade `Afford (T_ext.read L) Q_Z (ell_F - ell_Q)`,
parametric over arbitrary `Q_α` satisfying `Q_α ≤ F_sub` and `(Q_α).cap - (b_pre_sub).cap = Pi_v`. -/
private lemma triportal_afford_ext_lab (S : FrameGraphSetup pf a A)
    {slack G : ℝ}
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    (a_Z : Test (EM spec.base pf.M) cs.A_Z)
    {v : FinPlace (EM spec.base pf.M)} (l : Fin cs.L_star)
    (L : ScaledModel v cs.κ₀)
    (m' : ℕ) [NeZero (cs.P_mod l.val)] [NeZero (cs.P_mod (l.val + S.l_extra v))] [NeZero m']
    (hExt_m : cs.P_mod (l.val + S.l_extra v) ∣ cs.P_mod l.val * m')
    (Q_α : cs.A_idx → BProbe L.series cs.I₀
      (fun _ => Fin (Fintype.card pf.pres.ιP + frameTotalRank pf) → ModO (EM spec.base pf.M) (cs.P_mod l.val * m')))
    (hQF_α : ∀ α : cs.A_idx,
      Q_α α ≤ (BProbe.tap (L := L.series) (I := cs.I₀) (cs.T_P - cs.d_α α)).pull
        (downTuple (K := EM spec.base pf.M) (α := Fin (Fintype.card pf.pres.ιP + frameTotalRank pf)) hExt_m))
    (Pi_v : ℝ)
    (hQ_cap : ∀ α : cs.A_idx,
      (Q_α α).cap - (triBPreSub (pf := pf) L cs.I₀ (cs.P_mod l.val) m' (cs.T_P - cs.d_α α)).cap = Pi_v) :
    let P_L := cs.P_mod l.val
    let P_ext := cs.P_mod (l.val + S.l_extra v)
    let T_Z : Test (EM spec.base pf.M) cs.A_Z := a_Z + cs.T_base_Z l.val
    let T_ext : Test (EM spec.base pf.M) cs.A_Z := a_Z + cs.T_base_Z (l.val + S.l_extra v)
    let g_sub (p : cs.A_idx × Fin cs.b_batch) :
        ∀ _ : L.ι, cs.EnvZ_ty → (Fin (Fintype.card pf.pres.ιP + frameTotalRank pf) → ModO (EM spec.base pf.M) (P_L * m')) :=
      fun _ w i => modO (P_L * m') (cs.z_prime (exchangeSubIdx S i) p.1 p.2 w)
    let Q_Z : Read L.series (fun _ => cs.A_Z) :=
      T_Z.read L ⊔ Finset.univ.sup fun p : cs.A_idx × Fin cs.b_batch =>
        (((Q_α p.1).raw.shift (up (cs.d_α p.1))).focus cs.I₀ 0).read (g_sub p)
    let ell_Q : ℝ := cs.denom * Pi_v
    let ell_F : ℝ := cs.denom * (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
      Real.log ((P_ext : ℝ) / (P_L : ℝ)) * (cs.T_P - cs.d_bar))
    Afford (T_ext.read L) Q_Z (ell_F - ell_Q) := by
  intro P_L P_ext T_Z T_ext g_sub Q_Z ell_Q ell_F
  let l_ex : ℕ := S.l_extra v
  have hPL_pos : 0 < P_L := cs.hP_mod_pos l.val
  have hPext_pos : 0 < P_ext := cs.hP_mod_pos (l.val + l_ex)
  have hPL_dvd_ext : P_L ∣ P_ext := cs.hP_mod_dvd l.val l_ex
  have : NeZero (P_L * m') := ⟨mul_ne_zero hPL_pos.ne' (NeZero.ne m')⟩
  let H_α (α : cs.A_idx) : ℝ := cs.T_P - cs.d_α α
  have hH_pos : ∀ α : cs.A_idx, 0 < H_α α := fun α =>
    lt_of_lt_of_le S.hU_pos (by dsimp only [H_α]; linarith [cs.hd_α_le α])
  let b_pre_sub (α : cs.A_idx) :
      BProbe L.series cs.I₀ (fun _ => Fin (Fintype.card pf.pres.ιP + frameTotalRank pf) → ModO (EM spec.base pf.M) (P_L * m')) :=
    triBPreSub (pf := pf) L cs.I₀ P_L m' (H_α α)
  let F_sub (α : cs.A_idx) :
      BProbe L.series cs.I₀ (fun _ => Fin (Fintype.card pf.pres.ιP + frameTotalRank pf) → ModO (EM spec.base pf.M) (P_L * m')) :=
    (BProbe.tap (H_α α)).pull (downTuple hExt_m)
  let b_pre_other (α : cs.A_idx) :
      BProbe L.series cs.I₀ (fun _ => Fin (S.r + S.r) → ModO (EM spec.base pf.M) (P_L * m')) :=
    (BProbe.tap (H_α α)).pull (downTuple (dvd_mul_right P_L m'))
  let F_other (α : cs.A_idx) :
      BProbe L.series cs.I₀ (fun _ => Fin (S.r + S.r) → ModO (EM spec.base pf.M) (P_L * m')) :=
    (BProbe.tap (H_α α)).pull (downTuple hExt_m)
  let g_other (p : cs.A_idx × Fin cs.b_batch) :
      ∀ _ : L.ι, cs.EnvZ_ty → (Fin (S.r + S.r) → ModO (EM spec.base pf.M) (P_L * m')) :=
    fun _ w u => modO (P_L * m') (cs.z_prime (exchangeOtherIdx S u) p.1 p.2 w)
  have hg_sub : ∀ p : cs.A_idx × Fin cs.b_batch, ∀ᶠ i : L.ι in L.U, cs.A_Z.Typed cs.I₀ (g_sub p i) :=
    fun p => Eventually.of_forall fun _ _ _ h0 => funext fun a_idx =>
      congrArg (modO (P_L * m')) (cs.hz_prime_typed (exchangeSubIdx S a_idx) p.1 p.2 h0)
  have hg_other : ∀ p : cs.A_idx × Fin cs.b_batch, ∀ᶠ i : L.ι in L.U, cs.A_Z.Typed cs.I₀ (g_other p i) :=
    fun p => Eventually.of_forall fun _ _ _ h0 => funext fun u =>
      congrArg (modO (P_L * m')) (cs.hz_prime_typed (exchangeOtherIdx S u) p.1 p.2 h0)
  let F_sub_read (p : cs.A_idx × Fin cs.b_batch) : Read L.series (fun _ => cs.A_Z) :=
    (((F_sub p.1).raw.shift (up (cs.d_α p.1))).focus cs.I₀ 0).read (g_sub p)
  let F_other_read (p : cs.A_idx × Fin cs.b_batch) : Read L.series (fun _ => cs.A_Z) :=
    (((F_other p.1).raw.shift (up (cs.d_α p.1))).focus cs.I₀ 0).read (g_other p)
  let b_other_read (p : cs.A_idx × Fin cs.b_batch) : Read L.series (fun _ => cs.A_Z) :=
    (((b_pre_other p.1).raw.shift (up (cs.d_α p.1))).focus cs.I₀ 0).read (g_other p)
  have hb_other_le : ∀ p : cs.A_idx × Fin cs.b_batch, b_other_read p ≤ T_Z.read L := fun ⟨α, d⟩ => by
    rw [Read.le_iff]
    intro W z hsees
    have hsees_base : W.Sees ((cs.T_base_Z l.val).read L) z :=
      (Read.le_iff.mp (by dsimp only [T_Z]; rw [Test.read_add]; exact le_sup_right)) W z hsees
    have hsees_pref : W.Sees ((cs.T_pref_Z l.val).read L) z :=
      (Read.le_iff.mp (by rw [cs.hT_base_Z_eq l.val]; simp only [Test.read_add]; exact le_sup_right.trans le_sup_left)) W z hsees_base
    have hsees_basal : W.Sees (cs.T_basal_Z.read L) z :=
      (Read.le_iff.mp (by rw [cs.hT_base_Z_eq l.val]; simp only [Test.read_add]; exact le_sup_right)) W z hsees_base
    have hz_basal : ∀ u : Fin (S.r + S.r),
        W.HasTapMod (Cut.full cs.I₀) (cs.d_α α) 0 (fun n w => cs.z_prime (exchangeOtherIdx S u) α d (z n w)) := fun u => by
      have hle : (Test.tap ⟨Cut.full cs.I₀, cs.z_prime (exchangeOtherIdx S u) α d,
          cs.hz_prime_typed (exchangeOtherIdx S u) α d, 0⟩ (cs.d_α α)).read L ≤ cs.T_basal_Z.read L := by
        rw [cs.hT_basal_Z_eq]; simp_rw [Test.read_sum]
        exact Finset.le_sup_of_le (Finset.mem_univ (exchangeOtherIdx S u))
          (Finset.le_sup_of_le (Finset.mem_univ α) (Finset.le_sup_of_le (Finset.mem_univ d) le_rfl))
      have ht := (Read.le_iff.mp hle) W z hsees_basal
      rw [Test.read_tap, Tap.read, World.sees_tapMod (cs.hz_prime_typed _ _ _)] at ht
      exact ht.2
    have hz_pre : ∀ u : Fin (S.r + S.r),
        W.HasTapMod (Cut.full cs.I₀) (cs.d_α α + H_α α) P_L
          (fun n w => cs.z_prime (exchangeOtherIdx S u) α d (z n w)) := fun u => by
      have hTP : cs.d_α α + H_α α = cs.T_P := by dsimp only [H_α]; ring
      rw [hTP]
      have hle : (Test.tap ⟨Cut.full cs.I₀, cs.z_prime (exchangeOtherIdx S u) α d,
          cs.hz_prime_typed (exchangeOtherIdx S u) α d, P_L⟩ cs.T_P).read L ≤ (cs.T_pref_Z l.val).read L := by
        rw [cs.hT_pref_Z_eq l.val]; simp_rw [Test.read_sum]
        exact Finset.le_sup_of_le (Finset.mem_univ (exchangeOtherIdx S u))
          (Finset.le_sup_of_le (Finset.mem_univ α) (Finset.le_sup_of_le (Finset.mem_univ d) le_rfl))
      have ht := (Read.le_iff.mp hle) W z hsees_pref
      rw [Test.read_tap, Tap.read, World.sees_tapMod (cs.hz_prime_typed _ _ _)] at ht
      exact ht.2
    dsimp only [b_other_read]
    rw [sees_shifted_read_iff_gets (hg_other (α, d))]
    exact ⟨hsees.assigns, gets_downTuple_tap (c := Cut.full cs.I₀) (cs.hd_α_nn α) (hH_pos α).le (dvd_mul_right P_L m') hz_basal hz_pre⟩
  let gap_p (p : cs.A_idx × Fin cs.b_batch) : ℝ :=
    cs.I₀.mass * (((F_sub p.1).cap + (F_other p.1).cap) -
      ((b_pre_sub p.1).cap + (b_pre_other p.1).cap) - ((Q_α p.1).cap - (b_pre_sub p.1).cap))
  have haff_p : ∀ p : cs.A_idx × Fin cs.b_batch,
      Afford (F_sub_read p ⊔ F_other_read p) Q_Z (gap_p p) := fun p => by
    have hboF : b_pre_other p.1 ≤ F_other p.1 :=
      downTuple_tap_le hPL_dvd_ext hExt_m (hH_pos p.1).le le_rfl
    have hstep := triportal_sub_afford_ext (c := Cut.full cs.I₀) (hg_sub p) (hg_other p)
      (b_pre_sub := b_pre_sub p.1) (hQF_α p.1) hboF (cs.d_α p.1)
    refine hstep.mono le_rfl (sup_le ?_ ?_)
    · exact le_sup_of_le_right (Finset.le_sup
        (f := fun q : cs.A_idx × Fin cs.b_batch =>
          (((Q_α q.1).raw.shift (up (cs.d_α q.1))).focus cs.I₀ 0).read (g_sub q))
        (Finset.mem_univ p))
    · exact (hb_other_le p).trans le_sup_left
  have haff_all : Afford ((Finset.univ.sup fun p => F_sub_read p ⊔ F_other_read p) ⊔ Q_Z) Q_Z
      (∑ p : cs.A_idx × Fin cs.b_batch, gap_p p) :=
    Afford.attach (Afford.sum haff_p)
  have hsum_gap : ∑ p : cs.A_idx × Fin cs.b_batch, gap_p p = ell_F - ell_Q := by
    have hterm : ∀ p : cs.A_idx × Fin cs.b_batch,
        gap_p p = cs.I₀.mass *
          ((cs.T_P - cs.d_α p.1) * (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
            Real.log ((P_ext : ℝ) / (P_L : ℝ))) - Pi_v) := fun ⟨α, d⟩ => by
      dsimp only [gap_p]
      rw [hQ_cap α]
      have hcF1 : (F_sub α).cap = H_α α * ((Fintype.card pf.pres.ιP + frameTotalRank pf : ℕ) : ℝ) *
          (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * Real.log (P_ext : ℝ) := by
        dsimp only [F_sub]
        rw [cap_downTuple_tap (L := L.series) (K := EM spec.base pf.M)
          (α := Fin (Fintype.card pf.pres.ιP + frameTotalRank pf)) (I := cs.I₀) hExt_m (hH_pos α).le,
          Fintype.card_fin]
      have hcF2 : (F_other α).cap = H_α α * ((S.r + S.r : ℕ) : ℝ) *
          (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * Real.log (P_ext : ℝ) := by
        dsimp only [F_other]
        rw [cap_downTuple_tap (L := L.series) (K := EM spec.base pf.M)
          (α := Fin (S.r + S.r)) (I := cs.I₀) hExt_m (hH_pos α).le,
          Fintype.card_fin]
      have hcb1 : (b_pre_sub α).cap = H_α α * ((Fintype.card pf.pres.ιP + frameTotalRank pf : ℕ) : ℝ) *
          (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * Real.log (P_L : ℝ) := by
        dsimp only [b_pre_sub, triBPreSub]
        rw [cap_downTuple_tap (L := L.series) (K := EM spec.base pf.M)
          (α := Fin (Fintype.card pf.pres.ιP + frameTotalRank pf)) (I := cs.I₀) (dvd_mul_right P_L m') (hH_pos α).le,
          Fintype.card_fin]
      have hcb2 : (b_pre_other α).cap = H_α α * ((S.r + S.r : ℕ) : ℝ) *
          (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * Real.log (P_L : ℝ) := by
        dsimp only [b_pre_other]
        rw [cap_downTuple_tap (L := L.series) (K := EM spec.base pf.M)
          (α := Fin (S.r + S.r)) (I := cs.I₀) (dvd_mul_right P_L m') (hH_pos α).le,
          Fintype.card_fin]
      rw [hcF1, hcF2, hcb1, hcb2, Real.log_div (Nat.cast_ne_zero.mpr hPext_pos.ne') (Nat.cast_ne_zero.mpr hPL_pos.ne')]
      have hdim : ((Fintype.card pf.pres.ιP + frameTotalRank pf : ℕ) : ℝ) + ((S.r + S.r : ℕ) : ℝ) = ((S.k_tot + S.r : ℕ) : ℝ) := by
        have hn : Fintype.card pf.pres.ιP + frameTotalRank pf + (S.r + S.r) = S.k_tot + S.r := by
          dsimp only [FrameGraphSetup.k_tot, FrameGraphSetup.r, frameRank, frameTotalRank]; omega
        exact_mod_cast hn
      dsimp only [H_α]
      have h1 : (cs.T_P - cs.d_α α) * ((Fintype.card pf.pres.ιP + frameTotalRank pf : ℕ) : ℝ) *
            (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * Real.log (P_ext : ℝ) +
          (cs.T_P - cs.d_α α) * ((S.r + S.r : ℕ) : ℝ) *
            (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * Real.log (P_ext : ℝ) -
          ((cs.T_P - cs.d_α α) * ((Fintype.card pf.pres.ιP + frameTotalRank pf : ℕ) : ℝ) *
            (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * Real.log (P_L : ℝ) +
          (cs.T_P - cs.d_α α) * ((S.r + S.r : ℕ) : ℝ) *
            (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * Real.log (P_L : ℝ)) =
        (cs.T_P - cs.d_α α) * ((((Fintype.card pf.pres.ιP + frameTotalRank pf : ℕ) : ℝ) + ((S.r + S.r : ℕ) : ℝ)) *
          (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * (Real.log (P_ext : ℝ) - Real.log (P_L : ℝ))) := by ring
      rw [h1, hdim]
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_d : ∑ α : cs.A_idx, (cs.T_P - cs.d_α α) = (Fintype.card cs.A_idx : ℝ) * (cs.T_P - cs.d_bar) := by
      rw [cs.hd_bar_eq, Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card cs.A_idx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hcard]
    have hleft : ∑ α : cs.A_idx,
        (cs.b_batch : ℝ) * (cs.I₀.mass * ((cs.T_P - cs.d_α α) *
          (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
            Real.log ((P_ext : ℝ) / (P_L : ℝ))))) = ell_F := by
      have hpull : ∑ α : cs.A_idx,
          (cs.b_batch : ℝ) * (cs.I₀.mass * ((cs.T_P - cs.d_α α) *
            (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
              Real.log ((P_ext : ℝ) / (P_L : ℝ))))) =
          (cs.b_batch : ℝ) * cs.I₀.mass *
            (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
              Real.log ((P_ext : ℝ) / (P_L : ℝ))) * ∑ α : cs.A_idx, (cs.T_P - cs.d_α α) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by ring
      rw [hpull, hsum_d]
      dsimp only [ell_F, P_ext, P_L]
      rw [cs.hdenom_eq]
      ring
    have hright : (Fintype.card cs.A_idx : ℝ) * ((cs.b_batch : ℝ) * (cs.I₀.mass * Pi_v)) = ell_Q := by
      dsimp only [ell_Q]
      rw [cs.hdenom_eq]
      ring
    rw [hleft, hright]
  rw [hsum_gap] at haff_all
  refine haff_all.mono ?_ le_rfl
  dsimp only [T_ext]
  rw [cs.hT_base_Z_eq (l.val + l_ex)]
  simp only [Test.read_add]
  have hT_Z_le : T_Z.read L ≤ (Finset.univ.sup fun p => F_sub_read p ⊔ F_other_read p) ⊔ Q_Z :=
    le_sup_left.trans le_sup_right
  have haZ_le : a_Z.read L ≤ (Finset.univ.sup fun p => F_sub_read p ⊔ F_other_read p) ⊔ Q_Z :=
    (by dsimp only [T_Z]; rw [Test.read_add]; exact le_sup_left : a_Z.read L ≤ T_Z.read L).trans hT_Z_le
  have hmarks_le : cs.T_marks_Z.read L ≤ (Finset.univ.sup fun p => F_sub_read p ⊔ F_other_read p) ⊔ Q_Z :=
    ((by dsimp only [T_Z]; rw [cs.hT_base_Z_eq l.val]; simp only [Test.read_add]; exact le_sup_left.trans (le_sup_left.trans le_sup_right) :
      cs.T_marks_Z.read L ≤ T_Z.read L)).trans hT_Z_le
  have hbasal_le : cs.T_basal_Z.read L ≤ (Finset.univ.sup fun p => F_sub_read p ⊔ F_other_read p) ⊔ Q_Z :=
    ((by dsimp only [T_Z]; rw [cs.hT_base_Z_eq l.val]; simp only [Test.read_add]; exact le_sup_right.trans le_sup_right :
      cs.T_basal_Z.read L ≤ T_Z.read L)).trans hT_Z_le
  refine sup_le haZ_le (sup_le (sup_le hmarks_le ?_) hbasal_le)
  rw [cs.hT_pref_Z_eq (l.val + l_ex)]
  simp_rw [Test.read_sum]
  refine Finset.sup_le fun idx _ => Finset.sup_le fun α _ => Finset.sup_le fun d _ => ?_
  rw [Read.le_iff]
  intro W z hsees
  have hsees_basal : W.Sees (cs.T_basal_Z.read L) z := (Read.le_iff.mp hbasal_le) W z hsees
  have hbasal_all : ∀ j : Fin (S.k_tot + S.r),
      W.HasTapMod (Cut.full cs.I₀) (cs.d_α α) 0 (fun n w => cs.z_prime j α d (z n w)) := fun j => by
    have hle : (Test.tap ⟨Cut.full cs.I₀, cs.z_prime j α d, cs.hz_prime_typed j α d, 0⟩ (cs.d_α α)).read L ≤
        cs.T_basal_Z.read L := by
      rw [cs.hT_basal_Z_eq]; simp_rw [Test.read_sum]
      exact Finset.le_sup_of_le (Finset.mem_univ j)
        (Finset.le_sup_of_le (Finset.mem_univ α) (Finset.le_sup_of_le (Finset.mem_univ d) le_rfl))
    have ht := (Read.le_iff.mp hle) W z hsees_basal
    rw [Test.read_tap, Tap.read, World.sees_tapMod (cs.hz_prime_typed _ _ _)] at ht
    exact ht.2
  have hsees_F : W.Sees (F_sub_read (α, d) ⊔ F_other_read (α, d)) z :=
    (Read.le_iff.mp ((Finset.le_sup (f := fun p => F_sub_read p ⊔ F_other_read p)
      (Finset.mem_univ (α, d))).trans le_sup_left)) W z hsees
  have hTP_eq : cs.d_α α + H_α α = cs.T_P := by dsimp only [H_α]; ring
  rw [Test.read_tap, Tap.read, World.sees_tapMod (cs.hz_prime_typed idx α d)]
  refine ⟨hsees.assigns, ?_⟩
  rw [← hTP_eq]
  refine Fin.addCases (motive := fun idx =>
      W.HasTapMod (Cut.full cs.I₀) (cs.d_α α + H_α α) P_ext (fun n w => cs.z_prime idx α d (z n w)))
    (fun i_tot => Fin.addCases (motive := fun i_tot =>
        W.HasTapMod (Cut.full cs.I₀) (cs.d_α α + H_α α) P_ext
          (fun n w => cs.z_prime (Fin.castAdd S.r i_tot) α d (z n w)))
      (fun i₀ => by
        have hsub : W.Sees (F_sub_read (α, d)) z := (Read.le_iff.mp le_sup_left) W z hsees_F
        dsimp only [F_sub_read] at hsub
        rw [sees_shifted_read_iff_gets (hg_sub (α, d))] at hsub
        have htap := hasTapMod_of_gets_downTuple_tap (c := Cut.full cs.I₀) (cs.hd_α_nn α) (hH_pos α).le hExt_m
          (fun a_idx => hbasal_all (exchangeSubIdx S a_idx)) hsub.2 (Fin.castAdd (frameTotalRank pf) i₀)
        simpa only [exchangeSubIdx, Fin.addCases_left] using htap)
      (fun u => by
        have hoth : W.Sees (F_other_read (α, d)) z := (Read.le_iff.mp le_sup_right) W z hsees_F
        dsimp only [F_other_read] at hoth
        rw [sees_shifted_read_iff_gets (hg_other (α, d))] at hoth
        exact hasTapMod_of_gets_downTuple_tap (c := Cut.full cs.I₀) (cs.hd_α_nn α) (hH_pos α).le hExt_m
          (fun u' => hbasal_all (exchangeOtherIdx S u')) hoth.2 u) i_tot)
    (fun j_cold => by
      have hsub : W.Sees (F_sub_read (α, d)) z := (Read.le_iff.mp le_sup_left) W z hsees_F
      dsimp only [F_sub_read] at hsub
      rw [sees_shifted_read_iff_gets (hg_sub (α, d))] at hsub
      have htap := hasTapMod_of_gets_downTuple_tap (c := Cut.full cs.I₀) (cs.hd_α_nn α) (hH_pos α).le hExt_m
        (fun a_idx => hbasal_all (exchangeSubIdx S a_idx)) hsub.2
        (Fin.natAdd (Fintype.card pf.pres.ιP) (coldToFlatEquiv pf j_cold))
      simpa only [exchangeSubIdx, Fin.addCases_right, Equiv.symm_apply_apply] using htap) idx

/-- Step 2c: Common-probe supply `Q_Z.right (fun _ => cs.A_X) ≤ T_mix.read L` via
`PortalBridge.gets_triportal_{M,A0,sub}` and `cs.jet_supply_X_primed`. -/
private lemma triportal_supply_QZ_lab (S : FrameGraphSetup pf a A)
    {slack G : ℝ}
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    (a_X : Test (EM spec.base pf.M) cs.A_X) (ha_X_upper : (cs.bg_X 1).Upper a_X)
    (a_Z : Test (EM spec.base pf.M) cs.A_Z)
    {v : FinPlace (EM spec.base pf.M)} (hv : v ∈ S.V_0) (l : Fin cs.L_star)
    (L : ScaledModel v cs.κ₀) (b : Budget v.resPrime)
    (hb_E : (S.D₀ v).hi * cs.T_P ≤ b.energy) (hb_sh : S.S_max v ≤ b.shifts)
    (hb_ord : ∀ (m : Fin (S.K_p v)) (i : Fin (Fintype.card pf.pres.ιP))
      (a_idx : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ)),
      2 * (framePortalReqI S.fsp v (S.pieceAt v) m i).order a_idx ≤ b.n)
    (m' : ℕ) [NeZero (cs.P_mod l.val)] [NeZero m']
    (hd_b : v.resPrime.val ^ b.n ∣ m') (hl_div : v.resPrime.val ^ S.l_extra v ∣ m') :
    let P_L := cs.P_mod l.val
    let xz_row (i : Fin (S.k_tot + S.r)) (α : cs.A_idx) (d : Fin cs.b_batch)
        (w : cs.EnvX_ty × cs.EnvZ_ty) : 𝓞 (EM spec.base pf.M) :=
      ∑ j : Fin (S.k_tot + S.r), frameMFlag pf S.L_pkt A v i j * (cs.x_prime j α d w.1 + cs.z_prime j α d w.2)
    let hxz : ∀ i α d, (cs.A_X.prod cs.A_Z).Typed cs.I₀ (xz_row i α d) := fun i α d _ _ h0 =>
      Finset.sum_congr rfl fun j _ => congrArg (frameMFlag pf S.L_pkt A v i j * ·)
        (congrArg₂ (· + ·) (cs.hx_prime_typed j α d h0.1) (cs.hz_prime_typed j α d h0.2))
    let T_row_mixed : Test (EM spec.base pf.M) (cs.A_X.prod cs.A_Z) :=
      ∑ i : Fin (S.k_tot + S.r), ∑ α : cs.A_idx, ∑ d : Fin cs.b_batch,
        Test.tap ⟨Cut.full cs.I₀, xz_row i α d, hxz i α d, 0⟩ (cs.d_α α + S.h_flag v i)
    let T_Z : Test (EM spec.base pf.M) cs.A_Z := a_Z + cs.T_base_Z l.val
    let T_mix : Test (EM spec.base pf.M) (cs.A_X.prod cs.A_Z) :=
      a_X.pull Env.local_fst + a_Z.pull Env.local_snd +
        (cs.T_base_X l.val).pull Env.local_fst + (cs.T_base_Z l.val).pull Env.local_snd + T_row_mixed
    let g_sub (p : cs.A_idx × Fin cs.b_batch) :
        ∀ _ : L.ι, cs.EnvZ_ty → (Fin (Fintype.card pf.pres.ιP + frameTotalRank pf) → ModO (EM spec.base pf.M) (P_L * m')) :=
      fun _ w i => modO (P_L * m') (cs.z_prime (exchangeSubIdx S i) p.1 p.2 w)
    let Q_Z : Read L.series (fun _ => cs.A_Z) :=
      T_Z.read L ⊔ Finset.univ.sup fun p : cs.A_idx × Fin cs.b_batch =>
        (((triQProbe S L cs.hκ₀_pos b cs.I₀ P_L m' (S.l_extra v) hd_b hl_div (cs.T_P - cs.d_α p.1)).raw.shift
          (up (cs.d_α p.1))).focus cs.I₀ 0).read (g_sub p)
    Q_Z.right (fun _ => cs.A_X) ≤ T_mix.read L := by
  intro P_L xz_row hxz T_row_mixed T_Z T_mix g_sub Q_Z
  have hPL_pos : 0 < P_L := cs.hP_mod_pos l.val
  have : NeZero (P_L * m') := ⟨mul_ne_zero hPL_pos.ne' (NeZero.ne m')⟩
  have hg_sub : ∀ p : cs.A_idx × Fin cs.b_batch, ∀ᶠ i : L.ι in L.U, cs.A_Z.Typed cs.I₀ (g_sub p i) :=
    fun p => Eventually.of_forall fun _ _ _ h0 => funext fun a_idx =>
      congrArg (modO (P_L * m')) (cs.hz_prime_typed (exchangeSubIdx S a_idx) p.1 p.2 h0)
  dsimp only [Q_Z]
  rw [Read.right, Read.comap_sup (Eventually.of_forall fun _ => Env.local_snd),
    Read.comap_finset_sup (Eventually.of_forall fun _ => Env.local_snd)]
  refine sup_le ?_ (Finset.sup_le fun ⟨α, d⟩ _ => ?_)
  · dsimp only [T_Z, T_mix]
    rw [Test.read_add, Read.comap_sup (Eventually.of_forall fun _ => Env.local_snd)]
    simp only [Test.read_add, Test.read_pull]
    exact sup_le
      (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
      (le_sup_right.trans le_sup_left)
  · rw [Read.le_iff]
    intro W w_xz hsees
    let H_α : ℝ := cs.T_P - cs.d_α α
    have hH_pos : 0 < H_α := lt_of_lt_of_le S.hU_pos (by dsimp only [H_α]; linarith [cs.hd_α_le α])
    have hTP_eq : cs.d_α α + H_α = cs.T_P := by dsimp only [H_α]; ring
    let w_x : W.Val (fun _ => cs.EnvX_ty) := fun n ω => (w_xz n ω).1
    let w_z : W.Val (fun _ => cs.EnvZ_ty) := fun n ω => (w_xz n ω).2
    have hsees_aX : W.Sees (a_X.read L) w_x := by
      have h1 : W.Sees ((a_X.pull Env.local_fst).read L) w_xz :=
        (Read.le_iff.mp (by dsimp only [T_mix]; simp only [Test.read_add]; exact le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))) W w_xz hsees
      rw [Test.read_pull, World.sees_comap (Eventually.of_forall fun _ => Env.local_fst)] at h1
      exact h1.2
    have hsees_bgX : W.Sees ((cs.bg_X 1).read L.series) w_x :=
      (Read.le_iff.mp (ha_X_upper.2 L)) W w_x hsees_aX
    have hsees_baseX : W.Sees ((cs.T_base_X l.val).read L) w_x := by
      have h1 : W.Sees (((cs.T_base_X l.val).pull Env.local_fst).read L) w_xz :=
        (Read.le_iff.mp (by dsimp only [T_mix]; simp only [Test.read_add]; exact le_sup_right.trans (le_sup_left.trans le_sup_left))) W w_xz hsees
      rw [Test.read_pull, World.sees_comap (Eventually.of_forall fun _ => Env.local_fst)] at h1
      exact h1.2
    have hsees_baseZ : W.Sees ((cs.T_base_Z l.val).read L) w_z := by
      have h1 : W.Sees (((cs.T_base_Z l.val).pull Env.local_snd).read L) w_xz :=
        (Read.le_iff.mp (by dsimp only [T_mix]; simp only [Test.read_add]; exact le_sup_right.trans le_sup_left)) W w_xz hsees
      rw [Test.read_pull, World.sees_comap (Eventually.of_forall fun _ => Env.local_snd)] at h1
      exact h1.2
    have hsees_mix : W.Sees (T_row_mixed.read L) w_xz :=
      (Read.le_iff.mp (by dsimp only [T_mix]; simp only [Test.read_add]; exact le_sup_right)) W w_xz hsees
    let x_sub (a_idx : Fin (Fintype.card pf.pres.ιP + frameTotalRank pf)) : W.Val (fun _ => 𝓞 (EM spec.base pf.M)) :=
      fun n ω => cs.x_prime (exchangeSubIdx S a_idx) α d (w_x n ω)
    let z_sub (a_idx : Fin (Fintype.card pf.pres.ιP + frameTotalRank pf)) : W.Val (fun _ => 𝓞 (EM spec.base pf.M)) :=
      fun n ω => cs.z_prime (exchangeSubIdx S a_idx) α d (w_z n ω)
    have hx_basal : ∀ a_idx, W.HasTapMod (Cut.full cs.I₀) (cs.d_α α) 0 (x_sub a_idx) := fun a_idx => by
      have hle : (Test.tap ⟨Cut.full cs.I₀, cs.x_prime (exchangeSubIdx S a_idx) α d,
          cs.hx_prime_typed (exchangeSubIdx S a_idx) α d, 0⟩ (cs.d_α α)).read L ≤ (cs.T_base_X l.val).read L := by
        rw [cs.hT_base_X_eq l.val, Test.read_add, cs.hT_basal_X_eq]; simp_rw [Test.read_sum]
        exact le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ (exchangeSubIdx S a_idx))
          (Finset.le_sup_of_le (Finset.mem_univ α) (Finset.le_sup_of_le (Finset.mem_univ d) le_rfl)))
      have ht := (Read.le_iff.mp hle) W w_x hsees_baseX
      rw [Test.read_tap, Tap.read, World.sees_tapMod (cs.hx_prime_typed _ _ _)] at ht
      exact ht.2
    have hz_basal : ∀ a_idx, W.HasTapMod (Cut.full cs.I₀) (cs.d_α α) 0 (z_sub a_idx) := fun a_idx => by
      have hle : (Test.tap ⟨Cut.full cs.I₀, cs.z_prime (exchangeSubIdx S a_idx) α d,
          cs.hz_prime_typed (exchangeSubIdx S a_idx) α d, 0⟩ (cs.d_α α)).read L ≤ (cs.T_base_Z l.val).read L := by
        rw [cs.hT_base_Z_eq l.val, Test.read_add, cs.hT_basal_Z_eq]; simp_rw [Test.read_sum]
        exact le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ (exchangeSubIdx S a_idx))
          (Finset.le_sup_of_le (Finset.mem_univ α) (Finset.le_sup_of_le (Finset.mem_univ d) le_rfl)))
      have ht := (Read.le_iff.mp hle) W w_z hsees_baseZ
      rw [Test.read_tap, Tap.read, World.sees_tapMod (cs.hz_prime_typed _ _ _)] at ht
      exact ht.2
    have hx_pre : ∀ a_idx, W.HasTapMod (Cut.full cs.I₀) (cs.d_α α + H_α) P_L (x_sub a_idx) := fun a_idx => by
      rw [hTP_eq]
      have hle : (Test.tap ⟨Cut.full cs.I₀, cs.x_prime (exchangeSubIdx S a_idx) α d,
          cs.hx_prime_typed (exchangeSubIdx S a_idx) α d, P_L⟩ cs.T_P).read L ≤ (cs.T_base_X l.val).read L := by
        rw [cs.hT_base_X_eq l.val]; simp only [Test.read_add]; rw [cs.hT_pref_X_eq l.val]; simp_rw [Test.read_sum]
        exact le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ (exchangeSubIdx S a_idx))
          (Finset.le_sup_of_le (Finset.mem_univ α) (Finset.le_sup_of_le (Finset.mem_univ d) le_rfl))))
      have ht := (Read.le_iff.mp hle) W w_x hsees_baseX
      rw [Test.read_tap, Tap.read, World.sees_tapMod (cs.hx_prime_typed _ _ _)] at ht
      exact ht.2
    have hz_pre : ∀ a_idx, W.HasTapMod (Cut.full cs.I₀) (cs.d_α α + H_α) P_L (z_sub a_idx) := fun a_idx => by
      rw [hTP_eq]
      have hle : (Test.tap ⟨Cut.full cs.I₀, cs.z_prime (exchangeSubIdx S a_idx) α d,
          cs.hz_prime_typed (exchangeSubIdx S a_idx) α d, P_L⟩ cs.T_P).read L ≤ (cs.T_base_Z l.val).read L := by
        rw [cs.hT_base_Z_eq l.val]; simp only [Test.read_add]; rw [cs.hT_pref_Z_eq l.val]; simp_rw [Test.read_sum]
        exact le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ (exchangeSubIdx S a_idx))
          (Finset.le_sup_of_le (Finset.mem_univ α) (Finset.le_sup_of_le (Finset.mem_univ d) le_rfl))))
      have ht := (Read.le_iff.mp hle) W w_z hsees_baseZ
      rw [Test.read_tap, Tap.read, World.sees_tapMod (cs.hz_prime_typed _ _ _)] at ht
      exact ht.2
    -- (a) Supply `triBPreSub ⊔ triMProbe` on `x_sub`
    have hgets_x : Gets W (Cut.full cs.I₀) (cs.d_α α)
        (triBPreSub (pf := pf) L cs.I₀ P_L m' H_α ⊔ triMProbe S L cs.hκ₀_pos b cs.I₀ P_L m' hd_b H_α)
        (reduceTuple (P_L * m') W x_sub) := by
      refine gets_sup.mpr ⟨gets_downTuple_tap (cs.hd_α_nn α) hH_pos.le (dvd_mul_right P_L m') hx_basal hx_pre, ?_⟩
      let C_tree : ℝ := (3 : ℝ) ^ (dyadicGateTree pf.pres.D).height
      have hC_pos : 0 < C_tree := by dsimp only [C_tree]; positivity
      let s_M : ℝ := C_tree * cs.T_P / cs.T_M
      have hsM_nn : 0 ≤ s_M := div_nonneg (mul_nonneg hC_pos.le cs.hT_P_pos.le) cs.hT_M_pos.le
      have hsM_le1 : s_M ≤ 1 := (div_le_one cs.hT_M_pos).mpr cs.hT_P_top
      have hsM_eq : s_M * cs.T_M / C_tree = cs.T_P := by
        dsimp only [s_M]; field_simp [cs.hT_M_pos.ne', hC_pos.ne']
      have hsM_H : s_M * cs.T_M / C_tree ≤ 1 * cs.H_orig := by
        rw [hsM_eq, one_mul]; exact cs.hT_P_le_H
      have hsees_curr : W.Sees ((cs.T_curr_marks_X.scale s_M).read L) w_x := by
        have h1 : W.Sees (cs.T_curr_marks_X.read L) w_x :=
          (Read.le_iff.mp (by
            rw [cs.hT_base_X_eq l.val, cs.hT_marks_X_eq]; simp only [Test.read_add]
            exact le_sup_right.trans (le_sup_left.trans le_sup_left))) W w_x hsees_baseX
        have h2 : (cs.T_curr_marks_X.scale s_M).read L ≤ (cs.T_curr_marks_X.scale 1).read L := by
          rw [cs.hT_curr_marks_X_eq]
          exact read_T_curr_scale_mono L S.slots cs.ta cs.x_leaf cs.hx_leaf_typed
            cs.hκ₀_pos cs.hε_pos.le cs.hT_M_pos.le hsM_le1
        rw [Test.scale_one] at h2
        exact (Read.le_iff.mp h2) W w_x h1
      have hReady : Ready (buildFrame L b cs.hκ₀_pos) := ⟨cs.hκ₀_pos, buildFrame_realized L b cs.hκ₀_pos⟩
      refine gets_triportal_M L cs.hκ₀_pos b (S.D_k v) (framePortalReqI S.fsp v (S.pieceAt v))
        P_L m' hd_b (cs.hd_α_nn α) hH_pos.le
        (fun m => by rw [hTP_eq]; exact (mul_le_mul_of_nonneg_right (D_k_hi_le_D0_hi S v m) cs.hT_P_pos.le).trans hb_E)
        hx_basal ?_
      intro i m_k ⟨s_idx, g⟩ hord_pos
      refine World.supplies_full.mpr ?_
      rw [hTP_eq]
      cases hopt : S.pieceAt v m_k s_idx with
      | none =>
        exfalso
        have h0 : (framePortalReqI S.fsp v (S.pieceAt v) m_k i).order (s_idx, g) = 0 := by
          simp [framePortalReqI, reqOfProfile, hopt]
        omega
      | some idx =>
        have hord_eq : (framePortalReqI S.fsp v (S.pieceAt v) m_k i).order (s_idx, g) =
            (S.slots (idx, g)).order (Fin.castAdd (S.r + S.r) i) := by
          rw [frameMarkingSlots_order_pkt S.fsp (S.r + S.r) idx g i]
          simp [framePortalReqI, reqOfProfile, hopt]
        have hslot_eq : (framePortalReqI S.fsp v (S.pieceAt v) m_k i).slot (s_idx, g) =
            (s_idx.val, emb v g⁻¹) := rfl
        have h2q : 2 * (S.slots (idx, g)).order (Fin.castAdd (S.r + S.r) i) ≤ b.n := by
          rw [← hord_eq]; exact hb_ord m_k i (s_idx, g)
        have hsh_le : s_idx.val ≤ b.shifts := (Nat.lt_succ_iff.mp s_idx.isLt).trans hb_sh
        let p_pow : ℝ := (v.resPrime.val : ℝ) ^ s_idx.val
        have hp_pow_pos : 0 < p_pow := pow_pos (by exact_mod_cast v.resPrime.property.pos) _
        let D_piece : Band := (S.fsp.part.piece idx).scale p_pow⁻¹ (inv_pos.mpr hp_pow_pos)
        have hD_scale : D_piece.scale (freq v cs.κ₀ s_idx.val) (freq_pos hReady.pos) =
            (S.slots (idx, g)).band.scale cs.κ₀ cs.hκ₀_pos := by
          dsimp only [D_piece, FrameGraphSetup.slots, frameMarkingSlots]
          rw [Band.scale_scale]
          apply Band.ext <;>
            (simp only [Band.lo_scale, Band.hi_scale, freq];
             change cs.κ₀ * p_pow * p_pow⁻¹ * _ = cs.κ₀ * _;
             rw [mul_assoc cs.κ₀ p_pow p_pow⁻¹, mul_inv_cancel₀ hp_pow_pos.ne', mul_one])
        have hsub_band : (S.D_k v m_k : Set ℝ) ⊆ (D_piece : Set ℝ) := by
          intro u hu
          have hp_mem := S.hpieceAt v m_k s_idx
          rw [hopt] at hp_mem
          have hmem : p_pow * u ∈ S.fsp.part.piece idx := hp_mem u hu
          change u ∈ D_piece
          dsimp only [D_piece]
          rw [Band.mem_scale, div_inv_eq_mul, mul_comm u p_pow]
          exact hmem
        have hjet := cs.jet_supply_X_primed hReady hsh_le g⁻¹ zero_le_one W w_x
          hsees_bgX hsM_nn hsees_curr (idx, g) (by simp [FrameGraphSetup.slots, frameMarkingSlots])
          (Fin.castAdd (S.r + S.r) i) D_piece hD_scale h2q hsM_H α d
        rw [hsM_eq] at hjet
        have hx_eq : (fun i_u w => cs.x_prime (Fin.castAdd S.r (Fin.castAdd (S.r + S.r) i)) α d (w_x i_u w)) =
            x_sub (Fin.castAdd (frameTotalRank pf) i) := by
          funext i_u w; dsimp only [x_sub, exchangeSubIdx]; rw [Fin.addCases_left]
        rw [hx_eq] at hjet
        rw [hslot_eq, hord_eq]
        exact hjet.mono ((buildFrame L b cs.hκ₀_pos).jet_mono cs.I₀ _ _
          (strip_rect_mono_band b hsub_band cs.hT_P_pos.le))
    -- (b) Supply `triBPreSub ⊔ triA0Probe` on `x_sub + z_sub`
    have hgets_xz : Gets W (Cut.full cs.I₀) (cs.d_α α)
        (triBPreSub (pf := pf) L cs.I₀ P_L m' H_α ⊔ triA0Probe S L cs.I₀ P_L m')
        (reduceTuple (P_L * m') W (fun a_idx => x_sub a_idx + z_sub a_idx)) := by
      have hxz_basal : ∀ a_idx, W.HasTapMod (Cut.full cs.I₀) (cs.d_α α) 0 (x_sub a_idx + z_sub a_idx) :=
        fun a_idx => (hx_basal a_idx).add (hz_basal a_idx)
      have hxz_pre : ∀ a_idx, W.HasTapMod (Cut.full cs.I₀) (cs.d_α α + H_α) P_L (x_sub a_idx + z_sub a_idx) :=
        fun a_idx => (hx_pre a_idx).add (hz_pre a_idx)
      refine gets_sup.mpr ⟨gets_downTuple_tap (cs.hd_α_nn α) hH_pos.le (dvd_mul_right P_L m') hxz_basal hxz_pre, ?_⟩
      refine gets_triportal_A0 (L_pkt_flat a S.ha_int) (frameFlagMatFlat pf v) (P_L * m') (cs.hd_α_nn α) S.hU_pos.le
        (fun j => S.t_h (frameYBlock pf j) + frameFlagWeightsFlat S.fsp v j)
        (fun j => (S.ht_flag_bounds v hv j).1) hxz_basal ?_ ?_
      · intro i₀
        let i_row : Fin (S.k_tot + S.r) := Fin.castAdd S.r (Fin.castAdd (S.r + S.r) i₀)
        have hle : (Test.tap ⟨Cut.full cs.I₀, xz_row i_row α d, hxz i_row α d, 0⟩
            (cs.d_α α + S.h_flag v i_row)).read L ≤ T_row_mixed.read L := by
          dsimp only [T_row_mixed]; simp_rw [Test.read_sum]
          exact Finset.le_sup_of_le (Finset.mem_univ i_row)
            (Finset.le_sup_of_le (Finset.mem_univ α) (Finset.le_sup_of_le (Finset.mem_univ d) le_rfl))
        have ht := (Read.le_iff.mp hle) W w_xz hsees_mix
        rw [Test.read_tap, Tap.read, World.sees_tapMod (hxz i_row α d)] at ht
        have hh_eq : S.h_flag v i_row = S.U := by simp [FrameGraphSetup.h_flag, i_row]
        rw [hh_eq] at ht
        have hfun : (fun n ω => xz_row i_row α d (w_xz n ω)) =
            fun n ω => (x_sub (Fin.castAdd (frameTotalRank pf) i₀) + z_sub (Fin.castAdd (frameTotalRank pf) i₀)) n ω -
              ∑ j_flat : Fin (frameTotalRank pf),
                L_pkt_flat a S.ha_int i₀ j_flat *
                  (x_sub (Fin.natAdd (Fintype.card pf.pres.ιP) j_flat) + z_sub (Fin.natAdd (Fintype.card pf.pres.ιP) j_flat)) n ω := by
          funext n ω
          exact frameMFlag_pkt_row_eq S v i₀ (fun j => cs.x_prime j α d (w_x n ω) + cs.z_prime j α d (w_z n ω))
        rw [hfun] at ht
        exact ht.2
      · intro j_flat
        let i_row : Fin (S.k_tot + S.r) := Fin.natAdd S.k_tot ((coldToFlatEquiv pf).symm j_flat)
        have hle : (Test.tap ⟨Cut.full cs.I₀, xz_row i_row α d, hxz i_row α d, 0⟩
            (cs.d_α α + S.h_flag v i_row)).read L ≤ T_row_mixed.read L := by
          dsimp only [T_row_mixed]; simp_rw [Test.read_sum]
          exact Finset.le_sup_of_le (Finset.mem_univ i_row)
            (Finset.le_sup_of_le (Finset.mem_univ α) (Finset.le_sup_of_le (Finset.mem_univ d) le_rfl))
        have ht := (Read.le_iff.mp hle) W w_xz hsees_mix
        rw [Test.read_tap, Tap.read, World.sees_tapMod (hxz i_row α d)] at ht
        rw [h_flag_coldSymm_eq_flat S v j_flat] at ht
        have hfun : (fun n ω => xz_row i_row α d (w_xz n ω)) =
            fun n ω => ∑ l_flat : Fin (frameTotalRank pf),
              frameFlagMatFlat pf v j_flat l_flat *
                (x_sub (Fin.natAdd (Fintype.card pf.pres.ιP) l_flat) + z_sub (Fin.natAdd (Fintype.card pf.pres.ιP) l_flat)) n ω := by
          funext n ω
          exact frameMFlag_flag_row_eq S v j_flat (fun j => cs.x_prime j α d (w_x n ω) + cs.z_prime j α d (w_z n ω))
        rw [hfun] at ht
        exact ht.2
    rw [World.sees_comap (Eventually.of_forall fun _ => Env.local_snd),
      sees_shifted_read_iff_gets (hg_sub (α, d))]
    refine ⟨hsees.assigns, hsees.assigns.map (Eventually.of_forall fun _ => Env.local_snd), ?_⟩
    have hEq_z : (fun i w => g_sub (α, d) i (w_z i w)) = reduceTuple (P_L * m') W z_sub := rfl
    rw [hEq_z]
    change Gets W (Cut.full cs.I₀) (cs.d_α α)
      (triQProbe S L cs.hκ₀_pos b cs.I₀ P_L m' (S.l_extra v) hd_b hl_div H_α)
      (reduceTuple (P_L * m') W z_sub)
    unfold triQProbe
    exact gets_triportal_sub (c := Cut.full cs.I₀) (triBPreSub (pf := pf) L cs.I₀ P_L m' H_α)
      (triMProbe S L cs.hκ₀_pos b cs.I₀ P_L m' hd_b H_α)
      (triA0Probe S L cs.I₀ P_L m')
      (triTExtProbe S L cs.I₀ P_L m' (S.l_extra v) hl_div) hgets_x hgets_xz

/-- Step 2d: Per-place, per-lab assembly of all 7 hypotheses of
`ReducedDepths.prod_exchange_warm_lower`. -/
private lemma per_place_exchange_lab (S : FrameGraphSetup pf a A)
    {slack G : ℝ}
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    (a_X : Test (EM spec.base pf.M) cs.A_X) (ha_X_upper : (cs.bg_X 1).Upper a_X)
    (a_Z : Test (EM spec.base pf.M) cs.A_Z)
    {v : FinPlace (EM spec.base pf.M)} (hv : v ∈ S.V_0) (l : Fin cs.L_star)
    (hstab_v : ∀ (α : cs.A_idx) (m : Fin (S.K_p v)),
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
    (L : ScaledModel v cs.κ₀) :
    let x_row (i : Fin (S.k_tot + S.r)) (α : cs.A_idx) (d : Fin cs.b_batch) (w : cs.EnvX_ty) : 𝓞 (EM spec.base pf.M) :=
      ∑ j : Fin (S.k_tot + S.r), frameMFlag pf S.L_pkt A v i j * cs.x_prime j α d w
    let hx : ∀ i α d, cs.A_X.Typed cs.I₀ (x_row i α d) := fun i α d _ _ h0 =>
      Finset.sum_congr rfl fun j _ => congrArg (frameMFlag pf S.L_pkt A v i j * ·) (cs.hx_prime_typed j α d h0)
    let T_row_flag : Test (EM spec.base pf.M) cs.A_X :=
      ∑ i : Fin (S.k_tot + S.r), ∑ α : cs.A_idx, ∑ d : Fin cs.b_batch,
        Test.tap ⟨Cut.full cs.I₀, x_row i α d, hx i α d, 0⟩ (cs.d_α α + S.h_flag v i)
    let xz_row (i : Fin (S.k_tot + S.r)) (α : cs.A_idx) (d : Fin cs.b_batch)
        (w : cs.EnvX_ty × cs.EnvZ_ty) : 𝓞 (EM spec.base pf.M) :=
      ∑ j : Fin (S.k_tot + S.r), frameMFlag pf S.L_pkt A v i j * (cs.x_prime j α d w.1 + cs.z_prime j α d w.2)
    let hxz : ∀ i α d, (cs.A_X.prod cs.A_Z).Typed cs.I₀ (xz_row i α d) := fun i α d _ _ h0 =>
      Finset.sum_congr rfl fun j _ => congrArg (frameMFlag pf S.L_pkt A v i j * ·)
        (congrArg₂ (· + ·) (cs.hx_prime_typed j α d h0.1) (cs.hz_prime_typed j α d h0.2))
    let T_row_mixed : Test (EM spec.base pf.M) (cs.A_X.prod cs.A_Z) :=
      ∑ i : Fin (S.k_tot + S.r), ∑ α : cs.A_idx, ∑ d : Fin cs.b_batch,
        Test.tap ⟨Cut.full cs.I₀, xz_row i α d, hxz i α d, 0⟩ (cs.d_α α + S.h_flag v i)
    let T_X : Test (EM spec.base pf.M) cs.A_X := a_X + cs.T_base_X l.val
    let T_v : Test (EM spec.base pf.M) cs.A_X := a_X + cs.T_base_X l.val + T_row_flag
    let T_Z : Test (EM spec.base pf.M) cs.A_Z := a_Z + cs.T_base_Z l.val
    let T_ext : Test (EM spec.base pf.M) cs.A_Z := a_Z + cs.T_base_Z (l.val + S.l_extra v)
    let T_mix : Test (EM spec.base pf.M) (cs.A_X.prod cs.A_Z) :=
      a_X.pull Env.local_fst + a_Z.pull Env.local_snd +
        (cs.T_base_X l.val).pull Env.local_fst + (cs.T_base_Z l.val).pull Env.local_snd + T_row_mixed
    let L_row_f := L_pkt_flat a S.ha_int
    let B_h (blk : Fin (frameNumBlocks pf)) : ℝ :=
      ∑ m : Fin (S.K_p v), (totalOrder (framePortalReqLead S.fsp a S.ha_int S.hclearR v (S.pieceAt v) m blk) : ℝ) * (S.D_k v m).len
    let D_v_h (blk : Fin (frameNumBlocks pf)) : ℝ :=
      ∑ m : Fin (S.K_p v), ∫ u in (S.D_k v m : Set ℝ),
        localColength (framePortalReqLead S.fsp a S.ha_int S.hclearR v (S.pieceAt v) m blk)
          ((framePortal_triportal_hyps S.fsp a S.ha_ne S.ha_int S.hC_pos S.hclearSym S.hclearR v (S.pieceAt v) m).2.2.2.2.2.2.2.2.2.2.2.2 blk)
          (fun j => u * frameFlagWeightsFlat S.fsp v (frameFlatBlockEquiv S.fsp blk j).1) * u⁻¹ ∂logHaar
    let D_mult_v : ℝ :=
      ∑ m : Fin (S.K_p v), (S.D_k v m).width *
        ∑ τ ∈ framePortalSChg pf v (S.S_max v), ((v.resPrime.val : ℝ) ^ τ.1)⁻¹ *
          ∑ idx : Fin (framePortalBTop S.fsp),
            (valDomainOC v.resPrime).val
              (filteredRowDet (fun x y : {x : (_ : Fin (Fintype.card pf.pres.ιP)) ×
                  (Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ)) //
                  (reqGr (framePortalReqI S.fsp v (S.pieceAt v) m) L_row_f (frameFlagMatInvFlat pf v)).slot x = τ ∧
                  idx.1 + 1 ≤ (reqGr (framePortalReqI S.fsp v (S.pieceAt v) m) L_row_f (frameFlagMatInvFlat pf v)).order x} =>
                evOC (p := v.resPrime) (K := EM spec.base pf.M) τ.1 τ.2
                  (framePortalMChg S.fsp a S.hclearR v (S.pieceAt v) m x.1 y.1)))
    let C_v_sum : ℝ :=
      ∑ j : Fin (Fintype.card pf.pres.ιP), ∑ m : Fin (S.K_p v), (S.D_k v m).width *
        @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
          (framePortalReqI S.fsp v (S.pieceAt v) m j).slot
          (fun a => ((framePortalReqI S.fsp v (S.pieceAt v) m j).order a : ℝ))
    let Pi_v : ℝ := (∑ blk : Fin (frameNumBlocks pf), (S.t_h blk * B_h blk + D_v_h blk)) - D_mult_v - C_v_sum
    let ell_Q : ℝ := cs.denom * Pi_v
    let ell_F : ℝ := cs.denom * (((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
      Real.log ((cs.P_mod (l.val + S.l_extra v) : ℝ) / (cs.P_mod l.val : ℝ)) * (cs.T_P - cs.d_bar))
    ∃ (Q_Z D_Z : Read L.series (fun _ => cs.A_Z)),
      T_X.read L ≤ T_v.read L ∧
      T_Z.read L ≤ T_ext.read L ∧
      (T_X.read L).left (fun _ => cs.A_Z) ≤ T_mix.read L ∧
      (T_Z.read L).right (fun _ => cs.A_X) ≤ T_mix.read L ∧
      Afford (T_ext.read L) Q_Z (ell_F - ell_Q) ∧
      Q_Z.right (fun _ => cs.A_X) ≤ T_mix.read L ∧
      (T_v.read L).left (fun _ => cs.A_Z) ≤ T_mix.read L ⊔ D_Z.right (fun _ => cs.A_X) := by
  intro x_row hx T_row_flag xz_row hxz T_row_mixed T_X T_v T_Z T_ext T_mix
    L_row_f B_h D_v_h D_mult_v C_v_sum Pi_v ell_Q ell_F
  let l_ex : ℕ := S.l_extra v
  let P_L : ℕ := cs.P_mod l.val
  let P_ext : ℕ := cs.P_mod (l.val + l_ex)
  have hPL_pos : 0 < P_L := cs.hP_mod_pos l.val
  have hPext_pos : 0 < P_ext := cs.hP_mod_pos (l.val + l_ex)
  have : NeZero P_L := ⟨hPL_pos.ne'⟩
  have : NeZero P_ext := ⟨hPext_pos.ne'⟩
  have hPL_dvd_ext : P_L ∣ P_ext := cs.hP_mod_dvd l.val l_ex
  have hPL_step : P_L * v.resPrime.val ^ l_ex ∣ P_ext :=
    cs.hP_mod_step l.val l_ex v.resPrime (mem_S0_of_mem_V0 S hv)
  have hp_pos_nat : 0 < v.resPrime.val := v.resPrime.property.pos
  have : NeZero (v.resPrime.val ^ l_ex) := ⟨(pow_pos hp_pos_nat l_ex).ne'⟩
  have hp_gt1 : (1 : ℝ) < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  have hlogp_pos : 0 < Real.log (v.resPrime.val : ℝ) := Real.log_pos hp_gt1
  -- Uniform budget `b` across all `(α, m, i, a)`
  let ord_max : ℕ :=
    ∑ m : Fin (S.K_p v), ∑ i : Fin (Fintype.card pf.pres.ιP),
      ∑ a_idx : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
        (framePortalReqI S.fsp v (S.pieceAt v) m i).order a_idx
  let n_prec : ℕ :=
    Nat.ceil ((v.resPrime.val : ℝ) ^ (S.S_max v) * ((S.D₀ v).hi * cs.T_P) / Real.log (v.resPrime.val : ℝ))
  obtain ⟨b, hb_E, hb_sh, hb_n⟩ :=
    exists_budget v.resPrime ((S.D₀ v).hi * cs.T_P) (S.S_max v) (max (2 * ord_max) (ord_max + n_prec))
  have hord_le : ∀ (m : Fin (S.K_p v)) (i : Fin (Fintype.card pf.pres.ιP)) (a_idx : Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ)),
      (framePortalReqI S.fsp v (S.pieceAt v) m i).order a_idx ≤ ord_max := fun m i a_idx =>
    (Finset.single_le_sum (f := fun a' => (framePortalReqI S.fsp v (S.pieceAt v) m i).order a')
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a_idx)).trans <|
    (Finset.single_le_sum (f := fun i' => ∑ a', (framePortalReqI S.fsp v (S.pieceAt v) m i').order a')
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans <|
    Finset.single_le_sum (f := fun m' => ∑ i', ∑ a', (framePortalReqI S.fsp v (S.pieceAt v) m' i').order a')
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
  -- Ambient modulus `P_L * m' = P_ext * p^{b.n}`
  let q_div : ℕ := P_ext / P_L
  have hPL_mul_q : P_L * q_div = P_ext := Nat.mul_div_cancel' hPL_dvd_ext
  have hq_ne0 : q_div ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hPL_mul_q; exact hPext_pos.ne' hPL_mul_q.symm
  let m' : ℕ := q_div * v.resPrime.val ^ b.n
  have hm'_ne0 : m' ≠ 0 := mul_ne_zero hq_ne0 (pow_pos hp_pos_nat b.n).ne'
  have : NeZero m' := ⟨hm'_ne0⟩
  have hd_b : v.resPrime.val ^ b.n ∣ m' := dvd_mul_left _ _
  have hl_div : v.resPrime.val ^ l_ex ∣ m' :=
    dvd_mul_of_dvd_left (Nat.dvd_of_mul_dvd_mul_left hPL_pos (by rwa [hPL_mul_q])) _
  have hExt_m : P_ext ∣ P_L * m' := ⟨v.resPrime.val ^ b.n, by dsimp only [m']; rw [← mul_assoc, hPL_mul_q]⟩
  have hQ_cap : ∀ α : cs.A_idx,
      (triQProbe S L cs.hκ₀_pos b cs.I₀ P_L m' l_ex hd_b hl_div (cs.T_P - cs.d_α α)).cap -
        (triBPreSub (pf := pf) L cs.I₀ P_L m' (cs.T_P - cs.d_α α)).cap = Pi_v := fun α => by
    have hU_le : S.U ≤ cs.T_P - cs.d_α α := by linarith [cs.hd_α_le α]
    have hH_pos : 0 < cs.T_P - cs.d_α α := lt_of_lt_of_le S.hU_pos hU_le
    have hle_H : (S.D₀ v).hi * (cs.T_P - cs.d_α α) ≤ b.energy :=
      (mul_le_mul_of_nonneg_left (by linarith [cs.hd_α_nn α]) (S.D₀ v).hi_pos.le).trans hb_E
    refine triportal_cap_gain_eq S hv cs.hκ₀_pos L b cs.I₀ P_L m' hd_b hl_div hU_le hle_H ?_ (hstab_v α)
    intro m i a_idx _
    have hsh_le : ((framePortalReqI S.fsp v (S.pieceAt v) m i).slot a_idx).1 ≤ S.S_max v := by
      change a_idx.1.val ≤ S.S_max v; exact Nat.lt_succ_iff.mp a_idx.1.isLt
    have hord_i := hord_le m i a_idx
    refine ⟨hsh_le.trans hb_sh, (Nat.mul_le_mul_left 2 hord_i).trans ((le_max_left _ _).trans hb_n),
      n_prec, ?_, ?_⟩
    · exact (show (framePortalReqI S.fsp v (S.pieceAt v) m i).order a_idx + n_prec - 1 ≤ ord_max + n_prec by omega).trans
        ((le_max_right _ _).trans hb_n)
    · have hpow_le : (v.resPrime.val : ℝ) ^ ((framePortalReqI S.fsp v (S.pieceAt v) m i).slot a_idx).1 ≤
          (v.resPrime.val : ℝ) ^ (S.S_max v) := pow_le_pow_right₀ hp_gt1.le hsh_le
      have hDH_le : (S.D_k v m).hi * (cs.T_P - cs.d_α α) ≤ (S.D₀ v).hi * cs.T_P :=
        mul_le_mul (D_k_hi_le_D0_hi S v m) (by linarith [cs.hd_α_nn α]) hH_pos.le (S.D₀ v).hi_pos.le
      have hprod_le : (v.resPrime.val : ℝ) ^ ((framePortalReqI S.fsp v (S.pieceAt v) m i).slot a_idx).1 *
          ((S.D_k v m).hi * (cs.T_P - cs.d_α α)) ≤ (v.resPrime.val : ℝ) ^ (S.S_max v) * ((S.D₀ v).hi * cs.T_P) :=
        mul_le_mul hpow_le hDH_le (mul_nonneg (S.D_k v m).hi_pos.le hH_pos.le) (pow_nonneg (Nat.cast_nonneg _) _)
      have hceil := (div_le_iff₀ hlogp_pos).mp (Nat.le_ceil
        ((v.resPrime.val : ℝ) ^ (S.S_max v) * ((S.D₀ v).hi * cs.T_P) / Real.log (v.resPrime.val : ℝ)))
      exact hprod_le.trans hceil
  have hQF_α : ∀ α : cs.A_idx,
      triQProbe S L cs.hκ₀_pos b cs.I₀ P_L m' l_ex hd_b hl_div (cs.T_P - cs.d_α α) ≤
        (BProbe.tap (cs.T_P - cs.d_α α)).pull (downTuple hExt_m) := fun α =>
    (triportal_sandwich hl_div hPL_step hExt_m
      (triMProbe S L cs.hκ₀_pos b cs.I₀ P_L m' hd_b (cs.T_P - cs.d_α α))
      (triA0Probe S L cs.I₀ P_L m') S.hU_pos.le (by linarith [cs.hd_α_le α])).2
  let g_sub (p : cs.A_idx × Fin cs.b_batch) :
      ∀ _ : L.ι, cs.EnvZ_ty → (Fin (Fintype.card pf.pres.ιP + frameTotalRank pf) → ModO (EM spec.base pf.M) (P_L * m')) :=
    fun _ w i => modO (P_L * m') (cs.z_prime (exchangeSubIdx S i) p.1 p.2 w)
  let Q_Z : Read L.series (fun _ => cs.A_Z) :=
    T_Z.read L ⊔ Finset.univ.sup fun p : cs.A_idx × Fin cs.b_batch =>
      (((triQProbe S L cs.hκ₀_pos b cs.I₀ P_L m' l_ex hd_b hl_div (cs.T_P - cs.d_α p.1)).raw.shift
        (up (cs.d_α p.1))).focus cs.I₀ 0).read (g_sub p)
  let z_row (i : Fin (S.k_tot + S.r)) (α : cs.A_idx) (d : Fin cs.b_batch) (w : cs.EnvZ_ty) : 𝓞 (EM spec.base pf.M) :=
    ∑ j : Fin (S.k_tot + S.r), frameMFlag pf S.L_pkt A v i j * cs.z_prime j α d w
  let hz : ∀ i α d, cs.A_Z.Typed cs.I₀ (z_row i α d) := fun i α d _ _ h0 =>
    Finset.sum_congr rfl fun j _ => congrArg (frameMFlag pf S.L_pkt A v i j * ·) (cs.hz_prime_typed j α d h0)
  let T_row_flag_Z : Test (EM spec.base pf.M) cs.A_Z :=
    ∑ i : Fin (S.k_tot + S.r), ∑ α : cs.A_idx, ∑ d : Fin cs.b_batch,
      Test.tap ⟨Cut.full cs.I₀, z_row i α d, hz i α d, 0⟩ (cs.d_α α + S.h_flag v i)
  let D_Z : Read L.series (fun _ => cs.A_Z) := T_row_flag_Z.read L
  refine ⟨Q_Z, D_Z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `T_X.read L ≤ T_v.read L`
    dsimp only [T_X, T_v]
    simp only [Test.read_add]
    exact le_sup_left
  · -- (2) `T_Z.read L ≤ T_ext.read L`
    dsimp only [T_Z, T_ext]
    rw [cs.hT_base_Z_eq l.val, cs.hT_base_Z_eq (l.val + l_ex)]
    simp only [Test.read_add]
    refine sup_le_sup le_rfl (sup_le_sup (sup_le_sup le_rfl ?_) le_rfl)
    rw [cs.hT_pref_Z_eq l.val, cs.hT_pref_Z_eq (l.val + l_ex)]
    simp_rw [Test.read_sum]
    exact Finset.sup_mono_fun fun i _ => Finset.sup_mono_fun fun α _ =>
      Finset.sup_mono_fun fun d _ => tap_read_dvd_le L _ _ _ hPL_dvd_ext cs.T_P
  · -- (3) `(T_X.read L).left _ ≤ T_mix.read L`
    dsimp only [T_X, T_mix]
    rw [Test.read_add, Read.left, Read.comap_sup (Eventually.of_forall fun _ => Env.local_fst)]
    simp only [Test.read_add, Test.read_pull]
    exact sup_le
      (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
      (le_sup_right.trans (le_sup_left.trans le_sup_left))
  · -- (4) `(T_Z.read L).right _ ≤ T_mix.read L`
    dsimp only [T_Z, T_mix]
    rw [Test.read_add, Read.right, Read.comap_sup (Eventually.of_forall fun _ => Env.local_snd)]
    simp only [Test.read_add, Test.read_pull]
    exact sup_le
      (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
      (le_sup_right.trans le_sup_left)
  · -- (5) `Afford (T_ext.read L) Q_Z (ell_F - ell_Q)`
    exact triportal_afford_ext_lab S cs a_Z l L m' hExt_m
      (fun α => triQProbe S L cs.hκ₀_pos b cs.I₀ P_L m' l_ex hd_b hl_div (cs.T_P - cs.d_α α))
      hQF_α Pi_v hQ_cap
  · -- (6) `Q_Z.right (fun _ => cs.A_X) ≤ T_mix.read L`
    exact triportal_supply_QZ_lab S cs a_X ha_X_upper a_Z hv l L b hb_E hb_sh
      (fun m i a_idx => (Nat.mul_le_mul_left 2 (hord_le m i a_idx)).trans ((le_max_left _ _).trans hb_n))
      m' hd_b hl_div
  · -- (7) Decoupling `(T_v.read L).left _ ≤ T_mix.read L ⊔ D_Z.right _`
    dsimp only [T_v]
    rw [Test.read_add, Read.left, Read.comap_sup (Eventually.of_forall fun _ => Env.local_fst)]
    refine sup_le ?_ ?_
    · have hbase_left : ((a_X + cs.T_base_X l.val).read L).comap (fun _ => Prod.fst) ≤ T_mix.read L := by
        dsimp only [T_mix]
        rw [Test.read_add, Read.comap_sup (Eventually.of_forall fun _ => Env.local_fst)]
        simp only [Test.read_add, Test.read_pull]
        exact sup_le
          (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
          (le_sup_right.trans (le_sup_left.trans le_sup_left))
      exact hbase_left.trans le_sup_left
    · let ιT := Fin (S.k_tot + S.r) × cs.A_idx × Fin cs.b_batch
      let t_X (q : ιT) : Tap (EM spec.base pf.M) cs.A_X := ⟨Cut.full cs.I₀, x_row q.1 q.2.1 q.2.2, hx q.1 q.2.1 q.2.2, 0⟩
      let t_Z (q : ιT) : Tap (EM spec.base pf.M) cs.A_Z := ⟨Cut.full cs.I₀, z_row q.1 q.2.1 q.2.2, hz q.1 q.2.1 q.2.2, 0⟩
      let t_mix (q : ιT) : Tap (EM spec.base pf.M) (cs.A_X.prod cs.A_Z) :=
        ⟨Cut.full cs.I₀, xz_row q.1 q.2.1 q.2.2, hxz q.1 q.2.1 q.2.2, 0⟩
      let h_t (q : ιT) : ℝ := cs.d_α q.2.1 + S.h_flag v q.1
      have hflag_eq : T_row_flag = ∑ q : ιT, Test.tap (t_X q) (h_t q) := by
        symm
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _
      have hflagZ_eq : T_row_flag_Z = ∑ q : ιT, Test.tap (t_Z q) (h_t q) := by
        symm
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _
      have hmix_eq : T_row_mixed = ∑ q : ιT, Test.tap (t_mix q) (h_t q) := by
        symm
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _
      have hdec := prod_decouple_finset_taps L t_X t_Z t_mix h_t
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun q w₁ w₂ => by
          dsimp only [t_mix, t_X, t_Z, xz_row, x_row, z_row]
          simp_rw [mul_add, Finset.sum_add_distrib])
        D_Z (fun q => by
          dsimp only [D_Z]; rw [hflagZ_eq, Test.read_sum]
          exact Finset.le_sup (f := fun q' : ιT => (Test.tap (t_Z q') (h_t q')).read L) (Finset.mem_univ q))
      rw [← hflag_eq, ← hmix_eq] at hdec
      refine hdec.trans (sup_le_sup ?_ le_rfl)
      dsimp only [T_mix]
      rw [Test.read_add]
      exact le_sup_right

end PerPlaceExchange

/-! ## Section 3 · Global Calibrated Exchange Theorem (`calibrated_exchange_le`) -/

section GlobalExchange

variable {spec : TwoBandSpec} {pf : PresentedFrame spec}
  {a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)}
  {A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M))}

/-- **Master `eq:D5exchange` Theorem (`calibrated_exchange_le`, `spectral-main.tex` L13372–13476):**
for any `FrameGraphSetup S`, any `CalibratedSystem cs` satisfying the large-`G` triportal
stabilization inequality `hstab_tri`, and backgrounds `(a_X, a_Z)` close to `(cs.bg_X 1, cs.bg_Z 1)`
within `δ_bg`, the weighted sum over `v ∈ S.V_0` of the `L_star`-averaged warm-price exchange
bracket `wy_raw v l - wt_raw v l - tz_raw v l` is bounded below by
`pivot + pf.X.volume - det - contact - (∑ v ∈ S.V_0, v.place.weight) * (cs.err + 2 * δ_bg / cs.denom)`! -/
theorem calibrated_exchange_le (S : FrameGraphSetup pf a A)
    {slack G δ_bg : ℝ}
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    (a_X : Test (EM spec.base pf.M) cs.A_X)
    (ha_X_close : (cs.bg_X 1).Close a_X δ_bg)
    (a_Z : Test (EM spec.base pf.M) cs.A_Z)
    (ha_Z_close : (cs.bg_Z 1).Close a_Z δ_bg)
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
      (S.D_k v m).lo * ((cs.T_P - cs.d_α α) - S.U)) :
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
    let wy_raw (v : FinPlace (EM spec.base pf.M)) (l : Fin cs.L_star) : ℝ :=
      ((S.J_sys.sys.W v cs.κ₀).cost
          (a_X.pull Env.local_fst + a_Z.pull Env.local_snd +
            (cs.T_base_X l.val).pull Env.local_fst + (cs.T_base_Z l.val).pull Env.local_snd +
            T_row_mixed v) -
        (S.J_sys.sys.W v cs.κ₀).cost (a_X.pull Env.local_fst + a_Z.pull Env.local_snd)) / cs.denom
    let wt_raw (v : FinPlace (EM spec.base pf.M)) (l : Fin cs.L_star) : ℝ :=
      ((S.J_sys.sys.W v cs.κ₀).cost (a_X + cs.T_base_X l.val + T_row_flag v) -
        (S.J_sys.sys.W v cs.κ₀).cost a_X) / cs.denom
    let tz_raw (v : FinPlace (EM spec.base pf.M)) (l : Fin cs.L_star) : ℝ :=
      ((S.J_sys.sys.W v cs.κ₀).cost (a_Z + cs.T_base_Z l.val) -
        (S.J_sys.sys.W v cs.κ₀).cost a_Z) / cs.denom
    let pivot : ℝ := (∑ v ∈ S.V_0, v.place.weight) *
      (∑ blk : Fin (frameNumBlocks pf), S.t_h blk * pf.X.price (pf.mfr.blockEquiv blk))
    let det : ℝ := pf.X.D_mult_int -
      ∑ p_idx : pf.pres.ιP, pf.X.R_pkt p_idx * SymTransferInputs.FiniteFrame.meanLogScale a p_idx
    let contact : ℝ := ∑ p_idx : pf.pres.ιP, pf.X.C_pkt p_idx
    pivot + pf.X.volume - det - contact -
        (∑ v ∈ S.V_0, v.place.weight) * (cs.err + 2 * δ_bg / cs.denom) ≤
      ∑ v ∈ S.V_0, v.place.weight * 𝔼 l : Fin cs.L_star, (wy_raw v l - wt_raw v l - tz_raw v l) := by
  intro x_row hx T_row_flag xz_row hxz T_row_mixed wy_raw wt_raw tz_raw pivot det contact
  let L_row_f := L_pkt_flat a S.ha_int
  let B_h (v : FinPlace (EM spec.base pf.M)) (blk : Fin (frameNumBlocks pf)) : ℝ :=
    ∑ m : Fin (S.K_p v), (totalOrder (framePortalReqLead S.fsp a S.ha_int S.hclearR v (S.pieceAt v) m blk) : ℝ) * (S.D_k v m).len
  let D_v_h (v : FinPlace (EM spec.base pf.M)) (blk : Fin (frameNumBlocks pf)) : ℝ :=
    ∑ m : Fin (S.K_p v), ∫ u in (S.D_k v m : Set ℝ),
      localColength (framePortalReqLead S.fsp a S.ha_int S.hclearR v (S.pieceAt v) m blk)
        ((framePortal_triportal_hyps S.fsp a S.ha_ne S.ha_int S.hC_pos S.hclearSym S.hclearR v (S.pieceAt v) m).2.2.2.2.2.2.2.2.2.2.2.2 blk)
        (fun j => u * frameFlagWeightsFlat S.fsp v (frameFlatBlockEquiv S.fsp blk j).1) * u⁻¹ ∂logHaar
  let D_mult_v (v : FinPlace (EM spec.base pf.M)) : ℝ :=
    ∑ m : Fin (S.K_p v), (S.D_k v m).width *
      ∑ τ ∈ framePortalSChg pf v (S.S_max v), ((v.resPrime.val : ℝ) ^ τ.1)⁻¹ *
        ∑ idx : Fin (framePortalBTop S.fsp),
          (valDomainOC v.resPrime).val
            (filteredRowDet (fun x y : {x : (_ : Fin (Fintype.card pf.pres.ιP)) ×
                (Fin (S.S_max v + 1) × Gal(EM spec.base pf.M / ℚ)) //
                (reqGr (framePortalReqI S.fsp v (S.pieceAt v) m) L_row_f (frameFlagMatInvFlat pf v)).slot x = τ ∧
                idx.1 + 1 ≤ (reqGr (framePortalReqI S.fsp v (S.pieceAt v) m) L_row_f (frameFlagMatInvFlat pf v)).order x} =>
              evOC (p := v.resPrime) (K := EM spec.base pf.M) τ.1 τ.2
                (framePortalMChg S.fsp a S.hclearR v (S.pieceAt v) m x.1 y.1)))
  let C_v_sum (v : FinPlace (EM spec.base pf.M)) : ℝ :=
    ∑ j : Fin (Fintype.card pf.pres.ιP), ∑ m : Fin (S.K_p v), (S.D_k v m).width *
      @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (S.instLO v)
        (framePortalReqI S.fsp v (S.pieceAt v) m j).slot
        (fun a => ((framePortalReqI S.fsp v (S.pieceAt v) m j).order a : ℝ))
  let Pi_v (v : FinPlace (EM spec.base pf.M)) : ℝ :=
    (∑ blk : Fin (frameNumBlocks pf), (S.t_h blk * B_h v blk + D_v_h v blk)) - D_mult_v v - C_v_sum v
  -- Step 1: Per-place averaged lower bound `Pi_v v - (cs.err + 2 * δ_bg / cs.denom) ≤ 𝔼 l, (...)`
  have hper_v : ∀ v ∈ S.V_0,
      Pi_v v - (cs.err + 2 * δ_bg / cs.denom) ≤
        𝔼 l : Fin cs.L_star, (wy_raw v l - wt_raw v l - tz_raw v l) := fun v hv => by
    let l_ex : ℕ := S.l_extra v
    let Wv := S.J_sys.sys.W v cs.κ₀
    have hWv_at : Wv.At v cs.κ₀ := S.J_sys.sys.W_transfer v cs.hκ₀_pos
    have hbg_prod : Wv.cost (a_X.pull Env.local_fst + a_Z.pull Env.local_snd) =
        Wv.cost a_X + Wv.cost a_Z := hWv_at.cost_prod a_X a_Z
    have hper_l : ∀ l : Fin cs.L_star,
        Pi_v v +
          (((cs.bg_Z 1).net Wv (cs.T_base_Z (l.val + l_ex)) -
              (cs.bg_Z 1).net Wv (cs.T_base_Z l.val)) / cs.denom -
            ((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
              Real.log ((cs.P_mod (l.val + l_ex) : ℝ) / (cs.P_mod l.val : ℝ)) * (cs.T_P - cs.d_bar)) -
          2 * δ_bg / cs.denom ≤
        wy_raw v l - wt_raw v l - tz_raw v l := fun l => by
      let ell_Q : ℝ := cs.denom * Pi_v v
      let ell_F_unit : ℝ := ((S.k_tot + S.r : ℕ) : ℝ) * (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
        Real.log ((cs.P_mod (l.val + l_ex) : ℝ) / (cs.P_mod l.val : ℝ)) * (cs.T_P - cs.d_bar)
      let ell_F : ℝ := cs.denom * ell_F_unit
      have hwarm := prod_exchange_warm_lower S.J_sys.sys cs.hκ₀_pos
        (a_X + cs.T_base_X l.val) (a_X + cs.T_base_X l.val + T_row_flag v)
        (a_Z + cs.T_base_Z l.val) (a_Z + cs.T_base_Z (l.val + l_ex))
        (a_X.pull Env.local_fst + a_Z.pull Env.local_snd +
          (cs.T_base_X l.val).pull Env.local_fst + (cs.T_base_Z l.val).pull Env.local_snd + T_row_mixed v)
        (ell_Q := ell_Q) (ell_F := ell_F)
        (fun L => per_place_exchange_lab S cs a_X ha_X_close.1 a_Z hv l (hstab_tri v hv l) L)
      have hclose_ext := abs_le.mp (Background.net_close hWv_at ha_Z_close (cs.T_base_Z (l.val + l_ex)))
      have hclose_cur := abs_le.mp (Background.net_close hWv_at ha_Z_close (cs.T_base_Z l.val))
      have hcomm_ext : a_Z + cs.T_base_Z (l.val + l_ex) = cs.T_base_Z (l.val + l_ex) + a_Z := add_comm _ _
      have hcomm_cur : a_Z + cs.T_base_Z l.val = cs.T_base_Z l.val + a_Z := add_comm _ _
      rw [hcomm_ext] at hwarm
      have hnum_le :
          ell_Q + ((cs.bg_Z 1).net Wv (cs.T_base_Z (l.val + l_ex)) -
            (cs.bg_Z 1).net Wv (cs.T_base_Z l.val) - ell_F) - 2 * δ_bg ≤
          Wv.cost (a_X.pull Env.local_fst + a_Z.pull Env.local_snd +
              (cs.T_base_X l.val).pull Env.local_fst + (cs.T_base_Z l.val).pull Env.local_snd +
              T_row_mixed v) -
            Wv.cost (a_X + cs.T_base_X l.val + T_row_flag v) -
            Wv.cost (cs.T_base_Z l.val + a_Z) := by
        linarith [hwarm, hclose_ext.2, hclose_cur.1]
      have hdiv := div_le_div_of_nonneg_right hnum_le cs.hdenom_pos.le
      have hLHS :
          (ell_Q + ((cs.bg_Z 1).net Wv (cs.T_base_Z (l.val + l_ex)) -
              (cs.bg_Z 1).net Wv (cs.T_base_Z l.val) - ell_F) - 2 * δ_bg) / cs.denom =
          Pi_v v +
            (((cs.bg_Z 1).net Wv (cs.T_base_Z (l.val + l_ex)) -
                (cs.bg_Z 1).net Wv (cs.T_base_Z l.val)) / cs.denom - ell_F_unit) -
            2 * δ_bg / cs.denom := by
        dsimp only [ell_Q, ell_F]
        field_simp [cs.hdenom_pos.ne']
      have hRHS :
          (Wv.cost (a_X.pull Env.local_fst + a_Z.pull Env.local_snd +
              (cs.T_base_X l.val).pull Env.local_fst + (cs.T_base_Z l.val).pull Env.local_snd +
              T_row_mixed v) -
            Wv.cost (a_X + cs.T_base_X l.val + T_row_flag v) -
            Wv.cost (cs.T_base_Z l.val + a_Z)) / cs.denom =
          wy_raw v l - wt_raw v l - tz_raw v l := by
        dsimp only [wy_raw, wt_raw, tz_raw]
        change (Wv.cost _ - Wv.cost _ - Wv.cost _) / cs.denom =
          (Wv.cost _ - Wv.cost (a_X.pull Env.local_fst + a_Z.pull Env.local_snd)) / cs.denom -
            (Wv.cost _ - Wv.cost a_X) / cs.denom -
            (Wv.cost (a_Z + cs.T_base_Z l.val) - Wv.cost a_Z) / cs.denom
        rw [hbg_prod, hcomm_cur]
        ring
      rw [hLHS, hRHS] at hdiv
      exact hdiv
    have havg := Finset.expect_le_expect (s := Finset.univ) (fun l _ => hper_l l)
    rw [Finset.expect_sub_distrib, Finset.expect_add_distrib,
      Finset.expect_const (Finset.univ_nonempty), Finset.expect_const (Finset.univ_nonempty)] at havg
    have hres := abs_le.mp (cs.reserve_prefix_ext v l_ex (S.hl_extra_pos v) (S.ha_max_ge v hv))
    linarith [havg, hres.1]
  -- Step 2: Sum weighted by `v.place.weight` over `v ∈ S.V_0` and apply `sum_triportal_main_ge`!
  have hsum_v :
      (∑ v ∈ S.V_0, v.place.weight * Pi_v v) -
        (∑ v ∈ S.V_0, v.place.weight) * (cs.err + 2 * δ_bg / cs.denom) ≤
      ∑ v ∈ S.V_0, v.place.weight * 𝔼 l : Fin cs.L_star, (wy_raw v l - wt_raw v l - tz_raw v l) := by
    have hle := Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (hper_v v hv) v.place.weight_pos.le
    refine le_trans (le_of_eq ?_) hle
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hmain := sum_triportal_main_ge S.fsp a S.ha_ne S.ha_int S.hC_pos S.hclearSym S.hclearR
    S.S_0 S.hSP_sub S.hS0_ratio S.hcov_a S.hcov_D
    S.D₀ S.hD₀ S.hD₀_le S.K_p S.S_max S.D_k S.pieceAt S.hD_disj S.hD_union
    S.hgt_Smax S.hpieceAt S.hfold_len S.hfold_width S.instLO S.t_h
  dsimp only [pivot, det, contact, FrameGraphSetup.V_0, Pi_v, B_h, D_v_h, D_mult_v, C_v_sum, L_row_f] at hmain hsum_v ⊢
  linarith [hmain, hsum_v]

end GlobalExchange

end TwoBand.Volume
