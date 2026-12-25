import TwoBand.Volume.Chebotarev
import TwoBand.Volume.ShortRows
import TwoBand.Jets.MultiLayerPack
import OAI.NumberTheory.Beal.NeutralSubstitution.Balance
import OAI.NumberTheory.Beal.NeutralSubstitution.Tile
import OAI.NumberTheory.Beal.NeutralSubstitution.RowRealization
import OAI.NumberTheory.Beal.JetBounds.Cover
import OAI.NumberTheory.Beal.JetBounds.LocalJets
import OAI.NumberTheory.Beal.PrimeEstimate.Main
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# M3.3 · Neutral Substitution for Arbitrary-Rank Filtered Rows (`spectral-main.tex` §8.3, `prop:Dneutral`)

Formalizes Section 8.3 of `spectral-main.tex` (Proposition `prop:Dneutral`, eq. `eq:D-PF`):
1. **Chebotarev bridge & split-prime short intervals**: bridges `ChebotarevResult E` from
   `TwoBand.Volume.Chebotarev` to `HasChebotarevTheta E` (`ShortRows`) and split unramified
   short-interval prime existence (`HasSplitPrimeShortInterval E`).
2. **Simultaneous multi-family period covering (`covering_discrete_family`)**: extends
   `NeutralSubstitution.Periods` to finite families of discrete bounded-gap band sets
   (matching `AdmissibleBlock.lem_Drows`), simultaneously covered by a single completely split
   unramified prime `P` with `O_δ(log P)` bands per pair `(h, σ)`.
3. **Arbitrary-order jet calculus & Frobenius transfer (`HasOrderJet`, `hasOrderJet_frob`)**:
   uses `TwoBand.Jets.MultiLayerPack.jet_twist_order`, `TwoBand.Jets.ArbitraryOrder.jet_mono_order`,
   `TwoBand.Jets.ArbitraryOrder.jet_unit'`, and `OAI.NumberTheory.Beal.Jets.lower` to transfer
   order-`q` jets (`q ≥ 1`) across unramified Frobenius with energy allowance `q log p`
   (`spectral-main.tex` Fig. `fig:Dpole`), including unit-multiplier cancellation and
   triangularization jet supply (`filteredJetSupply_of_triangularization`).
4. **Per-conjugate tile saturation (`covers_per_conj`, `tile_increment_per_conj`)**:
   generalizes `NeutralSubstitution.Tile` to conjugate-dependent band families
   `D : Gal(E/ℚ) → ι → Band` at split unramified primes (`frob v = 1`).
5. **Arbitrary-rank `r ≥ 1` row realization, denominator clearing, flag taps, and resonant poles**:
   generalizes `RowRealization` and `DenominatorCost` from `Fin 2` to arbitrary rank `r`,
   arbitrary integral flag matrices `F_v ∈ Mat_r(𝓞 E)` and real weights `w_v : Fin r → ℝ`,
   and arbitrary-order multi-pole lattice conditions `ResPoleContains` (including adapters from
   `ScalarResContains` and `SymResContains` and unimodular basis completions).
6. **Multi-band resonant primes & cooling plans (`MultiBandCoolingPlan`)**:
   tracks resonant primes across a finite `SlotPartition` and builds simultaneous cooling plans
   with total weighted cost `O_δ(log P)`.
7. **Main Theorem `prop_Dneutral` (`eq:D-PF`)**:
   proves neutral substitution for arbitrary-rank multi-block filtered signals under:
   - a general Mode-R / `thm:A` product-formula interface (`ModeRPFBound`) allowing arbitrary
     `archCost` (`𝒜_∞`) and arbitrary `Δ_h ≥ 0` (including `Δ_h = 0` with nonzero weights);
   - bare `WindowPrice.System E` (`prop_Dneutral_of_system`) with `archCost = κ * T_base.fee`
     when `0 < Δ_h`;
   - direct `AdmissibleBlock` + `ChebotarevResult` instantiation (`prop_Dneutral_admissible`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Volume

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.NeutralSubstitution
open scoped Classical BigOperators Topology

/-! ## Section 1 · Chebotarev Bridge and Split-Prime Short Intervals -/

section ChebotarevBridge

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- A rational prime `p` has a split unramified place in `E` if some place `v | p` satisfies
`v.abv (discr E) = 1` and `frob v = 1`. -/
def IsGoodSplitPrime (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (p : Nat.Primes) : Prop :=
  ∃ v : FinPlace E, v.resPrime = p ∧ v.abv (NumberField.discr E) = 1 ∧ frob v = 1

lemma IsSplitUnramified.toGoodSplitPrime {p : Nat.Primes} (hp : IsSplitUnramified E p) :
    IsGoodSplitPrime E p := by
  obtain ⟨_ | v, hv⟩ := Place.base_surjective (K := E) (some p)
  · contradiction
  have hres : v.resPrime = p := Option.some.inj hv
  have hmem : v ∈ pPlaces E p.val := mem_pPlaces.mpr (congrArg Subtype.val hres)
  exact ⟨v, hres, hp v hmem⟩

/-- Short-interval existence of primes with a split unramified place in `E`, on the logarithmic scale:
`y < log p < y + exp (-c √y)` for all sufficiently large `y`. -/
def HasSplitPrimeShortInterval (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ y : ℝ in atTop,
    ∃ p : Nat.Primes, y < Real.log p.val ∧
      Real.log p.val < y + Real.exp (-c * Real.sqrt y) ∧ IsGoodSplitPrime E p

/-- Convert `ChebotarevResult.theta` from `Chebotarev.lean` directly to `HasChebotarevTheta`
from `ShortRows.lean`. -/
theorem ChebotarevResult.toHasChebotarevTheta (hCheb : ChebotarevResult E) :
    HasChebotarevTheta E := by
  intro φ
  obtain ⟨C, hC, htheta⟩ := hCheb.theta φ
  have herr : Tendsto (fun X : ℝ => C * Real.exp (-hCheb.c * Real.sqrt (Real.log X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X : ℝ => Real.exp (-(hCheb.c * Real.sqrt (Real.log X)))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_sqrt_atTop.comp tendsto_log_atTop).const_mul_atTop hCheb.c_pos)
    simpa [neg_mul] using h1.const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ herr
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hbound := htheta X hX
  have hwt : unramFrobWeight E φ = frobWeight E φ := rfl
  rw [Real.norm_eq_abs, hwt, div_sub' hXpos.ne', abs_div, abs_of_pos hXpos,
    div_le_iff₀ hXpos, ← div_eq_mul_inv]
  exact hbound.trans_eq (by ring)

/-- Convert `ChebotarevResult.split_prime_exists` to logarithmic short intervals
`HasSplitPrimeShortInterval E`. -/
theorem ChebotarevResult.toSplitPrimeShortInterval (hCheb : ChebotarevResult E) :
    HasSplitPrimeShortInterval E := by
  obtain ⟨c', hc', hex⟩ := hCheb.split_prime_exists
  refine ⟨c', hc', ?_⟩
  filter_upwards [tendsto_exp_atTop.eventually hex, eventually_gt_atTop (0 : ℝ)] with y hy hypos
  obtain ⟨p, hlo, hhi, hsplit⟩ := hy
  have hppos : (0 : ℝ) < (p.val : ℝ) := prime_pos_real p
  refine ⟨p, ?_, ?_, hsplit.toGoodSplitPrime⟩
  · exact (Real.lt_log_iff_exp_lt hppos).mpr hlo
  · rw [Real.log_exp] at hhi
    have hu : (0 : ℝ) < Real.exp (-c' * Real.sqrt y) := Real.exp_pos _
    have hlt : 1 + Real.exp (-c' * Real.sqrt y) < Real.exp (Real.exp (-c' * Real.sqrt y)) := by
      simpa [add_comm] using Real.add_one_lt_exp hu.ne'
    have hprod : (p.val : ℝ) < Real.exp (y + Real.exp (-c' * Real.sqrt y)) := by
      rw [Real.exp_add]
      exact hhi.trans_lt (mul_lt_mul_of_pos_left hlt (Real.exp_pos y))
    exact (Real.log_lt_iff_lt_exp hppos).mpr hprod

end ChebotarevBridge

/-! ## Section 2 · Simultaneous Multi-Family Period Covering with Split Primes (`§8.3`) -/

section MultiFamilyPeriods

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- Two log phases agree to within `δ`, modulo period `L`. -/
def PhaseClose (δ L x y : ℝ) : Prop :=
  ∃ n : ℤ, |x - y - n * L| ≤ δ

private lemma add_period_split (hSplit : HasSplitPrimeShortInterval E) {δ : ℝ} (hδ : 0 < δ)
    {ι : Type} [Fintype ι] (L : ι → ℝ) (hL : ∀ i, 0 < L i) (d R : ℝ) :
    ∃ p : Nat.Primes, R ≤ Real.log p.val ∧ IsGoodSplitPrime E p ∧
      ∀ i, PhaseClose δ (L i) (Real.log p.val) d := by
  obtain ⟨c, hc, hc'⟩ := hSplit
  have herr : ∀ᶠ x : ℝ in atTop, Real.exp (-c * Real.sqrt x) ≤ δ / 2 := by
    simp only [neg_mul]
    exact (tendsto_exp_neg_atTop_nhds_zero.comp <| tendsto_sqrt_atTop.const_mul_atTop hc)
      |>.eventually_le_const (half_pos hδ)
  have hfact (i) : Fact (0 < L i) := ⟨hL i⟩
  let a (i) : AddCircle (L i) := (1 : ℝ)
  have hrec := (mapClusterPt_zero_atTop_nsmul a).frequently
    (p := fun x => ‖x‖ < δ / 2)
    (continuous_norm.continuousAt.eventually (gt_mem_nhds <| by simpa using half_pos hδ))
  obtain ⟨n, hn, ⟨p, hp, hp', hsp⟩, he, hR⟩ := (hrec.and_eventually
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds (g := fun _ => d)).eventually
      (hc'.and <| herr.and (eventually_ge_atTop R)))).exists
  refine ⟨p, hR.trans hp.le, hsp, fun i => ?_⟩
  have hi := (norm_le_pi_norm _ i).trans hn.le
  simp only [Pi.smul_apply, a, ← AddCircle.coe_nsmul] at hi
  rw [AddCircle.norm_eq, nsmul_eq_mul, mul_one] at hi
  exact ⟨round ((L i)⁻¹ * n), abs_le.mpr (by
    constructor <;> linarith [(abs_le.mp hi).1, (abs_le.mp hi).2])⟩

private lemma mesh_step {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) :
    ∃ n : ℕ, (n : ℝ) ≤ x / d ∧ |(n : ℝ) * d - x| ≤ d := by
  have hlo := Nat.floor_le (div_nonneg hx hd.le)
  have hhi := Nat.lt_floor_add_one (x / d)
  exact ⟨_, hlo, abs_le.mpr (by
    constructor
    · linarith [(div_lt_iff₀ hd).mp hhi]
    · linarith [(le_div_iff₀ hd).mp hlo])⟩

private lemma tune_phase {d δ L y t x D : ℝ} {n : ℕ}
    (hx : PhaseClose d L x (y - t)) (hD : PhaseClose δ L D d)
    (hδ : (n : ℝ) * δ ≤ d) (hn : |(n : ℝ) * d - x| ≤ d) :
    PhaseClose (3 * d) L (t + n * D) y := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨m, hm⟩ := hD
  refine ⟨k + n * m, ?_⟩
  push_cast
  calc
    |t + (n : ℝ) * D - y - ((k : ℝ) + (n : ℝ) * (m : ℝ)) * L|
      = |(x - (y - t) - (k : ℝ) * L) + (n : ℝ) * (D - d - (m : ℝ) * L) + ((n : ℝ) * d - x)| := by
        congr 1; ring
    _ ≤ |x - (y - t) - (k : ℝ) * L| + |(n : ℝ) * (D - d - (m : ℝ) * L)| + |(n : ℝ) * d - x| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ 3 * d := by
        rw [abs_mul, Nat.abs_cast]
        linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)]

private lemma approx_crt_split (hSplit : HasSplitPrimeShortInterval E) (R : ℝ) (M : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Fin M → Nat.Primes, (∀ i, R ≤ Real.log (P i).val ∧ IsGoodSplitPrime E (P i)) ∧
      ∃ T ≥ (0 : ℝ), ∀ y : Fin M → ℝ, ∃ x ∈ Set.Icc 0 T,
        ∀ i, PhaseClose ε (Real.log (P i).val) x (y i) := by
  induction M generalizing ε with
  | zero =>
      exact ⟨Fin.elim0, (fun i => Fin.elim0 i), 0, le_rfl, fun _ =>
        ⟨0, Set.left_mem_Icc.mpr le_rfl, fun i => Fin.elim0 i⟩⟩
  | succ M ih =>
    let d := ε / 3
    have hd : 0 < d := by unfold d; positivity
    obtain ⟨P, hP, T, hT, hc⟩ := ih hd
    let δ := d / (T / d + 1)
    obtain ⟨q, hq, hqsp, hq'⟩ := add_period_split hSplit (δ := δ) (by unfold δ; positivity)
      (fun i => Real.log (P i).val) (fun _ => prime_log_pos_real _) d R
    let D := Real.log q.val
    have hD : 0 < D := prime_log_pos_real _
    refine ⟨Fin.cons q P, ?_, D + (T / d) * D, by positivity, ?_⟩
    · simpa [Fin.forall_fin_succ] using And.intro ⟨hq, hqsp⟩ hP
    intro y
    obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hD (y 0) 0).exists
    rw [zsmul_eq_mul, zero_add] at hk
    let t := y 0 + (k : ℝ) * D
    change t ∈ Set.Ico 0 D at hk
    obtain ⟨x, hx, hxy⟩ := hc (fun i => y i.succ - t)
    obtain ⟨n, hn, hn'⟩ := mesh_step hx.1 hd
    have hnT := hn.trans (div_le_div_of_nonneg_right hx.2 hd.le)
    have hδ : (n : ℝ) * δ ≤ d := by
      unfold δ
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm _ d]
      exact mul_le_mul_of_nonneg_left (hnT.trans (lt_add_one _).le) hd.le
    refine ⟨t + (n : ℝ) * D, ⟨add_nonneg hk.1 (by positivity),
      add_le_add hk.2.le (mul_le_mul_of_nonneg_right hnT hD.le)⟩, ?_⟩
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    constructor
    · refine ⟨k + n, ?_⟩
      dsimp [t, D]
      push_cast
      ring_nf
      simpa using hε.le
    · intro i
      rw [show ε = 3 * d by unfold d; ring]
      exact tune_phase (hxy i) (hq' i) hδ hn'

/-- Simultaneous dense-period theorem for a **finite family** of syndetic predicates `A k`
using approximate CRT + pigeonhole over `Fintype.card κ_idx * N` split unramified primes. -/
theorem dense_period_family (hSplit : HasSplitPrimeShortInterval E)
    {κ_idx : Type} [Fintype κ_idx] {N : ℕ}
    (f : κ_idx → Fin N → ℝ) (A : κ_idx → ℝ → Prop)
    (h : ∀ k, ∀ᶠ t in atTop, ∃ i, A k (t + f k i))
    {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ p : Nat.Primes, R ≤ Real.log p.val ∧ IsGoodSplitPrime E p ∧
      ∀ (k : κ_idx) (B y : ℝ), ∃ t ≥ B, A k t ∧ PhaseClose ε (Real.log p.val) t y := by
  by_cases hne : IsEmpty κ_idx
  · obtain ⟨P, hP, _, _, _⟩ := approx_crt_split hSplit R 1 hε
    exact ⟨P 0, (hP 0).1, (hP 0).2, fun k => hne.elim k⟩
  have : Nonempty κ_idx := not_isEmpty_iff.mp hne
  let K_cnt : ℕ := Fintype.card κ_idx
  let M : ℕ := K_cnt * (N - 1) + 1
  obtain ⟨P, hP, T, -, hc⟩ := approx_crt_split hSplit R M hε
  by_contra! hbad
  choose k_bad B_bad y_bad hy using (fun i : Fin M => hbad (P i) (hP i).1 (hP i).2)
  -- Pigeonhole: some `k₀ : κ_idx` appears at least `N` times among `k_bad : Fin M → κ_idx`.
  have hpig : ∃ k₀ : κ_idx, N ≤ (Finset.univ.filter (fun i : Fin M => k_bad i = k₀)).card := by
    by_contra! hsmall
    have hsum : ∑ k : κ_idx, (Finset.univ.filter (fun i : Fin M => k_bad i = k)).card = M := by
      have hcard := Finset.card_eq_sum_card_fiberwise (f := k_bad)
        (s := (Finset.univ : Finset (Fin M))) (t := (Finset.univ : Finset κ_idx))
        (fun _ _ => Finset.mem_univ _)
      simpa using hcard.symm
    have hle : ∑ k : κ_idx, (Finset.univ.filter (fun i : Fin M => k_bad i = k)).card ≤
        ∑ _k : κ_idx, (N - 1) :=
      Finset.sum_le_sum fun k _ => Nat.le_sub_one_of_lt (hsmall k)
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    dsimp only [M, K_cnt] at hle
    omega
  obtain ⟨k₀, hk₀⟩ := hpig
  let fib := Finset.univ.filter (fun i : Fin M => k_bad i = k₀)
  have hfib_emb : ∃ idx : Fin N ↪ Fin M, ∀ j : Fin N, k_bad (idx j) = k₀ := by
    let e := fib.equivFin
    refine ⟨⟨fun j => (e.symm ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk₀⟩).val, ?_⟩, fun j => ?_⟩
    · intro j₁ j₂ heq
      have h1 : e.symm ⟨j₁.val, Nat.lt_of_lt_of_le j₁.isLt hk₀⟩ =
          e.symm ⟨j₂.val, Nat.lt_of_lt_of_le j₂.isLt hk₀⟩ := Subtype.ext heq
      have h2 := e.symm.injective h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    · exact (Finset.mem_filter.mp (e.symm ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk₀⟩).property).2
  obtain ⟨idx, hidx⟩ := hfib_emb
  have ht : ∀ᶠ t in atTop, ∀ j : Fin N, B_bad (idx j) ≤ t + f k₀ j := by
    rw [eventually_all]
    intro j
    filter_upwards [eventually_ge_atTop (B_bad (idx j) - f k₀ j)] with t ht
    exact sub_le_iff_le_add.mp ht
  obtain ⟨t, ht⟩ := eventually_atTop.mp ((h k₀).and ht)
  let target : Fin M → ℝ := fun i =>
    if hmem : ∃ j : Fin N, idx j = i then
      y_bad i - f k₀ hmem.choose - t
    else 0
  obtain ⟨x, hx, hxy⟩ := hc target
  obtain ⟨⟨j, hjA⟩, hb⟩ := ht (t + x) (le_add_of_nonneg_right hx.1)
  have htarget_j : target (idx j) = y_bad (idx j) - f k₀ j - t := by
    dsimp only [target]
    rw [dite_eq_left_of_eq_true (eq_true (show ∃ j' : Fin N, idx j' = idx j from ⟨j, rfl⟩))]
    have hch : (Exists.choose (show ∃ j' : Fin N, idx j' = idx j from ⟨j, rfl⟩)) = j :=
      idx.injective (Exists.choose_spec (show ∃ j' : Fin N, idx j' = idx j from ⟨j, rfl⟩))
    rw [hch]
  have hclose_j := hxy (idx j)
  rw [htarget_j] at hclose_j
  have hA_kbad : A (k_bad (idx j)) (t + x + f k₀ j) := by rw [hidx j]; exact hjA
  apply hy (idx j) (t + x + f k₀ j) (hb j) hA_kbad
  obtain ⟨n_int, hn_int⟩ := hclose_j
  exact ⟨n_int, by
    rw [show t + x + f k₀ j - y_bad (idx j) = x - (y_bad (idx j) - f k₀ j - t) by ring]
    exact hn_int⟩

/-- Simultaneous covering of `ℝ / (log p) ℤ` by discrete bounded-gap families `A : κ_idx → ℕ → Prop`
on bands `[(exp δ)^m, (exp δ)^(m+1)]` using ONE split unramified prime `p` (`spectral-main.tex`
lines 12617–12654). -/
theorem covering_discrete_family (hSplit : HasSplitPrimeShortInterval E)
    {κ_idx : Type} [Fintype κ_idx] {δ : ℝ} (hδ : 0 < δ)
    (A : κ_idx → ℕ → Prop)
    (hgap : ∀ k : κ_idx, ∃ N₀ G : ℕ, 0 < G ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ m : ℕ, n ≤ m ∧ m ≤ n + G ∧ A k m) :
    ∃ C > (0 : ℝ), ∀ R : ℝ,
      ∃ p : Nat.Primes, R ≤ Real.log p.val ∧ IsGoodSplitPrime E p ∧
        ∃ m : ℕ, (m : ℝ) ≤ C * Real.log p.val ∧
          ∀ B : ℝ, ∃ idx : κ_idx → Fin m → ℕ,
            (∀ k i, B ≤ (Real.exp δ) ^ (idx k i) ∧ A k (idx k i)) ∧
            (∀ k, Covers p (fun i => logBand hδ ((idx k i : ℝ) * δ))) := by
  choose N₀ G hGpos hG using hgap
  let Gmax : ℕ := Finset.univ.sup G
  let N_off : ℕ := 4 * (Gmax + 1) + 1
  -- Continuous thickening `A_cont k t := ∃ n, A k n ∧ |n * δ - t| ≤ δ / 8`.
  let A_cont (k : κ_idx) (t : ℝ) : Prop :=
    ∃ n : ℕ, A k n ∧ |(n : ℝ) * δ - t| ≤ δ / 8
  let f_off (_k : κ_idx) (i : Fin N_off) : ℝ := (i.val : ℝ) * (δ / 4)
  have hsynd : ∀ k : κ_idx, ∀ᶠ t : ℝ in atTop, ∃ i : Fin N_off, A_cont k (t + f_off k i) := by
    intro k
    filter_upwards [eventually_ge_atTop ((N₀ k : ℝ) * δ)] with t ht
    let n₀ : ℕ := ⌈t / δ⌉₊
    have hn₀_ge : N₀ k ≤ n₀ := by
      have h1 : (N₀ k : ℝ) ≤ t / δ := (le_div_iff₀ hδ).mpr ht
      exact_mod_cast h1.trans (Nat.le_ceil (t / δ))
    obtain ⟨n_hit, hlo, hhi, hA⟩ := hG k n₀ hn₀_ge
    have hdiff_nn : 0 ≤ (n_hit : ℝ) * δ - t := by
      have hceil : t / δ ≤ (n₀ : ℝ) := Nat.le_ceil (t / δ)
      have ht_le : t ≤ (n₀ : ℝ) * δ := (div_le_iff₀ hδ).mp hceil
      have hn_le : (n₀ : ℝ) * δ ≤ (n_hit : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlo) hδ.le
      linarith
    have hdiff_le : (n_hit : ℝ) * δ - t ≤ ((Gmax + 1 : ℕ) : ℝ) * δ := by
      have ht_nn : 0 ≤ t / δ := by
        exact div_nonneg ((mul_nonneg (Nat.cast_nonneg _) hδ.le).trans ht) hδ.le
      have hceil_lt : (n₀ : ℝ) < t / δ + 1 := Nat.ceil_lt_add_one ht_nn
      have hG_le : G k ≤ Gmax := Finset.le_sup (f := G) (Finset.mem_univ k)
      have hn_le : (n_hit : ℝ) ≤ (n₀ : ℝ) + (Gmax : ℝ) := by
        exact_mod_cast hhi.trans (Nat.add_le_add_left hG_le n₀)
      have hn_lt : (n_hit : ℝ) * δ < (t / δ + 1 + (Gmax : ℝ)) * δ := by
        have h1 : (n_hit : ℝ) < t / δ + 1 + (Gmax : ℝ) := by linarith
        exact mul_lt_mul_of_pos_right h1 hδ
      have hrw : (t / δ + 1 + (Gmax : ℝ)) * δ = t + ((Gmax + 1 : ℕ) : ℝ) * δ := by
        push_cast; field_simp; ring
      linarith
    let q_idx : ℕ := ⌊((n_hit : ℝ) * δ - t) / (δ / 4) + 1 / 2⌋₊
    have hq_lt : q_idx < N_off := by
      have hdiv_le : ((n_hit : ℝ) * δ - t) / (δ / 4) ≤ 4 * ((Gmax + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < δ / 4)]
        linarith
      have hfloor_le : (q_idx : ℝ) ≤ 4 * ((Gmax + 1 : ℕ) : ℝ) + 1 / 2 := by
        exact (Nat.floor_le (by positivity)).trans (by linarith)
      have hnat : q_idx ≤ 4 * (Gmax + 1) := by
        by_contra! hgt
        have hgt' : (4 * (Gmax + 1) + 1 : ℝ) ≤ (q_idx : ℝ) := by exact_mod_cast hgt
        push_cast at hfloor_le
        linarith
      dsimp only [N_off]
      omega
    refine ⟨⟨q_idx, hq_lt⟩, n_hit, hA, ?_⟩
    have hfl1 : (q_idx : ℝ) ≤ ((n_hit : ℝ) * δ - t) / (δ / 4) + 1 / 2 :=
      Nat.floor_le (by positivity)
    have hfl2 : ((n_hit : ℝ) * δ - t) / (δ / 4) + 1 / 2 < (q_idx : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have habs : |((n_hit : ℝ) * δ - t) / (δ / 4) - (q_idx : ℝ)| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hmul := mul_le_mul_of_nonneg_right habs (show (0 : ℝ) ≤ δ / 4 by positivity)
    have hrew : |((n_hit : ℝ) * δ - t) / (δ / 4) - (q_idx : ℝ)| * (δ / 4) =
        |(n_hit : ℝ) * δ - (t + f_off k ⟨q_idx, hq_lt⟩)| := by
      have hpos4 : 0 < δ / 4 := by positivity
      calc
        |((n_hit : ℝ) * δ - t) / (δ / 4) - (q_idx : ℝ)| * (δ / 4)
          = |((n_hit : ℝ) * δ - t) / (δ / 4) - (q_idx : ℝ)| * |δ / 4| := by
            rw [abs_of_pos hpos4]
        _ = |(((n_hit : ℝ) * δ - t) / (δ / 4) - (q_idx : ℝ)) * (δ / 4)| := (abs_mul _ _).symm
        _ = |(n_hit : ℝ) * δ - (t + f_off k ⟨q_idx, hq_lt⟩)| := by
            congr 1; dsimp only [f_off]; field_simp; ring
    rw [hrew] at hmul
    linarith
  let d_step : ℝ := δ / 8
  have hd_step : 0 < d_step := by unfold d_step; positivity
  refine ⟨1 / d_step + 1, by positivity, fun R => ?_⟩
  obtain ⟨p, hp, hsp, hdense⟩ :=
    dense_period_family hSplit f_off A_cont hsynd hd_step (max R 1)
  let L_per : ℝ := Real.log p.val
  have hL1 : 1 ≤ L_per := le_trans (le_max_right ..) hp
  have hLpos : 0 < L_per := zero_lt_one.trans_le hL1
  let m : ℕ := ⌊L_per / d_step⌋₊ + 1
  refine ⟨p, le_trans (le_max_left ..) hp, hsp, m, ?_, ?_⟩
  · rw [add_mul, one_div_mul_eq_div, one_mul]
    simpa [m] using add_le_add (Nat.floor_le (div_pos hLpos hd_step).le) hL1
  intro B
  let B_log : ℝ := Real.log (max B 1) + δ / 8
  have hex : ∀ (k : κ_idx) (i : Fin m),
      ∃ n : ℕ, B ≤ (Real.exp δ) ^ n ∧ A k n ∧
        PhaseClose (δ / 4) L_per ((n : ℝ) * δ) ((i.val : ℝ) * d_step - δ / 2) := by
    intro k i
    obtain ⟨t, htB, ⟨n, hAn, hnt⟩, ⟨j_int, hj_int⟩⟩ :=
      hdense k B_log ((i.val : ℝ) * d_step - δ / 2)
    refine ⟨n, ?_, hAn, j_int, ?_⟩
    · have hnd_ge : Real.log (max B 1) ≤ (n : ℝ) * δ := by
        have h1 := (abs_le.mp hnt).1
        dsimp only [B_log] at htB
        linarith
      have hmax_le : max B 1 ≤ Real.exp ((n : ℝ) * δ) := by
        rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right B 1))]
        exact Real.exp_le_exp.mpr hnd_ge
      rw [← Real.exp_nat_mul]
      exact (le_max_left B 1).trans hmax_le
    · calc
        |(n : ℝ) * δ - ((i.val : ℝ) * d_step - δ / 2) - (j_int : ℝ) * L_per|
          = |((n : ℝ) * δ - t) + (t - ((i.val : ℝ) * d_step - δ / 2) - (j_int : ℝ) * L_per)| := by
            congr 1; ring
        _ ≤ |(n : ℝ) * δ - t| + |t - ((i.val : ℝ) * d_step - δ / 2) - (j_int : ℝ) * L_per| :=
            abs_add_le _ _
        _ ≤ δ / 8 + d_step := add_le_add hnt hj_int
        _ = δ / 4 := by dsimp only [d_step]; ring
  choose idx hidx_B hidx_A hidx_close using hex
  refine ⟨idx, fun k i => ⟨hidx_B k i, hidx_A k i⟩, fun k u hu => ?_⟩
  obtain ⟨q_int, hq_int⟩ := (existsUnique_add_zsmul_mem_Ico hLpos (Real.log u) 0).exists
  rw [zsmul_eq_mul, zero_add] at hq_int
  obtain ⟨n_mesh, hn_mesh, hn_err⟩ := mesh_step hq_int.1 hd_step
  let i : Fin m := ⟨n_mesh, Nat.lt_succ_iff.mpr (Nat.le_floor (hn_mesh.trans
    (div_le_div_of_nonneg_right hq_int.2.le hd_step.le)))⟩
  obtain ⟨j_int, hj_int⟩ := hidx_close k i
  refine ⟨i, q_int + j_int, ?_⟩
  have hpos := mul_pos (zpow_pos (prime_pos_real p) (q_int + j_int)) hu
  rw [Band.mem_iff, logBand_lo, logBand_hi, ← Real.exp_add, ← Real.le_log_iff_exp_le hpos,
    ← Real.log_lt_iff_lt_exp hpos, Real.log_mul (zpow_pos (prime_pos_real p) _).ne' hu.ne',
    Real.log_zpow, Int.cast_add]
  rw [abs_le, show i.val = n_mesh from rfl] at hj_int
  rw [abs_le] at hn_err
  dsimp only [d_step, L_per] at hj_int hn_err
  constructor <;> linarith

end MultiFamilyPeriods

/-! ## Section 3 · Arbitrary-Order Jet Supply and Frobenius Pole Transfer (`§8.3`, Fig. `fig:Dpole`) -/

section ArbitraryOrderJets

variable {E : Type} [Field E] [NumberField E]

/-- Semantic arbitrary-order jet supply in a positive-scale lab `L : ScaledModel v κ`:
`x` supplies the order-`q` jet at slot `s` (action `s.σ⁻¹ • x`) through height `t` from floor zero
across cut `c`, uniformly in every available prism frame of sufficiently high precision `b.n`. -/
def HasOrderJet {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ)
    (W : World L.series) (c : Cut) (s : Slot E) (q : ℕ) (t : ℝ)
    (x : W.Val (fun _ => 𝓞 E)) : Prop :=
  ∀ (P : Jets.Prism v.resPrime E), Jets.Available v P →
    ∃ N₀ : ℕ, ∀ (b : Jets.Budget v.resPrime) (T : Jets.Frame L.series P b),
      Jets.Ready T → N₀ ≤ b.n → 2 * q ≤ b.n →
      ∀ (g : Jets.Strip b), g.Wants (Jets.freq v κ 0) s.band t →
        W.Supplies c (T.jet c.J (0, Jets.emb v s.σ) q g) (T.push W x)

namespace HasOrderJet

variable {v : FinPlace E} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {s : Slot E} {q : ℕ} {t : ℝ}
variable {x y : W.Val (fun _ => 𝓞 E)}

theorem exact (hx : W.HasTapMod c t 0 x) :
    HasOrderJet L W c s q t x :=
  fun _ _ => ⟨0, fun _ T _ _ _ _ hg => Jets.Frame.supply_exact (T.ceil_jet _ _ _ hg.1) hx⟩

theorem zero : HasOrderJet L W c s q t 0 :=
  exact World.hasTapMod_zero

theorem add (hx : HasOrderJet L W c s q t x) (hy : HasOrderJet L W c s q t y) :
    HasOrderJet L W c s q t (x + y) := by
  intro P av
  obtain ⟨N₁, h₁⟩ := hx P av
  obtain ⟨N₂, h₂⟩ := hy P av
  refine ⟨max N₁ N₂, fun b T hr hN hq g hg => ?_⟩
  rw [map_add]
  exact (h₁ b T hr (le_trans (le_max_left ..) hN) hq g hg).add
    (h₂ b T hr (le_trans (le_max_right ..) hN) hq g hg)

theorem smul (hx : HasOrderJet L W c s q t x) (a : 𝓞 E) :
    HasOrderJet L W c s q t (a • x) := by
  intro P av
  obtain ⟨N₀, h₀⟩ := hx P av
  exact ⟨N₀, fun b T hr hN hq g hg =>
    Jets.Frame.supply_smul (T.stable_jet _ _ _ _) (h₀ b T hr hN hq g hg) a⟩

theorem neg (hx : HasOrderJet L W c s q t x) :
    HasOrderJet L W c s q t (-x) := by
  simpa using hx.smul (-1)

theorem sub (hx : HasOrderJet L W c s q t x) (hy : HasOrderJet L W c s q t y) :
    HasOrderJet L W c s q t (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem sum {ι : Type*} {S : Finset ι} {f : ι → W.Val (fun _ => 𝓞 E)}
    (hf : ∀ i ∈ S, HasOrderJet L W c s q t (f i)) :
    HasOrderJet L W c s q t (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using zero
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem pointwise_sum {ι : Type*} {S : Finset ι} {f : ι → W.Val (fun _ => 𝓞 E)}
    (hf : ∀ i ∈ S, HasOrderJet L W c s q t (f i)) :
    HasOrderJet L W c s q t (fun n ω => ∑ i ∈ S, f i n ω) := by
  have heq : (fun n ω => ∑ i ∈ S, f i n ω) = ∑ i ∈ S, f i := by
    funext n ω; simp
  rw [heq]
  exact sum hf

theorem congr (hx : HasOrderJet L W c s q t x) (h : ∀ᶠ i in L.U, x i = y i) :
    HasOrderJet L W c s q t y := by
  intro P av
  obtain ⟨N₀, h₀⟩ := hx P av
  refine ⟨N₀, fun b T hr hN hq g hg => (h₀ b T hr hN hq g hg).congr ?_⟩
  filter_upwards [h] with i hi
  funext ω
  simp [Jets.Frame.push, hi]

theorem mono_order {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) (hx : HasOrderJet L W c s q₂ t x) :
    HasOrderJet L W c s q₁ t x := by
  intro P av
  obtain ⟨N₀, h₀⟩ := hx P av
  refine ⟨max N₀ (2 * q₂), fun b T hr hN _ g hg => ?_⟩
  have h2q₂ : 2 * q₂ ≤ b.n := le_trans (le_max_right ..) hN
  exact (h₀ b T hr (le_trans (le_max_left ..) hN) h2q₂ g hg).mono
    (TwoBand.Jets.jet_mono_order T c.J (0, Jets.emb v s.σ) hq (by omega) g)

theorem mono_top {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (hx : HasOrderJet L W c s q t₂ x) :
    HasOrderJet L W c s q t₁ x := by
  intro P av
  obtain ⟨N₀, h₀⟩ := hx P av
  exact ⟨N₀, fun b T hr hN hq g hg =>
    h₀ b T hr hN hq g ⟨fun r hr' => (hg.1 r hr').trans ht, hg.2⟩⟩

theorem mono_band {s₁ s₂ : Slot E} (hσ : s₁.σ = s₂.σ) (hb : s₁.band ≤ s₂.band)
    (hx : HasOrderJet L W c s₂ q t x) :
    HasOrderJet L W c s₁ q t x := by
  intro P av
  obtain ⟨N₀, h₀⟩ := hx P av
  refine ⟨N₀, fun b T hr hN hq g hg => ?_⟩
  rw [hσ]
  exact h₀ b T hr hN hq g ⟨hg.1, fun r hr' hnot => hg.2 r hr' fun hmem =>
    hnot ⟨(Band.le_iff.mp hb).1.trans hmem.1, hmem.2.trans_le (Band.le_iff.mp hb).2⟩⟩

theorem of_realizesProfile [Profiles]
    (hx : L.RealizesProfile W c (s.band.up 0 t) (s.σ⁻¹ • x)) :
    HasOrderJet L W c s 1 t x := by
  intro P _
  exact ⟨0, fun b T hr _ _ g hg =>
    hr.of_realizesProfile (Nat.zero_le _) hx (s.band.window_up ..) hg.le⟩

theorem of_feeds [Profiles] (hx : L.Feeds W c s t x) :
    HasOrderJet L W c s 2 t x := by
  intro P _
  exact ⟨0, fun b T hr _ _ g hg => hr.feeds (Nat.zero_le _) hx hg⟩

/-- Unit-multiplier cancellation for arbitrary-order jets (`spectral-main.tex` line 12827):
if `a ∈ 𝓞 E` is a local unit at the slot embedding (`v.abv (s.σ⁻¹ a) = 1`), then an order-`q`
jet on `a • x` supplies the order-`q` jet on `x` (given basic floor typing `W.Typed c.I x ∧ W.At 0 x`). -/
theorem of_unit_smul {a : 𝓞 E} (ha : v.abv (s.σ⁻¹ (a : E)) = 1)
    (htyped : W.Typed c.I x) (hfloor : W.At 0 x)
    (hx : HasOrderJet L W c s q t (a • x)) :
    HasOrderJet L W c s q t x := by
  intro P av
  obtain ⟨N₀, h₀⟩ := hx P av
  refine ⟨N₀, fun b T hr hN hq g hg => ?_⟩
  have hsup := h₀ b T hr hN hq g hg
  have hev : ‖P.ev (0, Jets.emb v s.σ) (P.of a)‖ = 1 := by
    rw [P.ev_of, Jets.emb_norm]
    exact ha
  have hunit := TwoBand.Jets.jet_unit' T c.J (Nat.zero_le _) hq hev g
  rw [← hunit]
  refine World.supplies_pull.mpr ⟨?_, ?_⟩
  · exact World.supplies_bot.mpr (World.has_tap.mpr
      ⟨htyped.map (fun i z => T.global i z), hfloor.map (fun i z => T.global i z)⟩)
  · refine hsup.congr ?_
    filter_upwards [T.compatible a] with i hi
    funext ω
    change T.global i (a * x i ω) = T.C.rep (P.of a) i * T.global i (x i ω)
    rw [map_mul, hi]
    rfl

/-- Arbitrary-order multiplication gate (`TwoBand.Jets.gate_add`, `thm:B1 (iv)`):
combining a `q₁`-jet on `a.left` and a `q₂`-jet on `a.right` on the leaf band yields a
`(q₁ + q₂)`-jet on `a.cut` on `s.band`. -/
theorem gate_add (hk : 0 < κ) {a : OAI.NumberTheory.Beal.Angle} {q₁ q₂ : ℕ} {t h₁ h₂ : ℝ}
    (ht₁ : 0 ≤ h₁) (ht₂ : 0 ≤ h₂) (ht : t ≤ (1 - a.η) / 2 * min h₁ h₂)
    (hx : HasOrderJet L W (.full a.left) ⟨s.σ, a.leaf s.band⟩ q₁ h₁ x)
    (hy : HasOrderJet L W (.full a.right) ⟨s.σ, a.leaf s.band⟩ q₂ h₂ y) :
    HasOrderJet L W a.cut s (q₁ + q₂) t (x * y) := by
  intro P av
  obtain ⟨N₁, hN₁⟩ := hx P av
  obtain ⟨N₂, hN₂⟩ := hy P av
  refine ⟨max N₁ N₂, fun b T hr hN hq g hg => ?_⟩
  have h1 : W.Has (T.jet a.left (0, Jets.emb v s.σ) q₁
      (Jets.Strip.leaf b (Jets.freq_pos (v := v) (m := 0) hk) a s.band h₁)).raw (T.push W x) := by
    have hWants : (Jets.Strip.leaf b (Jets.freq_pos (v := v) (m := 0) hk) a s.band h₁).Wants
        (Jets.freq v κ 0) (a.leaf s.band) h₁ := by
      refine ⟨fun r hr' => ?_, fun r hr' hnot => ?_⟩
      · have hle := Jets.Strip.leaf_le (b := b) (a := a) (D := s.band) (t := h₁)
          (Jets.freq_pos (v := v) (m := 0) hk) r hr'
        by_cases hm : Jets.freq v κ 0 * r ∈ a.leaf s.band
        · rw [(a.leaf s.band).up_of_mem _ _ hm, max_eq_right ht₁] at hle
          exact hle
        · rw [(a.leaf s.band).up_of_notMem _ _ hm] at hle
          exact hle.trans ht₁
      · have hle := Jets.Strip.leaf_le (b := b) (a := a) (D := s.band) (t := h₁)
          (Jets.freq_pos (v := v) (m := 0) hk) r hr'
        rw [(a.leaf s.band).up_of_notMem _ _ hnot] at hle
        exact le_antisymm hle (Jets.Strip.nonneg _ _)
    exact World.supplies_full.mp
      (hN₁ b T hr (le_trans (le_max_left ..) hN) (by omega) _ hWants)
  have h2 : W.Has (T.jet a.right (0, Jets.emb v s.σ) q₂
      (Jets.Strip.leaf b (Jets.freq_pos (v := v) (m := 0) hk) a s.band h₂)).raw (T.push W y) := by
    have hWants : (Jets.Strip.leaf b (Jets.freq_pos (v := v) (m := 0) hk) a s.band h₂).Wants
        (Jets.freq v κ 0) (a.leaf s.band) h₂ := by
      refine ⟨fun r hr' => ?_, fun r hr' hnot => ?_⟩
      · have hle := Jets.Strip.leaf_le (b := b) (a := a) (D := s.band) (t := h₂)
          (Jets.freq_pos (v := v) (m := 0) hk) r hr'
        by_cases hm : Jets.freq v κ 0 * r ∈ a.leaf s.band
        · rw [(a.leaf s.band).up_of_mem _ _ hm, max_eq_right ht₂] at hle
          exact hle
        · rw [(a.leaf s.band).up_of_notMem _ _ hm] at hle
          exact hle.trans ht₂
      · have hle := Jets.Strip.leaf_le (b := b) (a := a) (D := s.band) (t := h₂)
          (Jets.freq_pos (v := v) (m := 0) hk) r hr'
        rw [(a.leaf s.band).up_of_notMem _ _ hnot] at hle
        exact le_antisymm hle (Jets.Strip.nonneg _ _)
    exact World.supplies_full.mp
      (hN₂ b T hr (le_trans (le_max_right ..) hN) (by omega) _ hWants)
  rw [map_mul]
  rw [mul_min_of_nonneg _ _ (Jets.Strip.ratio_pos a).le, le_min_iff] at ht
  refine TwoBand.Jets.gate_add T (Nat.zero_le _) hq ?_ ?_ h1 h2
  · refine hg.gate ?_ (Jets.Strip.lit_leaf _ ht₁) Jets.Strip.lit_bot
    simpa using ht.1
  · refine hg.gate ?_ Jets.Strip.lit_bot (Jets.Strip.lit_leaf _ ht₂)
    simpa using ht.2

end HasOrderJet

private lemma frame_one_precision {v : FinPlace E} {κ : ℝ} {P : Jets.Prism v.resPrime E}
    (av : Jets.Available v P) (L : ScaledModel v κ) (hk : 0 < κ) {f : ℝ → ℝ} (hf : Window 0 f)
    (N_min : ℕ) :
    ∃ (b : Jets.Budget v.resPrime) (T : Jets.Frame L.series P b) (g : Jets.Strip b),
      Jets.Ready T ∧ 1 ≤ b.shifts ∧ N_min ≤ b.n ∧
        ∀ r, 0 < r → g r = f (Jets.freq v κ 1 * r) := by
  have w := hf.dilate (Jets.freq_pos (v := v) (m := 1) hk)
  obtain ⟨M, hM⟩ := w.bdd
  obtain ⟨_, u, hp, hu, high⟩ := w.band.compactRange
  obtain ⟨b, T, hr, he, hs, hn⟩ := Jets.available av L hk (u * M) 1 N_min
  refine ⟨b, T, Jets.Strip.clip b _ w, hr, hs, hn, fun r h => Jets.Strip.clip_of_low h ?_⟩
  by_cases hn0 : f (Jets.freq v κ 1 * r) = 0
  · rw [hn0, mul_zero]
    exact b.pos.le
  exact (mul_le_mul (high ⟨h, hn0⟩).2 (hM _ h) (w.le h) (hp.trans hu).le).trans he

/-- **Arbitrary-order unramified Frobenius pole transfer (`spectral-main.tex` §8.3, Fig. `fig:Dpole`):**
given an order-`q` jet (`1 ≤ q`) at slot `s` through height `t` and a basal tap at `a ≤ t`,
one unramified Frobenius step supplies any window `f` at `frob v • s.σ⁻¹ • x` whose height above
floor `a` satisfies the `q`-fold energy bound `r * (f r - a) ≤ κ * (q * log p)` and dominates
`f(p * r) ≤ s.band.up a t r`. -/
theorem hasOrderJet_frob [IsGalois ℚ E] [Profiles] {v : FinPlace E} {κ : ℝ} {L : ScaledModel v κ}
    (hk : 0 < κ) (hu : v.abv (NumberField.discr E) = 1)
    {f : ℝ → ℝ} (hf : Window 0 f) {s : Slot E} {q : ℕ} (hq : 1 ≤ q)
    {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
    (low : ∀ r, 0 < r → r * (f r - a) ≤ κ * ((q : ℝ) * Real.log v.resPrime.val))
    (le : ∀ r, 0 < r → f (v.resPrime.val * r) ≤ s.band.up a t r)
    {W : World L.series} {c : Cut} {x : W.Val (fun _ => 𝓞 E)}
    (hx : HasOrderJet L W c s q t x) (basal : W.HasTapMod c a 0 x) :
    L.RealizesProfile W c f (frob v • s.σ⁻¹ • x) := by
  have lower : Jets.Lower E := Jets.lower E (Jets.prisms E)
  obtain ⟨P, av⟩ := lower v
  obtain ⟨N₀, hN₀⟩ := hx P av
  obtain ⟨b, T, g, h, hs, hn, hg⟩ := frame_one_precision av L hk hf (max N₀ (2 * q))
  have gl (r) (hr : 0 < r) : g r ≤ s.band.up a t (κ * r) := by
    rw [hg r hr, ← Jets.freq_step, Jets.freq_zero]
    exact le _ (mul_pos hk hr)
  let D := s.band.scale _ (inv_pos.mpr hk)
  have d (r) : r ∈ D ↔ κ * r ∈ s.band := by
    rw [Band.mem_scale, div_inv_eq_mul, mul_comm]
  have hw : (g.cut D).Wants (Jets.freq v κ 0) s.band t := by
    rw [Jets.freq_zero]
    refine ⟨fun r hr => ?_, fun r _ hd => g.cut_on D (mt (d r).mp hd)⟩
    by_cases hd : r ∈ D
    · rw [g.cut_of_mem hd]
      exact (gl r hr).trans_eq (by rw [s.band.up_of_mem _ _ ((d r).mp hd), max_eq_right ht])
    · rw [g.cut_on D hd]
      exact ha.trans ht
  have eq : (g.cut D).cool a = g.cool a := by
    refine Jets.Strip.ext_pos fun r hr => ?_
    rw [Jets.Strip.cool_apply _ ha, Jets.Strip.cool_apply _ ha]
    by_cases hd : r ∈ D
    · rw [g.cut_of_mem hd]
    · have := gl r hr
      rw [s.band.up_of_notMem _ _ (mt (d r).mpr hd)] at this
      rw [max_eq_left (sub_nonpos.mpr this), g.cut_on D hd, max_eq_left (sub_nonpos.mpr ha)]
  rw [← mul_smul, show frob v * s.σ⁻¹ = (Jets.twist v s.σ)⁻¹ by simp [Jets.twist],
    h.realizesProfile_iff hs _ hf hg]
  have hsup : W.Supplies c (T.jet c.J (0, Jets.emb v s.σ) q (g.cut D)) (T.push W x) :=
    hN₀ b T h (le_trans (le_max_left ..) hn) (le_trans (le_max_right ..) hn) (g.cut D) hw
  refine ⟨basal.typed, basal.floor, Jets.supply_of_cool ha basal hsup ?_⟩
  rw [T.jet_cool _ _ _ _ ha, T.jet_cool _ _ _ _ ha, eq]
  have h2q : 2 * q ≤ b.n := le_trans (le_max_right ..) hn
  refine TwoBand.Jets.jet_twist_order T c.J hu hs hq h2q s.σ ?_
  intro r hr
  rw [g.cool_apply ha, mul_max_of_nonneg _ _ hr.le, mul_zero, show q - 1 + 1 = q by omega]
  refine max_le (mul_nonneg (Nat.cast_nonneg _) (Jets.threshold_pos ..).le) ?_
  rw [hg _ hr, Jets.threshold, pow_one, ← mul_div_assoc]
  exact Jets.step_threshold hk (low _ (mul_pos (Jets.freq_pos hk) hr))

end ArbitraryOrderJets

/-! ## Section 4 · Per-Conjugate Tile Saturation (`§8.3`, lines 12688–12753) -/

section PerConjugateTile

variable {E : Type} [Field E] [NumberField E]

/-- At a split unramified place (`v.abv (discr E) = 1`, `frob v = 1`), iterating Frobenius shifts
frequency by `p^n` while fixing the conjugate `y` (no mixing across Galois conjugates). -/
lemma realizesProfile_iter_split [IsGalois ℚ E] [Profiles] {v : FinPlace E} {κ : ℝ}
    {L : ScaledModel v κ} (lower : Jets.Lower E) (hk : 0 < κ)
    (hu : v.abv (NumberField.discr E) = 1) (hfrob : frob v = 1)
    {W : World L.series} {c : Cut} {y : W.Val (fun _ => 𝓞 E)}
    {f : ℝ → ℝ} (hf : Window 0 f)
    (low : ∀ r, 0 < r → r * f r ≤ κ * Real.log v.resPrime.val)
    (hy : L.RealizesProfile W c f y) (n : ℕ) :
    L.RealizesProfile W c (fun r => f ((v.resPrime.val : ℝ) ^ n * r)) y := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    simp_rw [pow_succ, mul_assoc]
    have h := prime_one_lt_real v.resPrime
    have hp := pow_pos (zero_lt_one.trans h) n
    apply (Jets.realizesProfile_frob_iff lower hk hu (hf.dilate hp) ?_).mpr
    · simpa [hfrob] using ih
    · intro r hr
      refine le_trans ?_ (low _ (mul_pos hp hr))
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr.le (one_le_pow₀ h.le))
        (hf.le (mul_pos hp hr))

/-- Per-conjugate window coverage at a split unramified place (`frob v = 1`):
if each conjugate `σ • x` is covered on its own band family `D σ` covering `ℝ / (log p) ℤ`,
then `x mod p` is realized at height `t`. -/
theorem covers_per_conj [IsGalois ℚ E] [Profiles] {v : FinPlace E} {κ : ℝ} {L : ScaledModel v κ}
    (hk : 0 < κ) (hu : v.abv (NumberField.discr E) = 1) (hfrob : frob v = 1)
    {ι : Type} [Finite ι] {D : Gal(E/ℚ) → ι → Band} {t : ℝ} (ht : 0 ≤ t)
    (cover : ∀ σ : Gal(E/ℚ), Covers v.resPrime (D σ))
    (low : ∀ σ i, t * (D σ i).hi ≤ κ * Real.log v.resPrime.val)
    {W : World L.series} {I : Sector} {x : W.Val (fun _ => 𝓞 E)}
    (hx : ∀ (σ : Gal(E/ℚ)) i, L.RealizesProfile W (.full I) ((D σ i).up 0 t) (σ • x)) :
    W.At (up t) (fun i w => modO v.resPrime.val (x i w)) := by
  have lower : Jets.Lower E := Jets.lower E (Jets.prisms E)
  have : Nonempty ι := (cover 1 1 one_pos).nonempty
  let : Fintype ι := Fintype.ofFinite ι
  have hne_prod : (Finset.univ : Finset (Gal(E/ℚ) × ι)).Nonempty := Finset.univ_nonempty
  obtain ⟨⟨σ_a, a⟩, _, ha⟩ :=
    Finset.univ.exists_min_image (fun p : Gal(E/ℚ) × ι => (D p.1 p.2).lo) hne_prod
  obtain ⟨⟨σ_z, z⟩, _, hz⟩ :=
    Finset.univ.exists_max_image (fun p : Gal(E/ℚ) × ι => (D p.1 p.2).hi) hne_prod
  have hp := prime_one_lt_real v.resPrime
  have pp := zero_lt_one.trans hp
  let R := Jets.Strip.period v.resPrime _ (div_pos (D σ_a a).pos pp)
  have hR_hi : R.hi = (D σ_a a).lo := mul_div_cancel₀ _ pp.ne'
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((D σ_z z).hi / R.lo) hp
  rw [div_lt_iff₀ R.pos] at hN
  refine Jets.period_at lower hk hu (D := R) (I := I) rfl ht ?_ ?_
  · rw [hR_hi]
    exact (mul_le_mul_of_nonneg_left (D σ_a a).lt.le ht).trans (low σ_a a)
  intro σ
  let f (j : ι × Fin (N + 1)) (r : ℝ) :=
    (D σ j.1).up 0 t ((v.resPrime.val : ℝ) ^ j.2.val * r)
  have hf j : Window 0 (f j) :=
    ((D σ j.1).window_up ..).dilate (pow_pos pp _)
  refine ScaledModel.RealizesProfile.of_cover (f := f) (s := Finset.univ) ?_
    (fun j _ => (hf j).toRadial) (R.window_up ..).toRadial ?_
  · rintro ⟨i, n⟩ _
    refine realizesProfile_iter_split lower hk hu hfrob ((D σ i).window_up ..) ?_ (hx σ i) n.val
    intro r hr
    by_cases hd : r ∈ D σ i
    · rw [(D σ i).up_of_mem _ _ hd, max_eq_right ht, mul_comm]
      exact (mul_le_mul_of_nonneg_left hd.2.le ht).trans (low σ i)
    · rw [(D σ i).up_of_notMem _ _ hd, mul_zero]
      exact mul_nonneg hk.le (prime_log_pos_real _).le
  intro r hr
  by_cases hr' : r ∈ R
  · obtain ⟨i, n, hn⟩ := cover σ r hr
    have hn₀ : 0 ≤ n := by
      by_contra! h
      have hlt : r < (D σ i).lo :=
        (hr'.2.trans_eq hR_hi).trans_le (ha (σ, i) (Finset.mem_univ _))
      exact hlt.not_ge (hn.1.trans (mul_le_of_le_one_left hr.le
        (zpow_le_one_of_nonpos₀ hp.le h.le)))
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn₀
    rw [zpow_natCast] at hn
    have hlt : n < N := by
      by_contra! hge
      exact hN.not_ge ((mul_le_mul (pow_le_pow_right₀ hp.le hge) hr'.1 R.pos.le
        (pow_pos pp _).le).trans (hn.2.le.trans (hz (σ, i) (Finset.mem_univ _))))
    refine ⟨⟨i, n, hlt.trans (Nat.lt_succ_self _)⟩, Finset.mem_univ _, ?_⟩
    rw [R.up_of_mem _ _ hr']
    exact ((D σ i).up_of_mem _ _ hn).ge
  · exact ⟨(a, 0), Finset.mem_univ _,
      (R.up_of_notMem _ _ hr').trans_le ((hf _).le hr)⟩

private def tileRep {n : ℕ} : ModO E n → 𝓞 E :=
  ModO.rep (RingOfIntegers.basis E)

private def tilePerConj {ι : Type} [Fintype ι] (I : Sector) (t : ℝ)
    (D : Gal(E/ℚ) → ι → Band) (n : ℕ) : Test E (Env.atom I (ModO E n)) :=
  ∑ σ : Gal(E/ℚ), ∑ i, Test.win
    (.marker I (fun x => σ • tileRep x) Env.typed_atom) (D σ i) t

private lemma tilePerConj_pure {ι : Type} [Fintype ι] (I : Sector) (t : ℝ)
    (D : Gal(E/ℚ) → ι → Band) (n : ℕ) : (tilePerConj (E := E) I t D n).Pure := by
  unfold tilePerConj Test.Pure
  rw [Test.all_sum]
  intro σ _
  rw [Test.all_sum]
  intro i _
  rw [Test.all_win]
  exact ⟨rfl, rfl⟩

private lemma sees_tilePerConj {v : FinPlace E} {κ : ℝ} {L : ScaledModel v κ}
    {ι : Type} [Fintype ι] {I : Sector} {t : ℝ} {D : Gal(E/ℚ) → ι → Band} {n : ℕ} [NeZero n]
    {W : World L.series} {x : W.Val (fun _ => ModO E n)}
    (ha : W.Assigns (fun _ => Env.atom I (ModO E n)) x) :
    W.Sees ((tilePerConj I t D n).read L) x ↔ ∀ σ : Gal(E/ℚ), ∀ i,
      L.RealizesProfile W (.full I) ((D σ i).up 0 t) (σ • (fun j ω => tileRep (x j ω))) := by
  simp only [tilePerConj, Test.read_sum, World.sees_finset_sup, ha, true_and, Finset.mem_univ,
    forall_true_left, Test.read_win, Win.sees_read,
    Win.slope_one (w := Win.marker _ _ _) rfl, Band.lid_zero]
  rfl

private lemma refocus_tile {v : FinPlace E} {κ : ℝ} {L : ScaledModel v κ}
    {W : World L.series} {c : Cut} {g : ℝ → ℝ} {x : W.Val (fun _ => 𝓞 E)}
    (hx : L.RealizesProfile W c g x) (ht : W.Typed c.J x) :
    L.RealizesProfile W (.full c.J) g x := by
  refine ⟨ht, hx.floor, ?_⟩
  rw [ScaledModel.view_full, ← L.view_res (c := c)]
  exact (World.has_res c.le).mpr ⟨ht.map _, hx.has⟩

private lemma tilePerConj_lower [IsGalois ℚ E] [Profiles] {v : FinPlace E} {ι : Type} [Fintype ι]
    {I : Sector} {t : ℝ} {D : Gal(E/ℚ) → ι → Band}
    (P : WindowPrice.System E) (ht : 0 ≤ t)
    (hu : v.abv (NumberField.discr E) = 1) (hfrob : frob v = 1)
    (hc : ∀ σ : Gal(E/ℚ), Covers v.resPrime (D σ))
    [NeZero v.resPrime.val] :
    I.mass * t * Module.finrank ℚ E * Real.log v.resPrime.val ≤
      P.C.cost (tilePerConj I t D v.resPrime.val) := by
  obtain ⟨κ, hk, low⟩ : ∃ κ > 0, ∀ σ i, t * (D σ i).hi ≤ κ * Real.log v.resPrime.val := by
    obtain ⟨M, hM⟩ := (Set.finite_range
      (fun p : Gal(E/ℚ) × ι => t * (D p.1 p.2).hi / Real.log v.resPrime.val)).bddAbove
    exact ⟨max 1 M, lt_max_of_lt_left zero_lt_one, fun σ i =>
      (div_le_iff₀ (prime_log_pos_real _)).mp
        ((hM (Set.mem_range_self (σ, i))).trans (le_max_right ..))⟩
  apply le_trans _ (P.dom v hk (tilePerConj_pure I t D v.resPrime.val))
  transfer_price P.W_transfer v hk
  intro L
  have he : I.mass * t * Module.finrank ℚ E * Real.log v.resPrime.val =
      I.mass * t * Real.log (Nat.card (ModO E v.resPrime.val)) := by
    rw [ModO.card, Nat.cast_pow, Real.log_pow]
    ring
  rw [← Asymptotic.const_le (u := L.U), he, L.const_testPrice, ← Read.cost_tap_id_atom_up ht]
  refine Read.cost_mono (Read.le_iff.mpr fun W x hx => ?_)
  rw [World.sees_tap]
  refine ⟨hx.assigns, ?_⟩
  have hgot := covers_per_conj hk hu hfrob ht hc low ((sees_tilePerConj hx.assigns).mp hx)
  simpa [tileRep] using hgot

/-- Coverage of a signal through per-conjugate windows by a test, in one lab. -/
def HasPerConjWindows {v : FinPlace E} {κ : ℝ} {ι : Type} [Fintype ι]
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (c : Cut) (L : ScaledModel v κ) (D : Gal(E/ℚ) → ι → Band) (t : ℝ)
    (f : X → 𝓞 E) (T : Test E A) : Prop :=
  ∀ (W : World L.series) x, W.Sees (T.read L) x → ∀ (σ : Gal(E/ℚ)) i,
    L.RealizesProfile W c ((D σ i).up 0 t) (σ • (fun j ω => f (x j ω)))

private lemma sum_typed_tile {X : Type} {A : Env X} (c : Cut) {f : X → 𝓞 E}
    (hf : A.Typed c.I f) (n : ℕ) :
    (A.prod (Env.atom c.J (ModO E n))).Typed c.I (fun x => f x.1 + tileRep x.2) := by
  intro x y h
  simp only [hf h.1, h.2 c.le]

private lemma decouple_per_conj {v : FinPlace E} {κ : ℝ} {L : ScaledModel v κ} [L.WindowLaws]
    {ι : Type} [Fintype ι] {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (c : Cut) {D : Gal(E/ℚ) → ι → Band} {t : ℝ} {n : ℕ} [NeZero n]
    {f : X → 𝓞 E} {T : Test E A}
    (hf : A.Typed c.I f) (hw : HasPerConjWindows c L D t f T) :
    ((T + Test.tap ⟨c, f, hf, 0⟩ t).read L).cost + ((tilePerConj c.J t D n).read L).cost ≤
      ((T.read L).left (fun _ => Env.atom c.J (ModO E n)) ⊔
        Read.tapMod c t 0 (fun x => f x.1 + tileRep x.2)).cost := by
  refine Read.cost_decouple ?_ (Read.tapMod c t 0 tileRep) ?_
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup, World.sees_left, World.sees_tapMod (sum_typed_tile c hf n), World.sees_right]
    rintro ⟨⟨ha, ht⟩, -, hs⟩
    have hy := (World.assigns_prod.mp ha).2
    refine ⟨ha, (sees_tilePerConj hy).mpr fun σ i => ?_⟩
    refine refocus_tile ?_ ((World.assigns_atom.mp hy).1.map fun _ y => σ • tileRep y)
    have hprofile := ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ hs) (D σ i)
    exact (hprofile.sub (hw W _ ht σ i)).congr (.of_forall fun j => funext fun ω => by simp)
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup, World.sees_sup, World.sees_left,
      World.sees_tapMod (sum_typed_tile c hf n), World.sees_right,
      World.sees_tapMod (Env.typed_atom.mono c.le), World.sees_left, Test.read_add,
      World.sees_sup, Test.read_tap, Tap.sees_read]
    rintro ⟨⟨⟨ha, ht⟩, -, hs⟩, -, -, hy⟩
    exact ⟨ha, ht, (World.assigns_prod.mp ha).1,
      (hs.sub hy).congr (.of_forall fun j => funext fun ω => by simp)⟩

/-- **Per-conjugate tile tap increment (`spectral-main.tex` lines 12695–12752):**
restoring one exact tap under per-conjugate window coverage at a large split unramified prime `p`
costs at most `ε / log p`. -/
theorem tile_increment_per_conj [IsGalois ℚ E] [Profiles]
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (c : Cut) (P : WindowPrice.System E) {f : X → 𝓞 E}
    (hf : A.Typed c.I f) {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ {p : Nat.Primes}, IsGoodSplitPrime E p → R ≤ Real.log p.val →
      ∀ {ι : Type} [Fintype ι] {D : Gal(E/ℚ) → ι → Band},
      (∀ σ : Gal(E/ℚ), Covers p (D σ)) →
      ∀ T : Test E A, (∀ L : ScaledModel P.v₀ 0, HasPerConjWindows c L D t f T) →
        P.C.cost (T + Test.tap ⟨c, f, hf, 0⟩ t) ≤ P.C.cost T + ε / Real.log p.val := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Read.tile_ub (RingOfIntegers.basis E) ht hf ε hε)
  refine ⟨N, fun {p} hsp hp_log {ι} _ {D} hc T hw => ?_⟩
  obtain ⟨v, rfl, hu, hfrob⟩ := hsp
  have hp : N ≤ v.resPrime.val := by
    exact_mod_cast hp_log.trans (Real.log_le_self (prime_pos_real _).le)
  have : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
  let cap := c.J.mass * t * Module.finrank ℚ E * Real.log v.resPrime.val
  have lo : cap ≤ P.C.cost (tilePerConj c.J t D v.resPrime.val) :=
    tilePerConj_lower P ht hu hfrob hc
  suffices P.C.cost (T + Test.tap ⟨c, f, hf, 0⟩ t) +
      P.C.cost (tilePerConj c.J t D v.resPrime.val) ≤
      P.C.cost T + (cap + ε / Real.log v.resPrime.val) by linarith
  transfer_price P.C_transfer
  intro L
  rw [← Asymptotic.const_le (u := L.U), map_add, map_add]
  simp only [L.const_testPrice]
  refine (decouple_per_conj c hf (hw L)).trans ?_
  simpa only [tileRep, sup_bot_eq, Read.cost_left] using
    ((hN _ hp L.series).sup_left ((T.read L).left _)).cost

end PerConjugateTile

/-! ## Section 5 · Arbitrary-Rank Row Realization, Denominator Clearing, Flags & Resonant Poles -/

section RankRowRealization

variable {E : Type} [Field E] [NumberField E]

/-- Clearing denominators of an arbitrary-rank row `χ : Fin r → E`. -/
structure ClearedRankRow {r : ℕ} (χ : Fin r → E) where
  d : 𝓞 E
  ne : d ≠ 0
  num : Fin r → 𝓞 E
  eqn : ∀ i : Fin r, (num i : E) = (d : E) * χ i

lemma clearedRankRow_nonempty {r : ℕ} (χ : Fin r → E) : Nonempty (ClearedRankRow χ) := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 E)) χ
  choose n hn using hd
  exact ⟨⟨d, nonZeroDivisors.coe_ne_zero _, n, hn⟩⟩

/-- Canonical denominator-cleared integral representative of an arbitrary-rank row `χ`. -/
def clearRankRow {r : ℕ} (χ : Fin r → E) : ClearedRankRow χ :=
  Classical.choice (clearedRankRow_nonempty χ)

lemma clearRankRow_eq {r : ℕ} (χ : Fin r → E) (y : Fin r → 𝓞 E) :
    ((∑ i : Fin r, (clearRankRow χ).num i * y i : 𝓞 E) : E) =
      ((clearRankRow χ).d : E) * ∑ i : Fin r, χ i * (y i : E) := by
  rw [Finset.mul_sum]
  change algebraMap (𝓞 E) E (∑ i : Fin r, (clearRankRow χ).num i * y i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  change ((clearRankRow χ).num i : E) * (y i : E) = _
  rw [(clearRankRow χ).eqn i, mul_assoc]

/-- Arbitrary-rank row realization: `χ` applied to a rank-`r` signal `y` realizes the specified
profile on band `D` at top `t` after clearing denominators. -/
def RealizesRankRow {r : ℕ} {v : FinPlace E} {κ : ℝ} {L : ScaledModel v κ}
    (W : World L.series) (c : Cut) (D : Band) (t : ℝ) (χ : Fin r → E)
    (y : Fin r → W.Val (fun _ => 𝓞 E)) : Prop :=
  L.RealizesProfile W c (D.lid 0 t (κ * -Real.log (v.abv (clearRankRow χ).d)))
    (fun j ω => ∑ i : Fin r, (clearRankRow χ).num i * y i j ω)

section RankRowLaws

variable {r : ℕ} {v : FinPlace E} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
variable {χ : Fin r → E} {y : Fin r → W.Val (fun _ => 𝓞 E)}
variable [L.WindowLaws]

/-- `E`-linear combination propagation for arbitrary-rank row realization
(`spectral-main.tex` lines 12664–12687). -/
lemma RealizesRankRow.of_linearCombination {ι : Type*} [Fintype ι]
    (x : ι → W.Val (fun _ => 𝓞 E)) (a : ι → E) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Window 0 (f i))
    (hx : ∀ i, L.RealizesProfile W c (f i) (x i))
    (hy : ∀ j ω, ∑ k : Fin r, χ k * (y k j ω : E) = ∑ i, a i * (x i j ω : E))
    (hle : ∀ i, a i ≠ 0 → ∀ u ∈ D, t * u + κ * Real.log (v.abv (a i)) ≤ f i u * u) :
    RealizesRankRow W c D t χ y := by
  let d := (clearRankRow χ).d
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ
    (fun i => (d : E) * a i) (fun i _ => hx i) ?_ (fun i _ => (hf i).toRadial)
    (D.window_lid ..).toRadial ?_
  · intro j ω
    rw [clearRankRow_eq, hy, Finset.mul_sum]
    simp only [d, mul_assoc]
  intro i _ hai u hu hpos
  obtain ⟨hd, ha⟩ := mul_ne_zero_iff.mp hai
  by_cases hD : u ∈ D
  · rw [D.lid_of_mem _ _ _ hD] at hpos ⊢
    rw [max_eq_right ((lt_max_iff.mp hpos).resolve_left (lt_irrefl _)).le,
      map_mul, Real.log_mul (v.abv.pos hd).ne' (v.abv.pos ha).ne']
    field_simp
    linarith [hle i ha u hD]
  rw [D.lid_of_notMem _ _ _ hD] at hpos
  exact False.elim (lt_irrefl _ hpos)

/-- Coordinate taps supply any row at scale zero, or any locally integral row at positive scale. -/
lemma RealizesRankRow.of_taps (σ : Gal(E/ℚ)) (hy : ∀ k : Fin r, W.HasTapMod c t 0 (y k))
    (h : κ = 0 ∨ ∀ k : Fin r, v.abv (χ k) ≤ 1) :
    RealizesRankRow W c D t χ (σ • y) := by
  refine RealizesRankRow.of_linearCombination (σ • y) χ (fun _ => D.up 0 t)
    (fun _ => D.window_up ..)
    (fun k => ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ (hy k)) _)
    (fun _ _ => rfl) ?_
  intro k _ u hu
  rw [D.up_of_mem _ _ hu]
  have h' : κ * Real.log (v.abv (χ k)) ≤ 0 := by
    rcases h with h | h
    · simp [h]
    exact mul_nonpos_of_nonneg_of_nonpos L.nonneg (Real.log_nonpos (v.abv.nonneg _) (h k))
  exact (add_le_of_nonpos_right h').trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (D.pos.le.trans hu.1))

/-- Local flag lattice condition (`spectral-main.tex` §8.2 rule (i) and lines 12779–12786):
`χ = ∑_k c_k · σ(F_k)` with `|c_k|_v ≤ exp(min(D.lo · w_k, D.hi · w_k))`. -/
def FlagRowContains {r : ℕ} (F : Matrix (Fin r) (Fin r) (𝓞 E)) (w : Fin r → ℝ)
    (σ : Gal(E/ℚ)) (D : Band) (v : FinPlace E) (χ : Fin r → E) : Prop :=
  ∃ c : Fin r → E,
    (∀ k : Fin r, v.abv (c k) ≤ Real.exp (min (D.lo * w k) (D.hi * w k))) ∧
    χ = ∑ k : Fin r, c k • (fun l : Fin r => σ (F k l : E))

/-- Any integral row trivially satisfies `FlagRowContains` for the identity flag with zero weights. -/
lemma FlagRowContains.of_integral {r : ℕ} {σ : Gal(E/ℚ)} {D : Band} {v : FinPlace E}
    {χ : Fin r → E} (h : ∀ l : Fin r, v.abv (χ l) ≤ 1) :
    FlagRowContains (1 : Matrix (Fin r) (Fin r) (𝓞 E)) 0 σ D v χ := by
  refine ⟨χ, fun k => ?_, ?_⟩
  · simpa using h k
  · ext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_apply]
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hkl
      simp [hkl]
    · intro hl
      exact absurd (Finset.mem_univ l) hl

/-- Flag taps at depths `t + w k` supply any row in `FlagRowContains F w σ D v`
(`spectral-main.tex` lines 12779–12789). -/
lemma RealizesRankRow.of_flag {F : Matrix (Fin r) (Fin r) (𝓞 E)} {w : Fin r → ℝ}
    (hk : 0 < κ) (σ : Gal(E/ℚ))
    (hy : ∀ k : Fin r,
      W.HasTapMod c (t + w k) 0 (fun j ω => ∑ l : Fin r, F k l * y l j ω))
    (h : FlagRowContains F w σ D v χ) :
    RealizesRankRow W c (D.scale κ hk) t χ (σ • y) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine RealizesRankRow.of_linearCombination
    (fun k => σ • (fun j ω => ∑ l : Fin r, F k l * y l j ω)) a
    (fun k => (D.scale κ hk).up 0 (t + w k))
    (fun k => (D.scale κ hk).window_up ..)
    (fun k => ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ (hy k)) _) ?_ ?_
  · intro j ω
    have hact (k : Fin r) :
        (((σ • (fun j' ω' => ∑ l : Fin r, F k l * y l j' ω')) j ω : 𝓞 E) : E) =
          ∑ l : Fin r, σ (F k l : E) * (((σ • y) l j ω : 𝓞 E) : E) := by
      change (σ ((∑ l : Fin r, F k l * y l j ω : 𝓞 E) : E)) = _
      push_cast
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul]
      rfl
    simp_rw [hact, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  · intro k hak u hu
    rw [(D.scale κ hk).up_of_mem _ _ hu]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..)
      ((D.scale κ hk).pos.le.trans hu.1))
    have hlog := mul_le_mul_of_nonneg_left
      ((Real.log_le_iff_le_exp (v.abv.pos hak)).mpr (ha k)) hk.le
    have hmul_le : κ * min (D.lo * w k) (D.hi * w k) ≤ u * w k := by
      rcases le_total 0 (w k) with hw | hw
      · exact (mul_le_mul_of_nonneg_left (min_le_left ..) hk.le).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hu.1 hw)
      · exact (mul_le_mul_of_nonneg_left (min_le_right ..) hk.le).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonpos_right hu.2.le hw)
    linarith

/-- At zero scale (`κ = 0`), row realization on ANY `E`-basis of `E^r` gives coordinate window
realization on every coordinate `y k` (`spectral-main.tex` lines 12688–12693). -/
lemma realizesProfile_of_rankBasis (hk : κ = 0) (b : Module.Basis (Fin r) E (Fin r → E))
    (hy : ∀ i : Fin r, RealizesRankRow W c D t (b i) y) (k : Fin r) :
    L.RealizesProfile W c (D.up 0 t) (y k) := by
  subst κ
  simp only [RealizesRankRow, zero_mul, Band.lid_zero] at hy
  let a (i : Fin r) := b.repr (Pi.single k (1 : E)) i
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ
    (fun i => a i / ((clearRankRow (b i)).d : E))
    (fun i _ => hy i) ?_ (fun _ _ => (D.window_up ..).toRadial)
    (D.window_up ..).toRadial (by simp)
  intro j ω
  calc
    (y k j ω : E)
      = ∑ l : Fin r, (Pi.single k (1 : E) : Fin r → E) l * (y l j ω : E) := by
          simp [Pi.single_apply]
    _ = ∑ l : Fin r, ∑ i : Fin r, a i * (b i l * (y l j ω : E)) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          have ha : ∑ i : Fin r, a i * b i l = (Pi.single k (1 : E) : Fin r → E) l := by
            simpa [a] using congrFun (b.sum_repr (Pi.single k (1 : E))) l
          rw [← ha, Finset.sum_mul]
          simp_rw [mul_assoc]
    _ = ∑ i : Fin r, a i / ((clearRankRow (b i)).d : E) *
          ((∑ l : Fin r, (clearRankRow (b i)).num l * y l j ω : 𝓞 E) : E) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hd : ((clearRankRow (b i)).d : E) ≠ 0 := by exact_mod_cast (clearRankRow (b i)).ne
          rw [clearRankRow_eq, ← Finset.mul_sum]
          field_simp

end RankRowLaws

/-! ### Resonant Pole Lattices, Cooling Scale, and Arbitrary-Order Pole Realization -/

/-- Local pole-lattice condition at a resonant place `v | p` (`spectral-main.tex` §8.2 rule (ii)):
`χ ∈ 𝓞_v^r + ∑_{k : q k > 0} 𝓞_v · p^{-(q k)} · lead k`. -/
def ResPoleContains {r L_cnt : ℕ} (v : FinPlace E) (lead : Fin L_cnt → Fin r → E)
    (q : Fin L_cnt → ℕ) (χ : Fin r → E) : Prop :=
  ∃ (r_int : Fin r → E) (c : Fin L_cnt → E),
    (∀ l : Fin r, v.abv (r_int l) ≤ 1) ∧
    (∀ k : Fin L_cnt, (q k = 0 → c k = 0) ∧ v.abv (c k) ≤ (v.resPrime.val : ℝ) ^ (q k)) ∧
    χ = r_int + ∑ k : Fin L_cnt, c k • lead k

/-- Basis-completion characterization (`spectral-main.tex` lines 12905–12914):
if `lead` is supplemented by `v`-integral rows `supp` and `χ` decomposes with pole order `≤ q k`
on `lead k` and `v`-integral coefficients on `supp`, then `ResPoleContains v lead q χ`. -/
lemma ResPoleContains.of_basisCompletion {r L_cnt S_cnt : ℕ} {v : FinPlace E}
    {lead : Fin L_cnt → Fin r → E} {q : Fin L_cnt → ℕ}
    (supp : Fin S_cnt → Fin r → E) (hsupp : ∀ j l, v.abv (supp j l) ≤ 1)
    {χ : Fin r → E} (c : Fin L_cnt → E) (s_coeff : Fin S_cnt → E)
    (hc : ∀ k, (q k = 0 → c k = 0) ∧ v.abv (c k) ≤ (v.resPrime.val : ℝ) ^ (q k))
    (hs : ∀ j, v.abv (s_coeff j) ≤ 1)
    (hχ : χ = (∑ j : Fin S_cnt, s_coeff j • supp j) + ∑ k : Fin L_cnt, c k • lead k) :
    ResPoleContains v lead q χ := by
  refine ⟨∑ j : Fin S_cnt, s_coeff j • supp j, c, fun l => ?_, hc, hχ⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∀ (S : Finset (Fin S_cnt)), v.abv (∑ j ∈ S, s_coeff j * supp j l) ≤ 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.sum_insert hj]
      refine (v.isNonarchimedean _ _).trans (max_le ?_ ih)
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_left (hsupp j l) (v.abv.nonneg _)).trans
        (by simpa using hs j)
  exact hsum Finset.univ

/-- Adapter from `ScalarResContains` (`ShortRows.lean`) to `ResPoleContains`. -/
lemma ScalarResContains.toResPoleContains {v : FinPlace E} {r_v : E} {q : ℕ} {χ : Fin 1 → E}
    (h : ScalarResContains v r_v q (χ 0)) :
    ResPoleContains v (fun _ : Fin 1 => fun _ : Fin 1 => r_v) (fun _ => q) χ := by
  obtain ⟨a, b, ha, hq0, hb, heq⟩ := h
  refine ⟨fun _ => a, fun _ => b, fun _ => ha, fun _ => ⟨hq0, hb⟩, ?_⟩
  ext l
  fin_cases l
  simpa using heq

/-- Adapter from `SymBlockData.SymResContains` (`ShortRows.lean`) to `ResPoleContains`. -/
lemma SymResContains.toResPoleContains {N : ℕ} {v : FinPlace E} {lam_v mu_v : Fin 2 → E}
    {a b : ℕ} {χ : Fin (N + 1) → E}
    (h : SymBlockData.SymResContains (N := N) v lam_v mu_v a b χ) :
    ResPoleContains v (fun j : Fin (N + 1) => symMonomial N lam_v mu_v j)
      (fun j : Fin (N + 1) => b + a * (N - j.val)) χ :=
  h

/-- Resonant primes for piece band `I` at auxiliary band `D`:
`p ∈ pieceResPrimes I D ↔ D ≤ I.scale p`, i.e., `[D.lo / p, D.hi / p] ⊆ [I.lo, I.hi]`. -/
def pieceResPrimes (I D : Band) : Finset Nat.Primes :=
  resPrimes I D.lo (D.hi / D.lo)

lemma mem_pieceResPrimes {I D : Band} {p : Nat.Primes} :
    p ∈ pieceResPrimes I D ↔ (p.val : ℝ) * I.lo ≤ D.lo ∧ D.hi ≤ (p.val : ℝ) * I.hi := by
  rw [pieceResPrimes, mem_resPrimes D.pos, div_mul_cancel₀ _ D.pos.ne',
    div_le_iff₀ I.hi_pos, le_div_iff₀ I.pos, and_comm]

lemma pieceResPrimes_band {I D : Band} {p : Nat.Primes} (hp : p ∈ pieceResPrimes I D) :
    D ≤ I.scale (p.val : ℝ) (prime_pos_real p) :=
  Band.le_iff.mpr (mem_pieceResPrimes.mp hp)

lemma pieceResPrimes_mem_scale {I D : Band} {κ : ℝ} (hk : 0 < κ) {p : Nat.Primes}
    (hp : p ∈ pieceResPrimes I D) {r : ℝ} (hr : (p.val : ℝ) * r ∈ D.scale κ hk) :
    r ∈ I.scale κ hk := by
  have h1 := mem_pieceResPrimes.mp hp
  have hp_pos := prime_pos_real p
  constructor
  · rw [Band.lo_scale]
    apply le_of_mul_le_mul_left _ hp_pos
    have hlo : κ * D.lo ≤ (p.val : ℝ) * r := hr.1
    have hmul : (p.val : ℝ) * (κ * I.lo) = κ * ((p.val : ℝ) * I.lo) := by ring
    rw [hmul]
    exact (mul_le_mul_of_nonneg_left h1.1 hk.le).trans hlo
  · rw [Band.hi_scale]
    apply lt_of_mul_lt_mul_left _ hp_pos.le
    have hhi : (p.val : ℝ) * r < κ * D.hi := hr.2
    have hmul : (p.val : ℝ) * (κ * I.hi) = κ * ((p.val : ℝ) * I.hi) := by ring
    rw [hmul]
    exact hhi.trans_le (mul_le_mul_of_nonneg_left h1.2 hk.le)

/-- Cooling scale `z_p = (m_max / (u_min * δ_gap)) * (log p / p)` (`spectral-main.tex` line 12798). -/
def coolingScale (m_max : ℕ) (u_min δ_gap : ℝ) (p : Nat.Primes) : ℝ :=
  ((m_max : ℝ) / (u_min * δ_gap)) * (Real.log p.val / (p.val : ℝ))

lemma coolingScale_pos {m_max : ℕ} (hm : 1 ≤ m_max) {u_min δ_gap : ℝ}
    (hu : 0 < u_min) (hδ : 0 < δ_gap) (p : Nat.Primes) :
    0 < coolingScale m_max u_min δ_gap p := by
  have hm' : (0 : ℝ) < (m_max : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  exact mul_pos (div_pos hm' (mul_pos hu hδ))
    (div_pos (prime_log_pos_real p) (prime_pos_real p))

lemma coolingScale_budget {m_max q : ℕ} (hq : q ≤ m_max) {u_min δ_gap : ℝ}
    (hu_min : 0 < u_min) (hδ : 0 < δ_gap) {I D : Band} (hI : u_min ≤ I.lo)
    {p : Nat.Primes} (hp : p ∈ pieceResPrimes I D) {u : ℝ} (hu : u ∈ D) :
    (q : ℝ) * Real.log p.val / u ≤ coolingScale m_max u_min δ_gap p * δ_gap := by
  have hp_pos := prime_pos_real p
  have hlog := prime_log_pos_real p
  have hpu_le : (p.val : ℝ) * u_min ≤ u :=
    (mul_le_mul_of_nonneg_left hI hp_pos.le).trans ((mem_pieceResPrimes.mp hp).1.trans hu.1)
  have hq_le : (q : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hq
  calc
    (q : ℝ) * Real.log p.val / u
      ≤ (m_max : ℝ) * Real.log p.val / u :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq_le hlog.le)
          (D.pos.trans_le hu.1).le
    _ ≤ (m_max : ℝ) * Real.log p.val / ((p.val : ℝ) * u_min) :=
        div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hlog.le)
          (mul_pos hp_pos hu_min) hpu_le
    _ = coolingScale m_max u_min δ_gap p * δ_gap := by
        unfold coolingScale; field_simp

/-- Single order-`q` pole boost across unramified Frobenius (`spectral-main.tex` Fig. `fig:Dpole`):
for `p ∈ pieceResPrimes I D` and cooling scale `a = coolingScale m_max u_min δ_gap p`, an order-`q`
jet at `a * (t + δ_gap)` on `I` and basal tap at `a * t` yield the `q log p`-boosted window on `D`. -/
lemma pole_boost_order [IsGalois ℚ E] [Profiles] {v : FinPlace E} {κ : ℝ} {L : ScaledModel v κ}
    {W : World L.series} {c : Cut} {I D : Band}
    (hk : 0 < κ) (hu : v.abv (NumberField.discr E) = 1)
    {m_max q : ℕ} (hq1 : 1 ≤ q) (hqm : q ≤ m_max)
    {u_min δ_gap a t : ℝ} (hu_min : 0 < u_min) (hI : u_min ≤ I.lo)
    (hδ : 0 < δ_gap) (ht : 0 ≤ t)
    (hp : v.resPrime ∈ pieceResPrimes I D)
    (ha : a = coolingScale m_max u_min δ_gap v.resPrime)
    {τ : Gal(E/ℚ)} {x : W.Val (fun _ => 𝓞 E)}
    (hx : HasOrderJet L W c ⟨τ, I.scale κ hk⟩ q (a * (t + δ_gap)) x)
    (hb : W.HasTapMod c (a * t) 0 x) :
    L.RealizesProfile W c
      ((D.scale κ hk).lid 0 (a * t) (κ * ((q : ℝ) * Real.log v.resPrime.val)))
      (frob v • τ⁻¹ • x) := by
  have hm1 : 1 ≤ m_max := le_trans hq1 hqm
  have ha0 : 0 < a := ha ▸ coolingScale_pos hm1 hu_min hδ v.resPrime
  have ht0 := mul_nonneg ha0.le ht
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq1)
  have hlow := mul_pos hk (mul_pos hqpos (prime_log_pos_real v.resPrime))
  refine hasOrderJet_frob hk hu ((D.scale κ hk).window_lid ..) hq1 ht0
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ.le) ha0.le) ?_ ?_ hx hb
  · intro r hr
    by_cases h : r ∈ D.scale κ hk
    · rw [Band.lid_of_mem _ _ _ _ h, max_eq_right (add_nonneg ht0 (div_nonneg hlow.le hr.le)),
        add_sub_cancel_left, mul_div_cancel₀ _ hr.ne']
    · rw [Band.lid_of_notMem _ _ _ _ h]
      exact (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr ht0)).trans hlow.le
  · intro r hr
    change _ ≤ (I.scale κ hk).up _ _ _
    by_cases h : (v.resPrime.val : ℝ) * r ∈ D.scale κ hk
    · have hm := (Band.mem_scale ..).mp h
      have hm' : r ∈ I.scale κ hk := pieceResPrimes_mem_scale hk hp h
      rw [Band.lid_of_mem _ _ _ _ h, Band.up_of_mem _ _ _ hm', mul_add]
      refine max_le_max ht0 (add_le_add le_rfl ?_)
      rw [ha]
      have hdiv_eq : κ * ((q : ℝ) * Real.log v.resPrime.val) / ((v.resPrime.val : ℝ) * r) =
          (q : ℝ) * Real.log v.resPrime.val / ((v.resPrime.val : ℝ) * r / κ) := by
        field_simp
      rw [hdiv_eq]
      exact coolingScale_budget hqm hu_min hδ hI hp hm
    · rw [Band.lid_of_notMem _ _ _ _ h]
      exact ht0.trans (((I.scale κ hk).window_up ..).le hr)

/-- **Arbitrary-rank, arbitrary-order resonant pole realization (`spectral-main.tex` lines
12806–12915):** at a resonant place `v | p` (`p ∈ pieceResPrimes I D`), scaled coordinate taps
at `a * t` plus order-`q_k` jets on the cleared leading restrictions at `a * (t + δ_gap)` supply
`RealizesRankRow W c (D.scale κ hk) (a * t) χ (σ • y)` for every `χ` in `ResPoleContains`. -/
theorem RealizesRankRow.of_resonantPole [IsGalois ℚ E] [Profiles]
    {r L_cnt : ℕ} {v : FinPlace E} {κ : ℝ} {L : ScaledModel v κ} [L.WindowLaws]
    {W : World L.series} {c : Cut} {I D : Band}
    (hk : 0 < κ) (hu : v.abv (NumberField.discr E) = 1)
    {m_max : ℕ}
    {u_min δ_gap a t : ℝ} (hu_min : 0 < u_min) (hI : u_min ≤ I.lo)
    (hδ : 0 < δ_gap) (ht : 0 ≤ t)
    (hp : v.resPrime ∈ pieceResPrimes I D)
    (ha : a = coolingScale m_max u_min δ_gap v.resPrime)
    (σ : Gal(E/ℚ)) {y : Fin r → W.Val (fun _ => 𝓞 E)}
    (hy : ∀ l : Fin r, W.HasTapMod c (a * t) 0 (y l))
    {lead : Fin L_cnt → Fin r → E} {q : Fin L_cnt → ℕ}
    (hq_le : ∀ k : Fin L_cnt, q k ≤ m_max)
    (hunit : ∀ k : Fin L_cnt, v.abv (σ ((clearRankRow (lead k)).d : E)) = 1)
    (hjet : ∀ k : Fin L_cnt, 1 ≤ q k →
      HasOrderJet L W c ⟨((frob v)⁻¹ * σ)⁻¹, I.scale κ hk⟩ (q k) (a * (t + δ_gap))
        (fun n ω => ∑ l : Fin r, (clearRankRow (lead k)).num l * y l n ω))
    {χ : Fin r → E}
    (hχ : ResPoleContains v (fun k l => σ (lead k l)) q χ) :
    RealizesRankRow W c (D.scale κ hk) (a * t) χ (σ • y) := by
  obtain ⟨r_int, c_pole, hr_int, hc_pole, rfl⟩ := hχ
  -- Cleared integral signal for each leading restriction, conjugated by `σ`.
  let x_pole (k : Fin L_cnt) : W.Val (fun _ => 𝓞 E) :=
    σ • (fun n ω => ∑ l : Fin r, (clearRankRow (lead k)).num l * y l n ω)
  let g_pole (k : Fin L_cnt) : ℝ → ℝ :=
    if 1 ≤ q k then
      (D.scale κ hk).lid 0 (a * t) (κ * ((q k : ℝ) * Real.log v.resPrime.val))
    else
      (D.scale κ hk).up 0 (a * t)
  have hg_win (k : Fin L_cnt) : Window 0 (g_pole k) := by
    dsimp only [g_pole]
    split_ifs
    · exact (D.scale κ hk).window_lid ..
    · exact (D.scale κ hk).window_up ..
  have hreal_pole (k : Fin L_cnt) : L.RealizesProfile W c (g_pole k) (x_pole k) := by
    dsimp only [g_pole, x_pole]
    split_ifs with hq1
    · have hbasal : W.HasTapMod c (a * t) 0
          (fun n ω => ∑ l : Fin r, (clearRankRow (lead k)).num l * y l n ω) :=
        World.hasTapMod_pointwise_sum fun l _ => (hy l).mul_left _
      have hgot := pole_boost_order hk hu hq1 (hq_le k) hu_min hI hδ ht hp ha
        (hjet k hq1) hbasal
      have hgal : frob v * (((frob v)⁻¹ * σ)⁻¹)⁻¹ = σ := by simp
      rw [← mul_smul, hgal] at hgot
      exact hgot
    · have hbasal : W.HasTapMod c (a * t) 0
          (fun n ω => ∑ l : Fin r, (clearRankRow (lead k)).num l * y l n ω) :=
        World.hasTapMod_pointwise_sum fun l _ => (hy l).mul_left _
      exact ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ hbasal) _
  -- Combine `Fin L_cnt ⊕ Fin r`: pole generators (divided by unit `σ(d_k)`) + integral part `r_int`.
  let x_all : Fin L_cnt ⊕ Fin r → W.Val (fun _ => 𝓞 E) := Sum.elim x_pole (σ • y)
  let a_all : Fin L_cnt ⊕ Fin r → E :=
    Sum.elim (fun k => c_pole k / σ ((clearRankRow (lead k)).d : E)) r_int
  let f_all : Fin L_cnt ⊕ Fin r → ℝ → ℝ :=
    Sum.elim g_pole (fun _ => (D.scale κ hk).up 0 (a * t))
  refine RealizesRankRow.of_linearCombination x_all a_all f_all ?_ ?_ ?_ ?_
  · rintro (k | l)
    · exact hg_win k
    · exact (D.scale κ hk).window_up ..
  · rintro (k | l)
    · exact hreal_pole k
    · exact ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ (hy l)) _
  · intro n ω
    rw [Fintype.sum_sum_type]
    have hxp (k : Fin L_cnt) :
        ((x_pole k n ω : 𝓞 E) : E) =
          σ ((clearRankRow (lead k)).d : E) *
            ∑ l : Fin r, σ (lead k l) * (((σ • y) l n ω : 𝓞 E) : E) := by
      change σ ((∑ l : Fin r, (clearRankRow (lead k)).num l * y l n ω : 𝓞 E) : E) = _
      rw [clearRankRow_eq, map_mul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul]
      rfl
    have hpole_sum :
        ∑ k : Fin L_cnt, (c_pole k / σ ((clearRankRow (lead k)).d : E)) * ((x_pole k n ω : 𝓞 E) : E) =
          ∑ l : Fin r, (∑ k : Fin L_cnt, c_pole k * σ (lead k l)) * (((σ • y) l n ω : 𝓞 E) : E) := by
      have hterm (k : Fin L_cnt) :
          (c_pole k / σ ((clearRankRow (lead k)).d : E)) * ((x_pole k n ω : 𝓞 E) : E) =
            ∑ l : Fin r, c_pole k * σ (lead k l) * (((σ • y) l n ω : 𝓞 E) : E) := by
        have hdne : σ ((clearRankRow (lead k)).d : E) ≠ 0 := by
          intro hz
          have := hunit k
          rw [hz, map_zero] at this
          exact zero_ne_one this
        rw [hxp k, ← mul_assoc, div_mul_cancel₀ _ hdne, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
    simp only [x_all, a_all, Sum.elim_inl, Sum.elim_inr]
    rw [hpole_sum, add_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rintro (k | l) hne u hu
    · simp only [a_all, f_all, Sum.elim_inl] at hne ⊢
      have hq1 : 1 ≤ q k := by
        by_contra! h0
        have hq0 : q k = 0 := by omega
        exact hne (by simp [(hc_pole k).1 hq0])
      have hu0 : 0 < u := (D.scale κ hk).pos.trans_le hu.1
      have habv_le : v.abv (c_pole k / σ ((clearRankRow (lead k)).d : E)) ≤
          Real.exp ((q k : ℝ) * Real.log v.resPrime.val) := by
        rw [map_div₀, hunit k, div_one, mul_comm, Real.exp_mul,
          Real.exp_log (prime_pos_real v.resPrime), Real.rpow_natCast]
        exact (hc_pole k).2
      dsimp only [g_pole]
      rw [ite_eq_left hq1, Band.lid_of_mem _ _ _ _ hu]
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) hu0.le)
      rw [add_mul, div_mul_cancel₀ _ hu0.ne']
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((Real.log_le_iff_le_exp (v.abv.pos hne)).mpr habv_le) hk.le)
    · simp only [a_all, f_all, Sum.elim_inr, Band.up_of_mem _ _ _ hu]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hk.le
        (Real.log_nonpos (v.abv.nonneg _) (hr_int l)))).trans
        (by gcongr; exact (D.scale κ hk).pos.le.trans hu.1; exact le_max_right ..)

/-- Arbitrary-rank Minkowski first-minimum realization for `LocalBox r E` (`r ≥ 1`,
generalizing `NeutralSubstitution.Box.minkowski` from rank `2` to arbitrary rank `r ≥ 1`). -/
theorem localBox_minkowski_rank {r : ℕ} (hr : 0 < r) (A : Set (FinPlace E)) (hA : A.Finite) :
    ∃ C : ℝ, ∀ (F : FinPlace E → LocalBox r E) (T : Finset (FinPlace E)),
      (∀ v ∉ T, F v = LocalBox.std) →
      (∀ v, (F v).UnitDet v) →
      (∀ v ∉ A, (F v).Exact v) →
      ∃ x : Fin r → E, x ≠ 0 ∧ (∀ v, (F v).Contains v x) ∧
        ∀ (v : InfinitePlace E) (i : Fin r),
          v (x i) ≤ Real.exp (C - (∑ w ∈ T, w.place.weight * (F w).vol) / (r : ℝ)) := by
  obtain ⟨Er, -, -, hEr⟩ := Gauge.exists_roundBudget _ (hA.image Place.fin)
  refine ⟨Gauge.loss r Er + Gauge.fieldLoss E + Gauge.mean Er, fun F T hT hd he => ?_⟩
  have hcof : ∀ᶠ v in cofinite, F v = LocalBox.std :=
    T.finite_toSet.eventually_cofinite_notMem.mono hT
  have hG := LocalBox.boxGauge_good F hd hcof
  have hRounds : Gauge.Rounds (LocalBox.boxGauge F hd) Er := by
    refine hEr (LocalBox.boxGauge F hd) hG.nonneg ?_
    rintro (v | v) hv hi
    · simp at hi
    · have hvA : v ∉ A := fun h => hv ⟨v, h, rfl⟩
      exact LocalBox.localGauge_exact (F v) v (hd v) (he v hvA)
  have hsum := (LocalBox.sum_latticeMin_bounds F hd T hT hRounds).2
  obtain ⟨B, hBmem, hBlog⟩ := LocalBox.exists_latticeMin_basis F hd hcof
  let i0 : Fin r := ⟨0, hr⟩
  have hmono : ∀ i ∈ Finset.range r, LocalBox.latticeMin F 0 ≤ LocalBox.latticeMin F i := by
    intro i hi
    have hfr : Module.finrank E (Fin r → E) = r := by simp
    exact (LocalBox.discreteCost_boxLattice F hd hcof).minimum_mono (Nat.zero_le i)
      (hfr.symm ▸ Finset.mem_range.mp hi)
  have hr_mul : (r : ℝ) * LocalBox.latticeMin F 0 ≤ ∑ i ∈ Finset.range r, LocalBox.latticeMin F i := by
    calc
      (r : ℝ) * LocalBox.latticeMin F 0
        = ∑ _i ∈ Finset.range r, LocalBox.latticeMin F 0 := by simp
      _ ≤ ∑ i ∈ Finset.range r, LocalBox.latticeMin F i := Finset.sum_le_sum hmono
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hlog0 : Real.log (infNorm (B i0)) ≤
      (Gauge.loss r Er + Gauge.fieldLoss E + Gauge.mean Er) -
        (∑ w ∈ T, w.place.weight * (F w).vol) / (r : ℝ) := by
    rw [hBlog i0]
    have hle : (r : ℝ) * LocalBox.latticeMin F 0 ≤
        -(∑ w ∈ T, w.place.weight * (F w).vol) +
          (r : ℝ) * (Gauge.loss r Er + Gauge.fieldLoss E + Gauge.mean Er) :=
      hr_mul.trans hsum
    rw [le_sub_iff_add_le]
    apply le_of_mul_le_mul_left _ hr_pos
    rw [mul_add, mul_div_cancel₀ _ hr_pos.ne']
    change (r : ℝ) * LocalBox.latticeMin F 0 + _ ≤ _
    linarith
  refine ⟨B i0, B.ne_zero i0, hBmem i0, fun v i => ?_⟩
  have hinf : v (B i0 i) ≤ infNorm (B i0) := by
    rw [← InfinitePlace.norm_embedding_eq]
    exact embedding_norm_le_infNorm (B i0) v.embedding i
  exact hinf.trans ((Real.log_le_iff_le_exp (infNorm_pos (B.ne_zero i0))).mp hlog0)

end RankRowRealization

/-! ## Section 6 · Multi-Band Resonant Primes and Simultaneous Cooling Plans (`§8.3`) -/

section MultiBandCooling

variable {E : Type} [Field E] [NumberField E]

/-- All resonant primes across a finite `SlotPartition` at auxiliary band `D`. -/
def partitionResPrimes {ι : Type} [Fintype ι] (P : SlotPartition ι) (D : Band) : Finset Nat.Primes :=
  allResPrimes P D.lo (D.hi / D.lo)

lemma mem_partitionResPrimes {ι : Type} [Fintype ι] {P : SlotPartition ι} {D : Band}
    {p : Nat.Primes} :
    p ∈ partitionResPrimes P D ↔ ∃ i : ι, p ∈ pieceResPrimes (P.piece i) D := by
  simp [partitionResPrimes, allResPrimes, pieceResPrimes]

/-- Sum of `(log p) / p` over resonant primes of a single piece band `I` is `O(1)`
(`spectral-main.tex` line 12933). -/
lemma pieceResPrimes_sum_bound (I : Band) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ D : Band, B ≤ D.lo →
      (∑ p ∈ pieceResPrimes I D, Real.log p.val / (p.val : ℝ)) ≤ C := by
  have hpnt : PrimeEstimate.Result := PrimeEstimate.result
  obtain ⟨c, hc, hc'⟩ := hpnt.theta
  have hlim : Tendsto (fun x : ℝ => (∑ p ∈ PrimeEstimate.primes (Real.log x), Real.log p.val) / x)
      atTop (𝓝 1) := by
    have hh : Tendsto (fun x : ℝ => Real.exp (-(c * Real.sqrt (Real.log x)))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp <|
        Tendsto.const_mul_atTop hc (tendsto_sqrt_atTop.comp tendsto_log_atTop)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_log_atTop.eventually hc'] with x hx h'
    rw [Real.exp_sub, Real.exp_log hx] at h'
    rw [Real.norm_eq_abs, div_sub_one hx.ne', abs_div, abs_of_pos hx, Real.exp_neg,
      div_le_iff₀ hx, mul_comm, ← div_eq_mul_inv]
    exact h'
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hlim.eventually_le_const one_lt_two)
  have hlo := I.pos
  have hhi := I.hi_pos
  refine ⟨2 * I.hi / I.lo, by positivity, B * I.lo, fun D hD => ?_⟩
  have h' := (div_le_iff₀ (div_pos D.pos I.pos)).mp (hB _ ((le_div_iff₀ I.pos).mpr hD))
  apply le_of_mul_le_mul_right _ (div_pos D.pos I.hi_pos)
  calc
    (∑ p ∈ pieceResPrimes I D, Real.log p.val / (p.val : ℝ)) * (D.lo / I.hi)
      ≤ ∑ p ∈ pieceResPrimes I D, Real.log p.val := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun p hp => ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (prime_pos_real p)]
        exact mul_le_mul_of_nonneg_left
          ((div_le_iff₀ I.hi_pos).mpr (D.lt.le.trans (mem_pieceResPrimes.mp hp).2))
          (prime_log_pos_real p).le
    _ ≤ 2 * (D.lo / I.lo) := by
        have hsub : pieceResPrimes I D ⊆ PrimeEstimate.primes (Real.log (D.lo / I.lo)) :=
          Finset.filter_subset _ _
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => (prime_log_pos_real p).le)).trans h'
    _ = 2 * I.hi / I.lo * (D.lo / I.hi) := by field_simp

/-- Sum of `(log p) / p` over all resonant primes of a `SlotPartition` is `O(1)`. -/
lemma partitionResPrimes_sum_bound {ι : Type} [Fintype ι] (P : SlotPartition ι) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ D : Band, B ≤ D.lo →
      (∑ p ∈ partitionResPrimes P D, Real.log p.val / (p.val : ℝ)) ≤ C := by
  choose C hC B hB using fun i : ι => pieceResPrimes_sum_bound (P.piece i)
  refine ⟨1 + ∑ i : ι, C i,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hC i).le),
    ∑ i : ι, max (B i) 0, fun D hD => ?_⟩
  have hbi : ∀ (S : Finset ι),
      (∑ p ∈ S.biUnion (fun i => pieceResPrimes (P.piece i) D), Real.log p.val / (p.val : ℝ)) ≤
        ∑ i ∈ S, ∑ p ∈ pieceResPrimes (P.piece i) D, Real.log p.val / (p.val : ℝ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      have hunion : ∀ (A B : Finset Nat.Primes),
          (∑ p ∈ A ∪ B, Real.log p.val / (p.val : ℝ)) ≤
            (∑ p ∈ A, Real.log p.val / (p.val : ℝ)) + (∑ p ∈ B, Real.log p.val / (p.val : ℝ)) := by
        intro A B
        have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun p : Nat.Primes =>
          Real.log p.val / (p.val : ℝ))
        have hnn : 0 ≤ ∑ p ∈ A ∩ B, Real.log p.val / (p.val : ℝ) :=
          Finset.sum_nonneg fun p _ => div_nonneg (prime_log_pos_real p).le (prime_pos_real p).le
        linarith
      exact (hunion _ _).trans (add_le_add le_rfl ih)
  calc
    ∑ p ∈ partitionResPrimes P D, Real.log p.val / (p.val : ℝ)
      ≤ ∑ i : ι, ∑ p ∈ pieceResPrimes (P.piece i) D, Real.log p.val / (p.val : ℝ) :=
        hbi Finset.univ
    _ ≤ ∑ i : ι, C i := by
        refine Finset.sum_le_sum fun i _ => hB i D ?_
        have hle : B i ≤ ∑ j : ι, max (B j) 0 :=
          (le_max_left (B i) 0).trans (Finset.single_le_sum (fun j _ => le_max_right (B j) 0)
            (Finset.mem_univ i))
        exact hle.trans hD
    _ ≤ 1 + ∑ i : ι, C i := by linarith

lemma partitionResPrimes_large {ι : Type} [Fintype ι] (P : SlotPartition ι) (A : ℝ) :
    ∃ B : ℝ, ∀ D : Band, B ≤ D.lo → ∀ p ∈ partitionResPrimes P D, A ≤ (p.val : ℝ) := by
  obtain ⟨B, -, hB⟩ := resPrimes_large P A
  refine ⟨B, fun D hD p hp => ?_⟩
  obtain ⟨i, hi⟩ := mem_partitionResPrimes.mp hp
  have hρ : 1 ≤ D.hi / D.lo := (one_le_div D.pos).mpr D.lt.le
  exact hB hD hρ i p hi

lemma partitionResPrimes_eventually {ι : Type} [Fintype ι] (P : SlotPartition ι)
    {Q : FinPlace E → Prop} (hQ : ∀ᶠ v in cofinite, Q v) :
    ∃ B : ℝ, ∀ D : Band, B ≤ D.lo → ∀ v : FinPlace E,
      v.resPrime ∈ partitionResPrimes P D → Q v := by
  obtain ⟨a, ha⟩ := ((eventually_cofinite.mp hQ).image
    (fun v : FinPlace E => (v.resPrime.val : ℝ))).bddAbove
  obtain ⟨B, hB⟩ := partitionResPrimes_large P (a + 1)
  refine ⟨B, fun D hD v hv => ?_⟩
  by_contra hq
  exact (hB D hD _ hv).not_gt ((ha ⟨v, hq, rfl⟩).trans_lt (lt_add_one _))

private lemma cooling_sum_partition {ι : Type} [Fintype ι] (P : SlotPartition ι)
    {m_max : ℕ} (hm : 1 ≤ m_max) {u_min δ_gap : ℝ} (hu : 0 < u_min) (hδ : 0 < δ_gap) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ D : Band, B ≤ D.lo →
      ∀ V : Finset (FinPlace E),
        ∑ v ∈ V, v.place.weight *
          (if v.resPrime ∈ partitionResPrimes P D then
            coolingScale m_max u_min δ_gap v.resPrime else 0) ≤ C := by
  obtain ⟨C, hC, B, hB⟩ := partitionResPrimes_sum_bound P
  have hm' : (0 : ℝ) < (m_max : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have ha : 0 < (m_max : ℝ) / (u_min * δ_gap) := div_pos hm' (mul_pos hu hδ)
  refine ⟨_, mul_pos ha hC, B, fun D hD V => ?_⟩
  refine ((finitePart_mean V _).le
    (primePart_mean E (partitionResPrimes P D) (coolingScale m_max u_min δ_gap)) ?_).trans ?_
  · rintro (v | v)
    · exact le_rfl
    · rw [finitePart, primePart]
      split
      · exact le_rfl
      · split
        · exact (coolingScale_pos hm hu hδ _).le
        · exact le_rfl
  · unfold coolingScale
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hB D hD) ha.le

/-- Simultaneous cooling plan for a finite family of band lists `D : κ_idx → Fin m → Band`
across a `SlotPartition`, with total weighted scale bound `M` (`spectral-main.tex` lines
12791–12805, 12931–12941). -/
structure MultiBandCoolingPlan {ι κ_idx : Type} [Fintype ι] [Fintype κ_idx]
    (P : SlotPartition ι) (m_max : ℕ) (u_min δ_gap : ℝ) (G : FinPlace E → Prop)
    {m : ℕ} (D : κ_idx → Fin m → Band) (M : ℝ) where
  scale : FinPlace E → ℝ
  range : ∀ v, scale v ∈ Set.Icc (0 : ℝ) 1
  hits : ∀ v k i, v.resPrime ∈ partitionResPrimes P (D k i) →
    G v ∧ scale v = coolingScale m_max u_min δ_gap v.resPrime
  cost : ∀ V : Finset (FinPlace E), ∑ v ∈ V, v.place.weight * scale v ≤ M

/-- Existence of a simultaneous `MultiBandCoolingPlan` with linear cost `(card κ_idx * m) * C`. -/
theorem exists_multiBandCoolingPlan {ι κ_idx : Type} [Fintype ι] [Fintype κ_idx]
    (P : SlotPartition ι) {m_max : ℕ} (hm : 1 ≤ m_max)
    {u_min δ_gap : ℝ} (hu : 0 < u_min) (hδ : 0 < δ_gap)
    {G : FinPlace E → Prop} (hG : ∀ᶠ v in cofinite, G v) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ (m : ℕ) (D : κ_idx → Fin m → Band),
      (∀ k i, B ≤ (D k i).lo) →
      Nonempty (MultiBandCoolingPlan P m_max u_min δ_gap G D
        (((Fintype.card κ_idx * m : ℕ) : ℝ) * C)) := by
  obtain ⟨C, hC, B, hB⟩ := cooling_sum_partition (E := E) P hm hu hδ
  obtain ⟨A, hA⟩ := partitionResPrimes_eventually P hG
  have hm' : (0 : ℝ) < (m_max : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  obtain ⟨pmin, hpmin⟩ := eventually_atTop.mp
    ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul
      ((m_max : ℝ) / (u_min * δ_gap))).eventually_le_const
      (show ((m_max : ℝ) / (u_min * δ_gap)) * 0 < 1 by simp))
  obtain ⟨R, hR⟩ := partitionResPrimes_large P pmin
  refine ⟨C, hC, max B (max A R), fun m D hD => ?_⟩
  let hit (v : FinPlace E) : Prop := ∃ k i, v.resPrime ∈ partitionResPrimes P (D k i)
  refine ⟨⟨fun v => if hit v then coolingScale m_max u_min δ_gap v.resPrime else 0, ?_, ?_, ?_⟩⟩
  · intro v
    split
    · rename_i hv
      obtain ⟨k, i, hi⟩ := hv
      exact ⟨(coolingScale_pos hm hu hδ _).le, hpmin _ (hR (D k i)
        (le_trans (le_trans (le_max_right ..) (le_max_right ..)) (hD k i)) _ hi)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro v k i hi
    exact ⟨hA (D k i) (le_trans (le_trans (le_max_left ..) (le_max_right ..)) (hD k i)) v hi,
      ite_eq_left (show hit v from ⟨k, i, hi⟩)⟩
  · intro V
    let f (v : FinPlace E) (p : κ_idx × Fin m) : ℝ :=
      if v.resPrime ∈ partitionResPrimes P (D p.1 p.2) then
        coolingScale m_max u_min δ_gap v.resPrime else 0
    calc
      ∑ v ∈ V, v.place.weight * (if hit v then coolingScale m_max u_min δ_gap v.resPrime else 0)
        ≤ ∑ v ∈ V, v.place.weight * (∑ p : κ_idx × Fin m, f v p) := by
          refine Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
          have hpos (p : κ_idx × Fin m) : 0 ≤ f v p :=
            ite_nonneg (coolingScale_pos hm hu hδ _).le le_rfl
          split
          · rename_i hv
            obtain ⟨k, i, hi⟩ := hv
            exact le_trans (by simp [f, hi])
              (Finset.single_le_sum (fun p _ => hpos p) (Finset.mem_univ (k, i)))
          · exact Finset.sum_nonneg fun p _ => hpos p
      _ ≤ ∑ _p : κ_idx × Fin m, C := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_le_sum fun p _ =>
            hB (D p.1 p.2) (le_trans (le_max_left ..) (hD p.1 p.2)) V
      _ = ((Fintype.card κ_idx * m : ℕ) : ℝ) * C := by
          simp [Fintype.card_prod]

end MultiBandCooling

/-! ## Section 7 · Filtered Multi-Block Signals, Triangularization & Main Theorem `prop:Dneutral` -/

section FilteredNeutralSub

variable {E : Type} [Field E] [NumberField E]

/-- A multi-block family of arbitrary-rank signals (`spectral-main.tex` §8.3, `eq:Dtests`):
for each index `j : J` and ordered block `h : Fin B` of rank `r h`, a signal `y j h : X → Fin (r h) → 𝓞 E`
typed on `(cut j).I`, with basal depth `d j` and block increment `t h`. -/
structure FilteredSignals (E : Type) [Field E] [NumberField E]
    {X : Type} (A : Env X) (J : Type) {B : ℕ} (r : Fin B → ℕ) where
  cut : J → Cut
  y : J → ∀ h : Fin B, X → Fin (r h) → 𝓞 E
  typed : ∀ j h, A.Typed (cut j).I (y j h)
  d : J → ℝ
  t : Fin B → ℝ

namespace FilteredSignals

variable {X J : Type} {A : Env X} {B : ℕ} {r : Fin B → ℕ}
variable (Y : FilteredSignals E A J r)

/-- Coordinate exact tap on block `h`, row `k`, index `j`. -/
@[simps] def coordTap (j : J) (h : Fin B) (k : Fin (r h)) : Tap E A where
  cut := Y.cut j
  x a := Y.y j h a k
  typed := (Y.typed j h).post (fun v => v k)
  m := 0

/-- Flagged exact tap on block `h`, flag row `k`, index `j`. -/
@[simps] def flagTap (F : ∀ h : Fin B, Matrix (Fin (r h)) (Fin (r h)) (𝓞 E))
    (j : J) (h : Fin B) (k : Fin (r h)) : Tap E A where
  cut := Y.cut j
  x a := ∑ l : Fin (r h), F h k l * Y.y j h a l
  typed := (Y.typed j h).post (fun v => ∑ l, F h k l * v l)
  m := 0

/-- Auxiliary window on a rank-`r h` row `χ` applied to `σ(y j h)`. -/
def rowWin (j : J) (h : Fin B) (σ : Gal(E/ℚ)) (χ : Fin (r h) → E)
    (τ : ℝ) (hτ : 0 ≤ τ) : Win E A where
  cut := Y.cut j
  x a := ∑ l : Fin (r h), (clearRankRow χ).num l * (σ • Y.y j h a l)
  typed := (Y.typed j h).post (fun v => ∑ l, (clearRankRow χ).num l * (σ • v l))
  d := (clearRankRow χ).d
  ne := (clearRankRow χ).ne
  tau := τ
  nonneg := hτ

lemma rowWin_value (j : J) (h : Fin B) (σ : Gal(E/ℚ)) (χ : Fin (r h) → E)
    (τ : ℝ) (hτ : 0 ≤ τ) (a : X) :
    (((Y.rowWin j h σ χ τ hτ).x a : 𝓞 E) : E) / (((Y.rowWin j h σ χ τ hτ).d : 𝓞 E) : E) =
      ∑ l : Fin (r h), χ l * ((σ • Y.y j h a l : 𝓞 E) : E) := by
  have hd : (((Y.rowWin j h σ χ τ hτ).d : 𝓞 E) : E) ≠ 0 := by
    exact_mod_cast (Y.rowWin j h σ χ τ hτ).ne
  rw [div_eq_iff hd, mul_comm]
  exact clearRankRow_eq χ (fun l => σ • Y.y j h a l)

/-- Uniform archimedean constant `K_y ≥ 0` bounding `‖emb(χ · σ(y_h))‖ ≤ exp(V + K_y)` whenever
`‖emb(χ l)‖ ≤ exp V` (`spectral-main.tex` lines 12763–12765). -/
lemma rowWin_uniform_bound [Finite X] [Finite J] :
    ∃ K_y ≥ (0 : ℝ), ∀ (j : J) (h : Fin B) (σ : Gal(E/ℚ)) (χ : Fin (r h) → E)
      (τ : ℝ) (hτ : 0 ≤ τ) (V : ℝ),
      (∀ (emb : E →+* ℂ) (l : Fin (r h)), ‖emb (χ l)‖ ≤ Real.exp V) →
      ∀ (emb : E →+* ℂ) (a : X),
        ‖emb ((((Y.rowWin j h σ χ τ hτ).x a : 𝓞 E) : E) /
          (((Y.rowWin j h σ χ τ hτ).d : 𝓞 E) : E))‖ ≤ Real.exp (V + K_y) := by
  let f (p : J × Fin B × X × Gal(E/ℚ) × (E →+* ℂ)) : ℝ :=
    ∑ l : Fin (r p.2.1), ‖p.2.2.2.2 ((p.2.2.2.1 • Y.y p.1 p.2.1 p.2.2.1 l : 𝓞 E) : E)‖
  obtain ⟨M₀, hM₀⟩ := (Set.finite_range f).bddAbove
  let M : ℝ := max M₀ 1
  have hM1 : 1 ≤ M := le_max_right M₀ 1
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  refine ⟨Real.log M, Real.log_nonneg hM1, fun j h σ χ τ hτ V hχ emb a => ?_⟩
  rw [Y.rowWin_value, map_sum, Real.exp_add, Real.exp_log hMpos]
  calc
    ‖∑ l : Fin (r h), emb (χ l * ((σ • Y.y j h a l : 𝓞 E) : E))‖
      ≤ ∑ l : Fin (r h), ‖emb (χ l * ((σ • Y.y j h a l : 𝓞 E) : E))‖ := norm_sum_le _ _
    _ ≤ ∑ l : Fin (r h), Real.exp V * ‖emb ((σ • Y.y j h a l : 𝓞 E) : E)‖ := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [map_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (hχ emb l) (norm_nonneg _)
    _ = Real.exp V * f (j, h, a, σ, emb) := by rw [← Finset.mul_sum]
    _ ≤ Real.exp V * M :=
        mul_le_mul_of_nonneg_left ((hM₀ (Set.mem_range_self _)).trans (le_max_left M₀ 1))
          (Real.exp_pos V).le

variable [Fintype J]

/-- The unshifted block coordinate taps (`T^0` increment, `eq:Dtests`). -/
def taps0 : Test E A :=
  ∑ j : J, ∑ h : Fin B, ∑ k : Fin (r h), Test.tap (Y.coordTap j h k) (Y.d j + Y.t h)

/-- The shifted block coordinate taps (`T^-` increment, `eq:Dtests`): block `h` lowered by `Δ h`. -/
def tapsShift (Δ : Fin B → ℝ) : Test E A :=
  ∑ j : J, ∑ h : Fin B, ∑ k : Fin (r h), Test.tap (Y.coordTap j h k) (Y.d j + Y.t h - Δ h)

/-- The flagged block taps (`T^v` increment, `eq:Dtests`): block `h`, row `k` at depth `d j + t h + w h k`. -/
def tapsFlag (F : ∀ h : Fin B, Matrix (Fin (r h)) (Fin (r h)) (𝓞 E))
    (w : ∀ h : Fin B, Fin (r h) → ℝ) : Test E A :=
  ∑ j : J, ∑ h : Fin B, ∑ k : Fin (r h), Test.tap (Y.flagTap F j h k) (Y.d j + Y.t h + w h k)

lemma taps0_only_taps : Y.taps0.Taps := by
  simp [Test.Taps, taps0]

lemma tapsShift_only_taps (Δ : Fin B → ℝ) : (Y.tapsShift Δ).Taps := by
  simp [Test.Taps, tapsShift]

lemma tapsFlag_only_taps (F : ∀ h : Fin B, Matrix (Fin (r h)) (Fin (r h)) (𝓞 E))
    (w : ∀ h : Fin B, Fin (r h) → ℝ) : (Y.tapsFlag F w).Taps := by
  simp [Test.Taps, tapsFlag]

/-- World-valued rank-`r h` signal extracted from an assignment `x`. -/
def signal {v : FinPlace E} {κ₀ : ℝ} {L : ScaledModel v κ₀} {W : World L.series}
    (x : W.Val (fun _ => X)) (j : J) (h : Fin B) (k : Fin (r h)) : W.Val (fun _ => 𝓞 E) :=
  fun n ω => Y.y j h (x n ω) k

end FilteredSignals

/-! ### Product-Formula Interface (Mode R / `thm:A` and Bare `WindowPrice.System`) -/

/-- Product-formula bound for a pure base test `T_base` with archimedean marker cost `archCost`
and Mode R window additions (`spectral-main.tex` eq. `eq:A-PF` and Theorem `thm:A`).
For any finite collection of auxiliary windows `(w_i, D_i, h_i)` with uniform log-size bounds
`V_bd i ∈ ℝ` (i.e. `‖emb ((w_i.x a : E) / w_i.d)‖ ≤ exp (V_bd i)` for all embeddings `emb` and
assignments `a`), the product formula holds with top shift `max (V_bd i / D_i.lo) (V_bd i / D_i.hi)`
and Mode R fee `C_R * (w_i).cut.I.mass / D_i.lo`. -/
def ModeRPFBound (P : WindowPrice.System E) {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {κ : ℝ} (hk : 0 < κ) (T_base : Test E A) (archCost : ℝ) : Prop :=
  ∃ C_R ≥ (0 : ℝ), ∀ {ι_w : Type} [Fintype ι_w]
    (w : ι_w → Win E A) (D : ι_w → Band) (h V_bd : ι_w → ℝ)
    (S_cov : Finset (FinPlace E)),
    (T_base + ∑ i, Test.win (w i) ((D i).scale κ hk) (h i)).Covered S_cov →
    (∀ i (emb : E →+* ℂ) (a : X),
      ‖emb (((w i).x a : E) / ((w i).d : E))‖ ≤ Real.exp (V_bd i)) →
    let T_aux := ∑ i, Test.win (w i) ((D i).scale κ hk) (h i)
    let T_mod := ∑ i, Test.win (w i) ((D i).scale κ hk)
      (h i + max (V_bd i / (D i).lo) (V_bd i / (D i).hi))
    ∑ v ∈ S_cov, v.place.weight *
      (P.C.cost (T_base + T_aux) - (P.W v κ).cost (T_base + T_aux)) ≤
    P.C.cost (T_base + T_mod) - P.C.cost (T_base + T_aux) + archCost +
      ∑ i, C_R * (w i).cut.I.mass / (D i).lo

/-- Bare `WindowPrice.System E` automatically satisfies the Mode-R product-formula inequality
with `archCost = κ * T_base.fee` for any constant-ratio window family having nonpositive log-size
bounds `V_bd i ≤ 0` (using `P.pf` directly with `tau = -V_bd i ≥ 0`). -/
theorem system_nonpos_pf [Profiles] (P : WindowPrice.System E)
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {κ : ℝ} (hk : 0 < κ) {T_base : Test E A} (hT : T_base.Pure)
    (z : ℝ) {ι_w : Type} [Fintype ι_w]
    (w : ι_w → Win E A) (D : ι_w → Band) (h V_bd : ι_w → ℝ)
    (S_cov : Finset (FinPlace E))
    (hcov : (T_base + ∑ i, Test.win (w i) ((D i).scale κ hk) (h i)).Covered S_cov)
    (hz : ∀ i, (D i).lo / (D i).hi = z)
    (hV_nonpos : ∀ i, V_bd i ≤ 0)
    (hV_bd : ∀ i (emb : E →+* ℂ) (a : X),
      ‖emb (((w i).x a : E) / ((w i).d : E))‖ ≤ Real.exp (V_bd i)) :
    let T_aux := ∑ i, Test.win (w i) ((D i).scale κ hk) (h i)
    let T_mod := ∑ i, Test.win (w i) ((D i).scale κ hk)
      (h i + max (V_bd i / (D i).lo) (V_bd i / (D i).hi))
    ∑ v ∈ S_cov, v.place.weight *
      (P.C.cost (T_base + T_aux) - (P.W v κ).cost (T_base + T_aux)) ≤
    P.C.cost (T_base + T_mod) - P.C.cost (T_base + T_aux) + κ * T_base.fee +
      ∑ i, max (WindowPrice.psi z + 2) 0 * (w i).cut.I.mass / (D i).lo := by
  intro T_aux T_mod
  let w' (i : ι_w) : Win E A :=
    { w i with tau := -V_bd i, nonneg := neg_nonneg.mpr (hV_nonpos i) }
  let T_aux' : Test E A := ∑ i, Test.win (w' i) ((D i).scale κ hk) (h i)
  have hread_aux : ∀ {v : FinPlace E} {κ₀ : ℝ} (L : ScaledModel v κ₀),
      (T_base + T_aux').read L = (T_base + T_aux).read L := by
    intro v κ₀ L
    simp only [T_aux', T_aux, Test.read_add, Test.read_sum, Test.read_win]
    exact congrArg (T_base.read L ⊔ ·) (Finset.sup_congr rfl fun i _ => rfl)
  have hC_aux : P.C.cost (T_base + T_aux') = P.C.cost (T_base + T_aux) :=
    P.C_transfer.cost_congr fun L => hread_aux L
  have hW_aux (v : FinPlace E) : (P.W v κ).cost (T_base + T_aux') = (P.W v κ).cost (T_base + T_aux) :=
    (P.W_transfer v hk).cost_congr fun L => hread_aux L
  have hdisc_read : ∀ (L : ScaledModel P.v₀ 0),
      ((T_base + T_aux').discount κ).read L = (T_base + T_mod).read L := by
    intro L
    rw [map_add, hT.discount]
    simp only [T_aux', T_mod, map_sum, Test.win, Test.discount_run, Cmd.discount,
      Test.read_add, Test.read_sum, Test.read_run]
    refine congrArg (T_base.read L ⊔ ·) (Finset.sup_congr rfl fun i _ => ?_)
    have hshift : h i - κ * ((w' i).tau / ((D i).scale κ hk).hi) =
        h i + max (V_bd i / (D i).lo) (V_bd i / (D i).hi) := by
      have hhi_pos := (D i).hi_pos
      have hlo_pos := (D i).pos
      have hmax : max (V_bd i / (D i).lo) (V_bd i / (D i).hi) = V_bd i / (D i).hi := by
        apply max_eq_right
        have h1 : (-V_bd i) / (D i).hi ≤ (-V_bd i) / (D i).lo :=
          div_le_div_of_nonneg_left (neg_nonneg.mpr (hV_nonpos i)) hlo_pos (D i).lt.le
        simp only [neg_div] at h1
        linarith
      rw [hmax, Band.hi_scale]
      dsimp only [w']
      field_simp
      ring
    rw [hshift]
    rfl
  have hC_disc : P.C.cost ((T_base + T_aux').discount κ) = P.C.cost (T_base + T_mod) :=
    P.C_transfer.cost_congr hdisc_read
  have hcov' : (T_base + T_aux').Covered S_cov := by
    rw [Test.Covered, Test.all_add] at hcov ⊢
    refine ⟨hcov.1, ?_⟩
    rw [Test.all_sum]
    intro i _
    rw [Test.all_win]
    have hi := (Test.all_sum _ _ _).mp hcov.2 i (Finset.mem_univ i)
    exact (Test.all_win ..).mp hi
  have hpf := P.pf hk hcov'
  rw [hC_aux, hC_disc] at hpf
  simp_rw [hW_aux] at hpf
  refine hpf.trans ?_
  rw [map_add Test.fee, mul_add, ← add_assoc]
  refine add_le_add le_rfl ?_
  simp only [T_aux', map_sum, Test.win, Test.fee_run, Cmd.fee, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hrms : (w' i).rms ≤ 2 := by
    unfold Win.rms
    let : Fintype X := Fintype.ofFinite X
    have hmom : Real.exp (2 * (w' i).tau) *
        (𝔼 emb : E →+* ℂ, 𝔼 a : X, ‖emb ((((w' i).x a : 𝓞 E) : E) / (((w' i).d : 𝓞 E) : E))‖ ^ 2) ≤ 1 := by
      rw [Finset.mul_expect]
      refine Finset.expect_le Finset.univ_nonempty fun emb _ => ?_
      rw [Finset.mul_expect]
      refine Finset.expect_le Finset.univ_nonempty fun a _ => ?_
      have h1 : ‖emb ((((w i).x a : 𝓞 E) : E) / (((w i).d : 𝓞 E) : E))‖ ^ 2 ≤
          Real.exp (2 * V_bd i) := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) (hV_bd i emb a) 2
        rw [← Real.exp_nat_mul] at hsq
        simpa [Nat.cast_ofNat] using hsq
      have h2 : Real.exp (2 * (w' i).tau) *
          ‖emb ((((w' i).x a : 𝓞 E) : E) / (((w' i).d : 𝓞 E) : E))‖ ^ 2 ≤
          Real.exp (2 * (-V_bd i)) * Real.exp (2 * V_bd i) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      refine h2.trans_eq ?_
      rw [← Real.exp_add]
      simp
    have hparts : (if (w' i).cut.J = (w' i).cut.I then (1 : ℝ) else 3) ≤ 3 := by
      split_ifs <;> norm_num
    have harg_pos : 0 ≤ (if (w' i).cut.J = (w' i).cut.I then (1 : ℝ) else 3) +
        Real.exp (2 * (w' i).tau) *
          (𝔼 emb : E →+* ℂ, 𝔼 a : X, ‖emb ((((w' i).x a : 𝓞 E) : E) / (((w' i).d : 𝓞 E) : E))‖ ^ 2) :=
      add_nonneg (by split_ifs <;> norm_num)
        (mul_nonneg (Real.exp_pos _).le (Finset.expect_nonneg fun _ _ =>
          Finset.expect_nonneg fun _ _ => sq_nonneg _))
    have hlog := Real.log_le_self harg_pos
    linarith
  rw [Band.width_scale, Band.lo_scale, Band.hi_scale, mul_div_mul_left _ _ hk.ne', hz i]
  have hmass : 0 ≤ (w i).cut.I.mass := (w i).cut.I.mass_pos.le
  have hw_le : (D i).width ≤ ((D i).lo)⁻¹ := by
    rw [← one_div]
    exact sub_le_self _ (one_div_nonneg.mpr (D i).hi_pos.le)
  calc
    κ * ((w' i).cut.I.mass * ((D i).width / κ) * (WindowPrice.psi z + (w' i).rms))
      = (D i).width * ((w i).cut.I.mass * (WindowPrice.psi z + (w' i).rms)) := by
        change κ * ((w i).cut.I.mass * ((D i).width / κ) * (WindowPrice.psi z + (w' i).rms)) = _
        field_simp
    _ ≤ (D i).width * ((w i).cut.I.mass * max (WindowPrice.psi z + 2) 0) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((add_le_add_right hrms _).trans (le_max_left ..)) hmass) (D i).width_pos.le
    _ ≤ ((D i).lo)⁻¹ * ((w i).cut.I.mass * max (WindowPrice.psi z + 2) 0) :=
        mul_le_mul_of_nonneg_right hw_le (mul_nonneg hmass (le_max_right ..))
    _ = max (WindowPrice.psi z + 2) 0 * (w i).cut.I.mass / (D i).lo := by ring

/-! ### Filtered Jet Supply and Triangularization Deduction (`spectral-main.tex` lines 12835–12858) -/

/-- Multi-block arbitrary-order jet supply at a finite place `v` for leading restrictions
`lead h i g k` of order `q_lead h i g k`. -/
def FilteredJetSupply {X J ι : Type} [Finite X] [Nonempty X] [Fintype J] [Fintype ι]
    {A : Env X} {B : ℕ} {r : Fin B → ℕ}
    (Y : FilteredSignals E A J r) (T_base : Test E A)
    (part : SlotPartition ι)
    (L_cnt : Fin B → ℕ)
    (lead : ∀ h : Fin B, ι → Gal(E/ℚ) → Fin (L_cnt h) → Fin (r h) → E)
    (q_lead : ∀ h : Fin B, ι → Gal(E/ℚ) → Fin (L_cnt h) → ℕ)
    {κ : ℝ} (hk : 0 < κ) (δ_gap : ℝ) (v : FinPlace E) : Prop :=
  ∀ (a : ℝ), 0 < a → a ≤ 1 →
    ∀ (L : ScaledModel v κ) (W : World L.series) (x : W.Val (fun _ => X)),
      W.Sees (((T_base + Y.taps0).scale a).read L) x →
      ∀ (j : J) (h : Fin B) (i : ι) (g : Gal(E/ℚ)) (k : Fin (L_cnt h)),
        1 ≤ q_lead h i g k →
        HasOrderJet L W (Y.cut j) ⟨g⁻¹, (part.piece i).scale κ hk⟩ (q_lead h i g k)
          (a * (Y.d j + Y.t h + δ_gap))
          (fun n ω => ∑ l : Fin (r h), (clearRankRow (lead h i g k)).num l * Y.signal x j h l n ω)

/-- **Triangularization jet supply (`spectral-main.tex` lines 12835–12858):**
given integral packet rows `L_pkt` supplied with order-`q_pkt` jets through `a * (d j + U)`
(e.g. from `thm:C (1)` after subtracting difference-form taps `x'_i - L_i y'`), block gaps
`t h + δ_gap ≤ t h'` (`h' < h`) and `t h + δ_gap ≤ U`, and a filtration-preserving triangularization
expressing each leading restriction `lead h i g k` of order `q ≥ 1` as a combination of packet rows
of order `≥ q` modulo earlier blocks `h' < h`, `FilteredJetSupply` holds cofinitely in `v`! -/
theorem filteredJetSupply_of_triangularization
    {X J ι : Type} [Finite X] [Nonempty X] [Fintype J] [Fintype ι]
    {A : Env X} {B K_pkt : ℕ} {r : Fin B → ℕ}
    (Y : FilteredSignals E A J r) (T_base : Test E A)
    (part : SlotPartition ι)
    (L_pkt : Fin K_pkt → ∀ h : Fin B, Fin (r h) → 𝓞 E)
    (q_pkt : ι → Gal(E/ℚ) → Fin K_pkt → ℕ)
    (L_cnt : Fin B → ℕ)
    (lead : ∀ h : Fin B, ι → Gal(E/ℚ) → Fin (L_cnt h) → Fin (r h) → E)
    (q_lead : ∀ h : Fin B, ι → Gal(E/ℚ) → Fin (L_cnt h) → ℕ)
    {κ : ℝ} (hk : 0 < κ) (U δ_gap : ℝ)
    (hU : ∀ h : Fin B, Y.t h + δ_gap ≤ U)
    (hgap : ∀ h' h : Fin B, h' < h → Y.t h + δ_gap ≤ Y.t h')
    (htri : ∀ (h : Fin B) (i : ι) (g : Gal(E/ℚ)) (k : Fin (L_cnt h)),
      1 ≤ q_lead h i g k →
      ∃ (b : Fin K_pkt → E) (lower : ∀ h' : {h' : Fin B // h' < h}, Fin (r h'.1) → E),
        (∀ p_idx, q_pkt i g p_idx < q_lead h i g k → b p_idx = 0) ∧
        (∀ y_vec : ∀ h' : Fin B, Fin (r h') → E,
          ∑ p_idx : Fin K_pkt, b p_idx * (∑ h' : Fin B, ∑ l : Fin (r h'),
            (L_pkt p_idx h' l : E) * y_vec h' l) =
          (∑ l : Fin (r h), lead h i g k l * y_vec h l) +
            ∑ h' : {h' : Fin B // h' < h}, ∑ l : Fin (r h'.1), lower h' l * y_vec h'.1 l))
    (hpkt_supply : ∀ᶠ v : FinPlace E in cofinite,
      ∀ (a : ℝ), 0 < a → a ≤ 1 →
        ∀ (L : ScaledModel v κ) (W : World L.series) (x : W.Val (fun _ => X)),
          W.Sees (((T_base + Y.taps0).scale a).read L) x →
          ∀ (j : J) (i : ι) (g : Gal(E/ℚ)) (p_idx : Fin K_pkt),
            1 ≤ q_pkt i g p_idx →
            HasOrderJet L W (Y.cut j) ⟨g⁻¹, (part.piece i).scale κ hk⟩ (q_pkt i g p_idx)
              (a * (Y.d j + U))
              (fun n ω => ∑ h' : Fin B, ∑ l : Fin (r h'), L_pkt p_idx h' l * Y.signal x j h' l n ω)) :
    ∀ᶠ v : FinPlace E in cofinite,
      FilteredJetSupply Y T_base part L_cnt lead q_lead hk δ_gap v := by
  -- For each `(h, i, g, k)` with `1 ≤ q_lead h i g k`, clear the denominators of `(b, lower)` once.
  let idxType := (h : Fin B) × ι × Gal(E/ℚ) × Fin (L_cnt h)
  have hclear_each : ∀ p : idxType,
      ∃ (D_tri : 𝓞 E), D_tri ≠ 0 ∧
        (1 ≤ q_lead p.1 p.2.1 p.2.2.1 p.2.2.2 →
          ∃ (B_int : Fin K_pkt → 𝓞 E)
            (Low_int : ∀ h' : {h' : Fin B // h' < p.1}, Fin (r h'.1) → 𝓞 E),
            (∀ p_idx, q_pkt p.2.1 p.2.2.1 p_idx < q_lead p.1 p.2.1 p.2.2.1 p.2.2.2 →
              B_int p_idx = 0) ∧
            (∀ y_vec : ∀ h' : Fin B, Fin (r h') → 𝓞 E,
              D_tri * (∑ l : Fin (r p.1), (clearRankRow (lead p.1 p.2.1 p.2.2.1 p.2.2.2)).num l *
                y_vec p.1 l) =
              (∑ p_idx : Fin K_pkt, ((clearRankRow (lead p.1 p.2.1 p.2.2.1 p.2.2.2)).d * B_int p_idx) *
                (∑ h' : Fin B, ∑ l : Fin (r h'), L_pkt p_idx h' l * y_vec h' l)) -
              ∑ h' : {h' : Fin B // h' < p.1}, ∑ l : Fin (r h'.1),
                ((clearRankRow (lead p.1 p.2.1 p.2.2.1 p.2.2.2)).d * Low_int h' l) *
                  y_vec h'.1 l)) := by
    rintro ⟨h, i, g, k⟩
    by_cases hq : 1 ≤ q_lead h i g k
    · obtain ⟨b, lower, hb0, hid⟩ := htri h i g k hq
      let combined : Fin K_pkt ⊕ ((h' : {h' : Fin B // h' < h}) × Fin (r h'.1)) → E :=
        Sum.elim b (fun q => lower q.1 q.2)
      obtain ⟨⟨D_tri, hD_mem⟩, hD_tri⟩ := IsLocalization.exist_integer_multiples_of_finite
        (nonZeroDivisors (𝓞 E)) combined
      choose num_c hnum_c using hD_tri
      have hnum_mul : ∀ q, ((num_c q : 𝓞 E) : E) = (D_tri : E) * combined q := fun q => by
        simpa [Algebra.smul_def] using hnum_c q
      refine ⟨D_tri, nonZeroDivisors.ne_zero hD_mem, fun _ =>
        ⟨fun p_idx => num_c (Sum.inl p_idx),
         fun h' l => num_c (Sum.inr ⟨h', l⟩), ?_, ?_⟩⟩
      · intro p_idx hlt
        apply RingOfIntegers.ext
        change ((num_c (Sum.inl p_idx) : 𝓞 E) : E) = (0 : E)
        rw [hnum_mul (Sum.inl p_idx)]
        simp [combined, hb0 p_idx hlt]
      · intro y_vec
        apply RingOfIntegers.ext
        have h1 := hid (fun h' l => (y_vec h' l : E))
        have hmul := congrArg (fun z : E => ((clearRankRow (lead h i g k)).d : E) * ((D_tri : E) * z)) h1
        have hlhs_eq :
            ((D_tri * ∑ l : Fin (r h), (clearRankRow (lead h i g k)).num l * y_vec h l : 𝓞 E) : E) =
              (D_tri : E) * (((clearRankRow (lead h i g k)).d : E) *
                ∑ l : Fin (r h), lead h i g k l * (y_vec h l : E)) := by
          change (algebraMap (𝓞 E) E) (D_tri * ∑ l : Fin (r h), (clearRankRow (lead h i g k)).num l * y_vec h l) = _
          rw [map_mul]
          exact congrArg ((D_tri : E) * ·) (clearRankRow_eq (lead h i g k) (y_vec h))
        have hrhs_pkt :
            ((∑ p_idx : Fin K_pkt, ((clearRankRow (lead h i g k)).d * num_c (Sum.inl p_idx)) *
                (∑ h' : Fin B, ∑ l : Fin (r h'), L_pkt p_idx h' l * y_vec h' l) : 𝓞 E) : E) =
              ((clearRankRow (lead h i g k)).d : E) * ((D_tri : E) *
                ∑ p_idx : Fin K_pkt, b p_idx * (∑ h' : Fin B, ∑ l : Fin (r h'),
                  (L_pkt p_idx h' l : E) * (y_vec h' l : E))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          change algebraMap (𝓞 E) E _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun p_idx _ => ?_
          rw [map_mul, map_mul, map_sum]
          have hinner :
              (∑ h' : Fin B, (algebraMap (𝓞 E) E) (∑ l : Fin (r h'), L_pkt p_idx h' l * y_vec h' l)) =
                ∑ h' : Fin B, ∑ l : Fin (r h'), (L_pkt p_idx h' l : E) * (y_vec h' l : E) := by
            refine Finset.sum_congr rfl fun h' _ => ?_
            rw [map_sum]
            refine Finset.sum_congr rfl fun l _ => map_mul (algebraMap (𝓞 E) E) _ _
          rw [hinner]
          have hnc : ((num_c (Sum.inl p_idx) : 𝓞 E) : E) = (D_tri : E) * b p_idx :=
            hnum_mul (Sum.inl p_idx)
          change ((clearRankRow (lead h i g k)).d : E) * ((num_c (Sum.inl p_idx) : 𝓞 E) : E) * _ = _
          rw [hnc]
          ring
        have hrhs_low :
            ((∑ h' : {h' : Fin B // h' < h}, ∑ l : Fin (r h'.1),
                ((clearRankRow (lead h i g k)).d * num_c (Sum.inr ⟨h', l⟩)) *
                  y_vec h'.1 l : 𝓞 E) : E) =
              ((clearRankRow (lead h i g k)).d : E) * ((D_tri : E) *
                ∑ h' : {h' : Fin B // h' < h}, ∑ l : Fin (r h'.1),
                  lower h' l * (y_vec h'.1 l : E)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          change algebraMap (𝓞 E) E _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun h' _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_mul, map_mul]
          have hnc : ((num_c (Sum.inr ⟨h', l⟩) : 𝓞 E) : E) = (D_tri : E) * lower h' l :=
            hnum_mul (Sum.inr ⟨h', l⟩)
          change ((clearRankRow (lead h i g k)).d : E) * ((num_c (Sum.inr ⟨h', l⟩) : 𝓞 E) : E) *
            (y_vec h'.1 l : E) = _
          rw [hnc]
          ring
        change (algebraMap (𝓞 E) E) _ = (algebraMap (𝓞 E) E) (_ - _)
        rw [map_sub]
        change ((D_tri * _ : 𝓞 E) : E) = ((_ : 𝓞 E) : E) - ((_ : 𝓞 E) : E)
        rw [hlhs_eq, hrhs_pkt, hrhs_low]
        linear_combination -hmul
    · exact ⟨1, one_ne_zero, fun h => (hq h).elim⟩
  choose D_tri hD_ne hD_spec using hclear_each
  have hunit_all : ∀ᶠ v : FinPlace E in cofinite,
      ∀ (p : idxType) (g' : Gal(E/ℚ)), v.abv (g' (D_tri p : E)) = 1 := by
    rw [eventually_all]
    intro p
    rw [eventually_all]
    intro g'
    exact Place.eventually_iff_fin.mp (Place.eventually_one
      ((map_ne_zero g').mpr (by exact_mod_cast hD_ne p)))
  filter_upwards [hpkt_supply, hunit_all] with v hv_pkt hv_unit
  intro a ha0 ha1 L W x hsees j h i g k hq
  obtain ⟨B_int, Low_int, hB0, hident⟩ := hD_spec ⟨h, i, g, k⟩ hq
  -- Extract scaled taps on all blocks `h'` from `W.Sees (((T_base + Y.taps0).scale a).read L) x`.
  have htaps : ∀ h' : Fin B, ∀ l : Fin (r h'),
      W.HasTapMod (Y.cut j) (a * (Y.d j + Y.t h')) 0 (Y.signal x j h' l) := by
    have h2 : W.Sees ((Y.taps0.scale a).read L) x := by
      have hs := hsees
      rw [map_add, Test.read_add, World.sees_sup] at hs
      exact hs.2
    simp only [FilteredSignals.taps0, map_sum, Test.tap, Test.scale_run, Test.read_sum,
      World.sees_finset_sup, Test.read_run, Cmd.read, Tap.sees_read, hsees.assigns, true_and,
      Finset.mem_univ, forall_true_left] at h2
    exact fun h' l => h2 j h' l
  let slot_ig : Slot E := ⟨g⁻¹, (part.piece i).scale κ hk⟩
  let top_h : ℝ := a * (Y.d j + Y.t h + δ_gap)
  -- Packet sum has order-`q_lead` jet at `top_h`.
  have hpkt_jet : HasOrderJet L W (Y.cut j) slot_ig (q_lead h i g k) top_h
      (fun n ω => ∑ p_idx : Fin K_pkt, ((clearRankRow (lead h i g k)).d * B_int p_idx) *
        (∑ h' : Fin B, ∑ l : Fin (r h'), L_pkt p_idx h' l * Y.signal x j h' l n ω)) := by
    refine HasOrderJet.pointwise_sum fun p_idx _ => ?_
    by_cases hle : q_lead h i g k ≤ q_pkt i g p_idx
    · have hq1 : 1 ≤ q_pkt i g p_idx := hq.trans hle
      have hraw := hv_pkt a ha0 ha1 L W x hsees j i g p_idx hq1
      have hord := hraw.mono_order hle
      have htop_le : top_h ≤ a * (Y.d j + U) :=
        mul_le_mul_of_nonneg_left (by linarith [hU h]) ha0.le
      exact (hord.mono_top htop_le).smul ((clearRankRow (lead h i g k)).d * B_int p_idx)
    · have hlt : q_pkt i g p_idx < q_lead h i g k := Nat.lt_of_not_ge hle
      have hb0' := hB0 p_idx hlt
      have hzero : (fun n ω => ((clearRankRow (lead h i g k)).d * B_int p_idx) *
          (∑ h' : Fin B, ∑ l : Fin (r h'), L_pkt p_idx h' l * Y.signal x j h' l n ω)) = 0 := by
        funext n ω; simp [hb0']
      rw [hzero]
      exact HasOrderJet.zero
  -- Lower blocks `h' < h` are tapped deep enough (`t h + δ_gap ≤ t h'`).
  have hlow_jet : HasOrderJet L W (Y.cut j) slot_ig (q_lead h i g k) top_h
      (fun n ω => ∑ h' : {h' : Fin B // h' < h}, ∑ l : Fin (r h'.1),
        ((clearRankRow (lead h i g k)).d * Low_int h' l) * Y.signal x j h'.1 l n ω) := by
    refine HasOrderJet.pointwise_sum fun h' _ => HasOrderJet.pointwise_sum fun l _ => ?_
    have htap_h' := htaps h'.1 l
    have htop_le : top_h ≤ a * (Y.d j + Y.t h'.1) :=
      mul_le_mul_of_nonneg_left (by linarith [hgap h'.1 h h'.2]) ha0.le
    exact (HasOrderJet.exact (htap_h'.mono htop_le)).smul _
  -- Subtracting gives `HasOrderJet` on `D_tri • (R' • y_h)`.
  have hsub := hpkt_jet.sub hlow_jet
  have hmul_eq : (D_tri ⟨h, i, g, k⟩) •
      (fun n ω => ∑ l : Fin (r h), (clearRankRow (lead h i g k)).num l * Y.signal x j h l n ω) =
      (fun n ω => ∑ p_idx : Fin K_pkt, ((clearRankRow (lead h i g k)).d * B_int p_idx) *
        (∑ h' : Fin B, ∑ l : Fin (r h'), L_pkt p_idx h' l * Y.signal x j h' l n ω)) -
      (fun n ω => ∑ h' : {h' : Fin B // h' < h}, ∑ l : Fin (r h'.1),
        ((clearRankRow (lead h i g k)).d * Low_int h' l) * Y.signal x j h'.1 l n ω) := by
    funext n ω
    exact hident (fun h' l => Y.signal x j h' l n ω)
  rw [← hmul_eq] at hsub
  -- Cancel the local unit `D_tri` via `HasOrderJet.of_unit_smul`.
  have hbasal_h : W.HasTapMod (Y.cut j) (a * (Y.d j + Y.t h)) 0
      (fun n ω => ∑ l : Fin (r h), (clearRankRow (lead h i g k)).num l * Y.signal x j h l n ω) :=
    World.hasTapMod_pointwise_sum fun l _ => (htaps h l).mul_left _
  have hunit_d : v.abv (slot_ig.σ⁻¹ (D_tri ⟨h, i, g, k⟩ : E)) = 1 := by
    simpa [slot_ig] using hv_unit ⟨h, i, g, k⟩ g
  exact hsub.of_unit_smul hunit_d hbasal_h.typed hbasal_h.floor

/-! ### Bounded-Gap Short-Row Bases and Main Theorem `prop:Dneutral` (`eq:D-PF`) -/

/-- Bounded-gap short-row basis availability for all blocks `h : Fin B` and conjugates
`σ : Gal(E/ℚ)` (`spectral-main.tex` Lemma 8.6 / `lem:Drows`, generalized to arbitrary rank `r h`). -/
def HasShortRowBases [IsGalois ℚ E] {ι : Type} [Fintype ι] {B : ℕ} (r : Fin B → ℕ)
    (part : SlotPartition ι)
    (S : Finset (FinPlace E))
    (F : FinPlace E → ∀ h : Fin B, Matrix (Fin (r h)) (Fin (r h)) (𝓞 E))
    (w : FinPlace E → ∀ h : Fin B, Fin (r h) → ℝ)
    (Δ : Fin B → ℝ)
    (L_cnt : Fin B → ℕ)
    (lead : ∀ h : Fin B, ι → Gal(E/ℚ) → Fin (L_cnt h) → Fin (r h) → E)
    (q_lead : ∀ h : Fin B, ι → Gal(E/ℚ) → Fin (L_cnt h) → ℕ) : Prop :=
  ∀ (h : Fin B) (σ : Gal(E/ℚ)) {η : ℝ}, 0 < η →
    ∃ δ₀ > (0 : ℝ), ∀ {δ : ℝ} (hδ : 0 < δ), δ ≤ δ₀ →
      ∃ (N₀ G : ℕ), 0 < G ∧ ∀ n : ℕ, N₀ ≤ n →
        ∃ m : ℕ, n ≤ m ∧ m ≤ n + G ∧
          let D := logBand hδ ((m : ℝ) * δ)
          ∃ basis : Module.Basis (Fin (r h)) E (Fin (r h) → E),
            (∀ k (emb : E →+* ℂ) l, ‖emb (basis k l)‖ ≤ Real.exp (D.lo * (-Δ h + η))) ∧
            (∀ k (v : FinPlace E), v ∈ S → FlagRowContains (F v h) (w v h) σ D v (basis k)) ∧
            (∀ k (v : FinPlace E), v ∉ S → ∀ i : ι, v.resPrime ∈ pieceResPrimes (part.piece i) D →
              ResPoleContains v (fun idx l => σ (lead h i ((frob v)⁻¹ * σ) idx l))
                (q_lead h i ((frob v)⁻¹ * σ)) (basis k)) ∧
            (∀ k (v : FinPlace E), v ∉ S → v.resPrime ∉ partitionResPrimes part D →
              ∀ l, v.abv (basis k l) ≤ 1)

private lemma test_covered_eventually {X : Type} {A : Env X} (T : Test E A) :
    ∀ᶠ V : Finset (FinPlace E) in atTop, T.Covered V := by
  induction T using Test.induct2 with
  | zero => simp [Test.Covered]
  | tap => simp [Test.Covered]
  | win w =>
    have h : ∀ᶠ v : FinPlace E in cofinite, v.abv w.d = 1 :=
      Place.eventually_iff_fin.mp (Place.eventually_one (by exact_mod_cast w.ne))
    filter_upwards [eventually_ge_atTop (eventually_cofinite.mp h).toFinset] with V hV
    simp only [Test.Covered, Test.all_win]
    exact fun v hv => of_not_not fun hn =>
      hv (hV ((eventually_cofinite.mp h).mem_toFinset.mpr hn))
  | add x y hx hy =>
    filter_upwards [hx, hy] with V h k
    exact (Test.all_add ..).mpr ⟨h, k⟩

private lemma remove_linear_error (c : ℝ) {x y : ℝ} (hc : 0 < c)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ε * c) : x ≤ y :=
  le_of_forall_pos_le_add fun _ ha => by
    simpa [div_mul_cancel₀ _ hc.ne'] using h _ (div_pos ha hc)

/-- Fixed-`η` core engine for `prop:Dneutral` (`spectral-main.tex` lines 12597–12946):
given a fixed `η > 0`, a choice of step `δ > 0` with `(1 - exp (-δ)) * Δ h ≤ η`, and a product-formula
bound for constant-ratio (`exp (-δ)`) window families bounded by `D.lo * (-Δ h + η) + K_y`,
proves the neutral substitution inequality with `T^-_η` (`Δ h - 3 * η`) on the right-hand side. -/
private theorem prop_Dneutral_fixed_eta [IsGalois ℚ E] [Profiles]
    (P : WindowPrice.System E)
    {X J ι : Type} [Finite X] [Nonempty X] [Fintype J] [Fintype ι]
    {A : Env X} {B : ℕ} {r : Fin B → ℕ}
    (Y : FilteredSignals E A J r) (T_base : Test E A) (hT : T_base.Pure)
    (part : SlotPartition ι) {u_min : ℝ} (hu_min : 0 < u_min)
    (hpart_lo : ∀ i : ι, u_min ≤ (part.piece i).lo)
    (S H : Finset (FinPlace E)) (hSH : Disjoint S H)
    (F : FinPlace E → ∀ h : Fin B, Matrix (Fin (r h)) (Fin (r h)) (𝓞 E))
    (w : FinPlace E → ∀ h : Fin B, Fin (r h) → ℝ)
    (Δ : Fin B → ℝ) (hΔ_nn : ∀ h, 0 ≤ Δ h)
    (ht_nn : ∀ j h, 0 ≤ Y.d j + Y.t h)
    (L_cnt : Fin B → ℕ)
    (lead : ∀ h : Fin B, ι → Gal(E/ℚ) → Fin (L_cnt h) → Fin (r h) → E)
    (q_lead : ∀ h : Fin B, ι → Gal(E/ℚ) → Fin (L_cnt h) → ℕ)
    {m_max : ℕ} (hm_pos : 1 ≤ m_max) (hq_le : ∀ h i g k, q_lead h i g k ≤ m_max)
    {κ : ℝ} (hk : 0 < κ) {δ_gap : ℝ} (hδ_gap : 0 < δ_gap)
    (hSplit : HasSplitPrimeShortInterval E)
    (hSupply : ∀ᶠ v in cofinite, FilteredJetSupply Y T_base part L_cnt lead q_lead hk δ_gap v)
    (hRows : HasShortRowBases r part S F w Δ L_cnt lead q_lead)
    {η : ℝ} (hη : 0 < η) {archCost : ℝ}
    (hPF : ∀ {δ : ℝ}, 0 < δ → ∀ {K_y : ℝ}, 0 ≤ K_y →
      ∃ C_R ≥ (0 : ℝ), ∃ B_pf : ℝ, ∀ {ι_w : Type} [Fintype ι_w]
        (win : ι_w → Win E A) (D : ι_w → Band) (h_top V_bd : ι_w → ℝ)
        (S_cov : Finset (FinPlace E)),
        (T_base + ∑ i, Test.win (win i) ((D i).scale κ hk) (h_top i)).Covered S_cov →
        (∀ i, B_pf ≤ (D i).lo) →
        (∀ i, (D i).lo / (D i).hi = Real.exp (-δ)) →
        (∀ i, ∃ h : Fin B, V_bd i = (D i).lo * (-Δ h + η) + K_y) →
        (∀ i (emb : E →+* ℂ) (a : X),
          ‖emb (((win i).x a : E) / ((win i).d : E))‖ ≤ Real.exp (V_bd i)) →
        let T_aux := ∑ i, Test.win (win i) ((D i).scale κ hk) (h_top i)
        let T_mod := ∑ i, Test.win (win i) ((D i).scale κ hk)
          (h_top i + max (V_bd i / (D i).lo) (V_bd i / (D i).hi))
        ∑ v ∈ S_cov, v.place.weight *
          (P.C.cost (T_base + T_aux) - (P.W v κ).cost (T_base + T_aux)) ≤
        P.C.cost (T_base + T_mod) - P.C.cost (T_base + T_aux) + archCost +
          ∑ i, C_R * (win i).cut.I.mass / (D i).lo) :
    ∑ v ∈ S, v.place.weight *
      (P.C.cost (T_base + Y.taps0) - (P.W v κ).cost (T_base + Y.tapsFlag (F v) (w v))) +
    ∑ v ∈ H, v.place.weight *
      (P.C.cost (T_base + Y.taps0) - (P.W v κ).cost (T_base + Y.taps0)) ≤
    P.C.cost (T_base + Y.tapsShift (fun h => Δ h - 3 * η)) - P.C.cost (T_base + Y.taps0) +
      archCost := by
  -- 1. Choose a single `δ > 0` small enough for all `(h, σ)` and `(1 - exp (-δ)) * Δ h ≤ η`.
  choose δ₀ hδ₀_pos hδ₀_spec using fun (p : Fin B × Gal(E/ℚ)) => hRows p.1 p.2 hη
  let Δ_sum : ℝ := 1 + ∑ h : Fin B, Δ h
  have hΔ_sum_pos : 0 < Δ_sum := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun h _ => hΔ_nn h)
  have hδ_eta : ∃ δ_e > (0 : ℝ), 1 - Real.exp (-δ_e) ≤ η / Δ_sum := by
    have hcont : ContinuousAt (fun x : ℝ => 1 - Real.exp (-x)) 0 := by fun_prop
    have hev := hcont.eventually (gt_mem_nhds (show 1 - Real.exp (-0) < η / Δ_sum by
      simpa using div_pos hη hΔ_sum_pos))
    obtain ⟨δ_e, hδ_e_pos, hδ_e_le⟩ :=
      (eventually_nhdsWithin_of_eventually_nhds (s := Set.Ioi (0 : ℝ)) hev
        |>.and self_mem_nhdsWithin).exists
    exact ⟨δ_e, hδ_e_le, hδ_e_pos.le⟩
  obtain ⟨δ_e, hδ_e_pos, hδ_e_le⟩ := hδ_eta
  let δ : ℝ := min δ_e (Finset.univ.inf' Finset.univ_nonempty
    (fun p : Option (Fin B × Gal(E/ℚ)) => p.elim δ_e δ₀))
  have hδ_pos : 0 < δ := by
    apply lt_min hδ_e_pos
    rw [Finset.lt_inf'_iff]
    rintro (_ | p) _
    · exact hδ_e_pos
    · exact hδ₀_pos p
  have hδ_le_e : δ ≤ δ_e := min_le_left ..
  have hδ_le (p : Fin B × Gal(E/ℚ)) : δ ≤ δ₀ p := by
    exact (min_le_right ..).trans
      (Finset.inf'_le (fun q : Option (Fin B × Gal(E/ℚ)) => q.elim δ_e δ₀)
        (Finset.mem_univ (some p)))
  have hstep_eta (h : Fin B) : (1 - Real.exp (-δ)) * Δ h ≤ η := by
    have h1 : 1 - Real.exp (-δ) ≤ 1 - Real.exp (-δ_e) := by
      have : Real.exp (-δ_e) ≤ Real.exp (-δ) := Real.exp_le_exp.mpr (neg_le_neg hδ_le_e)
      linarith
    have h2 : Δ h ≤ Δ_sum := by
      have : Δ h ≤ ∑ h' : Fin B, Δ h' := Finset.single_le_sum (fun h' _ => hΔ_nn h') (Finset.mem_univ h)
      dsimp only [Δ_sum]; linarith
    have h1nn : 0 ≤ 1 - Real.exp (-δ) := by
      have : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ_pos.le)
      linarith
    calc
      (1 - Real.exp (-δ)) * Δ h
        ≤ (1 - Real.exp (-δ_e)) * Δ_sum := mul_le_mul h1 h2 (hΔ_nn h) (by linarith)
      _ ≤ (η / Δ_sum) * Δ_sum := mul_le_mul_of_nonneg_right hδ_e_le hΔ_sum_pos.le
      _ = η := div_mul_cancel₀ η hΔ_sum_pos.ne'
  -- 2. Define the discrete good-band predicate `A (h, σ) m` and obtain simultaneous covering.
  let A_good (p : Fin B × Gal(E/ℚ)) (m : ℕ) : Prop :=
    let D := logBand hδ_pos ((m : ℝ) * δ)
    ∃ basis : Module.Basis (Fin (r p.1)) E (Fin (r p.1) → E),
      (∀ k (emb : E →+* ℂ) l, ‖emb (basis k l)‖ ≤ Real.exp (D.lo * (-Δ p.1 + η))) ∧
      (∀ k (v : FinPlace E), v ∈ S → FlagRowContains (F v p.1) (w v p.1) p.2 D v (basis k)) ∧
      (∀ k (v : FinPlace E), v ∉ S → ∀ i : ι, v.resPrime ∈ pieceResPrimes (part.piece i) D →
        ResPoleContains v (fun idx l => p.2 (lead p.1 i ((frob v)⁻¹ * p.2) idx l))
          (q_lead p.1 i ((frob v)⁻¹ * p.2)) (basis k)) ∧
      (∀ k (v : FinPlace E), v ∉ S → v.resPrime ∉ partitionResPrimes part D →
        ∀ l, v.abv (basis k l) ≤ 1)
  have hA_gap : ∀ p : Fin B × Gal(E/ℚ), ∃ N₀ G : ℕ, 0 < G ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ m : ℕ, n ≤ m ∧ m ≤ n + G ∧ A_good p m := fun p => hδ₀_spec p hδ_pos (hδ_le p)
  obtain ⟨C_cov, hC_cov_pos, hcov_fam⟩ := covering_discrete_family hSplit hδ_pos A_good hA_gap
  -- 3. Good cofinite set `G_good` for cooling plan: unramified, supply, not in H, unit denominators.
  have hunit_lead : ∀ᶠ v : FinPlace E in cofinite,
      ∀ (h : Fin B) (i : ι) (g σ : Gal(E/ℚ)) (k : Fin (L_cnt h)),
        v.abv (σ ((clearRankRow (lead h i g k)).d : E)) = 1 := by
    rw [eventually_all]; intro h
    rw [eventually_all]; intro i
    rw [eventually_all]; intro g
    rw [eventually_all]; intro σ
    rw [eventually_all]; intro k
    exact Place.eventually_iff_fin.mp (Place.eventually_one
      ((map_ne_zero σ).mpr (by exact_mod_cast (clearRankRow (lead h i g k)).ne)))
  let G_good (v : FinPlace E) : Prop :=
    v.abv (NumberField.discr E) = 1 ∧
    FilteredJetSupply Y T_base part L_cnt lead q_lead hk δ_gap v ∧
    v ∉ H ∧
    (∀ (h : Fin B) (i : ι) (g σ : Gal(E/ℚ)) (k : Fin (L_cnt h)),
      v.abv (σ ((clearRankRow (lead h i g k)).d : E)) = 1)
  have hdiscr_unit : ∀ᶠ v : FinPlace E in cofinite, v.abv (NumberField.discr E) = 1 :=
    Place.eventually_iff_fin.mp (Place.eventually_one (Int.cast_ne_zero.mpr (discr_ne_zero E)))
  have hG_good : ∀ᶠ v : FinPlace E in cofinite, G_good v :=
    ((hdiscr_unit.and hSupply).and
      ((show ∀ᶠ v in cofinite, v ∉ H by simp [eventually_cofinite]).and hunit_lead)).mono
      fun _ hv => ⟨hv.1.1, hv.1.2, hv.2.1, hv.2.2⟩
  obtain ⟨C_cool, hC_cool_pos, B_cool, hcool_plan⟩ :=
    exists_multiBandCoolingPlan (κ_idx := Fin B × Gal(E/ℚ)) part hm_pos hu_min hδ_gap hG_good
  -- 4. Uniform archimedean constant `K_y` and Mode-R PF constant `C_R`, `B_pf`.
  obtain ⟨K_y, hKy_nn, hKy_bd⟩ := Y.rowWin_uniform_bound
  obtain ⟨C_R, hCR_nn, B_pf, hPF_use⟩ := hPF hδ_pos hKy_nn
  -- 5. Remove linear `ε * charge` error.
  let n_wt (v : FinPlace E) : ℝ := v.place.weight
  have hn_wt : ∀ v, 0 ≤ n_wt v := fun v => v.place.weight_pos.le
  let C_tot : ℝ := (Fintype.card (Fin B × Gal(E/ℚ)) : ℝ) * C_cov * C_cool
  have hC_tot_nn : 0 ≤ C_tot := by positivity
  refine remove_linear_error _ (charge_pos n_wt hn_wt S H hC_tot_nn) fun ε hε => ?_
  -- 6. Prepare uniform scale-zero tile gap threshold `R_gap` over all `(j, h, l)` taps.
  let tapList : Finset ((j : J) × (h : Fin B) × Fin (r h)) := Finset.univ
  have hgap_all : ∃ R_gap : ℝ, ∀ {p : Nat.Primes}, IsGoodSplitPrime E p →
      R_gap ≤ Real.log p.val →
      ∀ {m : ℕ} (D_band : Fin B → Gal(E/ℚ) → Fin m → Band),
      (∀ h σ, Covers p (D_band h σ)) →
      ∀ (basis : ∀ (h : Fin B) (σ : Gal(E/ℚ)) (i : Fin m),
        Module.Basis (Fin (r h)) E (Fin (r h) → E)),
      let T_star : Test E A :=
        ∑ h : Fin B, ∑ σ : Gal(E/ℚ), ∑ i : Fin m, ∑ k : Fin (r h), ∑ j : J,
          Test.win (Y.rowWin j h σ (basis h σ i k) 0 le_rfl) ((D_band h σ i).scale κ hk) (Y.d j + Y.t h)
      (P.C.cost (T_base + Y.taps0) - P.C.cost (T_base + T_star)) * Real.log p.val ≤ ε := by
    -- Induction on finite subsets of `tapList` using `tile_increment_per_conj`.
    have hind : ∀ (U_set : Finset ((j : J) × (h : Fin B) × Fin (r h))) (ε' : ℝ), 0 < ε' →
        ∃ R_u : ℝ, ∀ {p : Nat.Primes}, IsGoodSplitPrime E p → R_u ≤ Real.log p.val →
          ∀ {m : ℕ} (D_band : Fin B → Gal(E/ℚ) → Fin m → Band),
          (∀ h σ, Covers p (D_band h σ)) →
          ∀ (basis : ∀ (h : Fin B) (σ : Gal(E/ℚ)) (i : Fin m),
            Module.Basis (Fin (r h)) E (Fin (r h) → E)),
          ∀ (T_pre : Test E A),
          let T_star : Test E A :=
            ∑ h : Fin B, ∑ σ : Gal(E/ℚ), ∑ i : Fin m, ∑ k : Fin (r h), ∑ j : J,
              Test.win (Y.rowWin j h σ (basis h σ i k) 0 le_rfl) ((D_band h σ i).scale κ hk) (Y.d j + Y.t h)
          P.C.cost (T_pre + T_star +
              ∑ q ∈ U_set, Test.tap (Y.coordTap q.1 q.2.1 q.2.2) (Y.d q.1 + Y.t q.2.1)) ≤
            P.C.cost (T_pre + T_star) + ε' / Real.log p.val := by
      intro U_set
      induction U_set using Finset.induction_on with
      | empty =>
        intro ε' hε'
        exact ⟨0, fun {p} _ _ _ _ _ _ T_pre => by
          simp only [Finset.sum_empty, add_zero]
          exact le_add_of_nonneg_right (div_nonneg hε'.le (prime_log_pos_real p).le)⟩
      | insert q U_set hq_not ih =>
        intro ε' hε'
        obtain ⟨R₁, hR₁⟩ := tile_increment_per_conj (Y.cut q.1) P (Y.coordTap q.1 q.2.1 q.2.2).typed
          (ht_nn q.1 q.2.1) (half_pos hε')
        obtain ⟨R₂, hR₂⟩ := ih (ε' / 2) (half_pos hε')
        refine ⟨max R₁ R₂, fun {p} hsp hp m D_band hcov_D basis T_pre => ?_⟩
        dsimp only
        let T_star : Test E A :=
          ∑ h : Fin B, ∑ σ : Gal(E/ℚ), ∑ i : Fin m, ∑ k : Fin (r h), ∑ j : J,
            Test.win (Y.rowWin j h σ (basis h σ i k) 0 le_rfl) ((D_band h σ i).scale κ hk) (Y.d j + Y.t h)
        let T_rest : Test E A :=
          ∑ q' ∈ U_set, Test.tap (Y.coordTap q'.1 q'.2.1 q'.2.2) (Y.d q'.1 + Y.t q'.2.1)
        rw [Finset.sum_insert hq_not]
        have hstep1 : P.C.cost ((T_pre + T_rest + T_star) +
            Test.tap (Y.coordTap q.1 q.2.1 q.2.2) (Y.d q.1 + Y.t q.2.1)) ≤
            P.C.cost (T_pre + T_rest + T_star) + (ε' / 2) / Real.log p.val := by
          refine hR₁ hsp (le_trans (le_max_left ..) hp)
            (D := fun σ i => (D_band q.2.1 σ i).scale κ hk)
            (fun σ => (hcov_D q.2.1 σ).scale hk) (T_pre + T_rest + T_star) ?_
          intro L W x hx σ i
          have hst : W.Sees (T_star.read L) x := by
            rw [Test.read_add, World.sees_sup] at hx
            exact hx.2
          have hreal_k : ∀ k : Fin (r q.2.1),
              RealizesRankRow W (Y.cut q.1) ((D_band q.2.1 σ i).scale κ hk)
                (Y.d q.1 + Y.t q.2.1) (basis q.2.1 σ i k) (σ • Y.signal x q.1 q.2.1) := by
            intro k
            simp only [T_star, Test.read_sum, World.sees_finset_sup, Test.read_win, Win.sees_read,
              hst.assigns, true_and, Finset.mem_univ, forall_true_left] at hst
            exact hst q.2.1 σ i k q.1
          exact realizesProfile_of_rankBasis rfl (basis q.2.1 σ i) hreal_k q.2.2
        have hstep2 : P.C.cost (T_pre + T_star + T_rest) ≤
            P.C.cost (T_pre + T_star) + (ε' / 2) / Real.log p.val :=
          hR₂ hsp (le_trans (le_max_right ..) hp) D_band hcov_D basis T_pre
        have hrearr1 : T_pre + T_star + (Test.tap (Y.coordTap q.1 q.2.1 q.2.2) (Y.d q.1 + Y.t q.2.1) + T_rest) =
            (T_pre + T_rest + T_star) + Test.tap (Y.coordTap q.1 q.2.1 q.2.2) (Y.d q.1 + Y.t q.2.1) := by
          abel
        have hrearr2 : T_pre + T_rest + T_star = T_pre + T_star + T_rest := by abel
        change P.C.cost (T_pre + T_star +
          (Test.tap (Y.coordTap q.1 q.2.1 q.2.2) (Y.d q.1 + Y.t q.2.1) + T_rest)) ≤
          P.C.cost (T_pre + T_star) + ε' / Real.log p.val
        rw [hrearr1, hrearr2]
        rw [hrearr2] at hstep1
        have hsum_eps : (ε' / 2) / Real.log p.val + (ε' / 2) / Real.log p.val = ε' / Real.log p.val := by
          ring
        linarith
    obtain ⟨R_gap, hR_gap⟩ := hind tapList ε hε
    refine ⟨R_gap, fun {p} hsp hp m D_band hcov_D basis => ?_⟩
    dsimp only
    let T_star : Test E A :=
      ∑ h : Fin B, ∑ σ : Gal(E/ℚ), ∑ i : Fin m, ∑ k : Fin (r h), ∑ j : J,
        Test.win (Y.rowWin j h σ (basis h σ i k) 0 le_rfl) ((D_band h σ i).scale κ hk) (Y.d j + Y.t h)
    have htaps_eq : Y.taps0 =
        ∑ q ∈ tapList, Test.tap (Y.coordTap q.1 q.2.1 q.2.2) (Y.d q.1 + Y.t q.2.1) := by
      unfold FilteredSignals.taps0 tapList
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_sigma]
    have hmain := hR_gap hsp hp D_band hcov_D basis T_base
    rw [← htaps_eq] at hmain
    have hmono : P.C.cost (T_base + Y.taps0) ≤ P.C.cost (T_base + T_star + Y.taps0) :=
      P.C_transfer.cost_mono (by
        have hrearr : T_base + T_star + Y.taps0 = (T_base + Y.taps0) + T_star := by abel
        rw [hrearr]
        exact le_self_add)
    rw [← le_div_iff₀ (prime_log_pos_real p)]
    linarith
  obtain ⟨R_gap, hR_gap⟩ := hgap_all
  -- 7. Pick ONE split unramified prime `p` with `max R_gap 1 ≤ log p` and `m ≤ C_cov * log p`.
  obtain ⟨p, hp_ge, hsp, m, hm_le, hchoose_B⟩ := hcov_fam (max R_gap 1)
  obtain ⟨hp_gap, hp_one⟩ := max_le_iff.mp hp_ge
  -- 8. Choose `B_lo` large enough for cooling, Mode-R fee `≤ ε`, PF threshold `B_pf`, and `K_y / B_lo ≤ η`.
  let M_fee : ℝ :=
    ∑ h : Fin B, ∑ _σ : Gal(E/ℚ), ∑ _i : Fin m, ∑ _k : Fin (r h), ∑ j : J,
      C_R * (Y.cut j).I.mass
  have hM_fee_nn : 0 ≤ M_fee := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg hCR_nn (Y.cut j).I.mass_pos.le
  let B_lo : ℝ := max (max B_cool B_pf) (max (max 1 (K_y / η)) (M_fee / ε + 1))
  have hB_lo_pos : 0 < B_lo := lt_of_lt_of_le zero_lt_one
    ((le_max_left 1 (K_y / η)).trans ((le_max_left ..).trans (le_max_right ..)))
  obtain ⟨idx, hidx_prop, hidx_cov⟩ := hchoose_B B_lo
  -- Extract bases on every chosen band `D_band h σ i := logBand hδ_pos (idx (h, σ) i * δ)`.
  let D_band (h : Fin B) (σ : Gal(E/ℚ)) (i : Fin m) : Band :=
    logBand hδ_pos ((idx (h, σ) i : ℝ) * δ)
  have hD_lo (h : Fin B) (σ : Gal(E/ℚ)) (i : Fin m) : B_lo ≤ (D_band h σ i).lo := by
    have h1 := (hidx_prop (h, σ) i).1
    simpa [D_band, logBand_lo, Real.exp_nat_mul] using h1
  have hD_ratio (h : Fin B) (σ : Gal(E/ℚ)) (i : Fin m) :
      (D_band h σ i).lo / (D_band h σ i).hi = Real.exp (-δ) := by
    dsimp only [D_band]
    rw [logBand_lo, logBand_hi, Real.exp_neg]
    have hne : Real.exp ((idx (h, σ) i : ℝ) * δ) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  choose basis hbasis_arch hbasis_flag hbasis_res hbasis_int using
    fun (h : Fin B) (σ : Gal(E/ℚ)) (i : Fin m) => (hidx_prop (h, σ) i).2
  -- 9. Construct the cooling plan for `D_fam (h, σ) i := D_band h σ i`.
  obtain ⟨plan⟩ := hcool_plan m (fun q i => D_band q.1 q.2 i)
    (fun q i => ((le_max_left B_cool B_pf).trans (le_max_left ..)).trans (hD_lo q.1 q.2 i))
  -- 10. Assemble the auxiliary window test `T_star` indexed by `IdxW`.
  let IdxW := (h : Fin B) × Gal(E/ℚ) × Fin m × Fin (r h) × J
  let win_f (q : IdxW) : Win E A :=
    Y.rowWin q.2.2.2.2 q.1 q.2.1 (basis q.1 q.2.1 q.2.2.1 q.2.2.2.1) 0 le_rfl
  let D_f (q : IdxW) : Band := D_band q.1 q.2.1 q.2.2.1
  let top_f (q : IdxW) : ℝ := Y.d q.2.2.2.2 + Y.t q.1
  let V_f (q : IdxW) : ℝ := (D_f q).lo * (-Δ q.1 + η) + K_y
  let T_star : Test E A := ∑ q : IdxW, Test.win (win_f q) ((D_f q).scale κ hk) (top_f q)
  let T_mod : Test E A := ∑ q : IdxW, Test.win (win_f q) ((D_f q).scale κ hk)
    (top_f q + max (V_f q / (D_f q).lo) (V_f q / (D_f q).hi))
  have hT_star_eq : T_star =
      ∑ h : Fin B, ∑ σ : Gal(E/ℚ), ∑ i : Fin m, ∑ k : Fin (r h), ∑ j : J,
        Test.win (Y.rowWin j h σ (basis h σ i k) 0 le_rfl) ((D_band h σ i).scale κ hk) (Y.d j + Y.t h) := by
    unfold T_star IdxW
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Fintype.sum_prod_type, win_f, D_f, top_f]
  -- 11. Choose a finite set `V_cov ⊇ S ∪ H` covering all denominators of `T_base + T_star`.
  obtain ⟨V_cov, hV_cov, hSV, hHV⟩ :=
    ((test_covered_eventually (T_base + T_star)).and
      ((eventually_ge_atTop S).and (eventually_ge_atTop H))).exists
  -- 12. Apply `NeutralSubstitution.balance`!
  refine balance n_wt hn_wt hSH hSV hHV
    (c := P.C.cost (T_base + T_star))
    (w := fun v => (P.W v κ).cost (T_base + T_star))
    (wf := fun v => (P.W v κ).cost (T_base + Y.tapsFlag (F v) (w v)))
    (w0 := fun v => (P.W v κ).cost (T_base + Y.taps0))
    (r := plan.scale)
    hε hp_one ?_ ?_ ?_ ?_ (fun v => (plan.range v).1) ?_ ?_
  · -- Gap bound: `(C(T^0) - C(T^*)) * log p ≤ ε`.
    rw [hT_star_eq]
    exact hR_gap hsp hp_gap D_band (fun h σ => hidx_cov (h, σ)) basis
  · -- Product formula + Mode-R fee `≤ ε` + discount comparison `C(T_mod) ≤ C(T^-_η)`.
    have hpf_raw := hPF_use win_f D_f top_f V_f V_cov hV_cov
      (fun q => ((le_max_right B_cool B_pf).trans (le_max_left ..)).trans (hD_lo q.1 q.2.1 q.2.2.1))
      (fun q => hD_ratio q.1 q.2.1 q.2.2.1)
      (fun q => ⟨q.1, rfl⟩)
      (fun q emb a => hKy_bd q.2.2.2.2 q.1 q.2.1 (basis q.1 q.2.1 q.2.2.1 q.2.2.2.1) 0 le_rfl
        ((D_f q).lo * (-Δ q.1 + η)) (hbasis_arch q.1 q.2.1 q.2.2.1 q.2.2.2.1) emb a)
    -- Mode-R fee bound `≤ ε`.
    have hfee_le : ∑ q : IdxW, C_R * (win_f q).cut.I.mass / (D_f q).lo ≤ ε := by
      have h1 : ∑ q : IdxW, C_R * (win_f q).cut.I.mass / (D_f q).lo ≤
          ∑ q : IdxW, C_R * (win_f q).cut.I.mass / B_lo := by
        refine Finset.sum_le_sum fun q _ =>
          div_le_div_of_nonneg_left (mul_nonneg hCR_nn (win_f q).cut.I.mass_pos.le) hB_lo_pos
            (hD_lo q.1 q.2.1 q.2.2.1)
      have h2 : ∑ q : IdxW, C_R * (win_f q).cut.I.mass / B_lo = M_fee / B_lo := by
        rw [← Finset.sum_div]
        congr 1
        unfold M_fee IdxW
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp only [Fintype.sum_prod_type, win_f, FilteredSignals.rowWin]
      have h3 : M_fee / B_lo ≤ ε := by
        rw [div_le_iff₀ hB_lo_pos]
        have hB_ge : M_fee / ε ≤ B_lo :=
          (le_add_of_nonneg_right zero_le_one).trans ((le_max_right ..).trans (le_max_right ..))
        have hmul := mul_le_mul_of_nonneg_left hB_ge hε.le
        rw [mul_div_cancel₀ _ hε.ne'] at hmul
        linarith
      exact (h1.trans_eq h2).trans h3
    -- Discount bound: `C(T_base + T_mod) ≤ C(T_base + Y.tapsShift (fun h => Δ h - 3 * η))`.
    have hdisc_le : P.C.cost (T_base + T_mod) ≤
        P.C.cost (T_base + Y.tapsShift (fun h => Δ h - 3 * η)) := by
      refine P.C_transfer.cost_le fun L => ?_
      rw [Test.read_add, Test.read_add]
      refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
      have htaps_s : ∀ (j : J) (h : Fin B) (l : Fin (r h)),
          W.HasTapMod (Y.cut j) (Y.d j + Y.t h - (Δ h - 3 * η)) 0 (Y.signal x j h l) := by
        simp only [FilteredSignals.tapsShift, Test.read_sum, World.sees_finset_sup, Test.read_tap,
          Tap.sees_read, hx.assigns, true_and, Finset.mem_univ, forall_true_left] at hx
        exact fun j h l => hx j h l
      simp only [T_mod, Test.read_sum, World.sees_finset_sup, Test.read_win, Win.sees_read,
        hx.assigns, true_and, Finset.mem_univ, forall_true_left]
      intro q
      -- Show `max (V_f q / D_lo) (V_f q / D_hi) ≤ -Δ q.1 + 3 * η`.
      have hshift_le : max (V_f q / (D_f q).lo) (V_f q / (D_f q).hi) ≤ -(Δ q.1 - 3 * η) := by
        have hs_pos : 0 < (D_f q).lo := (D_f q).pos
        have hhi_pos : 0 < (D_f q).hi := (D_f q).hi_pos
        have hKy_s : K_y / (D_f q).lo ≤ η := by
          rw [div_le_iff₀ hs_pos]
          have hB_ge : K_y / η ≤ (D_f q).lo :=
            ((le_max_right 1 (K_y / η)).trans ((le_max_left ..).trans (le_max_right ..))).trans
              (hD_lo q.1 q.2.1 q.2.2.1)
          have hmul := mul_le_mul_of_nonneg_left hB_ge hη.le
          rw [mul_div_cancel₀ _ hη.ne'] at hmul
          linarith
        have hKy_hi : K_y / (D_f q).hi ≤ η :=
          (div_le_div_of_nonneg_left hKy_nn hs_pos (D_f q).lt.le).trans hKy_s
        have h1 : V_f q / (D_f q).lo ≤ -(Δ q.1 - 3 * η) := by
          dsimp only [V_f]
          rw [add_div, mul_div_cancel_left₀ _ hs_pos.ne']
          linarith
        have h2 : V_f q / (D_f q).hi ≤ -(Δ q.1 - 3 * η) := by
          dsimp only [V_f]
          have hrat : (D_f q).lo / (D_f q).hi = Real.exp (-δ) := hD_ratio q.1 q.2.1 q.2.2.1
          rw [add_div, mul_div_right_comm, hrat]
          have hexp_le1 : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ_pos.le)
          have hstep := hstep_eta q.1
          have hη_exp : Real.exp (-δ) * η ≤ η := mul_le_of_le_one_left hη.le hexp_le1
          linarith
        exact max_le h1 h2
      have hy_q : ∀ l : Fin (r q.1),
          W.HasTapMod (Y.cut q.2.2.2.2)
            (top_f q + max (V_f q / (D_f q).lo) (V_f q / (D_f q).hi)) 0
            (Y.signal x q.2.2.2.2 q.1 l) := fun l =>
        (htaps_s q.2.2.2.2 q.1 l).mono (by dsimp only [top_f]; linarith)
      exact RealizesRankRow.of_taps q.2.1 hy_q (.inl rfl)
    linarith
  · -- Local comparison at `v ∈ S`: `(P.W v κ).cost (T_base + T_star) ≤ (P.W v κ).cost (T_base + T^v)`.
    intro v hv
    refine (P.W_transfer v hk).cost_le fun L => ?_
    rw [Test.read_add, Test.read_add]
    refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
    have hfl : ∀ (j : J) (h : Fin B) (k : Fin (r h)),
        W.HasTapMod (Y.cut j) (Y.d j + Y.t h + w v h k) 0
          (fun n ω => ∑ l : Fin (r h), F v h k l * Y.signal x j h l n ω) := by
      simp only [FilteredSignals.tapsFlag, Test.read_sum, World.sees_finset_sup, Test.read_tap,
        Tap.sees_read, hx.assigns, true_and, Finset.mem_univ, forall_true_left] at hx
      exact fun j h k => hx j h k
    simp only [T_star, Test.read_sum, World.sees_finset_sup, Test.read_win, Win.sees_read,
      hx.assigns, true_and, Finset.mem_univ, forall_true_left]
    intro q
    exact RealizesRankRow.of_flag hk q.2.1 (hfl q.2.2.2.2 q.1)
      (hbasis_flag q.1 q.2.1 q.2.2.1 q.2.2.2.1 v hv)
  · -- Local comparison at `v ∈ H`: `(P.W v κ).cost (T_base + T_star) ≤ (P.W v κ).cost (T_base + T^0)`.
    intro v hv
    have hv_notS : v ∉ S := fun h => Finset.disjoint_left.mp hSH h hv
    have hv_notRes : ∀ (h : Fin B) (σ : Gal(E/ℚ)) (i : Fin m),
        v.resPrime ∉ partitionResPrimes part (D_band h σ i) := fun h σ i hmem =>
      (plan.hits v (h, σ) i hmem).1.2.2.1 hv
    refine (P.W_transfer v hk).cost_le fun L => ?_
    rw [Test.read_add, Test.read_add]
    refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
    have h0 : ∀ (j : J) (h : Fin B) (l : Fin (r h)),
        W.HasTapMod (Y.cut j) (Y.d j + Y.t h) 0 (Y.signal x j h l) := by
      simp only [FilteredSignals.taps0, Test.read_sum, World.sees_finset_sup, Test.read_tap,
        Tap.sees_read, hx.assigns, true_and, Finset.mem_univ, forall_true_left] at hx
      exact fun j h l => hx j h l
    simp only [T_star, Test.read_sum, World.sees_finset_sup, Test.read_win, Win.sees_read,
      hx.assigns, true_and, Finset.mem_univ, forall_true_left]
    intro q
    exact RealizesRankRow.of_taps q.2.1 (h0 q.2.2.2.2 q.1)
      (.inr (hbasis_int q.1 q.2.1 q.2.2.1 q.2.2.2.1 v hv_notS (hv_notRes q.1 q.2.1 q.2.2.1)))
  · -- Cooling cost bound: `∑_{v ∈ W} n_v r_v ≤ C_tot * log p`.
    intro W_set
    refine (plan.cost W_set).trans ?_
    have hmul : ((Fintype.card (Fin B × Gal(E/ℚ)) * m : ℕ) : ℝ) * C_cool ≤ C_tot * Real.log p.val := by
      dsimp only [C_tot]
      push_cast
      have h1 := mul_le_mul_of_nonneg_left hm_le (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin B × Gal(E/ℚ))))
      have h2 := mul_le_mul_of_nonneg_right h1 hC_cool_pos.le
      linarith
    exact hmul
  · -- Outside `S ∪ H`: recession + cooling (`spectral-main.tex` lines 12916–12930).
    intro v hvS _hvH
    have hr := plan.range v
    apply (P.recession_scale v hk hr.2 _).trans
    rw [← P.C_scale_nonneg hr.1]
    refine add_le_add ?_ le_rfl
    have hp_pure : ((T_base + Y.taps0).scale (plan.scale v)).Pure := by
      rw [Test.Pure, Test.all_scale, Test.all_add]
      exact ⟨hT, Y.taps0_only_taps.pure⟩
    apply le_trans _ (P.dom v hk hp_pure)
    refine (P.W_transfer v hk).cost_le fun L => Read.le_iff.mpr fun W x hx => ?_
    have hsplit_s := hx
    rw [map_add, Test.read_add, World.sees_sup] at hsplit_s
    obtain ⟨h₁, h₂⟩ := hsplit_s
    rw [map_add, Test.read_add]
    refine World.sees_sup.mpr ⟨h₁, ?_⟩
    have hy_sc : ∀ (j : J) (h : Fin B) (l : Fin (r h)),
        W.HasTapMod (Y.cut j) (plan.scale v * (Y.d j + Y.t h)) 0 (Y.signal x j h l) := by
      simp only [FilteredSignals.taps0, map_sum, Test.tap, Test.scale_run, Test.read_sum,
        World.sees_finset_sup, Test.read_run, Cmd.read, Tap.sees_read, hx.assigns, true_and,
        Finset.mem_univ, forall_true_left] at h₂
      exact fun j h l => h₂ j h l
    simp only [T_star, map_sum, Test.win, Test.scale_run, Test.read_sum, World.sees_finset_sup,
      Test.read_run, Cmd.read, Win.sees_read, hx.assigns, true_and, Finset.mem_univ,
      forall_true_left]
    intro q
    by_cases hres : v.resPrime ∈ partitionResPrimes part (D_f q)
    · obtain ⟨⟨hu, hsupp, -, hunit_v⟩, hsc_eq⟩ := plan.hits v (q.1, q.2.1) q.2.2.1 hres
      obtain ⟨p_i, hp_i⟩ := mem_partitionResPrimes.mp hres
      have hsc_pos : 0 < plan.scale v := hsc_eq ▸ coolingScale_pos hm_pos hu_min hδ_gap v.resPrime
      exact RealizesRankRow.of_resonantPole hk hu hu_min (hpart_lo p_i) hδ_gap
        (ht_nn q.2.2.2.2 q.1) hp_i hsc_eq q.2.1 (hy_sc q.2.2.2.2 q.1)
        (hq_le q.1 p_i ((frob v)⁻¹ * q.2.1))
        (fun k_idx => hunit_v q.1 p_i ((frob v)⁻¹ * q.2.1) q.2.1 k_idx)
        (fun k_idx hq1 => hsupp (plan.scale v) hsc_pos hr.2 L W x hx
          q.2.2.2.2 q.1 p_i ((frob v)⁻¹ * q.2.1) k_idx hq1)
        (hbasis_res q.1 q.2.1 q.2.2.1 q.2.2.2.1 v hvS p_i hp_i)
    · exact RealizesRankRow.of_taps q.2.1 (hy_sc q.2.2.2.2 q.1)
        (.inr (hbasis_int q.1 q.2.1 q.2.2.1 q.2.2.2.1 v hvS hres))

/-- **Proposition 8.8 (`spectral-main.tex` `prop:Dneutral`, eq. `eq:D-PF`):**
Neutral substitution for arbitrary-rank multi-block filtered rows under `ModeRPFBound`
(compatible with `eq:A-PF` and Theorem `thm:A`, arbitrary `archCost`, arbitrary `Δ_h ≥ 0`
including `Δ_h = 0` with nonzero weights, and arbitrary disjoint plain set `H`). -/
theorem prop_Dneutral [IsGalois ℚ E] [Profiles]
    (P : WindowPrice.System E)
    {X J ι : Type} [Finite X] [Nonempty X] [Fintype J] [Fintype ι]
    {A : Env X} {B : ℕ} {r : Fin B → ℕ}
    (Y : FilteredSignals E A J r) (T_base : Test E A) (hT : T_base.Pure)
    (part : SlotPartition ι) {u_min : ℝ} (hu_min : 0 < u_min)
    (hpart_lo : ∀ i : ι, u_min ≤ (part.piece i).lo)
    (S H : Finset (FinPlace E)) (hSH : Disjoint S H)
    (F : FinPlace E → ∀ h : Fin B, Matrix (Fin (r h)) (Fin (r h)) (𝓞 E))
    (w : FinPlace E → ∀ h : Fin B, Fin (r h) → ℝ)
    (Δ : Fin B → ℝ) (hΔ_nn : ∀ h, 0 ≤ Δ h)
    (ht_nn : ∀ j h, 0 ≤ Y.d j + Y.t h)
    (L_cnt : Fin B → ℕ)
    (lead : ∀ h : Fin B, ι → Gal(E/ℚ) → Fin (L_cnt h) → Fin (r h) → E)
    (q_lead : ∀ h : Fin B, ι → Gal(E/ℚ) → Fin (L_cnt h) → ℕ)
    {m_max : ℕ} (hm_pos : 1 ≤ m_max) (hq_le : ∀ h i g k, q_lead h i g k ≤ m_max)
    {κ : ℝ} (hk : 0 < κ) {δ_gap : ℝ} (hδ_gap : 0 < δ_gap)
    (hSplit : HasSplitPrimeShortInterval E)
    (hSupply : ∀ᶠ v in cofinite, FilteredJetSupply Y T_base part L_cnt lead q_lead hk δ_gap v)
    (hRows : HasShortRowBases r part S F w Δ L_cnt lead q_lead)
    {archCost : ℝ} (hPF : ModeRPFBound P hk T_base archCost) :
    ∑ v ∈ S, v.place.weight *
      (P.C.cost (T_base + Y.taps0) - (P.W v κ).cost (T_base + Y.tapsFlag (F v) (w v))) +
    ∑ v ∈ H, v.place.weight *
      (P.C.cost (T_base + Y.taps0) - (P.W v κ).cost (T_base + Y.taps0)) ≤
    P.C.cost (T_base + Y.tapsShift Δ) - P.C.cost (T_base + Y.taps0) + archCost := by
  -- Continuity in `η` via `P.C_transfer.continuous_cost` lets us pass `η ↓ 0` (`lines 12949–12952`).
  have hc : Continuous (fun η : ℝ => P.C.cost (T_base + Y.tapsShift (fun h => Δ h - 3 * η))) :=
    P.C_transfer.continuous_cost fun x y s _ =>
      (Test.Mix.refl T_base s).add (Test.Mix.sum fun _ _ => Test.Mix.sum fun _ _ =>
        Test.Mix.sum fun _ _ => .run (le_of_eq (by ring)))
  have hlim : Tendsto (fun η : ℝ =>
      P.C.cost (T_base + Y.tapsShift (fun h => Δ h - 3 * η)) -
        P.C.cost (T_base + Y.taps0) + archCost)
      (𝓝[>] (0 : ℝ))
      (𝓝 (P.C.cost (T_base + Y.tapsShift Δ) - P.C.cost (T_base + Y.taps0) + archCost)) := by
    have h0 := (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
    have hsub := (h0.sub_const (P.C.cost (T_base + Y.taps0))).add_const archCost
    simpa only [mul_zero, sub_zero] using hsub
  obtain ⟨C_R, hCR_nn, hPF_all⟩ := hPF
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact prop_Dneutral_fixed_eta P Y T_base hT part hu_min hpart_lo S H hSH F w Δ hΔ_nn ht_nn
    L_cnt lead q_lead hm_pos hq_le hk hδ_gap hSplit hSupply hRows hη
    (fun {_} _ {_} _ => ⟨C_R, hCR_nn, 0, fun win D h_top V_bd S_cov hcov _ _ _ hV =>
      hPF_all win D h_top V_bd S_cov hcov hV⟩)

/-- Exact Equation `eq:D-PF` of `spectral-main.tex` Proposition 8.8 (`H = ∅`). -/
theorem prop_Dneutral_eq_D_PF [IsGalois ℚ E] [Profiles]
    (P : WindowPrice.System E)
    {X J ι : Type} [Finite X] [Nonempty X] [Fintype J] [Fintype ι]
    {A : Env X} {B : ℕ} {r : Fin B → ℕ}
    (Y : FilteredSignals E A J r) (T_base : Test E A) (hT : T_base.Pure)
    (part : SlotPartition ι) {u_min : ℝ} (hu_min : 0 < u_min)
    (hpart_lo : ∀ i : ι, u_min ≤ (part.piece i).lo)
    (S : Finset (FinPlace E))
    (F : FinPlace E → ∀ h : Fin B, Matrix (Fin (r h)) (Fin (r h)) (𝓞 E))
    (w : FinPlace E → ∀ h : Fin B, Fin (r h) → ℝ)
    (Δ : Fin B → ℝ) (hΔ_nn : ∀ h, 0 ≤ Δ h)
    (ht_nn : ∀ j h, 0 ≤ Y.d j + Y.t h)
    (L_cnt : Fin B → ℕ)
    (lead : ∀ h : Fin B, ι → Gal(E/ℚ) → Fin (L_cnt h) → Fin (r h) → E)
    (q_lead : ∀ h : Fin B, ι → Gal(E/ℚ) → Fin (L_cnt h) → ℕ)
    {m_max : ℕ} (hm_pos : 1 ≤ m_max) (hq_le : ∀ h i g k, q_lead h i g k ≤ m_max)
    {κ : ℝ} (hk : 0 < κ) {δ_gap : ℝ} (hδ_gap : 0 < δ_gap)
    (hSplit : HasSplitPrimeShortInterval E)
    (hSupply : ∀ᶠ v in cofinite, FilteredJetSupply Y T_base part L_cnt lead q_lead hk δ_gap v)
    (hRows : HasShortRowBases r part S F w Δ L_cnt lead q_lead)
    {archCost : ℝ} (hPF : ModeRPFBound P hk T_base archCost) :
    ∑ v ∈ S, v.place.weight *
      (P.C.cost (T_base + Y.taps0) - (P.W v κ).cost (T_base + Y.tapsFlag (F v) (w v))) ≤
    P.C.cost (T_base + Y.tapsShift Δ) - P.C.cost (T_base + Y.taps0) + archCost := by
  simpa using prop_Dneutral P Y T_base hT part hu_min hpart_lo S ∅ (Finset.disjoint_empty_right S)
    F w Δ hΔ_nn ht_nn L_cnt lead q_lead hm_pos hq_le hk hδ_gap hSplit hSupply hRows hPF

/-- **Bare `WindowPrice.System E` neutral substitution (`prop:Dneutral` without `ModeRPFBound`):**
when every block has strictly positive target saving `0 < Δ h`, `WindowPrice.System.pf` alone
yields neutral substitution with `archCost = κ * T_base.fee`. -/
theorem prop_Dneutral_of_system [IsGalois ℚ E] [Profiles]
    (P : WindowPrice.System E)
    {X J ι : Type} [Finite X] [Nonempty X] [Fintype J] [Fintype ι]
    {A : Env X} {B : ℕ} {r : Fin B → ℕ}
    (Y : FilteredSignals E A J r) (T_base : Test E A) (hT : T_base.Pure)
    (part : SlotPartition ι) {u_min : ℝ} (hu_min : 0 < u_min)
    (hpart_lo : ∀ i : ι, u_min ≤ (part.piece i).lo)
    (S H : Finset (FinPlace E)) (hSH : Disjoint S H)
    (F : FinPlace E → ∀ h : Fin B, Matrix (Fin (r h)) (Fin (r h)) (𝓞 E))
    (w : FinPlace E → ∀ h : Fin B, Fin (r h) → ℝ)
    (Δ : Fin B → ℝ) (hΔ_pos : ∀ h, 0 < Δ h)
    (ht_nn : ∀ j h, 0 ≤ Y.d j + Y.t h)
    (L_cnt : Fin B → ℕ)
    (lead : ∀ h : Fin B, ι → Gal(E/ℚ) → Fin (L_cnt h) → Fin (r h) → E)
    (q_lead : ∀ h : Fin B, ι → Gal(E/ℚ) → Fin (L_cnt h) → ℕ)
    {m_max : ℕ} (hm_pos : 1 ≤ m_max) (hq_le : ∀ h i g k, q_lead h i g k ≤ m_max)
    {κ : ℝ} (hk : 0 < κ) {δ_gap : ℝ} (hδ_gap : 0 < δ_gap)
    (hSplit : HasSplitPrimeShortInterval E)
    (hSupply : ∀ᶠ v in cofinite, FilteredJetSupply Y T_base part L_cnt lead q_lead hk δ_gap v)
    (hRows : HasShortRowBases r part S F w Δ L_cnt lead q_lead) :
    ∑ v ∈ S, v.place.weight *
      (P.C.cost (T_base + Y.taps0) - (P.W v κ).cost (T_base + Y.tapsFlag (F v) (w v))) +
    ∑ v ∈ H, v.place.weight *
      (P.C.cost (T_base + Y.taps0) - (P.W v κ).cost (T_base + Y.taps0)) ≤
    P.C.cost (T_base + Y.tapsShift Δ) - P.C.cost (T_base + Y.taps0) + κ * T_base.fee := by
  have hc : Continuous (fun η : ℝ => P.C.cost (T_base + Y.tapsShift (fun h => Δ h - 3 * η))) :=
    P.C_transfer.continuous_cost fun x y s _ =>
      (Test.Mix.refl T_base s).add (Test.Mix.sum fun _ _ => Test.Mix.sum fun _ _ =>
        Test.Mix.sum fun _ _ => .run (le_of_eq (by ring)))
  have hlim : Tendsto (fun η : ℝ =>
      P.C.cost (T_base + Y.tapsShift (fun h => Δ h - 3 * η)) -
        P.C.cost (T_base + Y.taps0) + κ * T_base.fee)
      (𝓝[>] (0 : ℝ))
      (𝓝 (P.C.cost (T_base + Y.tapsShift Δ) - P.C.cost (T_base + Y.taps0) + κ * T_base.fee)) := by
    have h0 := (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
    have hsub := (h0.sub_const (P.C.cost (T_base + Y.taps0))).add_const (κ * T_base.fee)
    simpa only [mul_zero, sub_zero] using hsub
  let Δ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun o : Option (Fin B) => o.elim 1 Δ)
  have hΔ_min_pos : 0 < Δ_min := by
    rw [Finset.lt_inf'_iff]
    rintro (_ | h) _
    · exact zero_lt_one
    · exact hΔ_pos h
  have hΔ_min_le (h : Fin B) : Δ_min ≤ Δ h :=
    Finset.inf'_le (fun o : Option (Fin B) => o.elim 1 Δ) (Finset.mem_univ (some h))
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (half_pos hΔ_min_pos)] with η hη
  refine prop_Dneutral_fixed_eta P Y T_base hT part hu_min hpart_lo S H hSH F w Δ
    (fun h => (hΔ_pos h).le) ht_nn L_cnt lead q_lead hm_pos hq_le hk hδ_gap hSplit hSupply
    hRows hη.1 ?_
  intro δ _ K_y hKy_nn
  refine ⟨max (WindowPrice.psi (Real.exp (-δ)) + 2) 0, le_max_right ..,
    K_y / (Δ_min / 2), fun win D h_top V_bd S_cov hcov hB hrat hV_form hV_bd => ?_⟩
  have hV_nonpos : ∀ i, V_bd i ≤ 0 := by
    intro i
    obtain ⟨h, hVeq⟩ := hV_form i
    rw [hVeq]
    have hneg : -Δ h + η ≤ -(Δ_min / 2) := by linarith [hΔ_min_le h, hη.2]
    have hD_ge : K_y / (Δ_min / 2) ≤ (D i).lo := hB i
    have hmul : K_y ≤ (D i).lo * (Δ_min / 2) :=
      (div_le_iff₀ (half_pos hΔ_min_pos)).mp hD_ge
    have hprod : (D i).lo * (-Δ h + η) ≤ (D i).lo * (-(Δ_min / 2)) :=
      mul_le_mul_of_nonneg_left hneg (D i).pos.le
    linarith
  exact system_nonpos_pf P hk hT (Real.exp (-δ)) win D h_top V_bd S_cov hcov hrat hV_nonpos hV_bd

end FilteredNeutralSub

/-! ## Section 8 · Direct Bridge to `ShortRows.AdmissibleBlock` and `ChebotarevResult` -/

section AdmissibleBridge

variable {E : Type} [Field E] [NumberField E]

/-- Integral linear polynomial `u 0 + u 1 * X ∈ (𝓞 E)[X]`. -/
def linPolyInt (u : Fin 2 → 𝓞 E) : Polynomial (𝓞 E) :=
  Polynomial.C (u 0) + Polynomial.C (u 1) * Polynomial.X

/-- Integral symmetric-power monomial polynomial `(u 0 + u 1 X)^{N-k} (w 0 + w 1 X)^k`. -/
def symPolyInt (N : ℕ) (u w : Fin 2 → 𝓞 E) (k : Fin (N + 1)) : Polynomial (𝓞 E) :=
  (linPolyInt u) ^ (N - k.val) * (linPolyInt w) ^ k.val

/-- Integral symmetric-power flag matrix `Sym^N(A) ∈ Mat_{N+1}(𝓞 E)` for `A ∈ Mat_2(𝓞 E)`. -/
def symFlagMatrixInt (N : ℕ) (A : Fin 2 → Fin 2 → 𝓞 E) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) (𝓞 E) :=
  fun k j => (symPolyInt N (A 0) (A 1) k).coeff j.val

lemma gal_symMonomial (N : ℕ) (σ : Gal(E/ℚ)) (u w : Fin 2 → E) (k j : Fin (N + 1)) :
    σ (symMonomial N u w k j) = symMonomial N (galVec σ u) (galVec σ w) k j := by
  unfold symMonomial symPoly linPoly
  change σ.toRingHom (((Polynomial.C (u 0) + Polynomial.C (u 1) * Polynomial.X) ^ (N - k.val) *
    (Polynomial.C (w 0) + Polynomial.C (w 1) * Polynomial.X) ^ k.val).coeff j.val) = _
  rw [← Polynomial.coeff_map]
  congr 1
  simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C,
    Polynomial.map_X, galVec]

lemma gal_symFlagMatrixInt (N : ℕ) (σ : Gal(E/ℚ)) (A : Fin 2 → Fin 2 → 𝓞 E) (k j : Fin (N + 1)) :
    σ (symFlagMatrixInt N A k j : E) =
      symMonomial N (galVec σ (fun l => (A 0 l : E))) (galVec σ (fun l => (A 1 l : E))) k j := by
  have hcoe : (symFlagMatrixInt N A k j : E) =
      symMonomial N (fun l => (A 0 l : E)) (fun l => (A 1 l : E)) k j := by
    unfold symFlagMatrixInt symPolyInt linPolyInt symMonomial symPoly linPoly
    change (algebraMap (𝓞 E) E) (((Polynomial.C (A 0 0) + Polynomial.C (A 0 1) * Polynomial.X) ^
      (N - k.val) * (Polynomial.C (A 1 0) + Polynomial.C (A 1 1) * Polynomial.X) ^ k.val).coeff j.val) = _
    rw [← Polynomial.coeff_map]
    congr 1
    simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X]
  rw [hcoe]
  exact gal_symMonomial N σ _ _ k j

section AdmissibleBlockAPI

variable [IsGalois ℚ E] {ι : Type} [Fintype ι]

/-- Partition underlying an `AdmissibleBlock`. -/
def AdmissibleBlock.partition : AdmissibleBlock E ι → SlotPartition ι
  | .scalar D => D.partition
  | .sym _ D => D.partition

/-- Finite set of weighted flag places of an `AdmissibleBlock`. -/
def AdmissibleBlock.flagSupport : AdmissibleBlock E ι → Finset (FinPlace E)
  | .scalar _ => ∅
  | .sym _ D => D.S_flag

/-- Integral flag matrix `F_{vh} ∈ Mat_{r_h}(𝓞 E)` of an `AdmissibleBlock` at place `v`. -/
def AdmissibleBlock.flagMatrix :
    (blk : AdmissibleBlock E ι) → FinPlace E → Matrix (Fin blk.rank) (Fin blk.rank) (𝓞 E)
  | .scalar _, _ => 1
  | .sym N D, v => if v ∈ D.S_flag then symFlagMatrixInt N (D.flagBasis v) else 1

/-- Flag weights `w_{vhj}` of an `AdmissibleBlock` at place `v`. -/
def AdmissibleBlock.flagWeights :
    (blk : AdmissibleBlock E ι) → FinPlace E → Fin blk.rank → ℝ
  | .scalar _, _ => 0
  | .sym N D, v => if v ∈ D.S_flag then fun k => D.w_flag v * ((N : ℝ) / 2 - k.val) else 0

/-- Number of leading-restriction slots on an `AdmissibleBlock`. -/
def AdmissibleBlock.leadCount : AdmissibleBlock E ι → ℕ
  | .scalar _ => 1
  | .sym N _ => N + 1

/-- Leading restriction rows of an `AdmissibleBlock` at slot `(i, g)`. -/
def AdmissibleBlock.leadRows :
    (blk : AdmissibleBlock E ι) → ι → Gal(E/ℚ) → Fin blk.leadCount → Fin blk.rank → E
  | .scalar D, i, g, _ => fun _ => D.r_lead i g
  | .sym N D, i, g, k => symMonomial N (D.slotBasis i g 0) (D.slotBasis i g 1) k

/-- Leading restriction orders of an `AdmissibleBlock` at slot `(i, g)`. -/
def AdmissibleBlock.leadOrders :
    (blk : AdmissibleBlock E ι) → ι → Gal(E/ℚ) → Fin blk.leadCount → ℕ
  | .scalar D, i, g, _ => D.q i g
  | .sym N D, i, g, k => D.b i g + D.a i g * (N - k.val)

lemma AdmissibleBlock.delta_nonneg (blk : AdmissibleBlock E ι) : 0 ≤ blk.delta := by
  cases blk with
  | scalar D => exact D.delta_nonneg
  | sym N D =>
    dsimp only [AdmissibleBlock.delta, SymBlockData.delta]
    exact add_nonneg
      (div_nonneg (profileR_nonneg D.partition fun _ _ => Nat.cast_nonneg _)
        (Nat.cast_pos.mpr Module.finrank_pos).le)
      (mul_nonneg (Nat.cast_nonneg N) D.toRankTwoBlockData.delta'_nonneg)

private lemma admissibleBlock_single_step
    (hTheta : HasChebotarevTheta E)
    (part : SlotPartition ι)
    (blk : AdmissibleBlock E ι)
    (hpart : blk.partition = part)
    (hstab : blk.IsStable)
    (S : Finset (FinPlace E))
    (hS : blk.flagSupport ⊆ S)
    (σ : Gal(E/ℚ)) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > (0 : ℝ), ∀ {δ : ℝ} (hδ : 0 < δ), δ ≤ δ₀ →
      ∃ (N₀ G : ℕ), 0 < G ∧ ∀ n : ℕ, N₀ ≤ n →
        ∃ m : ℕ, n ≤ m ∧ m ≤ n + G ∧
          let D := logBand hδ ((m : ℝ) * δ)
          ∃ basis : Module.Basis (Fin blk.rank) E (Fin blk.rank → E),
            (∀ k (emb : E →+* ℂ) l, ‖emb (basis k l)‖ ≤ Real.exp (D.lo * (-blk.delta + η))) ∧
            (∀ k (v : FinPlace E), v ∈ S →
              FlagRowContains (blk.flagMatrix v) (blk.flagWeights v) σ D v (basis k)) ∧
            (∀ k (v : FinPlace E), v ∉ S → ∀ i : ι, v.resPrime ∈ pieceResPrimes (part.piece i) D →
              ResPoleContains v (fun idx l => σ (blk.leadRows i ((frob v)⁻¹ * σ) idx l))
                (blk.leadOrders i ((frob v)⁻¹ * σ)) (basis k)) ∧
            (∀ k (v : FinPlace E), v ∉ S → v.resPrime ∉ partitionResPrimes part D →
              ∀ l, v.abv (basis k l) ≤ 1) := by
  obtain ⟨δ₀, hδ₀_pos, hrows⟩ := AdmissibleBlock.lem_Drows hTheta blk hstab σ hη
  refine ⟨δ₀, hδ₀_pos, fun {δ} hδ_pos hδ_le => ?_⟩
  obtain ⟨N₀, G, hG_pos, hN₀⟩ := hrows hδ_pos hδ_le
  obtain ⟨B_avoid, hB_avoid⟩ := partitionResPrimes_eventually part
    (S.finite_toSet.eventually_cofinite_notMem)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hδ_pos)).eventually
      (eventually_ge_atTop B_avoid))
  refine ⟨max N₀ N₁, G, hG_pos, fun n hn => ?_⟩
  obtain ⟨m, hnm, hmnG, basis, hlat, _, harch⟩ := hN₀ n (le_trans (le_max_left ..) hn)
  have hD_lo : (logBand hδ_pos ((m : ℝ) * δ)).lo = (Real.exp δ) ^ m := by
    rw [logBand_lo, Real.exp_nat_mul]
  have hD_hi : (logBand hδ_pos ((m : ℝ) * δ)).hi = Real.exp δ * (Real.exp δ) ^ m := by
    rw [logBand_hi, Real.exp_nat_mul]
  have hD_ge : B_avoid ≤ (logBand hδ_pos ((m : ℝ) * δ)).lo := by
    rw [logBand_lo]
    exact hN₁ m ((le_max_right N₀ N₁).trans (hn.trans hnm))
  have hres_iff (v : FinPlace E) (i : ι) :
      v.resPrime ∈ pieceResPrimes (part.piece i) (logBand hδ_pos ((m : ℝ) * δ)) ↔
        v.resPrime ∈ resPrimes (part.piece i) ((Real.exp δ) ^ m) (Real.exp δ) := by
    rw [pieceResPrimes, hD_lo, hD_hi, mul_div_cancel_right₀ _ (pow_pos (Real.exp_pos δ) m).ne']
  cases blk with
  | scalar D =>
    dsimp only [AdmissibleBlock.partition] at hpart
    subst hpart
    refine ⟨m, hnm, hmnG, basis, ?_, ?_, ?_, ?_⟩
    · intro k emb l
      rw [hD_lo]; exact harch k emb l
    · intro k v hvS
      have hv_notRes : v.resPrime ∉ partitionResPrimes D.partition (logBand hδ_pos ((m : ℝ) * δ)) :=
        fun hmem => hB_avoid _ hD_ge v hmem hvS
      have hv_notPiece : ∀ i : ι, v.resPrime ∉ resPrimes (D.partition.piece i)
          ((Real.exp δ) ^ m) (Real.exp δ) := fun i hi =>
        hv_notRes (mem_partitionResPrimes.mpr ⟨i, (hres_iff v i).mpr hi⟩)
      have hint : ∀ l : Fin 1, v.abv (basis k l) ≤ 1 := by
        intro l; fin_cases l; exact (hlat k v).2 hv_notPiece
      exact FlagRowContains.of_integral hint
    · intro k v _ i hi
      exact ScalarResContains.toResPoleContains ((hlat k v).1 i ((hres_iff v i).mp hi))
    · intro k v _ hv_notRes l
      fin_cases l
      have hv_notPiece : ∀ i : ι, v.resPrime ∉ resPrimes (D.partition.piece i)
          ((Real.exp δ) ^ m) (Real.exp δ) := fun i hi =>
        hv_notRes (mem_partitionResPrimes.mpr ⟨i, (hres_iff v i).mpr hi⟩)
      exact (hlat k v).2 hv_notPiece
  | sym N D =>
    dsimp only [AdmissibleBlock.partition, AdmissibleBlock.flagSupport] at hpart hS
    subst hpart
    refine ⟨m, hnm, hmnG, basis, ?_, ?_, ?_, ?_⟩
    · intro k emb l
      rw [hD_lo]; exact harch k emb l
    · intro k v hvS
      change FlagRowContains
        (if v ∈ D.S_flag then symFlagMatrixInt N (D.flagBasis v) else 1)
        (if v ∈ D.S_flag then fun j : Fin (N + 1) => D.w_flag v * ((N : ℝ) / 2 - j.val) else 0)
        σ (logBand hδ_pos ((m : ℝ) * δ)) v (basis k)
      by_cases hvF : v ∈ D.S_flag
      · rw [ite_eq_left hvF, ite_eq_left hvF]
        obtain ⟨c, hc, hceq⟩ := (hlat k v).1 hvF
        refine ⟨c, fun j => ?_, ?_⟩
        · rw [hD_lo, hD_hi]
          simpa only [mul_assoc] using hc j
        · rw [hceq]
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          ext l
          exact (gal_symFlagMatrixInt N σ (D.flagBasis v) j l).symm
      · rw [ite_eq_right hvF, ite_eq_right hvF]
        have hv_notRes : v.resPrime ∉ partitionResPrimes D.partition (logBand hδ_pos ((m : ℝ) * δ)) :=
          fun hmem => hB_avoid _ hD_ge v hmem hvS
        have hv_notPiece : ∀ i : ι, v.resPrime ∉ resPrimes (D.partition.piece i)
            ((Real.exp δ) ^ m) (Real.exp δ) := fun i hi =>
          hv_notRes (mem_partitionResPrimes.mpr ⟨i, (hres_iff v i).mpr hi⟩)
        exact FlagRowContains.of_integral ((hlat k v).2.2 hvF hv_notPiece)
    · intro k v hvS i hi
      have hv_notF : v ∉ D.S_flag := fun hmem => hvS (hS hmem)
      have hconv := SymResContains.toResPoleContains ((hlat k v).2.1 hv_notF i ((hres_iff v i).mp hi))
      change ResPoleContains v
        (fun (idx : Fin (N + 1)) (l : Fin (N + 1)) =>
          σ (symMonomial N (D.slotBasis i ((frob v)⁻¹ * σ) 0)
            (D.slotBasis i ((frob v)⁻¹ * σ) 1) idx l))
        (fun idx : Fin (N + 1) => D.b i ((frob v)⁻¹ * σ) + D.a i ((frob v)⁻¹ * σ) * (N - idx.val))
        (basis k)
      have heq_lead : (fun (idx : Fin (N + 1)) (l : Fin (N + 1)) =>
          σ (symMonomial N (D.slotBasis i ((frob v)⁻¹ * σ) 0)
            (D.slotBasis i ((frob v)⁻¹ * σ) 1) idx l)) =
          (fun idx => symMonomial N
            (galVec σ (D.slotBasis i ((frob v)⁻¹ * σ) 0))
            (galVec σ (D.slotBasis i ((frob v)⁻¹ * σ) 1)) idx) := by
        ext idx l
        exact gal_symMonomial N σ _ _ idx l
      rw [heq_lead]
      exact hconv
    · intro k v hvS hv_notRes
      have hv_notF : v ∉ D.S_flag := fun hmem => hvS (hS hmem)
      have hv_notPiece : ∀ i : ι, v.resPrime ∉ resPrimes (D.partition.piece i)
          ((Real.exp δ) ^ m) (Real.exp δ) := fun i hi =>
        hv_notRes (mem_partitionResPrimes.mpr ⟨i, (hres_iff v i).mpr hi⟩)
      exact (hlat k v).2.2 hv_notF hv_notPiece

/-- Directly convert `AdmissibleBlock.lem_Drows` (`ShortRows.lean`) + `ChebotarevResult`
(`Chebotarev.lean`) into `HasShortRowBases` for any finite list of stable admissible blocks
sharing a `SlotPartition`. -/
theorem admissibleBlocks_hasShortRowBases
    (hCheb : ChebotarevResult E)
    {B : ℕ} (part : SlotPartition ι)
    (blocks : Fin B → AdmissibleBlock E ι)
    (hpart : ∀ h, (blocks h).partition = part)
    (hstab : ∀ h, (blocks h).IsStable)
    (S : Finset (FinPlace E))
    (hS : ∀ h, (blocks h).flagSupport ⊆ S) :
    HasShortRowBases (fun h => (blocks h).rank) part S
      (fun v h => (blocks h).flagMatrix v)
      (fun v h => (blocks h).flagWeights v)
      (fun h => (blocks h).delta)
      (fun h => (blocks h).leadCount)
      (fun h => (blocks h).leadRows)
      (fun h => (blocks h).leadOrders) :=
  fun h σ _ hη =>
    admissibleBlock_single_step hCheb.toHasChebotarevTheta part (blocks h) (hpart h) (hstab h)
      S (hS h) σ hη

/-- **One-shot `prop:Dneutral` (`eq:D-PF`) directly for `ShortRows.AdmissibleBlock`s and
`Chebotarev.ChebotarevResult`:** combines `ChebotarevResult`, `AdmissibleBlock.lem_Drows`,
`FilteredJetSupply`, and `ModeRPFBound` into the exact inequality of Proposition 8.8. -/
theorem prop_Dneutral_admissible [Profiles]
    (hCheb : ChebotarevResult E)
    (P : WindowPrice.System E)
    {X J : Type} [Finite X] [Nonempty X] [Fintype J]
    {A : Env X} {B : ℕ}
    (part : SlotPartition ι) {u_min : ℝ} (hu_min : 0 < u_min)
    (hpart_lo : ∀ i : ι, u_min ≤ (part.piece i).lo)
    (blocks : Fin B → AdmissibleBlock E ι)
    (hpart : ∀ h, (blocks h).partition = part)
    (hstab : ∀ h, (blocks h).IsStable)
    (Y : FilteredSignals E A J (fun h => (blocks h).rank))
    (T_base : Test E A) (hT : T_base.Pure)
    (S : Finset (FinPlace E)) (hS : ∀ h, (blocks h).flagSupport ⊆ S)
    (ht_nn : ∀ j h, 0 ≤ Y.d j + Y.t h)
    {κ : ℝ} (hk : 0 < κ) {δ_gap : ℝ} (hδ_gap : 0 < δ_gap)
    (hSupply : ∀ᶠ v in cofinite, FilteredJetSupply Y T_base part
      (fun h => (blocks h).leadCount)
      (fun h => (blocks h).leadRows)
      (fun h => (blocks h).leadOrders) hk δ_gap v)
    {archCost : ℝ} (hPF : ModeRPFBound P hk T_base archCost) :
    ∑ v ∈ S, v.place.weight *
      (P.C.cost (T_base + Y.taps0) -
        (P.W v κ).cost (T_base + Y.tapsFlag (fun h => (blocks h).flagMatrix v)
          (fun h => (blocks h).flagWeights v))) ≤
    P.C.cost (T_base + Y.tapsShift (fun h => (blocks h).delta)) -
      P.C.cost (T_base + Y.taps0) + archCost := by
  let m_max : ℕ := max 1 (Finset.univ.sup fun q : (h : Fin B) × ι × Gal(E/ℚ) × Fin (blocks h).leadCount =>
    (blocks q.1).leadOrders q.2.1 q.2.2.1 q.2.2.2)
  have hm_pos : 1 ≤ m_max := le_max_left 1 _
  have hq_le : ∀ h i g k, (blocks h).leadOrders i g k ≤ m_max := fun h i g k =>
    (Finset.le_sup (f := fun q : (h : Fin B) × ι × Gal(E/ℚ) × Fin (blocks h).leadCount =>
      (blocks q.1).leadOrders q.2.1 q.2.2.1 q.2.2.2)
      (Finset.mem_univ ⟨h, i, g, k⟩)).trans (le_max_right 1 _)
  exact prop_Dneutral_eq_D_PF P Y T_base hT part hu_min hpart_lo S
    (fun v h => (blocks h).flagMatrix v)
    (fun v h => (blocks h).flagWeights v)
    (fun h => (blocks h).delta)
    (fun h => (blocks h).delta_nonneg)
    ht_nn
    (fun h => (blocks h).leadCount)
    (fun h => (blocks h).leadRows)
    (fun h => (blocks h).leadOrders)
    hm_pos hq_le hk hδ_gap
    hCheb.toSplitPrimeShortInterval
    hSupply
    (admissibleBlocks_hasShortRowBases hCheb part blocks hpart hstab S hS)
    hPF

end AdmissibleBlockAPI

end AdmissibleBridge

end TwoBand.Volume



