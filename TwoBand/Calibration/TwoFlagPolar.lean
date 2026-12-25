import TwoBand.Calibration.TensorSelection
import TwoBand.Calibration.Unimodular
import TwoBand.Volume.Chebotarev

/-!
# Theorem C · Calibration of Packet Systems (`spectral-main.tex` §§7.1, 7.6)

Assembles the full calibration theorem (`thm:C`) on `OAI.NumberTheory.Beal.WindowPrice.System K`
from the compiled modules `TreeShadow`, `CalibratedPacket`, `FullCalibration`, `TensorSweep`,
`TensorSelection`, `SweepPolar`, `Unimodular`, and `TwoBand.Volume.Chebotarev`:

1. **Section 1 (`chebotarev_split_primes_dyadic`, `split_primes_ideal_factorization`)**:
   extracts arbitrarily many distinct completely split unramified rational primes `Q_j ∈ [Q, 2Q]`
   outside any finite excluded set from `ChebotarevResult K`, and proves the exact squarefree ideal
   factorization `⨅ v | Q_j, I_v = Ideal.span {∏ j, Q_j}` into `e * m` pairwise coprime maximal
   ideals of residue characteristic `Q_j`.
2. **Section 2 (`lem_C6_reverse`)**:
   constructs the integral reverse rows `ℋ = R M 𝒟 + U Y₀` (`R` lower-triangular with `R_{jj} = Q_j`),
   their bounded unimodular completion (`Unimodular.reverse_ranks_and_completion` + `reverseBorder_bounded`),
   both residue rank conditions (`eq:C6-ranks`), and the uniform Gram-Schmidt log-residual approximation
   `|γ_j(ℋ_rev, S ⊕ 1) - (γ_j(M, S) + e log Q_j)| ≤ o(1)` (`eq:C6-reverse-gamma`).
3. **Section 3 (Algebraic & Convex Preliminaries for §7.6 & §7.1)**:
   finiteness of bounded unimodular matrices over `𝓞 K`, barycentric simplex concavity,
   decreasing-depth last-pivot echelonization on `𝒰 = (y, Z, Y₀)`, left-kernel pivot uniqueness
   for lower-triangular `R mod I_v`, right-triangular pivot invariance, and the exact pure-test
   (`thm:C(3)`) and mixed-test (`thm:C(4)`) pivot/Gram-Schmidt identities.
4. **Section 4 (`polarize_two_flags_lab`, `prop_C6_bases`)**:
   two-flag polarization (`lem:C6-depths` + midpoint interpolation + decoupling on `x` vs `𝒰` +
   candidate averaging + single sweep of depth `H / (2 G²)` via `lem_C5_sweep_positive` +
   `κ ↓ 0` thermal return + candidate selection & simplex concavity).
5. **Section 5 (`CalibratedSystem`, `thm_C`, `thm_C_E0`, `thm_C_cyclotomic`)**:
   derives `HasPacketComparison K` unconditionally from `ChebotarevResult K` via
   `packet_comparison (raw_windows_of_chebotarev hCheb)`, assembling the single calibrated packet
   system satisfying all five assertions `(1)`–`(5)` of Theorem `thm:C`, with direct unconditional
   specializations to `E0 a` and every cyclotomic join `K = K₀(ζ_M)` (`EM k M = E0 k (ζ_M)`).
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

/-! ## Section 1 · Dyadic Completely Split Primes & Ideal Factorization (`§7.6`) -/

section SplitPrimes

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- **Dyadic distinct completely split unramified primes (`chebotarev_split_primes_dyadic`)**:
from `hCheb : ChebotarevResult K`, for any count `m : ℕ` and any finite excluded set
`S : Finset ℕ`, for all sufficiently large `Q : ℝ` there exist `m` pairwise distinct (in fact
strictly increasing) completely split unramified primes `Q_pr j ∈ (Q, 2Q]` outside `S`. -/
theorem chebotarev_split_primes_dyadic (hCheb : ChebotarevResult K) (m : ℕ) (S : Finset ℕ) :
    ∀ᶠ Q : ℝ in atTop,
      ∃ Q_pr : Fin m → Nat.Primes,
        Function.Injective Q_pr ∧
        (∀ j, (Q_pr j).val ∉ S) ∧
        (∀ j, Q < ((Q_pr j).val : ℝ) ∧ ((Q_pr j).val : ℝ) ≤ 2 * Q) ∧
        (∀ j, IsSplitUnramified K (Q_pr j)) := by
  obtain ⟨c', hc', hsplit⟩ := hCheb.split_prime_exists
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hsplit
  -- `exp (-c' * √(log Q)) → 0` as `Q → ∞`, so `(1 + exp (-c' * √(log Q)))^m → 1 < 2`.
  have hlim_exp : Tendsto (fun Q : ℝ => Real.exp (-c' * Real.sqrt (Real.log Q))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun Q : ℝ => Real.sqrt (Real.log Q)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
    have h2 : Tendsto (fun Q : ℝ => -c' * Real.sqrt (Real.log Q)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc') h1
    exact Real.tendsto_exp_atBot.comp h2
  have hlim_pow : Tendsto (fun Q : ℝ => (1 + Real.exp (-c' * Real.sqrt (Real.log Q))) ^ m)
      atTop (𝓝 ((1 + 0) ^ m)) :=
    ((tendsto_const_nhds.add hlim_exp).pow m)
  rw [add_zero, one_pow] at hlim_pow
  have hpow_le : ∀ᶠ Q : ℝ in atTop, (1 + Real.exp (-c' * Real.sqrt (Real.log Q))) ^ m ≤ 2 :=
    (hlim_pow.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun _ h => h.le
  let S_max : ℝ := (S.sup id : ℕ)
  filter_upwards [eventually_ge_atTop (max 2 (max X₀ (S_max + 1))), hpow_le] with Q hQ hpow
  have hQ_ge2 : 2 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_pos : 0 < Q := by linarith
  have hQ_X₀ : X₀ ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
  have hQ_S : S_max < Q := by
    have h1 : S_max + 1 ≤ Q := ((le_max_right _ _).trans (le_max_right _ _)).trans hQ
    linarith
  let δ : ℝ := Real.exp (-c' * Real.sqrt (Real.log Q))
  have hδ_pos : 0 < δ := Real.exp_pos _
  have h1δ_ge1 : 1 ≤ 1 + δ := by linarith
  have hex_step : ∀ j : Fin m,
      ∃ p : Nat.Primes,
        Q * (1 + δ) ^ j.val < (p.val : ℝ) ∧
        (p.val : ℝ) ≤ Q * (1 + δ) ^ (j.val + 1) ∧
        IsSplitUnramified K p := by
    intro j
    let x_j : ℝ := Q * (1 + δ) ^ j.val
    have hx_ge_Q : Q ≤ x_j := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ h1δ_ge1) hQ_pos.le
    obtain ⟨p, hlo, hhi, hsp⟩ := hX₀ x_j (hQ_X₀.trans hx_ge_Q)
    refine ⟨p, hlo, ?_, hsp⟩
    have hlog_mono : Real.log Q ≤ Real.log x_j := Real.log_le_log hQ_pos hx_ge_Q
    have hδ_anti : Real.exp (-c' * Real.sqrt (Real.log x_j)) ≤ δ :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hlog_mono) (neg_nonpos.mpr hc'.le))
    have hx_pos : 0 < x_j := hQ_pos.trans_le hx_ge_Q
    calc (p.val : ℝ)
        ≤ x_j * (1 + Real.exp (-c' * Real.sqrt (Real.log x_j))) := hhi
      _ ≤ x_j * (1 + δ) := mul_le_mul_of_nonneg_left (by linarith) hx_pos.le
      _ = Q * (1 + δ) ^ (j.val + 1) := by rw [pow_succ]; ring
  choose Q_pr hlo hhi hsp using hex_step
  have hmono : StrictMono (fun j : Fin m => ((Q_pr j).val : ℝ)) := by
    intro i j hij
    have hpow_le' : (1 + δ) ^ (i.val + 1) ≤ (1 + δ) ^ j.val :=
      pow_le_pow_right₀ h1δ_ge1 hij
    calc ((Q_pr i).val : ℝ)
        ≤ Q * (1 + δ) ^ (i.val + 1) := hhi i
      _ ≤ Q * (1 + δ) ^ j.val := mul_le_mul_of_nonneg_left hpow_le' hQ_pos.le
      _ < ((Q_pr j).val : ℝ) := hlo j
  refine ⟨Q_pr, fun i j heq => hmono.injective (by rw [heq]), ?_, ?_, hsp⟩
  · intro j hmem
    have hle_S : ((Q_pr j).val : ℝ) ≤ S_max :=
      Nat.cast_le.mpr (Finset.le_sup (f := id) hmem)
    have hgt_Q : Q < ((Q_pr j).val : ℝ) := by
      calc Q = Q * 1 := (mul_one Q).symm
        _ ≤ Q * (1 + δ) ^ j.val := mul_le_mul_of_nonneg_left (one_le_pow₀ h1δ_ge1) hQ_pos.le
        _ < ((Q_pr j).val : ℝ) := hlo j
    linarith
  · intro j
    constructor
    · calc Q = Q * 1 := (mul_one Q).symm
        _ ≤ Q * (1 + δ) ^ j.val := mul_le_mul_of_nonneg_left (one_le_pow₀ h1δ_ge1) hQ_pos.le
        _ < ((Q_pr j).val : ℝ) := hlo j
    · calc ((Q_pr j).val : ℝ)
          ≤ Q * (1 + δ) ^ (j.val + 1) := hhi j
        _ ≤ Q * (1 + δ) ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1δ_ge1 j.isLt) hQ_pos.le
        _ ≤ Q * 2 := mul_le_mul_of_nonneg_left hpow hQ_pos.le
        _ = 2 * Q := mul_comm Q 2

lemma split_unramified_e_f {p : Nat.Primes} (hsp : IsSplitUnramified K p)
    {v : FinPlace K} (hv : v ∈ pPlaces K p.val) :
    v.e = 1 ∧ v.f = 1 := by
  have he : v.e = 1 := by
    have h1 := (hsp v hv).1
    have hn : ¬ (v.resPrime.val : ℤ) ∣ NumberField.discr K := by
      rw [← v.intCast_mem, ← v.abv_eq_one_iff]
      simpa using h1
    have hprime := Nat.prime_iff_prime_int.mp v.resPrime.property
    have : Algebra.IsUnramifiedAt ℤ v.asIdeal :=
      (NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) hprime).mp hn v.asIdeal v.isPrime
        (by simpa using v.resPrime_mem)
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt (R := ℤ) (p := v.asIdeal)
  have hf : v.f = 1 := by
    have h2 := (hsp v hv).2
    let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field _
    have hn : Nat.card (𝓞 K ⧸ v.asIdeal) = v.resPrime.val ^ v.f := v.absNorm_eq
    have : Finite (𝓞 K ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero
      (hn.trans_ne (pow_ne_zero _ v.resPrime.property.ne_zero))
    let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
    have hr (a : 𝓞 K ⧸ v.asIdeal) : a ^ v.resPrime.val = a := by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← map_pow, eq_comm, Ideal.Quotient.eq, ← v.abv_lt_one_iff]
      have hx := frob_spec v x
      rw [h2, AlgEquiv.one_apply] at hx
      simpa using hx
    have hd : Fintype.card (𝓞 K ⧸ v.asIdeal) - 1 ∣ v.resPrime.val - 1 := by
      apply (FiniteField.forall_pow_eq_one_iff _ _).mp
      intro x
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      apply mul_right_cancel₀ x.ne_zero
      rw [← pow_succ, Nat.sub_add_cancel v.resPrime.property.pos, hr, one_mul]
    rw [← Nat.card_eq_fintype_card, hn] at hd
    have hp := v.resPrime.property.one_lt
    have ht := Nat.le_of_dvd (by omega) hd
    have hf_pos := v.f_pos
    refine le_antisymm ((Nat.pow_le_pow_iff_right hp).mp ?_) hf_pos
    rw [pow_one]; omega
  exact ⟨he, hf⟩

/-- Every completely split unramified prime `p` has exactly `[K : ℚ]` places above it in `K`. -/
theorem split_prime_card_pPlaces {p : Nat.Primes} (hsp : IsSplitUnramified K p) :
    (pPlaces K p.val).card = Module.finrank ℚ K := by
  have hsum := Place.sum_weight_base K (some p)
  have hfin_supp : (Function.support fun v : Place K => if v.base = some p then v.weight else 0).Finite :=
    (Place.finite_base K (some p)).subset fun v hv => by
      by_contra hne
      exact hv (ite_eq_right hne)
  have hsum_fin : (∑ v ∈ pPlaces K p.val, v.place.weight) = 1 := by
    rw [← hsum, finsum_eq_sum _ hfin_supp]
    refine Finset.sum_nbij (fun v : FinPlace K => Place.fin v) ?_ ?_ ?_ ?_
    · intro v hv
      rw [Set.Finite.mem_toFinset, Function.mem_support]
      have hbase : (Place.fin v).base = some p := by
        change some v.resPrime = some p
        exact congrArg some (Subtype.ext (mem_pPlaces.mp hv))
      rw [ite_eq_left hbase]
      exact (Place.fin v).weight_pos.ne'
    · intro _ _ _ _ h; exact Place.fin.inj h
    · intro u hu
      rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support] at hu
      cases u with
      | inf _ => simp at hu
      | fin v =>
        have hbase : (Place.fin v).base = some p := by
          by_contra hne; exact hu (ite_eq_right hne)
        have hv : v.resPrime = p := Option.some.inj hbase
        exact ⟨v, mem_pPlaces.mpr (congrArg Subtype.val hv), rfl⟩
    · intro v hv
      have hbase : (Place.fin v).base = some p :=
        congrArg some (Subtype.ext (mem_pPlaces.mp hv))
      rw [ite_eq_left hbase]
  have hw_eq : ∀ v ∈ pPlaces K p.val, v.place.weight = 1 / (Module.finrank ℚ K : ℝ) := by
    intro v hv
    obtain ⟨he, hf⟩ := split_unramified_e_f hsp hv
    change (v.deg : ℝ) / (Module.finrank ℚ K : ℝ) = _
    rw [FinPlace.deg, he, hf, mul_one, Nat.cast_one]
  have hsum_val : (∑ v ∈ pPlaces K p.val, v.place.weight) =
      ((pPlaces K p.val).card : ℝ) / (Module.finrank ℚ K : ℝ) := by
    rw [Finset.sum_congr rfl hw_eq, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [hsum_val] at hsum_fin
  have he_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hcard_r : ((pPlaces K p.val).card : ℝ) = (Module.finrank ℚ K : ℝ) := by
    rwa [div_eq_one_iff_eq he_ne] at hsum_fin
  exact_mod_cast hcard_r

/-- For an unramified rational prime `p`, `⨅ v ∈ pPlaces K p, v.asIdeal = Ideal.span {(p : 𝓞 K)}`. -/
lemma inf_asIdeal_pPlaces_eq_span {p : Nat.Primes} (hsp : IsSplitUnramified K p) :
    (⨅ v : {v : FinPlace K // v ∈ pPlaces K p.val}, v.1.asIdeal) = Ideal.span {(p.val : 𝓞 K)} := by
  refine Ideal.ext fun x => ?_
  rw [Ideal.mem_iInf, Ideal.mem_span_singleton]
  constructor
  · intro hx
    -- Show `z := (x : K) / (p.val : K)` is integral over `ℤ` via `FinPlace.isIntegral_iff`.
    have hp_ne : ((p.val : 𝓞 K) : K) ≠ 0 := by exact_mod_cast p.property.ne_zero
    have hint : IsIntegral ℤ ((x : K) / (p.val : K)) := by
      rw [FinPlace.isIntegral_iff]
      intro v
      rw [map_div₀]
      by_cases hv : v ∈ pPlaces K p.val
      · obtain ⟨he, _⟩ := split_unramified_e_f hsp hv
        have hres : v.resPrime.val = p.val := mem_pPlaces.mp hv
        have hstep : v.step = (p.val : ℝ) := by
          have hs := v.step_pow_e
          rw [he, pow_one, hres] at hs
          exact hs
        have hxm : x ∈ v.asIdeal ^ 1 := by rw [pow_one]; exact hx ⟨v, hv⟩
        have hxv : v.abv (x : K) ≤ (p.val : ℝ)⁻¹ := by
          have h1 := (v.mem_pow_iff x 1).mp hxm
          simpa only [hstep, Nat.cast_one, zpow_neg_one] using h1
        have hpv : v.abv (p.val : K) = (p.val : ℝ)⁻¹ := by
          rw [← hres]; exact v.abv_resPrime
        rw [hpv]
        exact div_le_one_of_le₀ hxv (by positivity)
      · have hne : v.resPrime.val ≠ p.val := fun h => hv (mem_pPlaces.mpr h)
        have hnotmem : (p.val : 𝓞 K) ∉ v.asIdeal := by
          rw [v.natCast_mem]
          intro hdvd
          exact hne ((Nat.prime_dvd_prime_iff_eq v.resPrime.property p.property).mp hdvd)
        have hpv : v.abv (p.val : K) = 1 := by
          change v.abv ((p.val : 𝓞 K) : K) = 1
          exact (v.abv_eq_one_iff (p.val : 𝓞 K)).mpr hnotmem
        rw [hpv, div_one]
        exact v.abv_le_one x
    refine ⟨⟨(x : K) / (p.val : K), hint⟩, ?_⟩
    apply Subtype.ext
    change (x : K) = (p.val : K) * ((x : K) / (p.val : K))
    rw [mul_div_cancel₀ _ (by exact_mod_cast p.property.ne_zero)]
  · rintro ⟨y, rfl⟩ ⟨v, hv⟩
    have hmem : (p.val : 𝓞 K) ∈ v.asIdeal := by
      rw [← mem_pPlaces.mp hv]; exact v.resPrime_mem
    exact Ideal.mul_mem_right y _ hmem

/-- **Complete ideal factorization for distinct completely split primes (`split_primes_ideal_factorization`)**:
packages all hypotheses required by `Unimodular.reverse_ranks_and_completion` for `m` distinct
completely split unramified primes `Q_pr : Fin m → Nat.Primes`! -/
theorem split_primes_ideal_factorization {m : ℕ} (Q_pr : Fin m → Nat.Primes)
    (hQ_inj : Function.Injective Q_pr) (hQ_split : ∀ j, IsSplitUnramified K (Q_pr j)) :
    let ι := Σ j : Fin m, {v : FinPlace K // v ∈ pPlaces K (Q_pr j).val}
    let I (u : ι) : Ideal (𝓞 K) := u.2.1.asIdeal
    (∀ u, (I u).IsMaximal) ∧
    (Pairwise fun u₁ u₂ : ι => IsCoprime (I u₁) (I u₂)) ∧
    (∀ u, CharP (𝓞 K ⧸ I u) (Q_pr u.1).val) ∧
    (Fintype.card ι = Module.finrank ℚ K * m) ∧
    ((⨅ u : ι, I u) = Ideal.span {∏ j : Fin m, ((Q_pr j).val : 𝓞 K)}) := by
  intro ι I
  have hmax : ∀ u : ι, (I u).IsMaximal := fun u => u.2.1.isMaximal
  have hne_ideal : ∀ u₁ u₂ : ι, u₁ ≠ u₂ → I u₁ ≠ I u₂ := by
    intro ⟨j₁, ⟨v₁, hv₁⟩⟩ ⟨j₂, ⟨v₂, hv₂⟩⟩ hne heq
    have hv_eq : v₁ = v₂ := IsDedekindDomain.HeightOneSpectrum.ext heq
    subst hv_eq
    have hj_eq : j₁ = j₂ := hQ_inj (Subtype.ext ((mem_pPlaces.mp hv₁).symm.trans (mem_pPlaces.mp hv₂)))
    subst hj_eq
    exact hne rfl
  have hcop : Pairwise fun u₁ u₂ : ι => IsCoprime (I u₁) (I u₂) := by
    intro u₁ u₂ hne
    exact Ideal.isCoprime_iff_sup_eq.mpr
      (Ideal.IsMaximal.coprime_of_ne (hmax u₁) (hmax u₂) (hne_ideal u₁ u₂ hne))
  have hchar : ∀ u : ι, CharP (𝓞 K ⧸ I u) (Q_pr u.1).val := by
    intro ⟨j, ⟨v, hv⟩⟩
    have _ : (I ⟨j, ⟨v, hv⟩⟩).IsMaximal := v.isMaximal
    let _ : Field (𝓞 K ⧸ I ⟨j, ⟨v, hv⟩⟩) := Ideal.Quotient.field _
    have hzero : ((Q_pr j).val : 𝓞 K ⧸ I ⟨j, ⟨v, hv⟩⟩) = 0 := by
      change Ideal.Quotient.mk v.asIdeal ((Q_pr j).val : 𝓞 K) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, ← mem_pPlaces.mp hv]
      exact v.resPrime_mem
    have hdvd : ringChar (𝓞 K ⧸ I ⟨j, ⟨v, hv⟩⟩) ∣ (Q_pr j).val := ringChar.dvd hzero
    rcases (Nat.dvd_prime (Q_pr j).property).mp hdvd with h1 | hp
    · exfalso
      have hcast1 : ((1 : ℕ) : 𝓞 K ⧸ I ⟨j, ⟨v, hv⟩⟩) = 0 := h1 ▸ ringChar.Nat.cast_ringChar
      simp only [Nat.cast_one] at hcast1
      exact one_ne_zero hcast1
    · have hcp := ringChar.charP (𝓞 K ⧸ I ⟨j, ⟨v, hv⟩⟩)
      rw [hp] at hcp
      exact hcp
  have hcard : Fintype.card ι = Module.finrank ℚ K * m := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_coe, split_prime_card_pPlaces (hQ_split _), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hinf : (⨅ u : ι, I u) = Ideal.span {∏ j : Fin m, ((Q_pr j).val : 𝓞 K)} := by
    dsimp only [I]
    rw [iInf_sigma]
    have hinner (j : Fin m) :
        (⨅ v : {v : FinPlace K // v ∈ pPlaces K (Q_pr j).val}, v.1.asIdeal) =
          Ideal.span {((Q_pr j).val : 𝓞 K)} :=
      inf_asIdeal_pPlaces_eq_span (hQ_split j)
    have hinf_j :
        (⨅ j : Fin m, ⨅ v : {v : FinPlace K // v ∈ pPlaces K (Q_pr j).val}, v.1.asIdeal) =
        ⨅ j : Fin m, Ideal.span {((Q_pr j).val : 𝓞 K)} :=
      iInf_congr hinner
    rw [hinf_j]
    -- Pairwise coprime principal ideals `(Q_j)` intersect to `(∏ Q_j)`.
    have hcop_j : Pairwise fun j₁ j₂ : Fin m =>
        IsCoprime (Ideal.span {((Q_pr j₁).val : 𝓞 K)}) (Ideal.span {((Q_pr j₂).val : 𝓞 K)}) := by
      intro j₁ j₂ hne
      have hnat : Nat.Coprime (Q_pr j₁).val (Q_pr j₂).val :=
        (Nat.coprime_primes (Q_pr j₁).property (Q_pr j₂).property).mpr
          (fun h => hne (hQ_inj (Subtype.ext h)))
      have hcop_el : IsCoprime ((Q_pr j₁).val : 𝓞 K) ((Q_pr j₂).val : 𝓞 K) := by
        have h1 : IsCoprime ((Q_pr j₁).val : ℤ) ((Q_pr j₂).val : ℤ) :=
          Int.isCoprime_iff_nat_coprime.mpr hnat
        simpa only [map_natCast] using h1.map (Int.castRingHom (𝓞 K))
      rw [Ideal.isCoprime_span_singleton_iff]
      exact hcop_el
    have hinf_eq_mul_of_cop : ∀ (A B : Ideal (𝓞 K)), IsCoprime A B → A ⊓ B = A * B := by
      intro A B hAB
      refine le_antisymm ?_ Ideal.mul_le_inf
      intro x ⟨hxA, hxB⟩
      have htop : A ⊔ B = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hAB
      have h1 : (1 : 𝓞 K) ∈ A ⊔ B := htop ▸ Submodule.mem_top
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
      have hEq : x = a * x + x * b := by
        calc x = (a + b) * x := by rw [hab, one_mul]
          _ = a * x + x * b := by ring
      rw [hEq]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul ha hxB) (Ideal.mul_mem_mul hxA hb)
    have hinf_finset : ∀ s : Finset (Fin m),
        s.inf (fun j => Ideal.span {((Q_pr j).val : 𝓞 K)}) =
          ∏ j ∈ s, Ideal.span {((Q_pr j).val : 𝓞 K)} := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.inf_empty, Finset.prod_empty, Ideal.one_eq_top]
      | @insert a s ha ih =>
        rw [Finset.inf_insert, Finset.prod_insert ha, ih]
        refine hinf_eq_mul_of_cop _ _ ?_
        exact IsCoprime.prod_right fun j hj => hcop_j (ne_of_mem_of_not_mem hj ha).symm
    have hinf_eq_prod :
        (⨅ j : Fin m, Ideal.span {((Q_pr j).val : 𝓞 K)}) =
          ∏ j : Fin m, Ideal.span {((Q_pr j).val : 𝓞 K)} := by
      rw [← Finset.inf_univ_eq_iInf]
      exact hinf_finset Finset.univ
    rw [hinf_eq_prod, Ideal.prod_span_singleton]
  exact ⟨hmax, hcop, hchar, hcard, hinf⟩

end SplitPrimes

/-! ## Section 2 · Integral Reverse Rows (`lem:C6-reverse`, `spectral-main.tex` L11261–11358) -/

section ReverseRows

variable {K : Type} [Field K] [NumberField K]

lemma norm_det_bound_C {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ)
    {B : ℝ} (h : ∀ i j, ‖M i j‖ ≤ B) :
    ‖M.det‖ ≤ Fintype.card (Equiv.Perm m) * B ^ Fintype.card m := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun σ _ => ?_
  have hsign : ‖((↑(Equiv.Perm.sign σ) : ℤ) : ℂ)‖ = 1 := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs,
      Equiv.Perm.sign_abs, Int.cast_one]
  rw [norm_mul, hsign, one_mul, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _)

/-- For any unit `u : 𝓞 K`, `∏ ρ : K →+* ℂ, ‖ρ (u : K)‖ = 1`. -/
lemma prod_norm_unit_eq_one {u : 𝓞 K} (hu : IsUnit u) :
    ∏ ρ : K →+* ℂ, ‖ρ (u : K)‖ = 1 := by
  have h1 : (Algebra.norm ℚ (u : K) : ℂ) = ∏ ρ : K →+* ℂ, ρ (u : K) := by
    have h := Algebra.norm_eq_prod_embeddings ℚ ℂ (u : K)
    let e : (K →+* ℂ) ≃ (K →ₐ[ℚ] ℂ) :=
      { toFun := RingHom.toRatAlgHom
        invFun := AlgHom.toRingHom
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc (Algebra.norm ℚ (u : K) : ℂ)
        = (algebraMap ℚ ℂ) (Algebra.norm ℚ (u : K)) := rfl
      _ = ∏ σ : K →ₐ[ℚ] ℂ, σ (u : K) := h
      _ = ∏ ρ : K →+* ℂ, ρ (u : K) := (Fintype.prod_equiv e _ _ fun _ => rfl).symm
  have h2 : (Algebra.norm ℤ u : ℚ) = Algebra.norm ℚ (u : K) := Algebra.coe_norm_int u
  have hunit_z : IsUnit (Algebra.norm ℤ u) := hu.map (Algebra.norm ℤ)
  have habs_z : |(Algebra.norm ℤ u : ℝ)| = 1 := by
    rcases Int.isUnit_iff.mp hunit_z with hpos | hneg
    · simp [hpos]
    · simp [hneg]
  calc ∏ ρ : K →+* ℂ, ‖ρ (u : K)‖
      = ‖∏ ρ : K →+* ℂ, ρ (u : K)‖ := (norm_prod _ _).symm
    _ = ‖(Algebra.norm ℚ (u : K) : ℂ)‖ := by rw [← h1]
    _ = ‖((Algebra.norm ℤ u : ℝ) : ℂ)‖ := by rw [← h2]; simp
    _ = |(Algebra.norm ℤ u : ℝ)| := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = 1 := habs_z

/-- Quantitative entry bound on `(M.map ρ)⁻¹` for unimodular `M ∈ GL_N(𝓞 K)` with entry bound `B_M ≥ 1`. -/
theorem inv_entry_bound_of_isUnit {N : ℕ} (M : Matrix (Fin N) (Fin N) (𝓞 K))
    (hM : IsUnit M) {B_M : ℝ} (hB_M : 1 ≤ B_M)
    (hM_bd : ∀ (ρ : K →+* ℂ) i j, ‖ρ (M i j : K)‖ ≤ B_M) (ρ₀ : K →+* ℂ) :
    let D_max : ℝ := (N.factorial : ℝ) * B_M ^ N
    let M_ρ : Matrix (Fin N) (Fin N) ℂ := M.map fun x => ρ₀ (x : K)
    IsUnit M_ρ.det ∧
    ‖M_ρ.det‖⁻¹ ≤ D_max ^ (Module.finrank ℚ K - 1) ∧
    (∀ i j, ‖M_ρ⁻¹ i j‖ ≤ D_max ^ (Module.finrank ℚ K)) := by
  intro D_max M_ρ
  have hdet_u : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hdet_map (ρ : K →+* ℂ) : (M.map fun x => ρ (x : K)).det = ρ (M.det : K) := by
    change ((ρ.comp (algebraMap (𝓞 K) K)).mapMatrix M).det = _
    rw [← RingHom.map_det]; rfl
  have hdet_ne (ρ : K →+* ℂ) : (M.map fun x => ρ (x : K)).det ≠ 0 := by
    rw [hdet_map ρ]
    exact map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective ρ)
      (mem_nonZeroDivisors_of_ne_zero (by
        intro h0
        have := hdet_u.ne_zero
        exact this (Subtype.ext h0)))
  have hD_ge1 : 1 ≤ D_max := by
    dsimp only [D_max]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos N) (one_le_pow₀ hB_M)
  have hdet_le (ρ : K →+* ℂ) : ‖(M.map fun x => ρ (x : K)).det‖ ≤ D_max := by
    simpa only [Fintype.card_perm, Fintype.card_fin] using
      norm_det_bound_C (M.map fun x => ρ (x : K)) (fun i j => hM_bd ρ i j)
  have hprod1 : ∏ ρ : K →+* ℂ, ‖(M.map fun x => ρ (x : K)).det‖ = 1 := by
    simp_rw [hdet_map]
    exact prod_norm_unit_eq_one hdet_u
  have hinv_det : ‖M_ρ.det‖⁻¹ ≤ D_max ^ (Module.finrank ℚ K - 1) := by
    have hsplit : 1 = ‖M_ρ.det‖ * ∏ ρ ∈ Finset.univ.erase ρ₀, ‖(M.map fun x => ρ (x : K)).det‖ := by
      dsimp only [M_ρ]
      rw [← hprod1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ρ₀)]
    have hother : ∏ ρ ∈ Finset.univ.erase ρ₀, ‖(M.map fun x => ρ (x : K)).det‖ ≤
        D_max ^ (Module.finrank ℚ K - 1) := by
      calc ∏ ρ ∈ Finset.univ.erase ρ₀, ‖(M.map fun x => ρ (x : K)).det‖
          ≤ ∏ _ρ ∈ Finset.univ.erase ρ₀, D_max :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun ρ _ => hdet_le ρ)
        _ = D_max ^ (Finset.univ.erase ρ₀).card := Finset.prod_const _
        _ = D_max ^ (Module.finrank ℚ K - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ ρ₀), Finset.card_univ, Embeddings.card]
    have hpos : 0 < ‖M_ρ.det‖ := norm_pos_iff.mpr (hdet_ne ρ₀)
    rw [inv_le_iff_one_le_mul₀' hpos]
    calc (1 : ℝ) = ‖M_ρ.det‖ * ∏ ρ ∈ Finset.univ.erase ρ₀, ‖(M.map fun x => ρ (x : K)).det‖ := hsplit
      _ ≤ ‖M_ρ.det‖ * D_max ^ (Module.finrank ℚ K - 1) :=
          mul_le_mul_of_nonneg_left hother hpos.le
  refine ⟨isUnit_iff_ne_zero.mpr (hdet_ne ρ₀), hinv_det, fun i j => ?_⟩
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', norm_mul, norm_inv]
  have hadj : ‖M_ρ.adjugate i j‖ ≤ D_max := by
    rw [Matrix.adjugate_apply]
    have hupd_bd : ∀ r c : Fin N, ‖M_ρ.updateRow j (Pi.single i 1) r c‖ ≤ B_M := by
      intro r c
      by_cases hr : r = j
      · subst hr
        simp only [Matrix.updateRow_self]
        by_cases hc : c = i
        · simp [hc, hB_M]
        · simp [hc, zero_le_one.trans hB_M]
      · simp only [Matrix.updateRow_ne hr]
        exact hM_bd ρ₀ r c
    simpa only [Fintype.card_perm, Fintype.card_fin] using
      norm_det_bound_C (M_ρ.updateRow j (Pi.single i 1)) hupd_bd
  have he_pos : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  calc ‖M_ρ.det‖⁻¹ * ‖M_ρ.adjugate i j‖
      ≤ D_max ^ (Module.finrank ℚ K - 1) * D_max :=
        mul_le_mul hinv_det hadj (norm_nonneg _) (pow_nonneg (zero_le_one.trans hD_ge1) _)
    _ = D_max ^ (Module.finrank ℚ K) := by
        rw [← pow_succ, Nat.sub_add_cancel he_pos]

/-- Gram-Schmidt residual representation `gsVec A S j = scaledRow A S j + ∑_{i < j} c i • scaledRow A S i`
with uniqueness of coefficients when `A` is invertible and `S > 0`. -/
lemma exists_unique_gsVec_coeffs {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.det ≠ 0)
    (S : Fin N → ℝ) (hS : ∀ l, 0 < S l) (j : Fin N) :
    ∃! c : {i : Fin N // i < j} → ℂ,
      gsVec A S j = scaledRow A S j + ∑ i : {i : Fin N // i < j}, c i • scaledRow A S i.1 := by
  have hind : LinearIndependent ℂ (fun i : Fin N => scaledRow A S i) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hrow : a ᵥ* A = 0 := by
      funext l
      have hl := congrFun (congrArg WithLp.ofLp ha) l
      simp only [WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, scaledRow] at hl
      have hfac : (∑ i : Fin N, a i * A i l) * (S l : ℂ) = 0 := by
        rw [Finset.sum_mul]
        convert hl using 1
        refine Finset.sum_congr rfl fun i _ => by ring
      have hSl : (S l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hS l).ne'
      exact (mul_eq_zero.mp hfac).resolve_right hSl
    have hvec : a = 0 := by
      have h1 := congrArg (fun v => v ᵥ* A⁻¹) hrow
      rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA),
        Matrix.vecMul_one] at h1
      exact h1
    intro i; exact congrFun hvec i
  have hmem : -((prevRowSpan A S j).starProjection (scaledRow A S j)) ∈
      Submodule.span ℂ (Set.range fun i : {i : Fin N // i < j} => scaledRow A S i.1) := by
    have h0 := Submodule.neg_mem _ (Submodule.starProjection_apply_mem (prevRowSpan A S j) (scaledRow A S j))
    rwa [← Set.image_univ]
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, ?_, ?_⟩
  · unfold gsVec; rw [sub_eq_add_neg, ← hc]
  · intro c' hc'
    have hdiff : ∑ i : {i : Fin N // i < j}, (c' i - c i) • scaledRow A S i.1 = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      have heq : (∑ i : {i : Fin N // i < j}, c' i • scaledRow A S i.1) =
          ∑ i : {i : Fin N // i < j}, c i • scaledRow A S i.1 := by
        have h1 : scaledRow A S j + ∑ i : {i : Fin N // i < j}, c' i • scaledRow A S i.1 =
            scaledRow A S j + ∑ i : {i : Fin N // i < j}, c i • scaledRow A S i.1 := by
          rw [← hc', gsVec, sub_eq_add_neg, ← hc]
        exact add_left_cancel h1
      exact sub_eq_zero.mpr heq
    have hind_sub : LinearIndependent ℂ (fun i : {i : Fin N // i < j} => scaledRow A S i.1) :=
      hind.comp Subtype.val Subtype.val_injective
    have h0 := (Fintype.linearIndependent_iff.mp hind_sub) (fun i => c' i - c i) hdiff
    funext i
    exact sub_eq_zero.mp (h0 i)

/-- Conjugate symmetry of `gsVec`: replacing `A` by entrywise conjugate `star A` conjugates `gsVec`. -/
lemma gsVec_conj {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (S : Fin N → ℝ) (j : Fin N) :
    gsVec (A.map conj) S j = WithLp.toLp 2 (fun l => conj ((gsVec A S j) l)) := by
  let conjVec (v : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
    WithLp.toLp 2 fun l => conj (v l)
  have hconj_row (i : Fin N) : conjVec (scaledRow A S i) = scaledRow (A.map conj) S i := by
    ext l; simp [conjVec, scaledRow]
  have hconj_add (u v : EuclideanSpace ℂ (Fin N)) : conjVec (u + v) = conjVec u + conjVec v := by
    ext l; simp [conjVec]
  have hconj_sub (u v : EuclideanSpace ℂ (Fin N)) : conjVec (u - v) = conjVec u - conjVec v := by
    ext l; simp [conjVec]
  have hconj_smul (c : ℂ) (v : EuclideanSpace ℂ (Fin N)) : conjVec (c • v) = conj c • conjVec v := by
    ext l; simp [conjVec]
  have hconj_inner (u v : EuclideanSpace ℂ (Fin N)) :
      inner ℂ (conjVec u) (conjVec v) = conj (inner ℂ u v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, conjVec, Pi.star_apply, map_sum, map_mul,
      RCLike.star_def, starRingEnd_self_apply]
  let p := (prevRowSpan A S j).starProjection (scaledRow A S j)
  have hp_mem : conjVec p ∈ prevRowSpan (A.map conj) S j := by
    have h0 := Submodule.starProjection_apply_mem (prevRowSpan A S j) (scaledRow A S j)
    refine Submodule.span_induction (p := fun x _ => conjVec x ∈ prevRowSpan (A.map conj) S j)
      ?_ ?_ ?_ ?_ h0
    · rintro _ ⟨i, -, rfl⟩; dsimp only; rw [hconj_row]; exact Submodule.subset_span ⟨i, Set.mem_univ _, rfl⟩
    · have : conjVec 0 = 0 := by ext l; simp [conjVec]
      rw [this]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [hconj_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [hconj_smul]; exact Submodule.smul_mem _ _ hx
  have horth : scaledRow (A.map conj) S j - conjVec p ∈ (prevRowSpan (A.map conj) S j)ᗮ := by
    rw [← hconj_row j, ← hconj_sub, prevRowSpan, Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero])
      (fun c _ _ hx => by rw [inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨i, -, rfl⟩
    dsimp only
    rw [← hconj_row i.1, hconj_inner]
    have hzero : inner ℂ (scaledRow A S i.1) (scaledRow A S j - p) = 0 := by
      rw [inner_eq_zero_symm]
      exact gsVec_orthogonal_prev A S i.2
    rw [hzero, map_zero]
  have hproj_eq : (prevRowSpan (A.map conj) S j).starProjection (scaledRow (A.map conj) S j) =
      conjVec p := by
    have hdiff : (prevRowSpan (A.map conj) S j).starProjection (scaledRow (A.map conj) S j) - conjVec p ∈
        prevRowSpan (A.map conj) S j ⊓ (prevRowSpan (A.map conj) S j)ᗮ := by
      refine ⟨Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) hp_mem, ?_⟩
      have heq : (prevRowSpan (A.map conj) S j).starProjection (scaledRow (A.map conj) S j) - conjVec p =
          (scaledRow (A.map conj) S j - conjVec p) -
          (scaledRow (A.map conj) S j -
            (prevRowSpan (A.map conj) S j).starProjection (scaledRow (A.map conj) S j)) := by abel
      rw [heq]
      exact Submodule.sub_mem _ horth (Submodule.sub_starProjection_mem_orthogonal _)
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hdiff
    exact sub_eq_zero.mp hdiff
  unfold gsVec
  rw [hproj_eq, ← hconj_row j, ← hconj_sub]

/-- **Elementary Hilbert-space perturbation bound (`gsDist_near_orthonormal`)**:
if `u : Fin N → EuclideanSpace ℂ α` is orthonormal and `‖w j - u j‖ ≤ ε` with `√N * ε ≤ 1/4`,
then every Gram-Schmidt residual `w j - proj_{span {w i | i < j}} (w j)` has norm within
`5 * √N * ε` of `1`. -/
theorem gsDist_near_orthonormal {α : Type*} [Fintype α] {N : ℕ} (hN : 1 ≤ N)
    (u w : Fin N → EuclideanSpace ℂ α)
    (hu : Orthonormal ℂ u) {ε : ℝ} (hε_nn : 0 ≤ ε)
    (hw : ∀ j, ‖w j - u j‖ ≤ ε) (hsmall : Real.sqrt N * ε ≤ 1 / 4) (j : Fin N) :
    let W_prev : Submodule ℂ (EuclideanSpace ℂ α) :=
      Submodule.span ℂ (Set.range fun i : {i : Fin N // i < j} => w i.1)
    |‖w j - W_prev.starProjection (w j)‖ - 1| ≤ 5 * Real.sqrt N * ε := by
  intro W_prev
  let p := W_prev.starProjection (w j)
  have hp_mem : p ∈ W_prev := Submodule.starProjection_apply_mem W_prev (w j)
  rw [Submodule.mem_span_range_iff_exists_fun] at hp_mem
  obtain ⟨a, ha⟩ := hp_mem
  let δ (i : Fin N) := w i - u i
  have hδ_le (i : Fin N) : ‖δ i‖ ≤ ε := hw i
  let A_vec := ∑ i : {i : Fin N // i < j}, a i • u i.1
  let B_vec := ∑ i : {i : Fin N // i < j}, a i • δ i.1
  have hp_split : p = A_vec + B_vec := by
    rw [← ha]
    simp only [A_vec, B_vec, ← Finset.sum_add_distrib, ← smul_add, δ, add_sub_cancel]
  have hA_norm_sq : ‖A_vec‖ ^ 2 = ∑ i : {i : Fin N // i < j}, ‖a i‖ ^ 2 := by
    have hinner (k : {i : Fin N // i < j}) : inner ℂ (u k.1) A_vec = a k := by
      simp only [A_vec, inner_sum, inner_smul_right]
      rw [Finset.sum_eq_single k]
      · rw [(orthonormal_iff_ite.mp hu) k.1 k.1, ite_eq_left rfl, mul_one]
      · intro i _ hik
        rw [(orthonormal_iff_ite.mp hu) k.1 i.1, ite_eq_right (fun h => hik (Subtype.ext h.symm)), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hin : (inner ℂ A_vec A_vec).re = ∑ i : {i : Fin N // i < j}, ‖a i‖ ^ 2 := by
      simp only [A_vec, sum_inner, inner_smul_left, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hinner k, RCLike.conj_mul]
      norm_cast
    simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re] using hin
  have hN_ge1 : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _), one_pow]; exact_mod_cast hN
  have hcard_le : (Fintype.card {i : Fin N // i < j} : ℝ) ≤ (N : ℝ) := by
    have hle : Fintype.card {i : Fin N // i < j} ≤ N := by
      simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i : Fin N => i < j)
    exact_mod_cast hle
  have hsum_a_le : (∑ i : {i : Fin N // i < j}, ‖a i‖) ≤ Real.sqrt N * ‖A_vec‖ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset {i : Fin N // i < j})
      (fun _ => (1 : ℝ)) (fun i => ‖a i‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    have hsq : (∑ i : {i : Fin N // i < j}, ‖a i‖) ^ 2 ≤ (Real.sqrt N * ‖A_vec‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hA_norm_sq]
      exact hcs.trans (mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    nlinarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i : {i : Fin N // i < j} => ‖a i‖)
        (fun _ _ => norm_nonneg _), mul_nonneg (Real.sqrt_nonneg N) (norm_nonneg A_vec)]
  have hB_le : ‖B_vec‖ ≤ Real.sqrt N * ε * ‖A_vec‖ := by
    calc ‖B_vec‖
        ≤ ∑ i : {i : Fin N // i < j}, ‖a i • δ i.1‖ := norm_sum_le _ _
      _ = ∑ i : {i : Fin N // i < j}, ‖a i‖ * ‖δ i.1‖ := by simp_rw [norm_smul]
      _ ≤ ∑ i : {i : Fin N // i < j}, ‖a i‖ * ε :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hδ_le i.1) (norm_nonneg _)
      _ = (∑ i : {i : Fin N // i < j}, ‖a i‖) * ε := (Finset.sum_mul _ _ _).symm
      _ ≤ (Real.sqrt N * ‖A_vec‖) * ε := mul_le_mul_of_nonneg_right hsum_a_le hε_nn
      _ = Real.sqrt N * ε * ‖A_vec‖ := by ring
  have hp_lo : (3 / 4 : ℝ) * ‖A_vec‖ ≤ ‖p‖ := by
    have htri : ‖A_vec‖ ≤ ‖p‖ + ‖B_vec‖ := by
      have h1 := norm_add_le (A_vec + B_vec) (-B_vec)
      rw [add_neg_cancel_right, norm_neg, ← hp_split] at h1
      exact h1
    nlinarith [norm_nonneg A_vec]
  -- Bound `‖p‖ ^ 2 = (inner ℂ p (w j)).re`!
  have hp_inner : ‖p‖ ^ 2 ≤ ‖inner ℂ p (w j)‖ := by
    have horth_j : inner ℂ p (w j - p) = 0 := by
      have hsub := Submodule.sub_starProjection_mem_orthogonal (K := W_prev) (w j)
      exact (Submodule.mem_orthogonal W_prev _).mp hsub p (Submodule.starProjection_apply_mem _ _)
    have heq : inner ℂ p (w j) = inner ℂ p p := by
      rw [inner_sub_right, sub_eq_zero] at horth_j
      exact horth_j
    rw [heq, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)]
  have hA_orth_uj : inner ℂ A_vec (u j) = 0 := by
    simp only [A_vec, sum_inner, inner_smul_left]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hu.2 (ne_of_lt i.2), mul_zero]
  have hwj_split : w j = u j + δ j := by simp [δ]
  have hinner_bd : ‖inner ℂ p (w j)‖ ≤ 3 * Real.sqrt N * ε * ‖A_vec‖ := by
    rw [hp_split, hwj_split, inner_add_left, inner_add_right, inner_add_right, hA_orth_uj, zero_add]
    have h1 : ‖inner ℂ A_vec (δ j)‖ ≤ ‖A_vec‖ * ε :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hδ_le j) (norm_nonneg _))
    have h2 : ‖inner ℂ B_vec (u j)‖ ≤ Real.sqrt N * ε * ‖A_vec‖ := by
      have hu1 : ‖u j‖ = 1 := hu.1 j
      calc ‖inner ℂ B_vec (u j)‖ ≤ ‖B_vec‖ * ‖u j‖ := norm_inner_le_norm _ _
        _ = ‖B_vec‖ := by rw [hu1, mul_one]
        _ ≤ Real.sqrt N * ε * ‖A_vec‖ := hB_le
    have h3 : ‖inner ℂ B_vec (δ j)‖ ≤ Real.sqrt N * ε * ‖A_vec‖ * ε :=
      (norm_inner_le_norm _ _).trans (mul_le_mul hB_le (hδ_le j) (norm_nonneg _) (by positivity))
    have hε_le1 : ε ≤ 1 := by nlinarith [hsmall, hN_ge1]
    have ht1 : ‖A_vec‖ * ε ≤ Real.sqrt N * ε * ‖A_vec‖ := by
      have h := mul_le_mul_of_nonneg_right hN_ge1 (mul_nonneg hε_nn (norm_nonneg A_vec))
      linarith
    have ht3 : Real.sqrt N * ε * ‖A_vec‖ * ε ≤ Real.sqrt N * ε * ‖A_vec‖ := by
      have h := mul_le_mul_of_nonneg_left hε_le1
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg N) hε_nn) (norm_nonneg A_vec))
      linarith
    calc ‖inner ℂ A_vec (δ j) + (inner ℂ B_vec (u j) + inner ℂ B_vec (δ j))‖
        ≤ ‖inner ℂ A_vec (δ j)‖ + (‖inner ℂ B_vec (u j)‖ + ‖inner ℂ B_vec (δ j)‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ ‖A_vec‖ * ε + (Real.sqrt N * ε * ‖A_vec‖ + Real.sqrt N * ε * ‖A_vec‖ * ε) := by linarith
      _ ≤ 3 * Real.sqrt N * ε * ‖A_vec‖ := by linarith
  have hp_le : ‖p‖ ≤ 4 * Real.sqrt N * ε := by
    have hsq : ‖p‖ ^ 2 ≤ 4 * Real.sqrt N * ε * ‖p‖ := by
      calc ‖p‖ ^ 2 ≤ ‖inner ℂ p (w j)‖ := hp_inner
        _ ≤ 3 * Real.sqrt N * ε * ‖A_vec‖ := hinner_bd
        _ = 4 * Real.sqrt N * ε * ((3 / 4 : ℝ) * ‖A_vec‖) := by ring
        _ ≤ 4 * Real.sqrt N * ε * ‖p‖ := mul_le_mul_of_nonneg_left hp_lo (by positivity)
    by_cases hp0 : ‖p‖ = 0
    · rw [hp0]; positivity
    · exact le_of_mul_le_mul_right (by simpa [sq] using hsq) (lt_of_le_of_ne (norm_nonneg p) (Ne.symm hp0))
  have huj1 : ‖u j‖ = 1 := hu.1 j
  rw [abs_le]
  constructor
  · have h1 : ‖u j‖ ≤ ‖w j - p‖ + ‖δ j - p‖ := by
      have h := norm_add_le (w j - p) (-(δ j - p))
      have heq : (w j - p) + -(δ j - p) = u j := by simp [δ]
      rw [heq, norm_neg] at h
      exact h
    have h2 : ‖δ j - p‖ ≤ ‖δ j‖ + ‖p‖ := norm_sub_le _ _
    nlinarith [hδ_le j]
  · have h1 : ‖w j - p‖ ≤ ‖u j‖ + ‖δ j‖ + ‖p‖ := by
      have heq : w j - p = (u j + δ j) - p := by simp [δ]
      rw [heq]
      linarith [norm_sub_le (u j + δ j) p, norm_add_le (u j) (δ j)]
    nlinarith [hδ_le j]

/-- Elementary `|log x| ≤ 2 * η` whenever `|x - 1| ≤ η ≤ 1 / 2`. -/
lemma abs_log_le_two_mul_of_abs_sub_one {x η : ℝ} (hη : η ≤ 1 / 2) (hx : |x - 1| ≤ η) :
    |Real.log x| ≤ 2 * η := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  have hx_ge : (1 / 2 : ℝ) ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  rw [abs_le]
  constructor
  · have h1 : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
    rw [Real.log_inv] at h1
    have h2 : x⁻¹ - 1 ≤ 2 * η := by
      rw [show x⁻¹ - 1 = (1 - x) / x by field_simp [hx_pos.ne']]
      rw [div_le_iff₀ hx_pos]
      nlinarith
    linarith
  · have h1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
    have hη_nn : 0 ≤ η := (abs_nonneg _).trans hx
    linarith

/-- Helper: positive rescaling of row `j` scales `gsDist` by `c`, and positive rescaling of
earlier rows leaves `gsDist` unchanged. -/
lemma gsDist_row_scale {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (S : Fin N → ℝ)
    (c : Fin N → ℝ) (hc : ∀ i, 0 < c i) (j : Fin N) :
    gsDist (Matrix.of fun i l => (c i : ℂ) * M i l) S j = c j * gsDist M S j := by
  let M' : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i l => (c i : ℂ) * M i l
  have hrow (i : Fin N) : scaledRow M' S i = (c i : ℂ) • scaledRow M S i := by
    ext l; simp [M', scaledRow, mul_assoc]
  have hspan : prevRowSpan M' S j = prevRowSpan M S j := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, -, rfl⟩
      dsimp only
      rw [hrow i.1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Set.mem_univ _, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, -, rfl⟩
      dsimp only
      have hinv : scaledRow M S i.1 = ((c i.1 : ℂ)⁻¹) • scaledRow M' S i.1 := by
        rw [hrow i.1, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (hc i.1).ne')]
      rw [hinv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Set.mem_univ _, rfl⟩)
  unfold gsDist gsVec
  have hproj_eq : (prevRowSpan M' S j).starProjection (scaledRow M' S j) =
      (prevRowSpan M S j).starProjection (scaledRow M' S j) := by
    have h : ∀ (U₁ U₂ : Submodule ℂ (EuclideanSpace ℂ (Fin N)))
        [U₁.HasOrthogonalProjection] [U₂.HasOrthogonalProjection],
        U₁ = U₂ → U₁.starProjection (scaledRow M' S j) = U₂.starProjection (scaledRow M' S j) := by
      intro U₁ U₂ _ _ hU; subst hU; rfl
    exact h _ _ hspan
  rw [hproj_eq, hrow j, map_smul, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hc j)]

/-- Canonical equivalence `Unit ⊕ Fin k ≃ Fin (k + 1)` placing `()` at `0` and `j` at `j.succ`. -/
def unitSumFinEquiv (k : ℕ) : Unit ⊕ Fin k ≃ Fin (k + 1) where
  toFun
    | .inl () => 0
    | .inr j => j.succ
  invFun := Fin.cases (.inl ()) .inr
  left_inv := fun s => by rcases s with ⟨⟩ | j <;> rfl
  right_inv := fun r => Fin.cases rfl (fun _ => rfl) r

@[simp] lemma unitSumFinEquiv_symm_zero (k : ℕ) : (unitSumFinEquiv k).symm 0 = .inl () := rfl
@[simp] lemma unitSumFinEquiv_symm_succ (k : ℕ) (j : Fin k) :
    (unitSumFinEquiv k).symm j.succ = .inr j := rfl

set_option maxHeartbeats 800000 in
/-- **Lemma `lem:C6-reverse` (`spectral-main.tex` L11261–11358)**:
given `M ∈ GL_{n+1}(𝓞 K)` with entry bound `B_M ≥ 1`, positive diagonal scale `S ∈ [S_min, S_max]`,
column split `(keep, drop)` (with `s = k + 1` blank letters `Y₀`), and `n + 1` distinct completely
split unramified primes `Q_pr` in `[Q_lo, 2 Q_lo]` above `b₀ = e (n + 1) + 1`, constructs:
- lower-triangular `R` with `R j j = Q_pr j` and explicit entry bound,
- bounded grid matrix `U : Fin (k + 1) → Fin (n + 1) → Fin b₀`,
- unimodular completion `H_rev ∈ GL_{(n+1)+(k+1)}(𝓞 K)` whose first `n + 1` rows are
  `ℋ_j = (R * M)_j ⊕ U_· j` in **reverse order** `j = n, ..., 0`, with explicit polynomial entry bound,
- **BOTH residue rank conditions (`eq:C6-ranks`)** at every prime ideal `I_v` above every `Q_pr j`, and
- the uniform Gram-Schmidt log-residual approximation (`eq:C6-reverse-gamma`):
  `|gammaJ H_rev (S ⊕ 1) (finSumFinEquiv (.inl j.rev)) - (gammaJ M S j + e log Q_j)| ≤ 10 e √(n+1) ε_gs`! -/
theorem lem_C6_reverse [IsGalois ℚ K]
    {n p k : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (𝓞 K)) (hM : IsUnit M)
    {B_M S_min S_max : ℝ} (hB_M : 1 ≤ B_M)
    (hM_bd : ∀ (ρ : K →+* ℂ) i j, ‖ρ (M i j : K)‖ ≤ B_M)
    (S : Fin (n + 1) → ℝ)
    (hS_min : 0 < S_min) (hS_max1 : 1 ≤ S_max)
    (hS_bd : ∀ j, S_min ≤ S j ∧ S j ≤ S_max)
    (keep : Fin p → Fin (n + 1)) (drop : Fin k → Fin (n + 1))
    (cover : ∀ j, (∃ i, keep i = j) ∨ ∃ i, drop i = j)
    (Q_pr : Fin (n + 1) → Nat.Primes)
    (hQ_inj : Function.Injective Q_pr)
    (hQ_split : ∀ j, IsSplitUnramified K (Q_pr j))
    {Q_lo : ℝ} (hQ_lo : 1 ≤ Q_lo)
    (hQ_bd : ∀ j, Q_lo ≤ ((Q_pr j).val : ℝ) ∧ ((Q_pr j).val : ℝ) ≤ 2 * Q_lo)
    (hQ_large : ∀ j, Module.finrank ℚ K * (n + 1) + 1 ≤ (Q_pr j).val) :
    ∃ (C_K : ℝ), 1 ≤ C_K ∧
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
        -- Both residue rank conditions (`eq:C6-ranks`) at every prime ideal above every `Q_pr j`:
        (∀ (j : Fin N) (v : FinPlace K), v ∈ pPlaces K (Q_pr j).val →
          Submodule.span (𝓞 K ⧸ v.asIdeal)
            (Set.range fun i => ((R * M).map (Ideal.Quotient.mk v.asIdeal)).col (keep i)) ⊔
          Submodule.span (𝓞 K ⧸ v.asIdeal)
            (Set.range fun r i => ((U r i).val : 𝓞 K ⧸ v.asIdeal)) = ⊤) ∧
        (∀ (j : Fin N) (v : FinPlace K), v ∈ pPlaces K (Q_pr j).val →
          ResidueSpans R (fun i => (U 0 i).val) v.asIdeal) ∧
        -- Unimodular completion `H_rev` with first `N` rows `ℋ_{N-1}, ..., ℋ_0`!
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
        -- Gram-Schmidt log-residual approximation (`eq:C6-reverse-gamma`) whenever `5 √N ε_gs ≤ 1/2`:
        (5 * Real.sqrt N * ε_gs ≤ 1 / 2 →
          let S_ext : Fin (N + (k + 1)) → ℝ := fun idx =>
            match finSumFinEquiv.symm idx with
            | .inl l => S l
            | .inr _ => 1
          ∀ j : Fin N,
            |gammaJ H_rev S_ext (finSumFinEquiv (.inl j.rev)) -
              (gammaJ M S j + (e : ℝ) * Real.log ((Q_pr j).val : ℝ))| ≤
            10 * (e : ℝ) * Real.sqrt N * ε_gs) := by
  -- Extract field-only constants `C_round` (from `ArchApprox.rounding`) and `C_bd` (from `reverseBorder_bounded`).
  obtain ⟨C_r, hC_r⟩ := OAI.NumberTheory.Beal.ArchApprox.rounding (K := K)
  obtain ⟨C_b, hC_b1, hrev_bd⟩ := reverseBorder_bounded K
  let C_K : ℝ := max (max C_r C_b) 1
  have hC_K1 : 1 ≤ C_K := le_max_right _ _
  have hC_r_le : C_r ≤ C_K := (le_max_left _ _).trans (le_max_left _ _)
  have hC_b_le : C_b ≤ C_K := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C_K, hC_K1, ?_⟩
  intro N e b₀ D_max C_gs B_A ε_gs B_R B_bord B_H_raw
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

end ReverseRows

/-! ## Section 3 · Algebraic & Convex Preliminaries (`§7.6` & `§7.1`) -/

section AlgebraicPrelims

variable {K : Type} [Field K] [NumberField K]

/-- **Discreteness of the Minkowski lattice (`finite_bounded_ringOfIntegers`)**:
for any `B : ℝ`, the set of algebraic integers `{x : 𝓞 K | ∀ ρ : K →+* ℂ, ‖ρ (x : K)‖ ≤ B}` is finite! -/
theorem finite_bounded_ringOfIntegers (B : ℝ) :
    Set.Finite {x : 𝓞 K | ∀ ρ : K →+* ℂ, ‖ρ (x : K)‖ ≤ B} := by
  let b_int := RingOfIntegers.basis K
  let b_lat := NumberField.canonicalEmbedding.latticeBasis K
  let idx := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let _ : Fintype idx := Fintype.ofFinite idx
  -- Every coordinate `i : idx` of `b_lat.repr` is a continuous `ℂ`-linear functional on `((K →+* ℂ) → ℂ)`!
  have hcoord_bd (i : idx) : ∃ C_i : ℝ, ∀ v : (K →+* ℂ) → ℂ,
      ‖(b_lat.repr v) i‖ ≤ C_i * ‖v‖ := by
    let f : ((K →+* ℂ) → ℂ) →ₗ[ℂ] ℂ :=
      (Finsupp.lapply (R := ℂ) i).comp b_lat.repr.toLinearMap
    let fc := LinearMap.toContinuousLinearMap f
    exact ⟨‖fc‖, fun v => fc.le_opNorm v⟩
  choose C_coord hC_coord using hcoord_bd
  let M_box : ℕ := Nat.ceil ((Finset.univ.sup' Finset.univ_nonempty (fun i => max (C_coord i) 0)) * max B 0) + 1
  -- Show that `b_int.repr x` maps into `idx → Set.Icc (-M_box : ℤ) (M_box : ℤ)`, which is finite!
  have hrepr_eq (x : 𝓞 K) (i : idx) :
      ((b_int.repr x i : ℤ) : ℂ) = b_lat.repr (fun ρ : K →+* ℂ => ρ (x : K)) i := by
    have hsum : (fun ρ : K →+* ℂ => ρ (x : K)) =
        ∑ j : idx, ((b_int.repr x j : ℤ) : ℂ) • b_lat j := by
      funext ρ
      have hx := b_int.sum_repr x
      have h1 : ρ (x : K) = ∑ j : idx, (b_int.repr x j : ℂ) * ρ (b_int j : K) := by
        conv_lhs => rw [← hx]
        change ρ (algebraMap (𝓞 K) K _) = _
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [zsmul_eq_mul, map_mul, map_mul, map_intCast, map_intCast]
      rw [h1, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, b_lat, b_int,
        NumberField.canonicalEmbedding.latticeBasis_apply, NumberField.integralBasis_apply]
      rfl
    rw [hsum, map_sum]
    simp only [map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hfin_box : Set.Finite {f : idx → ℤ | ∀ i, f i ∈ Set.Icc (-(M_box : ℤ)) (M_box : ℤ)} := by
    have hset : {f : idx → ℤ | ∀ i, f i ∈ Set.Icc (-(M_box : ℤ)) (M_box : ℤ)} =
        Set.univ.pi fun _ : idx => Set.Icc (-(M_box : ℤ)) (M_box : ℤ) := by
      ext f; simp only [Set.mem_pi, Set.mem_univ, forall_true_left]; rfl
    rw [hset]
    exact Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hfin_box.preimage (f := fun x : 𝓞 K => (b_int.repr x : idx → ℤ))
    (fun x₁ _ x₂ _ h => b_int.repr.injective (Finsupp.ext (congrFun h)))).subset ?_
  intro x hx i
  have hv_le : ‖(fun ρ : K →+* ℂ => ρ (x : K))‖ ≤ max B 0 :=
    (pi_norm_le_iff_of_nonneg (le_max_right B 0)).mpr fun ρ => (hx ρ).trans (le_max_left B 0)
  have hbd : |((b_int.repr x i : ℤ) : ℝ)| ≤ (M_box : ℝ) := by
    have hnorm_z : |((b_int.repr x i : ℤ) : ℝ)| = ‖((b_int.repr x i : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]
    rw [hnorm_z, hrepr_eq x i]
    calc ‖b_lat.repr (fun ρ : K →+* ℂ => ρ (x : K)) i‖
        ≤ C_coord i * ‖(fun ρ : K →+* ℂ => ρ (x : K))‖ := hC_coord i _
      _ ≤ max (C_coord i) 0 * max B 0 :=
          mul_le_mul (le_max_left _ _) hv_le (norm_nonneg _) (le_max_right _ _)
      _ ≤ (Finset.univ.sup' Finset.univ_nonempty (fun j => max (C_coord j) 0)) * max B 0 :=
          mul_le_mul_of_nonneg_right
            (Finset.le_sup' (f := fun j => max (C_coord j) 0) (Finset.mem_univ i)) (le_max_right _ _)
      _ ≤ (M_box : ℝ) := by
          dsimp only [M_box]
          have hceil := Nat.le_ceil ((Finset.univ.sup' Finset.univ_nonempty (fun j => max (C_coord j) 0)) * max B 0)
          push_cast; linarith
  rw [Set.mem_Icc]
  have hle_z := abs_le.mp hbd
  exact ⟨by exact_mod_cast hle_z.1, by exact_mod_cast hle_z.2⟩

/-- **Finiteness of bounded unimodular matrices (`finite_bounded_matrices`)**:
the set of `M ∈ GL_N(𝓞 K)` with `∀ ρ i j, ‖ρ (M i j)‖ ≤ B` is finite (and nonempty when `1 ≤ B`). -/
theorem finite_bounded_matrices (N : ℕ) (B : ℝ) :
    Set.Finite {M : Matrix (Fin N) (Fin N) (𝓞 K) | IsUnit M ∧ ∀ (ρ : K →+* ℂ) i j, ‖ρ (M i j : K)‖ ≤ B} := by
  have hfin_all : Set.Finite {M : Matrix (Fin N) (Fin N) (𝓞 K) | ∀ (ρ : K →+* ℂ) i j, ‖ρ (M i j : K)‖ ≤ B} := by
    have hfin_pi : Set.Finite {f : Fin N × Fin N → 𝓞 K | ∀ p, f p ∈ {x : 𝓞 K | ∀ ρ : K →+* ℂ, ‖ρ (x : K)‖ ≤ B}} := by
      have hset : {f : Fin N × Fin N → 𝓞 K | ∀ p, f p ∈ {x : 𝓞 K | ∀ ρ : K →+* ℂ, ‖ρ (x : K)‖ ≤ B}} =
          Set.univ.pi fun _ : Fin N × Fin N => {x : 𝓞 K | ∀ ρ : K →+* ℂ, ‖ρ (x : K)‖ ≤ B} := by
        ext f; simp
      rw [hset]
      exact Set.Finite.pi fun _ => finite_bounded_ringOfIntegers B
    exact (hfin_pi.preimage (f := fun M : Matrix (Fin N) (Fin N) (𝓞 K) => fun p : Fin N × Fin N => M p.1 p.2)
      (fun M₁ _ M₂ _ h => Matrix.ext fun i j => congrFun h (i, j))).subset
      fun M hM p ρ => hM ρ p.1 p.2
  exact hfin_all.subset fun _ h => h.2

/-- **Barycentric simplex concavity (`simplex_interior_uniform_of_point`, `spectral-main.tex` L11660–11671)**:
on the ordered depth simplex `Δ(h_*) = {h : Fin N → ℝ | (∀ i, h i ≤ h_*) ∧ Antitone h ∧ ∀ i, 0 ≤ h i}`,
at the canonical interior point `h_int i = h_* * (N - i) / (N + 1)`:
if `D : (Fin N → ℝ) → ℝ` is concave on `Δ(h_*)` with `∀ h' ∈ Δ(h_*), -ε_up ≤ D h'` and
`D h_int ≤ ε_int`, then EVERY `h' ∈ Δ(h_*)` satisfies
`-ε_up ≤ D h' ∧ D h' ≤ (N + 1) * ε_int + N * ε_up`! -/
theorem simplex_interior_uniform_of_point {N : ℕ} {h_star : ℝ} (hh_star : 0 < h_star)
    (D : (Fin N → ℝ) → ℝ)
    (hconc : ∀ h₁ h₂ : Fin N → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((∀ i, h₁ i ≤ h_star) ∧ Antitone h₁ ∧ ∀ i, 0 ≤ h₁ i) →
      ((∀ i, h₂ i ≤ h_star) ∧ Antitone h₂ ∧ ∀ i, 0 ≤ h₂ i) →
      (1 - t) * D h₁ + t * D h₂ ≤ D (fun i => (1 - t) * h₁ i + t * h₂ i))
    {ε_up ε_int : ℝ}
    (hlo : ∀ h' : Fin N → ℝ, ((∀ i, h' i ≤ h_star) ∧ Antitone h' ∧ ∀ i, 0 ≤ h' i) → -ε_up ≤ D h')
    (hint : D (fun i : Fin N => h_star * ((N - i.val : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) ≤ ε_int) :
    ∀ h' : Fin N → ℝ, ((∀ i, h' i ≤ h_star) ∧ Antitone h' ∧ ∀ i, 0 ≤ h' i) →
      -ε_up ≤ D h' ∧ D h' ≤ ((N + 1 : ℕ) : ℝ) * ε_int + (N : ℝ) * ε_up := by
  intro h' hh'
  refine ⟨hlo h' hh', ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have heq : h' = fun i : Fin 0 => h_star * ((0 - i.val : ℕ) : ℝ) / ((0 + 1 : ℕ) : ℝ) :=
      funext fun i => i.elim0
    have h1 : ((0 + 1 : ℕ) : ℝ) * ε_int + ((0 : ℕ) : ℝ) * ε_up = ε_int := by norm_num
    rw [heq, h1]
    exact hint
  let h_int : Fin N → ℝ := fun i => h_star * ((N - i.val : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
  let lam : ℝ := 1 / ((N + 1 : ℕ) : ℝ)
  have hNp1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hlam_mem : lam ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [div_le_one hNp1_pos]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have h1mlam : 1 - lam = (N : ℝ) / ((N + 1 : ℕ) : ℝ) := by
    dsimp only [lam]; field_simp [hNp1_pos.ne']; push_cast; ring
  have h1mlam_pos : 0 < 1 - lam := by rw [h1mlam]; positivity
  -- Define `h'' i = (h_int i - lam * h' i) / (1 - lam)` and verify `h'' ∈ Δ(h_*)`!
  let h'' : Fin N → ℝ := fun i => (h_int i - lam * h' i) / (1 - lam)
  have hh''_mem : (∀ i, h'' i ≤ h_star) ∧ Antitone h'' ∧ ∀ i, 0 ≤ h'' i := by
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · -- `h'' i ≤ h_star ↔ h_int i - lam * h' i ≤ (1 - lam) * h_star`
      dsimp only [h'']
      rw [div_le_iff₀ h1mlam_pos]
      have h1 : h_int i ≤ (1 - lam) * h_star := by
        rw [h1mlam]
        dsimp only [h_int]
        have hle : ((N - i.val : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N i.val)
        calc h_star * ((N - i.val : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
            ≤ h_star * (N : ℝ) / ((N + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hh_star.le) hNp1_pos.le
          _ = (N : ℝ) / ((N + 1 : ℕ) : ℝ) * h_star := by ring
      have h2 : 0 ≤ lam * h' i := mul_nonneg hlam_mem.1 (hh'.2.2 i)
      linarith
    · -- `Antitone h''`: for `i ≤ j`, `h_int i - h_int j = h_* * (j - i) / (N + 1) ≥ lam * (h' i - h' j)`!
      dsimp only [h'']
      refine div_le_div_of_nonneg_right ?_ h1mlam_pos.le
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      have hdiff_int : h_int i - h_int j = lam * (h_star * ((j.val - i.val : ℕ) : ℝ)) := by
        dsimp only [h_int, lam]
        have hsub : ((N - i.val : ℕ) : ℝ) - ((N - j.val : ℕ) : ℝ) = ((j.val - i.val : ℕ) : ℝ) := by
          have h1 : i.val ≤ j.val := hij
          have h2 : j.val ≤ N := j.isLt.le
          have hnat : (N - j.val) + (j.val - i.val) = N - i.val := by omega
          have hcast : ((N - j.val : ℕ) : ℝ) + ((j.val - i.val : ℕ) : ℝ) = ((N - i.val : ℕ) : ℝ) := by
            exact_mod_cast hnat
          linarith
        calc h_star * ((N - i.val : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) -
              h_star * ((N - j.val : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
            = h_star * (((N - i.val : ℕ) : ℝ) - ((N - j.val : ℕ) : ℝ)) / ((N + 1 : ℕ) : ℝ) := by ring
          _ = 1 / ((N + 1 : ℕ) : ℝ) * (h_star * ((j.val - i.val : ℕ) : ℝ)) := by rw [hsub]; ring
      have hji_ge1 : (1 : ℝ) ≤ ((j.val - i.val : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ j.val - i.val by omega)
      have hdiff_h' : h' i - h' j ≤ h_star := by linarith [hh'.1 i, hh'.2.2 j]
      have h1 : lam * (h' i - h' j) ≤ h_int i - h_int j := by
        rw [hdiff_int]
        refine mul_le_mul_of_nonneg_left ?_ hlam_mem.1
        nlinarith [hh_star]
      linarith
    · -- `0 ≤ h'' i`: `h_int i ≥ h_* / (N + 1) = lam * h_* ≥ lam * h' i`!
      dsimp only [h'']
      refine div_nonneg ?_ h1mlam_pos.le
      have hge1 : (1 : ℝ) ≤ ((N - i.val : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N - i.val by omega)
      have h1 : lam * h' i ≤ lam * h_star := mul_le_mul_of_nonneg_left (hh'.1 i) hlam_mem.1
      have h2 : lam * h_star ≤ h_int i := by
        dsimp only [h_int, lam]
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (by nlinarith) hNp1_pos.le
      linarith
  have hcomb : (fun i : Fin N => (1 - (1 - lam)) * h' i + (1 - lam) * h'' i) = h_int := by
    funext i
    dsimp only [h'']
    rw [sub_sub_cancel, mul_div_cancel₀ _ h1mlam_pos.ne']
    ring
  have h1mlam_mem : (1 - lam) ∈ Set.Icc (0 : ℝ) 1 := ⟨h1mlam_pos.le, by linarith [hlam_mem.1]⟩
  have hcc := hconc h' h'' (1 - lam) h1mlam_mem hh' hh''_mem
  rw [hcomb, sub_sub_cancel] at hcc
  have hlo'' := hlo h'' hh''_mem
  -- `lam * D h' + (1 - lam) * (-ε_up) ≤ lam * D h' + (1 - lam) * D h'' ≤ D h_int ≤ ε_int`!
  have hmul : lam * D h' ≤ ε_int + (1 - lam) * ε_up := by nlinarith
  have hmul' := mul_le_mul_of_nonneg_left hmul hNp1_pos.le
  rw [show ((N + 1 : ℕ) : ℝ) * (lam * D h') = D h' by dsimp only [lam]; field_simp [hNp1_pos.ne']] at hmul'
  rw [show ((N + 1 : ℕ) : ℝ) * (ε_int + (1 - lam) * ε_up) =
      ((N + 1 : ℕ) : ℝ) * ε_int + (N : ℝ) * ε_up by
    rw [h1mlam]; field_simp [hNp1_pos.ne']] at hmul'
  exact hmul'

/-- **Decreasing-depth last-pivot echelonization (`echelon_last_pivots`, `spectral-main.tex` L11579–11585)**:
given any linearly independent list of `m` rows `v : Fin m → Fin M → F` over a field `F`,
with associated depth weights `δ : Fin m → ℝ`, there exist an injective pivot assignment
`piv : Fin m → Fin M` and reduced rows `w : Fin m → Fin M → F` such that:
1. each `w r` is a linear combination of rows `v s` with `δ r ≤ δ s`,
2. `w r` has last nonzero coordinate `piv r` (`w r (piv r) ≠ 0` and `∀ l > piv r, w r l = 0`), and
3. `Function.Injective piv`! -/
theorem echelon_last_pivots {F : Type*} [Field F] {m M : ℕ}
    (v : Fin m → Fin M → F) (hv_ind : LinearIndependent F v) (δ : Fin m → ℝ) :
    ∃ (piv : Fin m → Fin M) (w : Fin m → Fin M → F),
      Function.Injective piv ∧
      (∀ r, w r ∈ Submodule.span F (Set.range fun s : {s : Fin m // δ r ≤ δ s} => v s.1)) ∧
      (∀ r, w r (piv r) ≠ 0 ∧ ∀ l : Fin M, piv r < l → w r l = 0) := by
  -- Sort `Fin m` in decreasing order of `δ` via a bijection `ord : Fin m ≃ Fin m` with `Antitone (δ ∘ ord)`!
  obtain ⟨ord, hord_anti⟩ : ∃ ord : Fin m ≃ Fin m, Antitone (fun i : Fin m => δ (ord i)) := by
    let rel : Fin m → Fin m → Prop := fun a b => δ b < δ a ∨ (δ b = δ a ∧ a ≤ b)
    have hrel_tot : Std.Total rel := ⟨fun a b => by
      rcases lt_trichotomy (δ a) (δ b) with h | h | h
      · exact Or.inr (Or.inl h)
      · rcases le_total a b with hab | hba
        · exact Or.inl (Or.inr ⟨h.symm, hab⟩)
        · exact Or.inr (Or.inr ⟨h, hba⟩)
      · exact Or.inl (Or.inl h)⟩
    have hrel_trans : IsTrans (Fin m) rel := ⟨fun a b c hab hbc => by
      rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
      · exact Or.inl (h2.trans h1)
      · exact Or.inl (h2 ▸ h1)
      · exact Or.inl (h1 ▸ h2)
      · exact Or.inr ⟨h2.trans h1, h1'.trans h2'⟩⟩
    have hrel_anti : Std.Antisymm rel := ⟨fun a b hab hba => by
      rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hba with h2 | ⟨h2, h2'⟩
      · exact (lt_asymm h1 h2).elim
      · exact (ne_of_lt h1 h2.symm).elim
      · exact (ne_of_lt h2 h1.symm).elim
      · exact le_antisymm h1' h2'⟩
    let l := (Finset.univ : Finset (Fin m)).sort rel
    have hlen : l.length = m := by rw [Finset.length_sort, Finset.card_univ, Fintype.card_fin]
    have hnd : l.Nodup := Finset.sort_nodup _ _
    have hpw : l.Pairwise rel := Finset.pairwise_sort _ _
    let f : Fin m → Fin m := fun i => l.get ⟨i.val, hlen.symm ▸ i.isLt⟩
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ h
      have h1 := (List.nodup_iff_injective_get.mp hnd) h
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    let ord : Fin m ≃ Fin m := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨ord, fun i j hij => ?_⟩
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    have hrel_ij := List.pairwise_iff_get.mp hpw ⟨i.val, hlen.symm ▸ i.isLt⟩ ⟨j.val, hlen.symm ▸ j.isLt⟩ hlt
    rcases hrel_ij with hlt' | ⟨heq', _⟩
    · exact hlt'.le
    · exact heq'.le
  -- Inductively build `t` rows `w' 0, ..., w' (t - 1)` with distinct last pivots `piv' 0, ..., piv' (t - 1)`
  -- spanning the EXACT SAME subspace as `{v (ord 0), ..., v (ord (t - 1))}`!
  have hbuild : ∀ (t : ℕ) (ht : t ≤ m),
      ∃ (piv' : Fin t → Fin M) (w' : Fin t → Fin M → F),
        Function.Injective piv' ∧
        (∀ i : Fin t, w' i ∈ Submodule.span F
          (Set.range fun j : {j : Fin t // j ≤ i} => v (ord ⟨j.1.val, lt_of_lt_of_le j.1.isLt ht⟩))) ∧
        (∀ i : Fin t, w' i (piv' i) ≠ 0 ∧ ∀ l : Fin M, piv' i < l → w' i l = 0) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ t ih =>
      intro ht
      obtain ⟨piv_prev, w_prev, hinj_prev, hspan_prev, hpiv_prev⟩ := ih (Nat.le_of_succ_le ht)
      -- Eliminate any collision between `u` and `{w_prev j | j : Fin t}` by strong induction on `lastIdx u`!
      let S_prev : Submodule F (Fin M → F) := Submodule.span F (Set.range w_prev)
      have hS_sub : S_prev ≤ Submodule.span F
          (Set.range fun j : Fin t => v (ord ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le ht)⟩)) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, rfl⟩
        exact (Submodule.span_mono (by
          rintro _ ⟨⟨k, _⟩, rfl⟩; exact ⟨k, rfl⟩)) (hspan_prev j)
      have hv_not_mem : v (ord ⟨t, ht⟩) ∉ S_prev := by
        intro hmem
        have hmem_v := hS_sub hmem
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem_v
        obtain ⟨c, hc⟩ := hmem_v
        let a : Fin m → F := fun r =>
          if h : (ord.symm r).val < t then c ⟨(ord.symm r).val, h⟩
          else if ord.symm r = ⟨t, ht⟩ then -1 else 0
        have hlin : ∑ r : Fin m, a r • v r = 0 := by
          rw [← Fintype.sum_equiv ord (fun q : Fin m => a (ord q) • v (ord q)) (fun r => a r • v r)
            (fun _ => rfl), ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨t, ht⟩ : Fin m))]
          have ha_t : a (ord ⟨t, ht⟩) = -1 := by simp [a]
          rw [ha_t, neg_one_smul]
          have hsum_prev :
              ∑ q ∈ Finset.univ.erase (⟨t, ht⟩ : Fin m), a (ord q) • v (ord q) =
              ∑ j : Fin t, c j • v (ord ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le ht)⟩) := by
            have hfilt :
                ∑ q ∈ Finset.univ.erase (⟨t, ht⟩ : Fin m), a (ord q) • v (ord q) =
                ∑ q ∈ Finset.univ.filter (fun q : Fin m => q.val < t), a (ord q) • v (ord q) := by
              symm
              refine Finset.sum_subset (fun q hq => Finset.mem_erase.mpr
                ⟨fun h => (Finset.mem_filter.mp hq).2.ne (congrArg Fin.val h), Finset.mem_univ _⟩) ?_
              intro q hq hnot
              have hne : q ≠ ⟨t, ht⟩ := (Finset.mem_erase.mp hq).1
              have hnotlt : ¬ q.val < t := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp [a, hnotlt, hne]
            rw [hfilt]
            symm
            refine Finset.sum_nbij (fun j : Fin t => (⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le ht)⟩ : Fin m))
              (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
              (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
              (fun q hq => ⟨⟨q.val, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun j _ => by simp [a, j.isLt])
          rw [hsum_prev, hc, neg_add_cancel]
        have ha0 := (Fintype.linearIndependent_iff.mp hv_ind) a hlin (ord ⟨t, ht⟩)
        have ha_t : a (ord ⟨t, ht⟩) = -1 := by simp [a]
        rw [ha_t] at ha0
        exact neg_ne_zero.mpr one_ne_zero ha0
      -- Well-founded elimination on the last nonzero index of `u ∈ v(ord t) + S_prev`!
      have helim : ∀ k : ℕ, ∀ u : Fin M → F,
          u - v (ord ⟨t, ht⟩) ∈ S_prev →
          (∀ l : Fin M, k ≤ l.val → u l = 0) →
          ∃ p : Fin M, ∃ w_new : Fin M → F,
            (∀ j : Fin t, p ≠ piv_prev j) ∧
            w_new - v (ord ⟨t, ht⟩) ∈ S_prev ∧
            w_new p ≠ 0 ∧ ∀ l : Fin M, p < l → w_new l = 0 := by
        intro k
        induction k with
        | zero =>
          intro u hu h0
          have hu0 : u = 0 := funext fun l => h0 l (Nat.zero_le _)
          rw [hu0, zero_sub, Submodule.neg_mem_iff] at hu
          exact (hv_not_mem hu).elim
        | succ k ihk =>
          intro u hu hvan
          have hu_ne : u ≠ 0 := by
            intro h0; rw [h0, zero_sub, Submodule.neg_mem_iff] at hu; exact hv_not_mem hu
          have hsupp : (Finset.univ.filter fun l : Fin M => u l ≠ 0).Nonempty := by
            obtain ⟨l, hl⟩ := Function.ne_iff.mp hu_ne
            exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
          let p := (Finset.univ.filter fun l : Fin M => u l ≠ 0).max' hsupp
          have hp_mem : u p ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hsupp)).2
          have hp_max : ∀ l : Fin M, p < l → u l = 0 := by
            intro l hl; by_contra hne
            exact (Finset.le_max' _ l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)).not_gt hl
          have hp_lt : p.val < k + 1 := by
            by_contra hge; exact hp_mem (hvan p (not_lt.mp hge))
          by_cases hcoll : ∃ j : Fin t, p = piv_prev j
          · obtain ⟨j, hj⟩ := hcoll
            let c := u p / w_prev j p
            let u' := u - c • w_prev j
            have hu'_mem : u' - v (ord ⟨t, ht⟩) ∈ S_prev := by
              have heq : u' - v (ord ⟨t, ht⟩) = (u - v (ord ⟨t, ht⟩)) - c • w_prev j := by
                dsimp only [u']; abel
              rw [heq]
              exact Submodule.sub_mem _ hu (Submodule.smul_mem _ c (Submodule.subset_span ⟨j, rfl⟩))
            have hu'_van : ∀ l : Fin M, k ≤ l.val → u' l = 0 := by
              intro l hl
              by_cases hlp : l = p
              · subst hlp
                simp only [u', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
                rw [div_mul_cancel₀ _ (hj ▸ (hpiv_prev j).1), sub_self]
              · by_cases hlt' : p < l
                · simp only [u', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hp_max l hlt',
                    (hpiv_prev j).2 l (hj ▸ hlt'), mul_zero, sub_zero]
                · have hl_lt : l.val < p.val := lt_of_le_of_ne (not_lt.mp hlt') (fun h => hlp (Fin.ext h))
                  omega
            exact ihk u' hu'_mem hu'_van
          · push Not at hcoll
            exact ⟨p, u, hcoll, hu, hp_mem, hp_max⟩
      obtain ⟨p_new, w_new, hne_new, hmem_new, hp_ne, hp_van⟩ :=
        helim M (v (ord ⟨t, ht⟩)) (by rw [sub_self]; exact Submodule.zero_mem _)
          (fun l hl => (hl.not_gt l.isLt).elim)
      let piv_next : Fin (t + 1) → Fin M := Fin.snoc piv_prev p_new
      let w_next : Fin (t + 1) → Fin M → F := Fin.snoc w_prev w_new
      refine ⟨piv_next, w_next, ?_, ?_, ?_⟩
      · intro i₁ i₂
        refine Fin.lastCases ?_ (fun j₁ => ?_) i₁ <;> refine Fin.lastCases ?_ (fun j₂ => ?_) i₂ <;> intro heq
        · rfl
        · simp only [piv_next, Fin.snoc_last, Fin.snoc_castSucc] at heq
          exact (hne_new j₂ heq).elim
        · simp only [piv_next, Fin.snoc_last, Fin.snoc_castSucc] at heq
          exact (hne_new j₁ heq.symm).elim
        · simp only [piv_next, Fin.snoc_castSucc] at heq
          exact congrArg Fin.castSucc (hinj_prev heq)
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [w_next, Fin.snoc_last]
          have hsub1 : S_prev ≤ Submodule.span F (Set.range fun j : {j : Fin (t + 1) // j ≤ Fin.last t} =>
              v (ord ⟨j.1.val, lt_of_lt_of_le j.1.isLt ht⟩)) :=
            hS_sub.trans (Submodule.span_mono (by
              rintro _ ⟨j, rfl⟩
              exact ⟨⟨j.castSucc, Fin.le_last j.castSucc⟩, rfl⟩))
          have hv_mem : v (ord ⟨t, ht⟩) ∈ Submodule.span F (Set.range fun j : {j : Fin (t + 1) // j ≤ Fin.last t} =>
              v (ord ⟨j.1.val, lt_of_lt_of_le j.1.isLt ht⟩)) :=
            Submodule.subset_span ⟨⟨Fin.last t, le_rfl⟩, rfl⟩
          have hadd := Submodule.add_mem _ (hsub1 hmem_new) hv_mem
          simpa only [sub_add_cancel] using hadd
        · simp only [w_next, Fin.snoc_castSucc]
          exact (Submodule.span_mono (by
            rintro _ ⟨⟨k, hk⟩, rfl⟩
            exact ⟨⟨k.castSucc, Fin.castSucc_le_castSucc_iff.mpr hk⟩, rfl⟩))
            (hspan_prev j)
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [piv_next, w_next, Fin.snoc_last]; exact ⟨hp_ne, hp_van⟩
        · simp only [piv_next, w_next, Fin.snoc_castSucc]; exact hpiv_prev j
  obtain ⟨piv', w', hinj', hspan', hpiv'⟩ := hbuild m le_rfl
  refine ⟨fun r => piv' (ord.symm r), fun r => w' (ord.symm r),
    hinj'.comp ord.symm.injective, fun r => ?_, fun r => hpiv' (ord.symm r)⟩
  exact (Submodule.span_mono (by
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    have hδ : δ r ≤ δ (ord j) := by
      have h1 := hord_anti hj
      simpa only [Equiv.apply_symm_apply] using h1
    exact ⟨⟨ord j, hδ⟩, rfl⟩)) (hspan' (ord.symm r))

/-- **Residue left-kernel last pivot (`leftKer_lowerTriangular_lastPivot`, `spectral-main.tex` L11487–11493)**:
over a field `F`, for a lower-triangular `N × N` matrix `R` with `R j j = 0` and `R l l ≠ 0`
for all `l ≠ j`, the left kernel `V = {v : Fin N → F | v ᵥ* R = 0}` satisfies
`lastPivot V l = if l = j then 1 else 0`! -/
theorem leftKer_lowerTriangular_lastPivot {F : Type} [Field F] {N : ℕ}
    (R : Matrix (Fin N) (Fin N) F) (htri : R.IsLowerTriangular)
    (j : Fin N) (h0 : R j j = 0) (hne : ∀ l : Fin N, l ≠ j → R l l ≠ 0) :
    let V : Submodule F (Fin N → F) :=
      { carrier := {v | v ᵥ* R = 0}
        add_mem' := fun {u v} hu hv => by
          change u ᵥ* R = 0 at hu; change v ᵥ* R = 0 at hv; change (u + v) ᵥ* R = 0
          rw [Matrix.add_vecMul, hu, hv, add_zero]
        zero_mem' := by simp
        smul_mem' := fun c {v} hv => by
          change v ᵥ* R = 0 at hv; change (c • v) ᵥ* R = 0
          rw [Matrix.smul_vecMul, hv, smul_zero] }
    (∀ l : Fin N, (lastPivot V l : ℝ) = if l = j then 1 else 0) ∧
    (∃ v ∈ V, (∀ l > j, v l = 0) ∧ v j = 1) := by
  intro V
  -- First, any `v ∈ V` vanishes at all `l > j` (strong induction on `N - 1 - l.val`)!
  have hvan_gt : ∀ v ∈ V, ∀ l : Fin N, j < l → v l = 0 := by
    intro v hv
    have hind : ∀ d : ℕ, ∀ l : Fin N, N - 1 - l.val = d → j < l → v l = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro l hd hjl
        have hcol := congrFun hv l
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hcol
        rw [Finset.sum_eq_single l] at hcol
        · exact (mul_eq_zero.mp hcol).resolve_right (hne l hjl.ne')
        · intro r _ hrl
          rcases lt_or_gt_of_ne hrl with hlt | hgt
          · rw [htri hlt, mul_zero]
          · have hr_lt : N - 1 - r.val < d := by
              have := r.isLt; have := l.isLt; have : l.val < r.val := hgt; omega
            have hr0 : v r = 0 := ih (N - 1 - r.val) hr_lt r rfl (hjl.trans hgt)
            rw [hr0, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
    exact fun l hjl => hind (N - 1 - l.val) l rfl hjl
  -- Second, any `v ∈ V` with `v j = 0` vanishes EVERYWHERE (strong induction on `N - 1 - l.val`)!
  have hvan_all : ∀ v ∈ V, v j = 0 → v = 0 := by
    intro v hv hvj
    have hind : ∀ d : ℕ, ∀ l : Fin N, N - 1 - l.val = d → v l = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro l hd
        by_cases hlj : l = j
        · exact hlj ▸ hvj
        · have hcol := congrFun hv l
          simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hcol
          rw [Finset.sum_eq_single l] at hcol
          · exact (mul_eq_zero.mp hcol).resolve_right (hne l hlj)
          · intro r _ hrl
            rcases lt_or_gt_of_ne hrl with hlt | hgt
            · rw [htri hlt, mul_zero]
            · have hr_lt : N - 1 - r.val < d := by
                have := r.isLt; have := l.isLt; have : l.val < r.val := hgt; omega
              rw [ih (N - 1 - r.val) hr_lt r rfl, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
    exact funext fun l => hind (N - 1 - l.val) l rfl
  -- Third, `R.det = 0` so `∃ v₀ ≠ 0, v₀ ∈ V`; since `v₀ ≠ 0`, `v₀ j ≠ 0`, normalize to `v j = 1`!
  have hdet0 : R.det = 0 := by
    rw [R.det_of_isLowerTriangular htri]
    exact Finset.prod_eq_zero (Finset.mem_univ j) h0
  have hdetT0 : Rᵀ.det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT0
  have hv₀_mem : v₀ ∈ V := by
    change v₀ ᵥ* R = 0
    rw [← Matrix.mulVec_transpose]
    exact hv₀_ker
  have hv₀_j : v₀ j ≠ 0 := fun h => hv₀_ne (hvan_all v₀ hv₀_mem h)
  let v₁ : Fin N → F := (v₀ j)⁻¹ • v₀
  have hv₁_mem : v₁ ∈ V := V.smul_mem _ hv₀_mem
  have hv₁_j : v₁ j = 1 := inv_mul_cancel₀ hv₀_j
  refine ⟨fun l => ?_, ⟨v₁, hv₁_mem, fun l hjl => hvan_gt v₁ hv₁_mem l hjl, hv₁_j⟩⟩
  rw [lastPivot_eq]
  by_cases hlj : l = j
  · subst hlj
    rw [ite_eq_left rfl, ite_eq_left]
    exact ⟨v₁, hv₁_mem, fun l' hl' => hvan_gt v₁ hv₁_mem l' hl', by rw [hv₁_j]; exact one_ne_zero⟩
  · rw [ite_eq_right hlj, ite_eq_right]
    rintro ⟨v, hv, hvan, hne_l⟩
    rcases lt_or_gt_of_ne hlj with hlt | hgt
    · have hvj : v j = 0 := hvan j hlt
      exact hne_l (congrFun (hvan_all v hv hvj) l)
    · exact hne_l (hvan_gt v hv l hgt)

/-- **Right lower-triangular pivot invariance (`rightMul_lowerTriangular_inv_lastPivot`, `spectral-main.tex` L11468–11471)**:
for any invertible lower-triangular matrix `R` over a field `F` and any subspace `V ≤ (Fin N → F)`,
mapping `V` by `v ↦ v ᵥ* R⁻¹` (equivalently `R⁻¹ᵀ *ᵥ v`) preserves `lastPivot` identically! -/
theorem rightMul_lowerTriangular_inv_lastPivot {F : Type} [Field F] {N : ℕ}
    (R : Matrix (Fin N) (Fin N) F) (htri : R.IsLowerTriangular) (hR : IsUnit R.det)
    (V : Submodule F (Fin N → F)) (j : Fin N) :
    lastPivot (V.map R⁻¹ᵀ.mulVecLin) j = lastPivot V j := by
  have hR_inv_tri : R⁻¹.IsLowerTriangular := by
    -- Wait: prove directly from `R * R⁻¹ = 1` by induction on column index!
    have hdiag_ne : ∀ l : Fin N, R l l ≠ 0 := by
      intro l h0
      have hd0 : R.det = 0 := by
        rw [R.det_of_isLowerTriangular htri]; exact Finset.prod_eq_zero (Finset.mem_univ l) h0
      exact hR.ne_zero hd0
    have hmul : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR
    intro r c hrc
    have hind : ∀ k : ℕ, ∀ r' : Fin N, r'.val = k → r' < c → R⁻¹ r' c = 0 := by
      intro k
      induction k using Nat.strongRecOn with
      | _ k ih =>
        intro r' hr' hrc'
        have hent := congrFun (congrFun hmul r') c
        simp only [Matrix.mul_apply, Matrix.one_apply, ite_eq_right hrc'.ne] at hent
        rw [Finset.sum_eq_single r'] at hent
        · exact (mul_eq_zero.mp hent).resolve_left (hdiag_ne r')
        · intro l _ hlr
          rcases lt_or_gt_of_ne hlr with hlt | hgt
          · rw [ih l.val (by omega) l rfl (hlt.trans hrc'), mul_zero]
          · rw [htri hgt, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
    exact hind r.val r rfl hrc
  have hdiag_ne : ∀ l : Fin N, R l l ≠ 0 := fun l h0 =>
    hR.ne_zero (by rw [R.det_of_isLowerTriangular htri]; exact Finset.prod_eq_zero (Finset.mem_univ l) h0)
  have hdiag_inv_ne : ∀ l : Fin N, R⁻¹ l l ≠ 0 := fun l h0 => by
    have hent := congrFun (congrFun (Matrix.mul_nonsing_inv R hR) l) l
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hent
    have hsum0 : ∑ r : Fin N, R l r * R⁻¹ r l = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rcases lt_trichotomy l r with hlt | rfl | hgt
      · rw [htri hlt, zero_mul]
      · rw [h0, mul_zero]
      · rw [hR_inv_tri hgt, mul_zero]
    rw [hsum0] at hent; exact zero_ne_one hent
  -- Key property of `v ↦ v ᵥ* A` for lower-triangular `A` with nonzero diagonal:
  -- preserves `{v | (∀ l > j, v l = 0) ∧ v j ≠ 0}`!
  have hpres : ∀ (A : Matrix (Fin N) (Fin N) F), A.IsLowerTriangular → (∀ l, A l l ≠ 0) →
      ∀ v : Fin N → F, (∀ l > j, v l = 0) → v j ≠ 0 →
        (∀ l > j, (Aᵀ *ᵥ v) l = 0) ∧ (Aᵀ *ᵥ v) j ≠ 0 := by
    intro A hAtri hAdiag v hvan hvj
    constructor
    · intro l hjl
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      rcases lt_or_ge r l with hlt | hge
      · rw [hAtri hlt, zero_mul]
      · rw [hvan r (hjl.trans_le hge), mul_zero]
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_eq_single j]
      · exact mul_ne_zero (hAdiag j) hvj
      · intro r _ hrj
        rcases lt_or_gt_of_ne hrj with hlt | hgt
        · rw [hAtri hlt, zero_mul]
        · rw [hvan r hgt, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hcast : (lastPivot (V.map R⁻¹ᵀ.mulVecLin) j : ℝ) = (lastPivot V j : ℝ) := by
    rw [lastPivot_eq, lastPivot_eq]
    congr 1; apply propext; constructor
    · rintro ⟨w, hw, hvan, hne⟩
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
      have hback : Rᵀ *ᵥ (R⁻¹ᵀ *ᵥ v) = v := by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul R hR,
          Matrix.transpose_one, Matrix.one_mulVec]
      obtain ⟨hvan', hne'⟩ := hpres R htri hdiag_ne (R⁻¹ᵀ *ᵥ v) hvan hne
      rw [hback] at hvan' hne'
      exact ⟨v, hv, hvan', hne'⟩
    · rintro ⟨v, hv, hvan, hne⟩
      obtain ⟨hvan', hne'⟩ := hpres R⁻¹ hR_inv_tri hdiag_inv_ne v hvan hne
      exact ⟨R⁻¹ᵀ *ᵥ v, Submodule.mem_map.mpr ⟨v, hv, rfl⟩, hvan', hne'⟩
  exact_mod_cast hcast

/-- **Pure test pivot identity (`pure_test_pivot_identity`, `thm:C(3)`, `spectral-main.tex` L11687–11709)**:
for the difference-form basis `M₀ = Matrix.reindex finSumFinEquiv finSumFinEquiv (diffFormMatrix L_row)`
on `X = (x_1, ..., x_k, y_1, ..., y_r)` under slotwise independence `∀ u, IndepOnOrder L_row (slots u).order`:
1. Every difference-form row `𝒞_i` (`i : Fin k`) has `factorPivotCount = 0`!
2. Every `y_j` row (`j : Fin r`) has `factorPivotCount = pivotWidth L_row slots j` (`β_j`)! -/
theorem pure_test_pivot_identity {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k r : ℕ}
    (L_row : Fin k → Fin r → 𝓞 K) (slots : ι_s → MarkingSlot K tree k)
    (hind : ∀ u : ι_s, IndepOnOrder L_row (slots u).order)
    (𝒜_X : TensorAlphabet k) (ord_X : Fin (k + r) ≃ 𝒜_X.Letter)
    (hsym_x : ∀ i : Fin k, 𝒜_X.sym (ord_X (finSumFinEquiv (.inl i))) = ⟨i.val + 1, by omega⟩)
    (hsym_y : ∀ j : Fin r, 𝒜_X.sym (ord_X (finSumFinEquiv (.inr j))) = 0) :
    let M₀ : Matrix (Fin (k + r)) (Fin (k + r)) (𝓞 K) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (diffFormMatrix L_row)
    (∀ i : Fin k, factorPivotCount slots 𝒜_X ord_X true M₀ (finSumFinEquiv (.inl i)) = 0) ∧
    (∀ j : Fin r, factorPivotCount slots 𝒜_X ord_X true M₀ (finSumFinEquiv (.inr j)) =
      pivotWidth L_row slots j) := by
  intro M₀
  let L_K : Matrix (Fin k) (Fin r) K := Matrix.of fun i j => algebraMap (𝓞 K) K (L_row i j)
  let M₀_K : Matrix (Fin (k + r)) (Fin (k + r)) K := M₀.map (algebraMap (𝓞 K) K)
  have hM₀_eq : M₀_K = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-L_K) 0 1) := by
    refine Matrix.ext fun a b => ?_
    simp only [M₀_K, M₀, L_K, diffFormMatrix, Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b <;>
      simp [Matrix.fromBlocks, Matrix.one_apply]
  have hM₀_inv : M₀_K⁻¹ = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 L_K 0 1) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hM₀_eq]
    have hmul :
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K) (-L_K) 0 (1 : Matrix (Fin r) (Fin r) K)) *
          Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K) L_K 0 (1 : Matrix (Fin r) (Fin r) K)) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K) (-L_K) 0 (1 : Matrix (Fin r) (Fin r) K) *
            Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K) L_K 0 (1 : Matrix (Fin r) (Fin r) K)) := by
      simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [hmul, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_one, add_neg_cancel, Matrix.fromBlocks_one]
    ext a b; simp [Matrix.reindex_apply, Matrix.one_apply]
  have hM₀_invT : M₀_K⁻¹ᵀ = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 0 L_Kᵀ 1) := by
    simp only [hM₀_inv, Matrix.transpose_reindex, Matrix.fromBlocks_transpose, Matrix.transpose_one,
      Matrix.transpose_zero]
  -- Characterize EVERY vector `v ∈ factorPivotSpace (slots u) 𝒜_X ord_X true a M₀`!
  have hmem_piv (u : ι_s) (a : ℕ) (v : Fin (k + r) → K) :
      v ∈ factorPivotSpace (slots u) 𝒜_X ord_X true a M₀ ↔
        ∃ c : Fin k → K,
          (∀ i : Fin k, a ≤ (slots u).order i ∨ c i = 0) ∧
          (∀ i : Fin k, v (finSumFinEquiv (.inl i)) = c i) ∧
          (∀ j : Fin r, v (finSumFinEquiv (.inr j)) = ∑ i : Fin k, c i * algebraMap (𝓞 K) K (L_row i j)) := by
    unfold factorPivotSpace
    dsimp only
    change v ∈ (markedSubspace (slots u) 𝒜_X ord_X true a).map M₀_K⁻¹ᵀ.mulVecLin ↔ _
    -- First characterize `markedSubspace`: supported on `{inl i | a ≤ order i}`!
    have hmk_iff (w : Fin (k + r) → K) :
        w ∈ markedSubspace (slots u) 𝒜_X ord_X true a ↔
          (∀ i : Fin k, a ≤ (slots u).order i ∨ w (finSumFinEquiv (.inl i)) = 0) ∧
          (∀ j : Fin r, w (finSumFinEquiv (.inr j)) = 0) := by
      unfold markedSubspace
      rw [ite_eq_left rfl]
      constructor
      · intro hw
        refine Submodule.span_induction ?_ ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
          (fun x y _ _ hx hy => ⟨fun i => by
              rcases hx.1 i with ha | hxi
              · exact Or.inl ha
              · rcases hy.1 i with ha | hyi
                · exact Or.inl ha
                · exact Or.inr (by rw [Pi.add_apply, hxi, hyi, add_zero]),
            fun j => by rw [Pi.add_apply, hx.2 j, hy.2 j, add_zero]⟩)
          (fun s x _ hx => ⟨fun i => (hx.1 i).imp id (fun h => by rw [Pi.smul_apply, h, smul_zero]),
            fun j => by rw [Pi.smul_apply, hx.2 j, smul_zero]⟩) hw
        rintro _ ⟨idx, hidx, rfl⟩
        have hmk : letterMarkedAt (slots u) 𝒜_X a (ord_X idx) := hidx
        cases hidx' : finSumFinEquiv.symm idx with
        | inl i₀ =>
          have heq : idx = finSumFinEquiv (.inl i₀) := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx'
          subst heq
          obtain ⟨hpos, ha⟩ := hmk
          have hsym_val : (𝒜_X.sym (ord_X (finSumFinEquiv (.inl i₀)))).val = i₀.val + 1 :=
            congrArg Fin.val (hsym_x i₀)
          have hord : a ≤ (slots u).order i₀ := by
            have hidx_eq : (⟨(𝒜_X.sym (ord_X (finSumFinEquiv (.inl i₀)))).val - 1, by omega⟩ : Fin k) = i₀ :=
              Fin.ext (by dsimp only; omega)
            rwa [hidx_eq] at ha
          refine ⟨fun i => ?_, fun j => Pi.single_eq_of_ne (finSumFinEquiv.injective.ne Sum.inr_ne_inl) _⟩
          by_cases hi : i = i₀
          · exact Or.inl (hi ▸ hord)
          · exact Or.inr (Pi.single_eq_of_ne (finSumFinEquiv.injective.ne (by simp [hi])) _)
        | inr j₀ =>
          have heq : idx = finSumFinEquiv (.inr j₀) := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx'
          subst heq
          obtain ⟨hpos, _⟩ := hmk
          rw [hsym_y j₀] at hpos; exact (Nat.lt_irrefl 0 hpos).elim
      · rintro ⟨hx, hy⟩
        have hw_sum : w = ∑ i : Fin k, w (finSumFinEquiv (.inl i)) • Pi.single (finSumFinEquiv (.inl i)) (1 : K) := by
          funext idx
          rw [Finset.sum_apply]
          cases hidx : finSumFinEquiv.symm idx with
          | inl i₀ =>
            have heq : idx = finSumFinEquiv (.inl i₀) := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx
            subst heq
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro i _ hi; simp [hi.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          | inr j₀ =>
            have heq : idx = finSumFinEquiv (.inr j₀) := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx
            subst heq
            rw [hy j₀]
            exact (Finset.sum_eq_zero fun i _ => by
              rw [Pi.smul_apply, Pi.single_eq_of_ne (finSumFinEquiv.injective.ne Sum.inr_ne_inl), smul_zero]).symm
        rw [hw_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rcases hx i with ha | h0
        · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨finSumFinEquiv (.inl i), ?_, rfl⟩)
          change letterMarkedAt (slots u) 𝒜_X a (ord_X (finSumFinEquiv (.inl i)))
          have hsym_val : (𝒜_X.sym (ord_X (finSumFinEquiv (.inl i)))).val = i.val + 1 :=
            congrArg Fin.val (hsym_x i)
          refine ⟨by rw [hsym_x i]; exact Nat.succ_pos _, ?_⟩
          have hidx_eq : (⟨(𝒜_X.sym (ord_X (finSumFinEquiv (.inl i)))).val - 1, by omega⟩ : Fin k) = i :=
            Fin.ext (by dsimp only; omega)
          rwa [hidx_eq]
        · rw [h0, zero_smul]; exact Submodule.zero_mem _
    -- Compute `M₀_K⁻¹ᵀ *ᵥ w` explicitly for `w` supported on `Fin k`!
    have hmul_w (w : Fin (k + r) → K) (hy : ∀ j : Fin r, w (finSumFinEquiv (.inr j)) = 0) :
        (∀ i : Fin k, (M₀_K⁻¹ᵀ *ᵥ w) (finSumFinEquiv (.inl i)) = w (finSumFinEquiv (.inl i))) ∧
        (∀ j : Fin r, (M₀_K⁻¹ᵀ *ᵥ w) (finSumFinEquiv (.inr j)) =
          ∑ i : Fin k, w (finSumFinEquiv (.inl i)) * algebraMap (𝓞 K) K (L_row i j)) := by
      rw [hM₀_invT]
      constructor
      · intro i
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
        simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Matrix.one_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [Ne.symm hli]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro j
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
        simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.transpose_apply, L_K, Matrix.of_apply, hy, mul_zero, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    constructor
    · intro hv
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
      obtain ⟨hx, hy⟩ := (hmk_iff w).mp hw
      obtain ⟨h1, h2⟩ := hmul_w w hy
      exact ⟨fun i => w (finSumFinEquiv (.inl i)), hx, h1, h2⟩
    · rintro ⟨c, hc, hvx, hvy⟩
      let w : Fin (k + r) → K := fun idx =>
        match finSumFinEquiv.symm idx with
        | .inl i => c i
        | .inr _ => 0
      have hw : w ∈ markedSubspace (slots u) 𝒜_X ord_X true a :=
        (hmk_iff w).mpr ⟨fun i => by simpa [w] using hc i, fun j => by simp [w]⟩
      refine Submodule.mem_map.mpr ⟨w, hw, ?_⟩
      obtain ⟨h1, h2⟩ := hmul_w w (fun j => by simp [w])
      funext idx
      cases hidx : finSumFinEquiv.symm idx with
      | inl i =>
        have heq : idx = finSumFinEquiv (.inl i) := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx
        subst heq
        change (M₀_K⁻¹ᵀ *ᵥ w) (finSumFinEquiv (.inl i)) = v (finSumFinEquiv (.inl i))
        rw [h1 i, hvx i]; simp [w]
      | inr j =>
        have heq : idx = finSumFinEquiv (.inr j) := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx
        subst heq
        change (M₀_K⁻¹ᵀ *ᵥ w) (finSumFinEquiv (.inr j)) = v (finSumFinEquiv (.inr j))
        rw [h2 j, hvy j]; simp [w]
  -- Deduce BOTH assertions!
  constructor
  · -- Part 1: zero pivots on `Fin k`!
    intro i
    unfold factorPivotCount
    refine Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ ?_
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [lastPivot_eq, ite_eq_right]
    rintro ⟨v, hv, hvan, hne⟩
    obtain ⟨c, hc, hvx, hvy⟩ := (hmem_piv u a v).mp hv
    have hy0 : ∀ j : Fin r, (∑ l : Fin k, c l * algebraMap (𝓞 K) K (L_row l j)) = 0 := by
      intro j
      rw [← hvy j]
      exact hvan (finSumFinEquiv (.inr j)) (show i.val < k + j.val by omega)
    have ha_pos : 0 < a := (Finset.mem_Icc.mp ha).1
    have hind_a : LinearIndependent K (fun l : {l : Fin k // a ≤ (slots u).order l} =>
        rowToField (L_row l.1)) :=
      (hind u).comp (fun l : {l : Fin k // a ≤ (slots u).order l} =>
        (⟨l.1, lt_of_lt_of_le ha_pos l.2⟩ : {l : Fin k // 0 < (slots u).order l}))
        (fun x y h => Subtype.ext (congrArg (Subtype.val : {l : Fin k // 0 < (slots u).order l} → Fin k) h))
    have hlin : ∑ l : {l : Fin k // a ≤ (slots u).order l},
        c l.1 • rowToField (L_row l.1) = 0 := by
      funext j
      rw [Finset.sum_apply, Pi.zero_apply, ← hy0 j]
      have hfilt :
          ∑ l : Fin k, c l * algebraMap (𝓞 K) K (L_row l j) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin k => a ≤ (slots u).order l),
            c l * algebraMap (𝓞 K) K (L_row l j) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun l _ hnot => ?_
        have hnot_le : ¬ a ≤ (slots u).order l := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [(hc l).resolve_left hnot_le, zero_mul]
      rw [hfilt]
      refine Finset.sum_nbij (fun l : {l : Fin k // a ≤ (slots u).order l} => l.1)
        (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun l hl => ⟨⟨l, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hc_zero : c i = 0 := by
      rcases hc i with ha_i | h0
      · exact (Fintype.linearIndependent_iff.mp hind_a) (fun l => c l.1) hlin ⟨i, ha_i⟩
      · exact h0
    exact hne (by rw [hvx i, hc_zero])
  · -- Part 2: `factorPivotCount` on `y_j` equals `pivotWidth L_row slots j`!
    intro j
    unfold factorPivotCount pivotWidth
    refine Finset.sum_congr rfl fun u _ => congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    have hpiv_def : (pivotInd L_row (slots u).order a j : ℝ) =
        (lastPivot (layerSpace L_row (slots u).order a) j : ℝ) := rfl
    rw [hpiv_def, lastPivot_eq, lastPivot_eq]
    have hlayer_span :
        layerSpace L_row (slots u).order a =
        Submodule.span K (Set.range fun i : {i : Fin k // a ≤ (slots u).order i} =>
          rowToField (L_row i.1)) := by
      unfold layerSpace
      congr 1; ext v; simp
    have hiff :
        (∃ v ∈ factorPivotSpace (slots u) 𝒜_X ord_X true a M₀,
          (∀ l > finSumFinEquiv (.inr j), v l = 0) ∧ v (finSumFinEquiv (.inr j)) ≠ 0) ↔
        ∃ y ∈ layerSpace L_row (slots u).order a,
          (∀ j' : Fin r, j < j' → y j' = 0) ∧ y j ≠ 0 := by
      rw [hlayer_span]
      constructor
      · rintro ⟨v, hv, hvan, hne⟩
        obtain ⟨c, hc, _, hvy⟩ := (hmem_piv u a v).mp hv
        let y : Fin r → K := fun j' => ∑ i : Fin k, c i * algebraMap (𝓞 K) K (L_row i j')
        refine ⟨y, ?_, fun j' hj' => by dsimp only [y]; rw [← hvy j']; exact hvan (finSumFinEquiv (.inr j')) (by
            show k + j.val < k + j'.val; omega), by dsimp only [y]; rw [← hvy j]; exact hne⟩
        have hy_sum : y = ∑ i : Fin k, c i • rowToField (L_row i) := by
          funext j'; simp [y, rowToField, Finset.sum_apply]
        rw [hy_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rcases hc i with ha_i | h0
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, ha_i⟩, rfl⟩)
        · rw [h0, zero_smul]; exact Submodule.zero_mem _
      · rintro ⟨y, hy, hvan, hne⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hy
        obtain ⟨c_sub, hc_sub⟩ := hy
        let c : Fin k → K := fun i => if h : a ≤ (slots u).order i then c_sub ⟨i, h⟩ else 0
        have hy_eq (j' : Fin r) : y j' = ∑ i : Fin k, c i * algebraMap (𝓞 K) K (L_row i j') := by
          rw [← hc_sub, Finset.sum_apply]
          have hfilt :
              ∑ i : Fin k, c i * algebraMap (𝓞 K) K (L_row i j') =
              ∑ i ∈ Finset.univ.filter (fun i : Fin k => a ≤ (slots u).order i),
                c i * algebraMap (𝓞 K) K (L_row i j') := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hnot => ?_
            have hnot' : ¬ a ≤ (slots u).order i := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [c, hnot']
          rw [hfilt]
          refine Finset.sum_nbij (fun i : {i : Fin k // a ≤ (slots u).order i} => i.1)
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
            (fun i _ => by simp [c, rowToField, i.2])
        let v : Fin (k + r) → K := fun idx =>
          match finSumFinEquiv.symm idx with
          | .inl i => c i
          | .inr j' => y j'
        have hv_mem : v ∈ factorPivotSpace (slots u) 𝒜_X ord_X true a M₀ :=
          (hmem_piv u a v).mpr ⟨c, fun i => by by_cases h : a ≤ (slots u).order i <;> simp [c, h],
            fun i => by simp [v], fun j' => by simp [v, hy_eq j']⟩
        refine ⟨v, hv_mem, fun l hl => ?_, by simpa [v] using hne⟩
        cases hl' : finSumFinEquiv.symm l with
        | inl i =>
          have heq : l = finSumFinEquiv (.inl i) := (Equiv.symm_apply_eq finSumFinEquiv).mp hl'
          subst heq
          exfalso; have : k + j.val < i.val := hl; omega
        | inr j' =>
          have heq : l = finSumFinEquiv (.inr j') := (Equiv.symm_apply_eq finSumFinEquiv).mp hl'
          subst heq
          simp only [v, Equiv.symm_apply_apply]
          exact hvan j' (by have : k + j.val < k + j'.val := hl; omega)
    simp only [hiff]

/-- **Mixed test zero-pivot identity (`mixed_test_pivot_zero`, `thm:C(4)`, `spectral-main.tex` L11711–11718)**:
for `M_mix = [[M₀, M₀], [0, I_n]]` on `(X, Z)` (`Z` unmarked, i.e., `sym = 0`), every prefix in
the first `n` rows has ZERO intersection with the marked coordinate space, so
`factorPivotCount = 0` on ALL `j : Fin n`! -/
theorem mixed_test_pivot_zero {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k n : ℕ}
    (slots : ι_s → MarkingSlot K tree k)
    (𝒜_XZ : TensorAlphabet k) (ord_XZ : Fin (n + n) ≃ 𝒜_XZ.Letter)
    (hsym_Z : ∀ j : Fin n, 𝒜_XZ.sym (ord_XZ (finSumFinEquiv (.inr j))) = 0)
    (M₀ : Matrix (Fin n) (Fin n) (𝓞 K)) (hdet₀ : IsUnit M₀.det) (j : Fin n) :
    let M_mix : Matrix (Fin (n + n)) (Fin (n + n)) (𝓞 K) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀ M₀ 0 1)
    factorPivotCount slots 𝒜_XZ ord_XZ true M_mix (finSumFinEquiv (.inl j)) = 0 := by
  intro M_mix
  let M₀_K : Matrix (Fin n) (Fin n) K := M₀.map (algebraMap (𝓞 K) K)
  let M_K : Matrix (Fin (n + n)) (Fin (n + n)) K := M_mix.map (algebraMap (𝓞 K) K)
  have hunit₀ : IsUnit M₀_K.det := by
    have hmap : M₀_K.det = algebraMap (𝓞 K) K M₀.det := by
      change ((algebraMap (𝓞 K) K).mapMatrix M₀).det = _; rw [← RingHom.map_det]
    rw [hmap]; exact hdet₀.map _
  have hM_eq : M_K = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀_K M₀_K 0 1) := by
    refine Matrix.ext fun a b => ?_
    simp only [M_K, M_mix, M₀_K, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  have hM_inv : M_K⁻¹ = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀_K⁻¹ (-1) 0 1) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hM_eq]
    have hmul :
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀_K M₀_K 0 (1 : Matrix (Fin n) (Fin n) K)) *
          Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀_K⁻¹ (-1) 0 (1 : Matrix (Fin n) (Fin n) K)) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks M₀_K M₀_K 0 (1 : Matrix (Fin n) (Fin n) K) *
            Matrix.fromBlocks M₀_K⁻¹ (-1) 0 (1 : Matrix (Fin n) (Fin n) K)) := by
      simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [hmul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_neg, Matrix.mul_one,
      neg_add_cancel, neg_zero, zero_add]
    rw [Matrix.mul_nonsing_inv M₀_K hunit₀, Matrix.fromBlocks_one]
    ext a b; simp [Matrix.reindex_apply, Matrix.one_apply]
  have hM_invT : M_K⁻¹ᵀ = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀_K⁻¹ᵀ 0 (-1) 1) := by
    simp only [hM_inv, Matrix.transpose_reindex, Matrix.fromBlocks_transpose, Matrix.transpose_neg,
      Matrix.transpose_one, Matrix.transpose_zero]
  unfold factorPivotCount
  refine Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ ?_
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [lastPivot_eq, ite_eq_right]
  rintro ⟨v, hv, hvan, hne⟩
  unfold factorPivotSpace at hv
  dsimp only at hv
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
  -- Every `w ∈ markedSubspace` vanishes on all `inr l` (since `Z` has `sym = 0`)!
  have hw_Z : ∀ l : Fin n, w (finSumFinEquiv (.inr l)) = 0 := by
    unfold markedSubspace at hw
    rw [ite_eq_left rfl] at hw
    refine Submodule.span_induction ?_ (fun _ => rfl)
      (fun _ _ _ _ hx hy l => by rw [Pi.add_apply, hx l, hy l, add_zero])
      (fun _ _ _ hx l => by rw [Pi.smul_apply, hx l, smul_zero]) hw
    rintro _ ⟨idx, hidx, rfl⟩ l
    have hmk : letterMarkedAt (slots u) 𝒜_XZ a (ord_XZ idx) := hidx
    refine Pi.single_eq_of_ne ?_ _
    intro heq
    subst heq
    obtain ⟨hpos, _⟩ := hmk
    rw [hsym_Z l] at hpos
    exact Nat.lt_irrefl 0 hpos
  -- Therefore `(M_K⁻¹ᵀ *ᵥ w) (inr l) = -w (inl l)` for every `l : Fin n`!
  have hmul_inr (l : Fin n) : (M_K⁻¹ᵀ *ᵥ w) (finSumFinEquiv (.inr l)) = -w (finSumFinEquiv (.inl l)) := by
    rw [hM_invT]
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      hw_Z, mul_zero, Finset.sum_const_zero, add_zero, Matrix.neg_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single l]
    · simp
    · intro c _ hcl; simp [Ne.symm hcl]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Since `v` vanishes on all indices `> inl j` (which includes ALL `inr l`!), `w (inl l) = 0` for all `l`!
  have hw0 : w = 0 := by
    funext idx
    cases hidx : finSumFinEquiv.symm idx with
    | inl l =>
      have heq : idx = finSumFinEquiv (.inl l) := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx
      subst heq
      have h0 : (M_K⁻¹ᵀ *ᵥ w) (finSumFinEquiv (.inr l)) = 0 :=
        hvan (finSumFinEquiv (.inr l)) (show j.val < n + l.val by omega)
      rw [hmul_inr l, neg_eq_zero] at h0
      exact h0
    | inr l =>
      have heq : idx = finSumFinEquiv (.inr l) := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx
      subst heq; exact hw_Z l
  have hv0 : (M_K⁻¹ᵀ.mulVecLin w) (finSumFinEquiv (.inl j)) = 0 := by
    rw [hw0, map_zero, Pi.zero_apply]
  exact hne hv0

/-- **Mixed test Gram-Schmidt approximation (`mixed_test_gamma_approx`, `thm:C(4)`, `spectral-main.tex` L11718–11728)**:
when `S_x ≥ 1` on `X` and `S_Z = exp(-D₀)` on `Z`, for EVERY `M₀ ∈ GL_n(𝓞 K)` and `j : Fin n`,
`0 ≤ gammaJ M_mix (S_x ⊕ exp(-D₀)) (inl j) - gammaJ M₀ S_x j ≤ (e / 2) * log (1 + exp (-2 D₀))`! -/
theorem mixed_test_gamma_approx {n : ℕ} (M₀ : Matrix (Fin n) (Fin n) (𝓞 K)) (hdet₀ : IsUnit M₀.det)
    (S_x : Fin n → ℝ) (hSx : ∀ l, 1 ≤ S_x l) (D₀ : ℝ) (j : Fin n) :
    let M_mix : Matrix (Fin (n + n)) (Fin (n + n)) (𝓞 K) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀ M₀ 0 1)
    let S_mix : Fin (n + n) → ℝ := fun idx =>
      match finSumFinEquiv.symm idx with
      | .inl l => S_x l
      | .inr _ => Real.exp (-D₀)
    0 ≤ gammaJ M_mix S_mix (finSumFinEquiv (.inl j)) - gammaJ M₀ S_x j ∧
      gammaJ M_mix S_mix (finSumFinEquiv (.inl j)) - gammaJ M₀ S_x j ≤
        ((Module.finrank ℚ K : ℝ) / 2) * Real.log (1 + Real.exp (-2 * D₀)) := by
  intro M_mix S_mix
  have hpt (ρ : K →+* ℂ) :
      0 ≤ Real.log (gsDist (M_mix.map fun x => ρ (x : K)) S_mix (finSumFinEquiv (.inl j))) -
          Real.log (gsDist (M₀.map fun x => ρ (x : K)) S_x j) ∧
      Real.log (gsDist (M_mix.map fun x => ρ (x : K)) S_mix (finSumFinEquiv (.inl j))) -
          Real.log (gsDist (M₀.map fun x => ρ (x : K)) S_x j) ≤
        (1 / 2 : ℝ) * Real.log (1 + Real.exp (-2 * D₀)) := by
    let M₀_ρ : Matrix (Fin n) (Fin n) ℂ := M₀.map fun x => ρ (x : K)
    let M_ρ : Matrix (Fin (n + n)) (Fin (n + n)) ℂ := M_mix.map fun x => ρ (x : K)
    have hdet_ne : M₀_ρ.det ≠ 0 := by
      have hmap : M₀_ρ.det = ρ (M₀.det : K) := by
        change ((ρ.comp (algebraMap (𝓞 K) K)).mapMatrix M₀).det = _
        rw [← RingHom.map_det]; rfl
      rw [hmap]
      exact map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective ρ)
        (mem_nonZeroDivisors_of_ne_zero fun h0 => hdet₀.ne_zero (Subtype.ext h0))
    have hgs₀_pos : 0 < gsDist M₀_ρ S_x j :=
      gsDist_pos_of_det_ne_zero hdet_ne (fun l => zero_lt_one.trans_le (hSx l)) j
    -- Key norm comparison for ANY linear combination `c : {i : Fin n // i < j} → ℂ`:
    -- `‖comb_0‖² ≤ ‖comb_mix‖² ≤ (1 + exp(-2 D₀)) * ‖comb_0‖²`!
    have hcomb_norm (c : {i : Fin n // i < j} → ℂ) :
        let v₀ := scaledRow M₀_ρ S_x j + ∑ i : {i : Fin n // i < j}, c i • scaledRow M₀_ρ S_x i.1
        let vm := scaledRow M_ρ S_mix (finSumFinEquiv (.inl j)) +
          ∑ i : {i : Fin n // i < j}, c i • scaledRow M_ρ S_mix (finSumFinEquiv (.inl i.1))
        ‖v₀‖ ^ 2 ≤ ‖vm‖ ^ 2 ∧ ‖vm‖ ^ 2 ≤ (1 + Real.exp (-2 * D₀)) * ‖v₀‖ ^ 2 := by
      intro v₀ vm
      have hvm_inl (l : Fin n) : vm (finSumFinEquiv (.inl l)) = v₀ l := by
        simp only [vm, v₀, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, scaledRow, M_ρ, M_mix, M₀_ρ, S_mix,
          Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.fromBlocks_apply₁₁]
      have hvm_inr (l : Fin n) : vm (finSumFinEquiv (.inr l)) =
          ((Real.exp (-D₀) / S_x l : ℝ) : ℂ) * v₀ l := by
        have hSl_ne : (S_x l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (hSx l)).ne'
        simp only [vm, v₀, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, scaledRow, M_ρ, M_mix, M₀_ρ, S_mix,
          Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.fromBlocks_apply₁₂, Complex.ofReal_div]
        rw [mul_add, Finset.mul_sum]
        congr 1
        · field_simp [hSl_ne]
        · refine Finset.sum_congr rfl fun i _ => by field_simp [hSl_ne]
      have hnorm_split :
          ‖vm‖ ^ 2 = ‖v₀‖ ^ 2 + ∑ l : Fin n, (Real.exp (-D₀) / S_x l) ^ 2 * ‖v₀ l‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          ← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
        simp_rw [hvm_inl, hvm_inr, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rw [hnorm_split]
      constructor
      · linarith [Finset.sum_nonneg (s := Finset.univ)
          (f := fun l : Fin n => (Real.exp (-D₀) / S_x l) ^ 2 * ‖v₀ l‖ ^ 2) (fun _ _ => by positivity)]
      · have hle_sum : ∑ l : Fin n, (Real.exp (-D₀) / S_x l) ^ 2 * ‖v₀ l‖ ^ 2 ≤
            Real.exp (-2 * D₀) * ‖v₀‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
          refine Finset.sum_le_sum fun l _ => ?_
          have h1 : (Real.exp (-D₀) / S_x l) ^ 2 ≤ Real.exp (-2 * D₀) := by
            have hdiv : Real.exp (-D₀) / S_x l ≤ Real.exp (-D₀) :=
              div_le_self (Real.exp_pos _).le (hSx l)
            calc (Real.exp (-D₀) / S_x l) ^ 2
                ≤ (Real.exp (-D₀)) ^ 2 :=
                  pow_le_pow_left₀ (div_nonneg (Real.exp_pos _).le (zero_le_one.trans (hSx l))) hdiv 2
              _ = Real.exp (-2 * D₀) := by rw [sq, ← Real.exp_add]; ring_nf
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        linarith
    -- Every `u ∈ prevRowSpan M_ρ S_mix (inl j)` has the form `∑_{i < j} c i • scaledRow M_ρ S_mix (inl i)`.
    have hprev_iff (u : EuclideanSpace ℂ (Fin (n + n))) :
        u ∈ prevRowSpan M_ρ S_mix (finSumFinEquiv (.inl j)) ↔
          ∃ c : {i : Fin n // i < j} → ℂ,
            u = ∑ i : {i : Fin n // i < j}, c i • scaledRow M_ρ S_mix (finSumFinEquiv (.inl i.1)) := by
      have hspan_eq :
          prevRowSpan M_ρ S_mix (finSumFinEquiv (.inl j)) =
          Submodule.span ℂ (Set.range fun i : {i : Fin n // i < j} =>
            scaledRow M_ρ S_mix (finSumFinEquiv (.inl i.1))) := by
        apply le_antisymm
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨⟨idx, hidx⟩, -, rfl⟩
          have hlt : idx.val < j.val := hidx
          let i : Fin n := ⟨idx.val, hlt.trans j.isLt⟩
          have heq : idx = finSumFinEquiv (.inl i) := Fin.ext rfl
          dsimp only; rw [heq]; exact Submodule.subset_span ⟨⟨i, hlt⟩, rfl⟩
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨⟨i, hi⟩, rfl⟩
          have hlt : finSumFinEquiv (m := n) (n := n) (.inl i) <
              finSumFinEquiv (m := n) (n := n) (.inl j) := hi
          exact Submodule.subset_span ⟨⟨finSumFinEquiv (.inl i), hlt⟩, Set.mem_univ _, rfl⟩
      rw [hspan_eq, Submodule.mem_span_range_iff_exists_fun]
      exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
    -- Lower bound: `gsDist M₀_ρ S_x j ≤ gsDist M_ρ S_mix (inl j)`!
    have hgs_lo : gsDist M₀_ρ S_x j ≤ gsDist M_ρ S_mix (finSumFinEquiv (.inl j)) := by
      have hpmem : -((prevRowSpan M_ρ S_mix (finSumFinEquiv (.inl j))).starProjection
          (scaledRow M_ρ S_mix (finSumFinEquiv (.inl j)))) ∈
            prevRowSpan M_ρ S_mix (finSumFinEquiv (.inl j)) :=
        Submodule.neg_mem _ (Submodule.starProjection_apply_mem _ _)
      obtain ⟨c, hc⟩ := (hprev_iff _).mp hpmem
      have h1 := (hcomb_norm c).1
      have hvm_eq : scaledRow M_ρ S_mix (finSumFinEquiv (.inl j)) +
          ∑ i : {i : Fin n // i < j}, c i • scaledRow M_ρ S_mix (finSumFinEquiv (.inl i.1)) =
          gsVec M_ρ S_mix (finSumFinEquiv (.inl j)) := by
        rw [← hc, gsVec, sub_eq_add_neg]
      have hmin : gsDist M₀_ρ S_x j ≤
          ‖scaledRow M₀_ρ S_x j + ∑ i : {i : Fin n // i < j}, c i • scaledRow M₀_ρ S_x i.1‖ := by
        -- Direct orthogonality: `v₀ = gsVec + (proj + ∑ c i • row i)`!
        let diff := (prevRowSpan M₀_ρ S_x j).starProjection (scaledRow M₀_ρ S_x j) +
          ∑ i : {i : Fin n // i < j}, c i • scaledRow M₀_ρ S_x i.1
        have hdiff_mem : diff ∈ prevRowSpan M₀_ρ S_x j :=
          Submodule.add_mem _ (Submodule.starProjection_apply_mem _ _)
            (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Set.mem_univ _, rfl⟩))
        have horth : inner ℂ (gsVec M₀_ρ S_x j) diff = 0 :=
          inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp
            (Submodule.sub_starProjection_mem_orthogonal _) _ hdiff_mem)
        have hsum_eq : scaledRow M₀_ρ S_x j + ∑ i : {i : Fin n // i < j}, c i • scaledRow M₀_ρ S_x i.1 =
            gsVec M₀_ρ S_x j + diff := by unfold gsVec diff; abel
        rw [hsum_eq]
        have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (gsVec M₀_ρ S_x j) diff horth
        unfold gsDist; nlinarith [norm_nonneg (gsVec M₀_ρ S_x j), norm_nonneg (gsVec M₀_ρ S_x j + diff), sq_nonneg ‖diff‖]
      rw [hvm_eq] at h1
      unfold gsDist at hmin ⊢
      nlinarith [norm_nonneg (gsVec M₀_ρ S_x j), norm_nonneg (gsVec M_ρ S_mix (finSumFinEquiv (.inl j))),
        norm_nonneg (scaledRow M₀_ρ S_x j + ∑ i : {i : Fin n // i < j}, c i • scaledRow M₀_ρ S_x i.1)]
    -- Upper bound: `gsDist M_ρ S_mix (inl j) ≤ √(1 + exp(-2 D₀)) * gsDist M₀_ρ S_x j`!
    have hgs_hi : gsDist M_ρ S_mix (finSumFinEquiv (.inl j)) ≤
        Real.sqrt (1 + Real.exp (-2 * D₀)) * gsDist M₀_ρ S_x j := by
      obtain ⟨c, hc, _⟩ := exists_unique_gsVec_coeffs M₀_ρ hdet_ne S_x (fun l => zero_lt_one.trans_le (hSx l)) j
      have h2 := (hcomb_norm c).2
      rw [← hc] at h2
      let diff := (prevRowSpan M_ρ S_mix (finSumFinEquiv (.inl j))).starProjection
          (scaledRow M_ρ S_mix (finSumFinEquiv (.inl j))) +
        ∑ i : {i : Fin n // i < j}, c i • scaledRow M_ρ S_mix (finSumFinEquiv (.inl i.1))
      have hdiff_mem : diff ∈ prevRowSpan M_ρ S_mix (finSumFinEquiv (.inl j)) :=
        Submodule.add_mem _ (Submodule.starProjection_apply_mem _ _) ((hprev_iff _).mpr ⟨c, rfl⟩)
      have horth : inner ℂ (gsVec M_ρ S_mix (finSumFinEquiv (.inl j))) diff = 0 :=
        inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp
          (Submodule.sub_starProjection_mem_orthogonal _) _ hdiff_mem)
      have hsum_eq : scaledRow M_ρ S_mix (finSumFinEquiv (.inl j)) +
          ∑ i : {i : Fin n // i < j}, c i • scaledRow M_ρ S_mix (finSumFinEquiv (.inl i.1)) =
          gsVec M_ρ S_mix (finSumFinEquiv (.inl j)) + diff := by unfold gsVec diff; abel
      rw [hsum_eq] at h2
      have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (gsVec M_ρ S_mix (finSumFinEquiv (.inl j))) diff horth
      have hgs_sq : (gsDist M_ρ S_mix (finSumFinEquiv (.inl j))) ^ 2 ≤
          (Real.sqrt (1 + Real.exp (-2 * D₀)) * gsDist M₀_ρ S_x j) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        unfold gsDist; nlinarith [sq_nonneg ‖diff‖]
      nlinarith [norm_nonneg (gsVec M_ρ S_mix (finSumFinEquiv (.inl j))),
        mul_nonneg (Real.sqrt_nonneg (1 + Real.exp (-2 * D₀))) hgs₀_pos.le]
    have hgs_mix_pos : 0 < gsDist M_ρ S_mix (finSumFinEquiv (.inl j)) := hgs₀_pos.trans_le hgs_lo
    constructor
    · exact sub_nonneg.mpr (Real.log_le_log hgs₀_pos hgs_lo)
    · have hlog_hi := Real.log_le_log hgs_mix_pos hgs_hi
      rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' hgs₀_pos.ne', Real.log_sqrt (by positivity)] at hlog_hi
      linarith
  -- Sum `hpt ρ` over all `e` embeddings!
  unfold gammaJ
  rw [← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg fun ρ _ => (hpt ρ).1
  · calc ∑ ρ : K →+* ℂ, _
        ≤ ∑ _ρ : K →+* ℂ, ((1 / 2 : ℝ) * Real.log (1 + Real.exp (-2 * D₀))) :=
          Finset.sum_le_sum fun ρ _ => (hpt ρ).2
      _ = ((Module.finrank ℚ K : ℝ) / 2) * Real.log (1 + Real.exp (-2 * D₀)) := by
          rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul]; ring

end AlgebraicPrelims

/-! ## Section 4 · Two-Flag Polarization & Proposition `prop:C6-bases` (`§7.6`) -/

section PolarizationHelpers

variable {K : Type} [Field K] [NumberField K]

/-- **Bounded-coefficient Cramer combination (`cramer_unit_comb_bounded`)**:
same setup as `TensorSweep.cramer_unit_comb`, additionally returning an explicit uniform embedding
bound `‖σ (c i)‖ ≤ N * N! * B ^ (N + 1)` on every coefficient `c i` when the target `w` also
satisfies `‖σ (w j)‖ ≤ B`. -/
theorem cramer_unit_comb_bounded {ι : Type*} [Fintype ι] {N : ℕ}
    (v : ι → Fin N → 𝓞 K) (w : Fin N → 𝓞 K) {B : ℝ} (hB : 1 ≤ B)
    (hv : ∀ (σ : K →+* ℂ) i j, ‖σ ((v i j : 𝓞 K) : K)‖ ≤ B)
    (hw : ∀ (σ : K →+* ℂ) j, ‖σ ((w j : 𝓞 K) : K)‖ ≤ B)
    (hmem : (fun j => (w j : K)) ∈ Submodule.span K (Set.range fun i j => (v i j : K))) :
    ∃ (d : 𝓞 K) (c : ι → 𝓞 K), d ≠ 0 ∧
      (∀ j, d * w j = ∑ i, c i * v i j) ∧
      (∀ σ : K →+* ℂ, ‖σ (d : K)‖ ≤ (Nat.factorial N : ℝ) * B ^ N) ∧
      (∀ (σ : K →+* ℂ) i, ‖σ (c i : K)‖ ≤ (N : ℝ) * (Nat.factorial N : ℝ) * B ^ (N + 1)) := by
  let vK : ι → Fin N → K := fun i j => (v i j : K)
  let V : Submodule K (Fin N → K) := Submodule.span K (Set.range vK)
  have hex_basis : ∃ (S : Finset ι), LinearIndependent K (fun i : S => vK i.1) ∧
      Submodule.span K (Set.range fun i : S => vK i.1) = V := by
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range vK)
    have hfin : s.Finite := (Set.finite_range vK).subset hs_sub
    let sFin : Finset (Fin N → K) := hfin.toFinset
    have hpick : ∀ x ∈ sFin, ∃ i : ι, vK i = x := fun x hx => hs_sub (hfin.mem_toFinset.mp hx)
    choose pick hpick using hpick
    let S : Finset ι := sFin.attach.image fun x => pick x.1 x.2
    have himg : Set.range (fun i : S => vK i.1) = s := by
      ext y
      constructor
      · rintro ⟨⟨i, hi⟩, rfl⟩
        obtain ⟨⟨x, hx⟩, _, hxi⟩ := Finset.mem_image.mp hi
        change vK i ∈ s
        rw [← hxi, hpick x hx]
        exact hfin.mem_toFinset.mp hx
      · intro hy
        have hx : y ∈ sFin := hfin.mem_toFinset.mpr hy
        refine ⟨⟨pick y hx, Finset.mem_image.mpr ⟨⟨y, hx⟩, Finset.mem_attach _ _, rfl⟩⟩, hpick y hx⟩
    have hinj : Function.Injective (fun i : S => vK i.1) := by
      intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
      obtain ⟨⟨x₁, hx₁⟩, _, h1⟩ := Finset.mem_image.mp hi₁
      obtain ⟨⟨x₂, hx₂⟩, _, h2⟩ := Finset.mem_image.mp hi₂
      have hx : x₁ = x₂ := by rw [← hpick x₁ hx₁, ← hpick x₂ hx₂, h1, h2]; exact heq
      subst hx
      exact Subtype.ext (h1.symm.trans h2)
    refine ⟨S, ?_, by rw [himg, hs_span]⟩
    have hli_range : LinearIndependent K (fun x : s => (x : Fin N → K)) := hs_li
    let e : S ≃ s := Equiv.ofBijective (fun i => ⟨vK i.1, himg ▸ ⟨i, rfl⟩⟩)
      ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        obtain ⟨i, hi⟩ := himg.symm ▸ hy; exact ⟨i, Subtype.ext hi⟩⟩
    exact hli_range.comp e e.injective
  obtain ⟨S, hS_li, hS_span⟩ := hex_basis
  let r : ℕ := S.card
  let eS : Fin r ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let rowsK : Fin r → Fin N → K := fun a => vK (eS a).1
  have hrows_li : LinearIndependent K rowsK := hS_li.comp eS eS.injective
  have hr_le : r ≤ N := by
    have := hrows_li.fintype_card_le_finrank
    simpa [Module.finrank_fin_fun] using this
  have hw_span : (fun j => (w j : K)) ∈ Submodule.span K (Set.range rowsK) := by
    have hrange : Set.range rowsK = Set.range (fun i : S => vK i.1) := by
      ext y; exact ⟨fun ⟨a, ha⟩ => ⟨eS a, ha⟩, fun ⟨i, hi⟩ => ⟨eS.symm i, by simpa [rowsK] using hi⟩⟩
    rw [hrange, hS_span]; exact hmem
  rw [Submodule.mem_span_range_iff_exists_fun] at hw_span
  obtain ⟨αK, hαK⟩ := hw_span
  let A_O : Matrix (Fin r) (Fin N) (𝓞 K) := Matrix.of fun a j => v (eS a).1 j
  let A_K : Matrix (Fin r) (Fin N) K := Matrix.of fun a j => (A_O a j : K)
  have hcol_span : Submodule.span K (Set.range A_K.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hrank_eq : Module.finrank K (Submodule.span K (Set.range A_K.col)) =
        Module.finrank K (Submodule.span K (Set.range A_K.row)) := by
      have h1 : A_K.rank = Module.finrank K (Submodule.span K (Set.range A_K.col)) := by
        rw [Matrix.rank, Matrix.range_mulVecLin]
      have h2 : A_Kᵀ.rank = Module.finrank K (Submodule.span K (Set.range A_K.row)) := by
        rw [Matrix.rank, Matrix.range_mulVecLin]; rfl
      rw [← h1, ← h2, Matrix.rank_transpose]
    rw [hrank_eq, Module.finrank_fin_fun]
    exact finrank_span_eq_card hrows_li |>.trans (Fintype.card_fin r)
  obtain ⟨cols_set, hcols_sub, hcols_span, hcols_li⟩ := exists_linearIndependent K (Set.range A_K.col)
  have hcols_fin : cols_set.Finite := (Set.finite_range A_K.col).subset hcols_sub
  let colsFin : Finset (Fin r → K) := hcols_fin.toFinset
  have hcols_card : colsFin.card = r := by
    let _ : Fintype cols_set := hcols_fin.fintype
    have hspan_top : Submodule.span K (cols_set : Set (Fin r → K)) = ⊤ := hcols_span.trans hcol_span
    have hcard := finrank_span_eq_card hcols_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan_top, finrank_top,
      Module.finrank_fin_fun] at hcard
    have hcoe : Fintype.card cols_set = colsFin.card := by
      rw [← Set.toFinset_card]
      exact congrArg Finset.card (by ext x; simp [colsFin])
    rw [← hcoe]
    exact hcard.symm
  have hpick_col : ∀ x ∈ colsFin, ∃ j : Fin N, A_K.col j = x :=
    fun x hx => hcols_sub (hcols_fin.mem_toFinset.mp hx)
  choose pickCol hpickCol using hpick_col
  let eC : Fin r ≃ colsFin := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcols_card])).symm
  let cols : Fin r → Fin N := fun b => pickCol (eC b).1 (eC b).2
  let B_O : Matrix (Fin r) (Fin r) (𝓞 K) := A_O.submatrix id cols
  let B_K : Matrix (Fin r) (Fin r) K := A_K.submatrix id cols
  have hBK_cols_li : LinearIndependent K B_K.col := by
    have heq : B_K.col = fun b => (eC b).1 := funext fun b => by
      change A_K.col (cols b) = (eC b).1
      exact hpickCol (eC b).1 (eC b).2
    rw [heq]
    let eC' : Fin r ≃ cols_set := eC.trans (Equiv.subtypeEquivRight fun _ => hcols_fin.mem_toFinset)
    exact hcols_li.comp eC' eC'.injective
  have hBK_det_ne : B_K.det ≠ 0 := by
    intro h0
    have hnot_u : ¬ IsUnit B_K := fun hu => (B_K.isUnit_iff_isUnit_det.mp hu).ne_zero h0
    have hcol_top : Submodule.span K (Set.range B_K.col) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hBK_cols_li, Fintype.card_fin, Module.finrank_fin_fun]
    have hsurj : Function.Surjective B_K.mulVecLin := by
      rw [← LinearMap.range_eq_top, Matrix.range_mulVecLin]; exact hcol_top
    exact hnot_u (Matrix.mulVec_surjective_iff_isUnit.mp hsurj)
  let d : 𝓞 K := B_O.det
  have hd_K : (d : K) = B_K.det := by
    change algebraMap (𝓞 K) K B_O.det = B_K.det
    rw [RingHom.map_det]; rfl
  have hd_ne : d ≠ 0 := fun h0 => hBK_det_ne (by rw [← hd_K, h0]; exact map_zero (algebraMap (𝓞 K) K))
  let w_sub_O : Fin r → 𝓞 K := fun b => w (cols b)
  let c_sub : Fin r → 𝓞 K := B_Oᵀ.adjugate *ᵥ w_sub_O
  have hα_cramer : ∀ a : Fin r, (c_sub a : K) = (d : K) * αK a := by
    have hsys : B_Kᵀ *ᵥ αK = fun b => (w_sub_O b : K) := by
      funext b
      have hb := congrFun hαK (cols b)
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, B_K, Matrix.submatrix_apply,
        id_eq, A_K, Matrix.of_apply, A_O, w_sub_O]
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rowsK, vK, mul_comm] using hb
    have hc_K : (fun a => (c_sub a : K)) = B_Kᵀ.adjugate *ᵥ (fun b => (w_sub_O b : K)) := by
      funext a
      change algebraMap (𝓞 K) K (c_sub a) = _
      simp only [c_sub, Matrix.mulVec, dotProduct, map_sum, map_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      have hadj : ((algebraMap (𝓞 K) K).mapMatrix B_Oᵀ.adjugate) = B_Kᵀ.adjugate := by
        rw [RingHom.map_adjugate]; rfl
      exact congrFun (congrFun hadj a) b
    intro a
    have h1 := congrFun hc_K a
    rw [← hsys, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, ← hd_K] at h1
    exact h1
  let c : ι → 𝓞 K := fun i => if h : i ∈ S then c_sub (eS.symm ⟨i, h⟩) else 0
  have hfac_mono : (r.factorial : ℝ) * B ^ r ≤ (N.factorial : ℝ) * B ^ N :=
    mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hr_le)) (pow_le_pow_right₀ hB hr_le)
      (pow_nonneg (zero_le_one.trans hB) r) (Nat.cast_nonneg _)
  refine ⟨d, c, hd_ne, fun j => ?_, fun σ => ?_, fun σ i => ?_⟩
  · apply Subtype.ext
    change algebraMap (𝓞 K) K (d * w j) = algebraMap (𝓞 K) K (∑ i : ι, c i * v i j)
    rw [map_mul, map_sum]
    have hsum_eq : ∑ i : ι, algebraMap (𝓞 K) K (c i * v i j) =
        ∑ a : Fin r, (d : K) * αK a * rowsK a j := by
      have hsupp : ∑ i : ι, algebraMap (𝓞 K) K (c i * v i j) =
          ∑ i ∈ S, algebraMap (𝓞 K) K (c i * v i j) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        simp [c, hi]
      rw [hsupp]
      refine (Finset.sum_nbij (fun a : Fin r => (eS a).1) (fun a _ => (eS a).2)
        (fun a₁ _ a₂ _ h => eS.injective (Subtype.ext h))
        (fun i hi => ⟨eS.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩)
        (fun a _ => ?_)).symm
      rw [map_mul]
      have hc_a : c (eS a).1 = c_sub a := by simp [c, (eS a).2]
      rw [hc_a]
      change (d : K) * αK a * rowsK a j = (c_sub a : K) * (v (eS a).1 j : K)
      rw [hα_cramer a]
    rw [hsum_eq]
    have hj := congrFun hαK j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    change (d : K) * (w j : K) = _
    rw [← hj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  · have hdet_map : σ (d : K) = (B_O.map fun x => σ (x : K)).det := by
      change (σ.comp (algebraMap (𝓞 K) K)) B_O.det = _
      rw [RingHom.map_det]; rfl
    rw [hdet_map]
    have hdet_bd : ‖(B_O.map fun x => σ (x : K)).det‖ ≤ (r.factorial : ℝ) * B ^ r := by
      simpa only [Fintype.card_perm, Fintype.card_fin] using
        norm_det_bound_C (B_O.map fun x => σ (x : K)) (fun a b => hv σ (eS a).1 (cols b))
    exact hdet_bd.trans hfac_mono
  · by_cases hi : i ∈ S
    · simp only [c, dite_eq_left hi]
      let a := eS.symm ⟨i, hi⟩
      change ‖σ (c_sub a : K)‖ ≤ _
      have hsum_c : σ (c_sub a : K) = ∑ b : Fin r, σ (B_Oᵀ.adjugate a b : K) * σ (w_sub_O b : K) := by
        change (σ.comp (algebraMap (𝓞 K) K)) (∑ b : Fin r, B_Oᵀ.adjugate a b * w_sub_O b) = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun b _ => map_mul _ _ _
      rw [hsum_c]
      have hadj_bd (b : Fin r) : ‖σ (B_Oᵀ.adjugate a b : K)‖ ≤ (r.factorial : ℝ) * B ^ r := by
        have hmap_adj : σ (B_Oᵀ.adjugate a b : K) = ((B_Oᵀ.map fun x => σ (x : K)).adjugate) a b := by
          change ((σ.comp (algebraMap (𝓞 K) K)).mapMatrix B_Oᵀ.adjugate) a b = _
          rw [RingHom.map_adjugate]; rfl
        rw [hmap_adj, Matrix.adjugate_apply]
        have hent : ∀ r' c' : Fin r,
            ‖((B_Oᵀ.map fun x => σ (x : K)).updateRow b (Pi.single a 1)) r' c'‖ ≤ B := by
          intro r' c'
          by_cases hr' : r' = b
          · subst hr'; simp only [Matrix.updateRow_self]
            by_cases hc' : c' = a
            · simp [hc', hB]
            · simp [hc', zero_le_one.trans hB]
          · simp only [Matrix.updateRow_ne hr', Matrix.map_apply, Matrix.transpose_apply,
              B_O, Matrix.submatrix_apply, id_eq, A_O, Matrix.of_apply]
            exact hv σ (eS c').1 (cols r')
        simpa only [Fintype.card_perm, Fintype.card_fin] using
          norm_det_bound_C _ hent
      calc ‖∑ b : Fin r, σ (B_Oᵀ.adjugate a b : K) * σ (w_sub_O b : K)‖
          ≤ ∑ b : Fin r, ‖σ (B_Oᵀ.adjugate a b : K)‖ * ‖σ (w_sub_O b : K)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by rw [norm_mul])
        _ ≤ ∑ _b : Fin r, ((r.factorial : ℝ) * B ^ r) * B :=
            Finset.sum_le_sum fun b _ => mul_le_mul (hadj_bd b) (hw σ (cols b)) (norm_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hB) r))
        _ = (r : ℝ) * ((r.factorial : ℝ) * B ^ r) * B := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (N : ℝ) * ((N.factorial : ℝ) * B ^ N) * B := by
            refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hB)
            exact mul_le_mul (Nat.cast_le.mpr hr_le) hfac_mono
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hB) r)) (Nat.cast_nonneg _)
        _ = (N : ℝ) * (N.factorial : ℝ) * B ^ (N + 1) := by rw [pow_succ]; ring
    · simp only [c, dite_eq_right hi, map_zero, norm_zero]
      have hB0 : 0 ≤ B := zero_le_one.trans hB
      positivity

/-- **Exact blank-context invariance across candidates (`finishAt_blank_eq_of_cand`, `§7.6` L11544–11548)**:
at level `g₀`, if two candidate functions agree on all earlier levels `< g₀` and `symOf` assigns
the blank symbol `0` at `levelOf L ⟨g₀, hg₀⟩`, then `finishAt (subprogram ... (g₀ + 1))` produces
the **propositionally identical** `MarkerState`! -/
theorem finishAt_blank_eq_of_cand {Y : Type} [Fintype Y]
    {k e L J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (leaf : Y → LeafPath tree) (shift : LeafPath tree → ℝ)
    (cand₁ cand₂ : Fin L → Fin J) (symOf : Fin L → Fin (k + 1))
    {g₀ : ℕ} (hg₀ : g₀ < L)
    (hprev : ∀ i : Fin g₀,
      cand₁ (levelOf L ⟨i.val, lt_of_lt_of_le i.isLt hg₀.le⟩) =
      cand₂ (levelOf L ⟨i.val, lt_of_lt_of_le i.isLt hg₀.le⟩))
    (hblank : symOf (levelOf L ⟨g₀, hg₀⟩) = 0)
    (a : MarkerState K Y) :
    finishAt (subprogram U leaf shift cand₁ symOf (g₀ + 1)) a =
    finishAt (subprogram U leaf shift cand₂ symOf (g₀ + 1)) a := by
  rw [subprogram_succ U leaf shift cand₁ symOf hg₀,
    subprogram_succ U leaf shift cand₂ symOf hg₀,
    finishAt_append_singleton, finishAt_append_singleton]
  have hsub_eq : subprogram U leaf shift cand₁ symOf g₀ =
      subprogram U leaf shift cand₂ symOf g₀ := by
    unfold subprogram program
    rw [sort_fin_ge_eq_ofFn, List.map_ofFn, List.map_ofFn]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_take, List.length_ofFn] at h1
      have hi_g₀ : i < g₀ := lt_of_lt_of_le h1 (Nat.min_le_left _ _)
      simp only [List.getElem_take, List.getElem_ofFn, Function.comp_apply, atLevel]
      have hce := hprev ⟨i, hi_g₀⟩
      congr 1
  rw [hsub_eq]
  -- At the blank level `l_sel`, `atLevel ... cand₁` and `atLevel ... cand₂` have the exact same `endAt`!
  let l_sel : Fin L := levelOf L ⟨g₀, hg₀⟩
  let r₁ := atLevel U leaf shift cand₁ symOf l_sel
  let r₂ := atLevel U leaf shift cand₂ symOf l_sel
  have hord_eq : r₁.order = r₂.order := rfl
  have hres_eq : ∀ (xs : List (RunKey (LeafPath tree × Fin e) k e)) (st : MarkerState K Y),
      r₁.result xs st = r₂.result xs st := by
    intro xs
    induction xs with
    | nil =>
      intro st
      simp only [CorrectedRoute.result, CorrectedRoute.prepare, CorrectedRoute.write]
      congr 2
      have hsym0 : r₁.symbol.val = 0 := congrArg Fin.val hblank
      have hsym0' : r₂.symbol.val = 0 := congrArg Fin.val hblank
      change BandFamily.install (scaledCompletion st.R r₁.finalPrime.v σ r₁.factor r₁.factor_final)
          (assigned U.Z.P U.Z.t l_sel (cand₁ l_sel) r₁.symbol.val r₁.source r₁.shift ε) =
        BandFamily.install (scaledCompletion st.R r₂.finalPrime.v σ r₂.factor r₂.factor_final)
          (assigned U.Z.P U.Z.t l_sel (cand₂ l_sel) r₂.symbol.val r₂.source r₂.shift ε)
      have hass :
          assigned U.Z.P U.Z.t l_sel (cand₁ l_sel) r₁.symbol.val r₁.source r₁.shift ε =
          assigned U.Z.P U.Z.t l_sel (cand₂ l_sel) r₂.symbol.val r₂.source r₂.shift ε := by
        rw [hsym0, hsym0']
        exact assigned_blank l_sel (cand₁ l_sel) (cand₂ l_sel) r₁.source r₁.shift
      rw [hass]
      rfl
    | cons i xs ih =>
      intro st
      simp only [CorrectedRoute.result]
      exact ih (r₁.After st i)
  have hres_final :
      r₁.result r₁.order (finishAt (subprogram U leaf shift cand₂ symOf g₀) a) =
      r₂.result r₂.order (finishAt (subprogram U leaf shift cand₂ symOf g₀) a) := by
    change r₁.result r₂.order _ = r₂.result r₂.order _
    exact hres_eq r₂.order _
  have hdiv_eq : ∀ (b₁ b₂ : MarkerState K Y) (hb : b₁ = b₂) (sc : Y → 𝓞 K)
      (h1 : ∀ y, sc y ≠ 0) (h2 : ∀ y w, sc y ∣ (b₁.R y).z w)
      (h3 : ∀ y, sc y ≠ 0) (h4 : ∀ y w, sc y ∣ (b₂.R y).z w),
      (⟨b₁.X, b₁.A, divideRows b₁.R sc h1 h2⟩ : MarkerState K Y) =
      ⟨b₂.X, b₂.A, divideRows b₂.R sc h3 h4⟩ := by
    intro b₁ b₂ hb sc _ _ _ _; subst hb; rfl
  exact hdiv_eq _ _ hres_final r₁.scale _ _ _ _

omit [NumberField K] in
/-- **Invertible literal-tap equivalence (`literal_tap_equiv_of_det_ne_zero`, `§7.6` L11426–11428)**:
any integral matrix `A ∈ M_m(𝓞 K)` with `A.det ≠ 0` (invertible over `K`, NOT necessarily unimodular!)
induces an injective map on `Fin m → 𝓞 K`, hence literal taps at a common height `d` on `A *ᵥ f`
equal literal taps at `d` on `f`! -/
theorem literal_tap_equiv_of_det_ne_zero {ι : Type} {u : Ultrafilter ι} (L : Series u)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (𝓞 K)) (hdet : M.det ≠ 0)
    (f : Fin m → X → 𝓞 K) (d : ℝ) :
    (Finset.univ.sup fun j : Fin m =>
      Read.tap (up d) (L := L) (A := fun _ => A) (fun _ x => ∑ l : Fin m, M j l * f l x)) =
    (Finset.univ.sup fun l : Fin m =>
      Read.tap (up d) (L := L) (A := fun _ => A) (fun _ x => f l x)) := by
  have hM_inj : Function.Injective (M.mulVec) := by
    intro v₁ v₂ h
    let M_K : Matrix (Fin m) (Fin m) K := M.map (algebraMap (𝓞 K) K)
    have hdetK : IsUnit M_K.det := by
      have hmap : M_K.det = algebraMap (𝓞 K) K M.det := by
        change ((algebraMap (𝓞 K) K).mapMatrix M).det = _
        rw [← RingHom.map_det]
      rw [hmap]
      exact isUnit_iff_ne_zero.mpr (fun h0 => hdet (by simpa using h0))
    have hK : M_K *ᵥ (fun l => (v₁ l : K)) = M_K *ᵥ (fun l => (v₂ l : K)) := by
      funext j
      have hj := congrArg (algebraMap (𝓞 K) K) (congrFun h j)
      simpa only [Matrix.mulVec, dotProduct, map_sum, map_mul, M_K, Matrix.map_apply] using hj
    have hinv := congrArg (M_K⁻¹ *ᵥ ·) hK
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M_K hdetK,
      Matrix.one_mulVec, Matrix.one_mulVec] at hinv
    funext l
    exact Subtype.ext (congrFun hinv l)
  refine Read.ext fun W z hz => ?_
  rw [World.sees_finset_sup, World.sees_finset_sup]
  simp only [World.sees_tap, hz, true_and]
  constructor
  · intro hM l _
    have hpi : W.At (up d) (fun i w => fun j : Fin m => ∑ r : Fin m, M j r * f r (z i w)) :=
      World.at_pi.mpr fun j => hM j (Finset.mem_univ j)
    refine hpi.of_factors (.of_forall fun i w₁ w₂ heq => ?_)
    have hmul : M *ᵥ (fun r => f r (z i w₁)) = M *ᵥ (fun r => f r (z i w₂)) := heq
    exact congrFun (hM_inj hmul) l
  · intro hf j _
    refine (World.at_sum (d := (Finset.univ : Finset (Fin m)))
      (x := fun l i w => M j l * f l (z i w))
      fun l _ => (hf l (Finset.mem_univ l)).map (fun _ x => M j l * x)).congr
      (.of_forall fun _ => funext fun _ => ?_)
    simp only [Finset.sum_apply]

/-- Reading a frame jet probe pulled back through `T.lit` on a typed `𝓞 K`-valued function `f`. -/
def jetRead {v_p : FinPlace K} {κ : ℝ} {L_mod : ScaledModel v_p κ}
    {P : Prism v_p.resPrime K} {b : Budget v_p.resPrime}
    (T : Frame L_mod.series P b) (I : Sector) (s : Slot v_p.resPrime K) (layer : ℕ)
    (D : Band) (h : ℝ) {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (f : X → 𝓞 K) : Read L_mod.series (fun _ => A) :=
  (((T.jet I s layer (Strip.rect b D h)).pull T.lit).read (fun _ => id)).comap
    (fun _ x => modO (v_p.resPrime.val ^ b.n) (f x))

lemma sees_jetRead {v_p : FinPlace K} {κ : ℝ} {L_mod : ScaledModel v_p κ}
    {P : Prism v_p.resPrime K} {b : Budget v_p.resPrime}
    (T : Frame L_mod.series P b) (I : Sector) (s : Slot v_p.resPrime K) (layer : ℕ)
    (D : Band) (h : ℝ) {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {f : X → 𝓞 K} (hf : A.Typed I f)
    {W : World L_mod.series} {z : W.Val (fun _ => X)} :
    W.Sees (jetRead T I s layer D h f (A := A)) z ↔
      W.Assigns (fun _ => A) z ∧
      W.Has (T.jet I s layer (Strip.rect b D h)).raw (T.push W (fun i w => f (z i w))) := by
  have hmod : A.Typed I (fun x => modO (v_p.resPrime.val ^ b.n) (f x)) := hf.post _
  have hloc : A.Local (Env.atom I (ModO K (v_p.resPrime.val ^ b.n)))
      (fun x => modO (v_p.resPrime.val ^ b.n) (f x)) := Env.local_atom.mpr hmod
  rw [jetRead, World.sees_comap (.of_forall fun _ => hloc), BProbe.sees_read, BProbe.has_pull]
  have hlit_eq : (fun i w => T.lit i (id (modO (v_p.resPrime.val ^ b.n) (f (z i w))))) =
      T.push W (fun i w => f (z i w)) := by
    funext i w
    change (T.literal i) (modO (v_p.resPrime.val ^ b.n) (f (z i w))) =
      (T.literal i) (modO (v_p.resPrime.val ^ b.n) (f (z i w)))
    rfl
  rw [hlit_eq]
  constructor
  · rintro ⟨hz, -, -, hjet⟩; exact ⟨hz, hjet⟩
  · rintro ⟨hz, hjet⟩
    have htyp : W.Typed I (fun i w => modO (v_p.resPrime.val ^ b.n) (f (z i w))) :=
      (World.Assigns.typed hz (Filter.Eventually.of_forall fun _ => hf)).map
        (fun _ x => modO (v_p.resPrime.val ^ b.n) x)
    have hat0 : W.At 0 (fun i w => modO (v_p.resPrime.val ^ b.n) (f (z i w))) :=
      (World.Assigns.zero hz).map (fun _ x => modO (v_p.resPrime.val ^ b.n) (f x))
    have htap0 : W.Has (Probe.tap (I := I) 0) (fun i w => modO (v_p.resPrime.val ^ b.n) (f (z i w))) :=
      World.has_tap.mpr ⟨htyp, hat0⟩
    exact ⟨hz, ⟨World.assigns_atom.mpr ⟨htyp, hat0⟩, htap0, hjet⟩⟩

/-- Convexity (`Read.Interp`) of `jetRead` in the rectangle height `h` (`T.curved_jet` + `Interp.comap`)! -/
theorem read_jet_interp_rect {v_p : FinPlace K} {κ : ℝ} {L_mod : ScaledModel v_p κ}
    {P : Prism v_p.resPrime K} {b : Budget v_p.resPrime}
    (T : Frame L_mod.series P b) (I : Sector) (s : Slot v_p.resPrime K) (layer : ℕ)
    (D : Band) {h₀ h₁ t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hh₀ : 0 ≤ h₀) (hh₁ : 0 ≤ h₁)
    (hen₀ : D.hi * h₀ ≤ b.energy) (hen₁ : D.hi * h₁ ≤ b.energy)
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {f : X → 𝓞 K} (hf : A.Typed I f) :
    Read.Interp t
      (jetRead T I s layer D h₀ f (A := A))
      (jetRead T I s layer D h₁ f (A := A))
      (jetRead T I s layer D ((1 - t) * h₀ + t * h₁) f (A := A)) := by
  have hhm : 0 ≤ (1 - t) * h₀ + t * h₁ :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hh₀) (mul_nonneg ht.1 hh₁)
  have henm : D.hi * ((1 - t) * h₀ + t * h₁) ≤ b.energy := by
    calc D.hi * ((1 - t) * h₀ + t * h₁)
        = (1 - t) * (D.hi * h₀) + t * (D.hi * h₁) := by ring
      _ ≤ (1 - t) * b.energy + t * b.energy :=
          add_le_add (mul_le_mul_of_nonneg_left hen₀ (sub_nonneg.mpr ht.2))
            (mul_le_mul_of_nonneg_left hen₁ ht.1)
      _ = b.energy := by ring
  have hchord : Strip.Chord t (Strip.rect b D h₀) (Strip.rect b D h₁)
      (Strip.rect b D ((1 - t) * h₀ + t * h₁)) := by
    have hf₀ := (Strip.rect_flat hh₀ hen₀).2
    have hf₁ := (Strip.rect_flat hh₁ hen₁).2
    have hfm := (Strip.rect_flat hhm henm).2
    refine ⟨ht, fun r hr => ?_⟩
    rw [hf₀ r hr, hf₁ r hr, hfm r hr]
    by_cases hrD : r ∈ D
    · simp only [D.up_of_mem _ _ hrD, max_eq_right hh₀, max_eq_right hh₁, max_eq_right hhm]
    · simp only [D.up_of_notMem _ _ hrD, mul_zero, add_zero]
  have hcurv : Read.Interp t
      (((T.jet I s layer (Strip.rect b D h₀)).pull T.lit).read (fun _ => id))
      (((T.jet I s layer (Strip.rect b D h₁)).pull T.lit).read (fun _ => id))
      (((T.jet I s layer (Strip.rect b D ((1 - t) * h₀ + t * h₁))).pull T.lit).read (fun _ => id)) :=
    Curved.pull (T.curved_jet I s layer) T.lit hchord (fun _ => id)
  have hloc : A.Local (Env.atom I (ModO K (v_p.resPrime.val ^ b.n)))
      (fun x => modO (v_p.resPrime.val ^ b.n) (f x)) := Env.local_atom.mpr (hf.post _)
  exact hcurv.comap (.of_forall fun _ => hloc)

/-- **Multi-candidate joint convexity averaging (`interp_average_fin`, `§7.6` L11550–11561)**:
on a fixed context `A` with base reading `B`, averaging `J ≥ 1` candidate reading lists
`R_cand c = B ⊔ ⨆_x F c x (h₀ c x + δ c x)` (where every `F c x (h₀ c x) ≤ B`) yields the
combined reading list `R_all = B ⊔ ⨆_{c, x} F c x (h₀ c x + δ c x / J)` at cost at most
`J⁻¹ • ∑ c, (R_cand c).cost`! -/
theorem interp_average_fin {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
    {J : ℕ} (hJ : 0 < J)
    (B : Read L A)
    {ι_item : Fin J → Type*} [∀ c, Fintype (ι_item c)]
    (F : ∀ c : Fin J, ι_item c → ℝ → Read L A)
    (h₀ δ : ∀ c : Fin J, ι_item c → ℝ)
    (hδ_nn : ∀ c x, 0 ≤ δ c x)
    (hF_base : ∀ c x, F c x (h₀ c x) ≤ B)
    (hF_interp : ∀ c x a₁ a₂ t, t ∈ Set.Icc (0 : ℝ) 1 →
      h₀ c x ≤ a₁ → a₁ ≤ h₀ c x + δ c x →
      h₀ c x ≤ a₂ → a₂ ≤ h₀ c x + δ c x →
      Read.Interp t (F c x a₁) (F c x a₂) (F c x ((1 - t) * a₁ + t * a₂))) :
    (B ⊔ Finset.univ.sup fun c : Fin J =>
        Finset.univ.sup fun x : ι_item c => F c x (h₀ c x + δ c x / (J : ℝ))).cost ≤
      ((J : ℝ)⁻¹) • ∑ c : Fin J,
        (B ⊔ Finset.univ.sup fun x : ι_item c => F c x (h₀ c x + δ c x)).cost := by
  let R_cand (c : Fin J) : Read L A :=
    B ⊔ Finset.univ.sup fun x : ι_item c => F c x (h₀ c x + δ c x)
  let R_set (S : Finset (Fin J)) : Read L A :=
    B ⊔ Finset.univ.sup fun c : Fin J =>
      Finset.univ.sup fun x : ι_item c =>
        F c x (h₀ c x + if c ∈ S then δ c x / (S.card : ℝ) else 0)
  have hind : ∀ (m : ℕ), 0 < m → ∀ (S : Finset (Fin J)), S.card = m →
      (R_set S).cost ≤ ((m : ℝ)⁻¹) • ∑ c ∈ S, (R_cand c).cost := by
    intro m hm
    induction m with
    | zero => exact (Nat.lt_irrefl 0 hm).elim
    | succ m ih =>
      intro S hScard
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · obtain ⟨c₀, rfl⟩ := Finset.card_eq_one.mp hScard
        simp only [Finset.sum_singleton, Nat.zero_add, Nat.cast_one, inv_one, one_smul]
        refine Read.cost_mono (sup_le le_sup_left (Finset.sup_le fun c _ => Finset.sup_le fun x _ => ?_))
        by_cases hc : c = c₀
        · subst hc
          simp only [Finset.mem_singleton, ↓reduceIte, Finset.card_singleton, Nat.cast_one, div_one]
          exact le_trans (Finset.le_sup (f := fun x => F c x (h₀ c x + δ c x)) (Finset.mem_univ x))
            le_sup_right
        · simp only [Finset.mem_singleton, hc, ↓reduceIte, add_zero]
          exact (hF_base c x).trans le_sup_left
      · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨c₁, hc₁⟩ := hSne
        let S' := S.erase c₁
        have hS'_card : S'.card = m := by
          rw [Finset.card_erase_of_mem hc₁, hScard, Nat.add_sub_cancel]
        have hS'_ih := ih hm_pos S' hS'_card
        let t : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
        have hmp1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
        have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
          dsimp only [t]; rw [div_le_one hmp1_pos]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)⟩
        have h1mt : 1 - t = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          dsimp only [t]; field_simp [hmp1_pos.ne']; push_cast; ring
        -- Interpolate `R_set S'` (weight `1 - t = m/(m+1)`) and `R_cand c₁` (weight `t = 1/(m+1)`)!
        have hR_c1_eq : R_set {c₁} ≤ R_cand c₁ := by
          refine sup_le le_sup_left (Finset.sup_le fun c _ => Finset.sup_le fun x _ => ?_)
          by_cases hc : c = c₁
          · subst hc
            simp only [Finset.mem_singleton, ↓reduceIte, Finset.card_singleton, Nat.cast_one, div_one]
            exact le_trans (Finset.le_sup (f := fun x => F c x (h₀ c x + δ c x)) (Finset.mem_univ x))
              le_sup_right
          · simp only [Finset.mem_singleton, hc, ↓reduceIte, add_zero]
            exact (hF_base c x).trans le_sup_left
        have hinterp : Read.Interp t (R_set S') (R_set {c₁}) (R_set S) := by
          refine (Read.interp_refl t B).sup ?_
          refine Read.interp_finset_sup fun c _ => Read.interp_finset_sup fun x _ => ?_
          let a₁ := h₀ c x + if c ∈ S' then δ c x / (S'.card : ℝ) else 0
          let a₂ := h₀ c x + if c ∈ ({c₁} : Finset (Fin J)) then δ c x / (({c₁} : Finset (Fin J)).card : ℝ) else 0
          have ha₁_lo : h₀ c x ≤ a₁ := by
            dsimp only [a₁]; split_ifs <;> [exact le_add_of_nonneg_right (div_nonneg (hδ_nn c x) (Nat.cast_nonneg _)); exact le_of_eq (add_zero _).symm]
          have ha₁_hi : a₁ ≤ h₀ c x + δ c x := by
            dsimp only [a₁]
            split_ifs
            · refine add_le_add le_rfl ?_
              rw [hS'_card]
              exact div_le_self (hδ_nn c x) (by exact_mod_cast hm_pos)
            · linarith [hδ_nn c x]
          have ha₂_lo : h₀ c x ≤ a₂ := by
            dsimp only [a₂]; split_ifs <;> [exact le_add_of_nonneg_right (div_nonneg (hδ_nn c x) (Nat.cast_nonneg _)); exact le_of_eq (add_zero _).symm]
          have ha₂_hi : a₂ ≤ h₀ c x + δ c x := by
            dsimp only [a₂]
            split_ifs
            · simp only [Finset.card_singleton, Nat.cast_one, div_one, le_rfl]
            · linarith [hδ_nn c x]
          have hcomb : (1 - t) * a₁ + t * a₂ = h₀ c x + if c ∈ S then δ c x / (S.card : ℝ) else 0 := by
            dsimp only [a₁, a₂]
            rw [hS'_card, hScard, Finset.card_singleton, Nat.cast_one, div_one]
            by_cases hc_eq : c = c₁
            · subst hc_eq
              have hnot : c ∉ S' := Finset.notMem_erase c S
              simp only [hnot, Finset.mem_singleton, hc₁, ↓reduceIte, add_zero]
              dsimp only [t]; ring
            · have hmem_iff : c ∈ S' ↔ c ∈ S := by simp [S', hc_eq]
              have hnot1 : c ∉ ({c₁} : Finset (Fin J)) := by simp [hc_eq]
              by_cases hcS : c ∈ S
              · have hcS' : c ∈ S' := hmem_iff.mpr hcS
                simp only [hcS', hcS, hnot1, ↓reduceIte, add_zero]
                rw [h1mt]
                dsimp only [t]
                field_simp [hm_pos_r.ne', hmp1_pos.ne']
                push_cast; ring
              · have hnotS' : c ∉ S' := fun h => hcS (hmem_iff.mp h)
                simp only [hnotS', hcS, hnot1, ↓reduceIte, add_zero]
                ring
          rw [← hcomb]
          exact hF_interp c x a₁ a₂ t ht_mem ha₁_lo ha₁_hi ha₂_lo ha₂_hi
        have hcost := (hinterp.mono le_rfl hR_c1_eq le_rfl).cost ht_mem
        have hsum_split : ∑ c ∈ S, (R_cand c).cost = (R_cand c₁).cost + ∑ c ∈ S', (R_cand c).cost :=
          (Finset.add_sum_erase S (fun c => (R_cand c).cost) hc₁).symm
        calc (R_set S).cost
            ≤ (1 - t) • (R_set S').cost + t • (R_cand c₁).cost := hcost
          _ ≤ (1 - t) • (((m : ℝ)⁻¹) • ∑ c ∈ S', (R_cand c).cost) + t • (R_cand c₁).cost := by
              refine add_le_add ?_ le_rfl
              exact smul_le_smul_of_nonneg_left hS'_ih (sub_nonneg.mpr ht_mem.2)
          _ = (((m + 1 : ℕ) : ℝ)⁻¹) • ∑ c ∈ S, (R_cand c).cost := by
              rw [hsum_split, smul_add, smul_smul, h1mt]
              have hc1 : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (m : ℝ)⁻¹ = ((m + 1 : ℕ) : ℝ)⁻¹ := by
                field_simp [hm_pos_r.ne', hmp1_pos.ne']
              have hc2 : t = ((m + 1 : ℕ) : ℝ)⁻¹ := by dsimp only [t]; rw [one_div]
              rw [hc1, hc2, add_comm]
  have hall := hind J hJ Finset.univ (by rw [Finset.card_univ, Fintype.card_fin])
  have heq : R_set Finset.univ = B ⊔ Finset.univ.sup fun c : Fin J =>
      Finset.univ.sup fun x : ι_item c => F c x (h₀ c x + δ c x / (J : ℝ)) := by
    simp [R_set]
  rwa [heq] at hall

/-- **Weighted multi-term thermal transfer to zero scale (`background_net_weighted_cold`)**:
if a weighted linear inequality among `Background.net` readings holds in EVERY positive-scale lab
`ScaledModel v κ` for EVERY `κ > 0` with a uniform constant `C` (independent of `κ`), then the
exact same inequality holds at zero scale `P.C`! -/
theorem background_net_weighted_cold [Profiles]
    (P : WindowPrice.System K) (v : FinPlace K)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {X₁ : ι₁ → Type} [∀ i, Finite (X₁ i)] [∀ i, Nonempty (X₁ i)] {A₁ : ∀ i, Env (X₁ i)}
    {X₂ : ι₂ → Type} [∀ j, Finite (X₂ j)] [∀ j, Nonempty (X₂ j)] {A₂ : ∀ j, Env (X₂ j)}
    (R₁ : ∀ i, Background (A₁ i)) (hR₁ : ∀ i, (R₁ i).Approx K)
    (R₂ : ∀ j, Background (A₂ j)) (hR₂ : ∀ j, (R₂ j).Approx K)
    (m₁ : ∀ i, Test K (A₁ i)) (hm₁ : ∀ i, (m₁ i).Pure)
    (m₂ : ∀ j, Test K (A₂ j)) (hm₂ : ∀ j, (m₂ j).Pure)
    (w₁ : ι₁ → ℝ) (hw₁ : ∀ i, 0 ≤ w₁ i)
    (w₂ : ι₂ → ℝ) (hw₂ : ∀ j, 0 ≤ w₂ j)
    (C : ℝ)
    (hlab : ∀ (κ : ℝ) (_ : 0 < κ) (L : ScaledModel v κ),
      ∑ i : ι₁, w₁ i • (((m₁ i).read L ⊔ (R₁ i).read L.series).cost - ((R₁ i).read L.series).cost) ≤
      (∑ j : ι₂, w₂ j • (((m₂ j).read L ⊔ (R₂ j).read L.series).cost - ((R₂ j).read L.series).cost)) +
        Asymptotic.const L.U C) :
    ∑ i : ι₁, w₁ i * (R₁ i).net P.C (m₁ i) ≤
    (∑ j : ι₂, w₂ j * (R₂ j).net P.C (m₂ j)) + C := by
  -- First transfer the inequality to `P.W v κ` at every `κ > 0`!
  have hwarm (κ : ℝ) (hκ : 0 < κ) :
      ∑ i : ι₁, w₁ i * (R₁ i).net (P.W v κ) (m₁ i) ≤
      (∑ j : ι₂, w₂ j * (R₂ j).net (P.W v κ) (m₂ j)) + C := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let W_tot : ℝ := (∑ i : ι₁, w₁ i) + (∑ j : ι₂, w₂ j) + 1
    have hW_pos : 0 < W_tot := by
      have h1 : 0 ≤ ∑ i : ι₁, w₁ i := Finset.sum_nonneg fun i _ => hw₁ i
      have h2 : 0 ≤ ∑ j : ι₂, w₂ j := Finset.sum_nonneg fun j _ => hw₂ j
      dsimp only [W_tot]; linarith
    let δ_a : ℝ := ε / (2 * W_tot)
    have hδ_pos : 0 < δ_a := by positivity
    choose a₁ ha₁ using fun i => hR₁ i δ_a hδ_pos
    choose a₂ ha₂ using fun j => hR₂ j δ_a hδ_pos
    have htrans :
        ∑ i : ι₁, w₁ i * ((P.W v κ).cost (m₁ i + a₁ i) - (P.W v κ).cost (a₁ i)) ≤
        (∑ j : ι₂, w₂ j * ((P.W v κ).cost (m₂ j + a₂ j) - (P.W v κ).cost (a₂ j))) +
          (C + δ_a * ((∑ i : ι₁, w₁ i) + (∑ j : ι₂, w₂ j))) := by
      transfer_price (P.W_transfer v hκ)
      intro L
      have hL := hlab κ hκ L
      have hL_real :
          ∑ i : ι₁, w₁ i * (R₁ i).net L.testPrice (m₁ i) ≤
          (∑ j : ι₂, w₂ j * (R₂ j).net L.testPrice (m₂ j)) + C := by
        rw [← Asymptotic.const_le (u := L.U)]
        convert hL using 1
        · rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← smul_eq_mul, map_smul, Background.const_net (hR₁ i) L (m₁ i)]
        · rw [map_add, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← smul_eq_mul, map_smul, Background.const_net (hR₂ j) L (m₂ j)]
      have h1 : ∑ i : ι₁, w₁ i * (L.testPrice.cost (m₁ i + a₁ i) - L.testPrice.cost (a₁ i)) ≤
          ∑ i : ι₁, w₁ i * ((R₁ i).net L.testPrice (m₁ i) + δ_a) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (by linarith [(abs_le.mp (Background.net_close L.testPrice_at (ha₁ i) (m₁ i))).1]) (hw₁ i)
      have h2 : ∑ j : ι₂, w₂ j * ((R₂ j).net L.testPrice (m₂ j) - δ_a) ≤
          ∑ j : ι₂, w₂ j * (L.testPrice.cost (m₂ j + a₂ j) - L.testPrice.cost (a₂ j)) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (by linarith [(abs_le.mp (Background.net_close L.testPrice_at (ha₂ j) (m₂ j))).2]) (hw₂ j)
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at h1 h2
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    have h1' : ∑ i : ι₁, w₁ i * (R₁ i).net (P.W v κ) (m₁ i) ≤
        ∑ i : ι₁, w₁ i * ((P.W v κ).cost (m₁ i + a₁ i) - (P.W v κ).cost (a₁ i) + δ_a) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (by linarith [(abs_le.mp (Background.net_close (P.W_transfer v hκ) (ha₁ i) (m₁ i))).2]) (hw₁ i)
    have h2' : ∑ j : ι₂, w₂ j * ((P.W v κ).cost (m₂ j + a₂ j) - (P.W v κ).cost (a₂ j)) ≤
        ∑ j : ι₂, w₂ j * ((R₂ j).net (P.W v κ) (m₂ j) + δ_a) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (by linarith [(abs_le.mp (Background.net_close (P.W_transfer v hκ) (ha₂ j) (m₂ j))).1]) (hw₂ j)
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at h1' h2'
    have herr : 2 * (δ_a * ((∑ i : ι₁, w₁ i) + (∑ j : ι₂, w₂ j))) ≤ ε := by
      have hle : (∑ i : ι₁, w₁ i) + (∑ j : ι₂, w₂ j) ≤ W_tot := by dsimp only [W_tot]; linarith
      calc 2 * (δ_a * ((∑ i : ι₁, w₁ i) + (∑ j : ι₂, w₂ j)))
          ≤ 2 * (δ_a * W_tot) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hδ_pos.le) (by norm_num)
        _ = ε := by dsimp only [δ_a]; field_simp [hW_pos.ne']
    linarith
  -- Let `κ ↓ 0` using `background_net_thermal`!
  apply le_of_forall_pos_le_add
  intro ε hε
  let F_fee : ℝ := ∑ i : ι₁, w₁ i * (|(m₁ i).fee| / v.place.weight)
  have hF_nn : 0 ≤ F_fee := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw₁ i) (div_nonneg (abs_nonneg _) v.place.weight_pos.le)
  let κ : ℝ := ε / (F_fee + 1)
  have hκ : 0 < κ := by positivity
  have hw := hwarm κ hκ
  have h1 : ∑ i : ι₁, w₁ i * (R₁ i).net P.C (m₁ i) ≤
      (∑ i : ι₁, w₁ i * (R₁ i).net (P.W v κ) (m₁ i)) + κ * F_fee := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hth := (background_net_thermal (hR₁ i) P v hκ (hm₁ i)).2
    have hfe : (m₁ i).fee / v.place.weight ≤ |(m₁ i).fee| / v.place.weight :=
      div_le_div_of_nonneg_right (le_abs_self _) v.place.weight_pos.le
    have hmul := mul_le_mul_of_nonneg_left (by nlinarith [hκ, hfe] :
      (R₁ i).net P.C (m₁ i) ≤ (R₁ i).net (P.W v κ) (m₁ i) + κ * (|(m₁ i).fee| / v.place.weight)) (hw₁ i)
    linarith
  have h2 : ∑ j : ι₂, w₂ j * (R₂ j).net (P.W v κ) (m₂ j) ≤
      ∑ j : ι₂, w₂ j * (R₂ j).net P.C (m₂ j) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by linarith [(background_net_thermal (hR₂ j) P v hκ (hm₂ j)).1]) (hw₂ j)
  have hκF : κ * F_fee ≤ ε := by
    dsimp only [κ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < F_fee + 1)]
    nlinarith
  linarith

/-- **Bounded integral jet-layer depth matching (`jet_layer_matching_bounded`, `§7.6` L11456–11486)**:
at a single slot `u` and layer `a` on `(M, R)`, combines `SweepPolar.matching_depths`,
`rightMul_lowerTriangular_inv_lastPivot`, and `cramer_unit_comb_bounded` to construct an
upper-triangular integral basis `v_int : Fin N → Fin N → 𝓞 K` and forward depths `w : Fin N → ℝ`
such that:
1. each `v_int i` splits explicitly as an integral combination of marked adjugate rows `w_l`
   (`(R * M)ᵀ *ᵥ w_l = det(R * M) • e_l`, `l` marked at `(u, a)`) plus forward-available basis vectors
   `e_j` (`w i ≤ h j`),
2. `∀ j < i, v_int i j = 0` and `v_int i i ≠ 0` (hence `v_int` is a `K`-basis!),
3. every entry `v_int i j` is uniformly bounded by an explicit polynomial in `N! * B_{RM}^N`, and
4. `∑ i, (w i - h i) / 2 = (∑ j, lastPivot (factorPivotSpace ...) j * (H - h j)) / 2`! -/
theorem jet_layer_matching_bounded
    {tree : GateTree} {k N : ℕ}
    (slot : MarkingSlot K tree k) (𝒜 : TensorAlphabet k) (ord : Fin N ≃ 𝒜.Letter) (layer : ℕ)
    (M R : Matrix (Fin N) (Fin N) (𝓞 K))
    (hM_unit : IsUnit M.det) (hR_tri : R.IsLowerTriangular) (hR_diag : ∀ j, R j j ≠ 0)
    {B_RM : ℝ} (hB_RM : 1 ≤ B_RM)
    (hRM_bd : ∀ (ρ : K →+* ℂ) i j, ‖ρ (((R * M) i j : 𝓞 K) : K)‖ ≤ B_RM)
    (h : Fin N → ℝ) (H : ℝ) (hseq : Antitone h) (hlo : ∀ i, 0 ≤ h i) (hhi : ∀ i, h i ≤ H) :
    let B_adj : ℝ := (Nat.factorial N : ℝ) * B_RM ^ N
    let B_v : ℝ := (2 * (N : ℝ)) * ((N : ℝ) * (Nat.factorial N : ℝ) * B_adj ^ (N + 1)) * B_adj
    ∃ (v_int : Fin N → Fin N → 𝓞 K) (w : Fin N → ℝ)
      (c_mk : Fin N → {l : Fin N // letterMarkedAt slot 𝒜 layer (ord l)} → 𝓞 K)
      (c_av : Fin N → Fin N → 𝓞 K),
      (∀ i, h i ≤ w i ∧ w i ≤ H ∧ (w i - h i) / 2 ∈ Set.Icc (0 : ℝ) (H / 2)) ∧
      (∀ i, v_int i i ≠ 0 ∧ ∀ j < i, v_int i j = 0) ∧
      (∀ i j, h j < w i → c_av i j = 0) ∧
      (∀ i j, v_int i j =
        (∑ l : {l : Fin N // letterMarkedAt slot 𝒜 layer (ord l)},
          c_mk i l * (R * M).adjugate l.1 j) + c_av i j) ∧
      (∀ (ρ : K →+* ℂ) i j, ‖ρ (v_int i j : K)‖ ≤ B_v) ∧
      ∑ i : Fin N, (w i - h i) / 2 =
        (∑ j : Fin N, (lastPivot (factorPivotSpace slot 𝒜 ord true layer M) j : ℝ) * (H - h j)) / 2 := by
  intro B_adj B_v
  let RM : Matrix (Fin N) (Fin N) (𝓞 K) := R * M
  let M_K : Matrix (Fin N) (Fin N) K := M.map (algebraMap (𝓞 K) K)
  let R_K : Matrix (Fin N) (Fin N) K := R.map (algebraMap (𝓞 K) K)
  let RM_K : Matrix (Fin N) (Fin N) K := RM.map (algebraMap (𝓞 K) K)
  have hR_tri_K : R_K.IsLowerTriangular := fun _ _ hlt => by
    simp only [R_K, Matrix.map_apply, hR_tri hlt, map_zero]
  have hR_diag_K : ∀ j, R_K j j ≠ 0 := fun j => by
    simp only [R_K, Matrix.map_apply]
    exact fun h0 => hR_diag j (by simpa using h0)
  have hR_unit : IsUnit R_K.det := by
    rw [R_K.det_of_isLowerTriangular hR_tri_K]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => hR_diag_K j)
  have hM_unit_K : IsUnit M_K.det := by
    have hmap : M_K.det = algebraMap (𝓞 K) K M.det := by
      change ((algebraMap (𝓞 K) K).mapMatrix M).det = _; rw [← RingHom.map_det]
    rw [hmap]; exact hM_unit.map (algebraMap (𝓞 K) K)
  have hRM_eq : RM_K = R_K * M_K := by
    change (algebraMap (𝓞 K) K).mapMatrix (R * M) = _
    rw [map_mul]; rfl
  have hRM_unit : IsUnit RM_K.det := by
    rw [hRM_eq, Matrix.det_mul]; exact hR_unit.mul hM_unit_K
  let V_piv : Submodule K (Fin N → K) := factorPivotSpace slot 𝒜 ord true layer M
  let V_tw : Submodule K (Fin N → K) := V_piv.map R_K⁻¹ᵀ.mulVecLin
  have hpiv_eq : ∀ j : Fin N, lastPivot V_tw j = lastPivot V_piv j :=
    rightMul_lowerTriangular_inv_lastPivot R_K hR_tri_K hR_unit V_piv
  obtain ⟨B_mat, w, hB_prop, hB_sum⟩ := matching_depths V_tw h H hseq hlo hhi
  -- Generators of `V_tw` over `K` are the rows `adj(R * M) l` for marked `l`!
  let Marked := {l : Fin N // letterMarkedAt slot 𝒜 layer (ord l)}
  have hV_tw_span : V_tw = Submodule.span K (Set.range fun l : Marked =>
      fun j : Fin N => ((RM.adjugate l.1 j : 𝓞 K) : K)) := by
    have hRM_inv : RM_K⁻¹ = M_K⁻¹ * R_K⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hRM_eq, Matrix.mul_assoc, ← Matrix.mul_assoc M_K, Matrix.mul_nonsing_inv M_K hM_unit_K,
        Matrix.one_mul, Matrix.mul_nonsing_inv R_K hR_unit]
    have hRM_invT : RM_K⁻¹ᵀ = R_K⁻¹ᵀ * M_K⁻¹ᵀ := by
      rw [hRM_inv, Matrix.transpose_mul]
    have hV_eq : V_tw = (markedSubspace slot 𝒜 ord true layer).map RM_K⁻¹ᵀ.mulVecLin := by
      dsimp only [V_tw, V_piv, factorPivotSpace]
      rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul, ← hRM_invT]
    rw [hV_eq]
    unfold markedSubspace
    rw [ite_eq_left rfl, Submodule.map_span]
    have hdet_ne : RM_K.det ≠ 0 := hRM_unit.ne_zero
    have hadj_row (l : Fin N) :
        (fun j : Fin N => ((RM.adjugate l j : 𝓞 K) : K)) =
        RM_K.det • (RM_K⁻¹ᵀ *ᵥ Pi.single l (1 : K)) := by
      have hadj_K : ((algebraMap (𝓞 K) K).mapMatrix RM.adjugate) = RM_K.adjugate := by
        rw [RingHom.map_adjugate]; rfl
      funext j
      rw [Pi.smul_apply, smul_eq_mul, Matrix.inv_def, Matrix.transpose_smul, Matrix.smul_mulVec,
        Pi.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', ← mul_assoc, mul_inv_cancel₀ hdet_ne, one_mul]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact congrFun (congrFun hadj_K l) j
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
      have heq : RM_K⁻¹ᵀ.mulVecLin (Pi.single l 1) =
          RM_K.det⁻¹ • (fun j => ((RM.adjugate l j : 𝓞 K) : K)) := by
        rw [hadj_row l, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]; rfl
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨l, rfl⟩
      dsimp only
      rw [hadj_row l.1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single l.1 1, ⟨l.1, l.2, rfl⟩, rfl⟩)
  -- Uniform entry bound on `RM.adjugate`:
  have hB_adj_ge1 : 1 ≤ B_adj :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos N) (one_le_pow₀ hB_RM)
  have hadj_bd (ρ : K →+* ℂ) (l j : Fin N) : ‖ρ (RM.adjugate l j : K)‖ ≤ B_adj := by
    have hmap : ρ (RM.adjugate l j : K) = ((RM.map fun x => ρ (x : K)).adjugate) l j := by
      change ((ρ.comp (algebraMap (𝓞 K) K)).mapMatrix RM.adjugate) l j = _
      rw [RingHom.map_adjugate]; rfl
    rw [hmap, Matrix.adjugate_apply]
    have hent : ∀ r' c' : Fin N, ‖((RM.map fun x => ρ (x : K)).updateRow j (Pi.single l 1)) r' c'‖ ≤ B_RM := by
      intro r' c'
      by_cases hr' : r' = j
      · subst hr'; simp only [Matrix.updateRow_self]
        by_cases hc' : c' = l
        · simp [hc', hB_RM]
        · simp [hc', zero_le_one.trans hB_RM]
      · simp only [Matrix.updateRow_ne hr', Matrix.map_apply]; exact hRM_bd ρ r' c'
    simpa only [Fintype.card_perm, Fintype.card_fin] using norm_det_bound_C _ hent
  -- For each `i : Fin N`, apply `cramer_unit_comb_bounded` on prefix `Fin (i.val + 1)` to get bounded integral `v_int i`!
  have hex_i (i : Fin N) :
      ∃ (v_i : Fin N → 𝓞 K) (cm : Marked → 𝓞 K) (ca : Fin N → 𝓞 K),
        v_i i ≠ 0 ∧ (∀ j < i, v_i j = 0) ∧ (∀ j, h j < w i → ca j = 0) ∧
        (∀ j, v_i j = (∑ l : Marked, cm l * RM.adjugate l.1 j) + ca j) ∧
        (∀ (ρ : K →+* ℂ) j, ‖ρ (v_i j : K)‖ ≤ B_v) := by
    let Av := {j : Fin N // w i ≤ h j}
    let gen : Marked ⊕ Av → Fin (i.val + 1) → 𝓞 K
      | .inl l => fun a => RM.adjugate l.1 ⟨a.val, by omega⟩
      | .inr j => fun a => if j.1.val = a.val then 1 else 0
    let targ : Fin (i.val + 1) → 𝓞 K := fun a => if a.val = i.val then 1 else 0
    have hgen_bd (ρ : K →+* ℂ) (x : Marked ⊕ Av) (a : Fin (i.val + 1)) :
        ‖ρ (gen x a : K)‖ ≤ B_adj := by
      cases x with
      | inl l => exact hadj_bd ρ l.1 ⟨a.val, by omega⟩
      | inr j =>
        dsimp only [gen]; split_ifs
        · simp [hB_adj_ge1]
        · simp [zero_le_one.trans hB_adj_ge1]
    have htarg_bd (ρ : K →+* ℂ) (a : Fin (i.val + 1)) : ‖ρ (targ a : K)‖ ≤ B_adj := by
      dsimp only [targ]; split_ifs
      · simp [hB_adj_ge1]
      · simp [zero_le_one.trans hB_adj_ge1]
    -- Show `targ` lies in the `K`-span of `gen` using `(B_mat i i)⁻¹ • B_mat i`!
    have htarg_span : (fun a => (targ a : K)) ∈
        Submodule.span K (Set.range fun x a => (gen x a : K)) := by
      obtain ⟨hne, hlt0, _, _, hmem_sup, _, _⟩ := hB_prop i
      obtain ⟨u_V, hu_V, u_A, hu_A, hu_eq⟩ := Submodule.mem_sup.mp hmem_sup
      rw [hV_tw_span, Submodule.mem_span_range_iff_exists_fun] at hu_V
      obtain ⟨α, hα⟩ := hu_V
      let coef : Marked ⊕ Av → K
        | .inl l => (B_mat i i)⁻¹ * α l
        | .inr j => (B_mat i i)⁻¹ * u_A j.1
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨coef, funext fun a => ?_⟩
      rw [Finset.sum_apply, Fintype.sum_sum_type]
      let idx_a : Fin N := ⟨a.val, by omega⟩
      have h1 : (∑ l : Marked, (coef (.inl l) • fun a' : Fin (i.val + 1) => (gen (.inl l) a' : K)) a) =
          (B_mat i i)⁻¹ * u_V idx_a := by
        rw [← hα, Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by
          simp only [coef, Pi.smul_apply, smul_eq_mul, gen, idx_a]; ring
      have h2 : (∑ j : Av, (coef (.inr j) • fun a' : Fin (i.val + 1) => (gen (.inr j) a' : K)) a) =
          (B_mat i i)⁻¹ * u_A idx_a := by
        by_cases ha_av : w i ≤ h idx_a
        · rw [Finset.sum_eq_single (⟨idx_a, ha_av⟩ : Av)]
          · simp [coef, gen, idx_a]
          · intro j _ hj
            have hne_val : j.1.val ≠ a.val := fun hv => hj (Subtype.ext (Fin.ext hv))
            simp [coef, gen, hne_val]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have huA0 : u_A idx_a = 0 := hu_A idx_a (lt_of_not_ge ha_av)
          rw [huA0, mul_zero]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne_val : j.1.val ≠ a.val := fun hv => ha_av (by
            have : j.1 = idx_a := Fin.ext hv
            exact this ▸ j.2)
          simp [coef, gen, hne_val]
      rw [h1, h2, ← mul_add]
      have hsum_u := congrFun hu_eq idx_a
      rw [Pi.add_apply] at hsum_u
      rw [hsum_u]
      by_cases hai : a.val = i.val
      · have hidx_eq : idx_a = i := Fin.ext hai
        rw [hidx_eq, inv_mul_cancel₀ hne]
        simp [targ, hai]
      · have hlt : idx_a < i := lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt) (fun h => hai (congrArg Fin.val h))
        rw [hlt0 idx_a hlt, mul_zero]
        simp [targ, hai]
    obtain ⟨d_i, c_i, hd_ne, hd_eq, _, hc_bd⟩ :=
      cramer_unit_comb_bounded gen targ hB_adj_ge1 hgen_bd htarg_bd htarg_span
    let cm : Marked → 𝓞 K := fun l => c_i (.inl l)
    let ca : Fin N → 𝓞 K := fun j => if hj : w i ≤ h j then c_i (.inr ⟨j, hj⟩) else 0
    let v_i : Fin N → 𝓞 K := fun j => (∑ l : Marked, cm l * RM.adjugate l.1 j) + ca j
    have hv_prefix (a : Fin (i.val + 1)) : v_i ⟨a.val, by omega⟩ = d_i * targ a := by
      have he := hd_eq a
      rw [Fintype.sum_sum_type] at he
      rw [he]
      dsimp only [v_i, cm, ca, gen]
      congr 1
      by_cases ha_av : w i ≤ h ⟨a.val, by omega⟩
      · simp only [dite_eq_left ha_av]
        symm
        rw [Finset.sum_eq_single (⟨⟨a.val, by omega⟩, ha_av⟩ : Av)]
        · simp
        · intro j _ hj
          have hne_v : j.1.val ≠ a.val := fun hv => hj (Subtype.ext (Fin.ext hv))
          simp [hne_v]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [dite_eq_right ha_av]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne_v : j.1.val ≠ a.val := fun hv => ha_av (by
          have : j.1 = ⟨a.val, by omega⟩ := Fin.ext hv
          exact this ▸ j.2)
        simp [hne_v]
    refine ⟨v_i, cm, ca, ?_, ?_, ?_, fun _ => rfl, fun ρ j => ?_⟩
    · have h1 := hv_prefix ⟨i.val, Nat.lt_succ_self _⟩
      simp only [Fin.eta, targ, ↓reduceIte, mul_one] at h1
      rw [h1]; exact hd_ne
    · intro j hj
      have h1 := hv_prefix ⟨j.val, Nat.lt_succ_of_lt hj⟩
      have hne_val : j.val ≠ i.val := Nat.ne_of_lt hj
      simp only [Fin.eta, targ, hne_val, ↓reduceIte, mul_zero] at h1
      exact h1
    · intro j hj; simp [ca, not_le.mpr hj]
    · -- Bound `‖ρ (v_i j)‖ ≤ B_v`!
      have hi1_le : i.val + 1 ≤ N := i.isLt
      have hc_le (x : Marked ⊕ Av) :
          ‖ρ (c_i x : K)‖ ≤ (N : ℝ) * (Nat.factorial N : ℝ) * B_adj ^ (N + 1) := by
        refine (hc_bd ρ x).trans ?_
        refine mul_le_mul ?_ (pow_le_pow_right₀ hB_adj_ge1 (Nat.add_le_add_right hi1_le 1))
          (pow_nonneg (zero_le_one.trans hB_adj_ge1) _) (by positivity)
        exact mul_le_mul (Nat.cast_le.mpr hi1_le) (Nat.cast_le.mpr (Nat.factorial_le hi1_le))
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hca_le : ‖ρ (ca j : K)‖ ≤ (N : ℝ) * (Nat.factorial N : ℝ) * B_adj ^ (N + 1) := by
        dsimp only [ca]; split_ifs with hj
        · exact hc_le (.inr ⟨j, hj⟩)
        · simp only [map_zero, norm_zero]
          have h0 : 0 ≤ B_adj := zero_le_one.trans hB_adj_ge1
          positivity
      have hsum_v : ρ (v_i j : K) = (∑ l : Marked, ρ (cm l : K) * ρ (RM.adjugate l.1 j : K)) + ρ (ca j : K) := by
        change (ρ.comp (algebraMap (𝓞 K) K)) ((∑ l : Marked, cm l * RM.adjugate l.1 j) + ca j) = _
        rw [map_add, map_sum]
        congr 1
        exact Finset.sum_congr rfl fun l _ => map_mul _ _ _
      rw [hsum_v]
      have hcard_mk : (Fintype.card Marked : ℝ) ≤ (N : ℝ) := by
        have hle : Fintype.card Marked ≤ N := by
          simpa only [Fintype.card_fin] using
            Fintype.card_subtype_le (fun l : Fin N => letterMarkedAt slot 𝒜 layer (ord l))
        exact_mod_cast hle
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
        have : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
        exact_mod_cast this
      let M_c := (N : ℝ) * (Nat.factorial N : ℝ) * B_adj ^ (N + 1)
      have hMc_nn : 0 ≤ M_c := by
        have h0 : 0 ≤ B_adj := zero_le_one.trans hB_adj_ge1; positivity
      have h1 : ‖∑ l : Marked, ρ (cm l : K) * ρ (RM.adjugate l.1 j : K)‖ ≤ (N : ℝ) * M_c * B_adj := by
        calc ‖∑ l : Marked, ρ (cm l : K) * ρ (RM.adjugate l.1 j : K)‖
            ≤ ∑ l : Marked, ‖ρ (cm l : K)‖ * ‖ρ (RM.adjugate l.1 j : K)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => by rw [norm_mul])
          _ ≤ ∑ _l : Marked, M_c * B_adj :=
              Finset.sum_le_sum fun l _ => mul_le_mul (hc_le (.inl l)) (hadj_bd ρ l.1 j) (norm_nonneg _) hMc_nn
          _ = (Fintype.card Marked : ℝ) * (M_c * B_adj) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ (N : ℝ) * (M_c * B_adj) :=
              mul_le_mul_of_nonneg_right hcard_mk (mul_nonneg hMc_nn (zero_le_one.trans hB_adj_ge1))
          _ = (N : ℝ) * M_c * B_adj := by ring
      have h2 : ‖ρ (ca j : K)‖ ≤ (N : ℝ) * M_c * B_adj := by
        calc ‖ρ (ca j : K)‖ ≤ M_c := hca_le
          _ = 1 * M_c * 1 := by ring
          _ ≤ (N : ℝ) * M_c * B_adj :=
              mul_le_mul (mul_le_mul_of_nonneg_right hN1 hMc_nn) hB_adj_ge1 zero_le_one
                (mul_nonneg (Nat.cast_nonneg _) hMc_nn)
      calc ‖(∑ l : Marked, ρ (cm l : K) * ρ (RM.adjugate l.1 j : K)) + ρ (ca j : K)‖
          ≤ ‖∑ l : Marked, ρ (cm l : K) * ρ (RM.adjugate l.1 j : K)‖ + ‖ρ (ca j : K)‖ := norm_add_le _ _
        _ ≤ (N : ℝ) * M_c * B_adj + (N : ℝ) * M_c * B_adj := add_le_add h1 h2
        _ = B_v := by dsimp only [B_v, M_c]; ring
  choose v_int c_mk c_av hne_i hlt_i hca_i hdecomp_i hbd_i using hex_i
  refine ⟨v_int, w, c_mk, c_av, fun i => ⟨(hB_prop i).2.2.1, (hB_prop i).2.2.2.1, (hB_prop i).2.2.2.2.2.2⟩,
    fun i => ⟨hne_i i, hlt_i i⟩, hca_i, hdecomp_i, fun ρ i j => hbd_i i ρ j, ?_⟩
  rw [hB_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by rw [hpiv_eq j]

/-- **Residue-place depth matching lifted to `𝓞 K` (`res_place_matching_lifted`, `§7.6` L11487–11493)**:
at a split prime place `v ∈ pPlaces K (Q_pr j₀)` where `R` is lower-triangular with `R j j = Q_pr j`
(distinct primes `Q_pr`), combines `leftKer_lowerTriangular_lastPivot` and `SweepPolar.matching_depths`
over `Res v` to construct lifted rows `v_res : Fin N → Fin N → 𝓞 K` and forward depths `w : Fin N → ℝ`
such that:
1. each `Res.red v ∘ v_res i` is the sum of a left-kernel vector of `(R mod v)` and a forward-available
   vector supported on `{j | w i ≤ h j}`,
2. `Res.red v ∘ v_res` is upper-triangular with nonzero diagonal over `Res v` (hence a `Res v`-basis!), and
3. `∑ i, (w i - h i) / 2 = (H - h j₀) / 2`! -/
theorem res_place_matching_lifted {N : ℕ}
    (R : Matrix (Fin N) (Fin N) (𝓞 K)) (hR_tri : R.IsLowerTriangular)
    (Q_pr : Fin N → Nat.Primes) (hQ_inj : Function.Injective Q_pr)
    (hR_diag : ∀ j, R j j = ((Q_pr j).val : 𝓞 K))
    (j₀ : Fin N) (v : FinPlace K) (hv : v ∈ pPlaces K (Q_pr j₀).val)
    (h : Fin N → ℝ) (H : ℝ) (hseq : Antitone h) (hlo : ∀ i, 0 ≤ h i) (hhi : ∀ i, h i ≤ H) :
    let R_v : Matrix (Fin N) (Fin N) (OAI.NumberTheory.Beal.Width.Res v) :=
      R.map (OAI.NumberTheory.Beal.Width.Res.red v)
    ∃ (v_res : Fin N → Fin N → 𝓞 K) (w : Fin N → ℝ)
      (v_ker v_av : Fin N → Fin N → 𝓞 K),
      (∀ i, h i ≤ w i ∧ w i ≤ H ∧ (w i - h i) / 2 ∈ Set.Icc (0 : ℝ) (H / 2)) ∧
      (∀ i, OAI.NumberTheory.Beal.Width.Res.red v (v_res i i) ≠ 0 ∧
        ∀ j < i, OAI.NumberTheory.Beal.Width.Res.red v (v_res i j) = 0) ∧
      (∀ i, (fun j => OAI.NumberTheory.Beal.Width.Res.red v (v_ker i j)) ᵥ* R_v = 0) ∧
      (∀ i j, h j < w i → v_av i j = 0) ∧
      (∀ i j, OAI.NumberTheory.Beal.Width.Res.red v (v_res i j) =
        OAI.NumberTheory.Beal.Width.Res.red v (v_ker i j) +
          OAI.NumberTheory.Beal.Width.Res.red v (v_av i j)) ∧
      ∑ i : Fin N, (w i - h i) / 2 = (H - h j₀) / 2 := by
  intro R_v
  let F_v := OAI.NumberTheory.Beal.Width.Res v
  let red := OAI.NumberTheory.Beal.Width.Res.red v
  have hRv_tri : R_v.IsLowerTriangular := fun _ _ hlt => by
    simp only [R_v, Matrix.map_apply, hR_tri hlt, map_zero]
  have hRv_j0 : R_v j₀ j₀ = 0 := by
    simp only [R_v, Matrix.map_apply, hR_diag j₀]
    rw [OAI.NumberTheory.Beal.Width.Res.red_eq_zero, ← mem_pPlaces.mp hv]
    exact v.resPrime_mem
  have hRv_ne (l : Fin N) (hl : l ≠ j₀) : R_v l l ≠ 0 := by
    simp only [R_v, Matrix.map_apply, hR_diag l]
    intro h0
    have hmem : ((Q_pr l).val : 𝓞 K) ∈ v.asIdeal := (OAI.NumberTheory.Beal.Width.Res.red_eq_zero v).mp h0
    have hdvd : v.resPrime.val ∣ (Q_pr l).val := (v.natCast_mem (Q_pr l).val).mp hmem
    rw [mem_pPlaces.mp hv] at hdvd
    have heq := (Nat.prime_dvd_prime_iff_eq (Q_pr j₀).property (Q_pr l).property).mp hdvd
    exact hl (hQ_inj (Subtype.ext heq.symm))
  have hlk := leftKer_lowerTriangular_lastPivot R_v hRv_tri j₀ hRv_j0 hRv_ne
  let V_v : Submodule F_v (Fin N → F_v) :=
    { carrier := {x | x ᵥ* R_v = 0}
      add_mem' := fun {x y} hx hy => by
        change x ᵥ* R_v = 0 at hx; change y ᵥ* R_v = 0 at hy; change (x + y) ᵥ* R_v = 0
        rw [Matrix.add_vecMul, hx, hy, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c {x} hx => by
        change x ᵥ* R_v = 0 at hx; change (c • x) ᵥ* R_v = 0
        rw [Matrix.smul_vecMul, hx, smul_zero] }
  obtain ⟨B_v, w, hB_prop, hB_sum⟩ := matching_depths V_v h H hseq hlo hhi
  have hex_lift (i : Fin N) :
      ∃ (vk va : Fin N → 𝓞 K),
        ((fun j => red (vk j)) ᵥ* R_v = 0) ∧
        (∀ j, h j < w i → va j = 0) ∧
        (∀ j, red (vk j) + red (va j) = B_v i j) := by
    obtain ⟨u_k, hu_k, u_a, hu_a, hu_eq⟩ := Submodule.mem_sup.mp (hB_prop i).2.2.2.2.1
    choose lift_k hlift_k using fun j => OAI.NumberTheory.Beal.Width.Res.red_surjective v (u_k j)
    choose lift_a hlift_a using fun j => OAI.NumberTheory.Beal.Width.Res.red_surjective v (u_a j)
    let va : Fin N → 𝓞 K := fun j => if h j < w i then 0 else lift_a j
    refine ⟨lift_k, va, ?_, fun j hj => by simp [va, hj], fun j => ?_⟩
    · have heq : (fun j => red (lift_k j)) = u_k := funext hlift_k
      rw [heq]; exact hu_k
    · have hva : red (va j) = u_a j := by
        dsimp only [va]; split_ifs with hj
        · rw [map_zero, (hu_a j hj).symm]
        · exact hlift_a j
      rw [hlift_k j, hva]
      exact congrFun hu_eq j
  choose v_ker v_av hker_i hav_i hsum_i using hex_lift
  let v_res : Fin N → Fin N → 𝓞 K := fun i j => v_ker i j + v_av i j
  refine ⟨v_res, w, v_ker, v_av,
    fun i => ⟨(hB_prop i).2.2.1, (hB_prop i).2.2.2.1, (hB_prop i).2.2.2.2.2.2⟩,
    fun i => ⟨by
      have h1 : red (v_res i i) = B_v i i := by rw [map_add]; exact hsum_i i i
      rw [h1]; exact (hB_prop i).1,
      fun j hj => by
      have h1 : red (v_res i j) = B_v i j := by rw [map_add]; exact hsum_i i j
      rw [h1]; exact (hB_prop i).2.1 j hj⟩,
    hker_i, hav_i, fun i j => map_add red (v_ker i j) (v_av i j), ?_⟩
  rw [hB_sum]
  congr 1
  have hlk1 : ∀ l : Fin N, (lastPivot V_v l : ℝ) = if l = j₀ then 1 else 0 := hlk.1
  simp_rw [hlk1]
  rw [Finset.sum_eq_single j₀]
  · simp
  · intro l _ hlj; simp [hlj]
  · intro h; exact (h (Finset.mem_univ _)).elim

end PolarizationHelpers

section TwoFlagPolarization

variable {K : Type} [Field K] [NumberField K]

lemma assigns_map_const {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
    {X Y : Type} {A : Env X} {B : Env Y} {z : W.Val (fun _ => X)}
    (hz : W.Assigns (fun _ => A) z) (f : X → Y) (hf : A.Local B f) :
    W.Assigns (fun _ => B) (fun i w => f (z i w)) :=
  @World.Assigns.map ι u L W (fun _ => X) (fun _ => Y) (fun _ => A) (fun _ => B) z hz
    (fun _ => f) (Filter.Eventually.of_forall fun _ => hf)

lemma assigns_map_lab [Profiles] {v : FinPlace K} {κ : ℝ} (L_mod : ScaledModel v κ)
    {W : World L_mod.series} {X Y : Type} {A : Env X} {B : Env Y} {z : W.Val (fun _ => X)}
    (hz : W.Assigns (fun _ => A) z) (f : X → Y) (hf : A.Local B f) :
    W.Assigns (fun _ => B) (fun i w => f (z i w)) :=
  @World.Assigns.map L_mod.ι L_mod.U L_mod.series W (fun _ => X) (fun _ => Y)
    (fun _ => A) (fun _ => B) z hz (fun _ => f) (Filter.Eventually.of_forall fun _ => hf)

lemma sees_comap_lab [Profiles] {v : FinPlace K} {κ : ℝ} (L_mod : ScaledModel v κ)
    {W : World L_mod.series} {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y} (f : Y → X) (hf : B.Local A f)
    {R : Read L_mod.series (fun _ => A)} {z : W.Val (fun _ => Y)} :
    W.Sees (R.comap (B := fun _ => B) (fun _ => f)) z ↔
      W.Assigns (fun _ => B) z ∧ W.Sees R (fun i w => f (z i w)) :=
  World.sees_comap (L := L_mod.series) (f := fun _ => f) (Filter.Eventually.of_forall fun _ => hf)

lemma comap_sup_lab [Profiles] {v : FinPlace K} {κ : ℝ} (L_mod : ScaledModel v κ)
    {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y} (f : Y → X) (hf : B.Local A f)
    (R S : Read L_mod.series (fun _ => A)) :
    (R ⊔ S).comap (B := fun _ => B) (fun _ => f) =
      R.comap (B := fun _ => B) (fun _ => f) ⊔ S.comap (B := fun _ => B) (fun _ => f) :=
  Read.comap_sup (L := L_mod.series) (f := fun _ => f) (Filter.Eventually.of_forall fun _ => hf) R S

lemma comap_comap_lab [Profiles] {v : FinPlace K} {κ : ℝ} (L_mod : ScaledModel v κ)
    {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
    {A : Env X} {B : Env Y} {C : Env Z} (f : Y → X) (g : Z → Y)
    (hf : B.Local A f) (hg : C.Local B g) (R : Read L_mod.series (fun _ => A)) :
    (R.comap (B := fun _ => B) (fun _ => f)).comap (B := fun _ => C) (fun _ => g) =
      R.comap (B := fun _ => C) (fun _ z => f (g z)) :=
  Read.comap_comap (L := L_mod.series) (f := fun _ => f) (g := fun _ => g)
    (Filter.Eventually.of_forall fun _ => hf) (Filter.Eventually.of_forall fun _ => hg) R

lemma at_sum_lab [Profiles] {v : FinPlace K} {κ : ℝ} (L_mod : ScaledModel v κ)
    {Y : Type} [AddCommMonoid Y] {α : Type*} (s : Finset α)
    {W : World L_mod.series} {a : Plane}
    (f : α → W.Val (fun _ => Y)) (h : ∀ j ∈ s, W.At a (f j)) :
    W.At a (fun i w => ∑ j ∈ s, f j i w) := by
  have h1 := World.at_sum (W := W) (a := a) (x := f) (d := s) h
  exact h1.congr (.of_forall fun i => funext fun w => by simp [Finset.sum_apply])

lemma env_typed_finset_sum {X Y : Type} [AddCommMonoid Y] {A : Env X} {I : Sector}
    {α : Type*} (s : Finset α) (f : α → X → Y) (hf : ∀ j ∈ s, A.Typed I (f j)) :
    A.Typed I (fun x => ∑ j ∈ s, f j x) :=
  fun _ _ hxy => Finset.sum_congr rfl fun j hj => hf j hj hxy

lemma assigns_typed_lab [Profiles] {v : FinPlace K} {κ : ℝ} (L_mod : ScaledModel v κ)
    {X Y : Type} {A : Env X} {I : Sector} {W : World L_mod.series} {z : W.Val (fun _ => X)}
    (hz : W.Assigns (fun _ => A) z) (f : X → Y) (hf : A.Typed I f) :
    W.Typed I (fun i w => f (z i w)) :=
  World.Assigns.typed hz (.of_forall fun _ => hf)

/-- Transport of `MarkerState` and `Period.Run` across propositional equality and `HEq`,
producing plain `Equiv`s on state and run environments with zero `cast` leakage downstream. -/
lemma run_eq_of_heq [Profiles] {tree : GateTree} {I : Sector} {η : ℝ} {q n : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle tree η I} {H : ℝ}
    {s₁ s₂ : TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin n)} (hs : s₁ = s₂)
    {B₁ B₂ : LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K)} (hB : B₁ = B₂)
    (r₁ : TwoBand.Calibration.Period.Run s₁.A δ ta H
      (TwoBand.Calibration.Period.input δ s₁.R (fun p d => (p, d)) B₁))
    (r₂ : TwoBand.Calibration.Period.Run s₂.A δ ta H
      (TwoBand.Calibration.Period.input δ s₂.R (fun p d => (p, d)) B₂))
    (hr : HEq r₁ r₂) :
    ∃ (eX : s₁.X ≃ s₂.X) (eU : r₁.U ≃ r₂.U),
      s₁.A.IsIso s₂.A eX ∧ r₁.E.IsIso r₂.E eU ∧
      (∀ x u k_q, (r₁.y (x, u)).coeff k_q = (r₂.y (eX x, eU u)).coeff k_q) ∧
      (∀ {ι' : Type} {u : Ultrafilter ι'} (L : Series u) (s : ℝ),
        r₁.C.read L s = (r₂.C.read L s).comap (B := fun _ => s₁.A.prod r₁.E)
          (fun _ w => (eX w.1, eU w.2))) ∧
      (∀ {v : FinPlace K} {κ : ℝ} (L_mod : ScaledModel v κ) [L_mod.WindowLaws] (T_M : ℝ),
        (TwoBand.Calibration.Period.before s₁.R T_M).read L_mod =
          ((TwoBand.Calibration.Period.before s₂.R T_M).read L_mod).comap (B := fun _ => s₁.A)
            (fun _ x => eX x)) := by
  subst hs; subst hB; cases hr
  refine ⟨Equiv.refl _, Equiv.refl _, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
    fun _ _ _ => rfl, ?_, ?_⟩
  · intro ι' u L s
    exact (Read.comap_id (r₁.C.read L s)).symm
  · intro v κ L_mod _ T_M
    exact (Read.comap_id ((TwoBand.Calibration.Period.before s₁.R T_M).read L_mod)).symm

lemma pi_split_prod_bij [Profiles]
    {Word Word_x Word_U : Type} [Fintype Word] [Nonempty Word]
    [Fintype Word_x] [Nonempty Word_x] [Fintype Word_U] [Nonempty Word_U]
    (e : Word ≃ Word_x ⊕ Word_U)
    {I : Sector} {tree : GateTree} {η : ℝ} {q n : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle tree η I} {H : ℝ}
    (pkt : Word → TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin n))
    (B_f : Word → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    (run : ∀ ν : Word, TwoBand.Calibration.Period.Run (pkt ν).A δ ta H
      (TwoBand.Calibration.Period.input δ (pkt ν).R (fun p d => (p, d)) (B_f ν)))
    (pkt_U : Word_U → TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin n))
    (B_U : Word_U → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    (run_U : ∀ ν_U : Word_U, TwoBand.Calibration.Period.Run (pkt_U ν_U).A δ ta H
      (TwoBand.Calibration.Period.input δ (pkt_U ν_U).R (fun p d => (p, d)) (B_U ν_U)))
    (hpkt_U : ∀ ν_U, pkt (e.symm (.inr ν_U)) = pkt_U ν_U)
    (hB_U : ∀ ν_U, B_f (e.symm (.inr ν_U)) = B_U ν_U)
    (hrun_U : ∀ ν_U, HEq (run (e.symm (.inr ν_U))) (run_U ν_U))
    (rb : TwoBand.Calibration.Period.Original (piMarkerState pkt).R δ ta
      (fun ν p k => (ν, p, k)) B_f H)
    (e_rb : rb.U ≃ ∀ j : Word, (run j).U)
    (hiso_rb : rb.E.IsIso (Env.pi fun j => (run j).E) e_rb)
    (hout_rb : ∀ w j k, rb.out w (j, k) = ((run j).y (w.1 j, e_rb w.2 j)).coeff k)
    (hread_rb : ∀ {ι' : Type} {u : Ultrafilter ι'} (L : Series u) (s : ℝ),
      rb.C.read L s = Finset.univ.sup fun j : Word =>
        ((run j).C.read L s).comap (B := fun _ => (piMarkerState pkt).A.prod rb.E)
          (fun _ z => (z.1 j, e_rb z.2 j)))
    (rb_x : TwoBand.Calibration.Period.Original
      (piMarkerState fun ν_x : Word_x => pkt (e.symm (.inl ν_x))).R δ ta
      (fun ν_x p k => (ν_x, p, k)) (fun ν_x => B_f (e.symm (.inl ν_x))) H)
    (e_rbx : rb_x.U ≃ ∀ j : Word_x, (run (e.symm (.inl j))).U)
    (hiso_rbx : rb_x.E.IsIso (Env.pi fun j => (run (e.symm (.inl j))).E) e_rbx)
    (hout_rbx : ∀ w j k, rb_x.out w (j, k) = ((run (e.symm (.inl j))).y (w.1 j, e_rbx w.2 j)).coeff k)
    (hread_rbx : ∀ {ι' : Type} {u : Ultrafilter ι'} (L : Series u) (s : ℝ),
      rb_x.C.read L s = Finset.univ.sup fun j : Word_x =>
        ((run (e.symm (.inl j))).C.read L s).comap
          (B := fun _ => (piMarkerState fun ν_x : Word_x => pkt (e.symm (.inl ν_x))).A.prod rb_x.E)
          (fun _ z => (z.1 j, e_rbx z.2 j)))
    (rb_U : TwoBand.Calibration.Period.Original (piMarkerState pkt_U).R δ ta
      (fun ν_U p k => (ν_U, p, k)) B_U H)
    (e_rbU : rb_U.U ≃ ∀ j : Word_U, (run_U j).U)
    (hiso_rbU : rb_U.E.IsIso (Env.pi fun j => (run_U j).E) e_rbU)
    (hout_rbU : ∀ w j k, rb_U.out w (j, k) = ((run_U j).y (w.1 j, e_rbU w.2 j)).coeff k)
    (hread_rbU : ∀ {ι' : Type} {u : Ultrafilter ι'} (L : Series u) (s : ℝ),
      rb_U.C.read L s = Finset.univ.sup fun j : Word_U =>
        ((run_U j).C.read L s).comap (B := fun _ => (piMarkerState pkt_U).A.prod rb_U.E)
          (fun _ z => (z.1 j, e_rbU z.2 j))) :
    let arr := piMarkerState pkt
    let arr_x := piMarkerState fun ν_x : Word_x => pkt (e.symm (.inl ν_x))
    let arr_U := piMarkerState pkt_U
    ∃ φ : (arr.X × rb.U) ≃ (arr_x.X × rb_x.U) × (arr_U.X × rb_U.U),
      (arr.A.prod rb.E).IsIso ((arr_x.A.prod rb_x.E).prod (arr_U.A.prod rb_U.E)) φ ∧
      (∀ w ν_x k_q, rb.out w (e.symm (.inl ν_x), k_q) = rb_x.out (φ w).1 (ν_x, k_q)) ∧
      (∀ w ν_U k_q, rb.out w (e.symm (.inr ν_U), k_q) = rb_U.out (φ w).2 (ν_U, k_q)) ∧
      (∀ {v : FinPlace K} {κ : ℝ} (L_mod : ScaledModel v κ) [L_mod.WindowLaws] (T_M : ℝ)
          (W : World L_mod.series) (z : W.Val (fun _ => arr.X × rb.U)),
        W.Assigns (fun _ => arr.A.prod rb.E) z →
        (W.Sees ((TwoBand.Calibration.Period.before arr.R T_M).read L_mod) (fun i w => (z i w).1) ↔
          W.Sees ((TwoBand.Calibration.Period.before arr_x.R T_M).read L_mod)
            (fun i w => (φ (z i w)).1.1) ∧
          W.Sees ((TwoBand.Calibration.Period.before arr_U.R T_M).read L_mod)
            (fun i w => (φ (z i w)).2.1))) ∧
      (∀ {ι' : Type} {u : Ultrafilter ι'} (L : Series u)
          (W : World L) (z : W.Val (fun _ => arr.X × rb.U)),
        W.Assigns (fun _ => arr.A.prod rb.E) z →
        (W.Sees (rb.C.read L 1) z ↔
          W.Sees (rb_x.C.read L 1) (fun i w => (φ (z i w)).1) ∧
          W.Sees (rb_U.C.read L 1) (fun i w => (φ (z i w)).2))) := by
  intro arr arr_x arr_U
  let pkt_x (ν_x : Word_x) := pkt (e.symm (.inl ν_x))
  let run_x (ν_x : Word_x) := run (e.symm (.inl ν_x))
  have htr_U (ν_U : Word_U) :=
    run_eq_of_heq (hpkt_U ν_U) (hB_U ν_U) (run (e.symm (.inr ν_U))) (run_U ν_U) (hrun_U ν_U)
  choose eX_U eU_U hisoX_U hisoU_U hy_U hreadC_U hbef_U using htr_U
  let e_X_sum : arr.X ≃ (∀ s : Word_x ⊕ Word_U, (pkt (e.symm s)).X) :=
    (Equiv.piCongrLeft (fun ν => (pkt ν).X) e.symm).symm
  let e_X_prod : (∀ s : Word_x ⊕ Word_U, (pkt (e.symm s)).X) ≃ arr_x.X × arr_U.X :=
    { toFun := fun f => (fun ν_x => f (.inl ν_x), fun ν_U => eX_U ν_U (f (.inr ν_U)))
      invFun := fun p s => match s with
        | .inl ν_x => p.1 ν_x
        | .inr ν_U => (eX_U ν_U).symm (p.2 ν_U)
      left_inv := fun f => funext fun s => by cases s with
        | inl _ => rfl
        | inr ν_U => exact (eX_U ν_U).symm_apply_apply _
      right_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun ν_U => (eX_U ν_U).apply_symm_apply _) }
  let eX_all : arr.X ≃ arr_x.X × arr_U.X := e_X_sum.trans e_X_prod
  let e_U_sum : (∀ ν : Word, (run ν).U) ≃ (∀ s : Word_x ⊕ Word_U, (run (e.symm s)).U) :=
    (Equiv.piCongrLeft (fun ν => (run ν).U) e.symm).symm
  let e_U_prod : (∀ s : Word_x ⊕ Word_U, (run (e.symm s)).U) ≃
      (∀ ν_x : Word_x, (run_x ν_x).U) × (∀ ν_U : Word_U, (run_U ν_U).U) :=
    { toFun := fun f => (fun ν_x => f (.inl ν_x), fun ν_U => eU_U ν_U (f (.inr ν_U)))
      invFun := fun p s => match s with
        | .inl ν_x => p.1 ν_x
        | .inr ν_U => (eU_U ν_U).symm (p.2 ν_U)
      left_inv := fun f => funext fun s => by cases s with
        | inl _ => rfl
        | inr ν_U => exact (eU_U ν_U).symm_apply_apply _
      right_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun ν_U => (eU_U ν_U).apply_symm_apply _) }
  let eU_all : rb.U ≃ rb_x.U × rb_U.U :=
    (e_rb.trans (e_U_sum.trans e_U_prod)).trans (Equiv.prodCongr e_rbx.symm e_rbU.symm)
  let φ : (arr.X × rb.U) ≃ (arr_x.X × rb_x.U) × (arr_U.X × rb_U.U) :=
    (Equiv.prodCongr eX_all eU_all).trans (Equiv.prodProdProdComm _ _ _ _)
  have hφ_x1 (w : arr.X × rb.U) (ν_x : Word_x) : (φ w).1.1 ν_x = w.1 (e.symm (.inl ν_x)) := by
    simp only [φ, eX_all, e_X_sum, e_X_prod, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.prodProdProdComm_apply]
    rfl
  have hφ_U1 (w : arr.X × rb.U) (ν_U : Word_U) :
      (φ w).2.1 ν_U = eX_U ν_U (w.1 (e.symm (.inr ν_U))) := by
    simp only [φ, eX_all, e_X_sum, e_X_prod, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.prodProdProdComm_apply]
    rfl
  have hφ_x2 (w : arr.X × rb.U) (ν_x : Word_x) :
      e_rbx (φ w).1.2 ν_x = e_rb w.2 (e.symm (.inl ν_x)) := by
    change e_rbx (e_rbx.symm fun a => e_rb w.2 (e.symm (.inl a))) ν_x = _
    rw [e_rbx.apply_symm_apply]
  have hφ_U2 (w : arr.X × rb.U) (ν_U : Word_U) :
      e_rbU (φ w).2.2 ν_U = eU_U ν_U (e_rb w.2 (e.symm (.inr ν_U))) := by
    change e_rbU (e_rbU.symm fun a => eU_U a (e_rb w.2 (e.symm (.inr a)))) ν_U = _
    rw [e_rbU.apply_symm_apply]
  have hφ_iso : (arr.A.prod rb.E).IsIso ((arr_x.A.prod rb_x.E).prod (arr_U.A.prod rb_U.E)) φ := by
    intro I' w₁ w₂
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun ν_x => by rw [hφ_x1, hφ_x1]; exact h1 (e.symm (.inl ν_x)), ?_⟩,
        ⟨fun ν_U => by rw [hφ_U1, hφ_U1]; exact (hisoX_U ν_U I' _ _).mp (h1 (e.symm (.inr ν_U))), ?_⟩⟩
      · refine (hiso_rbx I' _ _).mpr fun ν_x => ?_
        rw [hφ_x2, hφ_x2]
        exact ((hiso_rb I' w₁.2 w₂.2).mp h2) (e.symm (.inl ν_x))
      · refine (hiso_rbU I' _ _).mpr fun ν_U => ?_
        rw [hφ_U2, hφ_U2]
        exact (hisoU_U ν_U I' _ _).mp (((hiso_rb I' w₁.2 w₂.2).mp h2) (e.symm (.inr ν_U)))
    · rintro ⟨⟨hx1, hx2⟩, ⟨hU1, hU2⟩⟩
      refine ⟨fun ν => ?_, (hiso_rb I' w₁.2 w₂.2).mpr fun ν => ?_⟩
      · cases hs : e ν with
        | inl ν_x =>
          have heq : e.symm (.inl ν_x) = ν := by rw [← hs, e.symm_apply_apply]
          subst heq
          have h := hx1 ν_x
          rwa [hφ_x1, hφ_x1] at h
        | inr ν_U =>
          have heq : e.symm (.inr ν_U) = ν := by rw [← hs, e.symm_apply_apply]
          subst heq
          have h := hU1 ν_U
          rw [hφ_U1, hφ_U1] at h
          exact (hisoX_U ν_U I' _ _).mpr h
      · cases hs : e ν with
        | inl ν_x =>
          have heq : e.symm (.inl ν_x) = ν := by rw [← hs, e.symm_apply_apply]
          subst heq
          have h := ((hiso_rbx I' _ _).mp hx2) ν_x
          rwa [hφ_x2, hφ_x2] at h
        | inr ν_U =>
          have heq : e.symm (.inr ν_U) = ν := by rw [← hs, e.symm_apply_apply]
          subst heq
          have h := ((hiso_rbU I' _ _).mp hU2) ν_U
          rw [hφ_U2, hφ_U2] at h
          exact (hisoU_U ν_U I' _ _).mpr h
  have hloc_1 : (arr.A.prod rb.E).Local (arr_x.A.prod rb_x.E) (fun w => (φ w).1) :=
    fun I' w₁ w₂ h => ((hφ_iso I' w₁ w₂).mp h).1
  have hloc_2 : (arr.A.prod rb.E).Local (arr_U.A.prod rb_U.E) (fun w => (φ w).2) :=
    fun I' w₁ w₂ h => ((hφ_iso I' w₁ w₂).mp h).2
  refine ⟨φ, hφ_iso, fun w ν_x k_q => by rw [hout_rb, hout_rbx, hφ_x1, hφ_x2],
    fun w ν_U k_q => by rw [hout_rb, hout_rbU, hφ_U1, hφ_U2]; exact hy_U ν_U _ _ k_q, ?_, ?_⟩
  · intro v κ L_mod _ T_M W z hz
    have hz1 : W.Assigns (fun _ => arr_x.A.prod rb_x.E) (fun i w => (φ (z i w)).1) :=
      assigns_map_lab L_mod hz (fun w => (φ w).1) hloc_1
    have hz2 : W.Assigns (fun _ => arr_U.A.prod rb_U.E) (fun i w => (φ (z i w)).2) :=
      assigns_map_lab L_mod hz (fun w => (φ w).2) hloc_2
    have hpi_bef : ∀ {Z' : Type} [Fintype Z'] [Nonempty Z']
        (p : Z' → TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin n))
        (x : W.Val (fun _ => (piMarkerState p).X)),
        W.Assigns (fun _ => (piMarkerState p).A) x →
        (W.Sees ((TwoBand.Calibration.Period.before (piMarkerState p).R T_M).read L_mod) x ↔
         ∀ j : Z', W.Sees ((TwoBand.Calibration.Period.before (p j).R T_M).read L_mod)
           (fun i w => x i w j)) := by
      intro Z' _ _ p x hx
      unfold TwoBand.Calibration.Period.before TwoBand.Calibration.Period.Row.original
        TwoBand.Calibration.Period.stack
      simp only [Test.read_sum, World.sees_finset_sup, Finset.mem_univ, forall_true_left, hx, true_and]
      have hx_j (j : Z') : W.Assigns (fun _ => (p j).A) (fun i w => x i w j) :=
        assigns_map_lab L_mod hx (fun w => w j) (fun _ _ _ h => h j)
      simp only [TwoBand.Calibration.Period.sees, hx, hx_j, true_and]
      exact ⟨fun h j y₀ z₀ => h (j, y₀) z₀, fun h ⟨j, y₀⟩ z₀ => h j y₀ z₀⟩
    rw [hpi_bef pkt (fun i w => (z i w).1) (assigns_map_lab L_mod hz Prod.fst Env.local_fst),
      hpi_bef pkt_x (fun i w => (φ (z i w)).1.1) (assigns_map_lab L_mod hz1 Prod.fst Env.local_fst),
      hpi_bef pkt_U (fun i w => (φ (z i w)).2.1) (assigns_map_lab L_mod hz2 Prod.fst Env.local_fst)]
    constructor
    · intro h
      refine ⟨fun ν_x => by simpa only [hφ_x1] using h (e.symm (.inl ν_x)), fun ν_U => ?_⟩
      have h1 := h (e.symm (.inr ν_U))
      rw [hbef_U ν_U L_mod T_M, sees_comap_lab L_mod (eX_U ν_U) (hisoX_U ν_U).local] at h1
      simpa only [hφ_U1] using h1.2
    · rintro ⟨hx, hU⟩ ν
      cases hs : e ν with
      | inl ν_x =>
        have heq : e.symm (.inl ν_x) = ν := by rw [← hs, e.symm_apply_apply]
        subst heq; simpa only [hφ_x1] using hx ν_x
      | inr ν_U =>
        have heq : e.symm (.inr ν_U) = ν := by rw [← hs, e.symm_apply_apply]
        subst heq
        rw [hbef_U ν_U L_mod T_M, sees_comap_lab L_mod (eX_U ν_U) (hisoX_U ν_U).local]
        exact ⟨assigns_map_lab L_mod (assigns_map_lab L_mod hz Prod.fst Env.local_fst)
            (fun w => w (e.symm (.inr ν_U))) (fun _ _ _ h => h _),
          by simpa only [hφ_U1] using hU ν_U⟩
  · intro ι' u L W z hz
    have hz1 : W.Assigns (fun _ => arr_x.A.prod rb_x.E) (fun i w => (φ (z i w)).1) :=
      assigns_map_const hz (fun w => (φ w).1) hloc_1
    have hz2 : W.Assigns (fun _ => arr_U.A.prod rb_U.E) (fun i w => (φ (z i w)).2) :=
      assigns_map_const hz (fun w => (φ w).2) hloc_2
    rw [hread_rb, hread_rbx, hread_rbU, World.sees_finset_sup, World.sees_finset_sup, World.sees_finset_sup]
    have hloc_ν (ν : Word) : (arr.A.prod rb.E).Local ((pkt ν).A.prod (run ν).E)
        (fun w => (w.1 ν, e_rb w.2 ν)) :=
      fun I' w₁ w₂ h => ⟨h.1 ν, ((hiso_rb I' w₁.2 w₂.2).mp h.2) ν⟩
    have hloc_x (ν_x : Word_x) : (arr_x.A.prod rb_x.E).Local ((pkt_x ν_x).A.prod (run_x ν_x).E)
        (fun w => (w.1 ν_x, e_rbx w.2 ν_x)) :=
      fun I' w₁ w₂ h => ⟨h.1 ν_x, ((hiso_rbx I' w₁.2 w₂.2).mp h.2) ν_x⟩
    have hloc_U (ν_U : Word_U) : (arr_U.A.prod rb_U.E).Local ((pkt_U ν_U).A.prod (run_U ν_U).E)
        (fun w => (w.1 ν_U, e_rbU w.2 ν_U)) :=
      fun I' w₁ w₂ h => ⟨h.1 ν_U, ((hiso_rbU I' w₁.2 w₂.2).mp h.2) ν_U⟩
    have hsc_ν (ν : Word) :
        W.Sees (((run ν).C.read L 1).comap (B := fun _ => arr.A.prod rb.E)
          (fun _ w => (w.1 ν, e_rb w.2 ν))) z ↔
        W.Sees ((run ν).C.read L 1) (fun i w => ((z i w).1 ν, e_rb (z i w).2 ν)) := by
      rw [World.sees_comap (f := fun _ (w : arr.X × rb.U) => (w.1 ν, e_rb w.2 ν)) (.of_forall fun _ => hloc_ν ν)]
      exact and_iff_right hz
    have hsc_x (ν_x : Word_x) :
        W.Sees (((run_x ν_x).C.read L 1).comap (B := fun _ => arr_x.A.prod rb_x.E)
          (fun _ w => (w.1 ν_x, e_rbx w.2 ν_x))) (fun i w => (φ (z i w)).1) ↔
        W.Sees ((run_x ν_x).C.read L 1)
          (fun i w => ((φ (z i w)).1.1 ν_x, e_rbx (φ (z i w)).1.2 ν_x)) := by
      rw [World.sees_comap (f := fun _ (w : arr_x.X × rb_x.U) => (w.1 ν_x, e_rbx w.2 ν_x))
        (.of_forall fun _ => hloc_x ν_x)]
      exact and_iff_right hz1
    have hsc_U (ν_U : Word_U) :
        W.Sees (((run_U ν_U).C.read L 1).comap (B := fun _ => arr_U.A.prod rb_U.E)
          (fun _ w => (w.1 ν_U, e_rbU w.2 ν_U))) (fun i w => (φ (z i w)).2) ↔
        W.Sees ((run_U ν_U).C.read L 1)
          (fun i w => ((φ (z i w)).2.1 ν_U, e_rbU (φ (z i w)).2.2 ν_U)) := by
      rw [World.sees_comap (f := fun _ (w : arr_U.X × rb_U.U) => (w.1 ν_U, e_rbU w.2 ν_U))
        (.of_forall fun _ => hloc_U ν_U)]
      exact and_iff_right hz2
    simp only [Finset.mem_univ, forall_true_left]
    rw [and_iff_right hz, and_iff_right hz1, and_iff_right hz2]
    have hloc_tr (ν_U : Word_U) :
        ((pkt (e.symm (.inr ν_U))).A.prod (run (e.symm (.inr ν_U))).E).Local
          ((pkt_U ν_U).A.prod (run_U ν_U).E) (fun w => (eX_U ν_U w.1, eU_U ν_U w.2)) :=
      fun _ _ _ h => ⟨(hisoX_U ν_U).local h.1, (hisoU_U ν_U).local h.2⟩
    constructor
    · intro h
      refine ⟨fun ν_x => (hsc_x ν_x).mpr ?_, fun ν_U => (hsc_U ν_U).mpr ?_⟩
      · have h1 := (hsc_ν (e.symm (.inl ν_x))).mp (h (e.symm (.inl ν_x)))
        simpa only [hφ_x1, hφ_x2] using h1
      · have h1 := (hsc_ν (e.symm (.inr ν_U))).mp (h (e.symm (.inr ν_U)))
        rw [hreadC_U ν_U L 1,
          World.sees_comap
            (f := fun _ (w : (pkt (e.symm (.inr ν_U))).X × (run (e.symm (.inr ν_U))).U) =>
              (eX_U ν_U w.1, eU_U ν_U w.2))
            (.of_forall fun _ => hloc_tr ν_U)] at h1
        simpa only [hφ_U1, hφ_U2] using h1.2
    · rintro ⟨hx, hU⟩ ν
      refine (hsc_ν ν).mpr ?_
      cases hs : e ν with
      | inl ν_x =>
        have heq : e.symm (.inl ν_x) = ν := by rw [← hs, e.symm_apply_apply]
        subst heq
        simpa only [hφ_x1, hφ_x2] using (hsc_x ν_x).mp (hx ν_x)
      | inr ν_U =>
        have heq : e.symm (.inr ν_U) = ν := by rw [← hs, e.symm_apply_apply]
        subst heq
        rw [hreadC_U ν_U L 1,
          World.sees_comap
            (f := fun _ (w : (pkt (e.symm (.inr ν_U))).X × (run (e.symm (.inr ν_U))).U) =>
              (eX_U ν_U w.1, eU_U ν_U w.2))
            (.of_forall fun _ => hloc_tr ν_U)]
        refine ⟨assigns_map_const hz (fun w => (w.1 (e.symm (.inr ν_U)), e_rb w.2 (e.symm (.inr ν_U))))
            (hloc_ν _), ?_⟩
        simpa only [hφ_U1, hφ_U2] using (hsc_U ν_U).mp (hU ν_U)

lemma pi_split_prod_read [Profiles]
    {Word Word_x Word_U : Type} [Fintype Word] [Nonempty Word]
    [Fintype Word_x] [Nonempty Word_x] [Fintype Word_U] [Nonempty Word_U]
    (e : Word ≃ Word_x ⊕ Word_U)
    {I : Sector} {tree : GateTree} {η : ℝ} {q n : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle tree η I} {H : ℝ}
    {Y Y_x Y_U : Type} [Fintype Y] [Fintype Y_x] [Fintype Y_U]
    (arr : TwoBand.Calibration.Period.MarkerState K Y)
    (idx : Word → LeafPath tree → Fin n → Y)
    (B_f : Word → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    (rb : TwoBand.Calibration.Period.Original arr.R δ ta idx B_f H)
    (arr_x : TwoBand.Calibration.Period.MarkerState K Y_x)
    (idx_x : Word_x → LeafPath tree → Fin n → Y_x)
    (B_x : Word_x → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    (rb_x : TwoBand.Calibration.Period.Original arr_x.R δ ta idx_x B_x H)
    (arr_U : TwoBand.Calibration.Period.MarkerState K Y_U)
    (idx_U : Word_U → LeafPath tree → Fin n → Y_U)
    (B_U : Word_U → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    (rb_U : TwoBand.Calibration.Period.Original arr_U.R δ ta idx_U B_U H)
    (φ : (arr.X × rb.U) ≃ (arr_x.X × rb_x.U) × (arr_U.X × rb_U.U))
    (hφ_iso : (arr.A.prod rb.E).IsIso ((arr_x.A.prod rb_x.E).prod (arr_U.A.prod rb_U.E)) φ)
    (hout_x : ∀ w ν_x k_q, rb.out w (e.symm (.inl ν_x), k_q) = rb_x.out (φ w).1 (ν_x, k_q))
    (hout_U : ∀ w ν_U k_q, rb.out w (e.symm (.inr ν_U), k_q) = rb_U.out (φ w).2 (ν_U, k_q))
    {v : FinPlace K} {κ : ℝ} (L_mod : ScaledModel v κ) [L_mod.WindowLaws]
    (T_M : ℝ)
    (hbef_all : ∀ (W : World L_mod.series) (z : W.Val (fun _ => arr.X × rb.U)),
      W.Assigns (fun _ => arr.A.prod rb.E) z →
      (W.Sees ((TwoBand.Calibration.Period.before arr.R T_M).read L_mod) (fun i w => (z i w).1) ↔
        W.Sees ((TwoBand.Calibration.Period.before arr_x.R T_M).read L_mod)
          (fun i w => (φ (z i w)).1.1) ∧
        W.Sees ((TwoBand.Calibration.Period.before arr_U.R T_M).read L_mod)
          (fun i w => (φ (z i w)).2.1)))
    (hC_all : ∀ (W : World L_mod.series) (z : W.Val (fun _ => arr.X × rb.U)),
      W.Assigns (fun _ => arr.A.prod rb.E) z →
      (W.Sees (rb.C.read L_mod.series 1) z ↔
        W.Sees (rb_x.C.read L_mod.series 1) (fun i w => (φ (z i w)).1) ∧
        W.Sees (rb_U.C.read L_mod.series 1) (fun i w => (φ (z i w)).2)))
    (M_full : Matrix Word Word (𝓞 K))
    (hblk_lr : ∀ ν_x ν_U, M_full (e.symm (.inl ν_x)) (e.symm (.inr ν_U)) = 0)
    (hblk_rl : ∀ ν_U ν_x, M_full (e.symm (.inr ν_U)) (e.symm (.inl ν_x)) = 0)
    (P_L : ℕ) (T_P : ℝ) (d_full : Word → ℝ) :
    let M_x : Matrix Word_x Word_x (𝓞 K) :=
      Matrix.of fun a b => M_full (e.symm (.inl a)) (e.symm (.inl b))
    let M_U : Matrix Word_U Word_U (𝓞 K) :=
      Matrix.of fun a b => M_full (e.symm (.inr a)) (e.symm (.inr b))
    let d_x (ν_x : Word_x) := d_full (e.symm (.inl ν_x))
    let d_U (ν_U : Word_U) := d_full (e.symm (.inr ν_U))
    let R_full : Read L_mod.series (fun _ => arr.A.prod rb.E) :=
      ((TwoBand.Calibration.Period.before arr.R T_M).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (matOutputs M_full P_L d_full T_P) rb.typed).read L_mod ⊔
      rb.C.read L_mod.series 1
    let R_x : Read L_mod.series (fun _ => arr_x.A.prod rb_x.E) :=
      ((TwoBand.Calibration.Period.before arr_x.R T_M).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (matOutputs M_x P_L d_x T_P) rb_x.typed).read L_mod ⊔
      rb_x.C.read L_mod.series 1
    let R_U : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
      ((TwoBand.Calibration.Period.before arr_U.R T_M).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (matOutputs M_U P_L d_U T_P) rb_U.typed).read L_mod ⊔
      rb_U.C.read L_mod.series 1
    R_full = (R_x.left (fun _ => arr_U.A.prod rb_U.E) ⊔
      R_U.right (fun _ => arr_x.A.prod rb_x.E)).comap (B := fun _ => arr.A.prod rb.E) (fun _ => φ) := by
  intro M_x M_U d_x d_U R_full R_x R_U
  have hloc_φ : (arr.A.prod rb.E).Local ((arr_x.A.prod rb_x.E).prod (arr_U.A.prod rb_U.E)) φ :=
    hφ_iso.local
  have hloc_1 : (arr.A.prod rb.E).Local (arr_x.A.prod rb_x.E) (fun w => (φ w).1) :=
    fun I' w₁ w₂ h => ((hφ_iso I' w₁ w₂).mp h).1
  have hloc_2 : (arr.A.prod rb.E).Local (arr_U.A.prod rb_U.E) (fun w => (φ w).2) :=
    fun I' w₁ w₂ h => ((hφ_iso I' w₁ w₂).mp h).2
  have hcomap_rhs :
      (R_x.left (fun _ => arr_U.A.prod rb_U.E) ⊔
        R_U.right (fun _ => arr_x.A.prod rb_x.E)).comap (B := fun _ => arr.A.prod rb.E) (fun _ => φ) =
      R_x.comap (B := fun _ => arr.A.prod rb.E) (fun _ w => (φ w).1) ⊔
      R_U.comap (B := fun _ => arr.A.prod rb.E) (fun _ w => (φ w).2) := by
    rw [comap_sup_lab L_mod φ hloc_φ]
    congr 1
    · exact comap_comap_lab L_mod Prod.fst φ Env.local_fst hloc_φ R_x
    · exact comap_comap_lab L_mod Prod.snd φ Env.local_snd hloc_φ R_U
  rw [hcomap_rhs]
  have hrow_x (w : arr.X × rb.U) (ν_x : Word_x) (k_q : Fin q) :
      (∑ ν : Word, M_full (e.symm (.inl ν_x)) ν * rb.out w (ν, k_q)) =
        ∑ ν_x' : Word_x, M_x ν_x ν_x' * rb_x.out (φ w).1 (ν_x', k_q) := by
    rw [Fintype.sum_equiv e _ (fun s : Word_x ⊕ Word_U =>
        M_full (e.symm (.inl ν_x)) (e.symm s) * rb.out w (e.symm s, k_q))
      (fun ν => by simp only [e.symm_apply_apply]), Fintype.sum_sum_type]
    have h0 : ∑ ν_U : Word_U, M_full (e.symm (.inl ν_x)) (e.symm (.inr ν_U)) *
        rb.out w (e.symm (.inr ν_U), k_q) = 0 :=
      Finset.sum_eq_zero fun ν_U _ => by rw [hblk_lr ν_x ν_U, zero_mul]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun ν_x' _ => by rw [hout_x]; rfl
  have hrow_U (w : arr.X × rb.U) (ν_U : Word_U) (k_q : Fin q) :
      (∑ ν : Word, M_full (e.symm (.inr ν_U)) ν * rb.out w (ν, k_q)) =
        ∑ ν_U' : Word_U, M_U ν_U ν_U' * rb_U.out (φ w).2 (ν_U', k_q) := by
    rw [Fintype.sum_equiv e _ (fun s : Word_x ⊕ Word_U =>
        M_full (e.symm (.inr ν_U)) (e.symm s) * rb.out w (e.symm s, k_q))
      (fun ν => by simp only [e.symm_apply_apply]), Fintype.sum_sum_type]
    have h0 : ∑ ν_x : Word_x, M_full (e.symm (.inr ν_U)) (e.symm (.inl ν_x)) *
        rb.out w (e.symm (.inl ν_x), k_q) = 0 :=
      Finset.sum_eq_zero fun ν_x _ => by rw [hblk_rl ν_U ν_x, zero_mul]
    rw [h0, zero_add]
    exact Finset.sum_congr rfl fun ν_U' _ => by rw [hout_U]; rfl
  refine Read.ext fun W z hz => ?_
  have hz1 : W.Assigns (fun _ => arr_x.A.prod rb_x.E) (fun i w => (φ (z i w)).1) :=
    assigns_map_lab L_mod hz (fun w => (φ w).1) hloc_1
  have hz2 : W.Assigns (fun _ => arr_U.A.prod rb_U.E) (fun i w => (φ (z i w)).2) :=
    assigns_map_lab L_mod hz (fun w => (φ w).2) hloc_2
  have hout_decomp :
      W.Sees ((TwoBand.Calibration.Period.outputs (matOutputs M_full P_L d_full T_P) rb.typed).read L_mod) z ↔
      W.Sees ((TwoBand.Calibration.Period.outputs (matOutputs M_x P_L d_x T_P) rb_x.typed).read L_mod)
          (fun i w => (φ (z i w)).1) ∧
      W.Sees ((TwoBand.Calibration.Period.outputs (matOutputs M_U P_L d_U T_P) rb_U.typed).read L_mod)
          (fun i w => (φ (z i w)).2) := by
    rw [TwoBand.Calibration.Period.sees_outputs, TwoBand.Calibration.Period.sees_outputs,
      TwoBand.Calibration.Period.sees_outputs]
    simp only [hz, hz1, hz2, true_and]
    constructor
    · intro h
      refine ⟨fun s => ?_, fun s => ?_⟩
      · cases s with
        | inl jk =>
          have h1 := h (.inl (e.symm (.inl jk.1), jk.2))
          change W.At (up (d_full (e.symm (.inl jk.1))))
            (fun i w => ∑ ν : Word, M_full (e.symm (.inl jk.1)) ν * rb.out (z i w) (ν, jk.2)) at h1
          change W.At (up (d_x jk.1))
            (fun i w => ∑ ν_x' : Word_x, M_x jk.1 ν_x' * rb_x.out (φ (z i w)).1 (ν_x', jk.2))
          simpa only [hrow_x] using h1
        | inr jk =>
          have h1 := h (.inr (e.symm (.inl jk.1), jk.2))
          change W.At (up T_P) (fun i w => modO P_L (rb.out (z i w) (e.symm (.inl jk.1), jk.2))) at h1
          change W.At (up T_P) (fun i w => modO P_L (rb_x.out (φ (z i w)).1 (jk.1, jk.2)))
          simpa only [hout_x] using h1
      · cases s with
        | inl jk =>
          have h1 := h (.inl (e.symm (.inr jk.1), jk.2))
          change W.At (up (d_full (e.symm (.inr jk.1))))
            (fun i w => ∑ ν : Word, M_full (e.symm (.inr jk.1)) ν * rb.out (z i w) (ν, jk.2)) at h1
          change W.At (up (d_U jk.1))
            (fun i w => ∑ ν_U' : Word_U, M_U jk.1 ν_U' * rb_U.out (φ (z i w)).2 (ν_U', jk.2))
          simpa only [hrow_U] using h1
        | inr jk =>
          have h1 := h (.inr (e.symm (.inr jk.1), jk.2))
          change W.At (up T_P) (fun i w => modO P_L (rb.out (z i w) (e.symm (.inr jk.1), jk.2))) at h1
          change W.At (up T_P) (fun i w => modO P_L (rb_U.out (φ (z i w)).2 (jk.1, jk.2)))
          simpa only [hout_U] using h1
    · rintro ⟨hx, hU⟩ s
      cases s with
      | inl jk =>
        cases hs : e jk.1 with
        | inl ν_x =>
          have heq : e.symm (.inl ν_x) = jk.1 := by rw [← hs, e.symm_apply_apply]
          have h1 := hx (.inl (ν_x, jk.2))
          change W.At (up (d_x ν_x))
            (fun i w => ∑ ν_x' : Word_x, M_x ν_x ν_x' * rb_x.out (φ (z i w)).1 (ν_x', jk.2)) at h1
          change W.At (up (d_full jk.1))
            (fun i w => ∑ ν : Word, M_full jk.1 ν * rb.out (z i w) (ν, jk.2))
          rw [← heq]
          simpa only [hrow_x] using h1
        | inr ν_U =>
          have heq : e.symm (.inr ν_U) = jk.1 := by rw [← hs, e.symm_apply_apply]
          have h1 := hU (.inl (ν_U, jk.2))
          change W.At (up (d_U ν_U))
            (fun i w => ∑ ν_U' : Word_U, M_U ν_U ν_U' * rb_U.out (φ (z i w)).2 (ν_U', jk.2)) at h1
          change W.At (up (d_full jk.1))
            (fun i w => ∑ ν : Word, M_full jk.1 ν * rb.out (z i w) (ν, jk.2))
          rw [← heq]
          simpa only [hrow_U] using h1
      | inr jk =>
        cases hs : e jk.1 with
        | inl ν_x =>
          have heq : e.symm (.inl ν_x) = jk.1 := by rw [← hs, e.symm_apply_apply]
          have h1 := hx (.inr (ν_x, jk.2))
          change W.At (up T_P) (fun i w => modO P_L (rb_x.out (φ (z i w)).1 (ν_x, jk.2))) at h1
          change W.At (up T_P) (fun i w => modO P_L (rb.out (z i w) (jk.1, jk.2)))
          rw [← heq]
          simpa only [hout_x] using h1
        | inr ν_U =>
          have heq : e.symm (.inr ν_U) = jk.1 := by rw [← hs, e.symm_apply_apply]
          have h1 := hU (.inr (ν_U, jk.2))
          change W.At (up T_P) (fun i w => modO P_L (rb_U.out (φ (z i w)).2 (ν_U, jk.2))) at h1
          change W.At (up T_P) (fun i w => modO P_L (rb.out (z i w) (jk.1, jk.2)))
          rw [← heq]
          simpa only [hout_U] using h1
  dsimp only [R_full, R_x, R_U]
  rw [World.sees_sup, World.sees_sup, sees_comap_lab L_mod (fun w => (φ w).1) hloc_1,
    sees_comap_lab L_mod (fun w => (φ w).2) hloc_2, World.sees_sup, World.sees_sup,
    Test.read_add, Test.read_add, Test.read_add, World.sees_sup, World.sees_sup, World.sees_sup,
    Test.read_pull, Test.read_pull, Test.read_pull,
    sees_comap_lab L_mod Prod.fst Env.local_fst,
    sees_comap_lab L_mod Prod.fst Env.local_fst,
    sees_comap_lab L_mod Prod.fst Env.local_fst,
    hbef_all W z hz, hout_decomp, hC_all W z hz]
  simp only [hz, hz1, hz2, true_and]
  tauto

/-- **Binary product splitting isomorphism (`pi_split_prod_iso`)**:
given a partition `e : Word ≃ Word_x ⊕ Word_U` and a separate common `U`-factor `(pkt_U, B_U, run_U)`
matching `(pkt, B_f, run)` on `e.symm (.inr ·)`, builds an exact `Env.IsIso` bijection
`φ : arr.X × rb.U ≃ (arr_x.X × rb_x.U) × (arr_U.X × rb_U.U)` that:
1. preserves outputs identically on both factors, and
2. decomposes any block-diagonal reading (with `M_full` having zero cross-blocks between `Word_x`
   and `Word_U`) as `(R_x.left ⊔ R_U.right).comap (fun _ => φ)` in EVERY positive-scale lab `L_mod`! -/
theorem pi_split_prod_iso [Profiles]
    {Word Word_x Word_U : Type} [Fintype Word] [Nonempty Word]
    [Fintype Word_x] [Nonempty Word_x] [Fintype Word_U] [Nonempty Word_U]
    (e : Word ≃ Word_x ⊕ Word_U)
    {I : Sector} {tree : GateTree} {η : ℝ} {q n : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle tree η I} {H : ℝ}
    (pkt : Word → TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin n))
    (B_f : Word → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    (run : ∀ ν : Word, TwoBand.Calibration.Period.Run (pkt ν).A δ ta H
      (TwoBand.Calibration.Period.input δ (pkt ν).R (fun p d => (p, d)) (B_f ν)))
    (pkt_U : Word_U → TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin n))
    (B_U : Word_U → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    (run_U : ∀ ν_U : Word_U, TwoBand.Calibration.Period.Run (pkt_U ν_U).A δ ta H
      (TwoBand.Calibration.Period.input δ (pkt_U ν_U).R (fun p d => (p, d)) (B_U ν_U)))
    (hpkt_U : ∀ ν_U, pkt (e.symm (.inr ν_U)) = pkt_U ν_U)
    (hB_U : ∀ ν_U, B_f (e.symm (.inr ν_U)) = B_U ν_U)
    (hrun_U : ∀ ν_U, HEq (run (e.symm (.inr ν_U))) (run_U ν_U)) :
    let arr := piMarkerState pkt
    let idx := fun (ν : Word) (p : LeafPath tree) (k : Fin n) => (ν, p, k)
    let rb : TwoBand.Calibration.Period.Original arr.R δ ta idx B_f H := (family_of_runs run).choose
    let pkt_x (ν_x : Word_x) := pkt (e.symm (.inl ν_x))
    let arr_x := piMarkerState pkt_x
    let idx_x := fun (ν_x : Word_x) (p : LeafPath tree) (k : Fin n) => (ν_x, p, k)
    let B_x (ν_x : Word_x) := B_f (e.symm (.inl ν_x))
    let run_x (ν_x : Word_x) := run (e.symm (.inl ν_x))
    let rb_x : TwoBand.Calibration.Period.Original arr_x.R δ ta idx_x B_x H :=
      (family_of_runs run_x).choose
    let arr_U := piMarkerState pkt_U
    let idx_U := fun (ν_U : Word_U) (p : LeafPath tree) (k : Fin n) => (ν_U, p, k)
    let rb_U : TwoBand.Calibration.Period.Original arr_U.R δ ta idx_U B_U H :=
      (family_of_runs run_U).choose
    ∃ φ : (arr.X × rb.U) ≃ (arr_x.X × rb_x.U) × (arr_U.X × rb_U.U),
      (arr.A.prod rb.E).IsIso ((arr_x.A.prod rb_x.E).prod (arr_U.A.prod rb_U.E)) φ ∧
      (∀ w ν_x k_q, rb.out w (e.symm (.inl ν_x), k_q) = rb_x.out (φ w).1 (ν_x, k_q)) ∧
      (∀ w ν_U k_q, rb.out w (e.symm (.inr ν_U), k_q) = rb_U.out (φ w).2 (ν_U, k_q)) ∧
      (∀ {v : FinPlace K} {κ : ℝ} (L_mod : ScaledModel v κ) [L_mod.WindowLaws]
          (T_M : ℝ) (M_full : Matrix Word Word (𝓞 K))
          (_hblk_lr : ∀ ν_x ν_U, M_full (e.symm (.inl ν_x)) (e.symm (.inr ν_U)) = 0)
          (_hblk_rl : ∀ ν_U ν_x, M_full (e.symm (.inr ν_U)) (e.symm (.inl ν_x)) = 0)
          (P_L : ℕ) (T_P : ℝ) (d_full : Word → ℝ),
        let M_x : Matrix Word_x Word_x (𝓞 K) :=
          Matrix.of fun a b => M_full (e.symm (.inl a)) (e.symm (.inl b))
        let M_U : Matrix Word_U Word_U (𝓞 K) :=
          Matrix.of fun a b => M_full (e.symm (.inr a)) (e.symm (.inr b))
        let d_x (ν_x : Word_x) := d_full (e.symm (.inl ν_x))
        let d_U (ν_U : Word_U) := d_full (e.symm (.inr ν_U))
        let R_full : Read L_mod.series (fun _ => arr.A.prod rb.E) :=
          ((TwoBand.Calibration.Period.before arr.R T_M).pull Env.local_fst +
            TwoBand.Calibration.Period.outputs (matOutputs M_full P_L d_full T_P) rb.typed).read L_mod ⊔
          rb.C.read L_mod.series 1
        let R_x : Read L_mod.series (fun _ => arr_x.A.prod rb_x.E) :=
          ((TwoBand.Calibration.Period.before arr_x.R T_M).pull Env.local_fst +
            TwoBand.Calibration.Period.outputs (matOutputs M_x P_L d_x T_P) rb_x.typed).read L_mod ⊔
          rb_x.C.read L_mod.series 1
        let R_U : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
          ((TwoBand.Calibration.Period.before arr_U.R T_M).pull Env.local_fst +
            TwoBand.Calibration.Period.outputs (matOutputs M_U P_L d_U T_P) rb_U.typed).read L_mod ⊔
          rb_U.C.read L_mod.series 1
        R_full = (R_x.left (fun _ => arr_U.A.prod rb_U.E) ⊔
          R_U.right (fun _ => arr_x.A.prod rb_x.E)).comap (B := fun _ => arr.A.prod rb.E) (fun _ => φ)) := by
  intro arr idx rb pkt_x arr_x idx_x B_x run_x rb_x arr_U idx_U rb_U
  obtain ⟨e_rb, _, hiso_rb, hout_rb, hread_rb⟩ := (family_of_runs run).choose_spec
  obtain ⟨e_rbx, _, hiso_rbx, hout_rbx, hread_rbx⟩ := (family_of_runs run_x).choose_spec
  obtain ⟨e_rbU, _, hiso_rbU, hout_rbU, hread_rbU⟩ := (family_of_runs run_U).choose_spec
  obtain ⟨φ, hφ_iso, hout_x, hout_U, hbef_all, hC_all⟩ :=
    pi_split_prod_bij e pkt B_f run pkt_U B_U run_U hpkt_U hB_U hrun_U
      rb e_rb hiso_rb hout_rb hread_rb
      rb_x e_rbx hiso_rbx hout_rbx hread_rbx
      rb_U e_rbU hiso_rbU hout_rbU hread_rbU
  exact ⟨φ, hφ_iso, hout_x, hout_U, fun {v} {κ} L_mod _ T_M M_full hlr hrl P_L T_P d_full =>
    pi_split_prod_read e arr idx B_f rb arr_x idx_x B_x rb_x arr_U idx_U B_U rb_U
      φ hφ_iso hout_x hout_U L_mod T_M (hbef_all L_mod T_M) (hC_all L_mod.series)
      M_full hlr hrl P_L T_P d_full⟩

/-- **Full row rank over `Res v` lifts to `Res v` and `K` (`linearIndependent_rows_of_span_cols_res`)**:
if the columns of `A.map (Res.red v)` span `⊤ : Submodule (Res v) (Fin N → Res v)`, then:
1. the `N` rows of `A.map (Res.red v)` are linearly independent over `Res v`, and
2. the `N` rows of `A.map (algebraMap (𝓞 K) K)` are linearly independent over `K`! -/
theorem linearIndependent_rows_of_span_cols_res {N M : ℕ}
    (A : Matrix (Fin N) (Fin M) (𝓞 K)) (v : FinPlace K)
    (hspan : Submodule.span (OAI.NumberTheory.Beal.Width.Res v)
      (Set.range fun j : Fin M => (A.map (OAI.NumberTheory.Beal.Width.Res.red v)).col j) = ⊤) :
    LinearIndependent (OAI.NumberTheory.Beal.Width.Res v)
      (fun i : Fin N => fun j : Fin M => OAI.NumberTheory.Beal.Width.Res.red v (A i j)) ∧
    LinearIndependent K
      (fun i : Fin N => fun j : Fin M => algebraMap (𝓞 K) K (A i j)) := by
  let F_v := OAI.NumberTheory.Beal.Width.Res v
  let red := OAI.NumberTheory.Beal.Width.Res.red v
  let A_v : Matrix (Fin N) (Fin M) F_v := A.map red
  -- Step 1: `A_v.mulVecLin` is surjective since its range is the column span = `⊤`!
  have hsurj : Function.Surjective A_v.mulVecLin := by
    rw [← LinearMap.range_eq_top, Matrix.range_mulVecLin, ← hspan]
  -- Step 2: `A_vᵀ.mulVecLin` is injective (since `u ᵥ* A_v = 0` implies `u ⬝ᵥ (A_v *ᵥ x) = 0` for all `x`)!
  have hli_v : LinearIndependent F_v (fun i : Fin N => fun j : Fin M => red (A i j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    obtain ⟨x, hx⟩ := hsurj (Pi.single i 1)
    change A_v *ᵥ x = Pi.single i 1 at hx
    have hdot : c ⬝ᵥ (A_v *ᵥ x) = (c ᵥ* A_v) ⬝ᵥ x := Matrix.dotProduct_mulVec c A_v x
    have hcv : c ᵥ* A_v = 0 := by
      funext j
      have h1 : (∑ i' : Fin N, c i' * red (A i' j)) = 0 := by
        have h1' := congrFun hc j
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h1'
      change (∑ i' : Fin N, c i' * red (A i' j)) = 0
      exact h1
    rw [hx, hcv] at hdot
    simp only [dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hdot
    exact hdot
  -- Step 3: Extract `N` columns forming an invertible `N × N` submatrix over `F_v`, hence nonzero det over `K`!
  have hli_K : LinearIndependent K (fun i : Fin N => fun j : Fin M => algebraMap (𝓞 K) K (A i j)) := by
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent F_v (Set.range A_v.col)
    have htop_s : Submodule.span F_v s = ⊤ := hs_span.trans hspan
    let b_s : Module.Basis s F_v (Fin N → F_v) :=
      Module.Basis.mk hs_li (by rw [Subtype.range_coe]; exact htop_s.ge)
    have hcard_s : Fintype.card s = N := by
      have h1 := Module.finrank_eq_card_basis b_s
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Module.finrank_self, smul_eq_mul, mul_one] at h1
      exact h1.symm
    let e_s : Fin N ≃ s := (finCongr hcard_s).symm.trans (Fintype.equivFin s).symm
    have hpick : ∀ i : Fin N, ∃ j : Fin M, A_v.col j = (e_s i).1 := fun i => hs_sub (e_s i).2
    choose colIdx hcolIdx using hpick
    let B_O : Matrix (Fin N) (Fin N) (𝓞 K) := Matrix.of fun r c => A r (colIdx c)
    let B_v : Matrix (Fin N) (Fin N) F_v := B_O.map red
    have hBv_col (c : Fin N) : B_v.col c = b_s (e_s c) := by
      funext r
      rw [Module.Basis.mk_apply]
      change A_v r (colIdx c) = (e_s c).1 r
      rw [← hcolIdx c]; rfl
    have hBv_li : LinearIndependent F_v (fun c : Fin N => B_v.col c) := by
      have h1 : LinearIndependent F_v (fun c : Fin N => b_s (e_s c)) :=
        b_s.linearIndependent.comp e_s e_s.injective
      simpa only [← hBv_col] using h1
    have hBv_det_ne : B_v.det ≠ 0 := by
      intro h0
      obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have hsum0 : ∑ c : Fin N, x c • B_v.col c = 0 := by
        funext r
        have hr := congrFun hx0 r
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply]
        calc ∑ c : Fin N, x c * B_v r c = ∑ c : Fin N, B_v r c * x c :=
              Finset.sum_congr rfl fun _ _ => mul_comm _ _
          _ = 0 := hr
      exact hx_ne (funext fun c => (Fintype.linearIndependent_iff.mp hBv_li) x hsum0 c)
    have hBO_det_ne : B_O.det ≠ 0 := by
      intro h0
      apply hBv_det_ne
      have hmap : B_v.det = red B_O.det := by
        change (red.mapMatrix B_O).det = _; rw [← RingHom.map_det]
      rw [hmap, h0, map_zero]
    let B_K : Matrix (Fin N) (Fin N) K := B_O.map (algebraMap (𝓞 K) K)
    have hBK_det_ne : B_K.det ≠ 0 := by
      have hmap : B_K.det = algebraMap (𝓞 K) K B_O.det := by
        change ((algebraMap (𝓞 K) K).mapMatrix B_O).det = _; rw [← RingHom.map_det]
      rw [hmap]
      intro h0
      exact hBO_det_ne (RingOfIntegers.coe_eq_zero_iff.mp h0)
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hne' : c ≠ 0 := fun h0 => hne (fun i => congrFun h0 i)
    have hT : B_Kᵀ *ᵥ c = 0 := by
      funext j
      have h1 := congrFun hc (colIdx j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      change (∑ i : Fin N, algebraMap (𝓞 K) K (A i (colIdx j)) * c i) = 0
      calc ∑ i : Fin N, algebraMap (𝓞 K) K (A i (colIdx j)) * c i
          = ∑ i : Fin N, c i * algebraMap (𝓞 K) K (A i (colIdx j)) :=
            Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ = 0 := h1
    have hdetT : B_Kᵀ.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne', hT⟩
    rw [Matrix.det_transpose] at hdetT
    exact hBK_det_ne hdetT
  exact ⟨hli_v, hli_K⟩

/-- **Zero pivot count for reverse rows (`reverse_factorPivotCount_zero`, `spectral-main.tex` L11407–11408)**:
when `H_rev` has first `N` rows `(R * M)_j ⊕ U_· j` (in reverse order `j.rev`) and `[R*M_{·, keep} | Uᵀ]`
has full column span mod `v` (where all `keep` and `Y₀` letters have `sym = 0`), then EVERY reverse row
`finSumFinEquiv (.inl j.rev)` has `factorPivotCount = 0`! -/
theorem reverse_factorPivotCount_zero {ι_s : Type*} [Fintype ι_s] {tree : GateTree}
    {k N p_b k_x : ℕ}
    (slots : ι_s → MarkingSlot K tree k)
    (𝒜_full : TensorAlphabet k) (ord_full : Fin (N + (k_x + 1)) ≃ 𝒜_full.Letter)
    (keep : Fin p_b → Fin N)
    (hkeep_blank : ∀ i : Fin p_b, 𝒜_full.sym (ord_full (finSumFinEquiv (.inl (keep i)))) = 0)
    (hY0_blank : ∀ r : Fin (k_x + 1), 𝒜_full.sym (ord_full (finSumFinEquiv (.inr r))) = 0)
    (H_rev : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) (𝓞 K))
    (hH_det : IsUnit H_rev.det)
    (R M : Matrix (Fin N) (Fin N) (𝓞 K)) (U_mat : Fin (k_x + 1) → Fin N → 𝓞 K)
    (hH_inl : ∀ j l : Fin N, H_rev (finSumFinEquiv (.inl j.rev)) (finSumFinEquiv (.inl l)) = (R * M) j l)
    (hH_inr : ∀ (j : Fin N) (r : Fin (k_x + 1)), H_rev (finSumFinEquiv (.inl j.rev)) (finSumFinEquiv (.inr r)) = U_mat r j)
    (v : FinPlace K)
    (hU_rk :
      Submodule.span (OAI.NumberTheory.Beal.Width.Res v)
        (Set.range fun i : Fin p_b => ((R * M).map (OAI.NumberTheory.Beal.Width.Res.red v)).col (keep i)) ⊔
      Submodule.span (OAI.NumberTheory.Beal.Width.Res v)
        (Set.range fun (r : Fin (k_x + 1)) (i : Fin N) => OAI.NumberTheory.Beal.Width.Res.red v (U_mat r i)) = ⊤)
    (j : Fin N) :
    factorPivotCount slots 𝒜_full ord_full true H_rev (finSumFinEquiv (.inl j.rev)) = 0 := by
  let A_U : Matrix (Fin N) (Fin (p_b + (k_x + 1))) (𝓞 K) := Matrix.of fun i c =>
    match finSumFinEquiv.symm c with
    | .inl l => (R * M) i (keep l)
    | .inr r => U_mat r i
  have hspan_AU :
      Submodule.span (OAI.NumberTheory.Beal.Width.Res v)
        (Set.range fun c : Fin (p_b + (k_x + 1)) =>
          (A_U.map (OAI.NumberTheory.Beal.Width.Res.red v)).col c) = ⊤ := by
    rw [← hU_rk, ← Submodule.span_union]
    congr 1
    ext col
    simp only [Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨c, rfl⟩
      cases hc : finSumFinEquiv.symm c with
      | inl l =>
        left; refine ⟨l, funext fun i => ?_⟩
        simp [A_U, Matrix.col_apply, hc]
      | inr r =>
        right; refine ⟨r, funext fun i => ?_⟩
        simp [A_U, Matrix.col_apply, hc]
    · rintro (⟨l, rfl⟩ | ⟨r, rfl⟩)
      · refine ⟨finSumFinEquiv (.inl l), funext fun i => ?_⟩
        simp [A_U, Matrix.col_apply]
      · refine ⟨finSumFinEquiv (.inr r), funext fun i => ?_⟩
        simp [A_U, Matrix.col_apply]
  have hAU_liK : LinearIndependent K (fun i : Fin N => fun c : Fin (p_b + (k_x + 1)) => algebraMap (𝓞 K) K (A_U i c)) :=
    (linearIndependent_rows_of_span_cols_res A_U v hspan_AU).2
  let H_K : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) K := H_rev.map (algebraMap (𝓞 K) K)
  have hHK_unit : IsUnit H_K.det := by
    have hmap : H_K.det = algebraMap (𝓞 K) K H_rev.det := by
      change ((algebraMap (𝓞 K) K).mapMatrix H_rev).det = _; rw [← RingHom.map_det]
    rw [hmap]; exact hH_det.map _
  unfold factorPivotCount
  refine Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => ?_)
  rw [lastPivot_eq, ite_eq_right]
  rintro ⟨vec, hvec, hvan, hne⟩
  obtain ⟨w, hw_mk, rfl⟩ := Submodule.mem_map.mp hvec
  -- `w ∈ markedSubspace` vanishes on every `keep l` and every `Y₀` coordinate `inr r`!
  have hw_blank (idx : Fin (N + (k_x + 1))) (h0 : 𝒜_full.sym (ord_full idx) = 0) : w idx = 0 := by
    unfold markedSubspace at hw_mk
    rw [ite_eq_left rfl] at hw_mk
    refine Submodule.span_induction ?_ rfl
      (fun _ _ _ _ hx hy => by simp [hx, hy]) (fun _ _ _ hx => by simp [hx]) hw_mk
    rintro _ ⟨c, hc, rfl⟩
    refine Pi.single_eq_of_ne (fun h => ?_) _
    subst h
    obtain ⟨hpos, _⟩ := hc
    rw [h0] at hpos
    exact Nat.lt_irrefl 0 hpos
  -- Let `v' := H_K⁻¹ᵀ *ᵥ w`; then `v' ᵥ* H_K = w`, and `v' (inr r) = 0` since `j.rev < N + r`!
  let v' : Fin (N + (k_x + 1)) → K := H_K⁻¹ᵀ *ᵥ w
  have hv'_mul : v' ᵥ* H_K = w := by
    change (H_K⁻¹ᵀ *ᵥ w) ᵥ* H_K = w
    rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul H_K hHK_unit, Matrix.transpose_one, Matrix.one_mulVec]
  have hv'_inr (r : Fin (k_x + 1)) : v' (finSumFinEquiv (.inr r)) = 0 :=
    hvan (finSumFinEquiv (.inr r)) (show j.rev.val < N + r.val by omega)
  let c_vec : Fin N → K := fun i => v' (finSumFinEquiv (.inl i.rev))
  have hc_lin : ∑ i : Fin N, c_vec i • (fun col : Fin (p_b + (k_x + 1)) => algebraMap (𝓞 K) K (A_U i col)) = 0 := by
    funext col
    let col_full : Fin (N + (k_x + 1)) := match finSumFinEquiv.symm col with
      | .inl l => finSumFinEquiv (.inl (keep l))
      | .inr r => finSumFinEquiv (.inr r)
    have hsum_eq : (∑ i : Fin N, c_vec i * algebraMap (𝓞 K) K (A_U i col)) =
        (v' ᵥ* H_K) col_full := by
      simp only [Matrix.vecMul, dotProduct]
      rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
      have h0 : ∑ r : Fin (k_x + 1), v' (finSumFinEquiv (.inr r)) * H_K (finSumFinEquiv (.inr r)) col_full = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [hv'_inr r, zero_mul]
      rw [h0, add_zero]
      rw [← Fintype.sum_equiv Fin.revPerm
        (fun i : Fin N => v' (finSumFinEquiv (.inl i.rev)) * H_K (finSumFinEquiv (.inl i.rev)) col_full)
        (fun i : Fin N => v' (finSumFinEquiv (.inl i)) * H_K (finSumFinEquiv (.inl i)) col_full)
        (fun i => by simp [Fin.revPerm_apply])]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [c_vec, A_U, H_K, col_full, Matrix.map_apply, Matrix.of_apply]
      cases hs : finSumFinEquiv.symm col with
      | inl l => rw [hH_inl i (keep l)]
      | inr r => rw [hH_inr i r]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [hsum_eq, hv'_mul]
    dsimp only [col_full]
    cases finSumFinEquiv.symm col with
    | inl l => exact hw_blank _ (hkeep_blank l)
    | inr r => exact hw_blank _ (hY0_blank r)
  have hc0 := (Fintype.linearIndependent_iff.mp hAU_liK) c_vec hc_lin j
  exact hne hc0

/-- Literal tap at height `ht ≥ 0` on an `I`-typed `𝓞 K`-valued signal supplies any jet on
`Strip.rect b D ht` via `Frame.supply_exact`. -/
lemma has_jet_of_at_tap {v_p : FinPlace K} {κ : ℝ} {L_mod : ScaledModel v_p κ}
    {b : Budget v_p.resPrime} {P : Prism v_p.resPrime K} (T : Frame L_mod.series P b)
    {I : Sector} {slot : OAI.NumberTheory.Beal.Jets.Slot v_p.resPrime K} {layer : ℕ}
    {D : Band} {ht : ℝ} (hht : 0 ≤ ht)
    {W : World L_mod.series} {f : W.Val (fun _ => 𝓞 K)}
    (htyp : W.Typed I f) (hat : W.At (up ht) f) :
    W.Has (T.jet I slot layer (Strip.rect b D ht)).raw (T.push W f) := by
  have htap : W.HasTapMod (.full I) ht 0 f :=
    World.hasTapMod_of_at htyp (hat.cool fun _ => by simpa using hht) hat (fun _ _ => by simp)
  have hceil : (T.jet I slot layer (Strip.rect b D ht)).Ceil ht :=
    T.ceil_jet I _ _ ((Strip.le_rect hht).mp le_rfl).2
  have hsup := T.supply_exact (c := .full I) hceil htap
  change W.Has ((T.jet I slot layer (Strip.rect b D ht)).raw.focus I 0) _ at hsup
  rwa [Probe.focus_self] at hsup

/-- Monotonicity of rectangular jet supply in both band (`D₁ ≤ D₂`) and height (`0 ≤ h₁ ≤ h₂`). -/
lemma has_jet_rect_mono {v_p : FinPlace K} {κ : ℝ} {L_mod : ScaledModel v_p κ}
    {b : Budget v_p.resPrime} {P : Prism v_p.resPrime K} (T : Frame L_mod.series P b)
    {I : Sector} {slot : OAI.NumberTheory.Beal.Jets.Slot v_p.resPrime K} {layer : ℕ}
    {D₁ D₂ : Band} {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hD : D₁ ≤ D₂) (hh : h₁ ≤ h₂)
    {W : World L_mod.series} {x : W.Val T.X}
    (h : W.Has (T.jet I slot layer (Strip.rect b D₂ h₂)).raw x) :
    W.Has (T.jet I slot layer (Strip.rect b D₁ h₁)).raw x :=
  h.mono (T.jet_mono I slot layer ((Strip.le_rect (hh₁.trans hh)).mpr
    ⟨((Strip.le_rect hh₁).mp le_rfl).1.mono hD, ((Strip.le_rect hh₁).mp le_rfl).2.mono hh⟩))

/-- Extended alphabet `(𝒟, Y₀)` at the selected level (`N` letters of `𝒜_D` plus `k_x + 1` blank
non-reserve letters `Y₀`). -/
def fullSelAlphabet {k N : ℕ} (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter) (k_x : ℕ) :
    TensorAlphabet k where
  Letter := Fin (N + (k_x + 1))
  fintype := inferInstance
  nonempty := ⟨⟨0, by omega⟩⟩
  sym idx := match finSumFinEquiv.symm idx with
    | .inl i => 𝒜_D.sym (ord_D i)
    | .inr _ => 0
  isRes idx := match finSumFinEquiv.symm idx with
    | .inl i => 𝒜_D.isRes (ord_D i)
    | .inr _ => false
  res_sym idx hres := by
    cases hs : finSumFinEquiv.symm idx with
    | inl i => simp only [hs] at hres ⊢; exact 𝒜_D.res_sym (ord_D i) hres
    | inr r => simp only [hs] at hres; cases hres

/-- Decoupled blank alphabet `𝒰 = (keep(𝒟), Y₀)` at the selected level (`p_b` blank letters of `𝒟`
plus `k_x + 1` blank non-reserve letters `Y₀`). Every letter has `sym = 0`. -/
def uSelAlphabet {k N k_x p_b : ℕ} (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter)
    (e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N)
    (_hkeep_blank : ∀ j : Fin p_b, 𝒜_D.sym (ord_D (e_xd (.inr j))) = 0) :
    TensorAlphabet k where
  Letter := Fin (p_b + (k_x + 1))
  fintype := inferInstance
  nonempty := ⟨⟨0, by omega⟩⟩
  sym _ := 0
  isRes idx := match finSumFinEquiv.symm idx with
    | .inl j => 𝒜_D.isRes (ord_D (e_xd (.inr j)))
    | .inr _ => false
  res_sym _ _ := rfl

lemma uSelAlphabet_sym_eq {k N k_x p_b : ℕ} (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter)
    (e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N)
    (hkeep_blank : ∀ j : Fin p_b, 𝒜_D.sym (ord_D (e_xd (.inr j))) = 0)
    (idx : Fin (p_b + (k_x + 1))) :
    (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank).sym idx = 0 := rfl

/-- Updating `(𝒜, n_p, ord)` at `p_sel` with a concrete `Fin m`-lettered alphabet `𝒜_sel`. -/
def updateAlph {k L : ℕ} (𝒜 : Fin L → TensorAlphabet k) (p_sel : Fin L) (𝒜_sel : TensorAlphabet k) :
    Fin L → TensorAlphabet k :=
  Function.update 𝒜 p_sel 𝒜_sel

def updateSize {L : ℕ} (n_p : Fin L → ℕ) (p_sel : Fin L) (m : ℕ) : Fin L → ℕ :=
  Function.update n_p p_sel m

lemma updateSize_nonempty {L : ℕ} (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (p_sel : Fin L) {m : ℕ} (hm : 0 < m) (p : Fin L) :
    Nonempty (Fin (updateSize n_p p_sel m p)) := by
  by_cases hp : p = p_sel
  · subst hp; rw [updateSize, Function.update_self]; exact ⟨⟨0, hm⟩⟩
  · rw [updateSize, Function.update_of_ne hp]; infer_instance

instance instNonemptyFinUpdateSize {L m : ℕ} [NeZero m] (n_p : Fin L → ℕ)
    [∀ p, Nonempty (Fin (n_p p))] (p_sel : Fin L) (p : Fin L) :
    Nonempty (Fin (updateSize n_p p_sel m p)) :=
  updateSize_nonempty n_p p_sel (Nat.pos_of_ne_zero (NeZero.ne m)) p

def updateOrd {k L m : ℕ} (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ)
    (ord : ∀ p, Fin (n_p p) ≃ (𝒜 p).Letter) (p_sel : Fin L) (𝒜_sel : TensorAlphabet k)
    (ord_sel : Fin m ≃ 𝒜_sel.Letter) (p : Fin L) :
    Fin (updateSize n_p p_sel m p) ≃ (updateAlph 𝒜 p_sel 𝒜_sel p).Letter :=
  if h : p = p_sel then
    (finCongr (by rw [h, updateSize, Function.update_self])).trans
      (ord_sel.trans (Equiv.cast (by rw [h, updateAlph, Function.update_self])))
  else
    (finCongr (by rw [updateSize, Function.update_of_ne h])).trans
      ((ord p).trans (Equiv.cast (by rw [updateAlph, Function.update_of_ne h])))

lemma updateAlph_sym_self {k L m : ℕ} (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ)
    (ord : ∀ p, Fin (n_p p) ≃ (𝒜 p).Letter) (p_sel : Fin L) (𝒜_sel : TensorAlphabet k)
    (ord_sel : Fin m ≃ 𝒜_sel.Letter) (x : Fin (updateSize n_p p_sel m p_sel)) :
    (updateAlph 𝒜 p_sel 𝒜_sel p_sel).sym (updateOrd 𝒜 n_p ord p_sel 𝒜_sel ord_sel p_sel x) =
      𝒜_sel.sym (ord_sel ((finCongr (by simp [updateSize]) : Fin (updateSize n_p p_sel m p_sel) ≃ Fin m) x)) := by
  have hcast : ∀ (𝒜₁ 𝒜₂ : TensorAlphabet k) (h : 𝒜₁ = 𝒜₂) (hL : 𝒜₁.Letter = 𝒜₂.Letter) (y : 𝒜₁.Letter),
      𝒜₂.sym (Equiv.cast hL y) = 𝒜₁.sym y := by intro _ _ h _ _; subst h; rfl
  dsimp only [updateOrd]
  rw [dite_eq_left rfl, Equiv.trans_apply, Equiv.trans_apply]
  exact hcast 𝒜_sel _ (Function.update_self p_sel 𝒜_sel 𝒜).symm _ _

lemma updateAlph_sym_ne {k L m : ℕ} (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ)
    (ord : ∀ p, Fin (n_p p) ≃ (𝒜 p).Letter) (p_sel : Fin L) (𝒜_sel : TensorAlphabet k)
    (ord_sel : Fin m ≃ 𝒜_sel.Letter) {p : Fin L} (hp : p ≠ p_sel)
    (x : Fin (updateSize n_p p_sel m p)) :
    (updateAlph 𝒜 p_sel 𝒜_sel p).sym (updateOrd 𝒜 n_p ord p_sel 𝒜_sel ord_sel p x) =
      (𝒜 p).sym (ord p ((finCongr (by simp [updateSize, hp]) : Fin (updateSize n_p p_sel m p) ≃ Fin (n_p p)) x)) := by
  have hcast : ∀ (𝒜₁ 𝒜₂ : TensorAlphabet k) (h : 𝒜₁ = 𝒜₂) (hL : 𝒜₁.Letter = 𝒜₂.Letter) (y : 𝒜₁.Letter),
      𝒜₂.sym (Equiv.cast hL y) = 𝒜₁.sym y := by intro _ _ h _ _; subst h; rfl
  dsimp only [updateOrd]
  rw [dite_eq_right hp, Equiv.trans_apply, Equiv.trans_apply]
  exact hcast (𝒜 p) _ (Function.update_of_ne hp 𝒜_sel 𝒜).symm _ _

lemma updateAlph_isRes_self {k L m : ℕ} (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ)
    (ord : ∀ p, Fin (n_p p) ≃ (𝒜 p).Letter) (p_sel : Fin L) (𝒜_sel : TensorAlphabet k)
    (ord_sel : Fin m ≃ 𝒜_sel.Letter) (x : Fin (updateSize n_p p_sel m p_sel)) :
    (updateAlph 𝒜 p_sel 𝒜_sel p_sel).isRes (updateOrd 𝒜 n_p ord p_sel 𝒜_sel ord_sel p_sel x) =
      𝒜_sel.isRes (ord_sel ((finCongr (by simp [updateSize]) : Fin (updateSize n_p p_sel m p_sel) ≃ Fin m) x)) := by
  have hcast : ∀ (𝒜₁ 𝒜₂ : TensorAlphabet k) (h : 𝒜₁ = 𝒜₂) (hL : 𝒜₁.Letter = 𝒜₂.Letter) (y : 𝒜₁.Letter),
      𝒜₂.isRes (Equiv.cast hL y) = 𝒜₁.isRes y := by intro _ _ h _ _; subst h; rfl
  dsimp only [updateOrd]
  rw [dite_eq_left rfl, Equiv.trans_apply, Equiv.trans_apply]
  exact hcast 𝒜_sel _ (Function.update_self p_sel 𝒜_sel 𝒜).symm _ _

lemma updateAlph_isRes_ne {k L m : ℕ} (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ)
    (ord : ∀ p, Fin (n_p p) ≃ (𝒜 p).Letter) (p_sel : Fin L) (𝒜_sel : TensorAlphabet k)
    (ord_sel : Fin m ≃ 𝒜_sel.Letter) {p : Fin L} (hp : p ≠ p_sel)
    (x : Fin (updateSize n_p p_sel m p)) :
    (updateAlph 𝒜 p_sel 𝒜_sel p).isRes (updateOrd 𝒜 n_p ord p_sel 𝒜_sel ord_sel p x) =
      (𝒜 p).isRes (ord p ((finCongr (by simp [updateSize, hp]) : Fin (updateSize n_p p_sel m p) ≃ Fin (n_p p)) x)) := by
  have hcast : ∀ (𝒜₁ 𝒜₂ : TensorAlphabet k) (h : 𝒜₁ = 𝒜₂) (hL : 𝒜₁.Letter = 𝒜₂.Letter) (y : 𝒜₁.Letter),
      𝒜₂.isRes (Equiv.cast hL y) = 𝒜₁.isRes y := by intro _ _ h _ _; subst h; rfl
  dsimp only [updateOrd]
  rw [dite_eq_right hp, Equiv.trans_apply, Equiv.trans_apply]
  exact hcast (𝒜 p) _ (Function.update_of_ne hp 𝒜_sel 𝒜).symm _ _

/-- Canonical splitting of `Word_full` (`(𝒟, Y₀) × Rest`) into `Word_x` (`X × Rest`) and
`Word_U` (`𝒰 × Rest`). -/
def wordFullSplitEquiv {L N k_x p_b : ℕ} (n_p : Fin L → ℕ) (p_sel : Fin L)
    (e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N) :
    (∀ p : Fin L, Fin (updateSize n_p p_sel (N + (k_x + 1)) p)) ≃
      (Fin k_x × (∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1))) ⊕
      (∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)) := by
  let Word_full := ∀ p : Fin L, Fin (updateSize n_p p_sel (N + (k_x + 1)) p)
  let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
  let Word_x := Fin k_x × Rest
  let Word_U := ∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)
  let e_sel_full : Fin (updateSize n_p p_sel (N + (k_x + 1)) p_sel) ≃ Fin (N + (k_x + 1)) :=
    finCongr (by simp [updateSize])
  let e_sel_U : Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p_sel) ≃ Fin (p_b + (k_x + 1)) :=
    finCongr (by simp [updateSize])
  let e_ne_full (p : Fin L) (hp : p ≠ p_sel) :
      Fin (updateSize n_p p_sel (N + (k_x + 1)) p) ≃ Fin (n_p p) :=
    finCongr (by simp [updateSize, hp])
  let e_ne_U (p : Fin L) (hp : p ≠ p_sel) :
      Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p) ≃ Fin (n_p p) :=
    finCongr (by simp [updateSize, hp])
  let e_coord : Fin (N + (k_x + 1)) ≃ Fin k_x ⊕ Fin (p_b + (k_x + 1)) :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr e_xd.symm (Equiv.refl _))).trans
      ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv))
  let toF (ν : Word_full) : Word_x ⊕ Word_U :=
    match e_coord (e_sel_full (ν p_sel)) with
    | .inl i => .inl (i, fun p => e_ne_full p.1 p.2 (ν p.1))
    | .inr u => .inr fun p =>
        if h : p = p_sel then h ▸ e_sel_U.symm u
        else (e_ne_U p h).symm (e_ne_full p h (ν p))
  let invF : Word_x ⊕ Word_U → Word_full
    | .inl ⟨i, α⟩ => fun p =>
        if h : p = p_sel then h ▸ e_sel_full.symm (e_coord.symm (.inl i))
        else (e_ne_full p h).symm (α ⟨p, h⟩)
    | .inr ν_U => fun p =>
        if h : p = p_sel then h ▸ e_sel_full.symm (e_coord.symm (.inr (e_sel_U (ν_U p_sel))))
        else (e_ne_full p h).symm (e_ne_U p h (ν_U p))
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun ν => by
        dsimp only [toF, invF]
        cases hc : e_coord (e_sel_full (ν p_sel)) with
        | inl i =>
          funext p; dsimp only; split_ifs with h
          · subst h
            have h1 : e_sel_full (ν p) = e_coord.symm (.inl i) := e_coord.eq_symm_apply.mpr hc
            rw [← h1, Equiv.symm_apply_apply]
          · exact Equiv.symm_apply_apply _ _
        | inr u =>
          funext p; dsimp only
          by_cases h : p = p_sel
          · subst h
            simp only [↓reduceDIte, Equiv.apply_symm_apply]
            have h1 : e_sel_full (ν p) = e_coord.symm (.inr u) := e_coord.eq_symm_apply.mpr hc
            rw [← h1, Equiv.symm_apply_apply]
          · simp only [h, ↓reduceDIte]
            apply Fin.ext; simp [e_ne_full, e_ne_U, finCongr]
      right_inv := fun s => by
        cases s with
        | inl x =>
          rcases x with ⟨i, α⟩
          dsimp only [toF, invF]
          simp only [↓reduceDIte, Equiv.apply_symm_apply]
          congr 1
          exact Prod.ext rfl (funext fun q => by rcases q with ⟨p, hp⟩; simp [hp])
        | inr ν_U =>
          dsimp only [toF, invF]
          simp only [↓reduceDIte, Equiv.apply_symm_apply]
          congr 1
          funext p; split_ifs with h
          · subst h; simp only [Equiv.symm_apply_apply]
          · simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] }

/-- Packaged reverse-basis and depth-matching data for one candidate `c` in two-flag polarization. -/
structure CandMatchData {ι_s : Type*} {tree : GateTree} {k N k_x p_b : ℕ}
    (slots : ι_s → MarkingSlot K tree k)
    (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter)
    (e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N)
    (h : Fin N → ℝ) (H : ℝ) where
  M_c : Matrix (Fin N) (Fin N) (𝓞 K)
  hdet_c : IsUnit M_c.det
  Q_pr : Fin N → Nat.Primes
  hQ_inj : Function.Injective Q_pr
  R_c : Matrix (Fin N) (Fin N) (𝓞 K)
  hR_tri : R_c.IsLowerTriangular
  hR_diag : ∀ j, R_c j j = ((Q_pr j).val : 𝓞 K)
  U_c : Fin (k_x + 1) → Fin N → 𝓞 K
  H_rev : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) (𝓞 K)
  hH_det : IsUnit H_rev.det
  hH_inl : ∀ j l : Fin N, H_rev (finSumFinEquiv (.inl j.rev)) (finSumFinEquiv (.inl l)) = (R_c * M_c) j l
  hH_inr : ∀ (j : Fin N) (r : Fin (k_x + 1)), H_rev (finSumFinEquiv (.inl j.rev)) (finSumFinEquiv (.inr r)) = U_c r j
  -- Jet-layer matching outputs per `(u, lay_idx)`:
  v_int : ι_s → Fin tree.numLeaves → Fin N → Fin N → 𝓞 K
  w_jet : ι_s → Fin tree.numLeaves → Fin N → ℝ
  c_mk : ∀ (u : ι_s) (lay_idx : Fin tree.numLeaves),
    Fin N → {l : Fin N // letterMarkedAt (slots u) 𝒜_D (lay_idx.val + 1) (ord_D l)} → 𝓞 K
  c_av : ι_s → Fin tree.numLeaves → Fin N → Fin N → 𝓞 K
  hw_jet : ∀ u lay_idx i, h i ≤ w_jet u lay_idx i ∧ w_jet u lay_idx i ≤ H ∧
    (w_jet u lay_idx i - h i) / 2 ∈ Set.Icc (0 : ℝ) (H / 2)
  hv_tri : ∀ u lay_idx i, v_int u lay_idx i i ≠ 0 ∧ ∀ j < i, v_int u lay_idx i j = 0
  hcav_jet : ∀ u lay_idx i j, h j < w_jet u lay_idx i → c_av u lay_idx i j = 0
  hdecomp_jet : ∀ u lay_idx i j,
    v_int u lay_idx i j =
      (∑ l : {l : Fin N // letterMarkedAt (slots u) 𝒜_D (lay_idx.val + 1) (ord_D l)},
        c_mk u lay_idx i l * (R_c * M_c).adjugate l.1 j) + c_av u lay_idx i j
  -- Residue-place matching outputs per `(j₀, v ∈ pPlaces K (Q_pr j₀))`:
  v_res : ∀ (j₀ : Fin N), {v : FinPlace K // v ∈ pPlaces K (Q_pr j₀).val} → Fin N → Fin N → 𝓞 K
  w_res : ∀ (j₀ : Fin N), {v : FinPlace K // v ∈ pPlaces K (Q_pr j₀).val} → Fin N → ℝ
  v_ker : ∀ (j₀ : Fin N), {v : FinPlace K // v ∈ pPlaces K (Q_pr j₀).val} → Fin N → Fin N → 𝓞 K
  v_av : ∀ (j₀ : Fin N), {v : FinPlace K // v ∈ pPlaces K (Q_pr j₀).val} → Fin N → Fin N → 𝓞 K
  hw_res : ∀ j₀ v i, h i ≤ w_res j₀ v i ∧ w_res j₀ v i ≤ H ∧
    (w_res j₀ v i - h i) / 2 ∈ Set.Icc (0 : ℝ) (H / 2)
  hv_res_tri : ∀ j₀ v i,
    OAI.NumberTheory.Beal.Width.Res.red v.1 (v_res j₀ v i i) ≠ 0 ∧
    ∀ j < i, OAI.NumberTheory.Beal.Width.Res.red v.1 (v_res j₀ v i j) = 0
  hker_res : ∀ j₀ v i,
    (fun j => OAI.NumberTheory.Beal.Width.Res.red v.1 (v_ker j₀ v i j)) ᵥ*
      (R_c.map (OAI.NumberTheory.Beal.Width.Res.red v.1)) = 0
  hav_res : ∀ j₀ v i j, h j < w_res j₀ v i → v_av j₀ v i j = 0
  hdecomp_res : ∀ j₀ v i j,
    OAI.NumberTheory.Beal.Width.Res.red v.1 (v_res j₀ v i j) =
      OAI.NumberTheory.Beal.Width.Res.red v.1 (v_ker j₀ v i j) +
      OAI.NumberTheory.Beal.Width.Res.red v.1 (v_av j₀ v i j)

/-- Helper: inserting a selected-level index and a `Rest` tuple into `Word_full` or `Word_U`. -/
def insWord {L m : ℕ} (n_p : Fin L → ℕ) (p_sel : Fin L) (idx : Fin m)
    (α : ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)) :
    ∀ p : Fin L, Fin (updateSize n_p p_sel m p) := fun p =>
  if h : p = p_sel then (finCongr (by rw [h, updateSize, Function.update_self])).symm idx
  else (finCongr (by rw [updateSize, Function.update_of_ne h])).symm (α ⟨p, h⟩)

lemma insWord_self {L m : ℕ} (n_p : Fin L → ℕ) (p_sel : Fin L) (idx : Fin m)
    (α : ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)) :
    finCongr (by simp [updateSize]) (insWord n_p p_sel idx α p_sel) = idx := by
  simp [insWord]

lemma insWord_ne {L m : ℕ} (n_p : Fin L → ℕ) (p_sel : Fin L) (idx : Fin m)
    (α : ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)) {p : Fin L} (hp : p ≠ p_sel) :
    finCongr (by simp [updateSize, hp]) (insWord n_p p_sel idx α p) = α ⟨p, hp⟩ := by
  simp [insWord, hp]

/-- Matrix `A_U = [(R_c * M_c)_{·, keep} | U_cᵀ]` of `ℋ_c` restricted to `𝒰 = (keep, Y₀)`. -/
def reverseUMatrix {N k_x p_b : ℕ} (e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N)
    (R_c M_c : Matrix (Fin N) (Fin N) (𝓞 K)) (U_c : Fin (k_x + 1) → Fin N → 𝓞 K) :
    Matrix (Fin N) (Fin (p_b + (k_x + 1))) (𝓞 K) :=
  Matrix.of fun j u_col =>
    match finSumFinEquiv.symm u_col with
    | .inl l => (R_c * M_c) j (e_xd (.inr l))
    | .inr r => U_c r j

def polFacFull {L N k_x : ℕ} (n_p : Fin L → ℕ) (p_sel : Fin L)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (M_sel : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) (𝓞 K))
    (p : Fin L) :
    Matrix (Fin (updateSize n_p p_sel (N + (k_x + 1)) p))
      (Fin (updateSize n_p p_sel (N + (k_x + 1)) p)) (𝓞 K) :=
  if hp : p = p_sel then
    Matrix.reindex (finCongr (by rw [hp]; simp [updateSize])).symm
      (finCongr (by rw [hp]; simp [updateSize])).symm M_sel
  else
    Matrix.reindex (finCongr (by simp [updateSize, hp])).symm
      (finCongr (by simp [updateSize, hp])).symm (M_fac p)

def polFacU {L p_b k_x : ℕ} (n_p : Fin L → ℕ) (p_sel : Fin L)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (p : Fin L) :
    Matrix (Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p))
      (Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)) (𝓞 K) :=
  if hp : p = p_sel then 1
  else
    Matrix.reindex (finCongr (by simp [updateSize, hp])).symm
      (finCongr (by simp [updateSize, hp])).symm (M_fac p)

def polRestOf {L m : ℕ} (n_p : Fin L → ℕ) (p_sel : Fin L)
    (ν : ∀ p : Fin L, Fin (updateSize n_p p_sel m p)) :
    ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1) :=
  fun p => (finCongr (by simp [updateSize, p.2]) : Fin (updateSize n_p p_sel m p.1) ≃ Fin (n_p p.1)) (ν p.1)

def polSelOf {L m : ℕ} (n_p : Fin L → ℕ) (p_sel : Fin L)
    (ν : ∀ p : Fin L, Fin (updateSize n_p p_sel m p)) : Fin m :=
  (finCongr (by simp [updateSize]) : Fin (updateSize n_p p_sel m p_sel) ≃ Fin m) (ν p_sel)

lemma polRestOf_insWord {L m : ℕ} (n_p : Fin L → ℕ) (p_sel : Fin L) (idx : Fin m)
    (α : ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)) :
    polRestOf n_p p_sel (insWord n_p p_sel idx α) = α :=
  funext fun ⟨_, hp⟩ => insWord_ne n_p p_sel idx α hp

lemma polSelOf_insWord {L m : ℕ} (n_p : Fin L → ℕ) (p_sel : Fin L) (idx : Fin m)
    (α : ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)) :
    polSelOf n_p p_sel (insWord n_p p_sel idx α) = idx :=
  insWord_self n_p p_sel idx α

def polRestProd {L : ℕ} (n_p : Fin L → ℕ) (p_sel : Fin L)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (α α' : ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)) : 𝓞 K :=
  ∏ p : {p : Fin L // p ≠ p_sel}, M_fac p.1 (α p) (α' p)

omit [NumberField K] in
lemma polTensorRow {L N k_x : ℕ} (n_p : Fin L → ℕ) (p_sel : Fin L)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (M_sel : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) (𝓞 K))
    (idx : Fin (N + (k_x + 1)))
    (α : ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1))
    (f : (∀ p : Fin L, Fin (updateSize n_p p_sel (N + (k_x + 1)) p)) → 𝓞 K) :
    (∑ ν : (∀ p : Fin L, Fin (updateSize n_p p_sel (N + (k_x + 1)) p)),
        tensorMat (polFacFull n_p p_sel M_fac M_sel) (insWord n_p p_sel idx α) ν * f ν) =
    (∑ l : Fin N, M_sel idx (finSumFinEquiv (.inl l)) *
      ∑ α' : (∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)),
        polRestProd n_p p_sel M_fac α α' * f (insWord n_p p_sel (finSumFinEquiv (.inl l)) α')) +
    (∑ r : Fin (k_x + 1), M_sel idx (finSumFinEquiv (.inr r)) *
      ∑ α' : (∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)),
        polRestProd n_p p_sel M_fac α α' * f (insWord n_p p_sel (finSumFinEquiv (.inr r)) α')) := by
  let Word_full := ∀ p : Fin L, Fin (updateSize n_p p_sel (N + (k_x + 1)) p)
  let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
  let e_wr : Word_full ≃ Fin (N + (k_x + 1)) × Rest :=
    { toFun := fun ν => (polSelOf n_p p_sel ν, polRestOf n_p p_sel ν)
      invFun := fun p => insWord n_p p_sel p.1 p.2
      left_inv := fun ν => funext fun p => by
        dsimp only [insWord, polSelOf, polRestOf]
        split_ifs with h
        · subst h; simp
        · simp
      right_inv := fun ⟨i, α'⟩ => Prod.ext (insWord_self n_p p_sel i α')
        (funext fun ⟨p, hp⟩ => insWord_ne n_p p_sel i α' hp) }
  rw [Fintype.sum_equiv e_wr _ (fun p : Fin (N + (k_x + 1)) × Rest =>
      M_sel idx p.1 * polRestProd n_p p_sel M_fac α p.2 * f (insWord n_p p_sel p.1 p.2)) (fun ν => by
    have hν : insWord n_p p_sel (polSelOf n_p p_sel ν) (polRestOf n_p p_sel ν) = ν := e_wr.left_inv ν
    dsimp only [e_wr, Equiv.coe_fn_mk]
    rw [hν]; congr 1
    unfold tensorMat; simp only [Matrix.of_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p_sel)]
    congr 1
    · dsimp only [polFacFull]; rw [dite_eq_left rfl]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, polSelOf]
      congr 1; exact insWord_self n_p p_sel idx α
    · dsimp only [polRestProd]; symm
      refine Finset.prod_nbij (fun p : {p : Fin L // p ≠ p_sel} => p.1)
        (fun p _ => Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun p hp => ⟨⟨p, (Finset.mem_erase.mp hp).1⟩, Finset.mem_univ _, rfl⟩)
        (fun p _ => by
          dsimp only [polFacFull]; rw [dite_eq_right p.2]
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            insWord_ne n_p p_sel _ _ p.2, polRestOf])),
    Fintype.sum_prod_type, ← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 400000 in
/-- **Step 1–2 of single-candidate two-flag polarization (`single_cand_midpoint_le`)**:
working with an opaque `Original` family `rb_full` and frame `T`, attaches the depth-matched
jets and residue taps at both endpoints `R_fwd` and `R_rev`, interpolates at `t = 1/2`, and
swaps the midpoint literal basis `(ℋ_c, Y₀)` back to `(X_D, Y₀)` via `literal_tap_equiv_of_det_ne_zero`
to prove `(R_mid_full ⊔ R_att_mid).cost ≤ (1 / 2) • (R_fwd.cost + R_rev.cost)`! -/
theorem single_cand_midpoint_le [Profiles] [IsGalois ℚ K]
    {ι_s : Type*} [Fintype ι_s] {k L D : ℕ} {tree : GateTree} {η : ℝ} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (p_sel : Fin L) {N k_x p_b : ℕ} [Nonempty (Fin k_x)]
    (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter)
    (e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (h : Fin N → ℝ) (H : ℝ) (hseq : Antitone h) (hlo : ∀ i, 0 ≤ h i) (hhi : ∀ i, h i ≤ H)
    (cd : CandMatchData slots 𝒜_D ord_D e_xd h H)
    (d_rest : (∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)) → ℝ)
    (hd_nn : ∀ α, 0 ≤ d_rest α)
    {T_P H_run T_M : ℝ} (hd_H : ∀ α, d_rest α + H ≤ T_P)
    (P_L : ℕ) {v_p : FinPlace K} {κ : ℝ} (L_mod : ScaledModel v_p κ) [L_mod.WindowLaws]
    (b : Budget v_p.resPrime)
    (T : Frame L_mod.series (TwoBand.Jets.fontainePrism v_p.resPrime K) b)
    (D_max : ι_s → Fin (b.shifts + 1) → Band)
    (hD_en : ∀ u (m_sh : Fin (b.shifts + 1)), (D_max u m_sh).hi * (3 ^ tree.height * T_P) ≤ b.energy)
    (arr_full : TwoBand.Calibration.Period.MarkerState K
      ((∀ p : Fin L, Fin (updateSize n_p p_sel (N + (k_x + 1)) p)) × (LeafPath tree × Fin a.q)))
    (rb_full : TwoBand.Calibration.Period.Original arr_full.R a.δ ta
      (fun ν p d => (ν, p, d)) (fun _ => a.S.M) H_run) :
    let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
    let Word_full := ∀ p : Fin L, Fin (updateSize n_p p_sel (N + (k_x + 1)) p)
    let M_fwd_sel : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) (𝓞 K) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks cd.M_c 0 0 1)
    let d_fwd (ν : Word_full) : ℝ := d_rest (polRestOf n_p p_sel ν) +
      match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl i => h i | .inr _ => H
    let d_rev (ν : Word_full) : ℝ := d_rest (polRestOf n_p p_sel ν) +
      match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl i => H - h i.rev | .inr _ => 0
    let d_mid (ν : Word_full) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2
    let R_fwd : Read L_mod.series (fun _ => arr_full.A.prod rb_full.E) :=
      ((TwoBand.Calibration.Period.before arr_full.R T_M).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac M_fwd_sel) P_L d_fwd T_P)
          rb_full.typed).read L_mod ⊔ rb_full.C.read L_mod.series 1
    let R_rev : Read L_mod.series (fun _ => arr_full.A.prod rb_full.E) :=
      ((TwoBand.Calibration.Period.before arr_full.R T_M).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac cd.H_rev) P_L d_rev T_P)
          rb_full.typed).read L_mod ⊔ rb_full.C.read L_mod.series 1
    let R_mid_full : Read L_mod.series (fun _ => arr_full.A.prod rb_full.E) :=
      ((TwoBand.Calibration.Period.before arr_full.R T_M).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac 1) P_L d_mid T_P)
          rb_full.typed).read L_mod ⊔ rb_full.C.read L_mod.series 1
    let X_D (α : Rest) (k_q : Fin a.q) (l : Fin N) (w : arr_full.X × rb_full.U) : 𝓞 K :=
      ∑ α' : Rest, polRestProd n_p p_sel M_fac α α' *
        rb_full.out w (insWord n_p p_sel (finSumFinEquiv (.inl l)) α', k_q)
    let Y_0 (α : Rest) (k_q : Fin a.q) (r : Fin (k_x + 1)) (w : arr_full.X × rb_full.U) : 𝓞 K :=
      ∑ α' : Rest, polRestProd n_p p_sel M_fac α α' *
        rb_full.out w (insWord n_p p_sel (finSumFinEquiv (.inr r)) α', k_q)
    let H_c (α : Rest) (k_q : Fin a.q) (j : Fin N) (w : arr_full.X × rb_full.U) : 𝓞 K :=
      (∑ l : Fin N, (cd.R_c * cd.M_c) j l * X_D α k_q l w) +
        ∑ r : Fin (k_x + 1), cd.U_c r j * Y_0 α k_q r w
    let R_att_mid : Read L_mod.series (fun _ => arr_full.A.prod rb_full.E) :=
      (Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
        Finset.univ.sup fun u : ι_s => Finset.univ.sup fun lay_idx : Fin tree.numLeaves =>
        Finset.univ.sup fun m_sh : Fin (b.shifts + 1) => Finset.univ.sup fun i : Fin N =>
          jetRead T I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1)
            (D_max u m_sh) (d_rest α + H / 2 + (cd.w_jet u lay_idx i - h i) / 2)
            (fun w => ∑ j : Fin N, cd.v_int u lay_idx i j * H_c α k_q j w)) ⊔
      (Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
        Finset.univ.sup fun j₀ : Fin N =>
        Finset.univ.sup fun v : {v : FinPlace K // v ∈ pPlaces K (cd.Q_pr j₀).val} =>
        Finset.univ.sup fun i : Fin N =>
          Read.tap (up (d_rest α + H / 2 + (cd.w_res j₀ v i - h i) / 2))
            (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
            (fun _ w => OAI.NumberTheory.Beal.Width.Res.red v.1
              (∑ j : Fin N, cd.v_res j₀ v i j * H_c α k_q j w)))
    (∀ (α : Rest) (k_q : Fin a.q) (u : ι_s) (lay_idx : Fin tree.numLeaves)
        (m_sh : Fin (b.shifts + 1)) (i : Fin N)
        (l : {l : Fin N // letterMarkedAt (slots u) 𝒜_D (lay_idx.val + 1) (ord_D l)})
        (W : World L_mod.series) (z : W.Val (fun _ => arr_full.X × rb_full.U)),
        W.Sees R_fwd z →
        W.Has (T.jet I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1)
          (Strip.rect b (D_max u m_sh) (d_rest α + cd.w_jet u lay_idx i))).raw
          (T.push W (fun i_w w => X_D α k_q l.1 (z i_w w)))) →
    (R_mid_full ⊔ R_att_mid).cost ≤ (1 / 2 : ℝ) • (R_fwd.cost + R_rev.cost) := by
  intro Rest Word_full M_fwd_sel d_fwd d_rev d_mid R_fwd R_rev R_mid_full X_D Y_0 H_c R_att_mid hmk_jet
  let W_c (α : Rest) (k_q : Fin a.q) (j : Fin N) (w : arr_full.X × rb_full.U) : 𝓞 K :=
    ∑ l : Fin N, cd.M_c j l * X_D α k_q l w
  have htensor_row (M_sel : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) (𝓞 K))
      (idx : Fin (N + (k_x + 1))) (α : Rest) (k_q : Fin a.q) (w : arr_full.X × rb_full.U) :
      (∑ ν : Word_full, tensorMat (polFacFull n_p p_sel M_fac M_sel) (insWord n_p p_sel idx α) ν *
        rb_full.out w (ν, k_q)) =
      (∑ l : Fin N, M_sel idx (finSumFinEquiv (.inl l)) * X_D α k_q l w) +
      (∑ r : Fin (k_x + 1), M_sel idx (finSumFinEquiv (.inr r)) * Y_0 α k_q r w) :=
    polTensorRow n_p p_sel M_fac M_sel idx α (fun ν => rb_full.out w (ν, k_q))
  have hY0_typ (α : Rest) (k_q : Fin a.q) (r : Fin (k_x + 1)) :
      (arr_full.A.prod rb_full.E).Typed I (Y_0 α k_q r) := by
    have ht : (arr_full.A.prod rb_full.E).Typed I (fun w =>
        (tensorOutputs (q := a.q) (polFacFull n_p p_sel M_fac 1) 1 (fun _ => 0) 0
          (.inl (insWord n_p p_sel (finSumFinEquiv (.inr r)) α, k_q))).f (rb_full.out w)) :=
      rb_full.typed.post _
    have hEq (w : arr_full.X × rb_full.U) :
        (tensorOutputs (q := a.q) (polFacFull n_p p_sel M_fac 1) 1 (fun _ => 0) 0
          (.inl (insWord n_p p_sel (finSumFinEquiv (.inr r)) α, k_q))).f (rb_full.out w) = Y_0 α k_q r w := by
      change (∑ ν : Word_full, tensorMat (polFacFull n_p p_sel M_fac 1)
        (insWord n_p p_sel (finSumFinEquiv (.inr r)) α) ν * rb_full.out w (ν, k_q)) = Y_0 α k_q r w
      rw [htensor_row 1]
      simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, Sum.inr_ne_inl,
        ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_const_zero, zero_add, Finset.sum_ite_eq, Finset.mem_univ]
    exact fun x y hxy => by rw [← hEq x, ← hEq y]; exact ht hxy
  have hH_typ (α : Rest) (k_q : Fin a.q) (j : Fin N) :
      (arr_full.A.prod rb_full.E).Typed I (H_c α k_q j) := by
    have ht : (arr_full.A.prod rb_full.E).Typed I (fun w =>
        (tensorOutputs (q := a.q) (polFacFull n_p p_sel M_fac cd.H_rev) 1 (fun _ => 0) 0
          (.inl (insWord n_p p_sel (finSumFinEquiv (.inl j.rev)) α, k_q))).f (rb_full.out w)) :=
      rb_full.typed.post _
    have hEq (w : arr_full.X × rb_full.U) :
        (tensorOutputs (q := a.q) (polFacFull n_p p_sel M_fac cd.H_rev) 1 (fun _ => 0) 0
          (.inl (insWord n_p p_sel (finSumFinEquiv (.inl j.rev)) α, k_q))).f (rb_full.out w) = H_c α k_q j w := by
      change (∑ ν : Word_full, tensorMat (polFacFull n_p p_sel M_fac cd.H_rev)
        (insWord n_p p_sel (finSumFinEquiv (.inl j.rev)) α) ν * rb_full.out w (ν, k_q)) = H_c α k_q j w
      rw [htensor_row cd.H_rev]
      dsimp only [H_c]
      simp_rw [cd.hH_inl, cd.hH_inr]
    exact fun x y hxy => by rw [← hEq x, ← hEq y]; exact ht hxy
  let R_common_fwd : Read L_mod.series (fun _ => arr_full.A.prod rb_full.E) :=
    Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
      (Finset.univ.sup fun j : Fin N =>
        Read.tap (up (d_rest α + h j)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
          (fun _ w => H_c α k_q j w)) ⊔
      (Finset.univ.sup fun r : Fin (k_x + 1) =>
        Read.tap (up (d_rest α + H)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
          (fun _ w => Y_0 α k_q r w))
  let R_common_rev : Read L_mod.series (fun _ => arr_full.A.prod rb_full.E) :=
    Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
      (Finset.univ.sup fun j : Fin N =>
        Read.tap (up (d_rest α + (H - h j))) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
          (fun _ w => H_c α k_q j w)) ⊔
      (Finset.univ.sup fun r : Fin (k_x + 1) =>
        Read.tap (up (d_rest α)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
          (fun _ w => Y_0 α k_q r w))
  let R_common_mid : Read L_mod.series (fun _ => arr_full.A.prod rb_full.E) :=
    Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
      (Finset.univ.sup fun j : Fin N =>
        Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
          (fun _ w => H_c α k_q j w)) ⊔
      (Finset.univ.sup fun r : Fin (k_x + 1) =>
        Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
          (fun _ w => Y_0 α k_q r w))
  let R_base_full : Read L_mod.series (fun _ => arr_full.A.prod rb_full.E) :=
    ((TwoBand.Calibration.Period.before arr_full.R T_M).pull Env.local_fst +
      TwoBand.Calibration.Period.outputs (fun s : Word_full × Fin a.q => prefixOutput P_L s.1 s.2 T_P)
        rb_full.typed).read L_mod ⊔ rb_full.C.read L_mod.series 1
  let R_att_jet (ht : Rest → ι_s → Fin tree.numLeaves → Fin N → ℝ) :
      Read L_mod.series (fun _ => arr_full.A.prod rb_full.E) :=
    Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
    Finset.univ.sup fun u : ι_s => Finset.univ.sup fun lay_idx : Fin tree.numLeaves =>
    Finset.univ.sup fun m_sh : Fin (b.shifts + 1) => Finset.univ.sup fun i : Fin N =>
      jetRead T I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1)
        (D_max u m_sh) (ht α u lay_idx i)
        (fun w => ∑ j : Fin N, cd.v_int u lay_idx i j * H_c α k_q j w)
  let R_att_res (ht : ∀ (_α : Rest) (j₀ : Fin N),
        {v : FinPlace K // v ∈ pPlaces K (cd.Q_pr j₀).val} → Fin N → ℝ) :
      Read L_mod.series (fun _ => arr_full.A.prod rb_full.E) :=
    Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
    Finset.univ.sup fun j₀ : Fin N =>
    Finset.univ.sup fun v : {v : FinPlace K // v ∈ pPlaces K (cd.Q_pr j₀).val} =>
    Finset.univ.sup fun i : Fin N =>
      Read.tap (up (ht α j₀ v i)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
        (fun _ w => OAI.NumberTheory.Beal.Width.Res.red v.1
          (∑ j : Fin N, cd.v_res j₀ v i j * H_c α k_q j w))
  have hbase_le (M_sel : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) (𝓞 K)) (d_v : Word_full → ℝ) :
      R_base_full ≤
        ((TwoBand.Calibration.Period.before arr_full.R T_M).pull Env.local_fst +
          TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac M_sel) P_L d_v T_P)
            rb_full.typed).read L_mod ⊔ rb_full.C.read L_mod.series 1 := by
    refine Read.le_iff.mpr fun W z hz => ?_
    rw [World.sees_sup, Test.read_add, World.sees_sup, TwoBand.Calibration.Period.sees_outputs] at hz ⊢
    exact ⟨⟨hz.1.1, hz.1.2.1, fun s => hz.1.2.2 (.inr s)⟩, hz.2⟩
  have hfwd_WY (W : World L_mod.series) (z : W.Val (fun _ => arr_full.X × rb_full.U))
      (hz : W.Sees R_fwd z) (α : Rest) (k_q : Fin a.q) :
      (∀ l : Fin N, W.At (up (d_rest α + h l)) (fun i w => W_c α k_q l (z i w))) ∧
      (∀ r : Fin (k_x + 1), W.At (up (d_rest α + H)) (fun i w => Y_0 α k_q r (z i w))) := by
    rw [World.sees_sup, Test.read_add, World.sees_sup, TwoBand.Calibration.Period.sees_outputs] at hz
    constructor
    · intro l
      have h1 := hz.1.2.2 (.inl (insWord n_p p_sel (finSumFinEquiv (.inl l)) α, k_q))
      have hd_eq : d_fwd (insWord n_p p_sel (finSumFinEquiv (.inl l)) α) = d_rest α + h l := by
        dsimp only [d_fwd]; rw [polSelOf_insWord, polRestOf_insWord]; simp
      have hf_eq (w : arr_full.X × rb_full.U) :
          (tensorOutputs (q := a.q) (polFacFull n_p p_sel M_fac M_fwd_sel) P_L d_fwd T_P
            (.inl (insWord n_p p_sel (finSumFinEquiv (.inl l)) α, k_q))).f (rb_full.out w) = W_c α k_q l w := by
        change (∑ ν : Word_full, tensorMat (polFacFull n_p p_sel M_fac M_fwd_sel)
          (insWord n_p p_sel (finSumFinEquiv (.inl l)) α) ν * rb_full.out w (ν, k_q)) = _
        rw [htensor_row M_fwd_sel]
        simp [M_fwd_sel, W_c, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks]
      change W.At (X := fun _ => 𝓞 K) (up (d_fwd (insWord n_p p_sel (finSumFinEquiv (.inl l)) α)))
        (fun i w => (tensorOutputs (q := a.q) (polFacFull n_p p_sel M_fac M_fwd_sel) P_L d_fwd T_P
          (.inl (insWord n_p p_sel (finSumFinEquiv (.inl l)) α, k_q))).f (rb_full.out (z i w))) at h1
      simpa only [hd_eq, hf_eq] using h1
    · intro r
      have h1 := hz.1.2.2 (.inl (insWord n_p p_sel (finSumFinEquiv (.inr r)) α, k_q))
      have hd_eq : d_fwd (insWord n_p p_sel (finSumFinEquiv (.inr r)) α) = d_rest α + H := by
        dsimp only [d_fwd]; rw [polSelOf_insWord, polRestOf_insWord]; simp
      have hf_eq (w : arr_full.X × rb_full.U) :
          (tensorOutputs (q := a.q) (polFacFull n_p p_sel M_fac M_fwd_sel) P_L d_fwd T_P
            (.inl (insWord n_p p_sel (finSumFinEquiv (.inr r)) α, k_q))).f (rb_full.out w) = Y_0 α k_q r w := by
        change (∑ ν : Word_full, tensorMat (polFacFull n_p p_sel M_fac M_fwd_sel)
          (insWord n_p p_sel (finSumFinEquiv (.inr r)) α) ν * rb_full.out w (ν, k_q)) = _
        rw [htensor_row M_fwd_sel]
        simp [M_fwd_sel, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks, Matrix.one_apply]
      change W.At (X := fun _ => 𝓞 K) (up (d_fwd (insWord n_p p_sel (finSumFinEquiv (.inr r)) α)))
        (fun i w => (tensorOutputs (q := a.q) (polFacFull n_p p_sel M_fac M_fwd_sel) P_L d_fwd T_P
          (.inl (insWord n_p p_sel (finSumFinEquiv (.inr r)) α, k_q))).f (rb_full.out (z i w))) at h1
      simpa only [hd_eq, hf_eq] using h1
  have hfwd_H (W : World L_mod.series) (z : W.Val (fun _ => arr_full.X × rb_full.U))
      (hz : W.Sees R_fwd z) (α : Rest) (k_q : Fin a.q) (j : Fin N) :
      W.At (up (d_rest α + h j)) (fun i w => H_c α k_q j (z i w)) := by
    obtain ⟨hW_at, hY_at⟩ := hfwd_WY W z hz α k_q
    have hEq (w : arr_full.X × rb_full.U) :
        H_c α k_q j w = (∑ l : Fin N, cd.R_c j l * W_c α k_q l w) +
          ∑ r : Fin (k_x + 1), cd.U_c r j * Y_0 α k_q r w := by
      dsimp only [H_c, W_c]; congr 1
      simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
    simp_rw [hEq]
    have h1 : W.At (up (d_rest α + h j))
        (fun i w => ∑ l : Fin N, cd.R_c j l * W_c α k_q l (z i w)) := by
      refine at_sum_lab L_mod Finset.univ (fun l i w => cd.R_c j l * W_c α k_q l (z i w)) fun l _ => ?_
      by_cases hlj : l ≤ j
      · exact ((hW_at l).cool fun _ => by simpa using show d_rest α + h j ≤ d_rest α + h l by linarith [hseq hlj]).map
          (fun _ x => cd.R_c j l * x)
      · have h0 : cd.R_c j l = 0 := cd.hR_tri (not_le.mp hlj)
        simp only [h0, zero_mul]; exact World.at_const W _ (fun _ => (0 : 𝓞 K))
    have h2 : W.At (up (d_rest α + h j))
        (fun i w => ∑ r : Fin (k_x + 1), cd.U_c r j * Y_0 α k_q r (z i w)) :=
      at_sum_lab L_mod Finset.univ (fun r i w => cd.U_c r j * Y_0 α k_q r (z i w)) fun r _ =>
        ((hY_at r).cool fun _ => by simpa using show d_rest α + h j ≤ d_rest α + H by linarith [hhi j]).map
          (fun _ x => cd.U_c r j * x)
    exact h1.map₂ h2 (fun _ => (· + ·))
  have hcommon_fwd_le : R_common_fwd ≤ R_fwd := by
    refine Finset.sup_le fun α _ => Finset.sup_le fun k_q _ => sup_le ?_ ?_
    · refine Finset.sup_le fun j _ => Read.le_iff.mpr fun W z hz =>
        World.sees_tap.mpr ⟨hz.assigns, hfwd_H W z hz α k_q j⟩
    · refine Finset.sup_le fun r _ => Read.le_iff.mpr fun W z hz =>
        World.sees_tap.mpr ⟨hz.assigns, (hfwd_WY W z hz α k_q).2 r⟩
  have hrev_HY (W : World L_mod.series) (z : W.Val (fun _ => arr_full.X × rb_full.U))
      (hz : W.Sees R_rev z) (α : Rest) (k_q : Fin a.q) :
      (∀ j : Fin N, W.At (up (d_rest α + (H - h j))) (fun i w => H_c α k_q j (z i w))) ∧
      (∀ r : Fin (k_x + 1), W.At (up (d_rest α)) (fun i w => Y_0 α k_q r (z i w))) := by
    rw [World.sees_sup, Test.read_add, World.sees_sup, TwoBand.Calibration.Period.sees_outputs] at hz
    have hrow_at (idx : Fin (N + (k_x + 1))) :
        W.At (up (d_rev (insWord n_p p_sel idx α)))
          (fun i w => (∑ l : Fin N, cd.H_rev idx (finSumFinEquiv (.inl l)) * X_D α k_q l (z i w)) +
            ∑ r : Fin (k_x + 1), cd.H_rev idx (finSumFinEquiv (.inr r)) * Y_0 α k_q r (z i w)) := by
      have h1 := hz.1.2.2 (.inl (insWord n_p p_sel idx α, k_q))
      change W.At (X := fun _ => 𝓞 K) (up (d_rev (insWord n_p p_sel idx α)))
        (fun i w => ∑ ν : Word_full, tensorMat (polFacFull n_p p_sel M_fac cd.H_rev) (insWord n_p p_sel idx α) ν *
          rb_full.out (z i w) (ν, k_q)) at h1
      simpa only [htensor_row cd.H_rev] using h1
    constructor
    · intro j
      have h1 := hrow_at (finSumFinEquiv (.inl j.rev))
      have hd_eq : d_rev (insWord n_p p_sel (finSumFinEquiv (.inl j.rev)) α) = d_rest α + (H - h j) := by
        dsimp only [d_rev]; rw [polSelOf_insWord, polRestOf_insWord]; simp
      rw [hd_eq] at h1
      simpa only [H_c, cd.hH_inl, cd.hH_inr] using h1
    · intro r
      have hrow_base (idx : Fin (N + (k_x + 1))) :
          W.At (up (d_rest α))
            (fun i w => ∑ col : Fin (N + (k_x + 1)), cd.H_rev idx col *
              (match finSumFinEquiv.symm col with | .inl l => X_D α k_q l (z i w) | .inr r' => Y_0 α k_q r' (z i w))) := by
        have h1 := hrow_at idx
        have hge : d_rest α ≤ d_rev (insWord n_p p_sel idx α) := by
          dsimp only [d_rev]; rw [polSelOf_insWord, polRestOf_insWord]
          cases finSumFinEquiv.symm idx with
          | inl i => linarith [hhi i.rev]
          | inr _ => linarith
        have h2 : W.At (up (d_rest α)) _ := h1.cool fun _ => by simpa using hge
        have hsum_eq (w : arr_full.X × rb_full.U) :
            (∑ col : Fin (N + (k_x + 1)), cd.H_rev idx col *
              (match finSumFinEquiv.symm col with | .inl l => X_D α k_q l w | .inr r' => Y_0 α k_q r' w)) =
            (∑ l : Fin N, cd.H_rev idx (finSumFinEquiv (.inl l)) * X_D α k_q l w) +
            ∑ r' : Fin (k_x + 1), cd.H_rev idx (finSumFinEquiv (.inr r')) * Y_0 α k_q r' w := by
          rw [← Fintype.sum_equiv finSumFinEquiv
            (fun s : Fin N ⊕ Fin (k_x + 1) => cd.H_rev idx (finSumFinEquiv s) *
              (match finSumFinEquiv.symm (finSumFinEquiv s) with
                | .inl l => X_D α k_q l w | .inr r' => Y_0 α k_q r' w))
            _ (fun _ => rfl), Fintype.sum_sum_type]
          simp
        simpa only [hsum_eq] using h2
      let inv_det : 𝓞 K := (cd.hH_det.unit⁻¹ : (𝓞 K)ˣ)
      have hmul_inv : (inv_det • cd.H_rev.adjugate) * cd.H_rev = 1 := by
        rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, show inv_det * cd.H_rev.det = 1 from cd.hH_det.unit.inv_val, one_smul]
      have hY_eq (w : arr_full.X × rb_full.U) :
          Y_0 α k_q r w = ∑ idx : Fin (N + (k_x + 1)),
            (inv_det • cd.H_rev.adjugate) (finSumFinEquiv (.inr r)) idx *
              (∑ col : Fin (N + (k_x + 1)), cd.H_rev idx col *
                (match finSumFinEquiv.symm col with | .inl l => X_D α k_q l w | .inr r' => Y_0 α k_q r' w)) := by
        simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
        have hterm (col : Fin (N + (k_x + 1))) :
            (∑ idx : Fin (N + (k_x + 1)),
              (inv_det • cd.H_rev.adjugate) (finSumFinEquiv (.inr r)) idx * cd.H_rev idx col *
                (match finSumFinEquiv.symm col with | .inl l => X_D α k_q l w | .inr r' => Y_0 α k_q r' w)) =
            (if finSumFinEquiv (.inr r) = col then (1 : 𝓞 K) else 0) *
              (match finSumFinEquiv.symm col with | .inl l => X_D α k_q l w | .inr r' => Y_0 α k_q r' w) := by
          rw [← Finset.sum_mul]; congr 1
          have h1 := congrFun (congrFun hmul_inv (finSumFinEquiv (.inr r))) col
          simpa only [Matrix.mul_apply, Matrix.one_apply] using h1
        simp_rw [hterm]
        rw [Finset.sum_eq_single (finSumFinEquiv (.inr r))]
        · simp
        · intro col _ hne; rw [ite_eq_right (Ne.symm hne), zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hY_eq]
      exact at_sum_lab L_mod Finset.univ
        (fun idx i w => (inv_det • cd.H_rev.adjugate) (finSumFinEquiv (.inr r)) idx *
          (∑ col : Fin (N + (k_x + 1)), cd.H_rev idx col *
            (match finSumFinEquiv.symm col with | .inl l => X_D α k_q l (z i w) | .inr r' => Y_0 α k_q r' (z i w))))
        fun idx _ =>
          (hrow_base idx).map (fun _ x => (inv_det • cd.H_rev.adjugate) (finSumFinEquiv (.inr r)) idx * x)
  have hcommon_rev_le : R_common_rev ≤ R_rev := by
    refine Finset.sup_le fun α _ => Finset.sup_le fun k_q _ => sup_le ?_ ?_
    · refine Finset.sup_le fun j _ => Read.le_iff.mpr fun W z hz =>
        World.sees_tap.mpr ⟨hz.assigns, (hrev_HY W z hz α k_q).1 j⟩
    · refine Finset.sup_le fun r _ => Read.le_iff.mpr fun W z hz =>
        World.sees_tap.mpr ⟨hz.assigns, (hrev_HY W z hz α k_q).2 r⟩
  have hjet_fwd_le : R_att_jet (fun α u lay_idx i => d_rest α + cd.w_jet u lay_idx i) ≤ R_fwd := by
    refine Finset.sup_le fun α _ => Finset.sup_le fun k_q _ => Finset.sup_le fun u _ =>
      Finset.sup_le fun lay_idx _ => Finset.sup_le fun m_sh _ => Finset.sup_le fun i _ =>
      Read.le_iff.mpr fun W z hz => ?_
    have hz_ass := hz.assigns
    have hht_nn : 0 ≤ d_rest α + cd.w_jet u lay_idx i :=
      add_nonneg (hd_nn α) ((hlo i).trans (cd.hw_jet u lay_idx i).1)
    have hvf_typ : (arr_full.A.prod rb_full.E).Typed I
        (fun w => ∑ j : Fin N, cd.v_int u lay_idx i j * H_c α k_q j w) :=
      env_typed_finset_sum Finset.univ (fun j w => cd.v_int u lay_idx i j * H_c α k_q j w)
        fun j _ => (hH_typ α k_q j).post (fun x => cd.v_int u lay_idx i j * x)
    refine (sees_jetRead T I _ _ _ _ hvf_typ).mpr ⟨hz_ass, ?_⟩
    let RM := cd.R_c * cd.M_c
    let Marked := {l : Fin N // letterMarkedAt (slots u) 𝒜_D (lay_idx.val + 1) (ord_D l)}
    let Term1 (w : arr_full.X × rb_full.U) : 𝓞 K :=
      ∑ l : Marked, (cd.c_mk u lay_idx i l * RM.det) * X_D α k_q l.1 w
    let Term2 (w : arr_full.X × rb_full.U) : 𝓞 K :=
      ∑ r : Fin (k_x + 1), (∑ l : Marked, cd.c_mk u lay_idx i l *
        (∑ j : Fin N, RM.adjugate l.1 j * cd.U_c r j)) * Y_0 α k_q r w
    let Term3 (w : arr_full.X × rb_full.U) : 𝓞 K :=
      ∑ j : Fin N, cd.c_av u lay_idx i j * H_c α k_q j w
    have hsum_decomp (w : arr_full.X × rb_full.U) :
        (∑ j : Fin N, cd.v_int u lay_idx i j * H_c α k_q j w) = Term1 w + Term2 w + Term3 w := by
      have hv_sub : (∑ j : Fin N, cd.v_int u lay_idx i j * H_c α k_q j w) =
          (∑ j : Fin N, (∑ l : Marked, cd.c_mk u lay_idx i l * RM.adjugate l.1 j) * H_c α k_q j w) +
          Term3 w := by
        simp_rw [cd.hdecomp_jet u lay_idx i, add_mul, Finset.sum_add_distrib]; rfl
      rw [hv_sub]; congr 1
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      have hinner (l : Marked) :
          (∑ j : Fin N, cd.c_mk u lay_idx i l * RM.adjugate l.1 j * H_c α k_q j w) =
          (cd.c_mk u lay_idx i l * RM.det) * X_D α k_q l.1 w +
          ∑ r : Fin (k_x + 1), (cd.c_mk u lay_idx i l *
            (∑ j : Fin N, RM.adjugate l.1 j * cd.U_c r j)) * Y_0 α k_q r w := by
        have h1 (j : Fin N) :
            cd.c_mk u lay_idx i l * RM.adjugate l.1 j * H_c α k_q j w =
              cd.c_mk u lay_idx i l * (RM.adjugate l.1 j * ∑ l' : Fin N, RM j l' * X_D α k_q l' w) +
              cd.c_mk u lay_idx i l * (RM.adjugate l.1 j * ∑ r : Fin (k_x + 1), cd.U_c r j * Y_0 α k_q r w) := by
          dsimp only [H_c, RM]; ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
        · rw [mul_assoc]; congr 1
          simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
          have h_adj (l' : Fin N) :
              (∑ j : Fin N, RM.adjugate l.1 j * RM j l' * X_D α k_q l' w) =
                (if l.1 = l' then RM.det else 0) * X_D α k_q l' w := by
            rw [← Finset.sum_mul]; congr 1
            have hmul := congrFun (congrFun (Matrix.adjugate_mul RM) l.1) l'
            simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
              mul_ite, mul_one, mul_zero] using hmul
          simp_rw [h_adj]
          rw [Finset.sum_eq_single l.1]
          · simp
          · intro l' _ hne; simp [Ne.symm hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hinner, Finset.sum_add_distrib]; congr 1
      dsimp only [Term2]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
    have hT1 : W.Has (T.jet I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1)
        (Strip.rect b (D_max u m_sh) (d_rest α + cd.w_jet u lay_idx i))).raw
        (T.push W (fun i_w w => Term1 (z i_w w))) := by
      have hlin := TwoBand.Calibration.has_jet_linear_comb T Finset.univ
        (fun l : Marked => cd.c_mk u lay_idx i l * RM.det)
        (fun l i_w w => X_D α k_q l.1 (z i_w w))
        (fun l _ => hmk_jet α k_q u lay_idx m_sh i l W z hz)
      exact hlin.congr (.of_forall fun i_w => funext fun ω => by
        simp [Frame.push, Term1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul])
    have hT2 : W.Has (T.jet I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1)
        (Strip.rect b (D_max u m_sh) (d_rest α + cd.w_jet u lay_idx i))).raw
        (T.push W (fun i_w w => Term2 (z i_w w))) := by
      have hY_at := (hfwd_WY W z hz α k_q).2
      have hT2_at : W.At (up (d_rest α + cd.w_jet u lay_idx i)) (fun i_w w => Term2 (z i_w w)) :=
        at_sum_lab L_mod Finset.univ
          (fun r i_w w => (∑ l : Marked, cd.c_mk u lay_idx i l *
            (∑ j : Fin N, RM.adjugate l.1 j * cd.U_c r j)) * Y_0 α k_q r (z i_w w))
          fun r _ =>
            ((hY_at r).cool fun _ => by
              simpa using (show d_rest α + cd.w_jet u lay_idx i ≤ d_rest α + H by
                linarith [(cd.hw_jet u lay_idx i).2.1])).map
              (fun _ x => (∑ l : Marked, cd.c_mk u lay_idx i l *
                (∑ j : Fin N, RM.adjugate l.1 j * cd.U_c r j)) * x)
      have hT2_typ : W.Typed I (fun i_w w => Term2 (z i_w w)) :=
        assigns_typed_lab L_mod hz_ass Term2
          (env_typed_finset_sum Finset.univ
            (fun r w => (∑ l : Marked, cd.c_mk u lay_idx i l *
              (∑ j : Fin N, RM.adjugate l.1 j * cd.U_c r j)) * Y_0 α k_q r w)
            fun r _ => (hY0_typ α k_q r).post (fun x => (∑ l : Marked, cd.c_mk u lay_idx i l *
              (∑ j : Fin N, RM.adjugate l.1 j * cd.U_c r j)) * x))
      exact has_jet_of_at_tap T hht_nn hT2_typ hT2_at
    have hT3 : W.Has (T.jet I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1)
        (Strip.rect b (D_max u m_sh) (d_rest α + cd.w_jet u lay_idx i))).raw
        (T.push W (fun i_w w => Term3 (z i_w w))) := by
      have hT3_at : W.At (up (d_rest α + cd.w_jet u lay_idx i)) (fun i_w w => Term3 (z i_w w)) := by
        refine at_sum_lab L_mod Finset.univ (fun j i_w w => cd.c_av u lay_idx i j * H_c α k_q j (z i_w w)) fun j _ => ?_
        by_cases hj : cd.w_jet u lay_idx i ≤ h j
        · exact ((hfwd_H W z hz α k_q j).cool fun _ => by simpa using show d_rest α + cd.w_jet u lay_idx i ≤ d_rest α + h j by linarith).map
            (fun _ x => cd.c_av u lay_idx i j * x)
        · have h0 : cd.c_av u lay_idx i j = 0 := cd.hcav_jet u lay_idx i j (lt_of_not_ge hj)
          simp only [h0, zero_mul]; exact World.at_const W _ (fun _ => (0 : 𝓞 K))
      have hT3_typ : W.Typed I (fun i_w w => Term3 (z i_w w)) :=
        assigns_typed_lab L_mod hz_ass Term3
          (env_typed_finset_sum Finset.univ (fun j w => cd.c_av u lay_idx i j * H_c α k_q j w)
            fun j _ => (hH_typ α k_q j).post (fun x => cd.c_av u lay_idx i j * x))
      exact has_jet_of_at_tap T hht_nn hT3_typ hT3_at
    have hadd := TwoBand.Calibration.has_jet_linear_comb T (Finset.univ : Finset (Fin 3))
      (fun _ => (1 : 𝓞 K))
      (fun idx i_w w => match idx with | 0 => Term1 (z i_w w) | 1 => Term2 (z i_w w) | 2 => Term3 (z i_w w))
      (fun idx _ => by fin_cases idx; exacts [hT1, hT2, hT3])
    refine hadd.congr (.of_forall fun i_w => funext fun ω => congrArg (T.global i_w) ?_)
    simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, one_mul, hsum_decomp]
  have hjet_rev_le : R_att_jet (fun α _ _ i => d_rest α + (H - h i)) ≤ R_rev := by
    refine Finset.sup_le fun α _ => Finset.sup_le fun k_q _ => Finset.sup_le fun u _ =>
      Finset.sup_le fun lay_idx _ => Finset.sup_le fun m_sh _ => Finset.sup_le fun i _ =>
      Read.le_iff.mpr fun W z hz => ?_
    have hz_ass := hz.assigns
    have hht_nn : 0 ≤ d_rest α + (H - h i) := by linarith [hd_nn α, hhi i]
    have hvf_typ : (arr_full.A.prod rb_full.E).Typed I
        (fun w => ∑ j : Fin N, cd.v_int u lay_idx i j * H_c α k_q j w) :=
      env_typed_finset_sum Finset.univ (fun j w => cd.v_int u lay_idx i j * H_c α k_q j w)
        fun j _ => (hH_typ α k_q j).post (fun x => cd.v_int u lay_idx i j * x)
    refine (sees_jetRead T I _ _ _ _ hvf_typ).mpr ⟨hz_ass, ?_⟩
    have hat : W.At (up (d_rest α + (H - h i)))
        (fun i_w w => ∑ j : Fin N, cd.v_int u lay_idx i j * H_c α k_q j (z i_w w)) := by
      refine at_sum_lab L_mod Finset.univ (fun j i_w w => cd.v_int u lay_idx i j * H_c α k_q j (z i_w w)) fun j _ => ?_
      by_cases hji : j < i
      · simp_rw [(cd.hv_tri u lay_idx i).2 j hji, zero_mul]
        exact World.at_const W _ (fun _ => (0 : 𝓞 K))
      · have hij : i ≤ j := not_lt.mp hji
        exact (((hrev_HY W z hz α k_q).1 j).cool fun _ => by
          simpa using show d_rest α + (H - h i) ≤ d_rest α + (H - h j) by linarith [hseq hij]).map
            (fun _ x => cd.v_int u lay_idx i j * x)
    have htyp : W.Typed I (fun i_w w => ∑ j : Fin N, cd.v_int u lay_idx i j * H_c α k_q j (z i_w w)) :=
      assigns_typed_lab L_mod hz_ass (fun w => ∑ j : Fin N, cd.v_int u lay_idx i j * H_c α k_q j w) hvf_typ
    exact has_jet_of_at_tap T hht_nn htyp hat
  have hres_fwd_le : R_att_res (fun α j₀ v i => d_rest α + cd.w_res j₀ v i) ≤ R_fwd := by
    refine Finset.sup_le fun α _ => Finset.sup_le fun k_q _ => Finset.sup_le fun j₀ _ =>
      Finset.sup_le fun v _ => Finset.sup_le fun i _ => Read.le_iff.mpr fun W z hz => ?_
    refine World.sees_tap.mpr ⟨hz.assigns, ?_⟩
    let v0 : FinPlace K := v.1
    let red := OAI.NumberTheory.Beal.Width.Res.red v0
    let vr : Fin N → 𝓞 K := cd.v_res j₀ v i
    let vk : Fin N → 𝓞 K := cd.v_ker j₀ v i
    let va : Fin N → 𝓞 K := cd.v_av j₀ v i
    have hred_eq (w : arr_full.X × rb_full.U) :
        red (∑ j : Fin N, vr j * H_c α k_q j w) =
          (∑ r : Fin (k_x + 1), red (∑ j : Fin N, vk j * cd.U_c r j) * red (Y_0 α k_q r w)) +
          ∑ j : Fin N, red (va j) * red (H_c α k_q j w) := by
      have hsp (j : Fin N) : red (vr j * H_c α k_q j w) =
          red (vk j * H_c α k_q j w) + red (va j) * red (H_c α k_q j w) := by
        rw [map_mul, cd.hdecomp_res j₀ v i j, add_mul, ← map_mul]
      rw [map_sum]; simp_rw [hsp, Finset.sum_add_distrib, ← map_sum]; congr 1
      have hker_ring : (∑ j : Fin N, vk j * H_c α k_q j w) =
          (∑ l : Fin N, (∑ j : Fin N, vk j * cd.R_c j l) * W_c α k_q l w) +
          ∑ r : Fin (k_x + 1), (∑ j : Fin N, vk j * cd.U_c r j) * Y_0 α k_q r w := by
        have hH_rew (j : Fin N) : H_c α k_q j w = (∑ l : Fin N, cd.R_c j l * W_c α k_q l w) +
            ∑ r : Fin (k_x + 1), cd.U_c r j * Y_0 α k_q r w := by
          dsimp only [H_c, W_c]; congr 1
          simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
        simp_rw [hH_rew, mul_add, Finset.sum_add_distrib]; congr 1
        · simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
        · simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
      rw [hker_ring, map_add, map_sum, map_sum]
      have hker0 : (∑ l : Fin N, red ((∑ j : Fin N, vk j * cd.R_c j l) * W_c α k_q l w)) = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [map_mul, map_sum]
        have hkl := congrFun (cd.hker_res j₀ v i) l
        simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at hkl
        have hsum0 : (∑ j : Fin N, red (vk j * cd.R_c j l)) = 0 := by
          have h1 : (∑ j : Fin N, red (vk j * cd.R_c j l)) = ∑ j : Fin N, red (vk j) * red (cd.R_c j l) :=
            Finset.sum_congr rfl fun j _ => map_mul red _ _
          rw [h1]; exact hkl
        rw [hsum0, zero_mul]
      rw [hker0, zero_add]
      exact Finset.sum_congr rfl fun _ _ => map_mul red _ _
    change W.At (up (d_rest α + cd.w_res j₀ v i)) (fun i_w w => red (∑ j : Fin N, vr j * H_c α k_q j (z i_w w)))
    simp_rw [hred_eq]
    have h1 : W.At (up (d_rest α + cd.w_res j₀ v i))
        (fun i_w w => ∑ r : Fin (k_x + 1), red (∑ j : Fin N, vk j * cd.U_c r j) *
          red (Y_0 α k_q r (z i_w w))) :=
      at_sum_lab L_mod Finset.univ
        (fun r i_w w => red (∑ j : Fin N, vk j * cd.U_c r j) * red (Y_0 α k_q r (z i_w w)))
        fun r _ =>
          (((hfwd_WY W z hz α k_q).2 r).cool fun _ => by
            simpa using show d_rest α + cd.w_res j₀ v i ≤ d_rest α + H by linarith [(cd.hw_res j₀ v i).2.1]).map
            (fun _ x => red (∑ j : Fin N, vk j * cd.U_c r j) * red x)
    have h2 : W.At (up (d_rest α + cd.w_res j₀ v i))
        (fun i_w w => ∑ j : Fin N, red (va j) * red (H_c α k_q j (z i_w w))) := by
      refine at_sum_lab L_mod Finset.univ (fun j i_w w => red (va j) * red (H_c α k_q j (z i_w w))) fun j _ => ?_
      by_cases hj : cd.w_res j₀ v i ≤ h j
      · exact ((hfwd_H W z hz α k_q j).cool fun _ => by
          simpa using show d_rest α + cd.w_res j₀ v i ≤ d_rest α + h j by linarith).map
          (fun _ x => red (va j) * red x)
      · have hva0 : va j = 0 := cd.hav_res j₀ v i j (lt_of_not_ge hj)
        simp only [hva0, map_zero, zero_mul]
        exact World.at_const W _ (fun _ => (0 : OAI.NumberTheory.Beal.Width.Res v0))
    exact h1.map₂ h2 (fun _ => (· + ·))
  have hres_rev_le : R_att_res (fun α _ _ i => d_rest α + (H - h i)) ≤ R_rev := by
    refine Finset.sup_le fun α _ => Finset.sup_le fun k_q _ => Finset.sup_le fun j₀ _ =>
      Finset.sup_le fun v _ => Finset.sup_le fun i _ => Read.le_iff.mpr fun W z hz => ?_
    refine World.sees_tap.mpr ⟨hz.assigns, ?_⟩
    let v0 : FinPlace K := v.1
    let red := OAI.NumberTheory.Beal.Width.Res.red v0
    let vr : Fin N → 𝓞 K := cd.v_res j₀ v i
    change W.At (up (d_rest α + (H - h i))) (fun i_w w => red (∑ j : Fin N, vr j * H_c α k_q j (z i_w w)))
    have hred_sum (w : arr_full.X × rb_full.U) :
        red (∑ j : Fin N, vr j * H_c α k_q j w) = ∑ j : Fin N, red (vr j) * red (H_c α k_q j w) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => map_mul red _ _
    simp_rw [hred_sum]
    refine at_sum_lab L_mod Finset.univ (fun j i_w w => red (vr j) * red (H_c α k_q j (z i_w w))) fun j _ => ?_
    by_cases hji : j < i
    · have hvr0 : red (vr j) = 0 := (cd.hv_res_tri j₀ v i).2 j hji
      simp only [hvr0, zero_mul]
      exact World.at_const W _ (fun _ => (0 : OAI.NumberTheory.Beal.Width.Res v0))
    · have hij : i ≤ j := not_lt.mp hji
      exact (((hrev_HY W z hz α k_q).1 j).cool fun _ => by
        simpa using show d_rest α + (H - h i) ≤ d_rest α + (H - h j) by linarith [hseq hij]).map
        (fun _ x => red (vr j) * red x)
  have ht_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmid_interp :
      Read.Interp (1 / 2 : ℝ) R_fwd R_rev (R_base_full ⊔ R_common_mid ⊔ R_att_mid) := by
    have hI_base : Read.Interp (1 / 2 : ℝ) R_fwd R_rev R_base_full :=
      (Read.interp_refl (t := (1 / 2 : ℝ)) R_base_full).mono (hbase_le M_fwd_sel d_fwd) (hbase_le cd.H_rev d_rev) le_rfl
    have hI_common : Read.Interp (1 / 2 : ℝ) R_fwd R_rev R_common_mid := by
      refine (Read.interp_finset_sup fun α _ =>
        Read.interp_finset_sup fun k_q _ =>
          (Read.interp_finset_sup fun j _ => ?_).sup
          (Read.interp_finset_sup fun r _ => ?_)).mono hcommon_fwd_le hcommon_rev_le le_rfl
      · exact Read.interp_tap (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
          (t := (1 / 2 : ℝ)) (fun _ w => H_c α k_q j w)
          (by ext i_p; fin_cases i_p; { simp [up] }; { simp [up]; ring })
      · exact Read.interp_tap (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
          (t := (1 / 2 : ℝ)) (fun _ w => Y_0 α k_q r w)
          (by ext i_p; fin_cases i_p; { simp [up] }; { simp [up]; ring })
    have hI_jet : Read.Interp (1 / 2 : ℝ) R_fwd R_rev
        (R_att_jet (fun α u lay_idx i => d_rest α + H / 2 + (cd.w_jet u lay_idx i - h i) / 2)) := by
      refine (Read.interp_finset_sup fun α _ =>
        Read.interp_finset_sup fun k_q _ =>
        Read.interp_finset_sup fun u _ =>
        Read.interp_finset_sup fun lay_idx _ =>
        Read.interp_finset_sup fun m_sh _ =>
        Read.interp_finset_sup fun i _ => ?_).mono hjet_fwd_le hjet_rev_le le_rfl
      have h3_ge : (1 : ℝ) ≤ (3 : ℝ) ^ tree.height := one_le_pow₀ (by norm_num)
      have hh0_nn : 0 ≤ d_rest α + cd.w_jet u lay_idx i :=
        add_nonneg (hd_nn α) ((hlo i).trans (cd.hw_jet u lay_idx i).1)
      have hh1_nn : 0 ≤ d_rest α + (H - h i) := by linarith [hd_nn α, hhi i]
      have hTP_nn : 0 ≤ T_P := by linarith [hd_nn α, hlo i, hhi i, hd_H α]
      have hen0 : (D_max u m_sh).hi * (d_rest α + cd.w_jet u lay_idx i) ≤ b.energy :=
        (mul_le_mul_of_nonneg_left
          ((show d_rest α + cd.w_jet u lay_idx i ≤ T_P by linarith [(cd.hw_jet u lay_idx i).2.1, hd_H α]).trans
            (le_mul_of_one_le_left hTP_nn h3_ge))
          (D_max u m_sh).hi_pos.le).trans (hD_en u m_sh)
      have hen1 : (D_max u m_sh).hi * (d_rest α + (H - h i)) ≤ b.energy :=
        (mul_le_mul_of_nonneg_left
          ((show d_rest α + (H - h i) ≤ T_P by linarith [hlo i, hd_H α]).trans
            (le_mul_of_one_le_left hTP_nn h3_ge))
          (D_max u m_sh).hi_pos.le).trans (hD_en u m_sh)
      have h1 := read_jet_interp_rect T I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1)
        (D_max u m_sh) (h₀ := d_rest α + cd.w_jet u lay_idx i) (h₁ := d_rest α + (H - h i)) (t := (1 / 2 : ℝ))
        ht_mem hh0_nn hh1_nn hen0 hen1
        (env_typed_finset_sum Finset.univ (fun j w => cd.v_int u lay_idx i j * H_c α k_q j w)
          fun j _ => (hH_typ α k_q j).post (fun x => cd.v_int u lay_idx i j * x))
      have havg : (1 - (1 / 2 : ℝ)) * (d_rest α + cd.w_jet u lay_idx i) +
          (1 / 2 : ℝ) * (d_rest α + (H - h i)) =
          d_rest α + H / 2 + (cd.w_jet u lay_idx i - h i) / 2 := by ring
      rwa [havg] at h1
    have hI_res : Read.Interp (1 / 2 : ℝ) R_fwd R_rev
        (R_att_res (fun α j₀ v i => d_rest α + H / 2 + (cd.w_res j₀ v i - h i) / 2)) := by
      refine (Read.interp_finset_sup fun α _ =>
        Read.interp_finset_sup fun k_q _ =>
        Read.interp_finset_sup fun j₀ _ =>
        Read.interp_finset_sup fun v _ =>
        Read.interp_finset_sup fun i _ => ?_).mono hres_fwd_le hres_rev_le le_rfl
      exact Read.interp_tap (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
        (t := (1 / 2 : ℝ))
        (fun _ w => OAI.NumberTheory.Beal.Width.Res.red v.1
          (∑ j : Fin N, cd.v_res j₀ v i j * H_c α k_q j w))
        (by ext i_p; fin_cases i_p; { simp [up] }; { simp [up]; ring })
    exact ((hI_base.sup hI_common).sup (hI_jet.sup hI_res)).mono
      (sup_le (sup_le le_rfl le_rfl) (sup_le le_rfl le_rfl))
      (sup_le (sup_le le_rfl le_rfl) (sup_le le_rfl le_rfl)) le_rfl
  have hmid_eq : R_base_full ⊔ R_common_mid = R_mid_full := by
    let B_com : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) (𝓞 K) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (cd.R_c * cd.M_c) (Matrix.of fun j r => cd.U_c r j) 0 1)
    have hB_det : B_com.det ≠ 0 := by
      dsimp only [B_com]
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
        Matrix.det_mul, cd.R_c.det_of_isLowerTriangular cd.hR_tri]
      refine mul_ne_zero ?_ cd.hdet_c.ne_zero
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      rw [cd.hR_diag j]
      exact Nat.cast_ne_zero.mpr (cd.Q_pr j).property.ne_zero
    have hswap_α (α : Rest) (k_q : Fin a.q) :
        (Finset.univ.sup fun j : Fin N =>
          Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
            (fun _ w => H_c α k_q j w)) ⊔
        (Finset.univ.sup fun r : Fin (k_x + 1) =>
          Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
            (fun _ w => Y_0 α k_q r w)) =
        (Finset.univ.sup fun l : Fin N =>
          Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
            (fun _ w => X_D α k_q l w)) ⊔
        (Finset.univ.sup fun r : Fin (k_x + 1) =>
          Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
            (fun _ w => Y_0 α k_q r w)) := by
      let f_vec (idx : Fin (N + (k_x + 1))) (w : arr_full.X × rb_full.U) : 𝓞 K :=
        match finSumFinEquiv.symm idx with
        | .inl l => X_D α k_q l w
        | .inr r => Y_0 α k_q r w
      have htap_eq := literal_tap_equiv_of_det_ne_zero L_mod.series (A := arr_full.A.prod rb_full.E)
        B_com hB_det f_vec (d_rest α + H / 2)
      have hLHS : (Finset.univ.sup fun j : Fin (N + (k_x + 1)) =>
          Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
            (fun _ w => ∑ l : Fin (N + (k_x + 1)), B_com j l * f_vec l w)) =
          (Finset.univ.sup fun j : Fin N =>
            Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
              (fun _ w => H_c α k_q j w)) ⊔
          (Finset.univ.sup fun r : Fin (k_x + 1) =>
            Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
              (fun _ w => Y_0 α k_q r w)) := by
        refine le_antisymm (Finset.sup_le fun j _ => ?_) (sup_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun r _ => ?_))
        · cases hj : finSumFinEquiv.symm j with
          | inl i =>
            have hjeq : j = finSumFinEquiv (.inl i) := (Equiv.symm_apply_eq finSumFinEquiv).mp hj
            subst hjeq
            have hrow : (fun w => ∑ l : Fin (N + (k_x + 1)), B_com (finSumFinEquiv (.inl i)) l * f_vec l w) =
                H_c α k_q i := funext fun w => by
              rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
              simp [B_com, f_vec, H_c, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks]
            rw [hrow]
            exact le_trans (Finset.le_sup (f := fun j : Fin N =>
              Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
                (fun _ w => H_c α k_q j w)) (Finset.mem_univ i)) le_sup_left
          | inr r =>
            have hjeq : j = finSumFinEquiv (.inr r) := (Equiv.symm_apply_eq finSumFinEquiv).mp hj
            subst hjeq
            have hrow : (fun w => ∑ l : Fin (N + (k_x + 1)), B_com (finSumFinEquiv (.inr r)) l * f_vec l w) =
                Y_0 α k_q r := funext fun w => by
              rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
              simp [B_com, f_vec, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks, Matrix.one_apply]
            rw [hrow]
            exact le_trans (Finset.le_sup (f := fun r : Fin (k_x + 1) =>
              Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
                (fun _ w => Y_0 α k_q r w)) (Finset.mem_univ r)) le_sup_right
        · have hrow : (fun w => ∑ l : Fin (N + (k_x + 1)), B_com (finSumFinEquiv (.inl j)) l * f_vec l w) =
              H_c α k_q j := funext fun w => by
            rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
            simp [B_com, f_vec, H_c, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks]
          rw [← hrow]
          exact Finset.le_sup (f := fun j' : Fin (N + (k_x + 1)) =>
            Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
              (fun _ w => ∑ l : Fin (N + (k_x + 1)), B_com j' l * f_vec l w)) (Finset.mem_univ _)
        · have hrow : (fun w => ∑ l : Fin (N + (k_x + 1)), B_com (finSumFinEquiv (.inr r)) l * f_vec l w) =
              Y_0 α k_q r := funext fun w => by
            rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
            simp [B_com, f_vec, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks, Matrix.one_apply]
          rw [← hrow]
          exact Finset.le_sup (f := fun j' : Fin (N + (k_x + 1)) =>
            Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
              (fun _ w => ∑ l : Fin (N + (k_x + 1)), B_com j' l * f_vec l w)) (Finset.mem_univ _)
      have hRHS : (Finset.univ.sup fun l : Fin (N + (k_x + 1)) =>
          Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
            (fun _ w => f_vec l w)) =
          (Finset.univ.sup fun l : Fin N =>
            Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
              (fun _ w => X_D α k_q l w)) ⊔
          (Finset.univ.sup fun r : Fin (k_x + 1) =>
            Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
              (fun _ w => Y_0 α k_q r w)) := by
        refine le_antisymm (Finset.sup_le fun l _ => ?_) (sup_le (Finset.sup_le fun l _ => ?_) (Finset.sup_le fun r _ => ?_))
        · cases hl : finSumFinEquiv.symm l with
          | inl i =>
            have h1 : (fun w => f_vec l w) = X_D α k_q i := funext fun w => by simp [f_vec, hl]
            rw [h1]
            exact le_trans (Finset.le_sup (f := fun l : Fin N =>
              Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
                (fun _ w => X_D α k_q l w)) (Finset.mem_univ i)) le_sup_left
          | inr r =>
            have h1 : (fun w => f_vec l w) = Y_0 α k_q r := funext fun w => by simp [f_vec, hl]
            rw [h1]
            exact le_trans (Finset.le_sup (f := fun r : Fin (k_x + 1) =>
              Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
                (fun _ w => Y_0 α k_q r w)) (Finset.mem_univ r)) le_sup_right
        · have h1 : (fun w => f_vec (finSumFinEquiv (.inl l)) w) = X_D α k_q l := funext fun w => by simp [f_vec]
          rw [← h1]
          exact Finset.le_sup (f := fun l' : Fin (N + (k_x + 1)) =>
            Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
              (fun _ w => f_vec l' w)) (Finset.mem_univ _)
        · have h1 : (fun w => f_vec (finSumFinEquiv (.inr r)) w) = Y_0 α k_q r := funext fun w => by simp [f_vec]
          rw [← h1]
          exact Finset.le_sup (f := fun l' : Fin (N + (k_x + 1)) =>
            Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
              (fun _ w => f_vec l' w)) (Finset.mem_univ _)
      rw [← hLHS, ← hRHS]; exact htap_eq
    have hcom_swapped :
        R_common_mid =
          Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
            (Finset.univ.sup fun l : Fin N =>
              Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
                (fun _ w => X_D α k_q l w)) ⊔
            (Finset.univ.sup fun r : Fin (k_x + 1) =>
              Read.tap (up (d_rest α + H / 2)) (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
                (fun _ w => Y_0 α k_q r w)) :=
      Finset.sup_congr rfl fun α _ => Finset.sup_congr rfl fun k_q _ => hswap_α α k_q
    rw [hcom_swapped]
    refine Read.ext fun W z hz => ?_
    rw [World.sees_sup, World.sees_sup, World.sees_sup, Test.read_add, Test.read_add,
      World.sees_sup, World.sees_sup, TwoBand.Calibration.Period.sees_outputs,
      TwoBand.Calibration.Period.sees_outputs, World.sees_finset_sup]
    simp only [Finset.mem_univ, forall_true_left, hz, true_and]
    constructor
    · rintro ⟨⟨⟨hbef, hpref⟩, hC⟩, hXY⟩
      refine ⟨⟨hbef, fun s => ?_⟩, hC⟩
      cases s with
      | inr jk => exact hpref jk
      | inl jk =>
        let α := polRestOf n_p p_sel jk.1
        let idx := polSelOf n_p p_sel jk.1
        have hjk : jk.1 = insWord n_p p_sel idx α := funext fun p => by
          dsimp only [insWord, α, idx, polRestOf, polSelOf]; split_ifs with hp
          · subst hp; simp
          · simp
        have hd_eq : d_mid jk.1 = d_rest α + H / 2 := rfl
        have h_at := hXY α
        rw [World.sees_finset_sup] at h_at
        have h_at2 := h_at.2 jk.2 (Finset.mem_univ _)
        rw [World.sees_sup, World.sees_finset_sup, World.sees_finset_sup] at h_at2
        change W.At (X := fun _ => 𝓞 K) (up (d_mid jk.1))
          (fun i w => ∑ ν : Word_full, tensorMat (polFacFull n_p p_sel M_fac 1) jk.1 ν * rb_full.out (z i w) (ν, jk.2))
        rw [hd_eq, hjk]; simp_rw [htensor_row 1]
        cases hs : finSumFinEquiv.symm idx with
        | inl l =>
          have hidx : idx = finSumFinEquiv (.inl l) := (Equiv.symm_apply_eq finSumFinEquiv).mp hs
          rw [hidx]
          have h1 := (World.sees_tap.mp (h_at2.1.2 l (Finset.mem_univ _))).2
          simpa only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Sum.inl_ne_inr,
            ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_ite_eq,
            Finset.mem_univ] using h1
        | inr r =>
          have hidx : idx = finSumFinEquiv (.inr r) := (Equiv.symm_apply_eq finSumFinEquiv).mp hs
          rw [hidx]
          have h1 := (World.sees_tap.mp (h_at2.2.2 r (Finset.mem_univ _))).2
          simpa only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, Sum.inr_ne_inl,
            ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_const_zero, zero_add, Finset.sum_ite_eq,
            Finset.mem_univ] using h1
    · rintro ⟨⟨hbef, hout⟩, hC⟩
      refine ⟨⟨⟨hbef, fun s => hout (.inr s)⟩, hC⟩, fun α => ?_⟩
      rw [World.sees_finset_sup]; refine ⟨hz, fun k_q _ => ?_⟩
      rw [World.sees_sup, World.sees_finset_sup, World.sees_finset_sup]
      refine ⟨⟨hz, fun l _ => World.sees_tap.mpr ⟨hz, ?_⟩⟩, ⟨hz, fun r _ => World.sees_tap.mpr ⟨hz, ?_⟩⟩⟩
      · have h1 := hout (.inl (insWord n_p p_sel (finSumFinEquiv (.inl l)) α, k_q))
        have hd_eq : d_mid (insWord n_p p_sel (finSumFinEquiv (.inl l)) α) = d_rest α + H / 2 := by
          dsimp only [d_mid]; rw [polRestOf_insWord]
        change W.At (X := fun _ => 𝓞 K) (up (d_mid (insWord n_p p_sel (finSumFinEquiv (.inl l)) α)))
          (fun i w => ∑ ν : Word_full, tensorMat (polFacFull n_p p_sel M_fac 1)
            (insWord n_p p_sel (finSumFinEquiv (.inl l)) α) ν * rb_full.out (z i w) (ν, k_q)) at h1
        rw [hd_eq] at h1
        simpa only [htensor_row 1, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Sum.inl_ne_inr,
          ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const_zero,
          add_zero] using h1
      · have h1 := hout (.inl (insWord n_p p_sel (finSumFinEquiv (.inr r)) α, k_q))
        have hd_eq : d_mid (insWord n_p p_sel (finSumFinEquiv (.inr r)) α) = d_rest α + H / 2 := by
          dsimp only [d_mid]; rw [polRestOf_insWord]
        change W.At (X := fun _ => 𝓞 K) (up (d_mid (insWord n_p p_sel (finSumFinEquiv (.inr r)) α)))
          (fun i w => ∑ ν : Word_full, tensorMat (polFacFull n_p p_sel M_fac 1)
            (insWord n_p p_sel (finSumFinEquiv (.inr r)) α) ν * rb_full.out (z i w) (ν, k_q)) at h1
        rw [hd_eq] at h1
        simpa only [htensor_row 1, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, Sum.inr_ne_inl,
          ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const_zero,
          zero_add] using h1
  rw [← hmid_eq]
  have hc := hmid_interp.cost ht_mem
  rw [smul_add]
  simpa only [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num] using hc

/-- **Step 3 of single-candidate two-flag polarization (`single_cand_decouple_le`)**:
working with opaque `Original` families `rb_full`, `rb_x`, `rb_U` and product isomorphism
`φ : arr_full.X × rb_full.U ≃ (arr_x.X × rb_x.U) × (arr_U.X × rb_U.U)`, decouples `x` vs `𝒰`
via `Read.cost_decouple'` + `Read.cost_prod` to obtain:
`(R_mid_U ⊔ (𝒥_jet ⊔ 𝒥_res)).cost - R_mid_U.cost ≤ (R_mid_full ⊔ R_att_mid).cost - R_mid_full.cost`! -/
theorem single_cand_decouple_le [Profiles] [IsGalois ℚ K]
    {ι_s : Type*} [Fintype ι_s] {k L D : ℕ} {tree : GateTree} {η : ℝ} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (p_sel : Fin L) {N k_x p_b : ℕ} [Nonempty (Fin k_x)]
    (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter)
    (e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (h : Fin N → ℝ) (H : ℝ) (hlo : ∀ i, 0 ≤ h i) (hhi : ∀ i, h i ≤ H)
    (cd : CandMatchData slots 𝒜_D ord_D e_xd h H)
    (d_rest : (∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)) → ℝ)
    (hd_nn : ∀ α, 0 ≤ d_rest α)
    {H_run : ℝ} {v_p : FinPlace K} {κ : ℝ} (L_mod : ScaledModel v_p κ)
    (b : Budget v_p.resPrime)
    (T : Frame L_mod.series (TwoBand.Jets.fontainePrism v_p.resPrime K) b)
    (D_max : ι_s → Fin (b.shifts + 1) → Band)
    (arr_full : TwoBand.Calibration.Period.MarkerState K
      ((∀ p : Fin L, Fin (updateSize n_p p_sel (N + (k_x + 1)) p)) × (LeafPath tree × Fin a.q)))
    (rb_full : TwoBand.Calibration.Period.Original arr_full.R a.δ ta
      (fun ν p d => (ν, p, d)) (fun _ => a.S.M) H_run)
    (arr_x : TwoBand.Calibration.Period.MarkerState K
      ((Fin k_x × (∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1))) × (LeafPath tree × Fin a.q)))
    (rb_x : TwoBand.Calibration.Period.Original arr_x.R a.δ ta
      (fun ν p d => (ν, p, d)) (fun _ => a.S.M) H_run)
    (arr_U : TwoBand.Calibration.Period.MarkerState K
      ((∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)) × (LeafPath tree × Fin a.q)))
    (rb_U : TwoBand.Calibration.Period.Original arr_U.R a.δ ta
      (fun ν p d => (ν, p, d)) (fun _ => a.S.M) H_run)
    (φ : arr_full.X × rb_full.U ≃ (arr_x.X × rb_x.U) × (arr_U.X × rb_U.U))
    (hφ_iso : (arr_full.A.prod rb_full.E).IsIso
      ((arr_x.A.prod rb_x.E).prod (arr_U.A.prod rb_U.E)) φ)
    (hout_x : ∀ w ν_x k_q,
      rb_full.out w ((wordFullSplitEquiv n_p p_sel e_xd).symm (.inl ν_x), k_q) = rb_x.out (φ w).1 (ν_x, k_q))
    (hout_U : ∀ w ν_U k_q,
      rb_full.out w ((wordFullSplitEquiv n_p p_sel e_xd).symm (.inr ν_U), k_q) = rb_U.out (φ w).2 (ν_U, k_q))
    (R_mid_full : Read L_mod.series (fun _ => arr_full.A.prod rb_full.E))
    (R_mid_x : Read L_mod.series (fun _ => arr_x.A.prod rb_x.E))
    (R_mid_U : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E))
    (hRmid_full_eq : R_mid_full = (R_mid_x.left (fun _ => arr_U.A.prod rb_U.E) ⊔
      R_mid_U.right (fun _ => arr_x.A.prod rb_x.E)).comap (B := fun _ => arr_full.A.prod rb_full.E) (fun _ => φ)) :
    let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
    let Word_U := ∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)
    let X_D (α : Rest) (k_q : Fin a.q) (l : Fin N) (w : arr_full.X × rb_full.U) : 𝓞 K :=
      ∑ α' : Rest, polRestProd n_p p_sel M_fac α α' *
        rb_full.out w (insWord n_p p_sel (finSumFinEquiv (.inl l)) α', k_q)
    let Y_0 (α : Rest) (k_q : Fin a.q) (r : Fin (k_x + 1)) (w : arr_full.X × rb_full.U) : 𝓞 K :=
      ∑ α' : Rest, polRestProd n_p p_sel M_fac α α' *
        rb_full.out w (insWord n_p p_sel (finSumFinEquiv (.inr r)) α', k_q)
    let H_c (α : Rest) (k_q : Fin a.q) (j : Fin N) (w : arr_full.X × rb_full.U) : 𝓞 K :=
      (∑ l : Fin N, (cd.R_c * cd.M_c) j l * X_D α k_q l w) +
        ∑ r : Fin (k_x + 1), cd.U_c r j * Y_0 α k_q r w
    let R_att_mid : Read L_mod.series (fun _ => arr_full.A.prod rb_full.E) :=
      (Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
        Finset.univ.sup fun u : ι_s => Finset.univ.sup fun lay_idx : Fin tree.numLeaves =>
        Finset.univ.sup fun m_sh : Fin (b.shifts + 1) => Finset.univ.sup fun i : Fin N =>
          jetRead T I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1)
            (D_max u m_sh) (d_rest α + H / 2 + (cd.w_jet u lay_idx i - h i) / 2)
            (fun w => ∑ j : Fin N, cd.v_int u lay_idx i j * H_c α k_q j w)) ⊔
      (Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
        Finset.univ.sup fun j₀ : Fin N =>
        Finset.univ.sup fun v : {v : FinPlace K // v ∈ pPlaces K (cd.Q_pr j₀).val} =>
        Finset.univ.sup fun i : Fin N =>
          Read.tap (up (d_rest α + H / 2 + (cd.w_res j₀ v i - h i) / 2))
            (L := L_mod.series) (A := fun _ => arr_full.A.prod rb_full.E)
            (fun _ w => OAI.NumberTheory.Beal.Width.Res.red v.1
              (∑ j : Fin N, cd.v_res j₀ v i j * H_c α k_q j w)))
    let U_row (u_col : Fin (p_b + (k_x + 1))) (α : Rest) (k_q : Fin a.q) (w : arr_U.X × rb_U.U) : 𝓞 K :=
      ∑ ν : Word_U, tensorMat (polFacU n_p p_sel M_fac) (insWord n_p p_sel u_col α) ν * rb_U.out w (ν, k_q)
    let A_U := reverseUMatrix e_xd cd.R_c cd.M_c cd.U_c
    let 𝒥_jet : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
      Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
      Finset.univ.sup fun u : ι_s => Finset.univ.sup fun lay_idx : Fin tree.numLeaves =>
      Finset.univ.sup fun m_sh : Fin (b.shifts + 1) => Finset.univ.sup fun i : Fin N =>
        jetRead T I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1)
          (D_max u m_sh) (d_rest α + H / 2 + (cd.w_jet u lay_idx i - h i) / 2)
          (fun w => ∑ u_col : Fin (p_b + (k_x + 1)),
            (∑ j : Fin N, cd.v_int u lay_idx i j * A_U j u_col) * U_row u_col α k_q w)
    let 𝒥_res : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
      Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
      Finset.univ.sup fun j₀ : Fin N =>
      Finset.univ.sup fun v : {v : FinPlace K // v ∈ pPlaces K (cd.Q_pr j₀).val} =>
      Finset.univ.sup fun i : Fin N =>
        Read.tap (up (d_rest α + H / 2 + (cd.w_res j₀ v i - h i) / 2))
          (L := L_mod.series) (A := fun _ => arr_U.A.prod rb_U.E)
          (fun _ w => OAI.NumberTheory.Beal.Width.Res.red v.1
            (∑ u_col : Fin (p_b + (k_x + 1)),
              (∑ j : Fin N, cd.v_res j₀ v i j * A_U j u_col) * U_row u_col α k_q w))
    (R_mid_U ⊔ (𝒥_jet ⊔ 𝒥_res)).cost - R_mid_U.cost ≤
      (R_mid_full ⊔ R_att_mid).cost - R_mid_full.cost := by
  intro Rest Word_U X_D Y_0 H_c R_att_mid U_row A_U 𝒥_jet 𝒥_res
  let _ : Nonempty Rest := ⟨fun p => Classical.arbitrary _⟩
  let Word_x := Fin k_x × Rest
  let e_sp := wordFullSplitEquiv n_p p_sel e_xd
  -- Decomposition `H_c α k_q j w = H_x α k_q j (φ w).1 + H_U α k_q j (φ w).2`!
  have hU_row_eq (u_col : Fin (p_b + (k_x + 1))) (α : Rest) (k_q : Fin a.q) (w_U : arr_U.X × rb_U.U) :
      U_row u_col α k_q w_U =
        ∑ α' : Rest, polRestProd n_p p_sel M_fac α α' * rb_U.out w_U (insWord n_p p_sel u_col α', k_q) := by
    dsimp only [U_row]
    let e_wrU : Word_U ≃ Fin (p_b + (k_x + 1)) × Rest :=
      { toFun := fun ν => (polSelOf n_p p_sel ν, polRestOf n_p p_sel ν)
        invFun := fun p => insWord n_p p_sel p.1 p.2
        left_inv := fun ν => funext fun p => by
          dsimp only [insWord, polSelOf, polRestOf]; split_ifs with hp
          · subst hp; simp
          · simp
        right_inv := fun ⟨i, α'⟩ => Prod.ext (insWord_self n_p p_sel i α')
          (funext fun ⟨p, hp⟩ => insWord_ne n_p p_sel i α' hp) }
    rw [Fintype.sum_equiv e_wrU _ (fun p : Fin (p_b + (k_x + 1)) × Rest =>
        (if u_col = p.1 then (1 : 𝓞 K) else 0) * polRestProd n_p p_sel M_fac α p.2 *
          rb_U.out w_U (insWord n_p p_sel p.1 p.2, k_q)) (fun ν => by
      have hν : insWord n_p p_sel (polSelOf n_p p_sel ν) (polRestOf n_p p_sel ν) = ν := e_wrU.left_inv ν
      dsimp only [e_wrU, Equiv.coe_fn_mk]
      rw [hν]; congr 1
      unfold tensorMat; simp only [Matrix.of_apply]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p_sel)]
      congr 1
      · dsimp only [polFacU]; rw [dite_eq_left rfl, Matrix.one_apply]
        have hiff : insWord n_p p_sel u_col α p_sel = ν p_sel ↔ u_col = polSelOf n_p p_sel ν := by
          constructor
          · intro h; rw [← insWord_self n_p p_sel u_col α]; exact congrArg _ h
          · intro h; apply Fin.ext
            have hval := congrArg Fin.val h
            have hins := congrArg Fin.val (insWord_self n_p p_sel u_col α)
            simpa [polSelOf, finCongr_apply] using hins.trans hval
        simp only [hiff]
      · dsimp only [polRestProd]; symm
        refine Finset.prod_nbij (fun p : {p : Fin L // p ≠ p_sel} => p.1)
          (fun p _ => Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun p hp => ⟨⟨p, (Finset.mem_erase.mp hp).1⟩, Finset.mem_univ _, rfl⟩)
          (fun p _ => by
            dsimp only [polFacU]; rw [dite_eq_right p.2]
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
              insWord_ne n_p p_sel _ _ p.2, polRestOf])),
      Fintype.sum_prod_type, Finset.sum_eq_single u_col]
    · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun _ _ => ?_
      rw [ite_eq_right (Ne.symm hi), zero_mul, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hX_split_drop (α : Rest) (k_q : Fin a.q) (d : Fin k_x) (w : arr_full.X × rb_full.U) :
      X_D α k_q (e_xd (.inl d)) w =
        ∑ α' : Rest, polRestProd n_p p_sel M_fac α α' * rb_x.out (φ w).1 ((d, α'), k_q) := by
    dsimp only [X_D]
    refine Finset.sum_congr rfl fun α' _ => congrArg (polRestProd n_p p_sel M_fac α α' * ·) ?_
    have heq : insWord n_p p_sel (finSumFinEquiv (.inl (e_xd (.inl d)))) α' = e_sp.symm (.inl (d, α')) := by
      funext p
      dsimp only [insWord, e_sp, wordFullSplitEquiv, Equiv.coe_fn_symm_mk]
      split_ifs with hp
      · subst hp; simp [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.sumAssoc_symm_apply_inl]
      · rfl
    rw [heq, hout_x]
  have hX_split_keep (α : Rest) (k_q : Fin a.q) (j : Fin p_b) (w : arr_full.X × rb_full.U) :
      X_D α k_q (e_xd (.inr j)) w = U_row (finSumFinEquiv (.inl j)) α k_q (φ w).2 := by
    rw [hU_row_eq]; dsimp only [X_D]
    refine Finset.sum_congr rfl fun α' _ => congrArg (polRestProd n_p p_sel M_fac α α' * ·) ?_
    have heq : insWord n_p p_sel (finSumFinEquiv (.inl (e_xd (.inr j)))) α' =
        e_sp.symm (.inr (insWord n_p p_sel (finSumFinEquiv (.inl j)) α')) := by
      funext p; apply Fin.ext
      dsimp only [insWord, e_sp, wordFullSplitEquiv, Equiv.coe_fn_symm_mk]
      by_cases hp : p = p_sel
      · subst hp; simp only [↓reduceDIte, Equiv.apply_symm_apply]
        simp [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.sumAssoc_symm_apply_inr_inl]
      · simp only [hp, ↓reduceDIte, finCongr, Equiv.symm_mk, Equiv.coe_fn_mk, Fin.val_cast]
    rw [heq, hout_U]
  have hY0_split (α : Rest) (k_q : Fin a.q) (r : Fin (k_x + 1)) (w : arr_full.X × rb_full.U) :
      Y_0 α k_q r w = U_row (finSumFinEquiv (.inr r)) α k_q (φ w).2 := by
    rw [hU_row_eq]; dsimp only [Y_0]
    refine Finset.sum_congr rfl fun α' _ => congrArg (polRestProd n_p p_sel M_fac α α' * ·) ?_
    have heq : insWord n_p p_sel (finSumFinEquiv (.inr r)) α' =
        e_sp.symm (.inr (insWord n_p p_sel (finSumFinEquiv (.inr r)) α')) := by
      funext p; apply Fin.ext
      dsimp only [insWord, e_sp, wordFullSplitEquiv, Equiv.coe_fn_symm_mk]
      by_cases hp : p = p_sel
      · subst hp; simp only [↓reduceDIte, Equiv.apply_symm_apply]
        simp [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.sumAssoc_symm_apply_inr_inr]
      · simp only [hp, ↓reduceDIte, finCongr, Equiv.symm_mk, Equiv.coe_fn_mk, Fin.val_cast]
    rw [heq, hout_U]
  let H_x (α : Rest) (k_q : Fin a.q) (j : Fin N) (w_x : arr_x.X × rb_x.U) : 𝓞 K :=
    ∑ d : Fin k_x, (cd.R_c * cd.M_c) j (e_xd (.inl d)) *
      (∑ α' : Rest, polRestProd n_p p_sel M_fac α α' * rb_x.out w_x ((d, α'), k_q))
  let H_U (α : Rest) (k_q : Fin a.q) (j : Fin N) (w_U : arr_U.X × rb_U.U) : 𝓞 K :=
    ∑ u_col : Fin (p_b + (k_x + 1)), A_U j u_col * U_row u_col α k_q w_U
  have hH_split (α : Rest) (k_q : Fin a.q) (j : Fin N) (w : arr_full.X × rb_full.U) :
      H_c α k_q j w = H_x α k_q j (φ w).1 + H_U α k_q j (φ w).2 := by
    have hHU_sum : H_U α k_q j (φ w).2 =
        (∑ l : Fin p_b, (cd.R_c * cd.M_c) j (e_xd (.inr l)) * U_row (finSumFinEquiv (.inl l)) α k_q (φ w).2) +
        (∑ r : Fin (k_x + 1), cd.U_c r j * U_row (finSumFinEquiv (.inr r)) α k_q (φ w).2) := by
      dsimp only [H_U]
      rw [← Fintype.sum_equiv finSumFinEquiv
        (fun s : Fin p_b ⊕ Fin (k_x + 1) => A_U j (finSumFinEquiv s) * U_row (finSumFinEquiv s) α k_q (φ w).2)
        _ (fun _ => rfl), Fintype.sum_sum_type]
      congr 1
      · exact Finset.sum_congr rfl fun l _ => by simp [A_U, reverseUMatrix]
      · exact Finset.sum_congr rfl fun r _ => by simp [A_U, reverseUMatrix]
    dsimp only [H_c, H_x]
    rw [hHU_sum, ← Fintype.sum_equiv e_xd
      (fun s : Fin k_x ⊕ Fin p_b => (cd.R_c * cd.M_c) j (e_xd s) * X_D α k_q (e_xd s) w) _
      (fun _ => rfl), Fintype.sum_sum_type, add_assoc]
    congr 1
    · exact Finset.sum_congr rfl fun d _ => by rw [hX_split_drop]
    · congr 1
      · exact Finset.sum_congr rfl fun l _ => by rw [hX_split_keep]
      · exact Finset.sum_congr rfl fun r _ => by rw [hY0_split]
  have hφ_symm_iso : ((arr_x.A.prod rb_x.E).prod (arr_U.A.prod rb_U.E)).IsIso
      (arr_full.A.prod rb_full.E) φ.symm := by
    intro I' p₁ p₂
    have h := hφ_iso I' (φ.symm p₁) (φ.symm p₂)
    rw [φ.apply_symm_apply, φ.apply_symm_apply] at h; exact h.symm
  let R_prod : Read L_mod.series (fun _ => (arr_x.A.prod rb_x.E).prod (arr_U.A.prod rb_U.E)) :=
    (R_mid_full ⊔ R_att_mid).comap (B := fun _ => (arr_x.A.prod rb_x.E).prod (arr_U.A.prod rb_U.E))
      (fun _ => φ.symm)
  have hRmid_prod :
      R_mid_x.left (fun _ => arr_U.A.prod rb_U.E) ⊔ R_mid_U.right (fun _ => arr_x.A.prod rb_x.E) =
      R_mid_full.comap (B := fun _ => (arr_x.A.prod rb_x.E).prod (arr_U.A.prod rb_U.E)) (fun _ => φ.symm) := by
    rw [hRmid_full_eq, comap_comap_lab L_mod φ φ.symm hφ_iso.local hφ_symm_iso.local]
    simp only [Equiv.apply_symm_apply]; exact (Read.comap_id _).symm
  have hRmid_cost : R_mid_full.cost = R_mid_x.cost + R_mid_U.cost := by
    rw [hRmid_full_eq, Read.cost_comap (.of_forall fun _ => hφ_iso), Read.cost_prod]
  let d_max : ℝ := Finset.univ.sup' Finset.univ_nonempty d_rest
  let D_x : Read L_mod.series (fun _ => arr_x.A.prod rb_x.E) :=
    Finset.univ.sup fun ν_x : Word_x => Finset.univ.sup fun k_q : Fin a.q =>
      Read.tap (up (d_max + H)) (L := L_mod.series) (A := fun _ => arr_x.A.prod rb_x.E)
        (fun _ w_x => rb_x.out w_x (ν_x, k_q))
  have hs_le : R_mid_x.left (fun _ => arr_U.A.prod rb_U.E) ≤ R_prod := by
    dsimp only [R_prod]
    rw [comap_sup_lab L_mod φ.symm hφ_symm_iso.local, ← hRmid_prod]
    exact le_trans le_sup_left le_sup_left
  have ht_le : (R_mid_U ⊔ (𝒥_jet ⊔ 𝒥_res)).right (fun _ => arr_x.A.prod rb_x.E) ≤
      R_prod ⊔ D_x.left (fun _ => arr_U.A.prod rb_U.E) := by
    dsimp only [Read.right]
    rw [comap_sup_lab L_mod Prod.snd Env.local_snd, comap_sup_lab L_mod Prod.snd Env.local_snd]
    refine sup_le ?_ (sup_le ?_ ?_)
    · dsimp only [R_prod]
      rw [comap_sup_lab L_mod φ.symm hφ_symm_iso.local, ← hRmid_prod]
      exact le_trans (le_trans le_sup_right le_sup_left) le_sup_left
    · refine Read.le_iff.mpr fun W p hp => ?_
      have hp_ass := hp.assigns
      rw [sees_comap_lab L_mod Prod.snd Env.local_snd]; refine ⟨hp_ass, ?_⟩
      rw [World.sees_sup, sees_comap_lab L_mod φ.symm hφ_symm_iso.local, World.sees_sup,
        sees_comap_lab L_mod Prod.fst Env.local_fst] at hp
      have hp_att := (World.sees_sup.mp hp.1.2.2).1
      have hp_Dx := hp.2.2
      have hp2_ass : W.Assigns (fun _ => arr_U.A.prod rb_U.E) (fun i w => (p i w).2) :=
        assigns_map_lab L_mod hp_ass Prod.snd Env.local_snd
      have hp1_ass : W.Assigns (fun _ => arr_x.A.prod rb_x.E) (fun i w => (p i w).1) :=
        assigns_map_lab L_mod hp_ass Prod.fst Env.local_fst
      have hDx_at (ν_x : Word_x) (k_q : Fin a.q) :
          W.At (up (d_max + H)) (fun i w => rb_x.out (p i w).1 (ν_x, k_q)) := by
        rw [World.sees_finset_sup] at hp_Dx
        have h1 := hp_Dx.2 ν_x (Finset.mem_univ _)
        rw [World.sees_finset_sup] at h1
        exact (World.sees_tap.mp (h1.2 k_q (Finset.mem_univ _))).2
      rw [World.sees_finset_sup]; refine ⟨hp2_ass, fun α _ => ?_⟩
      rw [World.sees_finset_sup]; refine ⟨hp2_ass, fun k_q _ => ?_⟩
      rw [World.sees_finset_sup]; refine ⟨hp2_ass, fun u _ => ?_⟩
      rw [World.sees_finset_sup]; refine ⟨hp2_ass, fun lay_idx _ => ?_⟩
      rw [World.sees_finset_sup]; refine ⟨hp2_ass, fun m_sh _ => ?_⟩
      rw [World.sees_finset_sup]; refine ⟨hp2_ass, fun i _ => ?_⟩
      let ht_i : ℝ := d_rest α + H / 2 + (cd.w_jet u lay_idx i - h i) / 2
      have hht_nn : 0 ≤ ht_i := by
        have := (cd.hw_jet u lay_idx i).2.2.1; dsimp only [ht_i]; linarith [hd_nn α, hlo i, hhi i]
      have hht_le_max : ht_i ≤ d_max + H := by
        have hα_le : d_rest α ≤ d_max := Finset.le_sup' d_rest (Finset.mem_univ α)
        have hδ_le : (cd.w_jet u lay_idx i - h i) / 2 ≤ H / 2 := (cd.hw_jet u lay_idx i).2.2.2
        dsimp only [ht_i]; linarith
      have hfull_jet : W.Has (T.jet I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1)
          (Strip.rect b (D_max u m_sh) ht_i)).raw
          (T.push W (fun i_w w => ∑ j : Fin N, cd.v_int u lay_idx i j * H_c α k_q j (φ.symm (p i_w w)))) := by
        rw [World.sees_finset_sup] at hp_att
        have h1 := hp_att.2 α (Finset.mem_univ _)
        rw [World.sees_finset_sup] at h1; have h2 := h1.2 k_q (Finset.mem_univ _)
        rw [World.sees_finset_sup] at h2; have h3 := h2.2 u (Finset.mem_univ _)
        rw [World.sees_finset_sup] at h3; have h4 := h3.2 lay_idx (Finset.mem_univ _)
        rw [World.sees_finset_sup] at h4; have h5 := h4.2 m_sh (Finset.mem_univ _)
        rw [World.sees_finset_sup] at h5
        have hf_full : (arr_full.A.prod rb_full.E).Typed I
            (fun w => ∑ j : Fin N, cd.v_int u lay_idx i j * H_c α k_q j w) :=
          rb_full.typed.post (fun y => ∑ j : Fin N, cd.v_int u lay_idx i j *
            (∑ l : Fin N, (cd.R_c * cd.M_c) j l *
              (∑ α' : Rest, polRestProd n_p p_sel M_fac α α' * y (insWord n_p p_sel (finSumFinEquiv (.inl l)) α', k_q)) +
            ∑ r : Fin (k_x + 1), cd.U_c r j *
              (∑ α' : Rest, polRestProd n_p p_sel M_fac α α' * y (insWord n_p p_sel (finSumFinEquiv (.inr r)) α', k_q))))
        exact ((sees_jetRead T I _ _ _ _ hf_full).mp (h5.2 i (Finset.mem_univ _))).2
      let f_x (w_x : arr_x.X × rb_x.U) : 𝓞 K := ∑ j : Fin N, cd.v_int u lay_idx i j * H_x α k_q j w_x
      have hfx_at : W.At (up ht_i) (fun i_w w => f_x (p i_w w).1) :=
        at_sum_lab L_mod Finset.univ (fun j i_w w => cd.v_int u lay_idx i j * H_x α k_q j (p i_w w).1) fun j _ =>
          (at_sum_lab L_mod Finset.univ
            (fun d i_w w => (cd.R_c * cd.M_c) j (e_xd (.inl d)) *
              (∑ α' : Rest, polRestProd n_p p_sel M_fac α α' * rb_x.out (p i_w w).1 ((d, α'), k_q))) fun d _ =>
            (at_sum_lab L_mod Finset.univ
              (fun α' i_w w => polRestProd n_p p_sel M_fac α α' * rb_x.out (p i_w w).1 ((d, α'), k_q)) fun α' _ =>
              ((hDx_at (d, α') k_q).cool fun _ => by simpa using hht_le_max).map
                (fun _ x => polRestProd n_p p_sel M_fac α α' * x)).map
              (fun _ x => (cd.R_c * cd.M_c) j (e_xd (.inl d)) * x)).map
            (fun _ x => cd.v_int u lay_idx i j * x)
      have hfx_typ : W.Typed I (fun i_w w => f_x (p i_w w).1) :=
        World.Assigns.typed hp1_ass (.of_forall fun _ =>
          env_typed_finset_sum Finset.univ _ fun j _ =>
            (env_typed_finset_sum Finset.univ _ fun d _ =>
              (env_typed_finset_sum Finset.univ _ fun α' _ =>
                (rb_x.typed.post (fun y => polRestProd n_p p_sel M_fac α α' * y ((d, α'), k_q)))).post _).post _)
      have hfx_jet := has_jet_of_at_tap T (slot := (m_sh.val, emb v_p (slots u).g⁻¹))
        (layer := lay_idx.val + 1) (D := D_max u m_sh) hht_nn hfx_typ hfx_at
      have hf_U : (arr_U.A.prod rb_U.E).Typed I
          (fun w => ∑ u_col : Fin (p_b + (k_x + 1)), (∑ j : Fin N, cd.v_int u lay_idx i j * A_U j u_col) * U_row u_col α k_q w) :=
        rb_U.typed.post (fun y => ∑ u_col : Fin (p_b + (k_x + 1)),
          (∑ j : Fin N, cd.v_int u lay_idx i j * A_U j u_col) *
            (∑ ν : Word_U, tensorMat (polFacU n_p p_sel M_fac) (insWord n_p p_sel u_col α) ν * y (ν, k_q)))
      refine (sees_jetRead T I _ _ _ _ hf_U).mpr ⟨hp2_ass, ?_⟩
      have hsub := TwoBand.Calibration.has_jet_linear_comb T (Finset.univ : Finset (Fin 2))
        (fun idx : Fin 2 => match idx with | 0 => (1 : 𝓞 K) | 1 => (-1 : 𝓞 K))
        (fun idx i_w w => match idx with
          | 0 => ∑ j : Fin N, cd.v_int u lay_idx i j * H_c α k_q j (φ.symm (p i_w w))
          | 1 => f_x (p i_w w).1)
        (fun idx _ => by fin_cases idx; exacts [hfull_jet, hfx_jet])
      refine hsub.congr (.of_forall fun i_w => funext fun ω => congrArg (T.global i_w) ?_)
      simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, one_mul, neg_one_mul]
      have hsplit_sum :
          (∑ j : Fin N, cd.v_int u lay_idx i j * H_c α k_q j (φ.symm (p i_w ω))) =
          f_x (p i_w ω).1 +
          ∑ u_col : Fin (p_b + (k_x + 1)),
            (∑ j : Fin N, cd.v_int u lay_idx i j * A_U j u_col) * U_row u_col α k_q (p i_w ω).2 := by
        have h1 (j : Fin N) : H_c α k_q j (φ.symm (p i_w ω)) = H_x α k_q j (p i_w ω).1 + H_U α k_q j (p i_w ω).2 := by
          have := hH_split α k_q j (φ.symm (p i_w ω)); rwa [φ.apply_symm_apply] at this
        simp_rw [h1, mul_add, Finset.sum_add_distrib]; congr 1
        dsimp only [H_U]; simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u_col _ => (Finset.sum_mul _ _ _).symm
      rw [hsplit_sum]; ring
    · refine Read.le_iff.mpr fun W p hp => ?_
      have hp_ass := hp.assigns
      rw [sees_comap_lab L_mod Prod.snd Env.local_snd]; refine ⟨hp_ass, ?_⟩
      rw [World.sees_sup, sees_comap_lab L_mod φ.symm hφ_symm_iso.local, World.sees_sup,
        sees_comap_lab L_mod Prod.fst Env.local_fst] at hp
      have hp_att := (World.sees_sup.mp hp.1.2.2).2
      have hp_Dx := hp.2.2
      have hp2_ass : W.Assigns (fun _ => arr_U.A.prod rb_U.E) (fun i w => (p i w).2) :=
        assigns_map_lab L_mod hp_ass Prod.snd Env.local_snd
      have hDx_at (ν_x : Word_x) (k_q : Fin a.q) :
          W.At (up (d_max + H)) (fun i w => rb_x.out (p i w).1 (ν_x, k_q)) := by
        rw [World.sees_finset_sup] at hp_Dx
        have h1 := hp_Dx.2 ν_x (Finset.mem_univ _)
        rw [World.sees_finset_sup] at h1
        exact (World.sees_tap.mp (h1.2 k_q (Finset.mem_univ _))).2
      rw [World.sees_finset_sup]; refine ⟨hp2_ass, fun α _ => ?_⟩
      rw [World.sees_finset_sup]; refine ⟨hp2_ass, fun k_q _ => ?_⟩
      rw [World.sees_finset_sup]; refine ⟨hp2_ass, fun j₀ _ => ?_⟩
      rw [World.sees_finset_sup]; refine ⟨hp2_ass, fun v _ => ?_⟩
      rw [World.sees_finset_sup]; refine ⟨hp2_ass, fun i _ => ?_⟩
      let ht_i : ℝ := d_rest α + H / 2 + (cd.w_res j₀ v i - h i) / 2
      have hht_le_max : ht_i ≤ d_max + H := by
        have hα_le : d_rest α ≤ d_max := Finset.le_sup' d_rest (Finset.mem_univ α)
        have hδ_le : (cd.w_res j₀ v i - h i) / 2 ≤ H / 2 := (cd.hw_res j₀ v i).2.2.2
        dsimp only [ht_i]; linarith
      have hfull_res : W.At (up ht_i) (fun i_w w => OAI.NumberTheory.Beal.Width.Res.red v.1
          (∑ j : Fin N, cd.v_res j₀ v i j * H_c α k_q j (φ.symm (p i_w w)))) := by
        rw [World.sees_finset_sup] at hp_att
        have h1 := hp_att.2 α (Finset.mem_univ _)
        rw [World.sees_finset_sup] at h1; have h2 := h1.2 k_q (Finset.mem_univ _)
        rw [World.sees_finset_sup] at h2; have h3 := h2.2 j₀ (Finset.mem_univ _)
        rw [World.sees_finset_sup] at h3; have h4 := h3.2 v (Finset.mem_univ _)
        rw [World.sees_finset_sup] at h4
        exact (World.sees_tap.mp (h4.2 i (Finset.mem_univ _))).2
      let f_x (w_x : arr_x.X × rb_x.U) : 𝓞 K := ∑ j : Fin N, cd.v_res j₀ v i j * H_x α k_q j w_x
      have hfx_at : W.At (up ht_i) (fun i_w w => OAI.NumberTheory.Beal.Width.Res.red v.1 (f_x (p i_w w).1)) :=
        (at_sum_lab L_mod Finset.univ (fun j i_w w => cd.v_res j₀ v i j * H_x α k_q j (p i_w w).1) fun j _ =>
          (at_sum_lab L_mod Finset.univ
            (fun d i_w w => (cd.R_c * cd.M_c) j (e_xd (.inl d)) *
              (∑ α' : Rest, polRestProd n_p p_sel M_fac α α' * rb_x.out (p i_w w).1 ((d, α'), k_q))) fun d _ =>
            (at_sum_lab L_mod Finset.univ
              (fun α' i_w w => polRestProd n_p p_sel M_fac α α' * rb_x.out (p i_w w).1 ((d, α'), k_q)) fun α' _ =>
              ((hDx_at (d, α') k_q).cool fun _ => by simpa using hht_le_max).map
                (fun _ x => polRestProd n_p p_sel M_fac α α' * x)).map
              (fun _ x => (cd.R_c * cd.M_c) j (e_xd (.inl d)) * x)).map
            (fun _ x => cd.v_res j₀ v i j * x)).map (fun _ => OAI.NumberTheory.Beal.Width.Res.red v.1)
      refine World.sees_tap.mpr ⟨hp2_ass, ?_⟩
      have hdiff := hfull_res.map₂ hfx_at (fun _ a b => a - b)
      refine hdiff.congr (.of_forall fun i_w => funext fun ω => ?_)
      have hsplit_sum :
          (∑ j : Fin N, cd.v_res j₀ v i j * H_c α k_q j (φ.symm (p i_w ω))) =
          f_x (p i_w ω).1 +
          ∑ u_col : Fin (p_b + (k_x + 1)),
            (∑ j : Fin N, cd.v_res j₀ v i j * A_U j u_col) * U_row u_col α k_q (p i_w ω).2 := by
        have h1 (j : Fin N) : H_c α k_q j (φ.symm (p i_w ω)) = H_x α k_q j (p i_w ω).1 + H_U α k_q j (p i_w ω).2 := by
          have := hH_split α k_q j (φ.symm (p i_w ω)); rwa [φ.apply_symm_apply] at this
        simp_rw [h1, mul_add, Finset.sum_add_distrib]; congr 1
        dsimp only [H_U]; simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u_col _ => (Finset.sum_mul _ _ _).symm
      rw [hsplit_sum, map_add, add_sub_cancel_left]
  have hdec := Read.cost_decouple' hs_le D_x ht_le
  have hRprod_cost : R_prod.cost = (R_mid_full ⊔ R_att_mid).cost :=
    Read.cost_comap (.of_forall fun _ => hφ_symm_iso) (R_mid_full ⊔ R_att_mid)
  rw [hRprod_cost] at hdec
  have hstep := sub_le_sub_right hdec R_mid_full.cost
  have hlhs_eq :
      R_mid_x.cost + (R_mid_U ⊔ (𝒥_jet ⊔ 𝒥_res)).cost - R_mid_full.cost =
      (R_mid_U ⊔ (𝒥_jet ⊔ 𝒥_res)).cost - R_mid_U.cost := by
    rw [hRmid_cost]; abel
  rwa [hlhs_eq] at hstep

set_option maxHeartbeats 600000 in
/-- **Single-candidate two-flag midpoint interpolation & decoupling (`polarize_two_flags_single_cand`,
`spectral-main.tex` §7.6 L11418–11539)**:
glues `single_cand_midpoint_le` and `single_cand_decouple_le` on the concrete `finishAt`
packet arrays for candidate `cand_c` and base `cand_base`, obtaining:
`(R_mid_U ⊔ 𝒥_c).cost - R_mid_U.cost ≤ (1 / 2) • (R_fwd.cost + R_rev.cost) - R_mid_full.cost`! -/
theorem polarize_two_flags_single_cand [Profiles] [IsGalois ℚ K]
    {ι_s : Type*} [Fintype ι_s] {k e L J M R D : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ}
    {bad : Finset ℕ} {tree : GateTree} {σ : Fin e ≃ Gal(K/ℚ)} {η : ℝ} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (U : CorrectedAssembly (patternOfSlots σ slots) k L J bad (fun a => runAut (σ a.2)) σ
      M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (hε_tree : 2 * (tree.height : ℝ) * η ≤ ε)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (ord : ∀ p : Fin L, Fin (n_p p) ≃ (𝒜 p).Letter)
    (r₀ Δ_n : ℕ) {g₀ : ℕ} (hg₀ : g₀ < L)
    (cand_prev : Fin L → Fin J) (cand_c : Fin J)
    {N k_x p_b : ℕ} [Nonempty (Fin k_x)]
    (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter)
    (e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N)
    (hkeep_blank : ∀ j : Fin p_b, 𝒜_D.sym (ord_D (e_xd (.inr j))) = 0)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (h : Fin N → ℝ) (H : ℝ) (hseq : Antitone h) (hlo : ∀ i, 0 ≤ h i) (hhi : ∀ i, h i ≤ H)
    (cd : CandMatchData slots 𝒜_D ord_D e_xd h H)
    (d_rest : (∀ p : {p : Fin L // p ≠ ⟨g₀, hg₀⟩}, Fin (n_p p.1)) → ℝ)
    (hd_nn : ∀ α, 0 ≤ d_rest α)
    {T_P : ℝ} (hd_H : ∀ α, d_rest α + H ≤ T_P) (hTP_H : T_P ≤ G ^ 250)
    (hTP_top : 3 ^ tree.height * T_P ≤ G ^ 300)
    (P_L : ℕ)
    {κ : ℝ} (hκ : 0 < κ) (L_mod : ScaledModel (U.Z.p none).v κ) [L_mod.WindowLaws]
    (b : Budget (U.Z.p none).v.resPrime) (hbn : 2 * tree.numLeaves ≤ b.n)
    (D_max : ι_s → Fin (b.shifts + 1) → Band)
    (hD_le : ∀ u (m_sh : Fin (b.shifts + 1)),
      (D_max u m_sh).scale (freq (U.Z.p none).v κ m_sh.val) (freq_pos hκ) ≤
        (slots u).band.scale (exp (U.Z.t (levelOf L ⟨g₀, hg₀⟩, .inl cand_c) + θ)) (exp_pos _))
    (hD_en : ∀ u (m_sh : Fin (b.shifts + 1)), (D_max u m_sh).hi * (3 ^ tree.height * T_P) ≤ b.energy)
    (cand_base : Fin L → Fin J) (hcand_base_prev : ∀ i : Fin g₀,
      cand_base (levelOf L ⟨i.val, i.isLt.trans hg₀⟩) = cand_prev (levelOf L ⟨i.val, i.isLt.trans hg₀⟩))
    (run_full :
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let n_full := updateSize n_p p_sel (N + (k_x + 1))
      let 𝒜_full := updateAlph 𝒜 p_sel (fullSelAlphabet 𝒜_D ord_D k_x)
      let ord_full := updateOrd 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _)
      let cand := Function.update cand_prev (levelOf L p_sel) cand_c
      ∀ ν : (∀ p : Fin L, Fin (n_full p)),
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
      ∀ ν : (∀ p : Fin L, Fin (n_U p)),
        let symOf : Fin L → Fin (k + 1) :=
          fun l => (𝒜_U (levelOf L l)).sym (ord_U (levelOf L l) (ν (levelOf L l)))
        let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
          (𝒜_U p).isRes (ord_U p (ν p)) = true).card
        let x_ν := finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
          (fun p => Real.log p.share) cand_base symOf (g₀ + 1)) (rawState a ta r_ν)
        TwoBand.Calibration.Period.Run x_ν.A a.δ ta (G ^ 250)
          (TwoBand.Calibration.Period.input a.δ x_ν.R (fun p d => (p, d)) a.S.M))
    (hrun_agree : ∀ ν_U,
      HEq (run_full ((wordFullSplitEquiv n_p ⟨g₀, hg₀⟩ e_xd).symm (.inr ν_U))) (run_U ν_U)) :
    let p_sel : Fin L := ⟨g₀, hg₀⟩
    let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
    let n_full := updateSize n_p p_sel (N + (k_x + 1))
    let 𝒜_full := updateAlph 𝒜 p_sel (fullSelAlphabet 𝒜_D ord_D k_x)
    let ord_full := updateOrd 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _)
    let Word_full := ∀ p : Fin L, Fin (n_full p)
    let cand := Function.update cand_prev (levelOf L p_sel) cand_c
    let pkt_full (ν : Word_full) := finishAt
      (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) cand
        (fun l => (𝒜_full (levelOf L l)).sym (ord_full (levelOf L l) (ν (levelOf L l)))) (g₀ + 1))
      (rawState a ta (r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
        (𝒜_full p).isRes (ord_full p (ν p)) = true).card))
    let arr_full := piMarkerState pkt_full
    let idx_full := fun (ν : Word_full) (p : LeafPath tree) (d : Fin a.q) => (ν, p, d)
    let rb_full : TwoBand.Calibration.Period.Original arr_full.R a.δ ta idx_full (fun _ => a.S.M) (G ^ 250) :=
      (family_of_runs run_full).choose
    let n_U := updateSize n_p p_sel (p_b + (k_x + 1))
    let 𝒜_U := updateAlph 𝒜 p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank)
    let ord_U := updateOrd 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
    let Word_U := ∀ p : Fin L, Fin (n_U p)
    let pkt_U (ν : Word_U) := finishAt
      (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) cand_base
        (fun l => (𝒜_U (levelOf L l)).sym (ord_U (levelOf L l) (ν (levelOf L l)))) (g₀ + 1))
      (rawState a ta (r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
        (𝒜_U p).isRes (ord_U p (ν p)) = true).card))
    let arr_U := piMarkerState pkt_U
    let idx_U := fun (ν : Word_U) (p : LeafPath tree) (d : Fin a.q) => (ν, p, d)
    let rb_U : TwoBand.Calibration.Period.Original arr_U.R a.δ ta idx_U (fun _ => a.S.M) (G ^ 250) :=
      (family_of_runs run_U).choose
    let M_fwd_sel : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) (𝓞 K) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks cd.M_c 0 0 1)
    let d_fwd (ν : Word_full) : ℝ := d_rest (polRestOf n_p p_sel ν) +
      match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl i => h i | .inr _ => H
    let d_rev (ν : Word_full) : ℝ := d_rest (polRestOf n_p p_sel ν) +
      match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl i => H - h i.rev | .inr _ => 0
    let d_mid (ν : Word_full) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2
    let d_mid_U (ν : Word_U) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2
    let R_fwd : Read L_mod.series (fun _ => arr_full.A.prod rb_full.E) :=
      ((TwoBand.Calibration.Period.before arr_full.R (G ^ 300)).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac M_fwd_sel) P_L d_fwd T_P)
          rb_full.typed).read L_mod ⊔ rb_full.C.read L_mod.series 1
    let R_rev : Read L_mod.series (fun _ => arr_full.A.prod rb_full.E) :=
      ((TwoBand.Calibration.Period.before arr_full.R (G ^ 300)).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac cd.H_rev) P_L d_rev T_P)
          rb_full.typed).read L_mod ⊔ rb_full.C.read L_mod.series 1
    let R_mid_full : Read L_mod.series (fun _ => arr_full.A.prod rb_full.E) :=
      ((TwoBand.Calibration.Period.before arr_full.R (G ^ 300)).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac 1) P_L d_mid T_P)
          rb_full.typed).read L_mod ⊔ rb_full.C.read L_mod.series 1
    let R_mid_U : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
      ((TwoBand.Calibration.Period.before arr_U.R (G ^ 300)).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacU n_p p_sel M_fac) P_L d_mid_U T_P)
          rb_U.typed).read L_mod ⊔ rb_U.C.read L_mod.series 1
    let U_row (u_col : Fin (p_b + (k_x + 1))) (α : Rest) (k_q : Fin a.q) (w : arr_U.X × rb_U.U) : 𝓞 K :=
      ∑ ν : Word_U, tensorMat (polFacU n_p p_sel M_fac) (insWord n_p p_sel u_col α) ν * rb_U.out w (ν, k_q)
    let A_U := reverseUMatrix e_xd cd.R_c cd.M_c cd.U_c
    let T := TwoBand.Jets.buildFrame L_mod b hκ
    let 𝒥_jet : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
      Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
      Finset.univ.sup fun u : ι_s => Finset.univ.sup fun lay_idx : Fin tree.numLeaves =>
      Finset.univ.sup fun m_sh : Fin (b.shifts + 1) => Finset.univ.sup fun i : Fin N =>
        jetRead T I (m_sh.val, emb (U.Z.p none).v (slots u).g⁻¹) (lay_idx.val + 1)
          (D_max u m_sh) (d_rest α + H / 2 + (cd.w_jet u lay_idx i - h i) / 2)
          (fun w => ∑ u_col : Fin (p_b + (k_x + 1)),
            (∑ j : Fin N, cd.v_int u lay_idx i j * A_U j u_col) * U_row u_col α k_q w)
    let 𝒥_res : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
      Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
      Finset.univ.sup fun j₀ : Fin N =>
      Finset.univ.sup fun v : {v : FinPlace K // v ∈ pPlaces K (cd.Q_pr j₀).val} =>
      Finset.univ.sup fun i : Fin N =>
        Read.tap (up (d_rest α + H / 2 + (cd.w_res j₀ v i - h i) / 2))
          (L := L_mod.series) (A := fun _ => arr_U.A.prod rb_U.E)
          (fun _ w => OAI.NumberTheory.Beal.Width.Res.red v.1
            (∑ u_col : Fin (p_b + (k_x + 1)),
              (∑ j : Fin N, cd.v_res j₀ v i j * A_U j u_col) * U_row u_col α k_q w))
    (R_mid_U ⊔ (𝒥_jet ⊔ 𝒥_res)).cost - R_mid_U.cost ≤
      (1 / 2 : ℝ) • (R_fwd.cost + R_rev.cost) - R_mid_full.cost := by
  intro p_sel Rest n_full 𝒜_full ord_full Word_full cand pkt_full arr_full idx_full rb_full
    n_U 𝒜_U ord_U Word_U pkt_U arr_U idx_U rb_U M_fwd_sel d_fwd d_rev d_mid d_mid_U
    R_fwd R_rev R_mid_full R_mid_U U_row A_U T 𝒥_jet 𝒥_res
  let Word_x := Fin k_x × Rest
  let e_sp : Word_full ≃ Word_x ⊕ Word_U := wordFullSplitEquiv n_p p_sel e_xd
  let cSelF : Fin (n_full p_sel) ≃ Fin (N + (k_x + 1)) := finCongr (by simp [n_full, updateSize])
  let cSelU : Fin (n_U p_sel) ≃ Fin (p_b + (k_x + 1)) := finCongr (by simp [n_U, updateSize])
  -- Step 1: Agreement of `pkt_full` and `pkt_U` on `Word_U` via `finishAt_blank_eq_of_cand`!
  have hpkt_agree (ν_U : Word_U) : pkt_full (e_sp.symm (.inr ν_U)) = pkt_U ν_U := by
    have h_full_sel :
        cSelF (e_sp.symm (.inr ν_U) p_sel) =
          match finSumFinEquiv.symm (cSelU (ν_U p_sel)) with
          | .inl j => finSumFinEquiv (.inl (e_xd (.inr j)))
          | .inr r => finSumFinEquiv (.inr r) := by
      dsimp only [e_sp, wordFullSplitEquiv, Equiv.coe_fn_symm_mk, cSelF, cSelU]
      simp only [↓reduceDIte, Equiv.apply_symm_apply]
      cases hs : finSumFinEquiv.symm ((finCongr (by simp [updateSize]) :
          Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p_sel) ≃ Fin (p_b + (k_x + 1))) (ν_U p_sel)) with
      | inl j =>
        have h2 : (finCongr (by simp [updateSize]) :
            Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p_sel) ≃ Fin (p_b + (k_x + 1))) (ν_U p_sel) =
            finSumFinEquiv (.inl j) := finSumFinEquiv.symm_apply_eq.mp hs
        rw [h2]; simp [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.sumAssoc_symm_apply_inr_inl]
      | inr r =>
        have h2 : (finCongr (by simp [updateSize]) :
            Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p_sel) ≃ Fin (p_b + (k_x + 1))) (ν_U p_sel) =
            finSumFinEquiv (.inr r) := finSumFinEquiv.symm_apply_eq.mp hs
        rw [h2]; simp [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.sumAssoc_symm_apply_inr_inr]
    have hsym_eq : ∀ l : Fin L,
        (𝒜_full (levelOf L l)).sym (ord_full (levelOf L l) (e_sp.symm (.inr ν_U) (levelOf L l))) =
        (𝒜_U (levelOf L l)).sym (ord_U (levelOf L l) (ν_U (levelOf L l))) := by
      intro l
      generalize levelOf L l = p
      by_cases hp : p = p_sel
      · subst hp
        have hL := updateAlph_sym_self 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _)
          (e_sp.symm (.inr ν_U) p_sel)
        have hR := updateAlph_sym_self 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
          (ν_U p_sel)
        refine hL.trans (Eq.trans ?_ hR.symm)
        change (fullSelAlphabet 𝒜_D ord_D k_x).sym (cSelF (e_sp.symm (.inr ν_U) p_sel)) =
          (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank).sym (cSelU (ν_U p_sel))
        rw [uSelAlphabet_sym_eq, h_full_sel]
        cases finSumFinEquiv.symm (cSelU (ν_U p_sel)) with
        | inl j => simp [fullSelAlphabet, hkeep_blank j]
        | inr r => simp [fullSelAlphabet]
      · have hL := updateAlph_sym_ne 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _) hp
          (e_sp.symm (.inr ν_U) p)
        have hR := updateAlph_sym_ne 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _) hp
          (ν_U p)
        refine hL.trans (Eq.trans ?_ hR.symm)
        congr 2; apply Fin.ext
        dsimp only [e_sp, wordFullSplitEquiv, Equiv.coe_fn_symm_mk]
        simp [hp, finCongr, Fin.val_cast]
    have hres_eq : ∀ p : Fin L,
        (𝒜_full p).isRes (ord_full p (e_sp.symm (.inr ν_U) p)) =
        (𝒜_U p).isRes (ord_U p (ν_U p)) := by
      intro p
      by_cases hp : p = p_sel
      · subst hp
        have hL := updateAlph_isRes_self 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _)
          (e_sp.symm (.inr ν_U) p_sel)
        have hR := updateAlph_isRes_self 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
          (ν_U p_sel)
        refine hL.trans (Eq.trans ?_ hR.symm)
        change (fullSelAlphabet 𝒜_D ord_D k_x).isRes (cSelF (e_sp.symm (.inr ν_U) p_sel)) =
          (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank).isRes (cSelU (ν_U p_sel))
        rw [h_full_sel]
        dsimp only [fullSelAlphabet, uSelAlphabet]
        cases finSumFinEquiv.symm (cSelU (ν_U p_sel)) with
        | inl j => simp
        | inr r => simp
      · have hL := updateAlph_isRes_ne 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _) hp
          (e_sp.symm (.inr ν_U) p)
        have hR := updateAlph_isRes_ne 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _) hp
          (ν_U p)
        refine hL.trans (Eq.trans ?_ hR.symm)
        congr 2; apply Fin.ext
        dsimp only [e_sp, wordFullSplitEquiv, Equiv.coe_fn_symm_mk]
        simp [hp, finCongr, Fin.val_cast]
    have hcard_eq :
        (Finset.univ.filter fun p : Fin L =>
          (𝒜_full p).isRes (ord_full p (e_sp.symm (.inr ν_U) p)) = true).card =
        (Finset.univ.filter fun p : Fin L => (𝒜_U p).isRes (ord_U p (ν_U p)) = true).card :=
      congrArg Finset.card (Finset.filter_congr fun p _ => by rw [hres_eq p])
    dsimp only [pkt_full, pkt_U]
    rw [show (fun l : Fin L => (𝒜_full (levelOf L l)).sym (ord_full (levelOf L l) (e_sp.symm (.inr ν_U) (levelOf L l)))) =
        (fun l : Fin L => (𝒜_U (levelOf L l)).sym (ord_U (levelOf L l) (ν_U (levelOf L l)))) from funext hsym_eq,
      hcard_eq]
    refine finishAt_blank_eq_of_cand U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
      (fun p => Real.log p.share) cand cand_base
      (fun l => (𝒜_U (levelOf L l)).sym (ord_U (levelOf L l) (ν_U (levelOf L l))))
      hg₀ ?_ ?_ (rawState a ta _)
    · intro i
      have hne : levelOf L ⟨i.val, i.isLt.trans hg₀⟩ ≠ levelOf L p_sel := by
        intro heq
        have hfin := levelOf_involutive L ⟨i.val, i.isLt.trans hg₀⟩
        rw [heq, levelOf_involutive L p_sel] at hfin
        exact Nat.ne_of_lt i.isLt (congrArg Fin.val hfin).symm
      rw [show cand (levelOf L ⟨i.val, i.isLt.trans hg₀⟩) = cand_prev (levelOf L ⟨i.val, i.isLt.trans hg₀⟩) from
        Function.update_of_ne hne _ _, hcand_base_prev i]
    · rw [levelOf_involutive L p_sel]
      have hR := updateAlph_sym_self 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
        (ν_U p_sel)
      exact hR.trans (uSelAlphabet_sym_eq ..)
  -- Step 2: Marker jet supply for `single_cand_midpoint_le`!
  have hReady : Ready T := ⟨hκ, TwoBand.Jets.buildFrame_realized L_mod b hκ⟩
  have hε0 : 0 ≤ ε := le_trans (by have := ta.η_pos; positivity) hε_tree
  have hsec_full : ∀ (ν : Word_full) (p : LeafPath tree) (d : Fin a.q),
      (arr_full.R (idx_full ν p d)).I = ta.leafSec p := by
    intro ν p d
    have hpres : ∀ (ls : List (CorrectedRoute U (LeafPath tree × Fin a.q)))
        (cur : TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin a.q)),
        (cur.R (p, d)).I = ta.leafSec p → ((finishAt ls cur).R (p, d)).I = ta.leafSec p := by
      intro ls; induction ls with
      | nil => intro _ h; exact h
      | cons r0 rs0 ih => intro cur h; exact ih (r0.endAt cur) ((r0.result_sector r0.order cur _).trans h)
    exact hpres _ (rawState a ta _) rfl
  have hcost_mid := single_cand_midpoint_le slots a ta n_p p_sel 𝒜_D ord_D e_xd M_fac h H
    hseq hlo hhi cd d_rest hd_nn hd_H P_L L_mod b T D_max hD_en arr_full rb_full
    (fun α k_q u lay_idx m_sh i l W z hz => by
      have hht_nn : 0 ≤ d_rest α + cd.w_jet u lay_idx i :=
        add_nonneg (hd_nn α) ((hlo i).trans (cd.hw_jet u lay_idx i).1)
      have hht_TP : d_rest α + cd.w_jet u lay_idx i ≤ T_P := by linarith [(cd.hw_jet u lay_idx i).2.1, hd_H α]
      have hht_H : d_rest α + cd.w_jet u lay_idx i ≤ G ^ 250 := hht_TP.trans hTP_H
      have hht_top : 3 ^ tree.height * (d_rest α + cd.w_jet u lay_idx i) ≤ G ^ 300 :=
        (mul_le_mul_of_nonneg_left hht_TP (by positivity)).trans hTP_top
      have hht_en : (D_max u m_sh).hi * (3 ^ tree.height * (d_rest α + cd.w_jet u lay_idx i)) ≤ b.energy :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hht_TP (by positivity))
          (D_max u m_sh).hi_pos.le).trans (hD_en u m_sh)
      obtain ⟨hpos_sym, hord_ge⟩ := l.2
      let idx_k : Fin k := ⟨(𝒜_D.sym (ord_D l.1)).val - 1, by omega⟩
      have hcard_ge : lay_idx.val + 1 ≤
          (Finset.univ.filter fun p : LeafPath tree => (slots u).marked idx_k p = true).card := by
        have hord_eq : (slots u).order idx_k =
            (Finset.univ.filter fun p : LeafPath tree => (slots u).marked idx_k p = true).card := by
          unfold MarkingSlot.order; rw [Finset.card_filter]
        rwa [← hord_eq]
      obtain ⟨S_a, hSa_sub, hSa_card⟩ := Finset.exists_subset_card_eq hcard_ge
      let marked_a (p : LeafPath tree) : Bool := decide (p ∈ S_a)
      have hsum_ord : ∑ p : LeafPath tree, (if marked_a p then 1 else 0) = lay_idx.val + 1 := by
        have h1 : ∑ p : LeafPath tree, (if marked_a p then 1 else 0) =
            (Finset.univ.filter fun p => p ∈ S_a).card := by
          rw [Finset.card_filter]; exact Finset.sum_congr rfl fun p _ => by simp [marked_a]
        rw [h1, Finset.filter_mem_eq_inter, Finset.univ_inter, hSa_card]
      have hbef_see : W.Sees ((TwoBand.Calibration.Period.before arr_full.R
          (3 ^ tree.height * (d_rest α + cd.w_jet u lay_idx i))).read L_mod) (fun i_w w => (z i_w w).1) := by
        rw [World.sees_sup, Test.read_add, World.sees_sup, Test.read_pull,
          sees_comap_lab L_mod Prod.fst Env.local_fst] at hz
        exact hz.1.1.2.mono (before_read_mono arr_full.R L_mod (by positivity) hht_top)
      have hch_see : W.Sees (rb_full.C.read L_mod.series 1) z := (World.sees_sup.mp hz).2
      let S_words : Finset Word_full := Finset.univ.image (fun α' : Rest =>
        insWord n_p p_sel (finSumFinEquiv (.inl l.1)) α')
      have hjet_m := lem_C1_marker_finished_primed_of_le a ta arr_full idx_full hsec_full rb_full
        hReady (Nat.lt_succ_iff.mp m_sh.isLt) (slots u).g⁻¹ W z hbef_see hch_see
        S_words (fun ν => polRestProd n_p p_sel M_fac α (polRestOf n_p p_sel ν)) marked_a
        (by rw [hsum_ord]; exact le_trans (Nat.mul_le_mul_left 2 lay_idx.isLt) hbn)
        (D_max u m_sh) hε_tree (by positivity)
        (by rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0))]; exact hht_H)
        hht_en
        (fun p => enlargeBand ε hε0 (((slots u).band.scale
          (exp (U.Z.t (levelOf L p_sel, .inl cand_c) + θ)) (exp_pos _)).scale
            p.share (by unfold LeafPath.share; positivity)))
        (fun p _ => by
          have hsh_pos : 0 < p.share := by unfold LeafPath.share; positivity
          have hsub : (D_max u m_sh).scale (p.share * freq (U.Z.p none).v κ m_sh.val)
              (mul_pos hsh_pos (freq_pos hκ)) ≤
              ((slots u).band.scale (exp (U.Z.t (levelOf L p_sel, .inl cand_c) + θ)) (exp_pos _)).scale
                p.share hsh_pos := by
            have hle := Band.le_iff.mp (hD_le u m_sh)
            rw [Band.le_iff]
            simp only [Band.lo_scale, Band.hi_scale] at hle ⊢
            rw [mul_assoc, mul_assoc]
            exact ⟨mul_le_mul_of_nonneg_left hle.1 hsh_pos.le,
              mul_le_mul_of_nonneg_left hle.2 hsh_pos.le⟩
          have hsub' := Band.le_iff.mp hsub
          rw [Band.le_iff]
          exact ⟨mul_le_mul_of_nonneg_left hsub'.1 (Real.exp_pos _).le,
            mul_le_mul_of_nonneg_left hsub'.2 (Real.exp_pos _).le⟩)
        (fun ν hν p hp d_q => by
          obtain ⟨α', _, rfl⟩ := Finset.mem_image.mp hν
          have hp_mk : (slots u).marked idx_k p = true :=
            (Finset.mem_filter.mp (hSa_sub (of_decide_eq_true hp))).2
          let sym_ν : Fin L → Fin (k + 1) := fun l' => (𝒜_full (levelOf L l')).sym
            (ord_full (levelOf L l') (insWord n_p p_sel (finSumFinEquiv (.inl l.1)) α' (levelOf L l')))
          have hl_mem :
              atLevel U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
                (fun p => Real.log p.share) cand sym_ν (levelOf L p_sel) ∈
              subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
                (fun p => Real.log p.share) cand sym_ν (g₀ + 1) := by
            unfold subprogram program; rw [sort_fin_ge_eq_ofFn, List.map_ofFn]
            have htake :
                (List.ofFn (atLevel U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
                  (fun p => Real.log p.share) cand sym_ν ∘ levelOf L)).take (g₀ + 1) =
                List.ofFn fun i_g : Fin (g₀ + 1) =>
                  atLevel U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
                    (fun p => Real.log p.share) cand sym_ν
                    (levelOf L ⟨i_g.val, lt_of_lt_of_le i_g.isLt hg₀⟩) := by
              apply List.ext_getElem
              · simp [Nat.min_eq_left (Nat.succ_le_of_lt hg₀)]
              · intro i_g h1 h2; simp only [List.getElem_take, List.getElem_ofFn, Function.comp_apply]
            rw [htake, List.mem_ofFn]; exact ⟨⟨g₀, Nat.lt_succ_self g₀⟩, rfl⟩
          have hsym_val : (sym_ν (levelOf L p_sel)).val = idx_k.val + 1 := by
            dsimp only [sym_ν]; rw [levelOf_involutive L p_sel]
            have hL := updateAlph_sym_self 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _)
              (insWord n_p p_sel (finSumFinEquiv (.inl l.1)) α' p_sel)
            have hs_eq : (𝒜_full p_sel).sym (ord_full p_sel (insWord n_p p_sel (finSumFinEquiv (.inl l.1)) α' p_sel)) =
                (fullSelAlphabet 𝒜_D ord_D k_x).sym (finSumFinEquiv (.inl l.1)) :=
              hL.trans (by
                change (fullSelAlphabet 𝒜_D ord_D k_x).sym (cSelF (insWord n_p p_sel (finSumFinEquiv (.inl l.1)) α' p_sel)) = _
                rw [show cSelF (insWord n_p p_sel (finSumFinEquiv (.inl l.1)) α' p_sel) = finSumFinEquiv (.inl l.1) from
                  insWord_self n_p p_sel _ α'])
            rw [hs_eq]; simp only [fullSelAlphabet, Equiv.symm_apply_apply, idx_k]; omega
          have hD_in : (slots u).band ∈ patternOfSlots σ slots (p, σ.symm (slots u).g)
              (sym_ν (levelOf L p_sel)).val := by
            rw [hsym_val]; unfold patternOfSlots
            rw [dite_eq_left ⟨Nat.succ_pos _, idx_k.isLt⟩]
            refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
            · exact (Equiv.apply_symm_apply σ _).symm
            · have hsub : (⟨idx_k.val + 1 - 1, by omega⟩ : Fin k) = idx_k := Fin.ext (by simp)
              rwa [hsub]
          have hmk_raw := finishAt_has_pattern_marker U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
            cand sym_ν _
            (rawState a ta (r₀ - Δ_n * (Finset.univ.filter fun p_l : Fin L =>
              (𝒜_full p_l).isRes (ord_full p_l (insWord n_p p_sel (finSumFinEquiv (.inl l.1)) α' p_l)) = true).card))
            hl_mem (p, d_q) (σ.symm (slots u).g) hD_in hε0
          have hg_eq : σ (σ.symm (slots u).g) = (slots u).g⁻¹⁻¹ := by rw [Equiv.apply_symm_apply, inv_inv]
          have hcand_eq : cand (levelOf L p_sel) = cand_c := Function.update_self _ _ _
          rw [hg_eq, hcand_eq] at hmk_raw; exact hmk_raw)
        k_q
      rw [hsum_ord, mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0))] at hjet_m
      exact hjet_m.congr (.of_forall fun i_w => funext fun ω => congrArg (T.global i_w) (by
        dsimp only [S_words]
        have hins_inj : Function.Injective
            (fun α' : Rest => (insWord n_p p_sel (finSumFinEquiv (.inl l.1)) α' : Word_full)) := by
          intro α₁ α₂ heq; funext ⟨p, hp⟩
          have h2 := congrArg (finCongr (by simp [n_full, updateSize, hp]) : Fin (n_full p) ≃ Fin (n_p p)) (congrFun heq p)
          rwa [insWord_ne n_p p_sel _ α₁ hp, insWord_ne n_p p_sel _ α₂ hp] at h2
        rw [Finset.sum_image (fun α₁ _ α₂ _ h => hins_inj h)]
        refine Finset.sum_congr rfl fun α' _ => ?_
        rw [polRestOf_insWord])))
  -- Step 3: Split `R_mid_full` via `pi_split_prod_iso` and decouple via `single_cand_decouple_le`!
  obtain ⟨φ, hφ_iso, hout_x, hout_U, hdecomp_read⟩ :=
    pi_split_prod_iso e_sp pkt_full (fun _ => a.S.M) run_full pkt_U (fun _ => a.S.M) run_U
      hpkt_agree (fun _ => rfl) hrun_agree
  let pkt_x (ν_x : Word_x) := pkt_full (e_sp.symm (.inl ν_x))
  let arr_x := piMarkerState pkt_x
  let idx_x := fun (ν_x : Word_x) (p : LeafPath tree) (d : Fin a.q) => (ν_x, p, d)
  let run_x (ν_x : Word_x) := run_full (e_sp.symm (.inl ν_x))
  let rb_x : TwoBand.Calibration.Period.Original arr_x.R a.δ ta idx_x (fun _ => a.S.M) (G ^ 250) :=
    (family_of_runs run_x).choose
  let e_coord : Fin (N + (k_x + 1)) ≃ Fin k_x ⊕ Fin (p_b + (k_x + 1)) :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr e_xd.symm (Equiv.refl _))).trans
      ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv))
  have hcSelF_inl (ν_x : Word_x) : cSelF (e_sp.symm (.inl ν_x) p_sel) = e_coord.symm (.inl ν_x.1) := by
    rcases ν_x with ⟨i, α⟩
    dsimp only [e_sp, wordFullSplitEquiv, Equiv.coe_fn_symm_mk, cSelF, e_coord]
    simp only [↓reduceDIte, Equiv.apply_symm_apply]
  have hcSelF_inr (ν_U : Word_U) : cSelF (e_sp.symm (.inr ν_U) p_sel) = e_coord.symm (.inr (cSelU (ν_U p_sel))) := by
    dsimp only [e_sp, wordFullSplitEquiv, Equiv.coe_fn_symm_mk, cSelF, cSelU, e_coord]
    simp only [↓reduceDIte, Equiv.apply_symm_apply]
  have hblk_lr : ∀ ν_x ν_U, tensorMat (polFacFull n_p p_sel M_fac 1) (e_sp.symm (.inl ν_x)) (e_sp.symm (.inr ν_U)) = 0 := by
    intro ν_x ν_U; unfold tensorMat; simp only [Matrix.of_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ p_sel) ?_
    dsimp only [polFacFull]; rw [dite_eq_left rfl]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.one_apply]
    refine ite_eq_right fun heq => ?_
    have h1 : cSelF (e_sp.symm (.inl ν_x) p_sel) = cSelF (e_sp.symm (.inr ν_U) p_sel) := heq
    rw [hcSelF_inl, hcSelF_inr] at h1
    exact Sum.inl_ne_inr (e_coord.symm.injective h1)
  have hblk_rl : ∀ ν_U ν_x, tensorMat (polFacFull n_p p_sel M_fac 1) (e_sp.symm (.inr ν_U)) (e_sp.symm (.inl ν_x)) = 0 := by
    intro ν_U ν_x; unfold tensorMat; simp only [Matrix.of_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ p_sel) ?_
    dsimp only [polFacFull]; rw [dite_eq_left rfl]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.one_apply]
    refine ite_eq_right fun heq => ?_
    have h1 : cSelF (e_sp.symm (.inr ν_U) p_sel) = cSelF (e_sp.symm (.inl ν_x) p_sel) := heq
    rw [hcSelF_inr, hcSelF_inl] at h1
    exact Sum.inr_ne_inl (e_coord.symm.injective h1)
  have hmid_split := hdecomp_read L_mod (G ^ 300) (tensorMat (polFacFull n_p p_sel M_fac 1)) hblk_lr hblk_rl P_L T_P d_mid
  let M_x_mid : Matrix Word_x Word_x (𝓞 K) :=
    Matrix.of fun a b => tensorMat (polFacFull n_p p_sel M_fac 1) (e_sp.symm (.inl a)) (e_sp.symm (.inl b))
  let d_x_mid (ν_x : Word_x) := d_mid (e_sp.symm (.inl ν_x))
  let R_mid_x : Read L_mod.series (fun _ => arr_x.A.prod rb_x.E) :=
    ((TwoBand.Calibration.Period.before arr_x.R (G ^ 300)).pull Env.local_fst +
      TwoBand.Calibration.Period.outputs (matOutputs M_x_mid P_L d_x_mid T_P) rb_x.typed).read L_mod ⊔
    rb_x.C.read L_mod.series 1
  have hMU_eq : (Matrix.of fun a b : Word_U =>
      tensorMat (polFacFull n_p p_sel M_fac 1) (e_sp.symm (.inr a)) (e_sp.symm (.inr b))) =
      tensorMat (polFacU n_p p_sel M_fac) := by
    refine Matrix.ext fun ν₁ ν₂ => ?_
    unfold tensorMat; simp only [Matrix.of_apply]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases hp : p = p_sel
    · subst hp
      dsimp only [polFacFull, polFacU]; rw [dite_eq_left rfl, dite_eq_left rfl]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.one_apply]
      have hiff : cSelF (e_sp.symm (.inr ν₁) p_sel) = cSelF (e_sp.symm (.inr ν₂) p_sel) ↔ ν₁ p_sel = ν₂ p_sel := by
        rw [hcSelF_inr, hcSelF_inr, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, EmbeddingLike.apply_eq_iff_eq]
      change (if cSelF (e_sp.symm (.inr ν₁) p_sel) = cSelF (e_sp.symm (.inr ν₂) p_sel) then (1 : 𝓞 K) else 0) = _
      simp only [hiff]
    · dsimp only [polFacFull, polFacU]; rw [dite_eq_right hp, dite_eq_right hp]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      have hval (ν : Word_U) :
          (finCongr (by simp [n_full, updateSize, hp]) : Fin (n_full p) ≃ Fin (n_p p)) (e_sp.symm (.inr ν) p) =
          (finCongr (by simp [n_U, updateSize, hp]) : Fin (n_U p) ≃ Fin (n_p p)) (ν p) := by
        apply Fin.ext; dsimp only [e_sp, wordFullSplitEquiv, Equiv.coe_fn_symm_mk]
        simp [hp, finCongr, Fin.val_cast]
      rw [hval ν₁, hval ν₂]
  have hdU_eq : (fun ν_U : Word_U => d_mid (e_sp.symm (.inr ν_U))) = d_mid_U := by
    funext ν_U; dsimp only [d_mid, d_mid_U]; congr 2; funext ⟨p, hp⟩
    apply Fin.ext; dsimp only [polRestOf, e_sp, wordFullSplitEquiv, Equiv.coe_fn_symm_mk]
    simp [hp, finCongr]
  have hRmid_full_eq :
      R_mid_full = (R_mid_x.left (fun _ => arr_U.A.prod rb_U.E) ⊔
        R_mid_U.right (fun _ => arr_x.A.prod rb_x.E)).comap (B := fun _ => arr_full.A.prod rb_full.E)
          (fun _ => φ) := by
    have hmat_full : matOutputs (q := a.q) (tensorMat (polFacFull n_p p_sel M_fac 1)) P_L d_mid T_P =
        tensorOutputs (polFacFull n_p p_sel M_fac 1) P_L d_mid T_P := by
      funext s; cases s <;> rfl
    have hmat_U :
        matOutputs (q := a.q)
          (Matrix.of fun a b : Word_U => tensorMat (polFacFull n_p p_sel M_fac 1) (e_sp.symm (.inr a)) (e_sp.symm (.inr b)))
          P_L (fun ν_U => d_mid (e_sp.symm (.inr ν_U))) T_P =
        tensorOutputs (polFacU n_p p_sel M_fac) P_L d_mid_U T_P := by
      rw [hMU_eq, hdU_eq]; funext s; cases s <;> rfl
    dsimp only [R_mid_full, R_mid_x, R_mid_U]
    simpa only [hmat_full, hmat_U] using hmid_split
  have hdec := single_cand_decouple_le slots a ta n_p p_sel 𝒜_D ord_D e_xd M_fac h H hlo hhi
    cd d_rest hd_nn L_mod b T D_max arr_full rb_full arr_x rb_x arr_U rb_U φ hφ_iso hout_x hout_U
    R_mid_full R_mid_x R_mid_U hRmid_full_eq
  exact hdec.trans (sub_le_sub_right hcost_mid R_mid_full.cost)

/-- **Step 4a (opaque-parameter candidate averaging `average_cand_att_le`)**:
averages the `J_act` candidate attachment readings `𝒥_jet c ⊔ 𝒥_res c` on the common
`U`-environment `arr_U.A.prod rb_U.E` via `interp_average_fin`, dividing each extra depth
`δ = (w - h i) / 2` by `J_act`! -/
theorem average_cand_att_le [Profiles] [IsGalois ℚ K]
    {ι_s : Type*} [Fintype ι_s] {k L D : ℕ} {tree : GateTree} {η : ℝ} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (p_sel : Fin L) {N k_x p_b J_act : ℕ} (hJ_act : 0 < J_act)
    (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter) (e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (h : Fin N → ℝ) (H : ℝ) (hlo : ∀ i, 0 ≤ h i) (hhi : ∀ i, h i ≤ H)
    (cd : Fin J_act → CandMatchData slots 𝒜_D ord_D e_xd h H)
    (d_rest : (∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)) → ℝ)
    (hd_nn : ∀ α, 0 ≤ d_rest α)
    {T_P H_run T_M : ℝ}
    (hd_H : ∀ α, d_rest α + H ≤ T_P)
    (P_L : ℕ)
    {v_p : FinPlace K} {κ : ℝ} (L_mod : ScaledModel v_p κ) [L_mod.WindowLaws]
    (b : Budget v_p.resPrime)
    (T : Jets.Frame L_mod.series (TwoBand.Jets.fontainePrism v_p.resPrime K) b)
    (D_max : Fin J_act → ι_s → Fin (b.shifts + 1) → Band)
    (hD_en : ∀ c u m_sh, (D_max c u m_sh).hi * (3 ^ tree.height * T_P) ≤ b.energy)
    (arr_U : TwoBand.Calibration.Period.MarkerState K
      ((∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)) × LeafPath tree × Fin a.q))
    (rb_U : TwoBand.Calibration.Period.Original arr_U.R a.δ ta
      (fun ν p d => (ν, p, d)) (fun _ => a.S.M) H_run) :
    let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
    let Word_U := ∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)
    let d_mid_U (ν : Word_U) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2
    let R_mid_U : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
      ((TwoBand.Calibration.Period.before arr_U.R T_M).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacU n_p p_sel M_fac) P_L d_mid_U T_P)
          rb_U.typed).read L_mod ⊔ rb_U.C.read L_mod.series 1
    let U_row (u_col : Fin (p_b + (k_x + 1))) (α : Rest) (k_q : Fin a.q) (w : arr_U.X × rb_U.U) : 𝓞 K :=
      ∑ ν : Word_U, tensorMat (polFacU n_p p_sel M_fac) (insWord n_p p_sel u_col α) ν * rb_U.out w (ν, k_q)
    let A_U (c : Fin J_act) : Matrix (Fin N) (Fin (p_b + (k_x + 1))) (𝓞 K) :=
      reverseUMatrix e_xd (cd c).R_c (cd c).M_c (cd c).U_c
    let 𝒥_jet (c : Fin J_act) : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
      Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
      Finset.univ.sup fun u : ι_s => Finset.univ.sup fun lay_idx : Fin tree.numLeaves =>
      Finset.univ.sup fun m_sh : Fin (b.shifts + 1) => Finset.univ.sup fun i : Fin N =>
        jetRead T I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1)
          (D_max c u m_sh) (d_rest α + H / 2 + ((cd c).w_jet u lay_idx i - h i) / 2)
          (fun w => ∑ u_col : Fin (p_b + (k_x + 1)),
            (∑ j : Fin N, (cd c).v_int u lay_idx i j * A_U c j u_col) * U_row u_col α k_q w)
    let 𝒥_res (c : Fin J_act) : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
      Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
      Finset.univ.sup fun j₀ : Fin N =>
      Finset.univ.sup fun v : {v : FinPlace K // v ∈ pPlaces K ((cd c).Q_pr j₀).val} =>
      Finset.univ.sup fun i : Fin N =>
        Read.tap (up (d_rest α + H / 2 + ((cd c).w_res j₀ v i - h i) / 2))
          (L := L_mod.series) (A := fun _ => arr_U.A.prod rb_U.E)
          (fun _ w => OAI.NumberTheory.Beal.Width.Res.red v.1
            (∑ u_col : Fin (p_b + (k_x + 1)),
              (∑ j : Fin N, (cd c).v_res j₀ v i j * A_U c j u_col) * U_row u_col α k_q w))
    let 𝒥_all_jet : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
      Finset.univ.sup fun c : Fin J_act =>
      Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
      Finset.univ.sup fun u : ι_s => Finset.univ.sup fun lay_idx : Fin tree.numLeaves =>
      Finset.univ.sup fun m_sh : Fin (b.shifts + 1) => Finset.univ.sup fun i : Fin N =>
        jetRead T I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1)
          (D_max c u m_sh) (d_rest α + H / 2 + ((cd c).w_jet u lay_idx i - h i) / (2 * (J_act : ℝ)))
          (fun w => ∑ u_col : Fin (p_b + (k_x + 1)),
            (∑ j : Fin N, (cd c).v_int u lay_idx i j * A_U c j u_col) * U_row u_col α k_q w)
    let 𝒥_all_res : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
      Finset.univ.sup fun c : Fin J_act =>
      Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
      Finset.univ.sup fun j₀ : Fin N =>
      Finset.univ.sup fun v : {v : FinPlace K // v ∈ pPlaces K ((cd c).Q_pr j₀).val} =>
      Finset.univ.sup fun i : Fin N =>
        Read.tap (up (d_rest α + H / 2 + ((cd c).w_res j₀ v i - h i) / (2 * (J_act : ℝ))))
          (L := L_mod.series) (A := fun _ => arr_U.A.prod rb_U.E)
          (fun _ w => OAI.NumberTheory.Beal.Width.Res.red v.1
            (∑ u_col : Fin (p_b + (k_x + 1)),
              (∑ j : Fin N, (cd c).v_res j₀ v i j * A_U c j u_col) * U_row u_col α k_q w))
    (R_mid_U ⊔ (𝒥_all_jet ⊔ 𝒥_all_res)).cost ≤
      ((J_act : ℝ)⁻¹) • ∑ c : Fin J_act, (R_mid_U ⊔ (𝒥_jet c ⊔ 𝒥_res c)).cost := by
  intro Rest Word_U d_mid_U R_mid_U U_row A_U 𝒥_jet 𝒥_res 𝒥_all_jet 𝒥_all_res
  let _ : Fintype (arr_U.X × rb_U.U) := Fintype.ofFinite _
  let ι_item (c : Fin J_act) :=
    (Rest × Fin a.q × ι_s × Fin tree.numLeaves × Fin (b.shifts + 1) × Fin N) ⊕
    (Rest × Fin a.q × (Σ j₀ : Fin N, {v : FinPlace K // v ∈ pPlaces K ((cd c).Q_pr j₀).val}) × Fin N)
  let F (c : Fin J_act) (x : ι_item c) (ht : ℝ) : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
    match x with
    | .inl (α, k_q, u, lay_idx, m_sh, i) =>
      jetRead T I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1) (D_max c u m_sh) ht
        (fun w => ∑ u_col : Fin (p_b + (k_x + 1)),
          (∑ j : Fin N, (cd c).v_int u lay_idx i j * A_U c j u_col) * U_row u_col α k_q w)
    | .inr (α, k_q, ⟨j₀, v⟩, i) =>
      Read.tap (up ht) (L := L_mod.series) (A := fun _ => arr_U.A.prod rb_U.E)
        (fun _ w => OAI.NumberTheory.Beal.Width.Res.red v.1
          (∑ u_col : Fin (p_b + (k_x + 1)),
            (∑ j : Fin N, (cd c).v_res j₀ v i j * A_U c j u_col) * U_row u_col α k_q w))
  let h₀ (c : Fin J_act) (x : ι_item c) : ℝ :=
    match x with
    | .inl (α, _) => d_rest α + H / 2
    | .inr (α, _) => d_rest α + H / 2
  let δ (c : Fin J_act) (x : ι_item c) : ℝ :=
    match x with
    | .inl (_, _, u, lay_idx, _, i) => ((cd c).w_jet u lay_idx i - h i) / 2
    | .inr (_, _, ⟨j₀, v⟩, i) => ((cd c).w_res j₀ v i - h i) / 2
  have hmid_U_at (W : World L_mod.series) (z : W.Val (fun _ => arr_U.X × rb_U.U))
      (hz : W.Sees R_mid_U z) (u_col : Fin (p_b + (k_x + 1))) (α : Rest) (k_q : Fin a.q) :
      W.At (up (d_rest α + H / 2)) (fun i_w w => U_row u_col α k_q (z i_w w)) := by
    rw [World.sees_sup, Test.read_add, World.sees_sup, TwoBand.Calibration.Period.sees_outputs] at hz
    have h1 := hz.1.2.2 (.inl (insWord n_p p_sel u_col α, k_q))
    have hd_eq : d_mid_U (insWord n_p p_sel u_col α) = d_rest α + H / 2 := by
      dsimp only [d_mid_U]; rw [polRestOf_insWord]
    change W.At (up (d_mid_U (insWord n_p p_sel u_col α))) (fun i_w w => U_row u_col α k_q (z i_w w)) at h1
    rwa [hd_eq] at h1
  have havg := interp_average_fin hJ_act R_mid_U F h₀ δ
    (fun c x => by
      cases x with
      | inl x => rcases x with ⟨α, k_q, u, lay_idx, m_sh, i⟩; exact ((cd c).hw_jet u lay_idx i).2.2.1
      | inr x => rcases x with ⟨α, k_q, ⟨j₀, v⟩, i⟩; exact ((cd c).hw_res j₀ v i).2.2.1)
    (fun c x => by
      cases x with
      | inl x =>
        rcases x with ⟨α, k_q, u, lay_idx, m_sh, i⟩
        refine Read.le_iff.mpr fun W z hz => ?_
        have hht_nn : 0 ≤ d_rest α + H / 2 := by
          have h0 : 0 ≤ H := by
            rcases Nat.eq_zero_or_pos N with hN0 | hNpos
            · have := ((cd c).hw_jet u lay_idx i).2.2.2; linarith [((cd c).hw_jet u lay_idx i).2.2.1]
            · linarith [hlo i, hhi i]
          linarith [hd_nn α]
        let f_U (w : arr_U.X × rb_U.U) : 𝓞 K := ∑ u_col : Fin (p_b + (k_x + 1)),
          (∑ j : Fin N, (cd c).v_int u lay_idx i j * A_U c j u_col) * U_row u_col α k_q w
        have hf_U : (arr_U.A.prod rb_U.E).Typed I f_U :=
          rb_U.typed.post (fun y => ∑ u_col : Fin (p_b + (k_x + 1)),
            (∑ j : Fin N, (cd c).v_int u lay_idx i j * A_U c j u_col) *
              (∑ ν : Word_U, tensorMat (polFacU n_p p_sel M_fac) (insWord n_p p_sel u_col α) ν * y (ν, k_q)))
        refine (sees_jetRead T I _ _ _ _ hf_U).mpr ⟨hz.assigns, ?_⟩
        have hat : W.At (up (d_rest α + H / 2)) (fun i_w w => f_U (z i_w w)) :=
          at_sum_lab L_mod Finset.univ
            (fun u_col i_w w => (∑ j : Fin N, (cd c).v_int u lay_idx i j * A_U c j u_col) *
              U_row u_col α k_q (z i_w w))
            fun u_col _ => (hmid_U_at W z hz u_col α k_q).map
              (fun _ x => (∑ j : Fin N, (cd c).v_int u lay_idx i j * A_U c j u_col) * x)
        exact has_jet_of_at_tap T hht_nn (assigns_typed_lab L_mod hz.assigns f_U hf_U) hat
      | inr x =>
        rcases x with ⟨α, k_q, ⟨j₀, v⟩, i⟩
        refine Read.le_iff.mpr fun W z hz => World.sees_tap.mpr ⟨hz.assigns, ?_⟩
        have hat : W.At (up (d_rest α + H / 2)) (fun i_w w => ∑ u_col : Fin (p_b + (k_x + 1)),
            (∑ j : Fin N, (cd c).v_res j₀ v i j * A_U c j u_col) * U_row u_col α k_q (z i_w w)) :=
          at_sum_lab L_mod Finset.univ
            (fun u_col i_w w => (∑ j : Fin N, (cd c).v_res j₀ v i j * A_U c j u_col) *
              U_row u_col α k_q (z i_w w))
            fun u_col _ => (hmid_U_at W z hz u_col α k_q).map
              (fun _ x => (∑ j : Fin N, (cd c).v_res j₀ v i j * A_U c j u_col) * x)
        exact hat.map (fun _ x => OAI.NumberTheory.Beal.Width.Res.red v.1 x))
    (fun c x a₁ a₂ t ht ha₁_lo ha₁_hi ha₂_lo ha₂_hi => by
      cases x with
      | inl x =>
        rcases x with ⟨α, k_q, u, lay_idx, m_sh, i⟩
        have hH_nn : 0 ≤ H := by linarith [hlo i, hhi i]
        have hTP_nn : 0 ≤ T_P := by linarith [hd_nn α, hd_H α]
        have h3_ge : (1 : ℝ) ≤ (3 : ℝ) ^ tree.height := one_le_pow₀ (by norm_num)
        have ha1_nn : 0 ≤ a₁ := by dsimp only [h₀] at ha₁_lo; linarith [hd_nn α]
        have ha2_nn : 0 ≤ a₂ := by dsimp only [h₀] at ha₂_lo; linarith [hd_nn α]
        have ha1_en : (D_max c u m_sh).hi * a₁ ≤ b.energy := by
          have hle : a₁ ≤ T_P := by
            dsimp only [h₀, δ] at ha₁_hi
            linarith [((cd c).hw_jet u lay_idx i).2.2.2, hd_H α]
          exact (mul_le_mul_of_nonneg_left (hle.trans (le_mul_of_one_le_left hTP_nn h3_ge))
            (D_max c u m_sh).hi_pos.le).trans (hD_en c u m_sh)
        have ha2_en : (D_max c u m_sh).hi * a₂ ≤ b.energy := by
          have hle : a₂ ≤ T_P := by
            dsimp only [h₀, δ] at ha₂_hi
            linarith [((cd c).hw_jet u lay_idx i).2.2.2, hd_H α]
          exact (mul_le_mul_of_nonneg_left (hle.trans (le_mul_of_one_le_left hTP_nn h3_ge))
            (D_max c u m_sh).hi_pos.le).trans (hD_en c u m_sh)
        have hf_U : (arr_U.A.prod rb_U.E).Typed I
            (fun w => ∑ u_col : Fin (p_b + (k_x + 1)),
              (∑ j : Fin N, (cd c).v_int u lay_idx i j * A_U c j u_col) * U_row u_col α k_q w) :=
          rb_U.typed.post (fun y => ∑ u_col : Fin (p_b + (k_x + 1)),
            (∑ j : Fin N, (cd c).v_int u lay_idx i j * A_U c j u_col) *
              (∑ ν : Word_U, tensorMat (polFacU n_p p_sel M_fac) (insWord n_p p_sel u_col α) ν * y (ν, k_q)))
        exact read_jet_interp_rect T I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1)
          (D_max c u m_sh) ht ha1_nn ha2_nn ha1_en ha2_en hf_U
      | inr x =>
        rcases x with ⟨α, k_q, ⟨j₀, v⟩, i⟩
        exact Read.interp_tap (L := L_mod.series) (A := fun _ => arr_U.A.prod rb_U.E) (t := t)
          (fun _ w => OAI.NumberTheory.Beal.Width.Res.red v.1
            (∑ u_col : Fin (p_b + (k_x + 1)),
              (∑ j : Fin N, (cd c).v_res j₀ v i j * A_U c j u_col) * U_row u_col α k_q w))
          (by ext i_p; fin_cases i_p; { simp [up] }; { simp [up] }))
  have hLHS : R_mid_U ⊔ (𝒥_all_jet ⊔ 𝒥_all_res) ≤
      R_mid_U ⊔ Finset.univ.sup fun c : Fin J_act =>
        Finset.univ.sup fun x : ι_item c => F c x (h₀ c x + δ c x / (J_act : ℝ)) := by
    refine sup_le le_sup_left (sup_le ?_ ?_)
    · refine Finset.sup_le fun c _ => Finset.sup_le fun α _ => Finset.sup_le fun k_q _ =>
        Finset.sup_le fun u _ => Finset.sup_le fun lay_idx _ => Finset.sup_le fun m_sh _ =>
        Finset.sup_le fun i _ => le_trans ?_ le_sup_right
      have hdiv : ((cd c).w_jet u lay_idx i - h i) / (2 * (J_act : ℝ)) =
          ((cd c).w_jet u lay_idx i - h i) / 2 / (J_act : ℝ) := by ring
      rw [hdiv]
      exact le_trans (Finset.le_sup (f := fun x : ι_item c => F c x (h₀ c x + δ c x / (J_act : ℝ)))
          (Finset.mem_univ (.inl (α, k_q, u, lay_idx, m_sh, i))))
        (Finset.le_sup (f := fun c => Finset.univ.sup fun x : ι_item c => F c x (h₀ c x + δ c x / (J_act : ℝ)))
          (Finset.mem_univ c))
    · refine Finset.sup_le fun c _ => Finset.sup_le fun α _ => Finset.sup_le fun k_q _ =>
        Finset.sup_le fun j₀ _ => Finset.sup_le fun v _ => Finset.sup_le fun i _ => le_trans ?_ le_sup_right
      have hdiv : ((cd c).w_res j₀ v i - h i) / (2 * (J_act : ℝ)) =
          ((cd c).w_res j₀ v i - h i) / 2 / (J_act : ℝ) := by ring
      rw [hdiv]
      exact le_trans (Finset.le_sup (f := fun x : ι_item c => F c x (h₀ c x + δ c x / (J_act : ℝ)))
          (Finset.mem_univ (.inr (α, k_q, ⟨j₀, v⟩, i))))
        (Finset.le_sup (f := fun c => Finset.univ.sup fun x : ι_item c => F c x (h₀ c x + δ c x / (J_act : ℝ)))
          (Finset.mem_univ c))
  have hRHS (c : Fin J_act) :
      R_mid_U ⊔ (Finset.univ.sup fun x : ι_item c => F c x (h₀ c x + δ c x)) ≤
      R_mid_U ⊔ (𝒥_jet c ⊔ 𝒥_res c) := by
    refine sup_le le_sup_left (Finset.sup_le fun x _ => ?_)
    cases x with
    | inl x =>
      rcases x with ⟨α, k_q, u, lay_idx, m_sh, i⟩
      refine (le_trans ?_ le_sup_left).trans le_sup_right
      dsimp only [F, h₀, δ, 𝒥_jet]
      refine Finset.le_sup_of_le (Finset.mem_univ α) ?_
      refine Finset.le_sup_of_le (Finset.mem_univ k_q) ?_
      refine Finset.le_sup_of_le (Finset.mem_univ u) ?_
      refine Finset.le_sup_of_le (Finset.mem_univ lay_idx) ?_
      refine Finset.le_sup_of_le (Finset.mem_univ m_sh) ?_
      exact Finset.le_sup (f := fun i : Fin N =>
        jetRead T I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1) (D_max c u m_sh)
          (d_rest α + H / 2 + ((cd c).w_jet u lay_idx i - h i) / 2)
          (fun w => ∑ u_col : Fin (p_b + (k_x + 1)),
            (∑ j : Fin N, (cd c).v_int u lay_idx i j * A_U c j u_col) * U_row u_col α k_q w))
        (Finset.mem_univ i)
    | inr x =>
      rcases x with ⟨α, k_q, ⟨j₀, v⟩, i⟩
      refine (le_trans ?_ le_sup_right).trans le_sup_right
      dsimp only [F, h₀, δ, 𝒥_res]
      refine Finset.le_sup_of_le (Finset.mem_univ α) ?_
      refine Finset.le_sup_of_le (Finset.mem_univ k_q) ?_
      refine Finset.le_sup_of_le (Finset.mem_univ j₀) ?_
      refine Finset.le_sup_of_le (Finset.mem_univ v) ?_
      exact Finset.le_sup (f := fun i : Fin N =>
        Read.tap (up (d_rest α + H / 2 + ((cd c).w_res j₀ v i - h i) / 2))
          (fun _ w => OAI.NumberTheory.Beal.Width.Res.red v.1 (∑ u_col : Fin (p_b + (k_x + 1)),
            (∑ j : Fin N, (cd c).v_res j₀ v i j * A_U c j u_col) * U_row u_col α k_q w)))
        (Finset.mem_univ i)
  refine (Read.cost_mono hLHS).trans (havg.trans ?_)
  exact smul_le_smul_of_nonneg_left
    (Finset.sum_le_sum fun c _ => Read.cost_mono (hRHS c)) (by positivity)

/-- **Step 4b (opaque-parameter top supply `att_all_le_top_U`)**:
since every averaged extra depth `(w - h i) / (2 * J_act)` is at most `u_step = H / (2 * J_act)`,
the combined attachment reading `𝒥_all_jet ⊔ 𝒥_all_res` is already supplied by `R_top_U`! -/
theorem att_all_le_top_U [Profiles] [IsGalois ℚ K]
    {ι_s : Type*} [Fintype ι_s] {k L D : ℕ} {tree : GateTree} {η : ℝ} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (p_sel : Fin L) {N k_x p_b J_act : ℕ} (hJ_act : 0 < J_act)
    (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter) (e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (h : Fin N → ℝ) (H : ℝ) (hlo : ∀ i, 0 ≤ h i) (hhi : ∀ i, h i ≤ H)
    (cd : Fin J_act → CandMatchData slots 𝒜_D ord_D e_xd h H)
    (d_rest : (∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)) → ℝ)
    (hd_nn : ∀ α, 0 ≤ d_rest α)
    {T_P H_run T_M : ℝ} (P_L : ℕ)
    {v_p : FinPlace K} {κ : ℝ} (L_mod : ScaledModel v_p κ) [L_mod.WindowLaws]
    (b : Budget v_p.resPrime)
    (T : Jets.Frame L_mod.series (TwoBand.Jets.fontainePrism v_p.resPrime K) b)
    (D_max : Fin J_act → ι_s → Fin (b.shifts + 1) → Band)
    (arr_U : TwoBand.Calibration.Period.MarkerState K
      ((∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)) × LeafPath tree × Fin a.q))
    (rb_U : TwoBand.Calibration.Period.Original arr_U.R a.δ ta
      (fun ν p d => (ν, p, d)) (fun _ => a.S.M) H_run) :
    let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
    let Word_U := ∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)
    let d_top_U (ν : Word_U) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2 + H / (2 * (J_act : ℝ))
    let R_top_U : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
      ((TwoBand.Calibration.Period.before arr_U.R T_M).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacU n_p p_sel M_fac) P_L d_top_U T_P)
          rb_U.typed).read L_mod ⊔ rb_U.C.read L_mod.series 1
    let U_row (u_col : Fin (p_b + (k_x + 1))) (α : Rest) (k_q : Fin a.q) (w : arr_U.X × rb_U.U) : 𝓞 K :=
      ∑ ν : Word_U, tensorMat (polFacU n_p p_sel M_fac) (insWord n_p p_sel u_col α) ν * rb_U.out w (ν, k_q)
    let A_U (c : Fin J_act) : Matrix (Fin N) (Fin (p_b + (k_x + 1))) (𝓞 K) :=
      reverseUMatrix e_xd (cd c).R_c (cd c).M_c (cd c).U_c
    let 𝒥_all_jet : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
      Finset.univ.sup fun c : Fin J_act =>
      Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
      Finset.univ.sup fun u : ι_s => Finset.univ.sup fun lay_idx : Fin tree.numLeaves =>
      Finset.univ.sup fun m_sh : Fin (b.shifts + 1) => Finset.univ.sup fun i : Fin N =>
        jetRead T I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1)
          (D_max c u m_sh) (d_rest α + H / 2 + ((cd c).w_jet u lay_idx i - h i) / (2 * (J_act : ℝ)))
          (fun w => ∑ u_col : Fin (p_b + (k_x + 1)),
            (∑ j : Fin N, (cd c).v_int u lay_idx i j * A_U c j u_col) * U_row u_col α k_q w)
    let 𝒥_all_res : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
      Finset.univ.sup fun c : Fin J_act =>
      Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
      Finset.univ.sup fun j₀ : Fin N =>
      Finset.univ.sup fun v : {v : FinPlace K // v ∈ pPlaces K ((cd c).Q_pr j₀).val} =>
      Finset.univ.sup fun i : Fin N =>
        Read.tap (up (d_rest α + H / 2 + ((cd c).w_res j₀ v i - h i) / (2 * (J_act : ℝ))))
          (L := L_mod.series) (A := fun _ => arr_U.A.prod rb_U.E)
          (fun _ w => OAI.NumberTheory.Beal.Width.Res.red v.1
            (∑ u_col : Fin (p_b + (k_x + 1)),
              (∑ j : Fin N, (cd c).v_res j₀ v i j * A_U c j u_col) * U_row u_col α k_q w))
    𝒥_all_jet ⊔ 𝒥_all_res ≤ R_top_U := by
  intro Rest Word_U d_top_U R_top_U U_row A_U 𝒥_all_jet 𝒥_all_res
  let _ : Fintype (arr_U.X × rb_U.U) := Fintype.ofFinite _
  have hJ_pos : (0 : ℝ) < (J_act : ℝ) := Nat.cast_pos.mpr hJ_act
  have htop_U_at (W : World L_mod.series) (z : W.Val (fun _ => arr_U.X × rb_U.U))
      (hz : W.Sees R_top_U z) (u_col : Fin (p_b + (k_x + 1))) (α : Rest) (k_q : Fin a.q) :
      W.At (up (d_rest α + H / 2 + H / (2 * (J_act : ℝ)))) (fun i_w w => U_row u_col α k_q (z i_w w)) := by
    rw [World.sees_sup, Test.read_add, World.sees_sup, TwoBand.Calibration.Period.sees_outputs] at hz
    have h1 := hz.1.2.2 (.inl (insWord n_p p_sel u_col α, k_q))
    have hd_eq : d_top_U (insWord n_p p_sel u_col α) = d_rest α + H / 2 + H / (2 * (J_act : ℝ)) := by
      dsimp only [d_top_U]; rw [polRestOf_insWord]
    change W.At (up (d_top_U (insWord n_p p_sel u_col α))) (fun i_w w => U_row u_col α k_q (z i_w w)) at h1
    rwa [hd_eq] at h1
  refine sup_le ?_ ?_
  · refine Finset.sup_le fun c _ => Finset.sup_le fun α _ => Finset.sup_le fun k_q _ =>
      Finset.sup_le fun u _ => Finset.sup_le fun lay_idx _ => Finset.sup_le fun m_sh _ =>
      Finset.sup_le fun i _ => Read.le_iff.mpr fun W z hz => ?_
    have hht_nn : 0 ≤ d_rest α + H / 2 + ((cd c).w_jet u lay_idx i - h i) / (2 * (J_act : ℝ)) := by
      have h1 : 0 ≤ ((cd c).w_jet u lay_idx i - h i) / (2 * (J_act : ℝ)) :=
        div_nonneg (sub_nonneg.mpr ((cd c).hw_jet u lay_idx i).1) (by positivity)
      linarith [hd_nn α, hlo i, hhi i]
    have hht_le : d_rest α + H / 2 + ((cd c).w_jet u lay_idx i - h i) / (2 * (J_act : ℝ)) ≤
        d_rest α + H / 2 + H / (2 * (J_act : ℝ)) := by
      have h1 : (cd c).w_jet u lay_idx i - h i ≤ H := by linarith [hlo i, ((cd c).hw_jet u lay_idx i).2.1]
      linarith [div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * (J_act : ℝ) by positivity)]
    let f_U (w : arr_U.X × rb_U.U) : 𝓞 K := ∑ u_col : Fin (p_b + (k_x + 1)),
      (∑ j : Fin N, (cd c).v_int u lay_idx i j * A_U c j u_col) * U_row u_col α k_q w
    have hf_U : (arr_U.A.prod rb_U.E).Typed I f_U :=
      rb_U.typed.post (fun y => ∑ u_col : Fin (p_b + (k_x + 1)),
        (∑ j : Fin N, (cd c).v_int u lay_idx i j * A_U c j u_col) *
          (∑ ν : Word_U, tensorMat (polFacU n_p p_sel M_fac) (insWord n_p p_sel u_col α) ν * y (ν, k_q)))
    refine (sees_jetRead T I _ _ _ _ hf_U).mpr ⟨hz.assigns, ?_⟩
    have hat : W.At (up (d_rest α + H / 2 + ((cd c).w_jet u lay_idx i - h i) / (2 * (J_act : ℝ))))
        (fun i_w w => f_U (z i_w w)) :=
      at_sum_lab L_mod Finset.univ
        (fun u_col i_w w => (∑ j : Fin N, (cd c).v_int u lay_idx i j * A_U c j u_col) *
          U_row u_col α k_q (z i_w w))
        fun u_col _ => ((htop_U_at W z hz u_col α k_q).cool fun _ => by simpa using hht_le).map
          (fun _ x => (∑ j : Fin N, (cd c).v_int u lay_idx i j * A_U c j u_col) * x)
    exact has_jet_of_at_tap T hht_nn (assigns_typed_lab L_mod hz.assigns f_U hf_U) hat
  · refine Finset.sup_le fun c _ => Finset.sup_le fun α _ => Finset.sup_le fun k_q _ =>
      Finset.sup_le fun j₀ _ => Finset.sup_le fun v _ => Finset.sup_le fun i _ =>
      Read.le_iff.mpr fun W z hz => World.sees_tap.mpr ⟨hz.assigns, ?_⟩
    have hht_le : d_rest α + H / 2 + ((cd c).w_res j₀ v i - h i) / (2 * (J_act : ℝ)) ≤
        d_rest α + H / 2 + H / (2 * (J_act : ℝ)) := by
      have h1 : (cd c).w_res j₀ v i - h i ≤ H := by linarith [hlo i, ((cd c).hw_res j₀ v i).2.1]
      linarith [div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * (J_act : ℝ) by positivity)]
    have hat : W.At (up (d_rest α + H / 2 + ((cd c).w_res j₀ v i - h i) / (2 * (J_act : ℝ))))
        (fun i_w w => ∑ u_col : Fin (p_b + (k_x + 1)),
          (∑ j : Fin N, (cd c).v_res j₀ v i j * A_U c j u_col) * U_row u_col α k_q (z i_w w)) :=
      at_sum_lab L_mod Finset.univ
        (fun u_col i_w w => (∑ j : Fin N, (cd c).v_res j₀ v i j * A_U c j u_col) *
          U_row u_col α k_q (z i_w w))
        fun u_col _ => ((htop_U_at W z hz u_col α k_q).cool fun _ => by simpa using hht_le).map
          (fun _ x => (∑ j : Fin N, (cd c).v_res j₀ v i j * A_U c j u_col) * x)
    exact hat.map (fun _ x => OAI.NumberTheory.Beal.Width.Res.red v.1 x)

/-- **Step 5a (opaque-parameter jet echelonization on `𝒰`, `echelon_U_jet_supply`)**:
for one candidate `cd`, slot `u`, and layer `lay_idx`, echelonizes the `N` rows `v_int * A_U`
over `K` in decreasing order of extra depth `δ i = (w_jet i - h i) / (2 * J_act)`, producing
an injective pivot map `piv : Fin N → Fin (p_b + (k_x + 1))` such that Cramer inversion mod
`p_s^b.n` supplies the requested jet on `U_row (piv i)` whenever earlier `U_row l` (`l < piv i`)
are tapped at `d_rest α + H / 2 + H / (2 * J_act)`! -/
theorem echelon_U_jet_supply [Profiles] [IsGalois ℚ K]
    {ι_s : Type*} [Fintype ι_s] {k L D : ℕ} {tree : GateTree} {η : ℝ} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (p_sel : Fin L) {N k_x p_b J_act : ℕ} (hJ_act : 0 < J_act)
    (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter) (e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (h : Fin N → ℝ) (H : ℝ) (hlo : ∀ i, 0 ≤ h i) (hhi : ∀ i, h i ≤ H)
    (cd : CandMatchData slots 𝒜_D ord_D e_xd h H)
    (u : ι_s) (lay_idx : Fin tree.numLeaves)
    (hA_li : LinearIndependent K (fun (j : Fin N) (u_col : Fin (p_b + (k_x + 1))) =>
      algebraMap (𝓞 K) K (reverseUMatrix e_xd cd.R_c cd.M_c cd.U_c j u_col)))
    {B_V : ℝ} (hB_V : 1 ≤ B_V)
    (hV_bd : ∀ (ρ : K →+* ℂ) (i : Fin N) (u_col : Fin (p_b + (k_x + 1))),
      ‖ρ ((∑ j : Fin N, cd.v_int u lay_idx i j *
        reverseUMatrix e_xd cd.R_c cd.M_c cd.U_c j u_col : 𝓞 K) : K)‖ ≤ B_V)
    (d_rest : (∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)) → ℝ)
    (hd_nn : ∀ α, 0 ≤ d_rest α)
    {H_run : ℝ}
    {v_p : FinPlace K} {κ : ℝ} (L_mod : ScaledModel v_p κ)
    (hcramer_V :
      (((p_b + (k_x + 1)).factorial : ℝ) * B_V ^ (p_b + (k_x + 1))) ^ (Module.finrank ℚ K) <
        (v_p.resPrime.val : ℝ))
    (b : Budget v_p.resPrime)
    (T : Jets.Frame L_mod.series (TwoBand.Jets.fontainePrism v_p.resPrime K) b)
    (D_max : Fin (b.shifts + 1) → Band)
    (arr_U : TwoBand.Calibration.Period.MarkerState K
      ((∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)) × LeafPath tree × Fin a.q))
    (rb_U : TwoBand.Calibration.Period.Original arr_U.R a.δ ta
      (fun ν p d => (ν, p, d)) (fun _ => a.S.M) H_run) :
    let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
    let Word_U := ∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)
    let U_row (u_col : Fin (p_b + (k_x + 1))) (α : Rest) (k_q : Fin a.q) (w : arr_U.X × rb_U.U) : 𝓞 K :=
      ∑ ν : Word_U, tensorMat (polFacU n_p p_sel M_fac) (insWord n_p p_sel u_col α) ν * rb_U.out w (ν, k_q)
    let A_U : Matrix (Fin N) (Fin (p_b + (k_x + 1))) (𝓞 K) := reverseUMatrix e_xd cd.R_c cd.M_c cd.U_c
    ∃ piv : Fin N → Fin (p_b + (k_x + 1)), Function.Injective piv ∧
      ∀ (α : Rest) (k_q : Fin a.q) (i : Fin N) (m_sh : Fin (b.shifts + 1)) (D_sub : Band),
        D_sub ≤ D_max m_sh →
        D_sub.hi * (d_rest α + H / 2 + (cd.w_jet u lay_idx i - h i) / (2 * (J_act : ℝ))) ≤ b.energy →
        ∀ (W : World L_mod.series) (z : W.Val (fun _ => arr_U.X × rb_U.U)),
          W.Assigns (fun _ => arr_U.A.prod rb_U.E) z →
          (∀ s : Fin N,
            (cd.w_jet u lay_idx i - h i) / (2 * (J_act : ℝ)) ≤
              (cd.w_jet u lay_idx s - h s) / (2 * (J_act : ℝ)) →
            W.Has (T.jet I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1)
              (Strip.rect b (D_max m_sh)
                (d_rest α + H / 2 + (cd.w_jet u lay_idx s - h s) / (2 * (J_act : ℝ))))).raw
              (T.push W (fun i_w w => ∑ u_col : Fin (p_b + (k_x + 1)),
                (∑ j : Fin N, cd.v_int u lay_idx s j * A_U j u_col) * U_row u_col α k_q (z i_w w)))) →
          (∀ l : Fin (p_b + (k_x + 1)), l < piv i →
            W.At (up (d_rest α + H / 2 + H / (2 * (J_act : ℝ))))
              (fun i_w w => U_row l α k_q (z i_w w))) →
          W.Has (T.jet I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1)
            (Strip.rect b D_sub (d_rest α + H / 2 + (cd.w_jet u lay_idx i - h i) / (2 * (J_act : ℝ))))).raw
            (T.push W (fun i_w w => U_row (piv i) α k_q (z i_w w))) := by
  intro Rest Word_U U_row A_U
  let M_U : ℕ := p_b + (k_x + 1)
  let V_O (i : Fin N) (u_col : Fin M_U) : 𝓞 K := ∑ j : Fin N, cd.v_int u lay_idx i j * A_U j u_col
  let V_K (i : Fin N) (u_col : Fin M_U) : K := (V_O i u_col : K)
  have hV_li : LinearIndependent K V_K := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- Since `A_U` has linearly independent rows over `K`, `∑ i, c i * v_int i j = 0` for every `j`.
    have hcoeff (j : Fin N) : (∑ i : Fin N, c i * (cd.v_int u lay_idx i j : K)) = 0 := by
      have hlin := Fintype.linearIndependent_iff.mp hA_li
      refine hlin (fun j => ∑ i : Fin N, c i * (cd.v_int u lay_idx i j : K)) ?_ j
      funext u_col
      have h1 := congrFun hc u_col
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
      rw [← h1]
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [V_K, V_O]
      push_cast; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j' _ => by ring
    -- Since `v_int` is upper-triangular with nonzero diagonal, strong induction on `i` forces `c i = 0`.
    intro i
    induction hval : i.val using Nat.strong_induction_on generalizing i with
    | h n ih =>
      have h0 := hcoeff i
      have hterm (i' : Fin N) (hi' : i' ≠ i) : c i' * (cd.v_int u lay_idx i' i : K) = 0 := by
        rcases lt_or_gt_of_ne hi' with hlt | hgt
        · rw [ih i'.val (hval ▸ hlt) i' rfl, zero_mul]
        · simp [(cd.hv_tri u lay_idx i').2 i hgt]
      rw [Finset.sum_eq_single i (fun i' _ hi' => hterm i' hi')
        (fun h => (h (Finset.mem_univ _)).elim)] at h0
      have hdiag : (cd.v_int u lay_idx i i : K) ≠ 0 := by
        intro hzero
        exact (cd.hv_tri u lay_idx i).1 (RingOfIntegers.coe_eq_zero_iff.mp hzero)
      exact (mul_eq_zero.mp h0).resolve_right hdiag
  let δ_jet (i : Fin N) : ℝ := (cd.w_jet u lay_idx i - h i) / (2 * (J_act : ℝ))
  obtain ⟨piv, w_ec, hpiv_inj, hw_span, hw_piv⟩ := echelon_last_pivots V_K hV_li δ_jet
  refine ⟨piv, hpiv_inj, fun α k_q i m_sh D_sub hD_sub hD_sub_en W z hz_ass hjet_s hprev => ?_⟩
  let GenIdx : Type := {s : Fin N // δ_jet i ≤ δ_jet s} ⊕ {l : Fin M_U // l < piv i}
  let eSingle (k_idx : Fin M_U) : Fin M_U → 𝓞 K := Pi.single k_idx (1 : 𝓞 K)
  let genVec (g : GenIdx) (u_col : Fin M_U) : 𝓞 K :=
    match g with
    | .inl s => V_O s.1 u_col
    | .inr l => eSingle l.1 u_col
  have hmem_single :
      (fun u_col : Fin M_U => (eSingle (piv i) u_col : K)) ∈
      Submodule.span K (Set.range fun g : GenIdx => fun u_col : Fin M_U => (genVec g u_col : K)) := by
    let S_gen := Submodule.span K (Set.range fun g : GenIdx => fun u_col : Fin M_U => (genVec g u_col : K))
    have hw_mem : w_ec i ∈ S_gen := by
      refine Submodule.span_mono ?_ (hw_span i)
      rintro _ ⟨s, rfl⟩
      exact ⟨.inl s, rfl⟩
    have hlt_mem (l : {l : Fin M_U // l < piv i}) :
        (fun u_col : Fin M_U => (eSingle l.1 u_col : K)) ∈ S_gen :=
      Submodule.subset_span ⟨.inr l, rfl⟩
    have hcomb_eq : (fun u_col : Fin M_U => (eSingle (piv i) u_col : K)) =
        (w_ec i (piv i))⁻¹ • w_ec i -
        ∑ l : {l : Fin M_U // l < piv i}, ((w_ec i (piv i))⁻¹ * w_ec i l.1) •
          (fun u_col : Fin M_U => (eSingle l.1 u_col : K)) := by
      funext u_col
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, eSingle]
      have h0K : ((0 : 𝓞 K) : K) = 0 := rfl
      have h1K : ((1 : 𝓞 K) : K) = 1 := rfl
      rcases lt_trichotomy u_col (piv i) with hlt | rfl | hgt
      · have hpi0 : (Pi.single (M := fun _ => 𝓞 K) (piv i) (1 : 𝓞 K) u_col : K) = 0 := by
          rw [Pi.single_eq_of_ne (ne_of_lt hlt), h0K]
        rw [hpi0, Finset.sum_eq_single (⟨u_col, hlt⟩ : {l : Fin M_U // l < piv i})]
        · simp [Pi.single_eq_same]
        · intro l _ hl
          have hne : u_col ≠ l.1 := fun h => hl (Subtype.ext h.symm)
          rw [Pi.single_eq_of_ne hne, h0K, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Pi.single_eq_same, h1K, inv_mul_cancel₀ (hw_piv i).1]
        have hsum0 : (∑ l : {l : Fin M_U // l < piv i},
            (w_ec i (piv i))⁻¹ * w_ec i l.1 * (Pi.single (M := fun _ => 𝓞 K) l.1 (1 : 𝓞 K) (piv i) : K)) = 0 :=
          Finset.sum_eq_zero fun l _ => by
            rw [Pi.single_eq_of_ne (ne_of_gt l.2), h0K, mul_zero]
        rw [hsum0, sub_zero]
      · have hpi0 : (Pi.single (M := fun _ => 𝓞 K) (piv i) (1 : 𝓞 K) u_col : K) = 0 := by
          rw [Pi.single_eq_of_ne (ne_of_gt hgt), h0K]
        have hw0 : w_ec i u_col = 0 := (hw_piv i).2 u_col hgt
        have hsum0 : (∑ l : {l : Fin M_U // l < piv i},
            (w_ec i (piv i))⁻¹ * w_ec i l.1 * (Pi.single (M := fun _ => 𝓞 K) l.1 (1 : 𝓞 K) u_col : K)) = 0 :=
          Finset.sum_eq_zero fun l _ => by
            rw [Pi.single_eq_of_ne (ne_of_gt (lt_trans l.2 hgt)), h0K, mul_zero]
        rw [hpi0, hw0, mul_zero, hsum0, sub_zero]
    rw [hcomb_eq]
    exact S_gen.sub_mem (S_gen.smul_mem _ hw_mem)
      (S_gen.sum_mem fun l _ => S_gen.smul_mem _ (hlt_mem l))
  have hgen_bd (ρ : K →+* ℂ) (g : GenIdx) (u_col : Fin M_U) : ‖ρ (genVec g u_col : K)‖ ≤ B_V := by
    cases g with
    | inl s => exact hV_bd ρ s.1 u_col
    | inr l =>
      dsimp only [genVec, eSingle]
      by_cases h : u_col = l.1
      · subst h; simp only [Pi.single_eq_same, map_one, norm_one]; exact hB_V
      · simp only [Pi.single_eq_of_ne h, map_zero, norm_zero]; linarith
  have hw_bd (ρ : K →+* ℂ) (u_col : Fin M_U) : ‖ρ (eSingle (piv i) u_col : K)‖ ≤ B_V := by
    dsimp only [eSingle]
    by_cases h : u_col = piv i
    · subst h; simp only [Pi.single_eq_same, map_one, norm_one]; exact hB_V
    · simp only [Pi.single_eq_of_ne h, map_zero, norm_zero]; linarith
  obtain ⟨d_cr, c_cr, hd_ne, hcr_comb, hd_bd, _⟩ :=
    cramer_unit_comb_bounded genVec (eSingle (piv i)) hB_V hgen_bd hw_bd hmem_single
  have hd_unit : ∃ u_inv : 𝓞 K, modO (v_p.resPrime.val ^ b.n) (u_inv * d_cr) = 1 := by
    refine isUnit_modO_of_norm_lt_prime hd_ne v_p.resPrime.property ?_ b.n
    calc ∏ ρ : K →+* ℂ, ‖ρ (d_cr : K)‖
        ≤ ∏ _ρ : K →+* ℂ, ((M_U.factorial : ℝ) * B_V ^ M_U) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun ρ _ => hd_bd ρ)
      _ = ((M_U.factorial : ℝ) * B_V ^ M_U) ^ (Module.finrank ℚ K) := by
          rw [Finset.prod_const, Finset.card_univ, NumberField.Embeddings.card K ℂ]
      _ < (v_p.resPrime.val : ℝ) := hcramer_V
  let v_val (g : GenIdx) (i_w : L_mod.ι) (ω : W.Ω) : 𝓞 K :=
    match g with
    | .inl s => ∑ u_col : Fin M_U, V_O s.1 u_col * U_row u_col α k_q (z i_w ω)
    | .inr l => U_row l.1 α k_q (z i_w ω)
  have hval_comb (i_w : L_mod.ι) (ω : W.Ω) :
      d_cr * U_row (piv i) α k_q (z i_w ω) = ∑ g : GenIdx, c_cr g * v_val g i_w ω := by
    have h1 : d_cr * U_row (piv i) α k_q (z i_w ω) =
        ∑ u_col : Fin M_U, (d_cr * eSingle (piv i) u_col) * U_row u_col α k_q (z i_w ω) := by
      rw [Finset.sum_eq_single (piv i)]
      · simp [eSingle, Pi.single_eq_same]
      · intro u_col _ hne; simp [eSingle, Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1]
    simp_rw [hcr_comb, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    cases g with
    | inl s =>
      dsimp only [genVec, v_val]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u_col _ => by ring
    | inr l =>
      dsimp only [genVec, v_val, eSingle]
      rw [Finset.sum_eq_single l.1]
      · simp [Pi.single_eq_same]
      · intro u_col _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hJ_pos : (0 : ℝ) < (J_act : ℝ) := Nat.cast_pos.mpr hJ_act
  have hht_nn : 0 ≤ d_rest α + H / 2 + δ_jet i := by
    have h1 : 0 ≤ δ_jet i := div_nonneg (sub_nonneg.mpr (cd.hw_jet u lay_idx i).1) (by positivity)
    linarith [hd_nn α, hlo i, hhi i]
  refine has_jet_of_cramer_comb T Finset.univ v_val (fun i_w ω => U_row (piv i) α k_q (z i_w ω))
    d_cr c_cr hval_comb hd_unit fun g _ => ?_
  cases g with
  | inl s =>
    have hs_le : (cd.w_jet u lay_idx i - h i) / (2 * (J_act : ℝ)) ≤
        (cd.w_jet u lay_idx s.1 - h s.1) / (2 * (J_act : ℝ)) := s.2
    exact has_jet_rect_mono T hht_nn hD_sub (by dsimp only [δ_jet]; linarith [hs_le]) (hjet_s s.1 s.2)
  | inr l =>
    have hht_le : d_rest α + H / 2 + δ_jet i ≤ d_rest α + H / 2 + H / (2 * (J_act : ℝ)) := by
      have h1 : cd.w_jet u lay_idx i - h i ≤ H := by linarith [hlo i, (cd.hw_jet u lay_idx i).2.1]
      dsimp only [δ_jet]; linarith [div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * (J_act : ℝ) by positivity)]
    have htyp_l : W.Typed I (fun i_w ω => U_row l.1 α k_q (z i_w ω)) :=
      assigns_typed_lab L_mod hz_ass (fun w => U_row l.1 α k_q w)
        (rb_U.typed.post (fun y => ∑ ν : Word_U,
          tensorMat (polFacU n_p p_sel M_fac) (insWord n_p p_sel l.1 α) ν * y (ν, k_q)))
    exact has_jet_of_at_tap T hht_nn htyp_l
      ((hprev l.1 l.2).cool fun _ => by simpa using hht_le)

/-- **Step 5b (opaque-parameter residue echelonization on `𝒰`, `echelon_U_res_supply`)**:
for one candidate `cd`, index `j₀`, and place `v ∈ pPlaces K (Q_pr j₀)`, echelonizes the `N` rows
`(v_res * A_U) mod v` over the finite field `Res v` in decreasing order of extra depth
`δ i = (w_res j₀ v i - h i) / (2 * J_act)`, yielding an injective pivot map
`piv : Fin N → Fin (p_b + (k_x + 1))` supplying `Res.red v (U_row (piv i))` at height
`d_rest α + H / 2 + δ i` whenever earlier `U_row l` (`l < piv i`) are tapped at
`d_rest α + H / 2 + H / (2 * J_act)`! -/
theorem echelon_U_res_supply [Profiles] [IsGalois ℚ K]
    {ι_s : Type*} [Fintype ι_s] {k L D : ℕ} {tree : GateTree} {η : ℝ} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (p_sel : Fin L) {N k_x p_b J_act : ℕ} (hJ_act : 0 < J_act)
    (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter) (e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (h : Fin N → ℝ) (H : ℝ) (hlo : ∀ i, 0 ≤ h i)
    (cd : CandMatchData slots 𝒜_D ord_D e_xd h H)
    (j₀ : Fin N) (v : {v : FinPlace K // v ∈ pPlaces K (cd.Q_pr j₀).val})
    (hA_li : LinearIndependent (OAI.NumberTheory.Beal.Width.Res v.1)
      (fun (j : Fin N) (u_col : Fin (p_b + (k_x + 1))) =>
        OAI.NumberTheory.Beal.Width.Res.red v.1 (reverseUMatrix e_xd cd.R_c cd.M_c cd.U_c j u_col)))
    (d_rest : (∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)) → ℝ)
    {H_run : ℝ}
    {v_p : FinPlace K} {κ : ℝ} (L_mod : ScaledModel v_p κ)
    (arr_U : TwoBand.Calibration.Period.MarkerState K
      ((∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)) × LeafPath tree × Fin a.q))
    (rb_U : TwoBand.Calibration.Period.Original arr_U.R a.δ ta
      (fun ν p d => (ν, p, d)) (fun _ => a.S.M) H_run) :
    let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
    let Word_U := ∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)
    let U_row (u_col : Fin (p_b + (k_x + 1))) (α : Rest) (k_q : Fin a.q) (w : arr_U.X × rb_U.U) : 𝓞 K :=
      ∑ ν : Word_U, tensorMat (polFacU n_p p_sel M_fac) (insWord n_p p_sel u_col α) ν * rb_U.out w (ν, k_q)
    let A_U : Matrix (Fin N) (Fin (p_b + (k_x + 1))) (𝓞 K) := reverseUMatrix e_xd cd.R_c cd.M_c cd.U_c
    ∃ piv : Fin N → Fin (p_b + (k_x + 1)), Function.Injective piv ∧
      ∀ (α : Rest) (k_q : Fin a.q) (i : Fin N)
        (W : World L_mod.series) (z : W.Val (fun _ => arr_U.X × rb_U.U)),
          (∀ s : Fin N,
            (cd.w_res j₀ v i - h i) / (2 * (J_act : ℝ)) ≤
              (cd.w_res j₀ v s - h s) / (2 * (J_act : ℝ)) →
            W.At (up (d_rest α + H / 2 + (cd.w_res j₀ v s - h s) / (2 * (J_act : ℝ))))
              (fun i_w w => OAI.NumberTheory.Beal.Width.Res.red v.1
                (∑ u_col : Fin (p_b + (k_x + 1)),
                  (∑ j : Fin N, cd.v_res j₀ v s j * A_U j u_col) * U_row u_col α k_q (z i_w w)))) →
          (∀ l : Fin (p_b + (k_x + 1)), l < piv i →
            W.At (up (d_rest α + H / 2 + H / (2 * (J_act : ℝ))))
              (fun i_w w => U_row l α k_q (z i_w w))) →
          W.At (up (d_rest α + H / 2 + (cd.w_res j₀ v i - h i) / (2 * (J_act : ℝ))))
            (fun i_w w => OAI.NumberTheory.Beal.Width.Res.red v.1 (U_row (piv i) α k_q (z i_w w))) := by
  intro Rest Word_U U_row A_U
  let v0 : FinPlace K := v.1
  let F_v := OAI.NumberTheory.Beal.Width.Res v0
  let red := OAI.NumberTheory.Beal.Width.Res.red v0
  let M_U : ℕ := p_b + (k_x + 1)
  let V_F (i : Fin N) (u_col : Fin M_U) : F_v :=
    red (∑ j : Fin N, cd.v_res j₀ v i j * A_U j u_col)
  have hV_li : LinearIndependent F_v V_F := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcoeff (j : Fin N) : (∑ i : Fin N, c i * red (cd.v_res j₀ v i j)) = 0 := by
      refine Fintype.linearIndependent_iff.mp hA_li
        (fun j => ∑ i : Fin N, c i * red (cd.v_res j₀ v i j)) ?_ j
      funext u_col
      have h1 := congrFun hc u_col
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
      rw [← h1]
      have hswap : (∑ j : Fin N, (∑ i : Fin N, c i * red (cd.v_res j₀ v i j)) * red (A_U j u_col)) =
          ∑ i : Fin N, c i * (∑ j : Fin N, red (cd.v_res j₀ v i j) * red (A_U j u_col)) := by
        have hs1 : (∑ j : Fin N, (∑ i : Fin N, c i * red (cd.v_res j₀ v i j)) * red (A_U j u_col)) =
            ∑ j : Fin N, ∑ i : Fin N, (c i * red (cd.v_res j₀ v i j)) * red (A_U j u_col) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
        rw [hs1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (Finset.sum_congr rfl fun j _ => mul_assoc _ _ _).trans
          (Finset.mul_sum Finset.univ (fun j => red (cd.v_res j₀ v i j) * red (A_U j u_col)) (c i)).symm
      rw [hswap]
      refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_
      dsimp only [V_F]; rw [map_sum]; exact Finset.sum_congr rfl fun j _ => map_mul red _ _
    intro i
    induction hval : i.val using Nat.strong_induction_on generalizing i with
    | h n ih =>
      have h0 := hcoeff i
      have hterm (i' : Fin N) (hi' : i' ≠ i) : c i' * red (cd.v_res j₀ v i' i) = 0 := by
        rcases lt_or_gt_of_ne hi' with hlt | hgt
        · rw [ih i'.val (hval ▸ hlt) i' rfl, zero_mul]
        · rw [(cd.hv_res_tri j₀ v i').2 i hgt, mul_zero]
      rw [Finset.sum_eq_single i (fun i' _ hi' => hterm i' hi')
        (fun h => (h (Finset.mem_univ _)).elim)] at h0
      exact (mul_eq_zero.mp h0).resolve_right (cd.hv_res_tri j₀ v i).1
  let δ_res (i : Fin N) : ℝ := (cd.w_res j₀ v i - h i) / (2 * (J_act : ℝ))
  obtain ⟨piv, w_ec, hpiv_inj, hw_span, hw_piv⟩ := echelon_last_pivots V_F hV_li δ_res
  refine ⟨piv, hpiv_inj, fun α k_q i W z hres_s hprev => ?_⟩
  have hmem := hw_span i
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨coeff_s, hcoeff_s⟩ := hmem
  have hht_le : d_rest α + H / 2 + δ_res i ≤ d_rest α + H / 2 + H / (2 * (J_act : ℝ)) := by
    have h1 : cd.w_res j₀ v i - h i ≤ H := by linarith [hlo i, (cd.hw_res j₀ v i).2.1]
    have hJ_pos : (0 : ℝ) < (J_act : ℝ) := Nat.cast_pos.mpr hJ_act
    dsimp only [δ_res]; linarith [div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * (J_act : ℝ) by positivity)]
  have hsum_s : W.At (up (d_rest α + H / 2 + δ_res i))
      (fun i_w ω => ∑ s : {s : Fin N // δ_res i ≤ δ_res s}, coeff_s s *
        red (∑ u_col : Fin M_U, (∑ j : Fin N, cd.v_res j₀ v s.1 j * A_U j u_col) * U_row u_col α k_q (z i_w ω))) :=
    at_sum_lab L_mod Finset.univ
      (fun (s : {s : Fin N // δ_res i ≤ δ_res s}) i_w ω => coeff_s s *
        red (∑ u_col : Fin M_U, (∑ j : Fin N, cd.v_res j₀ v s.1 j * A_U j u_col) * U_row u_col α k_q (z i_w ω)))
      fun s _ => ((hres_s s.1 s.2).cool fun _ => by
        simpa using (show d_rest α + H / 2 + δ_res i ≤ d_rest α + H / 2 + δ_res s.1 by
          linarith [s.2])).map (fun _ x => coeff_s s * x)
  have hsum_l : W.At (up (d_rest α + H / 2 + δ_res i))
      (fun i_w ω => ∑ l : {l : Fin M_U // l < piv i}, (-w_ec i l.1) * red (U_row l.1 α k_q (z i_w ω))) :=
    at_sum_lab L_mod Finset.univ
      (fun (l : {l : Fin M_U // l < piv i}) i_w ω => (-w_ec i l.1) * red (U_row l.1 α k_q (z i_w ω)))
      fun l _ => ((hprev l.1 l.2).cool fun _ => by simpa using hht_le).map
        (fun _ x => (-w_ec i l.1) * red x)
  have hcomb : W.At (up (d_rest α + H / 2 + δ_res i))
      (fun i_w ω => (w_ec i (piv i))⁻¹ *
        ((∑ s : {s : Fin N // δ_res i ≤ δ_res s}, coeff_s s *
          red (∑ u_col : Fin M_U, (∑ j : Fin N, cd.v_res j₀ v s.1 j * A_U j u_col) * U_row u_col α k_q (z i_w ω))) +
        (∑ l : {l : Fin M_U // l < piv i}, (-w_ec i l.1) * red (U_row l.1 α k_q (z i_w ω))))) := by
    have hpair := at_sum_lab L_mod (Finset.univ : Finset (Fin 2))
      (fun idx i_w ω => match idx with
        | 0 => ∑ s : {s : Fin N // δ_res i ≤ δ_res s}, coeff_s s *
            red (∑ u_col : Fin M_U, (∑ j : Fin N, cd.v_res j₀ v s.1 j * A_U j u_col) * U_row u_col α k_q (z i_w ω))
        | 1 => ∑ l : {l : Fin M_U // l < piv i}, (-w_ec i l.1) * red (U_row l.1 α k_q (z i_w ω)))
      (fun idx _ => by fin_cases idx; exacts [hsum_s, hsum_l])
    have hpair' : W.At (up (d_rest α + H / 2 + δ_res i))
        (fun i_w ω =>
          (∑ s : {s : Fin N // δ_res i ≤ δ_res s}, coeff_s s *
            red (∑ u_col : Fin M_U, (∑ j : Fin N, cd.v_res j₀ v s.1 j * A_U j u_col) * U_row u_col α k_q (z i_w ω))) +
          (∑ l : {l : Fin M_U // l < piv i}, (-w_ec i l.1) * red (U_row l.1 α k_q (z i_w ω)))) :=
      hpair.congr (.of_forall fun i_w => funext fun ω => by simp [Fin.sum_univ_two])
    exact hpair'.map (fun _ x => (w_ec i (piv i))⁻¹ * x)
  refine hcomb.congr (.of_forall fun i_w => funext fun ω => ?_)
  have hfirst :
      (∑ s : {s : Fin N // δ_res i ≤ δ_res s}, coeff_s s *
        red (∑ u_col : Fin M_U, (∑ j : Fin N, cd.v_res j₀ v s.1 j * A_U j u_col) * U_row u_col α k_q (z i_w ω))) =
      ∑ u_col : Fin M_U, w_ec i u_col * red (U_row u_col α k_q (z i_w ω)) := by
    have hred (s : {s : Fin N // δ_res i ≤ δ_res s}) :
        red (∑ u_col : Fin M_U, (∑ j : Fin N, cd.v_res j₀ v s.1 j * A_U j u_col) * U_row u_col α k_q (z i_w ω)) =
        ∑ u_col : Fin M_U, V_F s.1 u_col * red (U_row u_col α k_q (z i_w ω)) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun u_col _ => map_mul red _ _
    have hs1 :
        (∑ s : {s : Fin N // δ_res i ≤ δ_res s}, coeff_s s *
          red (∑ u_col : Fin M_U, (∑ j : Fin N, cd.v_res j₀ v s.1 j * A_U j u_col) * U_row u_col α k_q (z i_w ω))) =
        ∑ s : {s : Fin N // δ_res i ≤ δ_res s}, ∑ u_col : Fin M_U,
          coeff_s s * (V_F s.1 u_col * red (U_row u_col α k_q (z i_w ω))) :=
      Finset.sum_congr rfl fun s _ => (congrArg (coeff_s s * ·) (hred s)).trans
        (Finset.mul_sum Finset.univ (fun u_col => V_F s.1 u_col * red (U_row u_col α k_q (z i_w ω))) (coeff_s s))
    rw [hs1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u_col _ => ?_
    have hwu : (∑ s : {s : Fin N // δ_res i ≤ δ_res s}, coeff_s s * V_F s.1 u_col) = w_ec i u_col := by
      have h1 := congrFun hcoeff_s u_col
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1
    rw [← hwu]
    exact (Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm).trans
      (Finset.sum_mul Finset.univ (fun s : {s : Fin N // δ_res i ≤ δ_res s} => coeff_s s * V_F s.1 u_col)
        (red (U_row u_col α k_q (z i_w ω)))).symm
  rw [hfirst]
  have hsplit :
      (∑ u_col : Fin M_U, w_ec i u_col * red (U_row u_col α k_q (z i_w ω))) =
      w_ec i (piv i) * red (U_row (piv i) α k_q (z i_w ω)) +
      ∑ l : {l : Fin M_U // l < piv i}, w_ec i l.1 * red (U_row l.1 α k_q (z i_w ω)) := by
    have hle_sum :
        (∑ u_col : Fin M_U, w_ec i u_col * red (U_row u_col α k_q (z i_w ω))) =
        ∑ u_col ∈ Finset.univ.filter (fun l : Fin M_U => l ≤ piv i),
          w_ec i u_col * red (U_row u_col α k_q (z i_w ω)) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun u_col _ hnot => ?_
      have hgt : piv i < u_col := not_le.mp (fun hle => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
      rw [(hw_piv i).2 u_col hgt, zero_mul]
    rw [hle_sum]
    have herase :
        Finset.univ.filter (fun l : Fin M_U => l ≤ piv i) =
        insert (piv i) (Finset.univ.filter (fun l : Fin M_U => l < piv i)) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt]
    rw [herase, Finset.sum_insert (by simp)]
    congr 1
    exact Finset.sum_subtype (Finset.univ.filter fun l : Fin M_U => l < piv i)
      (p := fun l : Fin M_U => l < piv i) (fun l => by simp)
      (fun l => w_ec i l * red (U_row l α k_q (z i_w ω)))
  rw [hsplit]
  have hcancel :
      (∑ l : {l : Fin M_U // l < piv i}, w_ec i l.1 * red (U_row l.1 α k_q (z i_w ω))) +
      (∑ l : {l : Fin M_U // l < piv i}, (-w_ec i l.1) * red (U_row l.1 α k_q (z i_w ω))) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun l _ => by ring
  rw [add_assoc, hcancel, add_zero, ← mul_assoc, inv_mul_cancel₀ (hw_piv i).1, one_mul]

/-- **Opaque-parameter helper (`bef_jet_supply_of_echelon`)**: unpacks `SweepCost.before`
on an opaque `arr_U`/`rb_U`/`T` to feed `echelon_U_jet_supply` for `lem_C5_sweep_positive`. -/
theorem bef_jet_supply_of_echelon [Profiles] [IsGalois ℚ K]
    {ι_s : Type*} [Fintype ι_s] {k L D : ℕ} {tree : GateTree} {η : ℝ} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (p_sel : Fin L) {N k_x p_b J_act : ℕ}
    (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter) (e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (h : Fin N → ℝ) (H : ℝ)
    (cd : Fin J_act → CandMatchData slots 𝒜_D ord_D e_xd h H)
    (d_rest : (∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)) → ℝ)
    {H_run : ℝ} {v_p : FinPlace K} {κ : ℝ} (L_mod : ScaledModel v_p κ)
    (b : Budget v_p.resPrime)
    (T : Jets.Frame L_mod.series (TwoBand.Jets.fontainePrism v_p.resPrime K) b)
    (D_max : Fin J_act → ι_s → Fin (b.shifts + 1) → Band)
    (arr_U : TwoBand.Calibration.Period.MarkerState K
      ((∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)) × LeafPath tree × Fin a.q))
    (rb_U : TwoBand.Calibration.Period.Original arr_U.R a.δ ta
      (fun ν p d => (ν, p, d)) (fun _ => a.S.M) H_run)
    (R_base R_other : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E))
    (sweepOrder_U : (∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)) ≃
      Fin (Fintype.card (∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p))))
    (hord_prod_U : ∀ ν₁ ν₂, (∀ p, ν₁ p ≤ ν₂ p) → sweepOrder_U ν₁ ≤ sweepOrder_U ν₂)
    (c : Fin J_act) (u : ι_s) (lay_idx : Fin tree.numLeaves) (i : Fin N)
    (piv_i : Fin (p_b + (k_x + 1)))
    (hpiv_has :
      let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
      let Word_U := ∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)
      let U_row (u_col : Fin (p_b + (k_x + 1))) (α : Rest) (k_q : Fin a.q) (w : arr_U.X × rb_U.U) : 𝓞 K :=
        ∑ ν : Word_U, tensorMat (polFacU n_p p_sel M_fac) (insWord n_p p_sel u_col α) ν * rb_U.out w (ν, k_q)
      let A_U : Matrix (Fin N) (Fin (p_b + (k_x + 1))) (𝓞 K) :=
        reverseUMatrix e_xd (cd c).R_c (cd c).M_c (cd c).U_c
      ∀ (α : Rest) (k_q : Fin a.q) (m_sh : Fin (b.shifts + 1)) (D_sub : Band),
        D_sub ≤ D_max c u m_sh →
        D_sub.hi * (d_rest α + H / 2 + ((cd c).w_jet u lay_idx i - h i) / (2 * (J_act : ℝ))) ≤ b.energy →
        ∀ (W : World L_mod.series) (z : W.Val (fun _ => arr_U.X × rb_U.U)),
          W.Assigns (fun _ => arr_U.A.prod rb_U.E) z →
          (∀ s : Fin N,
            ((cd c).w_jet u lay_idx i - h i) / (2 * (J_act : ℝ)) ≤
              ((cd c).w_jet u lay_idx s - h s) / (2 * (J_act : ℝ)) →
            W.Has (T.jet I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1)
              (Strip.rect b (D_max c u m_sh)
                (d_rest α + H / 2 + ((cd c).w_jet u lay_idx s - h s) / (2 * (J_act : ℝ))))).raw
              (T.push W (fun i_w w => ∑ u_col : Fin (p_b + (k_x + 1)),
                (∑ j : Fin N, (cd c).v_int u lay_idx s j * A_U j u_col) * U_row u_col α k_q (z i_w w)))) →
          (∀ l : Fin (p_b + (k_x + 1)), l < piv_i →
            W.At (up (d_rest α + H / 2 + H / (2 * (J_act : ℝ))))
              (fun i_w w => U_row l α k_q (z i_w w))) →
          W.Has (T.jet I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1)
            (Strip.rect b D_sub (d_rest α + H / 2 + ((cd c).w_jet u lay_idx i - h i) / (2 * (J_act : ℝ))))).raw
            (T.push W (fun i_w w => U_row piv_i α k_q (z i_w w))))
    (ν : ∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p))
    (hpiv_ν : piv_i = polSelOf n_p p_sel ν)
    (k_q : Fin a.q) (m_sh : Fin (b.shifts + 1)) (D_sub : Band)
    (hD_le : D_sub ≤ D_max c u m_sh)
    (hD_en : D_sub.hi * (d_rest (polRestOf n_p p_sel ν) + H / 2 +
      ((cd c).w_jet u lay_idx i - h i) / (2 * (J_act : ℝ))) ≤ b.energy)
    (W : World L_mod.series) (z : W.Val (fun _ => arr_U.X × rb_U.U)) :
    let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
    let Word_U := ∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)
    let d_mid_U (ν' : Word_U) : ℝ := d_rest (polRestOf n_p p_sel ν') + H / 2
    let d_top_U (ν' : Word_U) : ℝ := d_rest (polRestOf n_p p_sel ν') + H / 2 + H / (2 * (J_act : ℝ))
    let U_row (u_col : Fin (p_b + (k_x + 1))) (α : Rest) (k_q : Fin a.q) (w : arr_U.X × rb_U.U) : 𝓞 K :=
      ∑ ν' : Word_U, tensorMat (polFacU n_p p_sel M_fac) (insWord n_p p_sel u_col α) ν' * rb_U.out w (ν', k_q)
    let A_U (c' : Fin J_act) : Matrix (Fin N) (Fin (p_b + (k_x + 1))) (𝓞 K) :=
      reverseUMatrix e_xd (cd c').R_c (cd c').M_c (cd c').U_c
    let 𝒥_all_jet : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
      Finset.univ.sup fun c' : Fin J_act =>
      Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q' : Fin a.q =>
      Finset.univ.sup fun u' : ι_s => Finset.univ.sup fun lay_idx' : Fin tree.numLeaves =>
      Finset.univ.sup fun m_sh' : Fin (b.shifts + 1) => Finset.univ.sup fun i' : Fin N =>
        jetRead T I (m_sh'.val, emb v_p (slots u').g⁻¹) (lay_idx'.val + 1)
          (D_max c' u' m_sh') (d_rest α + H / 2 + ((cd c').w_jet u' lay_idx' i' - h i') / (2 * (J_act : ℝ)))
          (fun w => ∑ u_col : Fin (p_b + (k_x + 1)),
            (∑ j : Fin N, (cd c').v_int u' lay_idx' i' j * A_U c' j u_col) * U_row u_col α k_q' w)
    let Idx := Lex (Fin (Fintype.card Word_U) × Fin a.q)
    let bef := SweepCost.before ((𝒥_all_jet ⊔ R_other) ⊔ R_base)
      (fun x : Idx => fun w : arr_U.X × rb_U.U =>
        ∑ ν' : Word_U, tensorMat (polFacU n_p p_sel M_fac) (sweepOrder_U.symm (ofLex x).1) ν' * rb_U.out w (ν', (ofLex x).2))
      (fun x : Idx => d_mid_U (sweepOrder_U.symm (ofLex x).1))
      (fun x : Idx => d_top_U (sweepOrder_U.symm (ofLex x).1))
      (toLex (sweepOrder_U ν, k_q))
    W.Sees bef z →
    W.Has (T.jet I (m_sh.val, emb v_p (slots u).g⁻¹) (lay_idx.val + 1)
      (Strip.rect b D_sub (d_rest (polRestOf n_p p_sel ν) + H / 2 +
        ((cd c).w_jet u lay_idx i - h i) / (2 * (J_act : ℝ))))).raw
      (T.push W (fun i_w w => ∑ ν' : Word_U, tensorMat (polFacU n_p p_sel M_fac) ν ν' * rb_U.out (z i_w w) (ν', k_q))) := by
  intro Rest Word_U d_mid_U d_top_U U_row A_U 𝒥_all_jet Idx bef hz_bef
  let α := polRestOf n_p p_sel ν
  have hν_eq : ν = insWord n_p p_sel piv_i α := by
    funext p; by_cases hp : p = p_sel
    · subst hp; dsimp only [insWord]; rw [dite_eq_left rfl, hpiv_ν]; dsimp only [polSelOf]; rw [Equiv.symm_apply_apply]
    · dsimp only [insWord]; rw [dite_eq_right hp]; dsimp only [α, polRestOf]; rw [Equiv.symm_apply_apply]
  have hz_ass := hz_bef.assigns
  have hjet_all_see : W.Sees 𝒥_all_jet z :=
    ((World.sees_sup.mp ((World.sees_sup.mp ((World.sees_sup.mp hz_bef).1)).1)).1 |> World.sees_sup.mp).1
  have hprev_see := (World.sees_sup.mp hz_bef).2
  have hres := hpiv_has α k_q m_sh D_sub hD_le hD_en W z hz_ass
    (fun s _ => by
      rw [World.sees_finset_sup] at hjet_all_see
      have h1 := hjet_all_see.2 c (Finset.mem_univ _)
      rw [World.sees_finset_sup] at h1; have h2 := h1.2 α (Finset.mem_univ _)
      rw [World.sees_finset_sup] at h2; have h3 := h2.2 k_q (Finset.mem_univ _)
      rw [World.sees_finset_sup] at h3; have h4 := h3.2 u (Finset.mem_univ _)
      rw [World.sees_finset_sup] at h4; have h5 := h4.2 lay_idx (Finset.mem_univ _)
      rw [World.sees_finset_sup] at h5; have h6 := h5.2 m_sh (Finset.mem_univ _)
      rw [World.sees_finset_sup] at h6
      have hf_s : (arr_U.A.prod rb_U.E).Typed I
          (fun w => ∑ u_col : Fin (p_b + (k_x + 1)),
            (∑ j : Fin N, (cd c).v_int u lay_idx s j * A_U c j u_col) * U_row u_col α k_q w) :=
        rb_U.typed.post (fun y => ∑ u_col : Fin (p_b + (k_x + 1)),
          (∑ j : Fin N, (cd c).v_int u lay_idx s j * A_U c j u_col) *
            (∑ ν' : Word_U, tensorMat (polFacU n_p p_sel M_fac) (insWord n_p p_sel u_col α) ν' * y (ν', k_q)))
      exact ((sees_jetRead T I _ _ _ _ hf_s).mp (h6.2 s (Finset.mem_univ _))).2)
    (fun l hl => by
      have hord_lt : sweepOrder_U (insWord n_p p_sel l α) < sweepOrder_U ν := by
        rw [hν_eq]
        refine lt_of_le_of_ne (hord_prod_U _ _ fun p => ?_) ?_
        · by_cases hp : p = p_sel
          · subst hp; dsimp only [insWord]; rw [dite_eq_left rfl, dite_eq_left rfl]; exact Fin.mk_le_mk.mpr hl.le
          · dsimp only [insWord]; rw [dite_eq_right hp, dite_eq_right hp]
        · intro heq
          have hfun := congrFun (sweepOrder_U.injective heq) p_sel
          dsimp only [insWord] at hfun; rw [dite_eq_left rfl, dite_eq_left rfl] at hfun
          exact (ne_of_lt hl) ((Equiv.symm_apply_eq _).mp hfun |>.trans (Equiv.apply_symm_apply _ _))
      have hlex_lt : toLex (sweepOrder_U (insWord n_p p_sel l α), k_q) < toLex (sweepOrder_U ν, k_q) :=
        Prod.Lex.lt_iff.mpr (Or.inl hord_lt)
      rw [World.sees_finset_sup] at hprev_see
      have htap := hprev_see.2 (toLex (sweepOrder_U (insWord n_p p_sel l α), k_q))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlex_lt⟩)
      have htop_eq : d_top_U (sweepOrder_U.symm (sweepOrder_U (insWord n_p p_sel l α))) =
          d_rest α + H / 2 + H / (2 * (J_act : ℝ)) := by
        rw [Equiv.symm_apply_apply]; dsimp only [d_top_U]; rw [polRestOf_insWord]
      have hat_l := (World.sees_tap.mp htap).2
      dsimp only [ofLex_toLex] at hat_l
      rw [htop_eq] at hat_l
      exact hat_l.congr (.of_forall fun i_w => funext fun ω => by
        dsimp only [U_row]; rw [Equiv.symm_apply_apply]))
  exact hres.congr (.of_forall fun i_w => funext fun ω => congrArg (T.global i_w) (by
    dsimp only [U_row]; rw [← hν_eq]))

/-- **Opaque-parameter helper (`bef_res_supply_of_echelon`)**: unpacks `SweepCost.before`
on an opaque `arr_U`/`rb_U` to feed `echelon_U_res_supply` for `lem_C5_sweep_positive`. -/
theorem bef_res_supply_of_echelon [Profiles] [IsGalois ℚ K]
    {ι_s : Type*} [Fintype ι_s] {k L D : ℕ} {tree : GateTree} {η : ℝ} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (p_sel : Fin L) {N k_x p_b J_act : ℕ}
    (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter) (e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (h : Fin N → ℝ) (H : ℝ)
    (cd : Fin J_act → CandMatchData slots 𝒜_D ord_D e_xd h H)
    (d_rest : (∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)) → ℝ)
    {H_run : ℝ} {v_p : FinPlace K} {κ : ℝ} (L_mod : ScaledModel v_p κ)
    (arr_U : TwoBand.Calibration.Period.MarkerState K
      ((∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)) × LeafPath tree × Fin a.q))
    (rb_U : TwoBand.Calibration.Period.Original arr_U.R a.δ ta
      (fun ν p d => (ν, p, d)) (fun _ => a.S.M) H_run)
    (R_base R_other : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E))
    (sweepOrder_U : (∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)) ≃
      Fin (Fintype.card (∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p))))
    (hord_prod_U : ∀ ν₁ ν₂, (∀ p, ν₁ p ≤ ν₂ p) → sweepOrder_U ν₁ ≤ sweepOrder_U ν₂)
    (c : Fin J_act) (j₀ : Fin N) (v : {v : FinPlace K // v ∈ pPlaces K ((cd c).Q_pr j₀).val}) (i : Fin N)
    (piv_i : Fin (p_b + (k_x + 1)))
    (hpiv_at :
      let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
      let Word_U := ∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)
      let U_row (u_col : Fin (p_b + (k_x + 1))) (α : Rest) (k_q : Fin a.q) (w : arr_U.X × rb_U.U) : 𝓞 K :=
        ∑ ν : Word_U, tensorMat (polFacU n_p p_sel M_fac) (insWord n_p p_sel u_col α) ν * rb_U.out w (ν, k_q)
      let A_U : Matrix (Fin N) (Fin (p_b + (k_x + 1))) (𝓞 K) :=
        reverseUMatrix e_xd (cd c).R_c (cd c).M_c (cd c).U_c
      ∀ (α : Rest) (k_q : Fin a.q) (W : World L_mod.series) (z : W.Val (fun _ => arr_U.X × rb_U.U)),
        (∀ s : Fin N,
          ((cd c).w_res j₀ v i - h i) / (2 * (J_act : ℝ)) ≤
            ((cd c).w_res j₀ v s - h s) / (2 * (J_act : ℝ)) →
          W.At (up (d_rest α + H / 2 + ((cd c).w_res j₀ v s - h s) / (2 * (J_act : ℝ))))
            (fun i_w w => OAI.NumberTheory.Beal.Width.Res.red v.1
              (∑ u_col : Fin (p_b + (k_x + 1)),
                (∑ j : Fin N, (cd c).v_res j₀ v s j * A_U j u_col) * U_row u_col α k_q (z i_w w)))) →
        (∀ l : Fin (p_b + (k_x + 1)), l < piv_i →
          W.At (up (d_rest α + H / 2 + H / (2 * (J_act : ℝ))))
            (fun i_w w => U_row l α k_q (z i_w w))) →
        W.At (up (d_rest α + H / 2 + ((cd c).w_res j₀ v i - h i) / (2 * (J_act : ℝ))))
          (fun i_w w => OAI.NumberTheory.Beal.Width.Res.red v.1 (U_row piv_i α k_q (z i_w w))))
    (ν : ∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p))
    (hpiv_ν : piv_i = polSelOf n_p p_sel ν) (k_q : Fin a.q) :
    let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
    let Word_U := ∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)
    let d_mid_U (ν' : Word_U) : ℝ := d_rest (polRestOf n_p p_sel ν') + H / 2
    let d_top_U (ν' : Word_U) : ℝ := d_rest (polRestOf n_p p_sel ν') + H / 2 + H / (2 * (J_act : ℝ))
    let U_row (u_col : Fin (p_b + (k_x + 1))) (α : Rest) (k_q : Fin a.q) (w : arr_U.X × rb_U.U) : 𝓞 K :=
      ∑ ν' : Word_U, tensorMat (polFacU n_p p_sel M_fac) (insWord n_p p_sel u_col α) ν' * rb_U.out w (ν', k_q)
    let A_U (c' : Fin J_act) : Matrix (Fin N) (Fin (p_b + (k_x + 1))) (𝓞 K) :=
      reverseUMatrix e_xd (cd c').R_c (cd c').M_c (cd c').U_c
    let 𝒥_all_res : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
      Finset.univ.sup fun c' : Fin J_act =>
      Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q' : Fin a.q =>
      Finset.univ.sup fun j₀' : Fin N =>
      Finset.univ.sup fun v' : {v : FinPlace K // v ∈ pPlaces K ((cd c').Q_pr j₀').val} =>
      Finset.univ.sup fun i' : Fin N =>
        Read.tap (up (d_rest α + H / 2 + ((cd c').w_res j₀' v' i' - h i') / (2 * (J_act : ℝ))))
          (L := L_mod.series) (A := fun _ => arr_U.A.prod rb_U.E)
          (fun _ w => OAI.NumberTheory.Beal.Width.Res.red v'.1
            (∑ u_col : Fin (p_b + (k_x + 1)),
              (∑ j : Fin N, (cd c').v_res j₀' v' i' j * A_U c' j u_col) * U_row u_col α k_q' w))
    let Idx := Lex (Fin (Fintype.card Word_U) × Fin a.q)
    let bef := SweepCost.before ((R_other ⊔ 𝒥_all_res) ⊔ R_base)
      (fun x : Idx => fun w : arr_U.X × rb_U.U =>
        ∑ ν' : Word_U, tensorMat (polFacU n_p p_sel M_fac) (sweepOrder_U.symm (ofLex x).1) ν' * rb_U.out w (ν', (ofLex x).2))
      (fun x : Idx => d_mid_U (sweepOrder_U.symm (ofLex x).1))
      (fun x : Idx => d_top_U (sweepOrder_U.symm (ofLex x).1))
      (toLex (sweepOrder_U ν, k_q))
    Read.tap (up (d_rest (polRestOf n_p p_sel ν) + H / 2 + ((cd c).w_res j₀ v i - h i) / (2 * (J_act : ℝ))))
      (L := L_mod.series) (A := fun _ => arr_U.A.prod rb_U.E)
      (fun _ w => OAI.NumberTheory.Beal.Width.Res.red v.1
        (∑ ν' : Word_U, tensorMat (polFacU n_p p_sel M_fac) ν ν' * rb_U.out w (ν', k_q))) ≤ bef := by
  intro Rest Word_U d_mid_U d_top_U U_row A_U 𝒥_all_res Idx bef
  refine Read.le_iff.mpr fun W z hz_bef => World.sees_tap.mpr ⟨hz_bef.assigns, ?_⟩
  let α := polRestOf n_p p_sel ν
  have hν_eq : ν = insWord n_p p_sel piv_i α := by
    funext p; by_cases hp : p = p_sel
    · subst hp; dsimp only [insWord]; rw [dite_eq_left rfl, hpiv_ν]; dsimp only [polSelOf]; rw [Equiv.symm_apply_apply]
    · dsimp only [insWord]; rw [dite_eq_right hp]; dsimp only [α, polRestOf]; rw [Equiv.symm_apply_apply]
  have hres_all_see : W.Sees 𝒥_all_res z :=
    ((World.sees_sup.mp ((World.sees_sup.mp ((World.sees_sup.mp hz_bef).1)).1)).1 |> World.sees_sup.mp).2
  have hprev_see := (World.sees_sup.mp hz_bef).2
  have hat := hpiv_at α k_q W z
    (fun s _ => by
      rw [World.sees_finset_sup] at hres_all_see
      have h1 := hres_all_see.2 c (Finset.mem_univ _)
      rw [World.sees_finset_sup] at h1; have h2 := h1.2 α (Finset.mem_univ _)
      rw [World.sees_finset_sup] at h2; have h3 := h2.2 k_q (Finset.mem_univ _)
      rw [World.sees_finset_sup] at h3; have h4 := h3.2 j₀ (Finset.mem_univ _)
      rw [World.sees_finset_sup] at h4; have h5 := h4.2 v (Finset.mem_univ _)
      rw [World.sees_finset_sup] at h5
      exact (World.sees_tap.mp (h5.2 s (Finset.mem_univ _))).2)
    (fun l hl => by
      have hord_lt : sweepOrder_U (insWord n_p p_sel l α) < sweepOrder_U ν := by
        rw [hν_eq]
        refine lt_of_le_of_ne (hord_prod_U _ _ fun p => ?_) ?_
        · by_cases hp : p = p_sel
          · subst hp; dsimp only [insWord]; rw [dite_eq_left rfl, dite_eq_left rfl]; exact Fin.mk_le_mk.mpr hl.le
          · dsimp only [insWord]; rw [dite_eq_right hp, dite_eq_right hp]
        · intro heq
          have hfun := congrFun (sweepOrder_U.injective heq) p_sel
          dsimp only [insWord] at hfun; rw [dite_eq_left rfl, dite_eq_left rfl] at hfun
          exact (ne_of_lt hl) ((Equiv.symm_apply_eq _).mp hfun |>.trans (Equiv.apply_symm_apply _ _))
      have hlex_lt : toLex (sweepOrder_U (insWord n_p p_sel l α), k_q) < toLex (sweepOrder_U ν, k_q) :=
        Prod.Lex.lt_iff.mpr (Or.inl hord_lt)
      rw [World.sees_finset_sup] at hprev_see
      have htap := hprev_see.2 (toLex (sweepOrder_U (insWord n_p p_sel l α), k_q))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlex_lt⟩)
      have htop_eq : d_top_U (sweepOrder_U.symm (sweepOrder_U (insWord n_p p_sel l α))) =
          d_rest α + H / 2 + H / (2 * (J_act : ℝ)) := by
        rw [Equiv.symm_apply_apply]; dsimp only [d_top_U]; rw [polRestOf_insWord]
      have hat_l := (World.sees_tap.mp htap).2
      dsimp only [ofLex_toLex] at hat_l
      rw [htop_eq] at hat_l
      exact hat_l.congr (.of_forall fun i_w => funext fun ω => by
        dsimp only [U_row]; rw [Equiv.symm_apply_apply]))
  exact hat.congr (.of_forall fun i_w => funext fun ω => congrArg (OAI.NumberTheory.Beal.Width.Res.red v.1) (by
    dsimp only [U_row]; rw [← hν_eq]))

/-- **Pure algebraic helper (`polarize_two_flags_jet_sum_eq`)**: evaluates the total jet credit
across all `u_col : Fin M_U`, candidates `c : Fin J_act`, slots `u : ι_s`, layers `lay_idx`, and
rows `i : Fin N` in terms of `factorPivotCount`! -/
lemma polarize_two_flags_jet_sum_eq
    {ι_s : Type*} [Fintype ι_s] {k N M_U J_act : ℕ} {tree : GateTree}
    (slots : ι_s → MarkingSlot K tree k)
    (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter)
    (h : Fin N → ℝ) (H : ℝ)
    (M_c : Fin J_act → Matrix (Fin N) (Fin N) (𝓞 K))
    (w_jet : Fin J_act → ι_s → Fin tree.numLeaves → Fin N → ℝ)
    (piv_jet : Fin J_act → ι_s → Fin tree.numLeaves → Fin N → Fin M_U)
    (hgain_jet : ∀ (c : Fin J_act) (u : ι_s) (lay_idx : Fin tree.numLeaves),
      ∑ i : Fin N, (w_jet c u lay_idx i - h i) / 2 =
        (∑ j : Fin N,
          (lastPivot (factorPivotSpace (slots u) 𝒜_D ord_D true (lay_idx.val + 1) (M_c c)) j : ℝ) *
            (H - h j)) / 2) :
    (∑ u_col : Fin M_U, ∑ c : Fin J_act, ∑ u : ι_s, ∑ lay_idx : Fin tree.numLeaves, ∑ i : Fin N,
      if Nonempty {l : Fin N // letterMarkedAt (slots u) 𝒜_D (lay_idx.val + 1) (ord_D l)} ∧
          piv_jet c u lay_idx i = u_col then
        ((w_jet c u lay_idx i - h i) / (2 * (J_act : ℝ))) * (slots u).band.len
      else 0) =
    (1 / (2 * (J_act : ℝ))) * ∑ c : Fin J_act, ∑ j : Fin N, (H - h j) *
      factorPivotCount slots 𝒜_D ord_D true (M_c c) j := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hreord :
      (∑ u_col : Fin M_U, ∑ u : ι_s, ∑ lay_idx : Fin tree.numLeaves, ∑ i : Fin N,
        if Nonempty {l : Fin N // letterMarkedAt (slots u) 𝒜_D (lay_idx.val + 1) (ord_D l)} ∧
            piv_jet c u lay_idx i = u_col then
          ((w_jet c u lay_idx i - h i) / (2 * (J_act : ℝ))) * (slots u).band.len
        else 0) =
      ∑ u : ι_s, ∑ lay_idx : Fin tree.numLeaves, ∑ i : Fin N, ∑ u_col : Fin M_U,
        if Nonempty {l : Fin N // letterMarkedAt (slots u) 𝒜_D (lay_idx.val + 1) (ord_D l)} ∧
            piv_jet c u lay_idx i = u_col then
          ((w_jet c u lay_idx i - h i) / (2 * (J_act : ℝ))) * (slots u).band.len
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lay_idx _ => Finset.sum_comm
  rw [hreord]
  have hinner (u : ι_s) (lay_idx : Fin tree.numLeaves) :
      (∑ i : Fin N, ∑ u_col : Fin M_U,
        if Nonempty {l : Fin N // letterMarkedAt (slots u) 𝒜_D (lay_idx.val + 1) (ord_D l)} ∧
            piv_jet c u lay_idx i = u_col then
          ((w_jet c u lay_idx i - h i) / (2 * (J_act : ℝ))) * (slots u).band.len
        else 0) =
      ∑ j : Fin N, (1 / (2 * (J_act : ℝ))) * (H - h j) *
        ((slots u).band.len * (lastPivot (factorPivotSpace (slots u) 𝒜_D ord_D true (lay_idx.val + 1) (M_c c)) j : ℝ)) := by
    by_cases hne : Nonempty {l : Fin N // letterMarkedAt (slots u) 𝒜_D (lay_idx.val + 1) (ord_D l)}
    · have hsum_u (i : Fin N) :
          (∑ u_col : Fin M_U,
            if Nonempty {l : Fin N // letterMarkedAt (slots u) 𝒜_D (lay_idx.val + 1) (ord_D l)} ∧
                piv_jet c u lay_idx i = u_col then
              ((w_jet c u lay_idx i - h i) / (2 * (J_act : ℝ))) * (slots u).band.len
            else 0) =
          ((w_jet c u lay_idx i - h i) / 2) * ((slots u).band.len / (J_act : ℝ)) := by
        rw [Finset.sum_eq_single (piv_jet c u lay_idx i)]
        · simp only [hne, true_and, ↓reduceIte]; ring
        · intro u_col _ hneq; rw [ite_eq_right (fun h => hneq h.2.symm)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hsum_u, ← Finset.sum_mul, hgain_jet c u lay_idx, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    · have hzero_lhs :
          (∑ i : Fin N, ∑ u_col : Fin M_U,
            if Nonempty {l : Fin N // letterMarkedAt (slots u) 𝒜_D (lay_idx.val + 1) (ord_D l)} ∧
                piv_jet c u lay_idx i = u_col then
              ((w_jet c u lay_idx i - h i) / (2 * (J_act : ℝ))) * (slots u).band.len
            else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => hne h.1)
      have hbot : factorPivotSpace (slots u) 𝒜_D ord_D true (lay_idx.val + 1) (M_c c) = ⊥ := by
        unfold factorPivotSpace markedSubspace
        rw [ite_eq_left rfl, Submodule.span_eq_bot.mpr (by rintro _ ⟨l, hl, rfl⟩; exact (hne ⟨⟨l, hl⟩⟩).elim),
          Submodule.map_bot]
      rw [hzero_lhs, hbot]; symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have hlp : lastPivot (⊥ : Submodule K (Fin N → K)) j = 0 := by
        rw [lastPivot, bot_inf_eq, bot_inf_eq, Nat.sub_self]
      rw [hlp, Nat.cast_zero, mul_zero, mul_zero]
  simp_rw [hinner]
  have hswap1 :
      (∑ u : ι_s, ∑ lay_idx : Fin tree.numLeaves, ∑ j : Fin N,
        (1 / (2 * (J_act : ℝ))) * (H - h j) *
          ((slots u).band.len * (lastPivot (factorPivotSpace (slots u) 𝒜_D ord_D true (lay_idx.val + 1) (M_c c)) j : ℝ))) =
      ∑ j : Fin N, ∑ u : ι_s, ∑ lay_idx : Fin tree.numLeaves,
        (1 / (2 * (J_act : ℝ))) * (H - h j) *
          ((slots u).band.len * (lastPivot (factorPivotSpace (slots u) 𝒜_D ord_D true (lay_idx.val + 1) (M_c c)) j : ℝ)) := by
    have h1 (u : ι_s) :
        (∑ lay_idx : Fin tree.numLeaves, ∑ j : Fin N,
          (1 / (2 * (J_act : ℝ))) * (H - h j) *
            ((slots u).band.len * (lastPivot (factorPivotSpace (slots u) 𝒜_D ord_D true (lay_idx.val + 1) (M_c c)) j : ℝ))) =
        ∑ j : Fin N, ∑ lay_idx : Fin tree.numLeaves,
          (1 / (2 * (J_act : ℝ))) * (H - h j) *
            ((slots u).band.len * (lastPivot (factorPivotSpace (slots u) 𝒜_D ord_D true (lay_idx.val + 1) (M_c c)) j : ℝ)) :=
      Finset.sum_comm
    simp_rw [h1]; exact Finset.sum_comm
  rw [hswap1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold factorPivotCount
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hicc :
      (∑ a ∈ Finset.Icc 1 tree.numLeaves,
        (lastPivot (factorPivotSpace (slots u) 𝒜_D ord_D true a (M_c c)) j : ℝ)) =
      ∑ lay_idx : Fin tree.numLeaves,
        (lastPivot (factorPivotSpace (slots u) 𝒜_D ord_D true (lay_idx.val + 1) (M_c c)) j : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun b =>
      (lastPivot (factorPivotSpace (slots u) 𝒜_D ord_D true (b + 1) (M_c c)) j : ℝ))]
    refine Finset.sum_nbij (fun a => a - 1)
      (fun a ha => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ha; omega))
      (fun a₁ ha₁ a₂ ha₂ h => by
        have := Finset.mem_Icc.mp ha₁; have := Finset.mem_Icc.mp ha₂; dsimp only at h; omega)
      (fun b hb => ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hb; omega⟩, by simp⟩)
      (fun a ha => by have := Finset.mem_Icc.mp ha; rw [Nat.sub_add_cancel (by omega)])
  rw [hicc, Finset.mul_sum, Finset.mul_sum]

lemma lab_avg_cancel {M : Type*} [AddCommGroup M] [Module ℝ M]
    {J : ℝ} (hJ : J ≠ 0) (cf cr cm cb : M) :
    J⁻¹ • ((1 / 2 : ℝ) • (cf + cr) - cm) =
      (1 / (2 * J)) • (cf - cb) + (1 / (2 * J)) • (cr - cb) - J⁻¹ • (cm - cb) := by
  have h1 : J⁻¹ * (1 / 2 : ℝ) = 1 / (2 * J) := by ring
  have h2 : (1 / (2 * J)) + (1 / (2 * J)) = J⁻¹ := by field_simp [hJ]; ring
  rw [smul_sub, smul_add, smul_add, smul_smul, smul_smul, h1, smul_sub, smul_sub, smul_sub]
  have hcb : (1 / (2 * J)) • cb + (1 / (2 * J)) • cb = J⁻¹ • cb := by rw [← add_smul, h2]
  calc (1 / (2 * J)) • cf + (1 / (2 * J)) • cr - J⁻¹ • cm
      = (1 / (2 * J)) • cf + (1 / (2 * J)) • cr - J⁻¹ • cm -
          ((1 / (2 * J)) • cb + (1 / (2 * J)) • cb - J⁻¹ • cb) := by rw [hcb, sub_self, sub_zero]
    _ = (1 / (2 * J)) • cf - (1 / (2 * J)) • cb + ((1 / (2 * J)) • cr - (1 / (2 * J)) • cb) -
          (J⁻¹ • cm - J⁻¹ • cb) := by abel

lemma lab_rearr {M : Type*} [AddCommGroup M] [PartialOrder M] [IsOrderedAddMonoid M]
    {a b c d e f : M} (h : a - b ≤ d + e - c + f) : a + c ≤ b + d + e + f := by
  have h1 := add_le_add_right (add_le_add_right h b) c
  refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
  · abel
  · abel

lemma lab_sweep_comb {α : Type*} [SemilatticeSup α] {M : Type*} [AddCommGroup M]
    [PartialOrder M] [IsOrderedAddMonoid M]
    (cost : α → M) (J R_mid R_top : α) (C c_bg : M)
    (htop : J ⊔ R_top = R_top)
    (hsweep : cost (J ⊔ R_top) ≤ cost (J ⊔ R_mid) + C) :
    (cost R_top - c_bg) - (cost R_mid - c_bg) ≤ (cost (R_mid ⊔ J) - cost R_mid) + C := by
  rw [htop, sup_comm J R_mid] at hsweep
  rw [sub_sub_sub_cancel_right]
  have h1 := sub_le_sub_right hsweep (cost R_mid)
  simpa only [add_sub_right_comm] using h1


end TwoFlagPolarization

end TwoBand.Calibration.TheoremC
