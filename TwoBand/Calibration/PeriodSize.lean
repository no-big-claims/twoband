import TwoBand.Calibration.ColdPackets

/-!
Quantitative old-marker costs for the return to scale zero (§7.4).
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period
open Real NumberField Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
    {X : Type} [Finite X] [Nonempty X] {A : Env X}

/-- Any ring map on the integers of a number field preserves uniform
bounds over all complex embeddings. Its composite with an embedding
extends to the fraction field, since its kernel cannot contain any
nonzero rational integer. -/
theorem log_size_map {z : 𝓞 K} {H : ℝ} (hz : ∀ σ : K →+* ℂ, log (max 1 ‖σ (z : K)‖) ≤ H)
    (g : 𝓞 K →+* 𝓞 K) (σ : K →+* ℂ) : log (max 1 ‖σ (g z : K)‖) ≤ H := by
  let f := (σ.comp (algebraMap (𝓞 K) K)).comp g
  have hf : Function.Injective f := by
    rw [RingHom.injective_iff_ker_eq_bot, ← Ideal.absNorm_eq_zero_iff]
    have h := RingHom.mem_ker.mp (Ideal.absNorm_mem (RingHom.ker f))
    simpa using h
  have h := hz (IsFractionRing.lift hf)
  rw [RingOfIntegers.coe_eq_algebraMap, IsFractionRing.lift_algebraMap] at h
  exact h

/-- Elementary endpoint estimate for the fee function. It uses
`-z log z ≤ 1 - z` on the interval of band ratios. -/
theorem psi_bound {D : Band} {d : ℝ} (hd : 0 < d) (hlo : d ≤ D.len) :
    psi (D.lo / D.hi) ≤ 1 - log (1 - exp (-d)) / 2 := by
  let z := D.lo / D.hi
  have hp : 0 < z := div_pos D.pos D.hi_pos
  have he : z ≤ exp (-d) := by
    simpa only [z, one_div, exp_neg, D.exp_len, inv_div] using
      one_div_le_one_div_of_le (exp_pos _) (exp_le_exp.mpr hlo)
  have he' : exp (-d) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  have hl := log_le_log (sub_pos.mpr he') (sub_le_sub_left he 1)
  have hc : -(z * log z / (1 - z)) ≤ 1 := by
    rw [← neg_div, div_le_iff₀ (sub_pos.mpr (he.trans_lt he'))]
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le
    rw [log_inv, mul_sub, mul_inv_cancel₀ hp.ne'] at h
    linarith
  change psi z ≤ _
  unfold psi
  linarith [one_half_lt_eulerMascheroniConstant]

theorem rms_marker_le {I : Sector} {z : X → 𝓞 K} (hz : A.Typed I z)
    (g : 𝓞 K →+* 𝓞 K) {H : ℝ} (hH : 0 ≤ H)
    (hb : ∀ (σ : K →+* ℂ) x, log (max 1 ‖σ (z x : K)‖) ≤ H) :
    (Win.marker I (g ∘ z) (hz.post g)).rms ≤ H + log 2 / 2 := by
  let _ := Fintype.ofFinite X
  have ha : (𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ (g (z x) : K)‖ ^ 2) ≤ exp H ^ 2 := by
    refine Finset.expect_le Finset.univ_nonempty fun σ _ =>
      Finset.expect_le Finset.univ_nonempty fun x _ => ?_
    have h := (log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mp
      (log_size_map (fun e => hb e x) g σ)
    exact pow_le_pow_left₀ (norm_nonneg _) ((le_max_right ..).trans h) _
  have hn : 0 ≤ (𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ (g (z x) : K)‖ ^ 2) :=
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _
  have hh : 1 ≤ exp H ^ 2 := one_le_pow₀ (one_le_exp_iff.mpr hH)
  have he := log_le_log (add_pos_of_pos_of_nonneg zero_lt_one hn) (add_le_add hh ha)
  rw [← two_mul, log_mul (by norm_num) (by positivity), log_pow, log_exp] at he
  unfold Win.rms
  simp only [Win.marker, Cut.full, ite_true, mul_zero, exp_zero, one_mul,
    Function.comp_apply, show ((1 : 𝓞 K) : K) = 1 from rfl, div_one]
  norm_num at he
  linarith

/-- A bound for the whole frequency-independent term of one marker,
in terms of a minimum logarithmic length and a uniform log-plus size. -/
def markerSize (d H : ℝ) : ℝ :=
  1 - log (1 - exp (-d)) / 2 + (H + log 2 / 2)

theorem markerSize_nonneg {d H : ℝ} (hd : 0 < d) (hH : 0 ≤ H) :
    0 ≤ markerSize d H := by
  have he := exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  have hl := log_nonpos (sub_pos.mpr he).le (sub_le_self 1 (exp_pos _).le)
  unfold markerSize
  linarith [log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]

variable {F : Type} [Fintype F] (R : F → Row K X A)
    {d H S N L : ℝ}

omit [Finite X] [Nonempty X] in
private theorem weighted_le {a : (l : F) → Fin (R l).n → ℝ} {C : ℝ}
    (hN : 0 ≤ N) (hmass : (∑ l, (R l).I.mass) ≤ S)
    (hnum : ∀ l, ((R l).n : ℝ) ≤ N) (hC : 0 ≤ C) (ha : ∀ l j, a l j ≤ C) :
    (∑ l, ∑ j, (R l).I.mass * a l j) ≤ S * N * C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmass hN) hC)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  calc
    _ ≤ ∑ _ : Fin (R l).n, (R l).I.mass * C := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (ha l j) (R l).I.mass_pos.le
    _ = (R l).I.mass * (R l).n * C := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hnum l) (R l).I.mass_pos.le) hC

theorem oldFee_le (hd : 0 < d) (hH : 0 ≤ H) (hN : 0 ≤ N)
    (hmass : (∑ l, (R l).I.mass) ≤ S) (hnum : ∀ l, ((R l).n : ℝ) ≤ N)
    (hlo : ∀ l j, d ≤ ((R l).old j).D.len)
    (hz : ∀ l (σ : K →+* ℂ) x, log (max 1 ‖σ ((R l).z x : K)‖) ≤ H) :
    oldFee R ≤ S * N * markerSize d H := by
  unfold oldFee
  refine weighted_le R hN hmass hnum (markerSize_nonneg hd hH) fun l j => ?_
  exact max_le (markerSize_nonneg hd hH)
    (add_le_add (psi_bound hd (hlo l j))
      (rms_marker_le (R l).typed ((R l).old j).g hH (hz l)))

omit [Finite X] [Nonempty X] in
theorem restoration_le (hN : 0 ≤ N) (hmass : (∑ l, (R l).I.mass) ≤ S)
    (hnum : ∀ l, ((R l).n : ℝ) ≤ N) (hL : 0 ≤ L)
    (hhi : ∀ l j, ((R l).old j).D.len ≤ L) {p : ℝ} (hp : 0 ≤ p) :
    restoration R p ≤ S * N * (L * p) := by
  simp only [restoration, mul_assoc]
  rw [← mul_assoc S]
  refine weighted_le R hN hmass hnum (mul_nonneg hL hp) fun l j => ?_
  exact mul_le_mul_of_nonneg_right (hhi l j) hp

/-- Explicit §7.4 bound. The inverse weight costs at most the field
degree, with equality at the completely split places used in the step.
The coordinates need only be bounded before applying the markers. -/
theorem markerCost_le (v : FinPlace K) (hd : 0 < d) (hH : 0 ≤ H) (hN : 0 ≤ N)
    (hmass : (∑ l, (R l).I.mass) ≤ S) (hnum : ∀ l, ((R l).n : ℝ) ≤ N)
    (hlo : ∀ l j, d ≤ ((R l).old j).D.len)
    (hz : ∀ l (σ : K →+* ℂ) x, log (max 1 ‖σ ((R l).z x : K)‖) ≤ H)
    (hL : 0 ≤ L) (hhi : ∀ l j, ((R l).old j).D.len ≤ L) :
    markerCost R v ≤ S * N *
      (markerSize d H * (Module.finrank ℚ K : ℝ) + L * log (v.resPrime.val : ℝ)) := by
  have hw : oldFee R / v.place.weight ≤ oldFee R * (Module.finrank ℚ K : ℝ) := by
    rw [Place.weight, div_div_eq_mul_div]
    exact div_le_self (mul_nonneg (oldFee_nonneg R) (by positivity))
      (by exact_mod_cast Nat.succ_le_of_lt v.place.deg_pos)
  have hp := log_nonneg (show (1 : ℝ) ≤ v.resPrime.val by
    exact_mod_cast v.resPrime.property.one_lt.le)
  rw [markerCost, mul_add, ← mul_assoc (S * N)]
  exact add_le_add (hw.trans (mul_le_mul_of_nonneg_right
    (oldFee_le R hd hH hN hmass hnum hlo hz) (by positivity)))
    (restoration_le R hN hmass hnum hL hhi hp)

end TwoBand.Calibration.Period
