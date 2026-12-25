import TwoBand.Calibration.GrowingPlacement
import TwoBand.Calibration.CorrectedPackets

/-!
# Depth and rounding for the growing packet family

The comparison heights grow as powers of the gap. A lower bound of
log 2 for the first completion period suffices for the cap estimate.
The rounding allowance depends on the fixed patterns and degree.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField Filter OAI.NumberTheory.Beal
open scoped Classical Topology

variable {F : Type} [Fintype F]

def roundingError (A : F → ℕ → Finset Band) (k e : ℕ) (G : ℝ) : ℝ :=
  2 * exp (-((log G)^2)) * (roundingUnits A k e : ℝ)

/-- The rounding allowance decays faster than any inverse power even
after counting all occurrences in one completion. -/
theorem negligible_rounding (A : F → ℕ → Finset Band) (k e : ℕ) :
    Negligible (roundingError A k e) := by
  have h : Negligible (fun G : ℝ => exp (-((log G)^2))) := by
    refine negligible_iff.mpr ?_
    intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      tendsto_log_atTop.eventually (eventually_ge_atTop a)] with G hG hlog
    rw [abs_of_pos (exp_pos _), Real.rpow_def_of_pos hG, exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left hlog (ha.le.trans hlog)]
  intro n
  have hn := (h n).const_mul (2 * (roundingUnits A k e : ℝ))
  rw [mul_zero] at hn
  refine hn.congr fun G => ?_
  unfold roundingError
  ring

/-- All three estimates hold at one threshold. The threshold is
independent of the arithmetic choices and the excluded primes. -/
theorem packet_depth (tree : GateTree) {e : ℕ} (he : 0 < e) :
    ∀ᶠ l : ℕ in atTop,
      let G := (l : ℝ)
      let t := log G
      3 ^ tree.height * G^250 ≤ G^300 ∧ 1 ≤ t^8 / 2 / e ∧
        ∀ {F K : Type} [Fintype F] [Field K] [NumberField K]
          {k L J M R : ℕ} {D θ δ v τ ξ W ε : ℝ} {bad : Finset ℕ}
          {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
          (U : CorrectedAssembly A k L J bad g σ M R D θ δ (t^8) v τ ξ W G ε),
          G^300 ≤ exp (G/2) * min (t^8 / 2 / e) (periods Fresh.weight U.Z.p 0) := by
  have hg := tendsto_natCast_atTop_atTop (R := ℝ)
  have hd := (tendsto_pow_atTop (by decide : (50 : ℕ) ≠ 0)).comp hg
  have ht := (tendsto_pow_atTop (by decide : (8 : ℕ) ≠ 0)).comp
    (tendsto_log_atTop.comp hg)
  have hc := (Negligible.exp_linear (c := 1/2) (by norm_num) 300).comp hg
  have hmin : 0 < min 1 (log 2) := lt_min zero_lt_one (log_pos (by norm_num))
  filter_upwards [hd.eventually (eventually_ge_atTop ((3 : ℝ) ^ tree.height)),
    ht.eventually (eventually_ge_atTop ((e : ℝ) * 2)), hc.eventually_lt_const hmin]
    with l hl hu hcap
  let G := (l : ℝ)
  have hu' : 1 ≤ (log G)^8 / 2 / e := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr he : 0 < (e : ℝ)),one_mul,le_div_iff₀ (by norm_num)]
    exact hu
  refine ⟨?_,hu',?_⟩
  · have hG : 0 ≤ G := Nat.cast_nonneg _
    rw [show (300 : ℕ) = 50 + 250 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right hl (pow_nonneg hG 250)
  · intro F K instF instK instNF k L J M R D θ δ v τ ξ W ε bad A g σ U
    change exp (-(1/2) * G) * G^300 < min 1 (log 2) at hcap
    rw [show -(1/2 : ℝ) * G = -(G/2) by ring, exp_neg,inv_mul_lt_iff₀ (exp_pos _)] at hcap
    have hq : log 2 ≤ periods Fresh.weight U.Z.p 0 := by
      change log 2 ≤ log ((U.Z.p (some 0)).v.resPrime.val : ℝ)
      exact log_le_log (by norm_num) (by exact_mod_cast (U.Z.p (some 0)).v.resPrime.property.two_le)
    exact hcap.le.trans (mul_le_mul_of_nonneg_left (min_le_min hu' hq) (exp_pos _).le)

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
