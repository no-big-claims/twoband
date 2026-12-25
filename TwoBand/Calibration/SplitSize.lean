import TwoBand.Calibration.RawInput
import TwoBand.Calibration.SplitWindows

/-!
# Polynomial initial signal bound for a moving split place

The degree-one residue field has size p. Thus twice the initial width
is log p divided by the field degree. The exponential alternative in
the bound on the shaping matrix is consequently at most p.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]

theorem split_start (q : RawSplit K) :
    Width.start q.v = q.lp / (2 * (Module.finrank ℚ K : ℝ)) := by
  rw [Width.start, Res.card, q.v.absNorm_eq, q.hf, pow_one]
  rfl

private theorem split_estimate (q : RawSplit K) {D : ℕ} (hD : 1 < D) {B : ℝ} (hB : 0 ≤ B) :
    Width.start q.v ≤ q.lp ∧
    log (max 1 (max (1 + (D : ℝ)^2 * (q.v.resPrime.val : ℝ))
      (exp (Width.start q.v)^2) + B)) ≤ log (1 + (D : ℝ)^2 + B) + q.lp := by
  let p := (q.v.resPrime.val : ℝ)
  let e := (Module.finrank ℚ K : ℝ)
  have he : 1 ≤ e := by unfold e; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hp : 1 ≤ p := by unfold p; exact_mod_cast q.v.resPrime.property.pos
  have hp' := zero_lt_one.trans_le hp
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD.le
  have hs : 2 * Width.start q.v ≤ q.lp := by
    rw [split_start,← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact div_le_self q.lp_pos.le he
  refine ⟨by linarith only [hs,q.lp_pos],?_⟩
  have hpow : exp (Width.start q.v)^2 ≤ p := by
    rw [← exp_nat_mul, Nat.cast_ofNat]
    exact (exp_le_exp.mpr hs).trans_eq (exp_log hp')
  have hm : exp (Width.start q.v)^2 ≤ 1 + (D : ℝ)^2 * p :=
    hpow.trans ((le_mul_of_one_le_left hp'.le (one_le_pow₀ hD')).trans
      (le_add_of_nonneg_left zero_le_one))
  have hc : max 1 (1 + (D : ℝ)^2 * p + B) ≤ (1 + (D : ℝ)^2 + B) * p := by
    have hh : B ≤ B * p := le_mul_of_one_le_right hB hp
    have hu : 0 ≤ (D : ℝ)^2 * p := by positivity
    apply max_le <;> linarith only [hh,hp,hu,hB]
  rw [max_eq_left hm]
  exact (log_le_log (zero_lt_one.trans_le (le_max_left _ _)) hc).trans_eq
    (log_mul (by positivity) hp'.ne')

/-- The same polynomial works for all eligible split places, shaping
matrices, and alphabet indices below the prescribed polynomial cutoff. -/
theorem split_size (t : GateTree) {D : ℕ} (hD : 1 < D) {B : ℝ} (hB : 0 ≤ B) (X : ℝ) :
    ∃ (H₀ : Polynomial ℝ) (Y : ℝ), ∀ (l : ℕ), 1 ≤ l → ∀ q : RawSplit K,
      Y ≤ q.lp → q.lp ≤ (log (l : ℝ))^3 + 1 →
      X ≤ exp (Width.start q.v) ∧ ∀ (a : TreeAlphabet K t D), a.v₀ = q.v → a.B = B →
        a.C = max (1 + (D : ℝ)^2 * (q.v.resPrime.val : ℝ)) (exp (Width.start q.v)^2) →
        ∀ n : ℕ, n ≤ l^100 → a.width n + log (max 1 (a.C + a.B)) ≤ H₀.eval (l : ℝ) := by
  let H : Polynomial ℝ := Polynomial.X^3 + 1
  let H₀ := H + Polynomial.X^100 * Polynomial.C (t.denom : ℝ) * Polynomial.C (log D) +
    (Polynomial.C (log (1 + (D : ℝ)^2 + B)) + H)
  refine ⟨H₀,log (max 1 X) * (2 * (Module.finrank ℚ K : ℝ)),?_⟩
  intro l hl q hlo hhi
  constructor
  · have he : 0 < Module.finrank ℚ K := Module.finrank_pos
    rw [split_start]
    exact (le_max_right _ _).trans ((log_le_iff_le_exp
      (zero_lt_one.trans_le (le_max_left _ _))).mp ((le_div_iff₀ (by positivity)).mpr hlo))
  intro a hv hb hc n hn
  have hl' : 1 ≤ (l : ℝ) := by exact_mod_cast hl
  have hlog : log (l : ℝ) ≤ (l : ℝ) :=
    (log_le_sub_one_of_pos (zero_lt_one.trans_le hl')).trans (sub_le_self _ zero_le_one)
  have hq : q.lp ≤ (l : ℝ)^3 + 1 := hhi.trans
    (add_le_add_left (pow_le_pow_left₀ (log_nonneg hl') hlog _) _)
  have hn' : (n : ℝ) ≤ (l : ℝ)^100 := by exact_mod_cast hn
  obtain ⟨hs,hm⟩ := split_estimate q hD hB
  rw [TreeAlphabet.width,hv,hb,hc,Nat.cast_mul]
  simp only [H₀,H,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one]
  exact add_le_add (add_le_add (hs.trans hq)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg _))
      (log_natCast_nonneg _))) (hm.trans (add_le_add_right hq _))

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
