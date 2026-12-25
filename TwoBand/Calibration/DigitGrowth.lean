import TwoBand.Calibration.UniformProjection
import TwoBand.Calibration.StepCounts

/-!
# Uniform growth of the normalized digit remainder

Estimate the sum of the multiplier norm and the additive error. This
quantity is submultiplicative under composition when the upper bounds
are at least one. After each full level, the auxiliary factor is removed
from the multiplier, and only the unscaled digits enter the error.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField OAI.NumberTheory.Beal
open scoped Classical

variable {F K Y : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}

private theorem compose_bound {a b d f X Z : ℝ} (hb : 0 ≤ b) (hf : 0 ≤ f)
    (hX : 0 ≤ X) (hx : a + d ≤ exp X) (hz : b + f ≤ exp Z) :
    b * a + (b * d + f) ≤ exp (X + Z) := by
  rw [← add_assoc,← mul_add,exp_add,mul_comm (exp X)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hz (exp_pos X).le)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx hb)
    (le_mul_of_one_le_right hf (one_le_exp_iff.mpr hX))

private theorem instruction_bound {p : ℕ} {a : ℝ} (hC : 0 ≤ C₀) (hp : 0 < p)
    (hq : log (p : ℝ) ≤ W + 1) (ha : a ≤ exp (C₀ + (W+1))) :
    a + digitConstant K * p ≤ exp (log 2 + C₀ + log (digitConstant K) + (W+1)) := by
  let D := C₀ + log (digitConstant K) + (W+1)
  have hd := log_nonneg (one_le_digitConstant K)
  have hm : a ≤ exp D := ha.trans (exp_le_exp.mpr (by unfold D; linarith only [hd]))
  have hq' : digitConstant K * p ≤ exp D := by
    refine (log_le_iff_le_exp (mul_pos (zero_lt_one.trans_le (one_le_digitConstant K))
      (Nat.cast_pos.mpr hp))).mp ?_
    rw [log_mul (zero_lt_one.trans_le (one_le_digitConstant K)).ne' (Nat.cast_ne_zero.mpr hp.ne')]
    unfold D
    linarith only [hC,hq]
  refine (add_le_add hm hq').trans_eq ?_
  rw [← two_mul,show log 2 + C₀ + log (digitConstant K) + (W+1) = log 2 + D by
    unfold D; ring,exp_add (log 2) D,exp_log (by norm_num : (0 : ℝ) < 2)]

variable (r : CorrectedRoute U Y) (y : Y) (ρ : K →+* ℂ)

theorem digitBound_nonneg (xs : List (RunKey F k e)) : 0 ≤ r.digitBound y ρ xs := by
  have hd := zero_le_one.trans (one_le_digitConstant K)
  induction xs with
  | nil => exact mul_nonneg hd (Nat.cast_nonneg _)
  | cons i xs ih =>
    exact add_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg hd (Nat.cast_nonneg _))) ih

private theorem mult_exp (i : RunKey F k e) (hε : 2 * ε ≤ 1) (hC : 0 ≤ C₀) :
    ‖ρ (U.mult (fun f => r.active f y) i : K)‖ ≤ exp (C₀ + (W+1)) := by
  have hq := (prime_limits U hε).1 i.1
  have hp := (U.q i.1).toRawSplit.lp_pos.le
  rw [CorrectedAssembly.mult]
  split
  · have hdeg : (1 : ℝ) ≤ Module.finrank ℚ K := by
      exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
    refine (le_max_right _ _).trans ((log_le_iff_le_exp
      (zero_lt_one.trans_le (le_max_left _ _))).mp ?_)
    exact ((U.data i.1).size i.2 ρ).trans
      (add_le_add_right ((div_le_self hp hdeg).trans hq) _)
  · simpa only [RingOfIntegers.coe_eq_algebraMap,map_one,norm_one]
      using one_le_exp_iff.mpr (add_nonneg hC (hp.trans hq))

theorem digit_growth (xs : List (RunKey F k e)) (hε : 2 * ε ≤ 1) (hC : 0 ≤ C₀) :
    ‖ρ (r.suffixMultiplier y xs : K)‖ + r.digitBound y ρ xs ≤
      exp (((xs.length : ℝ)+1) * (log 2 + C₀ + log (digitConstant K) + (W+1))) := by
  obtain ⟨hq,hf⟩ := prime_limits U hε
  induction xs with
  | nil =>
    simp only [suffixMultiplier,List.map_nil,List.prod_nil,mul_one,digitBound,
      map_natCast,Complex.norm_natCast,
      List.length_nil,Nat.cast_zero,zero_add,one_mul]
    refine instruction_bound hC r.finalPrime.v.resPrime.property.pos (hf r.symbol) ?_
    exact (log_le_iff_le_exp (Nat.cast_pos.mpr r.finalPrime.v.resPrime.property.pos)).mp
      ((hf r.symbol).trans (le_add_of_nonneg_left hC))
  | cons i xs ih =>
    have hp : 0 ≤ W+1 := (U.q i.1).toRawSplit.lp_pos.le.trans (hq i.1)
    have hX := add_nonneg (add_nonneg (add_nonneg
      (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hC) (log_nonneg (one_le_digitConstant K))) hp
    rw [suffixMultiplier_cons,RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul,norm_mul,
      digitBound,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm
        (_ * (log 2 + C₀ + log (digitConstant K) + (W+1)))]
    refine compose_bound (norm_nonneg _) (r.digitBound_nonneg y ρ xs) hX ?_ ih
    rw [place,RawSplit.place_prime]
    exact instruction_bound hC (U.q i.1).v.resPrime.property.pos (hq _) (r.mult_exp y ρ i hε hC)

/-- Normalization by a positive integer can only reduce the norm of
the full multiplier. No factor from the digit lift is charged here. -/
theorem signed_growth (hε : 2 * ε ≤ 1) (hC : 0 ≤ C₀) :
    ((r.signed y).natAbs : ℝ) + r.digitBound y ρ r.order ≤
      exp (((r.order.length : ℝ)+1) * (log 2 + C₀ + log (digitConstant K) + (W+1))) := by
  refine le_trans (add_le_add_left ?_ _) (r.digit_growth y ρ r.order hε hC)
  rw [r.signed_eq,← norm_integer ρ,RingOfIntegers.coe_eq_algebraMap
    (r.scale y * (r.signed y : 𝓞 K)),map_mul,map_mul,norm_mul]
  apply le_mul_of_one_le_left (norm_nonneg _)
  change 1 ≤ ‖ρ (algebraMap (𝓞 K) K (r.factor y : 𝓞 K))‖
  rw [map_natCast,map_natCast,Complex.norm_natCast]
  exact_mod_cast (show 0 < r.factor y from U.correction_pos _ _)

theorem finishBound_nonneg (rs : List (CorrectedRoute U Y)) (y : Y) (ρ : K →+* ℂ) :
    0 ≤ finishBound rs y ρ := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (r.digitBound_nonneg y ρ r.order)) ih

/-- All assignments have a common bound in every embedding, including
the empty program and rows with no active singletons. -/
theorem finish_growth (rs : List (CorrectedRoute U Y)) (y : Y) (ρ : K →+* ℂ)
    (hε : 2 * ε ≤ 1) (hC : 0 ≤ C₀) :
    ((signedProduct rs y).natAbs : ℝ) + finishBound rs y ρ ≤
      exp (costSteps rs * (log 2 + C₀ + log (digitConstant K) + (W+1))) := by
  induction rs with
  | nil => simp [signedProduct,finishBound,costSteps]
  | cons r rs ih =>
    have hp : 0 ≤ W+1 := r.finalPrime.toRawSplit.lp_pos.le.trans ((prime_limits U hε).2 r.symbol)
    have hX := add_nonneg (add_nonneg (add_nonneg
      (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hC) (log_nonneg (one_le_digitConstant K))) hp
    change ((r.signed y * signedProduct rs y).natAbs : ℝ) + _ ≤ _
    rw [Int.natAbs_mul,Nat.cast_mul,mul_comm (↑(r.signed y).natAbs : ℝ),finishBound,
      costSteps,Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul]
    exact compose_bound (Nat.cast_nonneg _) (finishBound_nonneg rs y ρ)
      (mul_nonneg (by positivity) hX) (r.signed_growth y ρ hε hC) ih

theorem finishBound_le (rs : List (CorrectedRoute U Y)) (y : Y) (ρ : K →+* ℂ)
    (hε : 2 * ε ≤ 1) (hC : 0 ≤ C₀) :
    finishBound rs y ρ ≤ exp (costSteps rs * (log 2 + C₀ + log (digitConstant K) + (W+1))) :=
  (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (finish_growth rs y ρ hε hC)

theorem signedProduct_le (rs : List (CorrectedRoute U Y)) (y : Y)
    (hε : 2 * ε ≤ 1) (hC : 0 ≤ C₀) :
    ((signedProduct rs y).natAbs : ℝ) ≤
      exp (costSteps rs * (log 2 + C₀ + log (digitConstant K) + (W+1))) := by
  let ρ := Classical.arbitrary (K →+* ℂ)
  exact (le_add_of_nonneg_right (finishBound_nonneg rs y ρ)).trans (finish_growth rs y ρ hε hC)

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
