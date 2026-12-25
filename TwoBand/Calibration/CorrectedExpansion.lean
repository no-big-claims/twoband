import TwoBand.Calibration.CorrectedLevel

/-!
Expansion of the actual enlarged alphabet. The starting coordinate is
shared by every row. Each digit, including the completion digit, carries
the same correction factor on its row. The bound on the remaining term
charges each unscaled digit by the multipliers still to be applied.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute

open NumberField OAI.NumberTheory.Beal
open scoped Classical

variable {F K Y : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}
    (r : CorrectedRoute U Y)

/-- Product still to be applied to a coordinate before these remaining
singleton steps and the final completion. -/
def suffixMultiplier (y : Y) (xs : List (RunKey F k e)) : 𝓞 K :=
  (r.finalPrime.v.resPrime.val : 𝓞 K) * (xs.map (U.mult (fun f => r.active f y))).prod

theorem suffixMultiplier_cons (y : Y) (i : RunKey F k e) (xs : List (RunKey F k e)) :
    r.suffixMultiplier y (i :: xs) =
      r.suffixMultiplier y xs * U.mult (fun f => r.active f y) i := by
  rw [suffixMultiplier,suffixMultiplier,List.map_cons,List.prod_cons,mul_comm
    (U.mult (fun f => r.active f y) i),mul_assoc]

/-- Embedding-wise bound after extracting the common digit factor.
It depends on the itinerary and embedding, independently of the input
alphabet and of the values of the new digits. -/
def digitBound (y : Y) (ρ : K →+* ℂ) : List (RunKey F k e) → ℝ
  | [] => digitConstant K * r.finalPrime.v.resPrime.val
  | i :: xs => ‖ρ (r.suffixMultiplier y xs : K)‖ *
      (digitConstant K * (place (U := U) i).resPrime.val) + digitBound y ρ xs

variable [Fintype Y]

private theorem first_digit (a : MarkerState K Y) (i : RunKey F k e)
    (w : (r.After a i).X) (y : Y) :
    ∃ d : 𝓞 K, ((r.After a i).R y).z w =
        U.mult (fun f => r.active f y) i * (a.R y).z w.1 + (r.factor y : 𝓞 K) * d ∧
      ∀ ρ : K →+* ℂ, ‖ρ (d : K)‖ ≤ digitConstant K * (place (U := U) i).resPrime.val := by
  obtain ⟨d,hd,hρ⟩ := correctedRows_rep_factor a.R (place (U := U) i) (g i.1.1)
    ((U.data i.1).c i.2) (r.single i) (r.active i.1.1) r.factor (r.factor_run i) y (w.2 y)
  exact ⟨d,congrArg (U.mult (fun f => r.active f y) i * (a.R y).z w.1 + ·) hd,hρ⟩

set_option maxHeartbeats 850000 in
/-- For every outcome of all the independent digit choices, a single
old input works for all rows, with a bound at every embedding. -/
theorem result_expansion_all (xs : List (RunKey F k e)) (a : MarkerState K Y)
    (w : (r.result xs a).X) :
    ∃ x : a.X, ∀ y : Y, ∃ b : 𝓞 K, ((r.result xs a).R y).z w =
        r.suffixMultiplier y xs * (a.R y).z x + (r.factor y : 𝓞 K) * b ∧
      ∀ ρ : K →+* ℂ, ‖ρ (b : K)‖ ≤ r.digitBound y ρ xs := by
  induction xs generalizing a with
  | nil =>
    let w' : a.X × Digits (r.prepare none a).R := w
    refine ⟨w'.1,fun y => ?_⟩
    obtain ⟨b,hb,hρ⟩ := scaledCompletion_rep_factor a.R r.finalPrime.v σ
      r.factor r.factor_final y (w'.2 y)
    refine ⟨b,?_,hρ⟩
    rw [suffixMultiplier,List.map_nil,List.prod_nil,mul_one]
    exact congrArg ((r.finalPrime.v.resPrime.val : 𝓞 K) * (a.R y).z w'.1 + ·) hb
  | cons i xs ih =>
    obtain ⟨w',hw⟩ := ih (r.After a i) w
    refine ⟨w'.1,fun y => ?_⟩
    obtain ⟨d,hd,hdρ⟩ := r.first_digit a i w' y
    obtain ⟨b,hb,hbρ⟩ := hw y
    refine ⟨r.suffixMultiplier y xs * d + b,?_,fun ρ => ?_⟩
    · refine hb.trans ?_
      rw [hd,suffixMultiplier_cons]
      ring
    · rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_add, map_mul, digitBound]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hdρ ρ) (norm_nonneg _)) (hbρ ρ)

theorem result_expansion (xs : List (RunKey F k e)) (a : MarkerState K Y)
    (y : Y) (w : (r.result xs a).X) :
    ∃ (x : a.X) (b : 𝓞 K), ((r.result xs a).R y).z w =
      ((r.finalPrime.v.resPrime.val : 𝓞 K) * (xs.map (U.mult (fun f => r.active f y))).prod) *
        (a.R y).z x + (r.factor y : 𝓞 K) * b := by
  obtain ⟨x,hx⟩ := r.result_expansion_all xs a w
  obtain ⟨b,hb,_⟩ := hx y
  exact ⟨x,b,hb⟩

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
