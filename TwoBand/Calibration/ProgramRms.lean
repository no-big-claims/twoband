import TwoBand.Calibration.RmsGrowth
import TwoBand.Calibration.RawInput
import TwoBand.Calibration.UniformSizes

/-!
For a complete program, every coordinate of one raw leaf receives the
same signed multiplier. The additive error depends only on the schedule
parameters and a uniform bound on the number of steps.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    {k e L J M R D : ℕ} {u v τ ξ θ δ W G ε C₀ η : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)} {I : Sector}

theorem program_rms
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u v τ ξ W G ε)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I) (n : ℕ)
    (shift : LeafPath tree → ℝ) (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k+1))
    (p : LeafPath tree) (hε : 2 * ε ≤ 1) (hC : 0 ≤ C₀) (hL : (L : ℝ) ≤ G) :
    let xs := program U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree) shift candidate symbol
    let row := fun j : Fin a.q => (p,j)
    packetRms (finishAt xs (rawState a ta n)) row ≤
      ((signedProduct xs (p,0)).natAbs : ℝ) * packetRms (rawState a ta n) row +
        exp (maxSteps (LeafPath tree × Fin e) k e G *
          (log 2 + C₀ + log (digitConstant K) + (W+1))) := by
  intro xs row
  have hmask : ∀ r ∈ xs, ∀ f i, r.active f (row i) ↔ r.active f (row 0) := by
    intro r hr f i
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hr
    rfl
  have hsteps : (costSteps xs : ℝ) ≤ maxSteps (LeafPath tree × Fin e) k e G := by
    refine (Nat.cast_le.mpr (costSteps_le xs)).trans ?_
    rw [Nat.cast_mul, show xs.length = L from program_length ..]
    exact mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)
  have hw : 0 ≤ W+1 :=
    (U.Z.p (some 0)).toRawSplit.lp_pos.le.trans ((prime_limits U hε).2 0)
  have hc : 0 ≤ log 2 + C₀ + log (digitConstant K) + (W+1) :=
    add_nonneg (add_nonneg (add_nonneg (log_nonneg (by norm_num)) hC)
      (log_nonneg (one_le_digitConstant K))) hw
  refine (finishAt_rms_sharp xs (rawState a ta n) row 0 hmask hε hC).trans ?_
  exact add_le_add le_rfl ((sub_le_self _ (Nat.cast_nonneg _)).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsteps hc)))

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
