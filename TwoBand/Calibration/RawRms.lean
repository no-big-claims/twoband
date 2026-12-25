import TwoBand.Calibration.RawInput
import TwoBand.Calibration.ProjectedRms

/-!
# Sharp RMS bound for the raw packet

The uniform measure on full leaf assignments has the prescribed leaf
alphabet as its marginal. Thus the shaping bound survives assembly of
the raw packet with no change in the sphere term.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Width
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K] {t : GateTree} {D : ℕ} {η : ℝ} {I : Sector}
    (a : TreeAlphabet K t D) (ta : TreeAngle t η I) (n : ℕ) (p : LeafPath t)

/-- Every function of one raw coordinate has its original uniform average. -/
theorem raw_marginal (j : Fin a.q) (f : 𝓞 K → ℝ) :
    uniformAverage (fun x => f (((rawState a ta n).R (p,j)).z x)) =
      𝔼 y, f ((a.leaf n p).sig y j) := by
  change uniformAverage (fun x : ∀ l, (a.leaf n l).α => f ((a.leaf n p).sig (x p) j)) = _
  rw [uniformAverage_eq]
  exact expect_pi_eval (X := fun l => (a.leaf n l).α) p (fun y => f ((a.leaf n p).sig y j))

theorem raw_rms_sq :
    1 + packetRms (rawState a ta n) (fun j => (p,j)) ^ 2 ≤
      exp (p.share * a.width n + sphereTerm K + a.ε) ^ 2 := by
  have h := a.leaf_shaped n p
  rw [Leaf.Shaped,a.leaf_width,div_le_iff₀' two_pos,log_le_iff_le_exp (by positivity),
    two_mul,exp_add,← pow_two,add_sub_assoc] at h
  rw [packetRms_eq,Real.sq_sqrt (by
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => by
      unfold uniformAverage
      exact expect_nonneg fun _ _ => sq_nonneg _)]
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine expect_congr rfl fun j _ => expect_congr rfl fun ρ _ => ?_
  exact raw_marginal a ta n p j (fun z => ‖ρ (z : K)‖ ^ 2)

theorem raw_rms :
    packetRms (rawState a ta n) (fun j => (p,j)) ≤
      exp (p.share * a.width n + sphereTerm K + a.ε) := by
  apply (sq_le_sq₀ (sqrt_nonneg _) (exp_pos _).le).mp
  exact (le_add_of_nonneg_left zero_le_one).trans (raw_rms_sq a ta n p)

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
