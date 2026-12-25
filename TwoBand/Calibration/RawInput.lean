import TwoBand.Calibration.SignalGrowth

/-!
The initial marker state for a single packet. Its rows carry the original
scalar leaf digits. The packet applies the shaping matrix only after these
digits have been gathered into vectors.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Width
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K]
    {t : GateTree} {D : ℕ} {η : ℝ} {I : Sector}
    (A : TreeAlphabet K t D) (ta : TreeAngle t η I) (n : ℕ)

/-- Fresh packet, with one row per scalar and no previous marker. -/
def rawState : MarkerState K (LeafPath t × Fin A.q) where
  X := ∀ p : LeafPath t, (A.leaf n p).α
  A := rawLeafEnv A ta n
  R y := {
    I := ta.leafSec y.1
    z := fun x => (A.leaf n y.1).sig (x y.1) y.2
    typed := fun _ _ h => congrArg (fun z => (A.leaf n y.1).sig z y.2) (h y.1 le_rfl)
    P := ⊤
    finite := inferInstance
    c := 1
    rep := fun _ => 0
    hrep := fun _ => Subsingleton.elim _ _
    n := 0
    old := Fin.elim0
    k := 0
    g := Fin.elim0
    s := Fin.elim0
    D := Fin.elim0 }

theorem raw_zero (y : LeafPath t × Fin A.q) : ((rawState A ta n).R y).n = 0 := rfl

theorem raw_sector (y : LeafPath t × Fin A.q) :
    ((rawState A ta n).R y).I = ta.leafSec y.1 := rfl

theorem raw_mass :
    (∑ y, ((rawState A ta n).R y).I.mass) = (t.numLeaves : ℝ) * A.q * TreeAngle.ω η := by
  simp only [raw_sector, ta.leafSec_mass, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, LeafPath.card_eq_numLeaves, Nat.cast_mul]

theorem raw_matrix (p : LeafPath t) (x : (rawState A ta n).X) :
    (⟨A.S.M p *ᵥ fun i => ((rawState A ta n).R (p,i)).z x⟩ : BatchRing K A.q A.δ) =
      rawLeafVal A n p x := rfl

theorem raw_width_nonneg : 0 ≤ A.width n := by
  unfold TreeAlphabet.width Width.start
  exact add_nonneg (div_nonneg (log_natCast_nonneg _) (by positivity))
    (mul_nonneg (by positivity) (log_natCast_nonneg _))

theorem raw_bound_nonneg : 0 ≤ A.width n + log (max 1 (A.C + A.B)) :=
  add_nonneg (raw_width_nonneg A n) (log_nonneg (le_max_left _ _))

theorem raw_signal :
    Signal (rawState A ta n) (A.width n + log (max 1 (A.C + A.B))) := by
  intro y ρ x
  refine (log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mpr ?_
  refine max_le (one_le_exp_iff.mpr (raw_bound_nonneg A n)) ?_
  rw [exp_add, exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), mul_comm]
  refine (A.leaf_small n y.1 (x y.1) y.2 ρ).trans ?_
  exact mul_le_mul (le_max_right _ _)
    (exp_le_exp.mpr (mul_le_of_le_one_left (raw_width_nonneg A n) y.1.share_le_one))
    (exp_pos _).le (zero_le_one.trans (le_max_left _ _))

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
