import TwoBand.Calibration.CorrectedSequence
import TwoBand.Calibration.LevelBounds

/-!
# Uniform step bounds for corrected routes

Both kinds of instruction use primes of bounded log size. An upper
bound for the number of new occurrences counts the tiles with their
multiplicities, even when two installed markers coincide.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField Finset OAI.NumberTheory.Beal
open scoped Classical

variable {F K Y : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}

theorem prime_limits (U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε)
    (hε : 2 * ε ≤ 1) :
    (∀ i, (U.q i).weight ≤ W + 1) ∧
    ∀ s : Fin (k+1), (U.Z.p (some s)).weight ≤ W + 1 := by
  constructor
  · intro i
    have hw := (U.Z.widths (label U.Z.P (i,⟨0,U.Z.placed.degree⟩))).2
    exact (U.window i).2.trans (add_le_add hw hε)
  · intro s
    have hw := U.Z.placed.fit s.val (Nat.le_of_lt_succ s.isLt)
    rw [periods_at _ _ s] at hw
    exact hw.trans (le_add_of_nonneg_right zero_le_one)

variable (r : CorrectedRoute U Y) (a : MarkerState K Y) (o : Option (RunKey F k e)) (y : Y)

theorem prepare_k_le : ((r.prepare o a).R y).k ≤ e + 1 := by
  cases o with
  | none => exact Nat.le_succ _
  | some i =>
    change (if r.active i.1.1 y then 1 else 0) ≤ e + 1
    split <;> omega

theorem prepare_card_le (j : Fin ((r.prepare o a).R y).k) :
    (((r.prepare o a).R y).s j).card ≤ roundingUnits A k e := by
  have hn := (roundingUnits_le (A := A) (k := k) (e := e)).mp le_rfl
  cases o with
  | none =>
    have hs := Nat.le_of_lt_succ r.symbol.isLt
    change (range ((U.Z.P (r.source y j)).tiles e r.symbol.val).card).card ≤ _
    rw [card_range]
    exact (U.Z.actual.tiles_le _ hs).trans (hn.2 _ _ hs)
  | some i =>
    change ({0} : Finset ℕ).card ≤ _
    rw [card_singleton]
    exact hn.1

theorem occurrence_le [Fintype Y] :
    ((Route.advance (r.prepare o a)).R y).n ≤ (a.R y).n + (e+1)*roundingUnits A k e := by
  have hprev : ((r.prepare o a).R y).n = (a.R y).n := by cases o <;> rfl
  change Fintype.card (((r.prepare o a).R y).Occurrence) ≤ _
  simp only [Row.Occurrence,Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma,
    Fintype.card_coe,hprev]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _j : Fin ((r.prepare o a).R y).k, roundingUnits A k e :=
      sum_le_sum fun j _ => r.prepare_card_le a o y j
    _ = ((r.prepare o a).R y).k * roundingUnits A k e := by
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (r.prepare_k_le a o y)

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
