import TwoBand.Calibration.CorrectedAssembly

/-!
The logarithm of the rational multiplier is the completion weight
plus the selected run widths, up to a nonnegative error of at most
twice the tolerance per selected run.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedAssembly
open Real NumberField Finset OAI.NumberTheory.Beal
open scoped Classical

variable {F K : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ θ δ W G ε D : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L J bad g σ M R D θ δ u v τ ξ W G ε)

def nominalRuns (s : Fin (k+1)) (mask : F → Prop) : ℝ :=
  ∑ a ∈ pairs F s, if mask a.1 then runWidth (U.Z.P a.1).free e a.2.val else 0

theorem log_prime_product (s : Fin (k+1)) (mask : F → Prop) (hε : 0 ≤ ε) :
    let d := log (U.primeProduct s mask : ℝ) - ((U.Z.p (some s)).weight + U.nominalRuns s mask)
    0 ≤ d ∧ d ≤ (Fintype.card F : ℝ) * k * (2 * ε) := by
  let value (a : F × Fin k) : ℝ := ↑(if mask a.1 then (U.q a).v.resPrime.val else 1 : ℕ)
  let width (a : F × Fin k) := if mask a.1 then runWidth (U.Z.P a.1).free e a.2.val else 0
  have hp (a : F × Fin k) (_ : a ∈ pairs F s) : 0 < value a := by
    unfold value
    apply Nat.cast_pos.mpr
    split
    · exact (U.q a).v.resPrime.property.pos
    · exact one_pos
  have hw (a : F × Fin k) : 0 ≤ log (value a) - width a ∧ log (value a) - width a ≤ 2 * ε := by
    by_cases h : mask a.1
    · simp only [value, width, ite_eq_left h]
      exact ⟨sub_nonneg.mpr (U.window a).1, sub_le_iff_le_add'.mpr (U.window a).2⟩
    · simp only [value, width, ite_eq_right h, Nat.cast_one, log_one, sub_self]
      exact ⟨le_rfl, by positivity⟩
  have hcard : (pairs F s).card ≤ Fintype.card F * k := by
    rw [pairs,card_product,card_univ]
    exact Nat.mul_le_mul_left _ (card_filter_le _ _ |>.trans_eq
      (card_univ.trans (Fintype.card_fin _)))
  have he : log (U.primeProduct s mask : ℝ) =
      (U.Z.p (some s)).weight + ∑ a ∈ pairs F s, log (value a) := by
    rw [primeProduct, Nat.cast_mul, Nat.cast_prod,
      log_mul (Nat.cast_ne_zero.mpr (U.Z.p (some s)).v.resPrime.property.ne_zero)
        (prod_pos hp).ne', log_prod (fun a ha => (hp a ha).ne')]
    rfl
  dsimp only
  rw [he, add_sub_add_left_eq_sub, nominalRuns, ← sum_sub_distrib]
  refine ⟨sum_nonneg (fun a _ => (hw a).1), ?_⟩
  refine (sum_le_sum (fun a _ => (hw a).2)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end TwoBand.Calibration.Period.Schedule.CorrectedAssembly
