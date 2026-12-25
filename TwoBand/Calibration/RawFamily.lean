import TwoBand.Calibration.RawInput

/-!
A single polynomial bounds the starting signal for every admissible
block length. The auxiliary place and both coordinate constants are
chosen before the block multiplier.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width

theorem raw_family (K : Type) [Field K] [NumberField K] (t : GateTree)
    {D : ℕ} (hD : 1 < D) {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : ℕ) (H₀ : Polynomial ℝ), 0 < b ∧ ∀ m : ℕ, 0 < m →
      ∃ A : TreeAlphabet K t D, A.q = m * b ∧ A.ε = ε ∧
        ∀ l n : ℕ, n ≤ l ^ 100 →
          A.width n + log (max 1 (A.C + A.B)) ≤ H₀.eval (l : ℝ) := by
  obtain ⟨L⟩ := low_exists (K := K) hD
  obtain ⟨B, hB, hlo⟩ := L.bound_signal
  obtain ⟨v₀, hv₀, C, hC, b, hb, hshapes⟩ :=
    exists_tree_shapes (K := K) t (zero_lt_one.trans hD) hB hε
  obtain ⟨δ, hδ_v0, hδ_low⟩ := exists_common_delta L hv₀
  let H₀ : Polynomial ℝ := Polynomial.C (Width.start v₀) +
    Polynomial.X ^ 100 * Polynomial.C (t.denom : ℝ) * Polynomial.C (log D) +
    Polynomial.C (log (max 1 (C + B)))
  refine ⟨b, H₀, hb, fun m hm => ?_⟩
  obtain ⟨S, hS⟩ := hshapes m hm
  let A : TreeAlphabet K t D :=
    { L := L
      v₀ := v₀
      hv₀ := hv₀
      q := m * b
      hq := Nat.mul_pos hm hb
      δ := δ
      hδ_v0 := hδ_v0
      hδ_low := hδ_low
      S := S
      B := B
      hB := hB
      hlo := fun z => hlo z
      C := C
      hC := hC
      ε := ε
      hε := hε
      bounds := hS }
  refine ⟨A, rfl, rfl, fun l n hn => ?_⟩
  simp only [A, TreeAlphabet.width, Nat.cast_mul, H₀, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hnl : (n : ℝ) ≤ (l : ℝ) ^ 100 := by exact_mod_cast hn
  exact add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnl (Nat.cast_nonneg _))
      (log_natCast_nonneg D)) _) _

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
