import TwoBand.Calibration.SplitLift
import TwoBand.Calibration.SplitSize

/-!
Use the prescribed split place for the shaped leaf alphabet. The
block unit and the polynomial controlling every raw digit are fixed
before choosing the place, the scaling parameter and the multiplier.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open OAI.NumberTheory.Transcendence.Arith

theorem growing_family (K : Type) [Field K] [NumberField K] (t : GateTree)
    {D : ℕ} (hD : 1 < D) {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : ℕ) (H₀ : Polynomial ℝ) (Y : ℝ), 0 < b ∧
      ∀ l : ℕ, 1 ≤ l → ∀ q : RawSplit K, D < q.v.resPrime.val →
        Y ≤ q.lp → q.lp ≤ (log (l:ℝ))^3 + 1 →
          ∀ m : ℕ, 0 < m → ∃ a : TreeAlphabet K t D,
            a.q = m * b ∧ a.v₀ = q.v ∧ a.ε = ε ∧
              ∀ n : ℕ, n ≤ l ^ 100 →
                a.width n + log (max 1 (a.C + a.B)) ≤ H₀.eval (l:ℝ) := by
  obtain ⟨L⟩ := low_exists (K := K) hD
  obtain ⟨B,hB,hlo⟩ := L.bound_signal
  obtain ⟨b,X,hb,shapes⟩ := tree_shapes_at (K := K) t hB hε
  obtain ⟨H₀,Y,hsize⟩ := split_size (K := K) t hD hB X
  refine ⟨b,H₀,Y,hb,fun l hl q hq hY hp m hm => ?_⟩
  have hv : (D : 𝓞 K) ∉ q.v.asIdeal := by
    rw [q.v.natCast_mem]
    exact fun hd => hq.not_ge (Nat.le_of_dvd (zero_lt_one.trans hD) hd)
  obtain ⟨hX, bound⟩ := hsize l hl q hY hp
  obtain ⟨S,hS⟩ := shapes q.v hX D _ (split_lift hv q.hf) m hm
  obtain ⟨δ, hδ, hδ'⟩ := exists_common_delta L hv
  let a : TreeAlphabet K t D :=
    { L := L
      v₀ := q.v
      hv₀ := hv
      q := m * b
      hq := Nat.mul_pos hm hb
      δ := δ
      hδ_v0 := hδ
      hδ_low := hδ'
      S := S
      B := B
      hB := hB
      hlo := fun z => hlo z
      C := max (1 + (D:ℝ)^2 * (q.v.resPrime.val:ℝ)) (exp (Width.start q.v)^2)
      hC := le_max_of_le_right (sq_nonneg _)
      ε := ε
      hε := hε
      bounds := hS }
  exact ⟨a,rfl,rfl,rfl,bound a rfl rfl rfl⟩

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
