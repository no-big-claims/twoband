import TwoBand.Calibration.BandClocks

/-!
Numerical feasibility of the simultaneous placement for fixed scales.
Choose the mesh before the window radius. Every smaller radius also
works for that same mesh and the resulting fixed auxiliary moduli.
This statement makes no assumption on the availability of split primes.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule

/-- At fixed base and sweep scales with sufficient room, there is
a positive interval of radii satisfying all the numerical conditions.
The interval includes zero, which corresponds to exact grid periods. -/
theorem scale_choice (k n : ℕ) {C u v W G ε : ℝ} (hC : 0 < C) (hG : 0 ≤ G)
    (hε : 0 < ε) (he : 2 * ε < 1) (hu : 2 * (C + ((k : ℝ) + 1) + 1) ≤ u)
    (hW : ((k : ℝ) + 1) * (u + 1) + 2 ≤ W) (hv : 0 < v) (hfit : n * (W + 1) ≤ v) :
    ∃ τ ξmax : ℝ, 0 < τ ∧ τ < ε ∧ 0 < ξmax ∧
      ∀ ξ ∈ Set.Icc 0 ξmax, Scales k n C u v τ ξ W G ε := by
  have hu' : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hW' : 0 < W := lt_of_lt_of_le (by positivity) hW
  let d : ℝ := ↑(⌈v / u⌉₊ * (k+1).factorial)
  have hd : 0 < d := Nat.cast_pos.mpr
    (Nat.mul_pos (Nat.ceil_pos.mpr (div_pos hv hu')) (Nat.factorial_pos _))
  let τ := min (ε / 2) (1 / d)
  have hτ : 0 < τ := lt_min (half_pos hε) (one_div_pos.mpr hd)
  have ht : τ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hex : excess k u v τ ≤ 1 := (le_div_iff₀ hd).mp (min_le_right _ _)
  let m := scaleModuli (k+1) τ u v
  refine ⟨τ, min 1 (gridTolerance m τ W G ε n), hτ, ht,
    lt_min zero_lt_one (gridTolerance_pos m n hτ ht hW' hG), ?_⟩
  rintro ξ ⟨hξ,hm⟩
  obtain ⟨hl,htol⟩ := le_min_iff.mp hm
  have hmul := mul_le_mul_of_nonneg_left hex (show 0 ≤ (k : ℝ) + 1 by positivity)
  refine ⟨hu',hv,hτ,hξ,hW',hG,he,hfit,htol,?_,?_⟩
  · linarith only [hu,hmul,hl]
  · linarith only [hW,hmul,hl,ht,he,hε]

end TwoBand.Calibration.Period.Schedule
