import TwoBand.Core.PresentedFrame
import TwoBand.Volume.CalibratedGraphs

/-!
# Core · Unconditional Generic Two-Band Spectral Height Inequality (`TwoBand.Core.Main`)

Combines:
1. `exists_presentedFrame` (`Core/PresentedFrame.lean`),
2. `TwoBand.Volume.presentedFrame_calibratedGraphs` (`Volume/CalibratedGraphs.lean`), and
3. `PresentedFrame.spectral_ineq_of_calibrated` (`Core/PresentedFrame.lean`)

to prove the unconditional two-band spectral height inequality for ANY `S : TwoBandSpec`,
both at any positive tolerance `ε > 0` (`two_band_spectral_height_ineq`) and in the exact
`ε → 0⁺` limit (`two_band_spectral_height_ineq_lim`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Core

open scoped BigOperators Classical Real
open NumberField OAI.NumberTheory.Transcendence.Arith TwoBand.Height TwoBand.Volume

/-- **Unconditional Generic Two-Band Spectral Height Inequality (with tolerance `ε > 0`):**
for any `S : TwoBandSpec` and any `ε > 0`,
`∑ᶠ w, n_w (W_w - w_w h_L(α_w)) ≤ markMass * h_L(P) + (1/2)(C_P_diag + D_P_max) + (1/2) ∑_p C_p⁰(a) + ε`. -/
theorem two_band_spectral_height_ineq (S : TwoBandSpec) (ε : ℝ) (hε : 0 < ε) :
    (∑ᶠ w : FinPlace S.base.K₀, w.place.weight * S.placeNet w) ≤
      S.bands.markMass * hMetric S.L_mat S.markP +
      (1 / 2 : ℝ) * (S.bands.C_P_diag + S.bands.D_P_max) +
      (1 / 2 : ℝ) * (∑' p : ℕ, if p.Prime then C_p0 p S.bands.aProfile else 0) +
      ε := by
  obtain ⟨pf, hpf_ε⟩ := exists_presentedFrame S ε hε
  have h := pf.spectral_ineq_of_calibrated (presentedFrame_calibratedGraphs pf)
  rwa [hpf_ε] at h

/-- **Unconditional Generic Two-Band Spectral Height Inequality (exact `ε → 0⁺` limit):**
for any `S : TwoBandSpec`,
`∑ᶠ w, n_w (W_w - w_w h_L(α_w)) ≤ markMass * h_L(P) + (1/2)(C_P_diag + D_P_max) + (1/2) ∑_p C_p⁰(a)`. -/
theorem two_band_spectral_height_ineq_lim (S : TwoBandSpec) :
    (∑ᶠ w : FinPlace S.base.K₀, w.place.weight * S.placeNet w) ≤
      S.bands.markMass * hMetric S.L_mat S.markP +
      (1 / 2 : ℝ) * (S.bands.C_P_diag + S.bands.D_P_max) +
      (1 / 2 : ℝ) * (∑' p : ℕ, if p.Prime then C_p0 p S.bands.aProfile else 0) :=
  le_of_forall_pos_le_add fun ε hε => two_band_spectral_height_ineq S ε hε

end TwoBand.Core
