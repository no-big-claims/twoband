import TwoBand.Calibration.SizeInduction
import TwoBand.Calibration.PacketDepth

/-!
Two polynomials fixed before the level count, primes, and packet choices.
The only height input is a bound for the raw coordinates. The mass
normalization is per packet, so it need not bound the number of packets.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {F K Y : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}
    [Fintype Y] {d P S H B jmax T₀ : ℝ}
    {T m : ℝ} {D₁ D₂ : Polynomial ℝ} {err : ℝ → ℝ}


def maxSteps (F : Type) [Fintype F] (k e : ℕ) (G : ℝ) :=
  G * (↑(Fintype.card F * k * e + 1) : ℝ)

def maxPeriod (k : ℕ) (G : ℝ) := ((k : ℝ) + 2) * G^8 + 1

open Polynomial in
def oldPoly (K : Type) [Field K] [NumberField K] (A : F → ℕ → Finset Band)
    (k e R : ℕ) (C₀ d B : ℝ) (H₀ : ℝ[X]) : ℝ[X] :=
  let n := X * C (↑(Fintype.card F * k * e + 1) : ℝ)
  let p := C ((k:ℝ) + 2) * X^8 + 1
  let c := C (log 2 + C₀) + p + C (log (digitConstant K)) +
    C (log (↑((R+1)^(Fintype.card F*k) : ℕ) : ℝ))
  let fee := C (1 - log (1 - exp (-d)) / 2) + (H₀ + n * c + C (log 2 / 2))
  C B * (n * C (perStep A k e : ℝ)) * (fee * C (Module.finrank ℚ K : ℝ) + p * p)

open Polynomial in
def freshPoly (e : ℕ) (B : ℝ) : ℝ[X] := C B * X^300 * C (↑(e+1) : ℝ)

open Polynomial in
theorem oldPoly_eval (K : Type) [Field K] [NumberField K] (A : F → ℕ → Finset Band)
    (k e R : ℕ) (C₀ d B G : ℝ) (H₀ : ℝ[X]) :
    (oldPoly K A k e R C₀ d B H₀).eval G =
    B * (maxSteps F k e G * perStep A k e) *
      (markerSize d (H₀.eval G + maxSteps F k e G *
        signalCharge K R k (Fintype.card F) C₀ (maxPeriod k G)) * (Module.finrank ℚ K : ℝ) +
          maxPeriod k G * maxPeriod k G) := by
  simp only [oldPoly, maxSteps, maxPeriod, markerSize, signalCharge,
    eval_mul, eval_C, eval_add, eval_X, eval_pow, eval_one]

open Polynomial in
theorem freshPoly_eval (e : ℕ) (B G : ℝ) :
    (freshPoly e B).eval G = B * G^300 * (↑(e+1) : ℝ) := by
  simp only [freshPoly,eval_mul,eval_C,eval_X,eval_pow]

omit [Fintype Y] in
theorem cost_polynomials (h : SizeRange U d (maxPeriod k G)) (H₀ : Polynomial ℝ)
    (hH : 0 ≤ H₀.eval G) (hB : 0 ≤ B) (hm : 0 ≤ m) :
    CostBounds U d (maxPeriod k G) (B * m) (H₀.eval G) (G^300) m (maxSteps F k e G)
      (oldPoly K A k e R C₀ d B H₀) (freshPoly e B) := by
  refine ⟨h,hH,Even.pow_nonneg (by exact ⟨150, rfl⟩ : Even 300) G,mul_nonneg hB hm,?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) hm)
    rw [oldPoly_eval,charge]
    exact le_of_eq (by ring)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) hm)
    rw [freshPoly_eval]
    exact le_of_eq (by ring)

variable (H₀ : Polynomial ℝ)

theorem sizes_of_raw (h : SizeRange U d (maxPeriod k G))
    (rs : List (CorrectedRoute U Y)) (hn : (rs.length : ℝ) ≤ G)
    (a : MarkerState K Y) (h0 : ∀ y, (a.R y).n = 0)
    (hB : 0 ≤ B) (hm : 0 ≤ m) (hmass : (∑ y, (a.R y).I.mass) ≤ B * m)
    (hH : 0 ≤ H₀.eval G) (hs : Signal a (H₀.eval G)) :
    AllSizes (G^300) m (oldPoly K A k e R C₀ d B H₀) (freshPoly e B) rs a ∧
    SizeState U d (maxPeriod k G) (B * m) (H₀.eval G) (costSteps rs) (finishAt rs a) := by
  have hsteps : (↑(0 + costSteps rs) : ℝ) ≤ maxSteps F k e G := by
    rw [zero_add]
    refine (Nat.cast_le.mpr (costSteps_le rs)).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)
  have hc := cost_polynomials h H₀ hH hB hm
  simpa only [zero_add] using hc.induct_levels rs (size_initial hs h0 hmass) hsteps

/-- Error after the maximum possible number of charged steps. -/
def totalLoss (A : F → ℕ → Finset Band) (k e : ℕ) (D₁ D₂ : Polynomial ℝ) (G : ℝ) :=
  maxSteps F k e G * loss D₁ D₂ (roundingError A k e) G

theorem totalLoss_negligible (A : F → ℕ → Finset Band) (k e : ℕ)
    (D₁ D₂ : Polynomial ℝ) : Negligible (totalLoss A k e D₁ D₂) := by
  open Polynomial in
  let p : Polynomial ℝ := X * C (↑(Fintype.card F * k * e + 1) : ℝ)
  have h := (loss_negligible D₁ D₂ (negligible_rounding A k e)).mul_polynomial p
  convert h using 1
  funext G
  simp only [totalLoss,maxSteps,p,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  exact mul_comm _ _

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
