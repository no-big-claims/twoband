import TwoBand.Calibration.FinitePlacement

/-!
# Output support with an additional prime

The auxiliary ideals have bounds determined by the field and the
fixed integer M. The extra support prime may vary after those bounds
have been chosen, provided it exceeds R and the schedule excludes it.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule

open Real NumberField Finset CorrectedRoute
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open scoped Classical

namespace CorrectedRoute

variable {F K Y : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ θ δ W G ε D : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R D θ δ u v τ ξ W G ε}

/-- Cancellation holds at every visited scalar even when the target
also has torsion at a further excluded prime above the uniform bound. -/
theorem visits_good_extra (rs : List (CorrectedRoute U Y)) (hM : 0 < M)
    (hb : M.primeFactors ⊆ bad) {p₀ : ℕ} (h₀ : Nat.Prime p₀) (hbad : p₀ ∈ bad)
    (hlarge : R < p₀) {I : Type} (o : Output K I) (ho : AllowedOutput (M * p₀) o)
    {p : ℕ} (hp : p ∈ visits rs) : o.Good p := by
  induction rs with
  | nil => simp [visits] at hp
  | cons r rs ih =>
    rcases mem_union.mp hp with h|h
    · rcases ho with h₁|⟨h₁,h₂⟩
      · exact h₁ p (r.supports_pos h)
      · exact r.supports_good_factors_extra o h hM hb h₀ hbad hlarge h₂
    · exact ih h

end CorrectedRoute

variable {K Y Z : Type} [Field K] [NumberField K]
    {k e L J M R n : ℕ} {D θ C δ G T X C' m η : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)} {I : Sector} {ta : TreeAngle tree η I}
    {idx : Z → LeafPath tree → Fin n → Y}
    {D₁ D₂ : Polynomial ℝ} {err : ℝ → ℝ}

set_option maxHeartbeats 1500000 in
/-- Uniform comparison for outputs supported on the fixed primes and
one additional excluded prime. The placement and its correction bound
are unchanged, as is the loss per step. -/
theorem FinitePlacement.compare_extra [Fintype Y] [IsGalois ℚ K] [Fintype Z] {q : ℕ} [NeZero q]
    (V : FinitePlacement A k L J bad (fun a => runAut (σ a.2)) σ M R D θ C δ G T (err G) X)
    (hM : 0 < M) {p₀ : ℕ} (h₀ : Nat.Prime p₀) (hbad : p₀ ∈ bad) (hlarge : R < p₀)
    (leaf : Y → LeafPath tree) (shift : LeafPath tree → ℝ)
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k+1))
    (a : MarkerState K Y) (hL : 0 < L)
    (hraw : ∀ y, (a.R y).n = 0)
    (hsectors : ∀ j b d, (a.R (idx j b d)).I = ta.leafSec b)
    (hleaf : ∀ j b d, leaf (idx j b d) = b)
    (hshift : ∀ b, ShiftOK C' G V.ε (shift b))
    (hs : AllSizes T m D₁ D₂ (program V.U leaf shift candidate symbol) a)
    (d : 𝓞 K) (B : Z → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    {H : ℝ} (hH : 0 ≤ H) (hdepth : 3 ^ tree.height * H ≤ T) (hm : 0 < m) :
    let xs := program V.U leaf shift candidate symbol
    let a₂ := finishAt xs a
    costSteps xs ≤ L * (Fintype.card (LeafPath tree × Fin e) * k * e + 1) ∧
    ∃ (r₁ : Original a.R d ta idx B H) (r₂ : Original a₂.R d ta idx B H),
      ∀ (sys : System K) (N : Type) [Fintype N] (b : N → Output K (Z × Fin q)),
        (∀ i, AllowedOutput (M * p₀) (b i)) → (∀ i, (b i).h ≤ H) →
        normalized a.R d ta idx B r₁ sys T m b - costSteps xs * loss D₁ D₂ err G ≤
          normalized a₂.R d ta idx B r₂ sys T m b := by
  obtain ⟨hl,ra,rb,h⟩ := corrected_packet_levels V.U leaf shift candidate symbol a hL
    hraw hsectors hleaf hshift V.cap (err := err) V.rounding hs d B hH hdepth hm
  refine ⟨hl,ra,rb,?_⟩
  intro sys N inst b hb hh
  exact h sys N b (fun i _ hp => visits_good_extra _ hM
    (fun _ hx => mem_union_left _ (mem_union_right _ hx)) h₀
    (mem_union_left _ (mem_union_left _ hbad)) hlarge (b i) (hb i) hp) hh

end TwoBand.Calibration.Period.Schedule
