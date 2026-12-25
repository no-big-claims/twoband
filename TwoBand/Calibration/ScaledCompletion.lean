import TwoBand.Calibration.PlacedCompletion
import TwoBand.Calibration.CorrectedDigits

/-!
The last step of a scheduled level with scaled lifts. The completion
multiplier remains the rational prime. A separate coprime scaling on
each row preserves the residue classes and all geometric bounds.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule

open Real NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Transcendence.Arith

variable {K X Y : Type} [Field K] [NumberField K] {A : Env X} {e : ℕ}

section

variable (rows : Y → Row K X A) (v : FinPlace K) (σ : Fin e ≃ Gal(K/ℚ))
    (r : Y → ℕ) (hr : ∀ y, (r y).Coprime v.resPrime.val)

/-- Leave the multiplier and the digit ideal fixed. Only the choice of
representative of each digit depends on the scaling factor. -/
def scaledCompletion (y : Y) : Row K X A :=
  { completionRows rows v σ y with
    rep := scaledDigitRep v.resPrime.val (r y)
    hrep := scaledDigitRep_mk (Ideal.mem_span_singleton_self _) (hr y) }

theorem scaledCompletion_dvd (y : Y) (d : (scaledCompletion rows v σ r hr y).Digit) :
    (r y : 𝓞 K) ∣ (scaledCompletion rows v σ r hr y).rep d :=
  scaledDigitRep_dvd _ _ _

theorem scaledCompletion_rep_factor (y : Y) (d : (scaledCompletion rows v σ r hr y).Digit) :
    ∃ z : 𝓞 K, (scaledCompletion rows v σ r hr y).rep d = (r y : 𝓞 K) * z ∧
      ∀ ρ : K →+* ℂ, ‖ρ (z : K)‖ ≤ digitConstant K * v.resPrime.val :=
  ⟨unscaledDigitRep v.resPrime.val (r y) d, rfl,
    unscaledDigitRep_bound v.resPrime.property.pos _ _⟩

theorem scaledCompletion_rep_log (y : Y) (d : (scaledCompletion rows v σ r hr y).Digit)
    (ρ : K →+* ℂ) :
    log (max 1 ‖ρ ((scaledCompletion rows v σ r hr y).rep d : K)‖) ≤
      log (r y : ℝ) + (log (digitConstant K) + log (v.resPrime.val : ℝ)) := by
  have hpos : 0 < r y := Nat.pos_of_ne_zero fun hz =>
    v.resPrime.property.coprime_iff_not_dvd.mp (hr y).symm (hz ▸ dvd_zero _)
  exact scaledDigitRep_log v.resPrime.property.pos hpos d ρ

end

namespace Placed

variable {F : Type} [Fintype F] {k L J s : ℕ} {R : ℕ → ℝ} {H S W G ε B C : ℝ}
    {P : F → TilingPlan k H R} {t : Slot P e L J → ℝ}
    (Q : Placed P S W G ε B t) (l : Fin L) (j : Fin J)
    (source : Y → Fin e → F) (shift : Y → ℝ)
    [IsGalois ℚ K] (rows : Y → Row K X A) (v : FinPlace K) (σ : Fin e ≃ Gal(K/ℚ))
    (r : Y → ℕ) (hr : ∀ y, (r y).Coprime v.resPrime.val) {T : ℝ}
    [Finite X] [Nonempty X] [Fintype Y] {m : ℝ} {D₁ D₂ : Polynomial ℝ}
    {Z : Type} {I : Sector} {tree : GateTree} {η : ℝ} {n : ℕ}
    {ta : TreeAngle tree η I} {idx : Z → LeafPath tree → Fin n → Y}

include Q in
/-- The same placement and cost bounds work for the alphabet enlarged
using the scaled representatives. -/
theorem scaledCompletionStep {err : ℝ → ℝ} (hs : s ≤ k) (hR : R s = log (v.resPrime.val : ℝ))
    (hshift : ∀ y, shift y ≤ C) (hamt : ∀ y i, amount P e s (source y i) ε ≤ err G)
    (hold : ∀ y z, Prior P t l s C G ε ((rows y).old z).D)
    (he : v.e = 1) (hf : v.f = 1) (hT : 0 ≤ T) (hcap : T ≤ exp (G/2) * R s)
    (hsectors : ∀ j' b u, (rows (idx j' b u)).I = ta.leafSec b)
    (hsize : Controlled (completionRows rows v σ) v T m G D₁ D₂)
    (N : Y → Row K (X × Digits (scaledCompletion rows v σ r hr))
      (A.prod (tags (scaledCompletion rows v σ r hr)))) :
    let a := BandFamily.state (scaledCompletion rows v σ r hr) (assigned P t l j s source shift ε)
    Steps ta idx T m G D₁ D₂ err a (a.next N) {v.resPrime.val} 1 := by
  obtain ⟨U,hp,hlen⟩ := Q.completionPlacement l j source shift rows v σ
    hs hR hshift hamt hold he hf hT hcap
  intro a
  exact Steps.single a N (v := v) (M := U * exp G) (M' := U)
    (c := fun _ => (v.resPrime.val : 𝓞 K))
    ⟨hp.split_e,hp.split_f,hp.ideal,hp.generator,hp.distinct,hp.cover,hp.new_upper,
      hp.old_lower,hp.positive,hp.gap,hp.nonneg,hp.cap⟩
    ⟨hsectors,fun _ _ _ => rfl,fun _ => dvd_refl _⟩ ⟨hsize.old,hsize.fresh⟩ hlen

end Placed

end TwoBand.Calibration.Period.Schedule
