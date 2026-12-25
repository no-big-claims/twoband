import TwoBand.Calibration.ConjugateRun
import TwoBand.Calibration.BandFamily
import TwoBand.Calibration.Representative

/-!
# Installing a completion step over a split prime (§7.4)

Every conjugate place occurs in the completion, so one can take the
rational prime itself for the multiplier on every leaf. The step uses
the original inputs, sectors and old markers. Its fresh markers are
specified by the supplied disconnected band families.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period

open Real NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith

variable {K X F : Type} [Field K] [NumberField K] {A : Env X} {e : ℕ}

/-- The arithmetic data for all conjugates. The empty fresh indices are
replaced by the actual family using `BandFamily.install`. -/
def completionRow (r : Row K X A) (v : FinPlace K) (σ : Fin e ≃ Gal(K/ℚ)) : Row K X A :=
  { I := r.I
    z := r.z
    typed := r.typed
    P := Ideal.span {(v.resPrime.val : 𝓞 K)}
    finite := (Ideal.absNorm_ne_zero_iff _).mp (by
      rw [Ideal.absNorm_span_natCast]
      exact pow_ne_zero _ v.resPrime.property.ne_zero)
    c := (v.resPrime.val : 𝓞 K)
    rep := digitRep v.resPrime.val
    hrep := digitRep_mk v.resPrime.val (Ideal.subset_span (Set.mem_singleton _))
    n := r.n
    old := r.old
    k := e
    g := fun j => (runAut (σ j)).toRingHom
    s := fun _ => ∅
    D := fun _ _ => default }

abbrev completionRows (R : F → Row K X A) (v : FinPlace K) (σ : Fin e ≃ Gal(K/ℚ)) :=
  fun l => completionRow (R l) v σ

variable (R : F → Row K X A) (v : FinPlace K) (σ : Fin e ≃ Gal(K/ℚ))
    (bands : F → Fin e → BandFamily) {T M U G ρ : ℝ} {J : Type} {I : Sector}
    {t : GateTree} {η : ℝ} {k : ℕ} {ta : TreeAngle t η I} {idx : J → LeafPath t → Fin k → F}

/-- The sector labels are the only required input for the packet layout.
No compatibility hypothesis on the old rows' multipliers is needed. -/
theorem completion_layout (hsectors : ∀ j l u, (R (idx j l u)).I = ta.leafSec l) :
    Layout (completionRows R v σ) ta idx v (fun _ => (v.resPrime.val : 𝓞 K)) :=
  ⟨hsectors, fun _ _ _ => rfl, fun _ => dvd_refl _⟩

variable [IsGalois ℚ K]

/-- Geometric bounds and splitness suffice for a placement. In particular
there is no input concerning principal factors or coprime ideals. -/
theorem completion_placement (hb : ∀ l j, (bands l j).Good (v.resPrime.val : ℝ) ρ U)
    (he : v.e = 1) (hf : v.f = 1)
    (hold : ∀ l j, M ≤ ((R l).old j).D.lo) (hU : 0 < U)
    (hgap : U * exp G ≤ M) (hT : 0 ≤ T) (hcap : T ≤ exp (G/2) * log (v.resPrime.val : ℝ)) :
    Placement (BandFamily.install (completionRows R v σ) bands) v T M U G :=
  BandFamily.placement (completionRows R v σ) bands hb he hf
    (fun _ => (completion_ideal v he hf σ).symm) (fun _ => rfl)
    (fun _ => completion_independent v he hf σ) hold hU hgap hT hcap

variable [Finite X] [Nonempty X] [Fintype F] {m : ℝ} {P Q : Polynomial ℝ}

/-- The resulting step uses the full residue alphabet and can be
concatenated with other steps via `Steps.append`. -/
theorem completion_step {err : ℝ → ℝ}
    (hb : ∀ l j, (bands l j).Good (v.resPrime.val : ℝ) (err G) U)
    (he : v.e = 1) (hf : v.f = 1)
    (hold : ∀ l j, M ≤ ((R l).old j).D.lo) (hU : 0 < U)
    (hgap : U * exp G ≤ M) (hT : 0 ≤ T) (hcap : T ≤ exp (G/2) * log (v.resPrime.val : ℝ))
    (hsectors : ∀ j l u, (R (idx j l u)).I = ta.leafSec l)
    (hs : Controlled (completionRows R v σ) v T m G P Q)
    (S : F → Row K (X × Digits (completionRows R v σ)) (A.prod (tags (completionRows R v σ)))) :
    Steps ta idx T m G P Q err (BandFamily.state (completionRows R v σ) bands)
      ((BandFamily.state (completionRows R v σ) bands).next S) {v.resPrime.val} 1 :=
  BandFamily.step (completionRows R v σ) bands hb he hf
    (fun _ => (completion_ideal v he hf σ).symm) (fun _ => rfl)
    (fun _ => completion_independent v he hf σ) hold hU hgap hT hcap
    (completion_layout R v σ hsectors) hs S

end TwoBand.Calibration.Period
