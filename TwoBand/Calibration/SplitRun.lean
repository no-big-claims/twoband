import TwoBand.Calibration.BalancedGenerator
import TwoBand.Calibration.ConjugateRun
import TwoBand.Calibration.Representative
import TwoBand.Calibration.PeriodSize

/-!
Arithmetic data for the singleton steps of §7.4. One balanced generator
at a split prime suffices for the entire run. Its transported conjugates
have product equal to a signed rational prime, and the digit lifts work
in their actual quotient rings.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period

open Real NumberField OAI.NumberTheory.Transcendence.Arith

/-- A split place with a principal ideal. The other places over the
same prime will be obtained by conjugation. -/
structure SplitPrime (K : Type) [Field K] [NumberField K] where
  v : FinPlace K
  he : v.e = 1
  hf : v.f = 1
  principal : v.asIdeal.IsPrincipal

variable {K : Type} [Field K] [NumberField K] {e : ℕ}

namespace SplitPrime

variable (q : SplitPrime K)

def lp : ℝ := log (q.v.resPrime.val : ℝ)

theorem lp_pos : 0 < q.lp :=
  log_pos (by exact_mod_cast q.v.resPrime.property.one_lt)

theorem absNorm : Ideal.absNorm q.v.asIdeal = q.v.resPrime.val := by
  rw [q.v.absNorm_eq, q.hf, pow_one]

variable (σ : Fin e ≃ Gal(K/ℚ))

def place (i : Fin e) : FinPlace K := (runPlace q.v (σ i)).val

theorem place_prime (i : Fin e) : (q.place σ i).resPrime.val = q.v.resPrime.val :=
  (runPlace q.v (σ i)).property

variable [IsGalois ℚ K]

theorem place_e (i : Fin e) : (q.place σ i).e = 1 :=
  (runPlace_split q.v (σ i)).1.trans q.he

theorem place_f (i : Fin e) : (q.place σ i).f = 1 :=
  (runPlace_split q.v (σ i)).2.trans q.hf

theorem places_bijective : Function.Bijective (fun i => runPlace q.v (σ i)) :=
  (runPlace_bijective q.v q.he q.hf).comp σ.bijective

end SplitPrime

/-- All places and generators of a run for one leaf map. Retaining
the sign of the algebraic norm avoids a choice of positive generator. -/
structure RunData (q : SplitPrime K) (g : 𝓞 K ≃+* 𝓞 K) (σ : Fin e ≃ Gal(K/ℚ)) (C : ℝ) where
  c : Fin e → 𝓞 K
  ideal : ∀ i, (q.place σ i).asIdeal.comap g = Ideal.span {c i}
  divisor : ∀ i, c i ∣ (q.v.resPrime.val : 𝓞 K)
  size : ∀ i (ρ : K →+* ℂ), log (max 1 ‖ρ (c i : K)‖) ≤ C + q.lp / Module.finrank ℚ K
  product : ∃ z : ℤ, z.natAbs = q.v.resPrime.val ∧ ∏ i, c i = (z : 𝓞 K)

namespace RunData

variable {q : SplitPrime K} {g : 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)} {C : ℝ}

def rep (_d : RunData q g σ C) (i : Fin e)
    (x : 𝓞 K ⧸ (q.place σ i).asIdeal.comap g) : 𝓞 K :=
  digitRep q.v.resPrime.val x

theorem rep_mk (d : RunData q g σ C) (i : Fin e) (x : 𝓞 K ⧸ (q.place σ i).asIdeal.comap g) :
    Ideal.Quotient.mk ((q.place σ i).asIdeal.comap g) (d.rep i x) = x := by
  apply digitRep_mk
  rw [d.ideal i, Ideal.mem_span_singleton]
  exact d.divisor i

theorem rep_log (d : RunData q g σ C) (i : Fin e) (x : 𝓞 K ⧸ (q.place σ i).asIdeal.comap g)
    (ρ : K →+* ℂ) : log (max 1 ‖ρ (d.rep i x : K)‖) ≤ log (digitConstant K) + q.lp :=
  digitRep_log q.v.resPrime.property.pos x ρ

end RunData

/-- Choose the additive bound once for the field, before any prime,
leaf map or ordering of conjugate places is specified. -/
theorem split_runs (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : SplitPrime K) (g : 𝓞 K ≃+* 𝓞 K) {e : ℕ}
      (σ : Fin e ≃ Gal(K/ℚ)), Nonempty (RunData q g σ C) := by
  obtain ⟨C,hC,h⟩ := balanced_log_generator K
  refine ⟨C,hC,?_⟩
  intro q g e σ
  have hp : 0 < Ideal.absNorm q.v.asIdeal := q.absNorm.symm ▸ q.v.resPrime.property.pos
  obtain ⟨a,ha,hs⟩ := h q.v.asIdeal q.principal hp
  rw [q.absNorm] at hs
  refine ⟨⟨fun i => conjugateRun g a (σ i),
    fun i => (conjugateRun_step q.v g ha (σ i)).1,
    fun i => (conjugateRun_step q.v g ha (σ i)).2, ?_, ?_⟩⟩
  · intro i ρ
    exact log_size_map (log_size_map hs (runAut (σ i))) g.symm ρ
  · refine ⟨Algebra.norm ℤ a, ?_, ?_⟩
    · rw [← Ideal.absNorm_span_singleton, ← ha, q.absNorm]
    · rw [Equiv.prod_comp σ (conjugateRun g a), conjugateRun_prod]

end TwoBand.Calibration.Period
