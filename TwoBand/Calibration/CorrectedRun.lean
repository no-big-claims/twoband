import TwoBand.Calibration.SplitWindows
import TwoBand.Calibration.BoundedPrincipalizer
import TwoBand.Calibration.SplitRun

/-!
Run multipliers for split places without a principal-ideal assumption.
The digit ideal is the pulled-back place ideal. Each multiplier belongs
to that ideal. A uniformly bounded factor `N` records the cost of making
the ideal product principal, and is retained in the whole-run identity.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule

open Real NumberField OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {e : ℕ}

namespace RawSplit

variable (q : RawSplit K)

theorem absNorm : Ideal.absNorm q.v.asIdeal = q.v.resPrime.val := by
  rw [q.v.absNorm_eq, q.hf, pow_one]

variable (σ : Fin e ≃ Gal(K/ℚ))

def place (i : Fin e) : FinPlace K := (runPlace q.v (σ i)).val

theorem place_prime (i : Fin e) : (q.place σ i).resPrime.val = q.v.resPrime.val :=
  (runPlace q.v (σ i)).property

/-- The rational prime itself annihilates the digit quotient. -/
theorem raw_mem (g : 𝓞 K ≃+* 𝓞 K) (σ : Fin e ≃ Gal(K/ℚ)) (i : Fin e) :
    (q.v.resPrime.val : 𝓞 K) ∈ (q.place σ i).asIdeal.comap g := by
  rw [Ideal.mem_comap, map_natCast, ← q.place_prime σ i]
  exact (q.place σ i).resPrime_mem

variable [IsGalois ℚ K]

theorem place_e (i : Fin e) : (q.place σ i).e = 1 :=
  (runPlace_split q.v (σ i)).1.trans q.he

theorem place_f (i : Fin e) : (q.place σ i).f = 1 :=
  (runPlace_split q.v (σ i)).2.trans q.hf

theorem places_bijective : Function.Bijective (fun i => runPlace q.v (σ i)) :=
  (runPlace_bijective q.v q.he q.hf).comp σ.bijective

end RawSplit

/-- The same correction factor is used throughout the run. Membership
in the digit ideal is all that is asserted about the multipliers there. -/
structure CorrectedRun (q : RawSplit K) (g : 𝓞 K ≃+* 𝓞 K) (σ : Fin e ≃ Gal(K/ℚ))
    (M C : ℕ) (D : ℝ) where
  N : ℕ
  pos : 0 < N
  le : N ≤ C
  cop : N.Coprime M
  c : Fin e → 𝓞 K
  mem : ∀ i, c i ∈ (q.place σ i).asIdeal.comap g
  divisor : ∀ i, c i ∣ ((q.v.resPrime.val * N : ℕ) : 𝓞 K)
  size : ∀ i (ρ : K →+* ℂ), log (max 1 ‖ρ (c i : K)‖) ≤ D + q.lp / Module.finrank ℚ K
  product : ∃ z : ℤ, z.natAbs = q.v.resPrime.val ∧ ∏ i, c i = (N : 𝓞 K) * (z : 𝓞 K)

private lemma signed_norm {z : ℤ} {p N : ℕ} (h : z.natAbs = p * N) :
    ∃ b : ℤ, b.natAbs = p ∧ z = (N : ℤ) * b := by
  have he : |z| = (N : ℤ) * p := by
    rw [← Int.natCast_natAbs, h, Nat.cast_mul, mul_comm]
  rcases le_total 0 z with hz|hz
  · exact ⟨p, by simp, (abs_of_nonneg hz).symm.trans he⟩
  · refine ⟨-(p : ℤ), by simp, ?_⟩
    rw [mul_neg, ← he, abs_of_nonpos hz, neg_neg]

/-- The field and excluded integer determine both bounds. Conjugating
one multiplier then gives the full run at every split place. -/
theorem corrected_runs (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (M : ℕ) (hM : 0 < M) :
    ∃ (C : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ (q : RawSplit K) (g : 𝓞 K ≃+* 𝓞 K) {e : ℕ}
      (σ : Fin e ≃ Gal(K/ℚ)), Nonempty (CorrectedRun q g σ M C D) := by
  obtain ⟨C,D,hD,h⟩ := bounded_multiplier K M hM
  refine ⟨C,D,hD,?_⟩
  intro q g e σ
  obtain ⟨N,a,hN,hC,hcop,hnorm,ha,hd,hs⟩ := h q.v q.hf
  refine ⟨⟨N,hN,hC,hcop,fun i => conjugateRun g a (σ i),?_,
    fun i => conjugateRun_dvd g hd (σ i),?_,?_⟩⟩
  · intro i
    rw [Ideal.mem_comap, conjugateRun, RingEquiv.apply_symm_apply, RawSplit.place,
      runPlace_ideal]
    exact Ideal.mem_map_of_mem _ ha
  · intro i ρ
    exact log_size_map (log_size_map hs (runAut (σ i))) g.symm ρ
  · obtain ⟨z,hz,hprod⟩ := signed_norm hnorm
    refine ⟨z,hz,?_⟩
    rw [Equiv.prod_comp σ (conjugateRun g a), conjugateRun_prod, hprod,
      Int.cast_mul, Int.cast_natCast]

end TwoBand.Calibration.Period.Schedule
