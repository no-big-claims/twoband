import TwoBand.Calibration.CorrectedLevel

/-!
# Cancellation on the supports of a corrected level

A singleton contributes the product of a fresh prime and its auxiliary
factor. Every auxiliary factor is coprime to the original excluded
integer and smaller than each additional excluded prime above the
uniform bound. The completion contributes a fresh prime alone.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute

open NumberField Finset OAI.NumberTheory.Beal

variable {F K Y I : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}
    (r : CorrectedRoute U Y) {xs : List (RunKey F k e)} {p p₀ : ℕ}

theorem mem_supports_iff :
    p ∈ r.supports xs ↔ p = r.finalPrime.v.resPrime.val ∨
      ∃ i ∈ xs, p = (U.q i.1).v.resPrime.val * (U.data i.1).N := by
  induction xs with
  | nil => simp [supports]
  | cons i xs ih =>
    rw [supports,mem_union,mem_singleton,ih,List.exists_mem_cons_iff,or_left_comm]

theorem supports_pos (hp : p ∈ r.supports xs) : 0 < p := by
  rcases r.mem_supports_iff.mp hp with rfl | ⟨i,_,rfl⟩
  · exact r.finalPrime.v.resPrime.property.pos
  · exact Nat.mul_pos (U.q i.1).v.resPrime.property.pos (U.data i.1).pos

theorem supports_coprime_of (hp : p ∈ r.supports xs)
    (hb : ∀ q : ℕ, Nat.Prime q → q ∉ bad → q.Coprime M) : p.Coprime M := by
  rcases r.mem_supports_iff.mp hp with rfl | ⟨i,_,rfl⟩
  · exact hb _ r.finalPrime.v.resPrime.property r.finalPrime.outside
  · exact (hb _ (U.q i.1).v.resPrime.property (U.q i.1).outside).mul_left (U.data i.1).cop

theorem supports_coprime (hp : p ∈ r.supports xs)
    (hM : 0 < M) (hb : M.primeFactors ⊆ bad) : p.Coprime M := by
  refine r.supports_coprime_of hp fun q hq ho => hq.coprime_iff_not_dvd.mpr fun hd => ?_
  exact ho (hb (Nat.mem_primeFactors.mpr ⟨hq,hd,hM.ne'⟩))

/-- The extra prime can be selected after the uniform bound R. -/
theorem supports_coprime_extra (hp : p ∈ r.supports xs)
    (h₀ : Nat.Prime p₀) (hbad : p₀ ∈ bad) (hlarge : R < p₀) : p.Coprime p₀ := by
  have fresh (q : Fresh K bad R) : q.v.resPrime.val.Coprime p₀ :=
    (Nat.coprime_primes q.v.resPrime.property h₀).mpr (fun he => q.outside (he ▸ hbad))
  rcases r.mem_supports_iff.mp hp with rfl | ⟨i,_,rfl⟩
  · exact fresh r.finalPrime
  · refine (fresh (U.q i.1)).mul_left (h₀.coprime_iff_not_dvd.mpr fun hd => ?_).symm
    exact ((U.data i.1).le.trans_lt hlarge).not_ge (Nat.le_of_dvd (U.data i.1).pos hd)

theorem supports_coprime_mul (hp : p ∈ r.supports xs)
    (hM : 0 < M) (hb : M.primeFactors ⊆ bad)
    (h₀ : Nat.Prime p₀) (hbad : p₀ ∈ bad) (hlarge : R < p₀) : p.Coprime (M * p₀) :=
  (r.supports_coprime hp hM hb).mul_right (r.supports_coprime_extra hp h₀ hbad hlarge)

theorem supports_good_dvd (o : Output K I) (hp : p ∈ r.supports xs)
    (hM : 0 < M) (hb : M.primeFactors ⊆ bad) (hd : Nat.card o.Y ∣ M) : o.Good p :=
  o.good_of_coprime ((r.supports_coprime hp hM hb).of_dvd_right hd)

theorem supports_good_dvd_extra (o : Output K I) (hp : p ∈ r.supports xs)
    (hM : 0 < M) (hb : M.primeFactors ⊆ bad)
    (h₀ : Nat.Prime p₀) (hbad : p₀ ∈ bad) (hlarge : R < p₀)
    {n : ℕ} (hd : Nat.card o.Y ∣ M * p₀ ^ n) : o.Good p :=
  o.good_of_coprime (((r.supports_coprime hp hM hb).mul_right
    ((r.supports_coprime_extra hp h₀ hbad hlarge).pow_right n)).of_dvd_right hd)

private theorem good_of_factors (o : Output K I) [Finite o.Y] {m : ℕ} (hc : p.Coprime m)
    (hd : ∀ q ∈ (Nat.card o.Y).primeFactors, q ∣ m) : o.Good p := by
  refine o.good_of_coprime (Nat.coprime_of_dvd' fun q hq hl hr => ?_)
  rw [← hc.gcd_eq_one]
  exact Nat.dvd_gcd hl (hd q (Nat.mem_primeFactors.mpr ⟨hq,hr,Nat.card_pos.ne'⟩))

theorem supports_good_factors (o : Output K I) [Finite o.Y] (hp : p ∈ r.supports xs)
    (hM : 0 < M) (hb : M.primeFactors ⊆ bad)
    (hd : ∀ q ∈ (Nat.card o.Y).primeFactors, q ∣ M) : o.Good p :=
  good_of_factors o (r.supports_coprime hp hM hb) hd

theorem supports_good_factors_extra (o : Output K I) [Finite o.Y] (hp : p ∈ r.supports xs)
    (hM : 0 < M) (hb : M.primeFactors ⊆ bad)
    (h₀ : Nat.Prime p₀) (hbad : p₀ ∈ bad) (hlarge : R < p₀)
    (hd : ∀ q ∈ (Nat.card o.Y).primeFactors, q ∣ M * p₀) : o.Good p :=
  good_of_factors o (r.supports_coprime_mul hp hM hb h₀ hbad hlarge) hd

theorem supports_literal_good (f : (I → 𝓞 K) →ₗ[𝓞 K] 𝓞 K) (h : ℝ)
    (hp : p ∈ r.supports xs) : (Output.literal f h).Good p :=
  Output.literal_good f h (r.supports_pos hp)

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
