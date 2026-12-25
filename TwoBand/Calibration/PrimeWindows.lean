import TwoBand.Calibration.SplitAssembly
import OAI.NumberTheory.Beal.PrimeEstimate.Main
import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-!
Prime windows for §7.4. The rational case uses the released prime
estimate. Over a general number field the required property concerns
split places with principal ideals and is a separate hypothesis.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule

open Real Filter NumberField OAI.NumberTheory.Transcendence.Arith

/-- A fixed-field estimate in log coordinates, before any choice of
grids, bad primes or run lengths. -/
def HasWindows (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    ∃ q : SplitPrime K, x < q.lp ∧ q.lp < x + exp (-c * √x)

/-- The place above a rational prime has degree one, and its ideal
is principal by transport from the integers. -/
theorem rational_split (p : Nat.Primes) : ∃ q : SplitPrime ℚ, q.v.resPrime.val = p.val := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let : IsPrincipalIdealRing (𝓞 ℚ) :=
    IsPrincipalIdealRing.of_surjective Rat.ringOfIntegersEquiv.symm
      Rat.ringOfIntegersEquiv.symm.surjective
  let v : PPlace ℚ p.val := Classical.arbitrary _
  have h : v.val.e * v.val.f = 1 := Place.rat_deg v.val.place
  exact ⟨⟨v.val,Nat.eq_one_of_mul_eq_one_right h,Nat.eq_one_of_mul_eq_one_left h,
    inferInstance⟩,v.property⟩

/-- Unconditional supply of split principal places for the base field ℚ. -/
theorem rational_windows : HasWindows ℚ := by
  obtain ⟨c,hc,h⟩ := OAI.NumberTheory.Beal.PrimeEstimate.result.exists_prime
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with x hx
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := rational_split p
  refine ⟨q,?_⟩
  rwa [SplitPrime.lp,hq]

/-- A single lower bound on log frequency suffices for all larger
targets, for any finite set of excluded primes below the bound.
The radius may be chosen after the lower bound. -/
theorem HasWindows.uniform {K : Type} [Field K] [NumberField K] (h : HasWindows K) :
    ∃ c X : ℝ, 0 < c ∧ 0 < X ∧ ∀ b : ℝ, X ≤ b →
      ∀ ξ : ℝ, exp (-c * √b) ≤ ξ → ∀ bad : Finset ℕ,
      (∀ p ∈ bad, log (p : ℝ) ≤ b) → ∀ x : ℝ, b ≤ x →
      ∃ q : Allowed K bad, x ≤ q.val.lp ∧ q.val.lp ≤ x + ξ := by
  obtain ⟨c,hc,he⟩ := h
  obtain ⟨a,ha⟩ := eventually_atTop.mp he
  refine ⟨c,max 1 a,hc,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro b hb ξ hξ bad hbad x hx
  obtain ⟨q,hl,hr⟩ := ha x ((le_max_right _ _).trans (hb.trans hx))
  have hf : q.v.resPrime.val ∉ bad := fun hmem => hl.not_ge ((hbad _ hmem).trans hx)
  have hw : exp (-c * √x) ≤ exp (-c * √b) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sqrt_le_sqrt hx) (neg_nonpos.mpr hc.le))
  exact ⟨⟨q,hf⟩,hl.le,hr.le.trans (add_le_add_right (hw.trans hξ) x)⟩

end TwoBand.Calibration.Period.Schedule
