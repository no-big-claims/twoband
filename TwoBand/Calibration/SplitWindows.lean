import TwoBand.Volume.Chebotarev

/-!
# Split-prime windows without a class-number assumption (§7.4)

We convert the weighted prime theorem to the precise log intervals
needed for the simultaneous placements. A trivial Frobenius fixes
every residue, forcing the residue degree to be one. No choice of a
generator of the corresponding prime ideal is made here.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule

open Real Filter NumberField TwoBand.Volume
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith

/-- A single unramified degree-one place, with no ideal class restriction. -/
structure RawSplit (K : Type*) [Field K] [NumberField K] where
  v : FinPlace K
  he : v.e = 1
  hf : v.f = 1

variable {K : Type*} [Field K] [NumberField K]

def RawSplit.lp (q : RawSplit K) : ℝ := log (q.v.resPrime.val : ℝ)

theorem RawSplit.lp_pos (q : RawSplit K) : 0 < q.lp :=
  log_pos (by exact_mod_cast q.v.resPrime.property.one_lt)

/-- Uniform log windows for all targets above the lower cutoff b.
The exclusion set and the tolerance may both vary with b. -/
def RawWindows (K : Type*) [Field K] [NumberField K] : Prop :=
  ∃ c X : ℝ, 0 < c ∧ 0 < X ∧ ∀ b : ℝ, X ≤ b →
    ∀ ξ : ℝ, exp (-c * √b) ≤ ξ → ∀ bad : Finset ℕ,
    (∀ p ∈ bad, log (p : ℝ) ≤ b) → ∀ x : ℝ, b ≤ x →
      ∃ q : RawSplit K, q.v.resPrime.val ∉ bad ∧ x ≤ q.lp ∧ q.lp ≤ x + ξ

private theorem ramification_one (v : FinPlace K) (h : v.abv (NumberField.discr K) = 1) :
    v.e = 1 := by
  have hn : ¬ (v.resPrime.val : ℤ) ∣ NumberField.discr K := by
    rw [← v.intCast_mem, ← v.abv_eq_one_iff]
    simpa using h
  have hprime := Nat.prime_iff_prime_int.mp v.resPrime.property
  have : Algebra.IsUnramifiedAt ℤ v.asIdeal :=
    (NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) hprime).mp hn v.asIdeal v.isPrime
      (by simpa using v.resPrime_mem)
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt (R := ℤ) (p := v.asIdeal)

variable [IsGalois ℚ K]

/-- If every residue satisfies x^p = x, then the order of the unit
group divides p−1. Since the residue field has p^f elements, f=1. -/
private theorem inertia_one (v : FinPlace K) (h : frob v = 1) : v.f = 1 := by
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field _
  have hn : Nat.card (𝓞 K ⧸ v.asIdeal) = v.resPrime.val ^ v.f := v.absNorm_eq
  have : Finite (𝓞 K ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero
    (hn.trans_ne (pow_ne_zero _ v.resPrime.property.ne_zero))
  let : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  have hr (a : 𝓞 K ⧸ v.asIdeal) : a ^ v.resPrime.val = a := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_pow, eq_comm, Ideal.Quotient.eq, ← v.abv_lt_one_iff]
    have hx := frob_spec v x
    rw [h, AlgEquiv.one_apply] at hx
    simpa using hx
  have hd : Fintype.card (𝓞 K ⧸ v.asIdeal) - 1 ∣ v.resPrime.val - 1 := by
    apply (FiniteField.forall_pow_eq_one_iff _ _).mp
    intro x
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    apply mul_right_cancel₀ x.ne_zero
    rw [← pow_succ, Nat.sub_add_cancel v.resPrime.property.pos, hr, one_mul]
  rw [← Nat.card_eq_fintype_card, hn] at hd
  have hp := v.resPrime.property.one_lt
  have ht := Nat.le_of_dvd (by omega) hd
  have hf := v.f_pos
  refine le_antisymm ((Nat.pow_le_pow_iff_right hp).mp ?_) hf
  rw [pow_one]
  omega

/-- Extract a finite place from the prime-class estimate. -/
theorem raw_split_of_unramified {p : Nat.Primes} (h : IsSplitUnramified K p) :
    ∃ q : RawSplit K, q.v.resPrime.val = p.val := by
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨v,hv⟩ := pPlaces_nonempty K p.val
  exact ⟨⟨v,ramification_one v (h v hv).1,inertia_one v (h v hv).2⟩,mem_pPlaces.mp hv⟩

/-- The arithmetic input used here is only the short-interval part of
the fixed-field Chebotarev estimate. -/
theorem raw_windows_of_chebotarev (h : ChebotarevResult K) : RawWindows K := by
  obtain ⟨c,hc,hw⟩ := h.split_prime_exists
  obtain ⟨a,ha⟩ := eventually_atTop.mp (tendsto_exp_atTop.eventually hw)
  refine ⟨c,max 1 a,hc,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro b hb ξ hξ bad hbad x hx
  obtain ⟨p,hl,hr,hsp⟩ := ha x ((le_max_right _ _).trans (hb.trans hx))
  obtain ⟨q,hq⟩ := raw_split_of_unramified hsp
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hlo : x < q.lp := by
    rw [RawSplit.lp,hq,lt_log_iff_exp_lt hp]
    exact hl
  have hbad' : q.v.resPrime.val ∉ bad := fun hmem => hlo.not_ge ((hbad _ hmem).trans hx)
  refine ⟨q,hbad',hlo.le,?_⟩
  rw [RawSplit.lp,hq,log_le_iff_le_exp hp,exp_add]
  rw [log_exp] at hr
  refine hr.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos x).le)
  have he : exp (-c * √x) ≤ exp (-c * √b) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sqrt_le_sqrt hx) (neg_nonpos.mpr hc.le))
  rw [add_comm]
  exact (add_le_add_left (he.trans hξ) 1).trans (add_one_le_exp ξ)

/-- The base-field case. Rationality is a property of the Galois group. -/
theorem raw_windows_of_rational (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (hK : IsRationalGroup Gal(K/ℚ)) : RawWindows K :=
  raw_windows_of_chebotarev (chebotarev_of_rational K hK)

/-- The cyclotomic enlargement used for the cluster construction. -/
theorem raw_windows_of_cyclotomic_join (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (K₀ : IntermediateField ℚ K) [IsGalois ℚ K₀] (hK₀ : IsRationalGroup Gal(K₀/ℚ))
    {M : ℕ} (hM : M.Prime) (h_unram : ¬ (M : ℤ) ∣ NumberField.discr K₀)
    {ζ : K} (hζ : IsPrimitiveRoot ζ M)
    (hjoin : K₀ ⊔ IntermediateField.adjoin ℚ ({ζ} : Set K) = ⊤) :
    RawWindows K :=
  raw_windows_of_chebotarev (chebotarev_of_cyclotomic_join K K₀ hK₀ hM h_unram hζ hjoin)

end TwoBand.Calibration.Period.Schedule
