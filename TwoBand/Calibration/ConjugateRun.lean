import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.RamificationInertia.Galois
import OAI.NumberTheory.Transcendence.Arith.Place.Defs

/-!
# Products of conjugate multipliers in §7.4

For a fixed leaf map `g`, a whole run uses one step for each conjugate
of a principal place. Pulling the ideals and the generators back along
`g` leaves the product of the multipliers equal to the integral norm.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period

open NumberField OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

/-- Restrict a field automorphism to the ring of integers. -/
def runAut (σ : Gal(K/ℚ)) : 𝓞 K ≃+* 𝓞 K :=
  RingOfIntegers.mapRingEquiv σ.toRingEquiv

/-- The factor on a leaf whose marker uses `g`. -/
def conjugateRun (g : 𝓞 K ≃+* 𝓞 K) (π : 𝓞 K) (σ : Gal(K/ℚ)) : 𝓞 K :=
  g.symm (runAut σ π)

theorem conjugateRun_ideal (g : 𝓞 K ≃+* 𝓞 K) (π : 𝓞 K) (σ : Gal(K/ℚ)) :
    ((Ideal.span {π}).map (runAut σ)).comap g = Ideal.span {conjugateRun g π σ} := by
  refine (Ideal.comap_symm g.symm).trans ?_
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_span,
    Set.image_singleton]
  rfl

theorem conjugateRun_dvd (g : 𝓞 K ≃+* 𝓞 K) {π : 𝓞 K} {p : ℕ} (h : π ∣ (p : 𝓞 K))
    (σ : Gal(K/ℚ)) : conjugateRun g π σ ∣ (p : 𝓞 K) := by
  simpa only [conjugateRun, map_natCast] using map_dvd g.symm (map_dvd (runAut σ) h)

variable [IsGalois ℚ K]

/-- Product of all conjugates, with the sign of the algebraic norm retained. -/
theorem runAut_prod (π : 𝓞 K) :
    ∏ σ : Gal(K/ℚ), runAut σ π = (Algebra.norm ℤ π : 𝓞 K) := by
  apply RingOfIntegers.ext_iff.mpr
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_prod,
    map_intCast, ← map_intCast (algebraMap ℚ K), Algebra.coe_norm_int,
    Algebra.norm_eq_prod_automorphisms]
  rfl

theorem conjugateRun_prod (g : 𝓞 K ≃+* 𝓞 K) (π : 𝓞 K) :
    ∏ σ : Gal(K/ℚ), conjugateRun g π σ = (Algebra.norm ℤ π : 𝓞 K) := by
  unfold conjugateRun
  rw [← map_prod, runAut_prod, map_intCast]

/-- Reordering each run, taking any finite list of complete runs and
multiplying by the completion prime still gives a rational integer. -/
theorem level_multiplier {A B : Type*} [Fintype B] (s : Finset A)
    (g : A → 𝓞 K ≃+* 𝓞 K) (π : A → 𝓞 K) (order : A → B ≃ Gal(K/ℚ)) (p : ℕ) :
    (p : 𝓞 K) * (∏ i ∈ s, ∏ j, conjugateRun (g i) (π i) (order i j)) =
      (↑((p : ℤ) * ∏ i ∈ s, Algebra.norm ℤ (π i)) : 𝓞 K) := by
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Equiv.prod_comp (order i) (conjugateRun (g i) (π i)), conjugateRun_prod]


open scoped Pointwise

/-- The actual place at one step of the run. The same rational prime
is used for every automorphism. -/
def runPlace (v : FinPlace K) (σ : Gal(K/ℚ)) : PPlace K v.resPrime.val :=
  ⟨v.comap (σ.symm : K →+* K), by rw [FinPlace.resPrime_comap]⟩

omit [IsGalois ℚ K] in
theorem runPlace_smul (v : FinPlace K) (σ : Gal(K/ℚ)) :
    (runPlace v σ).val.asIdeal = σ • v.asIdeal := by
  rw [Ideal.pointwise_smul_eq_comap]
  rfl

omit [IsGalois ℚ K] in
theorem runPlace_ideal (v : FinPlace K) (σ : Gal(K/ℚ)) :
    (runPlace v σ).val.asIdeal = v.asIdeal.map (runAut σ) :=
  Ideal.comap_symm (runAut σ)

theorem runPlace_split (v : FinPlace K) (σ : Gal(K/ℚ)) :
    (runPlace v σ).val.e = v.e ∧ (runPlace v σ).val.f = v.f := by
  unfold FinPlace.e FinPlace.f
  rw [runPlace_smul]
  let p := v.asIdeal.under ℤ
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p _ Gal(K/ℚ),
    ← Ideal.ramificationIdxIn_eq_ramificationIdx p v.asIdeal Gal(K/ℚ),
    ← Ideal.inertiaDegIn_eq_inertiaDeg p _ Gal(K/ℚ),
    ← Ideal.inertiaDegIn_eq_inertiaDeg p v.asIdeal Gal(K/ℚ)]
  exact ⟨rfl,rfl⟩

theorem runPlace_injective (v : FinPlace K) (he : v.e = 1) (hf : v.f = 1) :
    Function.Injective fun σ => (runPlace v σ).val.asIdeal := by
  let p := v.asIdeal.under ℤ
  have hc : Nat.card (MulAction.stabilizer Gal(K/ℚ) v.asIdeal) = 1 := by
    rw [Ideal.card_stabilizer_eq p, Ideal.ramificationIdxIn_eq_ramificationIdx p v.asIdeal Gal(K/ℚ),
      Ideal.inertiaDegIn_eq_inertiaDeg p v.asIdeal Gal(K/ℚ)]
    change v.e * v.f = 1
    rw [he,hf,one_mul]
  have hs := (Nat.card_eq_one_iff_unique.mp hc).1
  intro σ τ h
  change (runPlace v σ).val.asIdeal = (runPlace v τ).val.asIdeal at h
  rw [runPlace_smul,runPlace_smul] at h
  have hst : σ⁻¹ * τ ∈ MulAction.stabilizer Gal(K/ℚ) v.asIdeal := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, ← h, inv_smul_smul]
  exact inv_mul_eq_one.mp (congrArg Subtype.val (hs.elim ⟨_,hst⟩ 1))

/-- Each place above the split prime occurs exactly once. -/
theorem runPlace_bijective (v : FinPlace K) (he : v.e = 1) (hf : v.f = 1) :
    Function.Bijective (runPlace v) := by
  refine ⟨fun _ _ h => runPlace_injective v he hf (congrArg (fun w => w.val.asIdeal) h), ?_⟩
  intro w
  have hu : v.asIdeal.under ℤ = w.val.asIdeal.under ℤ := by
    rw [v.under_int, w.val.under_int, w.property]
  have : w.val.asIdeal.LiesOver (v.asIdeal.under ℤ) := ⟨hu⟩
  obtain ⟨σ,hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (v.asIdeal.under ℤ) v.asIdeal
    w.val.asIdeal Gal(K/ℚ)
  refine ⟨σ,Subtype.ext ?_⟩
  apply IsDedekindDomain.HeightOneSpectrum.ext
  exact (runPlace_smul _ _).trans hσ

omit [IsGalois ℚ K] in
/-- The pulled-back multiplier generates the exact ideal in the step.
Divisibility follows from principality and the residue characteristic. -/
theorem conjugateRun_step (v : FinPlace K) (g : 𝓞 K ≃+* 𝓞 K) {π : 𝓞 K}
    (hπ : v.asIdeal = Ideal.span {π}) (σ : Gal(K/ℚ)) :
    (runPlace v σ).val.asIdeal.comap g = Ideal.span {conjugateRun g π σ} ∧
    conjugateRun g π σ ∣ (v.resPrime.val : 𝓞 K) := by
  rw [runPlace_ideal, hπ]
  refine ⟨conjugateRun_ideal _ _ _, conjugateRun_dvd _ ?_ _⟩
  rw [← Ideal.mem_span_singleton, ← hπ]
  exact v.resPrime_mem

/-- All the place ideals used simultaneously at completion are pairwise coprime. -/
theorem completion_independent (v : FinPlace K) (he : v.e = 1) (hf : v.f = 1)
    {A : Type*} (e : A ≃ Gal(K/ℚ)) :
    Pairwise (Function.onFun IsCoprime fun i => v.asIdeal.comap (runAut (e i))) := by
  intro i j hij
  have hm (a : A) : (v.asIdeal.comap (runAut (e a))).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ (runAut (e a)).surjective
  apply Ideal.isCoprime_of_isMaximal
  intro h
  have ht : (e i)⁻¹ = (e j)⁻¹ := runPlace_injective v he hf h
  exact hij (e.injective (inv_injective ht))

/-- The completion ideal has generator p itself. No principal generator
of an individual factor is required here. -/
theorem completion_ideal (v : FinPlace K) (he : v.e = 1) (hf : v.f = 1)
    {A : Type*} [Fintype A] (e : A ≃ Gal(K/ℚ)) :
    (⨅ i, v.asIdeal.comap (runAut (e i))) = Ideal.span {(v.resPrime.val : 𝓞 K)} := by
  let I (i : A) := v.asIdeal.comap (runAut (e i))
  have hcard (i : A) : Nat.card (𝓞 K ⧸ I i) = v.resPrime.val := by
    let eqv := Ideal.quotientEquiv (I i) v.asIdeal (runAut (e i))
      (Ideal.map_comap_of_surjective _ (runAut (e i)).surjective _).symm
    rw [Nat.card_congr eqv.toEquiv, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      v.absNorm_eq, hf, pow_one]
  let P := ⨅ i, I i
  have hn : Ideal.absNorm P = v.resPrime.val ^ Module.finrank ℤ (𝓞 K) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr
      (Ideal.quotientInfRingEquivPiQuotient I (completion_independent v he hf e)).toEquiv,
      Nat.card_pi]
    simp only [hcard, Finset.prod_const, Finset.card_univ, Fintype.card_congr e,
      ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, RingOfIntegers.rank]
  have hle : Ideal.span {(v.resPrime.val : 𝓞 K)} ≤ P := by
    rw [Ideal.span_singleton_le_iff_mem]
    apply Ideal.mem_iInf.mpr
    intro i
    change runAut (e i) ↑v.resPrime.val ∈ v.asIdeal
    rw [map_natCast]
    exact v.resPrime_mem
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have hpos : 0 < Ideal.absNorm P := hn.symm ▸ pow_pos v.resPrime.property.pos _
  have hJU : Ideal.absNorm J = 1 := by
    apply Nat.mul_left_cancel hpos
    rw [← map_mul, ← hJ, Ideal.absNorm_span_natCast, hn, mul_one]
  rw [hJ, Ideal.absNorm_eq_one_iff.mp hJU, ← Ideal.one_eq_top, mul_one]

end TwoBand.Calibration.Period
