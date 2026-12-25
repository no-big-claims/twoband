import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne

/-!
Balanced generators for the runs of §7.4. Reduction by a unit places
the mixed embedding in the fundamental cone. Rescaling to norm one
then gives one uniform bound for all infinite places and all ideals.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period

open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

private lemma principal_mixed_norm (x : 𝓞 K) :
    mixedEmbedding.norm (mixedEmbedding K (x : K)) =
      (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Rat.cast_intCast, Int.cast_abs,
    Algebra.coe_norm_int, norm_eq_norm]

private lemma embedding_le_mixed (x : K) (σ : K →+* ℂ) :
    ‖σ x‖ ≤ ‖mixedEmbedding K x‖ := by
  rw [norm_eq_sup'_normAtPlace]
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (InfinitePlace.mk σ)))
  rw [normAtPlace_apply]
  exact le_rfl

/-- All principal ideals of positive norm admit generators bounded
at every embedding by a field constant times the degree root of
their absolute norm. -/
theorem balanced_generator (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ I : Ideal (𝓞 K), I.IsPrincipal → 0 < Ideal.absNorm I →
      ∃ π : 𝓞 K, I = Ideal.span {π} ∧ ∀ σ : K →+* ℂ,
        ‖σ (π : K)‖ ≤ C * (Ideal.absNorm I : ℝ) ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
  obtain ⟨C,hC⟩ := (isBounded_iff_forall_norm_le (E := mixedSpace K)).mp (isBounded_normLeOne K)
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro I hI hpos
  obtain ⟨a,ha⟩ := Submodule.IsPrincipal.principal I
  change I = Ideal.span {a} at ha
  have hp : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast hpos
  have hnorm : mixedEmbedding.norm (mixedEmbedding K (a : K)) ≠ 0 := by
    rw [principal_mixed_norm, ← ha]
    exact hp.ne'
  obtain ⟨u,hu⟩ := exists_unit_smul_mem hnorm
  let π := (u : 𝓞 K) * a
  have hπ : I = Ideal.span {π} := ha.trans (Ideal.span_singleton_mul_left_unit u.isUnit a).symm
  have hcone : mixedEmbedding K (π : K) ∈ fundamentalCone K := by
    rw [unitSMul_smul, ← map_mul] at hu
    exact hu
  let r := (Ideal.absNorm I : ℝ) ^ (Module.finrank ℚ K : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos hp _
  have hs : r⁻¹ • mixedEmbedding K (π : K) ∈ normLeOne K := by
    refine mem_normLeOne.mpr ⟨smul_mem_of_mem hcone (inv_ne_zero hr.ne'),?_⟩
    rw [mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr hr), inv_pow,
      principal_mixed_norm, ← hπ]
    unfold r
    rw [Real.rpow_inv_natCast_pow hp.le Module.finrank_pos.ne', inv_mul_cancel₀ hp.ne']
  have hb := hC _ hs
  rw [_root_.norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, inv_mul_eq_div] at hb
  refine ⟨π,hπ,fun σ => ?_⟩
  exact (embedding_le_mixed _ σ).trans ((div_le_iff₀ hr).mp (hb.trans (le_max_right _ _)))

/-- The upper log-plus estimate used for every multiplier in a run. -/
theorem balanced_log_generator (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Ideal (𝓞 K), I.IsPrincipal → 0 < Ideal.absNorm I →
      ∃ π : 𝓞 K, I = Ideal.span {π} ∧ ∀ σ : K →+* ℂ,
        Real.log (max 1 ‖σ (π : K)‖) ≤ C + Real.log (Ideal.absNorm I) / Module.finrank ℚ K := by
  obtain ⟨C,hC,h⟩ := balanced_generator K
  refine ⟨Real.log C, Real.log_nonneg hC, ?_⟩
  intro I hI hp
  obtain ⟨π,hπ,hb⟩ := h I hI hp
  refine ⟨π,hπ,fun σ => ?_⟩
  have hp₁ : (1 : ℝ) ≤ Ideal.absNorm I := by exact_mod_cast hp
  have hp₀ := zero_lt_one.trans_le hp₁
  have hroot := Real.one_le_rpow hp₁ (show 0 ≤ (Module.finrank ℚ K : ℝ)⁻¹ by positivity)
  have hlo := one_le_mul_of_one_le_of_one_le hC hroot
  have hu := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (max_le hlo (hb σ))
  rw [Real.log_mul (zero_lt_one.trans_le hC).ne' (zero_lt_one.trans_le hroot).ne',
    Real.log_rpow hp₀, mul_comm _ (Real.log _), ← div_eq_mul_inv] at hu
  exact hu

end TwoBand.Calibration.Period
