import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Uniform representatives for residue digits in §7.4

Reduce the coefficients of any lift in a fixed integral basis modulo
the rational integer p. For every ideal containing p this preserves
the residue and bounds the size at every embedding by a field constant
times p. The same choice works for a single factor and for completion.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period

open Real NumberField

variable {K : Type*} [Field K] [NumberField K] {I : Ideal (𝓞 K)}

/-- A lift in the coefficient box of the integral basis. -/
def digitRep (p : ℕ) (d : 𝓞 K ⧸ I) : 𝓞 K :=
  ∑ i, ((RingOfIntegers.basis K).repr (Quotient.out d) i % (p : ℤ)) •
    RingOfIntegers.basis K i

theorem digitRep_mk (p : ℕ) (hp : (p : 𝓞 K) ∈ I) (d : 𝓞 K ⧸ I) :
    Ideal.Quotient.mk I (digitRep p d) = d := by
  let B := RingOfIntegers.basis K
  have hz : (p : 𝓞 K ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  have hout : Ideal.Quotient.mk I (Quotient.out d) = d := Quotient.out_eq d
  refine Eq.trans ?_ hout
  conv_rhs => rw [← B.sum_repr (Quotient.out d)]
  rw [digitRep, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, Int.emod_def, sub_smul, mul_smul,
    zsmul_eq_mul _ (p : ℤ), Int.cast_natCast, hz, zero_mul, sub_zero]

/-- Every basis coefficient is an integer in [0,p). -/
theorem digitRep_coeff {p : ℕ} (hp : 0 < p) (d : 𝓞 K ⧸ I)
    (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
    0 ≤ (RingOfIntegers.basis K).repr (digitRep p d) i ∧
    (RingOfIntegers.basis K).repr (digitRep p d) i < (p : ℤ) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  rw [digitRep, (RingOfIntegers.basis K).repr_sum_self]
  exact ⟨Int.emod_nonneg _ hp'.ne', Int.emod_lt_of_pos _ hp'⟩

/-- A common embedding bound depending on the field alone. -/
def digitConstant (K : Type*) [Field K] [NumberField K] : ℝ :=
  max 1 (∑ σ : K →+* ℂ, ∑ i, ‖σ (RingOfIntegers.basis K i : K)‖)

theorem one_le_digitConstant (K : Type*) [Field K] [NumberField K] :
    1 ≤ digitConstant K := le_max_left _ _

theorem digitRep_bound {p : ℕ} (hp : 0 < p) (d : 𝓞 K ⧸ I) (σ : K →+* ℂ) :
    ‖σ (digitRep p d : K)‖ ≤ digitConstant K * p := by
  let B := RingOfIntegers.basis K
  have hσ : ∑ i, ‖σ (B i : K)‖ ≤ digitConstant K :=
    (Finset.single_le_sum (f := fun τ : K →+* ℂ => ∑ i, ‖τ (B i : K)‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ σ)).trans
        (le_max_right _ _)
  rw [mul_comm, RingOfIntegers.coe_eq_algebraMap, ← B.sum_repr (digitRep p d), map_sum, map_sum]
  apply le_trans (norm_sum_le _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg p))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_zsmul, map_zsmul, norm_zsmul ℂ, Complex.norm_intCast]
  obtain ⟨ha,hb⟩ := digitRep_coeff hp d i
  have hnonneg : (0 : ℝ) ≤ (B.repr (digitRep p d) i : ℝ) := by exact_mod_cast ha
  rw [abs_of_nonneg hnonneg]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb.le) (norm_nonneg _)

/-- The additive log-height contribution is uniformly bounded apart
from the log length of the step prime. -/
theorem digitRep_log {p : ℕ} (hp : 0 < p) (d : 𝓞 K ⧸ I) (σ : K →+* ℂ) :
    log (max 1 ‖σ (digitRep p d : K)‖) ≤ log (digitConstant K) + log (p : ℝ) := by
  have hC := one_le_digitConstant K
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rw [← log_mul (zero_lt_one.trans_le hC).ne' (zero_lt_one.trans_le hp').ne']
  exact log_le_log (zero_lt_one.trans_le (le_max_left _ _))
    (max_le (one_le_mul_of_one_le_of_one_le hC hp') (digitRep_bound hp d σ))

end TwoBand.Calibration.Period
