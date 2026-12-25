import TwoBand.Calibration.BalancedGenerator
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.Factorization
import OAI.NumberTheory.Transcendence.Arith.Place.Defs

/-!
A bounded auxiliary ideal for each ideal class, avoiding the primes of
a fixed integer. The avoidance step uses the two-generator property of
Dedekind domains. Applying it to a degree-one prime gives a multiplier
with a bounded extra norm factor, which need not equal one.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period

open NumberField Real OAI.NumberTheory.Transcendence.Arith
open scoped nonZeroDivisors Classical

variable {K : Type} [Field K] [NumberField K]

/-- A common rational prime divisor would give a maximal ideal
containing both the auxiliary ideal and the excluded integer. -/
private theorem norm_coprime {M : ℕ} {B : Ideal (𝓞 K)}
    (h : B ⊔ Ideal.span {(M : 𝓞 K)} = ⊤) : Nat.Coprime (Ideal.absNorm B) M := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨P,hP,hu,hB⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp B
    (hd.trans (Nat.gcd_dvd_left _ _))
  have hpm : (p : 𝓞 K) ∈ P := by
    have : (p : ℤ) ∈ P.under ℤ := by rw [hu]; exact Ideal.mem_span_singleton_self _
    simpa using this
  have hm : (M : 𝓞 K) ∈ P := by
    obtain ⟨r,hr⟩ := hd.trans (Nat.gcd_dvd_right _ _)
    rw [hr,Nat.cast_mul]
    exact P.mul_mem_right _ hpm
  apply hP.ne_top
  rw [← top_le_iff, ← h]
  exact sup_le (Ideal.dvd_iff_le.mp hB) (P.span_singleton_le_iff_mem.mpr hm)

/-- Generate the class inverse by choosing a single generator for
`A / M A`. Cancellation against `A` gives coprimality with `(M)`. -/
private theorem inverse_ideal (A : (Ideal (𝓞 K))⁰) (M : ℕ) (hM : 0 < M) :
    ∃ B : (Ideal (𝓞 K))⁰, ClassGroup.mk0 A * ClassGroup.mk0 B = 1 ∧
      Nat.Coprime (Ideal.absNorm B.val) M := by
  let J := Ideal.span {(M : 𝓞 K)}
  have hJ : J ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hM.ne')
  have ha := nonZeroDivisors.coe_ne_zero A
  have hex : ∃ x : 𝓞 K, x ≠ 0 ∧ A.val * J ⊔ Ideal.span {x} = A.val := by
    obtain ⟨x,hx⟩ := IsDedekindDomain.exists_sup_span_eq Ideal.mul_le_left (mul_ne_zero ha hJ)
    by_cases h : x = 0
    · rw [h, Ideal.span_singleton_zero, sup_bot_eq] at hx
      refine ⟨(Ideal.absNorm A.val : 𝓞 K),
        Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A).ne', ?_⟩
      rw [hx, sup_eq_left.mpr (A.val.span_singleton_le_iff_mem.mpr A.val.absNorm_mem)]
    · exact ⟨x,h,hx⟩
  obtain ⟨x,hx,hs⟩ := hex
  have hd : A.val ∣ Ideal.span {x} := Ideal.dvd_iff_le.mpr (le_sup_right.trans_eq hs)
  obtain ⟨B,hB⟩ := hd
  have hn : B ≠ 0 := fun h =>
    Ideal.span_singleton_eq_bot.not.mpr hx (hB.trans (by rw [h,mul_zero,Ideal.zero_eq_bot]))
  let B' : (Ideal (𝓞 K))⁰ := ⟨B,mem_nonZeroDivisors_of_ne_zero hn⟩
  refine ⟨B',?_,norm_coprime ?_⟩
  · rw [← map_mul,ClassGroup.mk0_eq_one_iff]
    exact ⟨x,hB.symm⟩
  · change B ⊔ J = ⊤
    rw [hB, ← Ideal.add_eq_sup, ← mul_add] at hs
    rw [sup_comm, ← Ideal.add_eq_sup, ← Ideal.one_eq_top]
    exact mul_left_cancel₀ ha (hs.trans (mul_one _).symm)

/-- Choose once per ideal class. The maximum over the class group
depends only on the field and the excluded integer. -/
theorem bounded_principalizer (K : Type) [Field K] [NumberField K] (M : ℕ) (hM : 0 < M) :
    ∃ C : ℕ, ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃ B : Ideal (𝓞 K),
      B ≠ ⊥ ∧ Ideal.absNorm B ≤ C ∧ Nat.Coprime (Ideal.absNorm B) M ∧ (I * B).IsPrincipal := by
  have ex (a : ClassGroup (𝓞 K)) :
      ∃ B : (Ideal (𝓞 K))⁰, a * ClassGroup.mk0 B = 1 ∧ Nat.Coprime (Ideal.absNorm B.val) M := by
    obtain ⟨A,rfl⟩ := ClassGroup.mk0_surjective a
    exact inverse_ideal A M hM
  choose B hB hc using ex
  refine ⟨Finset.univ.sup fun a => Ideal.absNorm (B a).val,?_⟩
  intro I hI
  let A : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hI⟩
  let a := ClassGroup.mk0 A
  refine ⟨(B a).val, nonZeroDivisors.coe_ne_zero _,
    Finset.le_sup (f := fun b => Ideal.absNorm (B b).val) (Finset.mem_univ a), hc a, ?_⟩
  apply (ClassGroup.mk0_eq_one_iff (A * B a).property).mp
  change ClassGroup.mk0 (A * B a) = 1
  rw [map_mul]
  exact hB a

/-- A uniform replacement for a generator at any degree-one place.
The absolute norm includes the extra factor `N`, uniformly bounded
and coprime to `M`. No principality of the place ideal is assumed. -/
theorem bounded_multiplier (K : Type) [Field K] [NumberField K] (M : ℕ) (hM : 0 < M) :
    ∃ (C : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ v : FinPlace K, v.f = 1 →
      ∃ (N : ℕ) (c : 𝓞 K), 0 < N ∧ N ≤ C ∧ N.Coprime M ∧
        (Algebra.norm ℤ c).natAbs = v.resPrime.val * N ∧ c ∈ v.asIdeal ∧
        c ∣ ((v.resPrime.val * N : ℕ) : 𝓞 K) ∧
        ∀ σ : K →+* ℂ, log (max 1 ‖σ (c : K)‖) ≤ D + log (v.resPrime.val : ℝ) / Module.finrank ℚ K := by
  obtain ⟨C,h⟩ := bounded_principalizer K M hM
  obtain ⟨D,hD,hg⟩ := balanced_log_generator K
  refine ⟨C, D + log (C : ℝ) / Module.finrank ℚ K,
    add_nonneg hD (div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)), ?_⟩
  intro v hf
  obtain ⟨B,hB,hC,hcop,hpr⟩ := h v.asIdeal v.ne_bot
  have hp := v.resPrime.property.pos
  have hN : 0 < Ideal.absNorm B :=
    Ideal.absNorm_pos_of_nonZeroDivisors ⟨B,mem_nonZeroDivisors_of_ne_zero hB⟩
  have he : Ideal.absNorm (v.asIdeal * B) = v.resPrime.val * Ideal.absNorm B := by
    rw [map_mul,v.absNorm_eq,hf,pow_one]
  obtain ⟨c,hc,hs⟩ := hg _ hpr (he.symm ▸ Nat.mul_pos hp hN)
  refine ⟨Ideal.absNorm B,c,hN,hC,hcop,?_,?_,?_,?_⟩
  · rw [← Ideal.absNorm_span_singleton, ← hc, he]
  · exact (hc.symm.le.trans Ideal.mul_le_left) (Ideal.mem_span_singleton_self c)
  · rw [← Ideal.mem_span_singleton, ← hc, ← he]
    exact Ideal.absNorm_mem _
  · intro σ
    have hp' : (0 : ℝ) < v.resPrime.val := by exact_mod_cast hp
    have hN' : (0 : ℝ) < Ideal.absNorm B := by exact_mod_cast hN
    have hl := log_le_log hN' (show (Ideal.absNorm B : ℝ) ≤ C by exact_mod_cast hC)
    apply le_trans (hs σ)
    rw [he,Nat.cast_mul,log_mul hp'.ne' hN'.ne',add_div,add_comm
      (log (v.resPrime.val : ℝ) / Module.finrank ℚ K), ← add_assoc]
    exact add_le_add_left (add_le_add_right
      (div_le_div_of_nonneg_right hl (Nat.cast_nonneg _)) _) _

end TwoBand.Calibration.Period
