import TwoBand.Height.CommonPartition
import TwoBand.Height.LocalLayers
import TwoBand.Height.MetricFlagAssembly
import TwoBand.Height.NullProfiles
import TwoBand.Height.PresentationBounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Core · Nested Two-Band Profiles, Partitions, and Archimedean / `C_p⁰` Comparison

Generic extraction of the nested two-band profile layer (`0 < a₁ ≤ a₂ ≤ b₂ ≤ b₁`):
- `NestedTwoBand`: nested intervals `I = [a₁, b₁)` and `J = [a₂, b₂)` (`aProfile = 1_I + 1_J`).
- `markOrders`, `markMass`, `C_P_diag`, `C_P_exact`, `D_P_max`, `Cp0_a`.
- `Partition` and `partition_exists`: simultaneous integer core partition of the trace profile
  and `markOrders` with arbitrary trace tolerance `|W_Q t| < ε`.
- Exact archimedean and `p`-adic contact comparison theorems:
  `C_P_form_le_C_P_diag`, `D_P_plus_eq_D_P_max`, `C_p0_aProfile_eq_Cp0_a`,
  `C_p0_aProfile_eq_zero_of_ratio_le`, `sum_orders_pieceMass_eq_markMass`.
- Generic step-profile utilities (`stepFn`, `W_Q_eq_explicit_of_isStepProfile`, `C_p0_scale`,
  `sum_R_slot_symTargetProfile`, `sum_R_slot_pkt_eq`, `sum_R2_slot_pkt_eq`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Core

open scoped BigOperators Classical Real
open MeasureTheory
open TwoBand.Height TwoBand.Archimedean

/-! ## Section 1 · Generic Step-Profile and Archimedean Kernel Identities -/

/-- The single-piece archimedean endpoint kernel `ℋ(u) = log(u/(u-1)) + log(u)/(u-1)`. -/
def H_arch (u : ℝ) : ℝ := Real.log (u / (u - 1)) + Real.log u / (u - 1)

lemma eulerMascheroniConstant_nonneg : 0 ≤ Real.eulerMascheroniConstant := by
  have hstep : ∀ n : ℕ, Real.log ((n + 1 : ℕ) : ℝ) ≤ (harmonic n : ℝ) := by
    intro n
    induction n with
    | zero => simp [harmonic]
    | succ m ih =>
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hlog : Real.log ((m + 1 + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
          ((m + 1 : ℕ) : ℝ)⁻¹ := by
        rw [← Real.log_div (by positivity) hm1.ne']
        have h1 : Real.log (((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
            ((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h2 : ((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [hm1.ne']; ring
        rwa [h2] at h1
      linarith
  refine ge_of_tendsto Real.tendsto_harmonic_sub_log ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log hn_pos (by push_cast; linarith)
  linarith [hstep n]

/-- Finite linear combination of half-open interval indicators. -/
def stepFn {N : ℕ} (ℓ r : Fin N → ℝ) (a : Fin N → ℝ) (u : ℝ) : ℝ :=
  ∑ i : Fin N, Set.indicator (Set.Ico (ℓ i) (r i)) (fun _ => a i) u

lemma isStepProfile_stepFn {N : ℕ} (ℓ r : Fin N → ℝ) (hpos : ∀ i, 0 < ℓ i)
    (hlt : ∀ i, ℓ i < r i) (a : Fin N → ℝ) :
    IsStepProfile (fun u => (stepFn ℓ r a u : ℂ)) := by
  have heq : (fun u => (stepFn ℓ r a u : ℂ)) =
      fun u => ∑ i : Fin N, (a i : ℂ) * Set.indicator (Set.Ico (ℓ i) (r i)) (fun _ => (1 : ℂ)) u := by
    ext u
    simp only [stepFn, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hu : u ∈ Set.Ico (ℓ i) (r i) <;> simp [hu]
  rw [heq]
  exact IsStepProfile.finset_sum Finset.univ fun i _ =>
    (IsStepProfile.indicator_Ico (hpos i) (hlt i) 1).smul (a i : ℂ)

lemma archSameInner_stepFn_re {N : ℕ} (ℓ r : Fin N → ℝ)
    (hpos : ∀ i, 0 < ℓ i) (hlt : ∀ i, ℓ i < r i)
    (hdisj : ∀ i j : Fin N, i ≠ j → r i ≤ ℓ j ∨ r j ≤ ℓ i) (a : Fin N → ℝ) :
    (1 / 2 : ℝ) * (archSameInner (fun u => (stepFn ℓ r a u : ℂ))
      (fun u => (stepFn ℓ r a u : ℂ))).re =
    (∑ i : Fin N, archDiagCoeff (ℓ i) (r i) * (a i) ^ 2) -
    (1 / 4 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
      if i = j then 0
      else a i * a j * sameKernel (recipBand (ℓ i) (r i) (hpos i) (hlt i))
                                  (recipBand (ℓ j) (r j) (hpos j) (hlt j)) := by
  let indC : Fin N → ℝ → ℂ := fun i => Set.indicator (Set.Ico (ℓ i) (r i)) (fun _ => (1 : ℂ))
  have hind_step : ∀ i, IsStepProfile (indC i) :=
    fun i => IsStepProfile.indicator_Ico (hpos i) (hlt i) 1
  have hfun : (fun u => (stepFn ℓ r a u : ℂ)) = fun u => ∑ i : Fin N, (a i : ℂ) * indC i u := by
    ext u
    simp only [stepFn, indC, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hu : u ∈ Set.Ico (ℓ i) (r i) <;> simp [hu]
  have hleft : ∀ (S : Finset (Fin N)) (f : ℝ → ℂ), IsStepProfile f →
      archSameInner (fun u => ∑ i ∈ S, (a i : ℂ) * indC i u) f =
        ∑ i ∈ S, (a i : ℂ) * archSameInner (indC i) f := by
    intro S f hf
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := archSameInner_smul_left (0 : ℂ) (fun _ => (0 : ℂ)) f
      simpa using this
    | @insert x S hx ih =>
      have hstepS : IsStepProfile (fun u => ∑ i ∈ S, (a i : ℂ) * indC i u) :=
        IsStepProfile.finset_sum S fun i _ => (hind_step i).smul _
      have heq : (fun u => ∑ i ∈ insert x S, (a i : ℂ) * indC i u) =
          fun u => (a x : ℂ) * indC x u + ∑ i ∈ S, (a i : ℂ) * indC i u := by
        ext u; exact Finset.sum_insert hx
      rw [heq, archSameInner_add_left ((hind_step x).smul _) hstepS hf,
        archSameInner_smul_left, ih, Finset.sum_insert hx]
  have hright : ∀ (i : Fin N) (S : Finset (Fin N)),
      archSameInner (indC i) (fun u => ∑ j ∈ S, (a j : ℂ) * indC j u) =
        ∑ j ∈ S, (a j : ℂ) * archSameInner (indC i) (indC j) := by
    intro i S
    rw [← archSameInner_conj_symm, hleft S (indC i) (hind_step i), star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      archSameInner_conj_symm, mul_comm]
  have hstep_all : IsStepProfile (fun u => ∑ i : Fin N, (a i : ℂ) * indC i u) :=
    IsStepProfile.finset_sum Finset.univ fun i _ => (hind_step i).smul _
  rw [hfun, hleft Finset.univ _ hstep_all]
  simp_rw [hright _ Finset.univ, Finset.mul_sum, Complex.re_sum]
  have hre : ∀ i j : Fin N,
      ((a i : ℂ) * ((a j : ℂ) * archSameInner (indC i) (indC j))).re =
        a i * a j * (archSameInner (indC i) (indC j)).re := fun i j => by
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  simp_rw [hre]
  have hdiag : ∀ i : Fin N,
      (archSameInner (indC i) (indC i)).re = 2 * archDiagCoeff (ℓ i) (r i) := fun i => by
    rw [archSameInner_indicator_Ico_self (hpos i) (hlt i), Complex.ofReal_re]
    unfold archDiagCoeff; ring
  have hoff : ∀ i j : Fin N, i ≠ j →
      (archSameInner (indC i) (indC j)).re =
        -(1 / 2 : ℝ) * sameKernel (recipBand (ℓ i) (r i) (hpos i) (hlt i))
                                  (recipBand (ℓ j) (r j) (hpos j) (hlt j)) := fun i j hij =>
    archSameInner_indicator_Ico_disjoint (hpos i) (hlt i) (hpos j) (hlt j) (hdisj i j hij)
  have hsplit : ∀ i : Fin N,
      (∑ j : Fin N, a i * a j * (archSameInner (indC i) (indC j)).re) =
        2 * archDiagCoeff (ℓ i) (r i) * (a i) ^ 2 -
        (1 / 2 : ℝ) * ∑ j : Fin N,
          if i = j then 0
          else a i * a j * sameKernel (recipBand (ℓ i) (r i) (hpos i) (hlt i))
                                      (recipBand (ℓ j) (r j) (hpos j) (hlt j)) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i]
    have herase : ∑ j ∈ Finset.univ.erase i, a i * a j * (archSameInner (indC i) (indC j)).re =
        -(1 / 2 : ℝ) * ∑ j : Fin N,
          if i = j then 0
          else a i * a j * sameKernel (recipBand (ℓ i) (r i) (hpos i) (hlt i))
                                      (recipBand (ℓ j) (r j) (hpos j) (hlt j)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [ite_eq_right hij, hoff i j hij]
      ring
    rw [herase]
    ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have h2 : ∑ i : Fin N, 2 * archDiagCoeff (ℓ i) (r i) * a i ^ 2 =
      2 * ∑ i : Fin N, archDiagCoeff (ℓ i) (r i) * a i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h2, ← Finset.mul_sum]
  have h3 : ∑ x : Fin N, ∑ x_1 : Fin N,
        (1 / 4 : ℝ) * (if x = x_1 then (0 : ℝ)
         else a x * a x_1 * sameKernel (recipBand (ℓ x) (r x) (hpos x) (hlt x))
                                       (recipBand (ℓ x_1) (r x_1) (hpos x_1) (hlt x_1))) =
      (1 / 4 : ℝ) * (∑ x : Fin N, ∑ x_1 : Fin N,
        if x = x_1 then (0 : ℝ)
        else a x * a x_1 * sameKernel (recipBand (ℓ x) (r x) (hpos x) (hlt x))
                                      (recipBand (ℓ x_1) (r x_1) (hpos x_1) (hlt x_1))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
  rw [h3]
  ring

lemma C_P_form_eq_half_archSameInner {N : ℕ} (P : CorePartition N) (a : Fin N → ℝ) :
    C_P_form P a (fun _ => ()) =
      (1 / 2 : ℝ) * (archSameInner (fun u => (stepFn P.ℓ P.r a u : ℂ))
        (fun u => (stepFn P.ℓ P.r a u : ℂ))).re := by
  rw [archSameInner_stepFn_re P.ℓ P.r P.ℓ_pos (fun i => (P.hcore i).2.1) P.hdisj a]
  unfold C_P_form
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [h]

lemma archDiagCoeff_eq_H_arch {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    archDiagCoeff a b =
      (1 / 2 : ℝ) *
        (intervalMass a b * H_arch (b / a) -
          (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) * intervalMass a b) := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hu : 1 < b / a := (one_lt_div ha).mpr hab
  have hmass : intervalMass a b = 1 / a - 1 / b := R_int_eq ha hb
  have hm_pos : 0 < 1 / a - 1 / b := sub_pos.mpr ((one_div_lt_one_div hb ha).mpr hab)
  have hratio : (b / a) / (b / a - 1) = (1 / a) / (1 / a - 1 / b) := by
    field_simp [ha.ne', hb.ne', hba.ne']
  have hlog1 : Real.log ((b / a) / (b / a - 1)) = Real.log (1 / a) - Real.log (1 / a - 1 / b) := by
    rw [hratio, Real.log_div (one_div_pos.mpr ha).ne' hm_pos.ne']
  have hlog2 : Real.log (b / a) = Real.log (1 / a) - Real.log (1 / b) := by
    rw [Real.log_div hb.ne' ha.ne', Real.log_div one_ne_zero ha.ne', Real.log_div one_ne_zero hb.ne',
      Real.log_one]
    ring
  have hcoeff : (1 / a - 1 / b) / (b / a - 1) = 1 / b := by
    field_simp [ha.ne', hb.ne', hba.ne']
  unfold archDiagCoeff H_arch
  rw [hmass, hlog1, hlog2]
  have hmul : (1 / a - 1 / b) * ((Real.log (1 / a) - Real.log (1 / b)) / (b / a - 1)) =
      (1 / b) * (Real.log (1 / a) - Real.log (1 / b)) := by
    rw [← mul_div_assoc, mul_comm (1 / a - 1 / b), mul_div_assoc, hcoeff]
    ring
  linarith [hmul]

lemma archDiagCoeff_le_half_H_arch {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    archDiagCoeff a b ≤ (1 / 2 : ℝ) * (intervalMass a b * H_arch (b / a)) := by
  rw [archDiagCoeff_eq_H_arch ha hab]
  have hmass_nn : 0 ≤ intervalMass a b := by
    rw [R_int_eq ha (ha.trans hab)]
    exact sub_nonneg.mpr ((one_div_le_one_div (ha.trans hab) ha).mpr hab.le)
  have hlog_nn : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hγ_nn : 0 ≤ Real.eulerMascheroniConstant := eulerMascheroniConstant_nonneg
  nlinarith

lemma archSumInner_stepFn_re {N : ℕ} (ℓ r : Fin N → ℝ)
    (hpos : ∀ i, 0 < ℓ i) (hlt : ∀ i, ℓ i < r i) (a : Fin N → ℝ) :
    (1 / 2 : ℝ) * (archSumInner (fun u => (stepFn ℓ r a u : ℂ))
      (fun u => (stepFn ℓ r a u : ℂ))).re =
    (1 / 4 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
      a i * a j * conjKernel (recipBand (ℓ i) (r i) (hpos i) (hlt i))
                             (recipBand (ℓ j) (r j) (hpos j) (hlt j)) := by
  let indC : Fin N → ℝ → ℂ := fun i => Set.indicator (Set.Ico (ℓ i) (r i)) (fun _ => (1 : ℂ))
  have hind_step : ∀ i, IsStepProfile (indC i) :=
    fun i => IsStepProfile.indicator_Ico (hpos i) (hlt i) 1
  have hfun : (fun u => (stepFn ℓ r a u : ℂ)) = fun u => ∑ i : Fin N, (a i : ℂ) * indC i u := by
    ext u
    simp only [stepFn, indC, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hu : u ∈ Set.Ico (ℓ i) (r i) <;> simp [hu]
  have hleft : ∀ (S : Finset (Fin N)) (f : ℝ → ℂ), IsStepProfile f →
      archSumInner (fun u => ∑ i ∈ S, (a i : ℂ) * indC i u) f =
        ∑ i ∈ S, (a i : ℂ) * archSumInner (indC i) f := by
    intro S f hf
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := archSumInner_smul_left (0 : ℂ) (fun _ => (0 : ℂ)) f
      simpa using this
    | @insert x S hx ih =>
      have hstepS : IsStepProfile (fun u => ∑ i ∈ S, (a i : ℂ) * indC i u) :=
        IsStepProfile.finset_sum S fun i _ => (hind_step i).smul _
      have heq : (fun u => ∑ i ∈ insert x S, (a i : ℂ) * indC i u) =
          fun u => (a x : ℂ) * indC x u + ∑ i ∈ S, (a i : ℂ) * indC i u := by
        ext u; exact Finset.sum_insert hx
      rw [heq, archSumInner_add_left ((hind_step x).smul _) hstepS hf,
        archSumInner_smul_left, ih, Finset.sum_insert hx]
  have hright : ∀ (i : Fin N) (S : Finset (Fin N)),
      archSumInner (indC i) (fun u => ∑ j ∈ S, (a j : ℂ) * indC j u) =
        ∑ j ∈ S, (a j : ℂ) * archSumInner (indC i) (indC j) := by
    intro i S
    rw [← archSumInner_conj_symm, hleft S (indC i) (hind_step i), star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      archSumInner_conj_symm, mul_comm]
  have hstep_all : IsStepProfile (fun u => ∑ i : Fin N, (a i : ℂ) * indC i u) :=
    IsStepProfile.finset_sum Finset.univ fun i _ => (hind_step i).smul _
  rw [hfun, hleft Finset.univ _ hstep_all]
  simp_rw [hright _ Finset.univ, Finset.mul_sum, Complex.re_sum]
  have hre : ∀ i j : Fin N,
      ((a i : ℂ) * ((a j : ℂ) * archSumInner (indC i) (indC j))).re =
        (1 / 2 : ℝ) * (a i * a j * conjKernel (recipBand (ℓ i) (r i) (hpos i) (hlt i))
                                              (recipBand (ℓ j) (r j) (hpos j) (hlt j))) := fun i j => by
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, archSumInner_indicator_Ico (hpos i) (hlt i) (hpos j) (hlt j)]
    ring
  simp_rw [hre, ← Finset.mul_sum]
  ring

lemma D_P_plus_eq_half_archSumInner {N : ℕ} (P : CorePartition N) (a : Fin N → ℝ) :
    D_P_plus P a =
      (1 / 2 : ℝ) * (archSumInner (fun u => (stepFn P.ℓ P.r a u : ℂ))
        (fun u => (stepFn P.ℓ P.r a u : ℂ))).re :=
  (archSumInner_stepFn_re P.ℓ P.r P.ℓ_pos (fun i => (P.hcore i).2.1) a).symm

/-- 1D reciprocal substitution `s = 1 / z`:
`∫ s in (1/b)..(1/a), g s = ∫ z in a..b, g (1 / z) / z^2`. -/
private lemma intervalIntegral_recip_sub {a b : ℝ} (ha : 0 < a) (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (1 / b) (1 / a))) :
    (∫ s in (1 / b)..(1 / a), g s) = ∫ z in a..b, g (1 / z) / z ^ 2 := by
  have hb : 0 < b := ha.trans hab
  have h1 : ∀ z ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => x⁻¹) (-(z ^ 2)⁻¹) z := by
    intro z hz
    rw [Set.uIcc_of_le hab.le] at hz
    have hz_ne : z ≠ 0 := (lt_of_lt_of_le ha hz.1).ne'
    simpa [sq] using hasDerivAt_inv hz_ne
  have hcont_deriv : ContinuousOn (fun z : ℝ => -(z ^ 2)⁻¹) (Set.uIcc a b) := by
    refine ContinuousOn.neg (ContinuousOn.inv₀ (continuousOn_pow 2) fun z hz => ?_)
    rw [Set.uIcc_of_le hab.le] at hz
    exact pow_ne_zero 2 (lt_of_lt_of_le ha hz.1).ne'
  have himage : (fun x : ℝ => x⁻¹) '' Set.uIcc a b ⊆ Set.Icc (1 / b) (1 / a) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Set.uIcc_of_le hab.le] at hz
    have hz_pos : 0 < z := lt_of_lt_of_le ha hz.1
    exact ⟨by simpa [one_div] using (inv_le_inv₀ hb hz_pos).mpr hz.2,
           by simpa [one_div] using (inv_le_inv₀ hz_pos ha).mpr hz.1⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv' h1 hcont_deriv (hg.mono himage)
  rw [intervalIntegral.integral_symm (b⁻¹) (a⁻¹)] at hsub
  dsimp only [Function.comp_def] at hsub
  simp only [one_div]
  have hneg : ∫ z in a..b, g z⁻¹ * -(z ^ 2)⁻¹ = -(∫ z in a..b, g z⁻¹ / z ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun z _ => by ring
  linarith [hsub, hneg]

lemma conjKernel_recipBand_eq_doubleIntegral {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) :
    conjKernel (recipBand a₁ b₁ ha₁ hab₁) (recipBand a₂ b₂ ha₂ hab₂) =
      ∫ z in a₁..b₁, ∫ z' in a₂..b₂, 1 / ((z + z') * z * z') := by
  have hb₁ : 0 < b₁ := ha₁.trans hab₁
  have hb₂ : 0 < b₂ := ha₂.trans hab₂
  rw [conjKernel_eq_doubleIntegral]
  simp only [recipBand]
  have hinner : ∀ s ∈ Set.Icc (1 / b₁) (1 / a₁),
      (∫ t in (1 / b₂)..(1 / a₂), (s + t)⁻¹) =
        ∫ z' in a₂..b₂, (s + 1 / z')⁻¹ / z' ^ 2 := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le (one_div_pos.mpr hb₁) hs.1
    refine intervalIntegral_recip_sub ha₂ hab₂ ?_
    refine ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun t ht => ?_
    exact (add_pos hs_pos (lt_of_lt_of_le (one_div_pos.mpr hb₂) ht.1)).ne'
  have hinner_closed : ∀ s ∈ Set.Icc (1 / b₁) (1 / a₁),
      (∫ t in (1 / b₂)..(1 / a₂), (s + t)⁻¹) =
        Real.log (s + 1 / a₂) - Real.log (s + 1 / b₂) := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le (one_div_pos.mpr hb₁) hs.1
    have hle2 : 1 / b₂ ≤ 1 / a₂ := (one_div_le_one_div hb₂ ha₂).mpr hab₂.le
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (s + t)) ?_ ?_
    · intro t ht
      rw [Set.uIcc_of_le hle2] at ht
      have hpos : 0 < s + t := add_pos hs_pos (lt_of_lt_of_le (one_div_pos.mpr hb₂) ht.1)
      have hd : HasDerivAt (fun t : ℝ => s + t) 1 t := (hasDerivAt_id t).const_add s
      simpa using hd.log hpos.ne'
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle2]
      refine ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun t ht => ?_
      exact (add_pos hs_pos (lt_of_lt_of_le (one_div_pos.mpr hb₂) ht.1)).ne'
  have houter_cont : ContinuousOn (fun s : ℝ => ∫ t in (1 / b₂)..(1 / a₂), (s + t)⁻¹)
      (Set.Icc (1 / b₁) (1 / a₁)) := by
    refine ContinuousOn.congr ?_ hinner_closed
    refine ContinuousOn.sub
      (ContinuousOn.log (continuousOn_id.add continuousOn_const) fun s hs =>
        (add_pos (lt_of_lt_of_le (one_div_pos.mpr hb₁) hs.1) (one_div_pos.mpr ha₂)).ne')
      (ContinuousOn.log (continuousOn_id.add continuousOn_const) fun s hs =>
        (add_pos (lt_of_lt_of_le (one_div_pos.mpr hb₁) hs.1) (one_div_pos.mpr hb₂)).ne')
  rw [intervalIntegral_recip_sub ha₁ hab₁ houter_cont]
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [Set.uIcc_of_le hab₁.le] at hz
  have hz_pos : 0 < z := lt_of_lt_of_le ha₁ hz.1
  have h1z_mem : 1 / z ∈ Set.Icc (1 / b₁) (1 / a₁) :=
    ⟨(one_div_le_one_div hb₁ hz_pos).mpr hz.2, (one_div_le_one_div hz_pos ha₁).mpr hz.1⟩
  rw [hinner (1 / z) h1z_mem, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun z' hz' => ?_
  rw [Set.uIcc_of_le hab₂.le] at hz'
  have hz'_pos : 0 < z' := lt_of_lt_of_le ha₂ hz'.1
  field_simp [hz_pos.ne', hz'_pos.ne', (add_pos hz_pos hz'_pos).ne']
  ring

/-- Explicit real expansion of `W_Q f` for any compactly supported real step profile `f`. -/
theorem W_Q_eq_explicit_of_isStepProfile {f : ℝ → ℝ}
    (hf : IsStepProfile (fun u => (f u : ℂ))) :
    W_Q f =
      A_real f + (B_int (fun u => (f u : ℂ))).re * (R_int (fun u => (f u : ℂ))).re -
        ∑' p : ℕ, if p.Prime then C_p0 p f else 0 := by
  let fC : ℝ → ℂ := fun u => (f u : ℂ)
  have hB_im : (B_int fC).im = 0 := by
    unfold B_int fC
    have heq : (fun u : ℝ => (f u : ℂ) / (u : ℂ)) = fun u : ℝ => ((f u / u : ℝ) : ℂ) := by
      ext u; push_cast; rfl
    rw [heq, integral_complex_ofReal, Complex.ofReal_im]
  have hR_im : (R_int fC).im = 0 := by
    unfold R_int fC
    have heq : (fun u : ℝ => (f u : ℂ) / (u : ℂ) ^ 2) = fun u : ℝ => ((f u / u ^ 2 : ℝ) : ℂ) := by
      ext u; push_cast; rfl
    rw [heq, integral_complex_ofReal, Complex.ofReal_im]
  obtain ⟨a, b, _, ha, hab, _, hsupp, _⟩ := hf.exists_support_bounds
  have hK_zero : ∀ {y : ℝ}, b / a ≤ y → K_corr fC fC y = 0 := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le (div_pos (ha.trans hab) ha) hy
    unfold K_corr
    refine setIntegral_eq_zero_of_forall_eq_zero fun u _ => ?_
    by_cases hu_mem : u ∈ Set.Ico a b
    · have huy : u / y ∉ Set.Ico a b := fun h => by
        have h1 : a * y ≤ u := (le_div_iff₀ hy_pos).mp h.1
        have h2 : b ≤ y * a := (div_le_iff₀ ha).mp hy
        linarith [hu_mem.2]
      simp only [fC]
      rw [hsupp (u / y) huy, zero_mul, zero_div]
    · simp only [fC]
      rw [hsupp u hu_mem, star_zero, mul_zero, zero_div]
  have hCp0_zero : ∀ p : ℕ, b / a ≤ (p : ℝ) → C_p0_inner p fC fC = 0 := by
    intro p hp
    unfold C_p0_inner
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      have : 1 < b / a := (one_lt_div ha).mpr hab
      linarith
    have htsum : (∑' j : ℕ, (1 / 2 : ℂ) *
        (K_corr fC fC ((p : ℝ) ^ (j + 1)) + star (K_corr fC fC ((p : ℝ) ^ (j + 1))))) = 0 := by
      have hzero : ∀ j : ℕ, (1 / 2 : ℂ) *
          (K_corr fC fC ((p : ℝ) ^ (j + 1)) + star (K_corr fC fC ((p : ℝ) ^ (j + 1)))) = 0 := by
        intro j
        have hpow : b / a ≤ (p : ℝ) ^ (j + 1) := by
          calc b / a ≤ (p : ℝ) := hp
            _ = (p : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (p : ℝ) ^ (j + 1) := pow_le_pow_right₀ hp1 (Nat.succ_pos j)
        rw [hK_zero hpow, star_zero, add_zero, mul_zero]
      simp_rw [hzero, tsum_zero]
    rw [htsum, mul_zero]
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (b / a)
  have hsummable : Summable (fun p : ℕ => if p.Prime then C_p0_inner p fC fC else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.range P₀) fun p hp => ?_
    have hge : P₀ ≤ p := not_lt.mp (Finset.mem_range.not.mp hp)
    have hba : b / a ≤ (p : ℝ) := hP₀.le.trans (Nat.cast_le.mpr hge)
    split_ifs
    · exact hCp0_zero p hba
    · rfl
  unfold W_Q W_Q_inner A_real C_p0
  change (A_real_inner fC fC +
    (1 / 2 : ℂ) * (B_int fC * star (R_int fC) + R_int fC * star (B_int fC)) -
    ∑' p : ℕ, if p.Prime then C_p0_inner p fC fC else 0).re = _
  rw [Complex.sub_re, Complex.add_re]
  have hBR : ((1 / 2 : ℂ) * (B_int fC * star (R_int fC) + R_int fC * star (B_int fC))).re =
      (B_int fC).re * (R_int fC).re := by
    simp [Complex.mul_re, Complex.add_re, hB_im, hR_im]
    ring
  have htsum_re : (∑' p : ℕ, if p.Prime then C_p0_inner p fC fC else 0).re =
      ∑' p : ℕ, if p.Prime then (C_p0_inner p fC fC).re else 0 := by
    rw [Complex.re_tsum hsummable]
    refine tsum_congr fun p => ?_
    split_ifs <;> simp
  rw [hBR, htsum_re]

lemma C_p0_scale (p : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    C_p0 p (fun u => c * f u) = c ^ 2 * C_p0 p f := by
  unfold C_p0 C_p0_inner
  have hK : ∀ y : ℝ, K_corr (fun u => ((c * f u : ℝ) : ℂ)) (fun u => ((c * f u : ℝ) : ℂ)) y =
      ((c ^ 2 : ℝ) : ℂ) * K_corr (fun u => (f u : ℂ)) (fun u => (f u : ℂ)) y := fun y => by
    unfold K_corr
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [Complex.ofReal_mul, star_mul', Complex.star_def, Complex.conj_ofReal, sq]
    ring
  simp_rw [hK]
  have hterm : ∀ j : ℕ,
      (1 / 2 : ℂ) * (((c ^ 2 : ℝ) : ℂ) * K_corr (fun u => (f u : ℂ)) (fun u => (f u : ℂ)) ((p : ℝ) ^ (j + 1)) +
        star (((c ^ 2 : ℝ) : ℂ) * K_corr (fun u => (f u : ℂ)) (fun u => (f u : ℂ)) ((p : ℝ) ^ (j + 1)))) =
      ((c ^ 2 : ℝ) : ℂ) * ((1 / 2 : ℂ) *
        (K_corr (fun u => (f u : ℂ)) (fun u => (f u : ℂ)) ((p : ℝ) ^ (j + 1)) +
          star (K_corr (fun u => (f u : ℂ)) (fun u => (f u : ℂ)) ((p : ℝ) ^ (j + 1))))) := fun j => by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    ring
  simp_rw [hterm, tsum_mul_left]
  rw [← mul_assoc, mul_comm ((Real.log p : ℝ) : ℂ), mul_assoc, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Conservation of integrated linear order `R_slot` across symmetric target profiles. -/
lemma sum_R_slot_symTargetProfile (F : CyclotomicFieldData) {N : ℕ} (P : CorePartition N)
    (t a : Fin N → ℕ) (m : ℕ) :
    ∑ k : Fin (2 * m + 1), R_slot F (symTargetProfile F P t a m k) =
      (Fintype.card F.G : ℝ) * (symRank (2 * m) : ℝ) *
        ((2 * m : ℝ) * (R_int (fun u => (SymPresentationResult.traceStep P t u : ℂ))).re) := by
  have hsum_k : ∀ (g : F.G) (u : ℝ),
      ∑ k : Fin (2 * m + 1), symTargetProfile F P t a m k g u =
        (symRank (2 * m) : ℝ) * (2 * m : ℝ) * SymPresentationResult.traceStep P t u := by
    intro g u
    unfold symTargetProfile slotProfileOfPieces SymPresentationResult.traceStep
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hu : u ∈ Set.Ico (P.ℓ i) (P.r i)
    · simp only [Set.indicator_of_mem hu]
      have hzero : ∑ k : Fin (2 * m + 1), ((k.val : ℝ) - (m : ℝ)) = 0 := by
        have htri : ∑ k : Fin (2 * m + 1), (k.val : ℝ) = (2 * m + 1 : ℝ) * (m : ℝ) := by
          have hnat : 2 * ∑ k ∈ Finset.range (2 * m + 1), k = (2 * m) * (2 * m + 1) := by
            have h1 := Finset.sum_range_id_mul_two (2 * m + 1)
            have h2 : 2 * m + 1 - 1 = 2 * m := by omega
            rw [h2] at h1
            linarith
          have hreal : (2 : ℝ) * ∑ k : Fin (2 * m + 1), (k.val : ℝ) = (2 * m : ℝ) * (2 * m + 1 : ℝ) := by
            rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (k : ℝ)) (2 * m + 1)]
            have hc := congrArg (Nat.cast (R := ℝ)) hnat
            push_cast at hc
            exact hc
          linarith
        rw [Finset.sum_sub_distrib, htri, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hzero, zero_mul, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, symRank]
      push_cast; ring
    · simp [Set.indicator_of_notMem hu]
  have hR_step : ∀ {f : ℝ → ℝ}, IsRealStepProfile f →
      IntegrableOn (fun u : ℝ => f u / u ^ 2) (Set.Ioi 0) volume := by
    intro f hf
    have h1 := hf.toComplex.integrableOn_mellin 1
    have heq : (fun u : ℝ => ((f u / u ^ 2 : ℝ) : ℂ)) =
        fun u : ℝ => (f u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - 1) := by
      ext u
      rw [show (-(1 : ℂ) - 1) = (-2 : ℤ) by norm_num, Complex.cpow_intCast, zpow_neg, zpow_two,
        Complex.ofReal_div, Complex.ofReal_pow, div_eq_mul_inv, sq]
    have h2 : IntegrableOn (fun u : ℝ => ((f u / u ^ 2 : ℝ) : ℂ)) (Set.Ioi 0) volume := by
      rwa [heq]
    exact h2.re
  have hR_real : ∀ (f : ℝ → ℝ),
      (R_int (fun u => (f u : ℂ))).re = ∫ u in Set.Ioi (0 : ℝ), f u / u ^ 2 := fun f => by
    unfold R_int
    have heq : (fun u : ℝ => (f u : ℂ) / (u : ℂ) ^ 2) = fun u : ℝ => ((f u / u ^ 2 : ℝ) : ℂ) := by
      ext u; push_cast; rfl
    rw [heq, integral_complex_ofReal, Complex.ofReal_re]
  unfold R_slot
  rw [Finset.sum_comm]
  have hinner : ∀ g : F.G,
      ∑ k : Fin (2 * m + 1), (R_int (fun u => (symTargetProfile F P t a m k g u : ℂ))).re =
        (symRank (2 * m) : ℝ) * ((2 * m : ℝ) *
          (R_int (fun u => (SymPresentationResult.traceStep P t u : ℂ))).re) := by
    intro g
    simp_rw [hR_real]
    rw [← integral_finsetSum _ fun k _ => hR_step ((isRealSlotStepProfile_symTargetProfile F P t a m k) g)]
    have hrew : (fun u : ℝ => ∑ k : Fin (2 * m + 1), symTargetProfile F P t a m k g u / u ^ 2) =
        fun u : ℝ => ((symRank (2 * m) : ℝ) * (2 * m : ℝ)) *
          (SymPresentationResult.traceStep P t u / u ^ 2) := by
      ext u
      rw [← Finset.sum_div, hsum_k g u]
      ring
    rw [hrew, integral_const_mul]
    ring
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Conservation of integrated linear order `R_slot` across packet, symmetric, and scalar blocks. -/
lemma sum_R_slot_pkt_eq {F : CyclotomicFieldData} {N m J₀ K : ℕ} {P : CorePartition N}
    {t a b : Fin N → ℕ} {Cls : Type} [DecidableEq Cls] {cls : F.G × Fin N → Cls}
    (pres : SymPresentationResult F P t a b cls m J₀ K) :
    ∑ j : pres.ιP, R_slot F (pres.q_pkt j) =
      (Fintype.card F.G : ℝ) * (symRank (2 * m) : ℝ) *
        ((2 * m : ℝ) * (R_int (fun u => (SymPresentationResult.traceStep P t u : ℂ))).re) +
      ∑ h : pres.ιH, R_slot F (pres.q_sc h) := by
  have hR_step : ∀ {f : ℝ → ℝ}, IsRealStepProfile f →
      IntegrableOn (fun u : ℝ => f u / u ^ 2) (Set.Ioi 0) volume := by
    intro f hf
    have h1 := hf.toComplex.integrableOn_mellin 1
    have heq : (fun u : ℝ => ((f u / u ^ 2 : ℝ) : ℂ)) =
        fun u : ℝ => (f u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - 1) := by
      ext u
      rw [show (-(1 : ℂ) - 1) = (-2 : ℤ) by norm_num, Complex.cpow_intCast, zpow_neg, zpow_two,
        Complex.ofReal_div, Complex.ofReal_pow, div_eq_mul_inv, sq]
    exact (heq ▸ h1).re
  have hR_real : ∀ (f : ℝ → ℝ),
      (R_int (fun u => (f u : ℂ))).re = ∫ u in Set.Ioi (0 : ℝ), f u / u ^ 2 := fun f => by
    unfold R_int
    have heq : (fun u : ℝ => (f u : ℂ) / (u : ℂ) ^ 2) = fun u : ℝ => ((f u / u ^ 2 : ℝ) : ℂ) := by
      ext u; push_cast; rfl
    rw [heq, integral_complex_ofReal, Complex.ofReal_re]
  rw [← sum_R_slot_symTargetProfile F P t a m]
  unfold R_slot
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin (2 * m + 1))),
    Finset.sum_comm (s := Finset.univ (α := pres.ιH)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp_rw [hR_real]
  rw [← integral_finsetSum _ fun j _ => hR_step (pres.hpkt_step j g),
    ← integral_finsetSum _ fun k _ => hR_step (isRealSlotStepProfile_symTargetProfile F P t a m k g),
    ← integral_finsetSum _ fun h _ => hR_step (pres.hq_sc_step h g),
    ← integral_add
      (integrable_finsetSum _ fun k _ => hR_step (isRealSlotStepProfile_symTargetProfile F P t a m k g))
      (integrable_finsetSum _ fun h _ => hR_step (pres.hq_sc_step h g))]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [← Finset.sum_div, ← add_div, pres.hsum_ord g u]

/-- Conservation of squared order mass `R2_slot` across packet, symmetric, and scalar blocks. -/
lemma sum_R2_slot_pkt_eq {F : CyclotomicFieldData} {N m J₀ K : ℕ} {P : CorePartition N}
    {t a b : Fin N → ℕ} {Cls : Type} [DecidableEq Cls] {cls : F.G × Fin N → Cls}
    (pres : SymPresentationResult F P t a b cls m J₀ K) :
    ∑ j : pres.ιP, R2_slot F (pres.q_pkt j) =
      (Fintype.card F.G : ℝ) *
        (∑ k : Fin (2 * m + 1),
          (R_int (fun u => ((symTargetProfile F P t a m k 1 u ^ 2 : ℝ) : ℂ))).re) +
      ∑ h : pres.ιH, R2_slot F (pres.q_sc h) := by
  have hR_step_sq : ∀ {f : ℝ → ℝ}, IsRealStepProfile f →
      IntegrableOn (fun u : ℝ => f u ^ 2 / u ^ 2) (Set.Ioi 0) volume := by
    intro f hf
    obtain ⟨a, b, M_bd, ha, hab, _, hsupp, hbdd⟩ := hf.toComplex.exists_support_bounds
    have hmeas_f : AEStronglyMeasurable (fun u : ℝ => f u / u ^ 2) (volume.restrict (Set.Ioi 0)) := by
      have h1 := hf.toComplex.integrableOn_mellin 1
      have heq : (fun u : ℝ => ((f u / u ^ 2 : ℝ) : ℂ)) =
          fun u : ℝ => (f u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - 1) := by
        ext u
        rw [show (-(1 : ℂ) - 1) = (-2 : ℤ) by norm_num, Complex.cpow_intCast, zpow_neg, zpow_two,
          Complex.ofReal_div, Complex.ofReal_pow, div_eq_mul_inv]
        ring
      exact (heq ▸ h1).re.aestronglyMeasurable
    have hmeas_sq : AEStronglyMeasurable (fun u : ℝ => f u ^ 2 / u ^ 2) (volume.restrict (Set.Ioi 0)) := by
      have hrew : (fun u : ℝ => f u ^ 2 / u ^ 2) =
          fun u : ℝ => (f u / u ^ 2) * (f u / u ^ 2) * u ^ 2 := by
        ext u
        by_cases hu : u = 0
        · subst hu; simp
        · field_simp
      rw [hrew]
      exact (hmeas_f.mul hmeas_f).mul (continuous_pow 2).aestronglyMeasurable
    have hdom_int : IntegrableOn
        (fun u : ℝ => (Set.Ico a b).indicator (fun _ => M_bd ^ 2 / a ^ 2) u) (Set.Ioi 0) volume :=
      (integrableOn_indicator_iff measurableSet_Ico).mpr
        (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne)
          |>.mono_set Set.inter_subset_left)
    refine hdom_int.mono' hmeas_sq (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Set.Ico a b
    · rw [Set.indicator_of_mem hu, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hf_le : |f u| ≤ M_bd := by simpa [Complex.norm_real] using hbdd u
      have hsq_le : f u ^ 2 ≤ M_bd ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hf_le 2
      have ha_le_u : a ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ ha.le hu.1 2
      exact div_le_div₀ (sq_nonneg M_bd) hsq_le (sq_pos_of_pos ha) ha_le_u
    · have hf0 : f u = 0 := Complex.ofReal_eq_zero.mp (hsupp u hu)
      simp [Set.indicator_of_notMem hu, hf0]
  have hR_real : ∀ (f : ℝ → ℝ),
      (R_int (fun u => ((f u ^ 2 : ℝ) : ℂ))).re = ∫ u in Set.Ioi (0 : ℝ), f u ^ 2 / u ^ 2 :=
    fun f => by
      unfold R_int
      have heq : (fun u : ℝ => ((f u ^ 2 : ℝ) : ℂ) / (u : ℂ) ^ 2) =
          fun u : ℝ => ((f u ^ 2 / u ^ 2 : ℝ) : ℂ) := by
        ext u; push_cast; rfl
      rw [heq, integral_complex_ofReal, Complex.ofReal_re]
  have hsym_indep : ∀ (k : Fin (2 * m + 1)) (g : F.G) (u : ℝ),
      symTargetProfile F P t a m k g u = symTargetProfile F P t a m k 1 u := fun _ _ _ => rfl
  have hsym_sum :
      (Fintype.card F.G : ℝ) *
        (∑ k : Fin (2 * m + 1),
          (R_int (fun u => ((symTargetProfile F P t a m k 1 u ^ 2 : ℝ) : ℂ))).re) =
      ∑ g : F.G, ∑ k : Fin (2 * m + 1),
        (R_int (fun u => ((symTargetProfile F P t a m k g u ^ 2 : ℝ) : ℂ))).re := by
    simp_rw [hsym_indep, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsym_sum]
  unfold R2_slot
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := pres.ιH)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp_rw [hR_real]
  rw [← integral_finsetSum _ fun j _ => hR_step_sq (pres.hpkt_step j g),
    ← integral_finsetSum _ fun k _ => hR_step_sq (isRealSlotStepProfile_symTargetProfile F P t a m k g),
    ← integral_finsetSum _ fun h _ => hR_step_sq (pres.hq_sc_step h g),
    ← integral_add
      (integrable_finsetSum _ fun k _ => hR_step_sq (isRealSlotStepProfile_symTargetProfile F P t a m k g))
      (integrable_finsetSum _ fun h _ => hR_step_sq (pres.hq_sc_step h g))]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [← Finset.sum_div, ← add_div]
  have hsq_id := pres.hsum_test_zero g u (fun x => x ^ 2) (by norm_num)
  rw [hsq_id]

/-! ## Section 2 · `NestedTwoBand` Structure and Profile Definitions -/

/-- A nested pair of positive bands `J = [a₂, b₂) ⊆ I = [a₁, b₁)` with `0 < a₁ ≤ a₂ ≤ b₂ ≤ b₁`.
Degenerate endpoints (`a₁ = a₂`, `a₂ = b₂`, or `b₂ = b₁`) are permitted; in particular `a₂ = b₂`
recovers a single-band profile `1_{[a₁, b₁)}`. -/
structure NestedTwoBand where
  a₁ : ℝ
  a₂ : ℝ
  b₂ : ℝ
  b₁ : ℝ
  ha₁ : 0 < a₁
  h12 : a₁ ≤ a₂
  h22 : a₂ ≤ b₂
  h21 : b₂ ≤ b₁

namespace NestedTwoBand

variable (B : NestedTwoBand)

lemma ha₂ : 0 < B.a₂ := B.ha₁.trans_le B.h12
lemma hb₂ : 0 < B.b₂ := B.ha₂.trans_le B.h22
lemma hb₁ : 0 < B.b₁ := B.hb₂.trans_le B.h21
lemma h11 : B.a₁ ≤ B.b₁ := B.h12.trans (B.h22.trans B.h21)

/-- The nested two-band real profile `a = 1_{[a₁, b₁)} + 1_{[a₂, b₂)}`. -/
def aProfile (z : ℝ) : ℝ :=
  Set.indicator (Set.Ico B.a₁ B.b₁) (fun _ => (1 : ℝ)) z +
  Set.indicator (Set.Ico B.a₂ B.b₂) (fun _ => (1 : ℝ)) z

lemma aProfile_nonneg (z : ℝ) : 0 ≤ B.aProfile z :=
  add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) z)
    (Set.indicator_nonneg (fun _ _ => zero_le_one) z)

lemma aProfile_le_two (z : ℝ) : B.aProfile z ≤ 2 := by
  unfold aProfile
  have h1 : Set.indicator (Set.Ico B.a₁ B.b₁) (fun _ => (1 : ℝ)) z ≤ 1 := by
    by_cases h : z ∈ Set.Ico B.a₁ B.b₁ <;> simp [h]
  have h2 : Set.indicator (Set.Ico B.a₂ B.b₂) (fun _ => (1 : ℝ)) z ≤ 1 := by
    by_cases h : z ∈ Set.Ico B.a₂ B.b₂ <;> simp [h]
  linarith

lemma aProfile_eq_zero_of_not_mem_I {z : ℝ} (hz : z ∉ Set.Ico B.a₁ B.b₁) :
    B.aProfile z = 0 := by
  have hzJ : z ∉ Set.Ico B.a₂ B.b₂ := fun h =>
    hz ⟨B.h12.trans h.1, h.2.trans_le B.h21⟩
  simp [aProfile, hz, hzJ]

lemma aProfile_mul_shift_le {q : ℝ} (hq : 1 ≤ q) (z : ℝ) :
    B.aProfile z * B.aProfile (z / q) ≤
      Set.indicator (Set.Ico (B.a₁ * q) B.b₁) (fun _ => (4 : ℝ)) z := by
  have hq_pos : 0 < q := by linarith
  by_cases hz : z ∈ Set.Ico (B.a₁ * q) B.b₁
  · rw [Set.indicator_of_mem hz]
    have h1 := B.aProfile_nonneg z
    have h2 := B.aProfile_nonneg (z / q)
    have h3 := B.aProfile_le_two z
    have h4 := B.aProfile_le_two (z / q)
    nlinarith
  · rw [Set.indicator_of_notMem hz]
    have hzero : B.aProfile z * B.aProfile (z / q) = 0 := by
      simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at hz
      rcases hz with hlt | hge
      · have hzq : z / q < B.a₁ := (div_lt_iff₀ hq_pos).mpr hlt
        rw [B.aProfile_eq_zero_of_not_mem_I (fun h => absurd h.1 (not_le.mpr hzq)), mul_zero]
      · rw [B.aProfile_eq_zero_of_not_mem_I (fun h => absurd h.2 (not_lt.mpr hge)), zero_mul]
    rw [hzero]

lemma aProfile_mul_shift_eq_zero {q : ℝ} (hq : B.b₁ / B.a₁ ≤ q) (z : ℝ) :
    B.aProfile z * B.aProfile (z / q) = 0 := by
  have h1le : (1 : ℝ) ≤ B.b₁ / B.a₁ := (one_le_div B.ha₁).mpr B.h11
  have h1 := B.aProfile_mul_shift_le (h1le.trans hq) z
  have hnn : 0 ≤ B.aProfile z * B.aProfile (z / q) :=
    mul_nonneg (B.aProfile_nonneg z) (B.aProfile_nonneg _)
  have hba : B.b₁ ≤ B.a₁ * q := by
    have := (div_le_iff₀ B.ha₁).mp hq
    linarith
  have hempty : z ∉ Set.Ico (B.a₁ * q) B.b₁ := fun h => by linarith [h.1, h.2]
  rw [Set.indicator_of_notMem hempty] at h1
  linarith

/-- The two overlapping unit layers as a natural-valued profile. -/
def markOrders (u : ℝ) : ℕ :=
  (if u ∈ Set.Ico B.a₁ B.b₁ then 1 else 0) +
  (if u ∈ Set.Ico B.a₂ B.b₂ then 1 else 0)

lemma markOrders_real (u : ℝ) : (B.markOrders u : ℝ) = B.aProfile u := by
  simp [aProfile, markOrders, Set.indicator]

private lemma isStepProfile_indicator_Ico_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (c : ℂ) :
    IsStepProfile (Set.indicator (Set.Ico a b) (fun _ => c)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have : Set.indicator (Set.Ico a a) (fun _ => c) = fun _ => 0 := by
      ext u; simp
    rw [this]; exact IsStepProfile.zero
  · exact IsStepProfile.indicator_Ico ha hlt c

lemma markOrders_step : IsNatStepProfile B.markOrders := by
  unfold IsNatStepProfile
  have hfun : (fun u => (B.markOrders u : ℂ)) =
      fun u => Set.indicator (Set.Ico B.a₁ B.b₁) (fun _ => (1 : ℂ)) u +
               Set.indicator (Set.Ico B.a₂ B.b₂) (fun _ => (1 : ℂ)) u := by
    ext u; simp [markOrders, Set.indicator]
  rw [hfun]
  exact (isStepProfile_indicator_Ico_le B.ha₁ B.h11 1).add
    (isStepProfile_indicator_Ico_le B.ha₂ B.h22 1)

/-- Total `dz / z²` mass of the two bands `R(I) + R(J)`. -/
def markMass : ℝ := intervalMass B.a₁ B.b₁ + intervalMass B.a₂ B.b₂

lemma markMass_nonneg : 0 ≤ B.markMass := by
  unfold markMass
  rw [R_int_eq B.ha₁ B.hb₁, R_int_eq B.ha₂ B.hb₂]
  have h1 : 1 / B.b₁ ≤ 1 / B.a₁ := (one_div_le_one_div B.hb₁ B.ha₁).mpr B.h11
  have h2 : 1 / B.b₂ ≤ 1 / B.a₂ := (one_div_le_one_div B.hb₂ B.ha₂).mpr B.h22
  linarith

/-- Diagonal upper bound for the archimedean form `C_P` on the three disjoint pieces
`[a₁, a₂)` (order 1), `[a₂, b₂)` (order 2), `[b₂, b₁)` (order 1). -/
def C_P_diag : ℝ :=
  (1 / 2 : ℝ) *
    (intervalMass B.a₁ B.a₂ * H_arch (B.a₂ / B.a₁) +
     4 * intervalMass B.a₂ B.b₂ * H_arch (B.b₂ / B.a₂) +
     intervalMass B.b₂ B.b₁ * H_arch (B.b₁ / B.b₂))

/-- Diagonal archimedean form `C_P` including the negative Euler-Mascheroni / `log(2π)` shift. -/
def C_P_exact : ℝ :=
  B.C_P_diag - (1 / 2 : ℝ) * (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) *
    (intervalMass B.a₁ B.b₁ + 3 * intervalMass B.a₂ B.b₂)

lemma C_P_exact_le_diag : B.C_P_exact ≤ B.C_P_diag := by
  unfold C_P_exact
  have hm1 : 0 ≤ intervalMass B.a₁ B.b₁ := by
    rw [R_int_eq B.ha₁ B.hb₁]
    exact sub_nonneg.mpr ((one_div_le_one_div B.hb₁ B.ha₁).mpr B.h11)
  have hm2 : 0 ≤ intervalMass B.a₂ B.b₂ := by
    rw [R_int_eq B.ha₂ B.hb₂]
    exact sub_nonneg.mpr ((one_div_le_one_div B.hb₂ B.ha₂).mpr B.h22)
  have hlog : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hγ := eulerMascheroniConstant_nonneg
  nlinarith

/-- Worst-sign (`+1`) reflected archimedean double integral `D_P` on `[a₁, b₁]²`. -/
def D_P_max : ℝ :=
  (1 / 4 : ℝ) *
    ∫ z in B.a₁..B.b₁,
      ∫ z' in B.a₁..B.b₁, B.aProfile z * B.aProfile z' / ((z + z') * z * z')

/-- Truncated finite `p`-adic contact sum `C_p^0(a)` on `[p^{-N}, p^{N+1}]`. -/
def Cp0_a (p : Nat.Primes) (N : ℕ) : ℝ :=
  Real.log p.val * ∑ k ∈ Finset.Icc 1 (2 * N),
    ∫ z in ((p.val : ℝ) ^ (-(N : ℤ)))..((p.val : ℝ) ^ ((N : ℤ) + 1)),
      B.aProfile z * B.aProfile (z / (p.val : ℝ) ^ k) / z ^ 2

theorem Cp0_a_eq_zero_of_ratio_le {p : Nat.Primes} (hp : B.b₁ / B.a₁ ≤ (p.val : ℝ)) (N : ℕ) :
    B.Cp0_a p N = 0 := by
  unfold Cp0_a
  have hsum0 : (∑ k ∈ Finset.Icc 1 (2 * N),
      ∫ z in ((p.val : ℝ) ^ (-(N : ℤ)))..((p.val : ℝ) ^ ((N : ℤ) + 1)),
        B.aProfile z * B.aProfile (z / (p.val : ℝ) ^ k) / z ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hp1 : (1 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_lt.le
    have hq : B.b₁ / B.a₁ ≤ (p.val : ℝ) ^ k :=
      hp.trans ((pow_one (p.val : ℝ)).symm.trans_le (pow_le_pow_right₀ hp1 hk1))
    have hzero : ∀ z : ℝ, B.aProfile z * B.aProfile (z / (p.val : ℝ) ^ k) / z ^ 2 = 0 := fun z => by
      rw [B.aProfile_mul_shift_eq_zero hq z, zero_div]
    simp_rw [hzero]
    exact intervalIntegral.integral_zero
  rw [hsum0, mul_zero]

/-! ## Section 3 · Simultaneous Trace/Mark Partition and Presentation Classes -/

/-- Supply a dominating natural step trace profile with `|W_Q t| < ε`. -/
theorem exists_trace {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ → ℕ, IsNatStepProfile t ∧
      (∀ u, B.aProfile u / 2 ≤ (t u : ℝ)) ∧
      (∀ (m : ℕ) (u : ℝ), 2 * m * t u - m * B.markOrders u + m * B.markOrders u = 2 * m * t u) ∧
      |W_Q (fun u => (t u : ℝ))| < ε := by
  obtain ⟨t, ht, hdom, hW⟩ := cor_E3trace B.markOrders_step hε
  refine ⟨t, ht, fun u => (B.markOrders_real u) ▸ hdom u, ?_, hW⟩
  intro m u
  have h : B.markOrders u ≤ 2 * t u := by
    exact_mod_cast (show (B.markOrders u : ℝ) ≤ 2 * (t u : ℝ) by linarith [hdom u])
  apply Nat.sub_add_cancel
  rw [mul_comm 2 m, mul_assoc]
  exact Nat.mul_le_mul_left m h

/-- Simultaneous core partition of a trace profile (`|W_Q t| < ε`) and `B.markOrders`. -/
structure Partition (ε : ℝ) where
  t : ℝ → ℕ
  step : IsNatStepProfile t
  small : |W_Q (fun u => (t u : ℝ))| < ε
  N : ℕ
  core : CorePartition N
  trace : Fin N → ℕ
  orders : Fin N → ℕ
  dom : ∀ i, orders i ≤ 2 * trace i
  trace_eq : SymPresentationResult.traceStep core trace = fun u => (t u : ℝ)
  mark_eq : SymPresentationResult.traceStep core orders = B.aProfile

theorem partition_exists {ε : ℝ} (hε : 0 < ε) : Nonempty (B.Partition ε) := by
  obtain ⟨t, ht, hd, -, hw⟩ := B.exists_trace hε
  obtain ⟨N, P, t', a, hdom, ht', ha⟩ := exists_common_nat_partition ht B.markOrders_step
    (by intro u; rw [B.markOrders_real]; exact hd u)
  exact ⟨⟨t, ht, hw, N, P, t', a, hdom, ht', ha.trans (funext B.markOrders_real)⟩⟩

namespace Partition

variable {B} {ε : ℝ} (q : B.Partition ε)

def archCost : ℝ :=
  C_P_form q.core (fun i => (q.orders i : ℝ)) (fun _ => ()) +
    D_P_plus q.core (fun i => (q.orders i : ℝ))

structure Classes (F : CyclotomicFieldData) where
  Cls : Type
  [decEq : DecidableEq Cls]
  cls : F.G × Fin q.N → Cls
  valid : ValidClassPartition F (fun _ (_ : Unit) => ()) (fun s => (q.orders s.2 : ℝ))
    (fun _ => ()) cls
  exact_cost : A_star F q.core cls (fun s => (q.orders s.2 : ℝ))
    (fun s => (q.orders s.2 : ℝ)) = (Fintype.card F.G : ℝ) * q.archCost

attribute [instance] Classes.decEq

theorem classes_exist (F : CyclotomicFieldData) : Nonempty (q.Classes F) := by
  obtain ⟨Cls, dec, cls, hv, hc⟩ := lem_E_unmerged F q.core (fun _ (_ : Unit) => ())
    (fun i => (q.orders i : ℝ)) (fun _ => ())
  exact ⟨{ Cls := Cls, decEq := dec, cls := cls, valid := hv, exact_cost := hc }⟩

abbrev Packet {F : CyclotomicFieldData} (c : q.Classes F) (m J K : ℕ) :=
  SymPresentationResult F q.core q.trace q.orders q.orders c.cls m J K

theorem low_cost (F₀ : BaseFieldData) (B_min : ℕ) {ε_cost : ℝ} (hε_cost : 0 < ε_cost) :
    ∃ (M : ℕ) (hp : M.Prime) (ho : M ≠ 2) (hu : M ∉ F₀.ramifiedPrimes),
    let F := F₀.adjoinCyclotomic M hp ho hu
    B_min ≤ M ∧ ∃ (c : q.Classes F) (J K : ℕ), 1 ≤ J ∧ 1 ≤ K ∧
    ∀ Λ : ℝ, 1 ≤ Λ → 2 ≤ Λ ^ 2 → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∃ pres : q.Packet c m J K, pres.Λ = Λ ∧
        pres.cost ≤ ε_cost * ((Fintype.card F.G : ℝ) * (dynkinIndex (2 * m) : ℝ)) := by
  obtain ⟨J, M₀, hJ, hM⟩ := prop_E_presentation_cost q.core q.trace q.orders q.orders
    (fun _ => le_rfl) q.dom (2 * Fintype.card F₀.G) hε_cost
  obtain ⟨M, hp, ho, hu, hb⟩ := exists_large_odd_prime_notMem F₀.ramifiedPrimes (max B_min M₀)
  let F := F₀.adjoinCyclotomic M hp ho hu
  obtain ⟨K, hK, hL⟩ := hM F (le_trans (le_max_right B_min M₀) hb)
    (fun z => (F₀.card_clusterSet_adjoinCyclotomic M hp ho hu z).le)
  obtain ⟨c⟩ := q.classes_exist F
  refine ⟨M, hp, ho, hu, (le_max_left B_min M₀).trans hb, c, J, K, hJ, hK, ?_⟩
  intro Λ hΛ hΛ'
  obtain ⟨m₀, hm₀, hm⟩ := hL Λ hΛ hΛ'
  exact ⟨m₀, hm₀, fun m h => hm m h (fun _ (_ : Unit) => ()) (fun _ => ()) c.cls c.valid⟩

end Partition

/-! ## Section 4 · Exact Archimedean, `C_p⁰`, and Mass Comparison Theorems -/

/-- Exact archimedean mark bound for any `q : B.Partition ε`:
`C_P_form q.core q.orders (fun _ => ()) ≤ B.C_P_diag`. -/
theorem C_P_form_le_C_P_diag {ε : ℝ} (q : B.Partition ε) :
    C_P_form q.core (fun i => (q.orders i : ℝ)) (fun _ => ()) ≤ B.C_P_diag := by
  have hstep_q : stepFn q.core.ℓ q.core.r (fun i => (q.orders i : ℝ)) = B.aProfile := q.mark_eq
  let ℓ₃ : Fin 3 → ℝ := ![B.a₁, B.a₂, B.b₂]
  let r₃ : Fin 3 → ℝ := ![B.a₂, B.b₂, B.b₁]
  let a₃ : Fin 3 → ℝ := ![1, 2, 1]
  have hle₃ : ∀ i : Fin 3, ℓ₃ i ≤ r₃ i := fun i => by
    fin_cases i
    · exact B.h12
    · exact B.h22
    · exact B.h21
  have hpos₃ : ∀ i : Fin 3, 0 < ℓ₃ i := fun i => by
    fin_cases i
    · exact B.ha₁
    · exact B.ha₂
    · exact B.hb₂
  have hdisj₃ : ∀ i j : Fin 3, i ≠ j → r₃ i ≤ ℓ₃ j ∨ r₃ j ≤ ℓ₃ i := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact Or.inl le_rfl
    · exact Or.inl B.h22
    · exact Or.inr le_rfl
    · exact Or.inl le_rfl
    · exact Or.inr B.h22
    · exact Or.inr le_rfl
  let kept : Finset (Fin 3) := Finset.univ.filter (fun i : Fin 3 => ℓ₃ i < r₃ i)
  let eK : Fin kept.card ≃ ↥kept := kept.equivFin.symm
  let ℓK : Fin kept.card → ℝ := fun k => ℓ₃ (eK k).1
  let rK : Fin kept.card → ℝ := fun k => r₃ (eK k).1
  let aK : Fin kept.card → ℝ := fun k => a₃ (eK k).1
  have hposK : ∀ k, 0 < ℓK k := fun k => hpos₃ (eK k).1
  have hltK : ∀ k, ℓK k < rK k := fun k => (Finset.mem_filter.mp (eK k).2).2
  have hdisjK : ∀ i j, i ≠ j → rK i ≤ ℓK j ∨ rK j ≤ ℓK i := fun i j hij =>
    hdisj₃ (eK i).1 (eK j).1 fun heq => hij (eK.injective (Subtype.ext heq))
  have hstepK : stepFn ℓK rK aK = B.aProfile := by
    ext u
    have hsum_kept : stepFn ℓK rK aK u =
        ∑ i : Fin 3, Set.indicator (Set.Ico (ℓ₃ i) (r₃ i)) (fun _ => a₃ i) u := by
      unfold stepFn
      rw [Equiv.sum_comp eK (fun x : ↥kept => Set.indicator (Set.Ico (ℓ₃ x.1) (r₃ x.1)) (fun _ => a₃ x.1) u),
        Finset.sum_coe_sort kept (fun i : Fin 3 => Set.indicator (Set.Ico (ℓ₃ i) (r₃ i)) (fun _ => a₃ i) u)]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      have hnotlt : ¬ ℓ₃ i < r₃ i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have heq : ℓ₃ i = r₃ i := le_antisymm (hle₃ i) (not_lt.mp hnotlt)
      rw [heq, Set.Ico_self, Set.indicator_empty]
    rw [hsum_kept]
    simp only [Fin.sum_univ_three, ℓ₃, r₃, a₃, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, aProfile]
    by_cases h1 : u < B.a₁
    · have ha : u ∉ Set.Ico B.a₁ B.a₂ := fun h => by linarith [h.1]
      have hb : u ∉ Set.Ico B.a₂ B.b₂ := fun h => by linarith [h.1, B.h12]
      have hc : u ∉ Set.Ico B.b₂ B.b₁ := fun h => by linarith [h.1, B.h12, B.h22]
      have hd : u ∉ Set.Ico B.a₁ B.b₁ := fun h => by linarith [h.1]
      simp [ha, hb, hc, hd]
    · by_cases h2 : u < B.a₂
      · have ha : u ∈ Set.Ico B.a₁ B.a₂ := ⟨not_lt.mp h1, h2⟩
        have hb : u ∉ Set.Ico B.a₂ B.b₂ := fun h => by linarith [h.1]
        have hc : u ∉ Set.Ico B.b₂ B.b₁ := fun h => by linarith [h.1, B.h22]
        have hd : u ∈ Set.Ico B.a₁ B.b₁ := ⟨not_lt.mp h1, h2.trans_le (B.h22.trans B.h21)⟩
        simp [ha, hb, hc, hd]
      · by_cases h3 : u < B.b₂
        · have ha : u ∉ Set.Ico B.a₁ B.a₂ := fun h => by linarith [h.2]
          have hb : u ∈ Set.Ico B.a₂ B.b₂ := ⟨not_lt.mp h2, h3⟩
          have hc : u ∉ Set.Ico B.b₂ B.b₁ := fun h => by linarith [h.1]
          have hd : u ∈ Set.Ico B.a₁ B.b₁ := ⟨B.h12.trans (not_lt.mp h2), h3.trans_le B.h21⟩
          simp [ha, hb, hc, hd]; norm_num
        · by_cases h4 : u < B.b₁
          · have ha : u ∉ Set.Ico B.a₁ B.a₂ := fun h => by linarith [h.2]
            have hb : u ∉ Set.Ico B.a₂ B.b₂ := fun h => by linarith [h.2]
            have hc : u ∈ Set.Ico B.b₂ B.b₁ := ⟨not_lt.mp h3, h4⟩
            have hd : u ∈ Set.Ico B.a₁ B.b₁ := ⟨B.h12.trans (not_lt.mp h2), h4⟩
            simp [ha, hb, hc, hd]
          · have ha : u ∉ Set.Ico B.a₁ B.a₂ := fun h => by linarith [h.2]
            have hb : u ∉ Set.Ico B.a₂ B.b₂ := fun h => by linarith [h.2]
            have hc : u ∉ Set.Ico B.b₂ B.b₁ := fun h => by linarith [h.2]
            have hd : u ∉ Set.Ico B.a₁ B.b₁ := fun h => by linarith [h.2]
            simp [ha, hb, hc, hd]
  rw [C_P_form_eq_half_archSameInner, hstep_q, ← hstepK,
    archSameInner_stepFn_re ℓK rK hposK hltK hdisjK aK]
  have hoff_nn : 0 ≤ (1 / 4 : ℝ) * ∑ i : Fin kept.card, ∑ j : Fin kept.card,
      if i = j then 0
      else aK i * aK j * sameKernel (recipBand (ℓK i) (rK i) (hposK i) (hltK i))
                                    (recipBand (ℓK j) (rK j) (hposK j) (hltK j)) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    by_cases h : i = j
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      have ha_nn : ∀ k : Fin kept.card, 0 ≤ aK k := fun k => by
        have h3 : ∀ i : Fin 3, 0 ≤ a₃ i := fun i => by fin_cases i <;> norm_num [a₃]
        exact h3 (eK k).1
      refine mul_nonneg (mul_nonneg (ha_nn i) (ha_nn j)) (sameKernel_nonneg_of_disjoint ?_)
      rcases hdisjK i j h with h12 | h21
      · right; simp only [recipBand]
        exact (one_div_le_one_div (hposK j) ((hposK i).trans (hltK i))).mpr h12
      · left; simp only [recipBand]
        exact (one_div_le_one_div (hposK i) ((hposK j).trans (hltK j))).mpr h21
  have hdiag_le : (∑ k : Fin kept.card, archDiagCoeff (ℓK k) (rK k) * (aK k) ^ 2) ≤ B.C_P_diag := by
    have hstep1 : (∑ k : Fin kept.card, archDiagCoeff (ℓK k) (rK k) * (aK k) ^ 2) ≤
        ∑ k : Fin kept.card, (1 / 2 : ℝ) * (intervalMass (ℓK k) (rK k) * H_arch (rK k / ℓK k)) * (aK k) ^ 2 :=
      Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (archDiagCoeff_le_half_H_arch (hposK k) (hltK k)) (sq_nonneg _)
    refine hstep1.trans_eq ?_
    rw [Equiv.sum_comp eK (fun x : ↥kept =>
        (1 / 2 : ℝ) * (intervalMass (ℓ₃ x.1) (r₃ x.1) * H_arch (r₃ x.1 / ℓ₃ x.1)) * (a₃ x.1) ^ 2),
      Finset.sum_coe_sort kept (fun i : Fin 3 =>
        (1 / 2 : ℝ) * (intervalMass (ℓ₃ i) (r₃ i) * H_arch (r₃ i / ℓ₃ i)) * (a₃ i) ^ 2)]
    have heq_univ :
        (∑ i ∈ kept, (1 / 2 : ℝ) * (intervalMass (ℓ₃ i) (r₃ i) * H_arch (r₃ i / ℓ₃ i)) * (a₃ i) ^ 2) =
        ∑ i : Fin 3, (1 / 2 : ℝ) * (intervalMass (ℓ₃ i) (r₃ i) * H_arch (r₃ i / ℓ₃ i)) * (a₃ i) ^ 2 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      have hnotlt : ¬ ℓ₃ i < r₃ i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have heq : ℓ₃ i = r₃ i := le_antisymm (hle₃ i) (not_lt.mp hnotlt)
      rw [heq, show intervalMass (r₃ i) (r₃ i) = 0 from intervalIntegral.integral_same]
      ring
    rw [heq_univ, Fin.sum_univ_three]
    simp only [ℓ₃, r₃, a₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, C_P_diag]
    ring
  linarith

/-- Exact reflected archimedean identity for any `q : B.Partition ε`:
`D_P_plus q.core q.orders = B.D_P_max`. -/
theorem D_P_plus_eq_D_P_max {ε : ℝ} (q : B.Partition ε) :
    D_P_plus q.core (fun i => (q.orders i : ℝ)) = B.D_P_max := by
  have hstep_q : stepFn q.core.ℓ q.core.r (fun i => (q.orders i : ℝ)) = B.aProfile := q.mark_eq
  rcases eq_or_lt_of_le B.h11 with h11_eq | h11_lt
  · -- Degenerate empty outer band `a₁ = b₁`: both sides vanish.
    have ha0 : B.aProfile = fun _ => 0 := by
      ext u
      have h22_eq : B.a₂ = B.b₂ := le_antisymm B.h22 (by linarith [B.h12, B.h21, h11_eq])
      simp [aProfile, h11_eq, h22_eq]
    rw [D_P_plus_eq_half_archSumInner, hstep_q, ha0]
    have h0 : archSumInner (fun _ => ((0 : ℝ) : ℂ)) (fun _ => ((0 : ℝ) : ℂ)) = 0 := by
      simpa using archSumInner_smul_left (0 : ℂ) (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ))
    rw [h0, Complex.zero_re, mul_zero]
    unfold D_P_max
    rw [h11_eq, intervalIntegral.integral_same, mul_zero]
  · -- Nonempty outer band `a₁ < b₁`.
    let ℓ₂ : Fin 2 → ℝ := ![B.a₁, B.a₂]
    let r₂ : Fin 2 → ℝ := ![B.b₁, B.b₂]
    let a₂_vec : Fin 2 → ℝ := ![1, 1]
    have hle₂ : ∀ i : Fin 2, ℓ₂ i ≤ r₂ i := fun i => by fin_cases i; exact B.h11; exact B.h22
    have hpos₂ : ∀ i : Fin 2, 0 < ℓ₂ i := fun i => by fin_cases i; exact B.ha₁; exact B.ha₂
    have hsub₂ : ∀ i : Fin 2, B.a₁ ≤ ℓ₂ i ∧ r₂ i ≤ B.b₁ := fun i => by
      fin_cases i
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨B.h12, B.h21⟩
    let kept : Finset (Fin 2) := Finset.univ.filter (fun i : Fin 2 => ℓ₂ i < r₂ i)
    let eK : Fin kept.card ≃ ↥kept := kept.equivFin.symm
    let ℓK : Fin kept.card → ℝ := fun k => ℓ₂ (eK k).1
    let rK : Fin kept.card → ℝ := fun k => r₂ (eK k).1
    let aK : Fin kept.card → ℝ := fun _ => 1
    have hposK : ∀ k, 0 < ℓK k := fun k => hpos₂ (eK k).1
    have hltK : ∀ k, ℓK k < rK k := fun k => (Finset.mem_filter.mp (eK k).2).2
    have hstepK : stepFn ℓK rK aK = B.aProfile := by
      ext u
      have hsum_kept : stepFn ℓK rK aK u =
          ∑ i : Fin 2, Set.indicator (Set.Ico (ℓ₂ i) (r₂ i)) (fun _ => (1 : ℝ)) u := by
        unfold stepFn
        rw [Equiv.sum_comp eK (fun x : ↥kept => Set.indicator (Set.Ico (ℓ₂ x.1) (r₂ x.1)) (fun _ => (1 : ℝ)) u),
          Finset.sum_coe_sort kept (fun i : Fin 2 => Set.indicator (Set.Ico (ℓ₂ i) (r₂ i)) (fun _ => (1 : ℝ)) u)]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        have hnotlt : ¬ ℓ₂ i < r₂ i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have heq : ℓ₂ i = r₂ i := le_antisymm (hle₂ i) (not_lt.mp hnotlt)
        rw [heq, Set.Ico_self, Set.indicator_empty]
      rw [hsum_kept, Fin.sum_univ_two]
      rfl
    rw [D_P_plus_eq_half_archSumInner, hstep_q, ← hstepK,
      archSumInner_stepFn_re ℓK rK hposK hltK aK]
    unfold D_P_max
    congr 1
    have hIoc_eq : ∀ {c d : ℝ} (hc : B.a₁ ≤ c) (hcd : c < d) (hd : d ≤ B.b₁) (g : ℝ → ℝ),
        (∫ x in c..d, g x) =
          ∫ x in B.a₁..B.b₁, Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) x * g x := by
      intro c d hc hcd hd g
      rw [intervalIntegral.integral_of_le hcd.le, intervalIntegral.integral_of_le B.h11]
      have heq : (fun x => Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) x * g x) =
          Set.indicator (Set.Ico c d) g := by
        ext x; by_cases h : x ∈ Set.Ico c d <;> simp [h]
      rw [heq, setIntegral_indicator measurableSet_Ico]
      have hinter : Set.Ioc B.a₁ B.b₁ ∩ Set.Ico c d =
          (if c = B.a₁ then Set.Ioo c d else Set.Ico c d) := by
        ext x
        split_ifs with hEq
        · subst hEq; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ico, Set.mem_Ioo]
          exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hd⟩, ⟨h.1.le, h.2⟩⟩⟩
        · simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ico]
          have hc_gt : B.a₁ < c := lt_of_le_of_ne hc (Ne.symm hEq)
          exact ⟨fun h => h.2, fun h => ⟨⟨hc_gt.trans_le h.1, h.2.le.trans hd⟩, h⟩⟩
      rw [hinter]
      split_ifs
      · rw [integral_Ioc_eq_integral_Ioo]
      · rw [integral_Ioc_eq_integral_Ioo, integral_Ico_eq_integral_Ioo]
    have hdouble : ∀ i j : Fin kept.card,
        conjKernel (recipBand (ℓK i) (rK i) (hposK i) (hltK i))
                   (recipBand (ℓK j) (rK j) (hposK j) (hltK j)) =
        ∫ z in B.a₁..B.b₁, ∫ z' in B.a₁..B.b₁,
          Set.indicator (Set.Ico (ℓK i) (rK i)) (fun _ => (1 : ℝ)) z *
          Set.indicator (Set.Ico (ℓK j) (rK j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z') := by
      intro i j
      rw [conjKernel_recipBand_eq_doubleIntegral (hposK i) (hltK i) (hposK j) (hltK j)]
      have hsi := hsub₂ (eK i).1
      have hsj := hsub₂ (eK j).1
      rw [hIoc_eq hsi.1 (hltK i) hsi.2]
      refine intervalIntegral.integral_congr fun z _ => ?_
      rw [hIoc_eq hsj.1 (hltK j) hsj.2, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z' _ => by ring
    have hcont_ker : ContinuousOn (fun p : ℝ × ℝ => 1 / ((p.1 + p.2) * p.1 * p.2))
        (Set.Icc B.a₁ B.b₁ ×ˢ Set.Icc B.a₁ B.b₁) := by
      refine continuousOn_const.div
        (((continuousOn_fst.add continuousOn_snd).mul continuousOn_fst).mul continuousOn_snd) ?_
      intro p hp
      have h1 : 0 < p.1 := lt_of_lt_of_le B.ha₁ hp.1.1
      have h2 : 0 < p.2 := lt_of_lt_of_le B.ha₁ hp.2.1
      positivity
    have hint_inner : ∀ (i j : Fin kept.card) (z : ℝ), z ∈ Set.Icc B.a₁ B.b₁ →
        IntervalIntegrable (fun z' =>
          Set.indicator (Set.Ico (ℓK i) (rK i)) (fun _ => (1 : ℝ)) z *
          Set.indicator (Set.Ico (ℓK j) (rK j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z'))
          volume B.a₁ B.b₁ := by
      intro i j z hz
      have hf : IntervalIntegrable (fun z' => 1 / ((z + z') * z * z')) volume B.a₁ B.b₁ := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le B.h11]
        exact hcont_ker.comp (continuousOn_const.prodMk continuousOn_id) (fun z' hz' => ⟨hz, hz'⟩)
      have heq : (fun z' =>
          Set.indicator (Set.Ico (ℓK i) (rK i)) (fun _ => (1 : ℝ)) z *
          Set.indicator (Set.Ico (ℓK j) (rK j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z')) =
          Set.indicator (Set.Ico (ℓK j) (rK j)) (fun z' =>
            Set.indicator (Set.Ico (ℓK i) (rK i)) (fun _ => (1 : ℝ)) z * (1 / ((z + z') * z * z'))) := by
        ext z'; by_cases h : z' ∈ Set.Ico (ℓK j) (rK j) <;> simp [h, div_eq_mul_inv, mul_assoc]
      rw [heq, intervalIntegrable_iff_integrableOn_Ioc_of_le B.h11]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le B.h11).mp
        (hf.const_mul _)).indicator measurableSet_Ico
    have hint_outer : ∀ (i j : Fin kept.card),
        IntervalIntegrable (fun z => ∫ z' in B.a₁..B.b₁,
          Set.indicator (Set.Ico (ℓK i) (rK i)) (fun _ => (1 : ℝ)) z *
          Set.indicator (Set.Ico (ℓK j) (rK j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z'))
          volume B.a₁ B.b₁ := by
      intro i j
      have hcont_g : ContinuousOn (fun z => ∫ z' in (ℓK j)..(rK j), 1 / ((z + z') * z * z'))
          (Set.Icc B.a₁ B.b₁) := by
        have hclosed : ∀ z ∈ Set.Icc B.a₁ B.b₁,
            (∫ z' in (ℓK j)..(rK j), 1 / ((z + z') * z * z')) =
              (1 / z ^ 2) * ((Real.log (rK j) - Real.log (z + rK j)) -
                (Real.log (ℓK j) - Real.log (z + ℓK j))) := by
          intro z hz
          have hz_pos : 0 < z := lt_of_lt_of_le B.ha₁ hz.1
          have hrew : (∫ z' in (ℓK j)..(rK j), 1 / ((z + z') * z * z')) =
              (1 / z ^ 2) * ∫ z' in (ℓK j)..(rK j), (z'⁻¹ - (z + z')⁻¹) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun z' hz' => ?_
            rw [Set.uIcc_of_le (hltK j).le] at hz'
            have hz'_pos : 0 < z' := lt_of_lt_of_le (hposK j) hz'.1
            field_simp [hz_pos.ne', hz'_pos.ne', (add_pos hz_pos hz'_pos).ne']
            ring
          rw [hrew]
          congr 1
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun z' => Real.log z' - Real.log (z + z')) ?_ ?_
          · intro z' hz'
            rw [Set.uIcc_of_le (hltK j).le] at hz'
            have hz'_pos : 0 < z' := lt_of_lt_of_le (hposK j) hz'.1
            have h1 : HasDerivAt Real.log z'⁻¹ z' := Real.hasDerivAt_log hz'_pos.ne'
            have h2 : HasDerivAt (fun x => Real.log (z + x)) (z + z')⁻¹ z' := by
              simpa using ((hasDerivAt_id z').const_add z).log (add_pos hz_pos hz'_pos).ne'
            exact h1.sub h2
          · refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le (hltK j).le]
            refine ContinuousOn.sub
              (ContinuousOn.inv₀ continuousOn_id fun z' hz' => (lt_of_lt_of_le (hposK j) hz'.1).ne')
              (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun z' hz' =>
                (add_pos hz_pos (lt_of_lt_of_le (hposK j) hz'.1)).ne')
        refine ContinuousOn.congr ?_ hclosed
        refine ContinuousOn.mul
          (continuousOn_const.div (continuousOn_pow 2) fun z hz =>
            pow_ne_zero 2 (lt_of_lt_of_le B.ha₁ hz.1).ne')
          (ContinuousOn.sub
            (continuousOn_const.sub (ContinuousOn.log (continuousOn_id.add continuousOn_const)
              fun z hz => (add_pos (lt_of_lt_of_le B.ha₁ hz.1) ((hposK j).trans (hltK j))).ne'))
            (continuousOn_const.sub (ContinuousOn.log (continuousOn_id.add continuousOn_const)
              fun z hz => (add_pos (lt_of_lt_of_le B.ha₁ hz.1) (hposK j)).ne')))
      have hIoc_j : ∀ z : ℝ, (∫ z' in B.a₁..B.b₁,
          Set.indicator (Set.Ico (ℓK i) (rK i)) (fun _ => (1 : ℝ)) z *
          Set.indicator (Set.Ico (ℓK j) (rK j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z')) =
          Set.indicator (Set.Ico (ℓK i) (rK i))
            (fun z => ∫ z' in (ℓK j)..(rK j), 1 / ((z + z') * z * z')) z := by
        intro z
        have hsj := hsub₂ (eK j).1
        by_cases hz : z ∈ Set.Ico (ℓK i) (rK i)
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
          rw [hIoc_eq hsj.1 (hltK j) hsj.2]
          refine intervalIntegral.integral_congr fun z' _ => by ring
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
          simp
      simp_rw [hIoc_j]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le B.h11]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le B.h11).mp
        (hcont_g.mono (by rw [Set.uIcc_of_le B.h11]) |>.intervalIntegrable)).indicator
        measurableSet_Ico
    have hsum_step : (∑ i : Fin kept.card, ∑ j : Fin kept.card, aK i * aK j *
        conjKernel (recipBand (ℓK i) (rK i) (hposK i) (hltK i))
                   (recipBand (ℓK j) (rK j) (hposK j) (hltK j))) =
        ∑ i : Fin kept.card, ∑ j : Fin kept.card,
          ∫ z in B.a₁..B.b₁, ∫ z' in B.a₁..B.b₁,
            Set.indicator (Set.Ico (ℓK i) (rK i)) (fun _ => (1 : ℝ)) z *
            Set.indicator (Set.Ico (ℓK j) (rK j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z') := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [aK, one_mul, hdouble i j]
    rw [hsum_step]
    have hswap1 : ∀ i : Fin kept.card,
        (∑ j : Fin kept.card, ∫ z in B.a₁..B.b₁, ∫ z' in B.a₁..B.b₁,
          Set.indicator (Set.Ico (ℓK i) (rK i)) (fun _ => (1 : ℝ)) z *
          Set.indicator (Set.Ico (ℓK j) (rK j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z')) =
        ∫ z in B.a₁..B.b₁, ∑ j : Fin kept.card, ∫ z' in B.a₁..B.b₁,
          Set.indicator (Set.Ico (ℓK i) (rK i)) (fun _ => (1 : ℝ)) z *
          Set.indicator (Set.Ico (ℓK j) (rK j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z') :=
      fun i => (intervalIntegral.integral_finsetSum fun j _ => hint_outer i j).symm
    simp_rw [hswap1]
    have hswap2 :
        (∑ i : Fin kept.card, ∫ z in B.a₁..B.b₁, ∑ j : Fin kept.card, ∫ z' in B.a₁..B.b₁,
          Set.indicator (Set.Ico (ℓK i) (rK i)) (fun _ => (1 : ℝ)) z *
          Set.indicator (Set.Ico (ℓK j) (rK j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z')) =
        ∫ z in B.a₁..B.b₁, ∑ i : Fin kept.card, ∑ j : Fin kept.card, ∫ z' in B.a₁..B.b₁,
          Set.indicator (Set.Ico (ℓK i) (rK i)) (fun _ => (1 : ℝ)) z *
          Set.indicator (Set.Ico (ℓK j) (rK j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z') :=
      (intervalIntegral.integral_finsetSum fun i _ => by
        convert IntervalIntegrable.sum Finset.univ (fun j _ => hint_outer i j) using 1
        ext z; simp).symm
    rw [hswap2]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le B.h11] at hz
    have hinner_sum : ∀ i : Fin kept.card,
        (∑ j : Fin kept.card, ∫ z' in B.a₁..B.b₁,
          Set.indicator (Set.Ico (ℓK i) (rK i)) (fun _ => (1 : ℝ)) z *
          Set.indicator (Set.Ico (ℓK j) (rK j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z')) =
        ∫ z' in B.a₁..B.b₁, ∑ j : Fin kept.card,
          Set.indicator (Set.Ico (ℓK i) (rK i)) (fun _ => (1 : ℝ)) z *
          Set.indicator (Set.Ico (ℓK j) (rK j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z') :=
      fun i => (intervalIntegral.integral_finsetSum fun j _ => hint_inner i j z hz).symm
    simp_rw [hinner_sum]
    have hinner_sum2 :
        (∑ i : Fin kept.card, ∫ z' in B.a₁..B.b₁, ∑ j : Fin kept.card,
          Set.indicator (Set.Ico (ℓK i) (rK i)) (fun _ => (1 : ℝ)) z *
          Set.indicator (Set.Ico (ℓK j) (rK j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z')) =
        ∫ z' in B.a₁..B.b₁, ∑ i : Fin kept.card, ∑ j : Fin kept.card,
          Set.indicator (Set.Ico (ℓK i) (rK i)) (fun _ => (1 : ℝ)) z *
          Set.indicator (Set.Ico (ℓK j) (rK j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z') :=
      (intervalIntegral.integral_finsetSum fun i _ => by
        convert IntervalIntegrable.sum Finset.univ (fun j _ => hint_inner i j z hz) using 1
        ext z'; simp).symm
    rw [hinner_sum2]
    refine intervalIntegral.integral_congr fun z' _ => ?_
    have hfactor :
        (∑ i : Fin kept.card, ∑ j : Fin kept.card,
          Set.indicator (Set.Ico (ℓK i) (rK i)) (fun _ => (1 : ℝ)) z *
          Set.indicator (Set.Ico (ℓK j) (rK j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z')) =
        (∑ i : Fin kept.card, Set.indicator (Set.Ico (ℓK i) (rK i)) (fun _ => (1 : ℝ)) z) *
        (∑ j : Fin kept.card, Set.indicator (Set.Ico (ℓK j) (rK j)) (fun _ => (1 : ℝ)) z') /
          ((z + z') * z * z') := by
      simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfactor]
    have h1 : (∑ i : Fin kept.card, Set.indicator (Set.Ico (ℓK i) (rK i)) (fun _ => (1 : ℝ)) z) =
        B.aProfile z := congrFun hstepK z
    have h2 : (∑ j : Fin kept.card, Set.indicator (Set.Ico (ℓK j) (rK j)) (fun _ => (1 : ℝ)) z') =
        B.aProfile z' := congrFun hstepK z'
    rw [h1, h2]

theorem archCost_le_C_P_diag_add_D_P_max {ε : ℝ} (q : B.Partition ε) :
    q.archCost ≤ B.C_P_diag + B.D_P_max := by
  unfold Partition.archCost
  linarith [B.C_P_form_le_C_P_diag q, B.D_P_plus_eq_D_P_max q]

/-- Exact match between `NullProfiles.C_p0 p.val B.aProfile` and `B.Cp0_a p N` whenever
`p^{-N} ≤ a₁` and `b₁ ≤ p^{N+1}`. -/
theorem C_p0_aProfile_eq_Cp0_a (p : Nat.Primes) {N : ℕ}
    (hlo : (p.val : ℝ) ^ (-(N : ℤ)) ≤ B.a₁)
    (hhi : B.b₁ ≤ (p.val : ℝ) ^ ((N : ℤ) + 1)) :
    C_p0 p.val B.aProfile = B.Cp0_a p N := by
  have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.two_le
  have hp_pos : (0 : ℝ) < (p.val : ℝ) := by linarith
  have hlo_pos : (0 : ℝ) < (p.val : ℝ) ^ (-(N : ℤ)) := zpow_pos hp_pos _
  have hab : (p.val : ℝ) ^ (-(N : ℤ)) ≤ (p.val : ℝ) ^ ((N : ℤ) + 1) :=
    hlo.trans (B.h11.trans hhi)
  have hK_eq : ∀ k : ℕ, 1 ≤ k →
      K_corr (fun u => (B.aProfile u : ℂ)) (fun u => (B.aProfile u : ℂ)) ((p.val : ℝ) ^ k) =
        ((∫ z in ((p.val : ℝ) ^ (-(N : ℤ)))..((p.val : ℝ) ^ ((N : ℤ) + 1)),
            B.aProfile z * B.aProfile (z / (p.val : ℝ) ^ k) / z ^ 2 : ℝ) : ℂ) := by
    intro k _
    unfold K_corr
    have hreal : (fun u : ℝ => (B.aProfile (u / (p.val : ℝ) ^ k) : ℂ) *
        star (B.aProfile u : ℂ) / (u : ℂ) ^ 2) =
        fun u : ℝ => ((B.aProfile u * B.aProfile (u / (p.val : ℝ) ^ k) / u ^ 2 : ℝ) : ℂ) := by
      ext u
      simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_pow]
      ring
    rw [hreal, integral_complex_ofReal]
    congr 1
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    calc ∫ u in Set.Ioi (0 : ℝ), B.aProfile u * B.aProfile (u / (p.val : ℝ) ^ k) / u ^ 2
        = ∫ u : ℝ, B.aProfile u * B.aProfile (u / (p.val : ℝ) ^ k) / u ^ 2 := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
          have hnot : u ∉ Set.Ico B.a₁ B.b₁ := fun hmem =>
            hu (lt_of_lt_of_le B.ha₁ hmem.1)
          rw [B.aProfile_eq_zero_of_not_mem_I hnot, zero_mul, zero_div]
      _ = ∫ u in Set.Icc ((p.val : ℝ) ^ (-(N : ℤ))) ((p.val : ℝ) ^ ((N : ℤ) + 1)),
            B.aProfile u * B.aProfile (u / (p.val : ℝ) ^ k) / u ^ 2 := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
          have hnot : u ∉ Set.Ico B.a₁ B.b₁ := fun hmem =>
            hu ⟨hlo.trans hmem.1, hmem.2.le.trans hhi⟩
          rw [B.aProfile_eq_zero_of_not_mem_I hnot, zero_mul, zero_div]
  have hK_zero : ∀ j : ℕ, 2 * N ≤ j →
      K_corr (fun u => (B.aProfile u : ℂ)) (fun u => (B.aProfile u : ℂ)) ((p.val : ℝ) ^ (j + 1)) = 0 := by
    intro j hj
    rw [hK_eq (j + 1) (Nat.succ_pos j)]
    have hpow_base : B.b₁ / B.a₁ ≤ (p.val : ℝ) ^ (2 * N + 1) := by
      have hdiv : B.b₁ / B.a₁ ≤ (p.val : ℝ) ^ ((N : ℤ) + 1) / (p.val : ℝ) ^ (-(N : ℤ)) :=
        div_le_div₀ (by positivity) hhi hlo_pos hlo
      have hzeq : (p.val : ℝ) ^ ((N : ℤ) + 1) / (p.val : ℝ) ^ (-(N : ℤ)) = (p.val : ℝ) ^ (2 * N + 1) := by
        rw [← zpow_sub₀ hp_pos.ne']
        have hexp : ((N : ℤ) + 1) - (-(N : ℤ)) = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hexp, zpow_natCast]
      linarith
    have hpow : B.b₁ / B.a₁ ≤ (p.val : ℝ) ^ (j + 1) :=
      hpow_base.trans (pow_le_pow_right₀ (by linarith) (by omega))
    have hint0 : (∫ z in ((p.val : ℝ) ^ (-(N : ℤ)))..((p.val : ℝ) ^ ((N : ℤ) + 1)),
        B.aProfile z * B.aProfile (z / (p.val : ℝ) ^ (j + 1)) / z ^ 2) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun z _ => by
        rw [B.aProfile_mul_shift_eq_zero hpow z, zero_div], intervalIntegral.integral_zero]
    rw [hint0, Complex.ofReal_zero]
  unfold C_p0 C_p0_inner Cp0_a
  rw [tsum_eq_sum (s := Finset.range (2 * N)) (fun j hj => by
    have hjN : 2 * N ≤ j := not_lt.mp (Finset.mem_range.not.mp hj)
    rw [hK_zero j hjN, star_zero, add_zero, mul_zero])]
  have hsum_eq : (∑ j ∈ Finset.range (2 * N), (1 / 2 : ℂ) *
      (K_corr (fun u => (B.aProfile u : ℂ)) (fun u => (B.aProfile u : ℂ)) ((p.val : ℝ) ^ (j + 1)) +
        star (K_corr (fun u => (B.aProfile u : ℂ)) (fun u => (B.aProfile u : ℂ)) ((p.val : ℝ) ^ (j + 1))))) =
      ((∑ k ∈ Finset.Icc 1 (2 * N),
          ∫ z in ((p.val : ℝ) ^ (-(N : ℤ)))..((p.val : ℝ) ^ ((N : ℤ) + 1)),
            B.aProfile z * B.aProfile (z / (p.val : ℝ) ^ k) / z ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro j₁ _ j₂ _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      rw [hK_eq (j + 1) (Nat.succ_pos j), Complex.star_def, Complex.conj_ofReal]
      ring
  rw [hsum_eq, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- `C_p0 p B.aProfile = 0` for every prime `p ≥ b₁ / a₁`. -/
theorem C_p0_aProfile_eq_zero_of_ratio_le {p : Nat.Primes} (hp : B.b₁ / B.a₁ ≤ (p.val : ℝ)) :
    C_p0 p.val B.aProfile = 0 := by
  have hp1 : (1 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_lt.le
  unfold C_p0 C_p0_inner
  have hzero : ∀ j : ℕ, (1 / 2 : ℂ) *
      (K_corr (fun u => (B.aProfile u : ℂ)) (fun u => (B.aProfile u : ℂ)) ((p.val : ℝ) ^ (j + 1)) +
        star (K_corr (fun u => (B.aProfile u : ℂ)) (fun u => (B.aProfile u : ℂ)) ((p.val : ℝ) ^ (j + 1)))) = 0 := by
    intro j
    have hpow : B.b₁ / B.a₁ ≤ (p.val : ℝ) ^ (j + 1) :=
      hp.trans ((pow_one (p.val : ℝ)).symm.trans_le (pow_le_pow_right₀ hp1 (Nat.succ_pos j)))
    have hK0 : K_corr (fun u => (B.aProfile u : ℂ)) (fun u => (B.aProfile u : ℂ)) ((p.val : ℝ) ^ (j + 1)) = 0 := by
      unfold K_corr
      refine setIntegral_eq_zero_of_forall_eq_zero fun u _ => ?_
      have hz := B.aProfile_mul_shift_eq_zero hpow u
      have hcomm : (B.aProfile (u / (p.val : ℝ) ^ (j + 1)) : ℂ) * star (B.aProfile u : ℂ) = 0 := by
        simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm, hz,
          Complex.ofReal_zero]
      rw [hcomm, zero_div]
    rw [hK0, star_zero, add_zero, mul_zero]
  simp_rw [hzero, tsum_zero, mul_zero, Complex.zero_re]

/-- Exact `R_int` integral of `B.aProfile` equals `B.markMass`. -/
lemma R_int_aProfile_eq_markMass :
    (R_int (fun u => (B.aProfile u : ℂ))).re = B.markMass := by
  unfold R_int aProfile markMass
  have hsplit : ∀ u : ℝ, (((Set.Ico B.a₁ B.b₁).indicator (fun _ => (1 : ℝ)) u +
      (Set.Ico B.a₂ B.b₂).indicator (fun _ => (1 : ℝ)) u : ℝ) : ℂ) / (u : ℂ) ^ 2 =
      ((((Set.Ico B.a₁ B.b₁).indicator (fun _ => (1 : ℝ)) u / u ^ 2 +
        (Set.Ico B.a₂ B.b₂).indicator (fun _ => (1 : ℝ)) u / u ^ 2) : ℝ) : ℂ) := by
    intro u; push_cast; ring
  simp_rw [hsplit]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  have hint : ∀ (a b : ℝ), 0 < a → a ≤ b →
      IntegrableOn (fun u : ℝ => (Set.Ico a b).indicator (fun _ => (1 : ℝ)) u / u ^ 2)
        (Set.Ioi 0) volume ∧
      (∫ u in Set.Ioi (0 : ℝ), (Set.Ico a b).indicator (fun _ => (1 : ℝ)) u / u ^ 2) =
        intervalMass a b := fun a b ha hab => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have h0 : (fun u : ℝ => (Set.Ico a a).indicator (fun _ => (1 : ℝ)) u / u ^ 2) = fun _ => 0 := by
        ext u; simp
      rw [h0]
      exact ⟨integrableOn_zero, by simp [TwoBand.Height.intervalMass]⟩
    · have hsub : Set.Ico a b ⊆ Set.Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le ha hx.1
      have hind : (fun u : ℝ => (Set.Ico a b).indicator (fun _ => (1 : ℝ)) u / u ^ 2) =
          (Set.Ico a b).indicator (fun u : ℝ => u ^ (-2 : ℤ)) := by
        ext u
        by_cases hu : u ∈ Set.Ico a b
        · simp [Set.indicator_of_mem hu, div_eq_mul_inv, zpow_neg]
        · simp [Set.indicator_of_notMem hu]
      rw [hind]
      have hint_Ico : IntegrableOn (fun u : ℝ => u ^ (-2 : ℤ)) (Set.Ico a b) volume := by
        have hcont : ContinuousOn (fun u : ℝ => u ^ (-2 : ℤ)) (Set.Icc a b) :=
          fun u hu => continuousAt_zpow₀ u (-2) (Or.inl (lt_of_lt_of_le ha hu.1).ne') |>.continuousWithinAt
        exact (hcont.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
      refine ⟨(integrableOn_indicator_iff measurableSet_Ico).mpr
        (hint_Ico.mono_set (Set.inter_subset_left)), ?_⟩
      rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_self_of_subset_right hsub,
        MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
        R_int_eq ha (ha.trans hlt)]
      have hpow := integral_zpow (a := a) (b := b) (n := -2)
        (Or.inr ⟨by norm_num, fun h0 => by
          rw [Set.uIcc_of_le hab] at h0; linarith [h0.1, ha]⟩)
      rw [show (-2 : ℤ) + 1 = -1 by norm_num] at hpow
      rw [hpow, zpow_neg_one, zpow_neg_one]
      simp [one_div]; ring
  have hI1 := hint B.a₁ B.b₁ B.ha₁ B.h11
  have hI2 := hint B.a₂ B.b₂ B.ha₂ B.h22
  rw [integral_add hI1.1 hI2.1, hI1.2, hI2.2]

/-- Exact mass of `B.aProfile` over any `q : B.Partition ε` equals `B.markMass`. -/
lemma sum_orders_pieceMass_eq_markMass {ε : ℝ} (q : B.Partition ε) :
    ∑ i : Fin q.N, (q.orders i : ℝ) * TwoBand.Height.MetricFlag.pieceMass q.core i = B.markMass := by
  have h1 : (R_int (fun u => (SymPresentationResult.traceStep q.core q.orders u : ℂ))).re =
      ∑ i : Fin q.N, (q.orders i : ℝ) * TwoBand.Height.MetricFlag.pieceMass q.core i :=
    TwoBand.Height.MetricFlag.R_int_traceStep_eq q.core q.orders
  rw [← h1, q.mark_eq]
  exact B.R_int_aProfile_eq_markMass

end NestedTwoBand

end TwoBand.Core
