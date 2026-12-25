import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import OAI.NumberTheory.Beal.PrimeEstimate.Contour
import OAI.NumberTheory.Beal.PrimeEstimate.Disk
import OAI.NumberTheory.Beal.PrimeEstimate.Laplace

/-!
# Null Profiles and the Zero-Free Contour Bypass (`spectral-main.tex` §9.3)

Formalization of `lem:E1`, `cor:E3trace`, and `cor:E3extend` using the zero-free contour bypass
of Weil's explicit formula (without Hadamard factorization, zero-counting `N(T)`, or zero-disk
sampling).

## Structure
1. Compactly supported step profiles on `(0, ∞)` and slots `G × (0, ∞)`, Mellin transforms,
   correlation kernels, Mellin inversion, and the `L¹ ∩ L²` Plancherel inequality.
2. Exact quadratic energy forms (`A_real`, `C_p0`, `W_Q`, `A_Gamma`, `C_slot`, `W_energy`,
   `W_inner`) on `E = E₀(ζ_M)` (`CyclotomicFieldData`), fiber averaging, character orthogonality,
   and the finite-place contact + discriminant identity (`eq:E3finite`).
3. Gauss integral representation of `Complex.digamma`, parity formula, and the exact Mellin
   identity on `Re s = 2`.
4. Dirichlet zero-free strip, `‖L'/L(s, χ*)‖ ≤ C_q * (log(2 + |Im s|))^2`, and Abel-summation
   bounds for `L(s, χ*)` and `L'(s, χ*)`.
5. Carry profiles `d_h(u) = ⌊(U+V)u + θ_h⌋ - ⌊Uu + θ_h⌋ - ⌊Vu⌋`, Mellin factorization,
   staircase zero-free contour bypass, and proofs of `lem_E1_pair`, `lem_E1_test`,
   `lem_E1_rational`, `cor_E3trace`, and `cor_E3extend`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Height

open Complex MeasureTheory Set Filter Asymptotics Topology
open scoped Classical Real BigOperators FourierTransform

/-! ## Section 1: Step Profiles, Mellin Transform, Correlation Kernel, Inversion & Plancherel -/

/-- A compactly supported complex step profile on `(0, ∞)` is a finite linear combination of
indicator functions of half-open intervals `[a, b)` with `0 < a < b`. -/
def IsStepProfile (f : ℝ → ℂ) : Prop :=
  ∃ pieces : List (ℝ × ℝ × ℂ),
    (∀ p ∈ pieces, 0 < p.1 ∧ p.1 < p.2.1) ∧
    ∀ u, f u = (pieces.map fun p => Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2) u).sum

/-- A compactly supported real step profile on `(0, ∞)`. -/
def IsRealStepProfile (f : ℝ → ℝ) : Prop :=
  ∃ pieces : List (ℝ × ℝ × ℝ),
    (∀ p ∈ pieces, 0 < p.1 ∧ p.1 < p.2.1) ∧
    ∀ u, f u = (pieces.map fun p => Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2) u).sum

/-- A compactly supported `ℕ`-valued step profile on `(0, ∞)`. -/
def IsNatStepProfile (f : ℝ → ℕ) : Prop :=
  IsStepProfile (fun u => (f u : ℂ))

/-- A compactly supported complex step profile on slots `G × (0, ∞)`. -/
def IsSlotStepProfile {G : Type*} (b : G → ℝ → ℂ) : Prop :=
  ∀ g, IsStepProfile (b g)

/-- A compactly supported real step profile on slots `G × (0, ∞)`. -/
def IsRealSlotStepProfile {G : Type*} (b : G → ℝ → ℝ) : Prop :=
  ∀ g, IsRealStepProfile (b g)

lemma IsRealStepProfile.toComplex {f : ℝ → ℝ} (hf : IsRealStepProfile f) :
    IsStepProfile (fun u => (f u : ℂ)) := by
  rcases hf with ⟨pieces, hpos, hval⟩
  refine ⟨pieces.map fun p => (p.1, p.2.1, (p.2.2 : ℂ)), ?_, ?_⟩
  · intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    exact hpos p hp
  · intro u
    dsimp only
    rw [hval u]
    clear hpos hval
    induction pieces with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, ofReal_add, ih]
      congr 1
      simp only [Set.indicator]
      split_ifs <;> simp

lemma IsStepProfile.zero : IsStepProfile (fun _ => (0 : ℂ)) :=
  ⟨[], by simp, by simp⟩

lemma IsStepProfile.indicator_Ico {a b : ℝ} (ha : 0 < a) (hab : a < b) (c : ℂ) :
    IsStepProfile (Set.indicator (Set.Ico a b) (fun _ => c)) :=
  ⟨[(a, b, c)], by simp [ha, hab], by simp⟩

lemma IsStepProfile.add {f g : ℝ → ℂ} (hf : IsStepProfile f) (hg : IsStepProfile g) :
    IsStepProfile (fun u => f u + g u) := by
  rcases hf with ⟨pf, hpf, hvf⟩
  rcases hg with ⟨pg, hpg, hvg⟩
  refine ⟨pf ++ pg, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hpf p h
    · exact hpg p h
  · intro u
    dsimp only
    rw [hvf u, hvg u, List.map_append, List.sum_append]

lemma IsStepProfile.smul {f : ℝ → ℂ} (c : ℂ) (hf : IsStepProfile f) :
    IsStepProfile (fun u => c * f u) := by
  rcases hf with ⟨pf, hpf, hvf⟩
  refine ⟨pf.map fun p => (p.1, p.2.1, c * p.2.2), ?_, ?_⟩
  · intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    exact hpf p hp
  · intro u
    dsimp only
    rw [hvf u]
    clear hpf hvf
    induction pf with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, ih]
      congr 1
      simp only [Set.indicator]
      split_ifs <;> simp

lemma IsStepProfile.neg {f : ℝ → ℂ} (hf : IsStepProfile f) :
    IsStepProfile (fun u => -f u) := by
  simpa using hf.smul (-1)

lemma IsStepProfile.sub {f g : ℝ → ℂ} (hf : IsStepProfile f) (hg : IsStepProfile g) :
    IsStepProfile (fun u => f u - g u) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma IsStepProfile.conj {f : ℝ → ℂ} (hf : IsStepProfile f) :
    IsStepProfile (fun u => star (f u)) := by
  rcases hf with ⟨pf, hpf, hvf⟩
  refine ⟨pf.map fun p => (p.1, p.2.1, star p.2.2), ?_, ?_⟩
  · intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    exact hpf p hp
  · intro u
    dsimp only
    rw [hvf u]
    clear hpf hvf
    induction pf with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, star_add, ih]
      congr 1
      simp only [Set.indicator]
      split_ifs <;> simp

lemma IsStepProfile.finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, IsStepProfile (f i)) :
    IsStepProfile (fun u => ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsStepProfile.zero
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

lemma IsStepProfile.comp_div {f : ℝ → ℂ} (hf : IsStepProfile f) {y : ℝ} (hy : 0 < y) :
    IsStepProfile (fun u => f (u / y)) := by
  rcases hf with ⟨pf, hpf, hvf⟩
  refine ⟨pf.map fun p => (y * p.1, y * p.2.1, p.2.2), ?_, ?_⟩
  · intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := hpf p hp
    exact ⟨mul_pos hy h1, mul_lt_mul_of_pos_left h2 hy⟩
  · intro u
    dsimp only
    rw [hvf (u / y), List.map_map]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, Set.indicator, Set.mem_Ico, le_div_iff₀ hy, div_lt_iff₀ hy,
      mul_comm p.1 y, mul_comm p.2.1 y]

lemma IsStepProfile.trunc {f : ℝ → ℂ} (hf : IsStepProfile f) {X : ℝ} :
    IsStepProfile (Set.indicator (Set.Ioo 0 X) f) := by
  rcases hf with ⟨pf, hpf, hvf⟩
  let qf := pf.filterMap fun p =>
    if p.1 < min p.2.1 X then some (p.1, min p.2.1 X, p.2.2) else none
  refine ⟨qf, ?_, ?_⟩
  · intro q hq
    simp only [qf, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hq
    rcases hq with ⟨p, hp, hlt, rfl⟩
    exact ⟨(hpf p hp).1, hlt⟩
  · intro u
    have hsum : ∀ l : List (ℝ × ℝ × ℂ), (∀ p ∈ l, 0 < p.1 ∧ p.1 < p.2.1) →
        Set.indicator (Set.Ioo 0 X)
          (fun x => (l.map fun p => Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2) x).sum) u =
        ((l.filterMap fun p =>
          if p.1 < min p.2.1 X then some (p.1, min p.2.1 X, p.2.2) else none).map
          fun p => Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2) u).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons p ps ih =>
        have hp := hl p (by simp)
        have hps : ∀ q ∈ ps, 0 < q.1 ∧ q.1 < q.2.1 := fun q hq => hl q (by simp [hq])
        simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
        rw [show Set.indicator (Set.Ioo 0 X) (fun x =>
              Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2) x +
              (ps.map fun q => Set.indicator (Set.Ico q.1 q.2.1) (fun _ => q.2.2) x).sum) u =
            Set.indicator (Set.Ioo 0 X) (Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2)) u +
            Set.indicator (Set.Ioo 0 X) (fun x =>
              (ps.map fun q => Set.indicator (Set.Ico q.1 q.2.1) (fun _ => q.2.2) x).sum) u by
          simp [Set.indicator]; split_ifs <;> simp]
        rw [ih hps]
        split_ifs with hlt
        · simp only [List.map_cons, List.sum_cons]
          congr 1
          by_cases hu : p.1 ≤ u ∧ u < p.2.1 ∧ u < X
          · have h1 : u ∈ Set.Ioo 0 X := ⟨lt_of_lt_of_le hp.1 hu.1, hu.2.2⟩
            have h2 : u ∈ Set.Ico p.1 p.2.1 := ⟨hu.1, hu.2.1⟩
            have h3 : u ∈ Set.Ico p.1 (min p.2.1 X) := ⟨hu.1, lt_min hu.2.1 hu.2.2⟩
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h3]
          · have h3 : u ∉ Set.Ico p.1 (min p.2.1 X) := fun h =>
              hu ⟨h.1, (lt_min_iff.mp h.2).1, (lt_min_iff.mp h.2).2⟩
            rw [Set.indicator_of_notMem h3]
            by_cases h1 : u ∈ Set.Ioo 0 X
            · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem]
              exact fun h2 => hu ⟨h2.1, h2.2, h1.2⟩
            · rw [Set.indicator_of_notMem h1]
        · rw [show Set.indicator (Set.Ioo 0 X) (Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2)) u = 0 by
            simp only [Set.indicator, Set.mem_Ioo, Set.mem_Ico]
            split_ifs with h1 h2
            · exfalso
              exact hlt (lt_min (lt_of_le_of_lt h2.1 h2.2) (lt_of_le_of_lt h2.1 h1.2))
            · rfl
            · rfl]
          rw [zero_add]
    have heq : f = fun x => (pf.map fun p => Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2) x).sum :=
      funext hvf
    rw [heq]
    exact hsum pf hpf

lemma IsStepProfile.measurable {f : ℝ → ℂ} (hf : IsStepProfile f) : Measurable f := by
  rcases hf with ⟨pf, hpf, hvf⟩
  have : f = fun u => (pf.map fun p => Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2) u).sum :=
    funext hvf
  rw [this]
  clear hpf hvf this
  induction pf with
  | nil => simp [measurable_const]
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (measurable_const.indicator measurableSet_Ico).add ih

lemma IsStepProfile.exists_support_bounds {f : ℝ → ℂ} (hf : IsStepProfile f) :
    ∃ a b M : ℝ, 0 < a ∧ a < b ∧ 0 ≤ M ∧
      (∀ u, u ∉ Set.Ico a b → f u = 0) ∧ (∀ u, ‖f u‖ ≤ M) := by
  rcases hf with ⟨pf, hpf, hvf⟩
  induction pf generalizing f with
  | nil =>
    refine ⟨1, 2, 0, by norm_num, by norm_num, le_rfl, fun u _ => by simp [hvf], fun u => by simp [hvf]⟩
  | cons p ps ih =>
    have hp := hpf p (by simp)
    have hps : ∀ q ∈ ps, 0 < q.1 ∧ q.1 < q.2.1 := fun q hq => hpf q (by simp [hq])
    obtain ⟨a, b, M, ha, hab, hM, hsupp, hbound⟩ := ih hps (fun _ => rfl)
    refine ⟨min p.1 a, max p.2.1 b, ‖p.2.2‖ + M, lt_min hp.1 ha,
      lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le hab (le_max_right _ _)),
      add_nonneg (norm_nonneg _) hM, ?_, ?_⟩
    · intro u hu
      rw [hvf u]
      simp only [List.map_cons, List.sum_cons]
      have h1 : u ∉ Set.Ico p.1 p.2.1 := fun h => hu ⟨(min_le_left _ _).trans h.1, h.2.trans_le (le_max_left _ _)⟩
      have h2 : u ∉ Set.Ico a b := fun h => hu ⟨(min_le_right _ _).trans h.1, h.2.trans_le (le_max_right _ _)⟩
      rw [Set.indicator_of_notMem h1, zero_add]
      exact hsupp u h2
    · intro u
      rw [hvf u]
      simp only [List.map_cons, List.sum_cons]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hbound u))
      simp only [Set.indicator]
      split_ifs
      · exact le_rfl
      · simp

/-- `B(f) = ∫_0^∞ f(u) du/u`. -/
def B_int (f : ℝ → ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), f u / (u : ℂ)

/-- `R(f) = ∫_0^∞ f(u) du/u^2`. -/
def R_int (f : ℝ → ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), f u / (u : ℂ) ^ 2

/-- Mellin transform `H_f(s) = ∫_0^∞ f(u) u^{-s} du/u = ∫_0^∞ f(u) u^{-s-1} du`. -/
def H_mellin (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), f u * (u : ℂ) ^ (-s - 1)

/-- Multiplicative correlation kernel `K_{f₁, f₂}(y) = ∫_0^∞ f₁(u/y) conj(f₂(u)) du/u^2`. -/
def K_corr (f₁ f₂ : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), f₁ (u / y) * star (f₂ u) / (u : ℂ) ^ 2

lemma H_mellin_zero (f : ℝ → ℂ) : H_mellin f 0 = B_int f := by
  unfold H_mellin B_int
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [neg_zero, zero_sub, cpow_neg_one, div_eq_mul_inv]

lemma H_mellin_one (f : ℝ → ℂ) : H_mellin f 1 = R_int f := by
  unfold H_mellin R_int
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [show (-1 - 1 : ℂ) = (-2 : ℤ) by norm_num, cpow_intCast, zpow_neg, zpow_two,
    div_eq_mul_inv, sq]

lemma IsStepProfile.integrableOn_mellin {f : ℝ → ℂ} (hf : IsStepProfile f) (s : ℂ) :
    IntegrableOn (fun u : ℝ => f u * (u : ℂ) ^ (-s - 1)) (Ioi 0) := by
  obtain ⟨a, b, M, ha, _, hM, hsupp, hbound⟩ := hf.exists_support_bounds
  have hmeas : AEStronglyMeasurable (fun u : ℝ => f u * (u : ℂ) ^ (-s - 1)) (volume.restrict (Ioi 0)) :=
    (hf.measurable.aestronglyMeasurable.mul
      (ContinuousOn.aestronglyMeasurable (fun u hu =>
        (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
          (Or.inl (by simp [Set.mem_Ioi.mp hu]))).continuousWithinAt) measurableSet_Ioi))
  have hC : ∀ u ∈ Ioi (0 : ℝ), ‖f u * (u : ℂ) ^ (-s - 1)‖ ≤
      Set.indicator (Set.Ico a b) (fun _ => M * max (a ^ (-s.re - 1)) (b ^ (-s.re - 1))) u := by
    intro u hu
    by_cases hmem : u ∈ Set.Ico a b
    · rw [Set.indicator_of_mem hmem, norm_mul,
        norm_cpow_eq_rpow_re_of_pos hu]
      have hre : (-s - 1).re = -s.re - 1 := by simp
      rw [hre]
      have hu_pos : 0 < u := lt_of_lt_of_le ha hmem.1
      refine mul_le_mul (hbound u) ?_ (Real.rpow_nonneg hu_pos.le _) hM
      rcases le_total (-s.re - 1) 0 with hle | hge
      · exact (Real.rpow_le_rpow_of_nonpos ha hmem.1 hle).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow hu_pos.le hmem.2.le hge).trans (le_max_right _ _)
    · rw [Set.indicator_of_notMem hmem, hsupp u hmem, zero_mul, norm_zero]
  have hint : IntegrableOn (Set.indicator (Set.Ico a b)
      (fun _ => M * max (a ^ (-s.re - 1)) (b ^ (-s.re - 1)))) (Ioi 0) :=
    ((integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator
      measurableSet_Ico).integrableOn
  exact hint.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono hC)

lemma H_mellin_add {f g : ℝ → ℂ} (hf : IsStepProfile f) (hg : IsStepProfile g) (s : ℂ) :
    H_mellin (fun u => f u + g u) s = H_mellin f s + H_mellin g s := by
  unfold H_mellin
  simp_rw [add_mul]
  exact integral_add (hf.integrableOn_mellin s) (hg.integrableOn_mellin s)

lemma H_mellin_smul {f : ℝ → ℂ} (c : ℂ) (s : ℂ) :
    H_mellin (fun u => c * f u) s = c * H_mellin f s := by
  unfold H_mellin
  simp_rw [mul_assoc]
  exact integral_const_mul c _

lemma H_mellin_list_sum (l : List (ℝ × ℝ × ℂ)) (hl : ∀ p ∈ l, 0 < p.1 ∧ p.1 < p.2.1) (s : ℂ) :
    H_mellin (fun u => (l.map fun p => Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2) u).sum) s =
      (l.map fun p => H_mellin (Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2)) s).sum := by
  induction l with
  | nil => simp [H_mellin]
  | cons p ps ih =>
    have hp := hl p (by simp)
    have hps : ∀ q ∈ ps, 0 < q.1 ∧ q.1 < q.2.1 := fun q hq => hl q (by simp [hq])
    have h1 : IsStepProfile (Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2)) :=
      IsStepProfile.indicator_Ico hp.1 hp.2 p.2.2
    have h2 : IsStepProfile (fun u => (ps.map fun q => Set.indicator (Set.Ico q.1 q.2.1) (fun _ => q.2.2) u).sum) :=
      ⟨ps, hps, fun _ => rfl⟩
    simp only [List.map_cons, List.sum_cons]
    rw [H_mellin_add h1 h2 s, ih hps]

lemma H_mellin_indicator_Ico {a b : ℝ} (ha : 0 < a) (hab : a < b) (c : ℂ) (s : ℂ) :
    H_mellin (Set.indicator (Set.Ico a b) (fun _ => c)) s =
      if s = 0 then c * (Real.log (b / a) : ℂ)
      else c * ((a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)) / s := by
  have hb : 0 < b := ha.trans hab
  have hsub : Set.Ico a b ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le ha hx.1
  have h1 : H_mellin (Set.indicator (Set.Ico a b) (fun _ => c)) s =
      ∫ u in a..b, c * (u : ℂ) ^ (-s - 1) := by
    unfold H_mellin
    rw [show (fun u : ℝ => Set.indicator (Set.Ico a b) (fun _ => c) u * (u : ℂ) ^ (-s - 1)) =
        Set.indicator (Set.Ico a b) (fun u : ℝ => c * (u : ℂ) ^ (-s - 1)) by
      ext u; simp [Set.indicator]]
    rw [setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr hsub,
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  rw [h1, intervalIntegral.integral_const_mul]
  split_ifs with hs
  · subst hs
    have hlog : ∫ u in a..b, (u : ℂ) ^ (-(0 : ℂ) - 1) = (Real.log (b / a) : ℂ) := by
      have heq : ∀ u ∈ Set.uIcc a b, (u : ℂ) ^ (-(0 : ℂ) - 1) = ((u⁻¹ : ℝ) : ℂ) := by
        intro u _
        rw [neg_zero, zero_sub, cpow_neg_one, ofReal_inv]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_ofReal,
        integral_inv_of_pos ha hb]
    rw [hlog]
  · have hderiv : ∀ u ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ => -((x : ℂ) ^ (-s)) / s) ((u : ℂ) ^ (-s - 1)) u := by
      intro u hu
      rw [Set.uIcc_of_le hab.le] at hu
      have hu0 : 0 < u := lt_of_lt_of_le ha hu.1
      have hcpowC : HasDerivAt (fun z : ℂ => z ^ (-s)) ((-s) * (u : ℂ) ^ (-s - 1)) (u : ℂ) := by
        simpa using (hasDerivAt_id (u : ℂ)).cpow_const (c := -s) (Or.inl (by simp [hu0]))
      have hcpow : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (u : ℂ) ^ (-s - 1)) u :=
        hcpowC.comp_ofReal
      have h2 := (hcpow.neg).div_const s
      convert h2 using 1
      field_simp [hs]
    have hint : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s - 1)) volume a b := by
      refine ContinuousOn.intervalIntegrable fun u hu => ?_
      rw [Set.uIcc_of_le hab.le] at hu
      have hu0 : 0 < u := lt_of_lt_of_le ha hu.1
      exact (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by simp [hu0]))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring

lemma differentiable_indicator_mellin {a b : ℝ} (ha : 0 < a) (hab : a < b) (c : ℂ) :
    Differentiable ℂ (H_mellin (Set.indicator (Set.Ico a b) (fun _ => c))) := by
  have hb : 0 < b := ha.trans hab
  let g : ℂ → ℂ := H_mellin (Set.indicator (Set.Ico a b) (fun _ => c))
  change Differentiable ℂ g
  have hne : ∀ s : ℂ, s ≠ 0 → DifferentiableAt ℂ g s := by
    intro s hs
    have hev : g =ᶠ[𝓝 s] fun z => c * ((a : ℂ) ^ (-z) - (b : ℂ) ^ (-z)) / z := by
      filter_upwards [eventually_ne_nhds hs] with z hz
      simp [g, H_mellin_indicator_Ico ha hab c z, hz]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact ((differentiableAt_const _).mul
      (((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl (by simp [ha]))).sub
        ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl (by simp [hb]))))).div
      differentiableAt_id hs
  intro s
  rcases eq_or_ne s 0 with rfl | hs
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with z hz using hne z hz
    · refine continuousWithinAt_compl_self.mp ?_
      have hg0 : g 0 = c * (Real.log (b / a) : ℂ) := by
        simp [g, H_mellin_indicator_Ico ha hab c 0]
      have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
      have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
      have hda : HasDerivAt (fun z : ℂ => (a : ℂ) ^ (-z)) (-Complex.log a) 0 := by
        have h := (hasDerivAt_id (0 : ℂ)).neg.const_cpow (Or.inl ha')
        simpa [cpow_zero] using h
      have hdb : HasDerivAt (fun z : ℂ => (b : ℂ) ^ (-z)) (-Complex.log b) 0 := by
        have h := (hasDerivAt_id (0 : ℂ)).neg.const_cpow (Or.inl hb')
        simpa [cpow_zero] using h
      have hd : HasDerivAt (fun z : ℂ => c * ((a : ℂ) ^ (-z) - (b : ℂ) ^ (-z)))
          (c * (Complex.log b - Complex.log a)) 0 := by
        convert (hda.sub hdb).const_mul c using 1
        ring
      have hlim := hd.tendsto_slope_zero
      have hlog : c * (Complex.log b - Complex.log a) = g 0 := by
        rw [hg0, Real.log_div hb.ne' ha.ne', ofReal_sub, ofReal_log hb.le, ofReal_log ha.le]
      rw [hlog] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
      simp [g, H_mellin_indicator_Ico ha hab c z, hz, smul_eq_mul, div_eq_inv_mul]
  · exact hne s hs

lemma IsStepProfile.differentiable_H_mellin {f : ℝ → ℂ} (hf : IsStepProfile f) :
    Differentiable ℂ (H_mellin f) := by
  rcases hf with ⟨pf, hpf, hvf⟩
  have heq : H_mellin f = fun s =>
      (pf.map fun p => H_mellin (Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2)) s).sum := by
    ext s
    rw [show f = fun u => (pf.map fun p => Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2) u).sum
      from funext hvf, H_mellin_list_sum pf hpf s]
  rw [heq]
  clear hvf heq
  induction pf with
  | nil => simp [differentiable_const]
  | cons p ps ih =>
    have hp := hpf p (by simp)
    have hps : ∀ q ∈ ps, 0 < q.1 ∧ q.1 < q.2.1 := fun q hq => hpf q (by simp [hq])
    simp only [List.map_cons, List.sum_cons]
    exact (differentiable_indicator_mellin hp.1 hp.2 p.2.2).add (ih hps)

/-- Uniform strip bound `‖H_mellin f s‖ ≤ C / (1 + |s.im|)` for `σ₁ ≤ s.re ≤ σ₂`. -/
lemma IsStepProfile.norm_H_mellin_le_strip {f : ℝ → ℂ} (hf : IsStepProfile f)
    (σ₁ σ₂ : ℝ) :
    ∃ C > 0, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖H_mellin f s‖ ≤ C / (1 + |s.im|) := by
  rcases hf with ⟨pf, hpf, hvf⟩
  have heq : ∀ s, H_mellin f s =
      (pf.map fun p => H_mellin (Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2)) s).sum := by
    intro s
    rw [show f = fun u => (pf.map fun p => Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2) u).sum
      from funext hvf, H_mellin_list_sum pf hpf s]
  suffices ∀ l : List (ℝ × ℝ × ℂ), (∀ p ∈ l, 0 < p.1 ∧ p.1 < p.2.1) →
      ∃ C > 0, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
        ‖(l.map fun p => H_mellin (Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2)) s).sum‖ ≤
          C / (1 + |s.im|) by
    obtain ⟨C, hC, h⟩ := this pf hpf
    exact ⟨C, hC, fun s h1 h2 => by rw [heq s]; exact h s h1 h2⟩
  intro l hl
  induction l with
  | nil =>
    refine ⟨1, zero_lt_one, fun s _ _ => by simp; positivity⟩
  | cons p ps ih =>
    have hp := hl p (by simp)
    have hps : ∀ q ∈ ps, 0 < q.1 ∧ q.1 < q.2.1 := fun q hq => hl q (by simp [hq])
    obtain ⟨C₂, hC₂, h₂⟩ := ih hps
    have hb : 0 < p.2.1 := hp.1.trans hp.2
    let B : ℝ := max (max (p.1 ^ (-σ₁)) (p.1 ^ (-σ₂))) (max (p.2.1 ^ (-σ₁)) (p.2.1 ^ (-σ₂)))
    have hB : 0 ≤ B := le_trans (Real.rpow_nonneg hp.1.le _)
      ((le_max_left _ _).trans (le_max_left _ _))
    let M₁ : ℝ := ‖p.2.2‖ * (max (p.1 ^ (-σ₁)) (p.1 ^ (-σ₂)) + max (p.2.1 ^ (-σ₁)) (p.2.1 ^ (-σ₂)))
    let M₀ : ℝ := ‖p.2.2‖ * Real.log (p.2.1 / p.1) * B
    let C₁ : ℝ := 2 * (M₀ + M₁) + 1
    have hM₁ : 0 ≤ M₁ := mul_nonneg (norm_nonneg _)
      (add_nonneg (le_trans (Real.rpow_nonneg hp.1.le _) (le_max_left _ _))
        (le_trans (Real.rpow_nonneg hb.le _) (le_max_left _ _)))
    have hlog : 0 ≤ Real.log (p.2.1 / p.1) := Real.log_nonneg ((one_lt_div hp.1).mpr hp.2).le
    have hM₀ : 0 ≤ M₀ := mul_nonneg (mul_nonneg (norm_nonneg _) hlog) hB
    have hC₁ : 0 < C₁ := by linarith
    refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun s h1 h2 => ?_⟩
    simp only [List.map_cons, List.sum_cons]
    refine (norm_add_le _ _).trans ?_
    rw [add_div]
    refine add_le_add ?_ (h₂ s h1 h2)
    have hrpow_le : ∀ x : ℝ, 0 < x → x ^ (-s.re) ≤ max (x ^ (-σ₁)) (x ^ (-σ₂)) := by
      intro x hx
      rcases le_total 1 x with hx1 | hx1
      · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)).trans (le_max_right _ _)
    by_cases him : 1 ≤ |s.im|
    · have hs0 : s ≠ 0 := by
        intro h; rw [h, zero_im, abs_zero] at him; linarith
      rw [H_mellin_indicator_Ico hp.1 hp.2 p.2.2 s, ite_eq_right_iff.mpr (fun h => absurd h hs0),
        norm_div, norm_mul]
      have hnum : ‖(p.1 : ℂ) ^ (-s) - (p.2.1 : ℂ) ^ (-s)‖ ≤
          max (p.1 ^ (-σ₁)) (p.1 ^ (-σ₂)) + max (p.2.1 ^ (-σ₁)) (p.2.1 ^ (-σ₂)) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_cpow_eq_rpow_re_of_pos hp.1, neg_re]; exact hrpow_le p.1 hp.1
        · rw [norm_cpow_eq_rpow_re_of_pos hb, neg_re]; exact hrpow_le p.2.1 hb
      have hden : (1 + |s.im|) / 2 ≤ ‖s‖ := by
        have := abs_im_le_norm s
        linarith
      calc ‖p.2.2‖ * ‖(p.1 : ℂ) ^ (-s) - (p.2.1 : ℂ) ^ (-s)‖ / ‖s‖
          ≤ M₁ / ((1 + |s.im|) / 2) :=
            div_le_div₀ hM₁ (mul_le_mul_of_nonneg_left hnum (norm_nonneg _))
              (by linarith) hden
        _ = 2 * M₁ / (1 + |s.im|) := by
            have hpos : (0 : ℝ) < 1 + |s.im| := by positivity
            field_simp [hpos.ne']
        _ ≤ C₁ / (1 + |s.im|) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            linarith
    · push Not at him
      have hInt : ‖H_mellin (Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2)) s‖ ≤ M₀ := by
        unfold H_mellin
        have hsub : Set.Ico p.1 p.2.1 ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hp.1 hx.1
        rw [show (fun u : ℝ => Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2) u * (u : ℂ) ^ (-s - 1)) =
            Set.indicator (Set.Ico p.1 p.2.1) (fun u : ℝ => p.2.2 * (u : ℂ) ^ (-s - 1)) by
          ext u; simp [Set.indicator]]
        rw [setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr hsub,
          integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp.2.le]
        have hpt : ∀ u ∈ Set.Icc p.1 p.2.1,
            ‖p.2.2 * (u : ℂ) ^ (-s - 1)‖ ≤ ‖p.2.2‖ * B * u⁻¹ := by
          intro u hu
          have hu0 : 0 < u := lt_of_lt_of_le hp.1 hu.1
          rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu0,
            show (-s - 1).re = -s.re + (-1) by simp [sub_eq_add_neg],
            Real.rpow_add hu0, Real.rpow_neg_one, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            (inv_nonneg.mpr hu0.le)
          rcases le_total (-s.re) 0 with hle | hge
          · exact (Real.rpow_le_rpow_of_nonpos hp.1 hu.1 hle).trans
              ((hrpow_le p.1 hp.1).trans (le_max_left _ _))
          · exact (Real.rpow_le_rpow hu0.le hu.2 hge).trans
              ((hrpow_le p.2.1 hb).trans (le_max_right _ _))
        have hintR : IntervalIntegrable (fun u : ℝ => ‖p.2.2‖ * B * u⁻¹) volume p.1 p.2.1 :=
          (ContinuousOn.intervalIntegrable fun u hu => by
            rw [Set.uIcc_of_le hp.2.le] at hu
            exact ((continuousAt_const.mul (continuousAt_inv₀ (lt_of_lt_of_le hp.1 hu.1).ne'))).continuousWithinAt)
        calc ‖∫ u in p.1..p.2.1, p.2.2 * (u : ℂ) ^ (-s - 1)‖
            ≤ ∫ u in p.1..p.2.1, ‖p.2.2 * (u : ℂ) ^ (-s - 1)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hp.2.le
          _ ≤ ∫ u in p.1..p.2.1, ‖p.2.2‖ * B * u⁻¹ := by
              refine intervalIntegral.integral_mono_on hp.2.le ?_ hintR fun u hu => hpt u hu
              exact (ContinuousOn.intervalIntegrable fun u hu => by
                rw [Set.uIcc_of_le hp.2.le] at hu
                exact (continuousAt_const.mul (ContinuousAt.cpow continuous_ofReal.continuousAt
                  continuousAt_const (Or.inl (by simp [lt_of_lt_of_le hp.1 hu.1])))).norm.continuousWithinAt)
          _ = ‖p.2.2‖ * B * Real.log (p.2.1 / p.1) := by
              rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hp.1 hb]
          _ = M₀ := by ring
      calc ‖H_mellin (Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2)) s‖
          ≤ M₀ := hInt
        _ ≤ 2 * M₀ / (1 + |s.im|) := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith
        _ ≤ C₁ / (1 + |s.im|) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            linarith

/-! ### Correlation Kernel `K_corr` and Mellin Inversion -/

lemma K_corr_eq_reciprocal (f₁ f₂ : ℝ → ℂ) (y : ℝ) :
    K_corr f₁ f₂ y = ∫ z in Ioi (0 : ℝ), f₁ (1 / (y * z)) * star (f₂ (1 / z)) := by
  unfold K_corr
  have hmap : (fun z : ℝ => z⁻¹) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨z, hz, h⟩ => h ▸ inv_pos.mpr hz, fun hu => ⟨u⁻¹, inv_pos.mpr hu, inv_inv u⟩⟩
  have hderiv : ∀ z ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(z ^ 2)⁻¹) (Ioi (0 : ℝ)) z :=
    fun z hz => (hasDerivAt_inv (ne_of_gt hz)).hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ => x⁻¹) (Ioi (0 : ℝ)) :=
    fun _ _ _ _ h => inv_injective h
  nth_rewrite 1 [← hmap]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  have hz0 : (z : ℝ) ≠ 0 := ne_of_gt hz
  have hzC : (z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz0
  rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hz)), Complex.real_smul,
    ofReal_inv, ofReal_pow, one_div, one_div, div_eq_mul_inv (z⁻¹) y, ← mul_inv_rev,
    mul_comm y z, ofReal_inv, inv_pow, div_inv_eq_mul]
  field_simp [hzC]

lemma IsStepProfile.integrableOn_K_corr {f₁ f₂ : ℝ → ℂ} (hf₁ : IsStepProfile f₁)
    (hf₂ : IsStepProfile f₂) {y : ℝ} :
    IntegrableOn (fun u : ℝ => f₁ (u / y) * star (f₂ u) / (u : ℂ) ^ 2) (Ioi 0) := by
  obtain ⟨a₂, b₂, M₂, ha₂, _, hM₂, hsupp₂, hbound₂⟩ := hf₂.exists_support_bounds
  obtain ⟨_, _, M₁, _, _, hM₁, _, hbound₁⟩ := hf₁.exists_support_bounds
  have hmeas : AEStronglyMeasurable (fun u : ℝ => f₁ (u / y) * star (f₂ u) / (u : ℂ) ^ 2)
      (volume.restrict (Ioi 0)) := by
    have hm1 : Measurable (fun u : ℝ => f₁ (u / y)) := hf₁.measurable.comp (measurable_id.div_const y)
    have hm2 : Measurable (fun u : ℝ => star (f₂ u)) := hf₂.conj.measurable
    exact ((hm1.mul hm2).div (continuous_ofReal.measurable.pow_const 2)).aestronglyMeasurable
  have hdom : IntegrableOn (Set.indicator (Set.Ico a₂ b₂) (fun _ => M₁ * M₂ / a₂ ^ 2)) (Ioi 0) :=
    ((integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator
      measurableSet_Ico).integrableOn
  refine hdom.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
  by_cases hmem : u ∈ Set.Ico a₂ b₂
  · have hu_pos : 0 < u := hu
    rw [Set.indicator_of_mem hmem, norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hu_pos.le, norm_star]
    refine div_le_div₀ (mul_nonneg hM₁ hM₂)
      (mul_le_mul (hbound₁ _) (hbound₂ _) (norm_nonneg _) hM₁)
      (sq_pos_of_pos ha₂) (pow_le_pow_left₀ ha₂.le hmem.1 2)
  · rw [Set.indicator_of_notMem hmem, hsupp₂ u hmem, star_zero, mul_zero, zero_div, norm_zero]

lemma K_corr_add_left {f₁ f₁' f₂ : ℝ → ℂ} (hf₁ : IsStepProfile f₁) (hf₁' : IsStepProfile f₁')
    (hf₂ : IsStepProfile f₂) (y : ℝ) :
    K_corr (fun u => f₁ u + f₁' u) f₂ y = K_corr f₁ f₂ y + K_corr f₁' f₂ y := by
  unfold K_corr
  simp_rw [add_mul, add_div]
  exact integral_add (hf₁.integrableOn_K_corr hf₂) (hf₁'.integrableOn_K_corr hf₂)

lemma K_corr_add_right {f₁ f₂ f₂' : ℝ → ℂ} (hf₁ : IsStepProfile f₁) (hf₂ : IsStepProfile f₂)
    (hf₂' : IsStepProfile f₂') (y : ℝ) :
    K_corr f₁ (fun u => f₂ u + f₂' u) y = K_corr f₁ f₂ y + K_corr f₁ f₂' y := by
  unfold K_corr
  simp_rw [star_add, mul_add, add_div]
  exact integral_add (hf₁.integrableOn_K_corr hf₂) (hf₁.integrableOn_K_corr hf₂')

lemma K_corr_smul_left (c : ℂ) (f₁ f₂ : ℝ → ℂ) (y : ℝ) :
    K_corr (fun u => c * f₁ u) f₂ y = c * K_corr f₁ f₂ y := by
  unfold K_corr
  simp_rw [mul_assoc, mul_div_assoc]
  exact integral_const_mul c _

lemma K_corr_smul_right (c : ℂ) (f₁ f₂ : ℝ → ℂ) (y : ℝ) :
    K_corr f₁ (fun u => c * f₂ u) y = star c * K_corr f₁ f₂ y := by
  unfold K_corr
  have heq : (fun u : ℝ => f₁ (u / y) * star (c * f₂ u) / (u : ℂ) ^ 2) =
      fun u : ℝ => star c * (f₁ (u / y) * star (f₂ u) / (u : ℂ) ^ 2) := by
    ext u; rw [star_mul']; ring
  rw [heq]
  exact integral_const_mul (star c) _

lemma K_corr_one_conj_symm (f₁ f₂ : ℝ → ℂ) :
    star (K_corr f₂ f₁ 1) = K_corr f₁ f₂ 1 := by
  unfold K_corr
  rw [Complex.star_def, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp [div_one, map_div₀, map_mul, mul_comm, Complex.conj_ofReal]

lemma K_corr_indicator_Ico {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (c₁ c₂ : ℂ) {y : ℝ} (hy : 0 < y) :
    K_corr (Set.indicator (Set.Ico a₁ b₁) (fun _ => c₁))
           (Set.indicator (Set.Ico a₂ b₂) (fun _ => c₂)) y =
      c₁ * star c₂ *
        ((max 0 (min (1 / a₂) (1 / (y * a₁)) - max (1 / b₂) (1 / (y * b₁))) : ℝ) : ℂ) := by
  rw [K_corr_eq_reciprocal]
  have hb₁ : 0 < b₁ := ha₁.trans hab₁
  have hb₂ : 0 < b₂ := ha₂.trans hab₂
  let L := max (1 / b₂) (1 / (y * b₁))
  let U := min (1 / a₂) (1 / (y * a₁))
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hfun : ∀ z ∈ Ioi (0 : ℝ),
      Set.indicator (Set.Ico a₁ b₁) (fun _ => c₁) (1 / (y * z)) *
        star (Set.indicator (Set.Ico a₂ b₂) (fun _ => c₂) (1 / z)) =
      Set.indicator (Set.Ioc L U) (fun _ => c₁ * star c₂) z := by
    intro z hz
    have hyz : 0 < y * z := mul_pos hy hz
    have h1 : 1 / (y * z) ∈ Set.Ico a₁ b₁ ↔ 1 / (y * b₁) < z ∧ z ≤ 1 / (y * a₁) := by
      simp only [Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · rw [div_lt_iff₀ (mul_pos hy hb₁)]
          have : 1 < b₁ * (y * z) := (div_lt_iff₀ hyz).mp h2
          linarith
        · rw [le_div_iff₀ (mul_pos hy ha₁)]
          have : a₁ * (y * z) ≤ 1 := (le_div_iff₀ hyz).mp h1
          linarith
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · rw [le_div_iff₀ hyz]
          have : z * (y * a₁) ≤ 1 := (le_div_iff₀ (mul_pos hy ha₁)).mp h2
          linarith
        · rw [div_lt_iff₀ hyz]
          have : 1 < z * (y * b₁) := (div_lt_iff₀ (mul_pos hy hb₁)).mp h1
          linarith
    have h2 : 1 / z ∈ Set.Ico a₂ b₂ ↔ 1 / b₂ < z ∧ z ≤ 1 / a₂ := by
      simp only [Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(div_lt_iff₀ hb₂).mpr (by linarith [(div_lt_iff₀ hz).mp h2]),
          (le_div_iff₀ ha₂).mpr (by linarith [(le_div_iff₀ hz).mp h1])⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(le_div_iff₀ hz).mpr (by linarith [(le_div_iff₀ ha₂).mp h2]),
          (div_lt_iff₀ hz).mpr (by linarith [(div_lt_iff₀ hb₂).mp h1])⟩
    simp only [Set.indicator, Set.mem_Ioc, L, U, max_lt_iff, le_min_iff]
    by_cases hc1 : 1 / (y * z) ∈ Set.Ico a₁ b₁ <;> by_cases hc2 : 1 / z ∈ Set.Ico a₂ b₂
    · have h1' := h1.mp hc1
      have h2' := h2.mp hc2
      simp only [hc1, hc2, h1'.1, h1'.2, h2'.1, h2'.2, and_self, ↓reduceIte]
    · have hnot : ¬((1 / b₂ < z ∧ 1 / (y * b₁) < z) ∧ z ≤ 1 / a₂ ∧ z ≤ 1 / (y * a₁)) := by
        rintro ⟨⟨ha, _⟩, ⟨hb, _⟩⟩; exact hc2 (h2.mpr ⟨ha, hb⟩)
      simp only [hc1, hc2, hnot, ↓reduceIte, star_zero, mul_zero]
    · have hnot : ¬((1 / b₂ < z ∧ 1 / (y * b₁) < z) ∧ z ≤ 1 / a₂ ∧ z ≤ 1 / (y * a₁)) := by
        rintro ⟨⟨_, ha⟩, ⟨_, hb⟩⟩; exact hc1 (h1.mpr ⟨ha, hb⟩)
      simp only [hc1, hc2, hnot, ↓reduceIte, zero_mul]
    · have hnot : ¬((1 / b₂ < z ∧ 1 / (y * b₁) < z) ∧ z ≤ 1 / a₂ ∧ z ≤ 1 / (y * a₁)) := by
        rintro ⟨⟨_, ha⟩, ⟨_, hb⟩⟩; exact hc1 (h1.mpr ⟨ha, hb⟩)
      simp only [hc1, hc2, hnot, ↓reduceIte, zero_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, setIntegral_indicator measurableSet_Ioc,
    show Ioi (0 : ℝ) ∩ Ioc L U = Ioc L U from Set.inter_eq_right.mpr (fun z hz => hL_pos.trans hz.1),
    setIntegral_const, Complex.real_smul, Measure.real, Real.volume_Ioc]
  rcases le_total L U with hLU | hUL
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hLU), max_eq_right (sub_nonneg.mpr hLU)]
    change (U - L : ℝ) * (c₁ * star c₂) = c₁ * star c₂ * (U - L : ℝ)
    ring
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hUL), ENNReal.toReal_zero,
      max_eq_left (sub_nonpos.mpr hUL)]
    simp

lemma K_corr_list_expand {l₁ l₂ : List (ℝ × ℝ × ℂ)}
    (hl₁ : ∀ p ∈ l₁, 0 < p.1 ∧ p.1 < p.2.1) (hl₂ : ∀ q ∈ l₂, 0 < q.1 ∧ q.1 < q.2.1)
    (y : ℝ) :
    K_corr (fun u => (l₁.map fun p => Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2) u).sum)
           (fun u => (l₂.map fun q => Set.indicator (Set.Ico q.1 q.2.1) (fun _ => q.2.2) u).sum) y =
      (l₁.map fun p => (l₂.map fun q =>
        K_corr (Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2))
               (Set.indicator (Set.Ico q.1 q.2.1) (fun _ => q.2.2)) y).sum).sum := by
  induction l₁ with
  | nil => simp [K_corr]
  | cons p ps ih =>
    have hp := hl₁ p (by simp)
    have hps : ∀ r ∈ ps, 0 < r.1 ∧ r.1 < r.2.1 := fun r hr => hl₁ r (by simp [hr])
    have h1 : IsStepProfile (Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2)) :=
      IsStepProfile.indicator_Ico hp.1 hp.2 p.2.2
    have hps' : IsStepProfile (fun u => (ps.map fun r => Set.indicator (Set.Ico r.1 r.2.1) (fun _ => r.2.2) u).sum) :=
      ⟨ps, hps, fun _ => rfl⟩
    have h2 : IsStepProfile (fun u => (l₂.map fun q => Set.indicator (Set.Ico q.1 q.2.1) (fun _ => q.2.2) u).sum) :=
      ⟨l₂, hl₂, fun _ => rfl⟩
    simp only [List.map_cons, List.sum_cons]
    rw [K_corr_add_left h1 hps' h2 y, ih hps]
    congr 1
    clear ih hps hps' h2
    induction l₂ with
    | nil => simp [K_corr]
    | cons q qs ih₂ =>
      have hq := hl₂ q (by simp)
      have hqs : ∀ r ∈ qs, 0 < r.1 ∧ r.1 < r.2.1 := fun r hr => hl₂ r (by simp [hr])
      have hq' : IsStepProfile (Set.indicator (Set.Ico q.1 q.2.1) (fun _ => q.2.2)) :=
        IsStepProfile.indicator_Ico hq.1 hq.2 q.2.2
      have hqs' : IsStepProfile (fun u => (qs.map fun r => Set.indicator (Set.Ico r.1 r.2.1) (fun _ => r.2.2) u).sum) :=
        ⟨qs, hqs, fun _ => rfl⟩
      simp only [List.map_cons, List.sum_cons]
      rw [K_corr_add_right h1 hq' hqs' y, ih₂ hqs]

lemma IsStepProfile.continuousOn_K_corr {f₁ f₂ : ℝ → ℂ}
    (hf₁ : IsStepProfile f₁) (hf₂ : IsStepProfile f₂) :
    ContinuousOn (K_corr f₁ f₂) (Ioi 0) := by
  rcases hf₁ with ⟨l₁, hl₁, hv₁⟩
  rcases hf₂ with ⟨l₂, hl₂, hv₂⟩
  have heq : ∀ y ∈ Ioi (0 : ℝ), K_corr f₁ f₂ y =
      (l₁.map fun p => (l₂.map fun q =>
        p.2.2 * star q.2.2 *
          ((max 0 (min (1 / q.1) (1 / (y * p.1)) - max (1 / q.2.1) (1 / (y * p.2.1))) : ℝ) : ℂ)).sum).sum := by
    intro y hy
    rw [show f₁ = _ from funext hv₁, show f₂ = _ from funext hv₂, K_corr_list_expand hl₁ hl₂ y]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    congr 1
    refine List.map_congr_left fun q hq => ?_
    exact K_corr_indicator_Ico (hl₁ p hp).1 (hl₁ p hp).2 (hl₂ q hq).1 (hl₂ q hq).2 p.2.2 q.2.2 hy
  refine ContinuousOn.congr ?_ heq
  clear heq hv₁ hv₂
  induction l₁ with
  | nil => simp [continuousOn_const]
  | cons p ps ih =>
    have hp := hl₁ p (by simp)
    have hps : ∀ r ∈ ps, 0 < r.1 ∧ r.1 < r.2.1 := fun r hr => hl₁ r (by simp [hr])
    simp only [List.map_cons, List.sum_cons]
    refine ContinuousOn.add ?_ (ih hps)
    clear ih hps
    induction l₂ with
    | nil => simp [continuousOn_const]
    | cons q qs ih₂ =>
      have hq := hl₂ q (by simp)
      have hqs : ∀ r ∈ qs, 0 < r.1 ∧ r.1 < r.2.1 := fun r hr => hl₂ r (by simp [hr])
      simp only [List.map_cons, List.sum_cons]
      refine ContinuousOn.add ?_ (ih₂ hqs)
      refine continuousOn_const.mul (continuous_ofReal.comp_continuousOn ?_)
      have h1 : ContinuousOn (fun y : ℝ => 1 / (y * p.1)) (Ioi 0) :=
        continuousOn_const.div (continuousOn_id.mul continuousOn_const)
          fun y hy => mul_ne_zero (ne_of_gt hy) hp.1.ne'
      have h2 : ContinuousOn (fun y : ℝ => 1 / (y * p.2.1)) (Ioi 0) :=
        continuousOn_const.div (continuousOn_id.mul continuousOn_const)
          fun y hy => mul_ne_zero (ne_of_gt hy) (hp.1.trans hp.2).ne'
      exact continuousOn_const.sup
        ((continuousOn_const.inf h1).sub (continuousOn_const.sup h2))

lemma IsStepProfile.K_corr_compact_support {f₁ f₂ : ℝ → ℂ}
    (hf₁ : IsStepProfile f₁) (hf₂ : IsStepProfile f₂) :
    ∃ Y₁ Y₂ : ℝ, 0 < Y₁ ∧ Y₁ < Y₂ ∧ ∀ y > 0, y ∉ Set.Icc Y₁ Y₂ → K_corr f₁ f₂ y = 0 := by
  obtain ⟨a₁, b₁, _, ha₁, hab₁, _, hs₁, _⟩ := hf₁.exists_support_bounds
  obtain ⟨a₂, b₂, _, ha₂, hab₂, _, hs₂, _⟩ := hf₂.exists_support_bounds
  have hb₁ : 0 < b₁ := ha₁.trans hab₁
  have hb₂ : 0 < b₂ := ha₂.trans hab₂
  refine ⟨a₂ / b₁, b₂ / a₁, div_pos ha₂ hb₁, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hb₁ ha₁]
    exact mul_lt_mul hab₂ (le_of_lt hab₁) ha₁ hb₂.le
  · intro y hy hnot
    unfold K_corr
    refine setIntegral_eq_zero_of_forall_eq_zero fun u _ => ?_
    by_cases h2 : u ∈ Set.Ico a₂ b₂
    · have h1 : u / y ∉ Set.Ico a₁ b₁ := by
        intro hmem
        apply hnot
        refine ⟨?_, ?_⟩
        · rw [div_le_iff₀ hb₁]
          have : u < b₁ * y := (div_lt_iff₀ hy).mp hmem.2
          linarith [h2.1]
        · rw [le_div_iff₀ ha₁]
          have : a₁ * y ≤ u := (le_div_iff₀ hy).mp hmem.1
          linarith [h2.2]
      rw [hs₁ (u / y) h1, zero_mul, zero_div]
    · rw [hs₂ u h2, star_zero, mul_zero, zero_div]

lemma IsStepProfile.K_corr_lipschitz_at_one {f₁ f₂ : ℝ → ℂ}
    (hf₁ : IsStepProfile f₁) (hf₂ : IsStepProfile f₂) :
    ∃ L ≥ 0, ∀ x ≥ 0, ‖K_corr f₁ f₂ (Real.exp x) - K_corr f₁ f₂ 1‖ ≤ L * x := by
  rcases hf₁ with ⟨l₁, hl₁, hv₁⟩
  rcases hf₂ with ⟨l₂, hl₂, hv₂⟩
  have hlip_single : ∀ (a₁ b₁ a₂ b₂ : ℝ), 0 < a₁ → a₁ < b₁ → 0 < a₂ → a₂ < b₂ →
      ∀ (c₁ c₂ : ℂ), ∃ L ≥ 0, ∀ x ≥ 0,
        ‖K_corr (Set.indicator (Set.Ico a₁ b₁) (fun _ => c₁))
                (Set.indicator (Set.Ico a₂ b₂) (fun _ => c₂)) (Real.exp x) -
         K_corr (Set.indicator (Set.Ico a₁ b₁) (fun _ => c₁))
                (Set.indicator (Set.Ico a₂ b₂) (fun _ => c₂)) 1‖ ≤ L * x := by
    intro a₁ b₁ a₂ b₂ ha₁ hab₁ ha₂ hab₂ c₁ c₂
    have hb₁ : 0 < b₁ := ha₁.trans hab₁
    refine ⟨‖c₁ * star c₂‖ * (1 / a₁ + 1 / b₁), by positivity, fun x hx => ?_⟩
    rw [K_corr_indicator_Ico ha₁ hab₁ ha₂ hab₂ c₁ c₂ (Real.exp_pos x),
      K_corr_indicator_Ico ha₁ hab₁ ha₂ hab₂ c₁ c₂ zero_lt_one, ← mul_sub, norm_mul,
      ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (c₁ * star c₂))
    have hexp : |1 - Real.exp (-x)| ≤ x := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)))]
      linarith [Real.add_one_le_exp (-x)]
    have hmax : ∀ u v : ℝ, |max (0 : ℝ) u - max (0 : ℝ) v| ≤ |u - v| := fun u v => by
      rw [max_comm 0 u, max_comm 0 v]; exact abs_max_sub_max_le_abs u v 0
    have hmin_r : ∀ r u v : ℝ, |min r u - min r v| ≤ |u - v| := fun r u v => by
      have h1 : min r u = -max (-r) (-u) := by rw [← min_neg_neg, neg_neg, neg_neg]
      have h2 : min r v = -max (-r) (-v) := by rw [← min_neg_neg, neg_neg, neg_neg]
      rw [h1, h2, neg_sub_neg, max_comm (-r) (-v), max_comm (-r) (-u),
        show u - v = -v - -u by ring]
      exact abs_max_sub_max_le_abs (-v) (-u) (-r)
    have hmax_r : ∀ r u v : ℝ, |max r u - max r v| ≤ |u - v| := fun r u v => by
      rw [max_comm r u, max_comm r v]; exact abs_max_sub_max_le_abs u v r
    calc |max (0 : ℝ) (min (1 / a₂) (1 / (Real.exp x * a₁)) - max (1 / b₂) (1 / (Real.exp x * b₁))) -
          max (0 : ℝ) (min (1 / a₂) (1 / (1 * a₁)) - max (1 / b₂) (1 / (1 * b₁)))|
        ≤ |(min (1 / a₂) (1 / (Real.exp x * a₁)) - max (1 / b₂) (1 / (Real.exp x * b₁))) -
           (min (1 / a₂) (1 / (1 * a₁)) - max (1 / b₂) (1 / (1 * b₁)))| := hmax _ _
      _ = |(min (1 / a₂) (1 / (Real.exp x * a₁)) - min (1 / a₂) (1 / (1 * a₁))) -
           (max (1 / b₂) (1 / (Real.exp x * b₁)) - max (1 / b₂) (1 / (1 * b₁)))| := by ring_nf
      _ ≤ |min (1 / a₂) (1 / (Real.exp x * a₁)) - min (1 / a₂) (1 / (1 * a₁))| +
          |max (1 / b₂) (1 / (Real.exp x * b₁)) - max (1 / b₂) (1 / (1 * b₁))| := abs_sub _ _
      _ ≤ |1 / (Real.exp x * a₁) - 1 / (1 * a₁)| + |1 / (Real.exp x * b₁) - 1 / (1 * b₁)| :=
          add_le_add (hmin_r _ _ _) (hmax_r _ _ _)
      _ = (1 / a₁) * |1 - Real.exp (-x)| + (1 / b₁) * |1 - Real.exp (-x)| := by
          have h1 : 1 / (Real.exp x * a₁) - 1 / (1 * a₁) = -(1 / a₁) * (1 - Real.exp (-x)) := by
            rw [Real.exp_neg]; field_simp [ha₁.ne', (Real.exp_pos x).ne']; ring
          have h2 : 1 / (Real.exp x * b₁) - 1 / (1 * b₁) = -(1 / b₁) * (1 - Real.exp (-x)) := by
            rw [Real.exp_neg]; field_simp [hb₁.ne', (Real.exp_pos x).ne']; ring
          rw [h1, h2, abs_mul, abs_mul, abs_neg, abs_neg,
            abs_of_pos (one_div_pos.mpr ha₁), abs_of_pos (one_div_pos.mpr hb₁)]
      _ = (1 / a₁ + 1 / b₁) * |1 - Real.exp (-x)| := by ring
      _ ≤ (1 / a₁ + 1 / b₁) * x := mul_le_mul_of_nonneg_left hexp (by positivity)
  have heq : ∀ y, K_corr f₁ f₂ y =
      (l₁.map fun p => (l₂.map fun q =>
        K_corr (Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2))
               (Set.indicator (Set.Ico q.1 q.2.1) (fun _ => q.2.2)) y).sum).sum := by
    intro y
    rw [show f₁ = _ from funext hv₁, show f₂ = _ from funext hv₂, K_corr_list_expand hl₁ hl₂ y]
  suffices ∀ l₁' l₂' : List (ℝ × ℝ × ℂ),
      (∀ p ∈ l₁', 0 < p.1 ∧ p.1 < p.2.1) → (∀ q ∈ l₂', 0 < q.1 ∧ q.1 < q.2.1) →
      ∃ L ≥ 0, ∀ x ≥ 0,
        ‖(l₁'.map fun p => (l₂'.map fun q =>
            K_corr (Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2))
                   (Set.indicator (Set.Ico q.1 q.2.1) (fun _ => q.2.2)) (Real.exp x)).sum).sum -
         (l₁'.map fun p => (l₂'.map fun q =>
            K_corr (Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2))
                   (Set.indicator (Set.Ico q.1 q.2.1) (fun _ => q.2.2)) 1).sum).sum‖ ≤ L * x by
    obtain ⟨L, hL, h⟩ := this l₁ l₂ hl₁ hl₂
    exact ⟨L, hL, fun x hx => by rw [heq (Real.exp x), heq 1]; exact h x hx⟩
  intro l₁' l₂' hl₁' hl₂'
  induction l₁' with
  | nil => exact ⟨0, le_rfl, fun x _ => by simp⟩
  | cons p ps ih =>
    have hp := hl₁' p (by simp)
    have hps : ∀ r ∈ ps, 0 < r.1 ∧ r.1 < r.2.1 := fun r hr => hl₁' r (by simp [hr])
    obtain ⟨L₂, hL₂, h₂⟩ := ih hps
    suffices ∃ L₁ ≥ 0, ∀ x ≥ 0,
        ‖(l₂'.map fun q => K_corr (Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2))
            (Set.indicator (Set.Ico q.1 q.2.1) (fun _ => q.2.2)) (Real.exp x)).sum -
         (l₂'.map fun q => K_corr (Set.indicator (Set.Ico p.1 p.2.1) (fun _ => p.2.2))
            (Set.indicator (Set.Ico q.1 q.2.1) (fun _ => q.2.2)) 1).sum‖ ≤ L₁ * x by
      obtain ⟨L₁, hL₁, h₁⟩ := this
      refine ⟨L₁ + L₂, add_nonneg hL₁ hL₂, fun x hx => ?_⟩
      simp only [List.map_cons, List.sum_cons]
      rw [add_sub_add_comm, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (h₁ x hx) (h₂ x hx))
    clear ih hps L₂ hL₂ h₂
    induction l₂' with
    | nil => exact ⟨0, le_rfl, fun x _ => by simp⟩
    | cons q qs ih₂ =>
      have hq := hl₂' q (by simp)
      have hqs : ∀ r ∈ qs, 0 < r.1 ∧ r.1 < r.2.1 := fun r hr => hl₂' r (by simp [hr])
      obtain ⟨La, hLa, ha⟩ := hlip_single p.1 p.2.1 q.1 q.2.1 hp.1 hp.2 hq.1 hq.2 p.2.2 q.2.2
      obtain ⟨Lb, hLb, hb⟩ := ih₂ hqs
      refine ⟨La + Lb, add_nonneg hLa hLb, fun x hx => ?_⟩
      simp only [List.map_cons, List.sum_cons]
      rw [add_sub_add_comm, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (ha x hx) (hb x hx))

/-- Helper: `((a / b : ℝ) : ℂ) ^ s = (a : ℂ) ^ s / (b : ℂ) ^ s` for `0 < a, 0 < b`. -/
private lemma ofReal_div_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    ((a / b : ℝ) : ℂ) ^ s = (a : ℂ) ^ s / (b : ℂ) ^ s := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos ha hb).ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hb.ne'),
    ← ofReal_log (div_pos ha hb).le, ← ofReal_log ha.le, ← ofReal_log hb.le,
    Real.log_div ha.ne' hb.ne', ofReal_sub, sub_mul, Complex.exp_sub]

/-- Helper: `star ((u : ℂ) ^ s) = (u : ℂ) ^ (star s)` for `0 < u`. -/
private lemma star_ofReal_cpow {u : ℝ} (hu : 0 < u) (s : ℂ) :
    star ((u : ℂ) ^ s) = (u : ℂ) ^ (star s) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'),
    ← ofReal_log hu.le, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

/-- Mellin transform of `K_corr`:
`∫_0^∞ K_{f₁, f₂}(y) y^{s-1} dy = H_{f₁}(s) * conj(H_{f₂}(1 - conj s))`. -/
lemma integral_K_corr_mul_cpow {f₁ f₂ : ℝ → ℂ} (hf₁ : IsStepProfile f₁) (hf₂ : IsStepProfile f₂)
    (s : ℂ) :
    ∫ y in Ioi (0 : ℝ), K_corr f₁ f₂ y * (y : ℂ) ^ (s - 1) =
      H_mellin f₁ s * star (H_mellin f₂ (1 - star s)) := by
  let F : ℝ → ℝ → ℂ := fun y u =>
    f₁ (u / y) * star (f₂ u) / (u : ℂ) ^ 2 * (y : ℂ) ^ (s - 1)
  have h1 : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    obtain ⟨a₁, b₁, M₁, ha₁, hab₁, hM₁, hs₁, hb₁⟩ := hf₁.exists_support_bounds
    obtain ⟨a₂, b₂, M₂, ha₂, hab₂, hM₂, hs₂, hb₂⟩ := hf₂.exists_support_bounds
    have hY₁ : 0 < a₂ / b₁ := div_pos ha₂ (ha₁.trans hab₁)
    have hY₂ : 0 < b₂ / a₁ := div_pos (ha₂.trans hab₂) ha₁
    let C : ℝ := M₁ * M₂ / a₂ ^ 2 * max ((a₂ / b₁) ^ (s.re - 1)) ((b₂ / a₁) ^ (s.re - 1))
    have hC_nn : 0 ≤ C := mul_nonneg (div_nonneg (mul_nonneg hM₁ hM₂) (sq_nonneg _))
      (le_trans (Real.rpow_nonneg hY₁.le _) (le_max_left _ _))
    have hmeas : AEStronglyMeasurable (Function.uncurry F)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hm1 : Measurable (fun p : ℝ × ℝ => f₁ (p.2 / p.1)) :=
        hf₁.measurable.comp (measurable_snd.div measurable_fst)
      have hm2 : Measurable (fun p : ℝ × ℝ => star (f₂ p.2)) :=
        hf₂.conj.measurable.comp measurable_snd
      have hm3 : Measurable (fun p : ℝ × ℝ => (p.2 : ℂ) ^ 2) :=
        (continuous_ofReal.measurable.comp measurable_snd).pow_const 2
      have hm4 : AEStronglyMeasurable (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (s - 1))
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
        rw [Measure.prod_restrict]
        refine ContinuousOn.aestronglyMeasurable (fun p hp => ?_)
          (measurableSet_Ioi.prod measurableSet_Ioi)
        have hp1 : 0 < p.1 := hp.1
        exact (ContinuousAt.cpow (continuous_ofReal.continuousAt.comp continuousAt_fst)
          continuousAt_const (Or.inl (by simp [hp1]))).continuousWithinAt
      exact ((hm1.mul hm2).div hm3).aestronglyMeasurable.mul hm4
    have hdom : Integrable (fun p : ℝ × ℝ =>
        Set.indicator (Set.Icc (a₂ / b₁) (b₂ / a₁)) (fun _ => C) p.1 *
        Set.indicator (Set.Ico a₂ b₂) (fun _ => (1 : ℝ)) p.2)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      refine Integrable.mul_prod ?_ ?_
      · exact ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
          measurableSet_Icc).integrableOn
      · exact ((integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator
          measurableSet_Ico).integrableOn
    refine hdom.mono' hmeas ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    rcases hp with ⟨hp1, hp2⟩
    change 0 < p.1 at hp1
    change 0 < p.2 at hp2
    dsimp only [Function.uncurry, F]
    by_cases h2 : p.2 ∈ Set.Ico a₂ b₂
    · by_cases h1' : p.2 / p.1 ∈ Set.Ico a₁ b₁
      · have hy : p.1 ∈ Set.Icc (a₂ / b₁) (b₂ / a₁) := by
          refine ⟨(div_le_iff₀ (ha₁.trans hab₁)).mpr ?_, (le_div_iff₀ ha₁).mpr ?_⟩
          · have : p.2 < b₁ * p.1 := (div_lt_iff₀ hp1).mp h1'.2
            linarith [h2.1]
          · have : a₁ * p.1 ≤ p.2 := (le_div_iff₀ hp1).mp h1'.1
            linarith [h2.2]
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem h2, mul_one, norm_mul, norm_div,
          norm_mul, norm_star, norm_pow, Complex.norm_real, Real.norm_of_nonneg hp2.le,
          norm_cpow_eq_rpow_re_of_pos hp1, show (s - 1).re = s.re - 1 by simp]
        refine mul_le_mul ?_ ?_ (Real.rpow_nonneg hp1.le _) (by positivity)
        · exact div_le_div₀ (mul_nonneg hM₁ hM₂)
            (mul_le_mul (hb₁ _) (hb₂ _) (norm_nonneg _) hM₁)
            (sq_pos_of_pos ha₂) (pow_le_pow_left₀ ha₂.le h2.1 2)
        · rcases le_total (s.re - 1) 0 with hle | hge
          · exact (Real.rpow_le_rpow_of_nonpos hY₁ hy.1 hle).trans (le_max_left _ _)
          · exact (Real.rpow_le_rpow hp1.le hy.2 hge).trans (le_max_right _ _)
      · rw [hs₁ _ h1', zero_mul, zero_div, zero_mul, norm_zero]
        exact mul_nonneg (Set.indicator_apply_nonneg fun _ => hC_nn)
          (Set.indicator_apply_nonneg fun _ => zero_le_one)
    · rw [hs₂ _ h2, star_zero, mul_zero, zero_div, zero_mul, norm_zero]
      exact mul_nonneg (Set.indicator_apply_nonneg fun _ => hC_nn)
        (Set.indicator_apply_nonneg fun _ => zero_le_one)
  have hswap := integral_integral_swap h1
  have hlhs : ∫ y in Ioi (0 : ℝ), K_corr f₁ f₂ y * (y : ℂ) ^ (s - 1) =
      ∫ y in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), F y u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    unfold K_corr
    exact (integral_mul_const _ _).symm
  rw [hlhs, hswap]
  have hinner : ∀ u ∈ Ioi (0 : ℝ),
      ∫ y in Ioi (0 : ℝ), F y u =
      H_mellin f₁ s * (star (f₂ u) * (u : ℂ) ^ (s - 2)) := by
    intro u hu
    have hmap : (fun v : ℝ => u / v) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext y
      simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨fun ⟨v, hv, h⟩ => h ▸ div_pos hu hv,
        fun hy => ⟨u / y, div_pos hu hy, div_div_cancel₀ hu.ne'⟩⟩
    have hderiv : ∀ v ∈ Ioi (0 : ℝ),
        HasDerivWithinAt (fun x : ℝ => u / x) (-(u / v ^ 2)) (Ioi 0) v := by
      intro v hv
      have := (hasDerivAt_inv (ne_of_gt hv)).const_mul u
      simpa [div_eq_mul_inv, mul_neg] using this.hasDerivWithinAt
    have hinj : Set.InjOn (fun x : ℝ => u / x) (Ioi (0 : ℝ)) := by
      intro v₁ hv₁ v₂ hv₂ h
      have h1 : u * v₂ = u * v₁ := (div_eq_div_iff (ne_of_gt hv₁) (ne_of_gt hv₂)).mp h
      exact (mul_left_cancel₀ hu.ne' h1).symm
    nth_rewrite 1 [← hmap]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    have hcongr : ∀ v ∈ Ioi (0 : ℝ),
        |-(u / v ^ 2)| • F (u / v) u =
        (f₁ v * (v : ℂ) ^ (-s - 1)) * (star (f₂ u) * (u : ℂ) ^ (s - 2)) := by
      intro v hv
      have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
      have hv0 : (v : ℂ) ≠ 0 := ofReal_ne_zero.mpr hv.ne'
      dsimp only [F]
      rw [abs_neg, abs_of_pos (div_pos hu (sq_pos_of_pos hv)), div_div_cancel₀ hu.ne',
        Complex.real_smul, ofReal_div, ofReal_pow, ofReal_div_cpow hu hv]
      have hu_eq : (u : ℂ) / (u : ℂ) ^ 2 * (u : ℂ) ^ (s - 1) = (u : ℂ) ^ (s - 2) := by
        rw [show (s - 2 : ℂ) = (s - 1) + (-1) by ring, cpow_add _ _ hu0, cpow_neg_one]
        field_simp [hu0]
      have hv_eq : ((v : ℂ) ^ 2)⁻¹ * ((v : ℂ) ^ (s - 1))⁻¹ = (v : ℂ) ^ (-s - 1) := by
        rw [← cpow_neg, show (v : ℂ) ^ 2 = (v : ℂ) ^ (2 : ℂ) by norm_cast,
          ← cpow_neg, ← cpow_add _ _ hv0]
        congr 1; ring
      calc (u : ℂ) / (v : ℂ) ^ 2 * (f₁ v * star (f₂ u) / (u : ℂ) ^ 2 * ((u : ℂ) ^ (s - 1) / (v : ℂ) ^ (s - 1)))
          = f₁ v * (((v : ℂ) ^ 2)⁻¹ * ((v : ℂ) ^ (s - 1))⁻¹) *
            (star (f₂ u) * ((u : ℂ) / (u : ℂ) ^ 2 * (u : ℂ) ^ (s - 1))) := by ring
        _ = (f₁ v * (v : ℂ) ^ (-s - 1)) * (star (f₂ u) * (u : ℂ) ^ (s - 2)) := by
            rw [hu_eq, hv_eq]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const]
    rfl
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
  congr 1
  unfold H_mellin
  rw [Complex.star_def, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [map_mul, ← Complex.star_def, star_ofReal_cpow hu]
  congr 2
  simp
  ring

/-- Mellin inversion of `K_corr` along any vertical line `Re s = σ`. -/
lemma K_corr_eq_mellin_inversion {f₁ f₂ : ℝ → ℂ} (hf₁ : IsStepProfile f₁) (hf₂ : IsStepProfile f₂)
    (σ : ℝ) {y : ℝ} (hy : 0 < y) :
    K_corr f₁ f₂ y = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, H_mellin f₁ ⟨σ, t⟩ * star (H_mellin f₂ ⟨1 - σ, t⟩) *
        (y : ℂ) ^ (-(⟨σ, t⟩ : ℂ)) := by
  let g : ℝ → ℂ := fun x => K_corr f₁ f₂ (Real.exp (-x)) * exp (-(σ : ℂ) * x)
  have hg_cont : Continuous g := by
    refine Continuous.mul ?_ (by fun_prop)
    exact hf₁.continuousOn_K_corr hf₂ |>.comp_continuous (Real.continuous_exp.comp continuous_neg)
      (fun x => Real.exp_pos (-x))
  have hg_int : Integrable g := by
    obtain ⟨Y₁, Y₂, hY₁, _, hsupp⟩ := hf₁.K_corr_compact_support hf₂
    have hsupp_g : ∀ x, x ∉ Set.Icc (-Real.log Y₂) (-Real.log Y₁) → g x = 0 := by
      intro x hx
      have hnot : Real.exp (-x) ∉ Set.Icc Y₁ Y₂ := by
        intro hmem
        apply hx
        have h1 : Real.log Y₁ ≤ -x := by
          rw [← Real.log_exp (-x)]; exact Real.log_le_log hY₁ hmem.1
        have h2 : -x ≤ Real.log Y₂ := by
          rw [← Real.log_exp (-x)]; exact Real.log_le_log (Real.exp_pos _) hmem.2
        exact ⟨by linarith, by linarith⟩
      simp [g, hsupp (Real.exp (-x)) (Real.exp_pos (-x)) hnot]
    have hcomp : HasCompactSupport g := by
      refine HasCompactSupport.of_support_subset_isCompact
        (K := Set.Icc (-Real.log Y₂) (-Real.log Y₁)) isCompact_Icc fun x hx => ?_
      by_contra hnot
      exact hx (hsupp_g x hnot)
    exact hg_cont.integrable_of_hasCompactSupport hcomp
  have hg_fourier : ∀ ξ : ℝ,
      𝓕 g ξ = H_mellin f₁ ⟨σ, 2 * Real.pi * ξ⟩ * star (H_mellin f₂ ⟨1 - σ, 2 * Real.pi * ξ⟩) := by
    intro ξ
    let s : ℂ := ⟨σ, 2 * Real.pi * ξ⟩
    have hs1 : 1 - star s = ⟨1 - σ, 2 * Real.pi * ξ⟩ := by
      apply Complex.ext <;> simp [s]
    rw [← hs1, ← integral_K_corr_mul_cpow hf₁ hf₂ s, Real.fourier_eq']
    have hmap : (fun x : ℝ => Real.exp (-x)) '' Set.univ = Ioi (0 : ℝ) := by
      ext y'
      simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
      exact ⟨fun ⟨x, hx⟩ => hx ▸ Real.exp_pos _,
        fun hy' => ⟨-Real.log y', by rw [neg_neg, Real.exp_log hy']⟩⟩
    have hderiv : ∀ x ∈ (Set.univ : Set ℝ),
        HasDerivWithinAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) Set.univ x := by
      intro x _
      have hd : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
        (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      exact (by simpa [mul_neg_one] using hd : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x).hasDerivWithinAt
    have hinj : Set.InjOn (fun t : ℝ => Real.exp (-t)) Set.univ :=
      fun _ _ _ _ h => neg_injective (Real.exp_injective h)
    rw [← hmap, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj,
      Measure.restrict_univ]
    congr 1
    ext x
    simp only [g, Real.inner_apply, smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos (-x)),
      Complex.real_smul]
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos (-x)).ne'),
      ← ofReal_log (Real.exp_pos (-x)).le, Real.log_exp, ofReal_exp]
    have hexp_eq : exp (((-2 * Real.pi * (x * ξ) : ℝ) : ℂ) * I) * exp (-(σ : ℂ) * (x : ℂ)) =
        exp ((-x : ℝ) : ℂ) * exp (((-x : ℝ) : ℂ) * (s - 1)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hs_eq : s = (σ : ℂ) + (2 * Real.pi * ξ : ℝ) * I := mk_eq_add_mul_I σ (2 * Real.pi * ξ)
      rw [hs_eq]
      push_cast
      ring
    calc exp (((-2 * Real.pi * (x * ξ) : ℝ) : ℂ) * I) * (K_corr f₁ f₂ (Real.exp (-x)) * exp (-(σ : ℂ) * (x : ℂ)))
        = K_corr f₁ f₂ (Real.exp (-x)) *
            (exp (((-2 * Real.pi * (x * ξ) : ℝ) : ℂ) * I) * exp (-(σ : ℂ) * (x : ℂ))) := by ring
      _ = K_corr f₁ f₂ (Real.exp (-x)) * (exp ((-x : ℝ) : ℂ) * exp (((-x : ℝ) : ℂ) * (s - 1))) := by
            rw [hexp_eq]
      _ = exp ((-x : ℝ) : ℂ) * (K_corr f₁ f₂ (Real.exp (-x)) * exp (((-x : ℝ) : ℂ) * (s - 1))) := by ring
  have hFg_int : Integrable (𝓕 g) := by
    obtain ⟨C₁, hC₁, hb₁⟩ := hf₁.norm_H_mellin_le_strip σ σ
    obtain ⟨C₂, hC₂, hb₂⟩ := hf₂.norm_H_mellin_le_strip (1 - σ) (1 - σ)
    have hcont : Continuous (𝓕 g) := by
      rw [funext hg_fourier]
      have hline1 : Continuous (fun ξ : ℝ => (⟨σ, 2 * Real.pi * ξ⟩ : ℂ)) := by
        simp only [mk_eq_add_mul_I]; fun_prop
      have hline2 : Continuous (fun ξ : ℝ => (⟨1 - σ, 2 * Real.pi * ξ⟩ : ℂ)) := by
        simp only [mk_eq_add_mul_I]; fun_prop
      exact (hf₁.differentiable_H_mellin.continuous.comp hline1).mul
        (continuous_star.comp (hf₂.differentiable_H_mellin.continuous.comp hline2))
    have hbound : ∀ ξ : ℝ, ‖𝓕 g ξ‖ ≤ (C₁ * C₂ * 2) * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by
      intro ξ
      rw [hg_fourier, norm_mul, norm_star]
      have h1 := hb₁ ⟨σ, 2 * Real.pi * ξ⟩ le_rfl le_rfl
      have h2 := hb₂ ⟨1 - σ, 2 * Real.pi * ξ⟩ le_rfl le_rfl
      simp only at h1 h2
      have hd1 : 0 < 1 + |2 * Real.pi * ξ| := by positivity
      calc ‖H_mellin f₁ ⟨σ, 2 * Real.pi * ξ⟩‖ * ‖H_mellin f₂ ⟨1 - σ, 2 * Real.pi * ξ⟩‖
          ≤ (C₁ / (1 + |2 * Real.pi * ξ|)) * (C₂ / (1 + |2 * Real.pi * ξ|)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = C₁ * C₂ / (1 + |2 * Real.pi * ξ|) ^ 2 := by field_simp [hd1.ne']
        _ ≤ C₁ * C₂ * 2 / (1 + (2 * Real.pi * ξ) ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hsq : 1 + (2 * Real.pi * ξ) ^ 2 ≤ 2 * (1 + |2 * Real.pi * ξ|) ^ 2 := by
              have : (2 * Real.pi * ξ) ^ 2 = |2 * Real.pi * ξ| ^ 2 := (sq_abs _).symm
              rw [this]; nlinarith [abs_nonneg (2 * Real.pi * ξ)]
            nlinarith [mul_pos hC₁ hC₂]
        _ = (C₁ * C₂ * 2) * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := div_eq_mul_inv _ _
    have hint0 : Integrable (fun ξ : ℝ => (1 + (2 * Real.pi * ξ) ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.comp_mul_left' (by positivity)
    exact (hint0.const_mul (C₁ * C₂ * 2)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall hbound)
  have hinv := hg_int.fourierInv_fourier_eq hFg_int (hg_cont.continuousAt (x := -Real.log y))
  have hval : g (-Real.log y) = K_corr f₁ f₂ y * (y : ℂ) ^ (σ : ℂ) := by
    simp only [g, neg_neg, Real.exp_log hy, ofReal_neg, mul_neg, neg_neg]
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne'), ← ofReal_log hy.le]
    congr 2; ring
  rw [hval, Real.fourierInv_eq'] at hinv
  have hK : K_corr f₁ f₂ y = (y : ℂ) ^ (-(σ : ℂ)) *
      ∫ ξ : ℝ, exp (2 * Real.pi * I * (ξ * (-Real.log y))) * 𝓕 g ξ := by
    have hstep : K_corr f₁ f₂ y = (y : ℂ) ^ (-(σ : ℂ)) * (K_corr f₁ f₂ y * (y : ℂ) ^ (σ : ℂ)) := by
      rw [mul_left_comm, ← cpow_add _ _ (ofReal_ne_zero.mpr hy.ne'), neg_add_cancel,
        cpow_zero, mul_one]
    rw [hstep, ← hinv]
    congr 2; ext ξ
    simp only [Real.inner_apply, smul_eq_mul]
    congr 2; push_cast; ring
  rw [hK, ← integral_const_mul]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hch := Measure.integral_comp_mul_left
    (g := fun t : ℝ => H_mellin f₁ ⟨σ, t⟩ * star (H_mellin f₂ ⟨1 - σ, t⟩) *
      (y : ℂ) ^ (-(⟨σ, t⟩ : ℂ))) (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr h2pi), Complex.real_smul, ofReal_inv] at hch
  rw [← hch]
  congr 1; ext ξ
  rw [hg_fourier ξ, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne'), ← ofReal_log hy.le]
  have hexp2 : exp ((Real.log y : ℂ) * -(σ : ℂ)) * exp (2 * Real.pi * I * (ξ * -(Real.log y : ℂ))) =
      exp ((Real.log y : ℂ) * -(⟨σ, 2 * Real.pi * ξ⟩ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [mk_eq_add_mul_I]
    push_cast
    ring
  calc exp ((Real.log y : ℂ) * -(σ : ℂ)) *
        (exp (2 * Real.pi * I * (ξ * -(Real.log y : ℂ))) *
          (H_mellin f₁ ⟨σ, 2 * Real.pi * ξ⟩ * star (H_mellin f₂ ⟨1 - σ, 2 * Real.pi * ξ⟩)))
      = H_mellin f₁ ⟨σ, 2 * Real.pi * ξ⟩ * star (H_mellin f₂ ⟨1 - σ, 2 * Real.pi * ξ⟩) *
        (exp ((Real.log y : ℂ) * -(σ : ℂ)) * exp (2 * Real.pi * I * (ξ * -(Real.log y : ℂ)))) := by ring
    _ = H_mellin f₁ ⟨σ, 2 * Real.pi * ξ⟩ * star (H_mellin f₂ ⟨1 - σ, 2 * Real.pi * ξ⟩) *
        exp ((Real.log y : ℂ) * -(⟨σ, 2 * Real.pi * ξ⟩ : ℂ)) := by rw [hexp2]

/-! ### `L¹ ∩ L²` Plancherel Inequality -/

/-- Plancherel inequality for `g ∈ L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`:
`∫ t : ℝ, ‖∫ x : ℝ, g x * exp (-I * t * x)‖ ^ 2 ≤ 2 * π * ∫ x : ℝ, ‖g x‖ ^ 2`. -/
lemma plancherel_fourier_le {g : ℝ → ℂ} (hg1 : Integrable g)
    (hg2 : Integrable (fun x : ℝ => ‖g x‖ ^ 2)) :
    Integrable (fun t : ℝ => ‖∫ x : ℝ, g x * exp (-I * (t : ℂ) * (x : ℂ))‖ ^ 2) ∧
    ∫ t : ℝ, ‖∫ x : ℝ, g x * exp (-I * (t : ℂ) * (x : ℂ))‖ ^ 2 ≤
      2 * Real.pi * ∫ x : ℝ, ‖g x‖ ^ 2 := by
  let F : ℝ → ℂ := fun t => ∫ x : ℝ, g x * exp (-I * (t : ℂ) * (x : ℂ))
  have hg1_conj : Integrable (fun x : ℝ => star (g x)) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hg1
  have hF_cont : Continuous F := by
    refine continuous_of_dominated (bound := fun x => ‖g x‖) ?_ ?_ hg1.norm ?_
    · intro t
      exact hg1.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
    · intro t
      filter_upwards with x
      rw [norm_mul, show -I * (t : ℂ) * (x : ℂ) = ((-(t * x) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
    · filter_upwards with x
      exact continuous_const.mul (by fun_prop)
  have hstep : ∀ ε : ℝ, 0 < ε →
      ∫ t : ℝ, Real.exp (-ε * t ^ 2) * ‖F t‖ ^ 2 ≤ 2 * Real.pi * ∫ x : ℝ, ‖g x‖ ^ 2 := by
    intro ε hε
    have hgauss : ∀ ω : ℝ,
        ∫ t : ℝ, exp (-(ε : ℂ) * (t : ℂ) ^ 2 + I * (ω : ℂ) * (t : ℂ)) =
          ((Real.sqrt (Real.pi / ε) * Real.exp (-(ω ^ 2 / (4 * ε))) : ℝ) : ℂ) := by
      intro ω
      have hb : (-(ε : ℂ)).re < 0 := by simp [hε]
      have hq := integral_cexp_quadratic hb (I * (ω : ℂ)) 0
      simp only [add_zero] at hq
      rw [hq]
      have h1 : (Real.pi : ℂ) / -(-(ε : ℂ)) = ((Real.pi / ε : ℝ) : ℂ) := by simp
      have h2 : (0 : ℂ) - (I * (ω : ℂ)) ^ 2 / (4 * -(ε : ℂ)) = ((-(ω ^ 2 / (4 * ε)) : ℝ) : ℂ) := by
        rw [mul_pow, I_sq]; push_cast; field_simp [hε.ne']; ring
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, h2, hhalf, ← ofReal_cpow (div_nonneg Real.pi_pos.le hε.le), ← Real.sqrt_eq_rpow,
        ← ofReal_exp, ← ofReal_mul]
    have htriple : Integrable (fun q : ℝ × (ℝ × ℝ) =>
        (Real.exp (-ε * q.1 ^ 2) : ℂ) *
          (g q.2.1 * exp (-I * (q.1 : ℂ) * (q.2.1 : ℂ))) *
          (star (g q.2.2) * exp (I * (q.1 : ℂ) * (q.2.2 : ℂ)))) := by
      have h1 : Integrable (fun t : ℝ => Real.exp (-ε * t ^ 2)) :=
        integrable_exp_neg_mul_sq hε
      have h2 : Integrable (fun p : ℝ × ℝ => ‖g p.1‖ * ‖g p.2‖) :=
        hg1.norm.mul_prod hg1.norm
      refine (h1.mul_prod h2).mono' ?_ ?_
      · have hm1 : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) => g q.2.1) volume :=
          hg1.aestronglyMeasurable.comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
        have hm2 : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) => star (g q.2.2)) volume :=
          hg1_conj.aestronglyMeasurable.comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
        exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          (hm1.mul (Continuous.aestronglyMeasurable (by fun_prop)))).mul
          (hm2.mul (Continuous.aestronglyMeasurable (by fun_prop)))
      · filter_upwards with q
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, norm_star,
          show -I * (q.1 : ℂ) * (q.2.1 : ℂ) = ((-(q.1 * q.2.1) : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I, mul_one,
          show I * (q.1 : ℂ) * (q.2.2 : ℂ) = ((q.1 * q.2.2 : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I, mul_one, mul_assoc]
    have hEqC : ((∫ t : ℝ, Real.exp (-ε * t ^ 2) * ‖F t‖ ^ 2 : ℝ) : ℂ) =
        ∫ p : ℝ × ℝ, g p.1 * star (g p.2) *
          ((Real.sqrt (Real.pi / ε) * Real.exp (-((p.2 - p.1) ^ 2 / (4 * ε))) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal (f := fun t : ℝ => Real.exp (-ε * t ^ 2) * ‖F t‖ ^ 2)]
      have hlhs : ∫ t : ℝ, ((Real.exp (-ε * t ^ 2) * ‖F t‖ ^ 2 : ℝ) : ℂ) =
          ∫ t : ℝ, ∫ p : ℝ × ℝ,
            (Real.exp (-ε * t ^ 2) : ℂ) *
              (g p.1 * exp (-I * (t : ℂ) * (p.1 : ℂ))) *
              (star (g p.2) * exp (I * (t : ℂ) * (p.2 : ℂ))) := by
        congr 1; ext t
        have hFsq : ((‖F t‖ ^ 2 : ℝ) : ℂ) = F t * star (F t) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hFstar : star (F t) = ∫ y : ℝ, star (g y) * exp (I * (t : ℂ) * (y : ℂ)) := by
          rw [Complex.star_def, ← integral_conj]
          congr 1; ext y
          rw [map_mul, ← Complex.exp_conj]
          simp [Complex.conj_ofReal]
        rw [ofReal_mul, hFsq, hFstar, Measure.volume_eq_prod,
          ← integral_prod_mul (f := fun x : ℝ => g x * exp (-I * (t : ℂ) * (x : ℂ)))
            (g := fun y : ℝ => star (g y) * exp (I * (t : ℂ) * (y : ℂ))),
          ← integral_const_mul]
        congr 1; ext p; ring
      rw [hlhs, integral_integral_swap htriple]
      congr 1; ext p
      have hrewrite : ∀ t : ℝ,
          (Real.exp (-ε * t ^ 2) : ℂ) *
            (g p.1 * exp (-I * (t : ℂ) * (p.1 : ℂ))) *
            (star (g p.2) * exp (I * (t : ℂ) * (p.2 : ℂ))) =
          g p.1 * star (g p.2) * exp (-(ε : ℂ) * (t : ℂ) ^ 2 + I * ((p.2 - p.1 : ℝ) : ℂ) * (t : ℂ)) := by
        intro t
        have hexp : exp (-(ε : ℂ) * (t : ℂ) ^ 2) * exp (-I * (t : ℂ) * (p.1 : ℂ)) *
            exp (I * (t : ℂ) * (p.2 : ℂ)) =
            exp (-(ε : ℂ) * (t : ℂ) ^ 2 + I * ((p.2 - p.1 : ℝ) : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [ofReal_exp]
        calc exp (((-ε * t ^ 2 : ℝ) : ℂ)) * (g p.1 * exp (-I * (t : ℂ) * (p.1 : ℂ))) *
              (star (g p.2) * exp (I * (t : ℂ) * (p.2 : ℂ)))
            = g p.1 * star (g p.2) *
              (exp (-(ε : ℂ) * (t : ℂ) ^ 2) * exp (-I * (t : ℂ) * (p.1 : ℂ)) *
                exp (I * (t : ℂ) * (p.2 : ℂ))) := by push_cast; ring
          _ = g p.1 * star (g p.2) *
              exp (-(ε : ℂ) * (t : ℂ) ^ 2 + I * ((p.2 - p.1 : ℝ) : ℂ) * (t : ℂ)) := by rw [hexp]
      simp_rw [hrewrite, integral_const_mul, hgauss]
    have hle_re : ∫ t : ℝ, Real.exp (-ε * t ^ 2) * ‖F t‖ ^ 2 ≤
        ∫ p : ℝ × ℝ, ‖g p.1‖ * ‖g p.2‖ *
          (Real.sqrt (Real.pi / ε) * Real.exp (-((p.2 - p.1) ^ 2 / (4 * ε)))) := by
      have h1 := congrArg Complex.re hEqC
      rw [ofReal_re] at h1
      rw [h1]
      refine (re_le_norm _).trans ?_
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      congr 1; ext p
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hK_int : ∀ x : ℝ,
        ∫ y : ℝ, Real.sqrt (Real.pi / ε) * Real.exp (-((y - x) ^ 2 / (4 * ε))) = 2 * Real.pi := by
      intro x
      rw [integral_const_mul, integral_sub_right_eq_self (f := fun u : ℝ => Real.exp (-(u ^ 2 / (4 * ε))))]
      simp_rw [show ∀ u : ℝ, -(u ^ 2 / (4 * ε)) = -(4 * ε)⁻¹ * u ^ 2 by intro u; ring]
      rw [integral_gaussian (4 * ε)⁻¹, ← Real.sqrt_mul (div_nonneg Real.pi_pos.le hε.le)]
      have hsimp : Real.pi / ε * (Real.pi / (4 * ε)⁻¹) = (2 * Real.pi) ^ 2 := by
        field_simp [hε.ne']; ring
      rw [hsimp, Real.sqrt_sq (by positivity)]
    have hkern : ∀ x : ℝ, Integrable (fun y : ℝ =>
        Real.sqrt (Real.pi / ε) * Real.exp (-((y - x) ^ 2 / (4 * ε)))) := by
      intro x
      have h0 : Integrable (fun u : ℝ => Real.exp (-(4 * ε)⁻¹ * u ^ 2)) :=
        integrable_exp_neg_mul_sq (by positivity)
      have h1 := h0.comp_sub_right x
      exact (h1.congr (Eventually.of_forall fun y => by ring_nf)).const_mul _
    have hi1 : Integrable (fun p : ℝ × ℝ =>
        ‖g p.1‖ ^ 2 * (Real.sqrt (Real.pi / ε) * Real.exp (-((p.2 - p.1) ^ 2 / (4 * ε)))))
        (volume.prod volume) := by
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          ‖g p.1‖ ^ 2 * (Real.sqrt (Real.pi / ε) * Real.exp (-((p.2 - p.1) ^ 2 / (4 * ε)))))
          (volume.prod volume) :=
        (hg2.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
          (Continuous.aestronglyMeasurable (by fun_prop))
      rw [integrable_prod_iff hm]
      refine ⟨Eventually.of_forall fun x => (hkern x).const_mul (‖g x‖ ^ 2), ?_⟩
      have : (fun x : ℝ => ∫ y : ℝ, ‖‖g x‖ ^ 2 *
          (Real.sqrt (Real.pi / ε) * Real.exp (-((y - x) ^ 2 / (4 * ε))))‖) =
          fun x => ‖g x‖ ^ 2 * (2 * Real.pi) := by
        ext x
        have hpos : ∀ y : ℝ, ‖‖g x‖ ^ 2 *
            (Real.sqrt (Real.pi / ε) * Real.exp (-((y - x) ^ 2 / (4 * ε))))‖ =
            ‖g x‖ ^ 2 * (Real.sqrt (Real.pi / ε) * Real.exp (-((y - x) ^ 2 / (4 * ε)))) :=
          fun y => Real.norm_of_nonneg (by positivity)
        simp_rw [hpos]
        rw [integral_const_mul, hK_int x]
      rw [this]
      exact hg2.mul_const _
    have hi2 : Integrable (fun p : ℝ × ℝ =>
        ‖g p.2‖ ^ 2 * (Real.sqrt (Real.pi / ε) * Real.exp (-((p.2 - p.1) ^ 2 / (4 * ε)))))
        (volume.prod volume) := by
      have := hi1.swap
      refine this.congr (Eventually.of_forall fun p => ?_)
      simp only [Function.comp_apply, Prod.swap, show (p.1 - p.2) ^ 2 = (p.2 - p.1) ^ 2 by ring]
    have hdom_xy : Integrable (fun p : ℝ × ℝ =>
        (1 / 2 : ℝ) * (‖g p.1‖ ^ 2 + ‖g p.2‖ ^ 2) *
          (Real.sqrt (Real.pi / ε) * Real.exp (-((p.2 - p.1) ^ 2 / (4 * ε)))))
        (volume.prod volume) := by
      simpa [add_mul, mul_assoc] using (hi1.add hi2).const_mul (1 / 2 : ℝ)
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        ‖g p.1‖ * ‖g p.2‖ * (Real.sqrt (Real.pi / ε) * Real.exp (-((p.2 - p.1) ^ 2 / (4 * ε)))))
        (volume.prod volume) := by
      refine hdom_xy.mono' (by
        exact ((hg1.norm.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
          (hg1.norm.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mul
          (Continuous.aestronglyMeasurable (by fun_prop))) ?_
      filter_upwards with p
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [sq_nonneg (‖g p.1‖ - ‖g p.2‖)]
    refine hle_re.trans ?_
    rw [Measure.volume_eq_prod]
    refine (integral_mono hprod_int hdom_xy fun p => ?_).trans (le_of_eq ?_)
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [sq_nonneg (‖g p.1‖ - ‖g p.2‖)]
    · have hI1 : ∫ p : ℝ × ℝ, ‖g p.1‖ ^ 2 *
          (Real.sqrt (Real.pi / ε) * Real.exp (-((p.2 - p.1) ^ 2 / (4 * ε)))) ∂(volume.prod volume) =
          2 * Real.pi * ∫ x : ℝ, ‖g x‖ ^ 2 := by
        rw [integral_prod _ hi1]
        have h1 : ∀ x : ℝ, ∫ y : ℝ, ‖g x‖ ^ 2 *
            (Real.sqrt (Real.pi / ε) * Real.exp (-((y - x) ^ 2 / (4 * ε)))) =
            ‖g x‖ ^ 2 * (2 * Real.pi) := fun x => by rw [integral_const_mul, hK_int x]
        simp_rw [h1, integral_mul_const, mul_comm]
      have hI2 : ∫ p : ℝ × ℝ, ‖g p.2‖ ^ 2 *
          (Real.sqrt (Real.pi / ε) * Real.exp (-((p.2 - p.1) ^ 2 / (4 * ε)))) ∂(volume.prod volume) =
          2 * Real.pi * ∫ x : ℝ, ‖g x‖ ^ 2 := by
        rw [integral_prod_symm _ hi2]
        have hsymm : ∀ y : ℝ, ∫ x : ℝ, ‖g y‖ ^ 2 *
            (Real.sqrt (Real.pi / ε) * Real.exp (-((y - x) ^ 2 / (4 * ε)))) =
            ‖g y‖ ^ 2 * (2 * Real.pi) := by
          intro y
          rw [integral_const_mul]
          congr 1
          have : (fun x : ℝ => Real.sqrt (Real.pi / ε) * Real.exp (-((y - x) ^ 2 / (4 * ε)))) =
              fun x : ℝ => Real.sqrt (Real.pi / ε) * Real.exp (-((x - y) ^ 2 / (4 * ε))) := by
            ext x; congr 3; ring
          rw [this, hK_int y]
        simp_rw [hsymm, integral_mul_const, mul_comm]
      have hrew : (fun p : ℝ × ℝ => (1 / 2 : ℝ) * (‖g p.1‖ ^ 2 + ‖g p.2‖ ^ 2) *
          (Real.sqrt (Real.pi / ε) * Real.exp (-((p.2 - p.1) ^ 2 / (4 * ε))))) =
          fun p => (1 / 2 : ℝ) *
            (‖g p.1‖ ^ 2 * (Real.sqrt (Real.pi / ε) * Real.exp (-((p.2 - p.1) ^ 2 / (4 * ε)))) +
             ‖g p.2‖ ^ 2 * (Real.sqrt (Real.pi / ε) * Real.exp (-((p.2 - p.1) ^ 2 / (4 * ε))))) := by
        ext p; ring
      rw [hrew, integral_const_mul, integral_add hi1 hi2, hI1, hI2]
      ring
  let fn : ℕ → ℝ → ENNReal := fun n t =>
    ENNReal.ofReal (Real.exp (-((n + 1 : ℝ)⁻¹) * t ^ 2) * ‖F t‖ ^ 2)
  have hfn_meas : ∀ n, Measurable (fn n) := fun n =>
    ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2))).mul (hF_cont.norm.pow 2)).measurable
  have hfn_mono : Monotone fn := by
    intro m n hmn t
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    have hinv : ((n + 1 : ℝ)⁻¹) ≤ ((m + 1 : ℝ)⁻¹) :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    nlinarith [sq_nonneg t]
  have hfn_lim : ∀ t, Tendsto (fun n => fn n t) atTop (𝓝 (ENNReal.ofReal (‖F t‖ ^ 2))) := by
    intro t
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have hadd : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h0 : Tendsto (fun n : ℕ => -((n + 1 : ℝ)⁻¹) * t ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hadd).neg.mul_const (t ^ 2)
    simpa using (Real.continuous_exp.tendsto 0 |>.comp h0).mul_const (‖F t‖ ^ 2)
  have hlint_eq : ∫⁻ t : ℝ, ENNReal.ofReal (‖F t‖ ^ 2) = ⨆ n : ℕ, ∫⁻ t : ℝ, fn n t := by
    have hsup : (fun t => ENNReal.ofReal (‖F t‖ ^ 2)) = fun t => ⨆ n : ℕ, fn n t := by
      ext t
      exact (tendsto_nhds_unique (hfn_lim t) (tendsto_atTop_iSup fun m n hmn => hfn_mono hmn t))
    rw [hsup, lintegral_iSup hfn_meas hfn_mono]
  have hbound_lint : ∫⁻ t : ℝ, ENNReal.ofReal (‖F t‖ ^ 2) ≤
      ENNReal.ofReal (2 * Real.pi * ∫ x : ℝ, ‖g x‖ ^ 2) := by
    rw [hlint_eq]
    refine iSup_le fun n => ?_
    have hε : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    have hint_n : Integrable (fun t : ℝ => Real.exp (-((n + 1 : ℝ)⁻¹) * t ^ 2) * ‖F t‖ ^ 2) := by
      have hFb : ∀ t, ‖F t‖ ≤ ∫ x : ℝ, ‖g x‖ := fun t => by
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        congr 1; ext x
        rw [norm_mul, show -I * (t : ℂ) * (x : ℂ) = ((-(t * x) : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I, mul_one]
      refine ((integrable_exp_neg_mul_sq hε).mul_const ((∫ x : ℝ, ‖g x‖) ^ 2)).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hFb t) 2) (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall fun t => by positivity)]
    exact ENNReal.ofReal_le_ofReal (hstep _ hε)
  have hF2_int : Integrable (fun t : ℝ => ‖F t‖ ^ 2) := by
    refine ⟨(hF_cont.norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have : ∫⁻ t : ℝ, ‖‖F t‖ ^ 2‖ₑ = ∫⁻ t : ℝ, ENNReal.ofReal (‖F t‖ ^ 2) := by
      congr 1; ext t; rw [Real.enorm_eq_ofReal (sq_nonneg _)]
    rw [this]
    exact lt_of_le_of_lt hbound_lint ENNReal.ofReal_lt_top
  refine ⟨hF2_int, ?_⟩
  have hnn : 0 ≤ 2 * Real.pi * ∫ x : ℝ, ‖g x‖ ^ 2 :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  rw [← ENNReal.ofReal_le_ofReal_iff hnn,
    ofReal_integral_eq_lintegral_ofReal hF2_int (Eventually.of_forall fun _ => sq_nonneg _)]
  exact hbound_lint

/-- Plancherel tail bound for `T(α + it) = ∫_{u > X} f(u) u^{-α - it - 1} du`:
`∫ t : ℝ, ‖T(α + it)‖ ^ 2 ≤ (π / α) * M ^ 2 * X ^ (-2 * α)`. -/
lemma plancherel_mellin_tail_le {f : ℝ → ℂ} {X M α : ℝ} (hX : 0 < X) (hα : 0 < α)
    (hmeas : Measurable f) (hbound : ∀ u > X, ‖f u‖ ≤ M) :
    Integrable (fun t : ℝ => ‖∫ u in Ioi X, f u * (u : ℂ) ^ (-(⟨α, t⟩ : ℂ) - 1)‖ ^ 2) ∧
    ∫ t : ℝ, ‖∫ u in Ioi X, f u * (u : ℂ) ^ (-(⟨α, t⟩ : ℂ) - 1)‖ ^ 2 ≤
      (Real.pi / α) * M ^ 2 * X ^ (-2 * α) := by
  let g : ℝ → ℂ := Set.indicator (Ioi (Real.log X)) (fun x => f (Real.exp x) * exp (-(α : ℂ) * x))
  have hg_eq : ∀ t : ℝ,
      ∫ u in Ioi X, f u * (u : ℂ) ^ (-(⟨α, t⟩ : ℂ) - 1) =
        ∫ x : ℝ, g x * exp (-I * (t : ℂ) * (x : ℂ)) := by
    intro t
    have hmap : Real.exp '' Ioi (Real.log X) = Ioi X := by
      ext u
      simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨fun ⟨x, hx, h⟩ => h ▸ (Real.exp_log hX ▸ Real.exp_lt_exp.mpr hx),
        fun hu => ⟨Real.log u, Real.log_lt_log hX hu, Real.exp_log (hX.trans hu)⟩⟩
    rw [← hmap, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
    rw [← integral_indicator measurableSet_Ioi]
    congr 1; ext x
    simp only [g, Set.indicator]
    split_ifs with hx
    · rw [abs_of_pos (Real.exp_pos x), Complex.real_smul,
        cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
        ← ofReal_log (Real.exp_pos x).le, Real.log_exp, ofReal_exp]
      have hexp : exp (x : ℂ) * exp ((x : ℂ) * (-(⟨α, t⟩ : ℂ) - 1)) =
          exp (-(α : ℂ) * (x : ℂ)) * exp (-I * (t : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        rw [mk_eq_add_mul_I]; ring
      calc exp (x : ℂ) * (f (Real.exp x) * exp ((x : ℂ) * (-(⟨α, t⟩ : ℂ) - 1)))
          = f (Real.exp x) * (exp (x : ℂ) * exp ((x : ℂ) * (-(⟨α, t⟩ : ℂ) - 1))) := by ring
        _ = f (Real.exp x) * (exp (-(α : ℂ) * (x : ℂ)) * exp (-I * (t : ℂ) * (x : ℂ))) := by rw [hexp]
        _ = f (Real.exp x) * exp (-(α : ℂ) * (x : ℂ)) * exp (-I * (t : ℂ) * (x : ℂ)) := by ring
    · simp
  have hdom1 : Integrable (Set.indicator (Ioi (Real.log X)) (fun x : ℝ => M * Real.exp (-α * x))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) (Real.log X)).const_mul M)
  have hdom2 : Integrable (Set.indicator (Ioi (Real.log X)) (fun x : ℝ => M ^ 2 * Real.exp (-2 * α * x))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (show -2 * α < 0 by linarith) (Real.log X)).const_mul (M ^ 2))
  have hg1 : Integrable g := by
    refine hdom1.mono' ?_ ?_
    · exact ((hmeas.comp Real.measurable_exp).mul
        (Continuous.measurable (by fun_prop))).indicator measurableSet_Ioi |>.aestronglyMeasurable
    · filter_upwards with x
      simp only [g, Set.indicator]
      split_ifs with hx
      · have hux : X < Real.exp x := Real.exp_log hX ▸ Real.exp_lt_exp.mpr hx
        rw [norm_mul, norm_exp]
        simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_right (hbound _ hux) (Real.exp_pos _).le
      · simp
  have hg2 : Integrable (fun x : ℝ => ‖g x‖ ^ 2) := by
    refine hdom2.mono' (hg1.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards with x
    simp only [g, Set.indicator]
    split_ifs with hx
    · have hux : X < Real.exp x := Real.exp_log hX ▸ Real.exp_lt_exp.mpr hx
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_exp, mul_pow]
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
        ← Real.exp_nat_mul]
      rw [show (2 : ℕ) * -(α * x) = -(2 * α * x) by push_cast; ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbound _ hux) 2)
        (Real.exp_pos _).le
    · simp
  have hpl := plancherel_fourier_le hg1 hg2
  simp_rw [hg_eq]
  refine ⟨hpl.1, hpl.2.trans ?_⟩
  have hnorm_le : ∫ x : ℝ, ‖g x‖ ^ 2 ≤ M ^ 2 * (X ^ (-2 * α) / (2 * α)) := by
    refine (integral_mono hg2 hdom2 fun x => ?_).trans (le_of_eq ?_)
    · simp only [g, Set.indicator]
      split_ifs with hx
      · have hux : X < Real.exp x := Real.exp_log hX ▸ Real.exp_lt_exp.mpr hx
        rw [norm_mul, norm_exp, mul_pow]
        simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
          ← Real.exp_nat_mul]
        rw [show (2 : ℕ) * -(α * x) = -(2 * α * x) by push_cast; ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbound _ hux) 2)
          (Real.exp_pos _).le
      · simp
    · rw [integral_indicator measurableSet_Ioi, integral_const_mul,
        integral_exp_mul_Ioi (show -2 * α < 0 by linarith) (Real.log X),
        Real.rpow_def_of_pos hX]
      have h1 : Real.exp (-2 * α * Real.log X) = Real.exp (Real.log X * (-2 * α)) := by ring_nf
      rw [h1]
      field_simp [hα.ne']
  calc 2 * Real.pi * ∫ x : ℝ, ‖g x‖ ^ 2
      ≤ 2 * Real.pi * (M ^ 2 * (X ^ (-2 * α) / (2 * α))) :=
        mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    _ = (Real.pi / α) * M ^ 2 * X ^ (-2 * α) := by field_simp [hα.ne']

/-! ## Section 2: Exact Quadratic Energy Forms, Fiber Averaging, Character Orthogonality & `eq:E3finite` -/

/-- Local inertia, Frobenius, and equal-frequency contact data at a place `v ∣ p` of `E`. -/
structure LocalPlaceData (G : Type*) [Group G] (M : ℕ) (p : ℕ) where
  inertia : Subgroup G
  frob : G
  contactWeight : G → ℝ
  contactWeight_nonneg : ∀ σ, 0 ≤ contactWeight σ
  contactWeight_symm : ∀ σ, contactWeight σ⁻¹ = contactWeight σ
  contactWeight_outside : ∀ σ, σ ∉ inertia ∨ σ = 1 → contactWeight σ = 0

/-- Axiomatized Galois, archimedean, and finite-place data of `E = E₀(ζ_M)` with `M` an odd prime
unramified in `E₀`, matching `spectral-main.tex` §9.3 (`L14545–14566`, `L14802–14855`). -/
structure CyclotomicFieldData where
  G : Type
  [group : Group G]
  [fintype : Fintype G]
  [decEq : DecidableEq G]
  M : ℕ
  M_prime : Nat.Prime M
  M_odd : M ≠ 2
  ρ : G →* (ZMod M)ˣ
  ρ_surjective : Function.Surjective ρ
  ConjIdx : Type
  [conjFintype : Fintype ConjIdx]
  conj : ConjIdx → G
  conjWeight : ConjIdx → ℝ
  conjWeight_nonneg : ∀ ι, 0 ≤ conjWeight ι
  conjWeight_sum : ∑ ι : ConjIdx, conjWeight ι = 1
  conj_sq : ∀ ι, conj ι * conj ι = 1
  conj_ne_one : ∀ ι, conj ι ≠ 1
  ρ_conj : ∀ ι, ρ (conj ι) = -1
  PlaceIdx : ℕ → Type
  [placeFintype : ∀ p, Fintype (PlaceIdx p)]
  placeWeight : ∀ p, PlaceIdx p → ℝ
  placeWeight_nonneg : ∀ p v, 0 ≤ placeWeight p v
  placeWeight_sum : ∀ p, p.Prime → ∑ v : PlaceIdx p, placeWeight p v = 1
  place : ∀ p, PlaceIdx p → LocalPlaceData G M p
  ramifiedPrimes : Finset ℕ
  unramified_outside : ∀ p ∉ ramifiedPrimes, ∀ v : PlaceIdx p, (place p v).inertia = ⊥
  inertia_le_ker_of_ne : ∀ p, p.Prime → p ≠ M → ∀ v : PlaceIdx p,
    ∀ σ ∈ (place p v).inertia, ρ σ = 1
  ρ_frob_of_ne : ∀ p, p.Prime → p ≠ M → ∀ v : PlaceIdx p,
    ((ρ (place p v).frob : (ZMod M)ˣ) : ZMod M) = (p : ZMod M)
  ρ_inertia_bij_at_M : ∀ v : PlaceIdx M,
    Function.Bijective (fun σ : (place M v).inertia => ρ σ.1)
  contactWeight_at_M : ∀ v : PlaceIdx M, ∀ σ ∈ (place M v).inertia, σ ≠ 1 →
    (place M v).contactWeight σ = Real.log M / (M - 1 : ℝ)

attribute [instance] CyclotomicFieldData.group CyclotomicFieldData.fintype
  CyclotomicFieldData.decEq CyclotomicFieldData.conjFintype CyclotomicFieldData.placeFintype

instance (F : CyclotomicFieldData) : NeZero F.M := ⟨F.M_prime.ne_zero⟩

lemma CyclotomicFieldData.card_G_pos (F : CyclotomicFieldData) : 0 < Fintype.card F.G :=
  Fintype.card_pos_iff.mpr ⟨1⟩

lemma CyclotomicFieldData.M_ge_three (F : CyclotomicFieldData) : 3 ≤ F.M := by
  have h2 := F.M_prime.two_le
  have hne := F.M_odd
  omega

/-- Canonical instance of `CyclotomicFieldData` for the cyclotomic field `E = ℚ(ζ_M)` itself
(`E₀ = ℚ`, `G = (ZMod M)ˣ`, `ρ = id`). -/
def CyclotomicFieldData.cyclotomic (M : ℕ) (hM : Nat.Prime M) (hodd : M ≠ 2) :
    CyclotomicFieldData := by
  haveI : NeZero M := ⟨hM.ne_zero⟩
  haveI : Fact (Nat.Prime M) := ⟨hM⟩
  exact {
    G := (ZMod M)ˣ
    M := M
    M_prime := hM
    M_odd := hodd
    ρ := MonoidHom.id _
    ρ_surjective := Function.surjective_id
    ConjIdx := Unit
    conj := fun _ => -1
    conjWeight := fun _ => 1
    conjWeight_nonneg := fun _ => zero_le_one
    conjWeight_sum := by simp
    conj_sq := fun _ => by simp
    conj_ne_one := fun _ h => by
      have hval : ((-1 : (ZMod M)ˣ) : ZMod M) = ((1 : (ZMod M)ˣ) : ZMod M) :=
        congrArg Units.val h
      simp only [Units.val_neg, Units.val_one] at hval
      have h2 : (2 : ZMod M) = 0 := by
        have := sub_eq_zero.mpr hval.symm
        simpa [sub_neg_eq_add, one_add_one_eq_two] using this
      have hdvd : M ∣ 2 := (ZMod.natCast_eq_zero_iff 2 M).mp h2
      have hle : M ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hge := hM.two_le
      omega
    ρ_conj := fun _ => rfl
    PlaceIdx := fun _ => Unit
    placeWeight := fun _ _ => 1
    placeWeight_nonneg := fun _ _ => zero_le_one
    placeWeight_sum := fun _ _ => by simp
    place := fun p _ =>
      if hEq : p = M then
        { inertia := ⊤
          frob := 1
          contactWeight := fun σ => if σ = 1 then 0 else Real.log M / (M - 1 : ℝ)
          contactWeight_nonneg := fun σ => by
            split_ifs
            · exact le_rfl
            · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM.one_lt.le))
                (sub_nonneg.mpr (by exact_mod_cast hM.one_lt.le))
          contactWeight_symm := fun σ => by
            simp only [inv_eq_one]
          contactWeight_outside := fun σ h => by
            rcases h with h1 | h2
            · exact absurd (Subgroup.mem_top σ) h1
            · simp [h2] }
      else
        { inertia := ⊥
          frob := if hp : p.Prime then
            (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr fun hdvd =>
              hEq ((Nat.prime_dvd_prime_iff_eq hp hM).mp hdvd)))
          else 1
          contactWeight := fun _ => 0
          contactWeight_nonneg := fun _ => le_rfl
          contactWeight_symm := fun _ => rfl
          contactWeight_outside := fun _ _ => rfl }
    ramifiedPrimes := {M}
    unramified_outside := fun p hp _ => by
      have hne : p ≠ M := by simpa using hp
      simp [hne]
    inertia_le_ker_of_ne := fun p _ hne _ σ hσ => by
      simp only [hne, ↓reduceDIte, Subgroup.mem_bot] at hσ
      simp [hσ]
    ρ_frob_of_ne := fun p hp hne _ => by
      simp [hne, hp, ZMod.coe_unitOfCoprime]
    ρ_inertia_bij_at_M := fun _ => by
      refine ⟨fun a b h => Subtype.ext h, fun y => ⟨⟨y, ?_⟩, rfl⟩⟩
      simp
    contactWeight_at_M := fun _ σ _ hσ => by
      simp [hσ]
  }

/-! ### Archimedean, Finite-Place, and Total Quadratic Energy Forms -/

/-- Helper: integrability of the same-label archimedean integrand on `(0, ∞)`. -/
lemma IsStepProfile.integrableOn_archSame {f₁ f₂ : ℝ → ℂ}
    (hf₁ : IsStepProfile f₁) (hf₂ : IsStepProfile f₂) :
    IntegrableOn (fun x : ℝ =>
      ((Real.exp (-x) : ℂ) * K_corr f₁ f₂ 1 - K_corr f₁ f₂ (Real.exp x)) /
        ((1 - Real.exp (-x) : ℝ) : ℂ)) (Ioi 0) := by
  obtain ⟨L, hL, hlip⟩ := hf₁.K_corr_lipschitz_at_one hf₂
  obtain ⟨Y₁, Y₂, _, _, hsupp⟩ := hf₁.K_corr_compact_support hf₂
  have hmeas : AEStronglyMeasurable (fun x : ℝ =>
      ((Real.exp (-x) : ℂ) * K_corr f₁ f₂ 1 - K_corr f₁ f₂ (Real.exp x)) /
        ((1 - Real.exp (-x) : ℝ) : ℂ)) (volume.restrict (Ioi 0)) := by
    have hc1 : ContinuousOn (fun x : ℝ => K_corr f₁ f₂ (Real.exp x)) (Ioi 0) :=
      (hf₁.continuousOn_K_corr hf₂).comp Real.continuous_exp.continuousOn
        (fun x _ => Real.exp_pos x)
    have hc2 : ContinuousOn (fun x : ℝ =>
        ((Real.exp (-x) : ℂ) * K_corr f₁ f₂ 1 - K_corr f₁ f₂ (Real.exp x)) /
          ((1 - Real.exp (-x) : ℝ) : ℂ)) (Ioi 0) := by
      refine ContinuousOn.div ((Continuous.continuousOn (by fun_prop)).sub hc1)
        (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
      exact ofReal_ne_zero.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).ne'
    exact hc2.aestronglyMeasurable measurableSet_Ioi
  -- Split domination into (0, 1] and (1, ∞)
  have hsmall : ∀ x ∈ Ioo (0 : ℝ) 1,
      ‖((Real.exp (-x) : ℂ) * K_corr f₁ f₂ 1 - K_corr f₁ f₂ (Real.exp x)) /
        ((1 - Real.exp (-x) : ℝ) : ℂ)‖ ≤ 2 * (‖K_corr f₁ f₂ 1‖ + L) := by
    intro x hx
    have hden : x / 2 ≤ 1 - Real.exp (-x) := by
      have h1 := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_pos hx.1]; exact hx.2.le)
        (n := 2) (by norm_num)
      -- Simpler: use e^(-x) ≤ 1 / (1 + x) ≤ 1 - x / 2 for x ∈ (0, 1]
      have he : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      have hinv : Real.exp (-x) ≤ (1 + x)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by linarith [hx.1]) he
      have h2 : (1 + x)⁻¹ ≤ 1 - x / 2 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith [hx.1])]
        nlinarith [hx.1, hx.2]
      linarith
    have hden_pos : 0 < 1 - Real.exp (-x) := lt_of_lt_of_le (by linarith [hx.1]) hden
    have hnum : ‖(Real.exp (-x) : ℂ) * K_corr f₁ f₂ 1 - K_corr f₁ f₂ (Real.exp x)‖ ≤
        (‖K_corr f₁ f₂ 1‖ + L) * x := by
      have hsplit : (Real.exp (-x) : ℂ) * K_corr f₁ f₂ 1 - K_corr f₁ f₂ (Real.exp x) =
          -((1 - Real.exp (-x) : ℝ) : ℂ) * K_corr f₁ f₂ 1 -
            (K_corr f₁ f₂ (Real.exp x) - K_corr f₁ f₂ 1) := by push_cast; ring
      rw [hsplit, add_mul]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hlip x hx.1.le))
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hden_pos.le, mul_comm]
      have hle_x : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
      exact mul_le_mul_of_nonneg_left hle_x (norm_nonneg _)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
    have hnn : 0 ≤ (‖K_corr f₁ f₂ 1‖ + L) * x := mul_nonneg (add_nonneg (norm_nonneg _) hL) hx.1.le
    calc ‖(Real.exp (-x) : ℂ) * K_corr f₁ f₂ 1 - K_corr f₁ f₂ (Real.exp x)‖ / (1 - Real.exp (-x))
        ≤ ((‖K_corr f₁ f₂ 1‖ + L) * x) / (x / 2) :=
          div_le_div₀ hnn hnum (by linarith [hx.1]) hden
      _ = 2 * (‖K_corr f₁ f₂ 1‖ + L) := by field_simp [hx.1.ne']
  -- For x ≥ 1, 1 - exp(-x) ≥ 1/2; on [1, max 1 (log Y₂ + 1)] bounded, above it K(exp x) = 0
  let R : ℝ := max 1 (Real.log (max Y₂ 1) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  -- Continuous on compact [1, R], hence bounded by some M_mid
  obtain ⟨M_mid, hM_mid⟩ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := R)).exists_bound_of_continuousOn
      ((hf₁.continuousOn_K_corr hf₂).comp Real.continuous_exp.continuousOn
        (fun x _ => Real.exp_pos x) |>.mono (fun x hx => Set.mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one hx.1)))
  have hM_nn : 0 ≤ max M_mid 0 := le_max_right _ _
  let C_fin : ℝ := 2 * (‖K_corr f₁ f₂ 1‖ + L) + 2 * (‖K_corr f₁ f₂ 1‖ + max M_mid 0)
  have hdom : IntegrableOn (fun x : ℝ =>
      Set.indicator (Set.Ioc 0 R) (fun _ => C_fin) x +
      2 * ‖K_corr f₁ f₂ 1‖ * Real.exp (-x)) (Ioi 0) := by
    refine Integrable.add ?_ ?_
    · exact ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
        measurableSet_Ioc).integrableOn
    · exact ((integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0).const_mul
        (2 * ‖K_corr f₁ f₂ 1‖)).congr (Eventually.of_forall fun x => by ring_nf)
  refine hdom.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
  change 0 < x at hx
  have hexp_ge_half : ∀ t : ℝ, 1 ≤ t → 1 / 2 ≤ 1 - Real.exp (-t) := by
    intro t ht
    have h1 : 2 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have h2 : Real.exp (-t) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h1
    linarith
  by_cases hx1 : x < 1
  · have hmem : x ∈ Set.Ioc 0 R := ⟨hx, hx1.le.trans hR1⟩
    refine (hsmall x ⟨hx, hx1⟩).trans ?_
    rw [Set.indicator_of_mem hmem]
    have h2 : 0 ≤ 2 * ‖K_corr f₁ f₂ 1‖ * Real.exp (-x) := by positivity
    linarith [hM_nn, norm_nonneg (K_corr f₁ f₂ 1)]
  · push Not at hx1
    have hden : 1 / 2 ≤ 1 - Real.exp (-x) := hexp_ge_half x hx1
    have hden_pos : 0 < 1 - Real.exp (-x) := by linarith
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
    by_cases hxR : x ≤ R
    · have hmem : x ∈ Set.Ioc 0 R := ⟨hx, hxR⟩
      rw [Set.indicator_of_mem hmem]
      have hK : ‖K_corr f₁ f₂ (Real.exp x)‖ ≤ max M_mid 0 :=
        (hM_mid x ⟨hx1, hxR⟩).trans (le_max_left _ _)
      have hnum : ‖(Real.exp (-x) : ℂ) * K_corr f₁ f₂ 1 - K_corr f₁ f₂ (Real.exp x)‖ ≤
          ‖K_corr f₁ f₂ 1‖ + max M_mid 0 := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ hK)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
      have hdiv : ‖(Real.exp (-x) : ℂ) * K_corr f₁ f₂ 1 - K_corr f₁ f₂ (Real.exp x)‖ /
          (1 - Real.exp (-x)) ≤ 2 * (‖K_corr f₁ f₂ 1‖ + max M_mid 0) := by
        calc _ ≤ (‖K_corr f₁ f₂ 1‖ + max M_mid 0) / (1 / 2) :=
              div_le_div₀ (by positivity) hnum (by norm_num) hden
          _ = 2 * (‖K_corr f₁ f₂ 1‖ + max M_mid 0) := by ring
      have hpos1 : 0 ≤ 2 * (‖K_corr f₁ f₂ 1‖ + L) := by positivity
      have hpos2 : 0 ≤ 2 * ‖K_corr f₁ f₂ 1‖ * Real.exp (-x) := by positivity
      linarith
    · push Not at hxR
      have hnot : x ∉ Set.Ioc 0 R := fun h => not_le_of_gt hxR h.2
      rw [Set.indicator_of_notMem hnot, zero_add]
      have hY2_lt : Y₂ < Real.exp x := by
        have h1 : Real.log (max Y₂ 1) < x :=
          lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hxR.le)
        calc Y₂ ≤ max Y₂ 1 := le_max_left _ _
          _ = Real.exp (Real.log (max Y₂ 1)) :=
              (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).symm
          _ < Real.exp x := Real.exp_lt_exp.mpr h1
      have hK0 : K_corr f₁ f₂ (Real.exp x) = 0 :=
        hsupp (Real.exp x) (Real.exp_pos x) (fun h => not_lt_of_ge h.2 hY2_lt)
      rw [hK0, sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (-x) * ‖K_corr f₁ f₂ 1‖ / (1 - Real.exp (-x))
          ≤ (Real.exp (-x) * ‖K_corr f₁ f₂ 1‖) / (1 / 2) :=
            div_le_div₀ (by positivity) le_rfl (by norm_num) hden
        _ = 2 * ‖K_corr f₁ f₂ 1‖ * Real.exp (-x) := by ring

lemma IsStepProfile.integrableOn_archSum {f₁ f₂ : ℝ → ℂ}
    (hf₁ : IsStepProfile f₁) (hf₂ : IsStepProfile f₂) :
    IntegrableOn (fun x : ℝ => K_corr f₁ f₂ (Real.exp x) / ((1 + Real.exp (-x) : ℝ) : ℂ)) (Ioi 0) := by
  obtain ⟨Y₁, Y₂, _, _, hsupp⟩ := hf₁.K_corr_compact_support hf₂
  let R : ℝ := max 1 (Real.log (max Y₂ 1) + 1)
  have hcont : ContinuousOn (fun x : ℝ => K_corr f₁ f₂ (Real.exp x) / ((1 + Real.exp (-x) : ℝ) : ℂ))
      (Ioi 0) := by
    refine ContinuousOn.div
      ((hf₁.continuousOn_K_corr hf₂).comp Real.continuous_exp.continuousOn (fun x _ => Real.exp_pos x))
      (Continuous.continuousOn (by fun_prop)) fun x _ => ?_
    exact ofReal_ne_zero.mpr (by positivity)
  have hcont_Icc : ContinuousOn (fun x : ℝ => K_corr f₁ f₂ (Real.exp x)) (Set.Icc 0 R) :=
    (hf₁.continuousOn_K_corr hf₂).comp Real.continuous_exp.continuousOn (fun x _ => Real.exp_pos x)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_Icc
  have hdom : IntegrableOn (Set.indicator (Set.Ioc 0 R) (fun _ => max M 0)) (Ioi 0) :=
    ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc).integrableOn
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
  change 0 < x at hx
  by_cases hxR : x ≤ R
  · rw [Set.indicator_of_mem (show x ∈ Set.Ioc 0 R from ⟨hx, hxR⟩), norm_div, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have h1 : ‖K_corr f₁ f₂ (Real.exp x)‖ ≤ max M 0 := (hM x ⟨hx.le, hxR⟩).trans (le_max_left _ _)
    calc ‖K_corr f₁ f₂ (Real.exp x)‖ / (1 + Real.exp (-x))
        ≤ max M 0 / 1 := div_le_div₀ (le_max_right _ _) h1 zero_lt_one (by linarith [Real.exp_pos (-x)])
      _ = max M 0 := div_one _
  · push Not at hxR
    rw [Set.indicator_of_notMem (fun h => not_le_of_gt hxR h.2)]
    have hY2_lt : Y₂ < Real.exp x := by
      have h1 : Real.log (max Y₂ 1) < x :=
        lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hxR.le)
      calc Y₂ ≤ max Y₂ 1 := le_max_left _ _
        _ = Real.exp (Real.log (max Y₂ 1)) :=
            (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).symm
        _ < Real.exp x := Real.exp_lt_exp.mpr h1
    rw [hsupp (Real.exp x) (Real.exp_pos x) (fun h => not_lt_of_ge h.2 hY2_lt), zero_div, norm_zero]

/-- Same-label archimedean Hermitian pairing (corresponding to `2 * A_Gamma` on one label). -/
def archSameInner (f₁ f₂ : ℝ → ℂ) : ℂ :=
  -((Real.eulerMascheroniConstant + Real.log (2 * Real.pi) : ℝ) : ℂ) * K_corr f₁ f₂ 1 +
    ∫ x in Ioi (0 : ℝ),
      ((Real.exp (-x) : ℂ) * K_corr f₁ f₂ 1 -
        (1 / 2 : ℂ) * (K_corr f₁ f₂ (Real.exp x) + star (K_corr f₂ f₁ (Real.exp x)))) /
      ((1 - Real.exp (-x) : ℝ) : ℂ)

/-- Conjugate-label (sum-kernel) archimedean Hermitian pairing. -/
def archSumInner (f₁ f₂ : ℝ → ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ),
    ((1 / 2 : ℂ) * (K_corr f₁ f₂ (Real.exp x) + star (K_corr f₂ f₁ (Real.exp x)))) /
    ((1 + Real.exp (-x) : ℝ) : ℂ)

/-- Scalar real archimedean Hermitian pairing `A_real_inner` (matching `A_real = C_P + D_P`
with negative reflection sign in `spectral-main.tex` L831–839, L888–890). -/
def A_real_inner (f₁ f₂ : ℝ → ℂ) : ℂ :=
  (1 / 2 : ℂ) * archSameInner f₁ f₂ - (1 / 2 : ℂ) * archSumInner f₁ f₂

/-- Scalar real archimedean quadratic form `A_real(f)` on real profiles. -/
def A_real (f : ℝ → ℝ) : ℝ :=
  (A_real_inner (fun u => (f u : ℂ)) (fun u => (f u : ℂ))).re

/-- Scalar finite-place contact pairing `C_p^0(f₁, f₂)` at prime `p` (`spectral-main.tex` L797). -/
def C_p0_inner (p : ℕ) (f₁ f₂ : ℝ → ℂ) : ℂ :=
  ((Real.log p : ℝ) : ℂ) *
    ∑' j : ℕ, (1 / 2 : ℂ) *
      (K_corr f₁ f₂ ((p : ℝ) ^ (j + 1)) + star (K_corr f₂ f₁ ((p : ℝ) ^ (j + 1))))

/-- Scalar finite-place contact quadratic form `C_p^0(f)` on real profiles. -/
def C_p0 (p : ℕ) (f : ℝ → ℝ) : ℝ :=
  (C_p0_inner p (fun u => (f u : ℂ)) (fun u => (f u : ℂ))).re

/-- Polarized rational scalar energy `⟨f₁, f₂⟩_{W_ℚ}` (`spectral-main.tex` §9.2 L14312). -/
def W_Q_inner (f₁ f₂ : ℝ → ℂ) : ℂ :=
  A_real_inner f₁ f₂ +
    (1 / 2 : ℂ) * (B_int f₁ * star (R_int f₂) + R_int f₁ * star (B_int f₂)) -
    ∑' p : ℕ, if p.Prime then C_p0_inner p f₁ f₂ else 0

/-- Rational scalar quadratic energy `W_ℚ(f) = A_real(f) + B(f) R(f) - ∑_p C_p^0(f)`. -/
def W_Q (f : ℝ → ℝ) : ℝ :=
  (W_Q_inner (fun u => (f u : ℂ)) (fun u => (f u : ℂ))).re

/-- Slot archimedean Hermitian form `A_Γ(b₁, b₂)` on `G × (0, ∞)` (`spectral-main.tex` §8.1 L12092). -/
def A_Gamma_inner (F : CyclotomicFieldData) (b₁ b₂ : F.G → ℝ → ℂ) : ℂ :=
  (1 / 2 : ℂ) * (∑ g : F.G, archSameInner (b₁ g) (b₂ g)) -
    (1 / 2 : ℂ) * ∑ ι : F.ConjIdx, (F.conjWeight ι : ℂ) *
      ∑ g : F.G, archSumInner (b₁ g) (b₂ (F.conj ι * g))

/-- Slot archimedean quadratic form `A_Γ(b)`. -/
def A_Gamma (F : CyclotomicFieldData) (b : F.G → ℝ → ℝ) : ℝ :=
  (A_Gamma_inner F (fun g u => (b g u : ℂ)) (fun g u => (b g u : ℂ))).re

/-- Global normalized discriminant / different sum `D_E = ∑_v n_v δ_v` (`spectral-main.tex` L13940). -/
def D_E (F : CyclotomicFieldData) : ℝ :=
  ∑ p ∈ F.ramifiedPrimes, if p.Prime then
    ∑ v : F.PlaceIdx p, F.placeWeight p v * ∑ σ : F.G, (F.place p v).contactWeight σ
  else 0

/-- Local finite-place contact form `C_v(b₁, b₂)` at place `v ∣ p` (`eq:B1contact`, `eq:B6contact`,
`spectral-main.tex` L14802–14849). -/
def C_local_inner (F : CyclotomicFieldData) (p : ℕ) (v : F.PlaceIdx p)
    (b₁ b₂ : F.G → ℝ → ℂ) : ℂ :=
  ((Real.log p / (Fintype.card (F.place p v).inertia : ℝ) : ℝ) : ℂ) *
    (∑' j : ℕ, ∑ g : F.G, ∑ σ : (F.place p v).inertia,
      (1 / 2 : ℂ) * (K_corr (b₁ g) (b₂ ((F.place p v).frob ^ (j + 1) * σ.1 * g)) ((p : ℝ) ^ (j + 1)) +
        star (K_corr (b₂ g) (b₁ ((F.place p v).frob ^ (j + 1) * σ.1 * g)) ((p : ℝ) ^ (j + 1))))) +
  (1 / 2 : ℂ) * ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) *
    ∑ g : F.G, K_corr (b₁ g) (b₂ (σ * g)) 1

/-- Total finite-place contact form `C(b₁, b₂) = ∑_v n_v C_v(b₁, b₂)` (`spectral-main.tex` L12093). -/
def C_slot_inner (F : CyclotomicFieldData) (b₁ b₂ : F.G → ℝ → ℂ) : ℂ :=
  ∑' p : ℕ, if p.Prime then
    ∑ v : F.PlaceIdx p, (F.placeWeight p v : ℂ) * C_local_inner F p v b₁ b₂
  else 0

/-- Total finite-place contact quadratic form `C(b)`. -/
def C_slot (F : CyclotomicFieldData) (b : F.G → ℝ → ℝ) : ℝ :=
  (C_slot_inner F (fun g u => (b g u : ℂ)) (fun g u => (b g u : ℂ))).re

/-- Polarized Hermitian energy `⟨b₁, b₂⟩_𝒲` on slot profiles (`spectral-main.tex` L12094, L14568, L14716). -/
def W_inner (F : CyclotomicFieldData) (b₁ b₂ : F.G → ℝ → ℂ) : ℂ :=
  A_Gamma_inner F b₁ b₂ +
    ((D_E F / 2 : ℝ) : ℂ) * (∑ g : F.G, K_corr (b₁ g) (b₂ g) 1) +
    (1 / (2 * (Fintype.card F.G : ℂ))) *
      ((∑ g : F.G, B_int (b₁ g)) * star (∑ g : F.G, R_int (b₂ g)) +
       (∑ g : F.G, R_int (b₁ g)) * star (∑ g : F.G, B_int (b₂ g))) -
    C_slot_inner F b₁ b₂

/-- Quadratic energy `𝒲(b) = A_Γ(b) + (1/2) D_E R(b²) + B(b) R(b) / e - C(b)` on real slot profiles. -/
def W_energy (F : CyclotomicFieldData) (b : F.G → ℝ → ℝ) : ℝ :=
  (W_inner F (fun g u => (b g u : ℂ)) (fun g u => (b g u : ℂ))).re

/-! ### Exact Interval Formula Check (`eq:A-kernel` / `spectral-main.tex` L3262, L14964–14975) -/

/-- For a single interval `[a, b)` (`0 < a < b`) with reciprocal endpoints `q = 1/b < p = 1/a` and
reciprocal width `m = p - q`, `archSameInner` matches `spectral-main.tex` `eq:A-kernel` (L3262 & L14971):
`p log p - q log q - m log m - (γ + log(2π)) m`. -/
theorem archSameInner_indicator_Ico_self {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    archSameInner (Set.indicator (Set.Ico a b) (fun _ => (1 : ℂ)))
                  (Set.indicator (Set.Ico a b) (fun _ => (1 : ℂ))) =
      (((1 / a) * Real.log (1 / a) - (1 / b) * Real.log (1 / b) -
        (1 / a - 1 / b) * Real.log (1 / a - 1 / b) -
        (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) * (1 / a - 1 / b) : ℝ) : ℂ) := by
  have hb : 0 < b := ha.trans hab
  let q : ℝ := 1 / b
  let p : ℝ := 1 / a
  let m : ℝ := p - q
  have hq : 0 < q := one_div_pos.mpr hb
  have hp : 0 < p := one_div_pos.mpr ha
  have hqp : q < p := one_div_lt_one_div_of_lt ha hab
  have hm : 0 < m := sub_pos.mpr hqp
  let L : ℝ := Real.log (p / q)
  have hL : 0 < L := Real.log_pos ((one_lt_div hq).mpr hqp)
  let f := Set.indicator (Set.Ico a b) (fun _ => (1 : ℂ))
  have hK : ∀ y ≥ 1, K_corr f f y = ((max 0 (p / y - q) : ℝ) : ℂ) := by
    intro y hy1
    have hy : 0 < y := zero_lt_one.trans_le hy1
    have h := K_corr_indicator_Ico ha hab ha hab 1 1 hy
    simp only [star_one, mul_one, one_mul] at h
    rw [h]
    congr 1
    have h1 : min (1 / a) (1 / (y * a)) = p / y := by
      rw [min_eq_right]
      · simp [p, div_eq_mul_inv, mul_comm]
      · rw [one_div_le_one_div (mul_pos hy ha) ha]; nlinarith
    have h2 : max (1 / b) (1 / (y * b)) = q := by
      rw [max_eq_left]
      rw [one_div_le_one_div (mul_pos hy hb) hb]; nlinarith
    rw [h1, h2]
  have hK1 : K_corr f f 1 = (m : ℂ) := by
    rw [hK 1 le_rfl, div_one, max_eq_right hm.le]
  unfold archSameInner
  rw [hK1]
  have hf_step : IsStepProfile f := IsStepProfile.indicator_Ico ha hab 1
  have hint_full : IntegrableOn (fun x : ℝ =>
      ((Real.exp (-x) : ℂ) * (m : ℂ) -
        (1 / 2 : ℂ) * (K_corr f f (Real.exp x) + star (K_corr f f (Real.exp x)))) /
      ((1 - Real.exp (-x) : ℝ) : ℂ)) (Ioi 0) := by
    have h := hf_step.integrableOn_archSame hf_step
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hKx := hK (Real.exp x) (Real.one_le_exp (le_of_lt hx))
    dsimp only
    rw [hK1, hKx, Complex.star_def, Complex.conj_ofReal]
    ring
  -- Split Ioi 0 into Ioc 0 L and Ioi L
  have hsplit : Ioi (0 : ℝ) = Ioc 0 L ∪ Ioi L := (Ioc_union_Ioi_eq_Ioi hL.le).symm
  have hdisj : Disjoint (Ioc 0 L) (Ioi L) := Ioc_disjoint_Ioi_same
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
    (hint_full.mono_set (subset_union_left.trans hsplit.symm.subset))
    (hint_full.mono_set (subset_union_right.trans hsplit.symm.subset))]
  have hpart1 : ∫ x in Ioc 0 L,
      ((Real.exp (-x) : ℂ) * (m : ℂ) -
        (1 / 2 : ℂ) * (K_corr f f (Real.exp x) + star (K_corr f f (Real.exp x)))) /
      ((1 - Real.exp (-x) : ℝ) : ℂ) = ((q * L : ℝ) : ℂ) := by
    have hcongr : ∀ x ∈ Ioc 0 L,
        ((Real.exp (-x) : ℂ) * (m : ℂ) -
          (1 / 2 : ℂ) * (K_corr f f (Real.exp x) + star (K_corr f f (Real.exp x)))) /
        ((1 - Real.exp (-x) : ℝ) : ℂ) = (q : ℂ) := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hge : q ≤ p / Real.exp x := by
        rw [le_div_iff₀ (Real.exp_pos x)]
        have : Real.exp x ≤ p / q := by
          rw [← Real.exp_log (div_pos hp hq)]
          exact Real.exp_le_exp.mpr hx.2
        have := (le_div_iff₀ hq).mp this
        linarith
      rw [hK (Real.exp x) (Real.one_le_exp hx0.le), Complex.star_def, Complex.conj_ofReal,
        max_eq_right (sub_nonneg.mpr hge)]
      have hden : ((1 - Real.exp (-x) : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx0))).ne'
      rw [div_eq_iff hden]
      have h1 : p / Real.exp x = Real.exp (-x) * p := by
        rw [Real.exp_neg, div_eq_mul_inv, mul_comm]
      rw [h1]
      push_cast [m]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, Complex.real_smul,
      Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hL.le, ofReal_mul, mul_comm]
  have hpart2 : ∫ x in Ioi L,
      ((Real.exp (-x) : ℂ) * (m : ℂ) -
        (1 / 2 : ℂ) * (K_corr f f (Real.exp x) + star (K_corr f f (Real.exp x)))) /
      ((1 - Real.exp (-x) : ℝ) : ℂ) = (((-m * Real.log (1 - Real.exp (-L)) : ℝ)) : ℂ) := by
    have hcongr : ∀ x ∈ Ioi L,
        ((Real.exp (-x) : ℂ) * (m : ℂ) -
          (1 / 2 : ℂ) * (K_corr f f (Real.exp x) + star (K_corr f f (Real.exp x)))) /
        ((1 - Real.exp (-x) : ℝ) : ℂ) =
        ((m * (Real.exp (-x) / (1 - Real.exp (-x))) : ℝ) : ℂ) := by
      intro x hx
      have hx0 : 0 < x := hL.trans hx
      have hle : p / Real.exp x ≤ q := by
        rw [div_le_iff₀ (Real.exp_pos x)]
        have : p / q ≤ Real.exp x := by
          rw [← Real.exp_log (div_pos hp hq)]
          exact Real.exp_le_exp.mpr hx.le
        have := (div_le_iff₀ hq).mp this
        linarith
      rw [hK (Real.exp x) (Real.one_le_exp hx0.le), Complex.star_def, Complex.conj_ofReal,
        max_eq_left (sub_nonpos.mpr hle)]
      push_cast
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_complex_ofReal]
    congr 1
    rw [integral_const_mul]
    have hval : ∫ x in Ioi L, Real.exp (-x) / (1 - Real.exp (-x)) = -Real.log (1 - Real.exp (-L)) := by
      have hderiv : ∀ x ∈ Ici L,
          HasDerivAt (fun t : ℝ => Real.log (1 - Real.exp (-t)))
            (Real.exp (-x) / (1 - Real.exp (-x))) x := by
        intro x hx
        have hx0 : 0 < x := lt_of_lt_of_le hL hx
        have hpos : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx0))
        have hd1 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (Real.exp (-x)) x := by
          have := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_sub 1
          simpa using this
        exact hd1.log hpos.ne'
      have hlim : Tendsto (fun t : ℝ => Real.log (1 - Real.exp (-t))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        have h1 : Tendsto (fun t : ℝ => 1 - Real.exp (-t)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub h0
        have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
        simpa [Function.comp_def, Real.log_one] using h2
      have hint_real : IntegrableOn (fun x : ℝ => Real.exp (-x) / (1 - Real.exp (-x))) (Ioi L) := by
        have hden : 0 < 1 - Real.exp (-L) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hL))
        refine ((integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) L).const_mul
          (1 - Real.exp (-L))⁻¹).mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
          refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
          exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hL.trans hx)))).ne'
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          change L < x at hx
          have hle : 1 - Real.exp (-L) ≤ 1 - Real.exp (-x) := by
            linarith [Real.exp_le_exp.mpr (neg_le_neg hx.le)]
          rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (by linarith)),
            div_eq_inv_mul, show -1 * x = -x by ring]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hden hle) (Real.exp_pos _).le
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_real hlim
      simpa using hftc
    rw [hval]; ring
  rw [hpart1, hpart2]
  have hlog_eq : q * L + (-m * Real.log (1 - Real.exp (-L))) =
      p * Real.log p - q * Real.log q - m * Real.log m := by
    have h1 : 1 - Real.exp (-L) = m / p := by
      rw [Real.exp_neg, Real.exp_log (div_pos hp hq), inv_div]
      field_simp [hp.ne']
      simp [m]
    rw [h1, Real.log_div hm.ne' hp.ne', show L = Real.log (p / q) from rfl,
      Real.log_div hp.ne' hq.ne']
    simp only [m]
    ring
  rw [← ofReal_add, hlog_eq, ← ofReal_neg, ← ofReal_mul, ← ofReal_add]
  congr 1
  simp only [p, q, m]
  ring

/-! ### Algebraic Properties: Sesquilinearity, Hermitian Symmetry, Common Profile, Right Translation -/

lemma archSameInner_add_left {f₁ f₁' f₂ : ℝ → ℂ} (hf₁ : IsStepProfile f₁)
    (hf₁' : IsStepProfile f₁') (hf₂ : IsStepProfile f₂) :
    archSameInner (fun u => f₁ u + f₁' u) f₂ = archSameInner f₁ f₂ + archSameInner f₁' f₂ := by
  unfold archSameInner
  have hI : ∀ g₁ g₂ : ℝ → ℂ, IsStepProfile g₁ → IsStepProfile g₂ →
      IntegrableOn (fun x : ℝ =>
        ((Real.exp (-x) : ℂ) * K_corr g₁ g₂ 1 -
          (1 / 2 : ℂ) * (K_corr g₁ g₂ (Real.exp x) + star (K_corr g₂ g₁ (Real.exp x)))) /
        ((1 - Real.exp (-x) : ℝ) : ℂ)) (Ioi 0) := by
    intro g₁ g₂ hg₁ hg₂
    have h1 := hg₁.integrableOn_archSame hg₂
    have h2 := Complex.conjCLE.toContinuousLinearMap.integrable_comp (hg₂.integrableOn_archSame hg₁)
    have hcomb := (h1.const_mul (1 / 2 : ℂ)).add (h2.const_mul (1 / 2 : ℂ))
    refine hcomb.congr (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.add_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
    rw [map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      ← Complex.star_def, K_corr_one_conj_symm]
    ring
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      ((Real.exp (-x) : ℂ) * K_corr (fun u => f₁ u + f₁' u) f₂ 1 -
        (1 / 2 : ℂ) * (K_corr (fun u => f₁ u + f₁' u) f₂ (Real.exp x) +
          star (K_corr f₂ (fun u => f₁ u + f₁' u) (Real.exp x)))) /
      ((1 - Real.exp (-x) : ℝ) : ℂ) =
      ((Real.exp (-x) : ℂ) * K_corr f₁ f₂ 1 -
        (1 / 2 : ℂ) * (K_corr f₁ f₂ (Real.exp x) + star (K_corr f₂ f₁ (Real.exp x)))) /
      ((1 - Real.exp (-x) : ℝ) : ℂ) +
      ((Real.exp (-x) : ℂ) * K_corr f₁' f₂ 1 -
        (1 / 2 : ℂ) * (K_corr f₁' f₂ (Real.exp x) + star (K_corr f₂ f₁' (Real.exp x)))) /
      ((1 - Real.exp (-x) : ℝ) : ℂ) := by
    intro x _
    rw [K_corr_add_left hf₁ hf₁' hf₂, K_corr_add_left hf₁ hf₁' hf₂, K_corr_add_right hf₂ hf₁ hf₁',
      star_add]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, K_corr_add_left hf₁ hf₁' hf₂,
    integral_add (hI f₁ f₂ hf₁ hf₂) (hI f₁' f₂ hf₁' hf₂)]
  ring

lemma archSameInner_smul_left (c : ℂ) (f₁ f₂ : ℝ → ℂ) :
    archSameInner (fun u => c * f₁ u) f₂ = c * archSameInner f₁ f₂ := by
  unfold archSameInner
  rw [K_corr_smul_left]
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      ((Real.exp (-x) : ℂ) * (c * K_corr f₁ f₂ 1) -
        (1 / 2 : ℂ) * (K_corr (fun u => c * f₁ u) f₂ (Real.exp x) +
          star (K_corr f₂ (fun u => c * f₁ u) (Real.exp x)))) /
      ((1 - Real.exp (-x) : ℝ) : ℂ) =
      c * (((Real.exp (-x) : ℂ) * K_corr f₁ f₂ 1 -
        (1 / 2 : ℂ) * (K_corr f₁ f₂ (Real.exp x) + star (K_corr f₂ f₁ (Real.exp x)))) /
      ((1 - Real.exp (-x) : ℝ) : ℂ)) := by
    intro x _
    rw [K_corr_smul_left, K_corr_smul_right, star_mul', star_star]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  ring

lemma archSameInner_conj_symm (f₁ f₂ : ℝ → ℂ) :
    star (archSameInner f₂ f₁) = archSameInner f₁ f₂ := by
  unfold archSameInner
  rw [star_add]
  congr 1
  · rw [star_mul', Complex.star_def, map_neg, Complex.conj_ofReal, ← Complex.star_def,
      K_corr_one_conj_symm]
  · rw [Complex.star_def, ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [map_div₀, map_sub, map_mul, map_mul, map_add, Complex.conj_ofReal, Complex.conj_ofReal,
      map_div₀, map_one, map_ofNat, ← Complex.star_def, K_corr_one_conj_symm, star_star, add_comm]

lemma archSameInner_smul_right (c : ℂ) (f₁ f₂ : ℝ → ℂ) :
    archSameInner f₁ (fun u => c * f₂ u) = star c * archSameInner f₁ f₂ := by
  rw [← archSameInner_conj_symm, archSameInner_smul_left, star_mul', archSameInner_conj_symm,
    mul_comm]

lemma archSumInner_add_left {f₁ f₁' f₂ : ℝ → ℂ} (hf₁ : IsStepProfile f₁)
    (hf₁' : IsStepProfile f₁') (hf₂ : IsStepProfile f₂) :
    archSumInner (fun u => f₁ u + f₁' u) f₂ = archSumInner f₁ f₂ + archSumInner f₁' f₂ := by
  unfold archSumInner
  have hI : ∀ g₁ g₂ : ℝ → ℂ, IsStepProfile g₁ → IsStepProfile g₂ →
      IntegrableOn (fun x : ℝ =>
        ((1 / 2 : ℂ) * (K_corr g₁ g₂ (Real.exp x) + star (K_corr g₂ g₁ (Real.exp x)))) /
        ((1 + Real.exp (-x) : ℝ) : ℂ)) (Ioi 0) := by
    intro g₁ g₂ hg₁ hg₂
    have h1 := hg₁.integrableOn_archSum hg₂
    have h2 := Complex.conjCLE.toContinuousLinearMap.integrable_comp (hg₂.integrableOn_archSum hg₁)
    have hcomb := (h1.const_mul (1 / 2 : ℂ)).add (h2.const_mul (1 / 2 : ℂ))
    refine hcomb.congr (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.add_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
    rw [map_div₀, Complex.conj_ofReal, ← Complex.star_def]
    ring
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      ((1 / 2 : ℂ) * (K_corr (fun u => f₁ u + f₁' u) f₂ (Real.exp x) +
        star (K_corr f₂ (fun u => f₁ u + f₁' u) (Real.exp x)))) /
      ((1 + Real.exp (-x) : ℝ) : ℂ) =
      ((1 / 2 : ℂ) * (K_corr f₁ f₂ (Real.exp x) + star (K_corr f₂ f₁ (Real.exp x)))) /
      ((1 + Real.exp (-x) : ℝ) : ℂ) +
      ((1 / 2 : ℂ) * (K_corr f₁' f₂ (Real.exp x) + star (K_corr f₂ f₁' (Real.exp x)))) /
      ((1 + Real.exp (-x) : ℝ) : ℂ) := by
    intro x _
    rw [K_corr_add_left hf₁ hf₁' hf₂, K_corr_add_right hf₂ hf₁ hf₁', star_add]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_add (hI f₁ f₂ hf₁ hf₂) (hI f₁' f₂ hf₁' hf₂)]

lemma archSumInner_smul_left (c : ℂ) (f₁ f₂ : ℝ → ℂ) :
    archSumInner (fun u => c * f₁ u) f₂ = c * archSumInner f₁ f₂ := by
  unfold archSumInner
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      ((1 / 2 : ℂ) * (K_corr (fun u => c * f₁ u) f₂ (Real.exp x) +
        star (K_corr f₂ (fun u => c * f₁ u) (Real.exp x)))) /
      ((1 + Real.exp (-x) : ℝ) : ℂ) =
      c * (((1 / 2 : ℂ) * (K_corr f₁ f₂ (Real.exp x) + star (K_corr f₂ f₁ (Real.exp x)))) /
      ((1 + Real.exp (-x) : ℝ) : ℂ)) := by
    intro x _
    rw [K_corr_smul_left, K_corr_smul_right, star_mul', star_star]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]

lemma archSumInner_conj_symm (f₁ f₂ : ℝ → ℂ) :
    star (archSumInner f₂ f₁) = archSumInner f₁ f₂ := by
  unfold archSumInner
  rw [Complex.star_def, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [map_div₀, map_mul, map_add, map_div₀, map_one, map_ofNat, Complex.conj_ofReal,
    ← Complex.star_def, star_star, add_comm]

lemma archSumInner_smul_right (c : ℂ) (f₁ f₂ : ℝ → ℂ) :
    archSumInner f₁ (fun u => c * f₂ u) = star c * archSumInner f₁ f₂ := by
  rw [← archSumInner_conj_symm, archSumInner_smul_left, star_mul', archSumInner_conj_symm,
    mul_comm]

/-- For step profiles `f₁, f₂`, `K_corr f₁ f₂ ((p : ℝ) ^ (j + 1))` vanishes for all sufficiently
large `p` and `j`, so every prime-power sum in `C_p0_inner` and `C_slot_inner` is finitely supported. -/
lemma IsStepProfile.K_corr_pow_eventually_zero {f₁ f₂ : ℝ → ℂ}
    (hf₁ : IsStepProfile f₁) (hf₂ : IsStepProfile f₂) :
    ∃ B : ℕ, ∀ (p j : ℕ), 2 ≤ p → B < p ^ (j + 1) →
      K_corr f₁ f₂ ((p : ℝ) ^ (j + 1)) = 0 := by
  obtain ⟨Y₁, Y₂, _, _, hsupp⟩ := hf₁.K_corr_compact_support hf₂
  obtain ⟨B, hB⟩ := exists_nat_gt Y₂
  refine ⟨B, fun p j hp hgt => ?_⟩
  have hy_pos : (0 : ℝ) < (p : ℝ) ^ (j + 1) := by positivity
  refine hsupp ((p : ℝ) ^ (j + 1)) hy_pos fun hmem => ?_
  have h1 : (B : ℝ) < ((p ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hgt
  push_cast at h1
  linarith [hmem.2]

lemma IsStepProfile.summable_C_p0_inner_j {f₁ f₂ : ℝ → ℂ} (hf₁ : IsStepProfile f₁)
    (hf₂ : IsStepProfile f₂) {p : ℕ} (hp : p.Prime) :
    Summable (fun j : ℕ => (1 / 2 : ℂ) *
      (K_corr f₁ f₂ ((p : ℝ) ^ (j + 1)) + star (K_corr f₂ f₁ ((p : ℝ) ^ (j + 1))))) := by
  obtain ⟨B₁, hB₁⟩ := hf₁.K_corr_pow_eventually_zero hf₂
  obtain ⟨B₂, hB₂⟩ := hf₂.K_corr_pow_eventually_zero hf₁
  refine summable_of_ne_finset_zero (s := Finset.range (max B₁ B₂ + 1)) fun j hj => ?_
  have hj' : max B₁ B₂ + 1 ≤ j := by simpa using hj
  have hpow : max B₁ B₂ < p ^ (j + 1) := by
    have h2 : 2 ≤ p := hp.two_le
    calc max B₁ B₂ < j + 1 := by omega
      _ < 2 ^ (j + 1) := Nat.lt_two_pow_self
      _ ≤ p ^ (j + 1) := Nat.pow_le_pow_left h2 _
  rw [hB₁ p j hp.two_le (lt_of_le_of_lt (le_max_left _ _) hpow),
    hB₂ p j hp.two_le (lt_of_le_of_lt (le_max_right _ _) hpow)]
  simp

lemma IsStepProfile.summable_C_p0_inner_p {f₁ f₂ : ℝ → ℂ} (hf₁ : IsStepProfile f₁)
    (hf₂ : IsStepProfile f₂) :
    Summable (fun p : ℕ => if p.Prime then C_p0_inner p f₁ f₂ else 0) := by
  obtain ⟨B₁, hB₁⟩ := hf₁.K_corr_pow_eventually_zero hf₂
  obtain ⟨B₂, hB₂⟩ := hf₂.K_corr_pow_eventually_zero hf₁
  refine summable_of_ne_finset_zero (s := Finset.range (max B₁ B₂ + 1)) fun p hp => ?_
  have hp' : max B₁ B₂ < p := by
    have : max B₁ B₂ + 1 ≤ p := by simpa using hp
    omega
  split_ifs with hpr
  · unfold C_p0_inner
    have hzero : ∀ j : ℕ, (1 / 2 : ℂ) *
        (K_corr f₁ f₂ ((p : ℝ) ^ (j + 1)) + star (K_corr f₂ f₁ ((p : ℝ) ^ (j + 1)))) = 0 := by
      intro j
      have hpow : max B₁ B₂ < p ^ (j + 1) :=
        lt_of_lt_of_le hp' (Nat.le_self_pow (Nat.succ_ne_zero j) p)
      rw [hB₁ p j hpr.two_le (lt_of_le_of_lt (le_max_left _ _) hpow),
        hB₂ p j hpr.two_le (lt_of_le_of_lt (le_max_right _ _) hpow)]
      simp
    simp_rw [hzero, tsum_zero, mul_zero]
  · rfl

lemma IsSlotStepProfile.summable_C_local_j (F : CyclotomicFieldData)
    {b₁ b₂ : F.G → ℝ → ℂ} (hb₁ : IsSlotStepProfile b₁) (hb₂ : IsSlotStepProfile b₂)
    {p : ℕ} (hp : p.Prime) (v : F.PlaceIdx p) :
    Summable (fun j : ℕ => ∑ g : F.G, ∑ σ : (F.place p v).inertia,
      (1 / 2 : ℂ) * (K_corr (b₁ g) (b₂ ((F.place p v).frob ^ (j + 1) * σ.1 * g)) ((p : ℝ) ^ (j + 1)) +
        star (K_corr (b₂ g) (b₁ ((F.place p v).frob ^ (j + 1) * σ.1 * g)) ((p : ℝ) ^ (j + 1))))) := by
  -- Find a uniform bound B across all pairs (g₁, g₂) ∈ G × G
  have hB_each : ∀ g₁ g₂ : F.G, ∃ B : ℕ, ∀ (q j : ℕ), 2 ≤ q → B < q ^ (j + 1) →
      K_corr (b₁ g₁) (b₂ g₂) ((q : ℝ) ^ (j + 1)) = 0 ∧
      K_corr (b₂ g₁) (b₁ g₂) ((q : ℝ) ^ (j + 1)) = 0 := fun g₁ g₂ => by
    obtain ⟨B₁, hB₁⟩ := (hb₁ g₁).K_corr_pow_eventually_zero (hb₂ g₂)
    obtain ⟨B₂, hB₂⟩ := (hb₂ g₁).K_corr_pow_eventually_zero (hb₁ g₂)
    exact ⟨max B₁ B₂, fun q j hq hgt =>
      ⟨hB₁ q j hq (lt_of_le_of_lt (le_max_left _ _) hgt),
       hB₂ q j hq (lt_of_le_of_lt (le_max_right _ _) hgt)⟩⟩
  choose Bfun hBfun using hB_each
  let Bmax : ℕ := Finset.univ.sup fun g₁ : F.G => Finset.univ.sup fun g₂ : F.G => Bfun g₁ g₂
  refine summable_of_ne_finset_zero (s := Finset.range (Bmax + 1)) fun j hj => ?_
  have hj' : Bmax + 1 ≤ j := by simpa using hj
  have hpow : Bmax < p ^ (j + 1) := by
    calc Bmax < j + 1 := by omega
      _ < 2 ^ (j + 1) := Nat.lt_two_pow_self
      _ ≤ p ^ (j + 1) := Nat.pow_le_pow_left hp.two_le _
  refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun σ _ => ?_
  have hle : Bfun g ((F.place p v).frob ^ (j + 1) * σ.1 * g) ≤ Bmax := by
    refine le_trans ?_ (Finset.le_sup (f := fun g₁ => Finset.univ.sup fun g₂ => Bfun g₁ g₂)
      (Finset.mem_univ g))
    exact Finset.le_sup (Finset.mem_univ _)
  obtain ⟨h1, h2⟩ := hBfun g ((F.place p v).frob ^ (j + 1) * σ.1 * g) p j hp.two_le (lt_of_le_of_lt hle hpow)
  rw [h1, h2]; simp

lemma IsSlotStepProfile.summable_C_slot (F : CyclotomicFieldData)
    {b₁ b₂ : F.G → ℝ → ℂ} (hb₁ : IsSlotStepProfile b₁) (hb₂ : IsSlotStepProfile b₂) :
    Summable (fun p : ℕ => if p.Prime then
      ∑ v : F.PlaceIdx p, (F.placeWeight p v : ℂ) * C_local_inner F p v b₁ b₂ else 0) := by
  have hB_each : ∀ g₁ g₂ : F.G, ∃ B : ℕ, ∀ (q j : ℕ), 2 ≤ q → B < q ^ (j + 1) →
      K_corr (b₁ g₁) (b₂ g₂) ((q : ℝ) ^ (j + 1)) = 0 ∧
      K_corr (b₂ g₁) (b₁ g₂) ((q : ℝ) ^ (j + 1)) = 0 := fun g₁ g₂ => by
    obtain ⟨B₁, hB₁⟩ := (hb₁ g₁).K_corr_pow_eventually_zero (hb₂ g₂)
    obtain ⟨B₂, hB₂⟩ := (hb₂ g₁).K_corr_pow_eventually_zero (hb₁ g₂)
    exact ⟨max B₁ B₂, fun q j hq hgt =>
      ⟨hB₁ q j hq (lt_of_le_of_lt (le_max_left _ _) hgt),
       hB₂ q j hq (lt_of_le_of_lt (le_max_right _ _) hgt)⟩⟩
  choose Bfun hBfun using hB_each
  let Bmax : ℕ := Finset.univ.sup fun g₁ : F.G => Finset.univ.sup fun g₂ : F.G => Bfun g₁ g₂
  refine summable_of_ne_finset_zero (s := F.ramifiedPrimes ∪ Finset.range (Bmax + 1)) fun p hp => ?_
  simp only [Finset.mem_union, Finset.mem_range, not_or, not_lt] at hp
  obtain ⟨hnotram, hpB⟩ := hp
  split_ifs with hpr
  · refine Finset.sum_eq_zero fun v _ => ?_
    have hC0 : C_local_inner F p v b₁ b₂ = 0 := by
      unfold C_local_inner
      have hdist : ∀ j : ℕ, ∑ g : F.G, ∑ σ : (F.place p v).inertia,
          (1 / 2 : ℂ) * (K_corr (b₁ g) (b₂ ((F.place p v).frob ^ (j + 1) * σ.1 * g)) ((p : ℝ) ^ (j + 1)) +
            star (K_corr (b₂ g) (b₁ ((F.place p v).frob ^ (j + 1) * σ.1 * g)) ((p : ℝ) ^ (j + 1)))) = 0 := by
        intro j
        have hpow : Bmax < p ^ (j + 1) :=
          lt_of_lt_of_le (by omega) (Nat.le_self_pow (Nat.succ_ne_zero j) p)
        refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun σ _ => ?_
        have hle : Bfun g ((F.place p v).frob ^ (j + 1) * σ.1 * g) ≤ Bmax := by
          refine le_trans ?_ (Finset.le_sup (f := fun g₁ => Finset.univ.sup fun g₂ => Bfun g₁ g₂)
            (Finset.mem_univ g))
          exact Finset.le_sup (Finset.mem_univ _)
        obtain ⟨h1, h2⟩ := hBfun g ((F.place p v).frob ^ (j + 1) * σ.1 * g) p j hpr.two_le
          (lt_of_le_of_lt hle hpow)
        rw [h1, h2]; simp
      have heq : ∀ σ : F.G, (F.place p v).contactWeight σ = 0 := by
        intro σ
        refine (F.place p v).contactWeight_outside σ ?_
        by_cases h1 : σ = 1
        · exact Or.inr h1
        · left
          rw [F.unramified_outside p hnotram v, Subgroup.mem_bot]
          exact h1
      simp_rw [hdist, heq, tsum_zero, mul_zero, ofReal_zero, zero_mul, Finset.sum_const_zero,
        mul_zero, add_zero]
    rw [hC0, mul_zero]
  · rfl

/-- `W_inner` is additive in the first argument. -/
lemma W_inner_add_left (F : CyclotomicFieldData) {b₁ b₁' b₂ : F.G → ℝ → ℂ}
    (hb₁ : IsSlotStepProfile b₁) (hb₁' : IsSlotStepProfile b₁') (hb₂ : IsSlotStepProfile b₂) :
    W_inner F (fun g u => b₁ g u + b₁' g u) b₂ = W_inner F b₁ b₂ + W_inner F b₁' b₂ := by
  have hA : A_Gamma_inner F (fun g u => b₁ g u + b₁' g u) b₂ =
      A_Gamma_inner F b₁ b₂ + A_Gamma_inner F b₁' b₂ := by
    unfold A_Gamma_inner
    simp_rw [archSameInner_add_left (hb₁ _) (hb₁' _) (hb₂ _),
      archSumInner_add_left (hb₁ _) (hb₁' _) (hb₂ _), Finset.sum_add_distrib, mul_add,
      Finset.sum_add_distrib]
    ring
  have hK : ∑ g : F.G, K_corr (fun u => b₁ g u + b₁' g u) (b₂ g) 1 =
      (∑ g : F.G, K_corr (b₁ g) (b₂ g) 1) + (∑ g : F.G, K_corr (b₁' g) (b₂ g) 1) := by
    simp_rw [K_corr_add_left (hb₁ _) (hb₁' _) (hb₂ _), Finset.sum_add_distrib]
  have hB : ∑ g : F.G, B_int (fun u => b₁ g u + b₁' g u) =
      (∑ g : F.G, B_int (b₁ g)) + (∑ g : F.G, B_int (b₁' g)) := by
    simp_rw [← H_mellin_zero, H_mellin_add (hb₁ _) (hb₁' _), Finset.sum_add_distrib]
  have hR : ∑ g : F.G, R_int (fun u => b₁ g u + b₁' g u) =
      (∑ g : F.G, R_int (b₁ g)) + (∑ g : F.G, R_int (b₁' g)) := by
    simp_rw [← H_mellin_one, H_mellin_add (hb₁ _) (hb₁' _), Finset.sum_add_distrib]
  have hC : C_slot_inner F (fun g u => b₁ g u + b₁' g u) b₂ =
      C_slot_inner F b₁ b₂ + C_slot_inner F b₁' b₂ := by
    unfold C_slot_inner
    rw [← (hb₁.summable_C_slot F hb₂).tsum_add (hb₁'.summable_C_slot F hb₂)]
    refine tsum_congr fun p => ?_
    split_ifs with hp
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← mul_add]
      congr 1
      unfold C_local_inner
      have hdist : (∑' j : ℕ, ∑ g : F.G, ∑ σ : (F.place p v).inertia,
          (1 / 2 : ℂ) * (K_corr (fun u => b₁ g u + b₁' g u)
              (b₂ ((F.place p v).frob ^ (j + 1) * σ.1 * g)) ((p : ℝ) ^ (j + 1)) +
            star (K_corr (b₂ g)
              (fun u => b₁ ((F.place p v).frob ^ (j + 1) * σ.1 * g) u +
                        b₁' ((F.place p v).frob ^ (j + 1) * σ.1 * g) u) ((p : ℝ) ^ (j + 1))))) =
          (∑' j : ℕ, ∑ g : F.G, ∑ σ : (F.place p v).inertia,
            (1 / 2 : ℂ) * (K_corr (b₁ g) (b₂ ((F.place p v).frob ^ (j + 1) * σ.1 * g)) ((p : ℝ) ^ (j + 1)) +
              star (K_corr (b₂ g) (b₁ ((F.place p v).frob ^ (j + 1) * σ.1 * g)) ((p : ℝ) ^ (j + 1))))) +
          (∑' j : ℕ, ∑ g : F.G, ∑ σ : (F.place p v).inertia,
            (1 / 2 : ℂ) * (K_corr (b₁' g) (b₂ ((F.place p v).frob ^ (j + 1) * σ.1 * g)) ((p : ℝ) ^ (j + 1)) +
              star (K_corr (b₂ g) (b₁' ((F.place p v).frob ^ (j + 1) * σ.1 * g)) ((p : ℝ) ^ (j + 1))))) := by
        rw [← (hb₁.summable_C_local_j F hb₂ hp v).tsum_add (hb₁'.summable_C_local_j F hb₂ hp v)]
        refine tsum_congr fun j => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [K_corr_add_left (hb₁ _) (hb₁' _) (hb₂ _), K_corr_add_right (hb₂ _) (hb₁ _) (hb₁' _),
          star_add]
        ring
      have heq : ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) *
          ∑ g : F.G, K_corr (fun u => b₁ g u + b₁' g u) (b₂ (σ * g)) 1 =
          (∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) * ∑ g : F.G, K_corr (b₁ g) (b₂ (σ * g)) 1) +
          (∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) * ∑ g : F.G, K_corr (b₁' g) (b₂ (σ * g)) 1) := by
        simp_rw [K_corr_add_left (hb₁ _) (hb₁' _) (hb₂ _), Finset.sum_add_distrib, mul_add,
          Finset.sum_add_distrib]
      rw [hdist, heq]
      ring
    · simp
  unfold W_inner
  rw [hA, hK, hB, hR, hC]
  ring

/-- `W_inner` is linear under scalar multiplication in the first argument. -/
lemma W_inner_smul_left (F : CyclotomicFieldData) (c : ℂ) (b₁ b₂ : F.G → ℝ → ℂ) :
    W_inner F (fun g u => c * b₁ g u) b₂ = c * W_inner F b₁ b₂ := by
  have hA : A_Gamma_inner F (fun g u => c * b₁ g u) b₂ = c * A_Gamma_inner F b₁ b₂ := by
    unfold A_Gamma_inner
    simp_rw [archSameInner_smul_left, archSumInner_smul_left, ← Finset.mul_sum,
      mul_left_comm (F.conjWeight _ : ℂ) c, ← Finset.mul_sum]
    ring
  have hK : ∑ g : F.G, K_corr (fun u => c * b₁ g u) (b₂ g) 1 =
      c * ∑ g : F.G, K_corr (b₁ g) (b₂ g) 1 := by
    simp_rw [K_corr_smul_left, ← Finset.mul_sum]
  have hB : ∑ g : F.G, B_int (fun u => c * b₁ g u) = c * ∑ g : F.G, B_int (b₁ g) := by
    simp_rw [← H_mellin_zero, H_mellin_smul, ← Finset.mul_sum]
  have hR : ∑ g : F.G, R_int (fun u => c * b₁ g u) = c * ∑ g : F.G, R_int (b₁ g) := by
    simp_rw [← H_mellin_one, H_mellin_smul, ← Finset.mul_sum]
  have hC : C_slot_inner F (fun g u => c * b₁ g u) b₂ = c * C_slot_inner F b₁ b₂ := by
    unfold C_slot_inner
    rw [← tsum_mul_left]
    refine tsum_congr fun p => ?_
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_left_comm]
      congr 1
      unfold C_local_inner
      have hdist : (∑' j : ℕ, ∑ g : F.G, ∑ σ : (F.place p v).inertia,
          (1 / 2 : ℂ) * (K_corr (fun u => c * b₁ g u)
              (b₂ ((F.place p v).frob ^ (j + 1) * σ.1 * g)) ((p : ℝ) ^ (j + 1)) +
            star (K_corr (b₂ g)
              (fun u => c * b₁ ((F.place p v).frob ^ (j + 1) * σ.1 * g) u) ((p : ℝ) ^ (j + 1))))) =
          c * ∑' j : ℕ, ∑ g : F.G, ∑ σ : (F.place p v).inertia,
            (1 / 2 : ℂ) * (K_corr (b₁ g) (b₂ ((F.place p v).frob ^ (j + 1) * σ.1 * g)) ((p : ℝ) ^ (j + 1)) +
              star (K_corr (b₂ g) (b₁ ((F.place p v).frob ^ (j + 1) * σ.1 * g)) ((p : ℝ) ^ (j + 1)))) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun j => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [K_corr_smul_left, K_corr_smul_right, star_mul', star_star]
        ring
      have heq : ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) *
          ∑ g : F.G, K_corr (fun u => c * b₁ g u) (b₂ (σ * g)) 1 =
          c * ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) *
            ∑ g : F.G, K_corr (b₁ g) (b₂ (σ * g)) 1 := by
        simp_rw [K_corr_smul_left, ← Finset.mul_sum, mul_left_comm _ c, ← Finset.mul_sum]
      rw [hdist, heq]
      ring
    · simp
  unfold W_inner
  rw [hA, hK, hB, hR, hC]
  ring

/-- `W_inner` is Hermitian: `star (W_inner F b₂ b₁) = W_inner F b₁ b₂`. -/
lemma W_inner_conj_symm (F : CyclotomicFieldData) (b₁ b₂ : F.G → ℝ → ℂ) :
    star (W_inner F b₂ b₁) = W_inner F b₁ b₂ := by
  have hA : star (A_Gamma_inner F b₂ b₁) = A_Gamma_inner F b₁ b₂ := by
    unfold A_Gamma_inner
    rw [star_sub, star_mul', star_mul', star_sum, star_sum]
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
    rw [hhalf]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun g _ => archSameInner_conj_symm (b₁ g) (b₂ g)
    · congr 1
      refine Finset.sum_congr rfl fun ι _ => ?_
      rw [star_mul', star_sum, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulLeft (F.conj ι)) _ _ fun g => ?_
      change star (archSumInner (b₂ g) (b₁ (F.conj ι * g))) =
        archSumInner (b₁ (F.conj ι * g)) (b₂ (F.conj ι * (F.conj ι * g)))
      rw [archSumInner_conj_symm, ← mul_assoc, F.conj_sq ι, one_mul]
  have hK : star (∑ g : F.G, K_corr (b₂ g) (b₁ g) 1) = ∑ g : F.G, K_corr (b₁ g) (b₂ g) 1 := by
    simp only [star_sum, K_corr_one_conj_symm]
  have hC : star (C_slot_inner F b₂ b₁) = C_slot_inner F b₁ b₂ := by
    unfold C_slot_inner
    rw [Complex.star_def, Complex.conj_tsum]
    refine tsum_congr fun p => ?_
    split_ifs
    · simp only [map_sum, map_mul, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      unfold C_local_inner
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_tsum, map_mul]
      congr 1
      · congr 1
        refine tsum_congr fun j => ?_
        simp only [map_sum, map_mul, map_add, map_div₀, map_one, map_ofNat,
          ← Complex.star_def, star_star, add_comm]
      · simp only [map_div₀, map_one, map_ofNat, map_sum, map_mul, Complex.conj_ofReal]
        congr 1
        refine Fintype.sum_equiv (Equiv.inv F.G) _ _ fun σ => ?_
        simp only [Equiv.inv_apply, (F.place p v).contactWeight_symm]
        congr 1
        refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun g => ?_
        change (starRingEnd ℂ) (K_corr (b₂ g) (b₁ (σ * g)) 1) =
          K_corr (b₁ (σ * g)) (b₂ (σ⁻¹ * (σ * g))) 1
        rw [← mul_assoc, inv_mul_cancel, one_mul, ← Complex.star_def, K_corr_one_conj_symm]
    · simp
  unfold W_inner
  rw [star_sub, star_add, star_add, hA, hC, star_mul', hK, star_mul', star_add, star_mul',
    star_mul', star_star, star_star]
  have h1 : star ((D_E F / 2 : ℝ) : ℂ) = ((D_E F / 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have h2 : star (1 / (2 * (Fintype.card F.G : ℂ))) = 1 / (2 * (Fintype.card F.G : ℂ)) := by
    simp
  rw [h1, h2]
  ring

lemma W_inner_add_right (F : CyclotomicFieldData) {b₁ b₂ b₂' : F.G → ℝ → ℂ}
    (hb₁ : IsSlotStepProfile b₁) (hb₂ : IsSlotStepProfile b₂) (hb₂' : IsSlotStepProfile b₂') :
    W_inner F b₁ (fun g u => b₂ g u + b₂' g u) = W_inner F b₁ b₂ + W_inner F b₁ b₂' := by
  rw [← W_inner_conj_symm, W_inner_add_left F hb₂ hb₂' hb₁, star_add,
    W_inner_conj_symm, W_inner_conj_symm]

lemma W_inner_smul_right (F : CyclotomicFieldData) (c : ℂ) (b₁ b₂ : F.G → ℝ → ℂ) :
    W_inner F b₁ (fun g u => c * b₂ g u) = star c * W_inner F b₁ b₂ := by
  rw [← W_inner_conj_symm, W_inner_smul_left, star_mul', W_inner_conj_symm, mul_comm]

lemma W_inner_finset_sum_left (F : CyclotomicFieldData) {ι : Type*} (s : Finset ι)
    {b : ι → F.G → ℝ → ℂ} {b₂ : F.G → ℝ → ℂ}
    (hb : ∀ i ∈ s, IsSlotStepProfile (b i)) (hb₂ : IsSlotStepProfile b₂) :
    W_inner F (fun g u => ∑ i ∈ s, b i g u) b₂ = ∑ i ∈ s, W_inner F (b i) b₂ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : W_inner F (fun _ _ => (0 : ℂ)) b₂ = 0 := by
      simpa using W_inner_smul_left F 0 (fun _ _ => 0) b₂
    simpa using h0
  | @insert a s ha ih =>
    have ha' := hb a (Finset.mem_insert_self a s)
    have hs' : IsSlotStepProfile (fun g u => ∑ i ∈ s, b i g u) := fun g =>
      IsStepProfile.finset_sum s fun i hi => hb i (Finset.mem_insert_of_mem hi) g
    have heq : (fun g u => ∑ i ∈ insert a s, b i g u) =
        fun g u => b a g u + ∑ i ∈ s, b i g u := by
      ext g u; exact Finset.sum_insert ha
    rw [heq, W_inner_add_left F ha' hs' hb₂, Finset.sum_insert ha,
      ih fun i hi => hb i (Finset.mem_insert_of_mem hi)]

lemma W_inner_finset_sum_right (F : CyclotomicFieldData) {ι : Type*} (s : Finset ι)
    {b₁ : F.G → ℝ → ℂ} {b : ι → F.G → ℝ → ℂ}
    (hb₁ : IsSlotStepProfile b₁) (hb : ∀ i ∈ s, IsSlotStepProfile (b i)) :
    W_inner F b₁ (fun g u => ∑ i ∈ s, b i g u) = ∑ i ∈ s, W_inner F b₁ (b i) := by
  rw [← W_inner_conj_symm, W_inner_finset_sum_left F s hb hb₁, star_sum]
  exact Finset.sum_congr rfl fun i _ => W_inner_conj_symm F b₁ (b i)

/-- Simultaneous right translation invariance of `W_inner` (`spectral-main.tex` L14719–14724). -/
lemma W_inner_right_translate (F : CyclotomicFieldData) (k : F.G) (b₁ b₂ : F.G → ℝ → ℂ) :
    W_inner F (fun g => b₁ (g * k)) (fun g => b₂ (g * k)) = W_inner F b₁ b₂ := by
  have hA : A_Gamma_inner F (fun g => b₁ (g * k)) (fun g => b₂ (g * k)) = A_Gamma_inner F b₁ b₂ := by
    unfold A_Gamma_inner
    congr 1
    · congr 1
      exact Fintype.sum_equiv (Equiv.mulRight k) _ _ fun g => rfl
    · congr 1
      refine Finset.sum_congr rfl fun ι _ => ?_
      congr 1
      refine Fintype.sum_equiv (Equiv.mulRight k) _ _ fun g => ?_
      simp [mul_assoc]
  have hK : ∑ g : F.G, K_corr (b₁ (g * k)) (b₂ (g * k)) 1 = ∑ g : F.G, K_corr (b₁ g) (b₂ g) 1 :=
    Fintype.sum_equiv (Equiv.mulRight k) _ _ fun g => rfl
  have hB : ∑ g : F.G, B_int (b₁ (g * k)) = ∑ g : F.G, B_int (b₁ g) :=
    Fintype.sum_equiv (Equiv.mulRight k) _ _ fun g => rfl
  have hB₂ : ∑ g : F.G, B_int (b₂ (g * k)) = ∑ g : F.G, B_int (b₂ g) :=
    Fintype.sum_equiv (Equiv.mulRight k) _ _ fun g => rfl
  have hR : ∑ g : F.G, R_int (b₁ (g * k)) = ∑ g : F.G, R_int (b₁ g) :=
    Fintype.sum_equiv (Equiv.mulRight k) _ _ fun g => rfl
  have hR₂ : ∑ g : F.G, R_int (b₂ (g * k)) = ∑ g : F.G, R_int (b₂ g) :=
    Fintype.sum_equiv (Equiv.mulRight k) _ _ fun g => rfl
  have hC : C_slot_inner F (fun g => b₁ (g * k)) (fun g => b₂ (g * k)) = C_slot_inner F b₁ b₂ := by
    unfold C_slot_inner
    refine tsum_congr fun p => ?_
    split_ifs
    · refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      unfold C_local_inner
      congr 1
      · congr 1
        refine tsum_congr fun j => ?_
        refine Fintype.sum_equiv (Equiv.mulRight k) _ _ fun g => ?_
        simp [mul_assoc]
      · congr 1
        refine Finset.sum_congr rfl fun σ _ => ?_
        congr 1
        refine Fintype.sum_equiv (Equiv.mulRight k) _ _ fun g => ?_
        simp [mul_assoc]
    · rfl
  unfold W_inner
  rw [hA, hK, hB, hB₂, hR, hR₂, hC]

/-- Common-profile identity (`spectral-main.tex` `E2:common` L14318):
`W_inner F (fun _ => f₁) (fun _ => f₂) = e * W_Q_inner f₁ f₂`. -/
theorem W_inner_const (F : CyclotomicFieldData) {f₁ f₂ : ℝ → ℂ}
    (hf₁ : IsStepProfile f₁) (hf₂ : IsStepProfile f₂) :
    W_inner F (fun _ => f₁) (fun _ => f₂) = (Fintype.card F.G : ℂ) * W_Q_inner f₁ f₂ := by
  have he_ne : (Fintype.card F.G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr F.card_G_pos.ne'
  have hA : A_Gamma_inner F (fun _ => f₁) (fun _ => f₂) =
      (Fintype.card F.G : ℂ) * A_real_inner f₁ f₂ := by
    unfold A_Gamma_inner A_real_inner
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul,
      ← ofReal_sum, F.conjWeight_sum, ofReal_one, one_mul]
    ring
  have hBR : (1 / (2 * (Fintype.card F.G : ℂ))) *
      ((∑ _g : F.G, B_int f₁) * star (∑ _g : F.G, R_int f₂) +
       (∑ _g : F.G, R_int f₁) * star (∑ _g : F.G, B_int f₂)) =
      (Fintype.card F.G : ℂ) *
        ((1 / 2 : ℂ) * (B_int f₁ * star (R_int f₂) + R_int f₁ * star (B_int f₂))) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, star_mul',
      Complex.star_def, map_natCast]
    field_simp [he_ne]
  have hC : C_slot_inner F (fun _ => f₁) (fun _ => f₂) =
      (Fintype.card F.G : ℂ) * (∑' p : ℕ, if p.Prime then C_p0_inner p f₁ f₂ else 0) +
      ((D_E F / 2 : ℝ) : ℂ) * (∑ _g : F.G, K_corr f₁ f₂ 1) := by
    have hsplit : ∀ p : ℕ, (if p.Prime then
        ∑ v : F.PlaceIdx p, (F.placeWeight p v : ℂ) * C_local_inner F p v (fun _ => f₁) (fun _ => f₂)
        else 0) =
        (if p.Prime then (Fintype.card F.G : ℂ) * C_p0_inner p f₁ f₂ else 0) +
        (if p.Prime then ((Fintype.card F.G : ℂ) / 2) *
          (∑ v : F.PlaceIdx p, (F.placeWeight p v : ℂ) *
            ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ)) * K_corr f₁ f₂ 1 else 0) := by
      intro p
      split_ifs with hp
      · have hloc : ∀ v : F.PlaceIdx p,
            C_local_inner F p v (fun _ => f₁) (fun _ => f₂) =
            (Fintype.card F.G : ℂ) * C_p0_inner p f₁ f₂ +
            ((Fintype.card F.G : ℂ) / 2) *
              (∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ)) * K_corr f₁ f₂ 1 := by
          intro v
          unfold C_local_inner C_p0_inner
          have hI_pos : (0 : ℝ) < (Fintype.card (F.place p v).inertia : ℝ) := by
            have : 0 < Fintype.card (F.place p v).inertia := Fintype.card_pos_iff.mpr ⟨⟨1, (F.place p v).inertia.one_mem⟩⟩
            exact_mod_cast this
          have hI_ne : (Fintype.card (F.place p v).inertia : ℂ) ≠ 0 := by
            exact_mod_cast hI_pos.ne'
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, tsum_mul_left]
          rw [ofReal_div, ← Finset.sum_mul]
          push_cast
          field_simp [hI_ne]
        simp_rw [hloc, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← ofReal_sum,
          F.placeWeight_sum p hp, ofReal_one, one_mul]
        congr 1
        simp_rw [ofReal_sum]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => by ring
      · simp
    unfold C_slot_inner
    simp_rw [hsplit]
    have hs1 : Summable (fun p : ℕ => if p.Prime then (Fintype.card F.G : ℂ) * C_p0_inner p f₁ f₂ else 0) := by
      have := (hf₁.summable_C_p0_inner_p hf₂).mul_left (Fintype.card F.G : ℂ)
      refine this.congr fun p => ?_
      split_ifs <;> simp
    have hs2 : Summable (fun p : ℕ => if p.Prime then ((Fintype.card F.G : ℂ) / 2) *
        (∑ v : F.PlaceIdx p, (F.placeWeight p v : ℂ) *
          ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ)) * K_corr f₁ f₂ 1 else 0) := by
      refine summable_of_ne_finset_zero (s := F.ramifiedPrimes) fun p hp => ?_
      split_ifs
      · have hzero : ∀ v : F.PlaceIdx p, ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) = 0 := by
          intro v
          refine Finset.sum_eq_zero fun σ _ => ?_
          have h0 : (F.place p v).contactWeight σ = 0 := by
            refine (F.place p v).contactWeight_outside σ ?_
            by_cases h1 : σ = 1
            · exact Or.inr h1
            · left; rw [F.unramified_outside p hp v, Subgroup.mem_bot]; exact h1
          simp [h0]
        simp [hzero]
      · rfl
    rw [hs1.tsum_add hs2]
    congr 1
    · rw [← tsum_mul_left]
      refine tsum_congr fun p => ?_
      split_ifs <;> simp
    · rw [tsum_eq_sum (s := F.ramifiedPrimes) fun p hp => by
        split_ifs
        · have hzero : ∀ v : F.PlaceIdx p, ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) = 0 := by
            intro v
            refine Finset.sum_eq_zero fun σ _ => ?_
            have h0 : (F.place p v).contactWeight σ = 0 := by
              refine (F.place p v).contactWeight_outside σ ?_
              by_cases h1 : σ = 1
              · exact Or.inr h1
              · left; rw [F.unramified_outside p hp v, Subgroup.mem_bot]; exact h1
            simp [h0]
          simp [hzero]
        · rfl]
      unfold D_E
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ofReal_div, ofReal_ofNat,
        ofReal_sum]
      have hsum_eq : (∑ p ∈ F.ramifiedPrimes, if p.Prime then
          ∑ v : F.PlaceIdx p, (F.placeWeight p v : ℂ) * ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ)
          else 0) =
          ∑ p ∈ F.ramifiedPrimes, ((if p.Prime then
            ∑ v : F.PlaceIdx p, F.placeWeight p v * ∑ σ : F.G, (F.place p v).contactWeight σ
            else 0 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> simp
      rw [← hsum_eq]
      have h2 : ∑ p ∈ F.ramifiedPrimes, (if p.Prime then
          ((Fintype.card F.G : ℂ) / 2) *
            (∑ v : F.PlaceIdx p, (F.placeWeight p v : ℂ) * ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ)) *
            K_corr f₁ f₂ 1 else 0) =
          ((Fintype.card F.G : ℂ) / 2) *
            (∑ p ∈ F.ramifiedPrimes, if p.Prime then
              ∑ v : F.PlaceIdx p, (F.placeWeight p v : ℂ) * ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ)
              else 0) * K_corr f₁ f₂ 1 := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> simp
      rw [h2]; ring
  unfold W_inner W_Q_inner
  rw [hA, hBR, hC]
  ring

theorem W_energy_const (F : CyclotomicFieldData) {f : ℝ → ℝ} (hf : IsRealStepProfile f) :
    W_energy F (fun _ => f) = (Fintype.card F.G : ℝ) * W_Q f := by
  unfold W_energy W_Q
  have h := W_inner_const F hf.toComplex hf.toComplex
  have hre := congrArg Complex.re h
  simpa using hre

/-! ### Character Profiles, Orthogonality, Fiber Averaging, and `eq:E3finite` -/

/-- The character slot profile `(g, u) ↦ conj(χ(ρ(g))) * f(u)` (`spectral-main.tex` L14735). -/
def charProfile (F : CyclotomicFieldData) (χ : DirichletCharacter ℂ F.M) (f : ℝ → ℂ) :
    F.G → ℝ → ℂ :=
  fun g u => star (χ (F.ρ g)) * f u

/-- The `χ`-Fourier coefficient of the fiber average of `b` (`spectral-main.tex` L14731):
`f_χ(u) = (1 / |G|) ∑_{g ∈ G} χ(ρ(g)) b(g, u)`. -/
def charCoeff (F : CyclotomicFieldData) (χ : DirichletCharacter ℂ F.M) (b : F.G → ℝ → ℂ) :
    ℝ → ℂ :=
  fun u => ((Fintype.card F.G : ℝ) : ℂ)⁻¹ * ∑ g : F.G, χ (F.ρ g) * b g u

lemma IsStepProfile.charProfile (F : CyclotomicFieldData) (χ : DirichletCharacter ℂ F.M)
    {f : ℝ → ℂ} (hf : IsStepProfile f) :
    IsSlotStepProfile (charProfile F χ f) := fun g => hf.smul (star (χ (F.ρ g)))

lemma IsSlotStepProfile.charCoeff (F : CyclotomicFieldData) (χ : DirichletCharacter ℂ F.M)
    {b : F.G → ℝ → ℂ} (hb : IsSlotStepProfile b) :
    IsStepProfile (charCoeff F χ b) :=
  (IsStepProfile.finset_sum Finset.univ fun g _ => (hb g).smul (χ (F.ρ g))).smul _

/-- Helper: for a unit `a : (ZMod M)ˣ`, `star (χ a) = χ a⁻¹`. -/
lemma dirichletChar_star_unit {M : ℕ} (χ : DirichletCharacter ℂ M) (a : (ZMod M)ˣ) :
    star (χ a) = χ (a⁻¹ : (ZMod M)ˣ) := by
  have hnorm : ‖χ a‖ = 1 := DirichletCharacter.unit_norm_eq_one χ a
  have hmul : χ a * star (χ a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hinv : χ a * χ (a⁻¹ : (ZMod M)ˣ) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hne : χ a ≠ 0 := by intro h; rw [h, zero_mul] at hinv; exact zero_ne_one hinv
  exact mul_left_cancel₀ hne (hmul.trans hinv.symm)

/-- Helper: `χ (-1) ∈ {1, -1}`, hence `star (χ (-1)) = χ (-1)`. -/
lemma dirichletChar_neg_one_real {M : ℕ} (χ : DirichletCharacter ℂ M) :
    star (χ (-1 : (ZMod M)ˣ)) = χ (-1 : (ZMod M)ˣ) := by
  rw [dirichletChar_star_unit]
  simp

/-- Fiber size of surjective `ρ : G →* (ZMod M)ˣ`: `∑_{g : ρ g = h} 1 = |G| / (M - 1)`. -/
lemma CyclotomicFieldData.card_fiber (F : CyclotomicFieldData) (h : (ZMod F.M)ˣ) :
    ((Finset.univ.filter fun g : F.G => F.ρ g = h).card : ℂ) * ((F.M - 1 : ℕ) : ℂ) =
      (Fintype.card F.G : ℂ) := by
  have htot : Fintype.card (ZMod F.M)ˣ = F.M - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime F.M_prime]
  have hker : ∀ h' : (ZMod F.M)ˣ,
      (Finset.univ.filter fun g : F.G => F.ρ g = h').card =
      (Finset.univ.filter fun g : F.G => F.ρ g = 1).card := by
    intro h'
    obtain ⟨g₀, rfl⟩ := F.ρ_surjective h'
    refine Finset.card_bij (fun g _ => g₀⁻¹ * g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [map_mul, map_inv, hg, inv_mul_cancel]
    · intro a _ b _ hab
      exact mul_left_cancel hab
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨g₀ * g, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hg, mul_one]
  have hsum : ∑ h' : (ZMod F.M)ˣ, (Finset.univ.filter fun g : F.G => F.ρ g = h').card =
      Fintype.card F.G := by
    rw [← Finset.card_biUnion]
    · congr 1; ext g; simp
    · intro a _ b _ hab
      exact Finset.disjoint_filter.mpr fun g _ h1 h2 => hab (h1.symm.trans h2)
  have hnat : (Finset.univ.filter fun g : F.G => F.ρ g = h).card * (F.M - 1) = Fintype.card F.G := by
    rw [← htot, ← hsum, Finset.sum_congr rfl fun h' _ => (hker h').trans (hker h).symm,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  exact_mod_cast hnat

/-- Character reconstruction for any profile `b` factoring through `ρ`. -/
lemma charCoeff_reconstruct (F : CyclotomicFieldData) {b : F.G → ℝ → ℂ}
    (hfac : ∀ g₁ g₂, F.ρ g₁ = F.ρ g₂ → b g₁ = b g₂) (g : F.G) (u : ℝ) :
    ∑ χ : DirichletCharacter ℂ F.M, charProfile F χ (charCoeff F χ b) g u = b g u := by
  unfold charProfile charCoeff
  simp_rw [mul_left_comm (star _) (((Fintype.card F.G : ℝ) : ℂ)⁻¹), ← Finset.mul_sum]
  have hswap : ∑ χ : DirichletCharacter ℂ F.M,
      star (χ (F.ρ g)) * ∑ g' : F.G, χ (F.ρ g') * b g' u =
      ∑ g' : F.G, (∑ χ : DirichletCharacter ℂ F.M, star (χ (F.ρ g)) * χ (F.ρ g')) * b g' u := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hswap]
  have horth : ∀ g' : F.G,
      ∑ χ : DirichletCharacter ℂ F.M, star (χ (F.ρ g)) * χ (F.ρ g') =
        if F.ρ g = F.ρ g' then ((F.M - 1 : ℕ) : ℂ) else 0 := by
    intro g'
    have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (n := F.M)
      (a := (F.ρ g : ZMod F.M)) (F.ρ g).isUnit (F.ρ g' : ZMod F.M)
    rw [Nat.totient_prime F.M_prime] at h
    have hcongr : ∑ χ : DirichletCharacter ℂ F.M, star (χ (F.ρ g)) * χ (F.ρ g') =
        ∑ χ : DirichletCharacter ℂ F.M, χ ((F.ρ g : ZMod F.M)⁻¹) * χ (F.ρ g' : ZMod F.M) := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [dirichletChar_star_unit χ (F.ρ g)]
      congr 2
      have hmul : ((F.ρ g : (ZMod F.M)ˣ) : ZMod F.M) * (((F.ρ g)⁻¹ : (ZMod F.M)ˣ) : ZMod F.M) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hmul2 : ((F.ρ g : (ZMod F.M)ˣ) : ZMod F.M) * ((F.ρ g : ZMod F.M)⁻¹) = 1 := by
        have : Fact (Nat.Prime F.M) := ⟨F.M_prime⟩
        exact mul_inv_cancel₀ (F.ρ g).isUnit.ne_zero
      have : Fact (Nat.Prime F.M) := ⟨F.M_prime⟩
      exact mul_left_cancel₀ (F.ρ g).isUnit.ne_zero (hmul.trans hmul2.symm)
    rw [hcongr, h]
    by_cases heq : F.ρ g = F.ρ g'
    · simp [heq]
    · have hne : (F.ρ g : ZMod F.M) ≠ (F.ρ g' : ZMod F.M) := fun hval => heq (Units.ext hval)
      simp [heq, hne]
  simp_rw [horth, ite_mul, zero_mul, ← Finset.sum_filter]
  have hconst : ∑ g' ∈ Finset.univ.filter (fun g' : F.G => F.ρ g = F.ρ g'),
      ((F.M - 1 : ℕ) : ℂ) * b g' u =
      ((Finset.univ.filter fun g' : F.G => F.ρ g' = F.ρ g).card : ℂ) *
        ((F.M - 1 : ℕ) : ℂ) * b g u := by
    have hfilt : Finset.univ.filter (fun g' : F.G => F.ρ g = F.ρ g') =
        Finset.univ.filter (fun g' : F.G => F.ρ g' = F.ρ g) := by
      ext g'; simp [eq_comm]
    rw [hfilt, Finset.sum_congr rfl fun g' hg' => by
      have hg'' : F.ρ g' = F.ρ g := (Finset.mem_filter.mp hg').2
      rw [hfac g' g hg''], Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [hconst, F.card_fiber (F.ρ g)]
  have he_ne : (Fintype.card F.G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr F.card_G_pos.ne'
  push_cast
  field_simp [he_ne]

/-- Orthogonality of distinct characters under `W_inner` (`spectral-main.tex` L14733). -/
lemma W_inner_charProfile_ne (F : CyclotomicFieldData)
    {χ₁ χ₂ : DirichletCharacter ℂ F.M} (hne : χ₁ ≠ χ₂) (f₁ f₂ : ℝ → ℂ) :
    W_inner F (charProfile F χ₁ f₁) (charProfile F χ₂ f₂) = 0 := by
  have hex : ∃ h : (ZMod F.M)ˣ, χ₁ h ≠ χ₂ h := by
    by_contra hall
    push Not at hall
    apply hne
    ext x
    exact hall x
  obtain ⟨h, hh⟩ := hex
  obtain ⟨k, rfl⟩ := F.ρ_surjective h
  have htrans := W_inner_right_translate F k (charProfile F χ₁ f₁) (charProfile F χ₂ f₂)
  have h1 : (fun g => charProfile F χ₁ f₁ (g * k)) =
      fun g u => star (χ₁ (F.ρ k)) * charProfile F χ₁ f₁ g u := by
    ext g u; simp [charProfile, map_mul, star_mul']; ring
  have h2 : (fun g => charProfile F χ₂ f₂ (g * k)) =
      fun g u => star (χ₂ (F.ρ k)) * charProfile F χ₂ f₂ g u := by
    ext g u; simp [charProfile, map_mul, star_mul']; ring
  rw [h1, h2, W_inner_smul_left, W_inner_smul_right, star_star, ← mul_assoc] at htrans
  have hfac_ne : star (χ₁ (F.ρ k)) * χ₂ (F.ρ k) ≠ 1 := by
    intro heq
    apply hh
    have hmul : χ₁ (F.ρ k) * star (χ₁ (F.ρ k)) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        DirichletCharacter.unit_norm_eq_one]; norm_num
    calc χ₁ (F.ρ k) = χ₁ (F.ρ k) * (star (χ₁ (F.ρ k)) * χ₂ (F.ρ k)) := by rw [heq, mul_one]
      _ = (χ₁ (F.ρ k) * star (χ₁ (F.ρ k))) * χ₂ (F.ρ k) := by ring
      _ = χ₂ (F.ρ k) := by rw [hmul, one_mul]
  have hsub : (star (χ₁ (F.ρ k)) * χ₂ (F.ρ k) - 1) *
      W_inner F (charProfile F χ₁ f₁) (charProfile F χ₂ f₂) = 0 := by
    linear_combination htrans
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hfac_ne)

/-- Fiber-averaging + character-orthogonality decomposition (`spectral-main.tex` L14726–14736):
whenever `b₁` factors through `ρ`, `W_inner F b₁ b₂` equals the sum over `χ` of
`W_inner F (charProfile F χ (charCoeff F χ b₁)) (charProfile F χ (charCoeff F χ b₂))`. -/
theorem W_inner_eq_sum_chars (F : CyclotomicFieldData) {b₁ b₂ : F.G → ℝ → ℂ}
    (hb₁ : IsSlotStepProfile b₁) (hb₂ : IsSlotStepProfile b₂)
    (hfac : ∀ g₁ g₂, F.ρ g₁ = F.ρ g₂ → b₁ g₁ = b₁ g₂) :
    W_inner F b₁ b₂ = ∑ χ : DirichletCharacter ℂ F.M,
      W_inner F (charProfile F χ (charCoeff F χ b₁)) (charProfile F χ (charCoeff F χ b₂)) := by
  -- Define fiber average of b₂
  let b₂_avg : F.G → ℝ → ℂ := fun g u =>
    ∑ χ : DirichletCharacter ℂ F.M, charProfile F χ (charCoeff F χ b₂) g u
  have hb₂_avg_eq : ∀ g u, b₂_avg g u =
      ((Finset.univ.filter fun k : F.G => F.ρ k = 1).card : ℂ)⁻¹ *
        ∑ k ∈ Finset.univ.filter (fun k : F.G => F.ρ k = 1), b₂ (g * k) u := by
    intro g u
    dsimp only [b₂_avg, charProfile, charCoeff]
    simp_rw [mul_left_comm (star _) (((Fintype.card F.G : ℝ) : ℂ)⁻¹), ← Finset.mul_sum]
    have hswap : ∑ χ : DirichletCharacter ℂ F.M,
        star (χ (F.ρ g)) * ∑ g' : F.G, χ (F.ρ g') * b₂ g' u =
        ∑ g' : F.G, (∑ χ : DirichletCharacter ℂ F.M, star (χ (F.ρ g)) * χ (F.ρ g')) * b₂ g' u := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hswap]
    have horth : ∀ g' : F.G,
        ∑ χ : DirichletCharacter ℂ F.M, star (χ (F.ρ g)) * χ (F.ρ g') =
          if F.ρ g = F.ρ g' then ((F.M - 1 : ℕ) : ℂ) else 0 := by
      intro g'
      have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (n := F.M)
        (a := (F.ρ g : ZMod F.M)) (F.ρ g).isUnit (F.ρ g' : ZMod F.M)
      rw [Nat.totient_prime F.M_prime] at h
      have hcongr : ∑ χ : DirichletCharacter ℂ F.M, star (χ (F.ρ g)) * χ (F.ρ g') =
          ∑ χ : DirichletCharacter ℂ F.M, χ ((F.ρ g : ZMod F.M)⁻¹) * χ (F.ρ g' : ZMod F.M) := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [dirichletChar_star_unit χ (F.ρ g)]
        congr 2
        have hmul : ((F.ρ g : (ZMod F.M)ˣ) : ZMod F.M) * (((F.ρ g)⁻¹ : (ZMod F.M)ˣ) : ZMod F.M) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        have : Fact (Nat.Prime F.M) := ⟨F.M_prime⟩
        have hmul2 : ((F.ρ g : (ZMod F.M)ˣ) : ZMod F.M) * ((F.ρ g : ZMod F.M)⁻¹) = 1 :=
          mul_inv_cancel₀ (F.ρ g).isUnit.ne_zero
        exact mul_left_cancel₀ (F.ρ g).isUnit.ne_zero (hmul.trans hmul2.symm)
      rw [hcongr, h]
      by_cases heq : F.ρ g = F.ρ g'
      · simp [heq]
      · have hne : (F.ρ g : ZMod F.M) ≠ (F.ρ g' : ZMod F.M) := fun hval => heq (Units.ext hval)
        simp [heq, hne]
    simp_rw [horth, ite_mul, zero_mul, ← Finset.sum_filter, ← Finset.mul_sum]
    have hbij : ∑ g' ∈ Finset.univ.filter (fun g' : F.G => F.ρ g = F.ρ g'), b₂ g' u =
        ∑ k ∈ Finset.univ.filter (fun k : F.G => F.ρ k = 1), b₂ (g * k) u := by
      refine Finset.sum_bij (fun g' _ => g⁻¹ * g') ?_ ?_ ?_ ?_
      · intro g' hg'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg' ⊢
        rw [map_mul, map_inv, ← hg', inv_mul_cancel]
      · intro a _ b _ hab; exact mul_left_cancel hab
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨g * k, by simp [hk], by simp⟩
      · intro g' _; simp
    rw [hbij, ← mul_assoc]
    congr 1
    have hcard := F.card_fiber 1
    have he_ne : (Fintype.card F.G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr F.card_G_pos.ne'
    have hker_ne : ((Finset.univ.filter fun k : F.G => F.ρ k = 1).card : ℂ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hcard
      exact he_ne hcard.symm
    push_cast
    rw [← hcard]
    field_simp [hker_ne, show ((F.M - 1 : ℕ) : ℂ) ≠ 0 by
      exact Nat.cast_ne_zero.mpr (by have := F.M_ge_three; omega)]
  -- Step 1: W_inner F b₁ b₂_avg = W_inner F b₁ b₂ by right translation by ker ρ
  have havg_eq : W_inner F b₁ b₂_avg = W_inner F b₁ b₂ := by
    let kerFin : Finset F.G := Finset.univ.filter fun k : F.G => F.ρ k = 1
    have hker_ne : (kerFin.card : ℂ) ≠ 0 := by
      have h1 : (1 : F.G) ∈ kerFin := by simp [kerFin]
      exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, h1⟩).ne'
    have heq2 : b₂_avg = fun g u => ((kerFin.card : ℂ)⁻¹) * ∑ k ∈ kerFin, b₂ (g * k) u := by
      ext g u; exact hb₂_avg_eq g u
    rw [heq2, W_inner_smul_right,
      W_inner_finset_sum_right F kerFin hb₁ (fun k _ g => hb₂ (g * k))]
    have hterm : ∀ k ∈ kerFin, W_inner F b₁ (fun g => b₂ (g * k)) = W_inner F b₁ b₂ := by
      intro k hk
      have hk1 : F.ρ k = 1 := (Finset.mem_filter.mp hk).2
      have hb1_k : (fun g => b₁ (g * k)) = b₁ := by
        ext g u
        exact congrFun (hfac (g * k) g (by simp [hk1])) u
      rw [← W_inner_right_translate F k b₁ b₂, hb1_k]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    simp only [Complex.star_def, map_inv₀, map_natCast]
    field_simp [hker_ne]
  -- Step 2: Expand both b₁ and b₂_avg into characters and apply orthogonality
  have hb1_exp : b₁ = fun g u =>
      ∑ χ : DirichletCharacter ℂ F.M, charProfile F χ (charCoeff F χ b₁) g u := by
    ext g u; exact (charCoeff_reconstruct F hfac g u).symm
  rw [← havg_eq]
  nth_rewrite 1 [hb1_exp]
  rw [W_inner_finset_sum_left F Finset.univ
    (fun χ _ => (hb₁.charCoeff F χ).charProfile F χ)
    (fun g => IsStepProfile.finset_sum Finset.univ fun χ _ =>
      ((hb₂.charCoeff F χ).charProfile F χ) g)]
  refine Finset.sum_congr rfl fun χ₁ _ => ?_
  rw [W_inner_finset_sum_right F Finset.univ
    ((hb₁.charCoeff F χ₁).charProfile F χ₁)
    (fun χ _ => (hb₂.charCoeff F χ).charProfile F χ)]
  rw [Finset.sum_eq_single χ₁]
  · intro χ₂ _ hne
    exact W_inner_charProfile_ne F hne.symm _ _
  · intro h; exact absurd (Finset.mem_univ χ₁) h

/-- Primitive character value `χ*(n)` for `χ : DirichletCharacter ℂ F.M` (`F.M` prime):
`1` if `χ = 1`, else `χ n`. -/
def primCharVal (F : CyclotomicFieldData) (χ : DirichletCharacter ℂ F.M) (n : ℕ) : ℂ :=
  if χ = 1 then 1 else χ n

/-- Exact archimedean evaluation on a character profile (`spectral-main.tex` L14944–14981). -/
lemma A_Gamma_inner_charProfile (F : CyclotomicFieldData) (χ : DirichletCharacter ℂ F.M)
    (f₁ f₂ : ℝ → ℂ) :
    A_Gamma_inner F (charProfile F χ f₁) (charProfile F χ f₂) / (Fintype.card F.G : ℂ) =
      (1 / 2 : ℂ) * archSameInner f₁ f₂ -
      (χ (-1 : (ZMod F.M)ˣ) / 2) * archSumInner f₁ f₂ := by
  have he_ne : (Fintype.card F.G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr F.card_G_pos.ne'
  unfold A_Gamma_inner
  have h1 : ∀ g : F.G, archSameInner (charProfile F χ f₁ g) (charProfile F χ f₂ g) =
      archSameInner f₁ f₂ := by
    intro g
    unfold charProfile
    rw [archSameInner_smul_left, archSameInner_smul_right, star_star, ← mul_assoc]
    have hmul : star (χ (F.ρ g)) * χ (F.ρ g) = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        DirichletCharacter.unit_norm_eq_one]; norm_num
    rw [hmul, one_mul]
  have h2 : ∀ (ι : F.ConjIdx) (g : F.G),
      archSumInner (charProfile F χ f₁ g) (charProfile F χ f₂ (F.conj ι * g)) =
      χ (-1 : (ZMod F.M)ˣ) * archSumInner f₁ f₂ := by
    intro ι g
    unfold charProfile
    rw [archSumInner_smul_left, archSumInner_smul_right, star_star, ← mul_assoc,
      map_mul, F.ρ_conj ι, Units.val_mul, map_mul]
    have hmul : star (χ (F.ρ g)) * χ (F.ρ g) = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        DirichletCharacter.unit_norm_eq_one]; norm_num
    calc star (χ (F.ρ g)) * (χ (-1 : (ZMod F.M)ˣ) * χ (F.ρ g)) * archSumInner f₁ f₂
        = χ (-1 : (ZMod F.M)ˣ) * (star (χ (F.ρ g)) * χ (F.ρ g)) * archSumInner f₁ f₂ := by ring
      _ = χ (-1 : (ZMod F.M)ˣ) * archSumInner f₁ f₂ := by rw [hmul, mul_one]
  simp_rw [h1, h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul,
    ← ofReal_sum, F.conjWeight_sum, ofReal_one, one_mul]
  field_simp [he_ne]

/-- Finite-place contact + discriminant identity on a character (`spectral-main.tex` `eq:E3finite`
L14796–14855). -/
theorem finite_contact_identity (F : CyclotomicFieldData) (χ : DirichletCharacter ℂ F.M)
    {f₁ f₂ : ℝ → ℂ} (hf₁ : IsStepProfile f₁) (hf₂ : IsStepProfile f₂) :
    ((D_E F / 2 : ℝ) : ℂ) *
      (∑ g : F.G, K_corr (charProfile F χ f₁ g) (charProfile F χ f₂ g) 1) / (Fintype.card F.G : ℂ) -
    C_slot_inner F (charProfile F χ f₁) (charProfile F χ f₂) / (Fintype.card F.G : ℂ) =
      ((if χ = 1 then (0 : ℝ) else Real.log F.M / 2 : ℝ) : ℂ) * K_corr f₁ f₂ 1 -
      ∑' p : ℕ, if p.Prime then
        ((Real.log p : ℝ) : ℂ) * ∑' j : ℕ, (1 / 2 : ℂ) *
          (primCharVal F χ (p ^ (j + 1)) * K_corr f₁ f₂ ((p : ℝ) ^ (j + 1)) +
           star (primCharVal F χ (p ^ (j + 1)) * K_corr f₂ f₁ ((p : ℝ) ^ (j + 1))))
      else 0 := by
  have he_ne : (Fintype.card F.G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr F.card_G_pos.ne'
  have hunit : ∀ g : F.G, star (χ (F.ρ g)) * χ (F.ρ g) = 1 := fun g => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      DirichletCharacter.unit_norm_eq_one]; norm_num
  have hK1_sum : ∑ g : F.G, K_corr (charProfile F χ f₁ g) (charProfile F χ f₂ g) 1 =
      (Fintype.card F.G : ℂ) * K_corr f₁ f₂ 1 := by
    have hterm : ∀ g : F.G, K_corr (charProfile F χ f₁ g) (charProfile F χ f₂ g) 1 =
        K_corr f₁ f₂ 1 := fun g => by
      unfold charProfile
      rw [K_corr_smul_left, K_corr_smul_right, star_star, ← mul_assoc, hunit g, one_mul]
    simp [hterm]
  have hK_shift : ∀ (τ g : F.G) (g₁ g₂ : ℝ → ℂ) (y : ℝ),
      K_corr (charProfile F χ g₁ g) (charProfile F χ g₂ (τ * g)) y =
      χ (F.ρ τ) * K_corr g₁ g₂ y := fun τ g g₁ g₂ y => by
    unfold charProfile
    rw [K_corr_smul_left, K_corr_smul_right, star_star, ← mul_assoc, map_mul, Units.val_mul, map_mul]
    calc star (χ (F.ρ g)) * (χ (F.ρ τ) * χ (F.ρ g)) * K_corr g₁ g₂ y
        = χ (F.ρ τ) * (star (χ (F.ρ g)) * χ (F.ρ g)) * K_corr g₁ g₂ y := by ring
      _ = χ (F.ρ τ) * K_corr g₁ g₂ y := by rw [hunit g, mul_one]
  -- Evaluate inertia average of χ (ρ (frob^(j+1) * σ)) for prime p
  have havg_frob : ∀ (p : ℕ), p.Prime → ∀ (v : F.PlaceIdx p) (j : ℕ),
      ((Fintype.card (F.place p v).inertia : ℝ) : ℂ)⁻¹ *
        ∑ σ : (F.place p v).inertia, χ (F.ρ ((F.place p v).frob ^ (j + 1) * σ.1)) =
      primCharVal F χ (p ^ (j + 1)) := by
    intro p hp v j
    have hI_pos : 0 < Fintype.card (F.place p v).inertia :=
      Fintype.card_pos_iff.mpr ⟨⟨1, (F.place p v).inertia.one_mem⟩⟩
    have hI_ne : (Fintype.card (F.place p v).inertia : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hI_pos.ne'
    by_cases hpM : p = F.M
    · subst hpM
      have hbij := F.ρ_inertia_bij_at_M v
      have hcard_eq : Fintype.card (F.place F.M v).inertia = Fintype.card (ZMod F.M)ˣ :=
        Fintype.card_of_bijective hbij
      have hsum_eq : ∑ σ : (F.place F.M v).inertia, χ (F.ρ ((F.place F.M v).frob ^ (j + 1) * σ.1)) =
          χ (F.ρ ((F.place F.M v).frob ^ (j + 1))) * ∑ h : (ZMod F.M)ˣ, χ h := by
        simp_rw [map_mul, Units.val_mul, map_mul, ← Finset.mul_sum]
        congr 1
        exact Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)
      rw [hsum_eq]
      by_cases hχ1 : χ = 1
      · subst hχ1
        have h1 : ∀ h : (ZMod F.M)ˣ, (1 : DirichletCharacter ℂ F.M) h = 1 := fun h =>
          MulChar.one_apply h.isUnit
        simp only [primCharVal, ↓reduceIte, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one, ← hcard_eq, one_mul]
        push_cast
        exact inv_mul_cancel₀ hI_ne
      · simp only [primCharVal, hχ1, ↓reduceIte]
        have hsum0 : ∑ h : (ZMod F.M)ˣ, χ h = 0 := by
          have hall := χ.sum_eq_zero_of_ne_one hχ1
          rw [← hall]
          symm
          calc ∑ a : ZMod F.M, χ a
              = ∑ a ∈ Finset.univ.filter (fun a : ZMod F.M => IsUnit a), χ a := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun a _ => ?_
                split_ifs with ha
                · rfl
                · exact MulChar.map_nonunit _ ha
            _ = ∑ h : (ZMod F.M)ˣ, χ h := by
                refine Finset.sum_bij (fun a ha => (Finset.mem_filter.mp ha).2.unit) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro a₁ ha₁ a₂ ha₂ h
                  have := congrArg Units.val h
                  simpa using this
                · intro h _
                  exact ⟨(h : ZMod F.M), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.isUnit⟩,
                    Units.ext rfl⟩
                · intro a ha; simp
        have hM_nonunit : ¬ IsUnit ((F.M ^ (j + 1) : ℕ) : ZMod F.M) := by
          have : Fact (Nat.Prime F.M) := ⟨F.M_prime⟩
          rw [Nat.cast_pow, ZMod.natCast_self, zero_pow (Nat.succ_ne_zero j)]
          exact not_isUnit_zero
        rw [hsum0, mul_zero, mul_zero, MulChar.map_nonunit _ hM_nonunit]
    · have hterm : ∀ σ : (F.place p v).inertia,
          χ (F.ρ ((F.place p v).frob ^ (j + 1) * σ.1)) = χ ((p ^ (j + 1) : ℕ) : ZMod F.M) := by
        intro σ
        rw [map_mul, F.inertia_le_ker_of_ne p hp hpM v σ.1 σ.2, mul_one, map_pow,
          Units.val_pow_eq_pow_val, F.ρ_frob_of_ne p hp hpM v, Nat.cast_pow]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      push_cast
      rw [inv_mul_cancel₀ hI_ne, one_mul]
      unfold primCharVal
      split_ifs with hχ1
      · subst hχ1
        have hcop : Nat.Coprime (p ^ (j + 1)) F.M :=
          (hp.coprime_iff_not_dvd.mpr fun hd =>
            hpM ((Nat.prime_dvd_prime_iff_eq hp F.M_prime).mp hd)).pow_left _
        have hu : IsUnit (((p ^ (j + 1) : ℕ) : ZMod F.M)) :=
          (ZMod.isUnit_iff_coprime (p ^ (j + 1)) F.M).mpr hcop
        rw [← Nat.cast_pow, MulChar.one_apply hu]
      · rw [Nat.cast_pow]
  -- Evaluate local equal-frequency contribution to (D_E/2 - C_eq)/e at each prime p
  have heq_prime : ∀ p : ℕ, p.Prime →
      (if p ∈ F.ramifiedPrimes then
        ((1 / 2 : ℂ) * ∑ v : F.PlaceIdx p, (F.placeWeight p v : ℂ) *
          ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) * (1 - χ (F.ρ σ))) else 0) =
      if p = F.M then ((if χ = 1 then (0 : ℝ) else Real.log F.M / 2 : ℝ) : ℂ) else 0 := by
    intro p hp
    by_cases hpM : p = F.M
    · subst hpM
      have hM_ram : F.M ∈ F.ramifiedPrimes := by
        by_contra hnot
        have hne_v : Nonempty (F.PlaceIdx F.M) := by
          by_contra hemp
          have : IsEmpty (F.PlaceIdx F.M) := not_nonempty_iff.mp hemp
          have h1 := F.placeWeight_sum F.M F.M_prime
          simp at h1
        obtain ⟨v⟩ := hne_v
        have hbot := F.unramified_outside F.M hnot v
        have hcard : Nat.card (F.place F.M v).inertia = Nat.card (ZMod F.M)ˣ :=
          Nat.card_congr (Equiv.ofBijective _ (F.ρ_inertia_bij_at_M v))
        rw [hbot, Subgroup.card_bot, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime F.M_prime] at hcard
        have := F.M_ge_three
        omega
      simp only [hM_ram, ↓reduceIte]
      have hloc : ∀ v : F.PlaceIdx F.M,
          ∑ σ : F.G, ((F.place F.M v).contactWeight σ : ℂ) * (1 - χ (F.ρ σ)) =
          if χ = 1 then 0 else (Real.log F.M : ℂ) := by
        intro v
        have hsum_I : ∑ σ : F.G, ((F.place F.M v).contactWeight σ : ℂ) * (1 - χ (F.ρ σ)) =
            ∑ σ : (F.place F.M v).inertia,
              ((Real.log F.M / (F.M - 1 : ℝ) : ℝ) : ℂ) * (1 - χ (F.ρ σ.1)) := by
          have h1 : ∑ σ : (F.place F.M v).inertia,
              ((Real.log F.M / (F.M - 1 : ℝ) : ℝ) : ℂ) * (1 - χ (F.ρ σ.1)) =
              ∑ σ ∈ Finset.univ.filter (fun σ : F.G => σ ∈ (F.place F.M v).inertia),
                ((Real.log F.M / (F.M - 1 : ℝ) : ℝ) : ℂ) * (1 - χ (F.ρ σ)) :=
            (Finset.sum_subtype (Finset.univ.filter fun σ : F.G => σ ∈ (F.place F.M v).inertia)
              (fun _ => by simp) (fun σ : F.G =>
                ((Real.log F.M / (F.M - 1 : ℝ) : ℝ) : ℂ) * (1 - χ (F.ρ σ)))).symm
          rw [h1, Finset.sum_filter]
          refine Finset.sum_congr rfl fun σ _ => ?_
          split_ifs with hσ
          · by_cases h1 : σ = 1
            · subst h1; simp
            · rw [F.contactWeight_at_M v σ hσ h1]
          · rw [(F.place F.M v).contactWeight_outside σ (Or.inl hσ)]; simp
        rw [hsum_I, ← Finset.mul_sum]
        have hbij_sum : ∑ σ : (F.place F.M v).inertia, (1 - χ (F.ρ σ.1)) =
            ∑ h : (ZMod F.M)ˣ, (1 - χ h) :=
          Fintype.sum_bijective _ (F.ρ_inertia_bij_at_M v) _ _ (fun _ => rfl)
        rw [hbij_sum]
        by_cases hχ1 : χ = 1
        · subst hχ1
          have h1 : ∀ h : (ZMod F.M)ˣ, (1 : DirichletCharacter ℂ F.M) h = 1 := fun h =>
            MulChar.one_apply h.isUnit
          simp [h1]
        · simp only [hχ1, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            ZMod.card_units_eq_totient, Nat.totient_prime F.M_prime, nsmul_eq_mul, mul_one]
          have hsum0 : ∑ h : (ZMod F.M)ˣ, χ h = 0 := by
            have hall := χ.sum_eq_zero_of_ne_one hχ1
            rw [← hall]
            symm
            calc ∑ a : ZMod F.M, χ a
                = ∑ a ∈ Finset.univ.filter (fun a : ZMod F.M => IsUnit a), χ a := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  split_ifs with ha
                  · rfl
                  · exact MulChar.map_nonunit _ ha
              _ = ∑ h : (ZMod F.M)ˣ, χ h := by
                  refine Finset.sum_bij (fun a ha => (Finset.mem_filter.mp ha).2.unit) ?_ ?_ ?_ ?_
                  · intro _ _; exact Finset.mem_univ _
                  · intro a₁ ha₁ a₂ ha₂ h; simpa using congrArg Units.val h
                  · intro h _; exact ⟨(h : ZMod F.M), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.isUnit⟩, Units.ext rfl⟩
                  · intro a ha; simp
          rw [hsum0, sub_zero, ofReal_div]
          have hM1 : (F.M : ℂ) - 1 ≠ 0 := by
            have h3 : (3 : ℝ) ≤ F.M := by exact_mod_cast F.M_ge_three
            exact_mod_cast (show (F.M : ℝ) - 1 ≠ 0 by linarith)
          have hcast : ((F.M - 1 : ℕ) : ℂ) = (F.M : ℂ) - 1 := by
            rw [Nat.cast_sub (by have := F.M_ge_three; omega), Nat.cast_one]
          rw [hcast, ofReal_sub, ofReal_natCast, ofReal_one, div_mul_cancel₀ _ hM1]
      simp_rw [hloc, ← Finset.sum_mul, ← ofReal_sum, F.placeWeight_sum F.M F.M_prime,
        ofReal_one, one_mul]
      split_ifs <;> simp [div_eq_mul_inv, mul_comm]
    · simp only [hpM, ↓reduceIte]
      split_ifs with hram
      · suffices ∀ v : F.PlaceIdx p,
            ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) * (1 - χ (F.ρ σ)) = 0 by
          simp [this]
        intro v
        refine Finset.sum_eq_zero fun σ _ => ?_
        by_cases hσ : σ ∈ (F.place p v).inertia
        · rw [F.inertia_le_ker_of_ne p hp hpM v σ hσ, Units.val_one, map_one, sub_self, mul_zero]
        · rw [(F.place p v).contactWeight_outside σ (Or.inl hσ)]; simp
      · rfl
  -- Combine distinct-frequency and equal-frequency parts
  have hC_split : C_slot_inner F (charProfile F χ f₁) (charProfile F χ f₂) / (Fintype.card F.G : ℂ) =
      (∑' p : ℕ, if p.Prime then
        ((Real.log p : ℝ) : ℂ) * ∑' j : ℕ, (1 / 2 : ℂ) *
          (primCharVal F χ (p ^ (j + 1)) * K_corr f₁ f₂ ((p : ℝ) ^ (j + 1)) +
           star (primCharVal F χ (p ^ (j + 1)) * K_corr f₂ f₁ ((p : ℝ) ^ (j + 1))))
      else 0) +
      (∑ p ∈ F.ramifiedPrimes, if p.Prime then
        ((1 / 2 : ℂ) * ∑ v : F.PlaceIdx p, (F.placeWeight p v : ℂ) *
          ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) * χ (F.ρ σ)) * K_corr f₁ f₂ 1
      else 0) := by
    unfold C_slot_inner
    rw [div_eq_inv_mul, ← tsum_mul_left]
    have hterm : ∀ p : ℕ, (Fintype.card F.G : ℂ)⁻¹ *
        (if p.Prime then ∑ v : F.PlaceIdx p, (F.placeWeight p v : ℂ) *
          C_local_inner F p v (charProfile F χ f₁) (charProfile F χ f₂) else 0) =
        (if p.Prime then ((Real.log p : ℝ) : ℂ) * ∑' j : ℕ, (1 / 2 : ℂ) *
          (primCharVal F χ (p ^ (j + 1)) * K_corr f₁ f₂ ((p : ℝ) ^ (j + 1)) +
           star (primCharVal F χ (p ^ (j + 1)) * K_corr f₂ f₁ ((p : ℝ) ^ (j + 1)))) else 0) +
        (if p.Prime then ((1 / 2 : ℂ) * ∑ v : F.PlaceIdx p, (F.placeWeight p v : ℂ) *
          ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) * χ (F.ρ σ)) * K_corr f₁ f₂ 1 else 0) := by
      intro p
      split_ifs with hp
      · have hloc : ∀ v : F.PlaceIdx p,
            (Fintype.card F.G : ℂ)⁻¹ * C_local_inner F p v (charProfile F χ f₁) (charProfile F χ f₂) =
            ((Real.log p : ℝ) : ℂ) * ∑' j : ℕ, (1 / 2 : ℂ) *
              (primCharVal F χ (p ^ (j + 1)) * K_corr f₁ f₂ ((p : ℝ) ^ (j + 1)) +
               star (primCharVal F χ (p ^ (j + 1)) * K_corr f₂ f₁ ((p : ℝ) ^ (j + 1)))) +
            ((1 / 2 : ℂ) * ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) * χ (F.ρ σ)) * K_corr f₁ f₂ 1 := by
          intro v
          unfold C_local_inner
          have h1 : ∀ j : ℕ, ∑ g : F.G, ∑ σ : (F.place p v).inertia,
              (1 / 2 : ℂ) * (K_corr (charProfile F χ f₁ g)
                  (charProfile F χ f₂ ((F.place p v).frob ^ (j + 1) * σ.1 * g)) ((p : ℝ) ^ (j + 1)) +
                star (K_corr (charProfile F χ f₂ g)
                  (charProfile F χ f₁ ((F.place p v).frob ^ (j + 1) * σ.1 * g)) ((p : ℝ) ^ (j + 1)))) =
              (Fintype.card F.G : ℂ) * (Fintype.card (F.place p v).inertia : ℂ) *
                ((1 / 2 : ℂ) *
                  (primCharVal F χ (p ^ (j + 1)) * K_corr f₁ f₂ ((p : ℝ) ^ (j + 1)) +
                   star (primCharVal F χ (p ^ (j + 1)) * K_corr f₂ f₁ ((p : ℝ) ^ (j + 1))))) := by
            intro j
            have hI_pos : 0 < Fintype.card (F.place p v).inertia :=
              Fintype.card_pos_iff.mpr ⟨⟨1, (F.place p v).inertia.one_mem⟩⟩
            have hI_ne : (Fintype.card (F.place p v).inertia : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hI_pos.ne'
            have hsumσ : ∑ σ : (F.place p v).inertia,
                χ (F.ρ ((F.place p v).frob ^ (j + 1) * σ.1)) =
                (Fintype.card (F.place p v).inertia : ℂ) * primCharVal F χ (p ^ (j + 1)) := by
              rw [← havg_frob p hp v j]
              push_cast
              field_simp [hI_ne]
            have hsumσ_star : ∑ σ : (F.place p v).inertia,
                star (χ (F.ρ ((F.place p v).frob ^ (j + 1) * σ.1))) =
                (Fintype.card (F.place p v).inertia : ℂ) * star (primCharVal F χ (p ^ (j + 1))) := by
              rw [← star_sum, hsumσ, star_mul', Complex.star_def, map_natCast, mul_comm]
            have hinner : ∀ g : F.G, ∑ σ : (F.place p v).inertia,
                (1 / 2 : ℂ) * (K_corr (charProfile F χ f₁ g)
                    (charProfile F χ f₂ ((F.place p v).frob ^ (j + 1) * σ.1 * g)) ((p : ℝ) ^ (j + 1)) +
                  star (K_corr (charProfile F χ f₂ g)
                    (charProfile F χ f₁ ((F.place p v).frob ^ (j + 1) * σ.1 * g)) ((p : ℝ) ^ (j + 1)))) =
                (Fintype.card (F.place p v).inertia : ℂ) *
                  ((1 / 2 : ℂ) *
                    (primCharVal F χ (p ^ (j + 1)) * K_corr f₁ f₂ ((p : ℝ) ^ (j + 1)) +
                     star (primCharVal F χ (p ^ (j + 1)) * K_corr f₂ f₁ ((p : ℝ) ^ (j + 1))))) := by
              intro g
              simp_rw [hK_shift, star_mul']
              rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
                hsumσ, hsumσ_star]
              ring
            simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
          have h2 : ∀ σ : F.G, ∑ g : F.G,
              K_corr (charProfile F χ f₁ g) (charProfile F χ f₂ (σ * g)) 1 =
              (Fintype.card F.G : ℂ) * χ (F.ρ σ) * K_corr f₁ f₂ 1 := by
            intro σ
            simp_rw [hK_shift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
          simp_rw [h1, h2, tsum_mul_left]
          have hI_pos : 0 < Fintype.card (F.place p v).inertia :=
            Fintype.card_pos_iff.mpr ⟨⟨1, (F.place p v).inertia.one_mem⟩⟩
          have hI_ne : (Fintype.card (F.place p v).inertia : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hI_pos.ne'
          rw [ofReal_div]
          push_cast
          have hsum_eq : ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) *
              ((Fintype.card F.G : ℂ) * χ (F.ρ σ) * K_corr f₁ f₂ 1) =
              (Fintype.card F.G : ℂ) *
                (∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) * χ (F.ρ σ)) * K_corr f₁ f₂ 1 := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun σ _ => by ring
          rw [hsum_eq]
          field_simp [he_ne, hI_ne]
        rw [Finset.mul_sum]
        simp_rw [mul_left_comm (Fintype.card F.G : ℂ)⁻¹, hloc, mul_add, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← ofReal_sum, F.placeWeight_sum p hp, ofReal_one, one_mul]
        congr 1
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => by ring
      · simp
    simp_rw [hterm]
    have hs1 : Summable (fun p : ℕ => if p.Prime then
        ((Real.log p : ℝ) : ℂ) * ∑' j : ℕ, (1 / 2 : ℂ) *
          (primCharVal F χ (p ^ (j + 1)) * K_corr f₁ f₂ ((p : ℝ) ^ (j + 1)) +
           star (primCharVal F χ (p ^ (j + 1)) * K_corr f₂ f₁ ((p : ℝ) ^ (j + 1))))
        else 0) := by
      obtain ⟨B₁, hB₁⟩ := hf₁.K_corr_pow_eventually_zero hf₂
      obtain ⟨B₂, hB₂⟩ := hf₂.K_corr_pow_eventually_zero hf₁
      refine summable_of_ne_finset_zero (s := Finset.range (max B₁ B₂ + 1)) fun p hp => ?_
      have hp' : max B₁ B₂ < p := by
        have : max B₁ B₂ + 1 ≤ p := by simpa using hp
        omega
      split_ifs with hpr
      · have hz : ∀ j : ℕ, (1 / 2 : ℂ) *
            (primCharVal F χ (p ^ (j + 1)) * K_corr f₁ f₂ ((p : ℝ) ^ (j + 1)) +
             star (primCharVal F χ (p ^ (j + 1)) * K_corr f₂ f₁ ((p : ℝ) ^ (j + 1)))) = 0 := by
          intro j
          have hpow : max B₁ B₂ < p ^ (j + 1) :=
            lt_of_lt_of_le hp' (Nat.le_self_pow (Nat.succ_ne_zero j) p)
          rw [hB₁ p j hpr.two_le (lt_of_le_of_lt (le_max_left _ _) hpow),
            hB₂ p j hpr.two_le (lt_of_le_of_lt (le_max_right _ _) hpow)]
          simp
        simp_rw [hz, tsum_zero, mul_zero]
      · rfl
    have hs2 : Summable (fun p : ℕ => if p.Prime then
        ((1 / 2 : ℂ) * ∑ v : F.PlaceIdx p, (F.placeWeight p v : ℂ) *
          ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) * χ (F.ρ σ)) * K_corr f₁ f₂ 1 else 0) := by
      refine summable_of_ne_finset_zero (s := F.ramifiedPrimes) fun p hp => ?_
      split_ifs
      · have hz : ∀ v : F.PlaceIdx p,
            ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) * χ (F.ρ σ) = 0 := fun v =>
          Finset.sum_eq_zero fun σ _ => by
            have h0 : (F.place p v).contactWeight σ = 0 := by
              refine (F.place p v).contactWeight_outside σ ?_
              by_cases h1 : σ = 1
              · exact Or.inr h1
              · left; rw [F.unramified_outside p hp v, Subgroup.mem_bot]; exact h1
            simp [h0]
        simp [hz]
      · rfl
    rw [hs1.tsum_add hs2]
    congr 1
    rw [tsum_eq_sum (s := F.ramifiedPrimes) fun p hp => by
      split_ifs
      · have hz : ∀ v : F.PlaceIdx p,
            ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) * χ (F.ρ σ) = 0 := fun v =>
          Finset.sum_eq_zero fun σ _ => by
            have h0 : (F.place p v).contactWeight σ = 0 := by
              refine (F.place p v).contactWeight_outside σ ?_
              by_cases h1 : σ = 1
              · exact Or.inr h1
              · left; rw [F.unramified_outside p hp v, Subgroup.mem_bot]; exact h1
            simp [h0]
        simp [hz]
      · rfl]
  rw [hK1_sum, show ((D_E F / 2 : ℝ) : ℂ) * ((Fintype.card F.G : ℂ) * K_corr f₁ f₂ 1) / (Fintype.card F.G : ℂ) =
      ((D_E F / 2 : ℝ) : ℂ) * K_corr f₁ f₂ 1 by field_simp [he_ne], hC_split]
  -- Combine D_E/2 * K_corr f₁ f₂ 1 with the equal-frequency sum over ramifiedPrimes
  have hdiff : ((D_E F / 2 : ℝ) : ℂ) * K_corr f₁ f₂ 1 -
      (∑ p ∈ F.ramifiedPrimes, if p.Prime then
        ((1 / 2 : ℂ) * ∑ v : F.PlaceIdx p, (F.placeWeight p v : ℂ) *
          ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) * χ (F.ρ σ)) * K_corr f₁ f₂ 1
      else 0) =
      ((if χ = 1 then (0 : ℝ) else Real.log F.M / 2 : ℝ) : ℂ) * K_corr f₁ f₂ 1 := by
    unfold D_E
    have hM_ram : F.M ∈ F.ramifiedPrimes := by
      by_contra hnot
      have hne_v : Nonempty (F.PlaceIdx F.M) := by
        by_contra hemp
        have : IsEmpty (F.PlaceIdx F.M) := not_nonempty_iff.mp hemp
        have h1 := F.placeWeight_sum F.M F.M_prime
        simp at h1
      obtain ⟨v⟩ := hne_v
      have hbot := F.unramified_outside F.M hnot v
      have hcard : Nat.card (F.place F.M v).inertia = Nat.card (ZMod F.M)ˣ :=
        Nat.card_congr (Equiv.ofBijective _ (F.ρ_inertia_bij_at_M v))
      rw [hbot, Subgroup.card_bot, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime F.M_prime] at hcard
      have := F.M_ge_three; omega
    have hD_cast : ((∑ p ∈ F.ramifiedPrimes, if p.Prime then
        ∑ v : F.PlaceIdx p, F.placeWeight p v * ∑ σ : F.G, (F.place p v).contactWeight σ else 0 : ℝ) / 2 : ℂ) *
        K_corr f₁ f₂ 1 -
        (∑ p ∈ F.ramifiedPrimes, if p.Prime then
          ((1 / 2 : ℂ) * ∑ v : F.PlaceIdx p, (F.placeWeight p v : ℂ) *
            ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) * χ (F.ρ σ)) * K_corr f₁ f₂ 1 else 0) =
        (∑ p ∈ F.ramifiedPrimes, if p.Prime then
          (1 / 2 : ℂ) * ∑ v : F.PlaceIdx p, (F.placeWeight p v : ℂ) *
            ∑ σ : F.G, ((F.place p v).contactWeight σ : ℂ) * (1 - χ (F.ρ σ)) else 0) *
        K_corr f₁ f₂ 1 := by
      rw [ofReal_sum, div_eq_mul_inv, mul_comm _ (2 : ℂ)⁻¹, ← one_div, Finset.mul_sum,
        Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      · simp only [ofReal_sum, ofReal_mul, ← sub_mul]
        congr 1
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun σ _ => by ring
      · simp
    rw [ofReal_div, ofReal_ofNat, hD_cast]
    congr 1
    rw [Finset.sum_eq_single F.M]
    · simp only [F.M_prime, ↓reduceIte]
      have h := heq_prime F.M F.M_prime
      simp only [hM_ram, ↓reduceIte] at h
      exact h
    · intro p hp hne
      split_ifs with hpr
      · have h := heq_prime p hpr
        simp only [hp, hne, ↓reduceIte] at h
        exact h
      · rfl
    · intro h; exact absurd hM_ram h
  linear_combination hdiff

/-! ## Section 3: Gauss Integral Formula for `Complex.digamma` & Exact Mellin Identity -/

@[fun_prop]
lemma continuous_mk_im (σ : ℝ) : Continuous (fun t : ℝ => (⟨σ, t⟩ : ℂ)) := by
  have heq : (fun t : ℝ => (⟨σ, t⟩ : ℂ)) = fun t : ℝ => (σ : ℂ) + (t : ℂ) * I := by
    ext t; apply Complex.ext <;> simp
  rw [heq]; fun_prop

/-- Complex `Gamma` restricted to `(0, ∞)` has derivative `(deriv Real.Gamma x : ℂ)`. -/
lemma Complex.digamma_ofReal_eq_deriv_log_Gamma {x : ℝ} (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ((deriv (Real.log ∘ Real.Gamma) x : ℝ) : ℂ) := by
  have hx_ne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := fun m h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hx_neR : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m h => by linarith
  have h1 : HasDerivAt (fun t : ℝ => Complex.Gamma (t : ℂ)) (deriv Complex.Gamma (x : ℂ)) x := by
    have hd := (Complex.differentiableAt_Gamma (x : ℂ) hx_ne).hasDerivAt
    simpa using hd.comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ => ((Real.Gamma t : ℝ) : ℂ)) ((deriv Real.Gamma x : ℝ) : ℂ) x :=
    ((Real.differentiableAt_Gamma hx_neR).hasDerivAt).ofReal_comp
  have hfun : (fun t : ℝ => Complex.Gamma (t : ℂ)) = (fun t : ℝ => ((Real.Gamma t : ℝ) : ℂ)) := by
    ext t; exact Complex.Gamma_ofReal t
  rw [hfun] at h1
  have hderiv_eq : deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) := h1.unique h2
  have hlog : deriv (Real.log ∘ Real.Gamma) x = deriv Real.Gamma x / Real.Gamma x := by
    rw [Function.comp_def, deriv.log (Real.differentiableAt_Gamma hx_neR)
      (Real.Gamma_pos_of_pos hx).ne']
  rw [Complex.digamma_def, logDeriv_apply, hderiv_eq, Complex.Gamma_ofReal, hlog, ofReal_div]

/-- For real `x > 0`, `Complex.digamma x` equals its Weierstrass series. -/
lemma digamma_ofReal_eq_weierstrass {x : ℝ} (hx : 0 < x) :
    Complex.digamma (x : ℂ) =
      -((Real.eulerMascheroniConstant : ℝ) : ℂ) +
        ∑' k : ℕ, (((k + 1 : ℂ))⁻¹ - ((x : ℂ) + (k : ℂ))⁻¹) := by
  let f : ℝ → ℝ := Real.log ∘ Real.Gamma
  have hc : ConvexOn ℝ (Ioi 0) f := Real.convexOn_log_Gamma
  have h_rec : ∀ t : ℝ, 0 < t → f (t + 1) = f t + Real.log t := fun t ht => by
    simp only [f, Function.comp_apply, Real.Gamma_add_one ht.ne',
      Real.log_mul ht.ne' (Real.Gamma_pos_of_pos ht).ne', add_comm]
  have hder : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ f t := fun t ht =>
    (Real.differentiableAt_Gamma fun m => by linarith).log (Real.Gamma_pos_of_pos ht).ne'
  have h_re_rec : ∀ n : ℕ, deriv f (x + n) = deriv f x + ∑ k ∈ Finset.range n, (x + k)⁻¹ := by
    intro n
    have hC := Complex.digamma_apply_add_nat (s := (x : ℂ)) (fun m h => by
      have := congrArg Complex.re h; simp at this; linarith) n
    have hxn : 0 < x + (n : ℝ) := by positivity
    rw [show (x : ℂ) + (n : ℂ) = ((x + (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.digamma_ofReal_eq_deriv_log_Gamma hxn,
      Complex.digamma_ofReal_eq_deriv_log_Gamma hx] at hC
    have hcast : ((deriv f x + ∑ k ∈ Finset.range n, (x + (k : ℝ))⁻¹ : ℝ) : ℂ) =
        ((deriv f x : ℝ) : ℂ) + ∑ k ∈ Finset.range n, ((x : ℂ) + (k : ℂ))⁻¹ := by
      push_cast; rfl
    rw [← hcast] at hC
    exact ofReal_injective hC
  have hLB : ∀ n : ℕ, 1 ≤ n → Real.log (x + (n - 1 : ℝ)) ≤ deriv f (x + n) := by
    intro n hn
    have hpos1 : 0 < x + (n - 1 : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hpos2 : 0 < x + (n : ℝ) := by positivity
    refine (le_of_eq ?_).trans (hc.slope_le_deriv hpos1 hpos2 (by linarith) (hder _ hpos2))
    rw [slope_def_field, show (x + (n : ℝ)) - (x + ((n : ℝ) - 1)) = 1 by ring, div_one,
      show x + (n : ℝ) = (x + ((n : ℝ) - 1)) + 1 by ring, h_rec _ hpos1, add_sub_cancel_left]
  have hUB : ∀ n : ℕ, deriv f (x + n) ≤ Real.log (x + n) := by
    intro n
    have hpos1 : 0 < x + (n : ℝ) := by positivity
    have hpos2 : 0 < x + (n : ℝ) + 1 := by positivity
    refine (hc.deriv_le_slope hpos1 hpos2 (by linarith) (hder _ hpos1)).trans (le_of_eq ?_)
    rw [slope_def_field, show (x + (n : ℝ) + 1) - (x + (n : ℝ)) = 1 by ring, div_one,
      h_rec _ hpos1, add_sub_cancel_left]
  have hdiff_zero : Tendsto (fun n : ℕ => deriv f (x + n) - Real.log n) atTop (𝓝 0) := by
    have hlim_lo : Tendsto (fun n : ℕ => Real.log (x + (n - 1 : ℝ)) - Real.log n) atTop (𝓝 0) := by
      have hratio : Tendsto (fun n : ℕ => (x + ((n : ℝ) - 1)) / (n : ℝ)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ => 1 + (x - 1) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (x - 1))
        rw [add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
        ring
      have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
      rw [Real.log_one] at hlog
      refine hlog.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnum : 0 < x + ((n : ℝ) - 1) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact Real.log_div hnum.ne' hn0.ne'
    have hlim_hi : Tendsto (fun n : ℕ => Real.log (x + (n : ℝ)) - Real.log n) atTop (𝓝 0) := by
      have hratio : Tendsto (fun n : ℕ => (x + (n : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ => 1 + x / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat x)
        rw [add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
        ring
      have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
      rw [Real.log_one] at hlog
      refine hlog.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnum : 0 < x + (n : ℝ) := by positivity
      exact Real.log_div hnum.ne' hn0.ne'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      linarith [hLB n hn]
    · filter_upwards with n
      linarith [hUB n]
  have hharm : ∀ n : ℕ, (harmonic n : ℝ) = ∑ k ∈ Finset.range n, ((k + 1 : ℝ))⁻¹ := by
    intro n
    induction n with
    | zero => simp [harmonic_zero]
    | succ n ih =>
      rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_range_succ]
      push_cast; rfl
  have hlim_sum : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (((k + 1 : ℝ))⁻¹ - (x + k)⁻¹))
      atTop (𝓝 (deriv f x + Real.eulerMascheroniConstant)) := by
    have h1 := ((tendsto_const_nhds (x := deriv f x)).sub hdiff_zero).add
      Real.tendsto_harmonic_sub_log
    rw [sub_zero] at h1
    refine h1.congr fun n => ?_
    rw [Finset.sum_sub_distrib, ← hharm n]
    have := h_re_rec n
    linarith
  have hsummable_real : Summable (fun k : ℕ => ((k + 1 : ℝ))⁻¹ - (x + k)⁻¹) := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ => |x - 1| / ((k : ℝ) ^ 2)) ?_ ?_
    · simpa [div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left |x - 1|
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hxk : (0 : ℝ) < x + (k : ℝ) := by positivity
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [Real.norm_eq_abs, show ((k : ℝ) + 1)⁻¹ - (x + (k : ℝ))⁻¹ =
          (x - 1) / (((k : ℝ) + 1) * (x + (k : ℝ))) by field_simp [hk1.ne', hxk.ne']; ring,
        abs_div, abs_of_pos (mul_pos hk1 hxk)]
      refine div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hkpos) ?_
      rw [sq]
      exact mul_le_mul (by linarith) (by linarith) hkpos.le hk1.le
  have hhasSum_real : HasSum (fun k : ℕ => ((k + 1 : ℝ))⁻¹ - (x + k)⁻¹)
      (deriv f x + Real.eulerMascheroniConstant) :=
    tendsto_nhds_unique hsummable_real.hasSum.tendsto_sum_nat hlim_sum ▸ hsummable_real.hasSum
  have htsum_real : ∑' k : ℕ, (((k + 1 : ℝ))⁻¹ - (x + k)⁻¹) =
      deriv f x + Real.eulerMascheroniConstant := hhasSum_real.tsum_eq
  rw [Complex.digamma_ofReal_eq_deriv_log_Gamma hx]
  have hcast : ∑' k : ℕ, (((k + 1 : ℂ))⁻¹ - ((x : ℂ) + (k : ℂ))⁻¹) =
      ((∑' k : ℕ, (((k + 1 : ℝ))⁻¹ - (x + k)⁻¹) : ℝ) : ℂ) := by
    rw [ofReal_tsum]
    congr 1; ext k; push_cast; rfl
  rw [hcast, htsum_real, ofReal_add]
  ring

/-- Weierstrass series for `Complex.digamma s` on the entire right half-plane `0 < s.re`. -/
lemma digamma_eq_weierstrass {s : ℂ} (hs : 0 < s.re) :
    Complex.digamma s =
      -((Real.eulerMascheroniConstant : ℝ) : ℂ) +
        ∑' k : ℕ, (((k + 1 : ℂ))⁻¹ - (s + (k : ℂ))⁻¹) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := convex_halfSpace_re_gt 0
  let g : ℂ → ℂ := fun z =>
    -((Real.eulerMascheroniConstant : ℝ) : ℂ) +
      ∑' k : ℕ, (((k + 1 : ℂ))⁻¹ - (z + (k : ℂ))⁻¹)
  have hdig_diff : DifferentiableOn ℂ Complex.digamma U := by
    intro z hz
    have hz_ne : ∀ m : ℕ, z ≠ -(m : ℂ) := fun m h => by
      have := congrArg Complex.re h
      simp at this
      linarith [show 0 < z.re from hz]
    have hG_diff : DifferentiableAt ℂ Complex.Gamma z := Complex.differentiableAt_Gamma z hz_ne
    have hG_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hz_ne
    have hG_an : AnalyticAt ℂ Complex.Gamma z := by
      have hopen : IsOpen U := hU_open
      have hdiffU : DifferentiableOn ℂ Complex.Gamma U := fun w hw =>
        (Complex.differentiableAt_Gamma w fun m h => by
          have := congrArg Complex.re h; simp at this; linarith [show 0 < w.re from hw]).differentiableWithinAt
      exact hdiffU.analyticAt (hopen.mem_nhds hz)
    have hderiv_diff : DifferentiableAt ℂ (deriv Complex.Gamma) z := hG_an.deriv.differentiableAt
    exact (hderiv_diff.div hG_diff hG_ne).differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ g U := by
    intro z hz
    have hz_pos : 0 < z.re := hz
    let r : ℝ := z.re / 2
    have hr : 0 < r := half_pos hz_pos
    have hsub : Metric.ball z r ⊆ U := fun w hw => by
      have hre : z.re - w.re ≤ ‖z - w‖ := by
        simpa [sub_re] using Complex.re_le_norm (z - w)
      have hdist : ‖z - w‖ < r := by
        simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hw
      change 0 < w.re
      have hr_eq : r = z.re / 2 := rfl
      linarith
    have hM : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball z r →
        ‖((k + 1 : ℂ))⁻¹ - (w + (k : ℂ))⁻¹‖ ≤
          (‖z‖ + r + 1) / (max (r : ℝ) (k : ℝ) * ((k : ℝ) + 1)) := by
      intro k w hw
      have hw_re : r < w.re := by
        have hre : z.re - w.re ≤ ‖z - w‖ := by
          simpa [sub_re] using Complex.re_le_norm (z - w)
        have hdist : ‖z - w‖ < r := by
          simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hw
        have hr_eq : r = z.re / 2 := rfl
        linarith
      have hwk_ne : w + (k : ℂ) ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hk1_ne : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have heq : ((k + 1 : ℂ))⁻¹ - (w + (k : ℂ))⁻¹ = (w - 1) / ((k + 1 : ℂ) * (w + (k : ℂ))) := by
        field_simp [hk1_ne, hwk_ne]; ring
      rw [heq, norm_div, norm_mul]
      have hnum : ‖w - 1‖ ≤ ‖z‖ + r + 1 := by
        have h1 : ‖w - z‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
        have h2 : ‖w‖ ≤ ‖z‖ + r := by
          have := norm_add_le (w - z) z
          rw [sub_add_cancel] at this; linarith
        linarith [norm_sub_le w 1, show (‖(1 : ℂ)‖ : ℝ) = 1 from norm_one]
      have hden1 : ((k : ℝ) + 1) ≤ ‖(k + 1 : ℂ)‖ := by
        rw [show (k + 1 : ℂ) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      have hden2 : max r (k : ℝ) ≤ ‖w + (k : ℂ)‖ := by
        have hre_wk : (w + (k : ℂ)).re = w.re + (k : ℝ) := by simp
        have hle := Complex.re_le_norm (w + (k : ℂ))
        rw [hre_wk] at hle
        exact max_le (by linarith) (by linarith)
      calc ‖w - 1‖ / (‖(k + 1 : ℂ)‖ * ‖w + (k : ℂ)‖)
          ≤ (‖z‖ + r + 1) / (((k : ℝ) + 1) * max r (k : ℝ)) := by
            refine div_le_div₀ (by positivity) hnum (by positivity)
              (mul_le_mul hden1 hden2 (le_of_lt (lt_of_lt_of_le hr (le_max_left _ _)))
                (norm_nonneg _))
        _ = (‖z‖ + r + 1) / (max r (k : ℝ) * ((k : ℝ) + 1)) := by rw [mul_comm]
    have hu : Summable (fun k : ℕ => (‖z‖ + r + 1) / (max r (k : ℝ) * ((k : ℝ) + 1))) := by
      have hdom : Summable (fun k : ℕ =>
          if k = 0 then (‖z‖ + r + 1) / r else (‖z‖ + r + 1) / ((k : ℝ) ^ 2)) := by
        refine Summable.of_norm_bounded_eventually_nat
          (g := fun k : ℕ => (‖z‖ + r + 1) / ((k : ℝ) ^ 2)) ?_ ?_
        · simpa [div_eq_mul_inv] using
            (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left (‖z‖ + r + 1)
        · filter_upwards [eventually_ge_atTop 1] with k hk
          have hkne : k ≠ 0 := by omega
          simp only [hkne, ↓reduceIte, Real.norm_of_nonneg (show 0 ≤ (‖z‖ + r + 1) / (k : ℝ) ^ 2 by positivity)]
          exact le_rfl
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hdom
      split_ifs with hk0
      · subst hk0
        simp [max_eq_left hr.le]
      · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        refine div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hkpos) ?_
        rw [sq]
        exact mul_le_mul (le_max_right r (k : ℝ)) (by linarith) hkpos.le
          (le_trans hkpos.le (le_max_right r (k : ℝ)))
    have hsum_diff : DifferentiableOn ℂ
        (fun w : ℂ => ∑' k : ℕ, (((k + 1 : ℂ))⁻¹ - (w + (k : ℂ))⁻¹)) (Metric.ball z r) := by
      refine differentiableOn_tsum_of_summable_norm hu (fun k => ?_) Metric.isOpen_ball hM
      intro w hw
      have hwk_ne : w + (k : ℂ) ≠ 0 := fun h => by
        have := congrArg Complex.re h
        simp at this
        have : 0 < w.re := hsub hw
        linarith
      exact ((differentiableAt_const _).fun_sub
        ((differentiableAt_id.fun_add (differentiableAt_const (k : ℂ))).inv hwk_ne)).differentiableWithinAt
    have hdiff_at : DifferentiableAt ℂ g z :=
      (differentiableAt_const _).add (hsum_diff.differentiableAt (Metric.ball_mem_nhds z hr))
    exact hdiff_at.differentiableWithinAt
  have hfreq : (1 : ℂ) ∈ closure ({z : ℂ | Complex.digamma z = g z} \ {1}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
    · exact digamma_ofReal_eq_weierstrass (by linarith)
    · intro h
      have := congrArg Complex.re h
      simp at this; linarith
    · rw [dist_eq_norm, show (1 : ℂ) - ((1 + ε / 2 : ℝ) : ℂ) = ((-(ε / 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε)]
      linarith
  exact (hdig_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_mem_closure
    (hg_diff.analyticOnNhd hU_open) hU_conv.isPreconnected (show (1 : ℂ) ∈ U by simp [U]) hfreq hs

/-- Elementary Lipschitz bound `‖exp (-x) - exp (-s * x)‖ ≤ (1 + ‖s‖) * x` for `s.re > 0, x ≥ 0`. -/
lemma norm_exp_neg_sub_exp_neg_mul_le {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    ‖exp (-(x : ℂ)) - exp (-s * (x : ℂ))‖ ≤ (1 + ‖s‖) * x := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun u : ℝ => exp (-(u : ℂ)) - exp (-s * (u : ℂ)))
        (-exp (-(t : ℂ)) + s * exp (-s * (t : ℂ))) t := fun t _ => by
    have hd1 : HasDerivAt (fun u : ℝ => exp (-(u : ℂ))) (-exp (-(t : ℂ))) t := by
      have h0 : HasDerivAt (fun u : ℝ => -(u : ℂ)) (-1 : ℂ) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).neg
      simpa using h0.cexp
    have hd2 : HasDerivAt (fun u : ℝ => exp (-s * (u : ℂ))) ((-s) * exp (-s * (t : ℂ))) t := by
      have h0 : HasDerivAt (fun u : ℝ => -s * (u : ℂ)) (-s) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
      simpa [mul_comm] using h0.cexp
    simpa [sub_neg_eq_add] using hd1.fun_sub hd2
  have hcont : ContinuousOn (fun t : ℝ => -exp (-(t : ℂ)) + s * exp (-s * (t : ℂ)))
      (Set.uIcc 0 x) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
  simp only [ofReal_zero, neg_zero, mul_zero, exp_zero, sub_self, sub_zero] at hftc
  rw [← hftc]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) x, ‖-exp (-(t : ℂ)) + s * exp (-s * (t : ℂ))‖ ≤ 1 + ‖s‖ := by
    intro t ht
    rw [Set.uIoc_of_le hx] at ht
    have ht0 : 0 ≤ t := ht.1.le
    calc ‖-exp (-(t : ℂ)) + s * exp (-s * (t : ℂ))‖
        ≤ ‖-exp (-(t : ℂ))‖ + ‖s * exp (-s * (t : ℂ))‖ := norm_add_le _ _
      _ = Real.exp (-t) + ‖s‖ * Real.exp (-s.re * t) := by
          rw [norm_neg, Complex.norm_exp, norm_mul, Complex.norm_exp]; simp
      _ ≤ 1 + ‖s‖ * 1 := by
          refine add_le_add (Real.exp_le_one_iff.mpr (by linarith)) ?_
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (by nlinarith)) (norm_nonneg s)
      _ = 1 + ‖s‖ := by ring
  simpa [sub_zero, abs_of_nonneg hx] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-- Elementary lower bound `x / 2 ≤ 1 - Real.exp (-x)` on `x ∈ [0, 1]`. -/
lemma half_le_one_sub_exp_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) h1
  have h3 : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [show (1 + x : ℝ) ≠ 0 by linarith]; ring
    linarith
  have h4 : x / 2 ≤ x / (1 + x) :=
    div_le_div_of_nonneg_left hx0 (by linarith) (by linarith)
  linarith

/-- Integrability of the Gauss digamma integrand on `(0, ∞)`. -/
lemma integrableOn_gauss_digamma {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (exp (-(x : ℂ)) - exp (-s * (x : ℂ))) / ((1 - Real.exp (-x) : ℝ) : ℂ))
      (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]
  constructor
  · refine (integrableOn_const (C := 2 * (1 + ‖s‖)) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
      exact ofReal_ne_zero.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx.1))).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx0 : 0 < x := hx.1
      have hden_pos : 0 < 1 - Real.exp (-x) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx0))
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
      calc ‖exp (-(x : ℂ)) - exp (-s * (x : ℂ))‖ / (1 - Real.exp (-x))
          ≤ ((1 + ‖s‖) * x) / (x / 2) :=
            div_le_div₀ (by positivity) (norm_exp_neg_sub_exp_neg_mul_le hs hx0.le)
              (half_pos hx0) (half_le_one_sub_exp_neg hx0.le hx.2)
        _ = 2 * (1 + ‖s‖) := by field_simp [hx0.ne']
  · have hden1 : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hdom : IntegrableOn (fun x : ℝ =>
        (1 - Real.exp (-1))⁻¹ * (Real.exp (-x) + Real.exp (-s.re * x))) (Ioi 1) := by
      refine Integrable.const_mul ?_ _
      have h1 : IntegrableOn (fun x : ℝ => Real.exp (-1 * x)) (Ioi 1) :=
        integrableOn_exp_mul_Ioi (by norm_num) 1
      have h2 : IntegrableOn (fun x : ℝ => Real.exp (-s.re * x)) (Ioi 1) :=
        integrableOn_exp_mul_Ioi (by linarith) 1
      exact (h1.add h2).congr_fun (fun x _ => by simp) measurableSet_Ioi
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
      exact ofReal_ne_zero.mpr
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (zero_lt_one.trans hx)))).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      change 1 < x at hx
      have hden_le : 1 - Real.exp (-1) ≤ 1 - Real.exp (-x) := by
        linarith [Real.exp_le_exp.mpr (neg_le_neg hx.le)]
      have hden_pos : 0 < 1 - Real.exp (-x) := hden1.trans_le hden_le
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le, div_eq_inv_mul]
      refine mul_le_mul (inv_anti₀ hden1 hden_le) ?_ (norm_nonneg _) (inv_nonneg.mpr hden1.le)
      calc ‖exp (-(x : ℂ)) - exp (-s * (x : ℂ))‖
          ≤ ‖exp (-(x : ℂ))‖ + ‖exp (-s * (x : ℂ))‖ := norm_sub_le _ _
        _ = Real.exp (-x) + Real.exp (-s.re * x) := by rw [Complex.norm_exp, Complex.norm_exp]; simp

/-- Laplace transform of `exp (-a * x)` on `(0, ∞)` is `a⁻¹` when `0 < a.re`. -/
lemma integral_exp_neg_mul_Ioi {a : ℂ} (ha : 0 < a.re) :
    ∫ x in Ioi (0 : ℝ), exp (-a * (x : ℂ)) = a⁻¹ := by
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; exact lt_irrefl 0 ha
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -exp (-a * (t : ℂ)) / a) (exp (-a * (x : ℂ))) x := fun x _ => by
    have h0 : HasDerivAt (fun t : ℝ => -a * (t : ℂ)) (-a) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-a)
    have h1 := h0.cexp.neg.div_const a
    refine h1.congr_deriv ?_
    field_simp [ha0]
  have hint : IntegrableOn (fun x : ℝ => exp (-a * (x : ℂ))) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (show -a.re < 0 by linarith) 0).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    rw [Complex.norm_exp]; simp
  have hlim : Tendsto (fun t : ℝ => -exp (-a * (t : ℂ)) / a) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun t : ℝ => Real.exp (-a.re * t) / ‖a‖) atTop (𝓝 (0 / ‖a‖)) :=
      (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith : -a.re < 0) tendsto_id)).div_const _
    rw [zero_div] at h1
    refine h1.congr fun t => ?_
    rw [norm_div, norm_neg, Complex.norm_exp]; simp
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  rw [ofReal_zero, mul_zero, exp_zero, zero_sub, neg_div, neg_neg, one_div] at hftc
  exact hftc

/-- **Gauss's integral representation** for `Complex.digamma s` on `0 < s.re`:
`digamma s = -γ + ∫_{0}^{∞} (e^{-x} - e^{-sx}) / (1 - e^{-x}) dx`. -/
theorem digamma_eq_gauss_integral {s : ℂ} (hs : 0 < s.re) :
    Complex.digamma s =
      -((Real.eulerMascheroniConstant : ℝ) : ℂ) +
        ∫ x in Ioi (0 : ℝ),
          (exp (-(x : ℂ)) - exp (-s * (x : ℂ))) / ((1 - Real.exp (-x) : ℝ) : ℂ) := by
  rw [digamma_eq_weierstrass hs]
  congr 1
  let F : ℕ → ℝ → ℂ := fun k x => (exp (-(x : ℂ)) - exp (-s * (x : ℂ))) * exp (-(k : ℂ) * (x : ℂ))
  let bound : ℕ → ℝ → ℝ := fun k x => ‖exp (-(x : ℂ)) - exp (-s * (x : ℂ))‖ * Real.exp (-(k : ℝ) * x)
  have hterm : ∀ k : ℕ, ∫ x in Ioi (0 : ℝ), F k x = ((k + 1 : ℂ))⁻¹ - (s + (k : ℂ))⁻¹ := by
    intro k
    have h1 : IntegrableOn (fun x : ℝ => exp (-((k + 1 : ℂ)) * (x : ℂ))) (Ioi 0) := by
      refine (integrableOn_exp_mul_Ioi (show -((k : ℝ) + 1) < 0 by linarith) 0).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with x
      rw [Complex.norm_exp]; simp
    have h2 : IntegrableOn (fun x : ℝ => exp (-(s + (k : ℂ)) * (x : ℂ))) (Ioi 0) := by
      refine (integrableOn_exp_mul_Ioi (show -(s.re + (k : ℝ)) < 0 by linarith) 0).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with x
      rw [Complex.norm_exp]; simp
    have heq : ∀ x : ℝ, F k x = exp (-((k + 1 : ℂ)) * (x : ℂ)) - exp (-(s + (k : ℂ)) * (x : ℂ)) := by
      intro x
      simp only [F, sub_mul, ← Complex.exp_add]
      congr 2 <;> ring
    simp_rw [heq]
    rw [integral_sub h1 h2, integral_exp_neg_mul_Ioi (by simp; positivity),
      integral_exp_neg_mul_Ioi (by simp; linarith)]
  have hhasSum : HasSum (fun k : ℕ => ∫ x in Ioi (0 : ℝ), F k x)
      (∫ x in Ioi (0 : ℝ), (exp (-(x : ℂ)) - exp (-s * (x : ℂ))) / ((1 - Real.exp (-x) : ℝ) : ℂ)) := by
    refine hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
    · intro k; exact Continuous.aestronglyMeasurable (by fun_prop)
    · intro k
      filter_upwards with x
      simp only [F, bound, norm_mul, Complex.norm_exp]
      simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      change 0 < x at hx
      have hr : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
      have hgeom : Summable (fun k : ℕ => (Real.exp (-x)) ^ k) :=
        summable_geometric_of_lt_one (Real.exp_pos _).le hr
      have hrewrite : (fun k : ℕ => bound k x) =
          fun k : ℕ => ‖exp (-(x : ℂ)) - exp (-s * (x : ℂ))‖ * (Real.exp (-x)) ^ k := by
        ext k; simp only [bound, ← Real.exp_nat_mul]; congr 2; ring
      rw [hrewrite]
      exact hgeom.mul_left _
    · have hint := (integrableOn_gauss_digamma hs).norm
      refine hint.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      change 0 < x at hx
      have hr : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
      have hden_pos : 0 < 1 - Real.exp (-x) := sub_pos.mpr hr
      have hrewrite : (fun k : ℕ => bound k x) =
          fun k : ℕ => ‖exp (-(x : ℂ)) - exp (-s * (x : ℂ))‖ * (Real.exp (-x)) ^ k := by
        ext k; simp only [bound, ← Real.exp_nat_mul]; congr 2; ring
      rw [hrewrite, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr,
        norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le, div_eq_mul_inv]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      change 0 < x at hx
      have hr : ‖exp (-(x : ℂ))‖ < 1 := by
        rw [Complex.norm_exp]; simpa using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
      have hgeom : HasSum (fun k : ℕ => (exp (-(x : ℂ))) ^ k) (1 - exp (-(x : ℂ)))⁻¹ :=
        hasSum_geometric_of_norm_lt_one hr
      have hmul := hgeom.mul_left (exp (-(x : ℂ)) - exp (-s * (x : ℂ)))
      have hfn : (fun k : ℕ => (exp (-(x : ℂ)) - exp (-s * (x : ℂ))) * (exp (-(x : ℂ))) ^ k) =
          fun k : ℕ => F k x := by
        ext k; simp only [F, ← Complex.exp_nat_mul]; congr 2; ring
      rw [hfn, ← div_eq_mul_inv, show (1 - exp (-(x : ℂ))) = ((1 - Real.exp (-x) : ℝ) : ℂ) by
        push_cast; rfl] at hmul
      exact hmul
  rw [← hhasSum.tsum_eq]
  exact tsum_congr fun k => (hterm k).symm

/-- Elementary logarithmic bound on `Complex.digamma s` for all `s` with `0 < s.re`. -/
lemma norm_digamma_le {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.digamma s‖ ≤
      Real.eulerMascheroniConstant + 4 + 2 / s.re + 4 * Real.log (1 + ‖s‖) := by
  rw [digamma_eq_gauss_integral hs]
  have hγ_pos : 0 < Real.eulerMascheroniConstant :=
    lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
  let r : ℝ := (1 + ‖s‖)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by positivity)
  have hr_le : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg s])
  let g : ℝ → ℂ := fun x => (exp (-(x : ℂ)) - exp (-s * (x : ℂ))) / ((1 - Real.exp (-x) : ℝ) : ℂ)
  have hg_int : IntegrableOn g (Ioi 0) := integrableOn_gauss_digamma hs
  have hsplit1 : ∫ x in Ioi (0 : ℝ), g x =
      (∫ x in Ioc 0 1, g x) + (∫ x in Ioi 1, g x) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact setIntegral_union (disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h1.2 h2)
      measurableSet_Ioi (hg_int.mono_set (fun x hx => hx.1))
      (hg_int.mono_set (Ioi_subset_Ioi zero_le_one))
  have hsplit2 : ∫ x in Ioc (0 : ℝ) 1, g x =
      (∫ x in Ioc 0 r, g x) + (∫ x in Ioc r 1, g x) := by
    rw [← Ioc_union_Ioc_eq_Ioc hr_pos.le hr_le]
    exact setIntegral_union (disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h1.2 h2.1)
      measurableSet_Ioc (hg_int.mono_set (fun x hx => hx.1))
      (hg_int.mono_set (fun x hx => hr_pos.trans hx.1))
  have hb1 : ‖∫ x in Ioc (0 : ℝ) r, g x‖ ≤ 2 := by
    have hle : ∀ x ∈ Ioc (0 : ℝ) r, ‖g x‖ ≤ 2 * (1 + ‖s‖) := fun x hx => by
      have hx0 : 0 < x := hx.1
      have hden_pos : 0 < 1 - Real.exp (-x) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx0))
      simp only [g, norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
      calc ‖exp (-(x : ℂ)) - exp (-s * (x : ℂ))‖ / (1 - Real.exp (-x))
          ≤ ((1 + ‖s‖) * x) / (x / 2) :=
            div_le_div₀ (by positivity) (norm_exp_neg_sub_exp_neg_mul_le hs hx0.le)
              (half_pos hx0) (half_le_one_sub_exp_neg hx0.le (hx.2.trans hr_le))
        _ = 2 * (1 + ‖s‖) := by field_simp [hx0.ne']
    have hvol := norm_setIntegral_le_of_norm_le_const (hs := measure_Ioc_lt_top (μ := volume)) hle
    rw [Real.volume_real_Ioc_of_le hr_pos.le, sub_zero] at hvol
    calc ‖∫ x in Ioc (0 : ℝ) r, g x‖ ≤ 2 * (1 + ‖s‖) * r := hvol
      _ = 2 := by
          simp only [r]
          field_simp [show (1 + ‖s‖ : ℝ) ≠ 0 by positivity]
  have hb2 : ‖∫ x in Ioc r 1, g x‖ ≤ 4 * Real.log (1 + ‖s‖) := by
    have hle : ∀ x ∈ Ioc r 1, ‖g x‖ ≤ 4 * x⁻¹ := fun x hx => by
      have hx0 : 0 < x := hr_pos.trans hx.1
      have hden_pos : 0 < 1 - Real.exp (-x) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx0))
      have hnum : ‖exp (-(x : ℂ)) - exp (-s * (x : ℂ))‖ ≤ 2 := by
        calc ‖exp (-(x : ℂ)) - exp (-s * (x : ℂ))‖
            ≤ ‖exp (-(x : ℂ))‖ + ‖exp (-s * (x : ℂ))‖ := norm_sub_le _ _
          _ = Real.exp (-x) + Real.exp (-s.re * x) := by rw [Complex.norm_exp, Complex.norm_exp]; simp
          _ ≤ 1 + 1 := add_le_add (Real.exp_le_one_iff.mpr (by linarith))
              (Real.exp_le_one_iff.mpr (by nlinarith))
          _ = 2 := by norm_num
      simp only [g, norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
      calc ‖exp (-(x : ℂ)) - exp (-s * (x : ℂ))‖ / (1 - Real.exp (-x))
          ≤ 2 / (x / 2) := div_le_div₀ (by positivity) hnum (half_pos hx0)
            (half_le_one_sub_exp_neg hx0.le hx.2)
        _ = 4 * x⁻¹ := by field_simp [hx0.ne']; ring
    have hint_inv : IntegrableOn (fun x : ℝ => 4 * x⁻¹) (Ioc r 1) :=
      ((intervalIntegral.intervalIntegrable_inv (fun x hx => by
        rw [Set.uIcc_of_le hr_le] at hx; linarith [hx.1]) (by fun_prop)).1).const_mul 4
    calc ‖∫ x in Ioc r 1, g x‖
        ≤ ∫ x in Ioc r 1, ‖g x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioc r 1, 4 * x⁻¹ := by
          refine setIntegral_mono_on (hg_int.mono_set (fun x hx => hr_pos.trans hx.1)).norm
            hint_inv measurableSet_Ioc hle
      _ = 4 * ∫ x in r..1, x⁻¹ := by
          rw [intervalIntegral.integral_of_le hr_le, integral_const_mul]
      _ = 4 * Real.log (1 / r) := by
          rw [integral_inv_of_pos hr_pos zero_lt_one]
      _ = 4 * Real.log (1 + ‖s‖) := by simp [r]
  have hb3 : ‖∫ x in Ioi (1 : ℝ), g x‖ ≤ 2 + 2 / s.re := by
    have hden1 : (1 : ℝ) / 2 ≤ 1 - Real.exp (-1) := half_le_one_sub_exp_neg zero_le_one le_rfl
    have hdom : IntegrableOn (fun x : ℝ => 2 * (Real.exp (-1 * x) + Real.exp (-s.re * x))) (Ioi 1) :=
      ((integrableOn_exp_mul_Ioi (by norm_num) 1).add
        (integrableOn_exp_mul_Ioi (by linarith) 1)).const_mul 2
    have hle : ∀ x ∈ Ioi (1 : ℝ), ‖g x‖ ≤ 2 * (Real.exp (-1 * x) + Real.exp (-s.re * x)) := fun x hx => by
      change 1 < x at hx
      have hden_ge : (1 : ℝ) / 2 ≤ 1 - Real.exp (-x) := by
        linarith [Real.exp_le_exp.mpr (neg_le_neg hx.le)]
      have hnum : ‖exp (-(x : ℂ)) - exp (-s * (x : ℂ))‖ ≤ Real.exp (-1 * x) + Real.exp (-s.re * x) := by
        calc ‖exp (-(x : ℂ)) - exp (-s * (x : ℂ))‖
            ≤ ‖exp (-(x : ℂ))‖ + ‖exp (-s * (x : ℂ))‖ := norm_sub_le _ _
          _ = Real.exp (-1 * x) + Real.exp (-s.re * x) := by rw [Complex.norm_exp, Complex.norm_exp]; simp
      simp only [g, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - Real.exp (-x))]
      calc ‖exp (-(x : ℂ)) - exp (-s * (x : ℂ))‖ / (1 - Real.exp (-x))
          ≤ (Real.exp (-1 * x) + Real.exp (-s.re * x)) / (1 / 2) :=
            div_le_div₀ (by positivity) hnum (by norm_num) hden_ge
        _ = 2 * (Real.exp (-1 * x) + Real.exp (-s.re * x)) := by ring
    have hint1 : ∫ x in Ioi (1 : ℝ), Real.exp (-1 * x) ≤ 1 := by
      rw [integral_exp_mul_Ioi (by norm_num) 1]
      have hle1 : Real.exp (-1 * 1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have hint2 : ∫ x in Ioi (1 : ℝ), Real.exp (-s.re * x) ≤ 1 / s.re := by
      rw [integral_exp_mul_Ioi (by linarith) 1]
      have hle2 : Real.exp (-s.re * 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [show -Real.exp (-s.re * 1) / -s.re = Real.exp (-s.re * 1) / s.re by ring]
      exact div_le_div_of_nonneg_right hle2 hs.le
    calc ‖∫ x in Ioi (1 : ℝ), g x‖
        ≤ ∫ x in Ioi (1 : ℝ), ‖g x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi (1 : ℝ), 2 * (Real.exp (-1 * x) + Real.exp (-s.re * x)) :=
          setIntegral_mono_on (hg_int.mono_set (Ioi_subset_Ioi zero_le_one)).norm
            hdom measurableSet_Ioi hle
      _ = 2 * ((∫ x in Ioi (1 : ℝ), Real.exp (-1 * x)) +
            (∫ x in Ioi (1 : ℝ), Real.exp (-s.re * x))) := by
          rw [integral_const_mul, integral_add (integrableOn_exp_mul_Ioi (by norm_num) 1)
            (integrableOn_exp_mul_Ioi (by linarith) 1)]
      _ ≤ 2 * (1 + 1 / s.re) := by linarith
      _ = 2 + 2 / s.re := by ring
  calc ‖-((Real.eulerMascheroniConstant : ℝ) : ℂ) + ∫ x in Ioi (0 : ℝ), g x‖
      ≤ ‖-((Real.eulerMascheroniConstant : ℝ) : ℂ)‖ + ‖∫ x in Ioi (0 : ℝ), g x‖ := norm_add_le _ _
    _ = Real.eulerMascheroniConstant + ‖(∫ x in Ioc 0 r, g x) + (∫ x in Ioc r 1, g x) +
          (∫ x in Ioi 1, g x)‖ := by
        rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le, hsplit1, hsplit2]
    _ ≤ Real.eulerMascheroniConstant +
          (‖∫ x in Ioc 0 r, g x‖ + ‖∫ x in Ioc r 1, g x‖ + ‖∫ x in Ioi 1, g x‖) := by
        linarith [norm_add_le ((∫ x in Ioc 0 r, g x) + (∫ x in Ioc r 1, g x)) (∫ x in Ioi 1, g x),
          norm_add_le (∫ x in Ioc 0 r, g x) (∫ x in Ioc r 1, g x)]
    _ ≤ Real.eulerMascheroniConstant + (2 + 4 * Real.log (1 + ‖s‖) + (2 + 2 / s.re)) := by
        linarith
    _ = Real.eulerMascheroniConstant + 4 + 2 / s.re + 4 * Real.log (1 + ‖s‖) := by ring

/-- Difference of `digamma (s / 2)` and `digamma ((s + 1) / 2)` via Gauss's integral. -/
lemma digamma_half_sub_digamma_add_one_half {s : ℂ} (hs : 0 < s.re) :
    Complex.digamma (s / 2) - Complex.digamma ((s + 1) / 2) =
      -2 * ∫ y in Ioi (0 : ℝ), exp (-s * (y : ℂ)) / ((1 + Real.exp (-y) : ℝ) : ℂ) := by
  have hs1 : 0 < (s / 2).re := by simp; linarith
  have hs2 : 0 < ((s + 1) / 2).re := by simp; linarith
  rw [digamma_eq_gauss_integral hs1, digamma_eq_gauss_integral hs2]
  rw [show (-((Real.eulerMascheroniConstant : ℝ) : ℂ) + _) -
      (-((Real.eulerMascheroniConstant : ℝ) : ℂ) + _) =
      (∫ x in Ioi (0 : ℝ), (exp (-(x : ℂ)) - exp (-(s / 2) * (x : ℂ))) / ((1 - Real.exp (-x) : ℝ) : ℂ)) -
      (∫ x in Ioi (0 : ℝ), (exp (-(x : ℂ)) - exp (-((s + 1) / 2) * (x : ℂ))) / ((1 - Real.exp (-x) : ℝ) : ℂ))
      by ring]
  rw [← integral_sub (integrableOn_gauss_digamma hs1) (integrableOn_gauss_digamma hs2)]
  have hcongr : EqOn
      (fun x : ℝ =>
        (exp (-(x : ℂ)) - exp (-(s / 2) * (x : ℂ))) / ((1 - Real.exp (-x) : ℝ) : ℂ) -
        (exp (-(x : ℂ)) - exp (-((s + 1) / 2) * (x : ℂ))) / ((1 - Real.exp (-x) : ℝ) : ℂ))
      (fun x : ℝ => -exp (-(s / 2) * (x : ℂ)) / ((1 + Real.exp (-(x / 2)) : ℝ) : ℂ))
      (Ioi 0) := by
    intro x hx
    change 0 < x at hx
    have hsub_ne : (1 - Real.exp (-(x / 2))) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hx)))).ne'
    have hadd_ne : (1 + Real.exp (-(x / 2))) ≠ 0 := by positivity
    have hfac : (1 - Real.exp (-x) : ℝ) = (1 - Real.exp (-(x / 2))) * (1 + Real.exp (-(x / 2))) := by
      have hsq : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hexp_half : exp (-((s + 1) / 2) * (x : ℂ)) =
        exp (-(s / 2) * (x : ℂ)) * ((Real.exp (-(x / 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    dsimp only
    rw [← sub_div, show (exp (-(x : ℂ)) - exp (-(s / 2) * (x : ℂ))) -
        (exp (-(x : ℂ)) - exp (-((s + 1) / 2) * (x : ℂ))) =
        -exp (-(s / 2) * (x : ℂ)) * ((1 - Real.exp (-(x / 2)) : ℝ) : ℂ) by
          rw [hexp_half]; push_cast; ring,
      hfac, ofReal_mul, mul_comm ((1 - Real.exp (-(x / 2)) : ℝ) : ℂ),
      mul_div_mul_right _ _ (ofReal_ne_zero.mpr hsub_ne)]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  -- Change of variables x = 2 * y
  have hch2 : ∫ x in Ioi (0 : ℝ), -exp (-(s / 2) * (x : ℂ)) / ((1 + Real.exp (-(x / 2)) : ℝ) : ℂ) =
      2 * ∫ y in Ioi (0 : ℝ), -exp (-(s / 2) * ((2 * y : ℝ) : ℂ)) /
        ((1 + Real.exp (-(2 * y / 2)) : ℝ) : ℂ) := by
    have hsm := integral_comp_mul_left_Ioi
      (g := fun x : ℝ => -exp (-(s / 2) * (x : ℂ)) / ((1 + Real.exp (-(x / 2)) : ℝ) : ℂ))
      (a := 0) (b := 2) (by norm_num : (0 : ℝ) < 2)
    rw [mul_zero, Complex.real_smul, ofReal_inv, ofReal_ofNat] at hsm
    calc ∫ x in Ioi (0 : ℝ), _ = 2 * ((2 : ℂ)⁻¹ * ∫ x in Ioi (0 : ℝ), _) := by ring
      _ = 2 * ∫ y in Ioi (0 : ℝ), _ := by rw [← hsm]
  rw [hch2, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  have he1 : -(s / 2) * ((2 * y : ℝ) : ℂ) = -s * (y : ℂ) := by push_cast; ring
  have he2 : -(2 * y / 2) = -y := by ring
  rw [he1, he2]; ring

/-- Unified parity formula for `digamma ((s + ε_χ) / 2)` on `0 < s.re`. -/
lemma digamma_parity_formula {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) :
    (1 / 2 : ℂ) * (Complex.digamma ((s + if χ.Even then 0 else 1) / 2) - (Real.log Real.pi : ℂ)) =
      (1 / 2 : ℂ) * (Complex.digamma s - (Real.log (2 * Real.pi) : ℂ)) -
        (χ (-1) / 2) * ∫ y in Ioi (0 : ℝ), exp (-s * (y : ℂ)) / ((1 + Real.exp (-y) : ℝ) : ℂ) := by
  have hdup : Complex.digamma s =
      (1 / 2 : ℂ) * (Complex.digamma (s / 2) + Complex.digamma ((s + 1) / 2)) +
        (Real.log 2 : ℂ) := by
    have hd := Complex.digamma_two_mul (s := s / 2) (fun m h => by
      have : s = -(m : ℂ) := by linear_combination h
      have := congrArg Complex.re this; simp at this; linarith)
    rw [show 2 * (s / 2) = s by ring, show s / 2 + 1 / 2 = (s + 1) / 2 by ring,
      show Complex.log 2 = (Real.log 2 : ℂ) by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]] at hd
    exact hd
  have hdiff := digamma_half_sub_digamma_add_one_half hs
  have hlog2pi : (Real.log (2 * Real.pi) : ℂ) = (Real.log 2 : ℂ) + (Real.log Real.pi : ℂ) := by
    rw [Real.log_mul (by norm_num) Real.pi_pos.ne', ofReal_add]
  rcases χ.even_or_odd with hev | hodd
  · simp only [hev, ↓reduceIte, add_zero]
    rw [show χ (-1) = 1 from hev, hlog2pi]
    linear_combination -(1 / 2 : ℂ) * hdup + (1 / 4 : ℂ) * hdiff
  · have hnev : ¬ χ.Even := hodd.not_even
    simp only [hnev, ↓reduceIte]
    rw [show χ (-1) = -1 from hodd, hlog2pi]
    linear_combination -(1 / 2 : ℂ) * hdup - (1 / 4 : ℂ) * hdiff

/-- Every nontrivial Dirichlet character modulo a prime `M` is primitive. -/
lemma isPrimitive_of_prime_of_ne_one {M : ℕ} (hM : M.Prime) {χ : DirichletCharacter ℂ M}
    (hχ : χ ≠ 1) : χ.IsPrimitive := by
  have : NeZero M := ⟨hM.ne_zero⟩
  rcases (Nat.dvd_prime hM).mp χ.conductor_dvd_level with h1 | hM'
  · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1) hχ
  · exact hM'

/-- Archimedean + conductor logarithmic derivative `G_arch χ s`. -/
def G_arch {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ((Real.log q / 2 : ℝ) : ℂ) +
    (1 / 2 : ℂ) * (Complex.digamma ((s + if χ.Even then 0 else 1) / 2) - (Real.log Real.pi : ℂ))

/-- Completed L-function with conductor factor `q^(s/2)`. -/
def Λ_fn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (q : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s

/-- Logarithmic derivative of `Λ_fn χ`. -/
def Λ_logDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  logDeriv (Λ_fn χ) s

/-- `G_arch χ` is differentiable on the right half-plane `0 < s.re`. -/
lemma differentiableAt_G_arch {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (G_arch χ) s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hG_diff : DifferentiableOn ℂ Complex.Gamma U := fun w hw =>
    (Complex.differentiableAt_Gamma w fun m h => by
      have := congrArg Complex.re h; simp at this; linarith [show 0 < w.re from hw]).differentiableWithinAt
  have hG_an : AnalyticOnNhd ℂ Complex.Gamma U := hG_diff.analyticOnNhd hU
  let w : ℂ := (s + if χ.Even then 0 else 1) / 2
  have hw : w ∈ U := by
    change 0 < ((s + if χ.Even then 0 else 1) / 2).re
    split_ifs <;> simp <;> linarith
  have hdig : DifferentiableAt ℂ Complex.digamma w := by
    have h1 := (hG_an w hw).deriv.differentiableAt
    have h2 := (hG_an w hw).differentiableAt
    have h3 : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw
    exact h1.div h2 h3
  have hlin : DifferentiableAt ℂ (fun z : ℂ => (z + if χ.Even then 0 else 1) / 2) s := by fun_prop
  unfold G_arch
  exact (differentiableAt_const _).add
    (((hdig.comp s hlin).sub (differentiableAt_const _)).const_mul _)

/-- Explicit formula for `Λ_logDeriv χ s` on `0 < s.re` away from `s = 1` (if `χ = 1`) and zeros of `L`. -/
lemma Λ_logDeriv_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1 ∨ χ ≠ 1) (hL : DirichletCharacter.LFunction χ s ≠ 0) :
    Λ_logDeriv χ s = G_arch χ s + logDeriv (DirichletCharacter.LFunction χ) s := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  let ε : ℂ := if χ.Even then 0 else 1
  have hε_re : 0 ≤ ε.re := by simp only [ε]; split_ifs <;> simp
  have hse_pos : 0 < (s + ε).re := by simp; linarith
  have hse2_ne : ∀ m : ℕ, (s + ε) / 2 ≠ -(m : ℂ) := fun m h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hcomp_eq : Λ_fn χ =ᶠ[𝓝 s]
      fun z => (q : ℂ) ^ (z / 2) * (Real.pi : ℂ) ^ (-(z + ε) / 2) *
        Complex.Gamma ((z + ε) / 2) * DirichletCharacter.LFunction χ z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl 0 hz
    have hgam_ne : DirichletCharacter.gammaFactor χ z ≠ 0 := by
      unfold DirichletCharacter.gammaFactor
      split_ifs
      · exact Complex.Gammaℝ_ne_zero_of_re_pos hz
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hLcomp := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inl hz0)
    have hcomp : DirichletCharacter.completedLFunction χ z =
        DirichletCharacter.LFunction χ z * DirichletCharacter.gammaFactor χ z :=
      (eq_div_iff hgam_ne).mp hLcomp |>.symm
    have hgam_def : DirichletCharacter.gammaFactor χ z =
        (Real.pi : ℂ) ^ (-(z + ε) / 2) * Complex.Gamma ((z + ε) / 2) := by
      unfold DirichletCharacter.gammaFactor
      simp only [ε]
      split_ifs <;> simp [Complex.Gammaℝ_def]
    rw [Λ_fn, hcomp, hgam_def]; ring
  have hld_eq : Λ_logDeriv χ s =
      logDeriv (fun z => (q : ℂ) ^ (z / 2) * (Real.pi : ℂ) ^ (-(z + ε) / 2) *
        Complex.Gamma ((z + ε) / 2) * DirichletCharacter.LFunction χ z) s := by
    unfold Λ_logDeriv
    rw [logDeriv_apply, logDeriv_apply, hcomp_eq.deriv_eq, hcomp_eq.eq_of_nhds]
  rw [hld_eq]
  have hd_q : HasDerivAt (fun z : ℂ => (q : ℂ) ^ (z / 2))
      ((q : ℂ) ^ (s / 2) * Complex.log (q : ℂ) * (1 / 2)) s := by
    have := ((hasDerivAt_id s).div_const (2 : ℂ)).const_cpow (Or.inl hq_ne)
    simpa [div_eq_mul_inv] using this
  have hd_pi : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-(z + ε) / 2))
      ((Real.pi : ℂ) ^ (-(s + ε) / 2) * Complex.log (Real.pi : ℂ) * (-(1 / 2))) s := by
    have hlin : HasDerivAt (fun z : ℂ => -(z + ε) / 2) (-(1 / 2)) s := by
      have := (((hasDerivAt_id s).add_const ε).neg).div_const (2 : ℂ)
      simpa [neg_div] using this
    exact hlin.const_cpow (Or.inl (ofReal_ne_zero.mpr Real.pi_pos.ne'))
  have hd_gam : HasDerivAt (fun z : ℂ => (z + ε) / 2) (1 / 2) s := by
    simpa [one_div] using ((hasDerivAt_id s).add_const ε).div_const (2 : ℂ)
  have h1_ne : (q : ℂ) ^ (s / 2) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hq_ne]
  have h2_ne : (Real.pi : ℂ) ^ (-(s + ε) / 2) ≠ 0 := by
    simp [Complex.cpow_eq_zero_iff, Real.pi_pos.ne']
  have h3_ne : Complex.Gamma ((s + ε) / 2) ≠ 0 := Complex.Gamma_ne_zero hse2_ne
  have h3_diff : DifferentiableAt ℂ (fun z => Complex.Gamma ((z + ε) / 2)) s :=
    (Complex.differentiableAt_Gamma _ hse2_ne).comp s hd_gam.differentiableAt
  have h4_diff : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) s :=
    DirichletCharacter.differentiableAt_LFunction χ s hs1
  have hprod1 : logDeriv (fun z => ((q : ℂ) ^ (z / 2) * (Real.pi : ℂ) ^ (-(z + ε) / 2) *
      Complex.Gamma ((z + ε) / 2)) * DirichletCharacter.LFunction χ z) s =
      logDeriv (fun z => (q : ℂ) ^ (z / 2) * (Real.pi : ℂ) ^ (-(z + ε) / 2) *
        Complex.Gamma ((z + ε) / 2)) s + logDeriv (DirichletCharacter.LFunction χ) s :=
    logDeriv_fun_mul (f := fun z => (q : ℂ) ^ (z / 2) * (Real.pi : ℂ) ^ (-(z + ε) / 2) *
        Complex.Gamma ((z + ε) / 2)) (g := DirichletCharacter.LFunction χ) s
      (mul_ne_zero (mul_ne_zero h1_ne h2_ne) h3_ne) hL
      ((hd_q.differentiableAt.fun_mul hd_pi.differentiableAt).fun_mul h3_diff) h4_diff
  have hprod2 : logDeriv (fun z => ((q : ℂ) ^ (z / 2) * (Real.pi : ℂ) ^ (-(z + ε) / 2)) *
      Complex.Gamma ((z + ε) / 2)) s =
      logDeriv (fun z => (q : ℂ) ^ (z / 2) * (Real.pi : ℂ) ^ (-(z + ε) / 2)) s +
      logDeriv (fun z => Complex.Gamma ((z + ε) / 2)) s :=
    logDeriv_fun_mul (f := fun z => (q : ℂ) ^ (z / 2) * (Real.pi : ℂ) ^ (-(z + ε) / 2))
      (g := fun z => Complex.Gamma ((z + ε) / 2)) s
      (mul_ne_zero h1_ne h2_ne) h3_ne
      (hd_q.differentiableAt.fun_mul hd_pi.differentiableAt) h3_diff
  have hprod3 : logDeriv (fun z => (q : ℂ) ^ (z / 2) * (Real.pi : ℂ) ^ (-(z + ε) / 2)) s =
      logDeriv (fun z => (q : ℂ) ^ (z / 2)) s +
      logDeriv (fun z => (Real.pi : ℂ) ^ (-(z + ε) / 2)) s :=
    logDeriv_fun_mul (f := fun z => (q : ℂ) ^ (z / 2))
      (g := fun z => (Real.pi : ℂ) ^ (-(z + ε) / 2)) s
      h1_ne h2_ne hd_q.differentiableAt hd_pi.differentiableAt
  rw [hprod1, hprod2, hprod3]
  have hl1 : logDeriv (fun z : ℂ => (q : ℂ) ^ (z / 2)) s = ((Real.log q / 2 : ℝ) : ℂ) := by
    rw [logDeriv_apply, hd_q.deriv, mul_assoc, mul_div_cancel_left₀ _ h1_ne,
      show Complex.log (q : ℂ) = (Real.log q : ℂ) by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hq_pos.le],
      ofReal_div, ofReal_ofNat]
    ring
  have hl2 : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-(z + ε) / 2)) s =
      -((Real.log Real.pi : ℝ) : ℂ) / 2 := by
    rw [logDeriv_apply, hd_pi.deriv, mul_assoc, mul_div_cancel_left₀ _ h2_ne,
      ← Complex.ofReal_log Real.pi_pos.le]
    ring
  have hl3 : logDeriv (fun z : ℂ => Complex.Gamma ((z + ε) / 2)) s =
      (1 / 2 : ℂ) * Complex.digamma ((s + ε) / 2) :=
    hd_gam.logDeriv_Gamma hse2_ne
  rw [hl1, hl2, hl3]
  unfold G_arch
  simp only [ε]
  ring

/-- Schwarz reflection for `HasDerivAt`: if `f` has derivative `d` at `star s`, then
`w ↦ star (f (star w))` has derivative `star d` at `s`. -/
lemma hasDerivAt_star_comp_star {f : ℂ → ℂ} {s d : ℂ} (hf : HasDerivAt f d (star s)) :
    HasDerivAt (fun w : ℂ => star (f (star w))) (star d) s := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have hcont : ContinuousAt (fun w : ℂ => star w) s := Complex.continuous_conj.continuousAt
  have hmaps : Tendsto (fun w : ℂ => star w) (𝓝[≠] s) (𝓝[≠] (star s)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hcont.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun w hw => fun heq => hw (star_injective heq)⟩
  have hcomp := (Complex.continuous_conj.tendsto d).comp (hf.comp hmaps)
  refine hcomp.congr fun w => ?_
  simp only [Function.comp_apply, slope_def_field, Complex.star_def, map_div₀, map_sub,
    starRingEnd_self_apply]

/-- Schwarz reflection for `DifferentiableAt`. -/
lemma differentiableAt_star_comp_star {f : ℂ → ℂ} {s : ℂ}
    (hf : DifferentiableAt ℂ f (star s)) :
    DifferentiableAt ℂ (fun w : ℂ => star (f (star w))) s :=
  (hasDerivAt_star_comp_star hf.hasDerivAt).differentiableAt

/-- Schwarz reflection for `1 - star s`: if `f` has derivative `d` at `1 - star s`, then
`w ↦ star (f (1 - star w))` has derivative `-star d` at `s`. -/
lemma hasDerivAt_star_comp_one_sub_star {f : ℂ → ℂ} {s d : ℂ}
    (hf : HasDerivAt f d (1 - star s)) :
    HasDerivAt (fun w : ℂ => star (f (1 - star w))) (-star d) s := by
  have h1 : HasDerivAt (fun z : ℂ => f (1 - z)) (-d) (star s) := by
    have hsub : HasDerivAt (fun z : ℂ => 1 - z) (-1) (star s) := (hasDerivAt_id (star s)).const_sub 1
    have hc := hf.comp (star s) hsub
    rw [mul_neg_one] at hc
    exact hc
  simpa [map_neg] using hasDerivAt_star_comp_star h1

/-- Conjugation symmetry of Dirichlet character values: `star (χ n) = χ⁻¹ n`. -/
lemma dirichletChar_star_eq_inv {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    star (χ a) = χ⁻¹ a := by
  by_cases ha : IsUnit a
  · rcases ha with ⟨u, rfl⟩
    have hmul : star (χ (u : ZMod q)) * χ (u : ZMod q) = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        DirichletCharacter.unit_norm_eq_one]; norm_num
    have hinv : χ⁻¹ (u : ZMod q) * χ (u : ZMod q) = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply u.isUnit]
    have hne : χ (u : ZMod q) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
    exact mul_right_cancel₀ hne (hmul.trans hinv.symm)
  · rw [MulChar.map_nonunit _ ha, MulChar.map_nonunit _ ha, star_zero]

/-- Conjugation symmetry `star (LFunction χ (star s)) = LFunction χ⁻¹ s`. -/
lemma LFunction_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : s ≠ 1 ∨ χ ≠ 1) :
    star (DirichletCharacter.LFunction χ (star s)) = DirichletCharacter.LFunction χ⁻¹ s := by
  have h1_iff : χ⁻¹ ≠ 1 ↔ χ ≠ 1 := by simp [inv_eq_one]
  let U : Set ℂ := ({1}ᶜ : Set ℂ)
  have hU_open : IsOpen U := isOpen_compl_singleton
  have hU_pre : IsPreconnected U :=
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 1).isPreconnected
  have hdiff1 : DifferentiableOn ℂ (fun w => star (DirichletCharacter.LFunction χ (star w))) U := by
    intro w hw
    have hw' : star w ≠ 1 := fun h => hw (by simpa using congrArg star h)
    exact (differentiableAt_star_comp_star
      (DirichletCharacter.differentiableAt_LFunction χ (star w) (Or.inl hw'))).differentiableWithinAt
  have hdiff2 : DifferentiableOn ℂ (DirichletCharacter.LFunction χ⁻¹) U := fun w hw =>
    (DirichletCharacter.differentiableAt_LFunction χ⁻¹ w (Or.inl hw)).differentiableWithinAt
  have heq_right : ∀ w : ℂ, 1 < w.re →
      star (DirichletCharacter.LFunction χ (star w)) = DirichletCharacter.LFunction χ⁻¹ w := by
    intro w hw
    have hw_star : 1 < (star w).re := by simpa using hw
    rw [DirichletCharacter.LFunction_eq_LSeries χ hw_star,
      DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hw, LSeries, LSeries,
      Complex.star_def, Complex.conj_tsum]
    refine tsum_congr fun n => ?_
    unfold LSeries.term
    split_ifs with hn
    · simp
    · rw [map_div₀, ← Complex.star_def, dirichletChar_star_eq_inv]
      congr 1
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
        Complex.star_def, ← Complex.exp_conj, map_mul,
        ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n),
        Complex.conj_ofReal, Complex.conj_conj]
  have heq_U : EqOn (fun w => star (DirichletCharacter.LFunction χ (star w)))
      (DirichletCharacter.LFunction χ⁻¹) U := by
    refine (hdiff1.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
      (hdiff2.analyticOnNhd hU_open) hU_pre (show (2 : ℂ) ∈ U by simp [U]) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with w hw
    exact heq_right w hw
  rcases hs with hs1 | hχ
  · exact heq_U hs1
  · have hc1 : Continuous (fun w => star (DirichletCharacter.LFunction χ (star w))) :=
      (Complex.continuous_conj.comp (DirichletCharacter.differentiable_LFunction hχ).continuous).comp
        Complex.continuous_conj
    have hc2 : Continuous (DirichletCharacter.LFunction χ⁻¹) :=
      (DirichletCharacter.differentiable_LFunction (h1_iff.mpr hχ)).continuous
    exact congrFun (hc1.ext_on (dense_compl_singleton 1) hc2 heq_U) s

/-- Conjugation symmetry of `Gammaℝ`: `star (Gammaℝ (star s)) = Gammaℝ s`. -/
lemma Gammaℝ_conj (s : ℂ) : star (Complex.Gammaℝ (star s)) = Complex.Gammaℝ s := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, Complex.star_def, map_mul,
    Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne'),
    Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne'),
    ← Complex.exp_conj, map_mul, ← Complex.ofReal_log Real.pi_pos.le, Complex.conj_ofReal,
    map_div₀, map_neg, Complex.conj_conj, map_ofNat,
    ← Complex.Gamma_conj, map_div₀, Complex.conj_conj, map_ofNat]

/-- Conjugation symmetry of `completedLFunction`. -/
lemma completedLFunction_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs0 : s ≠ 0 ∨ q ≠ 1) (hs1 : s ≠ 1 ∨ χ ≠ 1) :
    star (DirichletCharacter.completedLFunction χ (star s)) =
      DirichletCharacter.completedLFunction χ⁻¹ s := by
  have hev : χ⁻¹.Even ↔ χ.Even := by
    simp only [DirichletCharacter.Even, ← dirichletChar_star_eq_inv]
    constructor <;> intro h
    · simpa using congrArg star h
    · simp [h]
  have hgam : ∀ z : ℂ, star (DirichletCharacter.gammaFactor χ (star z)) =
      DirichletCharacter.gammaFactor χ⁻¹ z := fun z => by
    unfold DirichletCharacter.gammaFactor
    simp only [hev]
    split_ifs
    · exact Gammaℝ_conj z
    · rw [show star z + 1 = star (z + 1) by simp]
      exact Gammaℝ_conj (z + 1)
  have heq_pos : ∀ z : ℂ, 0 < z.re → z ≠ 1 →
      star (DirichletCharacter.completedLFunction χ (star z)) =
        DirichletCharacter.completedLFunction χ⁻¹ z := fun z hz hz1 => by
    have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl 0 hz
    have hzs0 : star z ≠ 0 := fun h => hz0 (by simpa using congrArg star h)
    have hgam_ne : DirichletCharacter.gammaFactor χ (star z) ≠ 0 := by
      unfold DirichletCharacter.gammaFactor
      split_ifs
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using hz)
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hgam_ne' : DirichletCharacter.gammaFactor χ⁻¹ z ≠ 0 := by
      rw [← hgam z]; exact star_ne_zero.mpr hgam_ne
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ (star z) (Or.inl hzs0)
    have h2 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ z (Or.inl hz0)
    rw [← (eq_div_iff hgam_ne).mp h1, ← (eq_div_iff hgam_ne').mp h2,
      star_mul', LFunction_conj χ (Or.inl hz1), hgam z]
  let U : Set ℂ := ({0, 1}ᶜ : Set ℂ)
  have hfin : ({(0 : ℂ), 1} : Set ℂ).Finite := Set.finite_insert.mpr (Set.finite_singleton 1)
  have hU_open : IsOpen U := hfin.isClosed.isOpen_compl
  have hU_pre : IsPreconnected U :=
    (hfin.countable.isConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isPreconnected
  have hdiff1 : DifferentiableOn ℂ
      (fun w => star (DirichletCharacter.completedLFunction χ (star w))) U := fun w hw => by
    have hw0 : star w ≠ 0 := fun h => hw (Or.inl (by simpa using congrArg star h))
    have hw1 : star w ≠ 1 := fun h => hw (Or.inr (by simpa using congrArg star h))
    exact (differentiableAt_star_comp_star
      (DirichletCharacter.differentiableAt_completedLFunction χ (star w) (Or.inl hw0) (Or.inl hw1))).differentiableWithinAt
  have hdiff2 : DifferentiableOn ℂ (DirichletCharacter.completedLFunction χ⁻¹) U := fun w hw =>
    (DirichletCharacter.differentiableAt_completedLFunction χ⁻¹ w
      (Or.inl fun h => hw (Or.inl h)) (Or.inl fun h => hw (Or.inr h))).differentiableWithinAt
  have heq_U : EqOn (fun w => star (DirichletCharacter.completedLFunction χ (star w)))
      (DirichletCharacter.completedLFunction χ⁻¹) U := by
    refine (hdiff1.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
      (hdiff2.analyticOnNhd hU_open) hU_pre (show (2 : ℂ) ∈ U by simp [U]) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with w hw
    exact heq_pos w (by linarith) (fun h => by rw [h, one_re] at hw; linarith)
  by_cases hsU : s ∈ U
  · exact heq_U hsU
  · have h1_iff : χ⁻¹ ≠ 1 ↔ χ ≠ 1 := by simp [inv_eq_one]
    have hcs1 : ContinuousAt (fun w => star (DirichletCharacter.completedLFunction χ (star w))) s :=
      (differentiableAt_star_comp_star
        (DirichletCharacter.differentiableAt_completedLFunction χ (star s)
          (hs0.imp_left fun h h0 => h (by simpa using congrArg star h0))
          (hs1.imp_left fun h h1 => h (by simpa using congrArg star h1)))).continuousAt
    have hcs2 : ContinuousAt (DirichletCharacter.completedLFunction χ⁻¹) s :=
      (DirichletCharacter.differentiableAt_completedLFunction χ⁻¹ s hs0 (hs1.imp_right h1_iff.mpr)).continuousAt
    have hdense : s ∈ closure U := hfin.countable.dense_compl ℝ s
    have : NeBot (𝓝[U] s) := mem_closure_iff_nhdsWithin_neBot.mp hdense
    exact tendsto_nhds_unique (hcs1.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcs2.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun w hw => (heq_U hw).symm))

/-- **Functional equation for `Λ_logDeriv χ`** on the critical strip `0 < s.re < 1`:
`Λ_logDeriv χ (1 - star s) = -star (Λ_logDeriv χ s)`. -/
theorem Λ_logDeriv_functional_eq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hL : DirichletCharacter.LFunction χ s ≠ 0) :
    DirichletCharacter.LFunction χ (1 - star s) ≠ 0 ∧
      Λ_logDeriv χ (1 - star s) = -star (Λ_logDeriv χ s) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hfe : ∀ z : ℂ, z ≠ 0 → z ≠ 1 →
      Λ_fn χ (1 - z) = DirichletCharacter.rootNumber χ * star (Λ_fn χ (star z)) := by
    intro z hz0 hz1
    have h1 := hprim.completedLFunction_one_sub z
    have hconj := completedLFunction_conj χ (Or.inl hz0) (Or.inl hz1)
    have hq_conj : star ((q : ℂ) ^ (star z / 2)) = (q : ℂ) ^ (z / 2) := by
      rw [Complex.cpow_def_of_ne_zero hq_ne, Complex.cpow_def_of_ne_zero hq_ne,
        Complex.star_def, ← Complex.exp_conj, map_mul, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hq_pos.le, Complex.conj_ofReal, map_div₀, Complex.conj_conj, map_ofNat]
    have hq_pow : (q : ℂ) ^ ((1 - z) / 2) * (q : ℂ) ^ (z - 1 / 2) = (q : ℂ) ^ (z / 2) := by
      rw [← Complex.cpow_add _ _ hq_ne]; congr 1; ring
    rw [Λ_fn, h1, Λ_fn, star_mul', hq_conj, hconj]
    calc (q : ℂ) ^ ((1 - z) / 2) * ((q : ℂ) ^ (z - 1 / 2) * DirichletCharacter.rootNumber χ *
            DirichletCharacter.completedLFunction χ⁻¹ z)
        = DirichletCharacter.rootNumber χ *
            (((q : ℂ) ^ ((1 - z) / 2) * (q : ℂ) ^ (z - 1 / 2)) *
              DirichletCharacter.completedLFunction χ⁻¹ z) := by ring
      _ = DirichletCharacter.rootNumber χ *
            ((q : ℂ) ^ (z / 2) * DirichletCharacter.completedLFunction χ⁻¹ z) := by rw [hq_pow]
  have hs_ne0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs0; exact lt_irrefl 0 hs0
  have hs_ne1 : s ≠ 1 := fun h => by rw [h, one_re] at hs1; exact lt_irrefl 1 hs1
  have hstar_ne0 : star s ≠ 0 := fun h => hs_ne0 (by simpa using congrArg star h)
  have hstar_ne1 : star s ≠ 1 := fun h => hs_ne1 (by simpa using congrArg star h)
  have h1s_re : 0 < (1 - star s).re := by simp; linarith
  have h1s_ne0 : 1 - star s ≠ 0 := fun h => by rw [h, zero_re] at h1s_re; exact lt_irrefl 0 h1s_re
  have hΛs_ne : Λ_fn χ s ≠ 0 := by
    unfold Λ_fn
    refine mul_ne_zero (by simp [Complex.cpow_eq_zero_iff, hq_ne]) ?_
    have hgam_ne : DirichletCharacter.gammaFactor χ s ≠ 0 := by
      unfold DirichletCharacter.gammaFactor
      split_ifs
      · exact Complex.Gammaℝ_ne_zero_of_re_pos hs0
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hcomp := (eq_div_iff hgam_ne).mp
      (DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs_ne0))
    rw [← hcomp]
    exact mul_ne_zero hL hgam_ne
  have hroot_ne : DirichletCharacter.rootNumber χ ≠ 0 := by
    intro h0
    have hfe_flip := hfe (1 - s) (fun h => hs_ne1 (sub_eq_zero.mp h).symm)
      (fun h => hs_ne0 (by linear_combination -h))
    rw [sub_sub_cancel, h0, zero_mul] at hfe_flip
    exact hΛs_ne hfe_flip
  have hΛ_1s_ne : Λ_fn χ (1 - star s) ≠ 0 := by
    rw [hfe (star s) hstar_ne0 hstar_ne1, star_star]
    exact mul_ne_zero hroot_ne (star_ne_zero.mpr hΛs_ne)
  have hL_1s_ne : DirichletCharacter.LFunction χ (1 - star s) ≠ 0 := by
    intro h0
    have hgam_ne : DirichletCharacter.gammaFactor χ (1 - star s) ≠ 0 := by
      unfold DirichletCharacter.gammaFactor
      split_ifs
      · exact Complex.Gammaℝ_ne_zero_of_re_pos h1s_re
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hcomp := (eq_div_iff hgam_ne).mp
      (DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ (1 - star s) (Or.inl h1s_ne0))
    rw [h0, zero_mul] at hcomp
    apply hΛ_1s_ne
    rw [Λ_fn, ← hcomp, mul_zero]
  refine ⟨hL_1s_ne, ?_⟩
  have hdiff_s : DifferentiableAt ℂ (Λ_fn χ) s := by
    unfold Λ_fn
    refine (((differentiableAt_id.div_const (2 : ℂ)).const_cpow (Or.inl hq_ne)).mul ?_)
    exact DirichletCharacter.differentiableAt_completedLFunction χ s (Or.inl hs_ne0) (Or.inl hs_ne1)
  have hdiff_1s : DifferentiableAt ℂ (Λ_fn χ) (1 - star s) := by
    unfold Λ_fn
    have h1s_ne1 : 1 - star s ≠ 1 := fun h => hstar_ne0 (by linear_combination -h)
    refine (((differentiableAt_id.div_const (2 : ℂ)).const_cpow (Or.inl hq_ne)).mul ?_)
    exact DirichletCharacter.differentiableAt_completedLFunction χ (1 - star s)
      (Or.inl h1s_ne0) (Or.inl h1s_ne1)
  have hd_lhs : HasDerivAt (fun z : ℂ => Λ_fn χ (1 - z)) (-deriv (Λ_fn χ) (1 - star s)) (star s) := by
    have hc := hdiff_1s.hasDerivAt.comp (star s) ((hasDerivAt_id (star s)).const_sub 1)
    rw [mul_neg_one] at hc
    exact hc
  have hd_rhs : HasDerivAt (fun z : ℂ => DirichletCharacter.rootNumber χ * star (Λ_fn χ (star z)))
      (DirichletCharacter.rootNumber χ * star (deriv (Λ_fn χ) s)) (star s) := by
    have hst0 : HasDerivAt (Λ_fn χ) (deriv (Λ_fn χ) s) (star (star s)) := by
      rw [star_star]; exact hdiff_s.hasDerivAt
    exact (hasDerivAt_star_comp_star hst0).const_mul (DirichletCharacter.rootNumber χ)
  have hev_eq : (fun z : ℂ => Λ_fn χ (1 - z)) =ᶠ[𝓝 (star s)]
      (fun z : ℂ => DirichletCharacter.rootNumber χ * star (Λ_fn χ (star z))) := by
    filter_upwards [(isOpen_compl_singleton.inter isOpen_compl_singleton).mem_nhds
      ⟨hstar_ne0, hstar_ne1⟩] with z hz
    exact hfe z hz.1 hz.2
  have hderiv_eq : -deriv (Λ_fn χ) (1 - star s) =
      DirichletCharacter.rootNumber χ * star (deriv (Λ_fn χ) s) :=
    (hd_lhs.congr_of_eventuallyEq hev_eq.symm).unique hd_rhs
  have hval_eq : Λ_fn χ (1 - star s) = DirichletCharacter.rootNumber χ * star (Λ_fn χ s) := by
    simpa [star_star] using hfe (star s) hstar_ne0 hstar_ne1
  unfold Λ_logDeriv
  rw [logDeriv_apply, logDeriv_apply, hval_eq,
    show deriv (Λ_fn χ) (1 - star s) = -(DirichletCharacter.rootNumber χ * star (deriv (Λ_fn χ) s))
      by linear_combination -hderiv_eq,
    neg_div, mul_div_mul_left _ _ hroot_ne, Complex.star_def, map_div₀]

/-- Mellin contour integral `I(f₁, f₂)` along `Re s = 2` against `Λ_logDeriv χ`. -/
def I_mellin {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (f₁ f₂ : ℝ → ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t : ℝ, H_mellin f₁ ⟨2, t⟩ * star (H_mellin f₂ ⟨-1, t⟩) * Λ_logDeriv χ ⟨2, t⟩

/-- Uniform bound on `‖logDeriv (LFunction χ) ⟨2, t⟩‖` along `Re s = 2`. -/
lemma norm_logDeriv_LFunction_two_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖logDeriv (DirichletCharacter.LFunction χ) ⟨2, t⟩‖ ≤
      ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ := by
  have hs : (1 : ℝ) < (⟨2, t⟩ : ℂ).re := by norm_num
  have heq : logDeriv (DirichletCharacter.LFunction χ) ⟨2, t⟩ =
      -LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) ⟨2, t⟩ := by
    rw [logDeriv_apply, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs]
    have hvm := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
    have hcongr : LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) ⟨2, t⟩ =
        LSeries ((fun n : ℕ => χ n) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) ⟨2, t⟩ :=
      LSeries_congr (fun {n} _ => rfl) ⟨2, t⟩
    rw [hcongr, hvm, neg_div, neg_neg]
  rw [heq, norm_neg, LSeries]
  have hsum_bd : Summable (fun n : ℕ =>
      ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖) := by
    have hvm := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)
    rw [LSeriesSummable, ← summable_norm_iff] at hvm
    exact hvm
  have hterm_le : ∀ n : ℕ,
      ‖LSeries.term (fun k => χ k * (ArithmeticFunction.vonMangoldt k : ℂ)) ⟨2, t⟩ n‖ ≤
        ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ := fun n => by
    unfold LSeries.term
    split_ifs with hn
    · simp
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      rw [norm_div, norm_div, norm_mul,
        Complex.norm_natCast_cpow_of_pos hn_pos, Complex.norm_natCast_cpow_of_pos hn_pos,
        show (⟨2, t⟩ : ℂ).re = (2 : ℝ) from rfl, show (2 : ℂ).re = (2 : ℝ) by norm_num]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ n)) (by positivity)
  have hsum_lhs : Summable (fun n : ℕ =>
      ‖LSeries.term (fun k => χ k * (ArithmeticFunction.vonMangoldt k : ℂ)) ⟨2, t⟩ n‖) :=
    hsum_bd.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  exact (norm_tsum_le_tsum_norm hsum_lhs).trans (Summable.tsum_le_tsum hterm_le hsum_lhs hsum_bd)

/-- **Exact Mellin identity on `Re s = 2`** for any Dirichlet character `χ` mod `q ≥ 1` and
any step profiles `f₁, f₂`. -/
theorem mellin_energy_identity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {f₁ f₂ : ℝ → ℂ} (hf₁ : IsStepProfile f₁) (hf₂ : IsStepProfile f₂) :
    (1 / 2 : ℂ) * archSameInner f₁ f₂ - (χ (-1) / 2) * archSumInner f₁ f₂ +
      ((Real.log q / 2 : ℝ) : ℂ) * K_corr f₁ f₂ 1 -
      (∑' p : ℕ, if p.Prime then ((Real.log p : ℝ) : ℂ) * ∑' j : ℕ, (1 / 2 : ℂ) *
        (χ (p ^ (j + 1) : ℕ) * K_corr f₁ f₂ ((p : ℝ) ^ (j + 1)) +
         star (χ (p ^ (j + 1) : ℕ) * K_corr f₂ f₁ ((p : ℝ) ^ (j + 1)))) else 0) =
      (1 / 2 : ℂ) * (I_mellin χ f₁ f₂ + star (I_mellin χ f₂ f₁)) := by
  -- Helper: evaluate `I_mellin χ g₁ g₂` for any step profiles `g₁, g₂`
  have hI_eval : ∀ {g₁ g₂ : ℝ → ℂ}, IsStepProfile g₁ → IsStepProfile g₂ →
      I_mellin χ g₁ g₂ =
        (((Real.log q / 2 - (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) / 2 : ℝ) : ℂ)) *
          K_corr g₁ g₂ 1 +
        (1 / 2 : ℂ) * (∫ x in Ioi (0 : ℝ),
          ((Real.exp (-x) : ℂ) * K_corr g₁ g₂ 1 - K_corr g₁ g₂ (Real.exp x)) /
            ((1 - Real.exp (-x) : ℝ) : ℂ)) -
        (χ (-1) / 2) * (∫ x in Ioi (0 : ℝ),
          K_corr g₁ g₂ (Real.exp x) / ((1 + Real.exp (-x) : ℝ) : ℂ)) -
        (∑' p : ℕ, if p.Prime then ((Real.log p : ℝ) : ℂ) * ∑' j : ℕ,
          χ (p ^ (j + 1) : ℕ) * K_corr g₁ g₂ ((p : ℝ) ^ (j + 1)) else 0) := by
    intro g₁ g₂ hg₁ hg₂
    let M : ℝ → ℂ := fun t => H_mellin g₁ ⟨2, t⟩ * star (H_mellin g₂ ⟨-1, t⟩)
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := hg₁.norm_H_mellin_le_strip 2 2
    obtain ⟨C₂, hC₂_pos, hC₂⟩ := hg₂.norm_H_mellin_le_strip (-1) (-1)
    have hM_bound : ∀ t : ℝ, ‖M t‖ ≤ (C₁ * C₂) / (1 + t ^ 2) := by
      intro t
      have h1 : ‖H_mellin g₁ ⟨2, t⟩‖ ≤ C₁ / (1 + |t|) :=
        hC₁ ⟨2, t⟩ (by norm_num) (by norm_num)
      have h2 : ‖star (H_mellin g₂ ⟨-1, t⟩)‖ ≤ C₂ / (1 + |t|) := by
        rw [norm_star]
        exact hC₂ ⟨-1, t⟩ (by norm_num) (by norm_num)
      calc ‖M t‖ = ‖H_mellin g₁ ⟨2, t⟩‖ * ‖star (H_mellin g₂ ⟨-1, t⟩)‖ := norm_mul _ _
        _ ≤ (C₁ / (1 + |t|)) * (C₂ / (1 + |t|)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = (C₁ * C₂) / (1 + |t|) ^ 2 := by rw [div_mul_div_comm, sq]
        _ ≤ (C₁ * C₂) / (1 + t ^ 2) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            have : (1 + |t|) ^ 2 = 1 + 2 * |t| + t ^ 2 := by rw [add_sq, sq_abs]; ring
            linarith [abs_nonneg t]
    have hM_cont : Continuous M :=
      (hg₁.differentiable_H_mellin.continuous.comp (continuous_mk_im 2)).mul
        (Complex.continuous_conj.comp
          (hg₂.differentiable_H_mellin.continuous.comp (continuous_mk_im (-1))))
    have hM_int : Integrable M := by
      refine (integrable_inv_one_add_sq.const_mul (C₁ * C₂)).mono' hM_cont.aestronglyMeasurable ?_
      filter_upwards with t
      simpa [div_eq_mul_inv] using hM_bound t
    -- Wait: we also need `(1 + |t|) * ‖M t‖` is NOT needed, we need `‖M t‖` integrable AND
    -- `‖M t‖ * Real.log (1 + ‖⟨2, t⟩‖)` integrable!
    -- Even better: for the Gauss integral Fubini, we bound `‖(e^{-x} - e^{-(2+it)x}) / (1 - e^{-x})‖`
    -- by `2 * (1 + ‖⟨2, t⟩‖)` on `(0, r]`? NO: `1 + |t|` times `(1+t^2)^{-1}` is NOT L¹!
    -- BETTER FUBINI BOUND FOR GAUSS INTEGRAL:
    -- For ANY `0 < δ < 1` (take `δ = 1/2`):
    -- `‖e^{-x} - e^{-(2+it)x}‖ ≤ 2^{1/2} * ((1 + ‖⟨2,t⟩‖) * x)^{1/2}` (geometric mean of `≤ 2` and `≤ (1+‖s‖)x`!)
    -- Then `‖M t‖ * (1 + ‖⟨2,t⟩‖)^{1/2} ≤ C / (1 + t^2)^{3/4}` which IS integrable on `ℝ`,
    -- AND `x^{1/2} / (1 - e^{-x}) ≤ 2 / x^{1/2}` IS integrable on `(0, 1]`!!
    have hM_half_int : Integrable (fun t : ℝ => ‖M t‖ * (1 + ‖(⟨2, t⟩ : ℂ)‖) ^ ((1 : ℝ) / 2)) := by
      have hdom : Integrable (fun t : ℝ => (2 * C₁ * C₂) * (1 + t ^ 2) ^ (-(3 : ℝ) / 4)) := by
        refine Integrable.const_mul ?_ _
        have hpos : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t => by positivity
        have hsplit : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(3 : ℝ) / 4)) (Icc (-1) 1) ∧
            IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(3 : ℝ) / 4)) (Ioi 1) ∧
            IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(3 : ℝ) / 4)) (Iio (-1)) := by
          refine ⟨(ContinuousOn.rpow_const (by fun_prop) fun t _ => Or.inl (hpos t).ne').integrableOn_Icc,
            ?_, ?_⟩
          · refine (integrableOn_Ioi_rpow_of_lt (show (-(3 : ℝ) / 2) < -1 by norm_num) zero_lt_one).mono'
              ((Continuous.rpow_const (by fun_prop) fun t => Or.inl (hpos t).ne').aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            change 1 < t at ht
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos t).le _)]
            calc (1 + t ^ 2) ^ (-(3 : ℝ) / 4)
                ≤ (t ^ 2) ^ (-(3 : ℝ) / 4) :=
                  Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (zero_lt_one.trans ht)) (by linarith) (by norm_num)
              _ = t ^ (-(3 : ℝ) / 2) := by
                  rw [← Real.rpow_natCast t 2, ← Real.rpow_mul (zero_lt_one.trans ht).le]; norm_num
          · have hIoi : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(3 : ℝ) / 4)) (Ioi 1) := by
              refine (integrableOn_Ioi_rpow_of_lt (show (-(3 : ℝ) / 2) < -1 by norm_num) zero_lt_one).mono'
                ((Continuous.rpow_const (by fun_prop) fun t => Or.inl (hpos t).ne').aestronglyMeasurable) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              change 1 < t at ht
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos t).le _)]
              calc (1 + t ^ 2) ^ (-(3 : ℝ) / 4)
                  ≤ (t ^ 2) ^ (-(3 : ℝ) / 4) :=
                    Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (zero_lt_one.trans ht)) (by linarith) (by norm_num)
                _ = t ^ (-(3 : ℝ) / 2) := by
                    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul (zero_lt_one.trans ht).le]; norm_num
            have hneg := hIoi.comp_neg
            have hpre : -(Ioi (1 : ℝ)) = Iio (-1) := by
              ext t; simp only [Set.mem_neg, Set.mem_Ioi, Set.mem_Iio]
              constructor <;> intro h <;> linarith
            rw [hpre] at hneg
            exact hneg.congr_fun (fun t _ => by simp) measurableSet_Iio
        rw [← integrableOn_univ]
        have huniv : (Set.univ : Set ℝ) = (Iio (-1) ∪ Icc (-1) 1) ∪ Ioi 1 := by
          ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
          rcases lt_or_ge x (-1) with h | h
          · exact Or.inl (Or.inl h)
          · rcases le_or_gt x 1 with h2 | h2
            · exact Or.inl (Or.inr ⟨h, h2⟩)
            · exact Or.inr h2
        rw [huniv]
        exact (hsplit.2.2.union hsplit.1).union hsplit.2.1
      refine hdom.mono' ?_ ?_
      · exact hM_cont.norm.aestronglyMeasurable.mul
          ((Continuous.rpow_const (by fun_prop) fun t => Or.inl (by positivity)).aestronglyMeasurable)
      · filter_upwards with t
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _))]
        have hnorm_le : 1 + ‖(⟨2, t⟩ : ℂ)‖ ≤ 4 * (1 + t ^ 2) ^ ((1 : ℝ) / 2) := by
          have h1 : ‖(⟨2, t⟩ : ℂ)‖ ≤ 2 + |t| := by
            simpa using Complex.norm_le_abs_re_add_abs_im (⟨2, t⟩ : ℂ)
          have h2 : |t| ≤ (1 + t ^ 2) ^ ((1 : ℝ) / 2) := by
            rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by linarith)
          have h3 : (1 : ℝ) ≤ (1 + t ^ 2) ^ ((1 : ℝ) / 2) :=
            Real.one_le_rpow (by linarith [sq_nonneg t]) (by norm_num)
          linarith
        have hrpow : (1 + ‖(⟨2, t⟩ : ℂ)‖) ^ ((1 : ℝ) / 2) ≤ 2 * (1 + t ^ 2) ^ ((1 : ℝ) / 4) := by
          calc (1 + ‖(⟨2, t⟩ : ℂ)‖) ^ ((1 : ℝ) / 2)
              ≤ (4 * (1 + t ^ 2) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) :=
                Real.rpow_le_rpow (by positivity) hnorm_le (by norm_num)
            _ = (4 : ℝ) ^ ((1 : ℝ) / 2) * ((1 + t ^ 2) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) :=
                Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by positivity) _)
            _ = 2 * (1 + t ^ 2) ^ ((1 : ℝ) / 4) := by
                have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
                  rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
                rw [h4, ← Real.rpow_mul (by positivity)]; norm_num
        calc ‖M t‖ * (1 + ‖(⟨2, t⟩ : ℂ)‖) ^ ((1 : ℝ) / 2)
            ≤ ((C₁ * C₂) / (1 + t ^ 2)) * (2 * (1 + t ^ 2) ^ ((1 : ℝ) / 4)) :=
              mul_le_mul (hM_bound t) hrpow (Real.rpow_nonneg (by positivity) _) (by positivity)
          _ = (2 * C₁ * C₂) * ((1 + t ^ 2) ^ (-1 : ℝ) * (1 + t ^ 2) ^ ((1 : ℝ) / 4)) := by
              rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
          _ = (2 * C₁ * C₂) * (1 + t ^ 2) ^ (-(3 : ℝ) / 4) := by
              rw [← Real.rpow_add (by positivity)]; norm_num
    -- Step B: Decompose `Λ_logDeriv χ ⟨2, t⟩` into 4 pieces
    have hΛ_decomp : ∀ t : ℝ, Λ_logDeriv χ ⟨2, t⟩ =
        (((Real.log q / 2 - (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) / 2 : ℝ) : ℂ)) +
        (1 / 2 : ℂ) * (∫ x in Ioi (0 : ℝ),
          (exp (-(x : ℂ)) - exp (-(⟨2, t⟩ : ℂ) * (x : ℂ))) / ((1 - Real.exp (-x) : ℝ) : ℂ)) -
        (χ (-1) / 2) * (∫ x in Ioi (0 : ℝ),
          exp (-(⟨2, t⟩ : ℂ) * (x : ℂ)) / ((1 + Real.exp (-x) : ℝ) : ℂ)) +
        logDeriv (DirichletCharacter.LFunction χ) ⟨2, t⟩ := by
      intro t
      have hs0 : 0 < (⟨2, t⟩ : ℂ).re := by norm_num
      have hs1 : (⟨2, t⟩ : ℂ) ≠ 1 := fun h => by
        have := congrArg Complex.re h; norm_num at this
      have hLne : DirichletCharacter.LFunction χ ⟨2, t⟩ ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hs1) (by norm_num)
      rw [Λ_logDeriv_eq χ hs0 (Or.inl hs1) hLne, G_arch, digamma_parity_formula χ hs0,
        digamma_eq_gauss_integral hs0]
      push_cast; ring
    -- Integrability of each of the 4 pieces multiplied by `M t`
    have hint1 : Integrable (fun t : ℝ => M t *
        (((Real.log q / 2 - (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) / 2 : ℝ) : ℂ))) :=
      hM_int.mul_const _
    -- Piece 2: Gauss integral Fubini
    have hFub2 : Integrable (fun p : ℝ × ℝ =>
        M p.1 * ((exp (-(p.2 : ℂ)) - exp (-(⟨2, p.1⟩ : ℂ) * (p.2 : ℂ))) /
          ((1 - Real.exp (-p.2) : ℝ) : ℂ))) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
      -- Domination by product of `L¹` functions on `ℝ × Ioi 0`
      let g_x : ℝ → ℝ := fun x =>
        if x ≤ 1 then 4 * x ^ (-(1 : ℝ) / 2) else 4 * Real.exp (-x)
      have hgx_int : IntegrableOn g_x (Ioi (0 : ℝ)) := by
        rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
          integrableOn_union]
        constructor
        · have hi : IntegrableOn (fun x : ℝ => 4 * x ^ (-(1 : ℝ) / 2)) (Ioc 0 1) :=
            ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)).1).const_mul 4
          refine hi.congr_fun (fun x hx => by simp [g_x, hx.2]) measurableSet_Ioc
        · have hi : IntegrableOn (fun x : ℝ => 4 * Real.exp (-1 * x)) (Ioi 1) :=
            (integrableOn_exp_mul_Ioi (by norm_num) 1).const_mul 4
          refine hi.congr_fun (fun x hx => by
            change 1 < x at hx; simp [g_x, not_le_of_gt hx]) measurableSet_Ioi
      have hprod_int : Integrable (fun p : ℝ × ℝ =>
          (‖M p.1‖ * (1 + ‖(⟨2, p.1⟩ : ℂ)‖) ^ ((1 : ℝ) / 2)) * g_x p.2)
          (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
        hM_half_int.mul_prod hgx_int
      refine hprod_int.mono' ?_ ?_
      · have hm_cont : ContinuousOn (fun p : ℝ × ℝ =>
            M p.1 * ((exp (-(p.2 : ℂ)) - exp (-(⟨2, p.1⟩ : ℂ) * (p.2 : ℂ))) /
              ((1 - Real.exp (-p.2) : ℝ) : ℂ))) (Set.univ ×ˢ Ioi (0 : ℝ)) := by
          refine (hM_cont.comp continuous_fst).continuousOn.mul
            (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_)
          exact ofReal_ne_zero.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp.2))).ne'
        rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
        exact hm_cont.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioi)
      · rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
        have hx0 : 0 < p.2 := hp.2
        have hden_pos : 0 < 1 - Real.exp (-p.2) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx0))
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
        by_cases hx1 : p.2 ≤ 1
        · simp only [g_x, hx1, ↓reduceIte]
          -- Geometric mean of `≤ 2` and `≤ (1 + ‖s‖) * x`
          have ha : ‖exp (-(p.2 : ℂ)) - exp (-(⟨2, p.1⟩ : ℂ) * (p.2 : ℂ))‖ ≤ 2 := by
            calc ‖exp (-(p.2 : ℂ)) - exp (-(⟨2, p.1⟩ : ℂ) * (p.2 : ℂ))‖
                ≤ ‖exp (-(p.2 : ℂ))‖ + ‖exp (-(⟨2, p.1⟩ : ℂ) * (p.2 : ℂ))‖ := norm_sub_le _ _
              _ = Real.exp (-p.2) + Real.exp (-2 * p.2) := by
                  rw [Complex.norm_exp, Complex.norm_exp]; simp
              _ ≤ 1 + 1 := add_le_add (Real.exp_le_one_iff.mpr (by linarith))
                  (Real.exp_le_one_iff.mpr (by linarith))
              _ = 2 := by norm_num
          have hb : ‖exp (-(p.2 : ℂ)) - exp (-(⟨2, p.1⟩ : ℂ) * (p.2 : ℂ))‖ ≤
              (1 + ‖(⟨2, p.1⟩ : ℂ)‖) * p.2 :=
            norm_exp_neg_sub_exp_neg_mul_le (by norm_num) hx0.le
          have hgm : ‖exp (-(p.2 : ℂ)) - exp (-(⟨2, p.1⟩ : ℂ) * (p.2 : ℂ))‖ ≤
              2 * ((1 + ‖(⟨2, p.1⟩ : ℂ)‖) ^ ((1 : ℝ) / 2) * p.2 ^ ((1 : ℝ) / 2)) := by
            have hsq : ‖exp (-(p.2 : ℂ)) - exp (-(⟨2, p.1⟩ : ℂ) * (p.2 : ℂ))‖ ^ 2 ≤
                (2 * ((1 + ‖(⟨2, p.1⟩ : ℂ)‖) ^ ((1 : ℝ) / 2) * p.2 ^ ((1 : ℝ) / 2))) ^ 2 := by
              have h1 : (2 * ((1 + ‖(⟨2, p.1⟩ : ℂ)‖) ^ ((1 : ℝ) / 2) * p.2 ^ ((1 : ℝ) / 2))) ^ 2 =
                  4 * ((1 + ‖(⟨2, p.1⟩ : ℂ)‖) * p.2) := by
                rw [mul_pow, mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
                  Real.sq_sqrt (by positivity), Real.sq_sqrt hx0.le]
                ring
              rw [h1, sq]
              calc ‖exp (-(p.2 : ℂ)) - exp (-(⟨2, p.1⟩ : ℂ) * (p.2 : ℂ))‖ *
                    ‖exp (-(p.2 : ℂ)) - exp (-(⟨2, p.1⟩ : ℂ) * (p.2 : ℂ))‖
                  ≤ 2 * ((1 + ‖(⟨2, p.1⟩ : ℂ)‖) * p.2) :=
                    mul_le_mul ha hb (norm_nonneg _) (by norm_num)
                _ ≤ 4 * ((1 + ‖(⟨2, p.1⟩ : ℂ)‖) * p.2) := by nlinarith [norm_nonneg (⟨2, p.1⟩ : ℂ)]
            have hnn2 : 0 ≤ 2 * ((1 + ‖(⟨2, p.1⟩ : ℂ)‖) ^ ((1 : ℝ) / 2) * p.2 ^ ((1 : ℝ) / 2)) := by
              positivity
            nlinarith [sq_nonneg (‖exp (-(p.2 : ℂ)) - exp (-(⟨2, p.1⟩ : ℂ) * (p.2 : ℂ))‖ -
              2 * ((1 + ‖(⟨2, p.1⟩ : ℂ)‖) ^ ((1 : ℝ) / 2) * p.2 ^ ((1 : ℝ) / 2)))]
          have hdiv : ‖exp (-(p.2 : ℂ)) - exp (-(⟨2, p.1⟩ : ℂ) * (p.2 : ℂ))‖ / (1 - Real.exp (-p.2)) ≤
              (1 + ‖(⟨2, p.1⟩ : ℂ)‖) ^ ((1 : ℝ) / 2) * (4 * p.2 ^ (-(1 : ℝ) / 2)) := by
            calc ‖exp (-(p.2 : ℂ)) - exp (-(⟨2, p.1⟩ : ℂ) * (p.2 : ℂ))‖ / (1 - Real.exp (-p.2))
                ≤ (2 * ((1 + ‖(⟨2, p.1⟩ : ℂ)‖) ^ ((1 : ℝ) / 2) * p.2 ^ ((1 : ℝ) / 2))) / (p.2 / 2) :=
                  div_le_div₀ (by positivity) hgm (half_pos hx0) (half_le_one_sub_exp_neg hx0.le hx1)
              _ = (1 + ‖(⟨2, p.1⟩ : ℂ)‖) ^ ((1 : ℝ) / 2) * (4 * (p.2 ^ ((1 : ℝ) / 2) / p.2)) := by
                  field_simp [hx0.ne']; ring
              _ = (1 + ‖(⟨2, p.1⟩ : ℂ)‖) ^ ((1 : ℝ) / 2) * (4 * p.2 ^ (-(1 : ℝ) / 2)) := by
                  congr 2
                  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hx0]; norm_num
          calc ‖M p.1‖ * (‖exp (-(p.2 : ℂ)) - exp (-(⟨2, p.1⟩ : ℂ) * (p.2 : ℂ))‖ / (1 - Real.exp (-p.2)))
              ≤ ‖M p.1‖ * ((1 + ‖(⟨2, p.1⟩ : ℂ)‖) ^ ((1 : ℝ) / 2) * (4 * p.2 ^ (-(1 : ℝ) / 2))) :=
                mul_le_mul_of_nonneg_left hdiv (norm_nonneg _)
            _ = _ := by ring
        · simp only [g_x, hx1, ↓reduceIte]
          have hden_ge : (1 : ℝ) / 2 ≤ 1 - Real.exp (-p.2) := by
            have := half_le_one_sub_exp_neg zero_le_one le_rfl
            linarith [Real.exp_le_exp.mpr (neg_le_neg (le_of_not_ge hx1))]
          have hnum : ‖exp (-(p.2 : ℂ)) - exp (-(⟨2, p.1⟩ : ℂ) * (p.2 : ℂ))‖ ≤ 2 * Real.exp (-p.2) := by
            calc ‖exp (-(p.2 : ℂ)) - exp (-(⟨2, p.1⟩ : ℂ) * (p.2 : ℂ))‖
                ≤ ‖exp (-(p.2 : ℂ))‖ + ‖exp (-(⟨2, p.1⟩ : ℂ) * (p.2 : ℂ))‖ := norm_sub_le _ _
              _ = Real.exp (-p.2) + Real.exp (-2 * p.2) := by
                  rw [Complex.norm_exp, Complex.norm_exp]; simp
              _ ≤ Real.exp (-p.2) + Real.exp (-p.2) := by
                  linarith [Real.exp_le_exp.mpr (by linarith : -2 * p.2 ≤ -p.2)]
              _ = 2 * Real.exp (-p.2) := by ring
          have hge1 : (1 : ℝ) ≤ (1 + ‖(⟨2, p.1⟩ : ℂ)‖) ^ ((1 : ℝ) / 2) :=
            Real.one_le_rpow (by linarith [norm_nonneg (⟨2, p.1⟩ : ℂ)]) (by norm_num)
          calc ‖M p.1‖ * (‖exp (-(p.2 : ℂ)) - exp (-(⟨2, p.1⟩ : ℂ) * (p.2 : ℂ))‖ / (1 - Real.exp (-p.2)))
              ≤ ‖M p.1‖ * ((2 * Real.exp (-p.2)) / (1 / 2)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div₀ (by positivity) hnum (by norm_num) hden_ge) (norm_nonneg _)
            _ = ‖M p.1‖ * (4 * Real.exp (-p.2)) := by ring
            _ ≤ (‖M p.1‖ * (1 + ‖(⟨2, p.1⟩ : ℂ)‖) ^ ((1 : ℝ) / 2)) * (4 * Real.exp (-p.2)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact le_mul_of_one_le_right (norm_nonneg _) hge1
    have hint2 : Integrable (fun t : ℝ => M t * ((1 / 2 : ℂ) * ∫ x in Ioi (0 : ℝ),
        (exp (-(x : ℂ)) - exp (-(⟨2, t⟩ : ℂ) * (x : ℂ))) / ((1 - Real.exp (-x) : ℝ) : ℂ))) := by
      have hi := hFub2.integral_prod_left
      have heq : (fun t : ℝ => M t * ((1 / 2 : ℂ) * ∫ x in Ioi (0 : ℝ),
          (exp (-(x : ℂ)) - exp (-(⟨2, t⟩ : ℂ) * (x : ℂ))) / ((1 - Real.exp (-x) : ℝ) : ℂ))) =
          fun t : ℝ => (1 / 2 : ℂ) * ∫ x in Ioi (0 : ℝ),
            M t * ((exp (-(x : ℂ)) - exp (-(⟨2, t⟩ : ℂ) * (x : ℂ))) / ((1 - Real.exp (-x) : ℝ) : ℂ)) := by
        ext t; rw [integral_const_mul]; ring
      rw [heq]; exact hi.const_mul _
    -- Piece 3: Parity integral Fubini
    have hFub3 : Integrable (fun p : ℝ × ℝ =>
        M p.1 * (exp (-(⟨2, p.1⟩ : ℂ) * (p.2 : ℂ)) / ((1 + Real.exp (-p.2) : ℝ) : ℂ)))
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hdom : Integrable (fun p : ℝ × ℝ => ‖M p.1‖ * Real.exp (-2 * p.2))
          (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
        hM_int.norm.mul_prod (integrableOn_exp_mul_Ioi (by norm_num) 0)
      refine hdom.mono' ?_ ?_
      · exact ((hM_cont.comp continuous_fst).mul
          (Continuous.div (by fun_prop) (by fun_prop) fun p =>
            ofReal_ne_zero.mpr (by positivity))).aestronglyMeasurable
      · filter_upwards with p
        rw [norm_mul, norm_div, Complex.norm_exp, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-p.2)])
    have hint3 : Integrable (fun t : ℝ => M t * ((χ (-1) / 2) * ∫ x in Ioi (0 : ℝ),
        exp (-(⟨2, t⟩ : ℂ) * (x : ℂ)) / ((1 + Real.exp (-x) : ℝ) : ℂ))) := by
      have hi := hFub3.integral_prod_left
      have heq : (fun t : ℝ => M t * ((χ (-1) / 2) * ∫ x in Ioi (0 : ℝ),
          exp (-(⟨2, t⟩ : ℂ) * (x : ℂ)) / ((1 + Real.exp (-x) : ℝ) : ℂ))) =
          fun t : ℝ => (χ (-1) / 2) * ∫ x in Ioi (0 : ℝ),
            M t * (exp (-(⟨2, t⟩ : ℂ) * (x : ℂ)) / ((1 + Real.exp (-x) : ℝ) : ℂ)) := by
        ext t; rw [integral_const_mul]; ring
      rw [heq]; exact hi.const_mul _
    -- Piece 4: L'/L integral via `integral_tsum_of_summable_integral_norm`
    have hint4 : Integrable (fun t : ℝ => M t * logDeriv (DirichletCharacter.LFunction χ) ⟨2, t⟩) := by
      let B : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖
      have hcont4 : Continuous (fun t : ℝ => logDeriv (DirichletCharacter.LFunction χ) ⟨2, t⟩) := by
        have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
        have hdiff_on : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 1 < z.re} :=
          fun z hz => (DirichletCharacter.differentiableAt_LFunction χ z
            (Or.inl fun h => by
              have hre : (z : ℂ).re = 1 := by rw [h]; simp
              have hgt : 1 < z.re := hz
              linarith)).differentiableWithinAt
        have han : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 1 < z.re} :=
          hdiff_on.analyticOnNhd hopen
        have hcd : ContinuousOn (deriv (DirichletCharacter.LFunction χ)) {z : ℂ | 1 < z.re} :=
          fun z hz => (han z hz).deriv.continuousAt.continuousWithinAt
        have hc : ContinuousOn (DirichletCharacter.LFunction χ) {z : ℂ | 1 < z.re} :=
          han.continuousOn
        have hline : Continuous (fun t : ℝ => (⟨2, t⟩ : ℂ)) := continuous_mk_im 2
        refine (hcd.comp_continuous hline fun t => by norm_num).div
          (hc.comp_continuous hline fun t => by norm_num) fun t => ?_
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
          (Or.inr fun h => by have := congrArg Complex.re h; norm_num at this) (by norm_num)
      refine (hM_int.norm.mul_const B).mono' (hM_cont.mul hcont4).aestronglyMeasurable ?_
      filter_upwards with t
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_logDeriv_LFunction_two_le χ t) (norm_nonneg _)
    -- Split `I_mellin χ g₁ g₂` into the 4 integrals
    have hsplit : I_mellin χ g₁ g₂ =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t : ℝ, M t * (((Real.log q / 2 - (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) / 2 : ℝ) : ℂ))) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t : ℝ, M t * ((1 / 2 : ℂ) * (∫ x in Ioi (0 : ℝ),
            (exp (-(x : ℂ)) - exp (-(⟨2, t⟩ : ℂ) * (x : ℂ))) / ((1 - Real.exp (-x) : ℝ) : ℂ)))) -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t : ℝ, M t * ((χ (-1) / 2) * (∫ x in Ioi (0 : ℝ),
            exp (-(⟨2, t⟩ : ℂ) * (x : ℂ)) / ((1 + Real.exp (-x) : ℝ) : ℂ)))) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t : ℝ, M t * logDeriv (DirichletCharacter.LFunction χ) ⟨2, t⟩) := by
      unfold I_mellin
      have hcongr : (fun t : ℝ => H_mellin g₁ ⟨2, t⟩ * star (H_mellin g₂ ⟨-1, t⟩) * Λ_logDeriv χ ⟨2, t⟩) =
          fun t : ℝ =>
            (M t * (((Real.log q / 2 - (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) / 2 : ℝ) : ℂ)) +
             M t * ((1 / 2 : ℂ) * (∫ x in Ioi (0 : ℝ),
               (exp (-(x : ℂ)) - exp (-(⟨2, t⟩ : ℂ) * (x : ℂ))) / ((1 - Real.exp (-x) : ℝ) : ℂ))) -
             M t * ((χ (-1) / 2) * (∫ x in Ioi (0 : ℝ),
               exp (-(⟨2, t⟩ : ℂ) * (x : ℂ)) / ((1 + Real.exp (-x) : ℝ) : ℂ)))) +
            M t * logDeriv (DirichletCharacter.LFunction χ) ⟨2, t⟩ := by
        ext t; simp only [M, hΛ_decomp t]; ring
      have hint12 : Integrable (fun t : ℝ =>
          M t * (((Real.log q / 2 - (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) / 2 : ℝ) : ℂ)) +
          M t * ((1 / 2 : ℂ) * (∫ x in Ioi (0 : ℝ),
            (exp (-(x : ℂ)) - exp (-(⟨2, t⟩ : ℂ) * (x : ℂ))) / ((1 - Real.exp (-x) : ℝ) : ℂ)))) :=
        hint1.add hint2
      have hint123 : Integrable (fun t : ℝ =>
          M t * (((Real.log q / 2 - (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) / 2 : ℝ) : ℂ)) +
          M t * ((1 / 2 : ℂ) * (∫ x in Ioi (0 : ℝ),
            (exp (-(x : ℂ)) - exp (-(⟨2, t⟩ : ℂ) * (x : ℂ))) / ((1 - Real.exp (-x) : ℝ) : ℂ))) -
          M t * ((χ (-1) / 2) * (∫ x in Ioi (0 : ℝ),
            exp (-(⟨2, t⟩ : ℂ) * (x : ℂ)) / ((1 + Real.exp (-x) : ℝ) : ℂ)))) :=
        hint12.sub hint3
      rw [hcongr, integral_add hint123 hint4, integral_sub hint12 hint3, integral_add hint1 hint2]
      ring
    -- Evaluate each of the 4 integrals using `K_corr_eq_mellin_inversion` at `σ = 2`!
    have hKinv : ∀ y : ℝ, 0 < y →
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, M t * (y : ℂ) ^ (-(⟨2, t⟩ : ℂ)) = K_corr g₁ g₂ y := by
      intro y hy
      have h := K_corr_eq_mellin_inversion hg₁ hg₂ hy (σ := 2)
      rw [show (1 : ℝ) - 2 = -1 by norm_num] at h
      exact h.symm
    have heval1 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, M t * (((Real.log q / 2 - (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) / 2 : ℝ) : ℂ))) =
        (((Real.log q / 2 - (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) / 2 : ℝ) : ℂ)) *
          K_corr g₁ g₂ 1 := by
      rw [integral_mul_const]
      have h1 := hKinv 1 zero_lt_one
      simp only [ofReal_one, one_cpow, mul_one] at h1
      set c₀ : ℂ := ((Real.log q / 2 - (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) / 2 : ℝ) : ℂ)
      calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((∫ t : ℝ, M t) * c₀)
          = c₀ * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, M t) := by ring
        _ = c₀ * K_corr g₁ g₂ 1 := by rw [h1]
    have heval2 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, M t * ((1 / 2 : ℂ) * ∫ x in Ioi (0 : ℝ),
          (exp (-(x : ℂ)) - exp (-(⟨2, t⟩ : ℂ) * (x : ℂ))) / ((1 - Real.exp (-x) : ℝ) : ℂ))) =
        (1 / 2 : ℂ) * ∫ x in Ioi (0 : ℝ),
          ((Real.exp (-x) : ℂ) * K_corr g₁ g₂ 1 - K_corr g₁ g₂ (Real.exp x)) /
            ((1 - Real.exp (-x) : ℝ) : ℂ) := by
      have hpull : (fun t : ℝ => M t * ((1 / 2 : ℂ) * ∫ x in Ioi (0 : ℝ),
          (exp (-(x : ℂ)) - exp (-(⟨2, t⟩ : ℂ) * (x : ℂ))) / ((1 - Real.exp (-x) : ℝ) : ℂ))) =
          fun t : ℝ => (1 / 2 : ℂ) * ∫ x in Ioi (0 : ℝ),
            M t * ((exp (-(x : ℂ)) - exp (-(⟨2, t⟩ : ℂ) * (x : ℂ))) / ((1 - Real.exp (-x) : ℝ) : ℂ)) := by
        ext t; rw [integral_const_mul]; ring
      rw [hpull, integral_const_mul, ← mul_assoc, mul_comm (((2 * Real.pi : ℝ) : ℂ)⁻¹), mul_assoc]
      congr 1
      rw [MeasureTheory.integral_integral_swap hFub2, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      change 0 < x at hx
      have h1 : (fun t : ℝ => M t * ((exp (-(x : ℂ)) - exp (-(⟨2, t⟩ : ℂ) * (x : ℂ))) /
          ((1 - Real.exp (-x) : ℝ) : ℂ))) =
          fun t : ℝ => (M t * exp (-(x : ℂ)) - M t * ((Real.exp x : ℝ) : ℂ) ^ (-(⟨2, t⟩ : ℂ))) /
            ((1 - Real.exp (-x) : ℝ) : ℂ) := by
        ext t
        rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
          ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
        have : (x : ℂ) * -(⟨2, t⟩ : ℂ) = -(⟨2, t⟩ : ℂ) * (x : ℂ) := by ring
        rw [this]; ring
      have hM_exp_int : Integrable (fun t : ℝ => M t * ((Real.exp x : ℝ) : ℂ) ^ (-(⟨2, t⟩ : ℂ))) := by
        refine hM_int.norm.mono' ?_ ?_
        · refine (hM_cont.mul ?_).aestronglyMeasurable
          have : (fun t : ℝ => ((Real.exp x : ℝ) : ℂ) ^ (-(⟨2, t⟩ : ℂ))) =
              fun t : ℝ => exp ((x : ℂ) * -(⟨2, t⟩ : ℂ)) := by
            ext t
            rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
              ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
          rw [this]; fun_prop
        · filter_upwards with t
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (Real.exp_pos x)]
          have hre : (-(⟨2, t⟩ : ℂ)).re = -2 := by simp
          rw [hre]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_exp hx.le) (by norm_num))
      rw [h1, integral_div, integral_sub (hM_int.mul_const _) hM_exp_int, integral_mul_const]
      have hK1 := hKinv 1 zero_lt_one
      simp only [ofReal_one, one_cpow, mul_one] at hK1
      have hKex := hKinv (Real.exp x) (Real.exp_pos x)
      rw [mul_div_assoc', mul_sub,
        show ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((∫ t : ℝ, M t) * exp (-(x : ℂ))) =
            exp (-(x : ℂ)) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, M t) by ring,
        hK1, hKex, Complex.ofReal_exp, ofReal_neg]
    have heval3 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, M t * ((χ (-1) / 2) * ∫ x in Ioi (0 : ℝ),
          exp (-(⟨2, t⟩ : ℂ) * (x : ℂ)) / ((1 + Real.exp (-x) : ℝ) : ℂ))) =
        (χ (-1) / 2) * ∫ x in Ioi (0 : ℝ),
          K_corr g₁ g₂ (Real.exp x) / ((1 + Real.exp (-x) : ℝ) : ℂ) := by
      have hpull : (fun t : ℝ => M t * ((χ (-1) / 2) * ∫ x in Ioi (0 : ℝ),
          exp (-(⟨2, t⟩ : ℂ) * (x : ℂ)) / ((1 + Real.exp (-x) : ℝ) : ℂ))) =
          fun t : ℝ => (χ (-1) / 2) * ∫ x in Ioi (0 : ℝ),
            M t * (exp (-(⟨2, t⟩ : ℂ) * (x : ℂ)) / ((1 + Real.exp (-x) : ℝ) : ℂ)) := by
        ext t; rw [integral_const_mul]; ring
      rw [hpull, integral_const_mul, ← mul_assoc, mul_comm (((2 * Real.pi : ℝ) : ℂ)⁻¹), mul_assoc]
      congr 1
      rw [MeasureTheory.integral_integral_swap hFub3, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      have h1 : (fun t : ℝ => M t * (exp (-(⟨2, t⟩ : ℂ) * (x : ℂ)) / ((1 + Real.exp (-x) : ℝ) : ℂ))) =
          fun t : ℝ => (M t * ((Real.exp x : ℝ) : ℂ) ^ (-(⟨2, t⟩ : ℂ))) / ((1 + Real.exp (-x) : ℝ) : ℂ) := by
        ext t
        rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
          ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
        have : (x : ℂ) * -(⟨2, t⟩ : ℂ) = -(⟨2, t⟩ : ℂ) * (x : ℂ) := by ring
        rw [this]; ring
      rw [h1, integral_div, mul_div_assoc', hKinv (Real.exp x) (Real.exp_pos x)]
    have heval4 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, M t * logDeriv (DirichletCharacter.LFunction χ) ⟨2, t⟩) =
        -(∑' p : ℕ, if p.Prime then ((Real.log p : ℝ) : ℂ) * ∑' j : ℕ,
          χ (p ^ (j + 1) : ℕ) * K_corr g₁ g₂ ((p : ℝ) ^ (j + 1)) else 0) := by
      -- Expand `logDeriv (LFunction χ) ⟨2, t⟩ = -∑' n, term n`
      have hld_series : ∀ t : ℝ, M t * logDeriv (DirichletCharacter.LFunction χ) ⟨2, t⟩ =
          -(∑' n : ℕ, if n = 0 then (0 : ℂ) else
            (χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) * (M t * (n : ℂ) ^ (-(⟨2, t⟩ : ℂ)))) := by
        intro t
        have hs : (1 : ℝ) < (⟨2, t⟩ : ℂ).re := by norm_num
        have heq : logDeriv (DirichletCharacter.LFunction χ) ⟨2, t⟩ =
            -LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) ⟨2, t⟩ := by
          rw [logDeriv_apply, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
            DirichletCharacter.LFunction_eq_LSeries χ hs]
          have hvm := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
          have hcongr : LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) ⟨2, t⟩ =
              LSeries ((fun n : ℕ => χ n) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) ⟨2, t⟩ :=
            LSeries_congr (fun {n} _ => rfl) ⟨2, t⟩
          rw [hcongr, hvm, neg_div, neg_neg]
        rw [heq, mul_neg, LSeries, ← tsum_mul_left]
        congr 1
        refine tsum_congr fun n => ?_
        unfold LSeries.term
        split_ifs with hn
        · simp
        · rw [Complex.cpow_neg, div_eq_mul_inv]; ring
      let F_term : ℕ → ℝ → ℂ := fun n t =>
        if n = 0 then 0 else (χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) * (M t * (n : ℂ) ^ (-(⟨2, t⟩ : ℂ)))
      have hF_int : ∀ n : ℕ, Integrable (F_term n) := by
        intro n
        by_cases hn : n = 0
        · simp [F_term, hn]
        · simp only [F_term, hn, ↓reduceIte]
          refine Integrable.const_mul ?_ _
          refine (hM_int.norm.mul_const ((n : ℝ) ^ (-2 : ℝ))).mono' ?_ ?_
          · refine (hM_cont.mul ?_).aestronglyMeasurable
            have : (fun t : ℝ => (n : ℂ) ^ (-(⟨2, t⟩ : ℂ))) =
                fun t : ℝ => exp (Complex.log (n : ℂ) * -(⟨2, t⟩ : ℂ)) := by
              ext t; exact Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn) _
            rw [this]; fun_prop
          · filter_upwards with t
            rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
            simp
      have hF_sum : Summable (fun n : ℕ => ∫ t : ℝ, ‖F_term n t‖) := by
        have hvm := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)
        rw [LSeriesSummable, ← summable_norm_iff] at hvm
        have hdom : Summable (fun n : ℕ =>
            (∫ t : ℝ, ‖M t‖) * ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖) :=
          hvm.mul_left _
        refine hdom.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
        by_cases hn : n = 0
        · simp [F_term, hn]
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
          have hbound : ∀ t : ℝ, ‖F_term n t‖ ≤
              ‖M t‖ * ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ := fun t => by
            simp only [F_term, hn, ↓reduceIte, LSeries.term, norm_mul, norm_div, Complex.norm_real]
            rw [Complex.norm_natCast_cpow_of_pos hn_pos, Complex.norm_natCast_cpow_of_pos hn_pos,
              show (-(⟨2, t⟩ : ℂ)).re = -2 by simp, show (2 : ℂ).re = 2 by simp,
              Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv]
            have hχ1 : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
            have hv0 : 0 ≤ ‖ArithmeticFunction.vonMangoldt n‖ := norm_nonneg _
            calc ‖χ n‖ * ‖ArithmeticFunction.vonMangoldt n‖ * (‖M t‖ / (n : ℝ) ^ (2 : ℝ))
                ≤ 1 * ‖ArithmeticFunction.vonMangoldt n‖ * (‖M t‖ / (n : ℝ) ^ (2 : ℝ)) := by
                  gcongr
              _ = ‖M t‖ * (‖ArithmeticFunction.vonMangoldt n‖ / (n : ℝ) ^ (2 : ℝ)) := by ring
          calc ∫ t : ℝ, ‖F_term n t‖
              ≤ ∫ t : ℝ, ‖M t‖ * ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ :=
                integral_mono (hF_int n).norm (hM_int.norm.mul_const _) hbound
            _ = (∫ t : ℝ, ‖M t‖) * ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ :=
                integral_mul_const _ _
      have hswap : ∫ t : ℝ, M t * logDeriv (DirichletCharacter.LFunction χ) ⟨2, t⟩ =
          -(∑' n : ℕ, ∫ t : ℝ, F_term n t) := by
        simp_rw [hld_series]
        rw [integral_neg, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
      rw [hswap, mul_neg, ← tsum_mul_left]
      congr 1
      have hterm_n : ∀ n : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F_term n t =
          if n = 0 then 0 else χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * K_corr g₁ g₂ n := by
        intro n
        by_cases hn : n = 0
        · simp [F_term, hn]
        · simp only [F_term, hn, ↓reduceIte, integral_const_mul]
          calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) * _)
              = (χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) *
                  (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, M t * (n : ℂ) ^ (-(⟨2, t⟩ : ℂ))) := by ring
            _ = χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * K_corr g₁ g₂ n := by
                have h := hKinv (n : ℝ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
                simpa using congrArg (fun z => χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * z) h
      simp_rw [hterm_n]
      -- Regroup the finitely supported sum over `n : ℕ` into `p.Prime` and `j : ℕ` (`n = p ^ (j + 1)`)!
      obtain ⟨Y₁, Y₂, _, _, hsupp⟩ := hg₁.K_corr_compact_support hg₂
      obtain ⟨B, hB⟩ := exists_nat_gt Y₂
      have hK_van : ∀ n : ℕ, B < n → K_corr g₁ g₂ n = 0 := fun n hn => by
        refine hsupp (n : ℝ) (Nat.cast_pos.mpr (by omega)) fun hmem => ?_
        have : (B : ℝ) < (n : ℝ) := by exact_mod_cast hn
        linarith [hmem.2]
      have hlhs_fin : (∑' n : ℕ, if n = 0 then (0 : ℂ) else
          χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * K_corr g₁ g₂ n) =
          ∑ n ∈ Finset.range (B + 1), if n = 0 then (0 : ℂ) else
            χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * K_corr g₁ g₂ n := by
        refine tsum_eq_sum fun n hn => ?_
        have hgt : B < n := by simp only [Finset.mem_range, not_lt] at hn; omega
        split_ifs
        · rfl
        · rw [hK_van n hgt, mul_zero]
      have hrhs_fin : (∑' p : ℕ, if p.Prime then ((Real.log p : ℝ) : ℂ) * ∑' j : ℕ,
          χ (p ^ (j + 1) : ℕ) * K_corr g₁ g₂ ((p : ℝ) ^ (j + 1)) else 0) =
          ∑ p ∈ Finset.range (B + 1), if p.Prime then ((Real.log p : ℝ) : ℂ) *
            ∑ j ∈ Finset.range (B + 1), χ (p ^ (j + 1) : ℕ) * K_corr g₁ g₂ ((p : ℝ) ^ (j + 1)) else 0 := by
        rw [tsum_eq_sum (s := Finset.range (B + 1))]
        · refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs with hp
          · congr 1
            refine tsum_eq_sum fun j hj => ?_
            have hgt : B < p ^ (j + 1) := by
              simp only [Finset.mem_range, not_lt] at hj
              calc B < j + 1 := by omega
                _ < 2 ^ (j + 1) := Nat.lt_two_pow_self
                _ ≤ p ^ (j + 1) := Nat.pow_le_pow_left hp.two_le _
            have h0 := hK_van (p ^ (j + 1)) hgt
            push_cast at h0
            rw [h0, mul_zero]
          · rfl
        · intro p hp
          split_ifs with hpr
          · have hall : ∀ j : ℕ, χ (p ^ (j + 1) : ℕ) * K_corr g₁ g₂ ((p : ℝ) ^ (j + 1)) = 0 := fun j => by
              have hpB : B < p := by simp only [Finset.mem_range, not_lt] at hp; omega
              have hgt : B < p ^ (j + 1) := lt_of_lt_of_le hpB (Nat.le_self_pow (Nat.succ_ne_zero j) p)
              have h0 := hK_van (p ^ (j + 1)) hgt
              push_cast at h0
              rw [h0, mul_zero]
            rw [tsum_congr hall, tsum_zero, mul_zero]
          · rfl
      rw [hlhs_fin, hrhs_fin]
      -- Match the two finite sums via `IsPrimePow` bijection `(p, j) ↦ p ^ (j + 1)`
      have hdouble : (∑ p ∈ Finset.range (B + 1), if p.Prime then ((Real.log p : ℝ) : ℂ) *
            ∑ j ∈ Finset.range (B + 1), χ (p ^ (j + 1) : ℕ) * K_corr g₁ g₂ ((p : ℝ) ^ (j + 1)) else 0) =
          ∑ pj ∈ (Finset.range (B + 1) ×ˢ Finset.range (B + 1)).filter (fun pj => pj.1.Prime ∧ pj.1 ^ (pj.2 + 1) ≤ B),
            ((Real.log pj.1 : ℝ) : ℂ) * χ (pj.1 ^ (pj.2 + 1) : ℕ) * K_corr g₁ g₂ ((pj.1 : ℝ) ^ (pj.2 + 1)) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.Prime
        · simp only [hp, true_and, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hle
          · ring
          · have h0 := hK_van (p ^ (j + 1)) (Nat.lt_of_not_ge hle)
            push_cast at h0
            rw [h0, mul_zero, mul_zero]
        · simp [hp]
      rw [hdouble]
      have hfilter : (∑ n ∈ Finset.range (B + 1), if n = 0 then (0 : ℂ) else
            χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * K_corr g₁ g₂ n) =
          ∑ n ∈ (Finset.range (B + 1)).filter IsPrimePow,
            χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * K_corr g₁ g₂ n := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hn : IsPrimePow n
        · have hn0 : n ≠ 0 := hn.ne_zero
          simp [hn, hn0]
        · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]
          simp [hn]
      rw [hfilter]
      have hminFac_pow : ∀ {p k : ℕ}, p.Prime → 0 < k → (p ^ k).minFac = p := by
        intro p k hp hk
        have hne1 : p ^ k ≠ 1 := by
          have : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk.ne'
          omega
        have hmp : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
        have hdvd : (p ^ k).minFac ∣ p := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
        exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp hdvd
      symm
      refine Finset.sum_nbij'
        (fun pj => pj.1 ^ (pj.2 + 1))
        (fun n => (n.minFac, n.factorization n.minFac - 1)) ?_ ?_ ?_ ?_ ?_
      · intro pj hpj
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpj ⊢
        exact ⟨by omega, hpj.2.1.prime.isPrimePow.pow (Nat.succ_ne_zero pj.2)⟩
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hn ⊢
        obtain ⟨p, k, hp_pr, hk_pos, rfl⟩ := hn.2
        have hp : p.Prime := hp_pr.nat_prime
        have hmf : (p ^ k).minFac = p := hminFac_pow hp hk_pos
        have hfac : (p ^ k).factorization p = k := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]
        rw [hmf, hfac, Nat.sub_add_cancel hk_pos]
        have hp_le : p ≤ p ^ k := Nat.le_self_pow hk_pos.ne' p
        have hk_lt : k < p ^ k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le k)
        exact ⟨⟨by omega, by omega⟩, hp, by omega⟩
      · intro pj hpj
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpj
        have hp := hpj.2.1
        have hmf : (pj.1 ^ (pj.2 + 1)).minFac = pj.1 := hminFac_pow hp (Nat.succ_pos _)
        have hfac : (pj.1 ^ (pj.2 + 1)).factorization pj.1 = pj.2 + 1 := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]
        exact Prod.ext hmf (by rw [hmf, hfac]; simp)
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_range] at hn
        obtain ⟨p, k, hp_pr, hk_pos, rfl⟩ := hn.2
        have hp : p.Prime := hp_pr.nat_prime
        have hmf : (p ^ k).minFac = p := hminFac_pow hp hk_pos
        have hfac : (p ^ k).factorization p = k := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]
        rw [hmf, hfac, Nat.sub_add_cancel hk_pos]
      · intro pj hpj
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpj
        have hp := hpj.2.1
        rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _),
          ArithmeticFunction.vonMangoldt_apply_prime hp]
        push_cast; ring
    rw [hsplit, heval1, heval2, heval3, heval4]
    ring
  -- Combine `hI_eval hf₁ hf₂` and `star (hI_eval hf₂ hf₁)`!
  have h1 := hI_eval hf₁ hf₂
  have h2 := hI_eval hf₂ hf₁
  have hχm1_star : star (χ (-1)) = χ (-1) := by
    rcases χ.even_or_odd with hev | hodd
    · rw [show χ (-1) = 1 from hev]; simp
    · rw [show χ (-1) = -1 from hodd]; simp
  have hint_same_int : ∀ {g₁ g₂ : ℝ → ℂ}, IsStepProfile g₁ → IsStepProfile g₂ →
      IntegrableOn (fun x : ℝ =>
        ((Real.exp (-x) : ℂ) * K_corr g₁ g₂ 1 - K_corr g₁ g₂ (Real.exp x)) /
          ((1 - Real.exp (-x) : ℝ) : ℂ)) (Ioi 0) := by
    intro g₁ g₂ hg₁ hg₂
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit, integrableOn_union]
    obtain ⟨L, hL_pos, hLip⟩ := hg₁.K_corr_lipschitz_at_one hg₂
    constructor
    · refine (integrableOn_const (C := 2 * (‖K_corr g₁ g₂ 1‖ + L))
        (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        refine ContinuousOn.div ?_ (by fun_prop) fun x hx =>
          ofReal_ne_zero.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx.1))).ne'
        refine ContinuousOn.sub (by fun_prop) ?_
        exact (hg₁.continuousOn_K_corr hg₂).comp (by fun_prop) (fun x _ => Real.exp_pos x)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hx0 : 0 < x := hx.1
        have hden_pos : 0 < 1 - Real.exp (-x) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx0))
        have h1me : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
        have hK_lip : ‖K_corr g₁ g₂ (Real.exp x) - K_corr g₁ g₂ 1‖ ≤ L * x := hLip x hx0.le
        have hnum : ‖(Real.exp (-x) : ℂ) * K_corr g₁ g₂ 1 - K_corr g₁ g₂ (Real.exp x)‖ ≤
            (‖K_corr g₁ g₂ 1‖ + L) * x := by
          have heq : (Real.exp (-x) : ℂ) * K_corr g₁ g₂ 1 - K_corr g₁ g₂ (Real.exp x) =
              -((1 - Real.exp (-x) : ℝ) : ℂ) * K_corr g₁ g₂ 1 -
                (K_corr g₁ g₂ (Real.exp x) - K_corr g₁ g₂ 1) := by push_cast; ring
          rw [heq]
          calc ‖-((1 - Real.exp (-x) : ℝ) : ℂ) * K_corr g₁ g₂ 1 -
                  (K_corr g₁ g₂ (Real.exp x) - K_corr g₁ g₂ 1)‖
              ≤ ‖-((1 - Real.exp (-x) : ℝ) : ℂ) * K_corr g₁ g₂ 1‖ +
                  ‖K_corr g₁ g₂ (Real.exp x) - K_corr g₁ g₂ 1‖ := norm_sub_le _ _
            _ = (1 - Real.exp (-x)) * ‖K_corr g₁ g₂ 1‖ +
                  ‖K_corr g₁ g₂ (Real.exp x) - K_corr g₁ g₂ 1‖ := by
                rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
            _ ≤ x * ‖K_corr g₁ g₂ 1‖ + L * x :=
                add_le_add (mul_le_mul_of_nonneg_right h1me (norm_nonneg _)) hK_lip
            _ = (‖K_corr g₁ g₂ 1‖ + L) * x := by ring
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
        calc ‖(Real.exp (-x) : ℂ) * K_corr g₁ g₂ 1 - K_corr g₁ g₂ (Real.exp x)‖ / (1 - Real.exp (-x))
            ≤ ((‖K_corr g₁ g₂ 1‖ + L) * x) / (x / 2) :=
              div_le_div₀ (by positivity) hnum (half_pos hx0) (half_le_one_sub_exp_neg hx0.le hx.2)
          _ = 2 * (‖K_corr g₁ g₂ 1‖ + L) := by field_simp [hx0.ne']
    · obtain ⟨Y₁, Y₂, _, _, hsupp⟩ := hg₁.K_corr_compact_support hg₂
      let R : ℝ := max 1 (Real.log (max Y₂ 1) + 1)
      have hcontK : ContinuousOn (fun x : ℝ => ‖K_corr g₁ g₂ (Real.exp x)‖) (Icc 1 R) :=
        ((hg₁.continuousOn_K_corr hg₂).comp (by fun_prop) (fun x _ => Real.exp_pos x)).norm
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontK
      have hdom : IntegrableOn (fun x : ℝ =>
          2 * ‖K_corr g₁ g₂ 1‖ * Real.exp (-1 * x) +
            Set.indicator (Ioc 1 R) (fun _ => 2 * max M 0) x) (Ioi 1) := by
        refine ((integrableOn_exp_mul_Ioi (by norm_num) 1).const_mul _).add ?_
        change IntegrableOn (Set.indicator (Ioc 1 R) (fun _ => 2 * max M 0)) (Ioi 1)
        rw [integrableOn_indicator_iff measurableSet_Ioc]
        exact integrableOn_const (hs := (measure_mono Set.inter_subset_left |>.trans_lt measure_Ioc_lt_top).ne)
      refine hdom.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine ContinuousOn.div ?_ (by fun_prop) fun x hx =>
          ofReal_ne_zero.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (zero_lt_one.trans hx)))).ne'
        refine ContinuousOn.sub (by fun_prop) ?_
        exact (hg₁.continuousOn_K_corr hg₂).comp (by fun_prop) (fun x _ => Real.exp_pos x)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        change 1 < x at hx
        have hden_ge : (1 : ℝ) / 2 ≤ 1 - Real.exp (-x) := by
          have := half_le_one_sub_exp_neg zero_le_one le_rfl
          linarith [Real.exp_le_exp.mpr (neg_le_neg hx.le)]
        have hden_pos : 0 < 1 - Real.exp (-x) := by linarith
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
        have hK_bd : ‖K_corr g₁ g₂ (Real.exp x)‖ ≤ Set.indicator (Ioc 1 R) (fun _ => max M 0) x := by
          by_cases hxR : x ≤ R
          · rw [Set.indicator_of_mem (show x ∈ Ioc 1 R from ⟨hx, hxR⟩)]
            have h := hM x ⟨hx.le, hxR⟩
            rw [Real.norm_of_nonneg (norm_nonneg _)] at h
            exact h.trans (le_max_left _ _)
          · push Not at hxR
            rw [Set.indicator_of_notMem (fun h => not_le_of_gt hxR h.2)]
            have hY2 : Y₂ < Real.exp x := by
              have h1 : Real.log (max Y₂ 1) < x :=
                lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hxR.le)
              calc Y₂ ≤ max Y₂ 1 := le_max_left _ _
                _ = Real.exp (Real.log (max Y₂ 1)) :=
                    (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).symm
                _ < Real.exp x := Real.exp_lt_exp.mpr h1
            rw [hsupp (Real.exp x) (Real.exp_pos x) (fun h => not_lt_of_ge h.2 hY2), norm_zero]
        have hnum : ‖(Real.exp (-x) : ℂ) * K_corr g₁ g₂ 1 - K_corr g₁ g₂ (Real.exp x)‖ ≤
            ‖K_corr g₁ g₂ 1‖ * Real.exp (-1 * x) + Set.indicator (Ioc 1 R) (fun _ => max M 0) x := by
          calc ‖(Real.exp (-x) : ℂ) * K_corr g₁ g₂ 1 - K_corr g₁ g₂ (Real.exp x)‖
              ≤ ‖(Real.exp (-x) : ℂ) * K_corr g₁ g₂ 1‖ + ‖K_corr g₁ g₂ (Real.exp x)‖ := norm_sub_le _ _
            _ = ‖K_corr g₁ g₂ 1‖ * Real.exp (-1 * x) + ‖K_corr g₁ g₂ (Real.exp x)‖ := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
                  show -1 * x = -x by ring]; ring
            _ ≤ _ := add_le_add le_rfl hK_bd
        calc ‖(Real.exp (-x) : ℂ) * K_corr g₁ g₂ 1 - K_corr g₁ g₂ (Real.exp x)‖ / (1 - Real.exp (-x))
            ≤ (‖K_corr g₁ g₂ 1‖ * Real.exp (-1 * x) + Set.indicator (Ioc 1 R) (fun _ => max M 0) x) /
                (1 / 2) :=
              div_le_div₀ (add_nonneg (by positivity)
                (Set.indicator_nonneg (fun _ _ => le_max_right _ _) _)) hnum (by norm_num) hden_ge
          _ = 2 * ‖K_corr g₁ g₂ 1‖ * Real.exp (-1 * x) +
                Set.indicator (Ioc 1 R) (fun _ => 2 * max M 0) x := by
              by_cases hxR : x ∈ Ioc 1 R <;> simp [Set.indicator, hxR] <;> ring
  have hint_sum_int : ∀ {g₁ g₂ : ℝ → ℂ}, IsStepProfile g₁ → IsStepProfile g₂ →
      IntegrableOn (fun x : ℝ => K_corr g₁ g₂ (Real.exp x) / ((1 + Real.exp (-x) : ℝ) : ℂ)) (Ioi 0) := by
    intro g₁ g₂ hg₁ hg₂
    obtain ⟨Y₁, Y₂, _, _, hsupp⟩ := hg₁.K_corr_compact_support hg₂
    let R : ℝ := max 1 (Real.log (max Y₂ 1) + 1)
    have hcontK : ContinuousOn (fun x : ℝ => ‖K_corr g₁ g₂ (Real.exp x)‖) (Icc 0 R) :=
      ((hg₁.continuousOn_K_corr hg₂).comp (by fun_prop) (fun x _ => Real.exp_pos x)).norm
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontK
    have hdom : IntegrableOn (Set.indicator (Ioc 0 R) (fun _ => max M 0)) (Ioi 0) := by
      rw [integrableOn_indicator_iff measurableSet_Ioc]
      exact integrableOn_const (hs := (measure_mono Set.inter_subset_left |>.trans_lt measure_Ioc_lt_top).ne)
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact ContinuousOn.div ((hg₁.continuousOn_K_corr hg₂).comp (by fun_prop)
        (fun x _ => Real.exp_pos x)) (by fun_prop) fun x _ => ofReal_ne_zero.mpr (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      change 0 < x at hx
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      by_cases hxR : x ≤ R
      · rw [Set.indicator_of_mem (show x ∈ Ioc 0 R from ⟨hx, hxR⟩)]
        have h := hM x ⟨hx.le, hxR⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h
        calc ‖K_corr g₁ g₂ (Real.exp x)‖ / (1 + Real.exp (-x))
            ≤ ‖K_corr g₁ g₂ (Real.exp x)‖ := div_le_self (norm_nonneg _) (by linarith [Real.exp_pos (-x)])
          _ ≤ max M 0 := h.trans (le_max_left _ _)
      · push Not at hxR
        rw [Set.indicator_of_notMem (fun h => not_le_of_gt hxR h.2)]
        have hY2 : Y₂ < Real.exp x := by
          have h1 : Real.log (max Y₂ 1) < x :=
            lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hxR.le)
          calc Y₂ ≤ max Y₂ 1 := le_max_left _ _
            _ = Real.exp (Real.log (max Y₂ 1)) :=
                (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).symm
            _ < Real.exp x := Real.exp_lt_exp.mpr h1
        rw [hsupp (Real.exp x) (Real.exp_pos x) (fun h => not_lt_of_ge h.2 hY2), norm_zero, zero_div]
  -- Now simplify `(1 / 2) * (I_mellin χ f₁ f₂ + star (I_mellin χ f₂ f₁))` term by term!
  rw [h1, h2]
  have hstar_term :
      star ((((Real.log q / 2 - (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) / 2 : ℝ) : ℂ)) *
          K_corr f₂ f₁ 1 +
        (1 / 2 : ℂ) * (∫ x in Ioi (0 : ℝ),
          ((Real.exp (-x) : ℂ) * K_corr f₂ f₁ 1 - K_corr f₂ f₁ (Real.exp x)) /
            ((1 - Real.exp (-x) : ℝ) : ℂ)) -
        (χ (-1) / 2) * (∫ x in Ioi (0 : ℝ),
          K_corr f₂ f₁ (Real.exp x) / ((1 + Real.exp (-x) : ℝ) : ℂ)) -
        (∑' p : ℕ, if p.Prime then ((Real.log p : ℝ) : ℂ) * ∑' j : ℕ,
          χ (p ^ (j + 1) : ℕ) * K_corr f₂ f₁ ((p : ℝ) ^ (j + 1)) else 0)) =
      (((Real.log q / 2 - (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) / 2 : ℝ) : ℂ)) *
          K_corr f₁ f₂ 1 +
        (1 / 2 : ℂ) * (∫ x in Ioi (0 : ℝ),
          ((Real.exp (-x) : ℂ) * K_corr f₁ f₂ 1 - star (K_corr f₂ f₁ (Real.exp x))) /
            ((1 - Real.exp (-x) : ℝ) : ℂ)) -
        (χ (-1) / 2) * (∫ x in Ioi (0 : ℝ),
          star (K_corr f₂ f₁ (Real.exp x)) / ((1 + Real.exp (-x) : ℝ) : ℂ)) -
        (∑' p : ℕ, if p.Prime then ((Real.log p : ℝ) : ℂ) * ∑' j : ℕ,
          star (χ (p ^ (j + 1) : ℕ) * K_corr f₂ f₁ ((p : ℝ) ^ (j + 1))) else 0) := by
    rw [star_sub, star_sub, star_add]
    congr 1
    · congr 1
      · congr 1
        · rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, K_corr_one_conj_symm]
        · rw [star_mul', show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp, Complex.star_def, ← integral_conj]
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
          rw [map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
            ← Complex.star_def, K_corr_one_conj_symm]
      · rw [star_mul', show star (χ (-1) / 2) = χ (-1) / 2 by
            rw [Complex.star_def, map_div₀, map_ofNat, ← Complex.star_def, hχm1_star],
          Complex.star_def, ← integral_conj]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
        rw [map_div₀, Complex.conj_ofReal, ← Complex.star_def]
    · rw [Complex.star_def, Complex.conj_tsum]
      refine tsum_congr fun p => ?_
      split_ifs
      · rw [map_mul, Complex.conj_ofReal, Complex.conj_tsum]
      · simp
  rw [hstar_term]
  -- Combine the two Gauss integrals into `archSameInner`, two parity integrals into `archSumInner`,
  -- and two prime sums!
  have hsame_comb :
      (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (∫ x in Ioi (0 : ℝ),
        ((Real.exp (-x) : ℂ) * K_corr f₁ f₂ 1 - K_corr f₁ f₂ (Real.exp x)) /
          ((1 - Real.exp (-x) : ℝ) : ℂ))) +
      (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (∫ x in Ioi (0 : ℝ),
        ((Real.exp (-x) : ℂ) * K_corr f₁ f₂ 1 - star (K_corr f₂ f₁ (Real.exp x))) /
          ((1 - Real.exp (-x) : ℝ) : ℂ))) =
      (1 / 2 : ℂ) * (∫ x in Ioi (0 : ℝ),
        ((Real.exp (-x) : ℂ) * K_corr f₁ f₂ 1 -
          (1 / 2 : ℂ) * (K_corr f₁ f₂ (Real.exp x) + star (K_corr f₂ f₁ (Real.exp x)))) /
        ((1 - Real.exp (-x) : ℝ) : ℂ)) := by
    have h2conj : IntegrableOn (fun x : ℝ =>
        ((Real.exp (-x) : ℂ) * K_corr f₁ f₂ 1 - star (K_corr f₂ f₁ (Real.exp x))) /
          ((1 - Real.exp (-x) : ℝ) : ℂ)) (Ioi 0) := by
      have hc := Complex.conjCLE.toContinuousLinearMap.integrable_comp (hint_same_int hf₂ hf₁)
      refine hc.congr ?_
      filter_upwards with x
      change (starRingEnd ℂ) (((Real.exp (-x) : ℂ) * K_corr f₂ f₁ 1 - K_corr f₂ f₁ (Real.exp x)) /
        ((1 - Real.exp (-x) : ℝ) : ℂ)) = _
      rw [map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        ← Complex.star_def, K_corr_one_conj_symm]
    rw [← mul_add, ← mul_add, ← integral_add (hint_same_int hf₁ hf₂) h2conj, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  have hsum_comb :
      (1 / 2 : ℂ) * ((χ (-1) / 2) * (∫ x in Ioi (0 : ℝ),
        K_corr f₁ f₂ (Real.exp x) / ((1 + Real.exp (-x) : ℝ) : ℂ))) +
      (1 / 2 : ℂ) * ((χ (-1) / 2) * (∫ x in Ioi (0 : ℝ),
        star (K_corr f₂ f₁ (Real.exp x)) / ((1 + Real.exp (-x) : ℝ) : ℂ))) =
      (χ (-1) / 2) * archSumInner f₁ f₂ := by
    have h2conj : IntegrableOn (fun x : ℝ =>
        star (K_corr f₂ f₁ (Real.exp x)) / ((1 + Real.exp (-x) : ℝ) : ℂ)) (Ioi 0) := by
      have hc := Complex.conjCLE.toContinuousLinearMap.integrable_comp (hint_sum_int hf₂ hf₁)
      refine hc.congr ?_
      filter_upwards with x
      change (starRingEnd ℂ) (K_corr f₂ f₁ (Real.exp x) / ((1 + Real.exp (-x) : ℝ) : ℂ)) = _
      rw [map_div₀, Complex.conj_ofReal, ← Complex.star_def]
    unfold archSumInner
    rw [show (1 / 2 : ℂ) * ((χ (-1) / 2) * (∫ x in Ioi (0 : ℝ),
          K_corr f₁ f₂ (Real.exp x) / ((1 + Real.exp (-x) : ℝ) : ℂ))) +
        (1 / 2 : ℂ) * ((χ (-1) / 2) * (∫ x in Ioi (0 : ℝ),
          star (K_corr f₂ f₁ (Real.exp x)) / ((1 + Real.exp (-x) : ℝ) : ℂ))) =
        (χ (-1) / 2) * ((1 / 2 : ℂ) * ((∫ x in Ioi (0 : ℝ),
          K_corr f₁ f₂ (Real.exp x) / ((1 + Real.exp (-x) : ℝ) : ℂ)) +
          ∫ x in Ioi (0 : ℝ),
          star (K_corr f₂ f₁ (Real.exp x)) / ((1 + Real.exp (-x) : ℝ) : ℂ))) by ring,
      ← integral_add (hint_sum_int hf₁ hf₂) h2conj, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  have hprime_comb :
      (1 / 2 : ℂ) * (∑' p : ℕ, if p.Prime then ((Real.log p : ℝ) : ℂ) * ∑' j : ℕ,
          χ (p ^ (j + 1) : ℕ) * K_corr f₁ f₂ ((p : ℝ) ^ (j + 1)) else 0) +
      (1 / 2 : ℂ) * (∑' p : ℕ, if p.Prime then ((Real.log p : ℝ) : ℂ) * ∑' j : ℕ,
          star (χ (p ^ (j + 1) : ℕ) * K_corr f₂ f₁ ((p : ℝ) ^ (j + 1))) else 0) =
      ∑' p : ℕ, if p.Prime then ((Real.log p : ℝ) : ℂ) * ∑' j : ℕ, (1 / 2 : ℂ) *
        (χ (p ^ (j + 1) : ℕ) * K_corr f₁ f₂ ((p : ℝ) ^ (j + 1)) +
         star (χ (p ^ (j + 1) : ℕ) * K_corr f₂ f₁ ((p : ℝ) ^ (j + 1)))) else 0 := by
    obtain ⟨B₁, hB₁⟩ := hf₁.K_corr_pow_eventually_zero hf₂
    obtain ⟨B₂, hB₂⟩ := hf₂.K_corr_pow_eventually_zero hf₁
    have hs1 : Summable (fun p : ℕ => if p.Prime then ((Real.log p : ℝ) : ℂ) * ∑' j : ℕ,
        χ (p ^ (j + 1) : ℕ) * K_corr f₁ f₂ ((p : ℝ) ^ (j + 1)) else 0) := by
      refine summable_of_ne_finset_zero (s := Finset.range (B₁ + 1)) fun p hp => ?_
      split_ifs with hpr
      · have hpB : B₁ < p := by simp only [Finset.mem_range, not_lt] at hp; omega
        have hall : ∀ j : ℕ, χ (p ^ (j + 1) : ℕ) * K_corr f₁ f₂ ((p : ℝ) ^ (j + 1)) = 0 := fun j => by
          rw [hB₁ p j hpr.two_le (lt_of_lt_of_le hpB (Nat.le_self_pow (Nat.succ_ne_zero j) p)), mul_zero]
        rw [tsum_congr hall, tsum_zero, mul_zero]
      · rfl
    have hs2 : Summable (fun p : ℕ => if p.Prime then ((Real.log p : ℝ) : ℂ) * ∑' j : ℕ,
        star (χ (p ^ (j + 1) : ℕ) * K_corr f₂ f₁ ((p : ℝ) ^ (j + 1))) else 0) := by
      refine summable_of_ne_finset_zero (s := Finset.range (B₂ + 1)) fun p hp => ?_
      split_ifs with hpr
      · have hpB : B₂ < p := by simp only [Finset.mem_range, not_lt] at hp; omega
        have hall : ∀ j : ℕ, star (χ (p ^ (j + 1) : ℕ) * K_corr f₂ f₁ ((p : ℝ) ^ (j + 1))) = 0 := fun j => by
          rw [hB₂ p j hpr.two_le (lt_of_lt_of_le hpB (Nat.le_self_pow (Nat.succ_ne_zero j) p)), mul_zero, star_zero]
        rw [tsum_congr hall, tsum_zero, mul_zero]
      · rfl
    rw [← mul_add, ← hs1.tsum_add hs2, ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    split_ifs with hp
    · have hsj1 : Summable (fun j : ℕ => χ (p ^ (j + 1) : ℕ) * K_corr f₁ f₂ ((p : ℝ) ^ (j + 1))) := by
        refine summable_of_ne_finset_zero (s := Finset.range (B₁ + 1)) fun j hj => ?_
        have hjB : B₁ < j + 1 := by simp only [Finset.mem_range, not_lt] at hj; omega
        rw [hB₁ p j hp.two_le (lt_of_lt_of_le (lt_trans hjB Nat.lt_two_pow_self)
          (Nat.pow_le_pow_left hp.two_le _)), mul_zero]
      have hsj2 : Summable (fun j : ℕ => star (χ (p ^ (j + 1) : ℕ) * K_corr f₂ f₁ ((p : ℝ) ^ (j + 1)))) := by
        refine summable_of_ne_finset_zero (s := Finset.range (B₂ + 1)) fun j hj => ?_
        have hjB : B₂ < j + 1 := by simp only [Finset.mem_range, not_lt] at hj; omega
        rw [hB₂ p j hp.two_le (lt_of_lt_of_le (lt_trans hjB Nat.lt_two_pow_self)
          (Nat.pow_le_pow_left hp.two_le _)), mul_zero, star_zero]
      rw [← mul_add, ← hsj1.tsum_add hsj2, ← mul_assoc, mul_comm (1 / 2 : ℂ), mul_assoc, ← tsum_mul_left]
    · simp
  unfold archSameInner
  have hconst_cast : (((Real.log q / 2 - (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) / 2 : ℝ) : ℂ)) =
      ((Real.log q / 2 : ℝ) : ℂ) - (1 / 2 : ℂ) * ((Real.eulerMascheroniConstant + Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hconst_cast]
  linear_combination -hsame_comb + hsum_comb + hprime_comb

/-- **Exact Mellin identity for the rational scalar energy `W_Q_inner`** (`q = 1`, `χ = 1`). -/
theorem W_Q_inner_eq_mellin {f₁ f₂ : ℝ → ℂ} (hf₁ : IsStepProfile f₁) (hf₂ : IsStepProfile f₂) :
    W_Q_inner f₁ f₂ =
      (1 / 2 : ℂ) * (H_mellin f₁ 0 * star (H_mellin f₂ 1) + H_mellin f₁ 1 * star (H_mellin f₂ 0)) +
      (1 / 2 : ℂ) * (I_mellin (1 : DirichletCharacter ℂ 1) f₁ f₂ +
        star (I_mellin (1 : DirichletCharacter ℂ 1) f₂ f₁)) := by
  have hm := mellin_energy_identity (1 : DirichletCharacter ℂ 1) hf₁ hf₂
  have h1m1 : (1 : DirichletCharacter ℂ 1) (-1) = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  have h1p : ∀ (p j : ℕ), (1 : DirichletCharacter ℂ 1) (p ^ (j + 1) : ℕ) = 1 := fun _ _ =>
    MulChar.one_apply (isUnit_of_subsingleton _)
  simp only [Nat.cast_one, Real.log_one, zero_div, ofReal_zero, zero_mul, add_zero, h1m1, h1p,
    one_mul] at hm
  unfold W_Q_inner A_real_inner C_p0_inner
  rw [H_mellin_zero, H_mellin_one, H_mellin_zero, H_mellin_one]
  linear_combination hm

/-- **Exact Mellin identity for `W_inner` on the trivial character `χ = 1`**. -/
theorem W_inner_char_eq_mellin_one (F : CyclotomicFieldData)
    {f₁ f₂ : ℝ → ℂ} (hf₁ : IsStepProfile f₁) (hf₂ : IsStepProfile f₂) :
    W_inner F (charProfile F 1 f₁) (charProfile F 1 f₂) / (Fintype.card F.G : ℂ) =
      (1 / 2 : ℂ) * (H_mellin f₁ 0 * star (H_mellin f₂ 1) + H_mellin f₁ 1 * star (H_mellin f₂ 0)) +
      (1 / 2 : ℂ) * (I_mellin (1 : DirichletCharacter ℂ 1) f₁ f₂ +
        star (I_mellin (1 : DirichletCharacter ℂ 1) f₂ f₁)) := by
  have hcp : ∀ f : ℝ → ℂ, charProfile F 1 f = fun _ => f := fun f => by
    ext g u
    simp [charProfile, MulChar.one_apply (F.ρ g).isUnit]
  rw [hcp f₁, hcp f₂, W_inner_const F hf₁ hf₂,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr F.card_G_pos.ne')]
  exact W_Q_inner_eq_mellin hf₁ hf₂

/-- **Exact Mellin identity for `W_inner` on a nontrivial character `χ ≠ 1` mod `F.M`**. -/
theorem W_inner_char_eq_mellin_ne_one (F : CyclotomicFieldData) {χ : DirichletCharacter ℂ F.M}
    (hχ : χ ≠ 1) {f₁ f₂ : ℝ → ℂ} (hf₁ : IsStepProfile f₁) (hf₂ : IsStepProfile f₂) :
    W_inner F (charProfile F χ f₁) (charProfile F χ f₂) / (Fintype.card F.G : ℂ) =
      (1 / 2 : ℂ) * (I_mellin χ f₁ f₂ + star (I_mellin χ f₂ f₁)) := by
  have he_ne : (Fintype.card F.G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr F.card_G_pos.ne'
  have hsum_char_zero : ∑ g : F.G, star (χ (F.ρ g)) = 0 := by
    have hsum_h : ∑ h : (ZMod F.M)ˣ, χ h = 0 := by
      have hall := χ.sum_eq_zero_of_ne_one hχ
      rw [← hall]; symm
      calc ∑ a : ZMod F.M, χ a
          = ∑ a ∈ Finset.univ.filter (fun a : ZMod F.M => IsUnit a), χ a := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs with ha
            · rfl
            · exact MulChar.map_nonunit _ ha
        _ = ∑ h : (ZMod F.M)ˣ, χ h := by
            refine Finset.sum_bij (fun a ha => (Finset.mem_filter.mp ha).2.unit)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => by simpa using congrArg Units.val h)
              (fun h _ => ⟨(h : ZMod F.M), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.isUnit⟩, Units.ext rfl⟩)
              (fun _ _ => by simp)
    have hfib : (∑ g : F.G, χ (F.ρ g)) * ((F.M - 1 : ℕ) : ℂ) =
        (Fintype.card F.G : ℂ) * ∑ h : (ZMod F.M)ˣ, χ h := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod F.M)ˣ))
        (g := fun g : F.G => F.ρ g) (fun _ _ => Finset.mem_univ _), Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2]),
        Finset.sum_const, nsmul_eq_mul, mul_right_comm, F.card_fiber h]
    have hM1_ne : ((F.M - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := F.M_ge_three; omega)
    have hsum_g0 : ∑ g : F.G, χ (F.ρ g) = 0 := by
      rw [hsum_h, mul_zero] at hfib
      exact (mul_eq_zero.mp hfib).resolve_right hM1_ne
    rw [← star_sum, hsum_g0, star_zero]
  have hB0 : ∀ f : ℝ → ℂ, ∑ g : F.G, B_int (charProfile F χ f g) = 0 := fun f => by
    have h : ∀ g : F.G, B_int (charProfile F χ f g) = star (χ (F.ρ g)) * B_int f := fun g => by
      unfold B_int charProfile
      simp_rw [mul_div_assoc]
      exact integral_const_mul _ _
    simp_rw [h, ← Finset.sum_mul, hsum_char_zero, zero_mul]
  have hR0 : ∀ f : ℝ → ℂ, ∑ g : F.G, R_int (charProfile F χ f g) = 0 := fun f => by
    have h : ∀ g : F.G, R_int (charProfile F χ f g) = star (χ (F.ρ g)) * R_int f := fun g => by
      unfold R_int charProfile
      simp_rw [mul_div_assoc]
      exact integral_const_mul _ _
    simp_rw [h, ← Finset.sum_mul, hsum_char_zero, zero_mul]
  have hW_split : W_inner F (charProfile F χ f₁) (charProfile F χ f₂) / (Fintype.card F.G : ℂ) =
      A_Gamma_inner F (charProfile F χ f₁) (charProfile F χ f₂) / (Fintype.card F.G : ℂ) +
      (((D_E F / 2 : ℝ) : ℂ) * (∑ g : F.G, K_corr (charProfile F χ f₁ g) (charProfile F χ f₂ g) 1) /
          (Fintype.card F.G : ℂ) -
        C_slot_inner F (charProfile F χ f₁) (charProfile F χ f₂) / (Fintype.card F.G : ℂ)) := by
    unfold W_inner
    rw [hB0 f₁, hR0 f₁, hB0 f₂, hR0 f₂]
    ring
  rw [hW_split, A_Gamma_inner_charProfile F χ f₁ f₂, finite_contact_identity F χ hf₁ hf₂]
  simp only [hχ, ↓reduceIte, primCharVal]
  have hχm1 : χ ((-1 : (ZMod F.M)ˣ) : ZMod F.M) = χ (-1 : ZMod F.M) := by simp
  rw [hχm1]
  have hm := mellin_energy_identity χ hf₁ hf₂
  linear_combination hm

/-! ## Section 4: Abel-Summation Bounds & Dirichlet Zero-Free Strip -/

lemma continuousAt_ofReal_cpow_const_pos {t : ℝ} (ht : 0 < t) (p : ℂ) :
    ContinuousAt (fun u : ℝ => (u : ℂ) ^ p) t := by
  have hev : (fun u : ℝ => (u : ℂ) ^ p) =ᶠ[𝓝 t] fun u : ℝ => exp ((Real.log u : ℂ) * p) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'), ← Complex.ofReal_log hu.le]
  exact ContinuousAt.congr
    (((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht.ne')).mul continuousAt_const).cexp)
    hev.symm

lemma hasDerivAt_ofReal_cpow_const_pos {t : ℝ} (ht : 0 < t) (p : ℂ) :
    HasDerivAt (fun u : ℝ => (u : ℂ) ^ p) (p * (t : ℂ) ^ (p - 1)) t := by
  have hev : (fun u : ℝ => (u : ℂ) ^ p) =ᶠ[𝓝 t] fun u : ℝ => exp ((Real.log u : ℂ) * p) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'), ← Complex.ofReal_log hu.le]
  have hd : HasDerivAt (fun u : ℝ => exp ((Real.log u : ℂ) * p))
      (exp ((Real.log t : ℂ) * p) * (((t⁻¹ : ℝ) : ℂ) * p)) t :=
    (((Real.hasDerivAt_log ht.ne').ofReal_comp).mul_const p).cexp
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  have hcp : exp ((Real.log t : ℂ) * p) = (t : ℂ) ^ p := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'), Complex.ofReal_log ht.le]
  rw [hcp]
  have hsub : (t : ℂ) ^ (p - 1) = (t : ℂ) ^ p * (t : ℂ) ^ (-1 : ℂ) := by
    rw [← Complex.cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'), sub_eq_add_neg]
  rw [hsub, Complex.cpow_neg_one, ofReal_inv]
  ring

/-- Partial sum `S_χ(t) = ∑_{1 ≤ k ≤ ⌊t⌋₊} χ(k)` for a Dirichlet character `χ`. -/
def charPartialSum {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k

/-- Partial sums of a nontrivial Dirichlet character mod `q` are uniformly bounded by `q`. -/
lemma norm_charPartialSum_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (t : ℝ) :
    ‖charPartialSum χ t‖ ≤ (q : ℝ) := by
  have hq_pos : 0 < q := NeZero.pos q
  have hblock : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 (q * m), χ k = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hqm : q * (m + 1) = q * m + q := by ring
      have hdisj : Disjoint (Finset.Icc 1 (q * m)) (Finset.Icc (q * m + 1) (q * (m + 1))) :=
        Finset.disjoint_left.mpr fun k h1 h2 => by
          simp only [Finset.mem_Icc] at h1 h2; omega
      have hunion : Finset.Icc 1 (q * (m + 1)) =
          Finset.Icc 1 (q * m) ∪ Finset.Icc (q * m + 1) (q * (m + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      rw [hunion, Finset.sum_union hdisj, ih, zero_add]
      have hbij : ∑ k ∈ Finset.Icc (q * m + 1) (q * (m + 1)), χ k = ∑ a : ZMod q, χ a := by
        refine Finset.sum_bij (fun k _ => (k : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_Icc] at hk₁ hk₂
          have hmod := (ZMod.natCast_eq_natCast_iff' k₁ k₂ q).mp heq
          have h1 : k₁ - (q * m + 1) < q := by omega
          have h2 : k₂ - (q * m + 1) < q := by omega
          have hsub1 : k₁ % q = (k₁ - (q * m + 1) + 1) % q := by
            have : k₁ = q * m + (k₁ - (q * m + 1) + 1) := by omega
            conv_lhs => rw [this, Nat.mul_add_mod]
          have hsub2 : k₂ % q = (k₂ - (q * m + 1) + 1) % q := by
            have : k₂ = q * m + (k₂ - (q * m + 1) + 1) := by omega
            conv_lhs => rw [this, Nat.mul_add_mod]
          rw [hsub1, hsub2] at hmod
          by_cases hc1 : k₁ - (q * m + 1) + 1 = q
          · by_cases hc2 : k₂ - (q * m + 1) + 1 = q
            · omega
            · have hlt2 : k₂ - (q * m + 1) + 1 < q := by omega
              rw [hc1, Nat.mod_self, Nat.mod_eq_of_lt hlt2] at hmod; omega
          · by_cases hc2 : k₂ - (q * m + 1) + 1 = q
            · have hlt1 : k₁ - (q * m + 1) + 1 < q := by omega
              rw [hc2, Nat.mod_self, Nat.mod_eq_of_lt hlt1] at hmod; omega
            · have hlt1 : k₁ - (q * m + 1) + 1 < q := by omega
              have hlt2 : k₂ - (q * m + 1) + 1 < q := by omega
              rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod; omega
        · intro a _
          by_cases ha0 : a.val = 0
          · refine ⟨q * (m + 1), Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
            rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
            exact (ZMod.val_eq_zero a).mp ha0 |>.symm
          · refine ⟨q * m + a.val, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
            · have := a.val_lt; omega
            · rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
                ZMod.natCast_zmod_val]
        · intro _ _; rfl
      rw [hbij]
      exact χ.sum_eq_zero_of_ne_one hχ
  unfold charPartialSum
  set n := ⌊t⌋₊
  have hdiv : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
  have hdisj : Disjoint (Finset.Icc 1 (q * (n / q))) (Finset.Icc (q * (n / q) + 1) n) :=
    Finset.disjoint_left.mpr fun k h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
  have hunion : Finset.Icc 1 n =
      Finset.Icc 1 (q * (n / q)) ∪ Finset.Icc (q * (n / q) + 1) n := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hunion, Finset.sum_union hdisj, hblock (n / q), zero_add]
  calc ‖∑ k ∈ Finset.Icc (q * (n / q) + 1) n, χ k‖
      ≤ ∑ k ∈ Finset.Icc (q * (n / q) + 1) n, ‖χ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc (q * (n / q) + 1) n, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => DirichletCharacter.norm_le_one χ k
    _ = ((Finset.Icc (q * (n / q) + 1) n).card : ℝ) := by simp
    _ ≤ (q : ℝ) := by
        rw [Nat.card_Icc]
        have hle : n + 1 - (q * (n / q) + 1) ≤ q := by
          have := Nat.mod_lt n hq_pos; omega
        exact_mod_cast hle

/-- Elementary Abel-summation step on `(1, N]` for any sequence `a : ℕ → ℂ`. -/
lemma integral_step_cpow_Ioc (a : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    s * ∫ t in Ioc (1 : ℝ) (N : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k) * (t : ℂ) ^ (-(s + 1)) =
      (∑ k ∈ Finset.Icc 1 N, a k * (k : ℂ) ^ (-s)) -
      (∑ k ∈ Finset.Icc 1 N, a k) * (N : ℂ) ^ (-s) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnn1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hstep_int : ∀ m : ℕ, 1 ≤ m →
        IntegrableOn (fun t : ℝ => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k) * (t : ℂ) ^ (-(s + 1)))
          (Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
      intro m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcont : ContinuousOn (fun t : ℝ => (∑ k ∈ Finset.Icc 1 m, a k) * (t : ℂ) ^ (-(s + 1)))
          (Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
        refine ContinuousOn.mul continuousOn_const fun t ht => ?_
        exact (continuousAt_ofReal_cpow_const_pos (lt_of_lt_of_le hm_pos ht.1) _).continuousWithinAt
      have hint : IntegrableOn (fun t : ℝ => (∑ k ∈ Finset.Icc 1 m, a k) * (t : ℂ) ^ (-(s + 1)))
          (Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      refine hint.congr ?_
      have hne_end : ∀ᵐ t ∂(volume.restrict (Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ))),
          t ∈ Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
        have hdiff : (Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) \ (Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ)) ⊆
            {((m + 1 : ℕ) : ℝ)} := fun t ht => by
          simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_singleton_iff] at ht ⊢
          push Not at ht
          linarith [ht.1.2, ht.2 ht.1.1]
        have hzero : volume ((Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) \ (Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ))) = 0 :=
          measure_mono_null hdiff (measure_singleton _)
        rw [ae_restrict_iff' measurableSet_Ioc, Filter.Eventually, MeasureTheory.mem_ae_iff]
        refine measure_mono_null (fun t ht => ?_) hzero
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at ht
        exact not_imp.mp ht
      filter_upwards [hne_end] with t ht
      have hfl : ⌊t⌋₊ = m := by
        rw [Nat.floor_eq_iff (lt_of_lt_of_le hm_pos ht.1.le).le]
        exact ⟨ht.1.le, by exact_mod_cast ht.2⟩
      rw [hfl]
    have hint_left : IntegrableOn
        (fun t : ℝ => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k) * (t : ℂ) ^ (-(s + 1))) (Ioc 1 (n : ℝ)) := by
      clear ih hn_pos h1n hnn1
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ m hm ihm =>
        have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hmm1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        rw [← Ioc_union_Ioc_eq_Ioc h1m hmm1, integrableOn_union]
        exact ⟨ihm, hstep_int m hm⟩
    have hsplit_union : Ioc (1 : ℝ) ((n + 1 : ℕ) : ℝ) = Ioc 1 (n : ℝ) ∪ Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
      (Ioc_union_Ioc_eq_Ioc h1n hnn1).symm
    rw [hsplit_union, setIntegral_union
        (disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1.2 h2.1) measurableSet_Ioc hint_left
        (hstep_int n hn), mul_add, ih]
    -- Evaluate `s * ∫ t in Ioc n (n+1), (∑_{1..⌊t⌋₊} a k) * t^(-(s+1))`
    have hstep_val : s * ∫ t in Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k) * (t : ℂ) ^ (-(s + 1)) =
        (∑ k ∈ Finset.Icc 1 n, a k) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
      have hae : (fun t : ℝ => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k) * (t : ℂ) ^ (-(s + 1))) =ᵐ[
          volume.restrict (Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ))]
          fun t : ℝ => (∑ k ∈ Finset.Icc 1 n, a k) * (t : ℂ) ^ (-(s + 1)) := by
        have hdiff : (Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ)) \ (Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ)) ⊆
            {((n + 1 : ℕ) : ℝ)} := fun t ht => by
          simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_singleton_iff] at ht ⊢
          push Not at ht; linarith [ht.1.2, ht.2 ht.1.1]
        have hzero : volume ((Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ)) \ (Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ))) = 0 :=
          measure_mono_null hdiff (measure_singleton _)
        have hne_end : ∀ᵐ t ∂(volume.restrict (Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ))),
            t ∈ Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
          rw [ae_restrict_iff' measurableSet_Ioc, Filter.Eventually, MeasureTheory.mem_ae_iff]
          refine measure_mono_null (fun t ht => ?_) hzero
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at ht
          exact not_imp.mp ht
        filter_upwards [hne_end] with t ht
        have hfl : ⌊t⌋₊ = n := by
          rw [Nat.floor_eq_iff (lt_of_lt_of_le hn_pos ht.1.le).le]
          exact ⟨ht.1.le, by exact_mod_cast ht.2⟩
        rw [hfl]
      rw [integral_congr_ae hae, integral_const_mul, ← mul_assoc, mul_comm s, mul_assoc]
      congr 1
      rw [← intervalIntegral.integral_of_le hnn1]
      have hderiv : ∀ t ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
          HasDerivAt (fun u : ℝ => -(u : ℂ) ^ (-s) / s) ((t : ℂ) ^ (-(s + 1))) t := by
        intro t ht
        rw [Set.uIcc_of_le hnn1] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
        have hd0 := hasDerivAt_ofReal_cpow_const_pos ht_pos (-s)
        have hd1 := hd0.neg.div_const s
        refine hd1.congr_deriv ?_
        rw [show -(s + 1) = -s - 1 by ring]
        field_simp [hs0]
      have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
        intro t ht
        rw [Set.uIcc_of_le hnn1] at ht
        exact (continuousAt_ofReal_cpow_const_pos (lt_of_lt_of_le hn_pos ht.1) _).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      field_simp [hs0]
      push_cast; ring
    rw [hstep_val]
    have hIcc_succ : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc_succ, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
    ring

/-- Differentiability & derivative under the integral sign for `s ↦ ∫ t in Ioi N, g t * t^(-(s+1))`
when `g` is measurable and uniformly bounded by `B` on `(N, ∞)` (`N ≥ 1`). -/
lemma hasDerivAt_integral_cpow_tail {g : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hmeas : Measurable g) (hbd : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ B)
    {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => g t * (t : ℂ) ^ (-(s + 1))) (Ioi (N : ℝ)) ∧
    IntegrableOn (fun t : ℝ => g t * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi (N : ℝ)) ∧
    HasDerivAt (fun z : ℂ => ∫ t in Ioi (N : ℝ), g t * (t : ℂ) ^ (-(z + 1)))
      (-(∫ t in Ioi (N : ℝ), g t * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1)))) s := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hint_fn : ∀ z : ℂ, 0 < z.re →
      IntegrableOn (fun t : ℝ => g t * (t : ℂ) ^ (-(z + 1))) (Ioi (N : ℝ)) := fun z hz => by
    have hdom : IntegrableOn (fun t : ℝ => B * t ^ (-(z.re + 1))) (Ioi (N : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hN_pos).const_mul B
    refine hdom.mono' ?_ ?_
    · refine hmeas.aestronglyMeasurable.mul ?_
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      exact (continuousAt_ofReal_cpow_const_pos (hN_pos.trans ht) _).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := hN_pos.trans ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hre : (-(z + 1)).re = -(z.re + 1) := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_right (hbd t ht_pos.le) (Real.rpow_nonneg ht_pos.le _)
  -- Derivative domination on `z.re > s.re / 2`
  let ε : ℝ := s.re / 4
  have hε : 0 < ε := by positivity
  have hdom_deriv : IntegrableOn (fun t : ℝ => (B / ε) * t ^ (-(1 + ε))) (Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hN_pos).const_mul (B / ε)
  have hlog_le : ∀ t : ℝ, 1 ≤ t → Real.log t ≤ ε⁻¹ * t ^ ε := fun t ht => by
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have h1 : ε * Real.log t ≤ Real.exp (ε * Real.log t) := by linarith [Real.add_one_le_exp (ε * Real.log t)]
    rw [mul_comm, ← Real.rpow_def_of_pos ht_pos] at h1
    exact (le_inv_mul_iff₀ hε).mpr (by linarith)
  have hmeas_log : Measurable (fun t : ℝ => (Real.log t : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp Real.measurable_log
  have hmeas_cpow : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-(z + 1)))
      (volume.restrict (Ioi (N : ℝ))) := fun z => by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    exact (continuousAt_ofReal_cpow_const_pos (hN_pos.trans ht) _).continuousWithinAt
  have hbound_d : ∀ (z : ℂ), 2 * ε < z.re → ∀ t ∈ Ioi (N : ℝ),
      ‖-(g t * (Real.log t : ℂ) * (t : ℂ) ^ (-(z + 1)))‖ ≤ (B / ε) * t ^ (-(1 + ε)) := by
    intro z hz t ht
    have ht_ge1 : 1 ≤ t := hN1.trans ht.le
    have ht_pos : 0 < t := hN_pos.trans ht
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg ht_ge1), Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hre : (-(z + 1)).re = -(z.re + 1) := by simp
    rw [hre]
    calc ‖g t‖ * Real.log t * t ^ (-(z.re + 1))
        ≤ B * (ε⁻¹ * t ^ ε) * t ^ (-(z.re + 1)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hbd t ht_pos.le) (hlog_le t ht_ge1) (Real.log_nonneg ht_ge1) hB)
            (Real.rpow_nonneg ht_pos.le _)
      _ = (B / ε) * (t ^ ε * t ^ (-(z.re + 1))) := by ring
      _ = (B / ε) * t ^ (ε + -(z.re + 1)) := by rw [← Real.rpow_add ht_pos]
      _ ≤ (B / ε) * t ^ (-(1 + ε)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith)
  have hint_d : IntegrableOn (fun t : ℝ => g t * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Ioi (N : ℝ)) := by
    refine hdom_deriv.mono' ((hmeas.aestronglyMeasurable.mul hmeas_log.aestronglyMeasurable).mul
      (hmeas_cpow s)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h2ε : 2 * ε < s.re := by simp only [ε]; linarith
    have := hbound_d s h2ε t ht
    rwa [norm_neg] at this
  have hnbhd : {z : ℂ | 2 * ε < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show 2 * ε < s.re by simp only [ε]; linarith)
  have hhd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => g t * (t : ℂ) ^ (-(z + 1)))
    (F' := fun z t => -(g t * (Real.log t : ℂ) * (t : ℂ) ^ (-(z + 1))))
    (bound := fun t => (B / ε) * t ^ (-(1 + ε)))
    hnbhd
    (Eventually.of_forall fun z => hmeas.aestronglyMeasurable.mul (hmeas_cpow z))
    (hint_fn s hs)
    (((hmeas.aestronglyMeasurable.mul hmeas_log.aestronglyMeasurable).mul (hmeas_cpow s)).neg)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      exact hbound_d z hz t ht)
    hdom_deriv
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
      have ht_pos : 0 < t := hN_pos.trans ht
      have hlin : HasDerivAt (fun w : ℂ => -(w + 1)) (-1) z := ((hasDerivAt_id z).add_const 1).neg
      have hcp := hlin.const_cpow (Or.inl (ofReal_ne_zero.mpr ht_pos.ne'))
      have hmul := hcp.const_mul (g t)
      refine hmul.congr_deriv ?_
      rw [← Complex.ofReal_log ht_pos.le]; ring)).2
  rw [integral_neg] at hhd
  exact ⟨hint_fn s hs, hint_d, hhd⟩

/-- Abel-summation integral representation of `LFunction χ` for nontrivial `χ` and any cutoff `N ≥ 1`
on the entire half-plane `0 < s.re`. -/
lemma LFunction_abel_nontriv {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s =
      (∑ k ∈ Finset.Icc 1 N, χ k * (k : ℂ) ^ (-s)) -
      charPartialSum χ N * (N : ℂ) ^ (-s) +
      s * ∫ t in Ioi (N : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(s + 1)) := by
  have hmeas_S : Measurable (charPartialSum χ) := by
    change Measurable ((fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ k) ∘ Nat.floor)
    exact measurable_from_nat.comp Nat.measurable_floor
  let rhs : ℂ → ℂ := fun z =>
    (∑ k ∈ Finset.Icc 1 N, χ k * (k : ℂ) ^ (-z)) -
    charPartialSum χ N * (N : ℂ) ^ (-z) +
    z * ∫ t in Ioi (N : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(z + 1))
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := convex_halfSpace_re_gt 0
  have hdiff_rhs : DifferentiableOn ℂ rhs U := by
    intro z hz
    have hsum_d : DifferentiableAt ℂ (fun w : ℂ => ∑ k ∈ Finset.Icc 1 N, χ k * (k : ℂ) ^ (-w)) z := by
      refine DifferentiableAt.fun_sum fun k hk => ?_
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at hk; omega)
      exact (differentiableAt_const _).fun_mul
        ((differentiableAt_id.neg).const_cpow (Or.inl hk0))
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmid_d : DifferentiableAt ℂ (fun w : ℂ => charPartialSum χ N * (N : ℂ) ^ (-w)) z :=
      (differentiableAt_const _).fun_mul ((differentiableAt_id.neg).const_cpow (Or.inl hN0))
    have htail_d : DifferentiableAt ℂ
        (fun w : ℂ => ∫ t in Ioi (N : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(w + 1))) z :=
      (hasDerivAt_integral_cpow_tail (Nat.cast_nonneg q) hmeas_S
        (fun t _ => norm_charPartialSum_le hχ t) hN hz).2.2.differentiableAt
    exact ((hsum_d.fun_sub hmid_d).fun_add (differentiableAt_id.fun_mul htail_d)).differentiableWithinAt
  have hdiff_lhs : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have heq_right : ∀ z : ℂ, 1 < z.re → DirichletCharacter.LFunction χ z = rhs z := by
    intro z hz
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨(q : ℝ), Eventually.of_forall fun n => ?_⟩
      simpa [charPartialSum] using norm_charPartialSum_le hχ (n : ℝ)
    have hS : LSeriesSummable (fun k : ℕ => χ k) z :=
      (DirichletCharacter.LSeriesSummable_iff (NeZero.ne q) χ).mpr hz
    have hmul := LSeries_eq_mul_integral (fun k : ℕ => χ k) le_rfl (by linarith) hS hO
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz, hmul]
    have htail_int : IntegrableOn
        (fun t : ℝ => charPartialSum χ t * (t : ℂ) ^ (-(z + 1))) (Ioi (N : ℝ)) :=
      (hasDerivAt_integral_cpow_tail (Nat.cast_nonneg q) hmeas_S
        (fun t _ => norm_charPartialSum_le hχ t) hN (by linarith)).1
    have hIoc_int : IntegrableOn
        (fun t : ℝ => charPartialSum χ t * (t : ℂ) ^ (-(z + 1))) (Ioc 1 (N : ℝ)) := by
      have hdom : IntegrableOn (fun _ : ℝ => (q : ℝ)) (Ioc 1 (N : ℝ)) :=
        integrableOn_const (hs := (measure_Ioc_lt_top (μ := volume)).ne)
      refine hdom.mono' ?_ ?_
      · refine hmeas_S.aestronglyMeasurable.mul ?_
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        intro t ht
        exact (continuousAt_ofReal_cpow_const_pos (zero_lt_one.trans ht.1) _).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht_pos : 0 < t := zero_lt_one.trans ht.1
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        have hre : (-(z + 1)).re = -(z.re + 1) := by simp
        rw [hre]
        exact mul_le_of_le_one_right (Nat.cast_nonneg q)
          (Real.rpow_le_one_of_one_le_of_nonpos ht.1.le (by linarith)) |>.trans'
          (mul_le_mul_of_nonneg_right (norm_charPartialSum_le hχ t) (Real.rpow_nonneg ht_pos.le _))
    have hunion : Ioi (1 : ℝ) = Ioc 1 (N : ℝ) ∪ Ioi (N : ℝ) := (Ioc_union_Ioi_eq_Ioi hN1).symm
    change z * ∫ t in Ioi (1 : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(z + 1)) = rhs z
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc_int htail_int,
      mul_add]
    have hstep := integral_step_cpow_Ioc (fun k => χ k) hN (by linarith : 0 < z.re)
    simp only [rhs, charPartialSum, Nat.floor_natCast] at hstep ⊢
    rw [hstep]
  refine (hdiff_lhs.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
    (hdiff_rhs.analyticOnNhd hU_open) hU_conv.isPreconnected (show (2 : ℂ) ∈ U by simp [U]) ?_ hs
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
  exact heq_right z hz

/-- Derivative of `LFunction χ` for nontrivial `χ` and any cutoff `N ≥ 1` on `0 < s.re`. -/
lemma deriv_LFunction_abel_nontriv {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    deriv (DirichletCharacter.LFunction χ) s =
      -(∑ k ∈ Finset.Icc 1 N, χ k * (Real.log k : ℂ) * (k : ℂ) ^ (-s)) +
      charPartialSum χ N * (Real.log N : ℂ) * (N : ℂ) ^ (-s) +
      (∫ t in Ioi (N : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(s + 1))) -
      s * ∫ t in Ioi (N : ℝ), charPartialSum χ t * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hmeas_S : Measurable (charPartialSum χ) := by
    change Measurable ((fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ k) ∘ Nat.floor)
    exact measurable_from_nat.comp Nat.measurable_floor
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 s] fun z =>
      (∑ k ∈ Finset.Icc 1 N, χ k * (k : ℂ) ^ (-z)) -
      charPartialSum χ N * (N : ℂ) ^ (-z) +
      z * ∫ t in Ioi (N : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(z + 1)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact LFunction_abel_nontriv hχ hN hz
  have hd_sum : HasDerivAt (fun z : ℂ => ∑ k ∈ Finset.Icc 1 N, χ k * (k : ℂ) ^ (-z))
      (-(∑ k ∈ Finset.Icc 1 N, χ k * (Real.log k : ℂ) * (k : ℂ) ^ (-s))) s := by
    have h1 : HasDerivAt (fun z : ℂ => ∑ k ∈ Finset.Icc 1 N, χ k * (k : ℂ) ^ (-z))
        (∑ k ∈ Finset.Icc 1 N, -(χ k * (Real.log k : ℂ) * (k : ℂ) ^ (-s))) s := by
      refine HasDerivAt.fun_sum fun k hk => ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by simp only [Finset.mem_Icc] at hk; omega)
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at hk; omega)
      have hd := ((hasDerivAt_neg s).const_cpow (Or.inl hk0)).const_mul (χ k)
      refine hd.congr_deriv ?_
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hk_pos.le]; ring
    simpa [Finset.sum_neg_distrib] using h1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_mid : HasDerivAt (fun z : ℂ => charPartialSum χ N * (N : ℂ) ^ (-z))
      (-(charPartialSum χ N * (Real.log N : ℂ) * (N : ℂ) ^ (-s))) s := by
    have hd := ((hasDerivAt_neg s).const_cpow (Or.inl hN0)).const_mul (charPartialSum χ N)
    refine hd.congr_deriv ?_
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hN_pos.le]; ring
  have hd_tail := (hasDerivAt_integral_cpow_tail (Nat.cast_nonneg q) hmeas_S
    (fun t _ => norm_charPartialSum_le hχ t) hN hs).2.2
  have hd_prod := (hasDerivAt_id' s).fun_mul hd_tail
  have hd_all := (hd_sum.fun_sub hd_mid).fun_add hd_prod
  rw [hev.deriv_eq, hd_all.deriv]
  ring

/-- Abel-summation integral representation of `riemannZeta` for any cutoff `N ≥ 1` on `0 < s.re, s ≠ 1`. -/
lemma riemannZeta_abel {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)) +
      (N : ℂ) ^ (1 - s) / (s - 1) -
      s * ∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  let err : ℝ → ℂ := fun t => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)
  have hmeas_err : Measurable err :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_id.sub ((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp Nat.measurable_floor))
  have hbd_err : ∀ t : ℝ, 0 ≤ t → ‖err t‖ ≤ 1 := fun t ht => by
    simp only [err, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht))]
    linarith [Nat.lt_floor_add_one t]
  let rhs : ℂ → ℂ := fun z =>
    (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-z)) +
    (N : ℂ) ^ (1 - z) / (z - 1) -
    z * ∫ t in Ioi (N : ℝ), err t * (t : ℂ) ^ (-(z + 1))
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ {1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hU_pre : IsPreconnected U := by
    have hpc : IsPathConnected U := by
      refine ⟨(2 : ℂ), ⟨by norm_num, by intro h; have := congrArg Complex.re h; norm_num at this⟩, ?_⟩
      intro y hy
      have hy_re : 0 < y.re := hy.1
      by_cases hym : y.im = 0
      · have hseg1 : JoinedIn U (2 : ℂ) (⟨2, 1⟩ : ℂ) :=
          (convex_segment (2 : ℂ) ⟨2, 1⟩).isPathConnected
            ⟨2, left_mem_segment _ _ _⟩ |>.joinedIn _ (left_mem_segment _ _ _) _ (right_mem_segment _ _ _)
            |>.mono fun w hw => by
              rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
              refine ⟨by simp; linarith, fun h => ?_⟩
              have := congrArg Complex.re h; simp at this; linarith
        have hseg2 : JoinedIn U (⟨2, 1⟩ : ℂ) (⟨y.re, 1⟩ : ℂ) :=
          (convex_segment (⟨2, 1⟩ : ℂ) ⟨y.re, 1⟩).isPathConnected
            ⟨⟨2, 1⟩, left_mem_segment _ _ _⟩ |>.joinedIn _ (left_mem_segment _ _ _) _ (right_mem_segment _ _ _)
            |>.mono fun w hw => by
              rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
              refine ⟨by simp; rcases ha.eq_or_lt with rfl | ha' <;> nlinarith [hy_re], fun h => ?_⟩
              have := congrArg Complex.im h; simp at this; linarith
        have hseg3 : JoinedIn U (⟨y.re, 1⟩ : ℂ) y :=
          (convex_segment (⟨y.re, 1⟩ : ℂ) y).isPathConnected
            ⟨⟨y.re, 1⟩, left_mem_segment _ _ _⟩ |>.joinedIn _ (left_mem_segment _ _ _) _ (right_mem_segment _ _ _)
            |>.mono fun w hw => by
              rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
              refine ⟨by simp; nlinarith [hy_re], fun h => ?_⟩
              have hre := congrArg Complex.re h
              have him := congrArg Complex.im h
              simp [hym] at hre him
              have ha0 : a = 0 := by linarith
              have hb1 : b = 1 := by linarith
              subst ha0; subst hb1
              have hy1 : y = 1 := by
                apply Complex.ext
                · simp; linarith
                · simp [hym]
              exact hy.2 hy1
        exact (hseg1.trans hseg2).trans hseg3
      · have hseg1 : JoinedIn U (2 : ℂ) (⟨2, y.im⟩ : ℂ) :=
          (convex_segment (2 : ℂ) ⟨2, y.im⟩).isPathConnected
            ⟨2, left_mem_segment _ _ _⟩ |>.joinedIn _ (left_mem_segment _ _ _) _ (right_mem_segment _ _ _)
            |>.mono fun w hw => by
              rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
              refine ⟨by simp; linarith, fun h => ?_⟩
              have := congrArg Complex.re h; simp at this; linarith
        have hseg2 : JoinedIn U (⟨2, y.im⟩ : ℂ) y :=
          (convex_segment (⟨2, y.im⟩ : ℂ) y).isPathConnected
            ⟨⟨2, y.im⟩, left_mem_segment _ _ _⟩ |>.joinedIn _ (left_mem_segment _ _ _) _ (right_mem_segment _ _ _)
            |>.mono fun w hw => by
              rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
              refine ⟨by simp; rcases ha.eq_or_lt with rfl | ha' <;> nlinarith [hy_re], fun h => ?_⟩
              have := congrArg Complex.im h; simp at this
              have : y.im = 0 := by nlinarith
              exact hym this
        exact hseg1.trans hseg2
    exact hpc.isConnected.isPreconnected
  have hdiff_lhs : DifferentiableOn ℂ riemannZeta U := fun z hz =>
    (differentiableAt_riemannZeta hz.2).differentiableWithinAt
  have hdiff_rhs : DifferentiableOn ℂ rhs U := by
    intro z hz
    have hsum_d : DifferentiableAt ℂ (fun w : ℂ => ∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-w)) z := by
      refine DifferentiableAt.fun_sum fun k hk => ?_
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at hk; omega)
      exact (differentiableAt_id.neg).const_cpow (Or.inl hk0)
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmid_d : DifferentiableAt ℂ (fun w : ℂ => (N : ℂ) ^ (1 - w) / (w - 1)) z :=
      (((differentiableAt_const _).fun_sub differentiableAt_id).const_cpow (Or.inl hN0)).div
        (differentiableAt_id.fun_sub (differentiableAt_const _)) (sub_ne_zero.mpr hz.2)
    have htail_d : DifferentiableAt ℂ
        (fun w : ℂ => ∫ t in Ioi (N : ℝ), err t * (t : ℂ) ^ (-(w + 1))) z :=
      (hasDerivAt_integral_cpow_tail zero_le_one hmeas_err hbd_err hN hz.1).2.2.differentiableAt
    exact ((hsum_d.fun_add hmid_d).fun_sub (differentiableAt_id.fun_mul htail_d)).differentiableWithinAt
  have heq_right : ∀ z : ℂ, 1 < z.re → riemannZeta z = rhs z := by
    intro z hz
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h => by rw [h, one_re] at hz; exact lt_irrefl 1 hz
    have hO : (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℂ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, Eventually.of_forall fun n => ?_⟩
      simp [Nat.card_Icc]
    have hS : LSeriesSummable (1 : ℕ → ℂ) z := LSeriesSummable_one_iff.mpr hz
    have hmul := LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one hz hS hO
    rw [← LSeries_one_eq_riemannZeta hz, hmul]
    have hIoc_int : IntegrableOn
        (fun t : ℝ => (∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) * (t : ℂ) ^ (-(z + 1))) (Ioc 1 (N : ℝ)) := by
      have hdom : IntegrableOn (fun _ : ℝ => (N : ℝ)) (Ioc 1 (N : ℝ)) :=
        integrableOn_const (hs := (measure_Ioc_lt_top (μ := volume)).ne)
      refine hdom.mono' ?_ ?_
      · have hm1 : Measurable (fun t : ℝ => ∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) :=
          (measurable_from_nat (f := fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℂ))).comp Nat.measurable_floor
        refine hm1.aestronglyMeasurable.mul ?_
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        intro t ht
        exact (continuousAt_ofReal_cpow_const_pos (zero_lt_one.trans ht.1) _).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht_pos : 0 < t := zero_lt_one.trans ht.1
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        have hre : (-(z + 1)).re = -(z.re + 1) := by simp
        rw [hre, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel,
          Complex.norm_natCast]
        have hfl : (⌊t⌋₊ : ℝ) ≤ (N : ℝ) := (Nat.floor_le ht_pos.le).trans ht.2
        calc (⌊t⌋₊ : ℝ) * t ^ (-(z.re + 1)) ≤ (N : ℝ) * 1 :=
              mul_le_mul hfl (Real.rpow_le_one_of_one_le_of_nonpos ht.1.le (by linarith))
                (Real.rpow_nonneg ht_pos.le _) (Nat.cast_nonneg N)
          _ = (N : ℝ) := mul_one _
    have hpow_int : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(z + 1))) (Ioi (N : ℝ)) := by
      have hdom : IntegrableOn (fun t : ℝ => t ^ (-z.re)) (Ioi (N : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hN_pos
      refine hdom.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro t ht
        exact (Complex.continuous_ofReal.continuousAt.mul
          (continuousAt_ofReal_cpow_const_pos (hN_pos.trans ht) _)).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := hN_pos.trans ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
          Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        have hre : (-(z + 1)).re = -(z.re + 1) := by simp
        rw [hre, show t * t ^ (-(z.re + 1)) = t ^ (1 : ℝ) * t ^ (-(z.re + 1)) by rw [Real.rpow_one],
          ← Real.rpow_add ht_pos, show (1 : ℝ) + -(z.re + 1) = -z.re by ring]
    have herr_int : IntegrableOn (fun t : ℝ => err t * (t : ℂ) ^ (-(z + 1))) (Ioi (N : ℝ)) :=
      (hasDerivAt_integral_cpow_tail zero_le_one hmeas_err hbd_err hN (by linarith)).1
    have hfl_eq : ∀ t : ℝ, (∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) * (t : ℂ) ^ (-(z + 1)) =
        (t : ℂ) * (t : ℂ) ^ (-(z + 1)) - err t * (t : ℂ) ^ (-(z + 1)) := fun t => by
      simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel, err]
      push_cast; ring
    have hIoiN_int : IntegrableOn
        (fun t : ℝ => (∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) * (t : ℂ) ^ (-(z + 1))) (Ioi (N : ℝ)) := by
      simp_rw [hfl_eq]; exact hpow_int.sub herr_int
    have hunion : Ioi (1 : ℝ) = Ioc 1 (N : ℝ) ∪ Ioi (N : ℝ) := (Ioc_union_Ioi_eq_Ioi hN1).symm
    have hpow_eval : ∫ t in Ioi (N : ℝ), (t : ℂ) * (t : ℂ) ^ (-(z + 1)) = (N : ℂ) ^ (1 - z) / (z - 1) := by
      have hderiv : ∀ t ∈ Ici (N : ℝ),
          HasDerivAt (fun u : ℝ => -(u : ℂ) ^ (1 - z) / (z - 1)) ((t : ℂ) * (t : ℂ) ^ (-(z + 1))) t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hN_pos ht
        have hd0 := hasDerivAt_ofReal_cpow_const_pos ht_pos (1 - z)
        have hd1 := hd0.neg.div_const (z - 1)
        refine hd1.congr_deriv ?_
        have ht1 : (t : ℂ) * (t : ℂ) ^ (-(z + 1)) = (t : ℂ) ^ (1 - z - 1) := by
          conv_lhs => arg 1; rw [show (t : ℂ) = (t : ℂ) ^ (1 : ℂ) by simp]
          rw [← Complex.cpow_add _ _ (ofReal_ne_zero.mpr ht_pos.ne')]
          congr 1; ring
        rw [ht1]; field_simp [hz1]; ring
      have hlim : Tendsto (fun u : ℝ => -(u : ℂ) ^ (1 - z) / (z - 1)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h1 : Tendsto (fun u : ℝ => u ^ (1 - z.re) / ‖z - 1‖) atTop (𝓝 (0 / ‖z - 1‖)) :=
          (tendsto_rpow_neg_atTop (show 0 < -(1 - z.re) by linarith) |>.congr fun u => by
            congr 1; ring).div_const _
        rw [zero_div] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        rw [norm_div, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu]; simp
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hpow_int hlim
      rw [zero_sub, neg_div, neg_neg] at hftc
      exact hftc
    change z * ∫ t in Ioi (1 : ℝ), (∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) * (t : ℂ) ^ (-(z + 1)) = rhs z
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc_int hIoiN_int,
      mul_add, integral_step_cpow_Ioc (fun _ => (1 : ℂ)) hN (by linarith)]
    simp_rw [hfl_eq]
    rw [integral_sub hpow_int herr_int, hpow_eval]
    have hcard : ∑ _k ∈ Finset.Icc 1 N, (1 : ℂ) = (N : ℂ) := by
      simp [Nat.card_Icc]
    have hNpow : (N : ℂ) * (N : ℂ) ^ (-z) = (N : ℂ) ^ (1 - z) := by
      conv_lhs => arg 1; rw [show (N : ℂ) = (N : ℂ) ^ (1 : ℂ) by simp]
      rw [← Complex.cpow_add _ _ hN0, ← sub_eq_add_neg]
    simp only [rhs, one_mul, hcard]
    rw [hNpow]
    field_simp [hz1]; ring
  refine (hdiff_lhs.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
    (hdiff_rhs.analyticOnNhd hU_open) hU_pre
    (show (2 : ℂ) ∈ U from ⟨by norm_num, by intro h; have := congrArg Complex.re h; norm_num at this⟩) ?_ ⟨hs, hs1⟩
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
  exact heq_right z hz

/-- Derivative of `riemannZeta` for any cutoff `N ≥ 1` on `0 < s.re, s ≠ 1`. -/
lemma deriv_riemannZeta_abel {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    deriv riemannZeta s =
      -(∑ k ∈ Finset.Icc 1 N, (Real.log k : ℂ) * (k : ℂ) ^ (-s)) -
      (((Real.log N : ℂ) * (s - 1) + 1) * (N : ℂ) ^ (1 - s) / (s - 1) ^ 2) -
      (∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) +
      s * ∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  let err : ℝ → ℂ := fun t => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)
  have hmeas_err : Measurable err :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_id.sub ((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp Nat.measurable_floor))
  have hbd_err : ∀ t : ℝ, 0 ≤ t → ‖err t‖ ≤ 1 := fun t ht => by
    simp only [err, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht))]
    linarith [Nat.lt_floor_add_one t]
  have hev : riemannZeta =ᶠ[𝓝 s] fun z =>
      (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-z)) +
      (N : ℂ) ^ (1 - z) / (z - 1) -
      z * ∫ t in Ioi (N : ℝ), err t * (t : ℂ) ^ (-(z + 1)) := by
    have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {1}) :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
    filter_upwards [hopen.mem_nhds ⟨hs, hs1⟩] with z hz
    exact riemannZeta_abel hN hz.1 hz.2
  have hd_sum : HasDerivAt (fun z : ℂ => ∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-z))
      (-(∑ k ∈ Finset.Icc 1 N, (Real.log k : ℂ) * (k : ℂ) ^ (-s))) s := by
    have h1 : HasDerivAt (fun z : ℂ => ∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-z))
        (∑ k ∈ Finset.Icc 1 N, -((Real.log k : ℂ) * (k : ℂ) ^ (-s))) s := by
      refine HasDerivAt.fun_sum fun k hk => ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by simp only [Finset.mem_Icc] at hk; omega)
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at hk; omega)
      have hd := (hasDerivAt_neg s).const_cpow (Or.inl hk0)
      refine hd.congr_deriv ?_
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hk_pos.le]; ring
    simpa [Finset.sum_neg_distrib] using h1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hd_mid : HasDerivAt (fun z : ℂ => (N : ℂ) ^ (1 - z) / (z - 1))
      (-(((Real.log N : ℂ) * (s - 1) + 1) * (N : ℂ) ^ (1 - s) / (s - 1) ^ 2)) s := by
    have hd_num : HasDerivAt (fun z : ℂ => (N : ℂ) ^ (1 - z))
        ((N : ℂ) ^ (1 - s) * Complex.log (N : ℂ) * (-1)) s :=
      ((hasDerivAt_id' s).const_sub 1).const_cpow (Or.inl hN0)
    have hd_den : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id' s).sub_const 1
    have hd_div := hd_num.div hd_den hs1'
    refine hd_div.congr_deriv ?_
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hN_pos.le]
    field_simp [hs1']; ring
  have hd_tail := (hasDerivAt_integral_cpow_tail zero_le_one hmeas_err hbd_err hN hs).2.2
  have hd_prod := (hasDerivAt_id' s).fun_mul hd_tail
  have hd_all := (hd_sum.fun_add hd_mid).fun_sub hd_prod
  rw [hev.deriv_eq, hd_all.deriv]
  ring

/-- Elementary harmonic sum bound `∑_{k=1}^N k⁻¹ ≤ 1 + Real.log N` for `1 ≤ N`. -/
lemma sum_inv_Icc_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹ ≤ 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hstep : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log n := by
      rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
      have hle : 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
        rwa [inv_div] at h1
      have heq : 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
      linarith
    linarith

/-- Exact integral `∫ t in Ioi N, (Real.log t) * t^(-(α+1)) = (Real.log N / α + 1 / α²) * N^(-α)`. -/
lemma integral_log_mul_rpow_Ioi {N : ℝ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    ∫ t in Ioi N, Real.log t * t ^ (-(α + 1)) =
      (Real.log N / α + 1 / α ^ 2) * N ^ (-α) := by
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hderiv : ∀ t ∈ Ici N,
      HasDerivAt (fun u : ℝ => -((Real.log u / α + 1 / α ^ 2) * u ^ (-α)))
        (Real.log t * t ^ (-(α + 1))) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hN_pos ht
    have hd1 : HasDerivAt (fun u : ℝ => Real.log u / α + 1 / α ^ 2) (t⁻¹ / α) t := by
      simpa using ((Real.hasDerivAt_log ht_pos.ne').div_const α).add_const (1 / α ^ 2)
    have hd2 : HasDerivAt (fun u : ℝ => u ^ (-α)) ((-α) * t ^ (-α - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
    have hprod := (hd1.mul hd2).neg
    refine hprod.congr_deriv ?_
    have htpow : t⁻¹ * t ^ (-α) = t ^ (-(α + 1)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; congr 1; ring
    have htpow2 : t ^ (-α - 1) = t ^ (-(α + 1)) := by congr 1; ring
    rw [htpow2]
    calc -((t⁻¹ / α) * t ^ (-α) + (Real.log t / α + 1 / α ^ 2) * ((-α) * t ^ (-(α + 1))))
        = -((t⁻¹ * t ^ (-α)) / α + (Real.log t / α + 1 / α ^ 2) * ((-α) * t ^ (-(α + 1)))) := by ring
      _ = -(t ^ (-(α + 1)) / α + (Real.log t / α + 1 / α ^ 2) * ((-α) * t ^ (-(α + 1)))) := by rw [htpow]
      _ = Real.log t * t ^ (-(α + 1)) := by field_simp [hα.ne']; ring
  have hint : IntegrableOn (fun t : ℝ => Real.log t * t ^ (-(α + 1))) (Ioi N) := by
    let ε : ℝ := α / 2
    have hε : 0 < ε := half_pos hα
    have hdom : IntegrableOn (fun t : ℝ => ε⁻¹ * t ^ (-(1 + ε))) (Ioi N) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hN_pos).const_mul ε⁻¹
    refine hdom.mono' ?_ ?_
    · exact ((Real.continuousOn_log.mono fun t ht => (hN_pos.trans ht).ne').mul
        (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (hN_pos.trans ht).ne')).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 ≤ t := hN.trans ht.le
      have ht_pos : 0 < t := hN_pos.trans ht
      have hlog : Real.log t ≤ ε⁻¹ * t ^ ε := by
        have h1 : ε * Real.log t ≤ Real.exp (ε * Real.log t) := by linarith [Real.add_one_le_exp (ε * Real.log t)]
        rw [mul_comm, ← Real.rpow_def_of_pos ht_pos] at h1
        exact (le_inv_mul_iff₀ hε).mpr (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg ht1) (Real.rpow_nonneg ht_pos.le _))]
      calc Real.log t * t ^ (-(α + 1))
          ≤ (ε⁻¹ * t ^ ε) * t ^ (-(α + 1)) :=
            mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg ht_pos.le _)
        _ = ε⁻¹ * t ^ (ε + -(α + 1)) := by rw [mul_assoc, ← Real.rpow_add ht_pos]
        _ = ε⁻¹ * t ^ (-(1 + ε)) := by congr 2; simp only [ε]; ring
  have hlim : Tendsto (fun u : ℝ => -((Real.log u / α + 1 / α ^ 2) * u ^ (-α))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => Real.log u * u ^ (-α)) atTop (𝓝 0) := by
      let ε : ℝ := α / 2
      have hε : 0 < ε := half_pos hα
      have hhi : Tendsto (fun u : ℝ => ε⁻¹ * u ^ (-ε)) atTop (𝓝 (ε⁻¹ * 0)) :=
        (tendsto_rpow_neg_atTop hε).const_mul ε⁻¹
      rw [mul_zero] at hhi
      refine squeeze_zero' ?_ ?_ hhi
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        exact mul_nonneg (Real.log_nonneg hu) (Real.rpow_nonneg (zero_le_one.trans hu) _)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
        have hlog : Real.log u ≤ ε⁻¹ * u ^ ε := by
          have h0 : ε * Real.log u ≤ Real.exp (ε * Real.log u) :=
            by linarith [Real.add_one_le_exp (ε * Real.log u)]
          rw [mul_comm, ← Real.rpow_def_of_pos hu_pos] at h0
          exact (le_inv_mul_iff₀ hε).mpr (by linarith)
        calc Real.log u * u ^ (-α) ≤ (ε⁻¹ * u ^ ε) * u ^ (-α) :=
              mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hu_pos.le _)
          _ = ε⁻¹ * u ^ (ε + -α) := by rw [mul_assoc, ← Real.rpow_add hu_pos]
          _ = ε⁻¹ * u ^ (-ε) := by congr 2; simp only [ε]; ring
    have h2 : Tendsto (fun u : ℝ => u ^ (-α)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hα
    have hcomb : Tendsto (fun u : ℝ => -((Real.log u * u ^ (-α)) / α + (1 / α ^ 2) * u ^ (-α)))
        atTop (𝓝 (-((0 : ℝ) / α + (1 / α ^ 2) * 0))) :=
      ((h1.div_const α).add (h2.const_mul (1 / α ^ 2))).neg
    simp only [zero_div, mul_zero, add_zero, neg_zero] at hcomb
    refine hcomb.congr fun u => by ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simpa using hftc

/-- Exact integral `∫ t in Ioi N, t ^ (-(α + 1)) = N ^ (-α) / α` for `N > 0, α > 0`. -/
lemma integral_rpow_neg_add_one_Ioi {N : ℝ} (hN : 0 < N) {α : ℝ} (hα : 0 < α) :
    ∫ t in Ioi N, t ^ (-(α + 1)) = N ^ (-α) / α := by
  have hderiv : ∀ t ∈ Ici N, HasDerivAt (fun u : ℝ => -(u ^ (-α) / α)) (t ^ (-(α + 1))) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hN ht
    have hd := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl ht_pos.ne')).div_const α |>.neg
    refine hd.congr_deriv ?_
    rw [show -(α + 1) = -α - 1 by ring]
    field_simp [hα.ne']
  have hint : IntegrableOn (fun t : ℝ => t ^ (-(α + 1))) (Ioi N) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hN
  have hlim : Tendsto (fun u : ℝ => -(u ^ (-α) / α)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hα).div_const α).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simpa using hftc

/-- **Abel-summation polynomial bound on `LFunction χ`** on `0 < s.re ≤ 1`, `2 ≤ |s.im|`
(valid for both `q = 1, χ = 1` and nontrivial `χ ≠ 1` mod `q`). -/
theorem norm_LFunction_abel_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : q = 1 ∨ χ ≠ 1) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re ≤ 1) (ht : 2 ≤ |s.im|) :
    ‖DirichletCharacter.LFunction χ s‖ ≤
      (12 * (q : ℝ)) * |s.im| ^ (1 - s.re) * (1 + Real.log |s.im| + 1 / s.re) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
  set N : ℕ := ⌊|s.im|⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast ht)
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_le : (N : ℝ) ≤ |s.im| := Nat.floor_le (by positivity)
  have hN_ge : |s.im| / 2 ≤ (N : ℝ) := by
    have hlt : |s.im| < (N : ℝ) + 1 := Nat.lt_floor_add_one |s.im|
    have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hnorm_s : ‖s‖ ≤ 2 * |s.im| := by
    have h1 := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hs0] at h1
    linarith
  have hN_neg : (N : ℝ) ^ (-s.re) ≤ 2 * |s.im| ^ (-s.re) := by
    calc (N : ℝ) ^ (-s.re)
        ≤ (|s.im| / 2) ^ (-s.re) := Real.rpow_le_rpow_of_nonpos (by positivity) hN_ge (by linarith)
      _ = |s.im| ^ (-s.re) / (2 : ℝ) ^ (-s.re) := Real.div_rpow (by positivity) (by norm_num) _
      _ = (2 : ℝ) ^ s.re * |s.im| ^ (-s.re) := by
          rw [show (2 : ℝ) ^ (-s.re) = ((2 : ℝ) ^ s.re)⁻¹ from Real.rpow_neg (by norm_num) s.re,
            div_inv_eq_mul, mul_comm]
      _ ≤ 2 * |s.im| ^ (-s.re) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs1
          simpa using this
  have hpow_le_pow : |s.im| ^ (-s.re) ≤ |s.im| ^ (1 - s.re) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log |s.im| := Real.log_le_log hN_pos hN_le
  have hsum_bd : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-s.re) ≤ |s.im| ^ (1 - s.re) * (1 + Real.log |s.im|) := by
    have h1 : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-s.re) ≤
        (N : ℝ) ^ (1 - s.re) * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by simp only [Finset.mem_Icc] at hk; omega)
      have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hfac : (k : ℝ) ^ (-s.re) = (k : ℝ) ^ (1 - s.re) * ((k : ℝ))⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hk_pos]; congr 1; ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hk_pos.le hk_le (by linarith)) (by positivity)
    calc ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-s.re)
        ≤ (N : ℝ) ^ (1 - s.re) * (1 + Real.log N) :=
          h1.trans (mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log hN1) (Real.rpow_nonneg hN_pos.le _))
      _ ≤ |s.im| ^ (1 - s.re) * (1 + Real.log |s.im|) :=
          mul_le_mul (Real.rpow_le_rpow hN_pos.le hN_le (by linarith)) (by linarith)
            (by positivity) (Real.rpow_nonneg (by positivity) _)
  have ht_pow_mul : |s.im| * |s.im| ^ (-s.re) = |s.im| ^ (1 - s.re) := by
    rw [show |s.im| * |s.im| ^ (-s.re) = |s.im| ^ (1 : ℝ) * |s.im| ^ (-s.re) by rw [Real.rpow_one],
      ← Real.rpow_add (by positivity), ← sub_eq_add_neg]
  have hlog_nn : 0 ≤ Real.log |s.im| := Real.log_nonneg (by linarith)
  have h1re_pos : 0 < 1 / s.re := by positivity
  rcases hχ with rfl | hχne
  · -- Case `q = 1`: `LFunction χ = riemannZeta`
    rw [DirichletCharacter.LFunction_modOne_eq]
    have hsne1 : s ≠ 1 := fun h => by rw [h, one_im, abs_zero] at ht; linarith
    rw [riemannZeta_abel hN1 hs0 hsne1]
    have hbd1 : ‖∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)‖ ≤ |s.im| ^ (1 - s.re) * (1 + Real.log |s.im|) := by
      calc ‖∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)‖
          ≤ ∑ k ∈ Finset.Icc 1 N, ‖(k : ℂ) ^ (-s)‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-s.re) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk_pos : 0 < k := by simp only [Finset.mem_Icc] at hk; omega
            rw [Complex.norm_natCast_cpow_of_pos hk_pos]; simp
        _ ≤ _ := hsum_bd
    have hbd2 : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ |s.im| ^ (1 - s.re) := by
      rw [norm_div, Complex.norm_natCast_cpow_of_pos (by omega)]
      have hre : (1 - s).re = 1 - s.re := by simp
      have hden : 1 ≤ ‖s - 1‖ := by
        have := Complex.abs_im_le_norm (s - 1)
        simp only [sub_im, one_im, sub_zero] at this
        linarith
      rw [hre]
      calc (N : ℝ) ^ (1 - s.re) / ‖s - 1‖
          ≤ (N : ℝ) ^ (1 - s.re) := div_le_self (Real.rpow_nonneg hN_pos.le _) hden
        _ ≤ |s.im| ^ (1 - s.re) := Real.rpow_le_rpow hN_pos.le hN_le (by linarith)
    have hbd3 : ‖s * ∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤
        4 * |s.im| ^ (1 - s.re) * (1 / s.re) := by
      rw [norm_mul]
      have hint_bd : ‖∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤
          (N : ℝ) ^ (-s.re) / s.re := by
        rw [← integral_rpow_neg_add_one_Ioi hN_pos hs0]
        refine norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt (by linarith) hN_pos) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := hN_pos.trans ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)),
          Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        have hre : (-(s + 1)).re = -(s.re + 1) := by simp
        rw [hre]
        exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _) (by linarith [Nat.lt_floor_add_one t])
      calc ‖s‖ * ‖∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
          ≤ (2 * |s.im|) * ((N : ℝ) ^ (-s.re) / s.re) :=
            mul_le_mul hnorm_s hint_bd (norm_nonneg _) (by positivity)
        _ ≤ (2 * |s.im|) * ((2 * |s.im| ^ (-s.re)) / s.re) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hN_neg hs0.le) (by positivity)
        _ = 4 * (|s.im| * |s.im| ^ (-s.re)) * (1 / s.re) := by ring
        _ = 4 * |s.im| ^ (1 - s.re) * (1 / s.re) := by rw [ht_pow_mul]
    have hnn : 0 ≤ |s.im| ^ (1 - s.re) := Real.rpow_nonneg (by positivity) _
    calc ‖(∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
            s * ∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
        ≤ ‖∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)‖ + ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ +
            ‖s * ∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ := by
          linarith [norm_sub_le ((∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1))
            (s * ∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))),
            norm_add_le (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)) ((N : ℂ) ^ (1 - s) / (s - 1))]
      _ ≤ |s.im| ^ (1 - s.re) * (1 + Real.log |s.im|) + |s.im| ^ (1 - s.re) +
            4 * |s.im| ^ (1 - s.re) * (1 / s.re) := by linarith
      _ ≤ (12 * ((1 : ℕ) : ℝ)) * |s.im| ^ (1 - s.re) * (1 + Real.log |s.im| + 1 / s.re) := by
          push_cast; nlinarith
  · -- Case `χ ≠ 1`
    rw [LFunction_abel_nontriv hχne hN1 hs0]
    have hbd1 : ‖∑ k ∈ Finset.Icc 1 N, χ k * (k : ℂ) ^ (-s)‖ ≤
        |s.im| ^ (1 - s.re) * (1 + Real.log |s.im|) := by
      calc ‖∑ k ∈ Finset.Icc 1 N, χ k * (k : ℂ) ^ (-s)‖
          ≤ ∑ k ∈ Finset.Icc 1 N, ‖χ k * (k : ℂ) ^ (-s)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-s.re) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_pos : 0 < k := by simp only [Finset.mem_Icc] at hk; omega
            rw [norm_mul, Complex.norm_natCast_cpow_of_pos hk_pos]
            simp only [neg_re]
            exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg k) _)
              (DirichletCharacter.norm_le_one χ k)
        _ ≤ _ := hsum_bd
    have hbd2 : ‖charPartialSum χ N * (N : ℂ) ^ (-s)‖ ≤ 2 * (q : ℝ) * |s.im| ^ (1 - s.re) := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
      simp only [neg_re]
      calc ‖charPartialSum χ N‖ * (N : ℝ) ^ (-s.re)
          ≤ (q : ℝ) * (2 * |s.im| ^ (-s.re)) :=
            mul_le_mul (norm_charPartialSum_le hχne _) hN_neg (Real.rpow_nonneg hN_pos.le _) (by positivity)
        _ ≤ (q : ℝ) * (2 * |s.im| ^ (1 - s.re)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le_pow (by norm_num)) (by positivity)
        _ = 2 * (q : ℝ) * |s.im| ^ (1 - s.re) := by ring
    have hbd3 : ‖s * ∫ t in Ioi (N : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(s + 1))‖ ≤
        4 * (q : ℝ) * |s.im| ^ (1 - s.re) * (1 / s.re) := by
      rw [norm_mul]
      have hint_bd : ‖∫ t in Ioi (N : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(s + 1))‖ ≤
          (q : ℝ) * ((N : ℝ) ^ (-s.re) / s.re) := by
        rw [← integral_rpow_neg_add_one_Ioi hN_pos hs0, ← integral_const_mul]
        refine norm_integral_le_of_norm_le
          ((integrableOn_Ioi_rpow_of_lt (by linarith) hN_pos).const_mul (q : ℝ)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := hN_pos.trans ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        have hre : (-(s + 1)).re = -(s.re + 1) := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right (norm_charPartialSum_le hχne t) (Real.rpow_nonneg ht_pos.le _)
      calc ‖s‖ * ‖∫ t in Ioi (N : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(s + 1))‖
          ≤ (2 * |s.im|) * ((q : ℝ) * ((N : ℝ) ^ (-s.re) / s.re)) :=
            mul_le_mul hnorm_s hint_bd (norm_nonneg _) (by positivity)
        _ ≤ (2 * |s.im|) * ((q : ℝ) * ((2 * |s.im| ^ (-s.re)) / s.re)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hN_neg hs0.le) (by positivity))
              (by positivity)
        _ = 4 * (q : ℝ) * (|s.im| * |s.im| ^ (-s.re)) * (1 / s.re) := by ring
        _ = 4 * (q : ℝ) * |s.im| ^ (1 - s.re) * (1 / s.re) := by rw [ht_pow_mul]
    have hnn : 0 ≤ |s.im| ^ (1 - s.re) := Real.rpow_nonneg (by positivity) _
    calc ‖(∑ k ∈ Finset.Icc 1 N, χ k * (k : ℂ) ^ (-s)) - charPartialSum χ N * (N : ℂ) ^ (-s) +
            s * ∫ t in Ioi (N : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(s + 1))‖
        ≤ ‖∑ k ∈ Finset.Icc 1 N, χ k * (k : ℂ) ^ (-s)‖ + ‖charPartialSum χ N * (N : ℂ) ^ (-s)‖ +
            ‖s * ∫ t in Ioi (N : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(s + 1))‖ := by
          linarith [norm_add_le ((∑ k ∈ Finset.Icc 1 N, χ k * (k : ℂ) ^ (-s)) - charPartialSum χ N * (N : ℂ) ^ (-s))
            (s * ∫ t in Ioi (N : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(s + 1))),
            norm_sub_le (∑ k ∈ Finset.Icc 1 N, χ k * (k : ℂ) ^ (-s)) (charPartialSum χ N * (N : ℂ) ^ (-s))]
      _ ≤ |s.im| ^ (1 - s.re) * (1 + Real.log |s.im|) + 2 * (q : ℝ) * |s.im| ^ (1 - s.re) +
            4 * (q : ℝ) * |s.im| ^ (1 - s.re) * (1 / s.re) := by linarith
      _ ≤ (12 * (q : ℝ)) * |s.im| ^ (1 - s.re) * (1 + Real.log |s.im| + 1 / s.re) := by
          have h1 : |s.im| ^ (1 - s.re) * (1 + Real.log |s.im|) ≤
              (q : ℝ) * |s.im| ^ (1 - s.re) * (1 + Real.log |s.im|) := by
            rw [mul_assoc]
            exact le_mul_of_one_le_left (by positivity) hq1
          have h2 : (q : ℝ) * |s.im| ^ (1 - s.re) ≥ 0 := by positivity
          nlinarith

/-- **Abel-summation polynomial bound on `deriv (LFunction χ)`** on `0 < s.re ≤ 1`, `2 ≤ |s.im|`. -/
theorem norm_deriv_LFunction_abel_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : q = 1 ∨ χ ≠ 1) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re ≤ 1) (ht : 2 ≤ |s.im|) :
    ‖deriv (DirichletCharacter.LFunction χ) s‖ ≤
      (30 * (q : ℝ)) * |s.im| ^ (1 - s.re) * (1 + Real.log |s.im| + 1 / s.re) ^ 2 := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
  set N : ℕ := ⌊|s.im|⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast ht)
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_le : (N : ℝ) ≤ |s.im| := Nat.floor_le (by positivity)
  have hN_ge : |s.im| / 2 ≤ (N : ℝ) := by
    have hlt : |s.im| < (N : ℝ) + 1 := Nat.lt_floor_add_one |s.im|
    have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hnorm_s : ‖s‖ ≤ 2 * |s.im| := by
    have h1 := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hs0] at h1
    linarith
  have hN_neg : (N : ℝ) ^ (-s.re) ≤ 2 * |s.im| ^ (-s.re) := by
    calc (N : ℝ) ^ (-s.re)
        ≤ (|s.im| / 2) ^ (-s.re) := Real.rpow_le_rpow_of_nonpos (by positivity) hN_ge (by linarith)
      _ = |s.im| ^ (-s.re) / (2 : ℝ) ^ (-s.re) := Real.div_rpow (by positivity) (by norm_num) _
      _ = (2 : ℝ) ^ s.re * |s.im| ^ (-s.re) := by
          rw [show (2 : ℝ) ^ (-s.re) = ((2 : ℝ) ^ s.re)⁻¹ from Real.rpow_neg (by norm_num) s.re,
            div_inv_eq_mul, mul_comm]
      _ ≤ 2 * |s.im| ^ (-s.re) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs1
  have hpow_le_pow : |s.im| ^ (-s.re) ≤ |s.im| ^ (1 - s.re) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log |s.im| := Real.log_le_log hN_pos hN_le
  have hlog_nn : 0 ≤ Real.log |s.im| := Real.log_nonneg (by linarith)
  have h1re_pos : 0 < 1 / s.re := by positivity
  have ht_pow_mul : |s.im| * |s.im| ^ (-s.re) = |s.im| ^ (1 - s.re) := by
    rw [show |s.im| * |s.im| ^ (-s.re) = |s.im| ^ (1 : ℝ) * |s.im| ^ (-s.re) by rw [Real.rpow_one],
      ← Real.rpow_add (by positivity), ← sub_eq_add_neg]
  have hsum_log_bd : ∑ k ∈ Finset.Icc 1 N, Real.log k * (k : ℝ) ^ (-s.re) ≤
      |s.im| ^ (1 - s.re) * (Real.log |s.im| * (1 + Real.log |s.im|)) := by
    have h1 : ∑ k ∈ Finset.Icc 1 N, Real.log k * (k : ℝ) ^ (-s.re) ≤
        Real.log N * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-s.re) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by simp only [Finset.mem_Icc] at hk; omega)
      have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      exact mul_le_mul_of_nonneg_right (Real.log_le_log hk_pos hk_le) (Real.rpow_nonneg hk_pos.le _)
    have h2 : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-s.re) ≤ |s.im| ^ (1 - s.re) * (1 + Real.log |s.im|) := by
      have ha : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-s.re) ≤
          (N : ℝ) ^ (1 - s.re) * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by simp only [Finset.mem_Icc] at hk; omega)
        have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        have hfac : (k : ℝ) ^ (-s.re) = (k : ℝ) ^ (1 - s.re) * ((k : ℝ))⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hk_pos]; congr 1; ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hk_pos.le hk_le (by linarith)) (by positivity)
      calc ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-s.re)
          ≤ (N : ℝ) ^ (1 - s.re) * (1 + Real.log N) :=
            ha.trans (mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log hN1) (Real.rpow_nonneg hN_pos.le _))
        _ ≤ |s.im| ^ (1 - s.re) * (1 + Real.log |s.im|) :=
            mul_le_mul (Real.rpow_le_rpow hN_pos.le hN_le (by linarith)) (by linarith)
              (by positivity) (Real.rpow_nonneg (by positivity) _)
    calc ∑ k ∈ Finset.Icc 1 N, Real.log k * (k : ℝ) ^ (-s.re)
        ≤ Real.log N * (|s.im| ^ (1 - s.re) * (1 + Real.log |s.im|)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (Real.log_nonneg hN1R))
      _ ≤ Real.log |s.im| * (|s.im| ^ (1 - s.re) * (1 + Real.log |s.im|)) :=
          mul_le_mul_of_nonneg_right hlogN_le (by positivity)
      _ = |s.im| ^ (1 - s.re) * (Real.log |s.im| * (1 + Real.log |s.im|)) := by ring
  set L : ℝ := 1 + Real.log |s.im| + 1 / s.re
  have hL_ge : 1 ≤ L := by simp only [L]; linarith
  have hL_sq_terms : Real.log |s.im| / s.re + 1 / s.re ^ 2 ≤ L ^ 2 := by
    have h1 : Real.log |s.im| / s.re = Real.log |s.im| * (1 / s.re) := by ring
    have h2 : 1 / s.re ^ 2 = (1 / s.re) ^ 2 := by ring
    rw [h1, h2]
    have hLdef : L = 1 + Real.log |s.im| + 1 / s.re := rfl
    nlinarith [sq_nonneg (Real.log |s.im|), sq_nonneg (1 / s.re)]
  have hnn : 0 ≤ |s.im| ^ (1 - s.re) := Real.rpow_nonneg (by positivity) _
  rcases hχ with rfl | hχne
  · rw [DirichletCharacter.LFunction_modOne_eq]
    have hsne1 : s ≠ 1 := fun h => by rw [h, one_im, abs_zero] at ht; linarith
    rw [deriv_riemannZeta_abel hN1 hs0 hsne1]
    have hbd1 : ‖-(∑ k ∈ Finset.Icc 1 N, (Real.log k : ℂ) * (k : ℂ) ^ (-s))‖ ≤
        |s.im| ^ (1 - s.re) * L ^ 2 := by
      rw [norm_neg]
      calc ‖∑ k ∈ Finset.Icc 1 N, (Real.log k : ℂ) * (k : ℂ) ^ (-s)‖
          ≤ ∑ k ∈ Finset.Icc 1 N, ‖(Real.log k : ℂ) * (k : ℂ) ^ (-s)‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.Icc 1 N, Real.log k * (k : ℝ) ^ (-s.re) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hk1)),
              Complex.norm_natCast_cpow_of_pos (by omega)]; simp
        _ ≤ |s.im| ^ (1 - s.re) * (Real.log |s.im| * (1 + Real.log |s.im|)) := hsum_log_bd
        _ ≤ |s.im| ^ (1 - s.re) * L ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ hnn
            have hLdef : L = 1 + Real.log |s.im| + 1 / s.re := rfl
            nlinarith
    have hbd2 : ‖((Real.log N : ℂ) * (s - 1) + 1) * (N : ℂ) ^ (1 - s) / (s - 1) ^ 2‖ ≤
        |s.im| ^ (1 - s.re) * L := by
      have hden1 : 1 ≤ ‖s - 1‖ := by
        have := Complex.abs_im_le_norm (s - 1)
        simp only [sub_im, one_im, sub_zero] at this
        linarith
      rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast_cpow_of_pos (by omega)]
      have hre : (1 - s).re = 1 - s.re := by simp
      rw [hre]
      have hnum : ‖(Real.log N : ℂ) * (s - 1) + 1‖ ≤ (Real.log N + 1) * ‖s - 1‖ := by
        calc ‖(Real.log N : ℂ) * (s - 1) + 1‖
            ≤ ‖(Real.log N : ℂ) * (s - 1)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ = Real.log N * ‖s - 1‖ + 1 := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hN1R), norm_one]
          _ ≤ Real.log N * ‖s - 1‖ + 1 * ‖s - 1‖ := by linarith
          _ = (Real.log N + 1) * ‖s - 1‖ := by ring
      have hNpow : (N : ℝ) ^ (1 - s.re) ≤ |s.im| ^ (1 - s.re) :=
        Real.rpow_le_rpow hN_pos.le hN_le (by linarith)
      calc ‖(Real.log N : ℂ) * (s - 1) + 1‖ * (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ ^ 2
          ≤ ((Real.log N + 1) * ‖s - 1‖) * |s.im| ^ (1 - s.re) / (1 * ‖s - 1‖) := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul hnum hNpow (Real.rpow_nonneg hN_pos.le _) (by positivity))
              (by positivity) ?_
            rw [sq]; nlinarith
        _ = |s.im| ^ (1 - s.re) * (1 + Real.log N) := by
            field_simp [show (‖s - 1‖ : ℝ) ≠ 0 by linarith]; ring
        _ ≤ |s.im| ^ (1 - s.re) * L := by
            refine mul_le_mul_of_nonneg_left ?_ hnn
            simp only [L]; linarith
    have hbd3 : ‖∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤
        2 * |s.im| ^ (1 - s.re) * L := by
      have hint_bd : ‖∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤
          (N : ℝ) ^ (-s.re) / s.re := by
        rw [← integral_rpow_neg_add_one_Ioi hN_pos hs0]
        refine norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt (by linarith) hN_pos) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := hN_pos.trans ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)),
          Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        have hre : (-(s + 1)).re = -(s.re + 1) := by simp
        rw [hre]
        exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _) (by linarith [Nat.lt_floor_add_one t])
      calc ‖∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
          ≤ (2 * |s.im| ^ (-s.re)) / s.re := hint_bd.trans (div_le_div_of_nonneg_right hN_neg hs0.le)
        _ ≤ (2 * |s.im| ^ (1 - s.re)) / s.re :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le_pow (by norm_num)) hs0.le
        _ = 2 * |s.im| ^ (1 - s.re) * (1 / s.re) := by ring
        _ ≤ 2 * |s.im| ^ (1 - s.re) * L := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simp only [L]; linarith
    have hbd4 : ‖s * ∫ t in Ioi (N : ℝ),
        ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤
        4 * |s.im| ^ (1 - s.re) * L ^ 2 := by
      rw [norm_mul]
      have hint_bd : ‖∫ t in Ioi (N : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤
          (Real.log N / s.re + 1 / s.re ^ 2) * (N : ℝ) ^ (-s.re) := by
        rw [← integral_log_mul_rpow_Ioi hN1R hs0]
        have hint_real : IntegrableOn (fun t : ℝ => Real.log t * t ^ (-(s.re + 1))) (Ioi (N : ℝ)) := by
          let ε : ℝ := s.re / 2
          have hε : 0 < ε := half_pos hs0
          refine ((integrableOn_Ioi_rpow_of_lt (a := -(1 + ε)) (by linarith) hN_pos).const_mul ε⁻¹).mono' ?_ ?_
          · exact ((Real.continuousOn_log.mono fun t ht => (hN_pos.trans ht).ne').mul
              (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (hN_pos.trans ht).ne')).aestronglyMeasurable
              measurableSet_Ioi
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht1 : 1 ≤ t := hN1R.trans ht.le
            have ht_pos : 0 < t := hN_pos.trans ht
            have hlog : Real.log t ≤ ε⁻¹ * t ^ ε := by
              have h0 : ε * Real.log t ≤ Real.exp (ε * Real.log t) :=
                by linarith [Real.add_one_le_exp (ε * Real.log t)]
              rw [mul_comm, ← Real.rpow_def_of_pos ht_pos] at h0
              exact (le_inv_mul_iff₀ hε).mpr (by linarith)
            rw [Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg ht1) (Real.rpow_nonneg ht_pos.le _))]
            calc Real.log t * t ^ (-(s.re + 1)) ≤ (ε⁻¹ * t ^ ε) * t ^ (-(s.re + 1)) :=
                  mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg ht_pos.le _)
              _ = ε⁻¹ * t ^ (ε + -(s.re + 1)) := by rw [mul_assoc, ← Real.rpow_add ht_pos]
              _ = ε⁻¹ * t ^ (-(1 + ε)) := by congr 2; simp only [ε]; ring
        refine norm_integral_le_of_norm_le hint_real ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht1 : 1 ≤ t := hN1R.trans ht.le
        have ht_pos : 0 < t := hN_pos.trans ht
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)),
          Real.norm_of_nonneg (Real.log_nonneg ht1),
          Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        have hre : (-(s + 1)).re = -(s.re + 1) := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (Real.log_nonneg ht1) (by linarith [Nat.lt_floor_add_one t]))
          (Real.rpow_nonneg ht_pos.le _)
      calc ‖s‖ * ‖∫ t in Ioi (N : ℝ),
              ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1))‖
          ≤ (2 * |s.im|) * ((Real.log N / s.re + 1 / s.re ^ 2) * (N : ℝ) ^ (-s.re)) :=
            mul_le_mul hnorm_s hint_bd (norm_nonneg _) (by positivity)
        _ ≤ (2 * |s.im|) * ((Real.log |s.im| / s.re + 1 / s.re ^ 2) * (2 * |s.im| ^ (-s.re))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul (add_le_add_left (div_le_div_of_nonneg_right hlogN_le hs0.le) _)
                hN_neg (Real.rpow_nonneg hN_pos.le _) (by positivity)) (by positivity)
        _ = 4 * (|s.im| * |s.im| ^ (-s.re)) * (Real.log |s.im| / s.re + 1 / s.re ^ 2) := by ring
        _ = 4 * |s.im| ^ (1 - s.re) * (Real.log |s.im| / s.re + 1 / s.re ^ 2) := by rw [ht_pow_mul]
        _ ≤ 4 * |s.im| ^ (1 - s.re) * L ^ 2 :=
            mul_le_mul_of_nonneg_left hL_sq_terms (by positivity)
    have htri : ‖-(∑ k ∈ Finset.Icc 1 N, (Real.log k : ℂ) * (k : ℂ) ^ (-s)) -
          (((Real.log N : ℂ) * (s - 1) + 1) * (N : ℂ) ^ (1 - s) / (s - 1) ^ 2) -
          (∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) +
          s * ∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤
        ‖-(∑ k ∈ Finset.Icc 1 N, (Real.log k : ℂ) * (k : ℂ) ^ (-s))‖ +
        ‖((Real.log N : ℂ) * (s - 1) + 1) * (N : ℂ) ^ (1 - s) / (s - 1) ^ 2‖ +
        ‖∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ +
        ‖s * ∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1))‖ := by
      linarith [norm_add_le
        (-(∑ k ∈ Finset.Icc 1 N, (Real.log k : ℂ) * (k : ℂ) ^ (-s)) -
          (((Real.log N : ℂ) * (s - 1) + 1) * (N : ℂ) ^ (1 - s) / (s - 1) ^ 2) -
          (∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))))
        (s * ∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1))),
        norm_sub_le
          (-(∑ k ∈ Finset.Icc 1 N, (Real.log k : ℂ) * (k : ℂ) ^ (-s)) -
            (((Real.log N : ℂ) * (s - 1) + 1) * (N : ℂ) ^ (1 - s) / (s - 1) ^ 2))
          (∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))),
        norm_sub_le (-(∑ k ∈ Finset.Icc 1 N, (Real.log k : ℂ) * (k : ℂ) ^ (-s)))
          (((Real.log N : ℂ) * (s - 1) + 1) * (N : ℂ) ^ (1 - s) / (s - 1) ^ 2)]
    have hL_le_sq : L ≤ L ^ 2 := by nlinarith
    calc _ ≤ |s.im| ^ (1 - s.re) * L ^ 2 + |s.im| ^ (1 - s.re) * L +
            2 * |s.im| ^ (1 - s.re) * L + 4 * |s.im| ^ (1 - s.re) * L ^ 2 := by linarith
      _ ≤ (30 * ((1 : ℕ) : ℝ)) * |s.im| ^ (1 - s.re) * L ^ 2 := by push_cast; nlinarith
  · -- Case `χ ≠ 1`
    rw [deriv_LFunction_abel_nontriv hχne hN1 hs0]
    have hbd1 : ‖-(∑ k ∈ Finset.Icc 1 N, χ k * (Real.log k : ℂ) * (k : ℂ) ^ (-s))‖ ≤
        |s.im| ^ (1 - s.re) * L ^ 2 := by
      rw [norm_neg]
      calc ‖∑ k ∈ Finset.Icc 1 N, χ k * (Real.log k : ℂ) * (k : ℂ) ^ (-s)‖
          ≤ ∑ k ∈ Finset.Icc 1 N, ‖χ k * (Real.log k : ℂ) * (k : ℂ) ^ (-s)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 N, Real.log k * (k : ℝ) ^ (-s.re) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            rw [norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hk1)),
              Complex.norm_natCast_cpow_of_pos (by omega)]
            simp only [neg_re]
            exact mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_left (Real.log_nonneg (by exact_mod_cast hk1))
                (DirichletCharacter.norm_le_one χ k))
              (Real.rpow_nonneg (Nat.cast_nonneg k) _)
        _ ≤ |s.im| ^ (1 - s.re) * (Real.log |s.im| * (1 + Real.log |s.im|)) := hsum_log_bd
        _ ≤ |s.im| ^ (1 - s.re) * L ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ hnn
            have hLdef : L = 1 + Real.log |s.im| + 1 / s.re := rfl
            nlinarith
    have hbd2 : ‖charPartialSum χ N * (Real.log N : ℂ) * (N : ℂ) ^ (-s)‖ ≤
        2 * (q : ℝ) * |s.im| ^ (1 - s.re) * L := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hN1R),
        Complex.norm_natCast_cpow_of_pos (by omega)]
      simp only [neg_re]
      calc ‖charPartialSum χ N‖ * Real.log N * (N : ℝ) ^ (-s.re)
          ≤ (q : ℝ) * Real.log |s.im| * (2 * |s.im| ^ (-s.re)) :=
            mul_le_mul
              (mul_le_mul (norm_charPartialSum_le hχne _) hlogN_le (Real.log_nonneg hN1R) (by positivity))
              hN_neg (Real.rpow_nonneg hN_pos.le _) (by positivity)
        _ ≤ (q : ℝ) * L * (2 * |s.im| ^ (1 - s.re)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by simp only [L]; linarith) (by positivity))
              (mul_le_mul_of_nonneg_left hpow_le_pow (by norm_num)) (by positivity) (by positivity)
        _ = 2 * (q : ℝ) * |s.im| ^ (1 - s.re) * L := by ring
    have hbd3 : ‖∫ t in Ioi (N : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(s + 1))‖ ≤
        2 * (q : ℝ) * |s.im| ^ (1 - s.re) * L := by
      have hint_bd : ‖∫ t in Ioi (N : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(s + 1))‖ ≤
          (q : ℝ) * ((N : ℝ) ^ (-s.re) / s.re) := by
        rw [← integral_rpow_neg_add_one_Ioi hN_pos hs0, ← integral_const_mul]
        refine norm_integral_le_of_norm_le
          ((integrableOn_Ioi_rpow_of_lt (by linarith) hN_pos).const_mul (q : ℝ)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := hN_pos.trans ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        have hre : (-(s + 1)).re = -(s.re + 1) := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right (norm_charPartialSum_le hχne t) (Real.rpow_nonneg ht_pos.le _)
      calc ‖∫ t in Ioi (N : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(s + 1))‖
          ≤ (q : ℝ) * ((2 * |s.im| ^ (-s.re)) / s.re) :=
            hint_bd.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hN_neg hs0.le) (by positivity))
        _ ≤ (q : ℝ) * ((2 * |s.im| ^ (1 - s.re)) / s.re) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le_pow (by norm_num)) hs0.le)
              (by positivity)
        _ = 2 * (q : ℝ) * |s.im| ^ (1 - s.re) * (1 / s.re) := by ring
        _ ≤ 2 * (q : ℝ) * |s.im| ^ (1 - s.re) * L :=
            mul_le_mul_of_nonneg_left (by simp only [L]; linarith) (by positivity)
    have hbd4 : ‖s * ∫ t in Ioi (N : ℝ),
        charPartialSum χ t * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤
        4 * (q : ℝ) * |s.im| ^ (1 - s.re) * L ^ 2 := by
      rw [norm_mul]
      have hint_bd : ‖∫ t in Ioi (N : ℝ),
          charPartialSum χ t * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤
          (q : ℝ) * ((Real.log N / s.re + 1 / s.re ^ 2) * (N : ℝ) ^ (-s.re)) := by
        rw [← integral_log_mul_rpow_Ioi hN1R hs0, ← integral_const_mul]
        have hint_real : IntegrableOn (fun t : ℝ => (q : ℝ) * (Real.log t * t ^ (-(s.re + 1)))) (Ioi (N : ℝ)) := by
          refine Integrable.const_mul ?_ (q : ℝ)
          let ε : ℝ := s.re / 2
          have hε : 0 < ε := half_pos hs0
          refine ((integrableOn_Ioi_rpow_of_lt (a := -(1 + ε)) (by linarith) hN_pos).const_mul ε⁻¹).mono' ?_ ?_
          · exact ((Real.continuousOn_log.mono fun t ht => (hN_pos.trans ht).ne').mul
              (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (hN_pos.trans ht).ne')).aestronglyMeasurable
              measurableSet_Ioi
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht1 : 1 ≤ t := hN1R.trans ht.le
            have ht_pos : 0 < t := hN_pos.trans ht
            have hlog : Real.log t ≤ ε⁻¹ * t ^ ε := by
              have h0 : ε * Real.log t ≤ Real.exp (ε * Real.log t) :=
                by linarith [Real.add_one_le_exp (ε * Real.log t)]
              rw [mul_comm, ← Real.rpow_def_of_pos ht_pos] at h0
              exact (le_inv_mul_iff₀ hε).mpr (by linarith)
            rw [Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg ht1) (Real.rpow_nonneg ht_pos.le _))]
            calc Real.log t * t ^ (-(s.re + 1)) ≤ (ε⁻¹ * t ^ ε) * t ^ (-(s.re + 1)) :=
                  mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg ht_pos.le _)
              _ = ε⁻¹ * t ^ (ε + -(s.re + 1)) := by rw [mul_assoc, ← Real.rpow_add ht_pos]
              _ = ε⁻¹ * t ^ (-(1 + ε)) := by congr 2; simp only [ε]; ring
        refine norm_integral_le_of_norm_le hint_real ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht1 : 1 ≤ t := hN1R.trans ht.le
        have ht_pos : 0 < t := hN_pos.trans ht
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg ht1),
          Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        have hre : (-(s + 1)).re = -(s.re + 1) := by simp
        rw [hre, mul_assoc]
        exact mul_le_mul_of_nonneg_right (norm_charPartialSum_le hχne t)
          (mul_nonneg (Real.log_nonneg ht1) (Real.rpow_nonneg ht_pos.le _))
      calc ‖s‖ * ‖∫ t in Ioi (N : ℝ), charPartialSum χ t * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1))‖
          ≤ (2 * |s.im|) * ((q : ℝ) * ((Real.log N / s.re + 1 / s.re ^ 2) * (N : ℝ) ^ (-s.re))) :=
            mul_le_mul hnorm_s hint_bd (norm_nonneg _) (by positivity)
        _ ≤ (2 * |s.im|) * ((q : ℝ) * ((Real.log |s.im| / s.re + 1 / s.re ^ 2) * (2 * |s.im| ^ (-s.re)))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul (add_le_add_left (div_le_div_of_nonneg_right hlogN_le hs0.le) _)
                hN_neg (Real.rpow_nonneg hN_pos.le _) (by positivity)) (by positivity)) (by positivity)
        _ = 4 * (q : ℝ) * (|s.im| * |s.im| ^ (-s.re)) * (Real.log |s.im| / s.re + 1 / s.re ^ 2) := by ring
        _ = 4 * (q : ℝ) * |s.im| ^ (1 - s.re) * (Real.log |s.im| / s.re + 1 / s.re ^ 2) := by rw [ht_pow_mul]
        _ ≤ 4 * (q : ℝ) * |s.im| ^ (1 - s.re) * L ^ 2 :=
            mul_le_mul_of_nonneg_left hL_sq_terms (by positivity)
    have htri : ‖-(∑ k ∈ Finset.Icc 1 N, χ k * (Real.log k : ℂ) * (k : ℂ) ^ (-s)) +
          charPartialSum χ N * (Real.log N : ℂ) * (N : ℂ) ^ (-s) +
          (∫ t in Ioi (N : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(s + 1))) -
          s * ∫ t in Ioi (N : ℝ), charPartialSum χ t * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤
        ‖-(∑ k ∈ Finset.Icc 1 N, χ k * (Real.log k : ℂ) * (k : ℂ) ^ (-s))‖ +
        ‖charPartialSum χ N * (Real.log N : ℂ) * (N : ℂ) ^ (-s)‖ +
        ‖∫ t in Ioi (N : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(s + 1))‖ +
        ‖s * ∫ t in Ioi (N : ℝ), charPartialSum χ t * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1))‖ := by
      linarith [norm_sub_le
        (-(∑ k ∈ Finset.Icc 1 N, χ k * (Real.log k : ℂ) * (k : ℂ) ^ (-s)) +
          charPartialSum χ N * (Real.log N : ℂ) * (N : ℂ) ^ (-s) +
          (∫ t in Ioi (N : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(s + 1))))
        (s * ∫ t in Ioi (N : ℝ), charPartialSum χ t * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1))),
        norm_add_le
          (-(∑ k ∈ Finset.Icc 1 N, χ k * (Real.log k : ℂ) * (k : ℂ) ^ (-s)) +
            charPartialSum χ N * (Real.log N : ℂ) * (N : ℂ) ^ (-s))
          (∫ t in Ioi (N : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(s + 1))),
        norm_add_le (-(∑ k ∈ Finset.Icc 1 N, χ k * (Real.log k : ℂ) * (k : ℂ) ^ (-s)))
          (charPartialSum χ N * (Real.log N : ℂ) * (N : ℂ) ^ (-s))]
    have hL_le_sq : L ≤ L ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_right (by linarith) hL_ge
    have hA : |s.im| ^ (1 - s.re) * L ^ 2 ≤ (q : ℝ) * |s.im| ^ (1 - s.re) * L ^ 2 := by
      rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hq1
    have hB : 2 * (q : ℝ) * |s.im| ^ (1 - s.re) * L ≤ 2 * (q : ℝ) * |s.im| ^ (1 - s.re) * L ^ 2 :=
      mul_le_mul_of_nonneg_left hL_le_sq (by positivity)
    have hC : 0 ≤ (q : ℝ) * |s.im| ^ (1 - s.re) * L ^ 2 := by positivity
    calc _ ≤ |s.im| ^ (1 - s.re) * L ^ 2 +
            2 * (q : ℝ) * |s.im| ^ (1 - s.re) * L +
            2 * (q : ℝ) * |s.im| ^ (1 - s.re) * L +
            4 * (q : ℝ) * |s.im| ^ (1 - s.re) * L ^ 2 := by linarith [htri, hbd1, hbd2, hbd3, hbd4]
      _ ≤ (q : ℝ) * |s.im| ^ (1 - s.re) * L ^ 2 +
            2 * (q : ℝ) * |s.im| ^ (1 - s.re) * L ^ 2 +
            2 * (q : ℝ) * |s.im| ^ (1 - s.re) * L ^ 2 +
            4 * (q : ℝ) * |s.im| ^ (1 - s.re) * L ^ 2 := by linarith [hA, hB]
      _ ≤ (30 * (q : ℝ)) * |s.im| ^ (1 - s.re) * L ^ 2 := by linarith [hC]

/-! ### Entire Pole-Cancelled `F_char`, 3-4-1 Inequality, and Dirichlet Zero-Free Strip -/

/-- Entire function associated to `χ : DirichletCharacter ℂ q`: `(s - 1) * L(s, 1_q)` if `χ = 1`,
and `L(s, χ)` if `χ ≠ 1`. -/
def F_char {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else DirichletCharacter.LFunction χ

/-- Regularized completed logarithmic derivative `G_arch χ + logDeriv (F_char χ)` (holomorphic at `s = 1`
and throughout the zero-free strip). -/
def Λ_logDeriv_reg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  G_arch χ s + logDeriv (F_char χ) s

lemma differentiable_F_char {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (F_char χ) := by
  unfold F_char
  split_ifs with hχ
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · exact DirichletCharacter.differentiable_LFunction hχ

lemma F_char_eq_of_ne_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    F_char χ s = (if χ = 1 then s - 1 else 1) * DirichletCharacter.LFunction χ s := by
  unfold F_char
  split_ifs with hχ
  · subst hχ
    simp [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
      DirichletCharacter.LFunctionTrivChar]
  · simp

lemma F_char_ne_zero_of_one_le_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 ≤ s.re) : F_char χ s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1
    unfold F_char
    split_ifs with hχ
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp)
  · rw [F_char_eq_of_ne_one χ hs1]
    refine mul_ne_zero ?_ (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hs1) hs)
    split_ifs
    · exact sub_ne_zero.mpr hs1
    · exact one_ne_zero

lemma Λ_logDeriv_reg_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s ≠ 1 ∨ χ ≠ 1) (hL : DirichletCharacter.LFunction χ s ≠ 0) :
    Λ_logDeriv_reg χ s = Λ_logDeriv χ s + if χ = 1 then (s - 1)⁻¹ else 0 := by
  rw [Λ_logDeriv_eq χ hs0 hs1 hL, Λ_logDeriv_reg]
  by_cases hχ : χ = 1
  · subst hχ
    have hsne : s ≠ 1 := hs1.resolve_right (by simp)
    have hev : F_char (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 s]
        fun z => (z - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) z := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hsne] with z hz
      simpa using F_char_eq_of_ne_one (1 : DirichletCharacter ℂ q) hz
    have hld : logDeriv (F_char (1 : DirichletCharacter ℂ q)) s =
        logDeriv (fun z => (z - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) z) s := by
      rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    rw [hld, logDeriv_fun_mul (f := fun z => z - 1) s (sub_ne_zero.mpr hsne) hL
      (by fun_prop) (DirichletCharacter.differentiableAt_LFunction _ s (Or.inl hsne))]
    have h1 : logDeriv (fun z : ℂ => z - 1) s = (s - 1)⁻¹ := by
      rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
    rw [h1]; simp; ring
  · simp only [F_char, hχ, ↓reduceIte, add_zero]

/-- Uniform polynomial upper bound on `F_char χ` on the half-plane `1 / 2 ≤ s.re`. -/
lemma norm_F_char_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖F_char χ s‖ ≤ (8 * (q : ℝ) * (2 ^ q.primeFactors.card : ℝ)) * (1 + ‖s‖) ^ 2 := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
  have h2pf : (1 : ℝ) ≤ (2 : ℝ) ^ q.primeFactors.card := one_le_pow₀ (by norm_num)
  by_cases hχ : χ = 1
  · subst hχ
    -- For `χ = 1`, `F_char 1 s = (∏ p ∈ q.primeFactors, (1 - p^(-s))) * ((s - 1) * riemannZeta s)` for `s ≠ 1`,
    -- and by continuity also at `s = 1`!
    have hne_bd : ∀ z : ℂ, 1 / 2 ≤ z.re → z ≠ 1 →
        ‖F_char (1 : DirichletCharacter ℂ q) z‖ ≤
          (8 * (q : ℝ) * (2 ^ q.primeFactors.card : ℝ)) * (1 + ‖z‖) ^ 2 := by
      intro z hz hzne
      rw [F_char_eq_of_ne_one _ hzne]
      simp only [↓reduceIte]
      change ‖(z - 1) * DirichletCharacter.LFunctionTrivChar q z‖ ≤ _
      rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hzne,
        show (z - 1) * ((∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))) * riemannZeta z) =
          (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))) * ((z - 1) * riemannZeta z) by ring,
        norm_mul]
      have hprod_le : ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))‖ ≤ (2 : ℝ) ^ q.primeFactors.card := by
        rw [norm_prod]
        have hterm : ∀ p ∈ q.primeFactors, ‖1 - (p : ℂ) ^ (-z)‖ ≤ 2 := fun p hp => by
          have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
          calc ‖1 - (p : ℂ) ^ (-z)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-z)‖ := norm_sub_le _ _
            _ = 1 + (p : ℝ) ^ (-z.re) := by
                rw [norm_one, Complex.norm_natCast_cpow_of_pos hp_pos]; simp
            _ ≤ 1 + 1 := add_le_add le_rfl (Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith))
            _ = 2 := by norm_num
        have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, ‖1 - (p : ℂ) ^ (-z)‖ ≤ 2) →
            ∏ p ∈ s, ‖1 - (p : ℂ) ^ (-z)‖ ≤ (2 : ℝ) ^ s.card := fun s => by
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ih =>
            intro h
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
            exact mul_le_mul (h a (Finset.mem_insert_self a s))
              (ih fun p hp => h p (Finset.mem_insert_of_mem hp))
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by norm_num)
        exact hgen q.primeFactors hterm
      have hzeta_le : ‖(z - 1) * riemannZeta z‖ ≤ 8 * (1 + ‖z‖) ^ 2 := by
        rw [riemannZeta_abel (N := 1) le_rfl (by linarith) hzne]
        have hsum1 : ∑ k ∈ Finset.Icc (1 : ℕ) 1, (k : ℂ) ^ (-z) = 1 := by simp
        rw [hsum1, Nat.cast_one (R := ℂ), Nat.cast_one (R := ℝ), one_cpow, mul_sub, mul_add, mul_one,
          mul_div_cancel₀ _ (sub_ne_zero.mpr hzne)]
        have hint_le : ‖∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ ≤ 2 := by
          have h1 : ‖∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ ≤
              (1 : ℝ) ^ (-z.re) / z.re := by
            rw [← integral_rpow_neg_add_one_Ioi zero_lt_one (by linarith)]
            refine norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht_pos : 0 < t := zero_lt_one.trans ht
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)),
              Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
            have hre : (-(z + 1)).re = -(z.re + 1) := by simp
            rw [hre]
            exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _) (by linarith [Nat.lt_floor_add_one t])
          rw [Real.one_rpow] at h1
          exact h1.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
        have hzm1 : ‖z - 1‖ ≤ 1 + ‖z‖ := by
          linarith [norm_sub_le z 1, show (‖(1 : ℂ)‖ : ℝ) = 1 from norm_one]
        calc ‖(z - 1) + 1 - (z - 1) * (z * ∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))‖
            ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ + ‖z - 1‖ * (‖z‖ * ‖∫ t in Ioi (1 : ℝ),
                ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖) := by
              rw [← norm_mul, ← norm_mul]
              linarith [norm_sub_le ((z - 1) + 1)
                ((z - 1) * (z * ∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))),
                norm_add_le (z - 1) 1]
          _ ≤ (1 + ‖z‖) + 1 + (1 + ‖z‖) * (‖z‖ * 2) := by
              have hmul_le : ‖z - 1‖ * (‖z‖ * ‖∫ t in Ioi (1 : ℝ),
                  ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖) ≤ (1 + ‖z‖) * (‖z‖ * 2) :=
                mul_le_mul hzm1 (mul_le_mul_of_nonneg_left hint_le (norm_nonneg z)) (by positivity) (by positivity)
              rw [norm_one]; linarith
          _ ≤ 8 * (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
      calc ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))‖ * ‖(z - 1) * riemannZeta z‖
          ≤ (2 : ℝ) ^ q.primeFactors.card * (8 * (1 + ‖z‖) ^ 2) :=
            mul_le_mul hprod_le hzeta_le (norm_nonneg _) (by positivity)
        _ ≤ (2 : ℝ) ^ q.primeFactors.card * (8 * (q : ℝ) * (1 + ‖z‖) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith [sq_nonneg (1 + ‖z‖)]
        _ = (8 * (q : ℝ) * (2 ^ q.primeFactors.card : ℝ)) * (1 + ‖z‖) ^ 2 := by ring
    by_cases hs1 : s = 1
    · subst hs1
      have hseq : Tendsto (fun n : ℕ => (1 : ℂ) + ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
        have h0 : Tendsto (fun n : ℕ => ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
          have h := (Complex.continuous_ofReal.tendsto 0).comp
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
          simpa [Function.comp_def] using h
        simpa using tendsto_const_nhds.add h0
      have hlimL := ((differentiable_F_char (1 : DirichletCharacter ℂ q)).continuous.norm.tendsto 1).comp hseq
      have hcontR : Continuous (fun z : ℂ => (8 * (q : ℝ) * (2 ^ q.primeFactors.card : ℝ)) * (1 + ‖z‖) ^ 2) :=
        continuous_const.mul ((continuous_const.add continuous_norm).pow 2)
      have hlimR := (hcontR.tendsto 1).comp hseq
      refine le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall fun n => ?_)
      refine hne_bd _ ?_ ?_
      · rw [add_re, one_re, ofReal_re]
        linarith [show (0 : ℝ) < (((n + 1 : ℕ) : ℝ))⁻¹ by positivity]
      · intro h
        have hre := congrArg Complex.re h
        rw [add_re, one_re, ofReal_re] at hre
        have hpos : (0 : ℝ) < (((n + 1 : ℕ) : ℝ))⁻¹ := by positivity
        linarith
    · exact hne_bd s hs hs1
  · -- Case `χ ≠ 1`: `F_char χ = LFunction χ`, use `LFunction_abel_nontriv` at `N = 1`
    simp only [F_char, hχ, ↓reduceIte]
    rw [LFunction_abel_nontriv hχ (N := 1) le_rfl (by linarith)]
    have hsum1 : ∑ k ∈ Finset.Icc (1 : ℕ) 1, χ k * (k : ℂ) ^ (-s) = 1 := by simp
    have hS1 : charPartialSum χ 1 = 1 := by simp [charPartialSum]
    rw [hsum1, Nat.cast_one (R := ℝ), Nat.cast_one (R := ℂ), hS1, one_cpow, mul_one, sub_self, zero_add, norm_mul]
    have hint_le : ‖∫ t in Ioi (1 : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(s + 1))‖ ≤ 2 * (q : ℝ) := by
      have h1 : ‖∫ t in Ioi (1 : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(s + 1))‖ ≤
          (q : ℝ) * ((1 : ℝ) ^ (-s.re) / s.re) := by
        rw [← integral_rpow_neg_add_one_Ioi zero_lt_one (by linarith), ← integral_const_mul]
        refine norm_integral_le_of_norm_le
          ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (q : ℝ)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        have hre : (-(s + 1)).re = -(s.re + 1) := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right (norm_charPartialSum_le hχ t) (Real.rpow_nonneg ht_pos.le _)
      rw [Real.one_rpow] at h1
      have hinv : 1 / s.re ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      calc _ ≤ (q : ℝ) * (1 / s.re) := h1
        _ ≤ (q : ℝ) * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 2 * (q : ℝ) := by ring
    calc ‖s‖ * ‖∫ t in Ioi (1 : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(s + 1))‖
        ≤ ‖s‖ * (2 * (q : ℝ)) := mul_le_mul_of_nonneg_left hint_le (norm_nonneg s)
      _ ≤ (1 + ‖s‖) ^ 2 * (2 * (q : ℝ)) :=
          mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg s]) (by positivity)
      _ ≤ (1 + ‖s‖) ^ 2 * (8 * (q : ℝ) * (2 ^ q.primeFactors.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      _ = (8 * (q : ℝ) * (2 ^ q.primeFactors.card : ℝ)) * (1 + ‖s‖) ^ 2 := by ring

/-- Lower bound `(s.re - 1)^2 / 4 ≤ ‖F_char χ s‖` for `1 < s.re ≤ 2` via Möbius inversion. -/
lemma norm_F_char_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs1 : 1 < s.re) (hs2 : s.re ≤ 2) :
    (s.re - 1) ^ 2 / 4 ≤ ‖F_char χ s‖ := by
  have hs_ne1 : s ≠ 1 := fun h => by rw [h, one_re] at hs1; exact lt_irrefl 1 hs1
  have hsum_χ : LSeriesSummable (fun n : ℕ => χ n) s :=
    (DirichletCharacter.LSeriesSummable_iff (NeZero.ne q) χ).mpr hs1
  let μ_χ : ℕ → ℂ := fun n => χ n * (ArithmeticFunction.moebius n : ℂ)
  have hsum_μ : LSeriesSummable μ_χ s := by
    have h1 := LSeriesSummable_one_iff.mpr hs1
    rw [LSeriesSummable, ← summable_norm_iff] at h1 ⊢
    refine h1.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    unfold LSeries.term
    split_ifs with hn
    · simp
    · simp only [μ_χ, Pi.one_apply, norm_div, norm_mul, norm_one]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      have hmoeb : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      calc ‖χ n‖ * ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 * 1 :=
            mul_le_mul (DirichletCharacter.norm_le_one χ n) hmoeb (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hprod : LSeries (fun n : ℕ => χ n) s * LSeries μ_χ s = 1 := by
    rw [← LSeries_convolution' hsum_χ hsum_μ]
    have hconv := DirichletCharacter.convolution_mul_moebius χ
    have heq : LSeries.convolution (fun n : ℕ => χ n) μ_χ = LSeries.delta := hconv
    rw [heq, LSeries_delta, Pi.one_apply]
  have hμ_le : ‖LSeries μ_χ s‖ ≤ 4 / (s.re - 1) := by
    have h1 : LSeriesSummable (1 : ℕ → ℂ) (s.re : ℂ) := LSeriesSummable_one_iff.mpr (by simpa using hs1)
    have hnorm_sum : Summable (fun n : ℕ => ‖LSeries.term (1 : ℕ → ℂ) (s.re : ℂ) n‖) := by
      rw [LSeriesSummable, ← summable_norm_iff] at h1; exact h1
    have hterm_le : ∀ n : ℕ, ‖LSeries.term μ_χ s n‖ ≤ ‖LSeries.term (1 : ℕ → ℂ) (s.re : ℂ) n‖ := fun n => by
      unfold LSeries.term
      split_ifs with hn
      · simp
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        simp only [μ_χ, Pi.one_apply, norm_div, norm_mul, norm_one,
          Complex.norm_natCast_cpow_of_pos hn_pos, ofReal_re]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hmoeb : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        calc ‖χ n‖ * ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 * 1 :=
              mul_le_mul (DirichletCharacter.norm_le_one χ n) hmoeb (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have hle_zeta : ‖LSeries μ_χ s‖ ≤ (riemannZeta (s.re : ℂ)).re := by
      rw [LSeries]
      have htsum_eq : ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (s.re : ℂ) n‖ = (riemannZeta (s.re : ℂ)).re := by
        rw [← LSeries_one_eq_riemannZeta (by simpa using hs1), LSeries, Complex.re_tsum h1]
        refine tsum_congr fun n => ?_
        unfold LSeries.term
        split_ifs with hn
        · simp
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
          simp only [Pi.one_apply, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hn_pos, ofReal_re]
          rw [show (n : ℂ) ^ (s.re : ℂ) = (((n : ℝ) ^ s.re : ℝ) : ℂ) by
              rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n)],
            ← ofReal_one, ← ofReal_div, ofReal_re]
      rw [← htsum_eq]
      have hsum_lhs : Summable (fun n : ℕ => ‖LSeries.term μ_χ s n‖) :=
        hnorm_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
      exact (norm_tsum_le_tsum_norm hsum_lhs).trans (Summable.tsum_le_tsum hterm_le hsum_lhs hnorm_sum)
    have hzeta_re : (riemannZeta (s.re : ℂ)).re ≤ 4 / (s.re - 1) := by
      refine (Complex.re_le_norm _).trans ?_
      have hsr_ne1 : (s.re : ℂ) ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      rw [riemannZeta_abel (N := 1) le_rfl (by simp; linarith) hsr_ne1]
      have hsum1 : ∑ k ∈ Finset.Icc (1 : ℕ) 1, (k : ℂ) ^ (-(s.re : ℂ)) = 1 := by simp
      rw [hsum1, Nat.cast_one (R := ℂ), Nat.cast_one (R := ℝ), one_cpow]
      have hint_le : ‖∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-((s.re : ℂ) + 1))‖ ≤ 1 := by
        have h1' : ‖∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-((s.re : ℂ) + 1))‖ ≤
            (1 : ℝ) ^ (-s.re) / s.re := by
          rw [← integral_rpow_neg_add_one_Ioi zero_lt_one (by linarith)]
          refine norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht_pos : 0 < t := zero_lt_one.trans ht
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)),
            Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
          have hre : (-((s.re : ℂ) + 1)).re = -(s.re + 1) := by simp
          rw [hre]
          exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _) (by linarith [Nat.lt_floor_add_one t])
        rw [Real.one_rpow] at h1'
        exact h1'.trans ((div_le_one (by linarith)).mpr hs1.le)
      have hden : ‖(s.re : ℂ) - 1‖ = s.re - 1 := by
        rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hsr_norm : ‖(s.re : ℂ)‖ = s.re := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have htri : ‖(1 : ℂ) + 1 / ((s.re : ℂ) - 1) -
          (s.re : ℂ) * ∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-((s.re : ℂ) + 1))‖ ≤
          1 + 1 / (s.re - 1) + s.re * 1 := by
        calc _ ≤ ‖(1 : ℂ)‖ + ‖(1 : ℂ) / ((s.re : ℂ) - 1)‖ +
              ‖(s.re : ℂ)‖ * ‖∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-((s.re : ℂ) + 1))‖ := by
              rw [← norm_mul]
              linarith [norm_sub_le ((1 : ℂ) + 1 / ((s.re : ℂ) - 1))
                ((s.re : ℂ) * ∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-((s.re : ℂ) + 1))),
                norm_add_le (1 : ℂ) (1 / ((s.re : ℂ) - 1))]
          _ ≤ 1 + 1 / (s.re - 1) + s.re * 1 := by
              rw [norm_one, norm_div, norm_one, hden, hsr_norm]
              linarith [mul_le_mul_of_nonneg_left hint_le (show 0 ≤ s.re by linarith)]
      have hpos : 0 < s.re - 1 := by linarith
      refine htri.trans ?_
      rw [le_div_iff₀ hpos]
      have : (1 + 1 / (s.re - 1) + s.re * 1) * (s.re - 1) = (1 + s.re) * (s.re - 1) + 1 := by
        field_simp [hpos.ne']; ring
      rw [this]; nlinarith
    exact hle_zeta.trans hzeta_re
  have hL_lower : (s.re - 1) / 4 ≤ ‖DirichletCharacter.LFunction χ s‖ := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
    have h1 : (1 : ℝ) ≤ ‖LSeries (fun n : ℕ => χ n) s‖ * (4 / (s.re - 1)) := by
      have hn1 : ‖LSeries (fun n : ℕ => χ n) s * LSeries μ_χ s‖ = 1 := by rw [hprod, norm_one]
      rw [norm_mul] at hn1
      calc (1 : ℝ) = ‖LSeries (fun n : ℕ => χ n) s‖ * ‖LSeries μ_χ s‖ := hn1.symm
        _ ≤ ‖LSeries (fun n : ℕ => χ n) s‖ * (4 / (s.re - 1)) :=
            mul_le_mul_of_nonneg_left hμ_le (norm_nonneg _)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have hpos : 0 < s.re - 1 := by linarith
    have := (le_div_iff₀ hpos).mp (by
      calc (1 : ℝ) ≤ ‖LSeries (fun n : ℕ => χ n) s‖ * 4 / (s.re - 1) := by
            simpa [mul_div_assoc] using h1)
    linarith
  rw [F_char_eq_of_ne_one χ hs_ne1, norm_mul]
  split_ifs
  · have hsm1 : s.re - 1 ≤ ‖s - 1‖ := by simpa using Complex.re_le_norm (s - 1)
    calc (s.re - 1) ^ 2 / 4 = (s.re - 1) * ((s.re - 1) / 4) := by ring
      _ ≤ ‖s - 1‖ * ‖DirichletCharacter.LFunction χ s‖ :=
          mul_le_mul hsm1 hL_lower (by positivity) (norm_nonneg _)
  · rw [norm_one, one_mul]
    have hle1 : s.re - 1 ≤ 1 := by linarith
    calc (s.re - 1) ^ 2 / 4 ≤ (s.re - 1) / 4 := by nlinarith
      _ ≤ ‖DirichletCharacter.LFunction χ s‖ := hL_lower

/-- **De la Vallée Poussin 3-4-1 positivity** for any Dirichlet character `χ` mod `q`. -/
lemma three_four_one_char {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) (σ : ℂ)).re +
        4 * (-logDeriv (DirichletCharacter.LFunction χ) ⟨σ, t⟩).re +
        (-logDeriv (DirichletCharacter.LFunction (χ ^ 2)) ⟨σ, 2 * t⟩).re := by
  have hlog : ∀ (ψ : DirichletCharacter ℂ q) (s : ℂ), 1 < s.re →
      -logDeriv (DirichletCharacter.LFunction ψ) s =
        LSeries (fun n : ℕ => ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
    intro ψ s hs
    rw [logDeriv_apply, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries ψ hs,
      DirichletCharacter.LFunction_eq_LSeries ψ hs]
    have hvm := DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ hs
    have hcongr : LSeries (fun n => ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
        LSeries ((fun n : ℕ => ψ n) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s :=
      LSeries_congr (fun {n} _ => rfl) s
    rw [hcongr, hvm, neg_div]
  have hs0 : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
  have hs1 : (1 : ℝ) < (⟨σ, t⟩ : ℂ).re := hσ
  have hs2 : (1 : ℝ) < (⟨σ, 2 * t⟩ : ℂ).re := hσ
  rw [hlog 1 (σ : ℂ) hs0, hlog χ ⟨σ, t⟩ hs1, hlog (χ ^ 2) ⟨σ, 2 * t⟩ hs2]
  have hhas : ∀ (ψ : DirichletCharacter ℂ q) (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => (LSeries.term (fun k => ψ k * (ArithmeticFunction.vonMangoldt k : ℂ)) s n).re)
        (LSeries (fun k => ψ k * (ArithmeticFunction.vonMangoldt k : ℂ)) s).re := by
    intro ψ s hs
    have hsum : Summable (LSeries.term (fun k => ψ k * (ArithmeticFunction.vonMangoldt k : ℂ)) s) :=
      DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hs
    exact Complex.reCLM.hasSum hsum.hasSum
  have hcomb := (((hhas 1 (σ : ℂ) hs0).mul_left 3).add
    ((hhas χ ⟨σ, t⟩ hs1).mul_left 4)).add (hhas (χ ^ 2) ⟨σ, 2 * t⟩ hs2)
  rw [← hcomb.tsum_eq]
  refine tsum_nonneg fun n => ?_
  unfold LSeries.term
  split_ifs with hn
  · norm_num
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpow_re : ∀ u : ℝ, (n : ℂ) ^ (-(⟨σ, u⟩ : ℂ)) =
        (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * exp (-(I * ((Real.log n * u : ℝ) : ℂ))) := fun u => by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le,
        Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      rw [Complex.mk_eq_add_mul_I]
      push_cast; ring
    by_cases hu : IsUnit (n : ZMod q)
    · let z : ℂ := χ (n : ZMod q) * exp (-(I * ((Real.log n * t : ℝ) : ℂ)))
      have hz_norm : ‖z‖ = 1 := by
        simp only [z, norm_mul]
        have h1 : ‖χ (n : ZMod q)‖ = 1 := by
          rcases hu with ⟨u, hu_eq⟩
          rw [← hu_eq]
          exact DirichletCharacter.unit_norm_eq_one χ u
        have h2 : ‖exp (-(I * ((Real.log n * t : ℝ) : ℂ)))‖ = 1 := by
          rw [show -(I * ((Real.log n * t : ℝ) : ℂ)) = ((-(Real.log n * t) : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [h1, h2, mul_one]
      have hz2 : z ^ 2 = (χ ^ 2) (n : ZMod q) * exp (-(I * ((Real.log n * (2 * t) : ℝ) : ℂ))) := by
        calc z ^ 2 = (χ (n : ZMod q) * χ (n : ZMod q)) *
              (exp (-(I * ((Real.log n * t : ℝ) : ℂ))) * exp (-(I * ((Real.log n * t : ℝ) : ℂ)))) := by
              simp only [z]; ring
          _ = (χ ^ 2) (n : ZMod q) * exp (-(I * ((Real.log n * (2 * t) : ℝ) : ℂ))) := by
              rw [sq, MulChar.mul_apply, ← Complex.exp_add]
              congr 2; push_cast; ring
      have hterm_eq : ∀ (ψ : DirichletCharacter ℂ q) (u : ℝ),
          ψ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ (⟨σ, u⟩ : ℂ) =
            ((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
              (ψ n * exp (-(I * ((Real.log n * u : ℝ) : ℂ)))) := fun ψ u => by
        rw [div_eq_mul_inv, ← Complex.cpow_neg, hpow_re u]
        push_cast; ring
      have h0 : (1 : DirichletCharacter ℂ q) (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) /
          (n : ℂ) ^ (σ : ℂ) = ((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        have h1 := hterm_eq 1 0
        have hmk : (⟨σ, 0⟩ : ℂ) = (σ : ℂ) := rfl
        rw [hmk] at h1
        rw [h1, MulChar.one_apply hu]
        simp
      have h1 := hterm_eq χ t
      have h2 := hterm_eq (χ ^ 2) (2 * t)
      rw [h0, h1, h2, ← hz2]
      have hcoeff_nn : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) :=
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le _)
      have hre_mul : ∀ w : ℂ, (((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) * w).re =
          (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) * w.re := fun w => by simp
      rw [ofReal_re, hre_mul, hre_mul]
      have hz2_re : (z ^ 2).re = 2 * z.re ^ 2 - 1 := by
        have hns : z.re ^ 2 + z.im ^ 2 = 1 := by
          have := Complex.normSq_eq_norm_sq z
          rw [Complex.normSq_apply, hz_norm] at this
          linarith
        rw [sq, mul_re]; nlinarith
      have hquad : 0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
        rw [hz2_re]
        nlinarith [sq_nonneg (z.re + 1)]
      nlinarith
    · dsimp only
      rw [MulChar.map_nonunit (1 : DirichletCharacter ℂ q) hu,
        MulChar.map_nonunit χ hu, MulChar.map_nonunit (χ ^ 2) hu]
      simp

set_option maxHeartbeats 400000 in
/-- **Dirichlet zero-free strip and `O_q((log(2 + |Im s|))^2)` bound on `Λ_logDeriv_reg χ`**
(proved via de la Vallée Poussin 3-4-1 + `OAI.NumberTheory.Beal.PrimeEstimate.{disk_lower, disk_free}`
for `|Im s| ≥ 1`, and compactness + `DirichletCharacter.LFunction_ne_zero_of_one_le_re` for `|Im s| ≤ 2`). -/
theorem dirichlet_zero_free_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ (c C : ℝ), 0 < c ∧ c ≤ 1 / 4 ∧ 0 < C ∧
      ∀ s : ℂ, 1 - c / Real.log (2 + |s.im|) ≤ s.re → s.re ≤ 2 →
        F_char χ s ≠ 0 ∧
        DifferentiableAt ℂ (Λ_logDeriv_reg χ) s ∧
        ‖Λ_logDeriv_reg χ s‖ ≤ C * (Real.log (2 + |s.im|)) ^ 2 := by
  let Kq : ℝ := 8 * (q : ℝ) * (2 ^ q.primeFactors.card : ℝ)
  have hKq_ge : 8 ≤ Kq := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
    have h2pf : (1 : ℝ) ≤ (2 : ℝ) ^ q.primeFactors.card := one_le_pow₀ (by norm_num)
    simp only [Kq]; nlinarith
  -- Choose threshold `L₀ ≥ 10` so `256 * Kq * (10^9 * L)^2 ≤ Real.exp L` for all `L ≥ L₀`
  have hL0_ev : ∀ᶠ L : ℝ in atTop, 10 ≤ L ∧ 256 * Kq * (10 ^ 9 * L) ^ 2 ≤ Real.exp L := by
    filter_upwards [eventually_ge_atTop (10 : ℝ),
      (Real.tendsto_exp_div_pow_atTop 2).eventually
        (eventually_ge_atTop (256 * Kq * (10 ^ 9 : ℝ) ^ 2))] with L hL hbig
    refine ⟨hL, ?_⟩
    have h1 := (le_div_iff₀ (show 0 < L ^ 2 by positivity)).mp hbig
    linarith [show 256 * Kq * (10 ^ 9 * L) ^ 2 = 256 * Kq * (10 ^ 9 : ℝ) ^ 2 * L ^ 2 by ring]
  obtain ⟨L₀, hL₀_spec⟩ := eventually_atTop.mp hL0_ev
  have hL₀_ge : 10 ≤ L₀ := (hL₀_spec L₀ le_rfl).1
  let wL : ℝ → ℝ := fun L => 1 / (10 ^ 9 * L)
  let hL : ℝ → ℝ := fun L => Real.exp (10 * L)
  -- Ratio bound for ANY character `ψ` mod `q` on `ball c (1/2)`
  have hratio : ∀ (ψ : DirichletCharacter ℂ q) (L : ℝ), L₀ ≤ L →
      ∀ c : ℂ, 1 + wL L ≤ c.re → c.re ≤ 2 → |c.im| ≤ 4 * hL L →
        ∀ z ∈ Metric.ball c (1 / 2), ‖F_char ψ z‖ ≤ Real.exp (21 * L) * ‖F_char ψ c‖ := by
    intro ψ L hLL c hc1 hc2 hcim z hz
    have hL10 : 10 ≤ L := hL₀_ge.trans hLL
    have hbig : 256 * Kq * (10 ^ 9 * L) ^ 2 ≤ Real.exp L := (hL₀_spec L hLL).2
    have hw_pos : 0 < wL L := by simp only [wL]; positivity
    have hre_z : 1 / 2 ≤ z.re := by
      have h1 := Complex.re_le_norm (c - z)
      rw [sub_re, ← dist_eq_norm, dist_comm] at h1
      linarith [Metric.mem_ball.mp hz]
    have hhL_ge1 : 1 ≤ hL L := Real.one_le_exp (by linarith)
    have hz_le : 1 + ‖z‖ ≤ 8 * hL L := by
      have hdist : ‖z - c‖ < 1 / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      have hc_le : ‖c‖ ≤ 2 + 4 * hL L := by
        have h1 := Complex.norm_le_abs_re_add_abs_im c
        rw [abs_of_pos (by linarith)] at h1
        linarith
      have hz_tri : ‖z‖ ≤ ‖c‖ + 1 / 2 := by
        have := norm_add_le (z - c) c; rw [sub_add_cancel] at this; linarith
      linarith
    have hcenter : 64 * Kq ≤ Real.exp L * ‖F_char ψ c‖ := by
      have hlow : (wL L) ^ 2 / 4 ≤ ‖F_char ψ c‖ := by
        have hsq : (wL L) ^ 2 ≤ (c.re - 1) ^ 2 :=
          pow_le_pow_left₀ hw_pos.le (by linarith) 2
        linarith [norm_F_char_lower ψ (by linarith) hc2]
      calc 64 * Kq = (256 * Kq * (10 ^ 9 * L) ^ 2) * ((wL L) ^ 2 / 4) := by
              simp only [wL]; field_simp [show (L : ℝ) ≠ 0 by linarith]; ring
        _ ≤ Real.exp L * ‖F_char ψ c‖ :=
              mul_le_mul hbig hlow (by positivity) (by positivity)
    calc ‖F_char ψ z‖ ≤ Kq * (1 + ‖z‖) ^ 2 := norm_F_char_le ψ hre_z
      _ ≤ Kq * (8 * hL L) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz_le 2) (by positivity)
      _ = (64 * Kq) * (hL L) ^ 2 := by ring
      _ ≤ (Real.exp L * ‖F_char ψ c‖) * (hL L) ^ 2 :=
          mul_le_mul_of_nonneg_right hcenter (by positivity)
      _ = Real.exp (21 * L) * ‖F_char ψ c‖ := by
          simp only [hL, sq]
          rw [mul_assoc, mul_comm (‖F_char ψ c‖), ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
  -- Disk lower bound on `(-logDeriv (LFunction ψ) c).re` via `disk_lower`
  have hW_strip : ∀ (ψ : DirichletCharacter ℂ q) (L : ℝ), L₀ ≤ L →
      ∀ c : ℂ, 1 + wL L ≤ c.re → c.re ≤ 2 → |c.im| ≤ 4 * hL L →
        (-logDeriv (DirichletCharacter.LFunction ψ) c).re ≤
          (if ψ = 1 then ‖c - 1‖⁻¹ else 0) + 2688 * L ∧
        ∀ ρ : ℂ, dist ρ c < 1 / 8 → F_char ψ ρ = 0 →
          (-logDeriv (DirichletCharacter.LFunction ψ) c).re ≤
            (if ψ = 1 then ‖c - 1‖⁻¹ else 0) + 2688 * L - (1 / (c - ρ)).re := by
    intro ψ L hLL c hc1 hc2 hcim
    have hL10 : 10 ≤ L := hL₀_ge.trans hLL
    have hw_pos : 0 < wL L := by simp only [wL]; positivity
    have hc_gt1 : 1 < c.re := by linarith
    have hc_ne1 : c ≠ 1 := fun h => by rw [h, one_re] at hc_gt1; exact lt_irrefl 1 hc_gt1
    have hl : ∀ z ∈ Metric.ball c (1 / 2), F_char ψ z = 0 → z.re ≤ c.re := fun z _ h0 =>
      le_of_not_gt fun hg => F_char_ne_zero_of_one_le_re ψ (by linarith) h0
    obtain ⟨h1, h2⟩ := OAI.NumberTheory.Beal.PrimeEstimate.disk_lower
      (f := F_char ψ) (c := c) (R := 1 / 2) (L := 21 * L)
      (by norm_num) (by linarith) (differentiable_F_char ψ).differentiableOn
      (F_char_ne_zero_of_one_le_re ψ hc_gt1.le) hl (hratio ψ L hLL c hc1 hc2 hcim)
    have hrel : -logDeriv (DirichletCharacter.LFunction ψ) c =
        (if ψ = 1 then (c - 1)⁻¹ else 0) - logDeriv (F_char ψ) c := by
      have hLne : DirichletCharacter.LFunction ψ c ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inr hc_ne1) hc_gt1.le
      have hreg := Λ_logDeriv_reg_eq ψ (by linarith) (Or.inl hc_ne1) hLne
      rw [Λ_logDeriv_eq ψ (by linarith) (Or.inl hc_ne1) hLne, Λ_logDeriv_reg] at hreg
      linear_combination hreg
    have hpole : ((if ψ = 1 then (c - 1)⁻¹ else (0 : ℂ))).re ≤ (if ψ = 1 then ‖c - 1‖⁻¹ else 0) := by
      split_ifs
      · simpa [norm_inv] using Complex.re_le_norm (c - 1)⁻¹
      · simp
    rw [hrel, sub_re]
    refine ⟨by linarith, fun ρ hρ h0 => by
      linarith [h2 ρ (Metric.mem_ball.mpr (by linarith : dist ρ c < (1 / 2 : ℝ) / 4)) h0]⟩
  -- Large-height zero-free region (`|ρ.im| ≥ 1`, `1 - 100 * wL L ≤ ρ.re`, `|ρ.im| ≤ 2 * hL L`)
  have hzero_free_large : ∀ (L : ℝ), L₀ ≤ L →
      ∀ ρ : ℂ, 1 - 100 * wL L ≤ ρ.re → 1 ≤ |ρ.im| → |ρ.im| ≤ 2 * hL L → F_char χ ρ ≠ 0 := by
    intro L hLL ρ hre him1 him2 h0
    have hL10 : 10 ≤ L := hL₀_ge.trans hLL
    have hw_pos : 0 < wL L := by simp only [wL]; positivity
    have hw_le : wL L ≤ 1 / 10 ^ 9 := by
      simp only [wL, one_div]
      exact inv_anti₀ (by norm_num) (by nlinarith)
    have hρ_le1 : ρ.re ≤ 1 := le_of_not_gt fun hg => F_char_ne_zero_of_one_le_re χ hg.le h0
    have hhL_ge1 : 1 ≤ hL L := Real.one_le_exp (by linarith)
    let σ : ℝ := 1 + 1000 * wL L
    have hσ1 : 1 < σ := by simp only [σ]; linarith
    have hσw : 1 + wL L ≤ σ := by simp only [σ]; linarith
    have hσ2 : σ ≤ 2 := by simp only [σ]; linarith
    have h341 := three_four_one_char χ hσ1 ρ.im
    have h1 := (hW_strip 1 L hLL (σ : ℂ) hσw hσ2 (by simp; linarith)).1
    have h2 := (hW_strip χ L hLL ⟨σ, ρ.im⟩ hσw hσ2 (by simpa using by linarith)).2 ρ
    have h3 := (hW_strip (χ ^ 2) L hLL ⟨σ, 2 * ρ.im⟩ hσw hσ2
      (by simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)).1
    simp only [↓reduceIte] at h1
    have he1 : ‖(σ : ℂ) - 1‖⁻¹ = 1000000 * L := by
      rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      simp only [σ, wL, add_sub_cancel_left]
      field_simp [show (L : ℝ) ≠ 0 by linarith]; ring
    have hp1 : (if χ = 1 then ‖(⟨σ, ρ.im⟩ : ℂ) - 1‖⁻¹ else 0) ≤ 1 := by
      split_ifs
      · have hge : 1 ≤ ‖(⟨σ, ρ.im⟩ : ℂ) - 1‖ :=
          him1.trans (by simpa using Complex.abs_im_le_norm ((⟨σ, ρ.im⟩ : ℂ) - 1))
        exact inv_le_one_of_one_le₀ hge
      · norm_num
    have hp2 : (if χ ^ 2 = 1 then ‖(⟨σ, 2 * ρ.im⟩ : ℂ) - 1‖⁻¹ else 0) ≤ 1 := by
      split_ifs
      · have hge : 1 ≤ ‖(⟨σ, 2 * ρ.im⟩ : ℂ) - 1‖ := by
          have := Complex.abs_im_le_norm ((⟨σ, 2 * ρ.im⟩ : ℂ) - 1)
          simp only [sub_im, one_im, sub_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
          linarith
        exact inv_le_one_of_one_le₀ hge
      · norm_num
    have hdiff_c : (⟨σ, ρ.im⟩ : ℂ) - ρ = ((σ - ρ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp
    have hdiff_pos : 0 < σ - ρ.re := by simp only [σ]; linarith
    have hdiff_le : σ - ρ.re ≤ 1100 * wL L := by simp only [σ]; linarith
    have hdist_lt : dist ρ ⟨σ, ρ.im⟩ < 1 / 8 := by
      rw [dist_comm, dist_eq_norm, hdiff_c, Complex.norm_real, Real.norm_of_nonneg hdiff_pos.le]
      linarith
    specialize h2 hdist_lt h0
    have hre_div : (1 / ((⟨σ, ρ.im⟩ : ℂ) - ρ)).re = 1 / (σ - ρ.re) := by
      rw [hdiff_c, ← ofReal_one, ← ofReal_div, ofReal_re]
    rw [hre_div] at h2
    have hinv : 900000 * L ≤ 1 / (σ - ρ.re) := by
      refine le_trans ?_ (one_div_le_one_div_of_le hdiff_pos hdiff_le)
      simp only [wL]; field_simp [show (L : ℝ) ≠ 0 by linarith]; norm_num
    linarith only [h341, h1, h2, h3, he1, hp1, hp2, hinv, hL10]
  -- Small-height zero-free box via compactness on `[1, 2] × [-2, 2]`
  let Kbox : Set ℂ := {z : ℂ | z.re ∈ Icc 1 2 ∧ z.im ∈ Icc (-2) 2}
  have hKbox_compact : IsCompact Kbox := by
    have heq : Kbox = Complex.equivRealProdCLM.symm '' (Icc (1 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) := by
      ext z
      simp only [Kbox, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
      constructor
      · intro hz
        refine ⟨(z.re, z.im), hz, ?_⟩
        apply Complex.ext <;> simp
      · rintro ⟨p, hp, rfl⟩
        simpa using hp
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hopen_nz : IsOpen {z : ℂ | F_char χ z ≠ 0} :=
    isOpen_ne_fun (differentiable_F_char χ).continuous continuous_const
  have hKsub : Kbox ⊆ {z : ℂ | F_char χ z ≠ 0} := fun z hz => F_char_ne_zero_of_one_le_re χ hz.1.1
  obtain ⟨δ₀, hδ₀_pos, hthick⟩ := hKbox_compact.exists_thickening_subset_open hopen_nz hKsub
  let δ : ℝ := min (δ₀ / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by norm_num)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  -- Bound `‖Λ_logDeriv_reg χ‖` on compact box `Kbox2 := [1 - δ, 2] × [-2, 2]`
  let Kbox2 : Set ℂ := {z : ℂ | z.re ∈ Icc (1 - δ) 2 ∧ z.im ∈ Icc (-2) 2}
  have hKbox2_nz : ∀ z ∈ Kbox2, F_char χ z ≠ 0 := by
    intro z hz
    refine hthick ?_
    rw [Metric.mem_thickening_iff]
    refine ⟨⟨max z.re 1, z.im⟩, ⟨⟨le_max_right _ _, max_le hz.1.2 (by norm_num)⟩, hz.2⟩, ?_⟩
    rw [dist_eq_norm]
    have hdiff : z - ⟨max z.re 1, z.im⟩ = ((z.re - max z.re 1 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |z.re - max z.re 1| ≤ δ := by
      rw [abs_le]
      constructor
      · by_cases h : z.re ≤ 1
        · rw [max_eq_right h]; linarith [hz.1.1]
        · rw [max_eq_left (le_of_not_ge h)]; linarith
      · linarith [le_max_left z.re 1]
    exact lt_of_le_of_lt h1 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos))
  have hKbox2_compact : IsCompact Kbox2 := by
    have heq : Kbox2 = Complex.equivRealProdCLM.symm '' (Icc (1 - δ) 2 ×ˢ Icc (-2 : ℝ) 2) := by
      ext z
      simp only [Kbox2, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
      constructor
      · intro hz; refine ⟨(z.re, z.im), hz, ?_⟩; apply Complex.ext <;> simp
      · rintro ⟨p, hp, rfl⟩; simpa using hp
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hreg_diff_of_nz : ∀ z : ℂ, 0 < z.re → F_char χ z ≠ 0 →
      DifferentiableAt ℂ (Λ_logDeriv_reg χ) z := fun z hz hnz => by
    unfold Λ_logDeriv_reg
    refine (differentiableAt_G_arch χ hz).add ?_
    have hd_deriv : DifferentiableAt ℂ (deriv (F_char χ)) z :=
      ((differentiable_F_char χ).analyticAt z).deriv.differentiableAt
    exact hd_deriv.div (differentiable_F_char χ z) hnz
  have hreg_cont_box2 : ContinuousOn (Λ_logDeriv_reg χ) Kbox2 := fun z hz =>
    (hreg_diff_of_nz z (by linarith [hz.1.1]) (hKbox2_nz z hz)).continuousAt.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hKbox2_compact.exists_bound_of_continuousOn hreg_cont_box2
  -- Now set global constants `c` and `C`!
  let L₁ : ℝ := max L₀ 10
  have hL₁_ge : L₀ ≤ L₁ := le_max_left _ _
  have hL₁_10 : 10 ≤ L₁ := le_max_right _ _
  let c : ℝ := min (δ * Real.log 2) (1 / (10 ^ 9 * (2 * L₁)))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := lt_min (mul_pos hδ_pos hlog2_pos) (by positivity)
  have hc_le : c ≤ 1 / 4 := (min_le_right _ _).trans (by
    rw [div_le_iff₀ (by positivity)]; nlinarith)
  -- Helper: for `2 ≤ |t|`, pick `L(t) := L₁ * Real.log (2 + |t|) / Real.log 2` (wait: `L(t) := max L₁ (Real.log (2 + |t|))`!)
  -- Notice for `|t| ≥ 2`, `Real.log (2 + |t|) ≥ Real.log 4 > 1`, so `L := L₁ * Real.log (2 + |t|)` satisfies:
  -- `L ≥ L₁ ≥ L₀`, `|t| ≤ 2 + |t| ≤ exp (Real.log (2 + |t|)) ≤ exp (10 * L) = hL L`,
  -- AND `wL L = 1 / (10^9 * L₁ * Real.log (2 + |t|)) ≥ c / Real.log (2 + |t|)`!!
  let C_G : ℝ := Real.eulerMascheroniConstant + 10 + |Real.log q| + |Real.log Real.pi|
  let C : ℝ := max (max (|M₀| + 1) (C_G + 42 * 10 ^ 9 * L₁ ^ 2 + 100 * 10 ^ 9 * L₁)) 1 / (Real.log 2) ^ 2
  refine ⟨c, C, hc_pos, hc_le, by positivity, ?_⟩
  intro s hs_lo hs_hi
  have hlog_ge : Real.log 2 ≤ Real.log (2 + |s.im|) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hlog_pos : 0 < Real.log (2 + |s.im|) := lt_of_lt_of_le hlog2_pos hlog_ge
  have hs_re_ge : 3 / 4 ≤ s.re := by
    have hc_div : c / Real.log (2 + |s.im|) ≤ δ := by
      rw [div_le_iff₀ hlog_pos]
      calc c ≤ δ * Real.log 2 := min_le_left _ _
        _ ≤ δ * Real.log (2 + |s.im|) := mul_le_mul_of_nonneg_left hlog_ge hδ_pos.le
    linarith
  by_cases him : |s.im| ≤ 2
  · -- Small height `|s.im| ≤ 2`: inside `Kbox2`!
    have hc_div : c / Real.log (2 + |s.im|) ≤ δ := by
      rw [div_le_iff₀ hlog_pos]
      calc c ≤ δ * Real.log 2 := min_le_left _ _
        _ ≤ δ * Real.log (2 + |s.im|) := mul_le_mul_of_nonneg_left hlog_ge hδ_pos.le
    have hs_box : s ∈ Kbox2 := ⟨⟨by linarith, hs_hi⟩, abs_le.mp him⟩
    have hnz : F_char χ s ≠ 0 := hKbox2_nz s hs_box
    refine ⟨hnz, hreg_diff_of_nz s (by linarith) hnz, ?_⟩
    have hbd := hM₀ s hs_box
    calc ‖Λ_logDeriv_reg χ s‖ ≤ |M₀| + 1 := by linarith [le_abs_self M₀]
      _ ≤ (max (max (|M₀| + 1) (C_G + 42 * 10 ^ 9 * L₁ ^ 2 + 100 * 10 ^ 9 * L₁)) 1) :=
          le_trans (le_max_left _ _) (le_max_left _ _)
      _ = C * (Real.log 2) ^ 2 := by
          simp only [C]; field_simp [hlog2_pos.ne']
      _ ≤ C * (Real.log (2 + |s.im|)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2_pos.le hlog_ge 2) (by positivity)
  · -- Large height `2 < |s.im|`: apply `hzero_free_large` + `disk_free`!
    push Not at him
    have hlog4 : 1 ≤ Real.log (2 + |s.im|) := by
      have h4 : Real.exp 1 ≤ 2 + |s.im| := by linarith [Real.exp_one_lt_d9]
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) h4
    let L : ℝ := L₁ * Real.log (2 + |s.im|)
    have hLL : L₀ ≤ L := hL₁_ge.trans (le_mul_of_one_le_right (by positivity) hlog4)
    have hL_ge10 : 10 ≤ L := hL₁_10.trans (le_mul_of_one_le_right (by positivity) hlog4)
    have hw_ge : c / Real.log (2 + |s.im|) ≤ wL L := by
      have h1 : c ≤ 1 / (10 ^ 9 * L₁) := (min_le_right _ _).trans
        (one_div_le_one_div_of_le (by positivity) (by nlinarith))
      calc c / Real.log (2 + |s.im|)
          ≤ (1 / (10 ^ 9 * L₁)) / Real.log (2 + |s.im|) :=
            div_le_div_of_nonneg_right h1 hlog_pos.le
        _ = wL L := by simp only [wL, L]; field_simp [hlog_pos.ne', show (L₁ : ℝ) ≠ 0 by linarith]
    have hht : |s.im| ≤ hL L := by
      calc |s.im| ≤ 2 + |s.im| := by linarith
        _ = Real.exp (Real.log (2 + |s.im|)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (10 * L) := Real.exp_le_exp.mpr (by simp only [L]; nlinarith)
    have hnz : F_char χ s ≠ 0 :=
      hzero_free_large L hLL s (by linarith [show 0 < wL L by simp only [wL]; positivity])
        (by linarith) (by linarith [Real.one_le_exp (show 0 ≤ 10 * L by linarith)])
    refine ⟨hnz, hreg_diff_of_nz s (by linarith) hnz, ?_⟩
    -- Bound `‖G_arch χ s‖`
    have hG_bd : ‖G_arch χ s‖ ≤ C_G * Real.log (2 + |s.im|) := by
      let w : ℂ := (s + if χ.Even then 0 else 1) / 2
      have hw_re : 1 / 4 ≤ w.re := by
        simp only [w]; split_ifs <;> simp <;> linarith
      have hdig := norm_digamma_le (s := w) (by linarith)
      have hdiv_re : 2 / w.re ≤ 8 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      have hw_norm : 1 + ‖w‖ ≤ 2 + |s.im| := by
        have hs_norm : ‖s‖ ≤ 2 + |s.im| := by
          have := Complex.norm_le_abs_re_add_abs_im s
          rw [abs_of_pos (by linarith)] at this; linarith
        have h1 : ‖w‖ ≤ (‖s‖ + 1) / 2 := by
          simp only [w, norm_div, norm_ofNat]
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          split_ifs
          · simp
          · exact (norm_add_le s 1).trans (by rw [norm_one])
        linarith
      have hlog_w : Real.log (1 + ‖w‖) ≤ Real.log (2 + |s.im|) :=
        Real.log_le_log (by positivity) hw_norm
      have hγ_nn : 0 ≤ Real.eulerMascheroniConstant :=
        (lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant).le
      unfold G_arch
      calc ‖((Real.log q / 2 : ℝ) : ℂ) +
              (1 / 2 : ℂ) * (Complex.digamma w - (Real.log Real.pi : ℂ))‖
          ≤ ‖((Real.log q / 2 : ℝ) : ℂ)‖ +
              (1 / 2 : ℝ) * (‖Complex.digamma w‖ + ‖(Real.log Real.pi : ℂ)‖) := by
            have h1 := norm_add_le ((Real.log q / 2 : ℝ) : ℂ)
              ((1 / 2 : ℂ) * (Complex.digamma w - (Real.log Real.pi : ℂ)))
            have h2 : ‖(1 / 2 : ℂ) * (Complex.digamma w - (Real.log Real.pi : ℂ))‖ ≤
                (1 / 2 : ℝ) * (‖Complex.digamma w‖ + ‖(Real.log Real.pi : ℂ)‖) := by
              rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
              exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
            linarith
        _ ≤ |Real.log q| + (1 / 2 : ℝ) *
              ((Real.eulerMascheroniConstant + 4 + 8 + 4 * Real.log (2 + |s.im|)) + |Real.log Real.pi|) := by
            rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith [abs_nonneg (Real.log q)]
        _ ≤ C_G * Real.log (2 + |s.im|) := by
            have hCG_eq : C_G = Real.eulerMascheroniConstant + 10 + |Real.log q| + |Real.log Real.pi| := rfl
            rw [hCG_eq]
            nlinarith [abs_nonneg (Real.log q), abs_nonneg (Real.log Real.pi)]
    -- Bound `‖logDeriv (F_char χ) s‖`: split into `s.re ≤ 1 + wL L` (use `disk_free`) vs `1 + wL L < s.re`!
    have hF_bd : ‖logDeriv (F_char χ) s‖ ≤
        (42 * 10 ^ 9 * L₁ ^ 2 + 100 * 10 ^ 9 * L₁) * (Real.log (2 + |s.im|)) ^ 2 := by
      by_cases hright : s.re ≤ 1 + wL L
      · -- Apply `disk_free` on `ball c (8 * wL L)` around `c = ⟨1 + wL L, s.im⟩`!
        let c₀ : ℂ := ⟨1 + wL L, s.im⟩
        have hw_pos : 0 < wL L := by simp only [wL]; positivity
        have hw_le : wL L ≤ 1 / 10 ^ 9 := by
          simp only [wL, one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
        have hdist : dist s c₀ ≤ (8 * wL L) / 4 := by
          rw [dist_eq_norm, show s - c₀ = ((s.re - (1 + wL L) : ℝ) : ℂ) by apply Complex.ext <;> simp [c₀],
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
          linarith
        have hball_nz : ∀ z ∈ Metric.ball c₀ (8 * wL L), F_char χ z ≠ 0 := by
          intro z hz
          have hdz : ‖z - c₀‖ < 8 * wL L := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
          have hre_z : 1 - 100 * wL L ≤ z.re := by
            have h1 := Complex.re_le_norm (c₀ - z)
            rw [sub_re, norm_sub_rev] at h1
            simp only [c₀] at h1; linarith
          have him_z1 : 1 ≤ |z.im| := by
            have h1 := Complex.abs_im_le_norm (z - c₀)
            rw [sub_im] at h1; simp only [c₀] at h1
            have := abs_sub_abs_le_abs_sub s.im z.im
            rw [abs_sub_comm] at this
            linarith
          have him_z2 : |z.im| ≤ 2 * hL L := by
            have h1 := Complex.abs_im_le_norm (z - c₀)
            rw [sub_im] at h1; simp only [c₀] at h1
            have := abs_sub_abs_le_abs_sub z.im s.im
            linarith [Real.one_le_exp (show 0 ≤ 10 * L by linarith)]
          exact hzero_free_large L hLL z hre_z him_z1 him_z2
        have hball_sub : Metric.ball c₀ (8 * wL L) ⊆ Metric.ball c₀ (1 / 2) :=
          Metric.ball_subset_ball (by linarith)
        have hdf := OAI.NumberTheory.Beal.PrimeEstimate.disk_free
          (f := F_char χ) (c := c₀) (R := 8 * wL L) (L := 21 * L)
          (by positivity) (by linarith) (differentiable_F_char χ).differentiableOn
          hball_nz (fun z hz => hratio χ L hLL c₀ le_rfl (by simp only [c₀]; linarith)
            (by simp only [c₀]; linarith) z (hball_sub hz)) hdist
        have hval : 16 * (21 * L) / (8 * wL L) = 42 * 10 ^ 9 * L₁ ^ 2 * (Real.log (2 + |s.im|)) ^ 2 := by
          simp only [wL, L]; field_simp; ring
        rw [hval] at hdf
        have hnn_extra : 0 ≤ 100 * 10 ^ 9 * L₁ * (Real.log (2 + |s.im|)) ^ 2 := by positivity
        linarith
      · -- `1 + wL L < s.re ≤ 2`: direct Dirichlet series bound `‖L'/L(s, χ)‖ ≤ ‖W(s.re)‖ ≤ 16 / (s.re - 1)`!
        push Not at hright
        have hs_gt1 : 1 < s.re := by linarith [show 0 < wL L by simp only [wL]; positivity]
        have hs_ne1 : s ≠ 1 := fun h => by rw [h, one_re] at hs_gt1; exact lt_irrefl 1 hs_gt1
        have hLne : DirichletCharacter.LFunction χ s ≠ 0 :=
          DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hs_ne1) hs_gt1.le
        have hrel : logDeriv (F_char χ) s =
            logDeriv (DirichletCharacter.LFunction χ) s + if χ = 1 then (s - 1)⁻¹ else 0 := by
          have hreg := Λ_logDeriv_reg_eq χ (by linarith) (Or.inl hs_ne1) hLne
          rw [Λ_logDeriv_eq χ (by linarith) (Or.inl hs_ne1) hLne, Λ_logDeriv_reg] at hreg
          linear_combination hreg
        have hld_le : ‖logDeriv (DirichletCharacter.LFunction χ) s‖ ≤ 16 / (s.re - 1) := by
          have heq : logDeriv (DirichletCharacter.LFunction χ) s =
              -LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
            rw [logDeriv_apply, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs_gt1,
              DirichletCharacter.LFunction_eq_LSeries χ hs_gt1]
            have hvm := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs_gt1
            have hcongr : LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
                LSeries ((fun n : ℕ => χ n) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s :=
              LSeries_congr (fun {n} _ => rfl) s
            rw [hcongr, hvm, neg_div, neg_neg]
          rw [heq, norm_neg]
          have hW_bd := OAI.NumberTheory.Beal.PrimeEstimate.W_bound (s := (s.re : ℂ)) (by simpa using hs_gt1)
          have hser_le : ‖LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s‖ ≤
              ‖OAI.NumberTheory.Beal.PrimeEstimate.W (s.re : ℂ)‖ := by
            have h1 := OAI.NumberTheory.Beal.PrimeEstimate.norm_series_le
              (s := s) (fun n => ArithmeticFunction.vonMangoldt n)
              (f := fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
              (fun n => by
                rw [norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
                  (DirichletCharacter.norm_le_one χ n))
              (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs_gt1)
              (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hs_gt1))
            exact h1
          calc ‖LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s‖
              ≤ s.re * ((Real.log 4 + 4) / (s.re - 1)) := by
                simpa using hser_le.trans hW_bd
            _ ≤ 16 / (s.re - 1) := by
                rw [← mul_div_assoc]
                refine div_le_div_of_nonneg_right ?_ (by linarith)
                have hlog4_le : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
                nlinarith
        have hinv_le : ‖if χ = 1 then (s - 1)⁻¹ else (0 : ℂ)‖ ≤ 1 := by
          split_ifs
          · rw [norm_inv]
            exact inv_le_one_of_one_le₀ (by
              have := Complex.abs_im_le_norm (s - 1)
              simp only [sub_im, one_im, sub_zero] at this; linarith)
          · simp
        have h16 : 16 / (s.re - 1) ≤ 16 * 10 ^ 9 * L₁ * Real.log (2 + |s.im|) := by
          calc 16 / (s.re - 1) ≤ 16 / wL L :=
                div_le_div_of_nonneg_left (by norm_num) (by simp only [wL]; positivity) (by linarith)
            _ = 16 * 10 ^ 9 * L₁ * Real.log (2 + |s.im|) := by simp only [wL, L]; field_simp
        rw [hrel]
        have hlog_le_sq : Real.log (2 + |s.im|) ≤ (Real.log (2 + |s.im|)) ^ 2 := by
          calc Real.log (2 + |s.im|) = Real.log (2 + |s.im|) * 1 := (mul_one _).symm
            _ ≤ Real.log (2 + |s.im|) * Real.log (2 + |s.im|) :=
                mul_le_mul_of_nonneg_left hlog4 hlog_pos.le
            _ = (Real.log (2 + |s.im|)) ^ 2 := (sq _).symm
        have h1_le_sq : (1 : ℝ) ≤ (Real.log (2 + |s.im|)) ^ 2 := hlog4.trans hlog_le_sq
        have hpart1 : 16 * 10 ^ 9 * L₁ * Real.log (2 + |s.im|) ≤
            16 * 10 ^ 9 * L₁ * (Real.log (2 + |s.im|)) ^ 2 :=
          mul_le_mul_of_nonneg_left hlog_le_sq (by positivity)
        have hpart2 : (1 : ℝ) ≤ 84 * 10 ^ 9 * L₁ * (Real.log (2 + |s.im|)) ^ 2 := by
          calc (1 : ℝ) ≤ 84 * 10 ^ 9 * L₁ * 1 := by linarith
            _ ≤ 84 * 10 ^ 9 * L₁ * (Real.log (2 + |s.im|)) ^ 2 :=
                mul_le_mul_of_nonneg_left h1_le_sq (by positivity)
        have hnn_42 : 0 ≤ 42 * 10 ^ 9 * L₁ ^ 2 * (Real.log (2 + |s.im|)) ^ 2 := by positivity
        calc ‖logDeriv (DirichletCharacter.LFunction χ) s + if χ = 1 then (s - 1)⁻¹ else 0‖
            ≤ ‖logDeriv (DirichletCharacter.LFunction χ) s‖ + ‖if χ = 1 then (s - 1)⁻¹ else (0 : ℂ)‖ :=
              norm_add_le _ _
          _ ≤ 16 * 10 ^ 9 * L₁ * Real.log (2 + |s.im|) + 1 := by linarith
          _ ≤ (42 * 10 ^ 9 * L₁ ^ 2 + 100 * 10 ^ 9 * L₁) * (Real.log (2 + |s.im|)) ^ 2 := by
              linarith
    unfold Λ_logDeriv_reg
    set B_big : ℝ := C_G + 42 * 10 ^ 9 * L₁ ^ 2 + 100 * 10 ^ 9 * L₁
    have hC_ge : B_big ≤ C := by
      have h1 : B_big ≤ max (max (|M₀| + 1) B_big) 1 :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have hlog2_lt1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlog2_sq_le1 : (Real.log 2) ^ 2 ≤ 1 := by nlinarith
      have hB_nn : 0 ≤ max (max (|M₀| + 1) B_big) 1 := le_trans zero_le_one (le_max_right _ _)
      change B_big ≤ max (max (|M₀| + 1) B_big) 1 / (Real.log 2) ^ 2
      rw [le_div_iff₀ (sq_pos_of_pos hlog2_pos)]
      calc B_big * (Real.log 2) ^ 2 ≤ max (max (|M₀| + 1) B_big) 1 * 1 :=
            mul_le_mul h1 hlog2_sq_le1 (sq_nonneg _) hB_nn
        _ = max (max (|M₀| + 1) B_big) 1 := mul_one _
    have hlog_le_sq : Real.log (2 + |s.im|) ≤ (Real.log (2 + |s.im|)) ^ 2 := by
      calc Real.log (2 + |s.im|) = Real.log (2 + |s.im|) * 1 := (mul_one _).symm
        _ ≤ Real.log (2 + |s.im|) * Real.log (2 + |s.im|) :=
            mul_le_mul_of_nonneg_left hlog4 hlog_pos.le
        _ = (Real.log (2 + |s.im|)) ^ 2 := (sq _).symm
    have hCG_nn : 0 ≤ C_G := by
      simp only [C_G]
      have hγ : 0 < Real.eulerMascheroniConstant :=
        lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
      linarith [abs_nonneg (Real.log q), abs_nonneg (Real.log Real.pi)]
    have hG_sq : C_G * Real.log (2 + |s.im|) ≤ C_G * (Real.log (2 + |s.im|)) ^ 2 :=
      mul_le_mul_of_nonneg_left hlog_le_sq hCG_nn
    calc ‖G_arch χ s + logDeriv (F_char χ) s‖
        ≤ ‖G_arch χ s‖ + ‖logDeriv (F_char χ) s‖ := norm_add_le _ _
      _ ≤ C_G * (Real.log (2 + |s.im|)) ^ 2 +
            (42 * 10 ^ 9 * L₁ ^ 2 + 100 * 10 ^ 9 * L₁) * (Real.log (2 + |s.im|)) ^ 2 := by linarith
      _ = B_big * (Real.log (2 + |s.im|)) ^ 2 := by simp only [B_big]; ring
      _ ≤ C * (Real.log (2 + |s.im|)) ^ 2 := mul_le_mul_of_nonneg_right hC_ge (sq_nonneg _)

/-! ## Section 5: Carry Profiles, Mellin Factorization, Zero-Free Contour Bypass, and Main Theorems

We now formalize `spectral-main.tex` §9.3 (`lem:E1`, `cor:E3trace`, `cor:E3extend`, L14512–15144)
via the zero-free staircase contour bypass of Weil's explicit formula. -/

/-! ### Section 5A: Carry Profiles, Truncations, IBP Tail Bounds, and Mellin Factorization -/

/-- Carry profile value `d(u) = ⌊(U + V) u + θ⌋ - ⌊U u + θ⌋ - ⌊V u⌋` for `u > 0`, and `0` for
`u ≤ 0` (`spectral-main.tex` `eq:E3carry`, L14582–14585). -/
def carryVal (U V θ u : ℝ) : ℝ :=
  if 0 < u then ((⌊(U + V) * u + θ⌋ - ⌊U * u + θ⌋ - ⌊V * u⌋ : ℤ) : ℝ) else 0

/-- Natural-number version of `carryVal`: `1` where `carryVal = 1`, else `0`. -/
def carryNat (U V θ u : ℝ) : ℕ :=
  if carryVal U V θ u = 1 then 1 else 0

/-- Fractional shift `θ_h = {c h / M} ∈ {0, 1/M, ..., (M-1)/M}` for `h ∈ (ℤ/Mℤ)ˣ`. -/
def carryShift (M : ℕ) (c : ℤ) (h : (ZMod M)ˣ) : ℝ :=
  ((((c : ZMod M) * (h : ZMod M)).val : ℕ) : ℝ) / (M : ℝ)

/-- Slot carry profile `d_g(u) = carryVal U V (carryShift F.M c (F.ρ g)) u`. -/
def carryProfile (F : CyclotomicFieldData) (U V : ℝ) (c : ℤ) : F.G → ℝ → ℝ :=
  fun g u => carryVal U V (carryShift F.M c (F.ρ g)) u

/-- Compact truncation `b^{[X]} = 1_{(0, X)} b` on slots (`spectral-main.tex` L14574). -/
def truncProfile {G : Type*} (X : ℝ) (b : G → ℝ → ℝ) : G → ℝ → ℝ :=
  fun g => Set.indicator (Set.Ioo 0 X) (b g)

/-- Scalar unshifted carry profile (`c = 0`, `θ = 0`). -/
def scalarCarryVal (U V u : ℝ) : ℝ := carryVal U V 0 u

/-- Compact truncation `f^{[X]} = 1_{(0, X)} f` of a real profile on `(0, ∞)`. -/
def truncReal (X : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := Set.indicator (Set.Ioo 0 X) f

/-- `carryVal U V θ u` is always binary (`0` or `1`). -/
lemma carryVal_eq_zero_or_one (U V θ u : ℝ) :
    carryVal U V θ u = 0 ∨ carryVal U V θ u = 1 := by
  unfold carryVal
  split_ifs with hu
  · set x : ℝ := U * u + θ
    set y : ℝ := V * u
    have hxy : (U + V) * u + θ = x + y := by simp only [x, y]; ring
    rw [hxy]
    have hge : ⌊x⌋ + ⌊y⌋ ≤ ⌊x + y⌋ :=
      Int.le_floor.mpr (by push_cast; linarith [Int.floor_le x, Int.floor_le y])
    have hlt : ⌊x + y⌋ < ⌊x⌋ + ⌊y⌋ + 2 := by
      rw [Int.floor_lt]
      push_cast
      linarith [Int.lt_floor_add_one x, Int.lt_floor_add_one y]
    set k : ℤ := ⌊x + y⌋ - ⌊x⌋ - ⌊y⌋
    have hk0 : 0 ≤ k := by omega
    have hk1 : k ≤ 1 := by omega
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with h0 | h1
    · left; exact_mod_cast h0
    · right; exact_mod_cast h1
  · left; rfl

lemma carryVal_nonneg (U V θ u : ℝ) : 0 ≤ carryVal U V θ u := by
  rcases carryVal_eq_zero_or_one U V θ u with h | h <;> simp [h]

lemma carryVal_le_one (U V θ u : ℝ) : carryVal U V θ u ≤ 1 := by
  rcases carryVal_eq_zero_or_one U V θ u with h | h <;> simp [h]

lemma norm_carryVal_le_one (U V θ u : ℝ) : ‖(carryVal U V θ u : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (carryVal_nonneg U V θ u)]
  exact carryVal_le_one U V θ u

lemma carryNat_coe (U V θ u : ℝ) : (carryNat U V θ u : ℝ) = carryVal U V θ u := by
  unfold carryNat
  rcases carryVal_eq_zero_or_one U V θ u with h | h
  · rw [h]; norm_num
  · rw [h]; norm_num

lemma measurable_carryVal (U V θ : ℝ) : Measurable (carryVal U V θ) := by
  unfold carryVal
  have h1 : Measurable (fun u : ℝ => ((⌊(U + V) * u + θ⌋ : ℤ) : ℝ)) :=
    (measurable_of_countable (f := fun n : ℤ => (n : ℝ))).comp
      (Int.measurable_floor.comp ((measurable_const.mul measurable_id).add measurable_const))
  have h2 : Measurable (fun u : ℝ => ((⌊U * u + θ⌋ : ℤ) : ℝ)) :=
    (measurable_of_countable (f := fun n : ℤ => (n : ℝ))).comp
      (Int.measurable_floor.comp ((measurable_const.mul measurable_id).add measurable_const))
  have h3 : Measurable (fun u : ℝ => ((⌊V * u⌋ : ℤ) : ℝ)) :=
    (measurable_of_countable (f := fun n : ℤ => (n : ℝ))).comp
      (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  have hdiff : Measurable (fun u : ℝ => ((⌊(U + V) * u + θ⌋ - ⌊U * u + θ⌋ - ⌊V * u⌋ : ℤ) : ℝ)) := by
    have : (fun u : ℝ => ((⌊(U + V) * u + θ⌋ - ⌊U * u + θ⌋ - ⌊V * u⌋ : ℤ) : ℝ)) =
        fun u => ((⌊(U + V) * u + θ⌋ : ℤ) : ℝ) - ((⌊U * u + θ⌋ : ℤ) : ℝ) - ((⌊V * u⌋ : ℤ) : ℝ) := by
      ext u; push_cast; ring
    rw [this]; exact (h1.sub h2).sub h3
  exact Measurable.ite measurableSet_Ioi hdiff measurable_const

lemma carryVal_eq_zero_of_lt {U V θ u : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hθ0 : 0 ≤ θ) (_hθ1 : θ < 1) (hu : u < (1 - θ) / (U + V)) :
    carryVal U V θ u = 0 := by
  unfold carryVal
  split_ifs with hpos
  · have hUV_pos : 0 < U + V := by linarith
    have hprod : (U + V) * u < 1 - θ := by
      have := (lt_div_iff₀ hUV_pos).mp hu
      linarith
    have hfl1 : ⌊(U + V) * u + θ⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨by nlinarith, by linarith⟩
    have hfl2 : ⌊U * u + θ⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨by nlinarith, by nlinarith⟩
    have hfl3 : ⌊V * u⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨by nlinarith, by nlinarith⟩
    rw [hfl1, hfl2, hfl3]; norm_num
  · rfl

lemma carryShift_nonneg {M : ℕ} (c : ℤ) (h : (ZMod M)ˣ) : 0 ≤ carryShift M c h := by
  unfold carryShift; positivity

lemma carryShift_le {M : ℕ} (hM : 1 ≤ M) (c : ℤ) (h : (ZMod M)ˣ) :
    carryShift M c h ≤ ((M - 1 : ℕ) : ℝ) / (M : ℝ) := by
  have : NeZero M := ⟨by omega⟩
  unfold carryShift
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
  have hlt : ((c : ZMod M) * (h : ZMod M)).val < M := ZMod.val_lt _
  exact_mod_cast (show ((c : ZMod M) * (h : ZMod M)).val ≤ M - 1 by omega)

lemma carryShift_lt_one {M : ℕ} (hM : 1 ≤ M) (c : ℤ) (h : (ZMod M)ˣ) :
    carryShift M c h < 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  calc carryShift M c h ≤ ((M - 1 : ℕ) : ℝ) / (M : ℝ) := carryShift_le hM c h
    _ < (M : ℝ) / (M : ℝ) := by
        refine div_lt_div_of_pos_right ?_ hM_pos
        exact_mod_cast (show M - 1 < M by omega)
    _ = 1 := div_self hM_pos.ne'

/-- Exact decomposition of a truncated floor `1_{(0, X)}(u) ⌊A u + θ⌋` into a finite sum of
step indicators `1_{[(k - θ)/A, X)}`. -/
lemma floor_trunc_eq_sum_indicator {A θ X : ℝ} (hA : 0 < A) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hX : 0 < X) (u : ℝ) :
    Set.indicator (Ioo 0 X) (fun v => ((⌊A * v + θ⌋ : ℤ) : ℝ)) u =
      ∑ k ∈ (Finset.Icc 1 ⌊A * X + θ⌋₊).filter (fun k : ℕ => ((k : ℝ) - θ) / A < X),
        Set.indicator (Ico (((k : ℝ) - θ) / A) X) (fun _ => (1 : ℝ)) u := by
  by_cases hu : u ∈ Ioo 0 X
  · rw [Set.indicator_of_mem hu]
    have hAu_nn : 0 ≤ A * u + θ := by nlinarith [hu.1]
    have hfl_eq : ((⌊A * u + θ⌋ : ℤ) : ℝ) = (⌊A * u + θ⌋₊ : ℝ) := by
      have : ⌊A * u + θ⌋ = (⌊A * u + θ⌋₊ : ℤ) := Int.floor_eq_iff.mpr
        ⟨by exact_mod_cast Nat.floor_le hAu_nn, by exact_mod_cast Nat.lt_floor_add_one (A * u + θ)⟩
      exact_mod_cast this
    rw [hfl_eq]
    have hfilt : ((Finset.Icc 1 ⌊A * X + θ⌋₊).filter (fun k : ℕ => ((k : ℝ) - θ) / A < X)).filter
        (fun k : ℕ => u ∈ Ico (((k : ℝ) - θ) / A) X) = Finset.Icc 1 ⌊A * u + θ⌋₊ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨⟨⟨hk1, _⟩, _⟩, hle, _⟩
        refine ⟨hk1, ?_⟩
        rw [Nat.le_floor_iff hAu_nn]
        have := (div_le_iff₀ hA).mp hle
        linarith
      · rintro ⟨hk1, hku⟩
        have hk_le : (k : ℝ) ≤ A * u + θ := (Nat.le_floor_iff hAu_nn).mp hku
        have hdiv_le : ((k : ℝ) - θ) / A ≤ u := (div_le_iff₀ hA).mpr (by linarith)
        have hAX_nn : 0 ≤ A * X + θ := by nlinarith
        refine ⟨⟨⟨hk1, (Nat.le_floor_iff hAX_nn).mpr (by nlinarith [hu.2])⟩, hdiv_le.trans_lt hu.2⟩,
          hdiv_le, hu.2⟩
    calc (⌊A * u + θ⌋₊ : ℝ)
        = ((Finset.Icc 1 ⌊A * u + θ⌋₊).card : ℝ) := by simp [Nat.card_Icc]
      _ = ∑ _k ∈ Finset.Icc 1 ⌊A * u + θ⌋₊, (1 : ℝ) := by simp
      _ = ∑ k ∈ ((Finset.Icc 1 ⌊A * X + θ⌋₊).filter (fun k : ℕ => ((k : ℝ) - θ) / A < X)).filter
            (fun k : ℕ => u ∈ Ico (((k : ℝ) - θ) / A) X), (1 : ℝ) := by rw [hfilt]
      _ = ∑ k ∈ (Finset.Icc 1 ⌊A * X + θ⌋₊).filter (fun k : ℕ => ((k : ℝ) - θ) / A < X),
            Set.indicator (Ico (((k : ℝ) - θ) / A) X) (fun _ => (1 : ℝ)) u := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hmem : u ∈ Ico (((k : ℝ) - θ) / A) X <;> simp [hmem]
  · rw [Set.indicator_of_notMem hu]
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hpos : 0 < ((k : ℝ) - θ) / A := by
      refine div_pos ?_ hA
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    have hnot : u ∉ Ico (((k : ℝ) - θ) / A) X := fun hmem =>
      hu ⟨hpos.trans_le hmem.1, hmem.2⟩
    exact Set.indicator_of_notMem hnot _

lemma isStepProfile_floor_trunc {A θ X : ℝ} (hA : 0 < A) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hX : 0 < X) :
    IsStepProfile (fun u => (Set.indicator (Ioo 0 X) (fun v => ((⌊A * v + θ⌋ : ℤ) : ℝ)) u : ℂ)) := by
  have heq : (fun u => (Set.indicator (Ioo 0 X) (fun v => ((⌊A * v + θ⌋ : ℤ) : ℝ)) u : ℂ)) =
      fun u => ∑ k ∈ (Finset.Icc 1 ⌊A * X + θ⌋₊).filter (fun k : ℕ => ((k : ℝ) - θ) / A < X),
        Set.indicator (Ico (((k : ℝ) - θ) / A) X) (fun _ => (1 : ℂ)) u := by
    ext u
    have hfl := congrArg (Complex.ofReal) (floor_trunc_eq_sum_indicator hA hθ0 hθ1 hX u)
    rw [Complex.ofReal_sum] at hfl
    have hlhs : (Set.indicator (Ioo 0 X) (fun v => ((⌊A * v + θ⌋ : ℤ) : ℝ)) u : ℂ) =
        ((Set.indicator (Ioo 0 X) (fun v => ((⌊A * v + θ⌋ : ℤ) : ℝ)) u : ℝ) : ℂ) := by
      by_cases hu : u ∈ Ioo 0 X <;> simp [hu]
    rw [hlhs, hfl]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hmem : u ∈ Ico (((k : ℝ) - θ) / A) X <;> simp [hmem]
  rw [heq]
  refine IsStepProfile.finset_sum _ fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  have hltX : ((k : ℝ) - θ) / A < X := (Finset.mem_filter.mp hk).2
  have hpos : 0 < ((k : ℝ) - θ) / A := by
    refine div_pos ?_ hA
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  exact IsStepProfile.indicator_Ico hpos hltX 1

/-- Every compact truncation `truncReal X (carryVal U V θ)` (`X > 0`) is a real step profile. -/
lemma isRealStepProfile_truncReal_carryVal {U V θ X : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hX : 0 < X) :
    IsRealStepProfile (truncReal X (carryVal U V θ)) := by
  rw [IsRealStepProfile]
  have hreal_step : ∀ (A α : ℝ), 0 < A → 0 ≤ α → α < 1 →
      IsRealStepProfile (Set.indicator (Ioo 0 X) (fun v => ((⌊A * v + α⌋ : ℤ) : ℝ))) := by
    intro A α hA hα0 hα1
    set s : Finset ℕ := (Finset.Icc 1 ⌊A * X + α⌋₊).filter (fun k : ℕ => ((k : ℝ) - α) / A < X)
    refine ⟨s.toList.map (fun k : ℕ => ((((k : ℝ) - α) / A), X, (1 : ℝ))), ?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
      have hk' := Finset.mem_toList.mp hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk').1).1
      have hltX : ((k : ℝ) - α) / A < X := (Finset.mem_filter.mp hk').2
      have hpos : 0 < ((k : ℝ) - α) / A := by
        refine div_pos ?_ hA
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      exact ⟨hpos, hltX⟩
    · intro u
      rw [floor_trunc_eq_sum_indicator hA hα0 hα1 hX u, List.map_map]
      have hsum_list : ∀ (t : Finset ℕ) (g : ℕ → ℝ), ∑ k ∈ t, g k = (t.toList.map g).sum := by
        intro t g
        rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      exact hsum_list s (fun k : ℕ => Set.indicator (Ico (((k : ℝ) - α) / A) X) (fun _ => (1 : ℝ)) u)
  obtain ⟨l₁, hl₁, h1⟩ := hreal_step (U + V) θ (by linarith) hθ0 hθ1
  obtain ⟨l₂, hl₂, h2⟩ := hreal_step U θ hU hθ0 hθ1
  obtain ⟨l₃, hl₃, h3⟩ := hreal_step V 0 hV le_rfl zero_lt_one
  refine ⟨l₁ ++ (l₂.map fun p => (p.1, p.2.1, -p.2.2)) ++ (l₃.map fun p => (p.1, p.2.1, -p.2.2)),
    ?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_map] at hp
    rcases hp with (h | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · exact hl₁ p h
    · exact hl₂ q hq
    · exact hl₃ q hq
  · intro u
    simp only [List.map_append, List.sum_append, List.map_map]
    have hneg : ∀ (l : List (ℝ × ℝ × ℝ)),
        (l.map (fun p : ℝ × ℝ × ℝ => Set.indicator (Ico p.1 p.2.1) (fun _ => -p.2.2) u)).sum =
        -(l.map (fun p : ℝ × ℝ × ℝ => Set.indicator (Ico p.1 p.2.1) (fun _ => p.2.2) u)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        by_cases hu : u ∈ Ico a.1 a.2.1 <;> simp [hu]; ring
    have hcomp2 : (l₂.map ((fun p : ℝ × ℝ × ℝ => Set.indicator (Ico p.1 p.2.1) (fun _ => p.2.2) u) ∘
        fun p => (p.1, p.2.1, -p.2.2))).sum = -(Set.indicator (Ioo 0 X) (fun v => ((⌊U * v + θ⌋ : ℤ) : ℝ)) u) := by
      rw [h2]; exact hneg l₂
    have hcomp3 : (l₃.map ((fun p : ℝ × ℝ × ℝ => Set.indicator (Ico p.1 p.2.1) (fun _ => p.2.2) u) ∘
        fun p => (p.1, p.2.1, -p.2.2))).sum = -(Set.indicator (Ioo 0 X) (fun v => ((⌊V * v + 0⌋ : ℤ) : ℝ)) u) := by
      rw [h3]; exact hneg l₃
    rw [← h1, hcomp2, hcomp3]
    unfold truncReal carryVal
    by_cases hu : u ∈ Ioo 0 X
    · simp only [Set.indicator_of_mem hu, hu.1, ↓reduceIte, add_zero]
      push_cast; ring
    · simp only [Set.indicator_of_notMem hu, neg_zero, add_zero]

lemma isNatStepProfile_trunc_carryNat {U V θ X : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hX : 0 < X) :
    IsNatStepProfile (Set.indicator (Ioo 0 X) (carryNat U V θ)) := by
  have heq : (fun u => ((Set.indicator (Ioo 0 X) (carryNat U V θ) u : ℕ) : ℂ)) =
      fun u => (truncReal X (carryVal U V θ) u : ℂ) := by
    ext u
    unfold truncReal
    by_cases hu : u ∈ Ioo 0 X
    · simp only [Set.indicator_of_mem hu, ← Complex.ofReal_natCast, carryNat_coe]
    · simp [hu]
  rw [IsNatStepProfile, heq]
  exact (isRealStepProfile_truncReal_carryVal hU hV hθ0 hθ1 hX).toComplex

lemma isRealSlotStepProfile_truncProfile_carryProfile (F : CyclotomicFieldData)
    {U V X : ℝ} (hU : 0 < U) (hV : 0 < V) (c : ℤ) (hX : 0 < X) :
    IsRealSlotStepProfile (truncProfile X (carryProfile F U V c)) := fun g =>
  isRealStepProfile_truncReal_carryVal hU hV (carryShift_nonneg c (F.ρ g))
    (carryShift_lt_one (by have := F.M_ge_three; omega) c (F.ρ g)) hX

/-- Elementary IBP bound on `(X, R)` for a single step indicator `1_{[a, R)}`. -/
lemma norm_integral_Ioo_indicator_cpow_le {X R a α t : ℝ} (hX : 0 < X)
    (hXa : X ≤ a) (haR : a ≤ R) (hα : 0 < α) (ht : t ≠ 0) :
    ‖∫ u in Ioo X R, Set.indicator (Ico a R) (fun _ => (1 : ℂ)) u * (u : ℂ) ^ (-(⟨α, t⟩ : ℂ) - 1)‖ ≤
      2 * X ^ (-α) / |t| := by
  set s : ℂ := ⟨α, t⟩
  have hs0 : s ≠ 0 := fun h => ht (by simpa [s] using congrArg Complex.im h)
  have hnorm_s : |t| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have ha_pos : 0 < a := hX.trans_le hXa
  have hR_pos : 0 < R := ha_pos.trans_le haR
  have hinter : Ioo X R ∩ Ico a R = Ico a R \ {X} := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ico, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩; exact ⟨⟨h3, h2⟩, h1.ne'⟩
    · rintro ⟨⟨h3, h2⟩, hne⟩; exact ⟨⟨lt_of_le_of_ne (hXa.trans h3) (Ne.symm hne), h2⟩, ⟨h3, h2⟩⟩
  have heq_int : ∫ u in Ioo X R, Set.indicator (Ico a R) (fun _ => (1 : ℂ)) u * (u : ℂ) ^ (-s - 1) =
      ∫ u in Ioc a R, (u : ℂ) ^ (-s - 1) := by
    have hmul : (fun u : ℝ => Set.indicator (Ico a R) (fun _ => (1 : ℂ)) u * (u : ℂ) ^ (-s - 1)) =
        Set.indicator (Ico a R) (fun u : ℝ => (u : ℂ) ^ (-s - 1)) := by
      ext u; by_cases hu : u ∈ Ico a R <;> simp [hu]
    rw [hmul, setIntegral_indicator measurableSet_Ico, hinter]
    have hnull1 : (Ico a R \ {X} : Set ℝ) =ᵐ[volume] Ico a R :=
      MeasureTheory.sdiff_ae_eq_self.mpr (measure_mono_null (Set.inter_subset_right) (measure_singleton X))
    rw [setIntegral_congr_set hnull1, integral_Ico_eq_integral_Ioc]
  rw [heq_int, ← intervalIntegral.integral_of_le haR]
  have hderiv : ∀ u ∈ Set.uIcc a R,
      HasDerivAt (fun v : ℝ => -(v : ℂ) ^ (-s) / s) ((u : ℂ) ^ (-s - 1)) u := by
    intro u hu
    rw [Set.uIcc_of_le haR] at hu
    have hu_pos : 0 < u := ha_pos.trans_le hu.1
    have hd := ((hasDerivAt_ofReal_cpow_const_pos hu_pos (-s)).neg).div_const s
    refine hd.congr_deriv ?_
    field_simp [hs0]
  have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-s - 1)) (Set.uIcc a R) := by
    intro u hu
    rw [Set.uIcc_of_le haR] at hu
    exact (continuousAt_ofReal_cpow_const_pos (ha_pos.trans_le hu.1) _).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hsub : -((R : ℂ) ^ (-s)) / s - -((a : ℂ) ^ (-s)) / s = ((a : ℂ) ^ (-s) - (R : ℂ) ^ (-s)) / s := by
    ring
  rw [hsub, norm_div]
  have ha_bd : ‖(a : ℂ) ^ (-s)‖ ≤ X ^ (-α) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha_pos]
    simpa [s] using Real.rpow_le_rpow_of_nonpos hX hXa (by linarith)
  have hR_bd : ‖(R : ℂ) ^ (-s)‖ ≤ X ^ (-α) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hR_pos]
    simpa [s] using Real.rpow_le_rpow_of_nonpos hX (hXa.trans haR) (by linarith)
  calc ‖(a : ℂ) ^ (-s) - (R : ℂ) ^ (-s)‖ / ‖s‖
      ≤ (‖(a : ℂ) ^ (-s)‖ + ‖(R : ℂ) ^ (-s)‖) / |t| :=
        div_le_div₀ (by positivity) (norm_sub_le _ _) (abs_pos.mpr ht) hnorm_s
    _ ≤ (X ^ (-α) + X ^ (-α)) / |t| :=
        div_le_div_of_nonneg_right (by linarith) (abs_nonneg t)
    _ = 2 * X ^ (-α) / |t| := by ring

/-- IBP bound on `(X, R)` for `carryVal U V θ`: `≤ (8 + 4 * (U + V)) * (1 + R) * X^(-α) / |t|`. -/
lemma norm_integral_Ioo_carryVal_cpow_le {U V θ X R α t : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hX : 0 < X) (hXR : X ≤ R) (hα : 0 < α) (ht : t ≠ 0) :
    ‖∫ u in Ioo X R, (carryVal U V θ u : ℂ) * (u : ℂ) ^ (-(⟨α, t⟩ : ℂ) - 1)‖ ≤
      (8 + 4 * (U + V)) * (1 + R) * X ^ (-α) / |t| := by
  set s : ℂ := ⟨α, t⟩
  have hR_pos : 0 < R := hX.trans_le hXR
  have hfl_diff : ∀ (A β : ℝ), 0 < A → 0 ≤ β → β < 1 →
      ‖∫ u in Ioo X R, (((⌊A * u + β⌋ - ⌊A * X + β⌋ : ℤ) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
        (A * R + 1) * (2 * X ^ (-α) / |t|) := by
    intro A β hA hβ0 hβ1
    set fin : Finset ℕ := (Finset.Ioc ⌊A * X + β⌋₊ ⌊A * R + β⌋₊).filter (fun k : ℕ => ((k : ℝ) - β) / A < R)
    have hpt : ∀ u ∈ Ioo X R,
        (((⌊A * u + β⌋ - ⌊A * X + β⌋ : ℤ) : ℝ) : ℂ) =
          ∑ k ∈ fin, Set.indicator (Ico (((k : ℝ) - β) / A) R) (fun _ => (1 : ℂ)) u := by
      intro u hu
      have hAX_nn : 0 ≤ A * X + β := by nlinarith
      have hAu_nn : 0 ≤ A * u + β := by nlinarith [hu.1]
      have hAR_nn : 0 ≤ A * R + β := by nlinarith
      have hfl_u : ⌊A * u + β⌋ = (⌊A * u + β⌋₊ : ℤ) := Int.floor_eq_iff.mpr
        ⟨by exact_mod_cast Nat.floor_le hAu_nn, by exact_mod_cast Nat.lt_floor_add_one (A * u + β)⟩
      have hfl_X : ⌊A * X + β⌋ = (⌊A * X + β⌋₊ : ℤ) := Int.floor_eq_iff.mpr
        ⟨by exact_mod_cast Nat.floor_le hAX_nn, by exact_mod_cast Nat.lt_floor_add_one (A * X + β)⟩
      have hle_fl : ⌊A * X + β⌋₊ ≤ ⌊A * u + β⌋₊ := Nat.floor_mono (by nlinarith [hu.1])
      have hfilt : fin.filter (fun k : ℕ => u ∈ Ico (((k : ℝ) - β) / A) R) =
          Finset.Ioc ⌊A * X + β⌋₊ ⌊A * u + β⌋₊ := by
        ext k
        simp only [fin, Finset.mem_filter, Finset.mem_Ioc, Set.mem_Ico]
        constructor
        · rintro ⟨⟨⟨h1, _⟩, _⟩, hle, _⟩
          exact ⟨h1, (Nat.le_floor_iff hAu_nn).mpr (by have := (div_le_iff₀ hA).mp hle; linarith)⟩
        · rintro ⟨h1, h2⟩
          have hk_le : (k : ℝ) ≤ A * u + β := (Nat.le_floor_iff hAu_nn).mp h2
          have hdiv : ((k : ℝ) - β) / A ≤ u := (div_le_iff₀ hA).mpr (by linarith)
          exact ⟨⟨⟨h1, (Nat.le_floor_iff hAR_nn).mpr (by nlinarith [hu.2])⟩, hdiv.trans_lt hu.2⟩,
            hdiv, hu.2⟩
      have hcard_eq : (((⌊A * u + β⌋ - ⌊A * X + β⌋ : ℤ) : ℝ) : ℂ) =
          ((Finset.Ioc ⌊A * X + β⌋₊ ⌊A * u + β⌋₊).card : ℂ) := by
        rw [hfl_u, hfl_X, Nat.card_Ioc, Nat.cast_sub hle_fl]
        push_cast; ring
      rw [hcard_eq, ← hfilt, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hmem : u ∈ Ico (((k : ℝ) - β) / A) R <;> simp [hmem]
    have hcongr : ∫ u in Ioo X R, (((⌊A * u + β⌋ - ⌊A * X + β⌋ : ℤ) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) =
        ∫ u in Ioo X R, ∑ k ∈ fin,
          Set.indicator (Ico (((k : ℝ) - β) / A) R) (fun _ => (1 : ℂ)) u * (u : ℂ) ^ (-s - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      rw [hpt u hu, Finset.sum_mul]
    rw [hcongr]
    have hint_k : ∀ k ∈ fin, IntegrableOn
        (fun u : ℝ => Set.indicator (Ico (((k : ℝ) - β) / A) R) (fun _ => (1 : ℂ)) u * (u : ℂ) ^ (-s - 1))
        (Ioo X R) := fun k _ => by
      have hdom : IntegrableOn (fun _ : ℝ => X ^ (-(α + 1))) (Ioo X R) :=
        integrableOn_const (hs := (measure_Ioo_lt_top (μ := volume)).ne)
      refine hdom.mono' ?_ ?_
      · refine (measurable_const.indicator measurableSet_Ico).aestronglyMeasurable.mul ?_
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        intro u hu
        exact (continuousAt_ofReal_cpow_const_pos (hX.trans hu.1) _).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hu_pos : 0 < u := hX.trans hu.1
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
        have hre : (-s - 1).re = -(α + 1) := by simp [s]; ring
        rw [hre]
        have hind : ‖Set.indicator (Ico (((k : ℝ) - β) / A) R) (fun _ => (1 : ℂ)) u‖ ≤ 1 := by
          by_cases hmem : u ∈ Ico (((k : ℝ) - β) / A) R <;> simp [hmem]
        calc _ ≤ 1 * u ^ (-(α + 1)) := mul_le_mul_of_nonneg_right hind (Real.rpow_nonneg hu_pos.le _)
          _ = u ^ (-(α + 1)) := one_mul _
          _ ≤ X ^ (-(α + 1)) := Real.rpow_le_rpow_of_nonpos hX hu.1.le (by linarith)
    rw [integral_finsetSum _ hint_k]
    have hcard_le : (fin.card : ℝ) ≤ A * R + 1 := by
      have h1 : fin.card ≤ (Finset.Ioc ⌊A * X + β⌋₊ ⌊A * R + β⌋₊).card := Finset.card_filter_le _ _
      have h2 : (Finset.Ioc ⌊A * X + β⌋₊ ⌊A * R + β⌋₊).card ≤ ⌊A * R + β⌋₊ := by
        rw [Nat.card_Ioc]; omega
      calc (fin.card : ℝ) ≤ (⌊A * R + β⌋₊ : ℝ) := by exact_mod_cast h1.trans h2
        _ ≤ A * R + β := Nat.floor_le (by nlinarith)
        _ ≤ A * R + 1 := by linarith
    calc ‖∑ k ∈ fin, ∫ u in Ioo X R,
            Set.indicator (Ico (((k : ℝ) - β) / A) R) (fun _ => (1 : ℂ)) u * (u : ℂ) ^ (-s - 1)‖
        ≤ ∑ k ∈ fin, ‖∫ u in Ioo X R,
            Set.indicator (Ico (((k : ℝ) - β) / A) R) (fun _ => (1 : ℂ)) u * (u : ℂ) ^ (-s - 1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ fin, (2 * X ^ (-α) / |t|) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_gt : ⌊A * X + β⌋₊ < k := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).1
          have hk_gt_real : A * X + β < (k : ℝ) := by
            have : (⌊A * X + β⌋₊ + 1 : ℕ) ≤ k := hk_gt
            have hlt : A * X + β < (⌊A * X + β⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
            have hle : ((⌊A * X + β⌋₊ : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast this
            linarith
          have hXa : X ≤ ((k : ℝ) - β) / A := ((le_div_iff₀ hA).mpr (by linarith))
          have haR : ((k : ℝ) - β) / A ≤ R := (Finset.mem_filter.mp hk).2.le
          exact norm_integral_Ioo_indicator_cpow_le hX hXa haR hα ht
      _ = (fin.card : ℝ) * (2 * X ^ (-α) / |t|) := by simp
      _ ≤ (A * R + 1) * (2 * X ^ (-α) / |t|) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
  -- Express `carryVal U V θ u` on `(X, R)` as `carryVal U V θ X + Δ₁ - Δ₂ - Δ₃`
  let f₀ : ℝ → ℂ := fun u => (carryVal U V θ X : ℂ) * (u : ℂ) ^ (-s - 1)
  let f₁ : ℝ → ℂ := fun u => (((⌊(U + V) * u + θ⌋ - ⌊(U + V) * X + θ⌋ : ℤ) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)
  let f₂ : ℝ → ℂ := fun u => (((⌊U * u + θ⌋ - ⌊U * X + θ⌋ : ℤ) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)
  let f₃ : ℝ → ℂ := fun u => (((⌊V * u + 0⌋ - ⌊V * X + 0⌋ : ℤ) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)
  have hint_fl : ∀ (A β : ℝ), 0 < A → 0 ≤ β →
      IntegrableOn (fun u : ℝ => (((⌊A * u + β⌋ - ⌊A * X + β⌋ : ℤ) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) (Ioo X R) := by
    intro A β hA hβ0
    have hdom : IntegrableOn (fun _ : ℝ => (A * R + β + 2) * X ^ (-(α + 1))) (Ioo X R) :=
      integrableOn_const (hs := (measure_Ioo_lt_top (μ := volume)).ne)
    refine hdom.mono' ?_ ?_
    · have hm : Measurable (fun u : ℝ => (((⌊A * u + β⌋ - ⌊A * X + β⌋ : ℤ) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((measurable_of_countable (f := fun n : ℤ => ((n - ⌊A * X + β⌋ : ℤ) : ℝ))).comp
            (Int.measurable_floor.comp ((measurable_const.mul measurable_id).add measurable_const)))
      refine hm.aestronglyMeasurable.mul ?_
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      intro u hu
      exact (continuousAt_ofReal_cpow_const_pos (hX.trans hu.1) _).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu_pos : 0 < u := hX.trans hu.1
      rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      have hre : (-s - 1).re = -(α + 1) := by simp [s]; ring
      rw [hre]
      have hdiff_nn : 0 ≤ ((⌊A * u + β⌋ - ⌊A * X + β⌋ : ℤ) : ℝ) := by
        have : ⌊A * X + β⌋ ≤ ⌊A * u + β⌋ := Int.floor_mono (by nlinarith [hu.1])
        exact_mod_cast sub_nonneg.mpr this
      have hdiff_le : ((⌊A * u + β⌋ - ⌊A * X + β⌋ : ℤ) : ℝ) ≤ A * R + β + 2 := by
        push_cast
        have h1 : (⌊A * u + β⌋ : ℝ) ≤ A * u + β := Int.floor_le _
        have h2 : (0 : ℝ) ≤ (⌊A * X + β⌋ : ℝ) := by
          exact_mod_cast Int.floor_nonneg.mpr (by nlinarith)
        nlinarith [hu.2]
      rw [Real.norm_of_nonneg hdiff_nn]
      exact mul_le_mul hdiff_le (Real.rpow_le_rpow_of_nonpos hX hu.1.le (by linarith))
        (Real.rpow_nonneg hu_pos.le _) (by nlinarith)
  have hint0 : IntegrableOn f₀ (Ioo X R) := by
    have hdom : IntegrableOn (fun _ : ℝ => X ^ (-(α + 1))) (Ioo X R) :=
      integrableOn_const (hs := (measure_Ioo_lt_top (μ := volume)).ne)
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      intro u hu
      exact (continuousAt_const.mul
        (continuousAt_ofReal_cpow_const_pos (hX.trans hu.1) _)).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu_pos : 0 < u := hX.trans hu.1
      dsimp only [f₀]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      have hre : (-s - 1).re = -(α + 1) := by simp [s]; ring
      rw [hre]
      calc ‖(carryVal U V θ X : ℂ)‖ * u ^ (-(α + 1))
          ≤ 1 * u ^ (-(α + 1)) :=
            mul_le_mul_of_nonneg_right (norm_carryVal_le_one U V θ X) (Real.rpow_nonneg hu_pos.le _)
        _ = u ^ (-(α + 1)) := one_mul _
        _ ≤ X ^ (-(α + 1)) := Real.rpow_le_rpow_of_nonpos hX hu.1.le (by linarith)
  have hdecomp : ∫ u in Ioo X R, (carryVal U V θ u : ℂ) * (u : ℂ) ^ (-s - 1) =
      (∫ u in Ioo X R, f₀ u) + (∫ u in Ioo X R, f₁ u) - (∫ u in Ioo X R, f₂ u) - (∫ u in Ioo X R, f₃ u) := by
    have h1 : IntegrableOn f₁ (Ioo X R) := hint_fl (U + V) θ (by linarith) hθ0
    have h2 : IntegrableOn f₂ (Ioo X R) := hint_fl U θ hU hθ0
    have h3 : IntegrableOn f₃ (Ioo X R) := hint_fl V 0 hV le_rfl
    have h01 : IntegrableOn (fun u => f₀ u + f₁ u) (Ioo X R) := hint0.add h1
    have h012 : IntegrableOn (fun u => f₀ u + f₁ u - f₂ u) (Ioo X R) := h01.sub h2
    rw [← integral_add hint0 h1, ← integral_sub h01 h2, ← integral_sub h012 h3]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu_pos : 0 < u := hX.trans hu.1
    dsimp only [f₀, f₁, f₂, f₃]
    unfold carryVal
    simp only [hu_pos, hX, ↓reduceIte, add_zero]
    push_cast; ring
  have hbd0 : ‖∫ u in Ioo X R, f₀ u‖ ≤ 2 * X ^ (-α) / |t| := by
    dsimp only [f₀]
    rw [integral_const_mul, norm_mul]
    have hind_eq : ∫ u in Ioo X R, (u : ℂ) ^ (-s - 1) =
        ∫ u in Ioo X R, Set.indicator (Ico X R) (fun _ => (1 : ℂ)) u * (u : ℂ) ^ (-s - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have hmem : u ∈ Ico X R := ⟨hu.1.le, hu.2⟩
      simp [hmem]
    rw [hind_eq]
    calc ‖(carryVal U V θ X : ℂ)‖ * ‖∫ u in Ioo X R,
            Set.indicator (Ico X R) (fun _ => (1 : ℂ)) u * (u : ℂ) ^ (-s - 1)‖
        ≤ 1 * (2 * X ^ (-α) / |t|) :=
          mul_le_mul (norm_carryVal_le_one U V θ X)
            (norm_integral_Ioo_indicator_cpow_le hX le_rfl hXR hα ht) (norm_nonneg _) zero_le_one
      _ = 2 * X ^ (-α) / |t| := one_mul _
  have hbd1 := hfl_diff (U + V) θ (by linarith) hθ0 hθ1
  have hbd2 := hfl_diff U θ hU hθ0 hθ1
  have hbd3 := hfl_diff V 0 hV le_rfl zero_lt_one
  rw [hdecomp]
  have htri : ‖(∫ u in Ioo X R, f₀ u) + (∫ u in Ioo X R, f₁ u) - (∫ u in Ioo X R, f₂ u) - (∫ u in Ioo X R, f₃ u)‖ ≤
      ‖∫ u in Ioo X R, f₀ u‖ + ‖∫ u in Ioo X R, f₁ u‖ + ‖∫ u in Ioo X R, f₂ u‖ + ‖∫ u in Ioo X R, f₃ u‖ := by
    linarith [norm_sub_le ((∫ u in Ioo X R, f₀ u) + (∫ u in Ioo X R, f₁ u) - (∫ u in Ioo X R, f₂ u))
        (∫ u in Ioo X R, f₃ u),
      norm_sub_le ((∫ u in Ioo X R, f₀ u) + (∫ u in Ioo X R, f₁ u)) (∫ u in Ioo X R, f₂ u),
      norm_add_le (∫ u in Ioo X R, f₀ u) (∫ u in Ioo X R, f₁ u)]
  have hfac_nn : 0 ≤ 2 * X ^ (-α) / |t| := by positivity
  calc _ ≤ (1 + ((U + V) * R + 1) + (U * R + 1) + (V * R + 1)) * (2 * X ^ (-α) / |t|) := by
        linarith
    _ = (4 + 2 * (U + V) * R) * (2 * X ^ (-α) / |t|) := by ring
    _ ≤ (4 + 2 * (U + V)) * (1 + R) * (2 * X ^ (-α) / |t|) := by
        refine mul_le_mul_of_nonneg_right ?_ hfac_nn
        nlinarith
    _ = (8 + 4 * (U + V)) * (1 + R) * X ^ (-α) / |t| := by ring

/-- Holomorphicity of a Mellin tail integral `s ↦ ∫ u in Ioi u₀, f u * u^(-s - 1)` on `0 < s.re`
for any bounded measurable `f` and any cutoff `u₀ > 0`. -/
lemma differentiableAt_integral_cpow_Ioi {f : ℝ → ℂ} {B u₀ : ℝ} (hB : 0 ≤ B) (hu₀ : 0 < u₀)
    (hmeas : Measurable f) (hbd : ∀ u : ℝ, u₀ < u → ‖f u‖ ≤ B) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => f u * (u : ℂ) ^ (-s - 1)) (Ioi u₀) ∧
    DifferentiableAt ℂ (fun z : ℂ => ∫ u in Ioi u₀, f u * (u : ℂ) ^ (-z - 1)) s := by
  have hint_fn : ∀ z : ℂ, 0 < z.re →
      IntegrableOn (fun u : ℝ => f u * (u : ℂ) ^ (-z - 1)) (Ioi u₀) := fun z hz => by
    have hdom : IntegrableOn (fun u : ℝ => B * u ^ (-(z.re + 1))) (Ioi u₀) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hu₀).const_mul B
    refine hdom.mono' ?_ ?_
    · refine hmeas.aestronglyMeasurable.mul ?_
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro u hu
      exact (continuousAt_ofReal_cpow_const_pos (hu₀.trans hu) _).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu₀.trans hu
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      have hre : (-z - 1).re = -(z.re + 1) := by simp; ring
      rw [hre]
      exact mul_le_mul_of_nonneg_right (hbd u hu) (Real.rpow_nonneg hu_pos.le _)
  let ε : ℝ := s.re / 4
  have hε : 0 < ε := by positivity
  let M_log : ℝ := |Real.log u₀| + ε⁻¹
  have hM_nn : 0 ≤ M_log := by positivity
  have hlog_bd : ∀ u : ℝ, u₀ < u → |Real.log u| ≤ M_log * max 1 (u ^ ε) := by
    intro u hu
    have hu_pos : 0 < u := hu₀.trans hu
    by_cases hu1 : 1 ≤ u
    · rw [abs_of_nonneg (Real.log_nonneg hu1)]
      have h1 : ε * Real.log u ≤ Real.exp (ε * Real.log u) := by
        linarith [Real.add_one_le_exp (ε * Real.log u)]
      rw [mul_comm, ← Real.rpow_def_of_pos hu_pos] at h1
      have h2 : Real.log u ≤ ε⁻¹ * u ^ ε := (le_inv_mul_iff₀ hε).mpr (by linarith)
      calc Real.log u ≤ ε⁻¹ * u ^ ε := h2
        _ ≤ M_log * u ^ ε := mul_le_mul_of_nonneg_right (by simp only [M_log]; linarith [abs_nonneg (Real.log u₀)])
            (Real.rpow_nonneg hu_pos.le _)
        _ ≤ M_log * max 1 (u ^ ε) := mul_le_mul_of_nonneg_left (le_max_right _ _) hM_nn
    · push Not at hu1
      have hle0 : Real.log u ≤ 0 := Real.log_nonpos hu_pos.le hu1.le
      rw [abs_of_nonpos hle0]
      have hge : Real.log u₀ ≤ Real.log u := Real.log_le_log hu₀ hu.le
      have hneg_le : -Real.log u ≤ |Real.log u₀| := by linarith [neg_le_abs (Real.log u₀)]
      calc -Real.log u ≤ |Real.log u₀| := hneg_le
        _ ≤ M_log * 1 := by simp only [M_log]; linarith [inv_pos.mpr hε]
        _ ≤ M_log * max 1 (u ^ ε) := mul_le_mul_of_nonneg_left (le_max_left _ _) hM_nn
  -- Bound `max 1 (u^ε) * u^(-(z.re + 1))` on `u > u₀` when `2*ε < z.re < 2*s.re`:
  -- split into `u ≤ 1` (`≤ u₀^(-(2*s.re+1))`) and `u ≥ 1` (`≤ u^(-(1 + ε))`)!
  let u₁ : ℝ := max u₀ 1
  have hu₁_ge1 : 1 ≤ u₁ := le_max_right _ _
  have hu₁_pos : 0 < u₁ := zero_lt_one.trans_le hu₁_ge1
  let bound : ℝ → ℝ := fun u =>
    B * M_log * (u₀ ^ (-(2 * s.re + 1)) * Set.indicator (Ioc u₀ u₁) (fun _ => (1 : ℝ)) u +
      u ^ (-(1 + ε)))
  have hdom : IntegrableOn bound (Ioi u₀) := by
    have h1 : IntegrableOn (fun u => Set.indicator (Ioc u₀ u₁) (fun _ => (1 : ℝ)) u) (Ioi u₀) := by
      rw [integrableOn_indicator_iff measurableSet_Ioc]
      exact (integrableOn_const (hs := (measure_Ioc_lt_top (μ := volume)).ne)).mono_set Set.inter_subset_left
    have h2 : IntegrableOn (fun u : ℝ => u ^ (-(1 + ε))) (Ioi u₀) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hu₀
    exact ((h1.const_mul (u₀ ^ (-(2 * s.re + 1)))).add h2).const_mul (B * M_log)
  have hmeas_log : Measurable (fun u : ℝ => (Real.log u : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp Real.measurable_log
  have hmeas_cpow : ∀ z : ℂ, AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ (-z - 1))
      (volume.restrict (Ioi u₀)) := fun z => by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    exact (continuousAt_ofReal_cpow_const_pos (hu₀.trans hu) _).continuousWithinAt
  have hnbhd : {z : ℂ | 2 * ε < z.re ∧ z.re < 2 * s.re} ∈ 𝓝 s :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
      ⟨show 2 * ε < s.re by simp only [ε]; linarith, show s.re < 2 * s.re by linarith⟩
  have hhd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z u => f u * (u : ℂ) ^ (-z - 1))
    (F' := fun z u => -(f u * (Real.log u : ℂ) * (u : ℂ) ^ (-z - 1)))
    (bound := bound)
    hnbhd
    (Eventually.of_forall fun z => hmeas.aestronglyMeasurable.mul (hmeas_cpow z))
    (hint_fn s hs)
    (((hmeas.aestronglyMeasurable.mul hmeas_log.aestronglyMeasurable).mul (hmeas_cpow s)).neg)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z hz
      have hu_pos : 0 < u := hu₀.trans hu
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      have hre : (-z - 1).re = -(z.re + 1) := by simp; ring
      rw [hre]
      have hstep1 : ‖f u‖ * |Real.log u| * u ^ (-(z.re + 1)) ≤
          B * M_log * (max 1 (u ^ ε) * u ^ (-(z.re + 1))) := by
        calc ‖f u‖ * |Real.log u| * u ^ (-(z.re + 1))
            ≤ B * (M_log * max 1 (u ^ ε)) * u ^ (-(z.re + 1)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (hbd u hu) (hlog_bd u hu) (abs_nonneg _) hB)
                (Real.rpow_nonneg hu_pos.le _)
          _ = B * M_log * (max 1 (u ^ ε) * u ^ (-(z.re + 1))) := by ring
      refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB hM_nn))
      by_cases hu1 : 1 ≤ u
      · have hmax : max 1 (u ^ ε) = u ^ ε := max_eq_right (Real.one_le_rpow hu1 hε.le)
        rw [hmax, ← Real.rpow_add hu_pos]
        have hle : u ^ (ε + -(z.re + 1)) ≤ u ^ (-(1 + ε)) :=
          Real.rpow_le_rpow_of_exponent_le hu1 (by linarith [hz.1])
        have hind_nn : 0 ≤ u₀ ^ (-(2 * s.re + 1)) * Set.indicator (Ioc u₀ u₁) (fun _ => (1 : ℝ)) u := by
          refine mul_nonneg (Real.rpow_nonneg hu₀.le _) ?_
          by_cases hmem : u ∈ Ioc u₀ u₁ <;> simp [hmem]
        linarith
      · push Not at hu1
        have hmem : u ∈ Ioc u₀ u₁ := ⟨hu, hu1.le.trans hu₁_ge1⟩
        have hmax : max 1 (u ^ ε) = 1 := max_eq_left (Real.rpow_le_one hu_pos.le hu1.le hε.le)
        rw [hmax, one_mul, Set.indicator_of_mem hmem, mul_one]
        have h1 : u ^ (-(z.re + 1)) ≤ u ^ (-(2 * s.re + 1)) :=
          Real.rpow_le_rpow_of_exponent_ge hu_pos hu1.le (by linarith [hz.2])
        have h2 : u ^ (-(2 * s.re + 1)) ≤ u₀ ^ (-(2 * s.re + 1)) :=
          Real.rpow_le_rpow_of_nonpos hu₀ hu.le (by linarith)
        linarith [Real.rpow_nonneg hu_pos.le (-(1 + ε))])
    hdom
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z _
      have hu_pos : 0 < u := hu₀.trans hu
      have hlin : HasDerivAt (fun w : ℂ => -w - 1) (-1) z := (hasDerivAt_neg z).sub_const 1
      have hcp := hlin.const_cpow (Or.inl (ofReal_ne_zero.mpr hu_pos.ne'))
      have hmul := hcp.const_mul (f u)
      refine hmul.congr_deriv ?_
      rw [← Complex.ofReal_log hu_pos.le]; ring)).2
  exact ⟨hint_fn s hs, hhd.differentiableAt⟩

/-- Exact Mellin transform of a shifted floor `⌊A u + θ⌋` on `1 < s.re`:
`∫_{0}^{∞} ⌊A u + θ⌋ u^(-s - 1) du = (A^s / s) * ∑'_{k ≥ 0} (k + 1 - θ)^(-s)`. -/
lemma integral_floor_cpow_Ioi {A θ : ℝ} (hA : 0 < A) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun u : ℝ => ((⌊A * u + θ⌋ : ℤ) : ℂ) * (u : ℂ) ^ (-s - 1)) (Ioi 0) ∧
    ∫ u in Ioi (0 : ℝ), ((⌊A * u + θ⌋ : ℤ) : ℂ) * (u : ℂ) ^ (-s - 1) =
      ((A : ℂ) ^ s / s) * ∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) - θ : ℝ) : ℂ) ^ (-s) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; linarith
  let uk : ℕ → ℝ := fun k => (((k + 1 : ℕ) : ℝ) - θ) / A
  have huk_pos : ∀ k : ℕ, 0 < uk k := fun k => by
    simp only [uk]
    refine div_pos ?_ hA
    have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    linarith
  let F : ℕ → ℝ → ℂ := fun k u =>
    Set.indicator (Ici (uk k)) (fun _ => (1 : ℂ)) u * (u : ℂ) ^ (-s - 1)
  have hF_eval : ∀ k : ℕ, IntegrableOn (F k) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), F k u = ((A : ℂ) ^ s / s) * ((((k + 1 : ℕ) : ℝ) - θ : ℝ) : ℂ) ^ (-s)) ∧
      (∫ u in Ioi (0 : ℝ), ‖F k u‖ = (A ^ s.re / s.re) * (((k + 1 : ℕ) : ℝ) - θ) ^ (-s.re)) := by
    intro k
    have hk_pos := huk_pos k
    have hnum_pos : 0 < ((k + 1 : ℕ) : ℝ) - θ := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith
    have hF_ind : F k = Set.indicator (Ici (uk k)) (fun u : ℝ => (u : ℂ) ^ (-s - 1)) := by
      ext u; simp only [F]; by_cases hu : u ∈ Ici (uk k) <;> simp [hu]
    have hF_norm_ind : (fun u => ‖F k u‖) = Set.indicator (Ici (uk k)) (fun u : ℝ => u ^ (-(s.re + 1))) := by
      ext u; simp only [F]
      by_cases hu : u ∈ Ici (uk k)
      · have hu_pos : 0 < u := hk_pos.trans_le hu
        simp only [Set.indicator_of_mem hu, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
        congr 1; simp; ring
      · simp [hu]
    have hsub_Ici : Ioi (0 : ℝ) ∩ Ici (uk k) = Ici (uk k) :=
      Set.inter_eq_right.mpr fun u hu => hk_pos.trans_le hu
    have hsub_Ici' : Ici (uk k) ∩ Ioi (0 : ℝ) = Ici (uk k) := by rw [Set.inter_comm, hsub_Ici]
    have hint_cpow : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-s - 1)) (Ici (uk k)) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      have hdom : IntegrableOn (fun u : ℝ => u ^ (-(s.re + 1))) (Ioi (uk k)) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hk_pos
      refine hdom.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro u hu
        exact (continuousAt_ofReal_cpow_const_pos (hk_pos.trans hu) _).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu_pos : 0 < u := hk_pos.trans hu
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
        have hre : (-s - 1).re = -(s.re + 1) := by simp; ring
        rw [hre]
    have hint_Fk : IntegrableOn (F k) (Ioi 0) := by
      rw [hF_ind, integrableOn_indicator_iff measurableSet_Ici, hsub_Ici']
      exact hint_cpow
    have hval_Fk : ∫ u in Ioi (0 : ℝ), F k u =
        ((A : ℂ) ^ s / s) * ((((k + 1 : ℕ) : ℝ) - θ : ℝ) : ℂ) ^ (-s) := by
      rw [hF_ind, setIntegral_indicator measurableSet_Ici, hsub_Ici, integral_Ici_eq_integral_Ioi]
      have hderiv : ∀ u ∈ Ici (uk k),
          HasDerivAt (fun v : ℝ => -(v : ℂ) ^ (-s) / s) ((u : ℂ) ^ (-s - 1)) u := fun u hu => by
        have hd := ((hasDerivAt_ofReal_cpow_const_pos (hk_pos.trans_le hu) (-s)).neg).div_const s
        refine hd.congr_deriv ?_; field_simp [hs0]
      have hlim : Tendsto (fun v : ℝ => -(v : ℂ) ^ (-s) / s) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h1 : Tendsto (fun v : ℝ => v ^ (-s.re) / ‖s‖) atTop (𝓝 (0 / ‖s‖)) :=
          (tendsto_rpow_neg_atTop (by linarith : 0 < s.re)).div_const _
        rw [zero_div] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
        rw [norm_div, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hv]; simp
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
        (hint_cpow.mono_set Set.Ioi_subset_Ici_self) hlim
      rw [zero_sub, neg_div, neg_neg] at hftc
      rw [hftc]
      have hcpow_div : ((uk k : ℝ) : ℂ) ^ (-s) = (A : ℂ) ^ s * ((((k + 1 : ℕ) : ℝ) - θ : ℝ) : ℂ) ^ (-s) := by
        simp only [uk, Complex.ofReal_div]
        rw [Complex.cpow_def_of_ne_zero (div_ne_zero (ofReal_ne_zero.mpr hnum_pos.ne') (ofReal_ne_zero.mpr hA.ne')),
          Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hA.ne'),
          Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hnum_pos.ne'), ← Complex.exp_add]
        congr 1
        rw [← Complex.ofReal_div, ← Complex.ofReal_log (div_pos hnum_pos hA).le,
          Real.log_div hnum_pos.ne' hA.ne', Complex.ofReal_sub,
          Complex.ofReal_log hnum_pos.le, Complex.ofReal_log hA.le]
        ring
      rw [hcpow_div]; ring
    have hnorm_Fk : ∫ u in Ioi (0 : ℝ), ‖F k u‖ = (A ^ s.re / s.re) * (((k + 1 : ℕ) : ℝ) - θ) ^ (-s.re) := by
      rw [hF_norm_ind, setIntegral_indicator measurableSet_Ici, hsub_Ici, integral_Ici_eq_integral_Ioi,
        integral_rpow_neg_add_one_Ioi hk_pos (by linarith)]
      simp only [uk]
      rw [Real.div_rpow hnum_pos.le hA.le, Real.rpow_neg hA.le, div_inv_eq_mul]
      ring
    exact ⟨hint_Fk, hval_Fk, hnorm_Fk⟩
  have hsum_norm : Summable (fun k : ℕ => ∫ u in Ioi (0 : ℝ), ‖F k u‖) := by
    simp_rw [fun k => (hF_eval k).2.2]
    refine Summable.mul_left _ ?_
    have hp : Summable (fun k : ℕ => (k : ℝ) ^ (-s.re)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr hs
    have h0_sum : Summable (fun k : ℕ => if k = 0 then (1 - θ) ^ (-s.re) else (0 : ℝ)) :=
      summable_of_ne_finset_zero (s := {0}) fun k hk => by
        have hk0 : k ≠ 0 := by simpa using hk
        simp [hk0]
    have hdom_sum : Summable (fun k : ℕ => (k : ℝ) ^ (-s.re) + if k = 0 then (1 - θ) ^ (-s.re) else 0) :=
      hp.add h0_sum
    refine hdom_sum.of_nonneg_of_le (fun k => Real.rpow_nonneg (by
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        linarith) _) fun k => ?_
    by_cases hk0 : k = 0
    · subst hk0; simp; positivity
    · simp only [hk0, ↓reduceIte, add_zero]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      refine Real.rpow_le_rpow_of_nonpos hk_pos ?_ (by linarith)
      push_cast; linarith
  have htsum_pt : ∀ u ∈ Ioi (0 : ℝ),
      ((⌊A * u + θ⌋ : ℤ) : ℂ) * (u : ℂ) ^ (-s - 1) = ∑' k : ℕ, F k u := by
    intro u hu
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have hAu_nn : 0 ≤ A * u + θ := by nlinarith
    have hfl_eq : ((⌊A * u + θ⌋ : ℤ) : ℂ) = (⌊A * u + θ⌋₊ : ℂ) := by
      have : ⌊A * u + θ⌋ = (⌊A * u + θ⌋₊ : ℤ) := Int.floor_eq_iff.mpr
        ⟨by exact_mod_cast Nat.floor_le hAu_nn, by exact_mod_cast Nat.lt_floor_add_one (A * u + θ)⟩
      exact_mod_cast this
    have hfin : ∑' k : ℕ, F k u = ∑ k ∈ Finset.range ⌊A * u + θ⌋₊, F k u := by
      refine tsum_eq_sum fun k hk => ?_
      simp only [Finset.mem_range, not_lt] at hk
      have hgt : u < uk k := by
        simp only [uk]
        rw [lt_div_iff₀ hA]
        have h1 : A * u + θ < (⌊A * u + θ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (⌊A * u + θ⌋₊ : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hk
        linarith
      simp [F, Set.notMem_Ici.mpr hgt]
    rw [hfin, hfl_eq]
    have hsum_eq : ∑ k ∈ Finset.range ⌊A * u + θ⌋₊, F k u =
        ∑ _k ∈ Finset.range ⌊A * u + θ⌋₊, (u : ℂ) ^ (-s - 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < ⌊A * u + θ⌋₊ := Finset.mem_range.mp hk
      have hle : uk k ≤ u := by
        simp only [uk]
        rw [div_le_iff₀ hA]
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ (⌊A * u + θ⌋₊ : ℝ) := by exact_mod_cast hk_lt
        linarith [Nat.floor_le hAu_nn]
      simp [F, Set.mem_Ici.mpr hle]
    rw [hsum_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hint_lhs : IntegrableOn (fun u : ℝ => ((⌊A * u + θ⌋ : ℤ) : ℂ) * (u : ℂ) ^ (-s - 1)) (Ioi 0) := by
    let u₀ : ℝ := (1 - θ) / A
    have hu₀_pos : 0 < u₀ := div_pos (by linarith) hA
    have hunion : Ioi (0 : ℝ) = Ioc 0 u₀ ∪ Ioi u₀ := (Ioc_union_Ioi_eq_Ioi hu₀_pos.le).symm
    rw [hunion, integrableOn_union]
    constructor
    · have h0 : IntegrableOn (fun _ : ℝ => (0 : ℂ)) (Ioo 0 u₀) := integrableOn_zero
      have h1 : IntegrableOn (fun u : ℝ => ((⌊A * u + θ⌋ : ℤ) : ℂ) * (u : ℂ) ^ (-s - 1)) (Ioo 0 u₀) :=
        h0.congr_fun (fun u hu => by
          have hlt : A * u + θ < 1 := by
            have := (lt_div_iff₀ hA).mp hu.2; linarith
          have hfl0 : ⌊A * u + θ⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by nlinarith [hu.1], hlt⟩
          rw [hfl0]; simp) measurableSet_Ioo
      exact h1.congr_set_ae Ioo_ae_eq_Ioc.symm
    · have hdom : IntegrableOn (fun u : ℝ => (A + 1 / u₀) * u ^ (-s.re)) (Ioi u₀) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) hu₀_pos).const_mul (A + 1 / u₀)
      refine hdom.mono' ?_ ?_
      · have hm : Measurable (fun u : ℝ => ((⌊A * u + θ⌋ : ℤ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            ((measurable_of_countable (f := fun n : ℤ => (n : ℝ))).comp
              (Int.measurable_floor.comp ((measurable_const.mul measurable_id).add measurable_const)))
        refine hm.aestronglyMeasurable.mul ?_
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro u hu
        exact (continuousAt_ofReal_cpow_const_pos (hu₀_pos.trans hu) _).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu_pos : 0 < u := hu₀_pos.trans hu
        rw [norm_mul, Complex.norm_intCast, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
        have hre : (-s - 1).re = -(s.re + 1) := by simp; ring
        rw [hre]
        have hfl_nn : (0 : ℝ) ≤ (⌊A * u + θ⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (by nlinarith)
        have hfl_le : |(⌊A * u + θ⌋ : ℝ)| ≤ (A + 1 / u₀) * u := by
          rw [abs_of_nonneg hfl_nn]
          have h1 : (⌊A * u + θ⌋ : ℝ) ≤ A * u + θ := Int.floor_le _
          have h2 : 1 ≤ u / u₀ := (one_le_div hu₀_pos).mpr hu.le
          have h3 : u / u₀ = (1 / u₀) * u := by ring
          nlinarith
        calc |(⌊A * u + θ⌋ : ℝ)| * u ^ (-(s.re + 1))
            ≤ ((A + 1 / u₀) * u) * u ^ (-(s.re + 1)) :=
              mul_le_mul_of_nonneg_right hfl_le (Real.rpow_nonneg hu_pos.le _)
          _ = (A + 1 / u₀) * (u ^ (1 : ℝ) * u ^ (-(s.re + 1))) := by rw [Real.rpow_one]; ring
          _ = (A + 1 / u₀) * u ^ (-s.re) := by rw [← Real.rpow_add hu_pos]; congr 2; ring
  refine ⟨hint_lhs, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi htsum_pt,
    ← integral_tsum_of_summable_integral_norm (fun k => (hF_eval k).1) hsum_norm]
  simp_rw [fun k => (hF_eval k).2.1, tsum_mul_left]

/-- Exact Mellin transform of `carryVal U V θ` on `1 < s.re`. -/
lemma integral_carryVal_cpow_Ioi {U V θ : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {s : ℂ} (hs : 1 < s.re) :
    ∫ u in Ioi (0 : ℝ), (carryVal U V θ u : ℂ) * (u : ℂ) ^ (-s - 1) =
      (((U + V : ℂ) ^ s - (U : ℂ) ^ s) / s) *
        (∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) - θ : ℝ) : ℂ) ^ (-s)) -
      ((V : ℂ) ^ s / s) * riemannZeta s := by
  have h1 := integral_floor_cpow_Ioi (show 0 < U + V by linarith) hθ0 hθ1 hs
  have h2 := integral_floor_cpow_Ioi hU hθ0 hθ1 hs
  have h3 := integral_floor_cpow_Ioi hV le_rfl zero_lt_one hs
  have h12 : IntegrableOn (fun u : ℝ =>
      ((⌊(U + V) * u + θ⌋ : ℤ) : ℂ) * (u : ℂ) ^ (-s - 1) -
      ((⌊U * u + θ⌋ : ℤ) : ℂ) * (u : ℂ) ^ (-s - 1)) (Ioi 0) := h1.1.sub h2.1
  have hcongr : ∫ u in Ioi (0 : ℝ), (carryVal U V θ u : ℂ) * (u : ℂ) ^ (-s - 1) =
      (∫ u in Ioi (0 : ℝ), ((⌊(U + V) * u + θ⌋ : ℤ) : ℂ) * (u : ℂ) ^ (-s - 1)) -
      (∫ u in Ioi (0 : ℝ), ((⌊U * u + θ⌋ : ℤ) : ℂ) * (u : ℂ) ^ (-s - 1)) -
      (∫ u in Ioi (0 : ℝ), ((⌊V * u + 0⌋ : ℤ) : ℂ) * (u : ℂ) ^ (-s - 1)) := by
    rw [← integral_sub h1.1 h2.1, ← integral_sub h12 h3.1]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    unfold carryVal
    simp only [Set.mem_Ioi.mp hu, ↓reduceIte, add_zero]
    push_cast; ring
  have hzeta : ∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) - 0 : ℝ) : ℂ) ^ (-s) = riemannZeta s := by
    rw [← LSeries_one_eq_riemannZeta hs, LSeries]
    rw [(LSeriesSummable_one_iff.mpr hs).tsum_eq_zero_add]
    simp only [LSeries.term_zero, zero_add]
    refine tsum_congr fun k => ?_
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k)]
    simp only [Pi.one_apply, sub_zero, Complex.ofReal_natCast, div_eq_mul_inv, one_mul, Complex.cpow_neg]
  rw [hcongr, h1.2, h2.2, h3.2, hzeta, Complex.ofReal_add]
  ring

/-- Abstract package capturing the Mellin factorization and tail IBP properties of a carry
character component `f` attached to a primitive character `χ` (`q = 1, χ = 1` or `χ.IsPrimitive, χ ≠ 1`). -/
structure CarryFactorData {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (f : ℝ → ℂ) where
  hmeas : Measurable f
  B : ℝ
  hB_pos : 0 < B
  hbd : ∀ u, ‖f u‖ ≤ B
  u₀ : ℝ
  hu₀_pos : 0 < u₀
  hvanish : ∀ u, u < u₀ → f u = 0
  hstep : ∀ X : ℝ, 0 < X → IsStepProfile (Set.indicator (Ioo 0 X) f)
  C_ibp : ℝ
  hC_ibp_pos : 0 < C_ibp
  hibp : ∀ (X R α t : ℝ), 0 < X → X ≤ R → 0 < α → t ≠ 0 →
    ‖∫ u in Ioo X R, f u * (u : ℂ) ^ (-(⟨α, t⟩ : ℂ) - 1)‖ ≤ C_ibp * (1 + R) * X ^ (-α) / |t|
  A : ℂ → ℂ
  hA_diff : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ A s
  C_A : ℝ
  hC_A_pos : 0 < C_A
  hA_bd : ∀ s : ℂ, 0 < s.re → s.re ≤ 2 → ‖A s‖ ≤ C_A / ‖s‖
  hfactor : ∀ s : ℂ, 0 < s.re → (χ = 1 → s ≠ 1) →
    (∫ u in Ioi (0 : ℝ), f u * (u : ℂ) ^ (-s - 1)) = A s * DirichletCharacter.LFunction χ s

/-- Helper: `‖(x : ℂ) ^ s‖ ≤ max 1 (x ^ 2)` for `x > 0` and `0 < s.re ≤ 2`. -/
lemma norm_ofReal_cpow_le_strip {x : ℝ} (hx : 0 < x) {s : ℂ} (h0 : 0 < s.re) (h2 : s.re ≤ 2) :
    ‖(x : ℂ) ^ s‖ ≤ max 1 (x ^ 2) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  by_cases hx1 : 1 ≤ x
  · calc x ^ s.re ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 h2
      _ = x ^ 2 := Real.rpow_two x
      _ ≤ max 1 (x ^ 2) := le_max_right _ _
  · push Not at hx1
    exact (Real.rpow_le_one hx.le hx1.le h0.le).trans (le_max_left _ _)

/-- Helper: analytic continuation of `∫_{0}^{∞} f u * u^(-s - 1) = A s * LFunction χ s` from
`1 < s.re` to all `0 < s.re` (with `s ≠ 1` if `χ = 1`). -/
lemma analytic_continue_carry_factor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {f : ℝ → ℂ} {B u₀ : ℝ} (hB : 0 ≤ B) (hu₀ : 0 < u₀)
    (hmeas : Measurable f) (hbd : ∀ u, ‖f u‖ ≤ B) (hvanish : ∀ u, u < u₀ → f u = 0)
    {A : ℂ → ℂ} (hA_diff : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ A s)
    (hright : ∀ s : ℂ, 1 < s.re →
      (∫ u in Ioi (0 : ℝ), f u * (u : ℂ) ^ (-s - 1)) = A s * DirichletCharacter.LFunction χ s)
    {s : ℂ} (hs : 0 < s.re) (hs1 : χ = 1 → s ≠ 1) :
    (∫ u in Ioi (0 : ℝ), f u * (u : ℂ) ^ (-s - 1)) = A s * DirichletCharacter.LFunction χ s := by
  have hint_eq : ∀ z : ℂ,
      (∫ u in Ioi (0 : ℝ), f u * (u : ℂ) ^ (-z - 1)) =
      (∫ u in Ioi u₀, f u * (u : ℂ) ^ (-z - 1)) := fun z => by
    have hunion : Ioi (0 : ℝ) = Ioc 0 u₀ ∪ Ioi u₀ := (Ioc_union_Ioi_eq_Ioi hu₀.le).symm
    have hzero : ∀ u ∈ Ioo 0 u₀, f u * (u : ℂ) ^ (-z - 1) = 0 := fun u hu => by
      rw [hvanish u hu.2, zero_mul]
    have hnull : (Ioo 0 u₀ : Set ℝ) =ᵐ[volume] Ioc 0 u₀ := Ioo_ae_eq_Ioc
    have hIoc0 : IntegrableOn (fun u : ℝ => f u * (u : ℂ) ^ (-z - 1)) (Ioc 0 u₀) ∧
        (∫ u in Ioc (0 : ℝ) u₀, f u * (u : ℂ) ^ (-z - 1)) = 0 := by
      have h0 : IntegrableOn (fun _ : ℝ => (0 : ℂ)) (Ioo 0 u₀) := integrableOn_zero
      have h1 : IntegrableOn (fun u : ℝ => f u * (u : ℂ) ^ (-z - 1)) (Ioo 0 u₀) :=
        h0.congr_fun (fun u hu => (hzero u hu).symm) measurableSet_Ioo
      have h2 : IntegrableOn (fun u : ℝ => f u * (u : ℂ) ^ (-z - 1)) (Ioc 0 u₀) :=
        h1.congr_set_ae hnull.symm
      refine ⟨h2, ?_⟩
      rw [← setIntegral_congr_set hnull, setIntegral_congr_fun measurableSet_Ioo hzero, integral_zero]
    by_cases hz : 0 < z.re
    · have htail := (differentiableAt_integral_cpow_Ioi hB hu₀ hmeas (fun u _ => hbd u) hz).1
      rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc0.1 htail,
        hIoc0.2, zero_add]
    · -- Only called for `0 < z.re` below, so unused
      rw [hunion]
      by_cases htail : IntegrableOn (fun u : ℝ => f u * (u : ℂ) ^ (-z - 1)) (Ioi u₀)
      · rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc0.1 htail, hIoc0.2, zero_add]
      · have hnot : ¬ IntegrableOn (fun u : ℝ => f u * (u : ℂ) ^ (-z - 1)) (Ioc 0 u₀ ∪ Ioi u₀) :=
          fun h => htail (h.mono_set Set.subset_union_right)
        rw [integral_undef hnot, integral_undef htail]
  let lhs : ℂ → ℂ := fun z => ∫ u in Ioi u₀, f u * (u : ℂ) ^ (-z - 1)
  let rhs : ℂ → ℂ := fun z => A z * DirichletCharacter.LFunction χ z
  rw [hint_eq s]
  by_cases hχ : χ = 1
  · let U : Set ℂ := {z : ℂ | 0 < z.re} \ {1}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
    have hU_pre : IsPreconnected U := by
      have hpc : IsPathConnected U := by
        refine ⟨(2 : ℂ), ⟨by norm_num, by intro h; have := congrArg Complex.re h; norm_num at this⟩, ?_⟩
        intro y hy
        have hy_re : 0 < y.re := hy.1
        by_cases hym : y.im = 0
        · have hseg1 : JoinedIn U (2 : ℂ) (⟨2, 1⟩ : ℂ) :=
            (convex_segment (2 : ℂ) ⟨2, 1⟩).isPathConnected
              ⟨2, left_mem_segment _ _ _⟩ |>.joinedIn _ (left_mem_segment _ _ _) _ (right_mem_segment _ _ _)
              |>.mono fun w hw => by
                rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
                refine ⟨by simp; linarith, fun h => ?_⟩
                have := congrArg Complex.re h; simp at this; linarith
          have hseg2 : JoinedIn U (⟨2, 1⟩ : ℂ) (⟨y.re, 1⟩ : ℂ) :=
            (convex_segment (⟨2, 1⟩ : ℂ) ⟨y.re, 1⟩).isPathConnected
              ⟨⟨2, 1⟩, left_mem_segment _ _ _⟩ |>.joinedIn _ (left_mem_segment _ _ _) _ (right_mem_segment _ _ _)
              |>.mono fun w hw => by
                rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
                refine ⟨by simp; rcases ha.eq_or_lt with rfl | ha' <;> nlinarith [hy_re], fun h => ?_⟩
                have := congrArg Complex.im h; simp at this; linarith
          have hseg3 : JoinedIn U (⟨y.re, 1⟩ : ℂ) y :=
            (convex_segment (⟨y.re, 1⟩ : ℂ) y).isPathConnected
              ⟨⟨y.re, 1⟩, left_mem_segment _ _ _⟩ |>.joinedIn _ (left_mem_segment _ _ _) _ (right_mem_segment _ _ _)
              |>.mono fun w hw => by
                rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
                refine ⟨by simp; nlinarith [hy_re], fun h => ?_⟩
                have hre := congrArg Complex.re h
                have him := congrArg Complex.im h
                simp [hym] at hre him
                have ha0 : a = 0 := by linarith
                have hb1 : b = 1 := by linarith
                subst ha0; subst hb1
                have hy1 : y = 1 := by
                  apply Complex.ext
                  · simp; linarith
                  · simp [hym]
                exact hy.2 hy1
          exact (hseg1.trans hseg2).trans hseg3
        · have hseg1 : JoinedIn U (2 : ℂ) (⟨2, y.im⟩ : ℂ) :=
            (convex_segment (2 : ℂ) ⟨2, y.im⟩).isPathConnected
              ⟨2, left_mem_segment _ _ _⟩ |>.joinedIn _ (left_mem_segment _ _ _) _ (right_mem_segment _ _ _)
              |>.mono fun w hw => by
                rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
                refine ⟨by simp; linarith, fun h => ?_⟩
                have := congrArg Complex.re h; simp at this; linarith
          have hseg2 : JoinedIn U (⟨2, y.im⟩ : ℂ) y :=
            (convex_segment (⟨2, y.im⟩ : ℂ) y).isPathConnected
              ⟨⟨2, y.im⟩, left_mem_segment _ _ _⟩ |>.joinedIn _ (left_mem_segment _ _ _) _ (right_mem_segment _ _ _)
              |>.mono fun w hw => by
                rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
                refine ⟨by simp; rcases ha.eq_or_lt with rfl | ha' <;> nlinarith [hy_re], fun h => ?_⟩
                have := congrArg Complex.im h; simp at this
                exact hym (by nlinarith)
          exact hseg1.trans hseg2
      exact hpc.isConnected.isPreconnected
    have hdiff_lhs : DifferentiableOn ℂ lhs U := fun z hz =>
      (differentiableAt_integral_cpow_Ioi hB hu₀ hmeas (fun u _ => hbd u) hz.1).2.differentiableWithinAt
    have hdiff_rhs : DifferentiableOn ℂ rhs U := fun z hz =>
      ((hA_diff z hz.1).mul (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz.2))).differentiableWithinAt
    refine (hdiff_lhs.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
      (hdiff_rhs.analyticOnNhd hU_open) hU_pre
      (show (2 : ℂ) ∈ U from ⟨by norm_num, by intro h; have := congrArg Complex.re h; norm_num at this⟩)
      ?_ ⟨hs, hs1 hχ⟩
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    dsimp only [lhs, rhs]; rw [← hint_eq z]; exact hright z hz
  · let U : Set ℂ := {z : ℂ | 0 < z.re}
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hdiff_lhs : DifferentiableOn ℂ lhs U := fun z hz =>
      (differentiableAt_integral_cpow_Ioi hB hu₀ hmeas (fun u _ => hbd u) hz).2.differentiableWithinAt
    have hdiff_rhs : DifferentiableOn ℂ rhs U := fun z hz =>
      ((hA_diff z hz).mul (DirichletCharacter.differentiable_LFunction hχ z)).differentiableWithinAt
    refine (hdiff_lhs.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
      (hdiff_rhs.analyticOnNhd hU_open) (convex_halfSpace_re_gt 0).isPreconnected
      (show (2 : ℂ) ∈ U by simp [U]) ?_ hs
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    dsimp only [lhs, rhs]; rw [← hint_eq z]; exact hright z hz

/-- `CarryFactorData` for the scalar unshifted carry `scalarCarryVal U V` (`q = 1, χ = 1`). -/
def scalarCarry_factorData {U V : ℝ} (hU : 0 < U) (hV : 0 < V) :
    CarryFactorData (1 : DirichletCharacter ℂ 1) (fun u => (scalarCarryVal U V u : ℂ)) where
  hmeas := Complex.continuous_ofReal.measurable.comp (measurable_carryVal U V 0)
  B := 1
  hB_pos := zero_lt_one
  hbd := fun u => norm_carryVal_le_one U V 0 u
  u₀ := 1 / (U + V)
  hu₀_pos := by positivity
  hvanish := fun u hu => by
    simp only [scalarCarryVal]
    rw [carryVal_eq_zero_of_lt hU hV le_rfl zero_lt_one (by simpa [sub_zero] using hu), ofReal_zero]
  hstep := fun X hX => by
    have heq : Set.indicator (Ioo 0 X) (fun u => (scalarCarryVal U V u : ℂ)) =
        fun u => (truncReal X (carryVal U V 0) u : ℂ) := by
      ext u; unfold truncReal scalarCarryVal; by_cases hu : u ∈ Ioo 0 X <;> simp [hu]
    rw [heq]
    exact (isRealStepProfile_truncReal_carryVal hU hV le_rfl zero_lt_one hX).toComplex
  C_ibp := 8 + 4 * (U + V)
  hC_ibp_pos := by positivity
  hibp := fun X R α t hX hXR hα ht =>
    norm_integral_Ioo_carryVal_cpow_le hU hV le_rfl zero_lt_one hX hXR hα ht
  A := fun s => (((U + V : ℝ) : ℂ) ^ s - (U : ℂ) ^ s - (V : ℂ) ^ s) / s
  hA_diff := fun s hs => by
    have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
    have hUV : ((U + V : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (show U + V ≠ 0 by linarith)
    have hU0 : (U : ℂ) ≠ 0 := ofReal_ne_zero.mpr hU.ne'
    have hV0 : (V : ℂ) ≠ 0 := ofReal_ne_zero.mpr hV.ne'
    exact (((differentiableAt_id.const_cpow (Or.inl hUV)).sub
      (differentiableAt_id.const_cpow (Or.inl hU0))).sub
      (differentiableAt_id.const_cpow (Or.inl hV0))).div differentiableAt_id hs0
  C_A := max 1 ((U + V) ^ 2) + max 1 (U ^ 2) + max 1 (V ^ 2)
  hC_A_pos := by positivity
  hA_bd := fun s h0 h2 => by
    rw [norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg s)
    have h1 := norm_ofReal_cpow_le_strip (show 0 < U + V by linarith) h0 h2
    have h2' := norm_ofReal_cpow_le_strip hU h0 h2
    have h3 := norm_ofReal_cpow_le_strip hV h0 h2
    linarith [norm_sub_le (((U + V : ℝ) : ℂ) ^ s - (U : ℂ) ^ s) ((V : ℂ) ^ s),
      norm_sub_le (((U + V : ℝ) : ℂ) ^ s) ((U : ℂ) ^ s)]
  hfactor := fun s hs hs1 => by
    refine analytic_continue_carry_factor (1 : DirichletCharacter ℂ 1) zero_le_one
      (show 0 < 1 / (U + V) by positivity)
      (Complex.continuous_ofReal.measurable.comp (measurable_carryVal U V 0))
      (fun u => norm_carryVal_le_one U V 0 u)
      (fun u hu => by
        change (carryVal U V 0 u : ℂ) = 0
        rw [carryVal_eq_zero_of_lt hU hV le_rfl zero_lt_one (by simpa [sub_zero] using hu), ofReal_zero])
      (A := fun w => (((U + V : ℝ) : ℂ) ^ w - (U : ℂ) ^ w - (V : ℂ) ^ w) / w)
      (fun z hz => by
        have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl 0 hz
        exact (((differentiableAt_id.const_cpow (Or.inl (ofReal_ne_zero.mpr (show U + V ≠ 0 by linarith)))).sub
          (differentiableAt_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hU.ne')))).sub
          (differentiableAt_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hV.ne')))).div differentiableAt_id hz0)
      (fun z hz => by
        change ∫ u in Ioi (0 : ℝ), (carryVal U V 0 u : ℂ) * (u : ℂ) ^ (-z - 1) = _
        rw [integral_carryVal_cpow_Ioi hU hV le_rfl zero_lt_one hz,
          DirichletCharacter.LFunction_modOne_eq]
        have hzeta : ∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) - 0 : ℝ) : ℂ) ^ (-z) = riemannZeta z := by
          rw [← LSeries_one_eq_riemannZeta hz, LSeries, (LSeriesSummable_one_iff.mpr hz).tsum_eq_zero_add]
          simp only [LSeries.term_zero, zero_add]
          refine tsum_congr fun k => ?_
          rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k)]
          simp only [Pi.one_apply, sub_zero, Complex.ofReal_natCast, div_eq_mul_inv, one_mul, Complex.cpow_neg]
        rw [hzeta, Complex.ofReal_add]; ring)
      hs hs1

/-- Fiber-averaging formula for `charCoeff F χ` of any slot profile factoring through `F.ρ`. -/
lemma charCoeff_factor_eq (F : CyclotomicFieldData) (χ : DirichletCharacter ℂ F.M)
    (φ : (ZMod F.M)ˣ → ℝ → ℂ) (u : ℝ) :
    charCoeff F χ (fun g v => φ (F.ρ g) v) u =
      (((F.M - 1 : ℕ) : ℂ))⁻¹ * ∑ h : (ZMod F.M)ˣ, χ h * φ h u := by
  unfold charCoeff
  have he_ne : (Fintype.card F.G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr F.card_G_pos.ne'
  have hM1_ne : ((F.M - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := F.M_ge_three; omega)
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod F.M)ˣ))
    (g := fun g : F.G => F.ρ g) (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ h : (ZMod F.M)ˣ,
      ∑ g ∈ Finset.univ.filter (fun g : F.G => F.ρ g = h), χ (F.ρ g) * φ (F.ρ g) u =
        ((Finset.univ.filter fun g : F.G => F.ρ g = h).card : ℂ) * (χ h * φ h u) := fun h => by
    rw [Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.mp hg).2],
      Finset.sum_const, nsmul_eq_mul]
  simp_rw [hfib]
  have hcard : ∀ h : (ZMod F.M)ˣ,
      ((Finset.univ.filter fun g : F.G => F.ρ g = h).card : ℂ) =
        (Fintype.card F.G : ℂ) * (((F.M - 1 : ℕ) : ℂ))⁻¹ := fun h => by
    rw [← F.card_fiber h]; field_simp [hM1_ne]
  simp_rw [hcard, mul_assoc, ← Finset.mul_sum]
  push_cast
  field_simp [he_ne, hM1_ne]

/-- Exact Hurwitz-to-Dirichlet `L`-series identity for shifted carries when `M ∤ c` (`1 < s.re`):
`∑_{h ∈ (ℤ/Mℤ)ˣ} χ(h) ∑'_{k ≥ 0} (k + 1 - θ_h)^(-s) = M^s * χ((-c)⁻¹) * LSeries χ s`. -/
lemma sum_char_hurwitz_eq_LSeries {M : ℕ} (hM : M.Prime) (χ : DirichletCharacter ℂ M)
    {c : ℤ} (hc : (c : ZMod M) ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    letI : Fact M.Prime := ⟨hM⟩
    ∑ h : (ZMod M)ˣ, χ h * ∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) - carryShift M c h : ℝ) : ℂ) ^ (-s) =
      (M : ℂ) ^ s * χ (((-c : ZMod M))⁻¹) * LSeries (fun n : ℕ => χ n) s := by
  have : Fact M.Prime := ⟨hM⟩
  have : NeZero M := ⟨hM.ne_zero⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM.pos
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne_zero
  let uc : (ZMod M)ˣ := Units.mk0 (-c : ZMod M) (neg_ne_zero.mpr hc)
  have huc_inv : ((uc⁻¹ : (ZMod M)ˣ) : ZMod M) = (-c : ZMod M)⁻¹ := by
    have hmul : (uc : ZMod M) * ((uc⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hmul2 : (uc : ZMod M) * ((-c : ZMod M)⁻¹) = 1 :=
      mul_inv_cancel₀ (neg_ne_zero.mpr hc)
    exact mul_left_cancel₀ (neg_ne_zero.mpr hc) (hmul.trans hmul2.symm)
  -- For each `h : (ZMod M)ˣ`, relate the `k`-sum to terms `m = (k+1)*M - r_h` of `LSeries`
  have hterm_eq : ∀ (h : (ZMod M)ˣ) (k : ℕ),
      χ h * ((((k + 1 : ℕ) : ℝ) - carryShift M c h : ℝ) : ℂ) ^ (-s) =
        (M : ℂ) ^ s * χ (uc⁻¹ : (ZMod M)ˣ) *
          LSeries.term (fun n : ℕ => χ n) s ((k + 1) * M - ((c : ZMod M) * (h : ZMod M)).val) := by
    intro h k
    set r : ℕ := ((c : ZMod M) * (h : ZMod M)).val
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 => by
      have h0 : (c : ZMod M) * (h : ZMod M) = 0 := (ZMod.val_eq_zero _).mp hr0
      exact hc ((mul_eq_zero.mp h0).resolve_right h.isUnit.ne_zero)
    have hr_lt : r < M := ZMod.val_lt _
    set m : ℕ := (k + 1) * M - r
    have hm_pos : 0 < m := by
      have h1 : M ≤ (k + 1) * M := Nat.le_mul_of_pos_left M (Nat.succ_pos k)
      omega
    have hm_ne : m ≠ 0 := hm_pos.ne'
    have hcast_m : (m : ℝ) = ((k + 1 : ℕ) : ℝ) * (M : ℝ) - (r : ℝ) := by
      have hle : r ≤ (k + 1) * M := le_trans hr_lt.le (Nat.le_mul_of_pos_left M (Nat.succ_pos k))
      rw [Nat.cast_sub hle]; push_cast; ring
    have hdiv_eq : (((k + 1 : ℕ) : ℝ) - carryShift M c h) = (m : ℝ) / (M : ℝ) := by
      unfold carryShift; rw [hcast_m]; dsimp only [r]; field_simp [hM_pos.ne']
    have hcpow : ((((k + 1 : ℕ) : ℝ) - carryShift M c h : ℝ) : ℂ) ^ (-s) =
        (M : ℂ) ^ s * ((m : ℂ) ^ s)⁻¹ := by
      rw [hdiv_eq, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
      have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      rw [Complex.cpow_def_of_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hm_ne) hM_ne),
        Complex.cpow_def_of_ne_zero hM_ne, ← Complex.cpow_neg,
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hm_ne), ← Complex.exp_add]
      congr 1
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        ← Complex.ofReal_log (div_pos hmR_pos hM_pos).le,
        Real.log_div hmR_pos.ne' hM_pos.ne', Complex.ofReal_sub,
        Complex.ofReal_log hmR_pos.le, Complex.ofReal_log hM_pos.le]
      ring
    have hm_mod : (m : ZMod M) = (uc : ZMod M) * (h : ZMod M) := by
      have hle : r ≤ (k + 1) * M := le_trans hr_lt.le (Nat.le_mul_of_pos_left M (Nat.succ_pos k))
      have hadd : m + r = (k + 1) * M := Nat.sub_add_cancel hle
      have hcast : (m : ZMod M) + (r : ZMod M) = 0 := by
        rw [← Nat.cast_add, hadd, Nat.cast_mul, ZMod.natCast_self, mul_zero]
      have hr_zmod : (r : ZMod M) = (c : ZMod M) * (h : ZMod M) := ZMod.natCast_zmod_val _
      rw [hr_zmod] at hcast
      have : (m : ZMod M) = -((c : ZMod M) * (h : ZMod M)) := eq_neg_of_add_eq_zero_left hcast
      rw [this]; simp only [uc, Units.val_mk0]; ring
    have hχ_eq : χ h = χ (uc⁻¹ : (ZMod M)ˣ) * χ (m : ZMod M) := by
      rw [hm_mod, map_mul, ← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        map_one, one_mul]
    rw [LSeries.term_of_ne_zero hm_ne, div_eq_mul_inv, hcpow, hχ_eq]
    ring
  -- Summability of the full `LSeries` and of each `(h, k)` fiber
  have hsum_L : Summable (LSeries.term (fun n : ℕ => χ n) s) :=
    (DirichletCharacter.LSeriesSummable_iff hM.ne_zero χ).mpr hs
  -- Bijection `φ : (ZMod M)ˣ × ℕ → ℕ` sending `(h, k) ↦ (k + 1) * M - r_h`, landing on all `m` with `¬ M ∣ m`
  let φ : (ZMod M)ˣ × ℕ → ℕ := fun p => (p.2 + 1) * M - ((c : ZMod M) * (p.1 : ZMod M)).val
  have hφ_inj : Function.Injective φ := by
    rintro ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ heq
    set r₁ := ((c : ZMod M) * (h₁ : ZMod M)).val
    set r₂ := ((c : ZMod M) * (h₂ : ZMod M)).val
    have hr₁_pos : 0 < r₁ := Nat.pos_of_ne_zero fun h0 =>
      hc ((mul_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)).resolve_right h₁.isUnit.ne_zero)
    have hr₂_pos : 0 < r₂ := Nat.pos_of_ne_zero fun h0 =>
      hc ((mul_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)).resolve_right h₂.isUnit.ne_zero)
    have hr₁_lt : r₁ < M := ZMod.val_lt _
    have hr₂_lt : r₂ < M := ZMod.val_lt _
    have hmod_eq : (φ (h₁, k₁) : ZMod M) = (φ (h₂, k₂) : ZMod M) := by rw [heq]
    have hφ_mod : ∀ (h : (ZMod M)ˣ) (k : ℕ), (φ (h, k) : ZMod M) = -((c : ZMod M) * (h : ZMod M)) := fun h k => by
      have hr_lt : ((c : ZMod M) * (h : ZMod M)).val < M := ZMod.val_lt _
      have hle : ((c : ZMod M) * (h : ZMod M)).val ≤ (k + 1) * M :=
        le_trans hr_lt.le (Nat.le_mul_of_pos_left M (Nat.succ_pos k))
      have hadd : φ (h, k) + ((c : ZMod M) * (h : ZMod M)).val = (k + 1) * M := Nat.sub_add_cancel hle
      have hcast : (φ (h, k) : ZMod M) + (((c : ZMod M) * (h : ZMod M)).val : ZMod M) = 0 := by
        rw [← Nat.cast_add, hadd, Nat.cast_mul, ZMod.natCast_self, mul_zero]
      rw [ZMod.natCast_zmod_val] at hcast
      exact eq_neg_of_add_eq_zero_left hcast
    rw [hφ_mod, hφ_mod] at hmod_eq
    have hch : (c : ZMod M) * (h₁ : ZMod M) = (c : ZMod M) * (h₂ : ZMod M) := neg_inj.mp hmod_eq
    have hh : h₁ = h₂ := Units.ext (mul_left_cancel₀ hc hch)
    subst hh
    have hle1 : r₁ ≤ (k₁ + 1) * M := le_trans hr₁_lt.le (Nat.le_mul_of_pos_left M (Nat.succ_pos k₁))
    have hle2 : r₁ ≤ (k₂ + 1) * M := le_trans hr₁_lt.le (Nat.le_mul_of_pos_left M (Nat.succ_pos k₂))
    have hmul_eq : (k₁ + 1) * M = (k₂ + 1) * M := by
      have : (k₁ + 1) * M - r₁ = (k₂ + 1) * M - r₁ := heq
      omega
    have hk : k₁ = k₂ := by
      have := Nat.eq_of_mul_eq_mul_right hM.pos hmul_eq
      omega
    exact Prod.ext rfl hk
  have hφ_range : ∀ m : ℕ, LSeries.term (fun n : ℕ => χ n) s m ≠ 0 → m ∈ Set.range φ := by
    intro m hm
    have hm_ne : m ≠ 0 := fun h0 => hm (by simp [h0])
    have hm_zmod : (m : ZMod M) ≠ 0 := fun h0 => by
      apply hm
      rw [LSeries.term_of_ne_zero hm_ne, MulChar.map_nonunit χ (by rw [h0]; exact not_isUnit_zero), zero_div]
    let v : (ZMod M)ˣ := Units.mk0 (m : ZMod M) hm_zmod
    let h : (ZMod M)ˣ := uc⁻¹ * v
    refine ⟨(h, m / M), ?_⟩
    dsimp only [φ]
    have hch : (c : ZMod M) * (h : ZMod M) = -(m : ZMod M) := by
      have : (c : ZMod M) = -(uc : ZMod M) := by simp [uc]
      rw [this, Units.val_mul, neg_mul, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      simp [v]
    have hm_mod_pos : 0 < m % M := Nat.pos_of_ne_zero fun h0 =>
      hm_zmod ((ZMod.natCast_eq_zero_iff m M).mpr (Nat.dvd_of_mod_eq_zero h0))
    have hm_mod_lt : m % M < M := Nat.mod_lt m hM.pos
    have hval_neg : (-(m : ZMod M)).val = M - m % M := by
      have h1 : (-(m : ZMod M)).val = ((M - m % M : ℕ) : ZMod M).val := by
        congr 1
        rw [Nat.cast_sub hm_mod_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
      rw [h1, ZMod.val_natCast_of_lt (by omega)]
    rw [hch, hval_neg]
    have hdiv := Nat.div_add_mod m M
    have hmul : (m / M + 1) * M = M * (m / M) + M := by ring
    omega
  have hsum_prod : Summable (fun p : (ZMod M)ˣ × ℕ => LSeries.term (fun n : ℕ => χ n) s (φ p)) :=
    hsum_L.comp_injective hφ_inj
  have htsum_eq : ∑' p : (ZMod M)ˣ × ℕ, LSeries.term (fun n : ℕ => χ n) s (φ p) =
      LSeries (fun n : ℕ => χ n) s := by
    rw [LSeries]
    exact Function.Injective.tsum_eq hφ_inj hφ_range
  have hsplit : ∑' p : (ZMod M)ˣ × ℕ, LSeries.term (fun n : ℕ => χ n) s (φ p) =
      ∑ h : (ZMod M)ˣ, ∑' k : ℕ, LSeries.term (fun n : ℕ => χ n) s (φ (h, k)) := by
    rw [hsum_prod.tsum_prod, tsum_fintype]
  calc ∑ h : (ZMod M)ˣ, χ h * ∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) - carryShift M c h : ℝ) : ℂ) ^ (-s)
      = ∑ h : (ZMod M)ˣ, ∑' k : ℕ,
          χ h * ((((k + 1 : ℕ) : ℝ) - carryShift M c h : ℝ) : ℂ) ^ (-s) := by
        refine Finset.sum_congr rfl fun h _ => (tsum_mul_left).symm
    _ = ∑ h : (ZMod M)ˣ, ∑' k : ℕ,
          (M : ℂ) ^ s * χ (uc⁻¹ : (ZMod M)ˣ) * LSeries.term (fun n : ℕ => χ n) s (φ (h, k)) := by
        refine Finset.sum_congr rfl fun h _ => tsum_congr fun k => hterm_eq h k
    _ = (M : ℂ) ^ s * χ (uc⁻¹ : (ZMod M)ˣ) *
          ∑ h : (ZMod M)ˣ, ∑' k : ℕ, LSeries.term (fun n : ℕ => χ n) s (φ (h, k)) := by
        simp_rw [tsum_mul_left, ← Finset.mul_sum]
    _ = (M : ℂ) ^ s * χ (((-c : ZMod M))⁻¹) * LSeries (fun n : ℕ => χ n) s := by
        rw [← hsplit, htsum_eq, huc_inv]

/-- `CarryFactorData` for the trivial-character component `χ = 1` of a slot carry profile
`carryProfile F U V c` (`q = 1, χ* = 1`). -/
def carryProfile_charOne_factorData (F : CyclotomicFieldData)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (c : ℤ) :
    CarryFactorData (1 : DirichletCharacter ℂ 1)
      (charCoeff F 1 (fun g u => (carryProfile F U V c g u : ℂ))) := by
  have hM3 : 3 ≤ F.M := F.M_ge_three
  have hM1_le : 1 ≤ F.M := by omega
  haveI : NeZero F.M := ⟨by omega⟩
  haveI : Fact F.M.Prime := ⟨F.M_prime⟩
  have hM_pos : (0 : ℝ) < (F.M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1_pos : (0 : ℝ) < ((F.M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1_ne : ((F.M - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard_u : Fintype.card (ZMod F.M)ˣ = F.M - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime F.M_prime]
  have hf_eq : ∀ u : ℝ, charCoeff F 1 (fun g v => (carryProfile F U V c g v : ℂ)) u =
      (((F.M - 1 : ℕ) : ℂ))⁻¹ * ∑ h : (ZMod F.M)ˣ, (carryVal U V (carryShift F.M c h) u : ℂ) := fun u => by
    unfold carryProfile
    have h := charCoeff_factor_eq F 1 (fun h v => (carryVal U V (carryShift F.M c h) v : ℂ)) u
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun h _ => by rw [MulChar.one_apply h.isUnit, one_mul]
  let A_fn : ℂ → ℂ :=
    if (c : ZMod F.M) = 0 then
      fun s => (((U + V : ℝ) : ℂ) ^ s - (U : ℂ) ^ s - (V : ℂ) ^ s) / s
    else
      fun s => ((((U + V : ℝ) : ℂ) ^ s - (U : ℂ) ^ s) *
        (((F.M : ℂ) ^ s - 1) / ((F.M - 1 : ℕ) : ℂ)) - (V : ℂ) ^ s) / s
  have hmeas_f : Measurable (charCoeff F 1 (fun g u => (carryProfile F U V c g u : ℂ))) := by
    have : charCoeff F 1 (fun g u => (carryProfile F U V c g u : ℂ)) =
        fun u => (((F.M - 1 : ℕ) : ℂ))⁻¹ * ∑ h : (ZMod F.M)ˣ, (carryVal U V (carryShift F.M c h) u : ℂ) :=
      funext hf_eq
    rw [this]
    exact measurable_const.mul (Finset.measurable_sum _ fun h _ =>
      Complex.continuous_ofReal.measurable.comp (measurable_carryVal U V (carryShift F.M c h)))
  have hbd_f : ∀ u, ‖charCoeff F 1 (fun g v => (carryProfile F U V c g v : ℂ)) u‖ ≤ 1 := fun u => by
    rw [hf_eq u, norm_mul, norm_inv, Complex.norm_natCast]
    calc (((F.M - 1 : ℕ) : ℝ))⁻¹ * ‖∑ h : (ZMod F.M)ˣ, (carryVal U V (carryShift F.M c h) u : ℂ)‖
        ≤ (((F.M - 1 : ℕ) : ℝ))⁻¹ * ∑ h : (ZMod F.M)ˣ, ‖(carryVal U V (carryShift F.M c h) u : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (((F.M - 1 : ℕ) : ℝ))⁻¹ * ∑ _h : (ZMod F.M)ˣ, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => norm_carryVal_le_one _ _ _ _) (by positivity)
      _ = (((F.M - 1 : ℕ) : ℝ))⁻¹ * ((F.M - 1 : ℕ) : ℝ) := by simp [hcard_u]
      _ = 1 := inv_mul_cancel₀ hM1_pos.ne'
  have hvan_f : ∀ u, u < 1 / ((F.M : ℝ) * (U + V)) →
      charCoeff F 1 (fun g v => (carryProfile F U V c g v : ℂ)) u = 0 := fun u hu => by
    rw [hf_eq u]
    have hzero : ∀ h : (ZMod F.M)ˣ, carryVal U V (carryShift F.M c h) u = 0 := fun h => by
      refine carryVal_eq_zero_of_lt hU hV (carryShift_nonneg c h)
        (carryShift_lt_one hM1_le c h) ?_
      have h1 : 1 / (F.M : ℝ) ≤ 1 - carryShift F.M c h := by
        have hle := carryShift_le hM1_le c h
        have hsub : ((F.M - 1 : ℕ) : ℝ) = (F.M : ℝ) - 1 := by
          rw [Nat.cast_sub hM1_le, Nat.cast_one]
        rw [hsub] at hle
        have : 1 - ((F.M : ℝ) - 1) / (F.M : ℝ) = 1 / (F.M : ℝ) := by field_simp [hM_pos.ne']; ring
        linarith
      calc u < 1 / ((F.M : ℝ) * (U + V)) := hu
        _ = (1 / (F.M : ℝ)) / (U + V) := by rw [div_div]
        _ ≤ (1 - carryShift F.M c h) / (U + V) := div_le_div_of_nonneg_right h1 (by linarith)
    simp_rw [hzero, ofReal_zero, Finset.sum_const_zero, mul_zero]
  have hA_diff_fn : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ A_fn s := fun s hs => by
    have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
    have hUV : ((U + V : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    have hU0 : (U : ℂ) ≠ 0 := ofReal_ne_zero.mpr hU.ne'
    have hV0 : (V : ℂ) ≠ 0 := ofReal_ne_zero.mpr hV.ne'
    have hM0 : (F.M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [A_fn]
    split_ifs
    · exact (((differentiableAt_id.const_cpow (Or.inl hUV)).sub
        (differentiableAt_id.const_cpow (Or.inl hU0))).sub
        (differentiableAt_id.const_cpow (Or.inl hV0))).div differentiableAt_id hs0
    · exact ((((differentiableAt_id.const_cpow (Or.inl hUV)).sub
        (differentiableAt_id.const_cpow (Or.inl hU0))).mul
        (((differentiableAt_id.const_cpow (Or.inl hM0)).sub (differentiableAt_const 1)).div_const _)).sub
        (differentiableAt_id.const_cpow (Or.inl hV0))).div differentiableAt_id hs0
  refine
    { hmeas := hmeas_f
      B := 1
      hB_pos := zero_lt_one
      hbd := hbd_f
      u₀ := 1 / ((F.M : ℝ) * (U + V))
      hu₀_pos := by positivity
      hvanish := hvan_f
      hstep := fun X hX => by
        have heq : Set.indicator (Ioo 0 X) (charCoeff F 1 (fun g v => (carryProfile F U V c g v : ℂ))) =
            fun u => (((F.M - 1 : ℕ) : ℂ))⁻¹ *
              ∑ h : (ZMod F.M)ˣ, (truncReal X (carryVal U V (carryShift F.M c h)) u : ℂ) := by
          ext u
          by_cases hu : u ∈ Ioo 0 X
          · simp [Set.indicator_of_mem hu, hf_eq u, truncReal]
          · simp [Set.indicator_of_notMem hu, truncReal]
        rw [heq]
        exact (IsStepProfile.finset_sum Finset.univ fun h _ =>
          (isRealStepProfile_truncReal_carryVal hU hV (carryShift_nonneg c h)
            (carryShift_lt_one hM1_le c h) hX).toComplex).smul _
      C_ibp := 8 + 4 * (U + V)
      hC_ibp_pos := by positivity
      hibp := fun X R α t hX hXR hα ht => by
        have hcongr : ∫ u in Ioo X R,
            charCoeff F 1 (fun g v => (carryProfile F U V c g v : ℂ)) u * (u : ℂ) ^ (-(⟨α, t⟩ : ℂ) - 1) =
            (((F.M - 1 : ℕ) : ℂ))⁻¹ * ∑ h : (ZMod F.M)ˣ,
              ∫ u in Ioo X R, (carryVal U V (carryShift F.M c h) u : ℂ) * (u : ℂ) ^ (-(⟨α, t⟩ : ℂ) - 1) := by
          rw [← integral_finsetSum, ← integral_const_mul]
          · refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
            rw [hf_eq u, mul_assoc, Finset.sum_mul]
          · intro h _
            have hdom : IntegrableOn (fun _ : ℝ => X ^ (-(α + 1))) (Ioo X R) :=
              integrableOn_const (hs := (measure_Ioo_lt_top (μ := volume)).ne)
            refine hdom.mono' ?_ ?_
            · refine (Complex.continuous_ofReal.measurable.comp (measurable_carryVal U V _)).aestronglyMeasurable.mul ?_
              refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
              intro u hu
              exact (continuousAt_ofReal_cpow_const_pos (hX.trans hu.1) _).continuousWithinAt
            · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
              have hu_pos : 0 < u := hX.trans hu.1
              rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
              have hre : (-(⟨α, t⟩ : ℂ) - 1).re = -(α + 1) := by simp; ring
              rw [hre]
              calc _ ≤ 1 * u ^ (-(α + 1)) :=
                    mul_le_mul_of_nonneg_right (norm_carryVal_le_one _ _ _ _) (Real.rpow_nonneg hu_pos.le _)
                _ = u ^ (-(α + 1)) := one_mul _
                _ ≤ X ^ (-(α + 1)) := Real.rpow_le_rpow_of_nonpos hX hu.1.le (by linarith)
        rw [hcongr, norm_mul, norm_inv, Complex.norm_natCast]
        calc (((F.M - 1 : ℕ) : ℝ))⁻¹ * ‖∑ h : (ZMod F.M)ˣ,
                ∫ u in Ioo X R, (carryVal U V (carryShift F.M c h) u : ℂ) * (u : ℂ) ^ (-(⟨α, t⟩ : ℂ) - 1)‖
            ≤ (((F.M - 1 : ℕ) : ℝ))⁻¹ * ∑ h : (ZMod F.M)ˣ,
                ‖∫ u in Ioo X R, (carryVal U V (carryShift F.M c h) u : ℂ) * (u : ℂ) ^ (-(⟨α, t⟩ : ℂ) - 1)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ (((F.M - 1 : ℕ) : ℝ))⁻¹ * ∑ _h : (ZMod F.M)ˣ,
                ((8 + 4 * (U + V)) * (1 + R) * X ^ (-α) / |t|) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ =>
                norm_integral_Ioo_carryVal_cpow_le hU hV (carryShift_nonneg c h)
                  (carryShift_lt_one hM1_le c h) hX hXR hα ht) (by positivity)
          _ = (8 + 4 * (U + V)) * (1 + R) * X ^ (-α) / |t| := by
              rw [Finset.sum_const, Finset.card_univ, hcard_u, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hM1_pos.ne', one_mul]
      A := A_fn
      hA_diff := hA_diff_fn
      C_A := (max 1 ((U + V) ^ 2) + max 1 (U ^ 2)) * (max 1 ((F.M : ℝ) ^ 2) + 1) + max 1 (V ^ 2)
      hC_A_pos := by positivity
      hA_bd := fun s h0 h2 => by
        dsimp only [A_fn]
        have h1 := norm_ofReal_cpow_le_strip (show 0 < U + V by linarith) h0 h2
        have h2' := norm_ofReal_cpow_le_strip hU h0 h2
        have h3 := norm_ofReal_cpow_le_strip hV h0 h2
        have hM_bd : ‖(F.M : ℂ) ^ s‖ ≤ max 1 ((F.M : ℝ) ^ 2) := by
          simpa using norm_ofReal_cpow_le_strip hM_pos h0 h2
        split_ifs
        · rw [norm_div]
          refine div_le_div_of_nonneg_right ?_ (norm_nonneg s)
          have hge1 : (1 : ℝ) ≤ max 1 ((F.M : ℝ) ^ 2) + 1 := by linarith [le_max_left (1 : ℝ) ((F.M : ℝ) ^ 2)]
          have hnn : 0 ≤ max 1 ((U + V) ^ 2) + max 1 (U ^ 2) := by positivity
          have htri : ‖((U + V : ℝ) : ℂ) ^ s - (U : ℂ) ^ s - (V : ℂ) ^ s‖ ≤
              (max 1 ((U + V) ^ 2) + max 1 (U ^ 2)) + max 1 (V ^ 2) := by
            linarith [norm_sub_le (((U + V : ℝ) : ℂ) ^ s - (U : ℂ) ^ s) ((V : ℂ) ^ s),
              norm_sub_le (((U + V : ℝ) : ℂ) ^ s) ((U : ℂ) ^ s)]
          nlinarith
        · rw [norm_div]
          refine div_le_div_of_nonneg_right ?_ (norm_nonneg s)
          have hM1_ge : (1 : ℝ) ≤ ((F.M - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ F.M - 1 by omega)
          have hfac : ‖((F.M : ℂ) ^ s - 1) / ((F.M - 1 : ℕ) : ℂ)‖ ≤ max 1 ((F.M : ℝ) ^ 2) + 1 := by
            rw [norm_div, Complex.norm_natCast]
            calc ‖(F.M : ℂ) ^ s - 1‖ / ((F.M - 1 : ℕ) : ℝ)
                ≤ (‖(F.M : ℂ) ^ s‖ + 1) / 1 := by
                  refine div_le_div₀ (by positivity) ?_ zero_lt_one hM1_ge
                  simpa using norm_sub_le ((F.M : ℂ) ^ s) 1
              _ ≤ max 1 ((F.M : ℝ) ^ 2) + 1 := by rw [div_one]; linarith
          have hdiff : ‖((U + V : ℝ) : ℂ) ^ s - (U : ℂ) ^ s‖ ≤ max 1 ((U + V) ^ 2) + max 1 (U ^ 2) :=
            (norm_sub_le _ _).trans (by linarith)
          calc ‖(((U + V : ℝ) : ℂ) ^ s - (U : ℂ) ^ s) *
                  (((F.M : ℂ) ^ s - 1) / ((F.M - 1 : ℕ) : ℂ)) - (V : ℂ) ^ s‖
              ≤ ‖((U + V : ℝ) : ℂ) ^ s - (U : ℂ) ^ s‖ *
                  ‖((F.M : ℂ) ^ s - 1) / ((F.M - 1 : ℕ) : ℂ)‖ + ‖(V : ℂ) ^ s‖ := by
                rw [← norm_mul]; exact norm_sub_le _ _
            _ ≤ (max 1 ((U + V) ^ 2) + max 1 (U ^ 2)) * (max 1 ((F.M : ℝ) ^ 2) + 1) + max 1 (V ^ 2) :=
                add_le_add (mul_le_mul hdiff hfac (norm_nonneg _) (by positivity)) h3
      hfactor := fun s hs hs1 => by
        refine analytic_continue_carry_factor (1 : DirichletCharacter ℂ 1) zero_le_one
          (show 0 < 1 / ((F.M : ℝ) * (U + V)) by positivity) hmeas_f hbd_f hvan_f hA_diff_fn ?_ hs hs1
        intro z hz
        have hz_ne1 : z ≠ 1 := fun h => by rw [h, one_re] at hz; exact lt_irrefl 1 hz
        rw [DirichletCharacter.LFunction_modOne_eq]
        have hint_each : ∀ h : (ZMod F.M)ˣ,
            IntegrableOn (fun u : ℝ => (carryVal U V (carryShift F.M c h) u : ℂ) * (u : ℂ) ^ (-z - 1)) (Ioi 0) := by
          intro h
          have h1 := (integral_floor_cpow_Ioi (show 0 < U + V by linarith) (carryShift_nonneg c h)
            (carryShift_lt_one hM1_le c h) hz).1
          have h2 := (integral_floor_cpow_Ioi hU (carryShift_nonneg c h)
            (carryShift_lt_one hM1_le c h) hz).1
          have h3 := (integral_floor_cpow_Ioi hV le_rfl zero_lt_one hz).1
          refine ((h1.sub h2).sub h3).congr_fun (fun u hu => ?_) measurableSet_Ioi
          simp only [Pi.sub_apply]
          unfold carryVal; simp only [Set.mem_Ioi.mp hu, ↓reduceIte, add_zero]; push_cast; ring
        have hcongr : ∫ u in Ioi (0 : ℝ),
            charCoeff F 1 (fun g v => (carryProfile F U V c g v : ℂ)) u * (u : ℂ) ^ (-z - 1) =
            (((F.M - 1 : ℕ) : ℂ))⁻¹ * ∑ h : (ZMod F.M)ˣ,
              ∫ u in Ioi (0 : ℝ), (carryVal U V (carryShift F.M c h) u : ℂ) * (u : ℂ) ^ (-z - 1) := by
          rw [← integral_finsetSum _ (fun h _ => hint_each h), ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
          rw [hf_eq u, mul_assoc, Finset.sum_mul]
        rw [hcongr]
        have hval_each : ∀ h : (ZMod F.M)ˣ,
            ∫ u in Ioi (0 : ℝ), (carryVal U V (carryShift F.M c h) u : ℂ) * (u : ℂ) ^ (-z - 1) =
              (((U + V : ℂ) ^ z - (U : ℂ) ^ z) / z) *
                (∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) - carryShift F.M c h : ℝ) : ℂ) ^ (-z)) -
              ((V : ℂ) ^ z / z) * riemannZeta z := fun h =>
          integral_carryVal_cpow_Ioi hU hV (carryShift_nonneg c h) (carryShift_lt_one hM1_le c h) hz
        simp_rw [hval_each]
        dsimp only [A_fn]
        split_ifs with hc0
        · have hsh0 : ∀ h : (ZMod F.M)ˣ, carryShift F.M c h = 0 := fun h => by
            simp [carryShift, hc0]
          have hzeta : ∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) - 0 : ℝ) : ℂ) ^ (-z) = riemannZeta z := by
            rw [← LSeries_one_eq_riemannZeta hz, LSeries, (LSeriesSummable_one_iff.mpr hz).tsum_eq_zero_add]
            simp only [LSeries.term_zero, zero_add]
            refine tsum_congr fun k => ?_
            rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k)]
            simp only [Pi.one_apply, sub_zero, Complex.ofReal_natCast, div_eq_mul_inv, one_mul, Complex.cpow_neg]
          simp_rw [hsh0, hzeta]
          rw [Finset.sum_const, Finset.card_univ, hcard_u, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hM1_ne, one_mul, Complex.ofReal_add]
          ring
        · have hhurw := sum_char_hurwitz_eq_LSeries F.M_prime (1 : DirichletCharacter ℂ F.M) hc0 hz
          have h1u : ∀ h : (ZMod F.M)ˣ, (1 : DirichletCharacter ℂ F.M) h = 1 := fun h =>
            MulChar.one_apply h.isUnit
          have h1inv : (1 : DirichletCharacter ℂ F.M) (((-c : ZMod F.M))⁻¹) = 1 :=
            MulChar.one_apply (isUnit_iff_ne_zero.mpr (inv_ne_zero (neg_ne_zero.mpr hc0)))
          simp_rw [h1u, one_mul, h1inv, mul_one] at hhurw
          have hL1 : LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ F.M) n) z =
              (1 - (F.M : ℂ) ^ (-z)) * riemannZeta z := by
            rw [← DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ F.M) hz]
            change DirichletCharacter.LFunctionTrivChar F.M z = _
            rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz_ne1,
              F.M_prime.primeFactors, Finset.prod_singleton]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hhurw, hL1,
            Finset.sum_const, Finset.card_univ, hcard_u, nsmul_eq_mul, mul_sub]
          have hcancel : (((F.M - 1 : ℕ) : ℂ))⁻¹ * (((F.M - 1 : ℕ) : ℂ) * ((V : ℂ) ^ z / z * riemannZeta z)) =
              (V : ℂ) ^ z / z * riemannZeta z := by field_simp [hM1_ne]
          rw [hcancel]
          have hMpow : (F.M : ℂ) ^ z * (1 - (F.M : ℂ) ^ (-z)) = (F.M : ℂ) ^ z - 1 := by
            rw [mul_sub, mul_one, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega)),
              add_neg_cancel, Complex.cpow_zero]
          rw [Complex.ofReal_add]
          dsimp only
          calc (((F.M - 1 : ℕ) : ℂ))⁻¹ * ((((U : ℂ) + (V : ℂ)) ^ z - (U : ℂ) ^ z) / z *
                  ((F.M : ℂ) ^ z * ((1 - (F.M : ℂ) ^ (-z)) * riemannZeta z))) -
                (V : ℂ) ^ z / z * riemannZeta z
              = (((F.M - 1 : ℕ) : ℂ))⁻¹ * ((((U : ℂ) + (V : ℂ)) ^ z - (U : ℂ) ^ z) / z *
                  (((F.M : ℂ) ^ z - 1) * riemannZeta z)) -
                (V : ℂ) ^ z / z * riemannZeta z := by rw [← mul_assoc ((F.M : ℂ) ^ z), hMpow]
            _ = ((((U : ℂ) + (V : ℂ)) ^ z - (U : ℂ) ^ z) *
                  (((F.M : ℂ) ^ z - 1) / ((F.M - 1 : ℕ) : ℂ)) - (V : ℂ) ^ z) / z * riemannZeta z := by
                ring }

/-- `CarryFactorData` for a nontrivial character component `χ ≠ 1` mod `F.M` of a slot carry
profile `carryProfile F U V c`. -/
def carryProfile_charNeOne_factorData (F : CyclotomicFieldData)
    {χ : DirichletCharacter ℂ F.M} (hχ : χ ≠ 1)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (c : ℤ) :
    CarryFactorData χ (charCoeff F χ (fun g u => (carryProfile F U V c g u : ℂ))) := by
  have hM3 : 3 ≤ F.M := F.M_ge_three
  have hM1_le : 1 ≤ F.M := by omega
  haveI : NeZero F.M := ⟨by omega⟩
  haveI : Fact F.M.Prime := ⟨F.M_prime⟩
  have hM_pos : (0 : ℝ) < (F.M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1_pos : (0 : ℝ) < ((F.M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1_ne : ((F.M - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard_u : Fintype.card (ZMod F.M)ˣ = F.M - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime F.M_prime]
  have hsum_χ0 : ∑ h : (ZMod F.M)ˣ, χ h = 0 := by
    have hall := χ.sum_eq_zero_of_ne_one hχ
    rw [← hall]; symm
    calc ∑ a : ZMod F.M, χ a
        = ∑ a ∈ Finset.univ.filter (fun a : ZMod F.M => IsUnit a), χ a := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs with ha
          · rfl
          · exact MulChar.map_nonunit _ ha
      _ = ∑ h : (ZMod F.M)ˣ, χ h := by
          refine Finset.sum_bij (fun a ha => (Finset.mem_filter.mp ha).2.unit)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => by simpa using congrArg Units.val h)
            (fun h _ => ⟨(h : ZMod F.M), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.isUnit⟩, Units.ext rfl⟩)
            (fun _ _ => by simp)
  have hf_eq : ∀ u : ℝ, charCoeff F χ (fun g v => (carryProfile F U V c g v : ℂ)) u =
      (((F.M - 1 : ℕ) : ℂ))⁻¹ * ∑ h : (ZMod F.M)ˣ, χ h * (carryVal U V (carryShift F.M c h) u : ℂ) := fun u => by
    unfold carryProfile
    exact charCoeff_factor_eq F χ (fun h v => (carryVal U V (carryShift F.M c h) v : ℂ)) u
  let A_fn : ℂ → ℂ :=
    if (c : ZMod F.M) = 0 then fun _ => 0
    else fun s =>
      ((((U + V : ℝ) : ℂ) ^ s - (U : ℂ) ^ s) * (F.M : ℂ) ^ s * χ (((-c : ZMod F.M))⁻¹) /
        ((F.M - 1 : ℕ) : ℂ)) / s
  have hmeas_f : Measurable (charCoeff F χ (fun g u => (carryProfile F U V c g u : ℂ))) := by
    have : charCoeff F χ (fun g u => (carryProfile F U V c g u : ℂ)) =
        fun u => (((F.M - 1 : ℕ) : ℂ))⁻¹ *
          ∑ h : (ZMod F.M)ˣ, χ h * (carryVal U V (carryShift F.M c h) u : ℂ) := funext hf_eq
    rw [this]
    exact measurable_const.mul (Finset.measurable_sum _ fun h _ =>
      measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_carryVal U V _)))
  have hbd_f : ∀ u, ‖charCoeff F χ (fun g v => (carryProfile F U V c g v : ℂ)) u‖ ≤ 1 := fun u => by
    rw [hf_eq u, norm_mul, norm_inv, Complex.norm_natCast]
    calc (((F.M - 1 : ℕ) : ℝ))⁻¹ *
            ‖∑ h : (ZMod F.M)ˣ, χ h * (carryVal U V (carryShift F.M c h) u : ℂ)‖
        ≤ (((F.M - 1 : ℕ) : ℝ))⁻¹ *
            ∑ h : (ZMod F.M)ˣ, ‖χ h * (carryVal U V (carryShift F.M c h) u : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (((F.M - 1 : ℕ) : ℝ))⁻¹ * ∑ _h : (ZMod F.M)ˣ, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => ?_) (by positivity)
          rw [norm_mul, DirichletCharacter.unit_norm_eq_one, one_mul]
          exact norm_carryVal_le_one _ _ _ _
      _ = (((F.M - 1 : ℕ) : ℝ))⁻¹ * ((F.M - 1 : ℕ) : ℝ) := by simp [hcard_u]
      _ = 1 := inv_mul_cancel₀ hM1_pos.ne'
  have hvan_f : ∀ u, u < 1 / ((F.M : ℝ) * (U + V)) →
      charCoeff F χ (fun g v => (carryProfile F U V c g v : ℂ)) u = 0 := fun u hu => by
    rw [hf_eq u]
    have hzero : ∀ h : (ZMod F.M)ˣ, carryVal U V (carryShift F.M c h) u = 0 := fun h => by
      refine carryVal_eq_zero_of_lt hU hV (carryShift_nonneg c h)
        (carryShift_lt_one hM1_le c h) ?_
      have h1 : 1 / (F.M : ℝ) ≤ 1 - carryShift F.M c h := by
        have hle := carryShift_le hM1_le c h
        have hsub : ((F.M - 1 : ℕ) : ℝ) = (F.M : ℝ) - 1 := by
          rw [Nat.cast_sub hM1_le, Nat.cast_one]
        rw [hsub] at hle
        have : 1 - ((F.M : ℝ) - 1) / (F.M : ℝ) = 1 / (F.M : ℝ) := by field_simp [hM_pos.ne']; ring
        linarith
      calc u < 1 / ((F.M : ℝ) * (U + V)) := hu
        _ = (1 / (F.M : ℝ)) / (U + V) := by rw [div_div]
        _ ≤ (1 - carryShift F.M c h) / (U + V) := div_le_div_of_nonneg_right h1 (by linarith)
    simp_rw [hzero, ofReal_zero, mul_zero, Finset.sum_const_zero, mul_zero]
  have hA_diff_fn : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ A_fn s := fun s hs => by
    have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
    have hUV : ((U + V : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    have hU0 : (U : ℂ) ≠ 0 := ofReal_ne_zero.mpr hU.ne'
    have hM0 : (F.M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [A_fn]
    split_ifs
    · exact differentiableAt_const 0
    · exact (((((differentiableAt_id.const_cpow (Or.inl hUV)).sub
        (differentiableAt_id.const_cpow (Or.inl hU0))).mul
        (differentiableAt_id.const_cpow (Or.inl hM0))).mul_const _).div_const _).div
        differentiableAt_id hs0
  refine
    { hmeas := hmeas_f
      B := 1
      hB_pos := zero_lt_one
      hbd := hbd_f
      u₀ := 1 / ((F.M : ℝ) * (U + V))
      hu₀_pos := by positivity
      hvanish := hvan_f
      hstep := fun X hX => by
        have heq : Set.indicator (Ioo 0 X) (charCoeff F χ (fun g v => (carryProfile F U V c g v : ℂ))) =
            fun u => (((F.M - 1 : ℕ) : ℂ))⁻¹ *
              ∑ h : (ZMod F.M)ˣ, χ h * (truncReal X (carryVal U V (carryShift F.M c h)) u : ℂ) := by
          ext u
          by_cases hu : u ∈ Ioo 0 X
          · simp [Set.indicator_of_mem hu, hf_eq u, truncReal]
          · simp [Set.indicator_of_notMem hu, truncReal]
        rw [heq]
        exact (IsStepProfile.finset_sum Finset.univ fun h _ =>
          ((isRealStepProfile_truncReal_carryVal hU hV (carryShift_nonneg c h)
            (carryShift_lt_one hM1_le c h) hX).toComplex).smul (χ h)).smul _
      C_ibp := 8 + 4 * (U + V)
      hC_ibp_pos := by positivity
      hibp := fun X R α t hX hXR hα ht => by
        have hcongr : ∫ u in Ioo X R,
            charCoeff F χ (fun g v => (carryProfile F U V c g v : ℂ)) u * (u : ℂ) ^ (-(⟨α, t⟩ : ℂ) - 1) =
            (((F.M - 1 : ℕ) : ℂ))⁻¹ * ∑ h : (ZMod F.M)ˣ, χ h *
              ∫ u in Ioo X R, (carryVal U V (carryShift F.M c h) u : ℂ) * (u : ℂ) ^ (-(⟨α, t⟩ : ℂ) - 1) := by
          simp_rw [← integral_const_mul]
          rw [← integral_finsetSum, ← integral_const_mul]
          · refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
            rw [hf_eq u, mul_assoc, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun h _ => by ring
          · intro h _
            have hdom : IntegrableOn (fun _ : ℝ => X ^ (-(α + 1))) (Ioo X R) :=
              integrableOn_const (hs := (measure_Ioo_lt_top (μ := volume)).ne)
            refine hdom.mono' ?_ ?_
            · refine aestronglyMeasurable_const.mul ((Complex.continuous_ofReal.measurable.comp
                (measurable_carryVal U V _)).aestronglyMeasurable.mul ?_)
              refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
              intro u hu
              exact (continuousAt_ofReal_cpow_const_pos (hX.trans hu.1) _).continuousWithinAt
            · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
              have hu_pos : 0 < u := hX.trans hu.1
              rw [norm_mul, norm_mul, DirichletCharacter.unit_norm_eq_one, one_mul,
                Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
              have hre : (-(⟨α, t⟩ : ℂ) - 1).re = -(α + 1) := by simp; ring
              rw [hre]
              calc _ ≤ 1 * u ^ (-(α + 1)) :=
                    mul_le_mul_of_nonneg_right (norm_carryVal_le_one _ _ _ _) (Real.rpow_nonneg hu_pos.le _)
                _ = u ^ (-(α + 1)) := one_mul _
                _ ≤ X ^ (-(α + 1)) := Real.rpow_le_rpow_of_nonpos hX hu.1.le (by linarith)
        rw [hcongr, norm_mul, norm_inv, Complex.norm_natCast]
        calc (((F.M - 1 : ℕ) : ℝ))⁻¹ * ‖∑ h : (ZMod F.M)ˣ, χ h *
                ∫ u in Ioo X R, (carryVal U V (carryShift F.M c h) u : ℂ) * (u : ℂ) ^ (-(⟨α, t⟩ : ℂ) - 1)‖
            ≤ (((F.M - 1 : ℕ) : ℝ))⁻¹ * ∑ h : (ZMod F.M)ˣ,
                ‖χ h * ∫ u in Ioo X R, (carryVal U V (carryShift F.M c h) u : ℂ) * (u : ℂ) ^ (-(⟨α, t⟩ : ℂ) - 1)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ (((F.M - 1 : ℕ) : ℝ))⁻¹ * ∑ _h : (ZMod F.M)ˣ,
                ((8 + 4 * (U + V)) * (1 + R) * X ^ (-α) / |t|) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => ?_) (by positivity)
              rw [norm_mul, DirichletCharacter.unit_norm_eq_one, one_mul]
              exact norm_integral_Ioo_carryVal_cpow_le hU hV (carryShift_nonneg c h)
                (carryShift_lt_one hM1_le c h) hX hXR hα ht
          _ = (8 + 4 * (U + V)) * (1 + R) * X ^ (-α) / |t| := by
              rw [Finset.sum_const, Finset.card_univ, hcard_u, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hM1_pos.ne', one_mul]
      A := A_fn
      hA_diff := hA_diff_fn
      C_A := (max 1 ((U + V) ^ 2) + max 1 (U ^ 2)) * max 1 ((F.M : ℝ) ^ 2)
      hC_A_pos := by positivity
      hA_bd := fun s h0 h2 => by
        dsimp only [A_fn]
        split_ifs
        · rw [norm_zero]; positivity
        · rw [norm_div]
          refine div_le_div_of_nonneg_right ?_ (norm_nonneg s)
          have h1 := norm_ofReal_cpow_le_strip (show 0 < U + V by linarith) h0 h2
          have h2' := norm_ofReal_cpow_le_strip hU h0 h2
          have hM_bd : ‖(F.M : ℂ) ^ s‖ ≤ max 1 ((F.M : ℝ) ^ 2) := by
            simpa using norm_ofReal_cpow_le_strip hM_pos h0 h2
          have hM1_ge : (1 : ℝ) ≤ ((F.M - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ F.M - 1 by omega)
          have hχ_le : ‖χ (((-c : ZMod F.M))⁻¹)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
          rw [norm_div, Complex.norm_natCast, norm_mul, norm_mul]
          calc ‖((U + V : ℝ) : ℂ) ^ s - (U : ℂ) ^ s‖ * ‖(F.M : ℂ) ^ s‖ * ‖χ ((-c : ZMod F.M))⁻¹‖ /
                  ((F.M - 1 : ℕ) : ℝ)
              ≤ ((max 1 ((U + V) ^ 2) + max 1 (U ^ 2)) * max 1 ((F.M : ℝ) ^ 2) * 1) / 1 := by
                refine div_le_div₀ (by positivity) ?_ zero_lt_one hM1_ge
                exact mul_le_mul (mul_le_mul ((norm_sub_le _ _).trans (by linarith)) hM_bd
                  (norm_nonneg _) (by positivity)) hχ_le (norm_nonneg _) (by positivity)
            _ = (max 1 ((U + V) ^ 2) + max 1 (U ^ 2)) * max 1 ((F.M : ℝ) ^ 2) := by ring
      hfactor := fun s hs hs1 => by
        refine analytic_continue_carry_factor χ zero_le_one
          (show 0 < 1 / ((F.M : ℝ) * (U + V)) by positivity) hmeas_f hbd_f hvan_f hA_diff_fn ?_ hs hs1
        intro z hz
        dsimp only [A_fn]
        split_ifs with hc0
        · have hf0 : ∀ u : ℝ, charCoeff F χ (fun g v => (carryProfile F U V c g v : ℂ)) u = 0 := fun u => by
            rw [hf_eq u]
            have hsh0 : ∀ h : (ZMod F.M)ˣ, carryShift F.M c h = 0 := fun h => by simp [carryShift, hc0]
            simp_rw [hsh0, ← Finset.sum_mul, hsum_χ0, zero_mul, mul_zero]
          simp [hf0]
        · have hint_each : ∀ h : (ZMod F.M)ˣ,
              IntegrableOn (fun u : ℝ => χ h * ((carryVal U V (carryShift F.M c h) u : ℂ) * (u : ℂ) ^ (-z - 1))) (Ioi 0) := by
            intro h
            have h1 := (integral_floor_cpow_Ioi (show 0 < U + V by linarith) (carryShift_nonneg c h)
              (carryShift_lt_one hM1_le c h) hz).1
            have h2 := (integral_floor_cpow_Ioi hU (carryShift_nonneg c h)
              (carryShift_lt_one hM1_le c h) hz).1
            have h3 := (integral_floor_cpow_Ioi hV le_rfl zero_lt_one hz).1
            refine (((h1.sub h2).sub h3).congr_fun (fun u hu => ?_) measurableSet_Ioi).const_mul (χ h)
            simp only [Pi.sub_apply]
            unfold carryVal; simp only [Set.mem_Ioi.mp hu, ↓reduceIte, add_zero]; push_cast; ring
          have hcongr : ∫ u in Ioi (0 : ℝ),
              charCoeff F χ (fun g v => (carryProfile F U V c g v : ℂ)) u * (u : ℂ) ^ (-z - 1) =
              (((F.M - 1 : ℕ) : ℂ))⁻¹ * ∑ h : (ZMod F.M)ˣ, χ h *
                ∫ u in Ioi (0 : ℝ), (carryVal U V (carryShift F.M c h) u : ℂ) * (u : ℂ) ^ (-z - 1) := by
            simp_rw [← integral_const_mul]
            rw [← integral_finsetSum _ (fun h _ => hint_each h), ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
            rw [hf_eq u, mul_assoc, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun h _ => by ring
          rw [hcongr]
          have hval_each : ∀ h : (ZMod F.M)ˣ,
              ∫ u in Ioi (0 : ℝ), (carryVal U V (carryShift F.M c h) u : ℂ) * (u : ℂ) ^ (-z - 1) =
                (((U + V : ℂ) ^ z - (U : ℂ) ^ z) / z) *
                  (∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) - carryShift F.M c h : ℝ) : ℂ) ^ (-z)) -
                ((V : ℂ) ^ z / z) * riemannZeta z := fun h =>
            integral_carryVal_cpow_Ioi hU hV (carryShift_nonneg c h) (carryShift_lt_one hM1_le c h) hz
          simp_rw [hval_each]
          have hhurw := sum_char_hurwitz_eq_LSeries F.M_prime χ hc0 hz
          rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
          have hsum_split : ∑ h : (ZMod F.M)ˣ, χ h *
              ((((U + V : ℂ) ^ z - (U : ℂ) ^ z) / z) *
                (∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) - carryShift F.M c h : ℝ) : ℂ) ^ (-z)) -
                ((V : ℂ) ^ z / z) * riemannZeta z) =
              (((U + V : ℂ) ^ z - (U : ℂ) ^ z) / z) *
                (∑ h : (ZMod F.M)ˣ, χ h * ∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) - carryShift F.M c h : ℝ) : ℂ) ^ (-z)) -
              (∑ h : (ZMod F.M)ˣ, χ h) * (((V : ℂ) ^ z / z) * riemannZeta z) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => by ring
          rw [hsum_split, hhurw, hsum_χ0, zero_mul, sub_zero, Complex.ofReal_add]
          ring }

/-! ### Section 5B: Rectangle Pole Lemma, Staircase Contour Shift, and Zero-Free Bypass -/

lemma continuous_mk_re (y : ℝ) : Continuous (fun x : ℝ => (⟨x, y⟩ : ℂ)) :=
  (Complex.continuous_ofReal.add (continuous_const : Continuous fun _ : ℝ => (y : ℂ) * I)).congr
    fun x => (Complex.mk_eq_add_mul_I x y).symm

lemma continuousAt_comp_mk_re {f : ℂ → ℂ} {x y : ℝ} (hf : ContinuousAt f ⟨x, y⟩) :
    ContinuousAt (fun u : ℝ => f ⟨u, y⟩) x :=
  ContinuousAt.comp (g := f) (f := fun u : ℝ => (⟨u, y⟩ : ℂ)) hf (continuous_mk_re y).continuousAt

lemma continuousWithinAt_comp_mk_re {f : ℂ → ℂ} {R : Set ℂ} {s : Set ℝ} {x y : ℝ}
    (hf : ContinuousWithinAt f R ⟨x, y⟩) (hmaps : Set.MapsTo (fun u : ℝ => (⟨u, y⟩ : ℂ)) s R) :
    ContinuousWithinAt (fun u : ℝ => f ⟨u, y⟩) s x :=
  ContinuousWithinAt.comp (g := f) (f := fun u : ℝ => (⟨u, y⟩ : ℂ)) hf (continuous_mk_re y).continuousWithinAt hmaps

/-- Holomorphic rectangle shift: shifts a vertical integral `(2π)⁻¹ ∫_{y₁}^{y₂} f(b + it) dt` to
`Re s = a` plus top/bottom horizontal edge integrals. -/
lemma rect_shift_holo {a b y₁ y₂ : ℝ} (hab : a ≤ b) (hy : y₁ ≤ y₂) {f : ℂ → ℂ}
    (hd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → y₁ ≤ s.im → s.im ≤ y₂ → DifferentiableAt ℂ f s) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in y₁..y₂, f ⟨b, t⟩) -
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in y₁..y₂, f ⟨a, t⟩) =
    ((2 * Real.pi : ℂ) * I)⁻¹ *
      ((∫ x in a..b, f ⟨x, y₂⟩) - (∫ x in a..b, f ⟨x, y₁⟩)) := by
  have hrect : (∫ x in a..b, f ⟨x, y₁⟩) - (∫ x in a..b, f ⟨x, y₂⟩) +
      I * (∫ t in y₁..y₂, f ⟨b, t⟩) - I * (∫ t in y₁..y₂, f ⟨a, t⟩) = 0 := by
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, y₁⟩ ⟨b, y₂⟩ (by
      intro s hs
      simp only [Set.uIcc_of_le hab, Set.uIcc_of_le hy] at hs
      exact (hd s hs.1.1 hs.1.2 hs.2.1 hs.2.2).differentiableWithinAt)
    simpa only [Complex.mk_eq_add_mul_I, smul_eq_mul] using h0
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hI_ne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hcast : ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by push_cast; rfl
  have hdiv : ((2 * Real.pi : ℂ) * I) ≠ 0 := mul_ne_zero (by rwa [← hcast]) hI_ne
  rw [hcast]
  have hmul : ((2 * Real.pi : ℂ) * I)⁻¹ *
      ((∫ x in a..b, f ⟨x, y₁⟩) - (∫ x in a..b, f ⟨x, y₂⟩) +
        I * (∫ t in y₁..y₂, f ⟨b, t⟩) - I * (∫ t in y₁..y₂, f ⟨a, t⟩)) = 0 := by
    rw [hrect, mul_zero]
  have hIinv : ((2 * Real.pi : ℂ) * I)⁻¹ * I = (2 * Real.pi : ℂ)⁻¹ := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hI_ne, mul_one]
  linear_combination hmul - (∫ t in y₁..y₂, f ⟨b, t⟩) * hIinv + (∫ t in y₁..y₂, f ⟨a, t⟩) * hIinv

/-- Exact boundary rectangle integral of `(s - 1)⁻¹` around `[a, b] × [-T, T]` (`a < 1 < b`, `T > 0`):
equals `2 * π * I`, proved directly via FTC with `Real.arctan` and `Real.log`. -/
lemma integral_boundary_rect_inv_sub_one {a b T : ℝ} (ha : a < 1) (hb : 1 < b) (hT : 0 < T) :
    (∫ x in a..b, (⟨x, -T⟩ - (1 : ℂ))⁻¹) - (∫ x in a..b, (⟨x, T⟩ - (1 : ℂ))⁻¹) +
    I * (∫ t in -T..T, (⟨b, t⟩ - (1 : ℂ))⁻¹) - I * (∫ t in -T..T, (⟨a, t⟩ - (1 : ℂ))⁻¹) =
      (2 * Real.pi : ℂ) * I := by
  -- Helper 1: vertical integral `∫ t in -T..T, (⟨c, t⟩)⁻¹ = 2 * arctan (T / c)` for `c ≠ 0`
  have hvert : ∀ c : ℝ, c ≠ 0 →
      ∫ t in -T..T, (⟨c, t⟩ : ℂ)⁻¹ = ((2 * Real.arctan (T / c) : ℝ) : ℂ) := by
    intro c hc
    let F : ℝ → ℂ := fun t =>
      ((Real.arctan (t / c) : ℝ) : ℂ) - ((Real.log (c ^ 2 + t ^ 2) / 2 : ℝ) : ℂ) * I
    have hderiv : ∀ t ∈ Set.uIcc (-T) T, HasDerivAt F ((⟨c, t⟩ : ℂ)⁻¹) t := by
      intro t _
      have hden_pos : 0 < c ^ 2 + t ^ 2 := by positivity
      have hd1 : HasDerivAt (fun u : ℝ => Real.arctan (u / c)) (c / (c ^ 2 + t ^ 2)) t := by
        have h1 := (Real.hasDerivAt_arctan (t / c)).comp t ((hasDerivAt_id t).div_const c)
        refine h1.congr_deriv ?_
        field_simp [hc, hden_pos.ne']
      have hd2 : HasDerivAt (fun u : ℝ => Real.log (c ^ 2 + u ^ 2) / 2) (t / (c ^ 2 + t ^ 2)) t := by
        have hpoly : HasDerivAt (fun u : ℝ => c ^ 2 + u ^ 2) (2 * t) t := by
          have := ((hasDerivAt_pow 2 t).const_add (c ^ 2))
          simpa using this
        have h1 := (hpoly.log hden_pos.ne').div_const 2
        refine h1.congr_deriv ?_
        field_simp [hden_pos.ne']
      have hdF : HasDerivAt F
          (((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ) - ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ) * I) t :=
        (hd1.ofReal_comp).sub ((hd2.ofReal_comp).mul_const I)
      refine hdF.congr_deriv ?_
      have hinv : (⟨c, t⟩ : ℂ)⁻¹ =
          ((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ) - ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ) * I := by
        refine inv_eq_of_mul_eq_one_right ?_
        apply Complex.ext
        · simp only [mul_re, sub_re, mul_im, sub_im, ofReal_re, ofReal_im, I_re, I_im, one_re,
            mul_zero, mul_one, sub_zero, zero_sub]
          field_simp [hden_pos.ne']; ring
        · simp only [mul_re, sub_re, mul_im, sub_im, ofReal_re, ofReal_im, I_re, I_im, one_im,
            mul_zero, mul_one, sub_zero, zero_sub]
          field_simp [hden_pos.ne']; ring
      exact hinv.symm
    have hcont : ContinuousOn (fun t : ℝ => (⟨c, t⟩ : ℂ)⁻¹) (Set.uIcc (-T) T) := fun t _ => by
      have hnz : (⟨c, t⟩ : ℂ) ≠ 0 := fun h => hc (by simpa using congrArg Complex.re h)
      exact ((continuous_mk_im c).continuousAt.inv₀ hnz).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [F]
    rw [neg_sq, neg_div, Real.arctan_neg]
    push_cast; ring
  -- Helper 2: horizontal difference `∫ x in a..b, ((⟨x, -T⟩ - 1)⁻¹ - (⟨x, T⟩ - 1)⁻¹)`
  have hhoriz : (∫ x in a..b, (⟨x, -T⟩ - (1 : ℂ))⁻¹) - (∫ x in a..b, (⟨x, T⟩ - (1 : ℂ))⁻¹) =
      (2 : ℂ) * I * (((Real.arctan ((b - 1) / T) - Real.arctan ((a - 1) / T) : ℝ) : ℂ)) := by
    have hcont_m : ContinuousOn (fun x : ℝ => (⟨x, -T⟩ - (1 : ℂ))⁻¹) (Set.uIcc a b) := fun x _ => by
      have hnz : (⟨x, -T⟩ - (1 : ℂ)) ≠ 0 := fun h =>
        hT.ne' (by have := congrArg Complex.im h; simp at this; linarith)
      exact (((continuous_mk_re (-T)).continuousAt.sub continuousAt_const).inv₀ hnz).continuousWithinAt
    have hcont_p : ContinuousOn (fun x : ℝ => (⟨x, T⟩ - (1 : ℂ))⁻¹) (Set.uIcc a b) := fun x _ => by
      have hnz : (⟨x, T⟩ - (1 : ℂ)) ≠ 0 := fun h =>
        hT.ne' (by have := congrArg Complex.im h; simp at this; linarith)
      exact (((continuous_mk_re T).continuousAt.sub continuousAt_const).inv₀ hnz).continuousWithinAt
    rw [← intervalIntegral.integral_sub hcont_m.intervalIntegrable hcont_p.intervalIntegrable]
    have hpt : ∀ x : ℝ, (⟨x, -T⟩ - (1 : ℂ))⁻¹ - (⟨x, T⟩ - (1 : ℂ))⁻¹ =
        (2 : ℂ) * I * ((T / ((x - 1) ^ 2 + T ^ 2) : ℝ) : ℂ) := fun x => by
      have hm_ne : (⟨x, -T⟩ - (1 : ℂ)) ≠ 0 := fun h =>
        hT.ne' (by have := congrArg Complex.im h; simp at this; linarith)
      have hp_ne : (⟨x, T⟩ - (1 : ℂ)) ≠ 0 := fun h =>
        hT.ne' (by have := congrArg Complex.im h; simp at this; linarith)
      rw [inv_sub_inv hm_ne hp_ne]
      have hnum : (⟨x, T⟩ - (1 : ℂ)) - (⟨x, -T⟩ - (1 : ℂ)) = (2 : ℂ) * I * (T : ℂ) := by
        apply Complex.ext <;> simp; ring
      have hprod : (⟨x, -T⟩ - (1 : ℂ)) * (⟨x, T⟩ - (1 : ℂ)) = (((x - 1) ^ 2 + T ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [sq]
        · simp [sq]; ring
      rw [hnum, hprod, Complex.ofReal_div]
      ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    congr 1
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun u : ℝ => ((Real.arctan ((u - 1) / T) : ℝ) : ℂ))
          ((T / ((x - 1) ^ 2 + T ^ 2) : ℝ) : ℂ) x := fun x _ => by
      have hden : 0 < (x - 1) ^ 2 + T ^ 2 := by positivity
      have hd : HasDerivAt (fun u : ℝ => Real.arctan ((u - 1) / T)) (T / ((x - 1) ^ 2 + T ^ 2)) x := by
        have h1 := (Real.hasDerivAt_arctan ((x - 1) / T)).comp x (((hasDerivAt_id x).sub_const 1).div_const T)
        refine h1.congr_deriv ?_
        field_simp [hT.ne', hden.ne']; ring
      exact hd.ofReal_comp
    have hcont_r : ContinuousOn (fun x : ℝ => ((T / ((x - 1) ^ 2 + T ^ 2) : ℝ) : ℂ)) (Set.uIcc a b) :=
      Complex.continuous_ofReal.continuousOn.comp
        (continuousOn_const.div (((continuousOn_id.sub continuousOn_const).pow 2).add continuousOn_const)
          fun x _ => (show 0 < (x - 1) ^ 2 + T ^ 2 by positivity).ne')
        (Set.mapsTo_univ _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_r.intervalIntegrable, Complex.ofReal_sub]
  have hvb : ∫ t in -T..T, (⟨b, t⟩ - (1 : ℂ))⁻¹ = ((2 * Real.arctan (T / (b - 1)) : ℝ) : ℂ) := by
    have hcongr : ∀ t : ℝ, (⟨b, t⟩ - (1 : ℂ))⁻¹ = (⟨b - 1, t⟩ : ℂ)⁻¹ := fun t => by
      congr 1; apply Complex.ext <;> simp
    simp_rw [hcongr]
    exact hvert (b - 1) (sub_pos.mpr hb).ne'
  have hva : ∫ t in -T..T, (⟨a, t⟩ - (1 : ℂ))⁻¹ = ((2 * Real.arctan (T / (a - 1)) : ℝ) : ℂ) := by
    have hcongr : ∀ t : ℝ, (⟨a, t⟩ - (1 : ℂ))⁻¹ = (⟨a - 1, t⟩ : ℂ)⁻¹ := fun t => by
      congr 1; apply Complex.ext <;> simp
    simp_rw [hcongr]
    exact hvert (a - 1) (sub_neg.mpr ha).ne
  rw [hhoriz, hvb, hva]
  have hsum_b : Real.arctan ((b - 1) / T) + Real.arctan (T / (b - 1)) = Real.pi / 2 := by
    have hpos : 0 < (b - 1) / T := div_pos (sub_pos.mpr hb) hT
    rw [show T / (b - 1) = ((b - 1) / T)⁻¹ by rw [inv_div], Real.arctan_inv_of_pos hpos]
    ring
  have hsum_a : -Real.arctan ((a - 1) / T) - Real.arctan (T / (a - 1)) = Real.pi / 2 := by
    have hpos : 0 < (1 - a) / T := div_pos (sub_pos.mpr ha) hT
    have h1 : Real.arctan ((a - 1) / T) = -Real.arctan ((1 - a) / T) := by
      rw [← Real.arctan_neg]; congr 1; ring
    have h2 : Real.arctan (T / (a - 1)) = -Real.arctan (((1 - a) / T)⁻¹) := by
      rw [← Real.arctan_neg]; congr 1; rw [inv_div]; field_simp [(sub_pos.mpr ha).ne', (sub_neg.mpr ha).ne]; ring
    rw [h1, h2, Real.arctan_inv_of_pos hpos]; ring
  have htot : 2 * (Real.arctan ((b - 1) / T) - Real.arctan ((a - 1) / T) +
      Real.arctan (T / (b - 1)) - Real.arctan (T / (a - 1))) = 2 * Real.pi := by linarith
  have htotC : ((2 * (Real.arctan ((b - 1) / T) - Real.arctan ((a - 1) / T) +
      Real.arctan (T / (b - 1)) - Real.arctan (T / (a - 1))) : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by
    rw [htot]; push_cast; rfl
  rw [← htotC]
  push_cast; ring

/-- Rectangle shift across a simple pole at `s = 1`: for `a < 1 < b`, `T > 0`, and `g` holomorphic
on `[a, b] × [-T, T]`, shifting `g(s) * (s - 1)⁻¹` from `Re s = b` to `Re s = a` picks up residue `g 1`. -/
lemma rect_shift_simple_pole {a b T : ℝ} (ha : a < 1) (hb : 1 < b) (hT : 0 < T)
    {g : ℂ → ℂ}
    (hd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → -T ≤ s.im → s.im ≤ T → DifferentiableAt ℂ g s) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -T..T, g ⟨b, t⟩ * (⟨b, t⟩ - (1 : ℂ))⁻¹) -
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -T..T, g ⟨a, t⟩ * (⟨a, t⟩ - (1 : ℂ))⁻¹) -
    g 1 =
    ((2 * Real.pi : ℂ) * I)⁻¹ *
      ((∫ x in a..b, g ⟨x, T⟩ * (⟨x, T⟩ - (1 : ℂ))⁻¹) -
       (∫ x in a..b, g ⟨x, -T⟩ * (⟨x, -T⟩ - (1 : ℂ))⁻¹)) := by
  let R : Set ℂ := Set.uIcc a b ×ℂ Set.uIcc (-T) T
  have hR_eq : R = Icc a b ×ℂ Icc (-T) T := by
    simp only [R, Set.uIcc_of_le (ha.trans hb).le, Set.uIcc_of_le (show -T ≤ T by linarith)]
  have hR_nhds : R ∈ 𝓝 (1 : ℂ) := by
    rw [hR_eq]
    have hopen : IsOpen (Ioo a b ×ℂ Ioo (-T) T) := isOpen_Ioo.reProdIm isOpen_Ioo
    refine Filter.mem_of_superset (hopen.mem_nhds ?_) ?_
    · exact ⟨⟨by simpa using ha, by simpa using hb⟩, ⟨by simp [hT], by simp [hT]⟩⟩
    · intro z hz; exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have hdiff_g : DifferentiableOn ℂ g R := fun s hs => by
    rw [hR_eq] at hs
    exact (hd s hs.1.1 hs.1.2 hs.2.1 hs.2.2).differentiableWithinAt
  have hdiff_ds : DifferentiableOn ℂ (dslope g 1) R :=
    (Complex.differentiableOn_dslope hR_nhds).mpr hdiff_g
  have hrect_ds : (∫ x in a..b, dslope g 1 ⟨x, -T⟩) - (∫ x in a..b, dslope g 1 ⟨x, T⟩) +
      I * (∫ t in -T..T, dslope g 1 ⟨b, t⟩) - I * (∫ t in -T..T, dslope g 1 ⟨a, t⟩) = 0 := by
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (dslope g 1) ⟨a, -T⟩ ⟨b, T⟩ hdiff_ds
    simpa only [Complex.mk_eq_add_mul_I, smul_eq_mul] using h0
  have hrect_inv := integral_boundary_rect_inv_sub_one ha hb hT
  have hsplit : ∀ s : ℂ, s ≠ 1 → g s * (s - 1)⁻¹ = g 1 * (s - 1)⁻¹ + dslope g 1 s := fun s hs => by
    rw [dslope_of_ne g hs, slope_def_field]; ring
  have hcont_ds_h : ∀ y : ℝ, |y| = T → ContinuousOn (fun x : ℝ => dslope g 1 ⟨x, y⟩) (Set.uIcc a b) := by
    intro y hy x hx
    have hmem : (⟨x, y⟩ : ℂ) ∈ R := by
      rw [hR_eq]; rw [Set.uIcc_of_le (ha.trans hb).le] at hx
      exact ⟨hx, abs_le.mp hy.le⟩
    have hcont_c : ContinuousWithinAt (dslope g 1) R ⟨x, y⟩ := hdiff_ds.continuousOn _ hmem
    exact continuousWithinAt_comp_mk_re hcont_c fun u hu => by
      rw [hR_eq]; rw [Set.uIcc_of_le (ha.trans hb).le] at hu
      exact ⟨hu, abs_le.mp hy.le⟩
  have hcont_ds_v : ∀ x : ℝ, x ∈ Set.uIcc a b →
      ContinuousOn (fun t : ℝ => dslope g 1 ⟨x, t⟩) (Set.uIcc (-T) T) := by
    intro x hx t ht
    have hmem : (⟨x, t⟩ : ℂ) ∈ R := by
      rw [hR_eq]; rw [Set.uIcc_of_le (ha.trans hb).le] at hx
      rw [Set.uIcc_of_le (show -T ≤ T by linarith)] at ht
      exact ⟨hx, ht⟩
    have hcont_c : ContinuousWithinAt (dslope g 1) R ⟨x, t⟩ := hdiff_ds.continuousOn _ hmem
    exact hcont_c.comp (continuous_mk_im x).continuousWithinAt fun u hu => by
      rw [hR_eq]; rw [Set.uIcc_of_le (ha.trans hb).le] at hx
      rw [Set.uIcc_of_le (show -T ≤ T by linarith)] at hu
      exact ⟨hx, hu⟩
  have hcont_inv_h : ∀ y : ℝ, y ≠ 0 →
      ContinuousOn (fun x : ℝ => (⟨x, y⟩ - (1 : ℂ))⁻¹) (Set.uIcc a b) := fun y hy x _ => by
    have hnz : (⟨x, y⟩ - (1 : ℂ)) ≠ 0 := fun h => hy (by simpa using congrArg Complex.im h)
    exact (((continuous_mk_re y).continuousAt.sub continuousAt_const).inv₀ hnz).continuousWithinAt
  have hcont_inv_v : ∀ x : ℝ, x ≠ 1 →
      ContinuousOn (fun t : ℝ => (⟨x, t⟩ - (1 : ℂ))⁻¹) (Set.uIcc (-T) T) := fun x hx t _ => by
    have hnz : (⟨x, t⟩ - (1 : ℂ)) ≠ 0 := fun h =>
      hx (by have := congrArg Complex.re h; simp at this; linarith)
    exact (((continuous_mk_im x).continuousAt.sub continuousAt_const).inv₀ hnz).continuousWithinAt
  have hcomb : (∫ x in a..b, g ⟨x, -T⟩ * (⟨x, -T⟩ - (1 : ℂ))⁻¹) -
      (∫ x in a..b, g ⟨x, T⟩ * (⟨x, T⟩ - (1 : ℂ))⁻¹) +
      I * (∫ t in -T..T, g ⟨b, t⟩ * (⟨b, t⟩ - (1 : ℂ))⁻¹) -
      I * (∫ t in -T..T, g ⟨a, t⟩ * (⟨a, t⟩ - (1 : ℂ))⁻¹) =
      (2 * Real.pi : ℂ) * I * g 1 := by
    have hhm : ∫ x in a..b, g ⟨x, -T⟩ * (⟨x, -T⟩ - (1 : ℂ))⁻¹ =
        g 1 * (∫ x in a..b, (⟨x, -T⟩ - (1 : ℂ))⁻¹) + ∫ x in a..b, dslope g 1 ⟨x, -T⟩ := by
      simp_rw [fun x => hsplit ⟨x, -T⟩ (fun h => hT.ne' (by have := congrArg Complex.im h; simp at this; linarith))]
      rw [intervalIntegral.integral_add
        ((hcont_inv_h (-T) (neg_ne_zero.mpr hT.ne')).intervalIntegrable.const_mul (g 1))
        (hcont_ds_h (-T) (by simp [abs_of_pos hT])).intervalIntegrable,
        intervalIntegral.integral_const_mul]
    have hhp : ∫ x in a..b, g ⟨x, T⟩ * (⟨x, T⟩ - (1 : ℂ))⁻¹ =
        g 1 * (∫ x in a..b, (⟨x, T⟩ - (1 : ℂ))⁻¹) + ∫ x in a..b, dslope g 1 ⟨x, T⟩ := by
      simp_rw [fun x => hsplit ⟨x, T⟩ (fun h => hT.ne' (by have := congrArg Complex.im h; simp at this; linarith))]
      rw [intervalIntegral.integral_add
        ((hcont_inv_h T hT.ne').intervalIntegrable.const_mul (g 1))
        (hcont_ds_h T (abs_of_pos hT)).intervalIntegrable,
        intervalIntegral.integral_const_mul]
    have hvb : ∫ t in -T..T, g ⟨b, t⟩ * (⟨b, t⟩ - (1 : ℂ))⁻¹ =
        g 1 * (∫ t in -T..T, (⟨b, t⟩ - (1 : ℂ))⁻¹) + ∫ t in -T..T, dslope g 1 ⟨b, t⟩ := by
      simp_rw [fun t => hsplit ⟨b, t⟩ (fun h => hb.ne' (by have := congrArg Complex.re h; simp at this; linarith))]
      rw [intervalIntegral.integral_add
        ((hcont_inv_v b hb.ne').intervalIntegrable.const_mul (g 1))
        (hcont_ds_v b Set.right_mem_uIcc).intervalIntegrable,
        intervalIntegral.integral_const_mul]
    have hva : ∫ t in -T..T, g ⟨a, t⟩ * (⟨a, t⟩ - (1 : ℂ))⁻¹ =
        g 1 * (∫ t in -T..T, (⟨a, t⟩ - (1 : ℂ))⁻¹) + ∫ t in -T..T, dslope g 1 ⟨a, t⟩ := by
      simp_rw [fun t => hsplit ⟨a, t⟩ (fun h => ha.ne (by have := congrArg Complex.re h; simp at this; linarith))]
      rw [intervalIntegral.integral_add
        ((hcont_inv_v a ha.ne).intervalIntegrable.const_mul (g 1))
        (hcont_ds_v a Set.left_mem_uIcc).intervalIntegrable,
        intervalIntegral.integral_const_mul]
    rw [hhm, hhp, hvb, hva]
    linear_combination g 1 * hrect_inv + hrect_ds
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hI_ne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hcast : ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by push_cast; rfl
  have hdiv : ((2 * Real.pi : ℂ) * I) ≠ 0 := mul_ne_zero (by rwa [← hcast]) hI_ne
  rw [hcast]
  have hmul : ((2 * Real.pi : ℂ) * I)⁻¹ *
      ((∫ x in a..b, g ⟨x, -T⟩ * (⟨x, -T⟩ - (1 : ℂ))⁻¹) -
        (∫ x in a..b, g ⟨x, T⟩ * (⟨x, T⟩ - (1 : ℂ))⁻¹) +
        I * (∫ t in -T..T, g ⟨b, t⟩ * (⟨b, t⟩ - (1 : ℂ))⁻¹) -
        I * (∫ t in -T..T, g ⟨a, t⟩ * (⟨a, t⟩ - (1 : ℂ))⁻¹)) = g 1 := by
    rw [hcomb, ← mul_assoc, inv_mul_cancel₀ hdiv, one_mul]
  have hIinv : ((2 * Real.pi : ℂ) * I)⁻¹ * I = (2 * Real.pi : ℂ)⁻¹ := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hI_ne, mul_one]
  linear_combination hmul -
    (∫ t in -T..T, g ⟨b, t⟩ * (⟨b, t⟩ - (1 : ℂ))⁻¹) * hIinv +
    (∫ t in -T..T, g ⟨a, t⟩ * (⟨a, t⟩ - (1 : ℂ))⁻¹) * hIinv

/-- Finite staircase contour integral `(2πi)⁻¹ ∫_{Γ(k₀, K)} F(s) ds` running from
`⟨σ K, -2^K⟩` up to `⟨σ K, 2^K⟩`. -/
def staircaseInt (σ : ℕ → ℝ) (k₀ K : ℕ) (F : ℂ → ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ k₀..(2 : ℝ) ^ k₀, F ⟨σ k₀, t⟩) +
  ∑ k ∈ Finset.Ioc k₀ K, (
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k, F ⟨σ k, t⟩) +
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1), F ⟨σ k, t⟩) +
    ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, F ⟨x, (2 : ℝ) ^ (k - 1)⟩) -
    ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, F ⟨x, -(2 : ℝ) ^ (k - 1)⟩))

lemma staircaseInt_succ (σ : ℕ → ℝ) {k₀ K : ℕ} (hK : k₀ ≤ K) (F : ℂ → ℂ) :
    staircaseInt σ k₀ (K + 1) F = staircaseInt σ k₀ K F +
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (2 : ℝ) ^ K..(2 : ℝ) ^ (K + 1), F ⟨σ (K + 1), t⟩) +
       ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ (K + 1)..-(2 : ℝ) ^ K, F ⟨σ (K + 1), t⟩) +
       ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ K..σ (K + 1), F ⟨x, (2 : ℝ) ^ K⟩) -
       ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ K..σ (K + 1), F ⟨x, -(2 : ℝ) ^ K⟩)) := by
  unfold staircaseInt
  have hIoc : Finset.Ioc k₀ (K + 1) = insert (K + 1) (Finset.Ioc k₀ K) := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  have hnotmem : K + 1 ∉ Finset.Ioc k₀ K := by simp
  rw [hIoc, Finset.sum_insert hnotmem]
  simp only [Nat.add_sub_cancel]
  ring

/-- Shift a vertical integral at `Re s = 2` of `g(s) * (L_reg(s) - c_pole * (s - 1)⁻¹)` to the
finite staircase `Γ(k₀, K)` inside the zero-free region. -/
lemma staircase_shift_from_two {σ : ℕ → ℝ} (hσ_mono : ∀ k, σ k ≤ σ (k + 1))
    (hσ_lt : ∀ k, σ k < 1) {k₀ K : ℕ} (hK : k₀ ≤ K)
    {g L_reg : ℂ → ℂ} (c_pole : ℂ)
    (hd_center : ∀ s : ℂ, σ k₀ ≤ s.re → s.re ≤ 2 → |s.im| ≤ (2 : ℝ) ^ k₀ →
      DifferentiableAt ℂ g s ∧ DifferentiableAt ℂ L_reg s)
    (hd_outer : ∀ k : ℕ, k₀ < k → k ≤ K → ∀ s : ℂ, σ k ≤ s.re → s.re ≤ 2 →
      (2 : ℝ) ^ (k - 1) ≤ |s.im| → |s.im| ≤ (2 : ℝ) ^ k →
      DifferentiableAt ℂ g s ∧ DifferentiableAt ℂ L_reg s) :
    let F : ℂ → ℂ := fun s => g s * (L_reg s - c_pole * (s - 1)⁻¹)
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K, F ⟨2, t⟩) + c_pole * g 1 =
      staircaseInt σ k₀ K F +
      ((2 * Real.pi : ℂ) * I)⁻¹ *
        ((∫ x in σ K..2, F ⟨x, (2 : ℝ) ^ K⟩) - (∫ x in σ K..2, F ⟨x, -(2 : ℝ) ^ K⟩)) := by
  intro F
  induction K, hK using Nat.le_induction with
  | base =>
    unfold staircaseInt
    simp only [Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty, add_zero]
    have hT : (0 : ℝ) < (2 : ℝ) ^ k₀ := by positivity
    have ha : σ k₀ < 1 := hσ_lt k₀
    have h1 := rect_shift_holo (a := σ k₀) (b := 2) (y₁ := -(2 : ℝ) ^ k₀) (y₂ := (2 : ℝ) ^ k₀)
      (by linarith) (by linarith) (f := fun s => g s * L_reg s)
      (fun s h1 h2 h3 h4 => by
        have h := hd_center s h1 h2 (abs_le.mpr ⟨h3, h4⟩)
        exact h.1.mul h.2)
    have h2 := rect_shift_simple_pole (a := σ k₀) (b := 2) (T := (2 : ℝ) ^ k₀) ha (by norm_num) hT
      (g := g) (fun s h1 h2 h3 h4 => (hd_center s h1 h2 (abs_le.mpr ⟨h3, h4⟩)).1)
    -- Split `F s = g s * L_reg s - c_pole * (g s * (s - 1)⁻¹)` on each of the 4 edges!
    have hcont_gl_v : ∀ x : ℝ, σ k₀ ≤ x → x ≤ 2 →
        ContinuousOn (fun t : ℝ => g ⟨x, t⟩ * L_reg ⟨x, t⟩) (Set.uIcc (-(2 : ℝ) ^ k₀) ((2 : ℝ) ^ k₀)) := by
      intro x hx1 hx2 t ht
      rw [Set.uIcc_of_le (by linarith : -(2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ k₀)] at ht
      have hd := hd_center ⟨x, t⟩ hx1 hx2 (abs_le.mpr ht)
      exact (hd.1.mul hd.2).continuousAt.comp (continuous_mk_im x).continuousAt |>.continuousWithinAt
    have hcont_gp_v : ∀ x : ℝ, σ k₀ ≤ x → x ≤ 2 → x ≠ 1 →
        ContinuousOn (fun t : ℝ => c_pole * (g ⟨x, t⟩ * (⟨x, t⟩ - (1 : ℂ))⁻¹))
          (Set.uIcc (-(2 : ℝ) ^ k₀) ((2 : ℝ) ^ k₀)) := by
      intro x hx1 hx2 hne t ht
      rw [Set.uIcc_of_le (by linarith : -(2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ k₀)] at ht
      have hd := (hd_center ⟨x, t⟩ hx1 hx2 (abs_le.mpr ht)).1
      have hnz : (⟨x, t⟩ - (1 : ℂ)) ≠ 0 := fun h => hne (by have := congrArg Complex.re h; simp at this; linarith)
      have hci : ContinuousAt (fun s : ℂ => c_pole * (g s * (s - 1)⁻¹)) ⟨x, t⟩ :=
        continuousAt_const.mul (hd.continuousAt.mul ((continuousAt_id.sub continuousAt_const).inv₀ hnz))
      exact (hci.comp (continuous_mk_im x).continuousAt).continuousWithinAt
    have hcont_gl_h : ∀ y : ℝ, |y| = (2 : ℝ) ^ k₀ →
        ContinuousOn (fun x : ℝ => g ⟨x, y⟩ * L_reg ⟨x, y⟩) (Set.uIcc (σ k₀) 2) := by
      intro y hy x hx
      rw [Set.uIcc_of_le (by linarith : σ k₀ ≤ 2)] at hx
      have hd := hd_center ⟨x, y⟩ hx.1 hx.2 hy.le
      exact (continuousAt_comp_mk_re (hd.1.mul hd.2).continuousAt).continuousWithinAt
    have hcont_gp_h : ∀ y : ℝ, |y| = (2 : ℝ) ^ k₀ →
        ContinuousOn (fun x : ℝ => c_pole * (g ⟨x, y⟩ * (⟨x, y⟩ - (1 : ℂ))⁻¹)) (Set.uIcc (σ k₀) 2) := by
      intro y hy x hx
      rw [Set.uIcc_of_le (by linarith : σ k₀ ≤ 2)] at hx
      have hd := (hd_center ⟨x, y⟩ hx.1 hx.2 hy.le).1
      have hnz : (⟨x, y⟩ - (1 : ℂ)) ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; rw [this, abs_zero] at hy; linarith
      have hci : ContinuousAt (fun s : ℂ => c_pole * (g s * (s - 1)⁻¹)) ⟨x, y⟩ :=
        continuousAt_const.mul (hd.continuousAt.mul ((continuousAt_id.sub continuousAt_const).inv₀ hnz))
      exact (continuousAt_comp_mk_re hci).continuousWithinAt
    have hF_split : ∀ s : ℂ, F s = g s * L_reg s - c_pole * (g s * (s - 1)⁻¹) := fun s => by
      simp only [F]; ring
    simp_rw [hF_split]
    rw [intervalIntegral.integral_sub (hcont_gl_v 2 (by linarith) le_rfl).intervalIntegrable
          (hcont_gp_v 2 (by linarith) le_rfl (by norm_num)).intervalIntegrable,
        intervalIntegral.integral_sub (hcont_gl_v (σ k₀) le_rfl (by linarith)).intervalIntegrable
          (hcont_gp_v (σ k₀) le_rfl (by linarith) ha.ne).intervalIntegrable,
        intervalIntegral.integral_sub (hcont_gl_h ((2 : ℝ) ^ k₀) (abs_of_pos hT)).intervalIntegrable
          (hcont_gp_h ((2 : ℝ) ^ k₀) (abs_of_pos hT)).intervalIntegrable,
        intervalIntegral.integral_sub (hcont_gl_h (-(2 : ℝ) ^ k₀) (by simp [abs_of_pos hT])).intervalIntegrable
          (hcont_gp_h (-(2 : ℝ) ^ k₀) (by simp [abs_of_pos hT])).intervalIntegrable,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linear_combination h1 - c_pole * h2
  | succ n hn ih =>
    have hih := ih (fun k hk1 hk2 => hd_outer k hk1 (Nat.le_succ_of_le hk2))
    have hσ_le : σ n ≤ σ (n + 1) := hσ_mono n
    have hσn_lt : σ n < 1 := hσ_lt n
    have hσn1_lt : σ (n + 1) < 1 := hσ_lt (n + 1)
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h2n_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; linarith
    have hF_diff : ∀ s : ℂ, σ (n + 1) ≤ s.re → s.re ≤ 2 →
        (2 : ℝ) ^ n ≤ |s.im| → |s.im| ≤ (2 : ℝ) ^ (n + 1) → DifferentiableAt ℂ F s := by
      intro s h1 h2 h3 h4
      have hd := hd_outer (n + 1) (by omega) le_rfl s h1 h2 (by simpa using h3) h4
      have hnz : s - 1 ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; rw [this, abs_zero] at h3; linarith
      exact hd.1.mul (hd.2.sub ((differentiableAt_const c_pole).mul
        ((differentiableAt_id.sub (differentiableAt_const 1)).inv hnz)))
    -- Upper and lower rectangle shifts on `[σ (n + 1), 2] × [±2^n, ±2^(n+1)]`
    have hup := rect_shift_holo (a := σ (n + 1)) (b := 2)
      (y₁ := (2 : ℝ) ^ n) (y₂ := (2 : ℝ) ^ (n + 1)) (by linarith) h2n_le (f := F)
      (fun s h1 h2 h3 h4 => hF_diff s h1 h2 (by rw [abs_of_nonneg (by linarith)]; exact h3)
        (by rw [abs_of_nonneg (by linarith)]; exact h4))
    have hlo := rect_shift_holo (a := σ (n + 1)) (b := 2)
      (y₁ := -(2 : ℝ) ^ (n + 1)) (y₂ := -(2 : ℝ) ^ n) (by linarith) (by linarith) (f := F)
      (fun s h1 h2 h3 h4 => hF_diff s h1 h2
        (by rw [abs_of_nonpos (by linarith)]; linarith)
        (by rw [abs_of_nonpos (by linarith)]; linarith))
    -- Continuity of `F` on vertical `Re s = 2` and horizontal `Im s = ±2^n` for splitting intervals
    have hcont_F_v2 : ∀ (y₁ y₂ : ℝ), y₁ ≤ y₂ → -(2 : ℝ) ^ (n + 1) ≤ y₁ → y₂ ≤ (2 : ℝ) ^ (n + 1) →
        IntervalIntegrable (fun t : ℝ => F ⟨2, t⟩) volume y₁ y₂ := by
      intro y₁ y₂ hy hlo_y hhi_y
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le hy] at ht
      have hnz : (⟨2, t⟩ - (1 : ℂ)) ≠ 0 := fun h => by
        have := congrArg Complex.re h; norm_num at this
      have hd_gl : DifferentiableAt ℂ g ⟨2, t⟩ ∧ DifferentiableAt ℂ L_reg ⟨2, t⟩ := by
        by_cases hsmall : |t| ≤ (2 : ℝ) ^ k₀
        · exact hd_center ⟨2, t⟩ (by linarith [hσ_lt k₀]) le_rfl hsmall
        · push Not at hsmall
          -- Find unique `m ∈ Ioc k₀ (n + 1)` with `2^(m-1) ≤ |t| ≤ 2^m`
          have hex : ∃ m : ℕ, k₀ < m ∧ m ≤ n + 1 ∧ (2 : ℝ) ^ (m - 1) ≤ |t| ∧ |t| ≤ (2 : ℝ) ^ m := by
            have hle_top : |t| ≤ (2 : ℝ) ^ (n + 1) := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
            have hset : ∃ m : ℕ, |t| ≤ (2 : ℝ) ^ m := ⟨n + 1, hle_top⟩
            let m := Nat.find hset
            have hm_le : |t| ≤ (2 : ℝ) ^ m := Nat.find_spec hset
            have hm_le_n1 : m ≤ n + 1 := Nat.find_min' hset hle_top
            have hm_gt : k₀ < m := by
              by_contra hle; push Not at hle
              have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ k₀ :=
                pow_le_pow_right₀ (by norm_num) hle
              linarith
            have hm_prev : (2 : ℝ) ^ (m - 1) ≤ |t| := by
              have hlt : m - 1 < m := by omega
              have hnot := Nat.find_min hset hlt
              push Not at hnot; exact hnot.le
            exact ⟨m, hm_gt, hm_le_n1, hm_prev, hm_le⟩
          rcases hex with ⟨m, hm1, hm2, hm3, hm4⟩
          exact hd_outer m hm1 hm2 ⟨2, t⟩ (by linarith [hσ_lt m]) le_rfl hm3 hm4
      have hFd : DifferentiableAt ℂ F ⟨2, t⟩ :=
        hd_gl.1.mul (hd_gl.2.sub ((differentiableAt_const c_pole).mul
          ((differentiableAt_id.sub (differentiableAt_const 1)).inv hnz)))
      exact (hFd.continuousAt.comp (continuous_mk_im 2).continuousAt).continuousWithinAt
    have hcont_F_h : ∀ (y : ℝ), |y| = (2 : ℝ) ^ n →
        ∀ (x₁ x₂ : ℝ), σ n ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ 2 →
        IntervalIntegrable (fun x : ℝ => F ⟨x, y⟩) volume x₁ x₂ := by
      intro y hy x₁ x₂ hx1 hxx hx2
      refine ContinuousOn.intervalIntegrable fun x hx => ?_
      rw [Set.uIcc_of_le hxx] at hx
      have hnz : (⟨x, y⟩ - (1 : ℂ)) ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; rw [this, abs_zero] at hy; linarith
      have hd_gl : DifferentiableAt ℂ g ⟨x, y⟩ ∧ DifferentiableAt ℂ L_reg ⟨x, y⟩ := by
        by_cases hnk : n = k₀
        · subst hnk; exact hd_center ⟨x, y⟩ (hx1.trans hx.1) (hx.2.trans hx2) hy.le
        · exact hd_outer n (by omega) (by omega) ⟨x, y⟩ (hx1.trans hx.1) (hx.2.trans hx2)
            (by rw [hy]; exact pow_le_pow_right₀ (by norm_num) (by omega)) hy.le
      have hFd : DifferentiableAt ℂ F ⟨x, y⟩ :=
        hd_gl.1.mul (hd_gl.2.sub ((differentiableAt_const c_pole).mul
          ((differentiableAt_id.sub (differentiableAt_const 1)).inv hnz)))
      exact (continuousAt_comp_mk_re hFd.continuousAt).continuousWithinAt
    have hv_split : ∫ t in -(2 : ℝ) ^ (n + 1)..(2 : ℝ) ^ (n + 1), F ⟨2, t⟩ =
        (∫ t in -(2 : ℝ) ^ (n + 1)..-(2 : ℝ) ^ n, F ⟨2, t⟩) +
        (∫ t in -(2 : ℝ) ^ n..(2 : ℝ) ^ n, F ⟨2, t⟩) +
        (∫ t in (2 : ℝ) ^ n..(2 : ℝ) ^ (n + 1), F ⟨2, t⟩) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_F_v2 (-(2 : ℝ) ^ (n + 1)) (-(2 : ℝ) ^ n) (by linarith) le_rfl (by linarith))
        (hcont_F_v2 (-(2 : ℝ) ^ n) ((2 : ℝ) ^ n) (by linarith) (by linarith) (by linarith))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_F_v2 (-(2 : ℝ) ^ (n + 1)) ((2 : ℝ) ^ n) (by linarith) le_rfl (by linarith))
        (hcont_F_v2 ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) h2n_le (by linarith) le_rfl)
      rw [← h2, ← h1]
    have hh_pos : ∫ x in σ n..2, F ⟨x, (2 : ℝ) ^ n⟩ =
        (∫ x in σ n..σ (n + 1), F ⟨x, (2 : ℝ) ^ n⟩) + (∫ x in σ (n + 1)..2, F ⟨x, (2 : ℝ) ^ n⟩) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_F_h ((2 : ℝ) ^ n) (abs_of_pos h2n_pos) (σ n) (σ (n + 1)) le_rfl hσ_le (by linarith))
        (hcont_F_h ((2 : ℝ) ^ n) (abs_of_pos h2n_pos) (σ (n + 1)) 2 hσ_le (by linarith) le_rfl)).symm
    have hh_neg : ∫ x in σ n..2, F ⟨x, -(2 : ℝ) ^ n⟩ =
        (∫ x in σ n..σ (n + 1), F ⟨x, -(2 : ℝ) ^ n⟩) + (∫ x in σ (n + 1)..2, F ⟨x, -(2 : ℝ) ^ n⟩) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_F_h (-(2 : ℝ) ^ n) (by simp [abs_of_pos h2n_pos]) (σ n) (σ (n + 1)) le_rfl hσ_le (by linarith))
        (hcont_F_h (-(2 : ℝ) ^ n) (by simp [abs_of_pos h2n_pos]) (σ (n + 1)) 2 hσ_le (by linarith) le_rfl)).symm
    rw [staircaseInt_succ σ hn F, hv_split]
    linear_combination hih + hup + hlo +
      ((2 * Real.pi : ℂ) * I)⁻¹ * hh_pos - ((2 * Real.pi : ℂ) * I)⁻¹ * hh_neg

/-- Shift a staircase integral `staircaseInt σ k₀ K F` left to the critical line `Re s = 1/2`
for any `F` holomorphic on the strip `[1/2, σ_k] × [-2^k, 2^k]`. -/
lemma staircase_shift_to_half {σ : ℕ → ℝ} (hσ_mono : ∀ k, σ k ≤ σ (k + 1))
    (hσ_ge : ∀ k, 1 / 2 ≤ σ k) (hσ_lt : ∀ k, σ k < 1) {k₀ K : ℕ} (hK : k₀ ≤ K) {F : ℂ → ℂ}
    (hd : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → DifferentiableAt ℂ F s) :
    staircaseInt σ k₀ K F =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K, F ⟨1 / 2, t⟩) +
      ((2 * Real.pi : ℂ) * I)⁻¹ *
        ((∫ x in (1 / 2 : ℝ)..σ K, F ⟨x, (2 : ℝ) ^ K⟩) -
         (∫ x in (1 / 2 : ℝ)..σ K, F ⟨x, -(2 : ℝ) ^ K⟩)) := by
  induction K, hK using Nat.le_induction with
  | base =>
    unfold staircaseInt
    simp only [Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty, add_zero]
    have h0 := rect_shift_holo (a := 1 / 2) (b := σ k₀)
      (y₁ := -(2 : ℝ) ^ k₀) (y₂ := (2 : ℝ) ^ k₀) (hσ_ge k₀)
      (by linarith [show (0 : ℝ) < (2 : ℝ) ^ k₀ by positivity]) (f := F)
      (fun s h1 h2 _ _ => hd s h1 (lt_of_le_of_lt h2 (hσ_lt k₀)))
    linear_combination h0
  | succ n hn ih =>
    have hσ_le : σ n ≤ σ (n + 1) := hσ_mono n
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h2n_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; linarith
    have hup := rect_shift_holo (a := 1 / 2) (b := σ (n + 1))
      (y₁ := (2 : ℝ) ^ n) (y₂ := (2 : ℝ) ^ (n + 1)) (hσ_ge (n + 1)) h2n_le (f := F)
      (fun s h1 h2 _ _ => hd s h1 (lt_of_le_of_lt h2 (hσ_lt (n + 1))))
    have hlo := rect_shift_holo (a := 1 / 2) (b := σ (n + 1))
      (y₁ := -(2 : ℝ) ^ (n + 1)) (y₂ := -(2 : ℝ) ^ n) (hσ_ge (n + 1)) (by linarith) (f := F)
      (fun s h1 h2 _ _ => hd s h1 (lt_of_le_of_lt h2 (hσ_lt (n + 1))))
    have hcont_v : ∀ y₁ y₂ : ℝ, IntervalIntegrable (fun t : ℝ => F ⟨1 / 2, t⟩) volume y₁ y₂ := fun y₁ y₂ =>
      ContinuousOn.intervalIntegrable fun t _ =>
        ((hd ⟨1 / 2, t⟩ le_rfl (by norm_num)).continuousAt.comp (continuous_mk_im (1 / 2)).continuousAt).continuousWithinAt
    have hcont_h : ∀ (y x₁ x₂ : ℝ), 1 / 2 ≤ x₁ → x₁ ≤ x₂ → x₂ < 1 →
        IntervalIntegrable (fun x : ℝ => F ⟨x, y⟩) volume x₁ x₂ := fun y x₁ x₂ h1 h2 h3 =>
      ContinuousOn.intervalIntegrable fun x hx => by
        rw [Set.uIcc_of_le h2] at hx
        exact (continuousAt_comp_mk_re (hd ⟨x, y⟩ (h1.trans hx.1) (lt_of_le_of_lt hx.2 h3)).continuousAt).continuousWithinAt
    have hv_split : ∫ t in -(2 : ℝ) ^ (n + 1)..(2 : ℝ) ^ (n + 1), F ⟨1 / 2, t⟩ =
        (∫ t in -(2 : ℝ) ^ (n + 1)..-(2 : ℝ) ^ n, F ⟨1 / 2, t⟩) +
        (∫ t in -(2 : ℝ) ^ n..(2 : ℝ) ^ n, F ⟨1 / 2, t⟩) +
        (∫ t in (2 : ℝ) ^ n..(2 : ℝ) ^ (n + 1), F ⟨1 / 2, t⟩) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_v (-(2 : ℝ) ^ (n + 1)) (-(2 : ℝ) ^ n)) (hcont_v (-(2 : ℝ) ^ n) ((2 : ℝ) ^ n))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_v (-(2 : ℝ) ^ (n + 1)) ((2 : ℝ) ^ n)) (hcont_v ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)))
      rw [← h2, ← h1]
    have hh_pos : ∫ x in (1 / 2 : ℝ)..σ (n + 1), F ⟨x, (2 : ℝ) ^ n⟩ =
        (∫ x in (1 / 2 : ℝ)..σ n, F ⟨x, (2 : ℝ) ^ n⟩) + (∫ x in σ n..σ (n + 1), F ⟨x, (2 : ℝ) ^ n⟩) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_h ((2 : ℝ) ^ n) (1 / 2) (σ n) le_rfl (hσ_ge n) (hσ_lt n))
        (hcont_h ((2 : ℝ) ^ n) (σ n) (σ (n + 1)) (hσ_ge n) hσ_le (hσ_lt (n + 1)))).symm
    have hh_neg : ∫ x in (1 / 2 : ℝ)..σ (n + 1), F ⟨x, -(2 : ℝ) ^ n⟩ =
        (∫ x in (1 / 2 : ℝ)..σ n, F ⟨x, -(2 : ℝ) ^ n⟩) + (∫ x in σ n..σ (n + 1), F ⟨x, -(2 : ℝ) ^ n⟩) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_h (-(2 : ℝ) ^ n) (1 / 2) (σ n) le_rfl (hσ_ge n) (hσ_lt n))
        (hcont_h (-(2 : ℝ) ^ n) (σ n) (σ (n + 1)) (hσ_ge n) hσ_le (hσ_lt (n + 1)))).symm
    rw [staircaseInt_succ σ hn F, hv_split]
    linear_combination ih + hup + hlo -
      ((2 * Real.pi : ℂ) * I)⁻¹ * hh_pos + ((2 * Real.pi : ℂ) * I)⁻¹ * hh_neg

/-- Untruncated Mellin transform `H_untrunc f s = ∫_{0}^{∞} f(u) u^(-s - 1) du`. -/
def H_untrunc (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), f u * (u : ℂ) ^ (-s - 1)

/-- Mellin tail `T_tail f X s = ∫_{X}^{∞} f(u) u^(-s - 1) du`. -/
def T_tail (f : ℝ → ℂ) (X : ℝ) (s : ℂ) : ℂ :=
  ∫ u in Ioi X, f u * (u : ℂ) ^ (-s - 1)

/-- Plancherel `L^2` bound stated directly for `T_tail f X ⟨α, t⟩` with explicit `α`. -/
lemma plancherel_T_tail_le {f : ℝ → ℂ} {X M : ℝ} (α : ℝ) (hX : 0 < X) (hα : 0 < α)
    (hmeas : Measurable f) (hbound : ∀ u > X, ‖f u‖ ≤ M) :
    Integrable (fun t : ℝ => ‖T_tail f X ⟨α, t⟩‖ ^ 2) ∧
    ∫ t : ℝ, ‖T_tail f X ⟨α, t⟩‖ ^ 2 ≤ (Real.pi / α) * M ^ 2 * X ^ (-2 * α) :=
  plancherel_mellin_tail_le (α := α) hX hα hmeas hbound

/-- Exact splitting `H_mellin (1_{(0, X)} f) s = H_untrunc f s - T_tail f X s` on `0 < s.re`. -/
lemma H_mellin_trunc_eq_sub_tail {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {f : ℝ → ℂ}
    (d : CarryFactorData χ f) {X : ℝ} (hX : 0 < X) {s : ℂ} (hs : 0 < s.re) :
    H_mellin (Set.indicator (Ioo 0 X) f) s = H_untrunc f s - T_tail f X s := by
  unfold H_mellin H_untrunc T_tail
  have h1 : ∫ u in Ioi (0 : ℝ), Set.indicator (Ioo 0 X) f u * (u : ℂ) ^ (-s - 1) =
      ∫ u in Ioc (0 : ℝ) X, f u * (u : ℂ) ^ (-s - 1) := by
    have hmul : (fun u : ℝ => Set.indicator (Ioo 0 X) f u * (u : ℂ) ^ (-s - 1)) =
        Set.indicator (Ioo 0 X) (fun u : ℝ => f u * (u : ℂ) ^ (-s - 1)) := by
      ext u; by_cases hu : u ∈ Ioo 0 X <;> simp [hu]
    rw [hmul, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hint_full : IntegrableOn (fun u : ℝ => f u * (u : ℂ) ^ (-s - 1)) (Ioi 0) := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 d.u₀ ∪ Ioi d.u₀ := (Ioc_union_Ioi_eq_Ioi d.hu₀_pos.le).symm
    rw [hunion, integrableOn_union]
    refine ⟨?_, (differentiableAt_integral_cpow_Ioi d.hB_pos.le d.hu₀_pos d.hmeas (fun u _ => d.hbd u) hs).1⟩
    have h0 : IntegrableOn (fun _ : ℝ => (0 : ℂ)) (Ioo 0 d.u₀) := integrableOn_zero
    exact (h0.congr_fun (fun u hu => by rw [d.hvanish u hu.2, zero_mul]) measurableSet_Ioo).congr_set_ae
      Ioo_ae_eq_Ioc.symm
  have hunionX : Ioi (0 : ℝ) = Ioc 0 X ∪ Ioi X := (Ioc_union_Ioi_eq_Ioi hX.le).symm
  have hsplit : ∫ u in Ioi (0 : ℝ), f u * (u : ℂ) ^ (-s - 1) =
      (∫ u in Ioc (0 : ℝ) X, f u * (u : ℂ) ^ (-s - 1)) +
      (∫ u in Ioi X, f u * (u : ℂ) ^ (-s - 1)) := by
    rw [hunionX, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_full.mono_set (by rw [hunionX]; exact Set.subset_union_left))
      (hint_full.mono_set (by rw [hunionX]; exact Set.subset_union_right))]
  rw [h1, hsplit]; ring

/-- Holomorphic product `h_carry χ d s = A(s) * (L'(s, χ) + L(s, χ) * G_arch χ s)` on `0 < s.re < 1`. -/
def h_carry {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {f : ℝ → ℂ}
    (d : CarryFactorData χ f) (s : ℂ) : ℂ :=
  d.A s * (deriv (DirichletCharacter.LFunction χ) s + DirichletCharacter.LFunction χ s * G_arch χ s)

/-- Schwarz-reflected holomorphic product `h_carry_tilde χ d s = -star (h_carry χ d (1 - star s))`. -/
def h_carry_tilde {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {f : ℝ → ℂ}
    (d : CarryFactorData χ f) (s : ℂ) : ℂ :=
  -star (h_carry χ d (1 - star s))

lemma differentiableAt_h_carry {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {f : ℝ → ℂ}
    (d : CarryFactorData χ f) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    DifferentiableAt ℂ (h_carry χ d) s := by
  have hs_ne1 : s ≠ 1 := fun h => by rw [h, one_re] at h1; exact lt_irrefl 1 h1
  have hL_open : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) ({z : ℂ | z ≠ 1}) :=
    fun z hz => (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt
  have hLd : DifferentiableAt ℂ (deriv (DirichletCharacter.LFunction χ)) s :=
    (hL_open.deriv isOpen_ne).differentiableAt (isOpen_ne.mem_nhds hs_ne1)
  have hL : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) s :=
    DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hs_ne1)
  exact (d.hA_diff s h0).mul (hLd.add (hL.mul (differentiableAt_G_arch χ h0)))

lemma differentiableAt_h_carry_tilde {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {f : ℝ → ℂ}
    (d : CarryFactorData χ f) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    DifferentiableAt ℂ (h_carry_tilde χ d) s := by
  have hd : DifferentiableAt ℂ (h_carry χ d) (1 - star s) :=
    differentiableAt_h_carry χ d (by simp; linarith) (by simp; linarith)
  exact (hasDerivAt_star_comp_one_sub_star hd.hasDerivAt).neg.differentiableAt

lemma h_carry_eq_mul_Λ_logDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {f : ℝ → ℂ}
    (d : CarryFactorData χ f) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hLne : DirichletCharacter.LFunction χ s ≠ 0) :
    h_carry χ d s = H_untrunc f s * Λ_logDeriv χ s := by
  have hs_ne1 : s ≠ 1 := fun h => by rw [h, one_re] at h1; exact lt_irrefl 1 h1
  rw [h_carry, H_untrunc, d.hfactor s h0 (fun _ => hs_ne1),
    Λ_logDeriv_eq χ h0 (Or.inl hs_ne1) hLne, logDeriv_apply]
  field_simp [hLne]; ring

lemma h_carry_tilde_eq_mul_Λ_logDeriv {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : (q = 1 ∧ χ = 1) ∨ (χ.IsPrimitive ∧ χ ≠ 1))
    {f : ℝ → ℂ} (d : CarryFactorData χ f) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hLne : DirichletCharacter.LFunction χ s ≠ 0) :
    h_carry_tilde χ d s = star (H_untrunc f (1 - star s)) * Λ_logDeriv χ s := by
  have hprim' : χ.IsPrimitive := by
    rcases hprim with ⟨rfl, rfl⟩ | ⟨hp, _⟩
    · exact DirichletCharacter.isPrimitive_one_level_one
    · exact hp
  have hfe := Λ_logDeriv_functional_eq hprim' h0 h1 hLne
  rw [h_carry_tilde, h_carry_eq_mul_Λ_logDeriv χ d (by simp; linarith) (by simp; linarith) hfe.1,
    hfe.2, star_mul', star_neg, star_star]
  ring

/-- Exact cancellation on `Re s = 1 / 2`: `star (h_carry_tilde χ d ⟨1/2, t⟩) = -h_carry χ d ⟨1/2, t⟩`. -/
lemma star_h_carry_tilde_half {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {f : ℝ → ℂ}
    (d : CarryFactorData χ f) (t : ℝ) :
    star (h_carry_tilde χ d ⟨1 / 2, t⟩) = -h_carry χ d ⟨1 / 2, t⟩ := by
  have hhalf : (1 : ℂ) - star (⟨1 / 2, t⟩ : ℂ) = ⟨1 / 2, t⟩ := by
    apply Complex.ext <;> simp; norm_num
  rw [h_carry_tilde, hhalf, star_neg, star_star]

/-- AM-GM integral inequality: bounds `‖∫_S F t * G t‖` directly from `∫_S ‖F‖²` and `∫_S ‖G‖²`
with zero `Lp` or `Real.sqrt` overhead. -/
lemma norm_integral_mul_le_amgm {S : Set ℝ} {F G : ℝ → ℂ} {A B lam : ℝ}
    (hlam : 0 < lam)
    (hF_int : IntegrableOn (fun t => ‖F t‖ ^ 2) S)
    (hG_int : IntegrableOn (fun t => ‖G t‖ ^ 2) S)
    (hF_bd : ∫ t in S, ‖F t‖ ^ 2 ≤ A)
    (hG_bd : ∫ t in S, ‖G t‖ ^ 2 ≤ B) :
    ‖∫ t in S, F t * G t‖ ≤ (lam / 2) * A + (1 / (2 * lam)) * B := by
  have hdom : IntegrableOn (fun t => (lam / 2) * ‖F t‖ ^ 2 + (1 / (2 * lam)) * ‖G t‖ ^ 2) S :=
    (hF_int.const_mul (lam / 2)).add (hG_int.const_mul (1 / (2 * lam)))
  have h1 : ‖∫ t in S, F t * G t‖ ≤
      ∫ t in S, ((lam / 2) * ‖F t‖ ^ 2 + (1 / (2 * lam)) * ‖G t‖ ^ 2) := by
    refine norm_integral_le_of_norm_le hdom (Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    have hsq : 0 ≤ (lam * ‖F t‖ - ‖G t‖) ^ 2 / (2 * lam) := by positivity
    have hident : (lam / 2) * ‖F t‖ ^ 2 + (1 / (2 * lam)) * ‖G t‖ ^ 2 - ‖F t‖ * ‖G t‖ =
        (lam * ‖F t‖ - ‖G t‖) ^ 2 / (2 * lam) := by field_simp [hlam.ne']; ring
    linarith
  rw [integral_add (hF_int.const_mul _) (hG_int.const_mul _),
    integral_const_mul, integral_const_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left hF_bd (show 0 ≤ lam / 2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hG_bd (show 0 ≤ 1 / (2 * lam) by positivity)
  linarith

/-- Elementary bound `((k : ℝ) + 10) ^ 3 ≤ C * (2 : ℝ) ^ (δ * (k : ℝ))` for any `δ > 0`. -/
lemma poly_cube_le_two_pow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ((k : ℝ) + 10) ^ 3 ≤ C * (2 : ℝ) ^ (δ * (k : ℝ)) := by
  let α : ℝ := δ * Real.log 2 / 3
  have hα : 0 < α := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let C : ℝ := (1 / α) ^ 3 * Real.exp (30 * α)
  refine ⟨C, by positivity, fun k => ?_⟩
  have h1 : α * ((k : ℝ) + 10) ≤ Real.exp (α * ((k : ℝ) + 10)) := by
    linarith [Real.add_one_le_exp (α * ((k : ℝ) + 10))]
  have h2 : (k : ℝ) + 10 ≤ (1 / α) * Real.exp (α * ((k : ℝ) + 10)) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hα]; linarith
  have h3 : ((k : ℝ) + 10) ^ 3 ≤ ((1 / α) * Real.exp (α * ((k : ℝ) + 10))) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h2 3
  calc ((k : ℝ) + 10) ^ 3
      ≤ ((1 / α) * Real.exp (α * ((k : ℝ) + 10))) ^ 3 := h3
    _ = (1 / α) ^ 3 * Real.exp (3 * (α * ((k : ℝ) + 10))) := by
        rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring
    _ = (1 / α) ^ 3 * (Real.exp (30 * α) * Real.exp (Real.log 2 * (δ * (k : ℝ)))) := by
        rw [← Real.exp_add]; congr 2; simp only [α]; ring
    _ = C * (2 : ℝ) ^ (δ * (k : ℝ)) := by
        rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; simp only [C]; ring

/-- Elementary finite geometric tail sum bound: for `0 ≤ r < 1` and `k₀ ≤ K`,
`∑ k ∈ Finset.Ioc k₀ K, r ^ k ≤ r ^ (k₀ + 1) / (1 - r)`. -/
lemma sum_Ioc_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k₀ K : ℕ) :
    ∑ k ∈ Finset.Ioc k₀ K, r ^ k ≤ r ^ (k₀ + 1) / (1 - r) := by
  by_cases hle : k₀ ≤ K
  · have hbij : ∑ k ∈ Finset.Ioc k₀ K, r ^ k =
        r ^ (k₀ + 1) * ∑ j ∈ Finset.range (K - k₀), r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - (k₀ + 1)) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Ioc] at ha hb; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨k₀ + 1 + j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        simp only [Finset.mem_Ioc] at hk
        rw [← pow_add]; congr 1; omega
    rw [hbij, geom_sum_eq hr1.ne]
    have h1 : (r ^ (K - k₀) - 1) / (r - 1) = (1 - r ^ (K - k₀)) / (1 - r) := by
      have : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
      have : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
      field_simp; ring
    rw [h1, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have hnn : 0 ≤ r ^ (K - k₀) := pow_nonneg hr0 _
    nlinarith [pow_nonneg hr0 (k₀ + 1)]
  · push Not at hle
    rw [Finset.Ioc_eq_empty_of_le hle.le, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 _) (by linarith)

/-- Pointwise bound on `T_tail f X s` for `0 < s.re` and `0 < X`: `‖T_tail f X s‖ ≤ B * X^(-s.re) / s.re`. -/
lemma norm_T_tail_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {f : ℝ → ℂ}
    (d : CarryFactorData χ f) {X : ℝ} (hX : 0 < X) {s : ℂ} (hs : 0 < s.re) :
    ‖T_tail f X s‖ ≤ d.B * X ^ (-s.re) / s.re := by
  unfold T_tail
  rw [mul_div_assoc, ← integral_rpow_neg_add_one_Ioi hX hs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((integrableOn_Ioi_rpow_of_lt (by linarith) hX).const_mul d.B) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu_pos : 0 < u := hX.trans hu
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
  have hre : (-s - 1).re = -(s.re + 1) := by simp; ring
  rw [hre]
  exact mul_le_mul_of_nonneg_right (d.hbd u) (Real.rpow_nonneg hu_pos.le _)

/-- Uniform bound on `‖G_arch χ s‖` on `0 < s.re ≤ 2`, `2 ≤ |s.im|`:
`‖G_arch χ s‖ ≤ C_G * (1 + Real.log |s.im| + 1 / s.re)`. -/
lemma norm_G_arch_abel_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (h0 : 0 < s.re) (h2 : s.re ≤ 2) (ht : 2 ≤ |s.im|) :
    ‖G_arch χ s‖ ≤ (Real.eulerMascheroniConstant + 16 + |Real.log q| + |Real.log Real.pi|) *
      (1 + Real.log |s.im| + 1 / s.re) := by
  unfold G_arch
  set w : ℂ := (s + (if χ.Even then (0 : ℂ) else 1)) / 2
  have hrew : ((Real.log q / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * (Complex.digamma w - (Real.log Real.pi : ℂ)) =
      ((Real.log q / 2 - Real.log Real.pi / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * Complex.digamma w := by
    push_cast; ring
  rw [hrew]
  have hw_re : s.re / 2 ≤ w.re := by
    simp only [w]
    split_ifs
    · simp
    · simp; linarith
  have hw_pos : 0 < w.re := by linarith
  have hw_norm : ‖w‖ ≤ 2 * |s.im| := by
    have hs_le : ‖s‖ ≤ 2 * |s.im| := by
      have := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_pos h0] at this; linarith
    have hnum : ‖s + (if χ.Even then (0 : ℂ) else 1)‖ ≤ 3 * |s.im| := by
      refine (norm_add_le _ _).trans ?_
      have : ‖if χ.Even then (0 : ℂ) else 1‖ ≤ 1 := by split_ifs <;> simp
      linarith
    simp only [w, norm_div, Complex.norm_ofNat]
    linarith
  have hdg := norm_digamma_le hw_pos
  have hlog_le : Real.log (1 + ‖w‖) ≤ 2 + Real.log |s.im| := by
    have h1 : 1 + ‖w‖ ≤ Real.exp 2 * |s.im| := by
      have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (2 : ℝ); linarith
      nlinarith [norm_nonneg w]
    calc Real.log (1 + ‖w‖) ≤ Real.log (Real.exp 2 * |s.im|) :=
          Real.log_le_log (by positivity) h1
      _ = 2 + Real.log |s.im| := by rw [Real.log_mul (Real.exp_pos 2).ne' (by linarith), Real.log_exp]
  have hinv_le : 2 / w.re ≤ 4 / s.re := by
    have : 2 / w.re ≤ 2 / (s.re / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hw_re
    linarith
  have hdg_bd : ‖Complex.digamma w‖ ≤ (Real.eulerMascheroniConstant + 12) * (1 + Real.log |s.im| + 1 / s.re) := by
    have hL_ge : 1 ≤ 1 + Real.log |s.im| + 1 / s.re := by
      have := Real.log_nonneg (show 1 ≤ |s.im| by linarith)
      have : 0 < 1 / s.re := by positivity
      linarith
    have hlog_nn : 0 ≤ Real.log |s.im| := Real.log_nonneg (by linarith)
    have hinv_nn : 0 < 1 / s.re := by positivity
    have hγ : 0 < Real.eulerMascheroniConstant :=
      lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
    calc ‖Complex.digamma w‖
        ≤ Real.eulerMascheroniConstant + 4 + 2 / w.re + 4 * Real.log (1 + ‖w‖) := hdg
      _ ≤ Real.eulerMascheroniConstant + 12 + 4 * Real.log |s.im| + 4 * (1 / s.re) := by
          have : 4 / s.re = 4 * (1 / s.re) := by ring
          linarith
      _ ≤ (Real.eulerMascheroniConstant + 12) * (1 + Real.log |s.im| + 1 / s.re) := by nlinarith
  have hconst : ‖((Real.log q / 2 - Real.log Real.pi / 2 : ℝ) : ℂ)‖ ≤ |Real.log q| + |Real.log Real.pi| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have := abs_sub (Real.log q / 2) (Real.log Real.pi / 2)
    rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    linarith [abs_nonneg (Real.log q), abs_nonneg (Real.log Real.pi)]
  have hL_ge : 1 ≤ 1 + Real.log |s.im| + 1 / s.re := by
    have := Real.log_nonneg (show 1 ≤ |s.im| by linarith)
    have : 0 < 1 / s.re := by positivity
    linarith
  have htri : ‖((Real.log q / 2 - Real.log Real.pi / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * Complex.digamma w‖ ≤
      ‖((Real.log q / 2 - Real.log Real.pi / 2 : ℝ) : ℂ)‖ + (1 / 2 : ℝ) * ‖Complex.digamma w‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]; norm_num
  have hγ : 0 < Real.eulerMascheroniConstant :=
    lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
  calc _ ≤ (|Real.log q| + |Real.log Real.pi|) + (1 / 2 : ℝ) *
            ((Real.eulerMascheroniConstant + 12) * (1 + Real.log |s.im| + 1 / s.re)) := by linarith
    _ ≤ (|Real.log q| + |Real.log Real.pi|) * (1 + Real.log |s.im| + 1 / s.re) +
          (Real.eulerMascheroniConstant + 12) * (1 + Real.log |s.im| + 1 / s.re) := by
        nlinarith [abs_nonneg (Real.log q), abs_nonneg (Real.log Real.pi)]
    _ ≤ (Real.eulerMascheroniConstant + 16 + |Real.log q| + |Real.log Real.pi|) *
          (1 + Real.log |s.im| + 1 / s.re) := by nlinarith

/-- Truncated vertical integral at `Re s = 2` over `[-2^K, 2^K]` tends to `I_mellin χ g₁ g₂`
as `K → ∞` for any step profiles `g₁, g₂`. -/
lemma tendsto_I_mellin_trunc {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {g₁ g₂ : ℝ → ℂ} (hg₁ : IsStepProfile g₁) (hg₂ : IsStepProfile g₂) :
    Tendsto (fun K : ℕ => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K,
        H_mellin g₁ ⟨2, t⟩ * star (H_mellin g₂ (1 - star ⟨2, t⟩)) * Λ_logDeriv χ ⟨2, t⟩)
      atTop (𝓝 (I_mellin χ g₁ g₂)) := by
  unfold I_mellin
  have h1s : ∀ t : ℝ, (1 : ℂ) - star (⟨2, t⟩ : ℂ) = ⟨-1, t⟩ := fun t => by
    apply Complex.ext <;> simp; norm_num
  simp_rw [h1s]
  refine Tendsto.const_mul _ ?_
  -- Integrability of `t ↦ H_mellin g₁ ⟨2, t⟩ * star (H_mellin g₂ ⟨-1, t⟩) * Λ_logDeriv χ ⟨2, t⟩`
  obtain ⟨c, C_s, hc_pos, _, hC_pos, hstrip⟩ := dirichlet_zero_free_strip χ
  obtain ⟨C₁, hC₁_pos, hbd₁⟩ := hg₁.norm_H_mellin_le_strip 2 2
  obtain ⟨C₂, hC₂_pos, hbd₂⟩ := hg₂.norm_H_mellin_le_strip (-1) (-1)
  have hint_rpow : Integrable (fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ))) := by
    have hpos_int : IntegrableOn (fun t : ℝ => (1 + t) ^ (-(3 / 2 : ℝ))) (Ioi 0) := by
      have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hunion, integrableOn_union]
      constructor
      · refine (integrableOn_const (C := (1 : ℝ)) (hs := (measure_Ioc_lt_top (μ := volume)).ne)).mono' ?_ ?_
        · refine (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun t ht =>
            Or.inl (by show (1 : ℝ) + t ≠ 0; linarith [ht.1])).aestronglyMeasurable measurableSet_Ioc
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by norm_num)
      · refine (integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (by norm_num) zero_lt_one).mono' ?_ ?_
        · refine (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun t ht =>
            Or.inl (by show (1 : ℝ) + t ≠ 0; linarith [Set.mem_Ioi.mp ht])).aestronglyMeasurable measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht_pos : 0 < t := zero_lt_one.trans ht
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
          exact Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) (by norm_num)
    have hIoi : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ))) (Ioi 0) :=
      hpos_int.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
    have hIio : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ))) (Iio 0) := by
      have hmp := MeasureTheory.Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio (0 : ℝ) := by ext x; simp
      have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
        (s := Ioi (0 : ℝ))).mpr hIoi
      rw [hpre] at h1
      exact h1.congr_fun (fun t _ => by simp) measurableSet_Iio
    have hIic : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ))) (Iic 0) :=
      hIio.congr_set_ae Iio_ae_eq_Iic.symm
    have huniv : (Set.univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Set.Iic_union_Ioi).symm
    rw [← integrableOn_univ, huniv, integrableOn_union]
    exact ⟨hIic, hIoi⟩
  have hΦ_int : Integrable (fun t : ℝ =>
      H_mellin g₁ ⟨2, t⟩ * star (H_mellin g₂ ⟨-1, t⟩) * Λ_logDeriv χ ⟨2, t⟩) := by
    let M : ℝ := C₁ * C₂ * (C_s + 4) * 64
    refine (hint_rpow.const_mul M).mono' ?_ ?_
    · have hcont : Continuous (fun t : ℝ =>
          H_mellin g₁ ⟨2, t⟩ * star (H_mellin g₂ ⟨-1, t⟩) * Λ_logDeriv χ ⟨2, t⟩) := by
        refine ((hg₁.differentiable_H_mellin.continuous.comp (continuous_mk_im 2)).mul
          (continuous_star.comp (hg₂.differentiable_H_mellin.continuous.comp (continuous_mk_im (-1))))).mul ?_
        rw [continuous_iff_continuousAt]
        intro t
        have hre2 : 1 - c / Real.log (2 + |(⟨2, t⟩ : ℂ).im|) ≤ (⟨2, t⟩ : ℂ).re := by
          have hlog : 0 < Real.log (2 + |t|) := Real.log_pos (by linarith [abs_nonneg t])
          have hdiv : 0 < c / Real.log (2 + |t|) := div_pos hc_pos hlog
          simp only; linarith
        have hst := hstrip ⟨2, t⟩ hre2 le_rfl
        have hne1 : (⟨2, t⟩ : ℂ) ≠ 1 := fun h => by
          have := congrArg Complex.re h; norm_num at this
        have hLne : DirichletCharacter.LFunction χ ⟨2, t⟩ ≠ 0 :=
          DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne1) (by norm_num)
        have hreg_eq : (fun u : ℝ => Λ_logDeriv χ ⟨2, u⟩) =
            fun u : ℝ => Λ_logDeriv_reg χ ⟨2, u⟩ - if χ = 1 then (⟨2, u⟩ - (1 : ℂ))⁻¹ else 0 := by
          ext u
          have hu_ne1 : (⟨2, u⟩ : ℂ) ≠ 1 := fun h => by
            have := congrArg Complex.re h; norm_num at this
          have hLu : DirichletCharacter.LFunction χ ⟨2, u⟩ ≠ 0 :=
            DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hu_ne1) (by norm_num)
          have hreg := Λ_logDeriv_reg_eq χ (show (0 : ℝ) < (⟨2, u⟩ : ℂ).re by norm_num) (Or.inl hu_ne1) hLu
          linear_combination -hreg
        rw [hreg_eq]
        refine (hst.2.1.continuousAt.comp (continuous_mk_im 2).continuousAt).sub ?_
        split_ifs
        · exact ((continuous_mk_im 2).continuousAt.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hne1)
        · exact continuousAt_const
      exact hcont.aestronglyMeasurable
    · filter_upwards with t
      have hre2 : 1 - c / Real.log (2 + |(⟨2, t⟩ : ℂ).im|) ≤ (⟨2, t⟩ : ℂ).re := by
        have hlog : 0 < Real.log (2 + |t|) := Real.log_pos (by linarith [abs_nonneg t])
        have hdiv : 0 < c / Real.log (2 + |t|) := div_pos hc_pos hlog
        simp only; linarith
      have hst := hstrip ⟨2, t⟩ hre2 le_rfl
      have hne1 : (⟨2, t⟩ : ℂ) ≠ 1 := fun h => by
        have := congrArg Complex.re h; norm_num at this
      have hLne : DirichletCharacter.LFunction χ ⟨2, t⟩ ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne1) (by norm_num)
      have hreg := Λ_logDeriv_reg_eq χ (show (0 : ℝ) < (⟨2, t⟩ : ℂ).re by norm_num) (Or.inl hne1) hLne
      have hΛ_eq : Λ_logDeriv χ ⟨2, t⟩ = Λ_logDeriv_reg χ ⟨2, t⟩ - if χ = 1 then (⟨2, t⟩ - (1 : ℂ))⁻¹ else 0 := by
        linear_combination -hreg
      have hinv1 : ‖if χ = 1 then (⟨2, t⟩ - (1 : ℂ))⁻¹ else (0 : ℂ)‖ ≤ 1 := by
        split_ifs
        · rw [norm_inv]; exact inv_le_one_of_one_le₀ (by
            have := Complex.re_le_norm (⟨2, t⟩ - (1 : ℂ)); norm_num at this; exact this)
        · simp
      have hlog_ge : 1 / 2 ≤ Real.log (2 + |t|) := by
        have h2 : Real.exp (1 / 2) ≤ 2 := by
          have h := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
          rw [abs_le] at h
          simp [Finset.sum_range_succ, Nat.factorial] at h
          norm_num at h; linarith [h.2]
        rw [← Real.log_exp (1 / 2)]
        exact Real.log_le_log (Real.exp_pos _) (by linarith [abs_nonneg t])
      have hΛ_bd : ‖Λ_logDeriv χ ⟨2, t⟩‖ ≤ (C_s + 4) * (Real.log (2 + |t|)) ^ 2 := by
        rw [hΛ_eq]
        have h1_le : 1 ≤ 4 * (Real.log (2 + |t|)) ^ 2 := by nlinarith
        calc ‖Λ_logDeriv_reg χ ⟨2, t⟩ - if χ = 1 then (⟨2, t⟩ - (1 : ℂ))⁻¹ else 0‖
            ≤ ‖Λ_logDeriv_reg χ ⟨2, t⟩‖ + ‖if χ = 1 then (⟨2, t⟩ - (1 : ℂ))⁻¹ else (0 : ℂ)‖ :=
              norm_sub_le _ _
          _ ≤ C_s * (Real.log (2 + |t|)) ^ 2 + 1 := add_le_add hst.2.2 hinv1
          _ ≤ (C_s + 4) * (Real.log (2 + |t|)) ^ 2 := by linarith
      have hlog_pow : Real.log (2 + |t|) ≤ 8 * (1 + |t|) ^ (1 / 4 : ℝ) := by
        have hpos : 0 < 2 + |t| := by positivity
        have h1 : (1 / 4 : ℝ) * Real.log (2 + |t|) ≤ Real.exp ((1 / 4 : ℝ) * Real.log (2 + |t|)) := by
          linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * Real.log (2 + |t|))]
        rw [mul_comm, ← Real.rpow_def_of_pos hpos] at h1
        have h2 : (2 + |t|) ^ (1 / 4 : ℝ) ≤ (2 * (1 + |t|)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hpos.le (by linarith [abs_nonneg t]) (by norm_num)
        have h3 : (2 * (1 + |t|)) ^ (1 / 4 : ℝ) ≤ 2 * (1 + |t|) ^ (1 / 4 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
          calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        linarith
      have hlog_sq : (Real.log (2 + |t|)) ^ 2 ≤ 64 * (1 + |t|) ^ (1 / 2 : ℝ) := by
        have hnn : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
        calc (Real.log (2 + |t|)) ^ 2 ≤ (8 * (1 + |t|) ^ (1 / 4 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hnn hlog_pow 2
          _ = 64 * ((1 + |t|) ^ (1 / 4 : ℝ) * (1 + |t|) ^ (1 / 4 : ℝ)) := by ring
          _ = 64 * (1 + |t|) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + |t|)]; norm_num
      have h1 := hbd₁ ⟨2, t⟩ le_rfl le_rfl
      have h2 := hbd₂ ⟨-1, t⟩ le_rfl le_rfl
      have hpos1 : 0 < 1 + |t| := by positivity
      have hpow_comb : (1 + |t|) ^ (1 / 2 : ℝ) / ((1 + |t|) * (1 + |t|)) = (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
        rw [← sq, ← Real.rpow_natCast (1 + |t|) 2, ← Real.rpow_sub hpos1]; norm_num
      rw [norm_mul, norm_mul, norm_star]
      calc ‖H_mellin g₁ ⟨2, t⟩‖ * ‖H_mellin g₂ ⟨-1, t⟩‖ * ‖Λ_logDeriv χ ⟨2, t⟩‖
          ≤ (C₁ / (1 + |t|)) * (C₂ / (1 + |t|)) * ((C_s + 4) * (64 * (1 + |t|) ^ (1 / 2 : ℝ))) := by
            refine mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
              (hΛ_bd.trans (mul_le_mul_of_nonneg_left hlog_sq (by positivity))) (norm_nonneg _) (by positivity)
        _ = (C₁ * C₂ * (C_s + 4) * 64) * ((1 + |t|) ^ (1 / 2 : ℝ) / ((1 + |t|) * (1 + |t|))) := by
            field_simp [hpos1.ne']
        _ = M * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by simp only [M, hpow_comb]
  have h2K_top : Tendsto (fun K : ℕ => (2 : ℝ) ^ K) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h2K_bot : Tendsto (fun K : ℕ => -(2 : ℝ) ^ K) atTop atBot :=
    tendsto_neg_atTop_atBot.comp h2K_top
  exact MeasureTheory.intervalIntegral_tendsto_integral hΦ_int h2K_bot h2K_top

/-- Elementary log bound on dyadic heights: `Real.log (2 + |t|) ≤ (k : ℝ) + 10` for `|t| ≤ 2^k`. -/
lemma log_two_add_abs_le_dyadic {k : ℕ} {t : ℝ} (ht : |t| ≤ (2 : ℝ) ^ k) :
    Real.log (2 + |t|) ≤ (k : ℝ) + 10 := by
  have h1 : 2 + |t| ≤ (2 : ℝ) ^ (k + 2) := by
    have hpow : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by rw [pow_add]; ring
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc Real.log (2 + |t|) ≤ Real.log ((2 : ℝ) ^ (k + 2)) :=
        Real.log_le_log (by positivity) h1
    _ = ((k + 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (k + 2)
    _ ≤ ((k + 2 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    _ = (k : ℝ) + 2 := by push_cast; ring
    _ ≤ (k : ℝ) + 10 := by linarith

/-- Elementary bound: `Tendsto (fun K : ℕ => ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ))) atTop (𝓝 0)`. -/
lemma tendsto_poly_cube_mul_two_neg_pow :
    Tendsto (fun K : ℕ => ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ))) atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, hC⟩ := poly_cube_le_two_pow (δ := 1 / 2) (by norm_num)
  refine squeeze_zero (g := fun K : ℕ => C * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ K)
    (fun K => by positivity) (fun K => ?_) ?_
  · calc ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ))
        ≤ (C * (2 : ℝ) ^ ((1 / 2 : ℝ) * (K : ℝ))) * (2 : ℝ) ^ (-(K : ℝ)) :=
          mul_le_mul_of_nonneg_right (hC K) (Real.rpow_nonneg (by norm_num) _)
      _ = C * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ K := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
          congr 2; ring
  · have hlt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _) hlt).const_mul C

set_option maxHeartbeats 400000 in
/-- Uniform horizontal-edge decay at `Im s = ±2^K` (`K ≥ 1`, `x ∈ [1/2, σ K]`) for `h_carry`,
`h_carry_tilde`, `H_untrunc`, and `T_tail` via Section 4 Abel-summation bounds. -/
lemma horizontal_abel_bounds {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : (q = 1 ∧ χ = 1) ∨ (χ.IsPrimitive ∧ χ ≠ 1))
    {f : ℝ → ℂ} (d : CarryFactorData χ f) {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 4)
    {X : ℝ} (hX : 0 < X) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (x y : ℝ), 1 ≤ K → 1 / 2 ≤ x → x ≤ 1 - c / ((K : ℝ) + 10) →
      |y| = (2 : ℝ) ^ K →
        ‖h_carry χ d ⟨x, y⟩‖ ≤ C * ((K : ℝ) + 10) ^ 2 * ((2 : ℝ) ^ K) ^ (-x) ∧
        ‖h_carry_tilde χ d ⟨x, y⟩‖ ≤ C * ((K : ℝ) + 10) ^ 2 * ((2 : ℝ) ^ K) ^ (x - 1) ∧
        ‖H_untrunc f ⟨x, y⟩‖ ≤ C * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (-x) ∧
        ‖H_untrunc f ⟨1 - x, y⟩‖ ≤ C * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (x - 1) ∧
        ‖T_tail f X ⟨x, y⟩‖ ≤ C * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (-x) ∧
        ‖T_tail f X ⟨1 - x, y⟩‖ ≤ C * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (x - 1) := by
  have hχ_cases : q = 1 ∨ χ ≠ 1 := by
    rcases hprim with ⟨rfl, _⟩ | ⟨_, hne⟩
    · exact Or.inl rfl
    · exact Or.inr hne
  obtain ⟨C_step, hC_step_pos, hstep_bd⟩ := (d.hstep X hX).norm_H_mellin_le_strip 0 1
  let C_G : ℝ := Real.eulerMascheroniConstant + 16 + |Real.log q| + |Real.log Real.pi|
  have hCG_pos : 0 < C_G := by
    have hγ : 0 < Real.eulerMascheroniConstant := lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
    simp only [C_G]; linarith [abs_nonneg (Real.log q), abs_nonneg (Real.log Real.pi)]
  let κ : ℝ := 2 + 1 / c
  have hκ_ge : 1 ≤ κ := by simp only [κ]; linarith [show 0 < 1 / c by positivity]
  have hκ_pos : 0 < κ := by linarith
  have hCA_pos : 0 < d.C_A := d.hC_A_pos
  let C : ℝ := d.C_A * (30 * (q : ℝ) + 12 * (q : ℝ) * C_G) * κ ^ 2 + C_step
  refine ⟨C, by positivity, fun K x y hK hx1 hx2 hy => ?_⟩
  have h2K_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ K := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hK
    simpa using this
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by linarith
  have hy_ge2 : 2 ≤ |y| := by linarith
  have h1mx_pos : 0 < 1 - x := by
    have : 0 < c / ((K : ℝ) + 10) := by positivity
    linarith
  have h1mx_le : 1 - x ≤ 1 := by linarith
  have hx_lt1 : x < 1 := by linarith
  have hnorm_s : (2 : ℝ) ^ K ≤ ‖(⟨x, y⟩ : ℂ)‖ := by
    rw [← hy]; exact Complex.abs_im_le_norm ⟨x, y⟩
  have hnorm_1ms : (2 : ℝ) ^ K ≤ ‖(⟨1 - x, y⟩ : ℂ)‖ := by
    rw [← hy]; exact Complex.abs_im_le_norm ⟨1 - x, y⟩
  have hlog_le : Real.log ((2 : ℝ) ^ K) ≤ (K : ℝ) := by
    rw [Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hL_x : 1 + Real.log |y| + 1 / x ≤ κ * ((K : ℝ) + 10) := by
    rw [hy]
    have hinv : 1 / x ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have h1 : 1 + Real.log ((2 : ℝ) ^ K) + 1 / x ≤ (K : ℝ) + 10 := by linarith
    calc _ ≤ 1 * ((K : ℝ) + 10) := by linarith
      _ ≤ κ * ((K : ℝ) + 10) := mul_le_mul_of_nonneg_right hκ_ge (by positivity)
  have hL_1mx : 1 + Real.log |y| + 1 / (1 - x) ≤ κ * ((K : ℝ) + 10) := by
    rw [hy]
    have hinv : 1 / (1 - x) ≤ ((K : ℝ) + 10) / c := by
      have : 1 / (1 - x) ≤ 1 / (c / ((K : ℝ) + 10)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      simpa [one_div_div] using this
    have : 1 + Real.log ((2 : ℝ) ^ K) + 1 / (1 - x) ≤ ((K : ℝ) + 10) + (1 / c) * ((K : ℝ) + 10) := by
      have hdiv : ((K : ℝ) + 10) / c = (1 / c) * ((K : ℝ) + 10) := by ring
      linarith
    calc _ ≤ (1 + 1 / c) * ((K : ℝ) + 10) := by linarith
      _ ≤ κ * ((K : ℝ) + 10) := mul_le_mul_of_nonneg_right (by simp only [κ]; linarith) (by positivity)
  have hpow_x : ((2 : ℝ) ^ K) ^ (1 - x) / (2 : ℝ) ^ K = ((2 : ℝ) ^ K) ^ (-x) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add h2K_pos]; congr 1; ring
  have hpow_1mx : ((2 : ℝ) ^ K) ^ (1 - (1 - x)) / (2 : ℝ) ^ K = ((2 : ℝ) ^ K) ^ (x - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add h2K_pos]; congr 1; ring
  have hA_x : ‖d.A ⟨x, y⟩‖ ≤ d.C_A / (2 : ℝ) ^ K :=
    (d.hA_bd ⟨x, y⟩ (by linarith) (by linarith)).trans (div_le_div_of_nonneg_left d.hC_A_pos.le h2K_pos hnorm_s)
  have hA_1mx : ‖d.A ⟨1 - x, y⟩‖ ≤ d.C_A / (2 : ℝ) ^ K :=
    (d.hA_bd ⟨1 - x, y⟩ h1mx_pos (by linarith)).trans (div_le_div_of_nonneg_left d.hC_A_pos.le h2K_pos hnorm_1ms)
  -- Helper for `h_carry` at any `α ∈ (0, 1]` with `1 + log |y| + 1/α ≤ κ * (K + 10)`
  have hcarry_gen : ∀ α : ℝ, 0 < α → α ≤ 1 → 1 + Real.log |y| + 1 / α ≤ κ * ((K : ℝ) + 10) →
      ‖d.A ⟨α, y⟩‖ ≤ d.C_A / (2 : ℝ) ^ K →
      ‖h_carry χ d ⟨α, y⟩‖ ≤ C * ((K : ℝ) + 10) ^ 2 * ((2 : ℝ) ^ K) ^ (-α) ∧
      ‖H_untrunc f ⟨α, y⟩‖ ≤ C * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (-α) := by
    intro α hα0 hα1 hLα hAα
    have hL := norm_LFunction_abel_le hχ_cases (s := ⟨α, y⟩) hα0 hα1 hy_ge2
    have hLd := norm_deriv_LFunction_abel_le hχ_cases (s := ⟨α, y⟩) hα0 hα1 hy_ge2
    have hG := norm_G_arch_abel_le χ (s := ⟨α, y⟩) hα0 (by linarith) hy_ge2
    simp only at hL hLd hG
    rw [hy] at hL hLd hG
    have hLα' : 1 + Real.log ((2 : ℝ) ^ K) + 1 / α ≤ κ * ((K : ℝ) + 10) := by rwa [← hy]
    have hpow_α : ((2 : ℝ) ^ K) ^ (1 - α) / (2 : ℝ) ^ K = ((2 : ℝ) ^ K) ^ (-α) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add h2K_pos]; congr 1; ring
    have hLα_nn : 0 ≤ 1 + Real.log ((2 : ℝ) ^ K) + 1 / α := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (2 : ℝ) ^ K by linarith); positivity
    have hL_bd : ‖DirichletCharacter.LFunction χ ⟨α, y⟩‖ ≤
        12 * (q : ℝ) * ((2 : ℝ) ^ K) ^ (1 - α) * (κ * ((K : ℝ) + 10)) :=
      hL.trans (mul_le_mul_of_nonneg_left hLα' (by positivity))
    have hLd_bd : ‖deriv (DirichletCharacter.LFunction χ) ⟨α, y⟩‖ ≤
        30 * (q : ℝ) * ((2 : ℝ) ^ K) ^ (1 - α) * (κ * ((K : ℝ) + 10)) ^ 2 :=
      hLd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLα_nn hLα' 2) (by positivity))
    have hG_bd : ‖G_arch χ ⟨α, y⟩‖ ≤ C_G * (κ * ((K : ℝ) + 10)) :=
      hG.trans (mul_le_mul_of_nonneg_left hLα' hCG_pos.le)
    have hne1 : (⟨α, y⟩ : ℂ) ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp at this; rw [this, abs_zero] at hy_ge2; linarith
    constructor
    · unfold h_carry
      rw [norm_mul]
      have hsum_bd : ‖deriv (DirichletCharacter.LFunction χ) ⟨α, y⟩ +
            DirichletCharacter.LFunction χ ⟨α, y⟩ * G_arch χ ⟨α, y⟩‖ ≤
          (30 * (q : ℝ) + 12 * (q : ℝ) * C_G) * ((2 : ℝ) ^ K) ^ (1 - α) * (κ * ((K : ℝ) + 10)) ^ 2 := by
        calc _ ≤ ‖deriv (DirichletCharacter.LFunction χ) ⟨α, y⟩‖ +
                ‖DirichletCharacter.LFunction χ ⟨α, y⟩‖ * ‖G_arch χ ⟨α, y⟩‖ := by
              rw [← norm_mul]; exact norm_add_le _ _
          _ ≤ 30 * (q : ℝ) * ((2 : ℝ) ^ K) ^ (1 - α) * (κ * ((K : ℝ) + 10)) ^ 2 +
                (12 * (q : ℝ) * ((2 : ℝ) ^ K) ^ (1 - α) * (κ * ((K : ℝ) + 10))) *
                  (C_G * (κ * ((K : ℝ) + 10))) :=
              add_le_add hLd_bd (mul_le_mul hL_bd hG_bd (norm_nonneg _) (by positivity))
          _ = (30 * (q : ℝ) + 12 * (q : ℝ) * C_G) * ((2 : ℝ) ^ K) ^ (1 - α) * (κ * ((K : ℝ) + 10)) ^ 2 := by ring
      calc ‖d.A ⟨α, y⟩‖ * ‖deriv (DirichletCharacter.LFunction χ) ⟨α, y⟩ +
              DirichletCharacter.LFunction χ ⟨α, y⟩ * G_arch χ ⟨α, y⟩‖
          ≤ (d.C_A / (2 : ℝ) ^ K) *
              ((30 * (q : ℝ) + 12 * (q : ℝ) * C_G) * ((2 : ℝ) ^ K) ^ (1 - α) * (κ * ((K : ℝ) + 10)) ^ 2) :=
            mul_le_mul hAα hsum_bd (norm_nonneg _) (by positivity)
        _ = (d.C_A * (30 * (q : ℝ) + 12 * (q : ℝ) * C_G) * κ ^ 2) *
              ((K : ℝ) + 10) ^ 2 * (((2 : ℝ) ^ K) ^ (1 - α) / (2 : ℝ) ^ K) := by ring
        _ = (d.C_A * (30 * (q : ℝ) + 12 * (q : ℝ) * C_G) * κ ^ 2) *
              ((K : ℝ) + 10) ^ 2 * ((2 : ℝ) ^ K) ^ (-α) := by rw [hpow_α]
        _ ≤ C * ((K : ℝ) + 10) ^ 2 * ((2 : ℝ) ^ K) ^ (-α) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
              (Real.rpow_nonneg h2K_pos.le _)
            simp only [C]; linarith
    · rw [H_untrunc, d.hfactor ⟨α, y⟩ hα0 (fun _ => hne1), norm_mul]
      calc ‖d.A ⟨α, y⟩‖ * ‖DirichletCharacter.LFunction χ ⟨α, y⟩‖
          ≤ (d.C_A / (2 : ℝ) ^ K) * (12 * (q : ℝ) * ((2 : ℝ) ^ K) ^ (1 - α) * (κ * ((K : ℝ) + 10))) :=
            mul_le_mul hAα hL_bd (norm_nonneg _) (by positivity)
        _ = (d.C_A * (12 * (q : ℝ)) * κ) * ((K : ℝ) + 10) * (((2 : ℝ) ^ K) ^ (1 - α) / (2 : ℝ) ^ K) := by ring
        _ = (d.C_A * (12 * (q : ℝ)) * κ) * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (-α) := by rw [hpow_α]
        _ ≤ C * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (-α) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (Real.rpow_nonneg h2K_pos.le _)
            have hCG_ge1 : (1 : ℝ) ≤ C_G := by
              have hγ : 0 < Real.eulerMascheroniConstant :=
                lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
              simp only [C_G]; linarith [abs_nonneg (Real.log q), abs_nonneg (Real.log Real.pi)]
            have hκ_le : κ ≤ κ ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hκ_ge
            have h12 : 12 * (q : ℝ) ≤ 30 * (q : ℝ) + 12 * (q : ℝ) * C_G := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
            have hprod : d.C_A * (12 * (q : ℝ)) * κ ≤ d.C_A * (30 * (q : ℝ) + 12 * (q : ℝ) * C_G) * κ ^ 2 := by
              have hnn1 : 0 ≤ 12 * (q : ℝ) := by positivity
              calc d.C_A * (12 * (q : ℝ)) * κ
                  ≤ d.C_A * (30 * (q : ℝ) + 12 * (q : ℝ) * C_G) * κ :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 d.hC_A_pos.le) (by linarith)
                _ ≤ d.C_A * (30 * (q : ℝ) + 12 * (q : ℝ) * C_G) * κ ^ 2 :=
                    mul_le_mul_of_nonneg_left hκ_le (by positivity)
            simp only [C]; linarith
  -- Bound `T_tail f X` using `T_tail = H_untrunc - H_mellin (1_{(0, X)} f)`
  have htail_gen : ∀ α : ℝ, 0 < α → α ≤ 1 →
      ‖H_untrunc f ⟨α, y⟩‖ ≤ (C - C_step) * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (-α) →
      ‖T_tail f X ⟨α, y⟩‖ ≤ C * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (-α) := by
    intro α hα0 hα1 hH
    have heq : T_tail f X ⟨α, y⟩ = H_untrunc f ⟨α, y⟩ - H_mellin (Set.indicator (Ioo 0 X) f) ⟨α, y⟩ := by
      have := H_mellin_trunc_eq_sub_tail d hX (s := ⟨α, y⟩) hα0
      linear_combination this
    have hstep := hstep_bd ⟨α, y⟩ hα0.le hα1
    have hstep2 : ‖H_mellin (Set.indicator (Ioo 0 X) f) ⟨α, y⟩‖ ≤ C_step * ((2 : ℝ) ^ K) ^ (-α) := by
      have hdiv : C_step / (1 + |y|) ≤ C_step * ((2 : ℝ) ^ K) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hC_step_pos.le h2K_pos (by linarith [hy])
      have hpow : ((2 : ℝ) ^ K) ^ (-1 : ℝ) ≤ ((2 : ℝ) ^ K) ^ (-α) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [h2K_ge2]) (by linarith [hα1])
      exact hstep.trans (hdiv.trans (mul_le_mul_of_nonneg_left hpow hC_step_pos.le))
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) K]
    rw [heq]
    calc ‖H_untrunc f ⟨α, y⟩ - H_mellin (Set.indicator (Ioo 0 X) f) ⟨α, y⟩‖
        ≤ ‖H_untrunc f ⟨α, y⟩‖ + ‖H_mellin (Set.indicator (Ioo 0 X) f) ⟨α, y⟩‖ := norm_sub_le _ _
      _ ≤ (C - C_step) * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (-α) + C_step * ((2 : ℝ) ^ K) ^ (-α) :=
          add_le_add hH hstep2
      _ ≤ (C - C_step) * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (-α) +
            C_step * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (-α) := by
          refine add_le_add le_rfl ?_
          have : C_step * 1 ≤ C_step * ((K : ℝ) + 10) := mul_le_mul_of_nonneg_left hK_ge1 hC_step_pos.le
          have hnn := Real.rpow_nonneg h2K_pos.le (-α)
          nlinarith
      _ = C * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (-α) := by ring
  -- Actually note `hcarry_gen` proves `‖H_untrunc‖ ≤ (C - C_step) * ...` directly!
  have hH_tight : ∀ α : ℝ, 0 < α → α ≤ 1 → 1 + Real.log |y| + 1 / α ≤ κ * ((K : ℝ) + 10) →
      ‖d.A ⟨α, y⟩‖ ≤ d.C_A / (2 : ℝ) ^ K →
      ‖H_untrunc f ⟨α, y⟩‖ ≤ (C - C_step) * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (-α) := by
    intro α hα0 hα1 hLα hAα
    have hL := norm_LFunction_abel_le hχ_cases (s := ⟨α, y⟩) hα0 hα1 hy_ge2
    simp only at hL; rw [hy] at hL hLα
    have hpow_α : ((2 : ℝ) ^ K) ^ (1 - α) / (2 : ℝ) ^ K = ((2 : ℝ) ^ K) ^ (-α) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add h2K_pos]; congr 1; ring
    have hne1 : (⟨α, y⟩ : ℂ) ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp at this; rw [this, abs_zero] at hy_ge2; linarith
    rw [H_untrunc, d.hfactor ⟨α, y⟩ hα0 (fun _ => hne1), norm_mul]
    have hL_bd : ‖DirichletCharacter.LFunction χ ⟨α, y⟩‖ ≤
        12 * (q : ℝ) * ((2 : ℝ) ^ K) ^ (1 - α) * (κ * ((K : ℝ) + 10)) :=
      hL.trans (mul_le_mul_of_nonneg_left hLα (by positivity))
    calc ‖d.A ⟨α, y⟩‖ * ‖DirichletCharacter.LFunction χ ⟨α, y⟩‖
        ≤ (d.C_A / (2 : ℝ) ^ K) * (12 * (q : ℝ) * ((2 : ℝ) ^ K) ^ (1 - α) * (κ * ((K : ℝ) + 10))) :=
          mul_le_mul hAα hL_bd (norm_nonneg _) (by positivity)
      _ = (d.C_A * (12 * (q : ℝ)) * κ) * ((K : ℝ) + 10) * (((2 : ℝ) ^ K) ^ (1 - α) / (2 : ℝ) ^ K) := by ring
      _ = (d.C_A * (12 * (q : ℝ)) * κ) * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (-α) := by rw [hpow_α]
      _ ≤ (C - C_step) * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (-α) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (Real.rpow_nonneg h2K_pos.le _)
          have hκ_le : κ ≤ κ ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hκ_ge
          have h12 : 12 * (q : ℝ) ≤ 30 * (q : ℝ) + 12 * (q : ℝ) * C_G := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
          have hprod : d.C_A * (12 * (q : ℝ)) * κ ≤ d.C_A * (30 * (q : ℝ) + 12 * (q : ℝ) * C_G) * κ ^ 2 :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 d.hC_A_pos.le) (by linarith)).trans
              (mul_le_mul_of_nonneg_left hκ_le (by positivity))
          simp only [C]; linarith
  have hx_res := hcarry_gen x (by linarith) hx_lt1.le hL_x hA_x
  have h1mx_res := hcarry_gen (1 - x) h1mx_pos h1mx_le hL_1mx hA_1mx
  have htilde : ‖h_carry_tilde χ d ⟨x, y⟩‖ = ‖h_carry χ d ⟨1 - x, y⟩‖ := by
    have h1s : (1 : ℂ) - star (⟨x, y⟩ : ℂ) = ⟨1 - x, y⟩ := by apply Complex.ext <;> simp
    rw [h_carry_tilde, h1s, norm_neg, norm_star]
  have hneg1mx : -(1 - x) = x - 1 := by ring
  rw [htilde]
  rw [hneg1mx] at h1mx_res
  refine ⟨hx_res.1, h1mx_res.1, hx_res.2, h1mx_res.2,
    htail_gen x (by linarith) hx_lt1.le (hH_tight x (by linarith) hx_lt1.le hL_x hA_x), ?_⟩
  simpa [hneg1mx] using htail_gen (1 - x) h1mx_pos h1mx_le (hH_tight (1 - x) h1mx_pos h1mx_le hL_1mx hA_1mx)

/-- **Zero-free staircase contour limit (pair case)**: for any `k₀ : ℕ` and `X > 0`, the exact
Mellin energy pairing of two truncated carry profiles equals the `K → ∞` limit of the symmetrized
tail-×-tail staircase integral on `Γ(k₀, K)`. -/
lemma contour_bypass_pair_limit {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : (q = 1 ∧ χ = 1) ∨ (χ.IsPrimitive ∧ χ ≠ 1))
    {f₁ f₂ : ℝ → ℂ} (d₁ : CarryFactorData χ f₁) (d₂ : CarryFactorData χ f₂)
    {c C_strip : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 4) (hC_pos : 0 < C_strip)
    (hstrip : ∀ s : ℂ, 1 - c / Real.log (2 + |s.im|) ≤ s.re → s.re ≤ 2 →
      F_char χ s ≠ 0 ∧ DifferentiableAt ℂ (Λ_logDeriv_reg χ) s ∧
      ‖Λ_logDeriv_reg χ s‖ ≤ C_strip * (Real.log (2 + |s.im|)) ^ 2)
    (k₀ : ℕ) {X : ℝ} (hX : 0 < X) :
    let σ : ℕ → ℝ := fun k => 1 - c / ((k : ℝ) + 10)
    let tailPair : (ℝ → ℂ) → (ℝ → ℂ) → ℂ → ℂ := fun g₁ g₂ s =>
      T_tail g₁ X s * star (T_tail g₂ X (1 - star s)) * Λ_logDeriv χ s
    let f₁X := Set.indicator (Ioo 0 X) f₁
    let f₂X := Set.indicator (Ioo 0 X) f₂
    Tendsto (fun K : ℕ => (1 / 2 : ℂ) *
        (staircaseInt σ k₀ K (tailPair f₁ f₂) + star (staircaseInt σ k₀ K (tailPair f₂ f₁))))
      atTop
      (𝓝 ((if χ = 1 then (1 / 2 : ℂ) * (H_mellin f₁X 0 * star (H_mellin f₂X 1) +
            H_mellin f₁X 1 * star (H_mellin f₂X 0)) else 0) +
          (1 / 2 : ℂ) * (I_mellin χ f₁X f₂X + star (I_mellin χ f₂X f₁X)))) := by
  intro σ tailPair f₁X f₂X
  have hσ_mono : ∀ k, σ k ≤ σ (k + 1) := fun k => by
    simp only [σ]
    have hle : c / (((k + 1 : ℕ) : ℝ) + 10) ≤ c / ((k : ℝ) + 10) :=
      div_le_div_of_nonneg_left hc_pos.le (by positivity) (by push_cast; linarith)
    linarith
  have hσ_ge : ∀ k, 3 / 4 ≤ σ k := fun k => by
    simp only [σ]
    have hle : c / ((k : ℝ) + 10) ≤ 1 / 4 := by
      calc c / ((k : ℝ) + 10) ≤ (1 / 4) / 1 :=
            div_le_div₀ (by norm_num) hc_le zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
        _ = 1 / 4 := div_one _
    linarith
  have hσ_ge_half : ∀ k, 1 / 2 ≤ σ k := fun k => by linarith [hσ_ge k]
  have hσ_lt : ∀ k, σ k < 1 := fun k => by
    simp only [σ]; linarith [show 0 < c / ((k : ℝ) + 10) by positivity]
  have hstrip_k : ∀ (k : ℕ) (s : ℂ), σ k ≤ s.re → s.re ≤ 2 → |s.im| ≤ (2 : ℝ) ^ k →
      F_char χ s ≠ 0 ∧ DifferentiableAt ℂ (Λ_logDeriv_reg χ) s ∧
      ‖Λ_logDeriv_reg χ s‖ ≤ C_strip * ((k : ℝ) + 10) ^ 2 := by
    intro k s h1 h2 h3
    have hlog := log_two_add_abs_le_dyadic h3
    have hlog_pos : 0 < Real.log (2 + |s.im|) := Real.log_pos (by linarith [abs_nonneg s.im])
    have hre : 1 - c / Real.log (2 + |s.im|) ≤ s.re := by
      have hdiv : c / ((k : ℝ) + 10) ≤ c / Real.log (2 + |s.im|) :=
        div_le_div_of_nonneg_left hc_pos.le hlog_pos hlog
      simp only [σ] at h1; linarith
    have hst := hstrip s hre h2
    refine ⟨hst.1, hst.2.1, hst.2.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_pos.le hlog 2) hC_pos.le
  let c_pole : ℂ := if χ = 1 then 1 else 0
  have hΛ_eq : ∀ (k : ℕ) (s : ℂ), σ k ≤ s.re → s.re ≤ 2 → |s.im| ≤ (2 : ℝ) ^ k → s ≠ 1 →
      DirichletCharacter.LFunction χ s ≠ 0 ∧
      Λ_logDeriv χ s = Λ_logDeriv_reg χ s - c_pole * (s - 1)⁻¹ := by
    intro k s h1 h2 h3 hne1
    have hst := hstrip_k k s h1 h2 h3
    have hLne : DirichletCharacter.LFunction χ s ≠ 0 := by
      intro h0
      apply hst.1
      rw [F_char_eq_of_ne_one χ hne1, h0, mul_zero]
    have hreg := Λ_logDeriv_reg_eq χ (by linarith [hσ_ge k]) (Or.inl hne1) hLne
    refine ⟨hLne, ?_⟩
    simp only [c_pole]
    split_ifs at hreg ⊢
    · linear_combination -hreg
    · linear_combination -hreg
  -- Define the holomorphic cancellation functions `P₁₂` and `P₂₁` on `0 < s.re < 1`
  let P₁₂ : ℂ → ℂ := fun s =>
    h_carry χ d₁ s * star (H_untrunc f₂ (1 - star s)) -
    h_carry χ d₁ s * star (T_tail f₂ X (1 - star s)) -
    T_tail f₁ X s * h_carry_tilde χ d₂ s
  let P₂₁ : ℂ → ℂ := fun s =>
    H_untrunc f₂ s * h_carry_tilde χ d₁ s -
    T_tail f₂ X s * h_carry_tilde χ d₁ s -
    h_carry χ d₂ s * star (T_tail f₁ X (1 - star s))
  -- Exact cancellation on `Re s = 1 / 2`: `P₁₂ ⟨1/2, t⟩ + star (P₂₁ ⟨1/2, t⟩) = 0` for ALL `t : ℝ`
  have hcancel_half : ∀ t : ℝ, P₁₂ ⟨1 / 2, t⟩ + star (P₂₁ ⟨1 / 2, t⟩) = 0 := by
    intro t
    have h1s : (1 : ℂ) - star (⟨1 / 2, t⟩ : ℂ) = ⟨1 / 2, t⟩ := by
      apply Complex.ext <;> simp; norm_num
    have h_tilde_half : h_carry_tilde χ d₂ ⟨1 / 2, t⟩ = -star (h_carry χ d₂ ⟨1 / 2, t⟩) := by
      rw [h_carry_tilde, h1s]
    simp only [P₁₂, P₂₁, h1s, star_sub, star_mul', star_star, star_h_carry_tilde_half, h_tilde_half]
    ring
  -- Differentiability of `P₁₂` and `P₂₁` on `1/2 ≤ s.re < 1`
  have hdiff_H : ∀ {g : ℝ → ℂ} (dg : CarryFactorData χ g) (s : ℂ), 0 < s.re → s.re < 1 →
      DifferentiableAt ℂ (H_untrunc g) s := by
    intro g dg s h0 h1
    have hne1 : s ≠ 1 := fun h => by rw [h, one_re] at h1; exact lt_irrefl 1 h1
    have hev : H_untrunc g =ᶠ[𝓝 s] fun z => dg.A z * DirichletCharacter.LFunction χ z := by
      have hopen : IsOpen ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z ≠ 1}) :=
        (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
      filter_upwards [hopen.mem_nhds ⟨h0, hne1⟩] with z hz
      exact dg.hfactor z hz.1 (fun _ => hz.2)
    exact ((dg.hA_diff s h0).mul (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hne1))).congr_of_eventuallyEq hev
  have hdiff_T : ∀ {g : ℝ → ℂ} (dg : CarryFactorData χ g) (s : ℂ), 0 < s.re →
      DifferentiableAt ℂ (T_tail g X) s := fun dg s h0 =>
    (differentiableAt_integral_cpow_Ioi dg.hB_pos.le hX dg.hmeas (fun u _ => dg.hbd u) h0).2
  have hdiff_P₁₂ : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → DifferentiableAt ℂ P₁₂ s := fun s h1 h2 => by
    have h0 : 0 < s.re := by linarith
    have h1m0 : 0 < (1 - star s).re := by simp; linarith
    have h1m1 : (1 - star s).re < 1 := by simp; linarith
    have hH2s := (hasDerivAt_star_comp_one_sub_star (hdiff_H d₂ (1 - star s) h1m0 h1m1).hasDerivAt).differentiableAt
    have hT2s := (hasDerivAt_star_comp_one_sub_star (hdiff_T d₂ (1 - star s) h1m0).hasDerivAt).differentiableAt
    exact (((differentiableAt_h_carry χ d₁ h0 h2).mul hH2s).sub
      ((differentiableAt_h_carry χ d₁ h0 h2).mul hT2s)).sub
      ((hdiff_T d₁ s h0).mul (differentiableAt_h_carry_tilde χ d₂ h0 h2))
  have hdiff_P₂₁ : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → DifferentiableAt ℂ P₂₁ s := fun s h1 h2 => by
    have h0 : 0 < s.re := by linarith
    have h1m0 : 0 < (1 - star s).re := by simp; linarith
    have hT1s := (hasDerivAt_star_comp_one_sub_star (hdiff_T d₁ (1 - star s) h1m0).hasDerivAt).differentiableAt
    exact (((hdiff_H d₂ s h0 h2).mul (differentiableAt_h_carry_tilde χ d₁ h0 h2)).sub
      ((hdiff_T d₂ s h0).mul (differentiableAt_h_carry_tilde χ d₁ h0 h2))).sub
      ((differentiableAt_h_carry χ d₂ h0 h2).mul hT1s)
  -- Exact decomposition of the full truncated integrand on `Γ(k₀, K)` into `P + tailPair`
  let G₁₂ : ℂ → ℂ := fun s => H_mellin f₁X s * star (H_mellin f₂X (1 - star s))
  let G₂₁ : ℂ → ℂ := fun s => H_mellin f₂X s * star (H_mellin f₁X (1 - star s))
  let F₁₂ : ℂ → ℂ := fun s => G₁₂ s * (Λ_logDeriv_reg χ s - c_pole * (s - 1)⁻¹)
  let F₂₁ : ℂ → ℂ := fun s => G₂₁ s * (Λ_logDeriv_reg χ s - c_pole * (s - 1)⁻¹)
  have hG₁₂_diff : ∀ s : ℂ, DifferentiableAt ℂ G₁₂ s := fun s =>
    ((d₁.hstep X hX).differentiable_H_mellin s).mul
      (hasDerivAt_star_comp_one_sub_star ((d₂.hstep X hX).differentiable_H_mellin (1 - star s)).hasDerivAt).differentiableAt
  have hG₂₁_diff : ∀ s : ℂ, DifferentiableAt ℂ G₂₁ s := fun s =>
    ((d₂.hstep X hX).differentiable_H_mellin s).mul
      (hasDerivAt_star_comp_one_sub_star ((d₁.hstep X hX).differentiable_H_mellin (1 - star s)).hasDerivAt).differentiableAt
  have hpt_decomp₁₂ : ∀ (k : ℕ) (s : ℂ), σ k ≤ s.re → s.re < 1 → |s.im| ≤ (2 : ℝ) ^ k →
      F₁₂ s = P₁₂ s + tailPair f₁ f₂ s := by
    intro k s h1 h2 h3
    have h0 : 0 < s.re := by linarith [hσ_ge k]
    have hne1 : s ≠ 1 := fun h => by rw [h, one_re] at h2; exact lt_irrefl 1 h2
    have ⟨hLne, hΛ⟩ := hΛ_eq k s h1 (by linarith) h3 hne1
    have h1m0 : 0 < (1 - star s).re := by simp; linarith
    simp only [F₁₂, G₁₂, P₁₂, tailPair]
    rw [← hΛ, H_mellin_trunc_eq_sub_tail d₁ hX h0, H_mellin_trunc_eq_sub_tail d₂ hX h1m0,
      star_sub, h_carry_eq_mul_Λ_logDeriv χ d₁ h0 h2 hLne,
      h_carry_tilde_eq_mul_Λ_logDeriv hprim d₂ h0 h2 hLne]
    ring
  have hpt_decomp₂₁ : ∀ (k : ℕ) (s : ℂ), σ k ≤ s.re → s.re < 1 → |s.im| ≤ (2 : ℝ) ^ k →
      F₂₁ s = P₂₁ s + tailPair f₂ f₁ s := by
    intro k s h1 h2 h3
    have h0 : 0 < s.re := by linarith [hσ_ge k]
    have hne1 : s ≠ 1 := fun h => by rw [h, one_re] at h2; exact lt_irrefl 1 h2
    have ⟨hLne, hΛ⟩ := hΛ_eq k s h1 (by linarith) h3 hne1
    have h1m0 : 0 < (1 - star s).re := by simp; linarith
    simp only [F₂₁, G₂₁, P₂₁, tailPair]
    rw [← hΛ, H_mellin_trunc_eq_sub_tail d₂ hX h0, H_mellin_trunc_eq_sub_tail d₁ hX h1m0,
      star_sub, h_carry_eq_mul_Λ_logDeriv χ d₂ h0 h2 hLne,
      h_carry_tilde_eq_mul_Λ_logDeriv hprim d₁ h0 h2 hLne]
    ring
  -- Helper: `staircaseInt` splits additively when `F = P + T` on all edges of `Γ(k₀, K)`
  have hstair_split : ∀ (K : ℕ), k₀ ≤ K →
      staircaseInt σ k₀ K F₁₂ = staircaseInt σ k₀ K P₁₂ + staircaseInt σ k₀ K (tailPair f₁ f₂) ∧
      staircaseInt σ k₀ K F₂₁ = staircaseInt σ k₀ K P₂₁ + staircaseInt σ k₀ K (tailPair f₂ f₁) := by
    intro K hK
    have hgen : ∀ (F P T : ℂ → ℂ),
        (∀ (k : ℕ) (s : ℂ), σ k ≤ s.re → s.re < 1 → |s.im| ≤ (2 : ℝ) ^ k → F s = P s + T s) →
        (∀ (k : ℕ) (s : ℂ), σ k ≤ s.re → s.re < 1 → |s.im| ≤ (2 : ℝ) ^ k →
          DifferentiableAt ℂ F s ∧ DifferentiableAt ℂ P s) →
        staircaseInt σ k₀ K F = staircaseInt σ k₀ K P + staircaseInt σ k₀ K T := by
      intro F P T hpt hdFP
      have hT_cont_v : ∀ (k : ℕ) (y₁ y₂ : ℝ), y₁ ≤ y₂ → -(2 : ℝ) ^ k ≤ y₁ → y₂ ≤ (2 : ℝ) ^ k →
          IntervalIntegrable (fun t => P ⟨σ k, t⟩) volume y₁ y₂ ∧
          IntervalIntegrable (fun t => T ⟨σ k, t⟩) volume y₁ y₂ := by
        intro k y₁ y₂ hy h1 h2
        have hP : ContinuousOn (fun t => P ⟨σ k, t⟩) (Set.uIcc y₁ y₂) := fun t ht => by
          rw [Set.uIcc_of_le hy] at ht
          have h := (hdFP k ⟨σ k, t⟩ le_rfl (hσ_lt k) (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2
          exact (h.continuousAt.comp (continuous_mk_im (σ k)).continuousAt).continuousWithinAt
        have hF : ContinuousOn (fun t => F ⟨σ k, t⟩) (Set.uIcc y₁ y₂) := fun t ht => by
          rw [Set.uIcc_of_le hy] at ht
          have h := (hdFP k ⟨σ k, t⟩ le_rfl (hσ_lt k) (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1
          exact (h.continuousAt.comp (continuous_mk_im (σ k)).continuousAt).continuousWithinAt
        have hTeq : ∀ t ∈ Set.uIcc y₁ y₂, T ⟨σ k, t⟩ = F ⟨σ k, t⟩ - P ⟨σ k, t⟩ := fun t ht => by
          rw [Set.uIcc_of_le hy] at ht
          have := hpt k ⟨σ k, t⟩ le_rfl (hσ_lt k) (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          linear_combination -this
        exact ⟨hP.intervalIntegrable, ((hF.sub hP).congr hTeq).intervalIntegrable⟩
      have hT_cont_h : ∀ (k : ℕ) (y : ℝ), k₀ < k → |y| = (2 : ℝ) ^ (k - 1) →
          IntervalIntegrable (fun x => P ⟨x, y⟩) volume (σ (k - 1)) (σ k) ∧
          IntervalIntegrable (fun x => T ⟨x, y⟩) volume (σ (k - 1)) (σ k) := by
        intro k y hk hy
        have hσ_le : σ (k - 1) ≤ σ k := by
          have := hσ_mono (k - 1); rwa [Nat.sub_add_cancel (by omega)] at this
        have hP : ContinuousOn (fun x => P ⟨x, y⟩) (Set.uIcc (σ (k - 1)) (σ k)) := fun x hx => by
          rw [Set.uIcc_of_le hσ_le] at hx
          have h := (hdFP (k - 1) ⟨x, y⟩ hx.1 (lt_of_le_of_lt hx.2 (hσ_lt k)) hy.le).2
          exact (continuousAt_comp_mk_re h.continuousAt).continuousWithinAt
        have hF : ContinuousOn (fun x => F ⟨x, y⟩) (Set.uIcc (σ (k - 1)) (σ k)) := fun x hx => by
          rw [Set.uIcc_of_le hσ_le] at hx
          have h := (hdFP (k - 1) ⟨x, y⟩ hx.1 (lt_of_le_of_lt hx.2 (hσ_lt k)) hy.le).1
          exact (continuousAt_comp_mk_re h.continuousAt).continuousWithinAt
        have hTeq : ∀ x ∈ Set.uIcc (σ (k - 1)) (σ k), T ⟨x, y⟩ = F ⟨x, y⟩ - P ⟨x, y⟩ := fun x hx => by
          rw [Set.uIcc_of_le hσ_le] at hx
          have := hpt (k - 1) ⟨x, y⟩ hx.1 (lt_of_le_of_lt hx.2 (hσ_lt k)) hy.le
          linear_combination -this
        exact ⟨hP.intervalIntegrable, ((hF.sub hP).congr hTeq).intervalIntegrable⟩
      unfold staircaseInt
      have h0 : ∫ t in -(2 : ℝ) ^ k₀..(2 : ℝ) ^ k₀, F ⟨σ k₀, t⟩ =
          (∫ t in -(2 : ℝ) ^ k₀..(2 : ℝ) ^ k₀, P ⟨σ k₀, t⟩) +
          (∫ t in -(2 : ℝ) ^ k₀..(2 : ℝ) ^ k₀, T ⟨σ k₀, t⟩) := by
        have hc := hT_cont_v k₀ (-(2 : ℝ) ^ k₀) ((2 : ℝ) ^ k₀) (by linarith [show (0 : ℝ) < (2 : ℝ) ^ k₀ by positivity]) le_rfl le_rfl
        rw [← intervalIntegral.integral_add hc.1 hc.2]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by linarith [show (0 : ℝ) < (2 : ℝ) ^ k₀ by positivity])] at ht
        exact hpt k₀ ⟨σ k₀, t⟩ le_rfl (hσ_lt k₀) (abs_le.mpr ht)
      have hsum : ∀ k ∈ Finset.Ioc k₀ K,
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k, F ⟨σ k, t⟩) +
           ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1), F ⟨σ k, t⟩) +
           ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, F ⟨x, (2 : ℝ) ^ (k - 1)⟩) -
           ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, F ⟨x, -(2 : ℝ) ^ (k - 1)⟩)) =
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k, P ⟨σ k, t⟩) +
           ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1), P ⟨σ k, t⟩) +
           ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, P ⟨x, (2 : ℝ) ^ (k - 1)⟩) -
           ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, P ⟨x, -(2 : ℝ) ^ (k - 1)⟩)) +
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k, T ⟨σ k, t⟩) +
           ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1), T ⟨σ k, t⟩) +
           ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, T ⟨x, (2 : ℝ) ^ (k - 1)⟩) -
           ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, T ⟨x, -(2 : ℝ) ^ (k - 1)⟩)) := by
        intro k hk
        have hk_gt : k₀ < k := (Finset.mem_Ioc.mp hk).1
        have hpow_le : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
        have hσ_le : σ (k - 1) ≤ σ k := by
          have := hσ_mono (k - 1); rwa [Nat.sub_add_cancel (by omega)] at this
        have h1 : ∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k, F ⟨σ k, t⟩ =
            (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k, P ⟨σ k, t⟩) +
            (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k, T ⟨σ k, t⟩) := by
          have hc := hT_cont_v k ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) hpow_le (by linarith) le_rfl
          rw [← intervalIntegral.integral_add hc.1 hc.2]
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le hpow_le] at ht
          exact hpt k ⟨σ k, t⟩ le_rfl (hσ_lt k) (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
        have h2 : ∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1), F ⟨σ k, t⟩ =
            (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1), P ⟨σ k, t⟩) +
            (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1), T ⟨σ k, t⟩) := by
          have hc := hT_cont_v k (-(2 : ℝ) ^ k) (-(2 : ℝ) ^ (k - 1)) (by linarith) le_rfl (by linarith)
          rw [← intervalIntegral.integral_add hc.1 hc.2]
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le (by linarith)] at ht
          exact hpt k ⟨σ k, t⟩ le_rfl (hσ_lt k) (abs_le.mpr ⟨ht.1, by linarith [ht.2]⟩)
        have h3 : ∫ x in σ (k - 1)..σ k, F ⟨x, (2 : ℝ) ^ (k - 1)⟩ =
            (∫ x in σ (k - 1)..σ k, P ⟨x, (2 : ℝ) ^ (k - 1)⟩) +
            (∫ x in σ (k - 1)..σ k, T ⟨x, (2 : ℝ) ^ (k - 1)⟩) := by
          have hc := hT_cont_h k ((2 : ℝ) ^ (k - 1)) hk_gt (abs_of_pos hpow_pos)
          rw [← intervalIntegral.integral_add hc.1 hc.2]
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le hσ_le] at hx
          exact hpt (k - 1) ⟨x, (2 : ℝ) ^ (k - 1)⟩ hx.1 (lt_of_le_of_lt hx.2 (hσ_lt k)) (abs_of_pos hpow_pos).le
        have h4 : ∫ x in σ (k - 1)..σ k, F ⟨x, -(2 : ℝ) ^ (k - 1)⟩ =
            (∫ x in σ (k - 1)..σ k, P ⟨x, -(2 : ℝ) ^ (k - 1)⟩) +
            (∫ x in σ (k - 1)..σ k, T ⟨x, -(2 : ℝ) ^ (k - 1)⟩) := by
          have hc := hT_cont_h k (-(2 : ℝ) ^ (k - 1)) hk_gt (by simp [abs_of_pos hpow_pos])
          rw [← intervalIntegral.integral_add hc.1 hc.2]
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le hσ_le] at hx
          exact hpt (k - 1) ⟨x, -(2 : ℝ) ^ (k - 1)⟩ hx.1 (lt_of_le_of_lt hx.2 (hσ_lt k)) (by simp [abs_of_pos hpow_pos])
        rw [h1, h2, h3, h4]; ring
      rw [h0, Finset.sum_congr rfl hsum, Finset.sum_add_distrib]; ring
    have hd_F : ∀ (G : ℂ → ℂ), (∀ s, DifferentiableAt ℂ G s) →
        ∀ (k : ℕ) (s : ℂ), σ k ≤ s.re → s.re < 1 → |s.im| ≤ (2 : ℝ) ^ k →
          DifferentiableAt ℂ (fun z => G z * (Λ_logDeriv_reg χ z - c_pole * (z - 1)⁻¹)) s := by
      intro G hGd k s h1 h2 h3
      have hne1 : s - 1 ≠ 0 := sub_ne_zero.mpr fun h => by rw [h, one_re] at h2; exact lt_irrefl 1 h2
      exact (hGd s).mul ((hstrip_k k s h1 (by linarith) h3).2.1.sub
        ((differentiableAt_const c_pole).mul ((differentiableAt_id.sub (differentiableAt_const 1)).inv hne1)))
    exact ⟨hgen F₁₂ P₁₂ (tailPair f₁ f₂) hpt_decomp₁₂ (fun k s h1 h2 h3 =>
        ⟨hd_F G₁₂ hG₁₂_diff k s h1 h2 h3, hdiff_P₁₂ s (by linarith [hσ_ge k]) h2⟩),
      hgen F₂₁ P₂₁ (tailPair f₂ f₁) hpt_decomp₂₁ (fun k s h1 h2 h3 =>
        ⟨hd_F G₂₁ hG₂₁_diff k s h1 h2 h3, hdiff_P₂₁ s (by linarith [hσ_ge k]) h2⟩)⟩
  -- For every `K ≥ max k₀ 1`, express `(1/2)*(staircaseInt tail₁₂ + star (staircaseInt tail₂₁))`
  -- in terms of `Re s = 2` vertical integrals + pole residue - horizontal edges at `±2^K`!
  let V₂ : (ℂ → ℂ) → ℕ → ℂ := fun F K =>
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K, F ⟨2, t⟩
  let H_right : (ℂ → ℂ) → ℕ → ℂ := fun F K =>
    ((2 * Real.pi : ℂ) * I)⁻¹ * ((∫ x in σ K..2, F ⟨x, (2 : ℝ) ^ K⟩) - (∫ x in σ K..2, F ⟨x, -(2 : ℝ) ^ K⟩))
  let H_left : (ℂ → ℂ) → ℕ → ℂ := fun P K =>
    ((2 * Real.pi : ℂ) * I)⁻¹ * ((∫ x in (1 / 2 : ℝ)..σ K, P ⟨x, (2 : ℝ) ^ K⟩) - (∫ x in (1 / 2 : ℝ)..σ K, P ⟨x, -(2 : ℝ) ^ K⟩))
  have halg : ∀ K : ℕ, k₀ ≤ K →
      (1 / 2 : ℂ) * (staircaseInt σ k₀ K (tailPair f₁ f₂) + star (staircaseInt σ k₀ K (tailPair f₂ f₁))) =
      ((1 / 2 : ℂ) * (c_pole * G₁₂ 1 + star (c_pole * G₂₁ 1)) +
        (1 / 2 : ℂ) * (V₂ F₁₂ K + star (V₂ F₂₁ K))) -
      (1 / 2 : ℂ) * (H_right F₁₂ K + star (H_right F₂₁ K) + H_left P₁₂ K + star (H_left P₂₁ K)) := by
    intro K hK
    have hs1 := staircase_shift_from_two hσ_mono hσ_lt hK c_pole (g := G₁₂) (L_reg := Λ_logDeriv_reg χ)
      (fun s h1 h2 h3 => ⟨hG₁₂_diff s, (hstrip_k k₀ s h1 h2 h3).2.1⟩)
      (fun k _ _ s h1 h2 _ h4 => ⟨hG₁₂_diff s, (hstrip_k k s h1 h2 h4).2.1⟩)
    have hs2 := staircase_shift_from_two hσ_mono hσ_lt hK c_pole (g := G₂₁) (L_reg := Λ_logDeriv_reg χ)
      (fun s h1 h2 h3 => ⟨hG₂₁_diff s, (hstrip_k k₀ s h1 h2 h3).2.1⟩)
      (fun k _ _ s h1 h2 _ h4 => ⟨hG₂₁_diff s, (hstrip_k k s h1 h2 h4).2.1⟩)
    have hl1 := staircase_shift_to_half hσ_mono hσ_ge_half hσ_lt hK hdiff_P₁₂
    have hl2 := staircase_shift_to_half hσ_mono hσ_ge_half hσ_lt hK hdiff_P₂₁
    have hsp := hstair_split K hK
    -- Exact cancellation of the critical-line integrals: `V_{1/2}(P₁₂) + star (V_{1/2}(P₂₁)) = 0`
    have hhalf_zero :
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K, P₁₂ ⟨1 / 2, t⟩) +
        star (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K, P₂₁ ⟨1 / 2, t⟩)) = 0 := by
      have hstar_int : star (∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K, P₂₁ ⟨1 / 2, t⟩) =
          ∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K, star (P₂₁ ⟨1 / 2, t⟩) := by
        have h2K_le : -(2 : ℝ) ^ K ≤ (2 : ℝ) ^ K := by
          linarith [show (0 : ℝ) < (2 : ℝ) ^ K by positivity]
        rw [intervalIntegral.integral_of_le h2K_le, intervalIntegral.integral_of_le h2K_le,
          Complex.star_def, ← integral_conj]
      have hstar_c : star (((2 * Real.pi : ℝ) : ℂ)⁻¹) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
        rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
      rw [star_mul', hstar_c, hstar_int, ← mul_add]
      have hcont1 : IntervalIntegrable (fun t => P₁₂ ⟨1 / 2, t⟩) volume (-(2 : ℝ) ^ K) ((2 : ℝ) ^ K) :=
        ContinuousOn.intervalIntegrable fun t _ =>
          ((hdiff_P₁₂ ⟨1 / 2, t⟩ le_rfl (by norm_num)).continuousAt.comp (continuous_mk_im (1 / 2)).continuousAt).continuousWithinAt
      have hcont2 : IntervalIntegrable (fun t => star (P₂₁ ⟨1 / 2, t⟩)) volume (-(2 : ℝ) ^ K) ((2 : ℝ) ^ K) :=
        ContinuousOn.intervalIntegrable fun t _ =>
          (continuous_star.continuousAt.comp ((hdiff_P₂₁ ⟨1 / 2, t⟩ le_rfl (by norm_num)).continuousAt.comp
            (continuous_mk_im (1 / 2)).continuousAt)).continuousWithinAt
      rw [← intervalIntegral.integral_add hcont1 hcont2]
      simp_rw [hcancel_half, intervalIntegral.integral_zero, mul_zero]
    have hst1 : staircaseInt σ k₀ K (tailPair f₁ f₂) =
        V₂ F₁₂ K + c_pole * G₁₂ 1 - H_right F₁₂ K - H_left P₁₂ K -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K, P₁₂ ⟨1 / 2, t⟩) := by
      dsimp only [V₂, H_right, H_left, F₁₂] at *
      linear_combination -hs1 - hsp.1 - hl1
    have hst2 : staircaseInt σ k₀ K (tailPair f₂ f₁) =
        V₂ F₂₁ K + c_pole * G₂₁ 1 - H_right F₂₁ K - H_left P₂₁ K -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K, P₂₁ ⟨1 / 2, t⟩) := by
      dsimp only [V₂, H_right, H_left, F₂₁] at *
      linear_combination -hs2 - hsp.2 - hl2
    rw [hst1, hst2]
    simp only [star_sub, star_add]
    linear_combination -(1 / 2 : ℂ) * hhalf_zero
  -- Limit 1: `V₂ F₁₂ K → I_mellin χ f₁X f₂X` and `V₂ F₂₁ K → I_mellin χ f₂X f₁X`
  have hV₂_eq : ∀ (K : ℕ),
      V₂ F₁₂ K = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K,
        H_mellin f₁X ⟨2, t⟩ * star (H_mellin f₂X (1 - star ⟨2, t⟩)) * Λ_logDeriv χ ⟨2, t⟩ ∧
      V₂ F₂₁ K = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K,
        H_mellin f₂X ⟨2, t⟩ * star (H_mellin f₁X (1 - star ⟨2, t⟩)) * Λ_logDeriv χ ⟨2, t⟩ := fun K => by
    have hpt : ∀ t : ℝ, Λ_logDeriv_reg χ ⟨2, t⟩ - c_pole * (⟨2, t⟩ - (1 : ℂ))⁻¹ = Λ_logDeriv χ ⟨2, t⟩ := fun t => by
      have hne1 : (⟨2, t⟩ : ℂ) ≠ 1 := fun h => by have := congrArg Complex.re h; norm_num at this
      have hLne : DirichletCharacter.LFunction χ ⟨2, t⟩ ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne1) (by norm_num)
      have hreg := Λ_logDeriv_reg_eq χ (show (0 : ℝ) < (⟨2, t⟩ : ℂ).re by norm_num) (Or.inl hne1) hLne
      simp only [c_pole]; split_ifs at hreg ⊢ <;> linear_combination hreg
    constructor
    · dsimp only [V₂, F₁₂, G₁₂]; simp_rw [hpt]
    · dsimp only [V₂, F₂₁, G₂₁]; simp_rw [hpt]
  have hlim_V1 : Tendsto (fun K => V₂ F₁₂ K) atTop (𝓝 (I_mellin χ f₁X f₂X)) :=
    (tendsto_I_mellin_trunc χ (d₁.hstep X hX) (d₂.hstep X hX)).congr fun K => (hV₂_eq K).1.symm
  have hlim_V2 : Tendsto (fun K => V₂ F₂₁ K) atTop (𝓝 (I_mellin χ f₂X f₁X)) :=
    (tendsto_I_mellin_trunc χ (d₂.hstep X hX) (d₁.hstep X hX)).congr fun K => (hV₂_eq K).2.symm
  -- Limit 2: right horizontal edges `H_right F₁₂ K → 0`, `H_right F₂₁ K → 0`
  have hlim_Hright : ∀ {g₁ g₂ : ℝ → ℂ}, IsStepProfile g₁ → IsStepProfile g₂ →
      Tendsto (fun K => H_right (fun s => H_mellin g₁ s * star (H_mellin g₂ (1 - star s)) *
        (Λ_logDeriv_reg χ s - c_pole * (s - 1)⁻¹)) K) atTop (𝓝 0) := by
    intro g₁ g₂ hg₁ hg₂
    obtain ⟨C₁, hC₁_pos, hbd₁⟩ := hg₁.norm_H_mellin_le_strip 0 2
    obtain ⟨C₂, hC₂_pos, hbd₂⟩ := hg₂.norm_H_mellin_le_strip (-1) 1
    let M : ℝ := 4 * C₁ * C₂ * (C_strip + 1)
    refine squeeze_zero_norm' (?_ : ∀ᶠ K in atTop,
      ‖H_right (fun s => H_mellin g₁ s * star (H_mellin g₂ (1 - star s)) *
        (Λ_logDeriv_reg χ s - c_pole * (s - 1)⁻¹)) K‖ ≤ M * (((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ)))) ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
      have h2K_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ K := by
        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hK)
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by linarith
      have hedge : ∀ y : ℝ, |y| = (2 : ℝ) ^ K →
          ‖∫ x in σ K..2, H_mellin g₁ ⟨x, y⟩ * star (H_mellin g₂ (1 - star ⟨x, y⟩)) *
            (Λ_logDeriv_reg χ ⟨x, y⟩ - c_pole * (⟨x, y⟩ - (1 : ℂ))⁻¹)‖ ≤
            2 * C₁ * C₂ * (C_strip + 1) * ((K : ℝ) + 10) ^ 2 * (2 : ℝ) ^ (-(K : ℝ)) := by
        intro y hy
        have hlen : |2 - σ K| ≤ 2 := by
          rw [abs_of_nonneg (by linarith [hσ_lt K])]; linarith [hσ_ge K]
        have hbd_pt : ∀ x ∈ Set.uIoc (σ K) 2,
            ‖H_mellin g₁ ⟨x, y⟩ * star (H_mellin g₂ (1 - star ⟨x, y⟩)) *
              (Λ_logDeriv_reg χ ⟨x, y⟩ - c_pole * (⟨x, y⟩ - (1 : ℂ))⁻¹)‖ ≤
              C₁ * C₂ * (C_strip + 1) * ((K : ℝ) + 10) ^ 2 * (2 : ℝ) ^ (-(K : ℝ)) := by
          intro x hx
          rw [Set.uIoc_of_le (by linarith [hσ_lt K])] at hx
          have hx0 : 0 ≤ x := by linarith [hσ_ge K, hx.1]
          have h1s : (1 : ℂ) - star (⟨x, y⟩ : ℂ) = ⟨1 - x, y⟩ := by apply Complex.ext <;> simp
          have h1 := hbd₁ ⟨x, y⟩ hx0 hx.2
          have h2 := hbd₂ ⟨1 - x, y⟩ (by linarith [hx.2]) (by linarith [hx0])
          have hst := hstrip_k K ⟨x, y⟩ hx.1.le hx.2 hy.le
          have hinv : ‖c_pole * (⟨x, y⟩ - (1 : ℂ))⁻¹‖ ≤ 1 := by
            simp only [c_pole]; split_ifs
            · rw [one_mul, norm_inv]
              exact inv_le_one_of_one_le₀ (by
                have := Complex.abs_im_le_norm (⟨x, y⟩ - (1 : ℂ)); simp at this; linarith)
            · simp
          have hK_ge1 : (1 : ℝ) ≤ ((K : ℝ) + 10) ^ 2 := by
            have : (1 : ℝ) ≤ (K : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) K]
            nlinarith
          have hΛ_bd : ‖Λ_logDeriv_reg χ ⟨x, y⟩ - c_pole * (⟨x, y⟩ - (1 : ℂ))⁻¹‖ ≤
              (C_strip + 1) * ((K : ℝ) + 10) ^ 2 := by
            calc _ ≤ ‖Λ_logDeriv_reg χ ⟨x, y⟩‖ + ‖c_pole * (⟨x, y⟩ - (1 : ℂ))⁻¹‖ := norm_sub_le _ _
              _ ≤ C_strip * ((K : ℝ) + 10) ^ 2 + 1 := add_le_add hst.2.2 hinv
              _ ≤ (C_strip + 1) * ((K : ℝ) + 10) ^ 2 := by nlinarith
          have hdiv1 : C₁ / (1 + |y|) ≤ C₁ * (2 : ℝ) ^ (-(K : ℝ)) := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv]
            exact div_le_div_of_nonneg_left hC₁_pos.le h2K_pos (by linarith)
          have hdiv2 : C₂ / (1 + |y|) ≤ C₂ := div_le_self hC₂_pos.le (by linarith [abs_nonneg y])
          rw [norm_mul, norm_mul, h1s, norm_star]
          calc ‖H_mellin g₁ ⟨x, y⟩‖ * ‖H_mellin g₂ ⟨1 - x, y⟩‖ *
                ‖Λ_logDeriv_reg χ ⟨x, y⟩ - c_pole * (⟨x, y⟩ - (1 : ℂ))⁻¹‖
              ≤ (C₁ * (2 : ℝ) ^ (-(K : ℝ))) * C₂ * ((C_strip + 1) * ((K : ℝ) + 10) ^ 2) :=
                mul_le_mul (mul_le_mul (h1.trans hdiv1) (h2.trans hdiv2) (norm_nonneg _) (by positivity))
                  hΛ_bd (norm_nonneg _) (by positivity)
            _ = C₁ * C₂ * (C_strip + 1) * ((K : ℝ) + 10) ^ 2 * (2 : ℝ) ^ (-(K : ℝ)) := by ring
        calc ‖∫ x in σ K..2, _‖
            ≤ (C₁ * C₂ * (C_strip + 1) * ((K : ℝ) + 10) ^ 2 * (2 : ℝ) ^ (-(K : ℝ))) * |2 - σ K| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hbd_pt
          _ ≤ (C₁ * C₂ * (C_strip + 1) * ((K : ℝ) + 10) ^ 2 * (2 : ℝ) ^ (-(K : ℝ))) * 2 :=
              mul_le_mul_of_nonneg_left hlen (by positivity)
          _ = 2 * C₁ * C₂ * (C_strip + 1) * ((K : ℝ) + 10) ^ 2 * (2 : ℝ) ^ (-(K : ℝ)) := by ring
      dsimp only [H_right]
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, mul_one]
      have h2pi_ge1 : (1 : ℝ) ≤ ‖(2 * Real.pi : ℂ)‖ := by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [Real.two_le_pi]
      have hinv2pi : ‖(2 * Real.pi : ℂ)‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2pi_ge1
      have hsq_le_cube : ((K : ℝ) + 10) ^ 2 ≤ ((K : ℝ) + 10) ^ 3 := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) K]
        calc ((K : ℝ) + 10) ^ 2 = ((K : ℝ) + 10) ^ 2 * 1 := (mul_one _).symm
          _ ≤ ((K : ℝ) + 10) ^ 2 * ((K : ℝ) + 10) := mul_le_mul_of_nonneg_left hK1 (sq_nonneg _)
          _ = ((K : ℝ) + 10) ^ 3 := by ring
      calc ‖(2 * Real.pi : ℂ)‖⁻¹ * ‖(∫ x in σ K..2, _) - (∫ x in σ K..2, _)‖
          ≤ 1 * (‖∫ x in σ K..2, _‖ + ‖∫ x in σ K..2, _‖) :=
            mul_le_mul hinv2pi (norm_sub_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ 4 * C₁ * C₂ * (C_strip + 1) * ((K : ℝ) + 10) ^ 2 * (2 : ℝ) ^ (-(K : ℝ)) := by
            linarith [hedge ((2 : ℝ) ^ K) (abs_of_pos h2K_pos),
              hedge (-(2 : ℝ) ^ K) (by simp [abs_of_pos h2K_pos])]
        _ ≤ M * (((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ))) := by
            rw [show M * (((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ))) =
              (4 * C₁ * C₂ * (C_strip + 1)) * ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ)) by simp only [M]; ring]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq_le_cube (by positivity))
              (Real.rpow_nonneg (by norm_num) _)
    · simpa using tendsto_poly_cube_mul_two_neg_pow.const_mul M
  -- Limit 3: left horizontal edges `H_left P₁₂ K → 0`, `H_left P₂₁ K → 0`
  obtain ⟨C_a1, hCa1_pos, hab1⟩ := horizontal_abel_bounds hprim d₁ hc_pos hc_le hX
  obtain ⟨C_a2, hCa2_pos, hab2⟩ := horizontal_abel_bounds hprim d₂ hc_pos hc_le hX
  have hlim_Hleft : Tendsto (fun K => H_left P₁₂ K) atTop (𝓝 0) ∧
      Tendsto (fun K => H_left P₂₁ K) atTop (𝓝 0) := by
    have hgen : ∀ (P : ℂ → ℂ),
        (∀ (K : ℕ) (x y : ℝ), 1 ≤ K → 1 / 2 ≤ x → x ≤ σ K → |y| = (2 : ℝ) ^ K →
          ‖P ⟨x, y⟩‖ ≤ 3 * C_a1 * C_a2 * ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ))) →
        Tendsto (fun K => H_left P K) atTop (𝓝 0) := by
      intro P hP
      let M : ℝ := 6 * C_a1 * C_a2
      refine squeeze_zero_norm' (?_ : ∀ᶠ K in atTop,
        ‖H_left P K‖ ≤ M * (((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ)))) ?_
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
        have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
        have hlen : |σ K - 1 / 2| ≤ 1 := by
          rw [abs_of_nonneg (by linarith [hσ_ge K])]; linarith [hσ_lt K]
        have hedge : ∀ y : ℝ, |y| = (2 : ℝ) ^ K →
            ‖∫ x in (1 / 2 : ℝ)..σ K, P ⟨x, y⟩‖ ≤
              3 * C_a1 * C_a2 * ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ)) := fun y hy => by
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x => P ⟨x, y⟩)
            (C := 3 * C_a1 * C_a2 * ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ)))
            (fun x hx => by
              rw [Set.uIoc_of_le (hσ_ge_half K)] at hx
              exact hP K x y hK hx.1.le hx.2 hy)
          calc ‖∫ x in (1 / 2 : ℝ)..σ K, P ⟨x, y⟩‖
              ≤ (3 * C_a1 * C_a2 * ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ))) * |σ K - 1 / 2| := h1
            _ ≤ (3 * C_a1 * C_a2 * ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ))) * 1 :=
                mul_le_mul_of_nonneg_left hlen (by positivity)
            _ = _ := mul_one _
        dsimp only [H_left]
        rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, mul_one]
        have h2pi_ge1 : (1 : ℝ) ≤ ‖(2 * Real.pi : ℂ)‖ := by
          rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          linarith [Real.two_le_pi]
        calc ‖(2 * Real.pi : ℂ)‖⁻¹ * ‖(∫ x in (1 / 2 : ℝ)..σ K, P ⟨x, (2 : ℝ) ^ K⟩) -
                (∫ x in (1 / 2 : ℝ)..σ K, P ⟨x, -(2 : ℝ) ^ K⟩)‖
            ≤ 1 * (‖∫ x in (1 / 2 : ℝ)..σ K, P ⟨x, (2 : ℝ) ^ K⟩‖ +
                ‖∫ x in (1 / 2 : ℝ)..σ K, P ⟨x, -(2 : ℝ) ^ K⟩‖) :=
              mul_le_mul (inv_le_one_of_one_le₀ h2pi_ge1) (norm_sub_le _ _) (norm_nonneg _) zero_le_one
          _ ≤ M * (((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ))) := by
              have hA := hedge ((2 : ℝ) ^ K) (abs_of_pos h2K_pos)
              have hB := hedge (-(2 : ℝ) ^ K) (by simp [abs_of_pos h2K_pos])
              simp only [M]; linarith
      · simpa using tendsto_poly_cube_mul_two_neg_pow.const_mul M
    have hpow_mul : ∀ (K : ℕ) (x : ℝ),
        ((2 : ℝ) ^ K) ^ (-x) * ((2 : ℝ) ^ K) ^ (x - 1) = (2 : ℝ) ^ (-(K : ℝ)) := fun K x => by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < (2 : ℝ) ^ K),
        show -x + (x - 1) = (-1 : ℝ) by ring, Real.rpow_neg_one,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
    constructor
    · refine hgen P₁₂ fun K x y hK hx1 hx2 hy => ?_
      have hb1 := hab1 K x y hK hx1 hx2 hy
      have hb2 := hab2 K x y hK hx1 hx2 hy
      have h1s : (1 : ℂ) - star (⟨x, y⟩ : ℂ) = ⟨1 - x, y⟩ := by apply Complex.ext <;> simp
      dsimp only [P₁₂]
      rw [h1s]
      have ht1 : ‖h_carry χ d₁ ⟨x, y⟩ * star (H_untrunc f₂ ⟨1 - x, y⟩)‖ ≤
          C_a1 * C_a2 * ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ)) := by
        rw [norm_mul, norm_star]
        calc _ ≤ (C_a1 * ((K : ℝ) + 10) ^ 2 * ((2 : ℝ) ^ K) ^ (-x)) *
                (C_a2 * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (x - 1)) :=
              mul_le_mul hb1.1 hb2.2.2.2.1 (norm_nonneg _) (by positivity)
          _ = C_a1 * C_a2 * ((K : ℝ) + 10) ^ 3 * (((2 : ℝ) ^ K) ^ (-x) * ((2 : ℝ) ^ K) ^ (x - 1)) := by ring
          _ = _ := by rw [hpow_mul]
      have ht2 : ‖h_carry χ d₁ ⟨x, y⟩ * star (T_tail f₂ X ⟨1 - x, y⟩)‖ ≤
          C_a1 * C_a2 * ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ)) := by
        rw [norm_mul, norm_star]
        calc _ ≤ (C_a1 * ((K : ℝ) + 10) ^ 2 * ((2 : ℝ) ^ K) ^ (-x)) *
                (C_a2 * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (x - 1)) :=
              mul_le_mul hb1.1 hb2.2.2.2.2.2 (norm_nonneg _) (by positivity)
          _ = C_a1 * C_a2 * ((K : ℝ) + 10) ^ 3 * (((2 : ℝ) ^ K) ^ (-x) * ((2 : ℝ) ^ K) ^ (x - 1)) := by ring
          _ = _ := by rw [hpow_mul]
      have ht3 : ‖T_tail f₁ X ⟨x, y⟩ * h_carry_tilde χ d₂ ⟨x, y⟩‖ ≤
          C_a1 * C_a2 * ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ)) := by
        rw [norm_mul]
        calc _ ≤ (C_a1 * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (-x)) *
                (C_a2 * ((K : ℝ) + 10) ^ 2 * ((2 : ℝ) ^ K) ^ (x - 1)) :=
              mul_le_mul hb1.2.2.2.2.1 hb2.2.1 (norm_nonneg _) (by positivity)
          _ = C_a1 * C_a2 * ((K : ℝ) + 10) ^ 3 * (((2 : ℝ) ^ K) ^ (-x) * ((2 : ℝ) ^ K) ^ (x - 1)) := by ring
          _ = _ := by rw [hpow_mul]
      linarith [norm_sub_le (h_carry χ d₁ ⟨x, y⟩ * star (H_untrunc f₂ ⟨1 - x, y⟩) -
          h_carry χ d₁ ⟨x, y⟩ * star (T_tail f₂ X ⟨1 - x, y⟩))
          (T_tail f₁ X ⟨x, y⟩ * h_carry_tilde χ d₂ ⟨x, y⟩),
        norm_sub_le (h_carry χ d₁ ⟨x, y⟩ * star (H_untrunc f₂ ⟨1 - x, y⟩))
          (h_carry χ d₁ ⟨x, y⟩ * star (T_tail f₂ X ⟨1 - x, y⟩))]
    · refine hgen P₂₁ fun K x y hK hx1 hx2 hy => ?_
      have hb1 := hab1 K x y hK hx1 hx2 hy
      have hb2 := hab2 K x y hK hx1 hx2 hy
      have h1s : (1 : ℂ) - star (⟨x, y⟩ : ℂ) = ⟨1 - x, y⟩ := by apply Complex.ext <;> simp
      dsimp only [P₂₁]
      rw [h1s]
      have ht1 : ‖H_untrunc f₂ ⟨x, y⟩ * h_carry_tilde χ d₁ ⟨x, y⟩‖ ≤
          C_a1 * C_a2 * ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ)) := by
        rw [norm_mul]
        calc _ ≤ (C_a2 * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (-x)) *
                (C_a1 * ((K : ℝ) + 10) ^ 2 * ((2 : ℝ) ^ K) ^ (x - 1)) :=
              mul_le_mul hb2.2.2.1 hb1.2.1 (norm_nonneg _) (by positivity)
          _ = C_a1 * C_a2 * ((K : ℝ) + 10) ^ 3 * (((2 : ℝ) ^ K) ^ (-x) * ((2 : ℝ) ^ K) ^ (x - 1)) := by ring
          _ = _ := by rw [hpow_mul]
      have ht2 : ‖T_tail f₂ X ⟨x, y⟩ * h_carry_tilde χ d₁ ⟨x, y⟩‖ ≤
          C_a1 * C_a2 * ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ)) := by
        rw [norm_mul]
        calc _ ≤ (C_a2 * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (-x)) *
                (C_a1 * ((K : ℝ) + 10) ^ 2 * ((2 : ℝ) ^ K) ^ (x - 1)) :=
              mul_le_mul hb2.2.2.2.2.1 hb1.2.1 (norm_nonneg _) (by positivity)
          _ = C_a1 * C_a2 * ((K : ℝ) + 10) ^ 3 * (((2 : ℝ) ^ K) ^ (-x) * ((2 : ℝ) ^ K) ^ (x - 1)) := by ring
          _ = _ := by rw [hpow_mul]
      have ht3 : ‖h_carry χ d₂ ⟨x, y⟩ * star (T_tail f₁ X ⟨1 - x, y⟩)‖ ≤
          C_a1 * C_a2 * ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ)) := by
        rw [norm_mul, norm_star]
        calc _ ≤ (C_a2 * ((K : ℝ) + 10) ^ 2 * ((2 : ℝ) ^ K) ^ (-x)) *
                (C_a1 * ((K : ℝ) + 10) * ((2 : ℝ) ^ K) ^ (x - 1)) :=
              mul_le_mul hb2.1 hb1.2.2.2.2.2 (norm_nonneg _) (by positivity)
          _ = C_a1 * C_a2 * ((K : ℝ) + 10) ^ 3 * (((2 : ℝ) ^ K) ^ (-x) * ((2 : ℝ) ^ K) ^ (x - 1)) := by ring
          _ = _ := by rw [hpow_mul]
      linarith [norm_sub_le (H_untrunc f₂ ⟨x, y⟩ * h_carry_tilde χ d₁ ⟨x, y⟩ -
          T_tail f₂ X ⟨x, y⟩ * h_carry_tilde χ d₁ ⟨x, y⟩)
          (h_carry χ d₂ ⟨x, y⟩ * star (T_tail f₁ X ⟨1 - x, y⟩)),
        norm_sub_le (H_untrunc f₂ ⟨x, y⟩ * h_carry_tilde χ d₁ ⟨x, y⟩)
          (T_tail f₂ X ⟨x, y⟩ * h_carry_tilde χ d₁ ⟨x, y⟩)]
  -- Match the pole term `(1/2)*(c_pole * G₁₂ 1 + star (c_pole * G₂₁ 1))`
  have hpole_eq : (1 / 2 : ℂ) * (c_pole * G₁₂ 1 + star (c_pole * G₂₁ 1)) =
      if χ = 1 then (1 / 2 : ℂ) * (H_mellin f₁X 0 * star (H_mellin f₂X 1) +
        H_mellin f₁X 1 * star (H_mellin f₂X 0)) else 0 := by
    have h1s : (1 : ℂ) - star (1 : ℂ) = 0 := by simp
    simp only [c_pole, G₁₂, G₂₁, h1s]
    split_ifs
    · simp only [one_mul, star_mul', star_star]; ring
    · simp
  -- Combine all limits using `halg`
  have hlim_rhs : Tendsto (fun K : ℕ =>
      ((1 / 2 : ℂ) * (c_pole * G₁₂ 1 + star (c_pole * G₂₁ 1)) +
        (1 / 2 : ℂ) * (V₂ F₁₂ K + star (V₂ F₂₁ K))) -
      (1 / 2 : ℂ) * (H_right F₁₂ K + star (H_right F₂₁ K) + H_left P₁₂ K + star (H_left P₂₁ K)))
      atTop
      (𝓝 (((1 / 2 : ℂ) * (c_pole * G₁₂ 1 + star (c_pole * G₂₁ 1)) +
        (1 / 2 : ℂ) * (I_mellin χ f₁X f₂X + star (I_mellin χ f₂X f₁X))) -
      (1 / 2 : ℂ) * (0 + star (0 : ℂ) + 0 + star (0 : ℂ)))) := by
    refine (tendsto_const_nhds.add ((hlim_V1.add (continuous_star.tendsto _ |>.comp hlim_V2)).const_mul _)).sub ?_
    refine (((((hlim_Hright (d₁.hstep X hX) (d₂.hstep X hX)).add
      (continuous_star.tendsto _ |>.comp (hlim_Hright (d₂.hstep X hX) (d₁.hstep X hX)))).add
      hlim_Hleft.1).add (continuous_star.tendsto _ |>.comp hlim_Hleft.2)).const_mul _)
  rw [hpole_eq] at hlim_rhs
  simp only [star_zero, add_zero, mul_zero, sub_zero] at hlim_rhs
  refine hlim_rhs.congr' ?_
  filter_upwards [eventually_ge_atTop k₀] with K hK
  rw [← hpole_eq]
  exact (halg K hK).symm

set_option maxHeartbeats 1200000 in
/-- Uniform bound in `K ≥ k₀` on the pair tail staircase integral `‖staircaseInt σ k₀ K tailPair‖`,
giving `O((1 + Real.log X) ^ 3 / X)` when `X ^ 12 < 2 ^ k₀` and `k₀ + 10 ≤ 40 * (1 + Real.log X)`. -/
lemma norm_staircaseInt_tailPair_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {f₁ f₂ : ℝ → ℂ} (d₁ : CarryFactorData χ f₁) (d₂ : CarryFactorData χ f₂)
    {c C_strip : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 4) (hC_pos : 0 < C_strip)
    (hstrip : ∀ s : ℂ, 1 - c / Real.log (2 + |s.im|) ≤ s.re → s.re ≤ 2 →
      F_char χ s ≠ 0 ∧ DifferentiableAt ℂ (Λ_logDeriv_reg χ) s ∧
      ‖Λ_logDeriv_reg χ s‖ ≤ C_strip * (Real.log (2 + |s.im|)) ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (k₀ K : ℕ), 2 ≤ X → X ^ 12 < (2 : ℝ) ^ k₀ →
      (k₀ : ℝ) + 10 ≤ 40 * (1 + Real.log X) → k₀ ≤ K →
      let σ : ℕ → ℝ := fun k => 1 - c / ((k : ℝ) + 10)
      let tailPair : ℂ → ℂ := fun s => T_tail f₁ X s * star (T_tail f₂ X (1 - star s)) * Λ_logDeriv χ s
      ‖staircaseInt σ k₀ K tailPair‖ ≤ C * (1 + Real.log X) ^ 3 / X := by
  have hB1_pos : 0 < d₁.B := d₁.hB_pos
  have hB2_pos : 0 < d₂.B := d₂.hB_pos
  have hCibp_pos : 0 < d₁.C_ibp := d₁.hC_ibp_pos
  let σ : ℕ → ℝ := fun k => 1 - c / ((k : ℝ) + 10)
  let η : ℕ → ℝ := fun k => c / ((k : ℝ) + 10)
  have hη_pos : ∀ k, 0 < η k := fun k => by simp only [η]; positivity
  have hσ_ge : ∀ k, 3 / 4 ≤ σ k := fun k => by
    simp only [σ]
    have : c / ((k : ℝ) + 10) ≤ 1 / 4 := by
      calc c / ((k : ℝ) + 10) ≤ (1 / 4) / 1 :=
            div_le_div₀ (by norm_num) hc_le zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
        _ = 1 / 4 := div_one _
    linarith
  have hσ_lt : ∀ k, σ k < 1 := fun k => by simp only [σ]; linarith [hη_pos k]
  have hσ_mono : ∀ k, σ k ≤ σ (k + 1) := fun k => by
    simp only [σ]
    have := div_le_div_of_nonneg_left hc_pos.le (show 0 < (k : ℝ) + 10 by positivity)
      (show (k : ℝ) + 10 ≤ ((k + 1 : ℕ) : ℝ) + 10 by push_cast; linarith)
    linarith
  let C_Λ : ℝ := C_strip + 1 / c
  have hCΛ_pos : 0 < C_Λ := by positivity
  -- Bound `‖Λ_logDeriv χ s‖ ≤ C_Λ * (k + 10)^2` on vertical `s.re = σ k, |s.im| ≤ 2^k`
  -- and on horizontal `σ (k-1) ≤ s.re ≤ σ k, |s.im| = 2^(k-1)`
  have hΛ_bd_v : ∀ (k : ℕ) (t : ℝ), |t| ≤ (2 : ℝ) ^ k →
      ‖Λ_logDeriv χ ⟨σ k, t⟩‖ ≤ C_Λ * ((k : ℝ) + 10) ^ 2 := by
    intro k t ht
    have hlog := log_two_add_abs_le_dyadic ht
    have hlog_pos : 0 < Real.log (2 + |t|) := Real.log_pos (by linarith [abs_nonneg t])
    have hre : 1 - c / Real.log (2 + |t|) ≤ σ k := by
      simp only [σ]
      have := div_le_div_of_nonneg_left hc_pos.le hlog_pos hlog
      linarith
    have hst := hstrip ⟨σ k, t⟩ hre (by linarith [hσ_lt k])
    have hne1 : (⟨σ k, t⟩ : ℂ) ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [hσ_lt k]
    have hLne : DirichletCharacter.LFunction χ ⟨σ k, t⟩ ≠ 0 := fun h0 => hst.1 (by
      rw [F_char_eq_of_ne_one χ hne1, h0, mul_zero])
    have hreg := Λ_logDeriv_reg_eq χ (by linarith [hσ_ge k]) (Or.inl hne1) hLne
    have hinv : ‖if χ = 1 then (⟨σ k, t⟩ - (1 : ℂ))⁻¹ else (0 : ℂ)‖ ≤ ((k : ℝ) + 10) / c := by
      split_ifs
      · rw [norm_inv]
        have hge : η k ≤ ‖(⟨σ k, t⟩ : ℂ) - 1‖ := by
          have := Complex.re_le_norm ((1 : ℂ) - ⟨σ k, t⟩)
          rw [norm_sub_rev] at this
          simpa [σ, η] using this
        calc ‖(⟨σ k, t⟩ : ℂ) - 1‖⁻¹ ≤ (η k)⁻¹ := inv_anti₀ (hη_pos k) hge
          _ = ((k : ℝ) + 10) / c := by simp only [η, inv_div]
      · simp; positivity
    have hsub : Λ_logDeriv χ ⟨σ k, t⟩ = Λ_logDeriv_reg χ ⟨σ k, t⟩ - if χ = 1 then (⟨σ k, t⟩ - (1 : ℂ))⁻¹ else 0 := by
      linear_combination -hreg
    have hreg_bd : ‖Λ_logDeriv_reg χ ⟨σ k, t⟩‖ ≤ C_strip * ((k : ℝ) + 10) ^ 2 :=
      hst.2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_pos.le hlog 2) hC_pos.le)
    have hlin_sq : ((k : ℝ) + 10) / c ≤ (1 / c) * ((k : ℝ) + 10) ^ 2 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [div_eq_mul_inv, one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    rw [hsub]
    calc _ ≤ ‖Λ_logDeriv_reg χ ⟨σ k, t⟩‖ + ‖if χ = 1 then (⟨σ k, t⟩ - (1 : ℂ))⁻¹ else (0 : ℂ)‖ := norm_sub_le _ _
      _ ≤ C_strip * ((k : ℝ) + 10) ^ 2 + (1 / c) * ((k : ℝ) + 10) ^ 2 := add_le_add hreg_bd (hinv.trans hlin_sq)
      _ = C_Λ * ((k : ℝ) + 10) ^ 2 := by simp only [C_Λ]; ring
  have hΛ_bd_h : ∀ (k : ℕ) (x y : ℝ), 1 ≤ k → σ (k - 1) ≤ x → x ≤ σ k → |y| = (2 : ℝ) ^ (k - 1) →
      ‖Λ_logDeriv χ ⟨x, y⟩‖ ≤ C_Λ * ((k : ℝ) + 10) ^ 2 := by
    intro k x y hk hx1 hx2 hy
    have hlog := log_two_add_abs_le_dyadic (k := k - 1) hy.le
    have hlog_pos : 0 < Real.log (2 + |y|) := Real.log_pos (by linarith [abs_nonneg y])
    have hre : 1 - c / Real.log (2 + |y|) ≤ x := by
      have hdiv : c / (((k - 1 : ℕ) : ℝ) + 10) ≤ c / Real.log (2 + |y|) :=
        div_le_div_of_nonneg_left hc_pos.le hlog_pos hlog
      simp only [σ] at hx1; linarith
    have hst := hstrip ⟨x, y⟩ hre (by linarith [hσ_lt k])
    have hy1 : 1 ≤ |y| := by rw [hy]; exact one_le_pow₀ (by norm_num)
    have hne1 : (⟨x, y⟩ : ℂ) ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp at this; rw [this, abs_zero] at hy1; linarith
    have hLne : DirichletCharacter.LFunction χ ⟨x, y⟩ ≠ 0 := fun h0 => hst.1 (by
      rw [F_char_eq_of_ne_one χ hne1, h0, mul_zero])
    have hreg := Λ_logDeriv_reg_eq χ (by linarith [hσ_ge (k - 1)]) (Or.inl hne1) hLne
    have hinv : ‖if χ = 1 then (⟨x, y⟩ - (1 : ℂ))⁻¹ else (0 : ℂ)‖ ≤ 1 := by
      split_ifs
      · rw [norm_inv]
        exact inv_le_one_of_one_le₀ (by
          have := Complex.abs_im_le_norm (⟨x, y⟩ - (1 : ℂ)); simp at this; linarith)
      · simp
    have hsub : Λ_logDeriv χ ⟨x, y⟩ = Λ_logDeriv_reg χ ⟨x, y⟩ - if χ = 1 then (⟨x, y⟩ - (1 : ℂ))⁻¹ else 0 := by
      linear_combination -hreg
    have hkm1_le : (((k - 1 : ℕ) : ℝ) + 10) ≤ (k : ℝ) + 10 := by
      have : (k - 1 : ℕ) ≤ k := Nat.sub_le k 1
      have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have hreg_bd : ‖Λ_logDeriv_reg χ ⟨x, y⟩‖ ≤ C_strip * ((k : ℝ) + 10) ^ 2 :=
      hst.2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_pos.le (hlog.trans hkm1_le) 2) hC_pos.le)
    have h1_le : (1 : ℝ) ≤ (1 / c) * ((k : ℝ) + 10) ^ 2 := by
      have hc1 : 1 ≤ 1 / c := (one_le_div hc_pos).mpr (by linarith)
      have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 10) ^ 2 := by
        have : (1 : ℝ) ≤ (k : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith
      nlinarith
    rw [hsub]
    calc _ ≤ ‖Λ_logDeriv_reg χ ⟨x, y⟩‖ + ‖if χ = 1 then (⟨x, y⟩ - (1 : ℂ))⁻¹ else (0 : ℂ)‖ := norm_sub_le _ _
      _ ≤ C_strip * ((k : ℝ) + 10) ^ 2 + (1 / c) * ((k : ℝ) + 10) ^ 2 := add_le_add hreg_bd (hinv.trans h1_le)
      _ = C_Λ * ((k : ℝ) + 10) ^ 2 := by simp only [C_Λ]; ring
  -- Poly-cube absorption constant for outer sums
  obtain ⟨C_poly, hCpoly_pos, hpoly⟩ := poly_cube_le_two_pow (δ := 1 / 12) (by norm_num)
  let r : ℝ := (2 : ℝ) ^ (-(1 / 12 : ℝ))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  -- Assemble global constant `C`
  let C_cent : ℝ := 40 ^ 3 * C_Λ * (Real.pi * d₁.B ^ 2 + Real.pi / c * d₂.B ^ 2)
  let C_out_v : ℝ := C_Λ * (16 * d₁.C_ibp ^ 2 + 4 * Real.pi * d₁.B ^ 2 + Real.pi / c * d₂.B ^ 2)
  let C_out_h : ℝ := 2 * c * C_Λ * (4 * d₁.C_ibp + 2 * d₁.B) * (d₂.B / c)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  let C : ℝ := C_cent + (2 * C_out_v + 2 * C_out_h) * C_poly / (1 - r)
  refine ⟨C, by positivity, fun X k₀ K hX hX12 hk₀_bd hK => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have h1log_ge1 : (1 : ℝ) ≤ (1 + Real.log X) ^ 3 := by
    have : (1 : ℝ) ≤ 1 + Real.log X := by linarith
    calc (1 : ℝ) = 1 ^ 3 := by norm_num
      _ ≤ (1 + Real.log X) ^ 3 := pow_le_pow_left₀ zero_le_one this 3
  -- Bound 1: Central vertical segment `[-2^{k₀}, 2^{k₀}]` at `σ k₀`
  have hcent_bd : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in -(2 : ℝ) ^ k₀..(2 : ℝ) ^ k₀,
        T_tail f₁ X ⟨σ k₀, t⟩ * star (T_tail f₂ X (1 - star ⟨σ k₀, t⟩)) * Λ_logDeriv χ ⟨σ k₀, t⟩‖ ≤
      C_cent * (1 + Real.log X) ^ 3 / X := by
    have hT_le : -(2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ k₀ := by linarith [show (0 : ℝ) < (2 : ℝ) ^ k₀ by positivity]
    rw [intervalIntegral.integral_of_le hT_le, norm_mul, norm_inv,
      show ((2 * Real.pi : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) from rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hp1 := plancherel_T_tail_le (σ k₀) hX_pos (by linarith [hσ_ge k₀]) d₁.hmeas (fun u _ => d₁.hbd u)
    have hp2 := plancherel_T_tail_le (η k₀) hX_pos (hη_pos k₀) d₂.hmeas (fun u _ => d₂.hbd u)
    have h1s : ∀ t : ℝ, (1 : ℂ) - star (⟨σ k₀, t⟩ : ℂ) = ⟨η k₀, t⟩ := fun t => by
      apply Complex.ext <;> simp [σ, η]
    simp_rw [h1s]
    let S := Ioc (-(2 : ℝ) ^ k₀) ((2 : ℝ) ^ k₀)
    have hF1_int : IntegrableOn (fun t : ℝ => ‖T_tail f₁ X ⟨σ k₀, t⟩ * Λ_logDeriv χ ⟨σ k₀, t⟩‖ ^ 2) S := by
      have hdom : IntegrableOn (fun t : ℝ => (C_Λ * ((k₀ : ℝ) + 10) ^ 2) ^ 2 * ‖T_tail f₁ X ⟨σ k₀, t⟩‖ ^ 2) S :=
        (hp1.1.const_mul _).integrableOn
      refine hdom.mono' ?_ ?_
      · have hcont : ContinuousOn (fun t : ℝ => ‖T_tail f₁ X ⟨σ k₀, t⟩ * Λ_logDeriv χ ⟨σ k₀, t⟩‖ ^ 2) S := by
          intro t ht
          have hTd := (differentiableAt_integral_cpow_Ioi d₁.hB_pos.le hX_pos d₁.hmeas (fun u _ => d₁.hbd u)
            (show 0 < (⟨σ k₀, t⟩ : ℂ).re by linarith [hσ_ge k₀])).2
          have hlog := log_two_add_abs_le_dyadic (k := k₀) (abs_le.mpr ⟨ht.1.le, ht.2⟩)
          have hlog_pos : 0 < Real.log (2 + |t|) := Real.log_pos (by linarith [abs_nonneg t])
          have hre : 1 - c / Real.log (2 + |t|) ≤ σ k₀ := by
            simp only [σ]; linarith [div_le_div_of_nonneg_left hc_pos.le hlog_pos hlog]
          have hst := hstrip ⟨σ k₀, t⟩ hre (by linarith [hσ_lt k₀])
          have hne1 : (⟨σ k₀, t⟩ : ℂ) ≠ 1 := fun h => by
            have := congrArg Complex.re h; simp at this; linarith [hσ_lt k₀]
          have hΛ_cont : ContinuousAt (fun u : ℝ => Λ_logDeriv χ ⟨σ k₀, u⟩) t := by
            have heq : (fun u : ℝ => Λ_logDeriv χ ⟨σ k₀, u⟩) =ᶠ[𝓝 t]
                fun u => Λ_logDeriv_reg χ ⟨σ k₀, u⟩ - if χ = 1 then (⟨σ k₀, u⟩ - (1 : ℂ))⁻¹ else 0 := by
              have hopen : IsOpen {z : ℂ | F_char χ z ≠ 0} :=
                isOpen_ne.preimage (differentiable_F_char χ).continuous
              filter_upwards [(continuous_mk_im (σ k₀)).continuousAt.preimage_mem_nhds
                (hopen.mem_nhds hst.1)] with u hu
              have hune1 : (⟨σ k₀, u⟩ : ℂ) ≠ 1 := fun h => by
                have := congrArg Complex.re h; simp at this; linarith [hσ_lt k₀]
              have hLu : DirichletCharacter.LFunction χ ⟨σ k₀, u⟩ ≠ 0 := fun h0 => hu (by
                rw [F_char_eq_of_ne_one χ hune1, h0, mul_zero])
              have hreg := Λ_logDeriv_reg_eq χ (by linarith [hσ_ge k₀]) (Or.inl hune1) hLu
              linear_combination -hreg
            refine ContinuousAt.congr ?_ heq.symm
            refine (hst.2.1.continuousAt.comp (continuous_mk_im (σ k₀)).continuousAt).sub ?_
            split_ifs
            · exact ((continuous_mk_im (σ k₀)).continuousAt.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hne1)
            · exact continuousAt_const
          exact (((hTd.continuousAt.comp (continuous_mk_im (σ k₀)).continuousAt).mul hΛ_cont).norm.pow 2).continuousWithinAt
        exact hcont.aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, mul_comm]
        have hΛ := hΛ_bd_v k₀ t (abs_le.mpr ⟨ht.1.le, ht.2⟩)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hΛ 2) (sq_nonneg _)
    have hF1_bd : ∫ t in S, ‖T_tail f₁ X ⟨σ k₀, t⟩ * Λ_logDeriv χ ⟨σ k₀, t⟩‖ ^ 2 ≤
        (C_Λ * ((k₀ : ℝ) + 10) ^ 2) ^ 2 * ((2 * Real.pi) * d₁.B ^ 2 * X ^ (-2 * σ k₀)) := by
      have hle1 : ∫ t in S, ‖T_tail f₁ X ⟨σ k₀, t⟩ * Λ_logDeriv χ ⟨σ k₀, t⟩‖ ^ 2 ≤
          ∫ t in S, (C_Λ * ((k₀ : ℝ) + 10) ^ 2) ^ 2 * ‖T_tail f₁ X ⟨σ k₀, t⟩‖ ^ 2 := by
        refine setIntegral_mono_on hF1_int (hp1.1.const_mul _).integrableOn measurableSet_Ioc fun t ht => ?_
        rw [norm_mul, mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          (hΛ_bd_v k₀ t (abs_le.mpr ⟨ht.1.le, ht.2⟩)) 2) (sq_nonneg _)
      rw [integral_const_mul] at hle1
      have hset_le : ∫ t in S, ‖T_tail f₁ X ⟨σ k₀, t⟩‖ ^ 2 ≤ (Real.pi / σ k₀) * d₁.B ^ 2 * X ^ (-2 * σ k₀) :=
        (setIntegral_le_integral hp1.1 (Eventually.of_forall fun _ => sq_nonneg _)).trans hp1.2
      have hpi_le : Real.pi / σ k₀ ≤ 2 * Real.pi := by
        rw [div_le_iff₀ (by linarith [hσ_ge k₀])]; nlinarith [Real.pi_pos, hσ_ge k₀]
      have h1 : (Real.pi / σ k₀) * d₁.B ^ 2 * X ^ (-2 * σ k₀) ≤ 2 * Real.pi * d₁.B ^ 2 * X ^ (-2 * σ k₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi_le (sq_nonneg _)) (Real.rpow_nonneg hX_pos.le _)
      exact hle1.trans (mul_le_mul_of_nonneg_left (hset_le.trans h1) (sq_nonneg _))
    have hG2_int : IntegrableOn (fun t : ℝ => ‖star (T_tail f₂ X ⟨η k₀, t⟩)‖ ^ 2) S := by
      simpa only [norm_star] using hp2.1.integrableOn
    have hG2_bd : ∫ t in S, ‖star (T_tail f₂ X ⟨η k₀, t⟩)‖ ^ 2 ≤
        (Real.pi / η k₀) * d₂.B ^ 2 * X ^ (-2 * η k₀) := by
      simp only [norm_star]
      exact (setIntegral_le_integral hp2.1 (Eventually.of_forall fun _ => sq_nonneg _)).trans hp2.2
    -- Apply AM-GM with `lam = (C_Λ * (k₀ + 10)^2)⁻¹ * X^(σ k₀ - η k₀)`
    let lam : ℝ := (C_Λ * ((k₀ : ℝ) + 10) ^ 2)⁻¹ * X ^ (σ k₀ - η k₀)
    have hlam : 0 < lam := by positivity
    have hamgm := norm_integral_mul_le_amgm hlam hF1_int hG2_int hF1_bd hG2_bd
    have hrearr : (fun t : ℝ => T_tail f₁ X ⟨σ k₀, t⟩ * star (T_tail f₂ X ⟨η k₀, t⟩) * Λ_logDeriv χ ⟨σ k₀, t⟩) =
        fun t => (T_tail f₁ X ⟨σ k₀, t⟩ * Λ_logDeriv χ ⟨σ k₀, t⟩) * star (T_tail f₂ X ⟨η k₀, t⟩) := by
      ext t; ring
    rw [hrearr]
    have hpow1 : X ^ (σ k₀ - η k₀) * X ^ (-2 * σ k₀) = X⁻¹ := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_neg_one]; congr 1; simp only [σ, η]; ring
    have hpow2 : (X ^ (σ k₀ - η k₀))⁻¹ * X ^ (-2 * η k₀) = X⁻¹ := by
      rw [← Real.rpow_neg hX_pos.le, ← Real.rpow_add hX_pos, ← Real.rpow_neg_one]; congr 1; simp only [σ, η]; ring
    have hterm1 : (lam / 2) * ((C_Λ * ((k₀ : ℝ) + 10) ^ 2) ^ 2 * (2 * Real.pi * d₁.B ^ 2 * X ^ (-2 * σ k₀))) =
        C_Λ * ((k₀ : ℝ) + 10) ^ 2 * (Real.pi * d₁.B ^ 2) / X := by
      simp only [lam]
      have hne : C_Λ * ((k₀ : ℝ) + 10) ^ 2 ≠ 0 := by positivity
      calc ((C_Λ * ((k₀ : ℝ) + 10) ^ 2)⁻¹ * X ^ (σ k₀ - η k₀) / 2) *
              ((C_Λ * ((k₀ : ℝ) + 10) ^ 2) ^ 2 * (2 * Real.pi * d₁.B ^ 2 * X ^ (-2 * σ k₀)))
          = ((C_Λ * ((k₀ : ℝ) + 10) ^ 2)⁻¹ * (C_Λ * ((k₀ : ℝ) + 10) ^ 2) ^ 2) *
              (Real.pi * d₁.B ^ 2) * (X ^ (σ k₀ - η k₀) * X ^ (-2 * σ k₀)) := by ring
        _ = C_Λ * ((k₀ : ℝ) + 10) ^ 2 * (Real.pi * d₁.B ^ 2) / X := by
            rw [hpow1, div_eq_mul_inv]; field_simp [hne]
    have hterm2 : (1 / (2 * lam)) * ((Real.pi / η k₀) * d₂.B ^ 2 * X ^ (-2 * η k₀)) =
        (1 / 2) * C_Λ * ((k₀ : ℝ) + 10) ^ 3 * (Real.pi / c * d₂.B ^ 2) / X := by
      simp only [lam, η]
      have hne : C_Λ * ((k₀ : ℝ) + 10) ^ 2 ≠ 0 := by positivity
      have hXpow_ne : X ^ (σ k₀ - η k₀) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
      calc (1 / (2 * ((C_Λ * ((k₀ : ℝ) + 10) ^ 2)⁻¹ * X ^ (σ k₀ - η k₀)))) *
              ((Real.pi / (c / ((k₀ : ℝ) + 10))) * d₂.B ^ 2 * X ^ (-2 * η k₀))
          = (1 / 2) * (C_Λ * ((k₀ : ℝ) + 10) ^ 2) * (Real.pi / c * ((k₀ : ℝ) + 10) * d₂.B ^ 2) *
              ((X ^ (σ k₀ - η k₀))⁻¹ * X ^ (-2 * η k₀)) := by
            field_simp [hne, hXpow_ne, hc_pos.ne']
        _ = (1 / 2) * C_Λ * ((k₀ : ℝ) + 10) ^ 3 * (Real.pi / c * d₂.B ^ 2) / X := by
            rw [hpow2, div_eq_mul_inv]; ring
    rw [hterm1, hterm2] at hamgm
    have hk_sq_le : ((k₀ : ℝ) + 10) ^ 2 ≤ ((k₀ : ℝ) + 10) ^ 3 := by
      have hk1 : (1 : ℝ) ≤ (k₀ : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) k₀]
      nlinarith
    have hk_cube_le : ((k₀ : ℝ) + 10) ^ 3 ≤ 40 ^ 3 * (1 + Real.log X) ^ 3 := by
      calc ((k₀ : ℝ) + 10) ^ 3 ≤ (40 * (1 + Real.log X)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hk₀_bd 3
        _ = 40 ^ 3 * (1 + Real.log X) ^ 3 := by ring
    calc (2 * Real.pi)⁻¹ * ‖∫ t in S, _‖
        ≤ 1 * (C_Λ * ((k₀ : ℝ) + 10) ^ 2 * (Real.pi * d₁.B ^ 2) / X +
            (1 / 2) * C_Λ * ((k₀ : ℝ) + 10) ^ 3 * (Real.pi / c * d₂.B ^ 2) / X) :=
          mul_le_mul (inv_le_one_of_one_le₀ h2pi_ge1) hamgm (norm_nonneg _) zero_le_one
      _ ≤ (C_Λ * ((k₀ : ℝ) + 10) ^ 3 * (Real.pi * d₁.B ^ 2 + Real.pi / c * d₂.B ^ 2)) / X := by
          rw [one_mul, ← add_div]
          refine div_le_div_of_nonneg_right ?_ hX_pos.le
          have hnn1 : 0 ≤ C_Λ * (Real.pi * d₁.B ^ 2) := by positivity
          have hnn2 : 0 ≤ C_Λ * ((k₀ : ℝ) + 10) ^ 3 * (Real.pi / c * d₂.B ^ 2) := by positivity
          have h1 : C_Λ * ((k₀ : ℝ) + 10) ^ 2 * (Real.pi * d₁.B ^ 2) ≤
              C_Λ * ((k₀ : ℝ) + 10) ^ 3 * (Real.pi * d₁.B ^ 2) := by nlinarith
          linarith
      _ ≤ C_cent * (1 + Real.log X) ^ 3 / X := by
          refine div_le_div_of_nonneg_right ?_ hX_pos.le
          have : C_cent * (1 + Real.log X) ^ 3 =
              C_Λ * (40 ^ 3 * (1 + Real.log X) ^ 3) * (Real.pi * d₁.B ^ 2 + Real.pi / c * d₂.B ^ 2) := by
            simp only [C_cent]; ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_cube_le hCΛ_pos.le) (by positivity)
  -- Helper: split `T_tail f₁ X ⟨α, t⟩ = ∫_{X}^{R} + T_tail f₁ R ⟨α, t⟩` for `0 < X ≤ R`, `α > 0`
  have hT_split : ∀ (R α t : ℝ), X ≤ R → 0 < α →
      T_tail f₁ X ⟨α, t⟩ =
        (∫ u in Ioo X R, f₁ u * (u : ℂ) ^ (-(⟨α, t⟩ : ℂ) - 1)) + T_tail f₁ R ⟨α, t⟩ := by
    intro R α t hXR hα
    unfold T_tail
    have hunion : Ioi X = Ioc X R ∪ Ioi R := (Ioc_union_Ioi_eq_Ioi hXR).symm
    have hintX := (differentiableAt_integral_cpow_Ioi d₁.hB_pos.le hX_pos d₁.hmeas
      (fun u _ => d₁.hbd u) (show 0 < (⟨α, t⟩ : ℂ).re from hα)).1
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hintX.mono_set (by rw [hunion]; exact Set.subset_union_left))
      (hintX.mono_set (by rw [hunion]; exact Set.subset_union_right)),
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  -- Bound 2: Outer vertical & horizontal segments for each `k ∈ Finset.Ioc k₀ K`
  have houter_k : ∀ k ∈ Finset.Ioc k₀ K,
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k,
          T_tail f₁ X ⟨σ k, t⟩ * star (T_tail f₂ X (1 - star ⟨σ k, t⟩)) * Λ_logDeriv χ ⟨σ k, t⟩) +
       ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1),
          T_tail f₁ X ⟨σ k, t⟩ * star (T_tail f₂ X (1 - star ⟨σ k, t⟩)) * Λ_logDeriv χ ⟨σ k, t⟩) +
       ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k,
          T_tail f₁ X ⟨x, (2 : ℝ) ^ (k - 1)⟩ * star (T_tail f₂ X (1 - star ⟨x, (2 : ℝ) ^ (k - 1)⟩)) *
            Λ_logDeriv χ ⟨x, (2 : ℝ) ^ (k - 1)⟩) -
       ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k,
          T_tail f₁ X ⟨x, -(2 : ℝ) ^ (k - 1)⟩ * star (T_tail f₂ X (1 - star ⟨x, -(2 : ℝ) ^ (k - 1)⟩)) *
            Λ_logDeriv χ ⟨x, -(2 : ℝ) ^ (k - 1)⟩)‖ ≤
      (2 * C_out_v + 2 * C_out_h) * C_poly * r ^ k := by
    intro k hk
    have hk_gt : k₀ < k := (Finset.mem_Ioc.mp hk).1
    have hk1 : 1 ≤ k := by omega
    have h2k_gt : X ^ 12 < (2 : ℝ) ^ k :=
      lt_of_lt_of_le hX12 (pow_le_pow_right₀ (by norm_num) hk_gt.le)
    let R : ℝ := (2 : ℝ) ^ ((k : ℝ) / 3)
    have hR_ge1 : 1 ≤ R := Real.one_le_rpow (by norm_num) (by positivity)
    have hR_pos : 0 < R := by linarith
    have hXR : X ≤ R := by
      have h1 : X ^ (3 : ℝ) ≤ X ^ (12 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2 : X ^ (12 : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
        rw [Real.rpow_natCast, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact h2k_gt.le
      have h3 : (X ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤ ((2 : ℝ) ^ (k : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (h1.trans h2) (by norm_num)
      rw [← Real.rpow_mul hX_pos.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h3
      simpa [R, div_eq_mul_inv] using h3
    have hpow_le : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
    have h2km1_eq : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k : ℝ) / 2 := by
      have : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      rw [Real.rpow_natCast]; linarith
    -- Outer vertical bound (works for BOTH `[2^{k-1}, 2^k]` and `[-2^k, -2^{k-1}]`!)
    have hvert_seg : ∀ (a b : ℝ), a ≤ b → (∀ t ∈ Ioc a b, (2 : ℝ) ^ (k - 1) ≤ |t| ∧ |t| ≤ (2 : ℝ) ^ k) →
        b - a = (2 : ℝ) ^ (k - 1) →
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in a..b,
          T_tail f₁ X ⟨σ k, t⟩ * star (T_tail f₂ X (1 - star ⟨σ k, t⟩)) * Λ_logDeriv χ ⟨σ k, t⟩‖ ≤
          C_out_v * ((k : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(k : ℝ) / 6) := by
      intro a b hab hrange hlen
      rw [intervalIntegral.integral_of_le hab, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have h1s : ∀ t : ℝ, (1 : ℂ) - star (⟨σ k, t⟩ : ℂ) = ⟨η k, t⟩ := fun t => by
        apply Complex.ext <;> simp [σ, η]
      simp_rw [h1s]
      have hpR := plancherel_T_tail_le (σ k) hR_pos (by linarith [hσ_ge k]) d₁.hmeas (fun u _ => d₁.hbd u)
      have hp1X := plancherel_T_tail_le (σ k) hX_pos (by linarith [hσ_ge k]) d₁.hmeas (fun u _ => d₁.hbd u)
      have hp2 := plancherel_T_tail_le (η k) hX_pos (hη_pos k) d₂.hmeas (fun u _ => d₂.hbd u)
      -- Bound `∫ t in Ioc a b, ‖T_tail f₁ X ⟨σ k, t⟩‖ ^ 2` by splitting at `R = 2^(k/3)`
      have hL2_f1 : ∫ t in Ioc a b, ‖T_tail f₁ X ⟨σ k, t⟩‖ ^ 2 ≤
          (16 * d₁.C_ibp ^ 2 + 4 * Real.pi * d₁.B ^ 2) * (2 : ℝ) ^ (-(k : ℝ) / 3) := by
        have hdom_split : ∀ t ∈ Ioc a b,
            ‖T_tail f₁ X ⟨σ k, t⟩‖ ^ 2 ≤
              32 * d₁.C_ibp ^ 2 * (2 : ℝ) ^ (-(4 * (k : ℝ) / 3)) + 2 * ‖T_tail f₁ R ⟨σ k, t⟩‖ ^ 2 := by
          intro t ht
          have htr := hrange t ht
          have ht_ne : t ≠ 0 := fun h0 => by rw [h0, abs_zero] at htr; linarith
          rw [hT_split R (σ k) t hXR (by linarith [hσ_ge k])]
          have hibp := d₁.hibp X R (σ k) t hX_pos hXR (by linarith [hσ_ge k]) ht_ne
          have hXpow : X ^ (-σ k) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hσ_ge k])
          have hibp2 : ‖∫ u in Ioo X R, f₁ u * (u : ℂ) ^ (-(⟨σ k, t⟩ : ℂ) - 1)‖ ≤
              4 * d₁.C_ibp * (2 : ℝ) ^ (-(2 * (k : ℝ) / 3)) := by
            calc _ ≤ d₁.C_ibp * (1 + R) * X ^ (-σ k) / |t| := hibp
              _ ≤ d₁.C_ibp * (2 * R) * 1 / ((2 : ℝ) ^ (k - 1)) := by
                  refine div_le_div₀ (by positivity) ?_ hpow_pos htr.1
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) d₁.hC_ibp_pos.le)
                    hXpow (Real.rpow_nonneg hX_pos.le _) (by positivity)
              _ = 4 * d₁.C_ibp * (R / (2 : ℝ) ^ (k : ℝ)) := by rw [h2km1_eq]; ring
              _ = 4 * d₁.C_ibp * (2 : ℝ) ^ (-(2 * (k : ℝ) / 3)) := by
                  simp only [R]; rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
                    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
          have hsq_ibp : ‖∫ u in Ioo X R, f₁ u * (u : ℂ) ^ (-(⟨σ k, t⟩ : ℂ) - 1)‖ ^ 2 ≤
              16 * d₁.C_ibp ^ 2 * (2 : ℝ) ^ (-(4 * (k : ℝ) / 3)) := by
            calc _ ≤ (4 * d₁.C_ibp * (2 : ℝ) ^ (-(2 * (k : ℝ) / 3))) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hibp2 2
              _ = 16 * d₁.C_ibp ^ 2 * ((2 : ℝ) ^ (-(2 * (k : ℝ) / 3)) * (2 : ℝ) ^ (-(2 * (k : ℝ) / 3))) := by ring
              _ = 16 * d₁.C_ibp ^ 2 * (2 : ℝ) ^ (-(4 * (k : ℝ) / 3)) := by
                  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
          have htri_sq : ‖(∫ u in Ioo X R, f₁ u * (u : ℂ) ^ (-(⟨σ k, t⟩ : ℂ) - 1)) + T_tail f₁ R ⟨σ k, t⟩‖ ^ 2 ≤
              2 * ‖∫ u in Ioo X R, f₁ u * (u : ℂ) ^ (-(⟨σ k, t⟩ : ℂ) - 1)‖ ^ 2 +
              2 * ‖T_tail f₁ R ⟨σ k, t⟩‖ ^ 2 := by
            have h1 := norm_add_le (∫ u in Ioo X R, f₁ u * (u : ℂ) ^ (-(⟨σ k, t⟩ : ℂ) - 1)) (T_tail f₁ R ⟨σ k, t⟩)
            have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            nlinarith [sq_nonneg (‖∫ u in Ioo X R, f₁ u * (u : ℂ) ^ (-(⟨σ k, t⟩ : ℂ) - 1)‖ - ‖T_tail f₁ R ⟨σ k, t⟩‖)]
          linarith
        have hconst_int : IntegrableOn (fun _ : ℝ =>
            32 * d₁.C_ibp ^ 2 * (2 : ℝ) ^ (-(4 * (k : ℝ) / 3))) (Ioc a b) :=
          integrableOn_const (hs := (measure_Ioc_lt_top (μ := volume)).ne)
        have hdom_int : IntegrableOn (fun t : ℝ =>
            32 * d₁.C_ibp ^ 2 * (2 : ℝ) ^ (-(4 * (k : ℝ) / 3)) + 2 * ‖T_tail f₁ R ⟨σ k, t⟩‖ ^ 2) (Ioc a b) :=
          hconst_int.add (hpR.1.const_mul 2).integrableOn
        have hmono := setIntegral_mono_on hp1X.1.integrableOn hdom_int measurableSet_Ioc hdom_split
        rw [integral_add hconst_int (hpR.1.const_mul 2).integrableOn,
          setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab), hlen, integral_const_mul] at hmono
        have hpart1 : (2 : ℝ) ^ (k - 1) * (32 * d₁.C_ibp ^ 2 * (2 : ℝ) ^ (-(4 * (k : ℝ) / 3))) =
            16 * d₁.C_ibp ^ 2 * (2 : ℝ) ^ (-(k : ℝ) / 3) := by
          rw [h2km1_eq]
          calc (2 : ℝ) ^ (k : ℝ) / 2 * (32 * d₁.C_ibp ^ 2 * (2 : ℝ) ^ (-(4 * (k : ℝ) / 3)))
              = 16 * d₁.C_ibp ^ 2 * ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-(4 * (k : ℝ) / 3))) := by ring
            _ = 16 * d₁.C_ibp ^ 2 * (2 : ℝ) ^ (-(k : ℝ) / 3) := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
        have hpart2 : 2 * ∫ t in Ioc a b, ‖T_tail f₁ R ⟨σ k, t⟩‖ ^ 2 ≤
            4 * Real.pi * d₁.B ^ 2 * (2 : ℝ) ^ (-(k : ℝ) / 3) := by
          have hset := (setIntegral_le_integral (s := Ioc a b) hpR.1 (Eventually.of_forall fun _ => sq_nonneg _)).trans hpR.2
          have hpi : Real.pi / σ k ≤ 2 * Real.pi := by
            rw [div_le_iff₀ (by linarith [hσ_ge k])]; nlinarith [Real.pi_pos, hσ_ge k]
          have hRpow : R ^ (-2 * σ k) ≤ (2 : ℝ) ^ (-(k : ℝ) / 3) := by
            simp only [R]
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have := hσ_ge k
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            nlinarith
          calc 2 * ∫ t in Ioc a b, ‖T_tail f₁ R ⟨σ k, t⟩‖ ^ 2
              ≤ 2 * ((Real.pi / σ k) * d₁.B ^ 2 * R ^ (-2 * σ k)) := by linarith
            _ ≤ 2 * ((2 * Real.pi) * d₁.B ^ 2 * (2 : ℝ) ^ (-(k : ℝ) / 3)) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hpi (sq_nonneg _))
                  hRpow (Real.rpow_nonneg hR_pos.le _) (by positivity)) (by norm_num)
            _ = 4 * Real.pi * d₁.B ^ 2 * (2 : ℝ) ^ (-(k : ℝ) / 3) := by ring
        linarith
      -- Bound `∫ t in Ioc a b, ‖star (T_tail f₂ X ⟨η k, t⟩)‖ ^ 2 ≤ (π / c) * B₂^2 * (k + 10)`
      have hL2_f2 : ∫ t in Ioc a b, ‖star (T_tail f₂ X ⟨η k, t⟩)‖ ^ 2 ≤
          (Real.pi / c * d₂.B ^ 2) * ((k : ℝ) + 10) := by
        simp only [norm_star]
        have hset := (setIntegral_le_integral (s := Ioc a b) hp2.1 (Eventually.of_forall fun _ => sq_nonneg _)).trans hp2.2
        have hXpow : X ^ (-2 * η k) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hη_pos k])
        calc _ ≤ (Real.pi / η k) * d₂.B ^ 2 * 1 :=
              hset.trans (mul_le_mul_of_nonneg_left hXpow (by positivity))
          _ = (Real.pi / c * d₂.B ^ 2) * ((k : ℝ) + 10) := by simp only [η, div_div_eq_mul_div]; ring
      -- Bound `‖T_tail f₁ X ⟨σ k, t⟩ * Λ_logDeriv χ ⟨σ k, t⟩‖²` via `hΛ_bd_v`
      have hF1_int : IntegrableOn (fun t : ℝ => ‖T_tail f₁ X ⟨σ k, t⟩ * Λ_logDeriv χ ⟨σ k, t⟩‖ ^ 2) (Ioc a b) := by
        have hdom := (hp1X.1.const_mul ((C_Λ * ((k : ℝ) + 10) ^ 2) ^ 2)).integrableOn (s := Ioc a b)
        refine hdom.mono' ?_ ?_
        · have hcont : ContinuousOn (fun t : ℝ => ‖T_tail f₁ X ⟨σ k, t⟩ * Λ_logDeriv χ ⟨σ k, t⟩‖ ^ 2) (Ioc a b) := by
            intro t ht
            have hTd := (differentiableAt_integral_cpow_Ioi d₁.hB_pos.le hX_pos d₁.hmeas (fun u _ => d₁.hbd u)
              (show 0 < (⟨σ k, t⟩ : ℂ).re by linarith [hσ_ge k])).2
            have hlog := log_two_add_abs_le_dyadic (hrange t ht).2
            have hlog_pos : 0 < Real.log (2 + |t|) := Real.log_pos (by linarith [abs_nonneg t])
            have hre : 1 - c / Real.log (2 + |t|) ≤ σ k := by
              simp only [σ]; linarith [div_le_div_of_nonneg_left hc_pos.le hlog_pos hlog]
            have hst := hstrip ⟨σ k, t⟩ hre (by linarith [hσ_lt k])
            have hne1 : (⟨σ k, t⟩ : ℂ) ≠ 1 := fun h => by
              have := congrArg Complex.re h; simp at this; linarith [hσ_lt k]
            have hΛ_cont : ContinuousAt (fun u : ℝ => Λ_logDeriv χ ⟨σ k, u⟩) t := by
              have heq : (fun u : ℝ => Λ_logDeriv χ ⟨σ k, u⟩) =ᶠ[𝓝 t]
                  fun u => Λ_logDeriv_reg χ ⟨σ k, u⟩ - if χ = 1 then (⟨σ k, u⟩ - (1 : ℂ))⁻¹ else 0 := by
                have hopen : IsOpen {z : ℂ | F_char χ z ≠ 0} :=
                  isOpen_ne.preimage (differentiable_F_char χ).continuous
                filter_upwards [(continuous_mk_im (σ k)).continuousAt.preimage_mem_nhds
                  (hopen.mem_nhds hst.1)] with u hu
                have hune1 : (⟨σ k, u⟩ : ℂ) ≠ 1 := fun h => by
                  have := congrArg Complex.re h; simp at this; linarith [hσ_lt k]
                have hLu : DirichletCharacter.LFunction χ ⟨σ k, u⟩ ≠ 0 := fun h0 => hu (by
                  rw [F_char_eq_of_ne_one χ hune1, h0, mul_zero])
                have hreg := Λ_logDeriv_reg_eq χ (by linarith [hσ_ge k]) (Or.inl hune1) hLu
                linear_combination -hreg
              refine ContinuousAt.congr ?_ heq.symm
              refine (hst.2.1.continuousAt.comp (continuous_mk_im (σ k)).continuousAt).sub ?_
              split_ifs
              · exact ((continuous_mk_im (σ k)).continuousAt.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hne1)
              · exact continuousAt_const
            exact (((hTd.continuousAt.comp (continuous_mk_im (σ k)).continuousAt).mul hΛ_cont).norm.pow 2).continuousWithinAt
          exact hcont.aestronglyMeasurable measurableSet_Ioc
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
            (hΛ_bd_v k t (hrange t ht).2) 2) (sq_nonneg _)
      have hF1_bd : ∫ t in Ioc a b, ‖T_tail f₁ X ⟨σ k, t⟩ * Λ_logDeriv χ ⟨σ k, t⟩‖ ^ 2 ≤
          (C_Λ * ((k : ℝ) + 10) ^ 2) ^ 2 *
            ((16 * d₁.C_ibp ^ 2 + 4 * Real.pi * d₁.B ^ 2) * (2 : ℝ) ^ (-(k : ℝ) / 3)) := by
        have h1 : ∫ t in Ioc a b, ‖T_tail f₁ X ⟨σ k, t⟩ * Λ_logDeriv χ ⟨σ k, t⟩‖ ^ 2 ≤
            ∫ t in Ioc a b, (C_Λ * ((k : ℝ) + 10) ^ 2) ^ 2 * ‖T_tail f₁ X ⟨σ k, t⟩‖ ^ 2 := by
          refine setIntegral_mono_on hF1_int (hp1X.1.const_mul _).integrableOn measurableSet_Ioc fun t ht => ?_
          rw [norm_mul, mul_pow, mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
            (hΛ_bd_v k t (hrange t ht).2) 2) (sq_nonneg _)
        rw [integral_const_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hL2_f1 (sq_nonneg _))
      have hG2_int : IntegrableOn (fun t : ℝ => ‖star (T_tail f₂ X ⟨η k, t⟩)‖ ^ 2) (Ioc a b) := by
        simpa only [norm_star] using hp2.1.integrableOn
      let lam : ℝ := (C_Λ * ((k : ℝ) + 10) ^ 2)⁻¹ * (2 : ℝ) ^ ((k : ℝ) / 6)
      have hlam : 0 < lam := by positivity
      have hamgm := norm_integral_mul_le_amgm hlam hF1_int hG2_int hF1_bd hL2_f2
      have hrearr : (fun t : ℝ => T_tail f₁ X ⟨σ k, t⟩ * star (T_tail f₂ X ⟨η k, t⟩) * Λ_logDeriv χ ⟨σ k, t⟩) =
          fun t => (T_tail f₁ X ⟨σ k, t⟩ * Λ_logDeriv χ ⟨σ k, t⟩) * star (T_tail f₂ X ⟨η k, t⟩) := by
        ext t; ring
      rw [hrearr]
      have hne : C_Λ * ((k : ℝ) + 10) ^ 2 ≠ 0 := by positivity
      have h2k_ne : (2 : ℝ) ^ ((k : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hp1_eq : (2 : ℝ) ^ ((k : ℝ) / 6) * (2 : ℝ) ^ (-(k : ℝ) / 3) = (2 : ℝ) ^ (-(k : ℝ) / 6) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      have hp2_eq : ((2 : ℝ) ^ ((k : ℝ) / 6))⁻¹ = (2 : ℝ) ^ (-(k : ℝ) / 6) := by
        rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
      have ht1 : (lam / 2) * ((C_Λ * ((k : ℝ) + 10) ^ 2) ^ 2 *
            ((16 * d₁.C_ibp ^ 2 + 4 * Real.pi * d₁.B ^ 2) * (2 : ℝ) ^ (-(k : ℝ) / 3))) =
          (1 / 2) * C_Λ * ((k : ℝ) + 10) ^ 2 * (16 * d₁.C_ibp ^ 2 + 4 * Real.pi * d₁.B ^ 2) *
            (2 : ℝ) ^ (-(k : ℝ) / 6) := by
        simp only [lam]
        calc ((C_Λ * ((k : ℝ) + 10) ^ 2)⁻¹ * (2 : ℝ) ^ ((k : ℝ) / 6) / 2) *
                ((C_Λ * ((k : ℝ) + 10) ^ 2) ^ 2 * ((16 * d₁.C_ibp ^ 2 + 4 * Real.pi * d₁.B ^ 2) *
                  (2 : ℝ) ^ (-(k : ℝ) / 3)))
            = (1 / 2) * ((C_Λ * ((k : ℝ) + 10) ^ 2)⁻¹ * (C_Λ * ((k : ℝ) + 10) ^ 2) ^ 2) *
                (16 * d₁.C_ibp ^ 2 + 4 * Real.pi * d₁.B ^ 2) *
                ((2 : ℝ) ^ ((k : ℝ) / 6) * (2 : ℝ) ^ (-(k : ℝ) / 3)) := by ring
          _ = _ := by rw [hp1_eq]; field_simp [hne]
      have ht2 : (1 / (2 * lam)) * ((Real.pi / c * d₂.B ^ 2) * ((k : ℝ) + 10)) =
          (1 / 2) * C_Λ * ((k : ℝ) + 10) ^ 3 * (Real.pi / c * d₂.B ^ 2) * (2 : ℝ) ^ (-(k : ℝ) / 6) := by
        simp only [lam]
        calc (1 / (2 * ((C_Λ * ((k : ℝ) + 10) ^ 2)⁻¹ * (2 : ℝ) ^ ((k : ℝ) / 6)))) *
                ((Real.pi / c * d₂.B ^ 2) * ((k : ℝ) + 10))
            = (1 / 2) * (C_Λ * ((k : ℝ) + 10) ^ 2) * ((Real.pi / c * d₂.B ^ 2) * ((k : ℝ) + 10)) *
                ((2 : ℝ) ^ ((k : ℝ) / 6))⁻¹ := by field_simp [hne, h2k_ne]
          _ = _ := by rw [hp2_eq]; ring
      rw [ht1, ht2] at hamgm
      have hk_sq_le : ((k : ℝ) + 10) ^ 2 ≤ ((k : ℝ) + 10) ^ 3 := by
        have hk1R : (1 : ℝ) ≤ (k : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith only [hk1R]
      calc (2 * Real.pi)⁻¹ * ‖∫ t in Ioc a b, _‖
          ≤ 1 * ((1 / 2) * C_Λ * ((k : ℝ) + 10) ^ 2 * (16 * d₁.C_ibp ^ 2 + 4 * Real.pi * d₁.B ^ 2) *
              (2 : ℝ) ^ (-(k : ℝ) / 6) +
            (1 / 2) * C_Λ * ((k : ℝ) + 10) ^ 3 * (Real.pi / c * d₂.B ^ 2) * (2 : ℝ) ^ (-(k : ℝ) / 6)) :=
            mul_le_mul (inv_le_one_of_one_le₀ h2pi_ge1) hamgm (norm_nonneg _) zero_le_one
        _ ≤ C_out_v * ((k : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(k : ℝ) / 6) := by
            rw [one_mul]
            have hnn1 : 0 ≤ C_Λ * (16 * d₁.C_ibp ^ 2 + 4 * Real.pi * d₁.B ^ 2) * (2 : ℝ) ^ (-(k : ℝ) / 6) := by positivity
            have hnn2 : 0 ≤ C_Λ * ((k : ℝ) + 10) ^ 3 * (Real.pi / c * d₂.B ^ 2) * (2 : ℝ) ^ (-(k : ℝ) / 6) := by positivity
            have hA : (1 / 2) * C_Λ * ((k : ℝ) + 10) ^ 2 * (16 * d₁.C_ibp ^ 2 + 4 * Real.pi * d₁.B ^ 2) *
                (2 : ℝ) ^ (-(k : ℝ) / 6) ≤
                C_Λ * ((k : ℝ) + 10) ^ 3 * (16 * d₁.C_ibp ^ 2 + 4 * Real.pi * d₁.B ^ 2) *
                (2 : ℝ) ^ (-(k : ℝ) / 6) := by nlinarith only [hk_sq_le, hnn1]
            simp only [C_out_v]; linarith only [hA, hnn2]
    -- Outer horizontal step bound at `y = ±2^(k - 1)`
    have hhoriz_seg : ∀ y : ℝ, |y| = (2 : ℝ) ^ (k - 1) →
        ‖((2 * Real.pi : ℂ) * I)⁻¹ * ∫ x in σ (k - 1)..σ k,
          T_tail f₁ X ⟨x, y⟩ * star (T_tail f₂ X (1 - star ⟨x, y⟩)) * Λ_logDeriv χ ⟨x, y⟩‖ ≤
          C_out_h * ((k : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(k : ℝ) / 6) := by
      intro y hy
      have hσ_le : σ (k - 1) ≤ σ k := by
        have := hσ_mono (k - 1); rwa [Nat.sub_add_cancel hk1] at this
      have hstep_len : |σ k - σ (k - 1)| = c / ((((k - 1 : ℕ) : ℝ) + 10) * ((k : ℝ) + 10)) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hσ_le)]
        simp only [σ]
        have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
        rw [hkm1]; field_simp [show (k : ℝ) - 1 + 10 ≠ 0 by linarith [Nat.cast_nonneg (α := ℝ) k],
          show (k : ℝ) + 10 ≠ 0 by positivity]; ring
      have hstep_prod : |σ k - σ (k - 1)| * (C_Λ * ((k : ℝ) + 10) ^ 2) ≤ 2 * c * C_Λ := by
        rw [hstep_len]
        have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
        have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 + 10 := by linarith only [hk1R]
        rw [hkm1]
        have hrat : ((k : ℝ) + 10) ≤ 2 * ((k : ℝ) - 1 + 10) := by linarith only [hk1R]
        calc c / (((k : ℝ) - 1 + 10) * ((k : ℝ) + 10)) * (C_Λ * ((k : ℝ) + 10) ^ 2)
            = c * C_Λ * (((k : ℝ) + 10) / ((k : ℝ) - 1 + 10)) := by
              field_simp [hkm1_pos.ne', show (k : ℝ) + 10 ≠ 0 by positivity]
          _ ≤ c * C_Λ * 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact (div_le_iff₀ hkm1_pos).mpr (by linarith only [hrat])
          _ = 2 * c * C_Λ := by ring
      have hpt : ∀ x ∈ Set.uIoc (σ (k - 1)) (σ k),
          ‖T_tail f₁ X ⟨x, y⟩ * star (T_tail f₂ X (1 - star ⟨x, y⟩)) * Λ_logDeriv χ ⟨x, y⟩‖ ≤
            (4 * d₁.C_ibp + 2 * d₁.B) * (2 : ℝ) ^ (-(k : ℝ) / 6) *
              ((d₂.B / c) * ((k : ℝ) + 10)) * (C_Λ * ((k : ℝ) + 10) ^ 2) := by
        intro x hx
        rw [Set.uIoc_of_le hσ_le] at hx
        have hx_ge : 3 / 4 ≤ x := (hσ_ge (k - 1)).trans hx.1.le
        have h1s : (1 : ℂ) - star (⟨x, y⟩ : ℂ) = ⟨1 - x, y⟩ := by apply Complex.ext <;> simp
        have h1mx_ge : η k ≤ 1 - x := by simp only [σ, η] at hx ⊢; linarith only [hx.2]
        have hy_ne : y ≠ 0 := fun h0 => by rw [h0, abs_zero] at hy; linarith only [hy, hpow_pos]
        have hT1 : ‖T_tail f₁ X ⟨x, y⟩‖ ≤ (4 * d₁.C_ibp + 2 * d₁.B) * (2 : ℝ) ^ (-(k : ℝ) / 6) := by
          rw [hT_split R x y hXR (by linarith)]
          have h1 := d₁.hibp X R x y hX_pos hXR (by linarith) hy_ne
          have h2 := norm_T_tail_le d₁ hR_pos (s := ⟨x, y⟩) (by linarith)
          have hXpow : X ^ (-x) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
          have hpart1 : ‖∫ u in Ioo X R, f₁ u * (u : ℂ) ^ (-(⟨x, y⟩ : ℂ) - 1)‖ ≤
              4 * d₁.C_ibp * (2 : ℝ) ^ (-(k : ℝ) / 6) := by
            calc _ ≤ d₁.C_ibp * (1 + R) * X ^ (-x) / |y| := h1
              _ ≤ d₁.C_ibp * (2 * R) * 1 / ((2 : ℝ) ^ (k - 1)) := by
                  rw [hy]
                  refine div_le_div_of_nonneg_right ?_ hpow_pos.le
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) d₁.hC_ibp_pos.le)
                    hXpow (Real.rpow_nonneg hX_pos.le _) (by positivity)
              _ = 4 * d₁.C_ibp * (R / (2 : ℝ) ^ (k : ℝ)) := by rw [h2km1_eq]; ring
              _ = 4 * d₁.C_ibp * (2 : ℝ) ^ (-(2 * (k : ℝ) / 3)) := by
                  simp only [R]; rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
                    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
              _ ≤ 4 * d₁.C_ibp * (2 : ℝ) ^ (-(k : ℝ) / 6) := by
                  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
                  have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
          have hpart2 : ‖T_tail f₁ R ⟨x, y⟩‖ ≤ 2 * d₁.B * (2 : ℝ) ^ (-(k : ℝ) / 6) := by
            have hRpow : R ^ (-x) ≤ (2 : ℝ) ^ (-(k : ℝ) / 6) := by
              simp only [R]; rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              nlinarith only [hk0, hx_ge]
            calc ‖T_tail f₁ R ⟨x, y⟩‖ ≤ d₁.B * R ^ (-x) / x := h2
              _ ≤ d₁.B * (2 : ℝ) ^ (-(k : ℝ) / 6) / (1 / 2) :=
                  div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hRpow d₁.hB_pos.le)
                    (by norm_num) (by linarith)
              _ = 2 * d₁.B * (2 : ℝ) ^ (-(k : ℝ) / 6) := by ring
          calc _ ≤ _ + _ := norm_add_le _ _
            _ ≤ 4 * d₁.C_ibp * (2 : ℝ) ^ (-(k : ℝ) / 6) + 2 * d₁.B * (2 : ℝ) ^ (-(k : ℝ) / 6) :=
                add_le_add hpart1 hpart2
            _ = (4 * d₁.C_ibp + 2 * d₁.B) * (2 : ℝ) ^ (-(k : ℝ) / 6) := by ring
        have hT2 : ‖T_tail f₂ X ⟨1 - x, y⟩‖ ≤ (d₂.B / c) * ((k : ℝ) + 10) := by
          have h := norm_T_tail_le d₂ hX_pos (s := ⟨1 - x, y⟩) (by linarith [hη_pos k])
          have hXpow : X ^ (-(1 - x)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hη_pos k])
          calc ‖T_tail f₂ X ⟨1 - x, y⟩‖ ≤ d₂.B * 1 / η k :=
                h.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hXpow d₂.hB_pos.le)
                  (hη_pos k) h1mx_ge)
            _ = (d₂.B / c) * ((k : ℝ) + 10) := by simp only [η, div_div_eq_mul_div]; ring
        have hΛ := hΛ_bd_h k x y hk1 hx.1.le hx.2 hy
        rw [norm_mul, norm_mul, h1s, norm_star]
        exact mul_le_mul (mul_le_mul hT1 hT2 (norm_nonneg _) (by positivity)) hΛ (norm_nonneg _) (by positivity)
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, mul_one]
      have h2pi_ge1 : (1 : ℝ) ≤ ‖(2 * Real.pi : ℂ)‖ := by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [Real.two_le_pi]
      have hk1_cube : (k : ℝ) + 10 ≤ ((k : ℝ) + 10) ^ 3 := by
        have hk1R : (1 : ℝ) ≤ (k : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        calc (k : ℝ) + 10 = ((k : ℝ) + 10) * 1 := (mul_one _).symm
          _ ≤ ((k : ℝ) + 10) * ((k : ℝ) + 10) ^ 2 :=
              mul_le_mul_of_nonneg_left (by nlinarith only [hk1R]) (by linarith only [hk1R])
          _ = ((k : ℝ) + 10) ^ 3 := by ring
      calc ‖(2 * Real.pi : ℂ)‖⁻¹ * ‖∫ x in σ (k - 1)..σ k, _‖
          ≤ 1 * ((4 * d₁.C_ibp + 2 * d₁.B) * (2 : ℝ) ^ (-(k : ℝ) / 6) *
              ((d₂.B / c) * ((k : ℝ) + 10)) * (|σ k - σ (k - 1)| * (C_Λ * ((k : ℝ) + 10) ^ 2))) := by
            refine mul_le_mul (inv_le_one_of_one_le₀ h2pi_ge1) ?_ (norm_nonneg _) zero_le_one
            calc _ ≤ _ * |σ k - σ (k - 1)| := hint
              _ = _ := by ring
        _ ≤ (4 * d₁.C_ibp + 2 * d₁.B) * (2 : ℝ) ^ (-(k : ℝ) / 6) *
              ((d₂.B / c) * ((k : ℝ) + 10)) * (2 * c * C_Λ) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hstep_prod (by positivity)
        _ = C_out_h * ((k : ℝ) + 10) * (2 : ℝ) ^ (-(k : ℝ) / 6) := by simp only [C_out_h]; ring
        _ ≤ C_out_h * ((k : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(k : ℝ) / 6) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk1_cube (by positivity))
              (Real.rpow_nonneg (by norm_num) _)
    -- Combine the 4 outer pieces for index `k` and absorb `((k : ℝ) + 10)^3 * 2^(-k/6) ≤ C_poly * r^k`
    have hv_pos := hvert_seg ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) hpow_le
      (fun t ht => by rw [abs_of_pos (hpow_pos.trans ht.1)]; exact ⟨ht.1.le, ht.2⟩)
      (by rw [h2km1_eq, Real.rpow_natCast]; ring)
    have hv_neg := hvert_seg (-(2 : ℝ) ^ k) (-(2 : ℝ) ^ (k - 1)) (by linarith)
      (fun t ht => by rw [abs_of_neg (lt_of_le_of_lt ht.2 (by linarith))]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (by rw [h2km1_eq, Real.rpow_natCast]; ring)
    have hh_pos := hhoriz_seg ((2 : ℝ) ^ (k - 1)) (abs_of_pos hpow_pos)
    have hh_neg := hhoriz_seg (-(2 : ℝ) ^ (k - 1)) (by simp [abs_of_pos hpow_pos])
    have habsorb : ((k : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(k : ℝ) / 6) ≤ C_poly * r ^ k := by
      calc ((k : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(k : ℝ) / 6)
          ≤ (C_poly * (2 : ℝ) ^ ((1 / 12 : ℝ) * (k : ℝ))) * (2 : ℝ) ^ (-(k : ℝ) / 6) :=
            mul_le_mul_of_nonneg_right (hpoly k) (Real.rpow_nonneg (by norm_num) _)
        _ = C_poly * r ^ k := by
            simp only [r]
            rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
            congr 2; ring
    have htri : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k,
            T_tail f₁ X ⟨σ k, t⟩ * star (T_tail f₂ X (1 - star ⟨σ k, t⟩)) * Λ_logDeriv χ ⟨σ k, t⟩) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1),
            T_tail f₁ X ⟨σ k, t⟩ * star (T_tail f₂ X (1 - star ⟨σ k, t⟩)) * Λ_logDeriv χ ⟨σ k, t⟩) +
        ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k,
            T_tail f₁ X ⟨x, (2 : ℝ) ^ (k - 1)⟩ * star (T_tail f₂ X (1 - star ⟨x, (2 : ℝ) ^ (k - 1)⟩)) *
              Λ_logDeriv χ ⟨x, (2 : ℝ) ^ (k - 1)⟩) -
        ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k,
            T_tail f₁ X ⟨x, -(2 : ℝ) ^ (k - 1)⟩ * star (T_tail f₂ X (1 - star ⟨x, -(2 : ℝ) ^ (k - 1)⟩)) *
              Λ_logDeriv χ ⟨x, -(2 : ℝ) ^ (k - 1)⟩)‖ ≤
        (2 * C_out_v + 2 * C_out_h) * (((k : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(k : ℝ) / 6)) := by
      have h1 := norm_sub_le
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k,
            T_tail f₁ X ⟨σ k, t⟩ * star (T_tail f₂ X (1 - star ⟨σ k, t⟩)) * Λ_logDeriv χ ⟨σ k, t⟩) +
         ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1),
            T_tail f₁ X ⟨σ k, t⟩ * star (T_tail f₂ X (1 - star ⟨σ k, t⟩)) * Λ_logDeriv χ ⟨σ k, t⟩) +
         ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k,
            T_tail f₁ X ⟨x, (2 : ℝ) ^ (k - 1)⟩ * star (T_tail f₂ X (1 - star ⟨x, (2 : ℝ) ^ (k - 1)⟩)) *
              Λ_logDeriv χ ⟨x, (2 : ℝ) ^ (k - 1)⟩))
        (((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k,
            T_tail f₁ X ⟨x, -(2 : ℝ) ^ (k - 1)⟩ * star (T_tail f₂ X (1 - star ⟨x, -(2 : ℝ) ^ (k - 1)⟩)) *
              Λ_logDeriv χ ⟨x, -(2 : ℝ) ^ (k - 1)⟩))
      have h2 := norm_add_le
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k,
            T_tail f₁ X ⟨σ k, t⟩ * star (T_tail f₂ X (1 - star ⟨σ k, t⟩)) * Λ_logDeriv χ ⟨σ k, t⟩) +
         ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1),
            T_tail f₁ X ⟨σ k, t⟩ * star (T_tail f₂ X (1 - star ⟨σ k, t⟩)) * Λ_logDeriv χ ⟨σ k, t⟩))
        (((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k,
            T_tail f₁ X ⟨x, (2 : ℝ) ^ (k - 1)⟩ * star (T_tail f₂ X (1 - star ⟨x, (2 : ℝ) ^ (k - 1)⟩)) *
              Λ_logDeriv χ ⟨x, (2 : ℝ) ^ (k - 1)⟩))
      have h3 := norm_add_le
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k,
            T_tail f₁ X ⟨σ k, t⟩ * star (T_tail f₂ X (1 - star ⟨σ k, t⟩)) * Λ_logDeriv χ ⟨σ k, t⟩))
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1),
            T_tail f₁ X ⟨σ k, t⟩ * star (T_tail f₂ X (1 - star ⟨σ k, t⟩)) * Λ_logDeriv χ ⟨σ k, t⟩))
      linarith
    exact htri.trans (by
      calc (2 * C_out_v + 2 * C_out_h) * (((k : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(k : ℝ) / 6))
          ≤ (2 * C_out_v + 2 * C_out_h) * (C_poly * r ^ k) :=
            mul_le_mul_of_nonneg_left habsorb (by positivity)
        _ = (2 * C_out_v + 2 * C_out_h) * C_poly * r ^ k := by ring)
  -- Sum over `k ∈ Finset.Ioc k₀ K` and combine with `hcent_bd`
  have hrk0 : r ^ (k₀ + 1) ≤ 1 / X := by
    have h1 : r ^ (k₀ + 1) ≤ r ^ k₀ := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr0 _) hr1.le
    have h2 : r ^ k₀ = ((2 : ℝ) ^ k₀) ^ (-(1 / 12 : ℝ)) := by
      simp only [r]
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast 2 k₀, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have h3 : ((2 : ℝ) ^ k₀) ^ (-(1 / 12 : ℝ)) ≤ (X ^ 12) ^ (-(1 / 12 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hX12.le (by norm_num)
    have h4 : (X ^ 12) ^ (-(1 / 12 : ℝ)) = 1 / X := by
      rw [show (X ^ 12 : ℝ) = X ^ ((12 : ℕ) : ℝ) from (Real.rpow_natCast X 12).symm,
        ← Real.rpow_mul hX_pos.le]
      norm_num; rw [Real.rpow_neg_one]
    exact h1.trans (h2.le.trans (h3.trans h4.le))
  have hout_sum : ‖∑ k ∈ Finset.Ioc k₀ K, (
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k,
          T_tail f₁ X ⟨σ k, t⟩ * star (T_tail f₂ X (1 - star ⟨σ k, t⟩)) * Λ_logDeriv χ ⟨σ k, t⟩) +
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1),
          T_tail f₁ X ⟨σ k, t⟩ * star (T_tail f₂ X (1 - star ⟨σ k, t⟩)) * Λ_logDeriv χ ⟨σ k, t⟩) +
      ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k,
          T_tail f₁ X ⟨x, (2 : ℝ) ^ (k - 1)⟩ * star (T_tail f₂ X (1 - star ⟨x, (2 : ℝ) ^ (k - 1)⟩)) *
            Λ_logDeriv χ ⟨x, (2 : ℝ) ^ (k - 1)⟩) -
      ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k,
          T_tail f₁ X ⟨x, -(2 : ℝ) ^ (k - 1)⟩ * star (T_tail f₂ X (1 - star ⟨x, -(2 : ℝ) ^ (k - 1)⟩)) *
            Λ_logDeriv χ ⟨x, -(2 : ℝ) ^ (k - 1)⟩))‖ ≤
      ((2 * C_out_v + 2 * C_out_h) * C_poly / (1 - r)) * (1 + Real.log X) ^ 3 / X := by
    calc _ ≤ ∑ k ∈ Finset.Ioc k₀ K, ((2 * C_out_v + 2 * C_out_h) * C_poly * r ^ k) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum houter_k)
      _ = ((2 * C_out_v + 2 * C_out_h) * C_poly) * ∑ k ∈ Finset.Ioc k₀ K, r ^ k := by
          rw [← Finset.mul_sum]
      _ ≤ ((2 * C_out_v + 2 * C_out_h) * C_poly) * (r ^ (k₀ + 1) / (1 - r)) :=
          mul_le_mul_of_nonneg_left (sum_Ioc_geom_le hr0 hr1 k₀ K) (by positivity)
      _ = ((2 * C_out_v + 2 * C_out_h) * C_poly / (1 - r)) * r ^ (k₀ + 1) := by ring
      _ ≤ ((2 * C_out_v + 2 * C_out_h) * C_poly / (1 - r)) * (1 / X) :=
          mul_le_mul_of_nonneg_left hrk0 (div_nonneg (by positivity) (by linarith))
      _ ≤ ((2 * C_out_v + 2 * C_out_h) * C_poly / (1 - r)) * ((1 + Real.log X) ^ 3 / X) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1log_ge1 hX_pos.le)
            (div_nonneg (by positivity) (by linarith))
      _ = ((2 * C_out_v + 2 * C_out_h) * C_poly / (1 - r)) * (1 + Real.log X) ^ 3 / X := by ring
  dsimp only [staircaseInt]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ C_cent * (1 + Real.log X) ^ 3 / X +
        ((2 * C_out_v + 2 * C_out_h) * C_poly / (1 - r)) * (1 + Real.log X) ^ 3 / X :=
        add_le_add hcent_bd hout_sum
    _ = C * (1 + Real.log X) ^ 3 / X := by simp only [C]; ring

/-- **Zero-free contour bypass (pair case)**: for any primitive character `χ` (`q = 1, χ = 1` or
`χ.IsPrimitive, χ ≠ 1`) and any two carry components `d₁, d₂`, the exact Mellin energy pairing
decays as `O((1 + Real.log X) ^ 3 / X)` for all `X ≥ 2`. -/
theorem contour_bypass_pair {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : (q = 1 ∧ χ = 1) ∨ (χ.IsPrimitive ∧ χ ≠ 1))
    {f₁ f₂ : ℝ → ℂ} (d₁ : CarryFactorData χ f₁) (d₂ : CarryFactorData χ f₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      ‖(if χ = 1 then
          (1 / 2 : ℂ) * (H_mellin (Set.indicator (Ioo 0 X) f₁) 0 * star (H_mellin (Set.indicator (Ioo 0 X) f₂) 1) +
                         H_mellin (Set.indicator (Ioo 0 X) f₁) 1 * star (H_mellin (Set.indicator (Ioo 0 X) f₂) 0))
        else 0) +
       (1 / 2 : ℂ) * (I_mellin χ (Set.indicator (Ioo 0 X) f₁) (Set.indicator (Ioo 0 X) f₂) +
         star (I_mellin χ (Set.indicator (Ioo 0 X) f₂) (Set.indicator (Ioo 0 X) f₁)))‖ ≤
      C * (1 + Real.log X) ^ 3 / X := by
  obtain ⟨c, C_strip, hc_pos, hc_le, hC_pos, hstrip⟩ := dirichlet_zero_free_strip χ
  obtain ⟨C₁₂, hC₁₂_pos, hbd₁₂⟩ := norm_staircaseInt_tailPair_le χ d₁ d₂ hc_pos hc_le hC_pos hstrip
  obtain ⟨C₂₁, hC₂₁_pos, hbd₂₁⟩ := norm_staircaseInt_tailPair_le χ d₂ d₁ hc_pos hc_le hC_pos hstrip
  refine ⟨max C₁₂ C₂₁, lt_of_lt_of_le hC₁₂_pos (le_max_left _ _), fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  let k₀ : ℕ := ⌈12 * Real.log X / Real.log 2⌉₊ + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : 1 / 2 ≤ Real.log 2 := by
    have h := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
    rw [abs_le] at h; simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h
    rw [← Real.log_exp (1 / 2)]; exact Real.log_le_log (Real.exp_pos _) (by linarith [h.2])
  have hX12 : X ^ 12 < (2 : ℝ) ^ k₀ := by
    have hk₀_gt : 12 * Real.log X / Real.log 2 < (k₀ : ℝ) := by
      have h1 : 12 * Real.log X / Real.log 2 ≤ (⌈12 * Real.log X / Real.log 2⌉₊ : ℝ) := Nat.le_ceil _
      simp only [k₀, Nat.cast_add, Nat.cast_one]; linarith
    have hlog_lt : Real.log (X ^ 12) < Real.log ((2 : ℝ) ^ k₀) := by
      rw [Real.log_pow, Real.log_pow, show ((12 : ℕ) : ℝ) = 12 by norm_num]
      exact (div_lt_iff₀ hlog2_pos).mp hk₀_gt
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt
  have hk₀_bd : (k₀ : ℝ) + 10 ≤ 40 * (1 + Real.log X) := by
    have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hceil : (⌈12 * Real.log X / Real.log 2⌉₊ : ℝ) < 12 * Real.log X / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hdiv : 12 * Real.log X / Real.log 2 ≤ 24 * Real.log X := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith
    simp only [k₀, Nat.cast_add, Nat.cast_one]; linarith
  have hlim := contour_bypass_pair_limit hprim d₁ d₂ hc_pos hc_le hC_pos hstrip k₀ hX_pos
  have hlim_norm := hlim.norm
  refine le_of_tendsto hlim_norm ?_
  filter_upwards [eventually_ge_atTop k₀] with K hK
  have h1 := hbd₁₂ X k₀ K hX hX12 hk₀_bd hK
  have h2 := hbd₂₁ X k₀ K hX hX12 hk₀_bd hK
  dsimp only at h1 h2
  rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  calc (1 / 2 : ℝ) * ‖staircaseInt _ k₀ K _ + star (staircaseInt _ k₀ K _)‖
      ≤ (1 / 2 : ℝ) * (‖staircaseInt _ k₀ K _‖ + ‖staircaseInt _ k₀ K _‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact (norm_add_le _ _).trans_eq (by rw [norm_star])
    _ ≤ (1 / 2 : ℝ) * (C₁₂ * (1 + Real.log X) ^ 3 / X + C₂₁ * (1 + Real.log X) ^ 3 / X) := by linarith
    _ ≤ max C₁₂ C₂₁ * (1 + Real.log X) ^ 3 / X := by
        have hpos : 0 ≤ (1 + Real.log X) ^ 3 / X := by
          have := Real.log_nonneg (show 1 ≤ X by linarith); positivity
        have h1' : C₁₂ * ((1 + Real.log X) ^ 3 / X) ≤ max C₁₂ C₂₁ * ((1 + Real.log X) ^ 3 / X) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
        have h2' : C₂₁ * ((1 + Real.log X) ^ 3 / X) ≤ max C₁₂ C₂₁ * ((1 + Real.log X) ^ 3 / X) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hpos
        simp only [mul_div_assoc] at h1' h2' ⊢; linarith

/-- AM-GM integral bound from a pointwise norm domination `‖F t‖ ≤ a t * b t`. -/
lemma norm_integral_le_amgm_of_le {S : Set ℝ} {F : ℝ → ℂ} {a b : ℝ → ℝ} {lam A B : ℝ}
    (hlam : 0 < lam) (hS : MeasurableSet S) (hF_meas : AEStronglyMeasurable F (volume.restrict S))
    (hF_le : ∀ t ∈ S, ‖F t‖ ≤ a t * b t)
    (ha : IntegrableOn (fun t => (a t) ^ 2) S) (hb : IntegrableOn (fun t => (b t) ^ 2) S)
    (hA : ∫ t in S, (a t) ^ 2 ≤ A) (hB : ∫ t in S, (b t) ^ 2 ≤ B) :
    ‖∫ t in S, F t‖ ≤ (lam / 2) * A + (1 / (2 * lam)) * B := by
  have hdom_int : IntegrableOn (fun t => (lam / 2) * (a t) ^ 2 + (1 / (2 * lam)) * (b t) ^ 2) S :=
    (ha.const_mul (lam / 2)).add (hb.const_mul (1 / (2 * lam)))
  have hpt : ∀ t ∈ S, ‖F t‖ ≤ (lam / 2) * (a t) ^ 2 + (1 / (2 * lam)) * (b t) ^ 2 := fun t ht => by
    have hsq : 0 ≤ (lam * a t - b t) ^ 2 := sq_nonneg _
    have ham : a t * b t ≤ (lam / 2) * (a t) ^ 2 + (1 / (2 * lam)) * (b t) ^ 2 := by
      have h1 : 2 * lam * (a t * b t) ≤ lam ^ 2 * (a t) ^ 2 + (b t) ^ 2 := by linarith [hsq]
      have hdiv := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * lam)
      have h2lam : 2 * lam ≠ 0 := by positivity
      calc a t * b t = 2 * lam * (a t * b t) / (2 * lam) := by field_simp [h2lam]
        _ ≤ (lam ^ 2 * (a t) ^ 2 + (b t) ^ 2) / (2 * lam) := hdiv
        _ = (lam / 2) * (a t) ^ 2 + (1 / (2 * lam)) * (b t) ^ 2 := by field_simp [h2lam]
    exact (hF_le t ht).trans ham
  have hF_int : IntegrableOn (fun t => ‖F t‖) S :=
    hdom_int.mono' hF_meas.norm (by
      filter_upwards [ae_restrict_mem hS] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hpt t ht)
  calc ‖∫ t in S, F t‖
      ≤ ∫ t in S, ‖F t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in S, ((lam / 2) * (a t) ^ 2 + (1 / (2 * lam)) * (b t) ^ 2) :=
        setIntegral_mono_on hF_int hdom_int hS hpt
    _ = (lam / 2) * (∫ t in S, (a t) ^ 2) + (1 / (2 * lam)) * (∫ t in S, (b t) ^ 2) := by
        rw [integral_add (ha.const_mul _) (hb.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ (lam / 2) * A + (1 / (2 * lam)) * B :=
        add_le_add (mul_le_mul_of_nonneg_left hA (by positivity))
          (mul_le_mul_of_nonneg_left hB (by positivity))

/-- Elementary `L^2` bound on `[-T, T]`: `∫ t in Ioc (-T) T, ((1 + |t|)⁻¹) ^ 2 ≤ 2` for `T > 0`. -/
lemma integral_inv_one_add_abs_sq_le {T : ℝ} (hT : 0 < T) :
    ∫ t in Ioc (-T) T, ((1 + |t|)⁻¹) ^ 2 ≤ 2 := by
  have hle : -T ≤ T := by linarith
  rw [← intervalIntegral.integral_of_le hle]
  have hcont : Continuous (fun t : ℝ => ((1 + |t|)⁻¹) ^ 2) :=
    ((continuous_const.add continuous_abs).inv₀ fun t => by show (1 : ℝ) + |t| ≠ 0; linarith [abs_nonneg t]).pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-T) 0) (hcont.intervalIntegrable 0 T)]
  have hpos_seg : ∫ t in (0 : ℝ)..T, ((1 + |t|)⁻¹) ^ 2 ≤ 1 := by
    have hcongr : ∫ t in (0 : ℝ)..T, ((1 + |t|)⁻¹) ^ 2 = ∫ t in (0 : ℝ)..T, ((1 + t)⁻¹) ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hT.le] at ht
      rw [abs_of_nonneg ht.1]
    rw [hcongr]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun u : ℝ => -(1 + u)⁻¹) (((1 + t)⁻¹) ^ 2) t := fun t ht => by
      rw [Set.uIcc_of_le hT.le] at ht
      have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      have hne : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
      have h2 := (h1.inv hne).neg
      refine h2.congr_deriv ?_
      field_simp [hne]
    have hc : ContinuousOn (fun t : ℝ => ((1 + t)⁻¹) ^ 2) (Set.uIcc 0 T) := fun t ht => by
      rw [Set.uIcc_of_le hT.le] at ht
      exact (((continuousAt_const.add continuousAt_id).inv₀ (by show (1 : ℝ) + t ≠ 0; linarith [ht.1])).pow 2).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable]
    have hinv_nn : 0 ≤ (1 + T)⁻¹ := by positivity
    simp only [add_zero, inv_one]; linarith
  have hneg_seg : ∫ t in (-T : ℝ)..0, ((1 + |t|)⁻¹) ^ 2 ≤ 1 := by
    have hcongr : ∫ t in (-T : ℝ)..0, ((1 + |t|)⁻¹) ^ 2 = ∫ t in (-T : ℝ)..0, ((1 - t)⁻¹) ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith : -T ≤ 0)] at ht
      rw [abs_of_nonpos ht.2]; ring
    rw [hcongr]
    have hderiv : ∀ t ∈ Set.uIcc (-T : ℝ) 0,
        HasDerivAt (fun u : ℝ => (1 - u)⁻¹) (((1 - t)⁻¹) ^ 2) t := fun t ht => by
      rw [Set.uIcc_of_le (by linarith : -T ≤ 0)] at ht
      have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
      have hne : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
      have h2 := h1.inv hne
      refine h2.congr_deriv ?_
      field_simp [hne]
    have hc : ContinuousOn (fun t : ℝ => ((1 - t)⁻¹) ^ 2) (Set.uIcc (-T) 0) := fun t ht => by
      rw [Set.uIcc_of_le (by linarith : -T ≤ 0)] at ht
      exact (((continuousAt_const.sub continuousAt_id).inv₀ (by show (1 : ℝ) - t ≠ 0; linarith [ht.2])).pow 2).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable]
    have hinv_nn : 0 ≤ (1 - -T)⁻¹ := by rw [sub_neg_eq_add]; positivity
    simp only [sub_zero, inv_one]; linarith
  linarith

/-- Central `L^2` bound for a step profile's Mellin transform on `Ioc (-T) T`. -/
lemma stepProfile_L2_central_le {w : ℝ → ℂ} (hw : IsStepProfile w) {C_w α T : ℝ}
    (_hCw : 0 < C_w) (hbd : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → ‖H_mellin w s‖ ≤ C_w / (1 + |s.im|))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => ‖H_mellin w ⟨α, t⟩‖ ^ 2) (Ioc (-T) T) ∧
    ∫ t in Ioc (-T) T, ‖H_mellin w ⟨α, t⟩‖ ^ 2 ≤ 2 * C_w ^ 2 := by
  have hcont : Continuous (fun t : ℝ => ‖H_mellin w ⟨α, t⟩‖ ^ 2) :=
    ((hw.differentiable_H_mellin.continuous.comp (continuous_mk_im α)).norm).pow 2
  have hint : IntegrableOn (fun t : ℝ => ‖H_mellin w ⟨α, t⟩‖ ^ 2) (Ioc (-T) T) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdom_c : Continuous (fun t : ℝ => C_w ^ 2 * ((1 + |t|)⁻¹) ^ 2) :=
    continuous_const.mul (((continuous_const.add continuous_abs).inv₀ fun t => by show (1 : ℝ) + |t| ≠ 0; linarith [abs_nonneg t]).pow 2)
  have hdom : IntegrableOn (fun t : ℝ => C_w ^ 2 * ((1 + |t|)⁻¹) ^ 2) (Ioc (-T) T) :=
    hdom_c.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine ⟨hint, ?_⟩
  have hmono : ∫ t in Ioc (-T) T, ‖H_mellin w ⟨α, t⟩‖ ^ 2 ≤
      ∫ t in Ioc (-T) T, C_w ^ 2 * ((1 + |t|)⁻¹) ^ 2 := by
    refine setIntegral_mono_on hint hdom measurableSet_Ioc fun t _ => ?_
    have h1 := hbd ⟨α, t⟩ hα0 hα1
    calc ‖H_mellin w ⟨α, t⟩‖ ^ 2 ≤ (C_w / (1 + |t|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = C_w ^ 2 * ((1 + |t|)⁻¹) ^ 2 := by rw [div_eq_mul_inv, mul_pow]
  rw [integral_const_mul] at hmono
  exact hmono.trans (by
    have := mul_le_mul_of_nonneg_left (integral_inv_one_add_abs_sq_le hT) (sq_nonneg C_w)
    linarith)

/-- Dyadic `L^2` bound for a step profile's Mellin transform on `Ioc a b` of length `2^(k-1)`. -/
lemma stepProfile_L2_dyadic_le {w : ℝ → ℂ} (hw : IsStepProfile w) {C_w α a b : ℝ} {k : ℕ}
    (hCw : 0 < C_w) (hbd : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → ‖H_mellin w s‖ ≤ C_w / (1 + |s.im|))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hk1 : 1 ≤ k) (hab : a ≤ b)
    (hlen : b - a = (2 : ℝ) ^ (k - 1)) (hrange : ∀ t ∈ Ioc a b, (2 : ℝ) ^ (k - 1) ≤ |t|) :
    IntegrableOn (fun t : ℝ => ‖H_mellin w ⟨α, t⟩‖ ^ 2) (Ioc a b) ∧
    ∫ t in Ioc a b, ‖H_mellin w ⟨α, t⟩‖ ^ 2 ≤ 2 * C_w ^ 2 * (2 : ℝ) ^ (-(k : ℝ)) := by
  have hcont : Continuous (fun t : ℝ => ‖H_mellin w ⟨α, t⟩‖ ^ 2) :=
    ((hw.differentiable_H_mellin.continuous.comp (continuous_mk_im α)).norm).pow 2
  have hint : IntegrableOn (fun t : ℝ => ‖H_mellin w ⟨α, t⟩‖ ^ 2) (Ioc a b) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  have hconst_int : IntegrableOn (fun _ : ℝ => (C_w / (2 : ℝ) ^ (k - 1)) ^ 2) (Ioc a b) :=
    integrableOn_const (hs := (measure_Ioc_lt_top (μ := volume)).ne)
  refine ⟨hint, ?_⟩
  have hmono : ∫ t in Ioc a b, ‖H_mellin w ⟨α, t⟩‖ ^ 2 ≤
      ∫ _ in Ioc a b, (C_w / (2 : ℝ) ^ (k - 1)) ^ 2 := by
    refine setIntegral_mono_on hint hconst_int measurableSet_Ioc fun t ht => ?_
    have h1 := (hbd ⟨α, t⟩ hα0 hα1).trans
      (div_le_div_of_nonneg_left hCw.le hpow_pos (by linarith [hrange t ht]))
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), hlen] at hmono
  have h2km1_eq : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k : ℝ) / 2 := by
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [Real.rpow_natCast]; linarith
  have hsimpl : (2 : ℝ) ^ (k - 1) * (C_w / (2 : ℝ) ^ (k - 1)) ^ 2 =
      2 * C_w ^ 2 * (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [div_pow, Real.rpow_neg (by norm_num)]
    have h2k_ne : (2 : ℝ) ^ (k : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have h2km1_ne : (2 : ℝ) ^ (k - 1) ≠ 0 := hpow_pos.ne'
    calc (2 : ℝ) ^ (k - 1) * (C_w ^ 2 / ((2 : ℝ) ^ (k - 1)) ^ 2)
        = C_w ^ 2 / (2 : ℝ) ^ (k - 1) := by field_simp [h2km1_ne]
      _ = C_w ^ 2 / ((2 : ℝ) ^ (k : ℝ) / 2) := by rw [h2km1_eq]
      _ = 2 * C_w ^ 2 * ((2 : ℝ) ^ (k : ℝ))⁻¹ := by field_simp [h2k_ne]
  rwa [hsimpl] at hmono

/-- Uniform bound and continuity of `Λ_logDeriv χ` along all staircase vertical & horizontal edges. -/
lemma norm_Λ_logDeriv_staircase_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {c C_strip : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 4) (hC_pos : 0 < C_strip)
    (hstrip : ∀ s : ℂ, 1 - c / Real.log (2 + |s.im|) ≤ s.re → s.re ≤ 2 →
      F_char χ s ≠ 0 ∧ DifferentiableAt ℂ (Λ_logDeriv_reg χ) s ∧
      ‖Λ_logDeriv_reg χ s‖ ≤ C_strip * (Real.log (2 + |s.im|)) ^ 2) :
    (∀ (k : ℕ) (t : ℝ), |t| ≤ (2 : ℝ) ^ k →
      ‖Λ_logDeriv χ ⟨1 - c / ((k : ℝ) + 10), t⟩‖ ≤ (C_strip + 1 / c) * ((k : ℝ) + 10) ^ 2 ∧
      ContinuousAt (fun u : ℝ => Λ_logDeriv χ ⟨1 - c / ((k : ℝ) + 10), u⟩) t) ∧
    (∀ (k : ℕ) (x y : ℝ), 1 ≤ k → 1 - c / (((k - 1 : ℕ) : ℝ) + 10) ≤ x →
      x ≤ 1 - c / ((k : ℝ) + 10) → |y| = (2 : ℝ) ^ (k - 1) →
      ‖Λ_logDeriv χ ⟨x, y⟩‖ ≤ (C_strip + 1 / c) * ((k : ℝ) + 10) ^ 2) := by
  let σ : ℕ → ℝ := fun k => 1 - c / ((k : ℝ) + 10)
  let δ : ℕ → ℝ := fun k => c / ((k : ℝ) + 10)
  have hδ_pos : ∀ k, 0 < δ k := fun k => by simp only [δ]; positivity
  have hσ_ge : ∀ k, 3 / 4 ≤ σ k := fun k => by
    simp only [σ]
    have : c / ((k : ℝ) + 10) ≤ 1 / 4 := by
      calc c / ((k : ℝ) + 10) ≤ (1 / 4) / 1 :=
            div_le_div₀ (by norm_num) hc_le zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
        _ = 1 / 4 := div_one _
    linarith
  have hσ_lt : ∀ k, σ k < 1 := fun k => by simp only [σ]; linarith [hδ_pos k]
  constructor
  · intro k t ht
    have hlog := log_two_add_abs_le_dyadic ht
    have hlog_pos : 0 < Real.log (2 + |t|) := Real.log_pos (by linarith [abs_nonneg t])
    have hre : 1 - c / Real.log (2 + |t|) ≤ σ k := by
      simp only [σ]; linarith [div_le_div_of_nonneg_left hc_pos.le hlog_pos hlog]
    have hst := hstrip ⟨σ k, t⟩ hre (by linarith [hσ_lt k])
    have hne1 : (⟨σ k, t⟩ : ℂ) ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [hσ_lt k]
    have hLne : DirichletCharacter.LFunction χ ⟨σ k, t⟩ ≠ 0 := fun h0 => hst.1 (by
      rw [F_char_eq_of_ne_one χ hne1, h0, mul_zero])
    have hreg := Λ_logDeriv_reg_eq χ (by linarith [hσ_ge k]) (Or.inl hne1) hLne
    constructor
    · have hinv : ‖if χ = 1 then (⟨σ k, t⟩ - (1 : ℂ))⁻¹ else (0 : ℂ)‖ ≤ ((k : ℝ) + 10) / c := by
        split_ifs
        · rw [norm_inv]
          have hge : δ k ≤ ‖(⟨σ k, t⟩ : ℂ) - 1‖ := by
            have := Complex.re_le_norm ((1 : ℂ) - ⟨σ k, t⟩)
            rw [norm_sub_rev] at this
            simpa [σ, δ] using this
          calc ‖(⟨σ k, t⟩ : ℂ) - 1‖⁻¹ ≤ (δ k)⁻¹ := inv_anti₀ (hδ_pos k) hge
            _ = ((k : ℝ) + 10) / c := by simp only [δ, inv_div]
        · simp; positivity
      have hsub : Λ_logDeriv χ ⟨σ k, t⟩ =
          Λ_logDeriv_reg χ ⟨σ k, t⟩ - if χ = 1 then (⟨σ k, t⟩ - (1 : ℂ))⁻¹ else 0 := by
        linear_combination -hreg
      have hreg_bd : ‖Λ_logDeriv_reg χ ⟨σ k, t⟩‖ ≤ C_strip * ((k : ℝ) + 10) ^ 2 :=
        hst.2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_pos.le hlog 2) hC_pos.le)
      have hlin_sq : ((k : ℝ) + 10) / c ≤ (1 / c) * ((k : ℝ) + 10) ^ 2 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        rw [div_eq_mul_inv, one_div, mul_comm]
        exact mul_le_mul_of_nonneg_left (by nlinarith only [hk1]) (by positivity)
      rw [hsub]
      calc _ ≤ ‖Λ_logDeriv_reg χ ⟨σ k, t⟩‖ + ‖if χ = 1 then (⟨σ k, t⟩ - (1 : ℂ))⁻¹ else (0 : ℂ)‖ := norm_sub_le _ _
        _ ≤ C_strip * ((k : ℝ) + 10) ^ 2 + (1 / c) * ((k : ℝ) + 10) ^ 2 := add_le_add hreg_bd (hinv.trans hlin_sq)
        _ = (C_strip + 1 / c) * ((k : ℝ) + 10) ^ 2 := by ring
    · have heq : (fun u : ℝ => Λ_logDeriv χ ⟨σ k, u⟩) =ᶠ[𝓝 t]
          fun u => Λ_logDeriv_reg χ ⟨σ k, u⟩ - if χ = 1 then (⟨σ k, u⟩ - (1 : ℂ))⁻¹ else 0 := by
        have hopen : IsOpen {z : ℂ | F_char χ z ≠ 0} :=
          isOpen_ne.preimage (differentiable_F_char χ).continuous
        filter_upwards [(continuous_mk_im (σ k)).continuousAt.preimage_mem_nhds
          (hopen.mem_nhds hst.1)] with u hu
        have hune1 : (⟨σ k, u⟩ : ℂ) ≠ 1 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith [hσ_lt k]
        have hLu : DirichletCharacter.LFunction χ ⟨σ k, u⟩ ≠ 0 := fun h0 => hu (by
          rw [F_char_eq_of_ne_one χ hune1, h0, mul_zero])
        have hregu := Λ_logDeriv_reg_eq χ (by linarith [hσ_ge k]) (Or.inl hune1) hLu
        linear_combination -hregu
      refine ContinuousAt.congr ?_ heq.symm
      refine (hst.2.1.continuousAt.comp (continuous_mk_im (σ k)).continuousAt).sub ?_
      split_ifs
      · exact ((continuous_mk_im (σ k)).continuousAt.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hne1)
      · exact continuousAt_const
  · intro k x y hk hx1 hx2 hy
    have hlog := log_two_add_abs_le_dyadic (k := k - 1) hy.le
    have hlog_pos : 0 < Real.log (2 + |y|) := Real.log_pos (by linarith [abs_nonneg y])
    have hre : 1 - c / Real.log (2 + |y|) ≤ x := by
      have hdiv : c / (((k - 1 : ℕ) : ℝ) + 10) ≤ c / Real.log (2 + |y|) :=
        div_le_div_of_nonneg_left hc_pos.le hlog_pos hlog
      linarith
    have hst := hstrip ⟨x, y⟩ hre (by linarith [hσ_lt k])
    have hy1 : 1 ≤ |y| := by rw [hy]; exact one_le_pow₀ (by norm_num)
    have hne1 : (⟨x, y⟩ : ℂ) ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp at this; rw [this, abs_zero] at hy1; linarith
    have hLne : DirichletCharacter.LFunction χ ⟨x, y⟩ ≠ 0 := fun h0 => hst.1 (by
      rw [F_char_eq_of_ne_one χ hne1, h0, mul_zero])
    have hreg := Λ_logDeriv_reg_eq χ (by linarith [hσ_ge (k - 1)]) (Or.inl hne1) hLne
    have hinv : ‖if χ = 1 then (⟨x, y⟩ - (1 : ℂ))⁻¹ else (0 : ℂ)‖ ≤ 1 := by
      split_ifs
      · rw [norm_inv]
        exact inv_le_one_of_one_le₀ (by
          have := Complex.abs_im_le_norm (⟨x, y⟩ - (1 : ℂ)); simp at this; linarith)
      · simp
    have hsub : Λ_logDeriv χ ⟨x, y⟩ =
        Λ_logDeriv_reg χ ⟨x, y⟩ - if χ = 1 then (⟨x, y⟩ - (1 : ℂ))⁻¹ else 0 := by
      linear_combination -hreg
    have hkm1_le : (((k - 1 : ℕ) : ℝ) + 10) ≤ (k : ℝ) + 10 := by
      have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      linarith
    have hreg_bd : ‖Λ_logDeriv_reg χ ⟨x, y⟩‖ ≤ C_strip * ((k : ℝ) + 10) ^ 2 :=
      hst.2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_pos.le (hlog.trans hkm1_le) 2) hC_pos.le)
    have h1_le : (1 : ℝ) ≤ (1 / c) * ((k : ℝ) + 10) ^ 2 := by
      have hc1 : 1 ≤ 1 / c := (one_le_div hc_pos).mpr (by linarith)
      have hk1R : (1 : ℝ) ≤ (k : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hksq : (1 : ℝ) ≤ ((k : ℝ) + 10) ^ 2 := by nlinarith only [hk1R]
      nlinarith only [hc1, hksq]
    rw [hsub]
    calc _ ≤ ‖Λ_logDeriv_reg χ ⟨x, y⟩‖ + ‖if χ = 1 then (⟨x, y⟩ - (1 : ℂ))⁻¹ else (0 : ℂ)‖ := norm_sub_le _ _
      _ ≤ C_strip * ((k : ℝ) + 10) ^ 2 + (1 / c) * ((k : ℝ) + 10) ^ 2 := add_le_add hreg_bd (hinv.trans h1_le)
      _ = (C_strip + 1 / c) * ((k : ℝ) + 10) ^ 2 := by ring

/-- **Zero-free contour bypass limit identity (test case)**: for any carry component `d₁` and any
fixed step profile `w`, the negated half-sum of the staircase integrals of `tailTestL` and
`tailTestR` converges as `K → ∞` to the exact Mellin energy expression. -/
lemma contour_bypass_test_limit {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : (q = 1 ∧ χ = 1) ∨ (χ.IsPrimitive ∧ χ ≠ 1))
    {f₁ w : ℝ → ℂ} (d₁ : CarryFactorData χ f₁) (hw : IsStepProfile w)
    {c C_strip : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 4) (hC_pos : 0 < C_strip)
    (hstrip : ∀ s : ℂ, 1 - c / Real.log (2 + |s.im|) ≤ s.re → s.re ≤ 2 →
      F_char χ s ≠ 0 ∧ DifferentiableAt ℂ (Λ_logDeriv_reg χ) s ∧
      ‖Λ_logDeriv_reg χ s‖ ≤ C_strip * (Real.log (2 + |s.im|)) ^ 2)
    (k₀ : ℕ) {X : ℝ} (hX : 0 < X) :
    let σ : ℕ → ℝ := fun k => 1 - c / ((k : ℝ) + 10)
    let tailTestL : ℂ → ℂ := fun s => T_tail f₁ X s * star (H_mellin w (1 - star s)) * Λ_logDeriv χ s
    let tailTestR : ℂ → ℂ := fun s => H_mellin w s * star (T_tail f₁ X (1 - star s)) * Λ_logDeriv χ s
    let f₁X := Set.indicator (Ioo 0 X) f₁
    Tendsto (fun K : ℕ => -(1 / 2 : ℂ) *
        (staircaseInt σ k₀ K tailTestL + star (staircaseInt σ k₀ K tailTestR)))
      atTop
      (𝓝 ((if χ = 1 then (1 / 2 : ℂ) * (H_mellin f₁X 0 * star (H_mellin w 1) +
            H_mellin f₁X 1 * star (H_mellin w 0)) else 0) +
          (1 / 2 : ℂ) * (I_mellin χ f₁X w + star (I_mellin χ w f₁X)))) := by
  intro σ tailTestL tailTestR f₁X
  have hσ_mono : ∀ k, σ k ≤ σ (k + 1) := fun k => by
    simp only [σ]
    have hle : c / (((k + 1 : ℕ) : ℝ) + 10) ≤ c / ((k : ℝ) + 10) :=
      div_le_div_of_nonneg_left hc_pos.le (by positivity) (by push_cast; linarith)
    linarith
  have hσ_ge : ∀ k, 3 / 4 ≤ σ k := fun k => by
    simp only [σ]
    have hle : c / ((k : ℝ) + 10) ≤ 1 / 4 := by
      calc c / ((k : ℝ) + 10) ≤ (1 / 4) / 1 :=
            div_le_div₀ (by norm_num) hc_le zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
        _ = 1 / 4 := div_one _
    linarith
  have hσ_ge_half : ∀ k, 1 / 2 ≤ σ k := fun k => by linarith [hσ_ge k]
  have hσ_lt : ∀ k, σ k < 1 := fun k => by
    simp only [σ]; linarith [show 0 < c / ((k : ℝ) + 10) by positivity]
  have hstrip_k : ∀ (k : ℕ) (s : ℂ), σ k ≤ s.re → s.re ≤ 2 → |s.im| ≤ (2 : ℝ) ^ k →
      F_char χ s ≠ 0 ∧ DifferentiableAt ℂ (Λ_logDeriv_reg χ) s ∧
      ‖Λ_logDeriv_reg χ s‖ ≤ C_strip * ((k : ℝ) + 10) ^ 2 := by
    intro k s h1 h2 h3
    have hlog := log_two_add_abs_le_dyadic h3
    have hlog_pos : 0 < Real.log (2 + |s.im|) := Real.log_pos (by linarith [abs_nonneg s.im])
    have hre : 1 - c / Real.log (2 + |s.im|) ≤ s.re := by
      have hdiv : c / ((k : ℝ) + 10) ≤ c / Real.log (2 + |s.im|) :=
        div_le_div_of_nonneg_left hc_pos.le hlog_pos hlog
      simp only [σ] at h1; linarith
    have hst := hstrip s hre h2
    refine ⟨hst.1, hst.2.1, hst.2.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_pos.le hlog 2) hC_pos.le
  let c_pole : ℂ := if χ = 1 then 1 else 0
  have hΛ_eq : ∀ (k : ℕ) (s : ℂ), σ k ≤ s.re → s.re ≤ 2 → |s.im| ≤ (2 : ℝ) ^ k → s ≠ 1 →
      DirichletCharacter.LFunction χ s ≠ 0 ∧
      Λ_logDeriv χ s = Λ_logDeriv_reg χ s - c_pole * (s - 1)⁻¹ := by
    intro k s h1 h2 h3 hne1
    have hst := hstrip_k k s h1 h2 h3
    have hLne : DirichletCharacter.LFunction χ s ≠ 0 := fun h0 => hst.1 (by
      rw [F_char_eq_of_ne_one χ hne1, h0, mul_zero])
    have hreg := Λ_logDeriv_reg_eq χ (by linarith [hσ_ge k]) (Or.inl hne1) hLne
    refine ⟨hLne, ?_⟩
    simp only [c_pole]; split_ifs at hreg ⊢ <;> linear_combination -hreg
  -- Holomorphic cancellation functions on `0 < s.re < 1`
  let P₁₂ : ℂ → ℂ := fun s => h_carry χ d₁ s * star (H_mellin w (1 - star s))
  let P₂₁ : ℂ → ℂ := fun s => H_mellin w s * h_carry_tilde χ d₁ s
  have hcancel_half : ∀ t : ℝ, P₁₂ ⟨1 / 2, t⟩ + star (P₂₁ ⟨1 / 2, t⟩) = 0 := fun t => by
    have h1s : (1 : ℂ) - star (⟨1 / 2, t⟩ : ℂ) = ⟨1 / 2, t⟩ := by apply Complex.ext <;> simp; norm_num
    simp only [P₁₂, P₂₁, h1s, star_mul', star_h_carry_tilde_half]; ring
  have hdiff_P₁₂ : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → DifferentiableAt ℂ P₁₂ s := fun s h1 h2 =>
    (differentiableAt_h_carry χ d₁ (by linarith) h2).mul
      (hasDerivAt_star_comp_one_sub_star (hw.differentiable_H_mellin (1 - star s)).hasDerivAt).differentiableAt
  have hdiff_P₂₁ : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → DifferentiableAt ℂ P₂₁ s := fun s h1 h2 =>
    (hw.differentiable_H_mellin s).mul (differentiableAt_h_carry_tilde χ d₁ (by linarith) h2)
  let G₁₂ : ℂ → ℂ := fun s => H_mellin f₁X s * star (H_mellin w (1 - star s))
  let G₂₁ : ℂ → ℂ := fun s => H_mellin w s * star (H_mellin f₁X (1 - star s))
  let F₁₂ : ℂ → ℂ := fun s => G₁₂ s * (Λ_logDeriv_reg χ s - c_pole * (s - 1)⁻¹)
  let F₂₁ : ℂ → ℂ := fun s => G₂₁ s * (Λ_logDeriv_reg χ s - c_pole * (s - 1)⁻¹)
  have hG₁₂_diff : ∀ s : ℂ, DifferentiableAt ℂ G₁₂ s := fun s =>
    ((d₁.hstep X hX).differentiable_H_mellin s).mul
      (hasDerivAt_star_comp_one_sub_star (hw.differentiable_H_mellin (1 - star s)).hasDerivAt).differentiableAt
  have hG₂₁_diff : ∀ s : ℂ, DifferentiableAt ℂ G₂₁ s := fun s =>
    (hw.differentiable_H_mellin s).mul
      (hasDerivAt_star_comp_one_sub_star ((d₁.hstep X hX).differentiable_H_mellin (1 - star s)).hasDerivAt).differentiableAt
  have hpt_decomp₁₂ : ∀ (k : ℕ) (s : ℂ), σ k ≤ s.re → s.re < 1 → |s.im| ≤ (2 : ℝ) ^ k →
      F₁₂ s = P₁₂ s - tailTestL s := fun k s h1 h2 h3 => by
    have h0 : 0 < s.re := by linarith [hσ_ge k]
    have hne1 : s ≠ 1 := fun h => by rw [h, one_re] at h2; exact lt_irrefl 1 h2
    have ⟨hLne, hΛ⟩ := hΛ_eq k s h1 (by linarith) h3 hne1
    simp only [F₁₂, G₁₂, P₁₂, tailTestL]
    rw [← hΛ, H_mellin_trunc_eq_sub_tail d₁ hX h0, h_carry_eq_mul_Λ_logDeriv χ d₁ h0 h2 hLne]
    ring
  have hpt_decomp₂₁ : ∀ (k : ℕ) (s : ℂ), σ k ≤ s.re → s.re < 1 → |s.im| ≤ (2 : ℝ) ^ k →
      F₂₁ s = P₂₁ s - tailTestR s := fun k s h1 h2 h3 => by
    have h0 : 0 < s.re := by linarith [hσ_ge k]
    have hne1 : s ≠ 1 := fun h => by rw [h, one_re] at h2; exact lt_irrefl 1 h2
    have ⟨hLne, hΛ⟩ := hΛ_eq k s h1 (by linarith) h3 hne1
    have h1m0 : 0 < (1 - star s).re := by simp; linarith
    simp only [F₂₁, G₂₁, P₂₁, tailTestR]
    rw [← hΛ, H_mellin_trunc_eq_sub_tail d₁ hX h1m0, star_sub,
      h_carry_tilde_eq_mul_Λ_logDeriv hprim d₁ h0 h2 hLne]
    ring
  -- Additive splitting of `staircaseInt` when `F = P - T`
  have hstair_split : ∀ (K : ℕ), k₀ ≤ K →
      staircaseInt σ k₀ K F₁₂ = staircaseInt σ k₀ K P₁₂ - staircaseInt σ k₀ K tailTestL ∧
      staircaseInt σ k₀ K F₂₁ = staircaseInt σ k₀ K P₂₁ - staircaseInt σ k₀ K tailTestR := by
    intro K hK
    have hgen : ∀ (F P T : ℂ → ℂ),
        (∀ (k : ℕ) (s : ℂ), σ k ≤ s.re → s.re < 1 → |s.im| ≤ (2 : ℝ) ^ k → F s = P s - T s) →
        (∀ (k : ℕ) (s : ℂ), σ k ≤ s.re → s.re < 1 → |s.im| ≤ (2 : ℝ) ^ k →
          DifferentiableAt ℂ F s ∧ DifferentiableAt ℂ P s) →
        staircaseInt σ k₀ K F = staircaseInt σ k₀ K P - staircaseInt σ k₀ K T := by
      intro F P T hpt hdFP
      have hT_cont_v : ∀ (k : ℕ) (y₁ y₂ : ℝ), y₁ ≤ y₂ → -(2 : ℝ) ^ k ≤ y₁ → y₂ ≤ (2 : ℝ) ^ k →
          IntervalIntegrable (fun t => P ⟨σ k, t⟩) volume y₁ y₂ ∧
          IntervalIntegrable (fun t => T ⟨σ k, t⟩) volume y₁ y₂ := by
        intro k y₁ y₂ hy h1 h2
        have hP : ContinuousOn (fun t => P ⟨σ k, t⟩) (Set.uIcc y₁ y₂) := fun t ht => by
          rw [Set.uIcc_of_le hy] at ht
          have h := (hdFP k ⟨σ k, t⟩ le_rfl (hσ_lt k) (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2
          exact (h.continuousAt.comp (continuous_mk_im (σ k)).continuousAt).continuousWithinAt
        have hF : ContinuousOn (fun t => F ⟨σ k, t⟩) (Set.uIcc y₁ y₂) := fun t ht => by
          rw [Set.uIcc_of_le hy] at ht
          have h := (hdFP k ⟨σ k, t⟩ le_rfl (hσ_lt k) (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1
          exact (h.continuousAt.comp (continuous_mk_im (σ k)).continuousAt).continuousWithinAt
        have hTeq : ∀ t ∈ Set.uIcc y₁ y₂, T ⟨σ k, t⟩ = P ⟨σ k, t⟩ - F ⟨σ k, t⟩ := fun t ht => by
          rw [Set.uIcc_of_le hy] at ht
          have := hpt k ⟨σ k, t⟩ le_rfl (hσ_lt k) (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          linear_combination this
        exact ⟨hP.intervalIntegrable, ((hP.sub hF).congr hTeq).intervalIntegrable⟩
      have hT_cont_h : ∀ (k : ℕ) (y : ℝ), k₀ < k → |y| = (2 : ℝ) ^ (k - 1) →
          IntervalIntegrable (fun x => P ⟨x, y⟩) volume (σ (k - 1)) (σ k) ∧
          IntervalIntegrable (fun x => T ⟨x, y⟩) volume (σ (k - 1)) (σ k) := by
        intro k y hk hy
        have hσ_le : σ (k - 1) ≤ σ k := by
          have := hσ_mono (k - 1); rwa [Nat.sub_add_cancel (by omega)] at this
        have hP : ContinuousOn (fun x => P ⟨x, y⟩) (Set.uIcc (σ (k - 1)) (σ k)) := fun x hx => by
          rw [Set.uIcc_of_le hσ_le] at hx
          have h := (hdFP (k - 1) ⟨x, y⟩ hx.1 (lt_of_le_of_lt hx.2 (hσ_lt k)) hy.le).2
          exact (continuousAt_comp_mk_re h.continuousAt).continuousWithinAt
        have hF : ContinuousOn (fun x => F ⟨x, y⟩) (Set.uIcc (σ (k - 1)) (σ k)) := fun x hx => by
          rw [Set.uIcc_of_le hσ_le] at hx
          have h := (hdFP (k - 1) ⟨x, y⟩ hx.1 (lt_of_le_of_lt hx.2 (hσ_lt k)) hy.le).1
          exact (continuousAt_comp_mk_re h.continuousAt).continuousWithinAt
        have hTeq : ∀ x ∈ Set.uIcc (σ (k - 1)) (σ k), T ⟨x, y⟩ = P ⟨x, y⟩ - F ⟨x, y⟩ := fun x hx => by
          rw [Set.uIcc_of_le hσ_le] at hx
          have := hpt (k - 1) ⟨x, y⟩ hx.1 (lt_of_le_of_lt hx.2 (hσ_lt k)) hy.le
          linear_combination this
        exact ⟨hP.intervalIntegrable, ((hP.sub hF).congr hTeq).intervalIntegrable⟩
      unfold staircaseInt
      have h0 : ∫ t in -(2 : ℝ) ^ k₀..(2 : ℝ) ^ k₀, F ⟨σ k₀, t⟩ =
          (∫ t in -(2 : ℝ) ^ k₀..(2 : ℝ) ^ k₀, P ⟨σ k₀, t⟩) -
          (∫ t in -(2 : ℝ) ^ k₀..(2 : ℝ) ^ k₀, T ⟨σ k₀, t⟩) := by
        have hc := hT_cont_v k₀ (-(2 : ℝ) ^ k₀) ((2 : ℝ) ^ k₀)
          (by linarith [show (0 : ℝ) < (2 : ℝ) ^ k₀ by positivity]) le_rfl le_rfl
        rw [← intervalIntegral.integral_sub hc.1 hc.2]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by linarith [show (0 : ℝ) < (2 : ℝ) ^ k₀ by positivity])] at ht
        exact hpt k₀ ⟨σ k₀, t⟩ le_rfl (hσ_lt k₀) (abs_le.mpr ht)
      have hsum : ∀ k ∈ Finset.Ioc k₀ K,
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k, F ⟨σ k, t⟩) +
           ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1), F ⟨σ k, t⟩) +
           ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, F ⟨x, (2 : ℝ) ^ (k - 1)⟩) -
           ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, F ⟨x, -(2 : ℝ) ^ (k - 1)⟩)) =
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k, P ⟨σ k, t⟩) +
           ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1), P ⟨σ k, t⟩) +
           ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, P ⟨x, (2 : ℝ) ^ (k - 1)⟩) -
           ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, P ⟨x, -(2 : ℝ) ^ (k - 1)⟩)) -
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k, T ⟨σ k, t⟩) +
           ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1), T ⟨σ k, t⟩) +
           ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, T ⟨x, (2 : ℝ) ^ (k - 1)⟩) -
           ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, T ⟨x, -(2 : ℝ) ^ (k - 1)⟩)) := by
        intro k hk
        have hk_gt : k₀ < k := (Finset.mem_Ioc.mp hk).1
        have hpow_le : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
        have hσ_le : σ (k - 1) ≤ σ k := by
          have := hσ_mono (k - 1); rwa [Nat.sub_add_cancel (by omega)] at this
        have h1 : ∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k, F ⟨σ k, t⟩ =
            (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k, P ⟨σ k, t⟩) -
            (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k, T ⟨σ k, t⟩) := by
          have hc := hT_cont_v k ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) hpow_le (by linarith) le_rfl
          rw [← intervalIntegral.integral_sub hc.1 hc.2]
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le hpow_le] at ht
          exact hpt k ⟨σ k, t⟩ le_rfl (hσ_lt k) (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
        have h2 : ∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1), F ⟨σ k, t⟩ =
            (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1), P ⟨σ k, t⟩) -
            (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1), T ⟨σ k, t⟩) := by
          have hc := hT_cont_v k (-(2 : ℝ) ^ k) (-(2 : ℝ) ^ (k - 1)) (by linarith) le_rfl (by linarith)
          rw [← intervalIntegral.integral_sub hc.1 hc.2]
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le (by linarith)] at ht
          exact hpt k ⟨σ k, t⟩ le_rfl (hσ_lt k) (abs_le.mpr ⟨ht.1, by linarith [ht.2]⟩)
        have h3 : ∫ x in σ (k - 1)..σ k, F ⟨x, (2 : ℝ) ^ (k - 1)⟩ =
            (∫ x in σ (k - 1)..σ k, P ⟨x, (2 : ℝ) ^ (k - 1)⟩) -
            (∫ x in σ (k - 1)..σ k, T ⟨x, (2 : ℝ) ^ (k - 1)⟩) := by
          have hc := hT_cont_h k ((2 : ℝ) ^ (k - 1)) hk_gt (abs_of_pos hpow_pos)
          rw [← intervalIntegral.integral_sub hc.1 hc.2]
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le hσ_le] at hx
          exact hpt (k - 1) ⟨x, (2 : ℝ) ^ (k - 1)⟩ hx.1 (lt_of_le_of_lt hx.2 (hσ_lt k)) (abs_of_pos hpow_pos).le
        have h4 : ∫ x in σ (k - 1)..σ k, F ⟨x, -(2 : ℝ) ^ (k - 1)⟩ =
            (∫ x in σ (k - 1)..σ k, P ⟨x, -(2 : ℝ) ^ (k - 1)⟩) -
            (∫ x in σ (k - 1)..σ k, T ⟨x, -(2 : ℝ) ^ (k - 1)⟩) := by
          have hc := hT_cont_h k (-(2 : ℝ) ^ (k - 1)) hk_gt (by simp [abs_of_pos hpow_pos])
          rw [← intervalIntegral.integral_sub hc.1 hc.2]
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le hσ_le] at hx
          exact hpt (k - 1) ⟨x, -(2 : ℝ) ^ (k - 1)⟩ hx.1 (lt_of_le_of_lt hx.2 (hσ_lt k)) (by simp [abs_of_pos hpow_pos])
        rw [h1, h2, h3, h4]; ring
      rw [h0, Finset.sum_congr rfl hsum, Finset.sum_sub_distrib]; ring
    have hd_F : ∀ (G : ℂ → ℂ), (∀ s, DifferentiableAt ℂ G s) →
        ∀ (k : ℕ) (s : ℂ), σ k ≤ s.re → s.re < 1 → |s.im| ≤ (2 : ℝ) ^ k →
          DifferentiableAt ℂ (fun z => G z * (Λ_logDeriv_reg χ z - c_pole * (z - 1)⁻¹)) s := by
      intro G hGd k s h1 h2 h3
      have hne1 : s - 1 ≠ 0 := sub_ne_zero.mpr fun h => by rw [h, one_re] at h2; exact lt_irrefl 1 h2
      exact (hGd s).mul ((hstrip_k k s h1 (by linarith) h3).2.1.sub
        ((differentiableAt_const c_pole).mul ((differentiableAt_id.sub (differentiableAt_const 1)).inv hne1)))
    exact ⟨hgen F₁₂ P₁₂ tailTestL hpt_decomp₁₂ (fun k s h1 h2 h3 =>
        ⟨hd_F G₁₂ hG₁₂_diff k s h1 h2 h3, hdiff_P₁₂ s (by linarith [hσ_ge k]) h2⟩),
      hgen F₂₁ P₂₁ tailTestR hpt_decomp₂₁ (fun k s h1 h2 h3 =>
        ⟨hd_F G₂₁ hG₂₁_diff k s h1 h2 h3, hdiff_P₂₁ s (by linarith [hσ_ge k]) h2⟩)⟩
  let V₂ : (ℂ → ℂ) → ℕ → ℂ := fun F K =>
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K, F ⟨2, t⟩
  let H_right : (ℂ → ℂ) → ℕ → ℂ := fun F K =>
    ((2 * Real.pi : ℂ) * I)⁻¹ * ((∫ x in σ K..2, F ⟨x, (2 : ℝ) ^ K⟩) - (∫ x in σ K..2, F ⟨x, -(2 : ℝ) ^ K⟩))
  let H_left : (ℂ → ℂ) → ℕ → ℂ := fun P K =>
    ((2 * Real.pi : ℂ) * I)⁻¹ * ((∫ x in (1 / 2 : ℝ)..σ K, P ⟨x, (2 : ℝ) ^ K⟩) - (∫ x in (1 / 2 : ℝ)..σ K, P ⟨x, -(2 : ℝ) ^ K⟩))
  have halg : ∀ K : ℕ, k₀ ≤ K →
      -(1 / 2 : ℂ) * (staircaseInt σ k₀ K tailTestL + star (staircaseInt σ k₀ K tailTestR)) =
      ((1 / 2 : ℂ) * (c_pole * G₁₂ 1 + star (c_pole * G₂₁ 1)) +
        (1 / 2 : ℂ) * (V₂ F₁₂ K + star (V₂ F₂₁ K))) -
      (1 / 2 : ℂ) * (H_right F₁₂ K + star (H_right F₂₁ K) + H_left P₁₂ K + star (H_left P₂₁ K)) := by
    intro K hK
    have hs1 := staircase_shift_from_two hσ_mono hσ_lt hK c_pole (g := G₁₂) (L_reg := Λ_logDeriv_reg χ)
      (fun s h1 h2 h3 => ⟨hG₁₂_diff s, (hstrip_k k₀ s h1 h2 h3).2.1⟩)
      (fun k _ _ s h1 h2 _ h4 => ⟨hG₁₂_diff s, (hstrip_k k s h1 h2 h4).2.1⟩)
    have hs2 := staircase_shift_from_two hσ_mono hσ_lt hK c_pole (g := G₂₁) (L_reg := Λ_logDeriv_reg χ)
      (fun s h1 h2 h3 => ⟨hG₂₁_diff s, (hstrip_k k₀ s h1 h2 h3).2.1⟩)
      (fun k _ _ s h1 h2 _ h4 => ⟨hG₂₁_diff s, (hstrip_k k s h1 h2 h4).2.1⟩)
    have hl1 := staircase_shift_to_half hσ_mono hσ_ge_half hσ_lt hK hdiff_P₁₂
    have hl2 := staircase_shift_to_half hσ_mono hσ_ge_half hσ_lt hK hdiff_P₂₁
    have hsp := hstair_split K hK
    have hhalf_zero :
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K, P₁₂ ⟨1 / 2, t⟩) +
        star (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K, P₂₁ ⟨1 / 2, t⟩)) = 0 := by
      have hstar_int : star (∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K, P₂₁ ⟨1 / 2, t⟩) =
          ∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K, star (P₂₁ ⟨1 / 2, t⟩) := by
        have h2K_le : -(2 : ℝ) ^ K ≤ (2 : ℝ) ^ K := by
          linarith [show (0 : ℝ) < (2 : ℝ) ^ K by positivity]
        rw [intervalIntegral.integral_of_le h2K_le, intervalIntegral.integral_of_le h2K_le,
          Complex.star_def, ← integral_conj]
      have hstar_c : star (((2 * Real.pi : ℝ) : ℂ)⁻¹) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
        rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
      rw [star_mul', hstar_c, hstar_int, ← mul_add]
      have hcont1 : IntervalIntegrable (fun t => P₁₂ ⟨1 / 2, t⟩) volume (-(2 : ℝ) ^ K) ((2 : ℝ) ^ K) :=
        ContinuousOn.intervalIntegrable fun t _ =>
          ((hdiff_P₁₂ ⟨1 / 2, t⟩ le_rfl (by norm_num)).continuousAt.comp (continuous_mk_im (1 / 2)).continuousAt).continuousWithinAt
      have hcont2 : IntervalIntegrable (fun t => star (P₂₁ ⟨1 / 2, t⟩)) volume (-(2 : ℝ) ^ K) ((2 : ℝ) ^ K) :=
        ContinuousOn.intervalIntegrable fun t _ =>
          (continuous_star.continuousAt.comp ((hdiff_P₂₁ ⟨1 / 2, t⟩ le_rfl (by norm_num)).continuousAt.comp
            (continuous_mk_im (1 / 2)).continuousAt)).continuousWithinAt
      rw [← intervalIntegral.integral_add hcont1 hcont2]
      simp_rw [hcancel_half, intervalIntegral.integral_zero, mul_zero]
    have hst1 : -staircaseInt σ k₀ K tailTestL =
        V₂ F₁₂ K + c_pole * G₁₂ 1 - H_right F₁₂ K - H_left P₁₂ K -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K, P₁₂ ⟨1 / 2, t⟩) := by
      dsimp only [V₂, H_right, H_left, F₁₂] at *
      linear_combination -hs1 - hsp.1 - hl1
    have hst2 : -staircaseInt σ k₀ K tailTestR =
        V₂ F₂₁ K + c_pole * G₂₁ 1 - H_right F₂₁ K - H_left P₂₁ K -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K, P₂₁ ⟨1 / 2, t⟩) := by
      dsimp only [V₂, H_right, H_left, F₂₁] at *
      linear_combination -hs2 - hsp.2 - hl2
    have hneg : -(1 / 2 : ℂ) * (staircaseInt σ k₀ K tailTestL + star (staircaseInt σ k₀ K tailTestR)) =
        (1 / 2 : ℂ) * (-staircaseInt σ k₀ K tailTestL + star (-staircaseInt σ k₀ K tailTestR)) := by
      rw [star_neg]; ring
    rw [hneg, hst1, hst2]
    simp only [star_sub, star_add]
    linear_combination -(1 / 2 : ℂ) * hhalf_zero
  -- Limit 1: vertical `Re s = 2` integrals
  have hV₂_eq : ∀ K : ℕ,
      V₂ F₁₂ K = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K,
        H_mellin f₁X ⟨2, t⟩ * star (H_mellin w (1 - star ⟨2, t⟩)) * Λ_logDeriv χ ⟨2, t⟩ ∧
      V₂ F₂₁ K = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -(2 : ℝ) ^ K..(2 : ℝ) ^ K,
        H_mellin w ⟨2, t⟩ * star (H_mellin f₁X (1 - star ⟨2, t⟩)) * Λ_logDeriv χ ⟨2, t⟩ := fun K => by
    have hpt : ∀ t : ℝ, Λ_logDeriv_reg χ ⟨2, t⟩ - c_pole * (⟨2, t⟩ - (1 : ℂ))⁻¹ = Λ_logDeriv χ ⟨2, t⟩ := fun t => by
      have hne1 : (⟨2, t⟩ : ℂ) ≠ 1 := fun h => by have := congrArg Complex.re h; norm_num at this
      have hLne : DirichletCharacter.LFunction χ ⟨2, t⟩ ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne1) (by norm_num)
      have hreg := Λ_logDeriv_reg_eq χ (show (0 : ℝ) < (⟨2, t⟩ : ℂ).re by norm_num) (Or.inl hne1) hLne
      simp only [c_pole]; split_ifs at hreg ⊢ <;> linear_combination hreg
    constructor
    · dsimp only [V₂, F₁₂, G₁₂]; simp_rw [hpt]
    · dsimp only [V₂, F₂₁, G₂₁]; simp_rw [hpt]
  have hlim_V1 : Tendsto (fun K => V₂ F₁₂ K) atTop (𝓝 (I_mellin χ f₁X w)) :=
    (tendsto_I_mellin_trunc χ (d₁.hstep X hX) hw).congr fun K => (hV₂_eq K).1.symm
  have hlim_V2 : Tendsto (fun K => V₂ F₂₁ K) atTop (𝓝 (I_mellin χ w f₁X)) :=
    (tendsto_I_mellin_trunc χ hw (d₁.hstep X hX)).congr fun K => (hV₂_eq K).2.symm
  -- Limit 2: right horizontal edges `H_right F₁₂ K → 0`, `H_right F₂₁ K → 0`
  have hlim_Hright : ∀ {g₁ g₂ : ℝ → ℂ}, IsStepProfile g₁ → IsStepProfile g₂ →
      Tendsto (fun K => H_right (fun s => H_mellin g₁ s * star (H_mellin g₂ (1 - star s)) *
        (Λ_logDeriv_reg χ s - c_pole * (s - 1)⁻¹)) K) atTop (𝓝 0) := by
    intro g₁ g₂ hg₁ hg₂
    obtain ⟨C₁, hC₁_pos, hbd₁⟩ := hg₁.norm_H_mellin_le_strip 0 2
    obtain ⟨C₂, hC₂_pos, hbd₂⟩ := hg₂.norm_H_mellin_le_strip (-1) 1
    let M : ℝ := 4 * C₁ * C₂ * (C_strip + 1)
    refine squeeze_zero_norm' (?_ : ∀ᶠ K in atTop,
      ‖H_right (fun s => H_mellin g₁ s * star (H_mellin g₂ (1 - star s)) *
        (Λ_logDeriv_reg χ s - c_pole * (s - 1)⁻¹)) K‖ ≤ M * (((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ)))) ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
      have h2K_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ K := by
        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hK)
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by linarith
      have hedge : ∀ y : ℝ, |y| = (2 : ℝ) ^ K →
          ‖∫ x in σ K..2, H_mellin g₁ ⟨x, y⟩ * star (H_mellin g₂ (1 - star ⟨x, y⟩)) *
            (Λ_logDeriv_reg χ ⟨x, y⟩ - c_pole * (⟨x, y⟩ - (1 : ℂ))⁻¹)‖ ≤
            2 * C₁ * C₂ * (C_strip + 1) * ((K : ℝ) + 10) ^ 2 * (2 : ℝ) ^ (-(K : ℝ)) := by
        intro y hy
        have hlen : |2 - σ K| ≤ 2 := by
          rw [abs_of_nonneg (by linarith [hσ_lt K])]; linarith [hσ_ge K]
        have hbd_pt : ∀ x ∈ Set.uIoc (σ K) 2,
            ‖H_mellin g₁ ⟨x, y⟩ * star (H_mellin g₂ (1 - star ⟨x, y⟩)) *
              (Λ_logDeriv_reg χ ⟨x, y⟩ - c_pole * (⟨x, y⟩ - (1 : ℂ))⁻¹)‖ ≤
              C₁ * C₂ * (C_strip + 1) * ((K : ℝ) + 10) ^ 2 * (2 : ℝ) ^ (-(K : ℝ)) := by
          intro x hx
          rw [Set.uIoc_of_le (by linarith [hσ_lt K])] at hx
          have hx0 : 0 ≤ x := by linarith [hσ_ge K, hx.1]
          have h1s : (1 : ℂ) - star (⟨x, y⟩ : ℂ) = ⟨1 - x, y⟩ := by apply Complex.ext <;> simp
          have h1 := hbd₁ ⟨x, y⟩ hx0 hx.2
          have h2 := hbd₂ ⟨1 - x, y⟩ (by linarith [hx.2]) (by linarith [hx0])
          have hst := hstrip_k K ⟨x, y⟩ hx.1.le hx.2 hy.le
          have hinv : ‖c_pole * (⟨x, y⟩ - (1 : ℂ))⁻¹‖ ≤ 1 := by
            simp only [c_pole]; split_ifs
            · rw [one_mul, norm_inv]
              exact inv_le_one_of_one_le₀ (by
                have := Complex.abs_im_le_norm (⟨x, y⟩ - (1 : ℂ)); simp at this; linarith)
            · simp
          have hK_ge1 : (1 : ℝ) ≤ ((K : ℝ) + 10) ^ 2 := by
            have hK1 : (1 : ℝ) ≤ (K : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) K]
            nlinarith only [hK1]
          have hΛ_bd : ‖Λ_logDeriv_reg χ ⟨x, y⟩ - c_pole * (⟨x, y⟩ - (1 : ℂ))⁻¹‖ ≤
              (C_strip + 1) * ((K : ℝ) + 10) ^ 2 := by
            calc _ ≤ ‖Λ_logDeriv_reg χ ⟨x, y⟩‖ + ‖c_pole * (⟨x, y⟩ - (1 : ℂ))⁻¹‖ := norm_sub_le _ _
              _ ≤ C_strip * ((K : ℝ) + 10) ^ 2 + 1 := add_le_add hst.2.2 hinv
              _ ≤ (C_strip + 1) * ((K : ℝ) + 10) ^ 2 := by nlinarith only [hK_ge1]
          have hdiv1 : C₁ / (1 + |y|) ≤ C₁ * (2 : ℝ) ^ (-(K : ℝ)) := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv]
            exact div_le_div_of_nonneg_left hC₁_pos.le h2K_pos (by linarith)
          have hdiv2 : C₂ / (1 + |y|) ≤ C₂ := div_le_self hC₂_pos.le (by linarith [abs_nonneg y])
          rw [norm_mul, norm_mul, h1s, norm_star]
          calc _ ≤ (C₁ * (2 : ℝ) ^ (-(K : ℝ))) * C₂ * ((C_strip + 1) * ((K : ℝ) + 10) ^ 2) :=
                mul_le_mul (mul_le_mul (h1.trans hdiv1) (h2.trans hdiv2) (norm_nonneg _) (by positivity))
                  hΛ_bd (norm_nonneg _) (by positivity)
            _ = C₁ * C₂ * (C_strip + 1) * ((K : ℝ) + 10) ^ 2 * (2 : ℝ) ^ (-(K : ℝ)) := by ring
        calc ‖∫ x in σ K..2, _‖
            ≤ (C₁ * C₂ * (C_strip + 1) * ((K : ℝ) + 10) ^ 2 * (2 : ℝ) ^ (-(K : ℝ))) * |2 - σ K| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hbd_pt
          _ ≤ (C₁ * C₂ * (C_strip + 1) * ((K : ℝ) + 10) ^ 2 * (2 : ℝ) ^ (-(K : ℝ))) * 2 :=
              mul_le_mul_of_nonneg_left hlen (by positivity)
          _ = 2 * C₁ * C₂ * (C_strip + 1) * ((K : ℝ) + 10) ^ 2 * (2 : ℝ) ^ (-(K : ℝ)) := by ring
      dsimp only [H_right]
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, mul_one]
      have h2pi_ge1 : (1 : ℝ) ≤ ‖(2 * Real.pi : ℂ)‖ := by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [Real.two_le_pi]
      have hsq_le_cube : ((K : ℝ) + 10) ^ 2 ≤ ((K : ℝ) + 10) ^ 3 := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) K]
        nlinarith only [hK1]
      calc ‖(2 * Real.pi : ℂ)‖⁻¹ * ‖(∫ x in σ K..2, _) - (∫ x in σ K..2, _)‖
          ≤ 1 * (‖∫ x in σ K..2, _‖ + ‖∫ x in σ K..2, _‖) :=
            mul_le_mul (inv_le_one_of_one_le₀ h2pi_ge1) (norm_sub_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ 4 * C₁ * C₂ * (C_strip + 1) * ((K : ℝ) + 10) ^ 2 * (2 : ℝ) ^ (-(K : ℝ)) := by
            linarith [hedge ((2 : ℝ) ^ K) (abs_of_pos h2K_pos),
              hedge (-(2 : ℝ) ^ K) (by simp [abs_of_pos h2K_pos])]
        _ ≤ M * (((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ))) := by
            rw [show M * (((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ))) =
              (4 * C₁ * C₂ * (C_strip + 1)) * ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ)) by simp only [M]; ring]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq_le_cube (by positivity))
              (Real.rpow_nonneg (by norm_num) _)
    · simpa using tendsto_poly_cube_mul_two_neg_pow.const_mul M
  -- Limit 3: left horizontal edges `H_left P₁₂ K → 0`, `H_left P₂₁ K → 0`
  obtain ⟨C_a1, hCa1_pos, hab1⟩ := horizontal_abel_bounds hprim d₁ hc_pos hc_le hX
  obtain ⟨C_w, hCw_pos, hbd_w⟩ := hw.norm_H_mellin_le_strip 0 1
  have hlim_Hleft : Tendsto (fun K => H_left P₁₂ K) atTop (𝓝 0) ∧
      Tendsto (fun K => H_left P₂₁ K) atTop (𝓝 0) := by
    have hgen : ∀ (P : ℂ → ℂ),
        (∀ (K : ℕ) (x y : ℝ), 1 ≤ K → 1 / 2 ≤ x → x ≤ σ K → |y| = (2 : ℝ) ^ K →
          ‖P ⟨x, y⟩‖ ≤ C_a1 * C_w * ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ))) →
        Tendsto (fun K => H_left P K) atTop (𝓝 0) := by
      intro P hP
      let M : ℝ := 2 * C_a1 * C_w
      refine squeeze_zero_norm' (?_ : ∀ᶠ K in atTop,
        ‖H_left P K‖ ≤ M * (((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ)))) ?_
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
        have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
        have hlen : |σ K - 1 / 2| ≤ 1 := by
          rw [abs_of_nonneg (by linarith [hσ_ge K])]; linarith [hσ_lt K]
        have hedge : ∀ y : ℝ, |y| = (2 : ℝ) ^ K →
            ‖∫ x in (1 / 2 : ℝ)..σ K, P ⟨x, y⟩‖ ≤
              C_a1 * C_w * ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ)) := fun y hy => by
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x => P ⟨x, y⟩)
            (C := C_a1 * C_w * ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ)))
            (fun x hx => by
              rw [Set.uIoc_of_le (hσ_ge_half K)] at hx
              exact hP K x y hK hx.1.le hx.2 hy)
          calc ‖∫ x in (1 / 2 : ℝ)..σ K, P ⟨x, y⟩‖
              ≤ (C_a1 * C_w * ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ))) * |σ K - 1 / 2| := h1
            _ ≤ (C_a1 * C_w * ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ))) * 1 :=
                mul_le_mul_of_nonneg_left hlen (by positivity)
            _ = _ := mul_one _
        dsimp only [H_left]
        rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, mul_one]
        have h2pi_ge1 : (1 : ℝ) ≤ ‖(2 * Real.pi : ℂ)‖ := by
          rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          linarith [Real.two_le_pi]
        calc ‖(2 * Real.pi : ℂ)‖⁻¹ * ‖(∫ x in (1 / 2 : ℝ)..σ K, P ⟨x, (2 : ℝ) ^ K⟩) -
                (∫ x in (1 / 2 : ℝ)..σ K, P ⟨x, -(2 : ℝ) ^ K⟩)‖
            ≤ 1 * (‖∫ x in (1 / 2 : ℝ)..σ K, P ⟨x, (2 : ℝ) ^ K⟩‖ +
                ‖∫ x in (1 / 2 : ℝ)..σ K, P ⟨x, -(2 : ℝ) ^ K⟩‖) :=
              mul_le_mul (inv_le_one_of_one_le₀ h2pi_ge1) (norm_sub_le _ _) (norm_nonneg _) zero_le_one
          _ ≤ M * (((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ))) := by
              have hA := hedge ((2 : ℝ) ^ K) (abs_of_pos h2K_pos)
              have hB := hedge (-(2 : ℝ) ^ K) (by simp [abs_of_pos h2K_pos])
              simp only [M]; linarith
      · simpa using tendsto_poly_cube_mul_two_neg_pow.const_mul M
    constructor
    · refine hgen P₁₂ fun K x y hK hx1 hx2 hy => ?_
      have hb1 := hab1 K x y hK hx1 hx2 hy
      have h1s : (1 : ℂ) - star (⟨x, y⟩ : ℂ) = ⟨1 - x, y⟩ := by apply Complex.ext <;> simp
      have h2K_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have hpow_le1 : ((2 : ℝ) ^ K) ^ (-x) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h2K_ge1 (by linarith)
      have hdiv_w : C_w / (1 + |y|) ≤ C_w * (2 : ℝ) ^ (-(K : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hCw_pos.le h2K_pos (by linarith)
      have hsq_le : ((K : ℝ) + 10) ^ 2 ≤ ((K : ℝ) + 10) ^ 3 := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) K]
        nlinarith only [hK1]
      dsimp only [P₁₂]
      rw [h1s, norm_mul, norm_star]
      have hw1 := (hbd_w ⟨1 - x, y⟩ (by linarith [hσ_lt K]) (by linarith)).trans hdiv_w
      have hh1 : ‖h_carry χ d₁ ⟨x, y⟩‖ ≤ C_a1 * ((K : ℝ) + 10) ^ 2 := by
        calc ‖h_carry χ d₁ ⟨x, y⟩‖ ≤ C_a1 * ((K : ℝ) + 10) ^ 2 * ((2 : ℝ) ^ K) ^ (-x) := hb1.1
          _ ≤ C_a1 * ((K : ℝ) + 10) ^ 2 * 1 := mul_le_mul_of_nonneg_left hpow_le1 (by positivity)
          _ = C_a1 * ((K : ℝ) + 10) ^ 2 := mul_one _
      calc ‖h_carry χ d₁ ⟨x, y⟩‖ * ‖H_mellin w ⟨1 - x, y⟩‖
          ≤ (C_a1 * ((K : ℝ) + 10) ^ 2) * (C_w * (2 : ℝ) ^ (-(K : ℝ))) :=
            mul_le_mul hh1 hw1 (norm_nonneg _) (by positivity)
        _ = C_a1 * C_w * ((K : ℝ) + 10) ^ 2 * (2 : ℝ) ^ (-(K : ℝ)) := by ring
        _ ≤ C_a1 * C_w * ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by positivity))
              (Real.rpow_nonneg (by norm_num) _)
    · refine hgen P₂₁ fun K x y hK hx1 hx2 hy => ?_
      have hb1 := hab1 K x y hK hx1 hx2 hy
      have h2K_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have hpow_le1 : ((2 : ℝ) ^ K) ^ (x - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h2K_ge1 (by linarith [hσ_lt K])
      have hdiv_w : C_w / (1 + |y|) ≤ C_w * (2 : ℝ) ^ (-(K : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hCw_pos.le h2K_pos (by linarith)
      have hsq_le : ((K : ℝ) + 10) ^ 2 ≤ ((K : ℝ) + 10) ^ 3 := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) K]
        nlinarith only [hK1]
      dsimp only [P₂₁]
      rw [norm_mul]
      have hw1 := (hbd_w ⟨x, y⟩ (by linarith) (by linarith [hσ_lt K])).trans hdiv_w
      have hh1 : ‖h_carry_tilde χ d₁ ⟨x, y⟩‖ ≤ C_a1 * ((K : ℝ) + 10) ^ 2 := by
        calc ‖h_carry_tilde χ d₁ ⟨x, y⟩‖ ≤ C_a1 * ((K : ℝ) + 10) ^ 2 * ((2 : ℝ) ^ K) ^ (x - 1) := hb1.2.1
          _ ≤ C_a1 * ((K : ℝ) + 10) ^ 2 * 1 := mul_le_mul_of_nonneg_left hpow_le1 (by positivity)
          _ = C_a1 * ((K : ℝ) + 10) ^ 2 := mul_one _
      calc ‖H_mellin w ⟨x, y⟩‖ * ‖h_carry_tilde χ d₁ ⟨x, y⟩‖
          ≤ (C_w * (2 : ℝ) ^ (-(K : ℝ))) * (C_a1 * ((K : ℝ) + 10) ^ 2) :=
            mul_le_mul hw1 hh1 (norm_nonneg _) (by positivity)
        _ = C_a1 * C_w * ((K : ℝ) + 10) ^ 2 * (2 : ℝ) ^ (-(K : ℝ)) := by ring
        _ ≤ C_a1 * C_w * ((K : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(K : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by positivity))
              (Real.rpow_nonneg (by norm_num) _)
  have hpole_eq : (1 / 2 : ℂ) * (c_pole * G₁₂ 1 + star (c_pole * G₂₁ 1)) =
      if χ = 1 then (1 / 2 : ℂ) * (H_mellin f₁X 0 * star (H_mellin w 1) +
        H_mellin f₁X 1 * star (H_mellin w 0)) else 0 := by
    have h1s : (1 : ℂ) - star (1 : ℂ) = 0 := by simp
    simp only [c_pole, G₁₂, G₂₁, h1s]
    split_ifs
    · simp only [one_mul, star_mul', star_star]; ring
    · simp
  have hlim_rhs : Tendsto (fun K : ℕ =>
      ((1 / 2 : ℂ) * (c_pole * G₁₂ 1 + star (c_pole * G₂₁ 1)) +
        (1 / 2 : ℂ) * (V₂ F₁₂ K + star (V₂ F₂₁ K))) -
      (1 / 2 : ℂ) * (H_right F₁₂ K + star (H_right F₂₁ K) + H_left P₁₂ K + star (H_left P₂₁ K)))
      atTop
      (𝓝 (((1 / 2 : ℂ) * (c_pole * G₁₂ 1 + star (c_pole * G₂₁ 1)) +
        (1 / 2 : ℂ) * (I_mellin χ f₁X w + star (I_mellin χ w f₁X))) -
      (1 / 2 : ℂ) * (0 + star (0 : ℂ) + 0 + star (0 : ℂ)))) := by
    refine (tendsto_const_nhds.add ((hlim_V1.add (continuous_star.tendsto _ |>.comp hlim_V2)).const_mul _)).sub ?_
    refine (((((hlim_Hright (d₁.hstep X hX) hw).add
      (continuous_star.tendsto _ |>.comp (hlim_Hright hw (d₁.hstep X hX)))).add
      hlim_Hleft.1).add (continuous_star.tendsto _ |>.comp hlim_Hleft.2)).const_mul _)
  rw [hpole_eq] at hlim_rhs
  simp only [star_zero, add_zero, mul_zero, sub_zero] at hlim_rhs
  refine hlim_rhs.congr' ?_
  filter_upwards [eventually_ge_atTop k₀] with K hK
  rw [← hpole_eq]
  exact (halg K hK).symm

set_option maxHeartbeats 600000 in
/-- Unified uniform bound in `K ≥ k₀` on `‖staircaseInt σ k₀ K tailTestL‖` and
`‖staircaseInt σ k₀ K tailTestR‖` for all `X ≥ 2` and `k₀ ≤ K`. -/
lemma norm_staircaseInt_tailTest_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {f₁ w : ℝ → ℂ} (d₁ : CarryFactorData χ f₁) (hw : IsStepProfile w)
    {c C_strip : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 4) (hC_pos : 0 < C_strip)
    (hstrip : ∀ s : ℂ, 1 - c / Real.log (2 + |s.im|) ≤ s.re → s.re ≤ 2 →
      F_char χ s ≠ 0 ∧ DifferentiableAt ℂ (Λ_logDeriv_reg χ) s ∧
      ‖Λ_logDeriv_reg χ s‖ ≤ C_strip * (Real.log (2 + |s.im|)) ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (k₀ K : ℕ), 2 ≤ X → k₀ ≤ K →
      let σ : ℕ → ℝ := fun k => 1 - c / ((k : ℝ) + 10)
      let tailTestL : ℂ → ℂ := fun s => T_tail f₁ X s * star (H_mellin w (1 - star s)) * Λ_logDeriv χ s
      let tailTestR : ℂ → ℂ := fun s => H_mellin w s * star (T_tail f₁ X (1 - star s)) * Λ_logDeriv χ s
      ‖staircaseInt σ k₀ K tailTestL‖ ≤
        C * (((k₀ : ℝ) + 10) ^ 3 * X ^ (-(c / ((k₀ : ℝ) + 10))) + (2 : ℝ) ^ (-(k₀ : ℝ) / 4)) ∧
      ‖staircaseInt σ k₀ K tailTestR‖ ≤
        C * (((k₀ : ℝ) + 10) ^ 3 * X ^ (-(c / ((k₀ : ℝ) + 10))) + (2 : ℝ) ^ (-(k₀ : ℝ) / 4)) := by
  have hB1_pos : 0 < d₁.B := d₁.hB_pos
  obtain ⟨C_w, hCw_pos, hbd_w⟩ := hw.norm_H_mellin_le_strip 0 1
  obtain ⟨hΛ_v, hΛ_h⟩ := norm_Λ_logDeriv_staircase_le χ hc_pos hc_le hC_pos hstrip
  obtain ⟨C_poly, hCpoly_pos, hpoly⟩ := poly_cube_le_two_pow (δ := 1 / 4) (by norm_num)
  let σ : ℕ → ℝ := fun k => 1 - c / ((k : ℝ) + 10)
  let δ : ℕ → ℝ := fun k => c / ((k : ℝ) + 10)
  have hδ_pos : ∀ k, 0 < δ k := fun k => by simp only [δ]; positivity
  have hσ_ge : ∀ k, 3 / 4 ≤ σ k := fun k => by
    simp only [σ]
    have : c / ((k : ℝ) + 10) ≤ 1 / 4 := by
      calc c / ((k : ℝ) + 10) ≤ (1 / 4) / 1 :=
            div_le_div₀ (by norm_num) hc_le zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
        _ = 1 / 4 := div_one _
    linarith
  have hσ_lt : ∀ k, σ k < 1 := fun k => by simp only [σ]; linarith [hδ_pos k]
  have hσ_mono : ∀ k, σ k ≤ σ (k + 1) := fun k => by
    simp only [σ]
    have := div_le_div_of_nonneg_left hc_pos.le (show 0 < (k : ℝ) + 10 by positivity)
      (show (k : ℝ) + 10 ≤ ((k + 1 : ℕ) : ℝ) + 10 by push_cast; linarith)
    linarith
  let C_Λ : ℝ := C_strip + 1 / c
  have hCΛ_pos : 0 < C_Λ := by positivity
  let r : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  let C_cent : ℝ := C_Λ * (C_w ^ 2 + Real.pi / c * d₁.B ^ 2)
  let C_out_v : ℝ := C_Λ * (C_w ^ 2 + Real.pi / c * d₁.B ^ 2)
  let C_out_h : ℝ := 4 * C_w * d₁.B * C_Λ
  let C : ℝ := max C_cent ((2 * C_out_v + 2 * C_out_h) * C_poly / (1 - r))
  -- Core unified bound for any `F : ℂ → ℂ` with `(α_fn, β_fn)` = either `(id, 1 - ·)` or `(1 - ·, id)`
  have hcore : ∀ (X : ℝ) (k₀ K : ℕ) (hX : 2 ≤ X) (hK : k₀ ≤ K)
      (F : ℂ → ℂ) (α_fn β_fn : ℝ → ℝ),
      (∀ (k : ℕ) (x : ℝ), σ k ≤ x → x ≤ σ k → δ k ≤ α_fn x ∧ 0 ≤ β_fn x ∧ β_fn x ≤ 1) →
      (∀ (k : ℕ) (x : ℝ), 1 ≤ k → σ (k - 1) ≤ x → x ≤ σ k → δ k ≤ α_fn x ∧ 0 ≤ β_fn x ∧ β_fn x ≤ 1) →
      (∀ (x y : ℝ), 0 < x → x < 1 →
        ‖F ⟨x, y⟩‖ = ‖T_tail f₁ X ⟨α_fn x, y⟩‖ * ‖H_mellin w ⟨β_fn x, y⟩‖ * ‖Λ_logDeriv χ ⟨x, y⟩‖) →
      (∀ (k : ℕ) (t : ℝ), |t| ≤ (2 : ℝ) ^ k → ContinuousAt (fun u : ℝ => F ⟨σ k, u⟩) t) →
      ‖staircaseInt σ k₀ K F‖ ≤
        C * (((k₀ : ℝ) + 10) ^ 3 * X ^ (-δ k₀) + (2 : ℝ) ^ (-(k₀ : ℝ) / 4)) := by
    intro X k₀ K hX hK F α_fn β_fn hαβ_v hαβ_h hF_norm hF_cont
    have hX_pos : 0 < X := by linarith
    have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    -- Central segment `[-2^{k₀}, 2^{k₀}]`
    have hcent : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -(2 : ℝ) ^ k₀..(2 : ℝ) ^ k₀, F ⟨σ k₀, t⟩‖ ≤
        C_cent * ((k₀ : ℝ) + 10) ^ 3 * X ^ (-δ k₀) := by
      have hT_pos : (0 : ℝ) < (2 : ℝ) ^ k₀ := by positivity
      have hT_le : -(2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ k₀ := by linarith
      rw [intervalIntegral.integral_of_le hT_le, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      obtain ⟨hα0, hβ0, hβ1⟩ := hαβ_v k₀ (σ k₀) le_rfl le_rfl
      have hα_pos : 0 < α_fn (σ k₀) := lt_of_lt_of_le (hδ_pos k₀) hα0
      have hpT := plancherel_T_tail_le (α_fn (σ k₀)) hX_pos hα_pos d₁.hmeas (fun u _ => d₁.hbd u)
      have hpW := stepProfile_L2_central_le hw hCw_pos hbd_w hβ0 hβ1 hT_pos
      let S := Ioc (-(2 : ℝ) ^ k₀) ((2 : ℝ) ^ k₀)
      have hmeasF : AEStronglyMeasurable (fun t : ℝ => F ⟨σ k₀, t⟩) (volume.restrict S) :=
        (ContinuousOn.aestronglyMeasurable (fun t ht => (hF_cont k₀ t (abs_le.mpr ⟨ht.1.le, ht.2⟩)).continuousWithinAt)
          measurableSet_Ioc)
      have hle_pt : ∀ t ∈ S, ‖F ⟨σ k₀, t⟩‖ ≤
          (C_Λ * ((k₀ : ℝ) + 10) ^ 2 * ‖H_mellin w ⟨β_fn (σ k₀), t⟩‖) * ‖T_tail f₁ X ⟨α_fn (σ k₀), t⟩‖ := by
        intro t ht
        rw [hF_norm (σ k₀) t (by linarith [hσ_ge k₀]) (hσ_lt k₀)]
        have hΛ := (hΛ_v k₀ t (abs_le.mpr ⟨ht.1.le, ht.2⟩)).1
        have h1 : ‖T_tail f₁ X ⟨α_fn (σ k₀), t⟩‖ * ‖H_mellin w ⟨β_fn (σ k₀), t⟩‖ * ‖Λ_logDeriv χ ⟨σ k₀, t⟩‖ ≤
            ‖T_tail f₁ X ⟨α_fn (σ k₀), t⟩‖ * ‖H_mellin w ⟨β_fn (σ k₀), t⟩‖ * (C_Λ * ((k₀ : ℝ) + 10) ^ 2) :=
          mul_le_mul_of_nonneg_left hΛ (by positivity)
        linarith
      have hW_eq : (fun t : ℝ => (C_Λ * ((k₀ : ℝ) + 10) ^ 2 * ‖H_mellin w ⟨β_fn (σ k₀), t⟩‖) ^ 2) =
          fun t => (C_Λ * ((k₀ : ℝ) + 10) ^ 2) ^ 2 * ‖H_mellin w ⟨β_fn (σ k₀), t⟩‖ ^ 2 := by ext t; ring
      have hW_int : IntegrableOn (fun t : ℝ => (C_Λ * ((k₀ : ℝ) + 10) ^ 2 * ‖H_mellin w ⟨β_fn (σ k₀), t⟩‖) ^ 2) S := by
        rw [hW_eq]; exact hpW.1.const_mul ((C_Λ * ((k₀ : ℝ) + 10) ^ 2) ^ 2)
      have hW_bd : ∫ t in S, (C_Λ * ((k₀ : ℝ) + 10) ^ 2 * ‖H_mellin w ⟨β_fn (σ k₀), t⟩‖) ^ 2 ≤
          (C_Λ * ((k₀ : ℝ) + 10) ^ 2) ^ 2 * (2 * C_w ^ 2) := by
        rw [hW_eq, integral_const_mul]
        exact mul_le_mul_of_nonneg_left hpW.2 (sq_nonneg _)
      have hT_bd : ∫ t in S, ‖T_tail f₁ X ⟨α_fn (σ k₀), t⟩‖ ^ 2 ≤
          (Real.pi / c * d₁.B ^ 2) * ((k₀ : ℝ) + 10) * X ^ (-2 * δ k₀) := by
        have hset := (setIntegral_le_integral (s := S) hpT.1 (Eventually.of_forall fun _ => sq_nonneg _)).trans hpT.2
        have hdiv : Real.pi / α_fn (σ k₀) ≤ Real.pi / δ k₀ :=
          div_le_div_of_nonneg_left Real.pi_pos.le (hδ_pos k₀) hα0
        have hXpow : X ^ (-2 * α_fn (σ k₀)) ≤ X ^ (-2 * δ k₀) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        calc _ ≤ (Real.pi / α_fn (σ k₀)) * d₁.B ^ 2 * X ^ (-2 * α_fn (σ k₀)) := hset
          _ ≤ (Real.pi / δ k₀) * d₁.B ^ 2 * X ^ (-2 * δ k₀) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)) hXpow
                (Real.rpow_nonneg hX_pos.le _) (by positivity)
          _ = (Real.pi / c * d₁.B ^ 2) * ((k₀ : ℝ) + 10) * X ^ (-2 * δ k₀) := by simp only [δ, div_div_eq_mul_div]; ring
      let lam : ℝ := (C_Λ * ((k₀ : ℝ) + 10) ^ 2)⁻¹ * X ^ (-δ k₀)
      have hlam : 0 < lam := by positivity
      have hamgm := norm_integral_le_amgm_of_le hlam measurableSet_Ioc hmeasF hle_pt
        hW_int hpT.1.integrableOn hW_bd hT_bd
      have hne : C_Λ * ((k₀ : ℝ) + 10) ^ 2 ≠ 0 := by positivity
      have hXpow_ne : X ^ (-δ k₀) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
      have hpow_comb : (X ^ (-δ k₀))⁻¹ * X ^ (-2 * δ k₀) = X ^ (-δ k₀) := by
        rw [← Real.rpow_neg hX_pos.le, ← Real.rpow_add hX_pos]; congr 1; ring
      have ht1 : (lam / 2) * ((C_Λ * ((k₀ : ℝ) + 10) ^ 2) ^ 2 * (2 * C_w ^ 2)) =
          C_Λ * ((k₀ : ℝ) + 10) ^ 2 * C_w ^ 2 * X ^ (-δ k₀) := by
        simp only [lam]; field_simp [hne]
      have ht2 : (1 / (2 * lam)) * ((Real.pi / c * d₁.B ^ 2) * ((k₀ : ℝ) + 10) * X ^ (-2 * δ k₀)) =
          (1 / 2) * C_Λ * ((k₀ : ℝ) + 10) ^ 3 * (Real.pi / c * d₁.B ^ 2) * X ^ (-δ k₀) := by
        simp only [lam]
        calc (1 / (2 * ((C_Λ * ((k₀ : ℝ) + 10) ^ 2)⁻¹ * X ^ (-δ k₀)))) *
                ((Real.pi / c * d₁.B ^ 2) * ((k₀ : ℝ) + 10) * X ^ (-2 * δ k₀))
            = (1 / 2) * (C_Λ * ((k₀ : ℝ) + 10) ^ 2) * ((Real.pi / c * d₁.B ^ 2) * ((k₀ : ℝ) + 10)) *
                ((X ^ (-δ k₀))⁻¹ * X ^ (-2 * δ k₀)) := by field_simp [hne, hXpow_ne]
          _ = _ := by rw [hpow_comb]; ring
      rw [ht1, ht2] at hamgm
      have hk_sq_le : ((k₀ : ℝ) + 10) ^ 2 ≤ ((k₀ : ℝ) + 10) ^ 3 := by
        have hk1R : (1 : ℝ) ≤ (k₀ : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) k₀]
        nlinarith only [hk1R]
      calc (2 * Real.pi)⁻¹ * ‖∫ t in S, F ⟨σ k₀, t⟩‖
          ≤ 1 * (C_Λ * ((k₀ : ℝ) + 10) ^ 2 * C_w ^ 2 * X ^ (-δ k₀) +
              (1 / 2) * C_Λ * ((k₀ : ℝ) + 10) ^ 3 * (Real.pi / c * d₁.B ^ 2) * X ^ (-δ k₀)) :=
            mul_le_mul (inv_le_one_of_one_le₀ h2pi_ge1) hamgm (norm_nonneg _) zero_le_one
        _ ≤ C_cent * ((k₀ : ℝ) + 10) ^ 3 * X ^ (-δ k₀) := by
            rw [one_mul]
            have hnn1 : 0 ≤ C_Λ * C_w ^ 2 * X ^ (-δ k₀) := by positivity
            have hnn2 : 0 ≤ C_Λ * ((k₀ : ℝ) + 10) ^ 3 * (Real.pi / c * d₁.B ^ 2) * X ^ (-δ k₀) := by positivity
            have hA : C_Λ * ((k₀ : ℝ) + 10) ^ 2 * C_w ^ 2 * X ^ (-δ k₀) ≤
                C_Λ * ((k₀ : ℝ) + 10) ^ 3 * C_w ^ 2 * X ^ (-δ k₀) := by nlinarith only [hk_sq_le, hnn1]
            simp only [C_cent]; linarith only [hA, hnn2]
    -- Outer segments `k ∈ Ioc k₀ K`
    have houter_k : ∀ k ∈ Finset.Ioc k₀ K,
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k, F ⟨σ k, t⟩) +
         ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1), F ⟨σ k, t⟩) +
         ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, F ⟨x, (2 : ℝ) ^ (k - 1)⟩) -
         ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, F ⟨x, -(2 : ℝ) ^ (k - 1)⟩)‖ ≤
        (2 * C_out_v + 2 * C_out_h) * C_poly * r ^ k := by
      intro k hk
      have hk_gt : k₀ < k := (Finset.mem_Ioc.mp hk).1
      have hk1 : 1 ≤ k := by omega
      have hpow_le : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
      have h2km1_eq : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k : ℝ) / 2 := by
        have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        rw [Real.rpow_natCast]; linarith
      -- Outer vertical segment
      have hvert_seg : ∀ (a b : ℝ), a ≤ b →
          (∀ t ∈ Ioc a b, (2 : ℝ) ^ (k - 1) ≤ |t| ∧ |t| ≤ (2 : ℝ) ^ k) →
          b - a = (2 : ℝ) ^ (k - 1) →
          ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in a..b, F ⟨σ k, t⟩‖ ≤
            C_out_v * ((k : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
        intro a b hab hrange hlen
        rw [intervalIntegral.integral_of_le hab, norm_mul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        obtain ⟨hα0, hβ0, hβ1⟩ := hαβ_v k (σ k) le_rfl le_rfl
        have hα_pos : 0 < α_fn (σ k) := lt_of_lt_of_le (hδ_pos k) hα0
        have hpT := plancherel_T_tail_le (α_fn (σ k)) hX_pos hα_pos d₁.hmeas (fun u _ => d₁.hbd u)
        have hpW := stepProfile_L2_dyadic_le hw hCw_pos hbd_w hβ0 hβ1 hk1 hab hlen (fun t ht => (hrange t ht).1)
        have hmeasF : AEStronglyMeasurable (fun t : ℝ => F ⟨σ k, t⟩) (volume.restrict (Ioc a b)) :=
          ContinuousOn.aestronglyMeasurable (fun t ht => (hF_cont k t (hrange t ht).2).continuousWithinAt)
            measurableSet_Ioc
        have hle_pt : ∀ t ∈ Ioc a b, ‖F ⟨σ k, t⟩‖ ≤
            (C_Λ * ((k : ℝ) + 10) ^ 2 * ‖H_mellin w ⟨β_fn (σ k), t⟩‖) * ‖T_tail f₁ X ⟨α_fn (σ k), t⟩‖ := by
          intro t ht
          rw [hF_norm (σ k) t (by linarith [hσ_ge k]) (hσ_lt k)]
          have hΛ := (hΛ_v k t (hrange t ht).2).1
          have h1 := mul_le_mul_of_nonneg_left hΛ
            (mul_nonneg (norm_nonneg (T_tail f₁ X ⟨α_fn (σ k), t⟩)) (norm_nonneg (H_mellin w ⟨β_fn (σ k), t⟩)))
          linarith
        have hW_eq : (fun t : ℝ => (C_Λ * ((k : ℝ) + 10) ^ 2 * ‖H_mellin w ⟨β_fn (σ k), t⟩‖) ^ 2) =
            fun t => (C_Λ * ((k : ℝ) + 10) ^ 2) ^ 2 * ‖H_mellin w ⟨β_fn (σ k), t⟩‖ ^ 2 := by ext t; ring
        have hW_int : IntegrableOn (fun t : ℝ => (C_Λ * ((k : ℝ) + 10) ^ 2 * ‖H_mellin w ⟨β_fn (σ k), t⟩‖) ^ 2) (Ioc a b) := by
          rw [hW_eq]; exact hpW.1.const_mul ((C_Λ * ((k : ℝ) + 10) ^ 2) ^ 2)
        have hW_bd : ∫ t in Ioc a b, (C_Λ * ((k : ℝ) + 10) ^ 2 * ‖H_mellin w ⟨β_fn (σ k), t⟩‖) ^ 2 ≤
            (C_Λ * ((k : ℝ) + 10) ^ 2) ^ 2 * (2 * C_w ^ 2 * (2 : ℝ) ^ (-(k : ℝ))) := by
          rw [hW_eq, integral_const_mul]
          exact mul_le_mul_of_nonneg_left hpW.2 (sq_nonneg _)
        have hT_bd : ∫ t in Ioc a b, ‖T_tail f₁ X ⟨α_fn (σ k), t⟩‖ ^ 2 ≤
            (Real.pi / c * d₁.B ^ 2) * ((k : ℝ) + 10) := by
          have hset := (setIntegral_le_integral (s := Ioc a b) hpT.1 (Eventually.of_forall fun _ => sq_nonneg _)).trans hpT.2
          have hdiv : Real.pi / α_fn (σ k) ≤ Real.pi / δ k :=
            div_le_div_of_nonneg_left Real.pi_pos.le (hδ_pos k) hα0
          have hXpow : X ^ (-2 * α_fn (σ k)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
          calc _ ≤ (Real.pi / α_fn (σ k)) * d₁.B ^ 2 * X ^ (-2 * α_fn (σ k)) := hset
            _ ≤ (Real.pi / δ k) * d₁.B ^ 2 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)) hXpow
                  (Real.rpow_nonneg hX_pos.le _) (by positivity)
            _ = (Real.pi / c * d₁.B ^ 2) * ((k : ℝ) + 10) := by simp only [δ, div_div_eq_mul_div]; ring
        let lam : ℝ := (C_Λ * ((k : ℝ) + 10) ^ 2)⁻¹ * (2 : ℝ) ^ ((k : ℝ) / 2)
        have hlam : 0 < lam := by positivity
        have hamgm := norm_integral_le_amgm_of_le hlam measurableSet_Ioc hmeasF hle_pt
          hW_int hpT.1.integrableOn hW_bd hT_bd
        have hne : C_Λ * ((k : ℝ) + 10) ^ 2 ≠ 0 := by positivity
        have h2k_ne : (2 : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have hp1 : (2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ (-(k : ℝ)) = (2 : ℝ) ^ (-(k : ℝ) / 2) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        have hp2 : ((2 : ℝ) ^ ((k : ℝ) / 2))⁻¹ = (2 : ℝ) ^ (-(k : ℝ) / 2) := by
          rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
        have ht1 : (lam / 2) * ((C_Λ * ((k : ℝ) + 10) ^ 2) ^ 2 * (2 * C_w ^ 2 * (2 : ℝ) ^ (-(k : ℝ)))) =
            C_Λ * ((k : ℝ) + 10) ^ 2 * C_w ^ 2 * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
          simp only [lam]
          calc ((C_Λ * ((k : ℝ) + 10) ^ 2)⁻¹ * (2 : ℝ) ^ ((k : ℝ) / 2) / 2) *
                  ((C_Λ * ((k : ℝ) + 10) ^ 2) ^ 2 * (2 * C_w ^ 2 * (2 : ℝ) ^ (-(k : ℝ))))
              = ((C_Λ * ((k : ℝ) + 10) ^ 2)⁻¹ * (C_Λ * ((k : ℝ) + 10) ^ 2) ^ 2) * C_w ^ 2 *
                  ((2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ (-(k : ℝ))) := by ring
            _ = _ := by rw [hp1]; field_simp [hne]
        have ht2 : (1 / (2 * lam)) * ((Real.pi / c * d₁.B ^ 2) * ((k : ℝ) + 10)) =
            (1 / 2) * C_Λ * ((k : ℝ) + 10) ^ 3 * (Real.pi / c * d₁.B ^ 2) * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
          simp only [lam]
          calc (1 / (2 * ((C_Λ * ((k : ℝ) + 10) ^ 2)⁻¹ * (2 : ℝ) ^ ((k : ℝ) / 2)))) *
                  ((Real.pi / c * d₁.B ^ 2) * ((k : ℝ) + 10))
              = (1 / 2) * (C_Λ * ((k : ℝ) + 10) ^ 2) * ((Real.pi / c * d₁.B ^ 2) * ((k : ℝ) + 10)) *
                  ((2 : ℝ) ^ ((k : ℝ) / 2))⁻¹ := by field_simp [hne, h2k_ne]
            _ = _ := by rw [hp2]; ring
        rw [ht1, ht2] at hamgm
        have hk_sq_le : ((k : ℝ) + 10) ^ 2 ≤ ((k : ℝ) + 10) ^ 3 := by
          have hk1R : (1 : ℝ) ≤ (k : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          nlinarith only [hk1R]
        calc (2 * Real.pi)⁻¹ * ‖∫ t in Ioc a b, F ⟨σ k, t⟩‖
            ≤ 1 * (C_Λ * ((k : ℝ) + 10) ^ 2 * C_w ^ 2 * (2 : ℝ) ^ (-(k : ℝ) / 2) +
                (1 / 2) * C_Λ * ((k : ℝ) + 10) ^ 3 * (Real.pi / c * d₁.B ^ 2) * (2 : ℝ) ^ (-(k : ℝ) / 2)) :=
              mul_le_mul (inv_le_one_of_one_le₀ h2pi_ge1) hamgm (norm_nonneg _) zero_le_one
          _ ≤ C_out_v * ((k : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
              rw [one_mul]
              have hnn1 : 0 ≤ C_Λ * C_w ^ 2 * (2 : ℝ) ^ (-(k : ℝ) / 2) := by positivity
              have hnn2 : 0 ≤ C_Λ * ((k : ℝ) + 10) ^ 3 * (Real.pi / c * d₁.B ^ 2) * (2 : ℝ) ^ (-(k : ℝ) / 2) := by positivity
              have hA : C_Λ * ((k : ℝ) + 10) ^ 2 * C_w ^ 2 * (2 : ℝ) ^ (-(k : ℝ) / 2) ≤
                  C_Λ * ((k : ℝ) + 10) ^ 3 * C_w ^ 2 * (2 : ℝ) ^ (-(k : ℝ) / 2) := by nlinarith only [hk_sq_le, hnn1]
              simp only [C_out_v]; linarith only [hA, hnn2]
      -- Outer horizontal step at `y = ±2^(k - 1)`
      have hhoriz_seg : ∀ y : ℝ, |y| = (2 : ℝ) ^ (k - 1) →
          ‖((2 * Real.pi : ℂ) * I)⁻¹ * ∫ x in σ (k - 1)..σ k, F ⟨x, y⟩‖ ≤
            C_out_h * ((k : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
        intro y hy
        have hσ_le : σ (k - 1) ≤ σ k := by
          have := hσ_mono (k - 1); rwa [Nat.sub_add_cancel hk1] at this
        have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 + 10 := by linarith only [hk1R]
        have hstep_len : |σ k - σ (k - 1)| = c / (((k : ℝ) - 1 + 10) * ((k : ℝ) + 10)) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hσ_le)]
          simp only [σ, Nat.cast_sub hk1, Nat.cast_one]
          field_simp [hkm1_pos.ne', show (k : ℝ) + 10 ≠ 0 by positivity]; ring
        have hstep_prod : |σ k - σ (k - 1)| * (C_Λ * ((k : ℝ) + 10) ^ 2) ≤ 2 * c * C_Λ := by
          rw [hstep_len]
          have hrat : (k : ℝ) + 10 ≤ 2 * ((k : ℝ) - 1 + 10) := by linarith only [hk1R]
          calc c / (((k : ℝ) - 1 + 10) * ((k : ℝ) + 10)) * (C_Λ * ((k : ℝ) + 10) ^ 2)
              = c * C_Λ * (((k : ℝ) + 10) / ((k : ℝ) - 1 + 10)) := by
                field_simp [hkm1_pos.ne', show (k : ℝ) + 10 ≠ 0 by positivity]
            _ ≤ c * C_Λ * 2 :=
                mul_le_mul_of_nonneg_left ((div_le_iff₀ hkm1_pos).mpr (by linarith only [hrat])) (by positivity)
            _ = 2 * c * C_Λ := by ring
        have hpt : ∀ x ∈ Set.uIoc (σ (k - 1)) (σ k),
            ‖F ⟨x, y⟩‖ ≤
              ((d₁.B / c) * ((k : ℝ) + 10)) * (2 * C_w * (2 : ℝ) ^ (-(k : ℝ) / 2)) *
                (C_Λ * ((k : ℝ) + 10) ^ 2) := by
          intro x hx
          rw [Set.uIoc_of_le hσ_le] at hx
          obtain ⟨hα0, hβ0, hβ1⟩ := hαβ_h k x hk1 hx.1.le hx.2
          have hx0 : 0 < x := by linarith [hσ_ge (k - 1), hx.1]
          have hx1 : x < 1 := lt_of_le_of_lt hx.2 (hσ_lt k)
          rw [hF_norm x y hx0 hx1]
          have hT_bd : ‖T_tail f₁ X ⟨α_fn x, y⟩‖ ≤ (d₁.B / c) * ((k : ℝ) + 10) := by
            have h1 := norm_T_tail_le d₁ hX_pos (s := ⟨α_fn x, y⟩) (lt_of_lt_of_le (hδ_pos k) hα0)
            have hXpow : X ^ (-α_fn x) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hδ_pos k])
            calc ‖T_tail f₁ X ⟨α_fn x, y⟩‖ ≤ d₁.B * 1 / δ k :=
                  h1.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hXpow hB1_pos.le)
                    (hδ_pos k) hα0)
              _ = (d₁.B / c) * ((k : ℝ) + 10) := by simp only [δ, div_div_eq_mul_div]; ring
          have hW_bd : ‖H_mellin w ⟨β_fn x, y⟩‖ ≤ 2 * C_w * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
            have h1 := (hbd_w ⟨β_fn x, y⟩ hβ0 hβ1).trans
              (div_le_div_of_nonneg_left hCw_pos.le hpow_pos (by linarith [hy]))
            have hpow_le_half : (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (-(k : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
            calc ‖H_mellin w ⟨β_fn x, y⟩‖ ≤ C_w / ((2 : ℝ) ^ (k : ℝ) / 2) := by rwa [← h2km1_eq]
              _ = 2 * C_w * (2 : ℝ) ^ (-(k : ℝ)) := by
                  rw [Real.rpow_neg (by norm_num), div_div_eq_mul_div, div_eq_mul_inv]; ring
              _ ≤ 2 * C_w * (2 : ℝ) ^ (-(k : ℝ) / 2) :=
                  mul_le_mul_of_nonneg_left hpow_le_half (by positivity)
          have hΛ_bd := hΛ_h k x y hk1 hx.1.le hx.2 hy
          exact mul_le_mul (mul_le_mul hT_bd hW_bd (norm_nonneg _) (by positivity))
            hΛ_bd (norm_nonneg _) (by positivity)
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, mul_one]
        have h2piC : (1 : ℝ) ≤ ‖(2 * Real.pi : ℂ)‖ := by
          rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          linarith [Real.two_le_pi]
        have hk1_cube : (k : ℝ) + 10 ≤ ((k : ℝ) + 10) ^ 3 := by
          have hk10 : (1 : ℝ) ≤ (k : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          calc (k : ℝ) + 10 = ((k : ℝ) + 10) * 1 := (mul_one _).symm
            _ ≤ ((k : ℝ) + 10) * ((k : ℝ) + 10) ^ 2 :=
                mul_le_mul_of_nonneg_left (by nlinarith only [hk10]) (by linarith only [hk10])
            _ = ((k : ℝ) + 10) ^ 3 := by ring
        calc ‖(2 * Real.pi : ℂ)‖⁻¹ * ‖∫ x in σ (k - 1)..σ k, F ⟨x, y⟩‖
            ≤ 1 * (((d₁.B / c) * ((k : ℝ) + 10)) * (2 * C_w * (2 : ℝ) ^ (-(k : ℝ) / 2)) *
                (|σ k - σ (k - 1)| * (C_Λ * ((k : ℝ) + 10) ^ 2))) := by
              refine mul_le_mul (inv_le_one_of_one_le₀ h2piC) ?_ (norm_nonneg _) zero_le_one
              calc _ ≤ _ * |σ k - σ (k - 1)| := hint
                _ = _ := by ring
          _ ≤ ((d₁.B / c) * ((k : ℝ) + 10)) * (2 * C_w * (2 : ℝ) ^ (-(k : ℝ) / 2)) * (2 * c * C_Λ) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hstep_prod (by positivity)
          _ = C_out_h * ((k : ℝ) + 10) * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
              simp only [C_out_h]; field_simp [hc_pos.ne']; ring
          _ ≤ C_out_h * ((k : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(k : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk1_cube (by positivity))
                (Real.rpow_nonneg (by norm_num) _)
      have hv_pos := hvert_seg ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) hpow_le
        (fun t ht => by rw [abs_of_pos (hpow_pos.trans ht.1)]; exact ⟨ht.1.le, ht.2⟩)
        (by rw [h2km1_eq, Real.rpow_natCast]; ring)
      have hv_neg := hvert_seg (-(2 : ℝ) ^ k) (-(2 : ℝ) ^ (k - 1)) (by linarith)
        (fun t ht => by rw [abs_of_neg (lt_of_le_of_lt ht.2 (by linarith))]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        (by rw [h2km1_eq, Real.rpow_natCast]; ring)
      have hh_pos := hhoriz_seg ((2 : ℝ) ^ (k - 1)) (abs_of_pos hpow_pos)
      have hh_neg := hhoriz_seg (-(2 : ℝ) ^ (k - 1)) (by simp [abs_of_pos hpow_pos])
      have habsorb : ((k : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ C_poly * r ^ k := by
        calc ((k : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(k : ℝ) / 2)
            ≤ (C_poly * (2 : ℝ) ^ ((1 / 4 : ℝ) * (k : ℝ))) * (2 : ℝ) ^ (-(k : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right (hpoly k) (Real.rpow_nonneg (by norm_num) _)
          _ = C_poly * r ^ k := by
              simp only [r]
              rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
              congr 2; ring
      have htri : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k, F ⟨σ k, t⟩) +
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1), F ⟨σ k, t⟩) +
          ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, F ⟨x, (2 : ℝ) ^ (k - 1)⟩) -
          ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, F ⟨x, -(2 : ℝ) ^ (k - 1)⟩)‖ ≤
          (2 * C_out_v + 2 * C_out_h) * (((k : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(k : ℝ) / 2)) := by
        have h1 := norm_sub_le
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k, F ⟨σ k, t⟩) +
           ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1), F ⟨σ k, t⟩) +
           ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, F ⟨x, (2 : ℝ) ^ (k - 1)⟩))
          (((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, F ⟨x, -(2 : ℝ) ^ (k - 1)⟩))
        have h2 := norm_add_le
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k, F ⟨σ k, t⟩) +
           ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1), F ⟨σ k, t⟩))
          (((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, F ⟨x, (2 : ℝ) ^ (k - 1)⟩))
        have h3 := norm_add_le
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k, F ⟨σ k, t⟩))
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1), F ⟨σ k, t⟩))
        linarith only [h1, h2, h3, hv_pos, hv_neg, hh_pos, hh_neg]
      exact htri.trans (by
        calc (2 * C_out_v + 2 * C_out_h) * (((k : ℝ) + 10) ^ 3 * (2 : ℝ) ^ (-(k : ℝ) / 2))
            ≤ (2 * C_out_v + 2 * C_out_h) * (C_poly * r ^ k) :=
              mul_le_mul_of_nonneg_left habsorb (by positivity)
          _ = (2 * C_out_v + 2 * C_out_h) * C_poly * r ^ k := by ring)
    have hrk0 : r ^ (k₀ + 1) ≤ (2 : ℝ) ^ (-(k₀ : ℝ) / 4) := by
      have h1 : r ^ (k₀ + 1) ≤ r ^ k₀ := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr0 _) hr1.le
      have h2 : r ^ k₀ = (2 : ℝ) ^ (-(k₀ : ℝ) / 4) := by
        simp only [r]
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      exact h1.trans h2.le
    have hout_sum : ‖∑ k ∈ Finset.Ioc k₀ K, (
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (2 : ℝ) ^ (k - 1)..(2 : ℝ) ^ k, F ⟨σ k, t⟩) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -(2 : ℝ) ^ k..-(2 : ℝ) ^ (k - 1), F ⟨σ k, t⟩) +
        ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, F ⟨x, (2 : ℝ) ^ (k - 1)⟩) -
        ((2 * Real.pi : ℂ) * I)⁻¹ * (∫ x in σ (k - 1)..σ k, F ⟨x, -(2 : ℝ) ^ (k - 1)⟩))‖ ≤
        ((2 * C_out_v + 2 * C_out_h) * C_poly / (1 - r)) * (2 : ℝ) ^ (-(k₀ : ℝ) / 4) := by
      calc _ ≤ ∑ k ∈ Finset.Ioc k₀ K, ((2 * C_out_v + 2 * C_out_h) * C_poly * r ^ k) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum houter_k)
        _ = ((2 * C_out_v + 2 * C_out_h) * C_poly) * ∑ k ∈ Finset.Ioc k₀ K, r ^ k := by
            rw [← Finset.mul_sum]
        _ ≤ ((2 * C_out_v + 2 * C_out_h) * C_poly) * (r ^ (k₀ + 1) / (1 - r)) :=
            mul_le_mul_of_nonneg_left (sum_Ioc_geom_le hr0 hr1 k₀ K) (by positivity)
        _ = ((2 * C_out_v + 2 * C_out_h) * C_poly / (1 - r)) * r ^ (k₀ + 1) := by ring
        _ ≤ ((2 * C_out_v + 2 * C_out_h) * C_poly / (1 - r)) * (2 : ℝ) ^ (-(k₀ : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hrk0 (by positivity)
    dsimp only [staircaseInt]
    have h1 : C_cent * (((k₀ : ℝ) + 10) ^ 3 * X ^ (-δ k₀)) ≤
        C * (((k₀ : ℝ) + 10) ^ 3 * X ^ (-δ k₀)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h2 : ((2 * C_out_v + 2 * C_out_h) * C_poly / (1 - r)) * (2 : ℝ) ^ (-(k₀ : ℝ) / 4) ≤
        C * (2 : ℝ) ^ (-(k₀ : ℝ) / 4) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by norm_num) _)
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ C_cent * ((k₀ : ℝ) + 10) ^ 3 * X ^ (-δ k₀) +
          ((2 * C_out_v + 2 * C_out_h) * C_poly / (1 - r)) * (2 : ℝ) ^ (-(k₀ : ℝ) / 4) :=
          add_le_add hcent hout_sum
      _ ≤ C * (((k₀ : ℝ) + 10) ^ 3 * X ^ (-δ k₀) + (2 : ℝ) ^ (-(k₀ : ℝ) / 4)) := by
          linarith only [h1, h2]
  -- Instantiate `hcore` for BOTH `tailTestL` (`α = id`, `β = 1 - ·`) and `tailTestR` (`α = 1 - ·`, `β = id`)
  have hC_pos_out : 0 < C := lt_of_lt_of_le (show 0 < C_cent by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos_out, fun X k₀ K hX hK => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hcont_T : ∀ (α : ℝ), 0 < α → ∀ t : ℝ, ContinuousAt (fun u : ℝ => T_tail f₁ X ⟨α, u⟩) t := fun α hα t =>
    ((differentiableAt_integral_cpow_Ioi hB1_pos.le hX_pos d₁.hmeas (fun u _ => d₁.hbd u)
      (show 0 < (⟨α, t⟩ : ℂ).re from hα)).2.continuousAt.comp (continuous_mk_im α).continuousAt)
  have hcont_W : ∀ (β : ℝ) (t : ℝ), ContinuousAt (fun u : ℝ => H_mellin w ⟨β, u⟩) t := fun β t =>
    (hw.differentiable_H_mellin ⟨β, t⟩).continuousAt.comp (continuous_mk_im β).continuousAt
  constructor
  · refine hcore X k₀ K hX hK
      (fun s => T_tail f₁ X s * star (H_mellin w (1 - star s)) * Λ_logDeriv χ s)
      id (fun x => 1 - x)
      (fun k x hx1 hx2 => ⟨by simp only [id]; linarith [hσ_ge k, hσ_lt k, show δ k ≤ 1 / 4 by simp only [σ, δ] at *; linarith [hσ_ge k]],
        by linarith [hσ_lt k], by linarith [hσ_ge k]⟩)
      (fun k x hk hx1 hx2 => ⟨by simp only [id]; linarith [hσ_ge (k - 1), show δ k ≤ 1 / 4 by simp only [σ, δ] at *; linarith [hσ_ge k]],
        by linarith [hσ_lt k], by linarith [hσ_ge (k - 1)]⟩)
      (fun x y _ _ => by
        have h1s : (1 : ℂ) - star (⟨x, y⟩ : ℂ) = ⟨1 - x, y⟩ := by apply Complex.ext <;> simp
        rw [h1s, norm_mul, norm_mul, norm_star]; rfl)
      (fun k t ht => by
        have h1s : ∀ u : ℝ, (1 : ℂ) - star (⟨σ k, u⟩ : ℂ) = ⟨1 - σ k, u⟩ := fun u => by apply Complex.ext <;> simp
        simp_rw [h1s]
        exact ((hcont_T (σ k) (by linarith [hσ_ge k]) t).mul
          (continuous_star.continuousAt.comp (hcont_W (1 - σ k) t))).mul (hΛ_v k t ht).2)
  · refine hcore X k₀ K hX hK
      (fun s => H_mellin w s * star (T_tail f₁ X (1 - star s)) * Λ_logDeriv χ s)
      (fun x => 1 - x) id
      (fun k x hx1 hx2 => ⟨by simp only [σ, δ] at hx2 ⊢; linarith,
        by simp only [id]; linarith [hσ_ge k], by simp only [id]; linarith [hσ_lt k]⟩)
      (fun k x hk hx1 hx2 => ⟨by simp only [σ, δ] at hx2 ⊢; linarith,
        by simp only [id]; linarith [hσ_ge (k - 1)], by simp only [id]; linarith [hσ_lt k]⟩)
      (fun x y _ _ => by
        have h1s : (1 : ℂ) - star (⟨x, y⟩ : ℂ) = ⟨1 - x, y⟩ := by apply Complex.ext <;> simp
        rw [h1s, norm_mul, norm_mul, norm_star]; simp only [id]; ring)
      (fun k t ht => by
        have h1s : ∀ u : ℝ, (1 : ℂ) - star (⟨σ k, u⟩ : ℂ) = ⟨1 - σ k, u⟩ := fun u => by apply Complex.ext <;> simp
        simp_rw [h1s]
        exact ((hcont_W (σ k) t).mul
          (continuous_star.continuousAt.comp (hcont_T (1 - σ k) (by linarith [hσ_lt k]) t))).mul (hΛ_v k t ht).2)

/-- **Zero-free contour bypass (test case)**: for any primitive character `χ` (`q = 1, χ = 1` or
`χ.IsPrimitive, χ ≠ 1`), there exists `η > 0` depending ONLY on `χ` such that for any carry
component `d₁` and any fixed step profile `w`, the exact Mellin energy pairing decays as
`O(exp (-η * √(log X)))` for all `X ≥ 2`. -/
theorem contour_bypass_test {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : (q = 1 ∧ χ = 1) ∨ (χ.IsPrimitive ∧ χ ≠ 1)) :
    ∃ η : ℝ, 0 < η ∧ ∀ {f₁ w : ℝ → ℂ}, CarryFactorData χ f₁ → IsStepProfile w →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
        ‖(if χ = 1 then
            (1 / 2 : ℂ) * (H_mellin (Set.indicator (Ioo 0 X) f₁) 0 * star (H_mellin w 1) +
                           H_mellin (Set.indicator (Ioo 0 X) f₁) 1 * star (H_mellin w 0))
          else 0) +
         (1 / 2 : ℂ) * (I_mellin χ (Set.indicator (Ioo 0 X) f₁) w +
           star (I_mellin χ w (Set.indicator (Ioo 0 X) f₁)))‖ ≤
        C * Real.exp (-η * Real.sqrt (Real.log X)) := by
  obtain ⟨c, C_strip, hc_pos, hc_le, hC_pos, hstrip⟩ := dirichlet_zero_free_strip χ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : 1 / 2 ≤ Real.log 2 := by
    have h := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
    rw [abs_le] at h; simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h
    rw [← Real.log_exp (1 / 2)]; exact Real.log_le_log (Real.exp_pos _) (by linarith [h.2])
  let η : ℝ := min (c / 50) (Real.log 2 / 8)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  refine ⟨η, hη_pos, fun {f₁ w} d₁ hw => ?_⟩
  obtain ⟨C₀, hC₀_pos, hbd₀⟩ := norm_staircaseInt_tailTest_le χ d₁ hw hc_pos hc_le hC_pos hstrip
  let C : ℝ := C₀ * (25 ^ 3 * (3 / η) ^ 3 + 1)
  refine ⟨C, by positivity, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hlogX_ge : 1 / 2 ≤ Real.log X := hlog2_ge.trans (Real.log_le_log (by norm_num) hX)
  have hlogX_pos : 0 < Real.log X := by linarith
  let sL : ℝ := Real.sqrt (Real.log X)
  have hsL_ge : 1 / 2 ≤ sL := by
    have h1 : ((1 / 2 : ℝ)) ^ 2 ≤ Real.log X := by linarith
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (Real.log X) := Real.sqrt_le_sqrt h1
  have hsL_pos : 0 < sL := by linarith
  let k₀ : ℕ := ⌊sL⌋₊ + 1
  have hk₀_gt : sL < (k₀ : ℝ) := by
    simp only [k₀, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one sL
  have hk₀_le : (k₀ : ℝ) + 10 ≤ 25 * sL := by
    have hfl : (⌊sL⌋₊ : ℝ) ≤ sL := Nat.floor_le hsL_pos.le
    simp only [k₀, Nat.cast_add, Nat.cast_one]; linarith
  have hpart1 : ((k₀ : ℝ) + 10) ^ 3 * X ^ (-(c / ((k₀ : ℝ) + 10))) ≤
      (25 ^ 3 * (3 / η) ^ 3) * Real.exp (-η * sL) := by
    have hexp_le : X ^ (-(c / ((k₀ : ℝ) + 10))) ≤ Real.exp (-2 * η * sL) := by
      rw [Real.rpow_def_of_pos hX_pos]
      refine Real.exp_le_exp.mpr ?_
      have hη1 : 2 * η ≤ c / 25 := by
        have : η ≤ c / 50 := min_le_left _ _
        linarith
      have hdiv : c / (25 * sL) ≤ c / ((k₀ : ℝ) + 10) :=
        div_le_div_of_nonneg_left hc_pos.le (by positivity) hk₀_le
      have hmul : Real.log X * (c / (25 * sL)) = (c / 25) * sL := by
        have hsL_sq : sL * sL = Real.log X := Real.mul_self_sqrt hlogX_pos.le
        rw [← hsL_sq]; field_simp [hsL_pos.ne']
      have h2 : (c / 25) * sL ≤ Real.log X * (c / ((k₀ : ℝ) + 10)) := by
        rw [← hmul]; exact mul_le_mul_of_nonneg_left hdiv hlogX_pos.le
      have h3 : 2 * η * sL ≤ (c / 25) * sL := mul_le_mul_of_nonneg_right hη1 hsL_pos.le
      linarith
    have hpoly_exp : sL ^ 3 * Real.exp (-η * sL) ≤ (3 / η) ^ 3 := by
      let u : ℝ := η * sL / 3
      have hu_nn : 0 ≤ u := by positivity
      have hu_le : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hcube : u ^ 3 ≤ Real.exp (η * sL) := by
        calc u ^ 3 ≤ (Real.exp u) ^ 3 := pow_le_pow_left₀ hu_nn hu_le 3
          _ = Real.exp ((3 : ℕ) * u) := (Real.exp_nat_mul u 3).symm
          _ = Real.exp (η * sL) := by simp only [u, Nat.cast_ofNat]; congr 1; ring
      have hmul := mul_le_mul_of_nonneg_right hcube (Real.exp_pos (-η * sL)).le
      rw [← Real.exp_add, show η * sL + -η * sL = 0 by ring, Real.exp_zero] at hmul
      have hrew : u ^ 3 * Real.exp (-η * sL) = (η / 3) ^ 3 * (sL ^ 3 * Real.exp (-η * sL)) := by
        simp only [u]; ring
      rw [hrew] at hmul
      have hinv := mul_le_mul_of_nonneg_left hmul (show 0 ≤ (3 / η) ^ 3 by positivity)
      have hcancel : (3 / η) ^ 3 * ((η / 3) ^ 3 * (sL ^ 3 * Real.exp (-η * sL))) =
          sL ^ 3 * Real.exp (-η * sL) := by field_simp [hη_pos.ne']
      rw [hcancel, mul_one] at hinv
      exact hinv
    calc ((k₀ : ℝ) + 10) ^ 3 * X ^ (-(c / ((k₀ : ℝ) + 10)))
        ≤ (25 * sL) ^ 3 * Real.exp (-2 * η * sL) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hk₀_le 3) hexp_le
            (Real.rpow_nonneg hX_pos.le _) (by positivity)
      _ = 25 ^ 3 * (sL ^ 3 * Real.exp (-η * sL)) * Real.exp (-η * sL) := by
          rw [show -2 * η * sL = -η * sL + -η * sL by ring, Real.exp_add]; ring
      _ ≤ 25 ^ 3 * (3 / η) ^ 3 * Real.exp (-η * sL) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly_exp (by norm_num))
            (Real.exp_pos _).le
      _ = (25 ^ 3 * (3 / η) ^ 3) * Real.exp (-η * sL) := by ring
  have hpart2 : (2 : ℝ) ^ (-(k₀ : ℝ) / 4) ≤ Real.exp (-η * sL) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine Real.exp_le_exp.mpr ?_
    have hη2 : η ≤ Real.log 2 / 4 := (min_le_right _ _).trans (by linarith)
    have h1 : Real.log 2 / 4 * sL ≤ Real.log 2 / 4 * (k₀ : ℝ) :=
      mul_le_mul_of_nonneg_left hk₀_gt.le (by positivity)
    have h2 : η * sL ≤ Real.log 2 / 4 * sL := mul_le_mul_of_nonneg_right hη2 hsL_pos.le
    linarith
  have hlim := (contour_bypass_test_limit hprim d₁ hw hc_pos hc_le hC_pos hstrip k₀ hX_pos).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop k₀] with K hK
  have hbd := hbd₀ X k₀ K hX hK
  dsimp only at hbd
  rw [norm_mul, show ‖-(1 / 2 : ℂ)‖ = 1 / 2 by simp]
  calc (1 / 2 : ℝ) * ‖staircaseInt _ k₀ K _ + star (staircaseInt _ k₀ K _)‖
      ≤ (1 / 2 : ℝ) * (‖staircaseInt _ k₀ K _‖ + ‖staircaseInt _ k₀ K _‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact (norm_add_le _ _).trans_eq (by rw [norm_star])
    _ ≤ C₀ * (((k₀ : ℝ) + 10) ^ 3 * X ^ (-(c / ((k₀ : ℝ) + 10))) + (2 : ℝ) ^ (-(k₀ : ℝ) / 4)) := by
        linarith only [hbd.1, hbd.2]
    _ ≤ C₀ * ((25 ^ 3 * (3 / η) ^ 3) * Real.exp (-η * sL) + Real.exp (-η * sL)) :=
        mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) hC₀_pos.le
    _ = C * Real.exp (-η * sL) := by simp only [C]; ring

/-! ### Section 5C: Main Theorems (`lem:E1`, `cor:E3trace`, `cor:E3extend`) -/

/-- Elementary asymptotic decay: `(1 + Real.log X) ^ 3 / X → 0` as `X → ∞`. -/
lemma tendsto_one_add_log_cube_div_self :
    Tendsto (fun X : ℝ => (1 + Real.log X) ^ 3 / X) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun X : ℝ => 343 * X ^ (-(1 / 2 : ℝ))) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have := Real.log_nonneg hX; positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hX_pos : 0 < X := by linarith
    have hlog_le : Real.log X ≤ 6 * X ^ (1 / 6 : ℝ) := by
      have h1 : (1 / 6 : ℝ) * Real.log X ≤ Real.exp ((1 / 6 : ℝ) * Real.log X) := by
        linarith [Real.add_one_le_exp ((1 / 6 : ℝ) * Real.log X)]
      rw [mul_comm, ← Real.rpow_def_of_pos hX_pos] at h1
      linarith
    have h1_le : (1 : ℝ) ≤ X ^ (1 / 6 : ℝ) := Real.one_le_rpow hX (by norm_num)
    have hsum : 1 + Real.log X ≤ 7 * X ^ (1 / 6 : ℝ) := by linarith
    have hcube : (1 + Real.log X) ^ 3 ≤ 343 * X ^ (1 / 2 : ℝ) := by
      calc (1 + Real.log X) ^ 3 ≤ (7 * X ^ (1 / 6 : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by linarith [Real.log_nonneg hX]) hsum 3
        _ = 343 * (X ^ (1 / 6 : ℝ)) ^ (3 : ℕ) := by ring
        _ = 343 * X ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul_natCast hX_pos.le]; norm_num
    calc (1 + Real.log X) ^ 3 / X ≤ (343 * X ^ (1 / 2 : ℝ)) / X :=
          div_le_div_of_nonneg_right hcube hX_pos.le
      _ = 343 * (X ^ (1 / 2 : ℝ) / X ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 343 * X ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_sub hX_pos]; norm_num
  · simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 343

/-- Elementary asymptotic decay: `Real.exp (-η * √(log X)) → 0` as `X → ∞` for any `η > 0`. -/
lemma tendsto_exp_neg_mul_sqrt_log {η : ℝ} (hη : 0 < η) :
    Tendsto (fun X : ℝ => Real.exp (-η * Real.sqrt (Real.log X))) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun X : ℝ => Real.sqrt (Real.log X)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨Real.exp ((max b 0) ^ 2), fun X hX => ?_⟩
    have h1 : (max b 0) ^ 2 ≤ Real.log X := by
      rw [← Real.log_exp ((max b 0) ^ 2)]
      exact Real.log_le_log (Real.exp_pos _) hX
    calc b ≤ max b 0 := le_max_left _ _
      _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
      _ ≤ Real.sqrt (Real.log X) := Real.sqrt_le_sqrt h1
  exact Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hη) hsqrt)

/-- Sesquilinearity of `W_Q_inner` in the first argument (additivity). -/
lemma W_Q_inner_add_left {f₁ f₁' f₂ : ℝ → ℂ} (hf₁ : IsStepProfile f₁) (hf₁' : IsStepProfile f₁')
    (hf₂ : IsStepProfile f₂) :
    W_Q_inner (fun u => f₁ u + f₁' u) f₂ = W_Q_inner f₁ f₂ + W_Q_inner f₁' f₂ := by
  have hA : A_real_inner (fun u => f₁ u + f₁' u) f₂ = A_real_inner f₁ f₂ + A_real_inner f₁' f₂ := by
    unfold A_real_inner
    rw [archSameInner_add_left hf₁ hf₁' hf₂, archSumInner_add_left hf₁ hf₁' hf₂]; ring
  have hB : B_int (fun u => f₁ u + f₁' u) = B_int f₁ + B_int f₁' := by
    simp_rw [← H_mellin_zero]; exact H_mellin_add hf₁ hf₁' 0
  have hR : R_int (fun u => f₁ u + f₁' u) = R_int f₁ + R_int f₁' := by
    simp_rw [← H_mellin_one]; exact H_mellin_add hf₁ hf₁' 1
  have hC : (∑' p : ℕ, if p.Prime then C_p0_inner p (fun u => f₁ u + f₁' u) f₂ else 0) =
      (∑' p : ℕ, if p.Prime then C_p0_inner p f₁ f₂ else 0) +
      (∑' p : ℕ, if p.Prime then C_p0_inner p f₁' f₂ else 0) := by
    rw [← (hf₁.summable_C_p0_inner_p hf₂).tsum_add (hf₁'.summable_C_p0_inner_p hf₂)]
    refine tsum_congr fun p => ?_
    split_ifs with hp
    · unfold C_p0_inner
      rw [← mul_add, ← (hf₁.summable_C_p0_inner_j hf₂ hp).tsum_add (hf₁'.summable_C_p0_inner_j hf₂ hp)]
      congr 1
      refine tsum_congr fun j => ?_
      rw [K_corr_add_left hf₁ hf₁' hf₂, K_corr_add_right hf₂ hf₁ hf₁', star_add]; ring
    · simp
  unfold W_Q_inner
  rw [hA, hB, hR, hC]; ring

/-- Sesquilinearity of `W_Q_inner` in the first argument (scalar multiplication). -/
lemma W_Q_inner_smul_left (c : ℂ) (f₁ f₂ : ℝ → ℂ) :
    W_Q_inner (fun u => c * f₁ u) f₂ = c * W_Q_inner f₁ f₂ := by
  have hA : A_real_inner (fun u => c * f₁ u) f₂ = c * A_real_inner f₁ f₂ := by
    unfold A_real_inner
    rw [archSameInner_smul_left, archSumInner_smul_left]; ring
  have hB : B_int (fun u => c * f₁ u) = c * B_int f₁ := by
    simp_rw [← H_mellin_zero]; exact H_mellin_smul (f := f₁) c 0
  have hR : R_int (fun u => c * f₁ u) = c * R_int f₁ := by
    simp_rw [← H_mellin_one]; exact H_mellin_smul (f := f₁) c 1
  have hC : (∑' p : ℕ, if p.Prime then C_p0_inner p (fun u => c * f₁ u) f₂ else 0) =
      c * ∑' p : ℕ, if p.Prime then C_p0_inner p f₁ f₂ else 0 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun p => ?_
    split_ifs with hp
    · unfold C_p0_inner
      have hrew : (fun j : ℕ => (1 / 2 : ℂ) * (K_corr (fun u => c * f₁ u) f₂ ((p : ℝ) ^ (j + 1)) +
            star (K_corr f₂ (fun u => c * f₁ u) ((p : ℝ) ^ (j + 1))))) =
          fun j => c * ((1 / 2 : ℂ) * (K_corr f₁ f₂ ((p : ℝ) ^ (j + 1)) +
            star (K_corr f₂ f₁ ((p : ℝ) ^ (j + 1))))) := by
        ext j; rw [K_corr_smul_left, K_corr_smul_right, star_mul', star_star]; ring
      rw [hrew, tsum_mul_left]; ring
    · simp
  unfold W_Q_inner
  rw [hA, hB, hR, hC]; ring

/-- Conjugate symmetry of `W_Q_inner`. -/
lemma W_Q_inner_conj_symm (f₁ f₂ : ℝ → ℂ) : star (W_Q_inner f₂ f₁) = W_Q_inner f₁ f₂ := by
  have hA : star (A_real_inner f₂ f₁) = A_real_inner f₁ f₂ := by
    unfold A_real_inner
    rw [star_sub, star_mul', star_mul', archSameInner_conj_symm, archSumInner_conj_symm,
      show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp]
  have hC : star (∑' p : ℕ, if p.Prime then C_p0_inner p f₂ f₁ else 0) =
      ∑' p : ℕ, if p.Prime then C_p0_inner p f₁ f₂ else 0 := by
    rw [Complex.star_def, Complex.conj_tsum]
    refine tsum_congr fun p => ?_
    split_ifs with hp
    · unfold C_p0_inner
      rw [map_mul, Complex.conj_ofReal, Complex.conj_tsum]
      congr 1
      refine tsum_congr fun j => ?_
      rw [map_mul, show (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) by rw [map_div₀, map_one, map_ofNat],
        map_add, ← Complex.star_def, star_star, add_comm]
    · simp
  unfold W_Q_inner
  rw [star_sub, star_add, hA, hC, star_mul', show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp,
    star_add, star_mul', star_mul', star_star, star_star]
  ring

lemma W_Q_inner_add_right {f₁ f₂ f₂' : ℝ → ℂ} (hf₁ : IsStepProfile f₁) (hf₂ : IsStepProfile f₂)
    (hf₂' : IsStepProfile f₂') :
    W_Q_inner f₁ (fun u => f₂ u + f₂' u) = W_Q_inner f₁ f₂ + W_Q_inner f₁ f₂' := by
  rw [← W_Q_inner_conj_symm, W_Q_inner_add_left hf₂ hf₂' hf₁, star_add,
    W_Q_inner_conj_symm, W_Q_inner_conj_symm]

lemma W_Q_inner_smul_right (c : ℂ) (f₁ f₂ : ℝ → ℂ) :
    W_Q_inner f₁ (fun u => c * f₂ u) = star c * W_Q_inner f₁ f₂ := by
  rw [← W_Q_inner_conj_symm, W_Q_inner_smul_left, star_mul', W_Q_inner_conj_symm, mul_comm]

lemma W_Q_inner_finset_sum_left {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {g : ℝ → ℂ}
    (hf : ∀ i ∈ s, IsStepProfile (f i)) (hg : IsStepProfile g) :
    W_Q_inner (fun u => ∑ i ∈ s, f i u) g = ∑ i ∈ s, W_Q_inner (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : W_Q_inner (fun _ => (0 : ℂ)) g = 0 := by simpa using W_Q_inner_smul_left 0 (fun _ => 0) g
    simpa using h0
  | @insert a s ha ih =>
    have hfa : IsStepProfile (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : IsStepProfile (fun u => ∑ i ∈ s, f i u) :=
      IsStepProfile.finset_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun u => ∑ i ∈ insert a s, f i u) = fun u => f a u + ∑ i ∈ s, f i u := by
      ext u; exact Finset.sum_insert ha
    rw [heq, W_Q_inner_add_left hfa hfs hg, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

lemma W_Q_inner_finset_sum_right {ι : Type*} (s : Finset ι) {f : ℝ → ℂ} {g : ι → ℝ → ℂ}
    (hf : IsStepProfile f) (hg : ∀ i ∈ s, IsStepProfile (g i)) :
    W_Q_inner f (fun u => ∑ i ∈ s, g i u) = ∑ i ∈ s, W_Q_inner f (g i) := by
  rw [← W_Q_inner_conj_symm, W_Q_inner_finset_sum_left s hg hf, star_sum]
  exact Finset.sum_congr rfl fun i _ => W_Q_inner_conj_symm f (g i)

/-- Truncation commutes with character projection `charCoeff`. -/
lemma charCoeff_trunc (F : CyclotomicFieldData) (χ : DirichletCharacter ℂ F.M)
    (b : F.G → ℝ → ℝ) (X : ℝ) :
    charCoeff F χ (fun g u => (truncProfile X b g u : ℂ)) =
      Set.indicator (Ioo 0 X) (charCoeff F χ (fun g u => (b g u : ℂ))) := by
  ext u
  unfold charCoeff truncProfile
  by_cases hu : u ∈ Ioo 0 X
  · simp [hu]
  · simp [hu]

/-- Quadratic expansion of `W_energy` on a sum of real slot step profiles. -/
lemma W_energy_add (F : CyclotomicFieldData) {b₁ b₂ : F.G → ℝ → ℝ}
    (hb₁ : IsRealSlotStepProfile b₁) (hb₂ : IsRealSlotStepProfile b₂) :
    W_energy F (fun g u => b₁ g u + b₂ g u) =
      W_energy F b₁ + 2 * (W_inner F (fun g u => (b₁ g u : ℂ)) (fun g u => (b₂ g u : ℂ))).re +
        W_energy F b₂ := by
  unfold W_energy
  have hc₁ : IsSlotStepProfile (fun g u => (b₁ g u : ℂ)) := fun g => (hb₁ g).toComplex
  have hc₂ : IsSlotStepProfile (fun g u => (b₂ g u : ℂ)) := fun g => (hb₂ g).toComplex
  have hcast : (fun g u => ((b₁ g u + b₂ g u : ℝ) : ℂ)) =
      fun g u => (b₁ g u : ℂ) + (b₂ g u : ℂ) := by ext g u; push_cast; rfl
  rw [hcast, W_inner_add_left F hc₁ hc₂ (fun g => (hc₁ g).add (hc₂ g)),
    W_inner_add_right F hc₁ hc₁ hc₂, W_inner_add_right F hc₂ hc₁ hc₂]
  have hsym : (W_inner F (fun g u => (b₂ g u : ℂ)) (fun g u => (b₁ g u : ℂ))).re =
      (W_inner F (fun g u => (b₁ g u : ℂ)) (fun g u => (b₂ g u : ℂ))).re := by
    rw [← W_inner_conj_symm F (fun g u => (b₁ g u : ℂ)) (fun g u => (b₂ g u : ℂ))]
    simp
  simp only [Complex.add_re, hsym]; ring

/-! #### Lemma `lem:E1` (Rational scalar carries, pair case & test case) -/

/-- **Lemma `lem:E1` (rational scalar pair bound, independent of `M`)**:
`|⟨(d₁)^{[X]}, (d₂)^{[X]}⟩_{W_ℚ}| ≪ (1 + log X)^3 / X` for all `X ≥ 2`. -/
theorem lem_E1_rational_pair_bound {U₁ V₁ U₂ V₂ : ℝ}
    (hU₁ : 0 < U₁) (hV₁ : 0 < V₁) (hU₂ : 0 < U₂) (hV₂ : 0 < V₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      ‖W_Q_inner (fun u => (truncReal X (scalarCarryVal U₁ V₁) u : ℂ))
                 (fun u => (truncReal X (scalarCarryVal U₂ V₂) u : ℂ))‖ ≤
        C * (1 + Real.log X) ^ 3 / X := by
  have d₁ := scalarCarry_factorData hU₁ hV₁
  have d₂ := scalarCarry_factorData hU₂ hV₂
  obtain ⟨C, hC_pos, hbd⟩ := contour_bypass_pair (q := 1) (χ := 1) (Or.inl ⟨rfl, rfl⟩) d₁ d₂
  refine ⟨C, hC_pos, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hcast : ∀ (U V : ℝ), (fun u => (truncReal X (scalarCarryVal U V) u : ℂ)) =
      Set.indicator (Ioo 0 X) (fun u => (scalarCarryVal U V u : ℂ)) := fun U V => by
    ext u; unfold truncReal; by_cases hu : u ∈ Ioo 0 X <;> simp [hu]
  rw [hcast U₁ V₁, hcast U₂ V₂, W_Q_inner_eq_mellin (d₁.hstep X hX_pos) (d₂.hstep X hX_pos)]
  simpa only [↓reduceIte] using hbd X hX

/-- **Lemma `lem:E1` (rational scalar test bound, `η > 0` absolute and independent of `M, U, V, w`)**:
`|⟨d^{[X]}, w⟩_{W_ℚ}| ≪ exp (-η √(log X))` for all `X ≥ 2`. -/
theorem lem_E1_rational_test_bound :
    ∃ η : ℝ, 0 < η ∧ ∀ {U V : ℝ}, 0 < U → 0 < V → ∀ {w : ℝ → ℂ}, IsStepProfile w →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
        ‖W_Q_inner (fun u => (truncReal X (scalarCarryVal U V) u : ℂ)) w‖ ≤
          C * Real.exp (-η * Real.sqrt (Real.log X)) := by
  obtain ⟨η, hη_pos, htest⟩ := contour_bypass_test (q := 1) (χ := 1) (Or.inl ⟨rfl, rfl⟩)
  refine ⟨η, hη_pos, fun {U V} hU hV {w} hw => ?_⟩
  have d₁ := scalarCarry_factorData hU hV
  obtain ⟨C, hC_pos, hbd⟩ := htest d₁ hw
  refine ⟨C, hC_pos, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hcast : (fun u => (truncReal X (scalarCarryVal U V) u : ℂ)) =
      Set.indicator (Ioo 0 X) (fun u => (scalarCarryVal U V u : ℂ)) := by
    ext u; unfold truncReal; by_cases hu : u ∈ Ioo 0 X <;> simp [hu]
  rw [hcast, W_Q_inner_eq_mellin (d₁.hstep X hX_pos) hw]
  simpa only [↓reduceIte] using hbd X hX

/-- **Lemma `lem:E1` (rational scalar nullity)**: unshifted scalar carry profiles `d(u) = ⌊(U+V)u⌋ - ⌊Uu⌋ - ⌊Vu⌋`
satisfy `W_Q (d^{[X]}) → 0`, `W_Q_inner (d^{[X]}) ((d')^{[X]}) → 0`, and `W_Q_inner (d^{[X]}) w → 0`
as `X → ∞`. -/
theorem lem_E1_rational {U V : ℝ} (hU : 0 < U) (hV : 0 < V) :
    Tendsto (fun X : ℝ => W_Q (truncReal X (scalarCarryVal U V))) atTop (𝓝 0) ∧
    (∀ {U' V' : ℝ}, 0 < U' → 0 < V' →
      Tendsto (fun X : ℝ => W_Q_inner (fun u => (truncReal X (scalarCarryVal U V) u : ℂ))
        (fun u => (truncReal X (scalarCarryVal U' V') u : ℂ))) atTop (𝓝 0)) ∧
    (∀ {w : ℝ → ℂ}, IsStepProfile w →
      Tendsto (fun X : ℝ => W_Q_inner (fun u => (truncReal X (scalarCarryVal U V) u : ℂ)) w) atTop (𝓝 0)) := by
  have hpair : ∀ {U' V' : ℝ}, 0 < U' → 0 < V' →
      Tendsto (fun X : ℝ => W_Q_inner (fun u => (truncReal X (scalarCarryVal U V) u : ℂ))
        (fun u => (truncReal X (scalarCarryVal U' V') u : ℂ))) atTop (𝓝 0) := by
    intro U' V' hU' hV'
    obtain ⟨C, _, hbd⟩ := lem_E1_rational_pair_bound hU hV hU' hV'
    refine squeeze_zero_norm' (?_ : ∀ᶠ X : ℝ in atTop,
      ‖W_Q_inner (fun u => (truncReal X (scalarCarryVal U V) u : ℂ))
        (fun u => (truncReal X (scalarCarryVal U' V') u : ℂ))‖ ≤ C * ((1 + Real.log X) ^ 3 / X)) ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
      simpa only [mul_div_assoc] using hbd X hX
    · simpa using tendsto_one_add_log_cube_div_self.const_mul C
  refine ⟨?_, hpair, ?_⟩
  · have hre := (Complex.continuous_re.tendsto (0 : ℂ)).comp (hpair hU hV)
    simpa only [Function.comp_def, Complex.zero_re, W_Q] using hre
  · intro w hw
    obtain ⟨η, hη_pos, htest⟩ := lem_E1_rational_test_bound
    obtain ⟨C, _, hbd⟩ := htest hU hV hw
    refine squeeze_zero_norm' (?_ : ∀ᶠ X : ℝ in atTop,
      ‖W_Q_inner (fun u => (truncReal X (scalarCarryVal U V) u : ℂ)) w‖ ≤
        C * Real.exp (-η * Real.sqrt (Real.log X))) ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
      exact hbd X hX
    · simpa using (tendsto_exp_neg_mul_sqrt_log hη_pos).const_mul C

/-! #### Lemma `lem:E1` (Cyclotomic slot carries: pair bound, test bound, and nullity) -/

/-- **Lemma `lem:E1` (quantitative pair estimate)**:
`e⁻¹ |⟨d^{[X]}, (d')^{[X]}⟩_𝒲| ≪_M (1 + log X)^3 / X` for all `X ≥ 2`. -/
theorem lem_E1_pair_bound (F : CyclotomicFieldData)
    {U₁ V₁ U₂ V₂ : ℝ} (hU₁ : 0 < U₁) (hV₁ : 0 < V₁) (hU₂ : 0 < U₂) (hV₂ : 0 < V₂)
    (c₁ c₂ : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      ‖W_inner F (fun g u => (truncProfile X (carryProfile F U₁ V₁ c₁) g u : ℂ))
                 (fun g u => (truncProfile X (carryProfile F U₂ V₂ c₂) g u : ℂ)) /
        (Fintype.card F.G : ℂ)‖ ≤
        C * (1 + Real.log X) ^ 3 / X := by
  have : NeZero F.M := ⟨F.M_prime.ne_zero⟩
  have hchar_bd : ∀ χ : DirichletCharacter ℂ F.M,
      ∃ C_χ : ℝ, 0 < C_χ ∧ ∀ X : ℝ, 2 ≤ X →
        ‖W_inner F
            (charProfile F χ (charCoeff F χ (fun g u => (truncProfile X (carryProfile F U₁ V₁ c₁) g u : ℂ))))
            (charProfile F χ (charCoeff F χ (fun g u => (truncProfile X (carryProfile F U₂ V₂ c₂) g u : ℂ)))) /
          (Fintype.card F.G : ℂ)‖ ≤ C_χ * (1 + Real.log X) ^ 3 / X := by
    intro χ
    by_cases hχ : χ = 1
    · subst hχ
      have d₁ := carryProfile_charOne_factorData F hU₁ hV₁ c₁
      have d₂ := carryProfile_charOne_factorData F hU₂ hV₂ c₂
      obtain ⟨C, hC_pos, hbd⟩ := contour_bypass_pair (q := 1) (χ := 1) (Or.inl ⟨rfl, rfl⟩) d₁ d₂
      refine ⟨C, hC_pos, fun X hX => ?_⟩
      have hX_pos : 0 < X := by linarith
      rw [charCoeff_trunc, charCoeff_trunc,
        W_inner_char_eq_mellin_one F (d₁.hstep X hX_pos) (d₂.hstep X hX_pos)]
      simpa only [↓reduceIte] using hbd X hX
    · have hprim := isPrimitive_of_prime_of_ne_one F.M_prime hχ
      have d₁ := carryProfile_charNeOne_factorData F hχ hU₁ hV₁ c₁
      have d₂ := carryProfile_charNeOne_factorData F hχ hU₂ hV₂ c₂
      obtain ⟨C, hC_pos, hbd⟩ := contour_bypass_pair (Or.inr ⟨hprim, hχ⟩) d₁ d₂
      refine ⟨C, hC_pos, fun X hX => ?_⟩
      have hX_pos : 0 < X := by linarith
      rw [charCoeff_trunc, charCoeff_trunc,
        W_inner_char_eq_mellin_ne_one F hχ (d₁.hstep X hX_pos) (d₂.hstep X hX_pos)]
      simpa only [hχ, ↓reduceIte, zero_add] using hbd X hX
  choose C_χ hC_χ_pos hC_χ_bd using hchar_bd
  let C : ℝ := ∑ χ : DirichletCharacter ℂ F.M, C_χ χ
  have hC_pos : 0 < C :=
    Finset.sum_pos (fun χ _ => hC_χ_pos χ) ⟨1, Finset.mem_univ 1⟩
  refine ⟨C, hC_pos, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hb₁ : IsSlotStepProfile (fun g u => (truncProfile X (carryProfile F U₁ V₁ c₁) g u : ℂ)) :=
    fun g => (isRealSlotStepProfile_truncProfile_carryProfile F hU₁ hV₁ c₁ hX_pos g).toComplex
  have hb₂ : IsSlotStepProfile (fun g u => (truncProfile X (carryProfile F U₂ V₂ c₂) g u : ℂ)) :=
    fun g => (isRealSlotStepProfile_truncProfile_carryProfile F hU₂ hV₂ c₂ hX_pos g).toComplex
  have hfac : ∀ g₁ g₂, F.ρ g₁ = F.ρ g₂ →
      (fun u => (truncProfile X (carryProfile F U₁ V₁ c₁) g₁ u : ℂ)) =
      (fun u => (truncProfile X (carryProfile F U₁ V₁ c₁) g₂ u : ℂ)) := fun g₁ g₂ hρ => by
    ext u; unfold truncProfile carryProfile; rw [hρ]
  rw [W_inner_eq_sum_chars F hb₁ hb₂ hfac, Finset.sum_div]
  calc ‖∑ χ : DirichletCharacter ℂ F.M, _‖
      ≤ ∑ χ : DirichletCharacter ℂ F.M, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ χ : DirichletCharacter ℂ F.M, C_χ χ * (1 + Real.log X) ^ 3 / X :=
        Finset.sum_le_sum fun χ _ => hC_χ_bd χ X hX
    _ = C * (1 + Real.log X) ^ 3 / X := by
        simp_rw [C, mul_div_assoc, ← Finset.sum_mul]

/-- **Lemma `lem:E1` (pair limit)**: `⟨d^{[X]}, (d')^{[X]}⟩_𝒲 → 0` as `X → ∞`. -/
theorem lem_E1_pair (F : CyclotomicFieldData)
    {U₁ V₁ U₂ V₂ : ℝ} (hU₁ : 0 < U₁) (hV₁ : 0 < V₁) (hU₂ : 0 < U₂) (hV₂ : 0 < V₂)
    (c₁ c₂ : ℤ) :
    Tendsto (fun X : ℝ => W_inner F
        (fun g u => (truncProfile X (carryProfile F U₁ V₁ c₁) g u : ℂ))
        (fun g u => (truncProfile X (carryProfile F U₂ V₂ c₂) g u : ℂ)))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := lem_E1_pair_bound F hU₁ hV₁ hU₂ hV₂ c₁ c₂
  have he_ne : (Fintype.card F.G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr F.card_G_pos.ne'
  have hdiv : Tendsto (fun X : ℝ => W_inner F
        (fun g u => (truncProfile X (carryProfile F U₁ V₁ c₁) g u : ℂ))
        (fun g u => (truncProfile X (carryProfile F U₂ V₂ c₂) g u : ℂ)) /
      (Fintype.card F.G : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (?_ : ∀ᶠ X : ℝ in atTop,
      ‖W_inner F (fun g u => (truncProfile X (carryProfile F U₁ V₁ c₁) g u : ℂ))
                 (fun g u => (truncProfile X (carryProfile F U₂ V₂ c₂) g u : ℂ)) /
        (Fintype.card F.G : ℂ)‖ ≤ C * ((1 + Real.log X) ^ 3 / X)) ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
      simpa only [mul_div_assoc] using hbd X hX
    · simpa using tendsto_one_add_log_cube_div_self.const_mul C
  have hmul := hdiv.mul_const (Fintype.card F.G : ℂ)
  rw [zero_mul] at hmul
  exact hmul.congr fun X => div_mul_cancel₀ _ he_ne

/-- **Lemma `lem:E1` (energy limit)**: `𝒲(d^{[X]}) → 0` as `X → ∞`. -/
theorem lem_E1_energy (F : CyclotomicFieldData)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (c : ℤ) :
    Tendsto (fun X : ℝ => W_energy F (truncProfile X (carryProfile F U V c))) atTop (𝓝 0) := by
  have hre := (Complex.continuous_re.tendsto (0 : ℂ)).comp (lem_E1_pair F hU hV hU hV c c)
  simpa only [Function.comp_def, Complex.zero_re, W_energy] using hre

/-- **Lemma `lem:E1` (quantitative test estimate)**: there exists `η_M > 0` depending only on `F`
such that for every carry profile `d` and every fixed compactly supported slot step profile `w`,
`e⁻¹ |⟨d^{[X]}, w⟩_𝒲| ≪ exp (-η_M √(log X))` for all `X ≥ 2`. -/
theorem lem_E1_test_bound (F : CyclotomicFieldData) :
    ∃ η : ℝ, 0 < η ∧ ∀ {U V : ℝ}, 0 < U → 0 < V → ∀ (c : ℤ) {w : F.G → ℝ → ℂ},
      IsSlotStepProfile w →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
        ‖W_inner F (fun g u => (truncProfile X (carryProfile F U V c) g u : ℂ)) w /
          (Fintype.card F.G : ℂ)‖ ≤
          C * Real.exp (-η * Real.sqrt (Real.log X)) := by
  have : NeZero F.M := ⟨F.M_prime.ne_zero⟩
  have hchar_η : ∀ χ : DirichletCharacter ℂ F.M,
      ∃ η_χ : ℝ, 0 < η_χ ∧ ∀ {U V : ℝ}, 0 < U → 0 < V → ∀ (c : ℤ) {w : F.G → ℝ → ℂ},
        IsSlotStepProfile w →
        ∃ C_χ : ℝ, 0 < C_χ ∧ ∀ X : ℝ, 2 ≤ X →
          ‖W_inner F
              (charProfile F χ (charCoeff F χ (fun g u => (truncProfile X (carryProfile F U V c) g u : ℂ))))
              (charProfile F χ (charCoeff F χ w)) /
            (Fintype.card F.G : ℂ)‖ ≤ C_χ * Real.exp (-η_χ * Real.sqrt (Real.log X)) := by
    intro χ
    by_cases hχ : χ = 1
    · subst hχ
      obtain ⟨η, hη_pos, htest⟩ := contour_bypass_test (q := 1) (χ := 1) (Or.inl ⟨rfl, rfl⟩)
      refine ⟨η, hη_pos, fun {U V} hU hV c {w} hw => ?_⟩
      have d₁ := carryProfile_charOne_factorData F hU hV c
      obtain ⟨C, hC_pos, hbd⟩ := htest d₁ (hw.charCoeff F 1)
      refine ⟨C, hC_pos, fun X hX => ?_⟩
      have hX_pos : 0 < X := by linarith
      rw [charCoeff_trunc, W_inner_char_eq_mellin_one F (d₁.hstep X hX_pos) (hw.charCoeff F 1)]
      simpa only [↓reduceIte] using hbd X hX
    · have hprim := isPrimitive_of_prime_of_ne_one F.M_prime hχ
      obtain ⟨η, hη_pos, htest⟩ := contour_bypass_test (Or.inr ⟨hprim, hχ⟩)
      refine ⟨η, hη_pos, fun {U V} hU hV c {w} hw => ?_⟩
      have d₁ := carryProfile_charNeOne_factorData F hχ hU hV c
      obtain ⟨C, hC_pos, hbd⟩ := htest d₁ (hw.charCoeff F χ)
      refine ⟨C, hC_pos, fun X hX => ?_⟩
      have hX_pos : 0 < X := by linarith
      rw [charCoeff_trunc, W_inner_char_eq_mellin_ne_one F hχ (d₁.hstep X hX_pos) (hw.charCoeff F χ)]
      simpa only [hχ, ↓reduceIte, zero_add] using hbd X hX
  choose η_χ hη_χ_pos hη_χ_bd using hchar_η
  have hne_univ : (Finset.univ : Finset (DirichletCharacter ℂ F.M)).Nonempty := ⟨1, Finset.mem_univ 1⟩
  let η : ℝ := Finset.univ.inf' hne_univ η_χ
  have hη_pos : 0 < η := (Finset.lt_inf'_iff hne_univ).mpr fun χ _ => hη_χ_pos χ
  have hη_le : ∀ χ : DirichletCharacter ℂ F.M, η ≤ η_χ χ := fun χ =>
    Finset.inf'_le η_χ (Finset.mem_univ χ)
  refine ⟨η, hη_pos, fun {U V} hU hV c {w} hw => ?_⟩
  choose C_χ hC_χ_pos hC_χ_bd using fun χ => hη_χ_bd χ hU hV c hw
  let C : ℝ := ∑ χ : DirichletCharacter ℂ F.M, C_χ χ
  have hC_pos : 0 < C := Finset.sum_pos (fun χ _ => hC_χ_pos χ) hne_univ
  refine ⟨C, hC_pos, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hb₁ : IsSlotStepProfile (fun g u => (truncProfile X (carryProfile F U V c) g u : ℂ)) :=
    fun g => (isRealSlotStepProfile_truncProfile_carryProfile F hU hV c hX_pos g).toComplex
  have hfac : ∀ g₁ g₂, F.ρ g₁ = F.ρ g₂ →
      (fun u => (truncProfile X (carryProfile F U V c) g₁ u : ℂ)) =
      (fun u => (truncProfile X (carryProfile F U V c) g₂ u : ℂ)) := fun g₁ g₂ hρ => by
    ext u; unfold truncProfile carryProfile; rw [hρ]
  rw [W_inner_eq_sum_chars F hb₁ hw hfac, Finset.sum_div]
  calc ‖∑ χ : DirichletCharacter ℂ F.M, _‖
      ≤ ∑ χ : DirichletCharacter ℂ F.M, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ χ : DirichletCharacter ℂ F.M, C_χ χ * Real.exp (-η * Real.sqrt (Real.log X)) := by
        refine Finset.sum_le_sum fun χ _ => (hC_χ_bd χ X hX).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hC_χ_pos χ).le
        have hsqrt_nn : 0 ≤ Real.sqrt (Real.log X) := Real.sqrt_nonneg _
        nlinarith only [hη_le χ, hsqrt_nn]
    _ = C * Real.exp (-η * Real.sqrt (Real.log X)) := by simp only [C, ← Finset.sum_mul]

/-- **Lemma `lem:E1` (test limit)**: `⟨d^{[X]}, w⟩_𝒲 → 0` as `X → ∞` for every fixed compactly
supported slot step profile `w`. -/
theorem lem_E1_test (F : CyclotomicFieldData)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (c : ℤ) {w : F.G → ℝ → ℂ} (hw : IsSlotStepProfile w) :
    Tendsto (fun X : ℝ => W_inner F
        (fun g u => (truncProfile X (carryProfile F U V c) g u : ℂ)) w)
      atTop (𝓝 0) := by
  obtain ⟨η, hη_pos, htest⟩ := lem_E1_test_bound F
  obtain ⟨C, _, hbd⟩ := htest hU hV c hw
  have he_ne : (Fintype.card F.G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr F.card_G_pos.ne'
  have hdiv : Tendsto (fun X : ℝ => W_inner F
        (fun g u => (truncProfile X (carryProfile F U V c) g u : ℂ)) w /
      (Fintype.card F.G : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (?_ : ∀ᶠ X : ℝ in atTop,
      ‖W_inner F (fun g u => (truncProfile X (carryProfile F U V c) g u : ℂ)) w /
        (Fintype.card F.G : ℂ)‖ ≤ C * Real.exp (-η * Real.sqrt (Real.log X))) ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
      exact hbd X hX
    · simpa using (tendsto_exp_neg_mul_sqrt_log hη_pos).const_mul C
  have hmul := hdiv.mul_const (Fintype.card F.G : ℂ)
  rw [zero_mul] at hmul
  exact hmul.congr fun X => div_mul_cancel₀ _ he_ne

/-! #### Corollary `cor:E3trace` (Trace profile) -/

/-- **Corollary `cor:E3trace` (Trace profile, `spectral-main.tex` L14607)**:
for every compactly supported nonnegative integer-valued step profile `a` on `(0, ∞)` and every
`ε > 0`, there exists a compactly supported nonnegative integer-valued step profile `t` such that
`t(u) ≥ a(u) / 2` for all `u` and `|W_Q(t)| < ε`. -/
theorem cor_E3trace {a : ℝ → ℕ} (ha : IsNatStepProfile a) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ → ℕ, IsNatStepProfile t ∧
      (∀ u : ℝ, (a u : ℝ) / 2 ≤ (t u : ℝ)) ∧
      |W_Q (fun u => (t u : ℝ))| < ε := by
  obtain ⟨u_min, u_max, M_a, hu_min, _, _, hsupp, hbound⟩ := ha.exists_support_bounds
  let m : ℕ := ⌈M_a / 2⌉₊
  let K : ℕ := ⌈u_max / u_min⌉₊
  let U : ℕ → ℝ := fun k => 1 / (2 * u_min * (2 : ℝ) ^ k)
  have hU_pos : ∀ k : ℕ, 0 < U k := fun k => by simp only [U]; positivity
  -- On `[u_min * 2^k, u_min * 2^(k + 1))`, the unshifted carry `carryNat (U k) (U k) 0` equals `1`
  have hcarry_one : ∀ (k : ℕ) (u : ℝ), u_min * (2 : ℝ) ^ k ≤ u → u < u_min * (2 : ℝ) ^ (k + 1) →
      carryNat (U k) (U k) 0 u = 1 := by
    intro k u hlo hhi
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hlo
    have hval : carryVal (U k) (U k) 0 u = 1 := by
      unfold carryVal
      simp only [hu_pos, ↓reduceIte, add_zero]
      have hden_pos : 0 < 2 * u_min * (2 : ℝ) ^ k := by positivity
      have hUu_ge : (1 / 2 : ℝ) ≤ U k * u := by
        simp only [U]
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by norm_num) hden_pos]; linarith
      have hUu_lt : U k * u < 1 := by
        simp only [U, one_div, inv_mul_eq_div]
        rw [div_lt_one hden_pos, pow_succ] at *; linarith
      have h2Uu_ge : (1 : ℝ) ≤ (U k + U k) * u := by linarith
      have h2Uu_lt : (U k + U k) * u < 2 := by linarith
      have hf1 : ⌊U k * u⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, hUu_lt⟩
      have hf2 : ⌊(U k + U k) * u⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      rw [hf1, hf2]; norm_num
    unfold carryNat; rw [hval]; norm_num
  -- Every `u ∈ [u_min, u_max)` lies in some dyadic block `[u_min * 2^k, u_min * 2^(k + 1))` with `k < K`
  have hu_max_lt : u_max < u_min * (2 : ℝ) ^ K := by
    have h1 : u_max / u_min ≤ (K : ℝ) := Nat.le_ceil _
    have h2 : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self (n := K)
    exact (div_lt_iff₀ hu_min).mp (h1.trans_lt h2) |> fun h => by linarith
  have hcover : ∀ (n : ℕ) (u : ℝ), u_min ≤ u → u < u_min * (2 : ℝ) ^ n →
      ∃ k ∈ Finset.range n, u_min * (2 : ℝ) ^ k ≤ u ∧ u < u_min * (2 : ℝ) ^ (k + 1) := by
    intro n
    induction n with
    | zero => intro u h1 h2; simp at h2; linarith
    | succ n ih =>
      intro u h1 h2
      by_cases hmid : u < u_min * (2 : ℝ) ^ n
      · obtain ⟨k, hk, hlo, hhi⟩ := ih u h1 hmid
        exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), hlo, hhi⟩
      · exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), le_of_not_gt hmid, h2⟩
  -- Define the `X`-truncated candidate `t_X`
  let tX : ℝ → ℝ → ℕ := fun X u =>
    ∑ k ∈ Finset.range K, m * Set.indicator (Ioo 0 X) (carryNat (U k) (U k) 0) u
  -- Show `W_Q (tX X) → 0` as `X → ∞`
  have htend : Tendsto (fun X : ℝ => W_Q (fun u => (tX X u : ℝ))) atTop (𝓝 0) := by
    have hinner : Tendsto (fun X : ℝ => W_Q_inner (fun u => (tX X u : ℂ)) (fun u => (tX X u : ℂ)))
        atTop (𝓝 0) := by
      have hterm : ∀ k₁ ∈ Finset.range K, ∀ k₂ ∈ Finset.range K,
          Tendsto (fun X : ℝ => ((m : ℂ) * star (m : ℂ)) *
            W_Q_inner (fun u => (truncReal X (scalarCarryVal (U k₁) (U k₁)) u : ℂ))
                      (fun u => (truncReal X (scalarCarryVal (U k₂) (U k₂)) u : ℂ)))
            atTop (𝓝 0) := fun k₁ _ k₂ _ => by
        simpa using ((lem_E1_rational (hU_pos k₁) (hU_pos k₁)).2.1 (hU_pos k₂) (hU_pos k₂)).const_mul _
      have hsum : Tendsto (fun X : ℝ => ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
          ((m : ℂ) * star (m : ℂ)) *
            W_Q_inner (fun u => (truncReal X (scalarCarryVal (U k₁) (U k₁)) u : ℂ))
                      (fun u => (truncReal X (scalarCarryVal (U k₂) (U k₂)) u : ℂ)))
          atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.range K) fun k₁ hk₁ =>
          tendsto_finsetSum (Finset.range K) fun k₂ hk₂ => hterm k₁ hk₁ k₂ hk₂
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
      have hcoe : (fun u => (tX X u : ℂ)) =
          fun u => ∑ k ∈ Finset.range K, (m : ℂ) * (truncReal X (scalarCarryVal (U k) (U k)) u : ℂ) := by
        ext u
        simp only [tX, Nat.cast_sum, Nat.cast_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        unfold truncReal scalarCarryVal
        by_cases hu : u ∈ Ioo 0 X
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, ← carryNat_coe]; simp
        · simp [hu]
      have hstep : ∀ k ∈ Finset.range K,
          IsStepProfile (fun u => (m : ℂ) * (truncReal X (scalarCarryVal (U k) (U k)) u : ℂ)) := fun k _ =>
        ((isRealStepProfile_truncReal_carryVal (hU_pos k) (hU_pos k) le_rfl zero_lt_one hX).toComplex).smul _
      rw [hcoe, W_Q_inner_finset_sum_left _ hstep (IsStepProfile.finset_sum _ hstep)]
      refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
      rw [W_Q_inner_finset_sum_right _ (hstep k₁ hk₁) hstep]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [W_Q_inner_smul_left, W_Q_inner_smul_right]; ring
    have hre := (Complex.continuous_re.tendsto (0 : ℂ)).comp hinner
    simpa only [Function.comp_def, Complex.zero_re, W_Q, Complex.ofReal_natCast] using hre
  -- Pick `X > max u_max 1` such that `|W_Q (tX X)| < ε`
  have hev : ∀ᶠ X : ℝ in atTop, |W_Q (fun u => (tX X u : ℝ))| < ε := by
    have hball : Metric.ball (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hε
    filter_upwards [htend.eventually hball] with X hX
    simpa [Real.dist_eq] using hX
  obtain ⟨X, hX_eps, hX_ge⟩ := (hev.and (eventually_gt_atTop (max u_max 1))).exists
  have hX_pos : 0 < X := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_right u_max 1) hX_ge)
  have hX_gt_umax : u_max < X := lt_of_le_of_lt (le_max_left u_max 1) hX_ge
  refine ⟨tX X, ?_, ?_, hX_eps⟩
  · -- `IsNatStepProfile (tX X)`
    unfold IsNatStepProfile
    have hcoe : (fun u => (tX X u : ℂ)) =
        fun u => ∑ k ∈ Finset.range K, (m : ℂ) * ((Set.indicator (Ioo 0 X) (carryNat (U k) (U k) 0) u : ℕ) : ℂ) := by
      ext u; simp [tX]
    rw [hcoe]
    exact IsStepProfile.finset_sum _ fun k _ =>
      (isNatStepProfile_trunc_carryNat (hU_pos k) (hU_pos k) le_rfl zero_lt_one hX_pos).smul _
  · -- Pointwise majorant `(a u : ℝ) / 2 ≤ (tX X u : ℝ)`
    intro u
    by_cases hu : u ∈ Set.Ico u_min u_max
    · obtain ⟨k, hk, hlo, hhi⟩ := hcover K u hu.1 (hu.2.trans hu_max_lt)
      have hu_Ioo : u ∈ Ioo 0 X := ⟨lt_of_lt_of_le hu_min hu.1, hu.2.trans hX_gt_umax⟩
      have hterm_k : m * Set.indicator (Ioo 0 X) (carryNat (U k) (U k) 0) u = m := by
        rw [Set.indicator_of_mem hu_Ioo, hcarry_one k u hlo hhi, mul_one]
      have hm_le : m ≤ tX X u := by
        rw [← hterm_k]
        exact Finset.single_le_sum (f := fun j => m * Set.indicator (Ioo 0 X) (carryNat (U j) (U j) 0) u)
          (fun _ _ => Nat.zero_le _) hk
      have ha_le : (a u : ℝ) ≤ M_a := by
        have h1 := hbound u
        rwa [Complex.norm_natCast] at h1
      have hceil : M_a / 2 ≤ (m : ℝ) := Nat.le_ceil _
      calc (a u : ℝ) / 2 ≤ M_a / 2 := by linarith
        _ ≤ (m : ℝ) := hceil
        _ ≤ (tX X u : ℝ) := by exact_mod_cast hm_le
    · have ha0 : a u = 0 := by
        have := hsupp u hu
        exact_mod_cast this
      rw [ha0]; simp

/-! #### Corollary `cor:E3extend` (Extension of orders on a cluster) -/

/-- Integer shift `c ∈ ℤ` placing `θ_h = 1 - 1 / M` on side `h : (ZMod M)ˣ` and `θ_{-h} = 1 / M`
on side `-h` (`ch ≡ -1 (mod M)`). -/
def clusterShiftInt (M : ℕ) (h : (ZMod M)ˣ) : ℤ :=
  -(((h⁻¹ : (ZMod M)ˣ) : ZMod M).val : ℤ)

/-- Additive, monotone extension `D_b` of nonnegative integer core prescriptions `(b_pos, b_neg)` on
the two sides `(h₀, -h₀)` of a cluster across `N` core intervals `[ℓ i, r i)`, truncated at `X`
(`spectral-main.tex` `cor:E3extend` L14629–14669). -/
def coreExtend (F : CyclotomicFieldData) {N : ℕ} (ℓ r : Fin N → ℝ)
    (h₀ : (ZMod F.M)ˣ) (b_pos b_neg : Fin N → ℕ) (X : ℝ) : F.G → ℝ → ℝ :=
  fun g u => ∑ i : Fin N,
    ((b_pos i : ℝ) *
        truncProfile X (carryProfile F (1 / ((F.M : ℝ) * r i))
          (1 / ((F.M : ℝ) * ℓ i) - 1 / ((F.M : ℝ) * r i)) (clusterShiftInt F.M h₀)) g u +
     (b_neg i : ℝ) *
        truncProfile X (carryProfile F (1 / ((F.M : ℝ) * r i))
          (1 / ((F.M : ℝ) * ℓ i) - 1 / ((F.M : ℝ) * r i)) (clusterShiftInt F.M (-h₀))) g u)

/-- Exact arithmetic of `carryShift` under `clusterShiftInt`. -/
lemma carryShift_clusterShiftInt {M : ℕ} (hM : 3 ≤ M) (h : (ZMod M)ˣ) :
    carryShift M (clusterShiftInt M h) h = 1 - 1 / (M : ℝ) ∧
    carryShift M (clusterShiftInt M h) (-h) = 1 / (M : ℝ) ∧
    ∀ k : (ZMod M)ˣ, 1 / (M : ℝ) ≤ carryShift M (clusterShiftInt M h) k ∧
      carryShift M (clusterShiftInt M h) k ≤ 1 - 1 / (M : ℝ) := by
  have : NeZero M := ⟨by omega⟩
  have : Fact (1 < M) := ⟨by omega⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((clusterShiftInt M h : ℤ) : ZMod M) = -((h⁻¹ : (ZMod M)ˣ) : ZMod M) := by
    unfold clusterShiftInt
    simp only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hmul_h : ((clusterShiftInt M h : ℤ) : ZMod M) * (h : ZMod M) = -1 := by
    rw [hcast, neg_mul]; norm_cast; simp
  have hmul_negh : ((clusterShiftInt M h : ℤ) : ZMod M) * ((-h : (ZMod M)ˣ) : ZMod M) = 1 := by
    rw [hcast, Units.val_neg, neg_mul_neg]; norm_cast; simp
  have hval_m1 : ((-1 : ZMod M).val : ℕ) = M - 1 := by
    obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
    simp [ZMod.val_neg_one]
  have hval_1 : ((1 : ZMod M).val : ℕ) = 1 := ZMod.val_one M
  have h1m : ((M - 1 : ℕ) : ℝ) / (M : ℝ) = 1 - 1 / (M : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one, sub_div, div_self hM_pos.ne']
  refine ⟨?_, ?_, ?_⟩
  · unfold carryShift; rw [hmul_h, hval_m1, h1m]
  · unfold carryShift; rw [hmul_negh, hval_1, Nat.cast_one]
  · intro k
    have hprod_ne0 : ((clusterShiftInt M h : ℤ) : ZMod M) * (k : ZMod M) ≠ 0 := by
      rw [hcast, neg_mul, neg_ne_zero]
      exact (Units.isUnit (h⁻¹ * k)).ne_zero
    have hval_pos : 1 ≤ (((clusterShiftInt M h : ℤ) : ZMod M) * (k : ZMod M)).val := by
      have hne : (((clusterShiftInt M h : ℤ) : ZMod M) * (k : ZMod M)).val ≠ 0 := by
        intro h0
        exact hprod_ne0 ((ZMod.val_eq_zero _).mp h0)
      omega
    have hval_le : (((clusterShiftInt M h : ℤ) : ZMod M) * (k : ZMod M)).val ≤ M - 1 := by
      have := ZMod.val_lt (((clusterShiftInt M h : ℤ) : ZMod M) * (k : ZMod M))
      omega
    unfold carryShift
    constructor
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hval_pos) hM_pos.le
    · rw [← h1m]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hval_le) hM_pos.le

/-- Single-interval cluster carry evaluation below `(M - 1) * u_min`. -/
lemma carryProfile_cluster_eval (F : CyclotomicFieldData)
    {u_min ℓ r : ℝ} (hu_min : 0 < u_min)
    (hℓ_ge : u_min ≤ ℓ) (hℓr : ℓ < r) (h : (ZMod F.M)ˣ) :
    let U := 1 / ((F.M : ℝ) * r)
    let V := 1 / ((F.M : ℝ) * ℓ) - 1 / ((F.M : ℝ) * r)
    0 < U ∧ 0 < V ∧
    (∀ (g : F.G) (u : ℝ), u < u_min → carryProfile F U V (clusterShiftInt F.M h) g u = 0) ∧
    (∀ (g : F.G) (u : ℝ), F.ρ g = h → 0 < u → u < ((F.M - 1 : ℕ) : ℝ) * u_min →
      carryProfile F U V (clusterShiftInt F.M h) g u = if u ∈ Set.Ico ℓ r then 1 else 0) ∧
    (∀ (g : F.G) (u : ℝ), F.ρ g = -h → u < ((F.M - 1 : ℕ) : ℝ) * u_min →
      carryProfile F U V (clusterShiftInt F.M h) g u = 0) := by
  intro U V
  have hM3 : 3 ≤ F.M := F.M_ge_three
  have hM_pos : (0 : ℝ) < (F.M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le hu_min hℓ_ge
  have hr_pos : 0 < r := hℓ_pos.trans hℓr
  have hU_pos : 0 < U := by simp only [U]; positivity
  have hV_pos : 0 < V := by
    simp only [V]
    have : 1 / ((F.M : ℝ) * r) < 1 / ((F.M : ℝ) * ℓ) :=
      one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_left hℓr hM_pos)
    linarith
  have hUV : U + V = 1 / ((F.M : ℝ) * ℓ) := by simp only [U, V]; ring
  obtain ⟨hθ_h, hθ_negh, hθ_all⟩ := carryShift_clusterShiftInt hM3 h
  refine ⟨hU_pos, hV_pos, ?_, ?_, ?_⟩
  · -- Vanishes on `u < u_min` at every slot `g`
    intro g u hu
    unfold carryProfile
    have hθ := hθ_all (F.ρ g)
    have hθ0 : 0 ≤ carryShift F.M (clusterShiftInt F.M h) (F.ρ g) := le_trans (by positivity) hθ.1
    have hθ1 : carryShift F.M (clusterShiftInt F.M h) (F.ρ g) < 1 := by linarith [show 0 < 1 / (F.M : ℝ) by positivity]
    refine carryVal_eq_zero_of_lt hU_pos hV_pos hθ0 hθ1 ?_
    have h1m : 1 / (F.M : ℝ) ≤ 1 - carryShift F.M (clusterShiftInt F.M h) (F.ρ g) := by linarith
    have hdiv : ℓ ≤ (1 - carryShift F.M (clusterShiftInt F.M h) (F.ρ g)) / (U + V) := by
      rw [hUV, one_div, div_inv_eq_mul]
      calc ℓ = (1 / (F.M : ℝ)) * ((F.M : ℝ) * ℓ) := by field_simp [hM_pos.ne']
        _ ≤ (1 - carryShift F.M (clusterShiftInt F.M h) (F.ρ g)) * ((F.M : ℝ) * ℓ) :=
            mul_le_mul_of_nonneg_right h1m (by positivity)
    linarith
  · -- Matches `1_{[ℓ, r)}` on side `h` for `0 < u < (M - 1) * u_min`
    intro g u hg hu0 hu_hi
    unfold carryProfile carryVal
    rw [hg, hθ_h]
    simp only [hu0, ↓reduceIte]
    have hM1_cast : ((F.M - 1 : ℕ) : ℝ) = (F.M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ F.M), Nat.cast_one]
    have hM3R : (3 : ℝ) ≤ (F.M : ℝ) := by exact_mod_cast hM3
    have hu_lt_ℓ : u < ((F.M : ℝ) - 1) * ℓ := by
      have : ((F.M - 1 : ℕ) : ℝ) * u_min ≤ ((F.M - 1 : ℕ) : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_left hℓ_ge (Nat.cast_nonneg _)
      rw [hM1_cast] at this hu_hi; linarith
    have hu_lt_r : u < ((F.M : ℝ) - 1) * r := by
      have : ((F.M : ℝ) - 1) * ℓ < ((F.M : ℝ) - 1) * r :=
        mul_lt_mul_of_pos_left hℓr (by linarith only [hM3R])
      linarith
    -- `⌊V * u⌋ = 0`
    have hVu_lt : V * u < 1 := by
      have hV_le : V < 1 / ((F.M : ℝ) * ℓ) := by simp only [V]; linarith
      have h1 : V * u < (1 / ((F.M : ℝ) * ℓ)) * (((F.M : ℝ) - 1) * ℓ) :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right hV_le hu0)
          (mul_le_mul_of_nonneg_left hu_lt_ℓ.le (by positivity))
      have h2 : (1 / ((F.M : ℝ) * ℓ)) * (((F.M : ℝ) - 1) * ℓ) = 1 - 1 / (F.M : ℝ) := by
        field_simp [hM_pos.ne', hℓ_pos.ne']
      linarith [show 0 < 1 / (F.M : ℝ) by positivity]
    have hfV : ⌊V * u⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by positivity, hVu_lt⟩
    -- `⌊(U + V) * u + (1 - 1 / M)⌋ = if ℓ ≤ u then 1 else 0`
    have hUV_expr : (U + V) * u + (1 - 1 / (F.M : ℝ)) = 1 + (u - ℓ) / ((F.M : ℝ) * ℓ) := by
      rw [hUV]; field_simp [hM_pos.ne', hℓ_pos.ne']; ring
    have hUV_lt2 : (U + V) * u + (1 - 1 / (F.M : ℝ)) < 2 := by
      rw [hUV_expr]
      have : (u - ℓ) / ((F.M : ℝ) * ℓ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hUV_nn : 0 ≤ (U + V) * u + (1 - 1 / (F.M : ℝ)) := by
      have hM1 : (1 : ℝ) ≤ (F.M : ℝ) := by exact_mod_cast (by omega : 1 ≤ F.M)
      have : 1 / (F.M : ℝ) ≤ 1 := div_le_one_of_le₀ hM1 hM_pos.le
      have : 0 ≤ (U + V) * u := by positivity
      linarith
    have hfUV : ⌊(U + V) * u + (1 - 1 / (F.M : ℝ))⌋ = if ℓ ≤ u then 1 else 0 := by
      split_ifs with hℓu
      · refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
        · rw [hUV_expr]; norm_num; exact div_nonneg (by linarith) (by positivity)
        · simp only [Int.cast_one]; linarith only [hUV_lt2]
      · refine Int.floor_eq_zero_iff.mpr ⟨hUV_nn, ?_⟩
        rw [hUV_expr]
        have : (u - ℓ) / ((F.M : ℝ) * ℓ) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
        linarith
    -- `⌊U * u + (1 - 1 / M)⌋ = if r ≤ u then 1 else 0`
    have hU_expr : U * u + (1 - 1 / (F.M : ℝ)) = 1 + (u - r) / ((F.M : ℝ) * r) := by
      simp only [U]; field_simp [hM_pos.ne', hr_pos.ne']; ring
    have hU_lt2 : U * u + (1 - 1 / (F.M : ℝ)) < 2 := by
      rw [hU_expr]
      have : (u - r) / ((F.M : ℝ) * r) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hU_nn : 0 ≤ U * u + (1 - 1 / (F.M : ℝ)) := by
      have hM1 : (1 : ℝ) ≤ (F.M : ℝ) := by exact_mod_cast (by omega : 1 ≤ F.M)
      have : 1 / (F.M : ℝ) ≤ 1 := div_le_one_of_le₀ hM1 hM_pos.le
      have : 0 ≤ U * u := by positivity
      linarith
    have hfU : ⌊U * u + (1 - 1 / (F.M : ℝ))⌋ = if r ≤ u then 1 else 0 := by
      split_ifs with hru
      · refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
        · rw [hU_expr]; norm_num; exact div_nonneg (by linarith) (by positivity)
        · simp only [Int.cast_one]; linarith only [hU_lt2]
      · refine Int.floor_eq_zero_iff.mpr ⟨hU_nn, ?_⟩
        rw [hU_expr]
        have : (u - r) / ((F.M : ℝ) * r) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
        linarith
    rw [hfUV, hfU, hfV]
    by_cases hℓu : ℓ ≤ u <;> by_cases hru : r ≤ u
    · have hnot : u ∉ Set.Ico ℓ r := fun h => not_lt_of_ge hru h.2
      simp [hℓu, hru, hnot]
    · have hmem : u ∈ Set.Ico ℓ r := ⟨hℓu, lt_of_not_ge hru⟩
      simp [hℓu, hru, hmem]
    · exfalso; exact hℓu (hℓr.le.trans hru)
    · have hnot : u ∉ Set.Ico ℓ r := fun h => hℓu h.1
      simp [hℓu, hru, hnot]
  · -- Vanishes on opposite side `-h` for `u < (M - 1) * u_min`
    intro g u hg hu_hi
    unfold carryProfile
    rw [hg, hθ_negh]
    have hθ0 : 0 ≤ 1 / (F.M : ℝ) := by positivity
    have hθ1 : 1 / (F.M : ℝ) < 1 := by
      have : (1 : ℝ) < (F.M : ℝ) := by exact_mod_cast (by omega : 1 < F.M)
      exact (div_lt_one hM_pos).mpr this
    refine carryVal_eq_zero_of_lt hU_pos hV_pos hθ0 hθ1 ?_
    have hM1_cast : ((F.M - 1 : ℕ) : ℝ) = (F.M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ F.M), Nat.cast_one]
    have hbound : (1 - 1 / (F.M : ℝ)) / (U + V) = ((F.M - 1 : ℕ) : ℝ) * ℓ := by
      rw [hUV, hM1_cast]; field_simp [hM_pos.ne', hℓ_pos.ne']
    rw [hbound]
    have : ((F.M - 1 : ℕ) : ℝ) * u_min ≤ ((F.M - 1 : ℕ) : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_left hℓ_ge (Nat.cast_nonneg _)
    linarith

/-- **Corollary `cor:E3extend` (Extension of orders, `spectral-main.tex` L14629–14669)**:
for any odd prime `M` unramified in `E₀`, any core `[u_min, u_max)` with `(M - 1) * u_min > u_max`,
and any partition of the core into `N` disjoint intervals `[ℓ i, r i)`:
1. `coreExtend` is additive and monotone in `(b_pos, b_neg)`;
2. the total number of elementary carries is `∑ i, (b_pos i + b_neg i) ≤ 2 * N * b_max ≤ 4 * N * b_max`;
3. `coreExtend` is a compactly supported real slot step profile for every `X > u_max`;
4. for every `X > u_max`, on the core `[ℓ i, r i)` it equals `b_pos i` on side `h₀` and `b_neg i`
   on side `-h₀`;
5. it vanishes below `u_min` on EVERY slot, and vanishes on `[u_max, (M - 1) * u_min)` on BOTH
   sides `{h₀, -h₀}` of the chosen cluster;
6. for any two fixed prescriptions (even on different clusters `h₀, h₀'`) and any fixed compactly
   supported real slot step profile `w`, as `X → ∞`:
   - `W_inner F (D_b X) (D_{b'} X) → 0`,
   - `W_energy F (D_b X) → 0`,
   - `W_inner F (D_b X) w → 0`,
   - `W_energy F (D_b X + w) → W_energy F w`. -/
theorem cor_E3extend (F : CyclotomicFieldData)
    {u_min u_max : ℝ} (hu_min : 0 < u_min) (hsep : u_max < ((F.M - 1 : ℕ) : ℝ) * u_min)
    {N : ℕ} (ℓ r : Fin N → ℝ)
    (hcore : ∀ i : Fin N, u_min ≤ ℓ i ∧ ℓ i < r i ∧ r i ≤ u_max)
    (hdisj : ∀ i j : Fin N, i ≠ j → Disjoint (Set.Ico (ℓ i) (r i)) (Set.Ico (ℓ j) (r j)))
    (h₀ : (ZMod F.M)ˣ) (b_pos b_neg : Fin N → ℕ) :
    -- (1) Additivity
    (∀ (b_pos' b_neg' : Fin N → ℕ) (X : ℝ) (g : F.G) (u : ℝ),
      coreExtend F ℓ r h₀ (fun i => b_pos i + b_pos' i) (fun i => b_neg i + b_neg' i) X g u =
        coreExtend F ℓ r h₀ b_pos b_neg X g u + coreExtend F ℓ r h₀ b_pos' b_neg' X g u) ∧
    -- (2) Monotonicity
    (∀ (b_pos' b_neg' : Fin N → ℕ), (∀ i, b_pos i ≤ b_pos' i) → (∀ i, b_neg i ≤ b_neg' i) →
      ∀ (X : ℝ) (g : F.G) (u : ℝ),
        coreExtend F ℓ r h₀ b_pos b_neg X g u ≤ coreExtend F ℓ r h₀ b_pos' b_neg' X g u) ∧
    -- (3) Carry count bound `≤ 2 * N * b_max` (hence `≤ 4 * N * b_max`)
    (∀ b_max : ℕ, (∀ i, b_pos i ≤ b_max) → (∀ i, b_neg i ≤ b_max) →
      ∑ i : Fin N, (b_pos i + b_neg i) ≤ 2 * N * b_max) ∧
    -- (4) Compactly supported real slot step profile for all `X > 0`
    (∀ X : ℝ, 0 < X → IsRealSlotStepProfile (coreExtend F ℓ r h₀ b_pos b_neg X)) ∧
    -- (5) Core agreement & vanishing below `u_min` and in the cluster gap `[u_max, (M - 1) * u_min)`
    (∀ X : ℝ, u_max < X →
      (∀ (g : F.G) (i : Fin N) (u : ℝ), u ∈ Set.Ico (ℓ i) (r i) →
        (F.ρ g = h₀ → coreExtend F ℓ r h₀ b_pos b_neg X g u = (b_pos i : ℝ)) ∧
        (F.ρ g = -h₀ → coreExtend F ℓ r h₀ b_pos b_neg X g u = (b_neg i : ℝ))) ∧
      (∀ (g : F.G) (u : ℝ), u < u_min → coreExtend F ℓ r h₀ b_pos b_neg X g u = 0) ∧
      (∀ (g : F.G) (u : ℝ), (F.ρ g = h₀ ∨ F.ρ g = -h₀) →
        u_max ≤ u → u < ((F.M - 1 : ℕ) : ℝ) * u_min →
        coreExtend F ℓ r h₀ b_pos b_neg X g u = 0)) ∧
    -- (6) Nullity limits as `X → ∞` (for any second cluster `h₀'`, any `b'`, and any fixed step profile `w`)
    (∀ (h₀' : (ZMod F.M)ˣ) (b_pos' b_neg' : Fin N → ℕ),
      Tendsto (fun X : ℝ => W_inner F
        (fun g u => (coreExtend F ℓ r h₀ b_pos b_neg X g u : ℂ))
        (fun g u => (coreExtend F ℓ r h₀' b_pos' b_neg' X g u : ℂ))) atTop (𝓝 0)) ∧
    Tendsto (fun X : ℝ => W_energy F (coreExtend F ℓ r h₀ b_pos b_neg X)) atTop (𝓝 0) ∧
    (∀ {w : F.G → ℝ → ℂ}, IsSlotStepProfile w →
      Tendsto (fun X : ℝ => W_inner F
        (fun g u => (coreExtend F ℓ r h₀ b_pos b_neg X g u : ℂ)) w) atTop (𝓝 0)) ∧
    (∀ {w : F.G → ℝ → ℝ}, IsRealSlotStepProfile w →
      Tendsto (fun X : ℝ => W_energy F (fun g u => coreExtend F ℓ r h₀ b_pos b_neg X g u + w g u))
        atTop (𝓝 (W_energy F w))) := by
  let U : Fin N → ℝ := fun i => 1 / ((F.M : ℝ) * r i)
  let V : Fin N → ℝ := fun i => 1 / ((F.M : ℝ) * ℓ i) - 1 / ((F.M : ℝ) * r i)
  have heval : ∀ (h : (ZMod F.M)ˣ) (i : Fin N),
      0 < U i ∧ 0 < V i ∧
      (∀ (g : F.G) (u : ℝ), u < u_min → carryProfile F (U i) (V i) (clusterShiftInt F.M h) g u = 0) ∧
      (∀ (g : F.G) (u : ℝ), F.ρ g = h → 0 < u → u < ((F.M - 1 : ℕ) : ℝ) * u_min →
        carryProfile F (U i) (V i) (clusterShiftInt F.M h) g u = if u ∈ Set.Ico (ℓ i) (r i) then 1 else 0) ∧
      (∀ (g : F.G) (u : ℝ), F.ρ g = -h → u < ((F.M - 1 : ℕ) : ℝ) * u_min →
        carryProfile F (U i) (V i) (clusterShiftInt F.M h) g u = 0) := fun h i =>
    carryProfile_cluster_eval F hu_min (hcore i).1 (hcore i).2.1 h
  have hU_pos : ∀ i : Fin N, 0 < U i := fun i => (heval h₀ i).1
  have hV_pos : ∀ i : Fin N, 0 < V i := fun i => (heval h₀ i).2.1
  have hstep_ext : ∀ (h : (ZMod F.M)ˣ) (bp bn : Fin N → ℕ) (X : ℝ), 0 < X →
      IsRealSlotStepProfile (coreExtend F ℓ r h bp bn X) := by
    intro h bp bn X hX g
    -- Build finite sum of scaled real step profiles cleanly via `Finset.induction`
    have hreal_add : ∀ {f₁ f₂ : ℝ → ℝ}, IsRealStepProfile f₁ → IsRealStepProfile f₂ →
        IsRealStepProfile (fun u => f₁ u + f₂ u) := by
      intro f₁ f₂ ⟨p₁, hp₁, hv₁⟩ ⟨p₂, hp₂, hv₂⟩
      refine ⟨p₁ ++ p₂, fun p hp => (List.mem_append.mp hp).elim (hp₁ p) (hp₂ p), fun u => ?_⟩
      simp [hv₁ u, hv₂ u, List.map_append, List.sum_append]
    have hreal_smul : ∀ (a : ℝ) {f : ℝ → ℝ}, IsRealStepProfile f → IsRealStepProfile (fun u => a * f u) := by
      intro a f ⟨pf, hpf, hvf⟩
      refine ⟨pf.map fun p => (p.1, p.2.1, a * p.2.2), ?_, ?_⟩
      · intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact hpf p hp
      · intro u; dsimp only; rw [hvf u]; clear hpf hvf
        induction pf with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, mul_add, ih]
          by_cases hu : u ∈ Set.Ico p.1 p.2.1 <;> simp [hu]
    have hreal_sum : ∀ (s : Finset (Fin N)) (f : Fin N → ℝ → ℝ),
        (∀ i ∈ s, IsRealStepProfile (f i)) → IsRealStepProfile (fun u => ∑ i ∈ s, f i u) := by
      intro s f hf
      classical
      induction s using Finset.induction_on with
      | empty => exact ⟨[], by simp, by simp⟩
      | @insert a s ha ih =>
        have heq : (fun u => ∑ i ∈ insert a s, f i u) = fun u => f a u + ∑ i ∈ s, f i u := by
          ext u; exact Finset.sum_insert ha
        rw [heq]
        exact hreal_add (hf a (Finset.mem_insert_self a s))
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact hreal_sum Finset.univ _ fun i _ =>
      hreal_add
        (hreal_smul (bp i : ℝ) (isRealSlotStepProfile_truncProfile_carryProfile F (hU_pos i) (hV_pos i)
          (clusterShiftInt F.M h) hX g))
        (hreal_smul (bn i : ℝ) (isRealSlotStepProfile_truncProfile_carryProfile F (hU_pos i) (hV_pos i)
          (clusterShiftInt F.M (-h)) hX g))
  have hpair_lim : ∀ (h₀' : (ZMod F.M)ˣ) (b_pos' b_neg' : Fin N → ℕ),
      Tendsto (fun X : ℝ => W_inner F
        (fun g u => (coreExtend F ℓ r h₀ b_pos b_neg X g u : ℂ))
        (fun g u => (coreExtend F ℓ r h₀' b_pos' b_neg' X g u : ℂ))) atTop (𝓝 0) := by
    intro h₀' b_pos' b_neg'
    have hterm : ∀ (i j : Fin N),
        Tendsto (fun X : ℝ =>
          ((b_pos i : ℂ) * star (b_pos' j : ℂ)) * W_inner F
            (fun g u => (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M h₀)) g u : ℂ))
            (fun g u => (truncProfile X (carryProfile F (U j) (V j) (clusterShiftInt F.M h₀')) g u : ℂ)) +
          ((b_pos i : ℂ) * star (b_neg' j : ℂ)) * W_inner F
            (fun g u => (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M h₀)) g u : ℂ))
            (fun g u => (truncProfile X (carryProfile F (U j) (V j) (clusterShiftInt F.M (-h₀'))) g u : ℂ)) +
          ((b_neg i : ℂ) * star (b_pos' j : ℂ)) * W_inner F
            (fun g u => (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M (-h₀))) g u : ℂ))
            (fun g u => (truncProfile X (carryProfile F (U j) (V j) (clusterShiftInt F.M h₀')) g u : ℂ)) +
          ((b_neg i : ℂ) * star (b_neg' j : ℂ)) * W_inner F
            (fun g u => (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M (-h₀))) g u : ℂ))
            (fun g u => (truncProfile X (carryProfile F (U j) (V j) (clusterShiftInt F.M (-h₀'))) g u : ℂ)))
          atTop (𝓝 0) := fun i j => by
      have h1 := (lem_E1_pair F (hU_pos i) (hV_pos i) (hU_pos j) (hV_pos j)
        (clusterShiftInt F.M h₀) (clusterShiftInt F.M h₀')).const_mul ((b_pos i : ℂ) * star (b_pos' j : ℂ))
      have h2 := (lem_E1_pair F (hU_pos i) (hV_pos i) (hU_pos j) (hV_pos j)
        (clusterShiftInt F.M h₀) (clusterShiftInt F.M (-h₀'))).const_mul ((b_pos i : ℂ) * star (b_neg' j : ℂ))
      have h3 := (lem_E1_pair F (hU_pos i) (hV_pos i) (hU_pos j) (hV_pos j)
        (clusterShiftInt F.M (-h₀)) (clusterShiftInt F.M h₀')).const_mul ((b_neg i : ℂ) * star (b_pos' j : ℂ))
      have h4 := (lem_E1_pair F (hU_pos i) (hV_pos i) (hU_pos j) (hV_pos j)
        (clusterShiftInt F.M (-h₀)) (clusterShiftInt F.M (-h₀'))).const_mul ((b_neg i : ℂ) * star (b_neg' j : ℂ))
      simpa using ((h1.add h2).add h3).add h4
    have hsum : Tendsto (fun X : ℝ => ∑ i : Fin N, ∑ j : Fin N, (
        ((b_pos i : ℂ) * star (b_pos' j : ℂ)) * W_inner F
          (fun g u => (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M h₀)) g u : ℂ))
          (fun g u => (truncProfile X (carryProfile F (U j) (V j) (clusterShiftInt F.M h₀')) g u : ℂ)) +
        ((b_pos i : ℂ) * star (b_neg' j : ℂ)) * W_inner F
          (fun g u => (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M h₀)) g u : ℂ))
          (fun g u => (truncProfile X (carryProfile F (U j) (V j) (clusterShiftInt F.M (-h₀'))) g u : ℂ)) +
        ((b_neg i : ℂ) * star (b_pos' j : ℂ)) * W_inner F
          (fun g u => (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M (-h₀))) g u : ℂ))
          (fun g u => (truncProfile X (carryProfile F (U j) (V j) (clusterShiftInt F.M h₀')) g u : ℂ)) +
        ((b_neg i : ℂ) * star (b_neg' j : ℂ)) * W_inner F
          (fun g u => (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M (-h₀))) g u : ℂ))
          (fun g u => (truncProfile X (carryProfile F (U j) (V j) (clusterShiftInt F.M (-h₀'))) g u : ℂ))))
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ => hterm i j
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have hpiece : ∀ (h : (ZMod F.M)ˣ) (bp bn : Fin N → ℕ) (i : Fin N),
        IsSlotStepProfile (fun g u => (bp i : ℂ) *
            (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M h)) g u : ℂ) +
          (bn i : ℂ) *
            (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M (-h))) g u : ℂ)) :=
      fun h bp bn i g =>
        ((isRealSlotStepProfile_truncProfile_carryProfile F (hU_pos i) (hV_pos i) (clusterShiftInt F.M h) hX g).toComplex.smul _).add
        ((isRealSlotStepProfile_truncProfile_carryProfile F (hU_pos i) (hV_pos i) (clusterShiftInt F.M (-h)) hX g).toComplex.smul _)
    have hcast : ∀ (h : (ZMod F.M)ˣ) (bp bn : Fin N → ℕ),
        (fun g u => (coreExtend F ℓ r h bp bn X g u : ℂ)) =
        fun g u => ∑ i : Fin N, ((bp i : ℂ) *
            (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M h)) g u : ℂ) +
          (bn i : ℂ) *
            (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M (-h))) g u : ℂ)) := fun h bp bn => by
      ext g u; simp [coreExtend, U, V]
    rw [hcast h₀ b_pos b_neg, hcast h₀' b_pos' b_neg',
      W_inner_finset_sum_left F Finset.univ (fun i _ => hpiece h₀ b_pos b_neg i)
        (fun g => IsStepProfile.finset_sum Finset.univ fun j _ => hpiece h₀' b_pos' b_neg' j g)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [W_inner_finset_sum_right F Finset.univ (hpiece h₀ b_pos b_neg i)
      (fun j _ => hpiece h₀' b_pos' b_neg' j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsp1 : IsSlotStepProfile (fun g u => (b_pos i : ℂ) *
        (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M h₀)) g u : ℂ)) := fun g =>
      (isRealSlotStepProfile_truncProfile_carryProfile F (hU_pos i) (hV_pos i) (clusterShiftInt F.M h₀) hX g).toComplex.smul _
    have hsp2 : IsSlotStepProfile (fun g u => (b_neg i : ℂ) *
        (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M (-h₀))) g u : ℂ)) := fun g =>
      (isRealSlotStepProfile_truncProfile_carryProfile F (hU_pos i) (hV_pos i) (clusterShiftInt F.M (-h₀)) hX g).toComplex.smul _
    have hsp3 : IsSlotStepProfile (fun g u => (b_pos' j : ℂ) *
        (truncProfile X (carryProfile F (U j) (V j) (clusterShiftInt F.M h₀')) g u : ℂ)) := fun g =>
      (isRealSlotStepProfile_truncProfile_carryProfile F (hU_pos j) (hV_pos j) (clusterShiftInt F.M h₀') hX g).toComplex.smul _
    have hsp4 : IsSlotStepProfile (fun g u => (b_neg' j : ℂ) *
        (truncProfile X (carryProfile F (U j) (V j) (clusterShiftInt F.M (-h₀'))) g u : ℂ)) := fun g =>
      (isRealSlotStepProfile_truncProfile_carryProfile F (hU_pos j) (hV_pos j) (clusterShiftInt F.M (-h₀')) hX g).toComplex.smul _
    rw [W_inner_add_left F hsp1 hsp2 (fun g => (hsp3 g).add (hsp4 g)),
      W_inner_add_right F hsp1 hsp3 hsp4, W_inner_add_right F hsp2 hsp3 hsp4]
    simp_rw [W_inner_smul_left, W_inner_smul_right]
    ring
  have henergy_lim : Tendsto (fun X : ℝ => W_energy F (coreExtend F ℓ r h₀ b_pos b_neg X)) atTop (𝓝 0) := by
    have hre := (Complex.continuous_re.tendsto (0 : ℂ)).comp (hpair_lim h₀ b_pos b_neg)
    simpa only [Function.comp_def, Complex.zero_re, W_energy] using hre
  have htest_lim : ∀ {w : F.G → ℝ → ℂ}, IsSlotStepProfile w →
      Tendsto (fun X : ℝ => W_inner F
        (fun g u => (coreExtend F ℓ r h₀ b_pos b_neg X g u : ℂ)) w) atTop (𝓝 0) := by
    intro w hw
    have hsum : Tendsto (fun X : ℝ => ∑ i : Fin N, (
        (b_pos i : ℂ) * W_inner F
          (fun g u => (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M h₀)) g u : ℂ)) w +
        (b_neg i : ℂ) * W_inner F
          (fun g u => (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M (-h₀))) g u : ℂ)) w))
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ =>
        ((lem_E1_test F (hU_pos i) (hV_pos i) (clusterShiftInt F.M h₀) hw).const_mul (b_pos i : ℂ)).add
        ((lem_E1_test F (hU_pos i) (hV_pos i) (clusterShiftInt F.M (-h₀)) hw).const_mul (b_neg i : ℂ))
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have hcast : (fun g u => (coreExtend F ℓ r h₀ b_pos b_neg X g u : ℂ)) =
        fun g u => ∑ i : Fin N, ((b_pos i : ℂ) *
            (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M h₀)) g u : ℂ) +
          (b_neg i : ℂ) *
            (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M (-h₀))) g u : ℂ)) := by
      ext g u; simp [coreExtend, U, V]
    have hpiece : ∀ i : Fin N, IsSlotStepProfile (fun g u =>
        (b_pos i : ℂ) * (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M h₀)) g u : ℂ) +
        (b_neg i : ℂ) * (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M (-h₀))) g u : ℂ)) :=
      fun i g =>
        ((isRealSlotStepProfile_truncProfile_carryProfile F (hU_pos i) (hV_pos i) (clusterShiftInt F.M h₀) hX g).toComplex.smul _).add
        ((isRealSlotStepProfile_truncProfile_carryProfile F (hU_pos i) (hV_pos i) (clusterShiftInt F.M (-h₀)) hX g).toComplex.smul _)
    rw [hcast, W_inner_finset_sum_left F Finset.univ (fun i _ => hpiece i) hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsp1 : IsSlotStepProfile (fun g u => (b_pos i : ℂ) *
        (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M h₀)) g u : ℂ)) := fun g =>
      (isRealSlotStepProfile_truncProfile_carryProfile F (hU_pos i) (hV_pos i) (clusterShiftInt F.M h₀) hX g).toComplex.smul _
    have hsp2 : IsSlotStepProfile (fun g u => (b_neg i : ℂ) *
        (truncProfile X (carryProfile F (U i) (V i) (clusterShiftInt F.M (-h₀))) g u : ℂ)) := fun g =>
      (isRealSlotStepProfile_truncProfile_carryProfile F (hU_pos i) (hV_pos i) (clusterShiftInt F.M (-h₀)) hX g).toComplex.smul _
    rw [W_inner_add_left F hsp1 hsp2 hw, W_inner_smul_left, W_inner_smul_left]
  refine ⟨?_, ?_, ?_, hstep_ext h₀ b_pos b_neg, ?_, hpair_lim, henergy_lim, htest_lim, ?_⟩
  · -- (1) Additivity
    intro b_pos' b_neg' X g u
    unfold coreExtend
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  · -- (2) Monotonicity
    intro b_pos' b_neg' hle1 hle2 X g u
    unfold coreExtend
    refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_right (by exact_mod_cast hle1 i) ?_
      unfold truncProfile carryProfile
      by_cases hu : u ∈ Ioo 0 X
      · rw [Set.indicator_of_mem hu]; exact carryVal_nonneg _ _ _ _
      · rw [Set.indicator_of_notMem hu]
    · refine mul_le_mul_of_nonneg_right (by exact_mod_cast hle2 i) ?_
      unfold truncProfile carryProfile
      by_cases hu : u ∈ Ioo 0 X
      · rw [Set.indicator_of_mem hu]; exact carryVal_nonneg _ _ _ _
      · rw [Set.indicator_of_notMem hu]
  · -- (3) Carry count bound
    intro b_max hle1 hle2
    calc ∑ i : Fin N, (b_pos i + b_neg i)
        ≤ ∑ _i : Fin N, (b_max + b_max) := Finset.sum_le_sum fun i _ => add_le_add (hle1 i) (hle2 i)
      _ = N * (b_max + b_max) := by simp
      _ = 2 * N * b_max := by ring
  · -- (5) Core agreement & vanishing
    intro X hX_gt
    refine ⟨?_, ?_, ?_⟩
    · intro g i u hu
      have hu0 : 0 < u := lt_of_lt_of_le hu_min ((hcore i).1.trans hu.1)
      have hu_lt_umax : u < u_max := lt_of_lt_of_le hu.2 (hcore i).2.2
      have hu_Ioo : u ∈ Ioo 0 X := ⟨hu0, hu_lt_umax.trans hX_gt⟩
      have hu_lt_gap : u < ((F.M - 1 : ℕ) : ℝ) * u_min := hu_lt_umax.trans hsep
      constructor
      · intro hg
        unfold coreExtend
        have hterm : ∀ j : Fin N,
            ((b_pos j : ℝ) * truncProfile X (carryProfile F (1 / ((F.M : ℝ) * r j))
                (1 / ((F.M : ℝ) * ℓ j) - 1 / ((F.M : ℝ) * r j)) (clusterShiftInt F.M h₀)) g u +
             (b_neg j : ℝ) * truncProfile X (carryProfile F (1 / ((F.M : ℝ) * r j))
                (1 / ((F.M : ℝ) * ℓ j) - 1 / ((F.M : ℝ) * r j)) (clusterShiftInt F.M (-h₀))) g u) =
            if j = i then (b_pos i : ℝ) else 0 := fun j => by
          unfold truncProfile
          rw [Set.indicator_of_mem hu_Ioo, Set.indicator_of_mem hu_Ioo]
          have h1 := (heval h₀ j).2.2.2.1 g u hg hu0 hu_lt_gap
          have h2 := (heval (-h₀) j).2.2.2.2 g u (by rw [neg_neg]; exact hg) hu_lt_gap
          dsimp only [U, V] at h1 h2
          rw [h1, h2, mul_zero, add_zero]
          by_cases hji : j = i
          · subst hji; simp [hu]
          · have hnot : u ∉ Set.Ico (ℓ j) (r j) :=
              fun hj => (Set.disjoint_left.mp (hdisj j i hji) hj) hu
            simp [hji, hnot]
        simp_rw [hterm]
        simp
      · intro hg
        unfold coreExtend
        have hterm : ∀ j : Fin N,
            ((b_pos j : ℝ) * truncProfile X (carryProfile F (1 / ((F.M : ℝ) * r j))
                (1 / ((F.M : ℝ) * ℓ j) - 1 / ((F.M : ℝ) * r j)) (clusterShiftInt F.M h₀)) g u +
             (b_neg j : ℝ) * truncProfile X (carryProfile F (1 / ((F.M : ℝ) * r j))
                (1 / ((F.M : ℝ) * ℓ j) - 1 / ((F.M : ℝ) * r j)) (clusterShiftInt F.M (-h₀))) g u) =
            if j = i then (b_neg i : ℝ) else 0 := fun j => by
          unfold truncProfile
          rw [Set.indicator_of_mem hu_Ioo, Set.indicator_of_mem hu_Ioo]
          have h1 := (heval h₀ j).2.2.2.2 g u hg hu_lt_gap
          have h2 := (heval (-h₀) j).2.2.2.1 g u hg hu0 hu_lt_gap
          dsimp only [U, V] at h1 h2
          rw [h1, h2, mul_zero, zero_add]
          by_cases hji : j = i
          · subst hji; simp [hu]
          · have hnot : u ∉ Set.Ico (ℓ j) (r j) :=
              fun hj => (Set.disjoint_left.mp (hdisj j i hji) hj) hu
            simp [hji, hnot]
        simp_rw [hterm]
        simp
    · intro g u hu
      unfold coreExtend
      refine Finset.sum_eq_zero fun i _ => ?_
      unfold truncProfile
      by_cases hI : u ∈ Ioo 0 X
      · rw [Set.indicator_of_mem hI, Set.indicator_of_mem hI,
          (heval h₀ i).2.2.1 g u hu, (heval (-h₀) i).2.2.1 g u hu]; ring
      · rw [Set.indicator_of_notMem hI, Set.indicator_of_notMem hI]; ring
    · intro g u hg hu_ge hu_lt
      unfold coreExtend
      refine Finset.sum_eq_zero fun i _ => ?_
      have hu0 : 0 < u :=
        lt_of_lt_of_le hu_min ((hcore i).1.trans ((hcore i).2.1.le.trans ((hcore i).2.2.trans hu_ge)))
      have hnot : u ∉ Set.Ico (ℓ i) (r i) := fun h => not_lt_of_ge ((hcore i).2.2.trans hu_ge) h.2
      unfold truncProfile
      by_cases hI : u ∈ Ioo 0 X
      · rw [Set.indicator_of_mem hI, Set.indicator_of_mem hI]
        rcases hg with hg | hg
        · rw [(heval h₀ i).2.2.2.1 g u hg hu0 hu_lt, (heval (-h₀) i).2.2.2.2 g u (by rw [neg_neg]; exact hg) hu_lt]
          simp [hnot]
        · rw [(heval h₀ i).2.2.2.2 g u hg hu_lt, (heval (-h₀) i).2.2.2.1 g u hg hu0 hu_lt]
          simp [hnot]
      · rw [Set.indicator_of_notMem hI, Set.indicator_of_notMem hI]; ring
  · -- `W_energy (D_b X + w) → W_energy w`
    intro w hw
    have hw_c : IsSlotStepProfile (fun g u => (w g u : ℂ)) := fun g => (hw g).toComplex
    have hre : Tendsto (fun X : ℝ => (W_inner F
        (fun g u => (coreExtend F ℓ r h₀ b_pos b_neg X g u : ℂ))
        (fun g u => (w g u : ℂ))).re) atTop (𝓝 0) := by
      have := (Complex.continuous_re.tendsto (0 : ℂ)).comp (htest_lim hw_c)
      simpa only [Function.comp_def, Complex.zero_re] using this
    have hlim : Tendsto (fun X : ℝ => W_energy F (coreExtend F ℓ r h₀ b_pos b_neg X) +
        2 * (W_inner F (fun g u => (coreExtend F ℓ r h₀ b_pos b_neg X g u : ℂ))
          (fun g u => (w g u : ℂ))).re + W_energy F w) atTop (𝓝 (W_energy F w)) := by
      simpa using (henergy_lim.add (hre.const_mul 2)).add tendsto_const_nhds
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    exact (W_energy_add F (hstep_ext h₀ b_pos b_neg X hX) hw).symm

end TwoBand.Height

