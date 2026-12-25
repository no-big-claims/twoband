import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Polynomial Deformation at Infinity (`spectral-main.tex` §5.3)

Formalizes Section 5.3 of `spectral-main.tex` (polynomial deformation & Jacobi-group
quadratic-form algebra leading to `lem:A4`):
1. The penalty function `f(τ) = (τ (C₀ + (log τ - 1)/2))₊` (`eq:A4-penalty`), its
   Cauchy exponent inequality, and Stirling's upper bound `k! (e/k)^k ≤ e √k`.
2. The multivariable Hermite polynomial array `A_k(y, Z)` (`eq:A4-Hermite`), specialization
   at `Z = 0` and at degree `≤ 2`, rescaling, and the elementary multivariable Cauchy
   estimate on arbitrary polytori.
3. Complex symmetric contractions `v ↦ v + Ξ v̄`, the quadratic form `Q_Ξ(W) = Re(v^* W)`,
   one-dimensional specialization, exact square completion, continuity on `{‖Ξ‖_op < 1} × ℂ^m`,
   and the penalized Frobenius norm bound (`eq:A4-norm`).
4. Unitary rotation invariance, translation formula (`eq:A4-trans`), node matrix setup,
   the Jacobi-group change-of-form lemma (`lem:A4-change`: `eq:A4-squeeze` and `eq:A4-change`),
   and the single-node identity (`eq:A4-node`).
5. Cascade recursion from the tail to `H`, closed-polydisk contraction & holomorphicity,
   exact polytorus telescoping, transfer recursion (`eq:A4-transfer`), triangular frequency
   structure & perturbed recursion error propagation, and unit-circle / finite-alphabet
   noise moments (`eq:A4-average`).
6. Polydisk Taylor approximation (scalar and symmetric-matrix versions), density of
   `p`-integral combinations `ℤ_(p) + ℤ_(p) α ⊂ ℂ`, coefficient approximation preserving
   monomial support, the phase-cancellation multiplier `Φ(V, D)` (`eq:A4-mult`), and
   the uniform deformed norm estimate leading to `lem:A4`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Archimedean

open scoped BigOperators Classical Matrix ComplexOrder Matrix.Norms.L2Operator Nat

/-! ## Section 1: Penalty Function (`eq:A4-penalty`) and Stirling Upper Bound -/

/-- The penalty function `f(τ) = max 0 (τ * (C₀ + (log τ - 1)/2))` for `τ > 0`, `f(0) = 0`
(`eq:A4-penalty`). -/
def penalty (C₀ τ : ℝ) : ℝ :=
  if τ ≤ 0 then 0 else max 0 (τ * (C₀ + (Real.log τ - 1) / 2))

@[simp]
lemma penalty_zero (C₀ : ℝ) : penalty C₀ 0 = 0 := by
  simp [penalty]

lemma penalty_of_pos {C₀ τ : ℝ} (hτ : 0 < τ) :
    penalty C₀ τ = max 0 (τ * (C₀ + (Real.log τ - 1) / 2)) := by
  simp [penalty, not_le.mpr hτ]

lemma penalty_nonneg (C₀ τ : ℝ) : 0 ≤ penalty C₀ τ := by
  unfold penalty
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

lemma penalty_ge_linear {C₀ τ : ℝ} (hτ : 0 < τ) :
    τ * (C₀ + (Real.log τ - 1) / 2) ≤ penalty C₀ τ := by
  rw [penalty_of_pos hτ]
  exact le_max_right _ _

/-- Key exponent bound for Cauchy's estimate on the Hermite array (lines 4150–4152):
for `b > 0` and `k > 0`,
`k (C₀ - (1/2) log b) - b f(k / b) ≤ (1/2) k (1 - log k)`. -/
lemma penalty_cauchy_exponent_le (C₀ : ℝ) {b k : ℝ} (hb : 0 < b) (hk : 0 < k) :
    k * (C₀ - Real.log b / 2) - b * penalty C₀ (k / b) ≤ k * (1 - Real.log k) / 2 := by
  have hdiv : 0 < k / b := div_pos hk hb
  have hpen := penalty_ge_linear (C₀ := C₀) hdiv
  have hmul : b * ((k / b) * (C₀ + (Real.log (k / b) - 1) / 2)) ≤ b * penalty C₀ (k / b) :=
    mul_le_mul_of_nonneg_left hpen hb.le
  have hlog : Real.log (k / b) = Real.log k - Real.log b := Real.log_div hk.ne' hb.ne'
  rw [hlog] at hmul
  have hbne : b ≠ 0 := hb.ne'
  have hsimp :
      b * ((k / b) * (C₀ + (Real.log k - Real.log b - 1) / 2)) =
        k * (C₀ + (Real.log k - Real.log b - 1) / 2) := by
    field_simp [hbne]
  rw [hsimp] at hmul
  linarith

/-- Sharp Stirling upper bound used in line 4159: for all `k ≥ 1`,
`k! * (e / k)^k ≤ e * √k`. -/
lemma stirling_factorial_mul_pow_le {k : ℕ} (hk : 1 ≤ k) :
    ((k ! : ℕ) : ℝ) * (Real.exp 1 / (k : ℝ)) ^ k ≤ Real.exp 1 * Real.sqrt (k : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hanti : Stirling.stirlingSeq (n + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hanti
  have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hden : 0 < Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1) := by
    positivity
  have h1 : (((n + 1)! : ℕ) : ℝ) ≤
      (Real.exp 1 / Real.sqrt 2) *
        (Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1)) :=
    (div_le_iff₀ hden).mp hanti
  have hsqrt_split : Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) :=
    Real.sqrt_mul (by positivity) _
  rw [hsqrt_split] at h1
  have hinv : (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1) * (Real.exp 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) = 1 := by
    rw [← mul_pow]
    have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := hnpos.ne'
    have : (((n + 1 : ℕ) : ℝ) / Real.exp 1) * (Real.exp 1 / ((n + 1 : ℕ) : ℝ)) = 1 := by
      field_simp [hexp, hne]
    rw [this, one_pow]
  have hpow_nonneg : 0 ≤ (Real.exp 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by positivity
  calc (((n + 1)! : ℕ) : ℝ) * (Real.exp 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)
      ≤ ((Real.exp 1 / Real.sqrt 2) *
          (Real.sqrt 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) *
            (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1))) *
          (Real.exp 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right h1 hpow_nonneg
    _ = (Real.exp 1 / Real.sqrt 2 * Real.sqrt 2) * Real.sqrt ((n + 1 : ℕ) : ℝ) *
          ((((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1) *
            (Real.exp 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)) := by ring
    _ = Real.exp 1 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        rw [div_mul_cancel₀ _ hsqrt2.ne', hinv, mul_one]

/-! ## Section 2: Hermite Polynomial Array (`eq:A4-Hermite`) & Multivariable Cauchy Estimate -/

/-- Convert a multi-index `k : Fin m → ℕ` to a finitely supported exponent `Fin m →₀ ℕ`. -/
def toFinsupp {m : ℕ} (k : Fin m → ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm k

@[simp]
lemma toFinsupp_apply {m : ℕ} (k : Fin m → ℕ) (i : Fin m) :
    toFinsupp k i = k i := rfl

@[simp]
lemma toFinsupp_zero {m : ℕ} : toFinsupp (0 : Fin m → ℕ) = 0 := by
  ext i; rfl

@[simp]
lemma toFinsupp_add {m : ℕ} (k₁ k₂ : Fin m → ℕ) :
    toFinsupp (k₁ + k₂) = toFinsupp k₁ + toFinsupp k₂ := by
  ext i; rfl

@[simp]
lemma toFinsupp_single {m : ℕ} (i : Fin m) (a : ℕ) :
    toFinsupp (Pi.single i a) = Finsupp.single i a := by
  ext j
  by_cases h : j = i
  · subst h; simp [toFinsupp]
  · simp [toFinsupp, h]

lemma toFinsupp_sum_eq {m : ℕ} (k : Fin m → ℕ) :
    (toFinsupp k).sum (fun _ v => v) = ∑ i : Fin m, k i := by
  rw [Finsupp.sum_fintype]
  · rfl
  · intro _; rfl

/-- Multi-index factorial `k! = ∏_i k_i!`. -/
def multiFactorial {m : ℕ} (k : Fin m → ℕ) : ℕ :=
  ∏ i : Fin m, (k i)!

@[simp]
lemma multiFactorial_zero {m : ℕ} : multiFactorial (0 : Fin m → ℕ) = 1 := by
  simp [multiFactorial]

lemma multiFactorial_pos {m : ℕ} (k : Fin m → ℕ) : 0 < multiFactorial k :=
  Finset.prod_pos fun i _ => Nat.factorial_pos (k i)

/-- The quadratic exponent polynomial `X^t w - (1/2) X^t Ξ X` in `ℂ[X_0, ..., X_{m-1}]`. -/
def expQuadPoly {m : ℕ} (w : Fin m → ℂ) (Ξ : Matrix (Fin m) (Fin m) ℂ) :
    MvPolynomial (Fin m) ℂ :=
  (∑ i : Fin m, MvPolynomial.C (w i) * MvPolynomial.X i) -
    MvPolynomial.C (2 : ℂ)⁻¹ *
      ∑ i : Fin m, ∑ j : Fin m,
        MvPolynomial.C (Ξ i j) * MvPolynomial.X i * MvPolynomial.X j

lemma eval_expQuadPoly {m : ℕ} (w : Fin m → ℂ) (Ξ : Matrix (Fin m) (Fin m) ℂ)
    (X : Fin m → ℂ) :
    MvPolynomial.eval X (expQuadPoly w Ξ) =
      X ⬝ᵥ w - (2 : ℂ)⁻¹ * (X ⬝ᵥ (Ξ *ᵥ X)) := by
  simp only [expQuadPoly, map_sub, map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
    dotProduct, Matrix.mulVec]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

lemma coeff_zero_expQuadPoly {m : ℕ} (w : Fin m → ℂ) (Ξ : Matrix (Fin m) (Fin m) ℂ) :
    (expQuadPoly w Ξ).coeff 0 = 0 := by
  unfold expQuadPoly
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_sum]
  have h1 : ∀ i : Fin m, (MvPolynomial.C (w i) * MvPolynomial.X i : MvPolynomial (Fin m) ℂ).coeff 0 = 0 := by
    intro i
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    simp
  have h2 : ∀ i j : Fin m,
      ((MvPolynomial.C (Ξ i j) * MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin m) ℂ)).coeff 0 = 0 := by
    intro i j
    rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
    have hne : Finsupp.single i 1 + Finsupp.single j 1 ≠ (0 : Fin m →₀ ℕ) := by
      intro h
      have := congr_fun (congr_arg DFunLike.coe h) i
      simp at this
    simp [hne]
  simp only [MvPolynomial.coeff_sum, h1, h2, Finset.sum_const_zero, mul_zero, sub_self]

/-- If a polynomial has zero constant term, then `P^n` has zero coefficient on every multi-index
of total degree strictly less than `n`. -/
lemma coeff_pow_eq_zero_of_sum_lt {m : ℕ} {P : MvPolynomial (Fin m) ℂ}
    (hP0 : P.coeff 0 = 0) :
    ∀ (n : ℕ) (d : Fin m →₀ ℕ), d.sum (fun _ v => v) < n →
      (P ^ n).coeff d = 0 := by
  intro n
  induction n with
  | zero =>
    intro d hd
    exact absurd hd (Nat.not_lt_zero _)
  | succ n ih =>
    intro d hd
    rw [pow_succ, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = 0
    · simp [hx2, hP0]
    · have hpos : 0 < x.2.sum (fun _ v => v) := by
        obtain ⟨i, hi⟩ : ∃ i, x.2 i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hx2 (Finsupp.ext hall)
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ _, Nat.pos_of_ne_zero hi⟩
      have hsum_eq : x.1.sum (fun _ v => v) + x.2.sum (fun _ v => v) = d.sum (fun _ v => v) := by
        rw [← hx, Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
          Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.sum_add_distrib]
        rfl
      have hlt : x.1.sum (fun _ v => v) < n := by omega
      simp [ih x.1 hlt]

/-- Exact Taylor coefficient `[X^k] exp(X^t w - (1/2) X^t Ξ X)`. -/
def expQuadCoeff {m : ℕ} (w : Fin m → ℂ) (Ξ : Matrix (Fin m) (Fin m) ℂ) (k : Fin m → ℕ) : ℂ :=
  ∑ n ∈ Finset.range ((∑ i : Fin m, k i) + 1),
    (((n ! : ℕ) : ℂ)⁻¹) * ((expQuadPoly w Ξ) ^ n).coeff (toFinsupp k)

/-- Truncated exponential polynomial `∑_{n ≤ N} (1/n!) (expQuadPoly w Ξ)^n`. -/
def expQuadTrunc {m : ℕ} (w : Fin m → ℂ) (Ξ : Matrix (Fin m) (Fin m) ℂ) (N : ℕ) :
    MvPolynomial (Fin m) ℂ :=
  ∑ n ∈ Finset.range (N + 1), MvPolynomial.C (((n ! : ℕ) : ℂ)⁻¹) * (expQuadPoly w Ξ) ^ n

lemma coeff_expQuadTrunc_eq {m : ℕ} (w : Fin m → ℂ) (Ξ : Matrix (Fin m) (Fin m) ℂ)
    (k : Fin m → ℕ) {N : ℕ} (hN : ∑ i : Fin m, k i ≤ N) :
    (expQuadTrunc w Ξ N).coeff (toFinsupp k) = expQuadCoeff w Ξ k := by
  simp only [expQuadTrunc, expQuadCoeff, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) ?_
  intro n _ hn
  rw [Finset.mem_range] at hn
  have hlt : (toFinsupp k).sum (fun _ v => v) < n := by
    rw [toFinsupp_sum_eq]; omega
  rw [coeff_pow_eq_zero_of_sum_lt (coeff_zero_expQuadPoly w Ξ) n _ hlt, mul_zero]

/-- The Hermite polynomial array `A_k(y, Z) = k! [X^k] exp(X^t y - (1/(2b)) X^t Z X)`
(`eq:A4-Hermite`). -/
def hermiteArray {m : ℕ} (b : ℂ) (y : Fin m → ℂ) (Z : Matrix (Fin m) (Fin m) ℂ)
    (k : Fin m → ℕ) : ℂ :=
  (multiFactorial k : ℂ) * expQuadCoeff y (b⁻¹ • Z) k

lemma hermiteArray_zero_index {m : ℕ} (b : ℂ) (y : Fin m → ℂ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    hermiteArray b y Z 0 = 1 := by
  simp [hermiteArray, expQuadCoeff]

/-- Scaling the variables `X ↦ c X` multiplies `[X^k]` by `c^(∑ k_i)`. -/
lemma coeff_aeval_scale {m : ℕ} (c : ℂ) (P : MvPolynomial (Fin m) ℂ) (d : Fin m →₀ ℕ) :
    (MvPolynomial.aeval (fun i => MvPolynomial.C c * MvPolynomial.X i) P).coeff d =
      c ^ (d.sum fun _ v => v) * P.coeff d := by
  induction P using MvPolynomial.induction_on' with
  | monomial e a =>
    have hprod :
        ∏ i ∈ e.support, (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial (Fin m) ℂ) ^ e i =
          MvPolynomial.C (c ^ (e.sum fun _ v => v)) * MvPolynomial.monomial e (1 : ℂ) := by
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
      congr 1
      · congr 1
        rw [Finsupp.sum]
        rw [Finset.prod_pow_eq_pow_sum]
      · rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    have h1 : (Finsupp.prod e fun i k => (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial (Fin m) ℂ) ^ k) =
        MvPolynomial.C (c ^ (e.sum fun _ v => v)) * MvPolynomial.monomial e (1 : ℂ) := hprod
    rw [h1, ← mul_assoc, ← map_mul, mul_comm a, map_mul, mul_assoc, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : e = d
    · subst h; simp
    · simp [h]
  | add p q hp hq =>
    rw [map_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, mul_add]

lemma aeval_scale_expQuadPoly {m : ℕ} (c : ℂ) (w : Fin m → ℂ) (Ξ : Matrix (Fin m) (Fin m) ℂ) :
    MvPolynomial.aeval (fun i => MvPolynomial.C c * MvPolynomial.X i) (expQuadPoly w Ξ) =
      expQuadPoly (c • w) ((c ^ 2) • Ξ) := by
  unfold expQuadPoly
  rw [map_sub, map_mul, map_sum, map_sum, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      MvPolynomial.algebraMap_eq]
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, map_pow]
    ring

lemma expQuadCoeff_scale {m : ℕ} (c : ℂ) (w : Fin m → ℂ) (Ξ : Matrix (Fin m) (Fin m) ℂ)
    (k : Fin m → ℕ) :
    expQuadCoeff (c • w) ((c ^ 2) • Ξ) k = c ^ (∑ i : Fin m, k i) * expQuadCoeff w Ξ k := by
  simp only [expQuadCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← aeval_scale_expQuadPoly c w Ξ, ← map_pow, coeff_aeval_scale, toFinsupp_sum_eq]
  ring

/-- Rescaling identity for `A_k(y, Z)` (lines 4143–4145):
with `W = e^{-C₀} y` and `Ξ = e^{-2C₀} Z`,
`A_k(y, Z) = k! (e^{C₀} / √b)^(∑ k_i) [X^k] exp(√b X^t W - (1/2) X^t Ξ X)`. -/
lemma hermiteArray_rescale {m : ℕ} {b : ℝ} (hb : 0 < b) (C₀ : ℝ)
    (y : Fin m → ℂ) (Z : Matrix (Fin m) (Fin m) ℂ) (k : Fin m → ℕ) :
    hermiteArray (b : ℂ) y Z k =
      (multiFactorial k : ℂ) *
        (((Real.exp C₀ / Real.sqrt b : ℝ) : ℂ) ^ (∑ i : Fin m, k i)) *
        expQuadCoeff (((Real.sqrt b * Real.exp (-C₀) : ℝ) : ℂ) • y)
          (((Real.exp (-2 * C₀) : ℝ) : ℂ) • Z) k := by
  have hsqrt : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  set c : ℂ := ((Real.exp C₀ / Real.sqrt b : ℝ) : ℂ)
  have hc_w : c • (((Real.sqrt b * Real.exp (-C₀) : ℝ) : ℂ) • y) = y := by
    rw [smul_smul]
    have h1 : c * ((Real.sqrt b * Real.exp (-C₀) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      norm_cast
      have : (Real.exp C₀ / Real.sqrt b) * (Real.sqrt b * Real.exp (-C₀)) =
          (Real.exp C₀ * Real.exp (-C₀)) * (Real.sqrt b / Real.sqrt b) := by ring
      rw [this, ← Real.exp_add, add_neg_cancel, Real.exp_zero, div_self hsqrt, mul_one]
    rw [h1, one_smul]
  have hc_Z : (c ^ 2) • (((Real.exp (-2 * C₀) : ℝ) : ℂ) • Z) = ((b : ℂ)⁻¹) • Z := by
    rw [smul_smul]
    have h2 : c ^ 2 * ((Real.exp (-2 * C₀) : ℝ) : ℂ) = (b : ℂ)⁻¹ := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_inv]
      congr 1
      rw [div_pow, Real.sq_sqrt hb.le, ← Real.exp_nat_mul]
      have : Real.exp ((2 : ℕ) * C₀) / b * Real.exp (-2 * C₀) =
          Real.exp ((2 : ℕ) * C₀ + (-2 * C₀)) / b := by
        rw [Real.exp_add]; ring
      rw [this]
      have h0 : ((2 : ℕ) : ℝ) * C₀ + (-2 * C₀) = 0 := by push_cast; ring
      rw [h0, Real.exp_zero, one_div]
    rw [h2]
  unfold hermiteArray
  conv_lhs => rw [← hc_w, ← hc_Z]
  rw [expQuadCoeff_scale]
  ring

/-- Setting `Z = 0` recovers all monomials `y^k` (line 4119). -/
lemma hermiteArray_zero_matrix {m : ℕ} (b : ℂ) (y : Fin m → ℂ) (k : Fin m → ℕ) :
    hermiteArray b y 0 k = ∏ i : Fin m, y i ^ k i := by
  have hpoly : expQuadPoly y (b⁻¹ • (0 : Matrix (Fin m) (Fin m) ℂ)) =
      ∑ i : Fin m, MvPolynomial.C (y i) * MvPolynomial.X i := by
    simp [expQuadPoly]
  have hpow : ∀ n : ℕ,
      ((∑ i : Fin m, MvPolynomial.C (y i) * MvPolynomial.X i) ^ n).coeff (toFinsupp k) =
        if n = ∑ i : Fin m, k i then
          (((n ! : ℕ) : ℂ) / (multiFactorial k : ℂ)) * ∏ i : Fin m, y i ^ k i
        else 0 := by
    intro n
    rw [Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
    have hterm : ∀ f ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) n,
        (((Nat.multinomial Finset.univ f : ℕ) : MvPolynomial (Fin m) ℂ) *
            ∏ i : Fin m, (MvPolynomial.C (y i) * MvPolynomial.X i) ^ f i).coeff (toFinsupp k) =
          if f = k then
            (Nat.multinomial Finset.univ k : ℂ) * ∏ i : Fin m, y i ^ k i
          else 0 := by
      intro f _
      have hprod :
          (∏ i : Fin m, (MvPolynomial.C (y i) * MvPolynomial.X i : MvPolynomial (Fin m) ℂ) ^ f i) =
            MvPolynomial.C (∏ i : Fin m, y i ^ f i) * MvPolynomial.monomial (toFinsupp f) 1 := by
        simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
        congr 1
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rfl
      rw [hprod, ← MvPolynomial.C_eq_coe_nat, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_monomial]
      by_cases hfk : f = k
      · subst hfk; simp
      · have hne : toFinsupp f ≠ toFinsupp k := by
          intro heq
          apply hfk
          ext i
          exact congr_fun (congr_arg DFunLike.coe heq) i
        simp [hfk, hne]
    rw [Finset.sum_congr rfl hterm]
    by_cases hn : n = ∑ i : Fin m, k i
    · subst hn
      have hkmem : k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) (∑ i : Fin m, k i) := by
        rw [Finset.mem_piAntidiag]
        exact ⟨rfl, fun i _ => Finset.mem_univ i⟩
      rw [Finset.sum_ite_eq' _ k]
      simp only [hkmem, ↓reduceIte]
      congr 1
      have hmn := Nat.multinomial_spec Finset.univ k
      have hmf_ne : (multiFactorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_pos k).ne'
      rw [eq_div_iff hmf_ne, mul_comm]
      exact_mod_cast hmn
    · simp only [hn, ↓reduceIte]
      refine Finset.sum_eq_zero fun f hf => ?_
      have hne : f ≠ k := by
        rintro rfl
        rw [Finset.mem_piAntidiag] at hf
        exact hn hf.1.symm
      simp [hne]
  unfold hermiteArray expQuadCoeff
  rw [hpoly]
  simp_rw [hpow]
  have hmem : ∑ i : Fin m, k i ∈ Finset.range ((∑ i : Fin m, k i) + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_self _)
  rw [Finset.sum_eq_single (∑ i : Fin m, k i)]
  · simp only [↓reduceIte]
    have hfac_ne : (((∑ i : Fin m, k i)! : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    have hmf_ne : (multiFactorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_pos k).ne'
    field_simp [hfac_ne, hmf_ne]
  · intro n _ hne
    simp [hne]
  · intro hnotmem
    exact absurd hmem hnotmem

/-- Entry of `A_k(y, Z)` at `k = e_i` is `y_i`. -/
lemma hermiteArray_single {m : ℕ} (b : ℂ) (y : Fin m → ℂ) (Z : Matrix (Fin m) (Fin m) ℂ)
    (i : Fin m) :
    hermiteArray b y Z (Pi.single i 1) = y i := by
  have hsum : ∑ j : Fin m, (Pi.single i 1 : Fin m → ℕ) j = 1 := by simp
  have hmf : multiFactorial (Pi.single i 1) = 1 := by
    unfold multiFactorial
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  unfold hermiteArray expQuadCoeff
  rw [hmf, hsum, Nat.cast_one, one_mul, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
    one_mul, toFinsupp_single]
  have h0 : (1 : MvPolynomial (Fin m) ℂ).coeff (Finsupp.single i 1) = 0 := by
    rw [MvPolynomial.coeff_one]
    have : (Finsupp.single i 1 : Fin m →₀ ℕ) ≠ 0 := by simp
    simp [this.symm]
  rw [h0, zero_add]
  unfold expQuadPoly
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_sum]
  have hquad : ∀ a c : Fin m,
      (MvPolynomial.C ((b⁻¹ • Z) a c) * MvPolynomial.X a * MvPolynomial.X c).coeff
        (Finsupp.single i 1) = 0 := by
    intro a c
    rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
    have hne : Finsupp.single a 1 + Finsupp.single c 1 ≠ Finsupp.single i 1 := by
      intro h
      have h1 : (Finsupp.single a 1 + Finsupp.single c 1).sum (fun _ v => v) = 2 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        simp [Finsupp.single_apply, Finset.sum_add_distrib]
      have h2 : (Finsupp.single i 1 : Fin m →₀ ℕ).sum (fun _ v => v) = 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        simp [Finsupp.single_apply]
      rw [h] at h1; omega
    simp [hne]
  have hquad_sum :
      ∑ a : Fin m, (∑ c : Fin m, MvPolynomial.C ((b⁻¹ • Z) a c) * MvPolynomial.X a * MvPolynomial.X c).coeff
        (Finsupp.single i 1) = 0 := by
    simp only [MvPolynomial.coeff_sum, hquad, Finset.sum_const_zero]
  have hlin :
      ∑ a : Fin m, (MvPolynomial.C (y a) * MvPolynomial.X a).coeff (Finsupp.single i 1) = y i := by
    simp only [MvPolynomial.coeff_C_mul]
    rw [Finset.sum_eq_single i]
    · simp [MvPolynomial.coeff_X]
    · intro a _ hai
      rw [MvPolynomial.coeff_X]
      have : Finsupp.single a 1 ≠ Finsupp.single i 1 := by
        intro h
        have := congr_fun (congr_arg DFunLike.coe h) a
        simp [hai] at this
      simp [this]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hlin, hquad_sum, mul_zero, sub_zero]

/-- Entry of `A_k(y, Z)` at `k = e_i + e_j` is `y_i y_j - Z_{ij} / b`, both for `i ≠ j` and
for `i = j` (lines 4117–4118), assuming `Z` is symmetric. -/
lemma hermiteArray_add_single {m : ℕ} (b : ℂ) (y : Fin m → ℂ)
    {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : Zᵀ = Z) (i j : Fin m) :
    hermiteArray b y Z (Pi.single i 1 + Pi.single j 1) = y i * y j - Z i j / b := by
  have hsum : ∑ r : Fin m, (Pi.single i 1 + Pi.single j 1 : Fin m → ℕ) r = 2 := by
    simp [Finset.sum_add_distrib]
  set d : Fin m →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1
  have hd : toFinsupp (Pi.single i 1 + Pi.single j 1) = d := by
    rw [toFinsupp_add, toFinsupp_single, toFinsupp_single]
  have hd_sum : d.sum (fun _ v => v) = 2 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp [d, Finsupp.single_apply, Finset.sum_add_distrib]
  set L : MvPolynomial (Fin m) ℂ := ∑ a : Fin m, MvPolynomial.C (y a) * MvPolynomial.X a
  set Q : MvPolynomial (Fin m) ℂ :=
    MvPolynomial.C (2 : ℂ)⁻¹ *
      ∑ a : Fin m, ∑ c : Fin m, MvPolynomial.C ((b⁻¹ • Z) a c) * MvPolynomial.X a * MvPolynomial.X c
  have hPQ : expQuadPoly y (b⁻¹ • Z) = L - Q := rfl
  have hL_d : L.coeff d = 0 := by
    simp only [L, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [MvPolynomial.coeff_X]
    have hne : Finsupp.single a 1 ≠ d := by
      intro h
      have h1 : (Finsupp.single a 1 : Fin m →₀ ℕ).sum (fun _ v => v) = 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp [Finsupp.single_apply]
      rw [h, hd_sum] at h1; omega
    simp [hne]
  have hQ_d : Q.coeff d =
      if i = j then (2 : ℂ)⁻¹ * (b⁻¹ * Z i i) else b⁻¹ * Z i j := by
    simp only [Q, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    have hinner : ∀ a c : Fin m,
        (MvPolynomial.C ((b⁻¹ • Z) a c) * MvPolynomial.X a * MvPolynomial.X c).coeff d =
          if Finsupp.single a 1 + Finsupp.single c 1 = d then b⁻¹ * Z a c else 0 := by
      intro a c
      rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
      simp [Matrix.smul_apply, smul_eq_mul]
    simp_rw [hinner]
    have hiff : ∀ a c : Fin m,
        Finsupp.single a 1 + Finsupp.single c 1 = d ↔ (a = i ∧ c = j) ∨ (a = j ∧ c = i) := by
      intro a c
      constructor
      · intro h
        have ha : (Finsupp.single a 1 + Finsupp.single c 1 : Fin m →₀ ℕ) a = d a := by
          rw [h]
        simp only [d, Finsupp.add_apply, Finsupp.single_apply] at ha
        by_cases hai : a = i
        · subst hai
          left
          refine ⟨rfl, ?_⟩
          have h' : Finsupp.single c 1 = Finsupp.single j 1 := add_left_cancel h
          have hc' : (Finsupp.single c 1 : Fin m →₀ ℕ) c = (Finsupp.single j 1 : Fin m →₀ ℕ) c := by
            rw [h']
          simp [Finsupp.single_apply] at hc'
          exact hc'.symm
        · have haj : a = j := by
            by_contra haj
            have : (if i = a then 1 else 0) + (if j = a then 1 else 0) = 0 := by
              simp [Ne.symm hai, Ne.symm haj]
            simp only [↓reduceIte, this] at ha
            omega
          subst haj
          right
          refine ⟨rfl, ?_⟩
          dsimp only [d] at h
          rw [add_comm (Finsupp.single i 1)] at h
          have h' : Finsupp.single c 1 = Finsupp.single i 1 := add_left_cancel h
          have hc' : (Finsupp.single c 1 : Fin m →₀ ℕ) c = (Finsupp.single i 1 : Fin m →₀ ℕ) c := by
            rw [h']
          simp [Finsupp.single_apply] at hc'
          exact hc'.symm
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · exact add_comm _ _
    simp_rw [hiff]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hor : ∀ a c : Fin m, (((a = i ∧ c = i) ∨ (a = i ∧ c = i)) ↔ (a = i ∧ c = i)) :=
        fun _ _ => or_self_iff
      simp_rw [hor]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro c _ hci; simp [hci]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro a _ hai
        refine Finset.sum_eq_zero fun c _ => ?_; simp [hai]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [hij, ↓reduceIte]
      have hsplit :
          ∑ a : Fin m, ∑ c : Fin m,
            (if (a = i ∧ c = j) ∨ (a = j ∧ c = i) then b⁻¹ * Z a c else 0) =
            b⁻¹ * Z i j + b⁻¹ * Z j i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        have hrest : ∑ a ∈ (Finset.univ.erase i).erase j,
            ∑ c : Fin m, (if (a = i ∧ c = j) ∨ (a = j ∧ c = i) then b⁻¹ * Z a c else 0) = 0 := by
          refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun c _ => ?_
          have haj : a ≠ j := (Finset.mem_erase.mp ha).1
          have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          simp [hai, haj]
        rw [hrest, add_zero]
        congr 1
        · rw [Finset.sum_eq_single j]
          · simp
          · intro c _ hcj; simp [hcj, hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · rw [Finset.sum_eq_single i]
          · simp
          · intro c _ hci; simp [hci, Ne.symm hij]
          · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsplit]
      have hZji : Z j i = Z i j := by
        have := congr_fun (congr_fun hZ i) j
        simpa [Matrix.transpose_apply] using this
      rw [hZji]
      ring
  have hQ_lt2 : ∀ e : Fin m →₀ ℕ, e.sum (fun _ v => v) < 2 → Q.coeff e = 0 := by
    intro e he
    simp only [Q, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
    rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
    have hne : Finsupp.single a 1 + Finsupp.single c 1 ≠ e := by
      intro h
      have h2 : (Finsupp.single a 1 + Finsupp.single c 1).sum (fun _ v => v) = 2 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp [Finsupp.single_apply, Finset.sum_add_distrib]
      rw [h] at h2; omega
    simp [hne]
  have hL0 : L.coeff 0 = 0 := by
    simp only [L, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [MvPolynomial.coeff_X]
    simp
  have hLQ : (L * Q).coeff d = 0 := by
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx1 : x.1 = 0
    · simp [hx1, hL0]
    · have hpos1 : 0 < x.1.sum (fun _ v => v) := by
        obtain ⟨r, hr⟩ : ∃ r, x.1 r ≠ 0 := by
          by_contra hall; push Not at hall; exact hx1 (Finsupp.ext hall)
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨r, Finset.mem_univ _, Nat.pos_of_ne_zero hr⟩
      have hsum_eq : x.1.sum (fun _ v => v) + x.2.sum (fun _ v => v) = 2 := by
        rw [← hd_sum, ← hx, Finsupp.sum_fintype _ _ (fun _ => rfl),
          Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
          ← Finset.sum_add_distrib]
        rfl
      have hlt2 : x.2.sum (fun _ v => v) < 2 := by omega
      simp [hQ_lt2 x.2 hlt2]
  have hQQ : (Q * Q).coeff d = 0 := by
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hsum_eq : x.1.sum (fun _ v => v) + x.2.sum (fun _ v => v) = 2 := by
      rw [← hd_sum, ← hx, Finsupp.sum_fintype _ _ (fun _ => rfl),
        Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
        ← Finset.sum_add_distrib]
      rfl
    by_cases h1 : x.1.sum (fun _ v => v) < 2
    · simp [hQ_lt2 x.1 h1]
    · have h2 : x.2.sum (fun _ v => v) < 2 := by omega
      simp [hQ_lt2 x.2 h2]
  have hsq : ((L - Q) ^ 2).coeff d = (L ^ 2).coeff d := by
    have : (L - Q) ^ 2 = L ^ 2 - MvPolynomial.C 2 * (L * Q) + Q * Q := by
      rw [map_ofNat]; ring
    rw [this, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_C_mul, hLQ, hQQ, mul_zero, sub_zero, add_zero]
  have hmf_eq : multiFactorial (Pi.single i 1 + Pi.single j 1) = if i = j then 2 else 1 := by
    unfold multiFactorial
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Finset.prod_eq_single i]
      · simp
      · intro r _ hri; simp [Pi.single_eq_of_ne hri]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [hij, ↓reduceIte]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      have hrest : ∏ r ∈ (Finset.univ.erase i).erase j,
          ((Pi.single i 1 + Pi.single j 1 : Fin m → ℕ) r)! = 1 := by
        refine Finset.prod_eq_one fun r hr => ?_
        have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
        have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [Pi.single_eq_of_ne hri, Pi.single_eq_of_ne hrj]
      rw [hrest, mul_one]
      simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij)]
  have hprod_y : (∏ r : Fin m, y r ^ (Pi.single i 1 + Pi.single j 1 : Fin m → ℕ) r) = y i * y j := by
    by_cases hij : i = j
    · subst hij
      rw [Finset.prod_eq_single i]
      · simp [sq]
      · intro r _ hri; simp [Pi.single_eq_of_ne hri]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      have hrest : ∏ r ∈ (Finset.univ.erase i).erase j,
          y r ^ (Pi.single i 1 + Pi.single j 1 : Fin m → ℕ) r = 1 := by
        refine Finset.prod_eq_one fun r hr => ?_
        have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
        have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [Pi.single_eq_of_ne hri, Pi.single_eq_of_ne hrj]
      rw [hrest, mul_one]
      simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij)]
  have hL2 : (L ^ 2).coeff d = if i = j then y i * y i else 2 * (y i * y j) := by
    have h0 := hermiteArray_zero_matrix b y (Pi.single i 1 + Pi.single j 1)
    have hpoly0 : expQuadPoly y (b⁻¹ • (0 : Matrix (Fin m) (Fin m) ℂ)) = L := by
      simp [expQuadPoly, L]
    unfold hermiteArray expQuadCoeff at h0
    rw [hpoly0, hsum, hd, hmf_eq, hprod_y, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at h0
    have hd0 : (1 : MvPolynomial (Fin m) ℂ).coeff d = 0 := by
      rw [MvPolynomial.coeff_one]
      have hne : (0 : Fin m →₀ ℕ) ≠ d := by
        intro h
        have := congr_fun (congr_arg DFunLike.coe h) i
        simp [d] at this
        omega
      simp [hne]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, inv_one, pow_zero, pow_one, one_mul, hd0, hL_d, zero_add] at h0
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Nat.cast_ofNat] at h0 ⊢
      linear_combination h0
    · simp only [hij, ↓reduceIte, Nat.cast_one, one_mul] at h0 ⊢
      linear_combination 2 * h0
  unfold hermiteArray expQuadCoeff
  rw [hPQ, hsum, hd, hmf_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hd0 : (1 : MvPolynomial (Fin m) ℂ).coeff d = 0 := by
    rw [MvPolynomial.coeff_one]
    have hne : (0 : Fin m →₀ ℕ) ≠ d := by
      intro h
      have := congr_fun (congr_arg DFunLike.coe h) i
      simp [d] at this
      omega
    simp [hne]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, inv_one, pow_zero, pow_one, one_mul, hd0, zero_add, MvPolynomial.coeff_sub,
    hL_d, zero_sub, hsq, hL2, hQ_d]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Nat.cast_ofNat]
    ring
  · simp only [hij, ↓reduceIte, Nat.cast_one, one_mul]
    ring

/-! ### Elementary Multivariable Cauchy Estimate via Discrete Fourier Orthogonality -/

/-- Discrete Fourier orthogonality of `M`-th roots of unity for exponents `< M`. -/
lemma discrete_fourier_ortho {M a b : ℕ} (ha : a < M) (hb : b < M) :
    ∑ s : Fin M,
      Complex.exp (2 * Real.pi * Complex.I * ((a * s.val : ℕ) : ℂ) / (M : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((b * s.val : ℕ) : ℂ) / (M : ℂ))) =
      if a = b then (M : ℂ) else 0 := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le a) ha
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ)) / (M : ℂ))
  have hterm : ∀ s : Fin M,
      Complex.exp (2 * Real.pi * Complex.I * ((a * s.val : ℕ) : ℂ) / (M : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((b * s.val : ℕ) : ℂ) / (M : ℂ))) =
        ω ^ s.val := by
    intro s
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun n => ω ^ n)]
  by_cases hab : a = b
  · subst hab
    have hω : ω = 1 := by simp [ω]
    simp [hω]
  · rw [ite_eq_right (fun h => absurd h hab)]
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hrat : ((a : ℂ) - (b : ℂ)) / (M : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc 2 * Real.pi * Complex.I * (((a : ℂ) - (b : ℂ)) / (M : ℂ))
            = 2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ)) / (M : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
      have hint : (a : ℤ) - (b : ℤ) = k * (M : ℤ) := by
        have hmul : (a : ℂ) - (b : ℂ) = (k : ℂ) * (M : ℂ) := (div_eq_iff hMne).mp hrat
        exact_mod_cast hmul
      have hdiv : (M : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := ⟨k, by linarith⟩
      have hlt : |(a : ℤ) - (b : ℤ)| < (M : ℤ) := by
        rw [abs_lt]; omega
      have hzero : (a : ℤ) - (b : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd hdiv hlt
      exact hab (by omega)
    rw [geom_sum_eq hω_ne]
    have hωM : ω ^ M = 1 := by
      rw [← Complex.exp_nat_mul]
      have : (M : ℂ) * (2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ)) / (M : ℂ)) =
          (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hMne]
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [hωM, sub_self, zero_div]

/-- Multivariable Cauchy coefficient bound for any polynomial `P : MvPolynomial (Fin m) ℂ`
on an arbitrary polytorus `‖X i‖ = r i` (`r i ≥ 0`, including `r i = 0`). -/
lemma mvPoly_cauchy_coeff_bound {m : ℕ} (P : MvPolynomial (Fin m) ℂ)
    (k : Fin m → ℕ) (r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i)
    {B : ℝ} (hB : ∀ X : Fin m → ℂ, (∀ i, ‖X i‖ = r i) → ‖MvPolynomial.eval X P‖ ≤ B) :
    ‖P.coeff (toFinsupp k)‖ * ∏ i : Fin m, (r i) ^ (k i) ≤ B := by
  let maxExp : ℕ :=
    max (Finset.univ.sup k) (P.support.sup fun d => Finset.univ.sup fun i => d i)
  let M : ℕ := maxExp + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hk_lt : ∀ i, k i < M := fun i =>
    Nat.lt_succ_of_le (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_left _ _))
  have hd_lt : ∀ d ∈ P.support, ∀ i, d i < M := fun d hd i =>
    Nat.lt_succ_of_le <|
      le_trans (Finset.le_sup (Finset.mem_univ i)) <|
        le_trans (Finset.le_sup (f := fun d : Fin m →₀ ℕ => Finset.univ.sup fun j => d j) hd)
          (le_max_right _ _)
  let pt : (Fin m → Fin M) → (Fin m → ℂ) :=
    fun t i => (r i : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t i : ℂ) / (M : ℂ))
  let wt : (Fin m → Fin M) → ℂ :=
    fun t => ∏ i : Fin m,
      Complex.exp (-(2 * Real.pi * Complex.I * ((k i * (t i).val : ℕ) : ℂ) / (M : ℂ)))
  have hpt_norm : ∀ t i, ‖pt t i‖ = r i := by
    intro t i
    simp only [pt, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr i)]
    have hre : (2 * Real.pi * Complex.I * (t i : ℂ) / (M : ℂ)).re = 0 := by
      have : 2 * Real.pi * Complex.I * (t i : ℂ) / (M : ℂ) =
          (((2 * Real.pi * ((t i).val : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
  have hwt_norm : ∀ t, ‖wt t‖ = 1 := by
    intro t
    simp only [wt, norm_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    have hre : (-(2 * Real.pi * Complex.I * ((k i * (t i).val : ℕ) : ℂ) / (M : ℂ))).re = 0 := by
      have : -(2 * Real.pi * Complex.I * ((k i * (t i).val : ℕ) : ℂ) / (M : ℂ)) =
          ((-(2 * Real.pi * ((k i * (t i).val : ℕ) : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hsum_eq :
      ∑ t : Fin m → Fin M, MvPolynomial.eval (pt t) P * wt t =
        (M : ℂ) ^ m * P.coeff (toFinsupp k) * ∏ i : Fin m, (r i : ℂ) ^ (k i) := by
    simp_rw [MvPolynomial.eval_eq', Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ d ∈ P.support,
        ∑ t : Fin m → Fin M, P.coeff d * (∏ i : Fin m, pt t i ^ d i) * wt t =
          if d = toFinsupp k then
            (M : ℂ) ^ m * P.coeff (toFinsupp k) * ∏ i : Fin m, (r i : ℂ) ^ (k i)
          else 0 := by
      intro d hd
      have hfactor : ∀ t : Fin m → Fin M,
          P.coeff d * (∏ i : Fin m, pt t i ^ d i) * wt t =
            P.coeff d * (∏ i : Fin m, (r i : ℂ) ^ d i) *
              ∏ i : Fin m,
                (Complex.exp (2 * Real.pi * Complex.I * ((d i * (t i).val : ℕ) : ℂ) / (M : ℂ)) *
                  Complex.exp (-(2 * Real.pi * Complex.I * ((k i * (t i).val : ℕ) : ℂ) / (M : ℂ)))) := by
        intro t
        simp only [pt, wt, mul_pow, Finset.prod_mul_distrib, ← Complex.exp_nat_mul]
        have hpow_exp : ∀ i : Fin m,
            Complex.exp ((d i : ℂ) * (2 * Real.pi * Complex.I * (t i : ℂ) / (M : ℂ))) =
              Complex.exp (2 * Real.pi * Complex.I * ((d i * (t i).val : ℕ) : ℂ) / (M : ℂ)) := by
          intro i; congr 1; push_cast; ring
        simp_rw [hpow_exp]
        ring
      simp_rw [hfactor, ← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun i (s : Fin M) =>
        Complex.exp (2 * Real.pi * Complex.I * ((d i * s.val : ℕ) : ℂ) / (M : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((k i * s.val : ℕ) : ℂ) / (M : ℂ))))]
      have hortho : ∀ i : Fin m,
          ∑ s : Fin M,
            Complex.exp (2 * Real.pi * Complex.I * ((d i * s.val : ℕ) : ℂ) / (M : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((k i * s.val : ℕ) : ℂ) / (M : ℂ))) =
            if d i = k i then (M : ℂ) else 0 :=
        fun i => discrete_fourier_ortho (hd_lt d hd i) (hk_lt i)
      simp_rw [hortho]
      by_cases hdk : d = toFinsupp k
      · subst hdk
        simp [Finset.prod_const]
        ring
      · rw [ite_eq_right (fun h => absurd h hdk)]
        obtain ⟨i, hi⟩ : ∃ i, d i ≠ k i := by
          by_contra hall
          push Not at hall
          exact hdk (Finsupp.ext hall)
        have hprod0 : (∏ j : Fin m, if d j = k j then (M : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (fun h => absurd h hi))
        rw [hprod0, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hmem : toFinsupp k ∈ P.support
    · rw [Finset.sum_ite_eq' _ (toFinsupp k)]; simp [hmem]
    · rw [Finset.sum_ite_eq' _ (toFinsupp k)]
      simp only [hmem, ↓reduceIte]
      rw [MvPolynomial.notMem_support_iff] at hmem
      simp [hmem]
  have hnorm_lhs :
      ‖∑ t : Fin m → Fin M, MvPolynomial.eval (pt t) P * wt t‖ ≤ ((M : ℝ) ^ m) * B := by
    calc ‖∑ t : Fin m → Fin M, MvPolynomial.eval (pt t) P * wt t‖
        ≤ ∑ t : Fin m → Fin M, ‖MvPolynomial.eval (pt t) P * wt t‖ := norm_sum_le _ _
      _ ≤ ∑ _t : Fin m → Fin M, B := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [norm_mul, hwt_norm t, mul_one]
          exact hB (pt t) (hpt_norm t)
      _ = ((M : ℝ) ^ m) * B := by
          simp [Finset.sum_const, Fintype.card_pi]
  rw [hsum_eq] at hnorm_lhs
  simp only [norm_mul, norm_pow, Complex.norm_natCast, norm_prod, Complex.norm_real,
    Real.norm_eq_abs] at hnorm_lhs
  have hprod_abs : (∏ i : Fin m, |r i| ^ k i) = ∏ i : Fin m, (r i) ^ k i :=
    Finset.prod_congr rfl fun i _ => by rw [abs_of_nonneg (hr i)]
  rw [hprod_abs, mul_assoc] at hnorm_lhs
  have hMm_pos : (0 : ℝ) < (M : ℝ) ^ m := by positivity
  exact le_of_mul_le_mul_left hnorm_lhs hMm_pos

/-- Multivariable Cauchy coefficient bound for `exp(X^t w - (1/2) X^t Ξ X)` on an arbitrary
polytorus `‖X i‖ = r i` (`r i ≥ 0`): if `‖exp(X^t w - (1/2) X^t Ξ X)‖ ≤ B` on the polytorus,
then `‖expQuadCoeff w Ξ k‖ * ∏ i, r_i^(k_i) ≤ B`. -/
lemma expQuadCoeff_cauchy_bound {m : ℕ} (w : Fin m → ℂ) (Ξ : Matrix (Fin m) (Fin m) ℂ)
    (k : Fin m → ℕ) (r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i)
    {B : ℝ}
    (hB : ∀ X : Fin m → ℂ, (∀ i, ‖X i‖ = r i) →
      ‖Complex.exp (X ⬝ᵥ w - (2 : ℂ)⁻¹ * (X ⬝ᵥ (Ξ *ᵥ X)))‖ ≤ B) :
    ‖expQuadCoeff w Ξ k‖ * ∏ i : Fin m, (r i) ^ (k i) ≤ B := by
  let R : ℝ := (∑ i : Fin m, r i * ‖w i‖) +
    (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, r i * ‖Ξ i j‖ * r j
  have hQ_bound : ∀ X : Fin m → ℂ, (∀ i, ‖X i‖ = r i) →
      ‖MvPolynomial.eval X (expQuadPoly w Ξ)‖ ≤ R := by
    intro X hX
    rw [eval_expQuadPoly]
    calc ‖X ⬝ᵥ w - (2 : ℂ)⁻¹ * (X ⬝ᵥ (Ξ *ᵥ X))‖
        ≤ ‖X ⬝ᵥ w‖ + ‖(2 : ℂ)⁻¹ * (X ⬝ᵥ (Ξ *ᵥ X))‖ := norm_sub_le _ _
      _ ≤ (∑ i : Fin m, r i * ‖w i‖) +
            (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, r i * ‖Ξ i j‖ * r j := by
          gcongr
          · calc ‖X ⬝ᵥ w‖ ≤ ∑ i : Fin m, ‖X i * w i‖ := norm_sum_le _ _
              _ = ∑ i : Fin m, r i * ‖w i‖ :=
                  Finset.sum_congr rfl fun i _ => by rw [norm_mul, hX i]
          · rw [norm_mul, norm_inv, Complex.norm_ofNat, one_div]
            gcongr
            calc ‖X ⬝ᵥ (Ξ *ᵥ X)‖
                ≤ ∑ i : Fin m, ‖X i * (Ξ *ᵥ X) i‖ := norm_sum_le _ _
              _ ≤ ∑ i : Fin m, ∑ j : Fin m, r i * ‖Ξ i j‖ * r j := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  rw [norm_mul, hX i, Matrix.mulVec, dotProduct]
                  calc r i * ‖∑ j : Fin m, Ξ i j * X j‖
                      ≤ r i * ∑ j : Fin m, ‖Ξ i j * X j‖ :=
                        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hr i)
                    _ = ∑ j : Fin m, r i * ‖Ξ i j‖ * r j := by
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun j _ => ?_
                        rw [norm_mul, hX j]; ring
  have hsumR : Summable (fun n : ℕ => R ^ n / ((n ! : ℕ) : ℝ)) :=
    Real.summable_pow_div_factorial R
  let tail : ℕ → ℝ := fun N => ∑' n : ℕ, R ^ (n + (N + 1)) / (((n + (N + 1))! : ℕ) : ℝ)
  have htail_tendsto : Filter.Tendsto tail Filter.atTop (nhds 0) :=
    (tendsto_sum_nat_add (f := fun n : ℕ => R ^ n / ((n ! : ℕ) : ℝ))).comp
      (Filter.tendsto_add_atTop_nat 1)
  have hN_bound : ∀ N : ℕ, ∑ i : Fin m, k i ≤ N →
      ‖expQuadCoeff w Ξ k‖ * ∏ i : Fin m, (r i) ^ (k i) ≤ B + tail N := by
    intro N hN
    rw [← coeff_expQuadTrunc_eq w Ξ k hN]
    refine mvPoly_cauchy_coeff_bound (expQuadTrunc w Ξ N) k r hr fun X hX => ?_
    set z : ℂ := MvPolynomial.eval X (expQuadPoly w Ξ)
    have hz : ‖z‖ ≤ R := hQ_bound X hX
    have heval : MvPolynomial.eval X (expQuadTrunc w Ξ N) =
        ∑ n ∈ Finset.range (N + 1), z ^ n / ((n ! : ℕ) : ℂ) := by
      simp only [expQuadTrunc, map_sum, map_mul, map_pow, MvPolynomial.eval_C, div_eq_inv_mul, z]
    have hexp : Complex.exp z = ∑' n : ℕ, z ^ n / ((n ! : ℕ) : ℂ) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    have hsumZ : Summable (fun n : ℕ => z ^ n / ((n ! : ℕ) : ℂ)) :=
      NormedSpace.expSeries_div_summable (𝔸 := ℂ) z
    have hdiff : MvPolynomial.eval X (expQuadTrunc w Ξ N) - Complex.exp z =
        -(∑' n : ℕ, z ^ (n + (N + 1)) / (((n + (N + 1))! : ℕ) : ℂ)) := by
      rw [heval, hexp, ← hsumZ.sum_add_tsum_nat_add (N + 1)]
      ring
    have hdiff_norm : ‖MvPolynomial.eval X (expQuadTrunc w Ξ N) - Complex.exp z‖ ≤ tail N := by
      rw [hdiff, norm_neg]
      have hsumZ_shift : Summable (fun n : ℕ => z ^ (n + (N + 1)) / (((n + (N + 1))! : ℕ) : ℂ)) :=
        hsumZ.comp_injective (add_left_injective (N + 1))
      have hsumR_shift : Summable (fun n : ℕ => R ^ (n + (N + 1)) / (((n + (N + 1))! : ℕ) : ℝ)) :=
        hsumR.comp_injective (add_left_injective (N + 1))
      calc ‖∑' n : ℕ, z ^ (n + (N + 1)) / (((n + (N + 1))! : ℕ) : ℂ)‖
          ≤ ∑' n : ℕ, ‖z ^ (n + (N + 1)) / (((n + (N + 1))! : ℕ) : ℂ)‖ :=
            norm_tsum_le_tsum_norm hsumZ_shift.norm
        _ ≤ ∑' n : ℕ, R ^ (n + (N + 1)) / (((n + (N + 1))! : ℕ) : ℝ) := by
            refine hsumZ_shift.norm.tsum_le_tsum (fun n => ?_) hsumR_shift
            rw [norm_div, norm_pow, Complex.norm_natCast]
            gcongr
    have hBz : ‖Complex.exp z‖ ≤ B := by
      have hzeq : z = X ⬝ᵥ w - (2 : ℂ)⁻¹ * (X ⬝ᵥ (Ξ *ᵥ X)) := eval_expQuadPoly w Ξ X
      rw [hzeq]
      exact hB X hX
    calc ‖MvPolynomial.eval X (expQuadTrunc w Ξ N)‖
        ≤ ‖Complex.exp z‖ + ‖MvPolynomial.eval X (expQuadTrunc w Ξ N) - Complex.exp z‖ := by
          have := norm_add_le (Complex.exp z) (MvPolynomial.eval X (expQuadTrunc w Ξ N) - Complex.exp z)
          simpa using this
      _ ≤ B + tail N := add_le_add hBz hdiff_norm
  have hlim : Filter.Tendsto (fun N => B + tail N) Filter.atTop (nhds (B + 0)) :=
    tendsto_const_nhds.add htail_tendsto
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨∑ i : Fin m, k i, hN_bound⟩)

/-! ## Section 3: Complex Symmetric Contractions, `Q_Ξ(W)`, Square Completion, and `eq:A4-norm` -/

/-- Entrywise complex conjugate `Ā` of a complex matrix `A`. -/
def matConj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  A.map star

@[simp]
lemma matConj_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    matConj A i j = star (A i j) := rfl

@[simp]
lemma matConj_matConj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    matConj (matConj A) = A := by
  ext i j; simp [matConj]

@[simp]
lemma matConj_one {m : ℕ} : matConj (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [matConj, Matrix.one_apply, h]

@[simp]
lemma matConj_zero {m n : ℕ} : matConj (0 : Matrix (Fin m) (Fin n) ℂ) = 0 := by
  ext i j; simp [matConj]

lemma matConj_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    matConj (A + B) = matConj A + matConj B := by
  ext i j; simp [matConj]

lemma matConj_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    matConj (A - B) = matConj A - matConj B := by
  ext i j; simp [matConj]

lemma matConj_mul {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin l) ℂ) :
    matConj (A * B) = matConj A * matConj B := by
  ext i j
  simp [matConj, Matrix.mul_apply]

lemma matConj_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) :
    matConj A *ᵥ star v = star (A *ᵥ v) := by
  ext i
  simp [matConj, Matrix.mulVec, dotProduct]

lemma matConj_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (matConj A)ᵀ = Aᴴ := by
  ext i j; simp [matConj, Matrix.conjTranspose_apply]

lemma transpose_matConj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    matConj Aᵀ = Aᴴ := by
  ext i j; simp [matConj, Matrix.conjTranspose_apply]

lemma matConj_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    matConj Aᴴ = Aᵀ := by
  ext i j; simp [matConj, Matrix.conjTranspose_apply]

lemma conjTranspose_matConj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (matConj A)ᴴ = Aᵀ := by
  ext i j; simp [matConj, Matrix.conjTranspose_apply]

lemma matConj_eq_conjTranspose_of_symm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : Aᵀ = A) : matConj A = Aᴴ := by
  rw [← transpose_matConj, hA]

lemma conjTranspose_eq_matConj_of_symm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : Aᵀ = A) : Aᴴ = matConj A :=
  (matConj_eq_conjTranspose_of_symm hA).symm

lemma matConj_inv {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    matConj A⁻¹ = (matConj A)⁻¹ := by
  have hdet : (matConj A).det = star A.det := by
    simpa [matConj] using (RingHom.map_det (starRingEnd ℂ) A).symm
  by_cases hA : IsUnit A.det
  · have hA' : IsUnit (matConj A).det := by
      rw [hdet]
      exact hA.map (starRingEnd ℂ)
    have hmul : matConj A * matConj A⁻¹ = 1 := by
      rw [← matConj_mul, Matrix.mul_nonsing_inv A hA, matConj_one]
    have hleft := congr_arg ((matConj A)⁻¹ * ·) hmul
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA', Matrix.one_mul,
      Matrix.mul_one] at hleft
    exact hleft
  · have hA' : ¬ IsUnit (matConj A).det := by
      rw [hdet]
      intro hu
      have h1 : IsUnit ((starRingEnd ℂ) (star A.det)) := hu.map (starRingEnd ℂ)
      rw [RCLike.star_def, starRingEnd_self_apply] at h1
      exact hA h1
    rw [Matrix.nonsing_inv_apply_not_isUnit A hA, Matrix.nonsing_inv_apply_not_isUnit _ hA',
      matConj_zero]

lemma isUnit_matConj_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} :
    IsUnit (matConj A) ↔ IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  have hdet : (matConj A).det = star A.det := by
    simpa [matConj] using (RingHom.map_det (starRingEnd ℂ) A).symm
  rw [hdet]
  constructor
  · intro h
    have h1 := h.map (starRingEnd ℂ)
    rw [RCLike.star_def, starRingEnd_self_apply] at h1
    exact h1
  · intro h
    exact h.map (starRingEnd ℂ)

/-- Squared Euclidean norm `|v|^2 = ∑_i ‖v_i‖^2` on `Fin m → ℂ`. -/
def vecNormSq {m : ℕ} (v : Fin m → ℂ) : ℝ :=
  ∑ i : Fin m, ‖v i‖ ^ 2

lemma vecNormSq_nonneg {m : ℕ} (v : Fin m → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp]
lemma vecNormSq_zero {m : ℕ} : vecNormSq (0 : Fin m → ℂ) = 0 := by
  simp [vecNormSq]

@[simp]
lemma vecNormSq_star {m : ℕ} (v : Fin m → ℂ) : vecNormSq (star v) = vecNormSq v := by
  simp [vecNormSq]

lemma vecNormSq_eq_norm_sq_toLp {m : ℕ} (v : Fin m → ℂ) :
    vecNormSq v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma vecNormSq_eq_re_dotProduct {m : ℕ} (v : Fin m → ℂ) :
    vecNormSq v = (star v ⬝ᵥ v).re := by
  simp only [vecNormSq, dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def,
    Complex.conj_mul']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

lemma star_dotProduct_self_eq_ofReal {m : ℕ} (v : Fin m → ℂ) :
    star v ⬝ᵥ v = (vecNormSq v : ℂ) := by
  simp only [vecNormSq, dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
    Complex.ofReal_sum, Complex.ofReal_pow]

lemma vecNormSq_eq_zero_iff {m : ℕ} {v : Fin m → ℂ} :
    vecNormSq v = 0 ↔ v = 0 := by
  rw [vecNormSq_eq_norm_sq_toLp, sq_eq_zero_iff, norm_eq_zero]
  constructor
  · intro h
    ext i
    exact congr_fun (congr_arg WithLp.ofLp h) i
  · rintro rfl; rfl

lemma vecNormSq_pos_of_ne_zero {m : ℕ} {v : Fin m → ℂ} (hv : v ≠ 0) :
    0 < vecNormSq v :=
  lt_of_le_of_ne (vecNormSq_nonneg v) (Ne.symm (mt vecNormSq_eq_zero_iff.mp hv))

lemma vecNormSq_mulVec_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) :
    vecNormSq (A *ᵥ v) ≤ ‖A‖ ^ 2 * vecNormSq v := by
  rw [vecNormSq_eq_norm_sq_toLp, vecNormSq_eq_norm_sq_toLp, ← mul_pow]
  have h := A.l2_opNorm_mulVec (WithLp.toLp 2 v)
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma norm_dotProduct_le_sqrt_mul {m : ℕ} (u v : Fin m → ℂ) :
    ‖u ⬝ᵥ v‖ ≤ Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 (star u)) (WithLp.toLp 2 v)
  have hinner : inner ℂ (WithLp.toLp 2 (star u)) (WithLp.toLp 2 v) = u ⬝ᵥ v := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [hinner] at hcs
  have hu : ‖WithLp.toLp 2 (star u)‖ = Real.sqrt (vecNormSq u) := by
    rw [← vecNormSq_star u, vecNormSq_eq_norm_sq_toLp, Real.sqrt_sq (norm_nonneg _)]
  have hv : ‖WithLp.toLp 2 v‖ = Real.sqrt (vecNormSq v) := by
    rw [vecNormSq_eq_norm_sq_toLp, Real.sqrt_sq (norm_nonneg _)]
  rwa [hu, hv] at hcs

lemma abs_re_quad_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) :
    |(v ⬝ᵥ (A *ᵥ v)).re| ≤ ‖A‖ * vecNormSq v := by
  calc |(v ⬝ᵥ (A *ᵥ v)).re|
      ≤ ‖v ⬝ᵥ (A *ᵥ v)‖ := Complex.abs_re_le_norm _
    _ ≤ Real.sqrt (vecNormSq v) * Real.sqrt (vecNormSq (A *ᵥ v)) := norm_dotProduct_le_sqrt_mul v _
    _ ≤ Real.sqrt (vecNormSq v) * Real.sqrt (‖A‖ ^ 2 * vecNormSq v) := by
        gcongr; exact vecNormSq_mulVec_le A v
    _ = Real.sqrt (vecNormSq v) * (‖A‖ * Real.sqrt (vecNormSq v)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    _ = ‖A‖ * (Real.sqrt (vecNormSq v) * Real.sqrt (vecNormSq v)) := by ring
    _ = ‖A‖ * vecNormSq v := by rw [Real.mul_self_sqrt (vecNormSq_nonneg v)]

lemma l2_opNorm_matConj {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖matConj A‖ = ‖A‖ := by
  have hle : ∀ B : Matrix (Fin m) (Fin m) ℂ, ‖matConj B‖ ≤ ‖B‖ := by
    intro B
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x => ?_
    have hx : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (matConj B) x‖ ^ 2 ≤ (‖B‖ * ‖x‖) ^ 2 := by
      have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (matConj B) x‖ ^ 2 =
          vecNormSq (matConj B *ᵥ WithLp.ofLp x) := by
        rw [vecNormSq_eq_norm_sq_toLp]; rfl
      rw [h1]
      have h2 : matConj B *ᵥ WithLp.ofLp x = star (B *ᵥ star (WithLp.ofLp x)) := by
        rw [← matConj_mulVec, star_star]
      rw [h2, vecNormSq_star]
      calc vecNormSq (B *ᵥ star (WithLp.ofLp x))
          ≤ ‖B‖ ^ 2 * vecNormSq (star (WithLp.ofLp x)) := vecNormSq_mulVec_le B _
        _ = ‖B‖ ^ 2 * vecNormSq (WithLp.ofLp x) := by rw [vecNormSq_star]
        _ = (‖B‖ * ‖x‖) ^ 2 := by rw [vecNormSq_eq_norm_sq_toLp, mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hx
  exact le_antisymm (hle A) (by simpa [matConj_matConj] using hle (matConj A))

lemma l2_opNorm_transpose {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖Aᵀ‖ = ‖A‖ := by
  rw [← conjTranspose_matConj, Matrix.l2_opNorm_conjTranspose, l2_opNorm_matConj]

/-- Characterization of `‖A‖_op < 1` via positive definiteness of `I - A^* A`. -/
lemma opNorm_lt_one_iff_posDef_one_sub_conjTranspose_mul {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖A‖ < 1 ↔ (1 - Aᴴ * A).PosDef := by
  have hherm : (1 - Aᴴ * A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hquad : ∀ x : Fin m → ℂ,
      star x ⬝ᵥ ((1 - Aᴴ * A) *ᵥ x) = ((vecNormSq x - vecNormSq (A *ᵥ x) : ℝ) : ℂ) := by
    intro x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, star_dotProduct_self_eq_ofReal,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
      star_star, star_dotProduct_self_eq_ofReal]
    push_cast; rfl
  constructor
  · intro hA
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hherm, fun x hx => ?_⟩
    rw [hquad x]
    have hpos : 0 < vecNormSq x - vecNormSq (A *ᵥ x) := by
      have hxpos : 0 < vecNormSq x := vecNormSq_pos_of_ne_zero hx
      have hle := vecNormSq_mulVec_le A x
      have hsq : ‖A‖ ^ 2 < 1 := by nlinarith [norm_nonneg A]
      nlinarith
    exact Complex.zero_lt_real.mpr hpos
  · intro hpd
    by_cases hm : m = 0
    · subst hm
      have h0 : ‖A‖ = 0 := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM]
        refine le_antisymm ?_ (norm_nonneg _)
        refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x => ?_
        have hx : x = 0 := Subsingleton.elim _ _
        simp [hx]
      linarith
    · let S : Set (EuclideanSpace ℂ (Fin m)) := Metric.sphere 0 1
      have hScpt : IsCompact S := isCompact_sphere 0 1
      have hSne : S.Nonempty := by
        refine ⟨WithLp.toLp 2 (Pi.single ⟨0, Nat.pos_of_ne_zero hm⟩ (1 : ℂ)), ?_⟩
        simp [S]
      let f : EuclideanSpace ℂ (Fin m) → ℝ := fun x => ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x‖
      have hf_cont : Continuous f := (Matrix.toEuclideanCLM (𝕜 := ℂ) A).continuous.norm
      obtain ⟨x₀, hx₀S, hx₀max⟩ := hScpt.exists_isMaxOn hSne hf_cont.continuousOn
      have hx₀_norm : ‖x₀‖ = 1 := by simpa [S, Metric.mem_sphere] using hx₀S
      have hx₀_ne : WithLp.ofLp x₀ ≠ 0 := by
        intro h0
        have : x₀ = 0 := by ext i; exact congr_fun h0 i
        rw [this, norm_zero] at hx₀_norm
        exact zero_ne_one hx₀_norm
      have hpd_x₀ := hpd.dotProduct_mulVec_pos hx₀_ne
      rw [hquad (WithLp.ofLp x₀)] at hpd_x₀
      have hlt_sq : vecNormSq (A *ᵥ WithLp.ofLp x₀) < vecNormSq (WithLp.ofLp x₀) :=
        sub_pos.mp (Complex.zero_lt_real.mp hpd_x₀)
      have hfx₀_lt : f x₀ < 1 := by
        have h1 : f x₀ ^ 2 = vecNormSq (A *ᵥ WithLp.ofLp x₀) := by
          rw [vecNormSq_eq_norm_sq_toLp]; rfl
        have h2 : vecNormSq (WithLp.ofLp x₀) = 1 := by
          rw [vecNormSq_eq_norm_sq_toLp]; change ‖x₀‖ ^ 2 = 1; rw [hx₀_norm, one_pow]
        rw [h2] at hlt_sq
        nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A x₀)]
      have hnorm_le : ‖A‖ ≤ f x₀ := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
        by_cases hy : y = 0
        · simp [hy]
        · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
          let u : EuclideanSpace ℂ (Fin m) := (‖y‖⁻¹ : ℂ) • y
          have huS : u ∈ S := by
            simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, norm_inv,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hypos, inv_mul_cancel₀ hypos.ne']
          have hle : f u ≤ f x₀ := hx₀max huS
          simp only [f, u, map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hypos] at hle
          have hmul := (inv_mul_le_iff₀ hypos).mp hle
          linarith
      exact lt_of_le_of_lt hnorm_le hfx₀_lt

/-- Characterization of `‖A‖_op < 1` via positive definiteness of `I - A A^*`. -/
lemma opNorm_lt_one_iff_posDef_one_sub_mul_conjTranspose {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖A‖ < 1 ↔ (1 - A * Aᴴ).PosDef := by
  rw [← Matrix.l2_opNorm_conjTranspose A, opNorm_lt_one_iff_posDef_one_sub_conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- Any matrix of operator norm `< 1` satisfies `IsUnit (1 + A)`. -/
lemma isUnit_one_add_of_opNorm_lt_one {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : ‖A‖ < 1) : IsUnit (1 + A) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  by_contra hnot
  rw [isUnit_iff_ne_zero, not_not] at hnot
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hnot
  rw [Matrix.add_mulVec, Matrix.one_mulVec] at hv_eq
  have h1 : v = -(A *ᵥ v) := eq_neg_of_add_eq_zero_left hv_eq
  have h2 : vecNormSq v = vecNormSq (A *ᵥ v) := by
    conv_lhs => rw [h1]
    simp [vecNormSq]
  have hle := vecNormSq_mulVec_le A v
  have hvpos : 0 < vecNormSq v := vecNormSq_pos_of_ne_zero hv_ne
  have hsq : ‖A‖ ^ 2 < 1 := by nlinarith [norm_nonneg A]
  nlinarith

/-- Any matrix of operator norm `< 1` satisfies `IsUnit (1 - A)`. -/
lemma isUnit_one_sub_of_opNorm_lt_one {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : ‖A‖ < 1) : IsUnit (1 - A) := by
  have hneg : ‖-A‖ < 1 := by simpa using hA
  simpa [sub_eq_add_neg] using isUnit_one_add_of_opNorm_lt_one hneg

/-! ### Solution of `v + Ξ v̄ = W` and the Quadratic Form `Q_Ξ(W)` -/

/-- Closed-form unique solution `v = (I - Ξ Ξ̄)⁻¹ (W - Ξ W̄)` of `v + Ξ v̄ = W` for `‖Ξ‖_op < 1`. -/
def solVec {m : ℕ} (Ξ : Matrix (Fin m) (Fin m) ℂ) (W : Fin m → ℂ) : Fin m → ℂ :=
  (1 - Ξ * matConj Ξ)⁻¹ *ᵥ (W - Ξ *ᵥ star W)

lemma isUnit_one_sub_mul_matConj {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ} (hΞ : ‖Ξ‖ < 1) :
    IsUnit (1 - Ξ * matConj Ξ) := by
  refine isUnit_one_sub_of_opNorm_lt_one ?_
  calc ‖Ξ * matConj Ξ‖ ≤ ‖Ξ‖ * ‖matConj Ξ‖ := Matrix.l2_opNorm_mul _ _
    _ = ‖Ξ‖ * ‖Ξ‖ := by rw [l2_opNorm_matConj]
    _ < 1 := by nlinarith [norm_nonneg Ξ]

/-- `solVec Ξ W` satisfies `v + Ξ v̄ = W` whenever `‖Ξ‖_op < 1`. -/
lemma solVec_spec {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ} (hΞ : ‖Ξ‖ < 1) (W : Fin m → ℂ) :
    solVec Ξ W + Ξ *ᵥ star (solVec Ξ W) = W := by
  set M := 1 - Ξ * matConj Ξ
  have hM : IsUnit M := isUnit_one_sub_mul_matConj hΞ
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hM1 : M *ᵥ solVec Ξ W = W - Ξ *ᵥ star W := by
    change M *ᵥ (M⁻¹ *ᵥ (W - Ξ *ᵥ star W)) = W - Ξ *ᵥ star W
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMdet, Matrix.one_mulVec]
  have hMbar : matConj M *ᵥ star (solVec Ξ W) = star W - matConj Ξ *ᵥ W := by
    rw [matConj_mulVec, hM1, star_sub]
    have hstar : star (Ξ *ᵥ star W) = matConj Ξ *ᵥ W := by
      rw [← matConj_mulVec, star_star]
    rw [hstar]
  have hcomm : M * Ξ = Ξ * matConj M := by
    simp only [M, matConj_sub, matConj_one, matConj_mul, matConj_matConj, sub_mul, mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hM2 : M *ᵥ (Ξ *ᵥ star (solVec Ξ W)) = Ξ *ᵥ star W - (Ξ * matConj Ξ) *ᵥ W := by
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hMbar, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec]
  have hsum : M *ᵥ (solVec Ξ W + Ξ *ᵥ star (solVec Ξ W)) = M *ᵥ W := by
    rw [Matrix.mulVec_add, hM1, hM2]
    simp only [M, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  have := congr_arg (M⁻¹ *ᵥ ·) hsum
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMdet] using this

/-- Uniqueness of the solution of `v + Ξ v̄ = W` whenever `‖Ξ‖_op < 1`. -/
lemma solVec_unique {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ} (hΞ : ‖Ξ‖ < 1)
    {W v : Fin m → ℂ} (hv : v + Ξ *ᵥ star v = W) :
    v = solVec Ξ W := by
  set d := v - solVec Ξ W
  have hd : d + Ξ *ᵥ star d = 0 := by
    have hspec := solVec_spec hΞ W
    simp only [d, star_sub, Matrix.mulVec_sub]
    have h := congr_arg₂ (· - ·) hv hspec
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
  have h1 : d = -(Ξ *ᵥ star d) := eq_neg_of_add_eq_zero_left hd
  have h2 : vecNormSq d = vecNormSq (Ξ *ᵥ star d) := by
    conv_lhs => rw [h1]
    simp [vecNormSq]
  have hle : vecNormSq (Ξ *ᵥ star d) ≤ ‖Ξ‖ ^ 2 * vecNormSq d := by
    simpa [vecNormSq_star] using vecNormSq_mulVec_le Ξ (star d)
  have hsq : ‖Ξ‖ ^ 2 < 1 := by nlinarith [norm_nonneg Ξ]
  have h0 : vecNormSq d = 0 := by nlinarith [vecNormSq_nonneg d]
  exact sub_eq_zero.mp (vecNormSq_eq_zero_iff.mp h0)

/-- The fixed-point map `v ↦ W - Ξ v̄` is a strict contraction on `EuclideanSpace ℂ (Fin m)`
when `‖Ξ‖_op < 1` (line 4126). -/
lemma contractingWith_solMap {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ} (hΞ : ‖Ξ‖ < 1)
    (W : Fin m → ℂ) :
    ContractingWith ‖Ξ‖₊
      (fun x : EuclideanSpace ℂ (Fin m) =>
        WithLp.toLp 2 (W - Ξ *ᵥ star (WithLp.ofLp x))) := by
  refine ⟨hΞ, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hsub :
      WithLp.toLp 2 (W - Ξ *ᵥ star (WithLp.ofLp x)) -
        WithLp.toLp 2 (W - Ξ *ᵥ star (WithLp.ofLp y)) =
      WithLp.toLp 2 (-(Ξ *ᵥ star (WithLp.ofLp (x - y)))) := by
    ext i
    simp [Matrix.mulVec_sub, star_sub]
  rw [hsub]
  have hnorm_sq :
      ‖WithLp.toLp 2 (-(Ξ *ᵥ star (WithLp.ofLp (x - y))))‖ ^ 2 ≤ (‖Ξ‖ * ‖x - y‖) ^ 2 := by
    rw [← vecNormSq_eq_norm_sq_toLp]
    have hneg : vecNormSq (-(Ξ *ᵥ star (WithLp.ofLp (x - y)))) =
        vecNormSq (Ξ *ᵥ star (WithLp.ofLp (x - y))) := by simp [vecNormSq]
    rw [hneg]
    calc vecNormSq (Ξ *ᵥ star (WithLp.ofLp (x - y)))
        ≤ ‖Ξ‖ ^ 2 * vecNormSq (star (WithLp.ofLp (x - y))) := vecNormSq_mulVec_le Ξ _
      _ = ‖Ξ‖ ^ 2 * vecNormSq (WithLp.ofLp (x - y)) := by rw [vecNormSq_star]
      _ = (‖Ξ‖ * ‖x - y‖) ^ 2 := by rw [vecNormSq_eq_norm_sq_toLp, mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hnorm_sq

@[simp]
lemma solVec_zero_matrix {m : ℕ} (W : Fin m → ℂ) : solVec 0 W = W := by
  simp [solVec]

@[simp]
lemma solVec_zero_vec {m : ℕ} (Ξ : Matrix (Fin m) (Fin m) ℂ) : solVec Ξ 0 = 0 := by
  simp [solVec]

lemma solVec_add {m : ℕ} (Ξ : Matrix (Fin m) (Fin m) ℂ) (W₁ W₂ : Fin m → ℂ) :
    solVec Ξ (W₁ + W₂) = solVec Ξ W₁ + solVec Ξ W₂ := by
  unfold solVec
  rw [← Matrix.mulVec_add, star_add, Matrix.mulVec_add]
  congr 1
  abel

lemma solVec_smul_real {m : ℕ} (Ξ : Matrix (Fin m) (Fin m) ℂ) (r : ℝ) (W : Fin m → ℂ) :
    solVec Ξ ((r : ℂ) • W) = (r : ℂ) • solVec Ξ W := by
  simp only [solVec, star_smul, RCLike.star_def, Complex.conj_ofReal, Matrix.mulVec_smul,
    ← smul_sub]

/-- The quadratic form `Q_Ξ(W) = Re(v^* W)` where `v + Ξ v̄ = W` (line 4124). -/
def quadForm {m : ℕ} (Ξ : Matrix (Fin m) (Fin m) ℂ) (W : Fin m → ℂ) : ℝ :=
  (star (solVec Ξ W) ⬝ᵥ W).re

@[simp]
lemma quadForm_zero_matrix {m : ℕ} (W : Fin m → ℂ) : quadForm 0 W = vecNormSq W := by
  simp [quadForm, vecNormSq_eq_re_dotProduct]

@[simp]
lemma quadForm_zero_vec {m : ℕ} (Ξ : Matrix (Fin m) (Fin m) ℂ) : quadForm Ξ 0 = 0 := by
  simp [quadForm]

lemma quadForm_nonneg {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ} (hΞ : ‖Ξ‖ < 1) (W : Fin m → ℂ) :
    0 ≤ quadForm Ξ W := by
  set v := solVec Ξ W
  have hW : W = v + Ξ *ᵥ star v := (solVec_spec hΞ W).symm
  have hQ : quadForm Ξ W = vecNormSq v + (star v ⬝ᵥ (Ξ *ᵥ star v)).re := by
    unfold quadForm
    change (star v ⬝ᵥ W).re = _
    rw [hW, dotProduct_add, Complex.add_re, vecNormSq_eq_re_dotProduct]
  rw [hQ]
  have habs : |(star v ⬝ᵥ (Ξ *ᵥ star v)).re| ≤ ‖Ξ‖ * vecNormSq v := by
    simpa [vecNormSq_star] using abs_re_quad_le Ξ (star v)
  have hneg : -(‖Ξ‖ * vecNormSq v) ≤ (star v ⬝ᵥ (Ξ *ᵥ star v)).re := (abs_le.mp habs).1
  nlinarith [vecNormSq_nonneg v]

/-- Continuity of `solVec` on `{(Ξ, W) | ‖Ξ‖_op < 1}`. -/
lemma continuousOn_solVec (m : ℕ) :
    ContinuousOn (fun p : Matrix (Fin m) (Fin m) ℂ × (Fin m → ℂ) => solVec p.1 p.2)
      {p | ‖p.1‖ < 1} := by
  have hconj : Continuous (fun A : Matrix (Fin m) (Fin m) ℂ => matConj A) :=
    continuous_matrix fun i j => continuous_star.comp (continuous_apply_apply i j)
  have hM : Continuous (fun p : Matrix (Fin m) (Fin m) ℂ × (Fin m → ℂ) =>
      1 - p.1 * matConj p.1) :=
    continuous_const.sub (continuous_fst.mul (hconj.comp continuous_fst))
  have hdet : Continuous (fun p : Matrix (Fin m) (Fin m) ℂ × (Fin m → ℂ) =>
      (1 - p.1 * matConj p.1).det) :=
    Continuous.matrix_det hM
  have hadj : Continuous (fun p : Matrix (Fin m) (Fin m) ℂ × (Fin m → ℂ) =>
      (1 - p.1 * matConj p.1).adjugate) :=
    Continuous.matrix_adjugate hM
  have hinv_entry : ∀ i j : Fin m,
      ContinuousOn (fun p : Matrix (Fin m) (Fin m) ℂ × (Fin m → ℂ) =>
        ((1 - p.1 * matConj p.1)⁻¹) i j) {p | ‖p.1‖ < 1} := by
    intro i j
    have hformula : ∀ p : Matrix (Fin m) (Fin m) ℂ × (Fin m → ℂ),
        ((1 - p.1 * matConj p.1)⁻¹) i j =
          ((1 - p.1 * matConj p.1).det)⁻¹ * ((1 - p.1 * matConj p.1).adjugate) i j := fun p => by
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    simp_rw [hformula]
    refine ContinuousOn.mul ?_ ((continuous_apply_apply i j).comp hadj).continuousOn
    refine ContinuousOn.inv₀ hdet.continuousOn fun p hp => ?_
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_mul_matConj hp)).ne_zero
  have hrhs : Continuous (fun p : Matrix (Fin m) (Fin m) ℂ × (Fin m → ℂ) =>
      p.2 - p.1 *ᵥ star p.2) := by
    refine continuous_snd.sub ?_
    rw [continuous_pi_iff]
    intro i
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_apply_apply i j).comp continuous_fst).mul
      (continuous_star.comp ((continuous_apply j).comp continuous_snd))
  unfold solVec
  rw [continuousOn_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  refine continuousOn_finsetSum _ fun j _ => ?_
  exact (hinv_entry i j).mul ((continuous_apply j).comp hrhs).continuousOn

/-- Continuity of `Q_Ξ(W)` on `{(Ξ, W) | ‖Ξ‖_op < 1}`. -/
lemma continuousOn_quadForm (m : ℕ) :
    ContinuousOn (fun p : Matrix (Fin m) (Fin m) ℂ × (Fin m → ℂ) => quadForm p.1 p.2)
      {p | ‖p.1‖ < 1} := by
  unfold quadForm
  refine Complex.continuous_re.comp_continuousOn ?_
  simp only [dotProduct]
  refine continuousOn_finsetSum _ fun i _ => ?_
  exact (continuous_star.comp_continuousOn ((continuous_apply i).comp_continuousOn (continuousOn_solVec m))).mul
    ((continuous_apply i).comp continuous_snd).continuousOn

/-- One-dimensional specialization of `Q_β(x + i y)` (lines 4163–4168). -/
lemma quadForm_one_dim {β : ℝ} (hβ : |β| < 1) (x y : ℝ) :
    quadForm (Matrix.of fun _ _ : Fin 1 => (β : ℂ))
        (fun _ : Fin 1 => (x : ℂ) + Complex.I * (y : ℂ)) =
      x ^ 2 / (1 + β) + y ^ 2 / (1 - β) := by
  let Ξ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => (β : ℂ)
  let W : Fin 1 → ℂ := fun _ => (x : ℂ) + Complex.I * (y : ℂ)
  have h1p : (1 + β : ℝ) ≠ 0 := by linarith [(abs_lt.mp hβ).1]
  have h1m : (1 - β : ℝ) ≠ 0 := by linarith [(abs_lt.mp hβ).2]
  have hΞ : ‖Ξ‖ < 1 := by
    have hdiag : Ξ = Matrix.diagonal (fun _ : Fin 1 => (β : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; simp [Ξ]
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    rw [pi_norm_lt_iff zero_lt_one]
    intro i; simp [hβ]
  set a : ℝ := x / (1 + β)
  set c : ℝ := y / (1 - β)
  let v : Fin 1 → ℂ := fun _ => (a : ℂ) + Complex.I * (c : ℂ)
  have hv : v + Ξ *ᵥ star v = W := by
    ext i; fin_cases i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Ξ, W, v,
      Matrix.of_apply, Pi.star_apply, RCLike.star_def, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, mul_zero, zero_mul,
        sub_zero, add_zero]
      simp only [a]; field_simp [h1p]; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.neg_im, mul_zero, zero_mul,
        add_zero, zero_add, one_mul, neg_mul]
      simp only [c]; field_simp [h1m]; ring
  have hsol : solVec Ξ W = v := (solVec_unique hΞ hv).symm
  unfold quadForm
  rw [hsol]
  simp only [dotProduct, Fin.sum_univ_one, Pi.star_apply, RCLike.star_def, v,
    map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, mul_zero, zero_mul, sub_zero,
    add_zero, zero_add, one_mul, neg_mul]
  simp only [a, c]
  ring

/-- One-dimensional squeezed identity `Q_β(√(1 - β^2) h) = |h|^2 - β Re(h^2)` (line 4168). -/
lemma quadForm_one_dim_squeezed {β : ℝ} (hβ : |β| < 1) (h : ℂ) :
    quadForm (Matrix.of fun _ _ : Fin 1 => (β : ℂ))
        (fun _ : Fin 1 => ((Real.sqrt (1 - β ^ 2) : ℝ) : ℂ) * h) =
      ‖h‖ ^ 2 - β * (h ^ 2).re := by
  have h1p : (1 + β : ℝ) ≠ 0 := by linarith [(abs_lt.mp hβ).1]
  have h1m : (1 - β : ℝ) ≠ 0 := by linarith [(abs_lt.mp hβ).2]
  have hnonneg : 0 ≤ 1 - β ^ 2 := by nlinarith [(abs_lt.mp hβ).1, (abs_lt.mp hβ).2]
  have hsplit : ((Real.sqrt (1 - β ^ 2) : ℝ) : ℂ) * h =
      ((Real.sqrt (1 - β ^ 2) * h.re : ℝ) : ℂ) +
        Complex.I * ((Real.sqrt (1 - β ^ 2) * h.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have hfn : (fun _ : Fin 1 => ((Real.sqrt (1 - β ^ 2) : ℝ) : ℂ) * h) =
      (fun _ : Fin 1 => ((Real.sqrt (1 - β ^ 2) * h.re : ℝ) : ℂ) +
        Complex.I * ((Real.sqrt (1 - β ^ 2) * h.im : ℝ) : ℂ)) := funext fun _ => hsplit
  rw [hfn, quadForm_one_dim hβ]
  rw [mul_pow, mul_pow, Real.sq_sqrt hnonneg]
  have hnorm : ‖h‖ ^ 2 = h.re ^ 2 + h.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsq : (h ^ 2).re = h.re ^ 2 - h.im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  rw [hnorm, hsq]
  field_simp [h1p, h1m]
  ring

/-! ### Exact Square Completion and Penalized Frobenius Norm Bound (`eq:A4-norm`) -/

/-- Exact square completion identity (lines 4127–4131):
with `v = solVec Ξ W`, `b ≥ 0`, and `δ = X - √b v̄`,
`-|X|^2 + Re(2 √b X^t W - X^t Ξ X) = b Q_Ξ(W) - |δ|^2 - Re(δ^t Ξ δ)`. -/
theorem square_completion {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ}
    (hΞsym : Ξᵀ = Ξ) (hΞ : ‖Ξ‖ < 1) (W X : Fin m → ℂ) {b : ℝ} (hb : 0 ≤ b) :
    -vecNormSq X + (2 * (Real.sqrt b : ℂ) * (X ⬝ᵥ W) - X ⬝ᵥ (Ξ *ᵥ X)).re =
      b * quadForm Ξ W - vecNormSq (X - (Real.sqrt b : ℂ) • star (solVec Ξ W)) -
        ((X - (Real.sqrt b : ℂ) • star (solVec Ξ W)) ⬝ᵥ
          (Ξ *ᵥ (X - (Real.sqrt b : ℂ) • star (solVec Ξ W)))).re := by
  set v := solVec Ξ W
  set δ := X - (Real.sqrt b : ℂ) • star v
  have hW : W = v + Ξ *ᵥ star v := (solVec_spec hΞ W).symm
  have hX : X = (Real.sqrt b : ℂ) • star v + δ := by simp [δ]
  set s : ℂ := (Real.sqrt b : ℂ)
  have hs_star : star s = s := by simp [s]
  have hs_sq : s * s = (b : ℂ) := by
    simp only [s, ← Complex.ofReal_mul, Real.mul_self_sqrt hb]
  have hsym_bilin : ∀ u w : Fin m → ℂ, u ⬝ᵥ (Ξ *ᵥ w) = w ⬝ᵥ (Ξ *ᵥ u) := by
    intro u w
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΞsym]
  have hXnorm : vecNormSq X =
      b * vecNormSq v + 2 * Real.sqrt b * (v ⬝ᵥ δ).re + vecNormSq δ := by
    rw [vecNormSq_eq_re_dotProduct, hX, star_add, star_smul, hs_star, star_star,
      add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hconj_cross : star δ ⬝ᵥ star v = star (v ⬝ᵥ δ) := by
      simp [dotProduct, mul_comm]
    rw [hconj_cross]
    have h1 : (s * (s * (v ⬝ᵥ star v))).re = b * vecNormSq v := by
      rw [dotProduct_comm v (star v), ← mul_assoc, hs_sq, star_dotProduct_self_eq_ofReal,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have h2 : (s * (v ⬝ᵥ δ)).re = Real.sqrt b * (v ⬝ᵥ δ).re := by
      simp [s]
    have h3 : (s * star (v ⬝ᵥ δ)).re = Real.sqrt b * (v ⬝ᵥ δ).re := by
      simp [s]
    simp only [Complex.add_re, h1, h2, h3, ← vecNormSq_eq_re_dotProduct]
    ring
  have hXquad : X ⬝ᵥ (Ξ *ᵥ X) =
      (b : ℂ) * (star v ⬝ᵥ (Ξ *ᵥ star v)) + 2 * s * (δ ⬝ᵥ (Ξ *ᵥ star v)) + δ ⬝ᵥ (Ξ *ᵥ δ) := by
    rw [hX, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hsym_bilin (star v) δ]
    linear_combination (star v ⬝ᵥ (Ξ *ᵥ star v)) * hs_sq
  have hXW : 2 * s * (X ⬝ᵥ W) =
      2 * (b : ℂ) * (star v ⬝ᵥ W) + 2 * s * (δ ⬝ᵥ v) + 2 * s * (δ ⬝ᵥ (Ξ *ᵥ star v)) := by
    rw [hX, add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hrhs :
        2 * (b : ℂ) * (star v ⬝ᵥ W) + 2 * s * (δ ⬝ᵥ v) + 2 * s * (δ ⬝ᵥ (Ξ *ᵥ star v)) =
        2 * (b : ℂ) * (star v ⬝ᵥ W) + 2 * s * (δ ⬝ᵥ W) := by
      rw [add_assoc, ← mul_add, ← dotProduct_add, ← hW]
    rw [hrhs]
    linear_combination 2 * (star v ⬝ᵥ W) * hs_sq
  have hQ_expand : quadForm Ξ W = vecNormSq v + (star v ⬝ᵥ (Ξ *ᵥ star v)).re := by
    unfold quadForm
    change (star v ⬝ᵥ W).re = _
    rw [hW, dotProduct_add, Complex.add_re, vecNormSq_eq_re_dotProduct]
  have hre_sub :
      (2 * s * (X ⬝ᵥ W) - X ⬝ᵥ (Ξ *ᵥ X)).re =
        2 * b * quadForm Ξ W + 2 * Real.sqrt b * (δ ⬝ᵥ v).re -
          b * (star v ⬝ᵥ (Ξ *ᵥ star v)).re - (δ ⬝ᵥ (Ξ *ᵥ δ)).re := by
    rw [hXW, hXquad]
    have hcancel :
        (2 * (b : ℂ) * (star v ⬝ᵥ W) + 2 * s * (δ ⬝ᵥ v) + 2 * s * (δ ⬝ᵥ (Ξ *ᵥ star v))) -
          ((b : ℂ) * (star v ⬝ᵥ (Ξ *ᵥ star v)) + 2 * s * (δ ⬝ᵥ (Ξ *ᵥ star v)) +
            δ ⬝ᵥ (Ξ *ᵥ δ)) =
        ((2 * b : ℝ) : ℂ) * (star v ⬝ᵥ W) + ((2 * Real.sqrt b : ℝ) : ℂ) * (δ ⬝ᵥ v) -
          (b : ℂ) * (star v ⬝ᵥ (Ξ *ᵥ star v)) - δ ⬝ᵥ (Ξ *ᵥ δ) := by
      simp only [s, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    rw [hcancel]
    simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, quadForm, v]
  rw [hXnorm, hre_sub, dotProduct_comm δ v]
  nlinarith [hQ_expand]

/-- Upper bound from square completion: the maximum over `X ∈ ℂ^m` is `b Q_Ξ(W)` (line 4132). -/
lemma square_completion_le {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ}
    (hΞsym : Ξᵀ = Ξ) (hΞ : ‖Ξ‖ < 1) (W X : Fin m → ℂ) {b : ℝ} (hb : 0 ≤ b) :
    -vecNormSq X + (2 * (Real.sqrt b : ℂ) * (X ⬝ᵥ W) - X ⬝ᵥ (Ξ *ᵥ X)).re ≤ b * quadForm Ξ W := by
  have heq := square_completion hΞsym hΞ W X hb
  rw [heq]
  set δ := X - (Real.sqrt b : ℂ) • star (solVec Ξ W)
  have habs := abs_re_quad_le Ξ δ
  have hlower : -(‖Ξ‖ * vecNormSq δ) ≤ (δ ⬝ᵥ (Ξ *ᵥ δ)).re := (abs_le.mp habs).1
  nlinarith [vecNormSq_nonneg δ]

/-- Penalized Hermite entry `exp(-b ∑_i f(k_i / b)) * A_k(y, Z)`. -/
def penalizedHermiteEntry {m : ℕ} (C₀ : ℝ) (b : ℕ) (y : Fin m → ℂ)
    (Z : Matrix (Fin m) (Fin m) ℂ) (k : Fin m → ℕ) : ℂ :=
  ((Real.exp (-(b : ℝ) * ∑ i : Fin m, penalty C₀ ((k i : ℝ) / (b : ℝ))) : ℝ) : ℂ) *
    hermiteArray (b : ℂ) y Z k

/-- Entrywise bound on penalized Hermite coefficients (line 4157):
`‖e^{-b ∑ f(k_i/b)} A_k(y, Z)‖ ≤ e^{b Q_Ξ(W) / 2} ∏_{k_i > 0} k_i! (e / k_i)^{k_i}`. -/
theorem penalizedHermiteEntry_norm_le {m : ℕ} (C₀ : ℝ) {b : ℕ} (hb : 1 ≤ b)
    (y : Fin m → ℂ) {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : Zᵀ = Z)
    (hΞ : ‖((Real.exp (-2 * C₀) : ℝ) : ℂ) • Z‖ < 1) (k : Fin m → ℕ) :
    ‖penalizedHermiteEntry C₀ b y Z k‖ ≤
      Real.exp ((b : ℝ) *
        quadForm (((Real.exp (-2 * C₀) : ℝ) : ℂ) • Z) (((Real.exp (-C₀) : ℝ) : ℂ) • y) / 2) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin m => 0 < k i),
          (((k i)! : ℕ) : ℝ) * (Real.exp 1 / (k i : ℝ)) ^ (k i) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  set W : Fin m → ℂ := ((Real.exp (-C₀) : ℝ) : ℂ) • y
  set Ξ : Matrix (Fin m) (Fin m) ℂ := ((Real.exp (-2 * C₀) : ℝ) : ℂ) • Z
  have hΞsym : Ξᵀ = Ξ := by
    simp only [Ξ, Matrix.transpose_smul, hZ]
  set r : Fin m → ℝ := fun i => Real.sqrt (k i : ℝ)
  have hr : ∀ i, 0 ≤ r i := fun i => Real.sqrt_nonneg _
  have hexp_bound : ∀ X : Fin m → ℂ, (∀ i, ‖X i‖ = r i) →
      ‖Complex.exp (X ⬝ᵥ ((Real.sqrt (b : ℝ) : ℂ) • W) - (2 : ℂ)⁻¹ * (X ⬝ᵥ (Ξ *ᵥ X)))‖ ≤
        Real.exp (((b : ℝ) * quadForm Ξ W + ∑ i : Fin m, (k i : ℝ)) / 2) := by
    intro X hX
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hXnorm : vecNormSq X = ∑ i : Fin m, (k i : ℝ) := by
      simp only [vecNormSq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hX i, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hsq := square_completion_le hΞsym hΞ W X hb_pos.le
    rw [hXnorm] at hsq
    have hre :
        (X ⬝ᵥ ((Real.sqrt (b : ℝ) : ℂ) • W) - (2 : ℂ)⁻¹ * (X ⬝ᵥ (Ξ *ᵥ X))).re =
          (2 * (Real.sqrt (b : ℝ) : ℂ) * (X ⬝ᵥ W) - X ⬝ᵥ (Ξ *ᵥ X)).re / 2 := by
      have h1 : X ⬝ᵥ ((Real.sqrt (b : ℝ) : ℂ) • W) - (2 : ℂ)⁻¹ * (X ⬝ᵥ (Ξ *ᵥ X)) =
          ((2 : ℝ) : ℂ)⁻¹ * (2 * (Real.sqrt (b : ℝ) : ℂ) * (X ⬝ᵥ W) - X ⬝ᵥ (Ξ *ᵥ X)) := by
        rw [dotProduct_smul, smul_eq_mul]
        push_cast; ring
      rw [h1, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      ring
    rw [hre]
    linarith
  have hcauchy := expQuadCoeff_cauchy_bound ((Real.sqrt (b : ℝ) : ℂ) • W) Ξ k r hr hexp_bound
  have hresc := hermiteArray_rescale hb_pos C₀ y Z k
  have hcast : (((b : ℝ) : ℂ)) = (b : ℂ) := Complex.ofReal_natCast b
  have hsmulW : ((Real.sqrt (b : ℝ) * Real.exp (-C₀) : ℝ) : ℂ) • y = (Real.sqrt (b : ℝ) : ℂ) • W := by
    simp only [W, smul_smul, Complex.ofReal_mul]
  rw [hcast, hsmulW] at hresc
  unfold penalizedHermiteEntry
  rw [hresc, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_natCast, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_pos (div_pos (Real.exp_pos C₀) (Real.sqrt_pos.mpr hb_pos))]
  have hprod_r_pos : 0 < ∏ i : Fin m, (r i) ^ (k i) := by
    refine Finset.prod_pos fun i _ => ?_
    by_cases hki : k i = 0
    · simp [hki]
    · exact pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hki))) _
  have hcauchy' : ‖expQuadCoeff ((Real.sqrt (b : ℝ) : ℂ) • W) Ξ k‖ ≤
      Real.exp (((b : ℝ) * quadForm Ξ W + ∑ i : Fin m, (k i : ℝ)) / 2) /
        ∏ i : Fin m, (r i) ^ (k i) :=
    (le_div_iff₀ hprod_r_pos).mpr hcauchy
  calc Real.exp (-(b : ℝ) * ∑ i : Fin m, penalty C₀ ((k i : ℝ) / (b : ℝ))) *
        ((multiFactorial k : ℝ) * (Real.exp C₀ / Real.sqrt (b : ℝ)) ^ (∑ i : Fin m, k i) *
          ‖expQuadCoeff ((Real.sqrt (b : ℝ) : ℂ) • W) Ξ k‖)
      ≤ Real.exp (-(b : ℝ) * ∑ i : Fin m, penalty C₀ ((k i : ℝ) / (b : ℝ))) *
        ((multiFactorial k : ℝ) * (Real.exp C₀ / Real.sqrt (b : ℝ)) ^ (∑ i : Fin m, k i) *
          (Real.exp (((b : ℝ) * quadForm Ξ W + ∑ i : Fin m, (k i : ℝ)) / 2) /
            ∏ i : Fin m, (r i) ^ (k i))) := by
        gcongr
    _ = Real.exp ((b : ℝ) * quadForm Ξ W / 2) *
        ∏ i : Fin m,
          ((((k i)! : ℕ) : ℝ) * Real.exp (-(b : ℝ) * penalty C₀ ((k i : ℝ) / (b : ℝ))) *
            (Real.exp C₀ / Real.sqrt (b : ℝ)) ^ (k i) *
            Real.exp ((k i : ℝ) / 2) / (r i) ^ (k i)) := by
        have h1 : Real.exp (-(b : ℝ) * ∑ i : Fin m, penalty C₀ ((k i : ℝ) / (b : ℝ))) =
            ∏ i : Fin m, Real.exp (-(b : ℝ) * penalty C₀ ((k i : ℝ) / (b : ℝ))) := by
          rw [Finset.mul_sum, Real.exp_sum]
        have h2 : (Real.exp C₀ / Real.sqrt (b : ℝ)) ^ (∑ i : Fin m, k i) =
            ∏ i : Fin m, (Real.exp C₀ / Real.sqrt (b : ℝ)) ^ (k i) :=
          (Finset.prod_pow_eq_pow_sum _ _ _).symm
        have h3 : Real.exp (((b : ℝ) * quadForm Ξ W + ∑ i : Fin m, (k i : ℝ)) / 2) =
            Real.exp ((b : ℝ) * quadForm Ξ W / 2) * ∏ i : Fin m, Real.exp ((k i : ℝ) / 2) := by
          rw [add_div, Real.exp_add, Finset.sum_div, Real.exp_sum]
        have h4 : (multiFactorial k : ℝ) = ∏ i : Fin m, (((k i)! : ℕ) : ℝ) := by
          unfold multiFactorial; push_cast; rfl
        rw [h1, h2, h3, h4]
        simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
        ring
    _ ≤ Real.exp ((b : ℝ) * quadForm Ξ W / 2) *
        ∏ i : Fin m,
          (if 0 < k i then (((k i)! : ℕ) : ℝ) * (Real.exp 1 / (k i : ℝ)) ^ (k i) else 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
        by_cases hki : 0 < k i
        · simp only [hki, ↓reduceIte]
          have hki_pos : (0 : ℝ) < (k i : ℝ) := Nat.cast_pos.mpr hki
          have hsqrt_exp : ∀ x : ℝ, 0 < x → Real.sqrt x = Real.exp (Real.log x / 2) := by
            intro x hx
            rw [Real.sqrt_eq_iff_eq_sq hx.le (Real.exp_pos _).le, ← Real.exp_nat_mul]
            have h2 : ((2 : ℕ) : ℝ) * (Real.log x / 2) = Real.log x := by push_cast; ring
            rw [h2, Real.exp_log hx]
          have hexp_base : Real.exp C₀ / Real.sqrt (b : ℝ) = Real.exp (C₀ - Real.log (b : ℝ) / 2) := by
            rw [Real.exp_sub, hsqrt_exp _ hb_pos]
          have hpow_exp : (Real.exp C₀ / Real.sqrt (b : ℝ)) ^ (k i) =
              Real.exp ((k i : ℝ) * (C₀ - Real.log (b : ℝ) / 2)) := by
            rw [hexp_base, ← Real.exp_nat_mul]
          have hri_pow : (r i) ^ (k i) = Real.exp ((k i : ℝ) * Real.log (k i : ℝ) / 2) := by
            have hr_eq : r i = Real.exp (Real.log (k i : ℝ) / 2) := hsqrt_exp _ hki_pos
            rw [hr_eq, ← Real.exp_nat_mul]
            congr 1; ring
          have hpen := penalty_cauchy_exponent_le C₀ hb_pos hki_pos
          have htarget : (Real.exp 1 / (k i : ℝ)) ^ (k i) =
              Real.exp ((k i : ℝ) * (1 - Real.log (k i : ℝ))) := by
            have hbase : Real.exp 1 / (k i : ℝ) = Real.exp (1 - Real.log (k i : ℝ)) := by
              rw [Real.exp_sub, Real.exp_log hki_pos]
            rw [hbase, ← Real.exp_nat_mul]
          rw [hpow_exp, hri_pow, htarget]
          have hlhs :
              (((k i)! : ℕ) : ℝ) * Real.exp (-(b : ℝ) * penalty C₀ ((k i : ℝ) / (b : ℝ))) *
                Real.exp ((k i : ℝ) * (C₀ - Real.log (b : ℝ) / 2)) *
                Real.exp ((k i : ℝ) / 2) / Real.exp ((k i : ℝ) * Real.log (k i : ℝ) / 2) =
              (((k i)! : ℕ) : ℝ) *
                Real.exp (((k i : ℝ) * (C₀ - Real.log (b : ℝ) / 2) -
                  (b : ℝ) * penalty C₀ ((k i : ℝ) / (b : ℝ))) +
                  (k i : ℝ) / 2 - (k i : ℝ) * Real.log (k i : ℝ) / 2) := by
            rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, mul_div_assoc, ← Real.exp_sub]
            congr 2; ring
          rw [hlhs]
          gcongr
          linarith
        · have hki0 : k i = 0 := Nat.eq_zero_of_not_pos hki
          simp [hki0]
    _ = Real.exp ((b : ℝ) * quadForm Ξ W / 2) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin m => 0 < k i),
          (((k i)! : ℕ) : ℝ) * (Real.exp 1 / (k i : ℝ)) ^ (k i) := by
        congr 1
        rw [Finset.prod_filter]

/-- Penalized Frobenius norm bound (`eq:A4-norm`, lines 4133–4160):
for `b ≥ 2`, symmetric `Z`, `W = e^{-C₀} y`, `Ξ = e^{-2C₀} Z` with `‖Ξ‖_op < 1`,
`log ‖(e^{-b ∑ f(k_i/b)} A_k(y, Z))_{0 ≤ k_i < b^2}‖_F ≤ (b / 2) Q_Ξ(W) + 4 m log b`. -/
theorem penalized_frobenius_log_norm_le {m : ℕ} (C₀ : ℝ) {b : ℕ} (hb : 2 ≤ b)
    (y : Fin m → ℂ) {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : Zᵀ = Z)
    (hΞ : ‖((Real.exp (-2 * C₀) : ℝ) : ℂ) • Z‖ < 1) :
    Real.log (Real.sqrt (∑ k : Fin m → Fin (b ^ 2),
      ‖penalizedHermiteEntry C₀ b y Z (fun i => (k i).val)‖ ^ 2)) ≤
      (b : ℝ) / 2 *
        quadForm (((Real.exp (-2 * C₀) : ℝ) : ℂ) • Z) (((Real.exp (-C₀) : ℝ) : ℂ) • y) +
      4 * (m : ℝ) * Real.log (b : ℝ) := by
  have hb1 : 1 ≤ b := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb2_pos : 0 < b ^ 2 := by positivity
  set W : Fin m → ℂ := ((Real.exp (-C₀) : ℝ) : ℂ) • y
  set Ξ : Matrix (Fin m) (Fin m) ℂ := ((Real.exp (-2 * C₀) : ℝ) : ℂ) • Z
  have hentry : ∀ k : Fin m → Fin (b ^ 2),
      ‖penalizedHermiteEntry C₀ b y Z (fun i => (k i).val)‖ ≤
        Real.exp ((b : ℝ) * quadForm Ξ W / 2) * (Real.exp 1 * (b : ℝ)) ^ m := by
    intro k
    have h1 := penalizedHermiteEntry_norm_le C₀ hb1 y hZ hΞ (fun i => (k i).val)
    have hprod_le :
        ∏ i ∈ Finset.univ.filter (fun i : Fin m => 0 < (k i).val),
          (((k i).val ! : ℕ) : ℝ) * (Real.exp 1 / ((k i).val : ℝ)) ^ (k i).val ≤
        ∏ _i : Fin m, (Real.exp 1 * (b : ℝ)) := by
      have hge1 : (1 : ℝ) ≤ ∏ _i ∈ Finset.univ.filter (fun i : Fin m => ¬ 0 < (k i).val),
          (Real.exp 1 * (b : ℝ)) :=
        Finset.one_le_prod₀ fun _ _ => by
          have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
          have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
          nlinarith
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => 0 < (k i).val)]
      calc ∏ i ∈ Finset.univ.filter (fun i : Fin m => 0 < (k i).val),
            (((k i).val ! : ℕ) : ℝ) * (Real.exp 1 / ((k i).val : ℝ)) ^ (k i).val
          ≤ ∏ _i ∈ Finset.univ.filter (fun i : Fin m => 0 < (k i).val),
              (Real.exp 1 * (b : ℝ)) := by
            refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
            rw [Finset.mem_filter] at hi
            have hst := stirling_factorial_mul_pow_le hi.2
            have hlt : ((k i).val : ℝ) ≤ (b : ℝ) ^ 2 := by
              exact_mod_cast (k i).isLt.le
            have hsq : Real.sqrt ((k i).val : ℝ) ≤ (b : ℝ) := by
              calc Real.sqrt ((k i).val : ℝ) ≤ Real.sqrt ((b : ℝ) ^ 2) := Real.sqrt_le_sqrt hlt
                _ = (b : ℝ) := Real.sqrt_sq hb_pos.le
            exact hst.trans (mul_le_mul_of_nonneg_left hsq (Real.exp_pos 1).le)
        _ = (∏ _i ∈ Finset.univ.filter (fun i : Fin m => 0 < (k i).val),
              (Real.exp 1 * (b : ℝ))) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hge1 (Finset.prod_nonneg fun _ _ => by positivity)
    calc ‖penalizedHermiteEntry C₀ b y Z (fun i => (k i).val)‖
        ≤ Real.exp ((b : ℝ) * quadForm Ξ W / 2) *
            ∏ i ∈ Finset.univ.filter (fun i : Fin m => 0 < (k i).val),
              (((k i).val ! : ℕ) : ℝ) * (Real.exp 1 / ((k i).val : ℝ)) ^ (k i).val := h1
      _ ≤ Real.exp ((b : ℝ) * quadForm Ξ W / 2) *
            ∏ _i : Fin m, (Real.exp 1 * (b : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ = Real.exp ((b : ℝ) * quadForm Ξ W / 2) * (Real.exp 1 * (b : ℝ)) ^ m := by
          simp [Finset.prod_const]
  have hsum_le :
      ∑ k : Fin m → Fin (b ^ 2),
        ‖penalizedHermiteEntry C₀ b y Z (fun i => (k i).val)‖ ^ 2 ≤
      ((b : ℝ) ^ (2 * m)) *
        (Real.exp ((b : ℝ) * quadForm Ξ W / 2) * (Real.exp 1 * (b : ℝ)) ^ m) ^ 2 := by
    calc ∑ k : Fin m → Fin (b ^ 2),
          ‖penalizedHermiteEntry C₀ b y Z (fun i => (k i).val)‖ ^ 2
        ≤ ∑ _k : Fin m → Fin (b ^ 2),
            (Real.exp ((b : ℝ) * quadForm Ξ W / 2) * (Real.exp 1 * (b : ℝ)) ^ m) ^ 2 :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hentry k) 2
      _ = ((b : ℝ) ^ (2 * m)) *
            (Real.exp ((b : ℝ) * quadForm Ξ W / 2) * (Real.exp 1 * (b : ℝ)) ^ m) ^ 2 := by
          simp [Finset.sum_const, Fintype.card_pi, pow_mul]
  have hsum_pos :
      0 < ∑ k : Fin m → Fin (b ^ 2),
        ‖penalizedHermiteEntry C₀ b y Z (fun i => (k i).val)‖ ^ 2 := by
    let k0 : Fin m → Fin (b ^ 2) := fun _ => ⟨0, hb2_pos⟩
    have h0 : 0 < ‖penalizedHermiteEntry C₀ b y Z (fun i => (k0 i).val)‖ ^ 2 := by
      have hfn : (fun i : Fin m => (k0 i).val) = 0 := rfl
      rw [hfn]
      simp [penalizedHermiteEntry, hermiteArray_zero_index]
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (f := fun k : Fin m → Fin (b ^ 2) =>
        ‖penalizedHermiteEntry C₀ b y Z (fun i => (k i).val)‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ k0))
  rw [Real.log_sqrt hsum_pos.le]
  have hlog_le :
      Real.log (∑ k : Fin m → Fin (b ^ 2),
        ‖penalizedHermiteEntry C₀ b y Z (fun i => (k i).val)‖ ^ 2) ≤
      Real.log (((b : ℝ) ^ (2 * m)) *
        (Real.exp ((b : ℝ) * quadForm Ξ W / 2) * (Real.exp 1 * (b : ℝ)) ^ m) ^ 2) :=
    Real.log_le_log hsum_pos hsum_le
  have hlog_rhs :
      Real.log (((b : ℝ) ^ (2 * m)) *
        (Real.exp ((b : ℝ) * quadForm Ξ W / 2) * (Real.exp 1 * (b : ℝ)) ^ m) ^ 2) =
      (b : ℝ) * quadForm Ξ W + 2 * (m : ℝ) + 4 * (m : ℝ) * Real.log (b : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow,
      Real.log_mul (Real.exp_pos 1).ne' hb_pos.ne', Real.log_exp]
    push_cast
    ring
  have h1_le_2logb : (1 : ℝ) ≤ 2 * Real.log (b : ℝ) := by
    have hexp_lt : Real.exp 1 < 4 := by
      have := Real.exp_one_lt_d9
      linarith
    have h4_le : (4 : ℝ) ≤ (b : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      nlinarith
    have hlt : Real.exp 1 < (b : ℝ) ^ 2 := lt_of_lt_of_le hexp_lt h4_le
    have hlog := Real.log_lt_log (Real.exp_pos 1) hlt
    rw [Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [hlog_rhs] at hlog_le
  nlinarith

/-! ## Section 4: Rotations, Translations (`eq:A4-trans`), `lem:A4-change`, and `eq:A4-node` -/

/-- Helper: `star (A *ᵥ x) = star x ᵥ* Aᴴ`. -/
lemma star_mulVec_eq_vecMul_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) :
    star (A *ᵥ x) = star x ᵥ* Aᴴ := by
  simpa using (Matrix.vecMul_conjTranspose A (star x)).symm

/-- Helper: `Aᴴᵀ = matConj A`. -/
lemma conjTranspose_transpose_eq_matConj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Aᴴᵀ = matConj A := by
  ext i j; simp [matConj, Matrix.conjTranspose_apply]

/-- Helper: `Aᵀᴴ = matConj A`. -/
lemma transpose_conjTranspose_eq_matConj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Aᵀᴴ = matConj A := by
  ext i j; simp [matConj, Matrix.conjTranspose_apply]

/-- Helper: `(A * B)⁻¹ = B⁻¹ * A⁻¹` for invertible complex square matrices. -/
lemma matrix_mul_inv_rev {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : IsUnit A) (hB : IsUnit B) : (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hABdet : IsUnit (A * B).det := by
    rw [Matrix.det_mul]; exact hAdet.mul hBdet
  have hmul : (A * B) * (B⁻¹ * A⁻¹) = 1 := by
    calc (A * B) * (B⁻¹ * A⁻¹) = A * (B * B⁻¹) * A⁻¹ := by simp [Matrix.mul_assoc]
      _ = A * 1 * A⁻¹ := by rw [Matrix.mul_nonsing_inv B hBdet]
      _ = A * A⁻¹ := by rw [Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv A hAdet
  calc (A * B)⁻¹ = (A * B)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (A * B)⁻¹ * ((A * B) * (B⁻¹ * A⁻¹)) := by rw [hmul]
    _ = ((A * B)⁻¹ * (A * B)) * (B⁻¹ * A⁻¹) := by simp [Matrix.mul_assoc]
    _ = 1 * (B⁻¹ * A⁻¹) := by rw [Matrix.nonsing_inv_mul _ hABdet]
    _ = B⁻¹ * A⁻¹ := Matrix.one_mul _

lemma isUnit_conjTranspose_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} :
    IsUnit Aᴴ ↔ IsUnit A := by
  rw [← matConj_transpose, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose,
    ← Matrix.isUnit_iff_isUnit_det, isUnit_matConj_iff]

lemma isUnit_transpose_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} :
    IsUnit Aᵀ ↔ IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]

/-- Push-through identity: if `I + A B` and `I + B A` are invertible, then
`(I + A B)⁻¹ A = A (I + B A)⁻¹`. -/
lemma inv_one_add_mul_push {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (h1 : IsUnit (1 + A * B)) (h2 : IsUnit (1 + B * A)) :
    (1 + A * B)⁻¹ * A = A * (1 + B * A)⁻¹ := by
  have h1det : IsUnit (1 + A * B).det := (Matrix.isUnit_iff_isUnit_det _).mp h1
  have h2det : IsUnit (1 + B * A).det := (Matrix.isUnit_iff_isUnit_det _).mp h2
  have hcomm : A * (1 + B * A) = (1 + A * B) * A := by
    simp [mul_add, add_mul, Matrix.mul_assoc]
  calc (1 + A * B)⁻¹ * A
      = (1 + A * B)⁻¹ * A * 1 := (Matrix.mul_one _).symm
    _ = (1 + A * B)⁻¹ * A * ((1 + B * A) * (1 + B * A)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ h2det]
    _ = (1 + A * B)⁻¹ * (A * (1 + B * A)) * (1 + B * A)⁻¹ := by simp [Matrix.mul_assoc]
    _ = (1 + A * B)⁻¹ * ((1 + A * B) * A) * (1 + B * A)⁻¹ := by rw [hcomm]
    _ = ((1 + A * B)⁻¹ * (1 + A * B)) * A * (1 + B * A)⁻¹ := by simp [Matrix.mul_assoc]
    _ = A * (1 + B * A)⁻¹ := by rw [Matrix.nonsing_inv_mul _ h1det, Matrix.one_mul]

/-- Real self-adjointness of `v ↦ v + Ξ v̄` for symmetric `Ξ` (lines 4179–4180). -/
lemma re_selfAdjoint_add_symm_conj {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ} (hΞsym : Ξᵀ = Ξ)
    (u v : Fin m → ℂ) :
    (star u ⬝ᵥ (v + Ξ *ᵥ star v)).re = (star (u + Ξ *ᵥ star u) ⬝ᵥ v).re := by
  rw [dotProduct_add, star_add, add_dotProduct, Complex.add_re, Complex.add_re]
  congr 1
  have hconj : star (Ξ *ᵥ star u) ⬝ᵥ v = star (star u ⬝ᵥ (Ξ *ᵥ star v)) := by
    rw [← matConj_mulVec, star_star]
    simp only [dotProduct, Matrix.mulVec, matConj_apply, Pi.star_apply, RCLike.star_def,
      map_sum, map_mul, starRingEnd_self_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsym : Ξ j i = Ξ i j := by
      have := congr_fun (congr_fun hΞsym i) j
      simpa [Matrix.transpose_apply] using this
    rw [hsym]
    ring
  rw [hconj, RCLike.star_def, Complex.conj_re]

/-- Symmetry preservation under congruence `Ξ ↦ Λ Ξ Λ^t`. -/
lemma symm_mul_transpose {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ} (hΞsym : Ξᵀ = Ξ)
    (Λ : Matrix (Fin m) (Fin m) ℂ) :
    (Λ * Ξ * Λᵀ)ᵀ = Λ * Ξ * Λᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΞsym,
    Matrix.mul_assoc]

/-- Contraction preservation: if `‖Λ‖_op ≤ 1` and `‖Ξ‖_op < 1`, then `‖Λ Ξ Λ^t‖_op < 1`
(used on the closed polydisk, lines 4282–4284). -/
lemma opNorm_mul_transpose_lt_one {m : ℕ} {Λ Ξ : Matrix (Fin m) (Fin m) ℂ}
    (hΛ : ‖Λ‖ ≤ 1) (hΞ : ‖Ξ‖ < 1) :
    ‖Λ * Ξ * Λᵀ‖ < 1 := by
  calc ‖Λ * Ξ * Λᵀ‖
      ≤ ‖Λ * Ξ‖ * ‖Λᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Λ‖ * ‖Ξ‖) * ‖Λᵀ‖ := by
        gcongr; exact Matrix.l2_opNorm_mul _ _
    _ = ‖Λ‖ * ‖Ξ‖ * ‖Λ‖ := by rw [l2_opNorm_transpose]
    _ ≤ 1 * ‖Ξ‖ * 1 := by
        have hΛ0 : 0 ≤ ‖Λ‖ := norm_nonneg Λ
        have hΞ0 : 0 ≤ ‖Ξ‖ := norm_nonneg Ξ
        have h1 : ‖Λ‖ * ‖Ξ‖ ≤ 1 * ‖Ξ‖ := mul_le_mul_of_nonneg_right hΛ hΞ0
        have h2 : (‖Λ‖ * ‖Ξ‖) * ‖Λ‖ ≤ (1 * ‖Ξ‖) * 1 :=
          mul_le_mul h1 hΛ hΛ0 (by positivity)
        exact h2
    _ < 1 := by linarith

/-- A unitary matrix `Λ` (`Λ^* Λ = 1`) has operator norm `≤ 1`. -/
lemma opNorm_le_one_of_unitary {m : ℕ} {Λ : Matrix (Fin m) (Fin m) ℂ} (hΛ : Λᴴ * Λ = 1) :
    ‖Λ‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Λ x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Λ x‖ ^ 2 = vecNormSq (Λ *ᵥ WithLp.ofLp x) := by
      rw [vecNormSq_eq_norm_sq_toLp]; rfl
    have h2 : ‖x‖ ^ 2 = vecNormSq (WithLp.ofLp x) := by
      rw [vecNormSq_eq_norm_sq_toLp]
    rw [h1, h2, vecNormSq_eq_re_dotProduct, vecNormSq_eq_re_dotProduct]
    congr 1
    rw [star_mulVec_eq_vecMul_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hΛ, Matrix.one_mulVec]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le

/-- Unitary rotation equivariance of `solVec` (lines 4172–4174). -/
lemma solVec_unitary_rot {m : ℕ} {Λ Ξ : Matrix (Fin m) (Fin m) ℂ}
    (hΛ : Λᴴ * Λ = 1) (hΞ : ‖Ξ‖ < 1) (W : Fin m → ℂ) :
    solVec (Λ * Ξ * Λᵀ) (Λ *ᵥ W) = Λ *ᵥ solVec Ξ W := by
  have hΞ' : ‖Λ * Ξ * Λᵀ‖ < 1 :=
    opNorm_mul_transpose_lt_one (opNorm_le_one_of_unitary hΛ) hΞ
  symm
  refine solVec_unique hΞ' ?_
  have hTbar : Λᵀ * matConj Λ = 1 := by
    have := congr_arg Matrix.transpose hΛ
    simpa [Matrix.transpose_mul, conjTranspose_transpose_eq_matConj] using this
  calc Λ *ᵥ solVec Ξ W + (Λ * Ξ * Λᵀ) *ᵥ star (Λ *ᵥ solVec Ξ W)
      = Λ *ᵥ solVec Ξ W + (Λ * Ξ * Λᵀ) *ᵥ (matConj Λ *ᵥ star (solVec Ξ W)) := by
          rw [matConj_mulVec]
    _ = Λ *ᵥ solVec Ξ W + (Λ * Ξ * (Λᵀ * matConj Λ)) *ᵥ star (solVec Ξ W) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = Λ *ᵥ solVec Ξ W + Λ *ᵥ (Ξ *ᵥ star (solVec Ξ W)) := by
          rw [hTbar, Matrix.mul_one, Matrix.mulVec_mulVec]
    _ = Λ *ᵥ (solVec Ξ W + Ξ *ᵥ star (solVec Ξ W)) := by rw [Matrix.mulVec_add]
    _ = Λ *ᵥ W := by rw [solVec_spec hΞ W]

/-- Unitary rotation invariance of `Q_Ξ(W)` (lines 4172–4174):
`Q_{Λ Ξ Λ^t}(Λ W) = Q_Ξ(W)` whenever `Λ^* Λ = 1`. -/
theorem quadForm_unitary_rot {m : ℕ} {Λ Ξ : Matrix (Fin m) (Fin m) ℂ}
    (hΛ : Λᴴ * Λ = 1) (hΞ : ‖Ξ‖ < 1) (W : Fin m → ℂ) :
    quadForm (Λ * Ξ * Λᵀ) (Λ *ᵥ W) = quadForm Ξ W := by
  unfold quadForm
  rw [solVec_unitary_rot hΛ hΞ W]
  congr 1
  rw [star_mulVec_eq_vecMul_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    hΛ, Matrix.one_mulVec]

/-- Translation of `v` by `h` sends `W` to `W + h + Ξ h̄`. -/
lemma solVec_translate {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ} (hΞ : ‖Ξ‖ < 1)
    (W h : Fin m → ℂ) :
    solVec Ξ (W + h + Ξ *ᵥ star h) = solVec Ξ W + h := by
  symm
  refine solVec_unique hΞ ?_
  rw [star_add, Matrix.mulVec_add]
  have hspec := solVec_spec hΞ W
  calc solVec Ξ W + h + (Ξ *ᵥ star (solVec Ξ W) + Ξ *ᵥ star h)
      = (solVec Ξ W + Ξ *ᵥ star (solVec Ξ W)) + h + Ξ *ᵥ star h := by abel
    _ = W + h + Ξ *ᵥ star h := by rw [hspec]

/-- Translation formula for `Q_Ξ` (`eq:A4-trans`, lines 4174–4180):
`Q_Ξ(W + h + Ξ h̄) - Q_Ξ(W) = Re(h^* (2 W + h + Ξ h̄))`. -/
theorem quadForm_translate {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ}
    (hΞsym : Ξᵀ = Ξ) (hΞ : ‖Ξ‖ < 1) (W h : Fin m → ℂ) :
    quadForm Ξ (W + h + Ξ *ᵥ star h) - quadForm Ξ W =
      (star h ⬝ᵥ ((2 : ℂ) • W + h + Ξ *ᵥ star h)).re := by
  unfold quadForm
  rw [solVec_translate hΞ W h]
  set v := solVec Ξ W
  have hspec : v + Ξ *ᵥ star v = W := solVec_spec hΞ W
  have hsa : (star v ⬝ᵥ (h + Ξ *ᵥ star h)).re = (star h ⬝ᵥ W).re := by
    have h1 := re_selfAdjoint_add_symm_conj hΞsym v h
    rw [hspec] at h1
    have hconj : star W ⬝ᵥ h = star (star h ⬝ᵥ W) := by
      simp [dotProduct, mul_comm]
    rw [h1, hconj, RCLike.star_def, Complex.conj_re]
  rw [star_add, add_dotProduct, add_assoc W, dotProduct_add (star v), dotProduct_add (star h),
    Complex.add_re, Complex.add_re, Complex.add_re, hsa]
  have hrhs :
      star h ⬝ᵥ ((2 : ℂ) • W + h + Ξ *ᵥ star h) =
        (star h ⬝ᵥ W) + (star h ⬝ᵥ W) + star h ⬝ᵥ (h + Ξ *ᵥ star h) := by
    rw [add_assoc ((2 : ℂ) • W), dotProduct_add, dotProduct_smul, smul_eq_mul, two_mul]
  rw [hrhs, Complex.add_re, Complex.add_re]
  ring

/-- Node matrix setup (lines 4182–4188):
given `G > 0`, symmetric `K`, `G - K^* Ḡ⁻¹ K > 0`, `U^* G U = 1`, `L^* L = G - K^* Ḡ⁻¹ K`,
the matrices `C = U^t K U` and `T = L U` satisfy `C^t = C`, `T^* T = I - C^* C`, `IsUnit T`,
and `‖C‖_op < 1`. -/
lemma nodeMatrices_setup {m : ℕ} {G K U L : Matrix (Fin m) (Fin m) ℂ}
    (hG : G.PosDef) (hKsym : Kᵀ = K)
    (hSchur : (G - Kᴴ * (matConj G)⁻¹ * K).PosDef)
    (hU : Uᴴ * G * U = 1)
    (hL : Lᴴ * L = G - Kᴴ * (matConj G)⁻¹ * K) :
    let C := Uᵀ * K * U
    let T := L * U
    Cᵀ = C ∧ Tᴴ * T = 1 - Cᴴ * C ∧ IsUnit T ∧ ‖C‖ < 1 ∧ IsUnit U ∧ IsUnit L := by
  intro C T
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : Uᴴ.det * G.det * U.det = 1 := by
      have := congr_arg Matrix.det hU
      simpa [Matrix.det_mul] using this
    exact isUnit_of_mul_isUnit_right (hdet ▸ isUnit_one)
  have hUdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU_unit
  have hL_unit : IsUnit L := by
    have hLL : IsUnit (Lᴴ * L) := hL ▸ hSchur.isUnit
    rw [Matrix.isUnit_iff_isUnit_det] at hLL ⊢
    rw [Matrix.det_mul] at hLL
    exact isUnit_of_mul_isUnit_right hLL
  have hC_sym : Cᵀ = C := by
    simp only [C, Matrix.transpose_mul, Matrix.transpose_transpose, hKsym, Matrix.mul_assoc]
  have hGinv : G⁻¹ = U * Uᴴ := by
    have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
    have h1 : G * (U * Uᴴ) = 1 := by
      have hUinv : Uᴴ * G = U⁻¹ := by
        calc Uᴴ * G = (Uᴴ * G) * U * U⁻¹ := (Matrix.mul_nonsing_inv_cancel_right U (Uᴴ * G) hUdet).symm
          _ = 1 * U⁻¹ := by rw [hU]
          _ = U⁻¹ := Matrix.one_mul _
      have hU2 : U * (Uᴴ * G) = 1 := by rw [hUinv, Matrix.mul_nonsing_inv U hUdet]
      have hG2 : (U * Uᴴ) * G = 1 := by simpa [Matrix.mul_assoc] using hU2
      calc G * (U * Uᴴ) = G * ((U * Uᴴ) * (G * G⁻¹)) := by rw [Matrix.mul_nonsing_inv G hGdet, Matrix.mul_one]
        _ = G * (((U * Uᴴ) * G) * G⁻¹) := by simp [Matrix.mul_assoc]
        _ = G * G⁻¹ := by rw [hG2, Matrix.one_mul]
        _ = 1 := Matrix.mul_nonsing_inv G hGdet
    calc G⁻¹ = G⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = G⁻¹ * (G * (U * Uᴴ)) := by rw [h1]
      _ = (G⁻¹ * G) * (U * Uᴴ) := by rw [Matrix.mul_assoc]
      _ = U * Uᴴ := by rw [Matrix.nonsing_inv_mul G hGdet, Matrix.one_mul]
  have hGbar_inv : (matConj G)⁻¹ = matConj U * Uᵀ := by
    rw [← matConj_inv, hGinv, matConj_mul, matConj_conjTranspose]
  have hTT : Tᴴ * T = 1 - Cᴴ * C := by
    calc Tᴴ * T = Uᴴ * (Lᴴ * L) * U := by simp [T, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Uᴴ * (G - Kᴴ * (matConj G)⁻¹ * K) * U := by rw [hL]
      _ = Uᴴ * G * U - Uᴴ * Kᴴ * (matConj U * Uᵀ) * K * U := by
          rw [hGbar_inv]; simp [mul_sub, sub_mul, Matrix.mul_assoc]
      _ = 1 - (Uᵀ * K * U)ᴴ * (Uᵀ * K * U) := by
          rw [hU]
          simp [Matrix.conjTranspose_mul, transpose_conjTranspose_eq_matConj, Matrix.mul_assoc]
      _ = 1 - Cᴴ * C := rfl
  have hT_unit : IsUnit T := hL_unit.mul hU_unit
  have h1mCC_pd : (1 - Cᴴ * C).PosDef := by
    rw [← hTT]
    have hTT_eq : Tᴴ * T = Uᴴ * (Lᴴ * L) * U := by
      simp [T, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hTT_eq, hL]
    exact hSchur.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hU_unit)
  have hC_norm : ‖C‖ < 1 := (opNorm_lt_one_iff_posDef_one_sub_conjTranspose_mul C).mpr h1mCC_pd
  exact ⟨hC_sym, hTT, hT_unit, hC_norm, hU_unit, hL_unit⟩

/-! ### Lemma `lem:A4-change`: Jacobi-Group Transformation of `Q_Ξ` -/

/-- The matrix `J = I + Ξ C` in `lem:A4-change`. -/
def squeezeJ {m : ℕ} (Ξ C : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  1 + Ξ * C

/-- The squeezed vector `W' = T J⁻¹ W` (`eq:A4-squeeze`). -/
def squeezeW {m : ℕ} (T Ξ C : Matrix (Fin m) (Fin m) ℂ) (W : Fin m → ℂ) : Fin m → ℂ :=
  (T * (squeezeJ Ξ C)⁻¹) *ᵥ W

/-- The squeezed symmetric matrix `Ξ' = T J⁻¹ (Ξ + C^*) T̄⁻¹` (`eq:A4-squeeze`). -/
def squeezeXi {m : ℕ} (T Ξ C : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  T * (squeezeJ Ξ C)⁻¹ * (Ξ + Cᴴ) * (matConj T)⁻¹

lemma squeezeJ_isUnit {m : ℕ} {Ξ C : Matrix (Fin m) (Fin m) ℂ}
    (hΞ : ‖Ξ‖ < 1) (hC : ‖C‖ < 1) : IsUnit (squeezeJ Ξ C) := by
  refine isUnit_one_add_of_opNorm_lt_one ?_
  calc ‖Ξ * C‖ ≤ ‖Ξ‖ * ‖C‖ := Matrix.l2_opNorm_mul _ _
    _ < 1 * 1 := mul_lt_mul'' hΞ hC (norm_nonneg _) (norm_nonneg _)
    _ = 1 := one_mul 1

lemma isUnit_one_add_C_mul_Xi {m : ℕ} {Ξ C : Matrix (Fin m) (Fin m) ℂ}
    (hΞ : ‖Ξ‖ < 1) (hC : ‖C‖ < 1) : IsUnit (1 + C * Ξ) := by
  refine isUnit_one_add_of_opNorm_lt_one ?_
  calc ‖C * Ξ‖ ≤ ‖C‖ * ‖Ξ‖ := Matrix.l2_opNorm_mul _ _
    _ < 1 * 1 := mul_lt_mul'' hC hΞ (norm_nonneg _) (norm_nonneg _)
    _ = 1 := one_mul 1

lemma isUnit_of_conjTranspose_mul_eq_one_sub {m : ℕ} {C T : Matrix (Fin m) (Fin m) ℂ}
    (hC : ‖C‖ < 1) (hT : Tᴴ * T = 1 - Cᴴ * C) : IsUnit T := by
  have hpd : (1 - Cᴴ * C).PosDef := (opNorm_lt_one_iff_posDef_one_sub_conjTranspose_mul C).mp hC
  have hu : IsUnit (Tᴴ * T) := hT ▸ hpd.isUnit
  rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
  rw [Matrix.det_mul] at hu
  exact isUnit_of_mul_isUnit_right hu

/-- Decomposition `Ξ' = T C^* T̄⁻¹ + T J⁻¹ Ξ T^t` and symmetry of `Ξ'` (lines 4215–4223). -/
lemma squeezeXi_symm {m : ℕ} {C Ξ T : Matrix (Fin m) (Fin m) ℂ}
    (hCsym : Cᵀ = C) (hΞsym : Ξᵀ = Ξ) (hC : ‖C‖ < 1) (hΞ : ‖Ξ‖ < 1)
    (hT : Tᴴ * T = 1 - Cᴴ * C) :
    (squeezeXi T Ξ C)ᵀ = squeezeXi T Ξ C := by
  have hT_unit : IsUnit T := isUnit_of_conjTranspose_mul_eq_one_sub hC hT
  have hTbar_unit : IsUnit (matConj T) := isUnit_matConj_iff.mpr hT_unit
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT_unit
  have hTbardet : IsUnit (matConj T).det := (Matrix.isUnit_iff_isUnit_det _).mp hTbar_unit
  have hJ_unit : IsUnit (squeezeJ Ξ C) := squeezeJ_isUnit hΞ hC
  have hJdet : IsUnit (squeezeJ Ξ C).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ_unit
  have hCXi_unit : IsUnit (1 + C * Ξ) := isUnit_one_add_C_mul_Xi hΞ hC
  -- Tᵀ * matConj T = 1 - C * Cᴴ
  have hTtTbar : Tᵀ * matConj T = 1 - C * Cᴴ := by
    ext i j
    have hij := congr_fun (congr_fun hT j) i
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, matConj_apply] at hij ⊢
    have hCeq : ∀ k, star (C k j) * C k i = C i k * star (C j k) := fun k => by
      have h1 : C k j = C j k := by
        have := congr_fun (congr_fun hCsym j) k; simpa [Matrix.transpose_apply] using this
      have h2 : C k i = C i k := by
        have := congr_fun (congr_fun hCsym i) k; simpa [Matrix.transpose_apply] using this
      rw [h1, h2, mul_comm]
    have hTeq : ∀ k, star (T k j) * T k i = T k i * star (T k j) := fun k => mul_comm _ _
    simp only [hCeq, hTeq] at hij
    simpa [eq_comm] using hij
  have hsplit : Ξ + Cᴴ = squeezeJ Ξ C * Cᴴ + Ξ * (Tᵀ * matConj T) := by
    rw [hTtTbar, squeezeJ]
    simp only [add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have hdecomp : squeezeXi T Ξ C =
      T * Cᴴ * (matConj T)⁻¹ + T * (squeezeJ Ξ C)⁻¹ * Ξ * Tᵀ := by
    unfold squeezeXi
    rw [hsplit]
    calc T * (squeezeJ Ξ C)⁻¹ * (squeezeJ Ξ C * Cᴴ + Ξ * (Tᵀ * matConj T)) * (matConj T)⁻¹
        = (T * ((squeezeJ Ξ C)⁻¹ * squeezeJ Ξ C) * Cᴴ) * (matConj T)⁻¹ +
            T * (squeezeJ Ξ C)⁻¹ * Ξ * Tᵀ * (matConj T * (matConj T)⁻¹) := by
            simp [mul_add, add_mul, Matrix.mul_assoc]
      _ = T * Cᴴ * (matConj T)⁻¹ + T * (squeezeJ Ξ C)⁻¹ * Ξ * Tᵀ := by
            rw [Matrix.nonsing_inv_mul _ hJdet, Matrix.mul_one,
              Matrix.mul_nonsing_inv _ hTbardet, Matrix.mul_one]
  have hterm2_sym : (T * (squeezeJ Ξ C)⁻¹ * Ξ * Tᵀ)ᵀ = T * (squeezeJ Ξ C)⁻¹ * Ξ * Tᵀ := by
    have hJt : (squeezeJ Ξ C)ᵀ = 1 + C * Ξ := by
      simp [squeezeJ, Matrix.transpose_mul, hCsym, hΞsym]
    have hpush : (squeezeJ Ξ C)⁻¹ * Ξ = Ξ * (1 + C * Ξ)⁻¹ :=
      inv_one_add_mul_push hJ_unit hCXi_unit
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hΞsym, Matrix.transpose_nonsing_inv, hJt]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc T Ξ, ← hpush]
    simp [Matrix.mul_assoc]
  have hterm1_sym : (T * Cᴴ * (matConj T)⁻¹)ᵀ = T * Cᴴ * (matConj T)⁻¹ := by
    have h1mCC_unit : IsUnit (1 - C * Cᴴ) :=
      ((opNorm_lt_one_iff_posDef_one_sub_mul_conjTranspose C).mp hC).isUnit
    have h1mCC_det : IsUnit (1 - C * Cᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp h1mCC_unit
    have h1mChC_unit : IsUnit (1 - Cᴴ * C) :=
      ((opNorm_lt_one_iff_posDef_one_sub_conjTranspose_mul C).mp hC).isUnit
    have h1mChC_det : IsUnit (1 - Cᴴ * C).det := (Matrix.isUnit_iff_isUnit_det _).mp h1mChC_unit
    have hTt_unit : IsUnit Tᵀ := isUnit_transpose_iff.mpr hT_unit
    have hRbar : (1 - C * Cᴴ)⁻¹ = (matConj T)⁻¹ * (Tᵀ)⁻¹ := by
      rw [← hTtTbar, matrix_mul_inv_rev hTt_unit hTbar_unit]
    have hTtdet : IsUnit Tᵀ.det := (Matrix.isUnit_iff_isUnit_det _).mp hTt_unit
    have hrewrite : T * Cᴴ * (matConj T)⁻¹ = T * (Cᴴ * (1 - C * Cᴴ)⁻¹) * Tᵀ := by
      rw [hRbar]
      calc T * Cᴴ * (matConj T)⁻¹
          = T * Cᴴ * (matConj T)⁻¹ * ((Tᵀ)⁻¹ * Tᵀ) := by
              rw [Matrix.nonsing_inv_mul _ hTtdet, Matrix.mul_one]
        _ = T * (Cᴴ * ((matConj T)⁻¹ * (Tᵀ)⁻¹)) * Tᵀ := by simp [Matrix.mul_assoc]
    have hmid_sym : (Cᴴ * (1 - C * Cᴴ)⁻¹)ᵀ = Cᴴ * (1 - C * Cᴴ)⁻¹ := by
      have hcomm : (1 - Cᴴ * C) * Cᴴ = Cᴴ * (1 - C * Cᴴ) := by
        simp [sub_mul, mul_sub, Matrix.mul_assoc]
      have hpushC : (1 - Cᴴ * C)⁻¹ * Cᴴ = Cᴴ * (1 - C * Cᴴ)⁻¹ := by
        calc (1 - Cᴴ * C)⁻¹ * Cᴴ
            = (1 - Cᴴ * C)⁻¹ * Cᴴ * ((1 - C * Cᴴ) * (1 - C * Cᴴ)⁻¹) := by
                rw [Matrix.mul_nonsing_inv _ h1mCC_det, Matrix.mul_one]
          _ = (1 - Cᴴ * C)⁻¹ * (Cᴴ * (1 - C * Cᴴ)) * (1 - C * Cᴴ)⁻¹ := by simp [Matrix.mul_assoc]
          _ = (1 - Cᴴ * C)⁻¹ * ((1 - Cᴴ * C) * Cᴴ) * (1 - C * Cᴴ)⁻¹ := by rw [← hcomm]
          _ = ((1 - Cᴴ * C)⁻¹ * (1 - Cᴴ * C)) * Cᴴ * (1 - C * Cᴴ)⁻¹ := by simp [Matrix.mul_assoc]
          _ = Cᴴ * (1 - C * Cᴴ)⁻¹ := by rw [Matrix.nonsing_inv_mul _ h1mChC_det, Matrix.one_mul]
      have hCht : Cᴴᵀ = Cᴴ := by
        rw [conjTranspose_transpose_eq_matConj, matConj_eq_conjTranspose_of_symm hCsym]
      have h1mCCt : (1 - C * Cᴴ)ᵀ = 1 - Cᴴ * C := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hCht, hCsym]
      rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, h1mCCt, hCht, hpushC]
    rw [hrewrite, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hmid_sym]
    simp [Matrix.mul_assoc]
  rw [hdecomp, Matrix.transpose_add, hterm1_sym, hterm2_sym]

/-- Core algebraic identity in the proof of `lem:A4-change` (lines 4225–4231):
putting `R = (1 - C^* C)⁻¹` and `R̄ = (1 - C C^*)⁻¹`,
`J R J^* - (Ξ + C^*) R̄ (Ξ + C^*)^* = I - Ξ Ξ^*`. -/
lemma squeeze_schur_identity {m : ℕ} {C Ξ : Matrix (Fin m) (Fin m) ℂ}
    (hC : ‖C‖ < 1) :
    let R := (1 - Cᴴ * C)⁻¹
    let Rbar := (1 - C * Cᴴ)⁻¹
    let J := squeezeJ Ξ C
    J * R * Jᴴ - (Ξ + Cᴴ) * Rbar * (Ξ + Cᴴ)ᴴ = 1 - Ξ * Ξᴴ := by
  intro R Rbar J
  have h1mChC_det : IsUnit (1 - Cᴴ * C).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((opNorm_lt_one_iff_posDef_one_sub_conjTranspose_mul C).mp hC).isUnit
  have h1mCC_det : IsUnit (1 - C * Cᴴ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((opNorm_lt_one_iff_posDef_one_sub_mul_conjTranspose C).mp hC).isUnit
  have hCR : C * R = Rbar * C := by
    have hcomm : (1 - C * Cᴴ) * C = C * (1 - Cᴴ * C) := by
      simp [sub_mul, mul_sub, Matrix.mul_assoc]
    calc C * R = (Rbar * (1 - C * Cᴴ)) * (C * R) := by rw [Matrix.nonsing_inv_mul _ h1mCC_det, Matrix.one_mul]
      _ = Rbar * ((1 - C * Cᴴ) * C) * R := by simp [Matrix.mul_assoc]
      _ = Rbar * (C * (1 - Cᴴ * C)) * R := by rw [hcomm]
      _ = Rbar * C * ((1 - Cᴴ * C) * R) := by simp [Matrix.mul_assoc]
      _ = Rbar * C := by rw [Matrix.mul_nonsing_inv _ h1mChC_det, Matrix.mul_one]
  have hRCh : R * Cᴴ = Cᴴ * Rbar := by
    have hRh : Rᴴ = R := by
      rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hRbarh : Rbarᴴ = Rbar := by
      rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have := congr_arg Matrix.conjTranspose hCR
    simpa [Matrix.conjTranspose_mul, hRh, hRbarh] using this
  have hR_sub : R - Cᴴ * Rbar * C = 1 := by
    calc R - Cᴴ * Rbar * C = R - R * Cᴴ * C := by rw [← hRCh]
      _ = R * (1 - Cᴴ * C) := by simp [mul_sub, Matrix.mul_assoc]
      _ = 1 := Matrix.nonsing_inv_mul _ h1mChC_det
  have hRbar_sub : Rbar - C * R * Cᴴ = 1 := by
    calc Rbar - C * R * Cᴴ = Rbar - Rbar * C * Cᴴ := by rw [hCR]
      _ = Rbar * (1 - C * Cᴴ) := by simp [mul_sub, Matrix.mul_assoc]
      _ = 1 := Matrix.nonsing_inv_mul _ h1mCC_det
  have hJh : Jᴴ = 1 + Cᴴ * Ξᴴ := by
    simp [J, squeezeJ, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_mul]
  have hXCh : (Ξ + Cᴴ)ᴴ = Ξᴴ + C := by
    simp [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
  have hexp1 : J * R * Jᴴ =
      R + Ξ * C * R + R * Cᴴ * Ξᴴ + Ξ * (C * R * Cᴴ) * Ξᴴ := by
    rw [hJh]; simp only [J, squeezeJ, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have hexp2 : (Ξ + Cᴴ) * Rbar * (Ξ + Cᴴ)ᴴ =
      Ξ * Rbar * Ξᴴ + Ξ * Rbar * C + Cᴴ * Rbar * Ξᴴ + Cᴴ * Rbar * C := by
    rw [hXCh]; simp only [add_mul, mul_add, Matrix.mul_assoc]
    abel
  rw [hexp1, hexp2]
  have h1 : Ξ * C * R = Ξ * Rbar * C := by rw [Matrix.mul_assoc Ξ C R, hCR, ← Matrix.mul_assoc]
  have h2 : R * Cᴴ * Ξᴴ = Cᴴ * Rbar * Ξᴴ := by rw [hRCh]
  rw [h1, h2]
  have h3 : Ξ * (C * R * Cᴴ) * Ξᴴ - Ξ * Rbar * Ξᴴ = -(Ξ * Ξᴴ) := by
    calc Ξ * (C * R * Cᴴ) * Ξᴴ - Ξ * Rbar * Ξᴴ
        = -(Ξ * (Rbar - C * R * Cᴴ) * Ξᴴ) := by
            simp [mul_sub, sub_mul, Matrix.mul_assoc]
      _ = -(Ξ * 1 * Ξᴴ) := by rw [hRbar_sub]
      _ = -(Ξ * Ξᴴ) := by rw [Matrix.mul_one]
  calc (R + Ξ * Rbar * C + Cᴴ * Rbar * Ξᴴ + Ξ * (C * R * Cᴴ) * Ξᴴ) -
        (Ξ * Rbar * Ξᴴ + Ξ * Rbar * C + Cᴴ * Rbar * Ξᴴ + Cᴴ * Rbar * C)
      = (R - Cᴴ * Rbar * C) + (Ξ * (C * R * Cᴴ) * Ξᴴ - Ξ * Rbar * Ξᴴ) := by abel
    _ = 1 + -(Ξ * Ξᴴ) := by rw [hR_sub, h3]
    _ = 1 - Ξ * Ξᴴ := sub_eq_add_neg _ _

/-- Congruence identity `1 - Ξ' (Ξ')^* = (T J⁻¹) (1 - Ξ Ξ^*) (T J⁻¹)^*` (line 4230). -/
lemma squeezeXi_posDef_identity {m : ℕ} {C Ξ T : Matrix (Fin m) (Fin m) ℂ}
    (hCsym : Cᵀ = C) (hC : ‖C‖ < 1) (hΞ : ‖Ξ‖ < 1) (hT : Tᴴ * T = 1 - Cᴴ * C) :
    1 - squeezeXi T Ξ C * (squeezeXi T Ξ C)ᴴ =
      (T * (squeezeJ Ξ C)⁻¹) * (1 - Ξ * Ξᴴ) * (T * (squeezeJ Ξ C)⁻¹)ᴴ := by
  have hT_unit : IsUnit T := isUnit_of_conjTranspose_mul_eq_one_sub hC hT
  have hTh_unit : IsUnit Tᴴ := isUnit_conjTranspose_iff.mpr hT_unit
  have hTt_unit : IsUnit Tᵀ := isUnit_transpose_iff.mpr hT_unit
  have hTbar_unit : IsUnit (matConj T) := isUnit_matConj_iff.mpr hT_unit
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT_unit
  have hThdet : IsUnit Tᴴ.det := (Matrix.isUnit_iff_isUnit_det Tᴴ).mp hTh_unit
  have hJ_unit : IsUnit (squeezeJ Ξ C) := squeezeJ_isUnit hΞ hC
  have hJdet : IsUnit (squeezeJ Ξ C).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ_unit
  have hJhdet : IsUnit (squeezeJ Ξ C)ᴴ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_iff.mpr hJ_unit)
  have hTtTbar : Tᵀ * matConj T = 1 - C * Cᴴ := by
    ext i j
    have hij := congr_fun (congr_fun hT j) i
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, matConj_apply] at hij ⊢
    have hCeq : ∀ k, star (C k j) * C k i = C i k * star (C j k) := fun k => by
      have h1 : C k j = C j k := by
        have := congr_fun (congr_fun hCsym j) k; simpa [Matrix.transpose_apply] using this
      have h2 : C k i = C i k := by
        have := congr_fun (congr_fun hCsym i) k; simpa [Matrix.transpose_apply] using this
      rw [h1, h2, mul_comm]
    have hTeq : ∀ k, star (T k j) * T k i = T k i * star (T k j) := fun k => mul_comm _ _
    simp only [hCeq, hTeq] at hij
    simpa [eq_comm] using hij
  have hR : (1 - Cᴴ * C)⁻¹ = T⁻¹ * (Tᴴ)⁻¹ := by
    rw [← hT, matrix_mul_inv_rev hTh_unit hT_unit]
  have hRbar : (1 - C * Cᴴ)⁻¹ = (matConj T)⁻¹ * (Tᵀ)⁻¹ := by
    rw [← hTtTbar, matrix_mul_inv_rev hTt_unit hTbar_unit]
  have hTbar_inv_h : ((matConj T)⁻¹)ᴴ = (Tᵀ)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, conjTranspose_matConj]
  rw [← squeeze_schur_identity (Ξ := Ξ) hC]
  simp only [mul_sub, sub_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv]
  congr 1
  · symm
    calc T * (squeezeJ Ξ C)⁻¹ * (squeezeJ Ξ C * (1 - Cᴴ * C)⁻¹ * (squeezeJ Ξ C)ᴴ) *
          ((squeezeJ Ξ C)ᴴ⁻¹ * Tᴴ)
        = T * ((squeezeJ Ξ C)⁻¹ * squeezeJ Ξ C) * (1 - Cᴴ * C)⁻¹ *
            ((squeezeJ Ξ C)ᴴ * (squeezeJ Ξ C)ᴴ⁻¹) * Tᴴ := by simp [Matrix.mul_assoc]
      _ = T * (T⁻¹ * (Tᴴ)⁻¹) * Tᴴ := by
          rw [Matrix.nonsing_inv_mul _ hJdet, Matrix.mul_nonsing_inv _ hJhdet,
            Matrix.mul_one, Matrix.mul_one, hR]
      _ = (T * T⁻¹) * ((Tᴴ)⁻¹ * Tᴴ) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv T hTdet, Matrix.nonsing_inv_mul Tᴴ hThdet, Matrix.one_mul]
  · unfold squeezeXi
    rw [hRbar]
    simp only [Matrix.conjTranspose_mul, hTbar_inv_h, Matrix.conjTranspose_nonsing_inv,
      Matrix.mul_assoc]

/-- Operator norm contractivity of `Ξ'` in `lem:A4-change`: `‖Ξ'‖_op < 1` (line 4231). -/
lemma squeezeXi_opNorm_lt_one {m : ℕ} {C Ξ T : Matrix (Fin m) (Fin m) ℂ}
    (hCsym : Cᵀ = C) (hC : ‖C‖ < 1) (hΞ : ‖Ξ‖ < 1) (hT : Tᴴ * T = 1 - Cᴴ * C) :
    ‖squeezeXi T Ξ C‖ < 1 := by
  rw [opNorm_lt_one_iff_posDef_one_sub_mul_conjTranspose,
    squeezeXi_posDef_identity hCsym hC hΞ hT]
  have hpd : (1 - Ξ * Ξᴴ).PosDef :=
    (opNorm_lt_one_iff_posDef_one_sub_mul_conjTranspose Ξ).mp hΞ
  have hT_unit : IsUnit T := isUnit_of_conjTranspose_mul_eq_one_sub hC hT
  have hJ_unit : IsUnit (squeezeJ Ξ C) := squeezeJ_isUnit hΞ hC
  have hTJ_unit : IsUnit (T * (squeezeJ Ξ C)⁻¹) :=
    hT_unit.mul ((Matrix.isUnit_nonsing_inv_iff).mpr hJ_unit)
  exact hpd.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hTJ_unit)

/-- Transformed solution vector `v' = (T^*)⁻¹ (v - C^* v̄)` in `lem:A4-change` (lines 4232–4239). -/
lemma solVec_squeeze {m : ℕ} {C Ξ T : Matrix (Fin m) (Fin m) ℂ}
    (hCsym : Cᵀ = C) (hC : ‖C‖ < 1) (hΞ : ‖Ξ‖ < 1) (hT : Tᴴ * T = 1 - Cᴴ * C)
    (W : Fin m → ℂ) :
    solVec (squeezeXi T Ξ C) (squeezeW T Ξ C W) =
      (Tᴴ)⁻¹ *ᵥ (solVec Ξ W - Cᴴ *ᵥ star (solVec Ξ W)) := by
  have hΞ' : ‖squeezeXi T Ξ C‖ < 1 := squeezeXi_opNorm_lt_one hCsym hC hΞ hT
  have hT_unit : IsUnit T := isUnit_of_conjTranspose_mul_eq_one_sub hC hT
  have hTh_unit : IsUnit Tᴴ := isUnit_conjTranspose_iff.mpr hT_unit
  have hTt_unit : IsUnit Tᵀ := isUnit_transpose_iff.mpr hT_unit
  have hTbar_unit : IsUnit (matConj T) := isUnit_matConj_iff.mpr hT_unit
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT_unit
  have hJ_unit : IsUnit (squeezeJ Ξ C) := squeezeJ_isUnit hΞ hC
  have hJdet : IsUnit (squeezeJ Ξ C).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ_unit
  have h1mChC_det : IsUnit (1 - Cᴴ * C).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((opNorm_lt_one_iff_posDef_one_sub_conjTranspose_mul C).mp hC).isUnit
  have h1mCC_det : IsUnit (1 - C * Cᴴ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((opNorm_lt_one_iff_posDef_one_sub_mul_conjTranspose C).mp hC).isUnit
  set v := solVec Ξ W
  set v' := (Tᴴ)⁻¹ *ᵥ (v - Cᴴ *ᵥ star v)
  set R := (1 - Cᴴ * C)⁻¹
  set Rbar := (1 - C * Cᴴ)⁻¹
  have hTtTbar : Tᵀ * matConj T = 1 - C * Cᴴ := by
    ext i j
    have hij := congr_fun (congr_fun hT j) i
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, matConj_apply] at hij ⊢
    have hCeq : ∀ k, star (C k j) * C k i = C i k * star (C j k) := fun k => by
      have h1 : C k j = C j k := by
        have := congr_fun (congr_fun hCsym j) k; simpa [Matrix.transpose_apply] using this
      have h2 : C k i = C i k := by
        have := congr_fun (congr_fun hCsym i) k; simpa [Matrix.transpose_apply] using this
      rw [h1, h2, mul_comm]
    have hTeq : ∀ k, star (T k j) * T k i = T k i * star (T k j) := fun k => mul_comm _ _
    simp only [hCeq, hTeq] at hij
    simpa [eq_comm] using hij
  have hR_eq : T⁻¹ * (Tᴴ)⁻¹ = R := by
    rw [← matrix_mul_inv_rev hTh_unit hT_unit, hT]
  have hRbar_eq : (matConj T)⁻¹ * (Tᵀ)⁻¹ = Rbar := by
    rw [← matrix_mul_inv_rev hTt_unit hTbar_unit, hTtTbar]
  have hCR : C * R = Rbar * C := by
    have hcomm : (1 - C * Cᴴ) * C = C * (1 - Cᴴ * C) := by
      simp [sub_mul, mul_sub, Matrix.mul_assoc]
    calc C * R = (Rbar * (1 - C * Cᴴ)) * (C * R) := by rw [Matrix.nonsing_inv_mul _ h1mCC_det, Matrix.one_mul]
      _ = Rbar * ((1 - C * Cᴴ) * C) * R := by simp [Matrix.mul_assoc]
      _ = Rbar * (C * (1 - Cᴴ * C)) * R := by rw [hcomm]
      _ = Rbar * C * ((1 - Cᴴ * C) * R) := by simp [Matrix.mul_assoc]
      _ = Rbar * C := by rw [Matrix.mul_nonsing_inv _ h1mChC_det, Matrix.mul_one]
  have hRCh : R * Cᴴ = Cᴴ * Rbar := by
    have hRh : Rᴴ = R := by
      rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hRbarh : Rbarᴴ = Rbar := by
      rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have := congr_arg Matrix.conjTranspose hCR
    simpa [Matrix.conjTranspose_mul, hRh, hRbarh] using this
  have hR_sub : R - Cᴴ * Rbar * C = 1 := by
    calc R - Cᴴ * Rbar * C = R - R * Cᴴ * C := by rw [← hRCh]
      _ = R * (1 - Cᴴ * C) := by simp [mul_sub, Matrix.mul_assoc]
      _ = 1 := Matrix.nonsing_inv_mul _ h1mChC_det
  have hRbar_sub : Rbar - C * R * Cᴴ = 1 := by
    calc Rbar - C * R * Cᴴ = Rbar - Rbar * C * Cᴴ := by rw [hCR]
      _ = Rbar * (1 - C * Cᴴ) := by simp [mul_sub, Matrix.mul_assoc]
      _ = 1 := Matrix.nonsing_inv_mul _ h1mCC_det
  -- Compute star v' = (Tᵀ)⁻¹ *ᵥ (star v - C *ᵥ v)
  have hv'_star : star v' = (Tᵀ)⁻¹ *ᵥ (star v - C *ᵥ v) := by
    rw [← matConj_mulVec, matConj_inv, matConj_conjTranspose]
    congr 1
    rw [star_sub, ← matConj_mulVec, matConj_conjTranspose, hCsym, star_star]
  -- Check J * T⁻¹ * (v' + Ξ' * star v') = W
  have hcheck : (squeezeJ Ξ C * T⁻¹) *ᵥ (v' + squeezeXi T Ξ C *ᵥ star v') = W := by
    rw [Matrix.mulVec_add]
    have hterm1 : (squeezeJ Ξ C * T⁻¹) *ᵥ v' = (squeezeJ Ξ C * R) *ᵥ (v - Cᴴ *ᵥ star v) := by
      simp only [v', Matrix.mulVec_mulVec, Matrix.mul_assoc, hR_eq]
    have hterm2 : (squeezeJ Ξ C * T⁻¹) *ᵥ (squeezeXi T Ξ C *ᵥ star v') =
        ((Ξ + Cᴴ) * Rbar) *ᵥ (star v - C *ᵥ v) := by
      rw [hv'_star, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      unfold squeezeXi
      calc squeezeJ Ξ C * T⁻¹ * (T * (squeezeJ Ξ C)⁻¹ * (Ξ + Cᴴ) * (matConj T)⁻¹) * (Tᵀ)⁻¹
          = squeezeJ Ξ C * (T⁻¹ * T) * (squeezeJ Ξ C)⁻¹ * (Ξ + Cᴴ) * ((matConj T)⁻¹ * (Tᵀ)⁻¹) := by
              simp [Matrix.mul_assoc]
        _ = (squeezeJ Ξ C * (squeezeJ Ξ C)⁻¹) * (Ξ + Cᴴ) * Rbar := by
              rw [Matrix.nonsing_inv_mul T hTdet, Matrix.mul_one, hRbar_eq]
        _ = (Ξ + Cᴴ) * Rbar := by rw [Matrix.mul_nonsing_inv _ hJdet, Matrix.one_mul]
    rw [hterm1, hterm2, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
    have hcoeff_v : squeezeJ Ξ C * R - (Ξ + Cᴴ) * Rbar * C = 1 := by
      simp only [squeezeJ, add_mul, Matrix.one_mul, Matrix.mul_assoc]
      rw [hCR]
      calc R + Ξ * (Rbar * C) - (Ξ * (Rbar * C) + Cᴴ * (Rbar * C))
          = R - Cᴴ * Rbar * C := by simp only [Matrix.mul_assoc]; abel
        _ = 1 := hR_sub
    have hcoeff_vbar : (Ξ + Cᴴ) * Rbar - squeezeJ Ξ C * R * Cᴴ = Ξ := by
      simp only [squeezeJ, add_mul, Matrix.one_mul, Matrix.mul_assoc]
      have h1 : R * Cᴴ = Cᴴ * Rbar := hRCh
      rw [h1]
      calc Ξ * Rbar + Cᴴ * Rbar - (Cᴴ * Rbar + Ξ * (C * (Cᴴ * Rbar)))
          = Ξ * Rbar - Ξ * (C * R * Cᴴ) := by
              rw [← h1]; simp only [Matrix.mul_assoc]; abel
        _ = Ξ * (Rbar - C * R * Cᴴ) := by simp [mul_sub, Matrix.mul_assoc]
        _ = Ξ * 1 := by rw [hRbar_sub]
        _ = Ξ := Matrix.mul_one _
    calc (squeezeJ Ξ C * R) *ᵥ v - (squeezeJ Ξ C * R * Cᴴ) *ᵥ star v +
          (((Ξ + Cᴴ) * Rbar) *ᵥ star v - ((Ξ + Cᴴ) * Rbar * C) *ᵥ v)
        = (squeezeJ Ξ C * R - (Ξ + Cᴴ) * Rbar * C) *ᵥ v +
            ((Ξ + Cᴴ) * Rbar - squeezeJ Ξ C * R * Cᴴ) *ᵥ star v := by
            simp only [Matrix.sub_mulVec]; abel
      _ = v + Ξ *ᵥ star v := by rw [hcoeff_v, hcoeff_vbar, Matrix.one_mulVec]
      _ = W := solVec_spec hΞ W
  symm
  refine solVec_unique hΞ' ?_
  have hmul := congr_arg ((T * (squeezeJ Ξ C)⁻¹) *ᵥ ·) hcheck
  have hcancel : (T * (squeezeJ Ξ C)⁻¹) * (squeezeJ Ξ C * T⁻¹) = 1 := by
    calc (T * (squeezeJ Ξ C)⁻¹) * (squeezeJ Ξ C * T⁻¹)
        = T * ((squeezeJ Ξ C)⁻¹ * squeezeJ Ξ C) * T⁻¹ := by simp [Matrix.mul_assoc]
      _ = T * 1 * T⁻¹ := by rw [Matrix.nonsing_inv_mul _ hJdet]
      _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv T hTdet]
  rw [Matrix.mulVec_mulVec, hcancel, Matrix.one_mulVec] at hmul
  exact hmul

/-- Change-of-quadratic-form identity (`eq:A4-change`, lines 4200–4202 & 4240–4246):
`Q_{Ξ'}(T J⁻¹ W) = Q_Ξ(W) - Re(W^t C J⁻¹ W)`. -/
theorem quadForm_squeeze {m : ℕ} {C Ξ T : Matrix (Fin m) (Fin m) ℂ}
    (hCsym : Cᵀ = C) (hΞsym : Ξᵀ = Ξ) (hC : ‖C‖ < 1) (hΞ : ‖Ξ‖ < 1)
    (hT : Tᴴ * T = 1 - Cᴴ * C) (W : Fin m → ℂ) :
    quadForm (squeezeXi T Ξ C) (squeezeW T Ξ C W) =
      quadForm Ξ W - (W ⬝ᵥ ((C * (squeezeJ Ξ C)⁻¹) *ᵥ W)).re := by
  have hT_unit : IsUnit T := isUnit_of_conjTranspose_mul_eq_one_sub hC hT
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT_unit
  have hJ_unit : IsUnit (squeezeJ Ξ C) := squeezeJ_isUnit hΞ hC
  have hJdet : IsUnit (squeezeJ Ξ C).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ_unit
  set v := solVec Ξ W
  set u := (squeezeJ Ξ C)⁻¹ *ᵥ W
  -- Compute (v')^* W' = (star v - C^t v) ⬝ᵥ u
  have hv'_dot :
      star (solVec (squeezeXi T Ξ C) (squeezeW T Ξ C W)) ⬝ᵥ squeezeW T Ξ C W =
        (star v - (v ᵥ* C)) ⬝ᵥ u := by
    rw [solVec_squeeze hCsym hC hΞ hT W]
    unfold squeezeW
    rw [← Matrix.mulVec_mulVec, star_mulVec_eq_vecMul_conjTranspose, Matrix.conjTranspose_nonsing_inv,
      Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul T hTdet, Matrix.one_mulVec]
    congr 1
    rw [star_sub, star_mulVec_eq_vecMul_conjTranspose, Matrix.conjTranspose_conjTranspose, star_star]
  -- Compute v^* W - (v')^* W' = W^t C J⁻¹ W
  have hdiff :
      star v ⬝ᵥ W - star (solVec (squeezeXi T Ξ C) (squeezeW T Ξ C W)) ⬝ᵥ squeezeW T Ξ C W =
        W ⬝ᵥ ((C * (squeezeJ Ξ C)⁻¹) *ᵥ W) := by
    rw [hv'_dot]
    have hW_eq : W = squeezeJ Ξ C *ᵥ u := by
      simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJdet, Matrix.one_mulVec]
    have hvW : star v ⬝ᵥ W = (star v ᵥ* squeezeJ Ξ C) ⬝ᵥ u := by
      rw [hW_eq, Matrix.dotProduct_mulVec]
    rw [hvW, ← sub_dotProduct]
    have hvec : star v ᵥ* squeezeJ Ξ C - (star v - v ᵥ* C) = W ᵥ* C := by
      have hWt : W = v + Ξ *ᵥ star v := (solVec_spec hΞ W).symm
      have hstar_Ξ : star v ᵥ* Ξ = Ξ *ᵥ star v := by
        rw [← Matrix.mulVec_transpose, hΞsym]
      calc star v ᵥ* squeezeJ Ξ C - (star v - v ᵥ* C)
          = (star v + (star v ᵥ* Ξ) ᵥ* C) - (star v - v ᵥ* C) := by
              simp [squeezeJ, Matrix.vecMul_add, Matrix.vecMul_vecMul]
        _ = (v + (star v ᵥ* Ξ)) ᵥ* C := by rw [Matrix.add_vecMul]; abel
        _ = (v + Ξ *ᵥ star v) ᵥ* C := by rw [hstar_Ξ]
        _ = W ᵥ* C := by rw [← hWt]
    rw [hvec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  unfold quadForm
  have hre := congr_arg Complex.re hdiff
  rw [Complex.sub_re] at hre
  linarith

/-- Bundled statement of Lemma `lem:A4-change` (lines 4190–4203). -/
theorem lem_A4_change {m : ℕ} {C Ξ T : Matrix (Fin m) (Fin m) ℂ}
    (hCsym : Cᵀ = C) (hΞsym : Ξᵀ = Ξ) (hC : ‖C‖ < 1) (hΞ : ‖Ξ‖ < 1)
    (hT : Tᴴ * T = 1 - Cᴴ * C) (W : Fin m → ℂ) :
    IsUnit (squeezeJ Ξ C) ∧
      (squeezeXi T Ξ C)ᵀ = squeezeXi T Ξ C ∧
      ‖squeezeXi T Ξ C‖ < 1 ∧
      quadForm (squeezeXi T Ξ C) (squeezeW T Ξ C W) =
        quadForm Ξ W - (W ⬝ᵥ ((C * (squeezeJ Ξ C)⁻¹) *ᵥ W)).re :=
  ⟨squeezeJ_isUnit hΞ hC,
    squeezeXi_symm hCsym hΞsym hC hΞ hT,
    squeezeXi_opNorm_lt_one hCsym hC hΞ hT,
    quadForm_squeeze hCsym hΞsym hC hΞ hT W⟩

/-! ### Single-Node Change and Identity (`eq:A4-node`) -/

/-- The complex holomorphic change function at a single node for fixed translation `h`:
`Δ(W, Ξ) = h^* (2 W + h + Ξ h̄) - (W + h + Ξ h̄)^t C (I + Ξ C)⁻¹ (W + h + Ξ h̄)`
(lines 4249–4253). -/
def nodeStepHolomorphic {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) (h W : Fin m → ℂ)
    (Ξ : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  let Wtr := W + h + Ξ *ᵥ star h
  star h ⬝ᵥ ((2 : ℂ) • W + h + Ξ *ᵥ star h) -
    Wtr ⬝ᵥ ((C * (squeezeJ Ξ C)⁻¹) *ᵥ Wtr)

/-- Combining translation by `h` and squeeze by `(C, T)` changes `Q` by the real part of
`nodeStepHolomorphic C h W Ξ` (lines 4249–4253). -/
theorem nodeStep_quadForm_change {m : ℕ} {C Ξ T : Matrix (Fin m) (Fin m) ℂ}
    (hCsym : Cᵀ = C) (hΞsym : Ξᵀ = Ξ) (hC : ‖C‖ < 1) (hΞ : ‖Ξ‖ < 1)
    (hT : Tᴴ * T = 1 - Cᴴ * C) (h W : Fin m → ℂ) :
    quadForm (squeezeXi T Ξ C) (squeezeW T Ξ C (W + h + Ξ *ᵥ star h)) - quadForm Ξ W =
      (nodeStepHolomorphic C h W Ξ).re := by
  have h1 := quadForm_squeeze hCsym hΞsym hC hΞ hT (W + h + Ξ *ᵥ star h)
  have h2 := quadForm_translate hΞsym hΞ W h
  unfold nodeStepHolomorphic
  simp only [Complex.sub_re]
  linarith

/-- Single-node identity (`eq:A4-node`, lines 4253–4258):
with incoming `(W, Ξ) = (0, 0)` and `h = U⁻¹ a` (where `U^* G U = 1`, `C = U^t K U`, `T = L U`),
the change of `Q` is `|h|^2 - Re(h^t C h) = Re(a^* G a) - Re(a^t K a)`. -/
theorem eq_A4_node {m : ℕ} {G K U L : Matrix (Fin m) (Fin m) ℂ}
    (hG : G.PosDef) (hKsym : Kᵀ = K)
    (hSchur : (G - Kᴴ * (matConj G)⁻¹ * K).PosDef)
    (hU : Uᴴ * G * U = 1)
    (hL : Lᴴ * L = G - Kᴴ * (matConj G)⁻¹ * K)
    (a : Fin m → ℂ) :
    let C := Uᵀ * K * U
    let T := L * U
    let h := U⁻¹ *ᵥ a
    quadForm (squeezeXi T 0 C) (squeezeW T 0 C h) = vecNormSq h - (h ⬝ᵥ (C *ᵥ h)).re ∧
      vecNormSq h - (h ⬝ᵥ (C *ᵥ h)).re = (star a ⬝ᵥ (G *ᵥ a)).re - (a ⬝ᵥ (K *ᵥ a)).re := by
  intro C T h
  obtain ⟨hCsym, hTT, _, hCnorm, hU_unit, _⟩ := nodeMatrices_setup hG hKsym hSchur hU hL
  have hUdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU_unit
  have hUhdet : IsUnit Uᴴ.det :=
    (Matrix.isUnit_iff_isUnit_det Uᴴ).mp (isUnit_conjTranspose_iff.mpr hU_unit)
  have h0sym : (0 : Matrix (Fin m) (Fin m) ℂ)ᵀ = 0 := Matrix.transpose_zero
  have h0norm : ‖(0 : Matrix (Fin m) (Fin m) ℂ)‖ < 1 := by simp
  have hstep := nodeStep_quadForm_change hCsym h0sym hCnorm h0norm hTT h 0
  have htr : (0 : Fin m → ℂ) + h + (0 : Matrix (Fin m) (Fin m) ℂ) *ᵥ star h = h := by simp
  rw [htr, quadForm_zero_vec, sub_zero] at hstep
  have hhol0 : (nodeStepHolomorphic C h 0 0).re = vecNormSq h - (h ⬝ᵥ (C *ᵥ h)).re := by
    simp [nodeStepHolomorphic, squeezeJ, vecNormSq_eq_re_dotProduct]
  have hpart1 : quadForm (squeezeXi T 0 C) (squeezeW T 0 C h) = vecNormSq h - (h ⬝ᵥ (C *ᵥ h)).re :=
    hstep.trans hhol0
  -- Show |h|^2 = Re(a^* G a) and h^t C h = a^t K a
  have hG_eq : G = (Uᴴ)⁻¹ * U⁻¹ := by
    calc G = ((Uᴴ)⁻¹ * Uᴴ) * G * (U * U⁻¹) := by
          rw [Matrix.nonsing_inv_mul Uᴴ hUhdet, Matrix.mul_nonsing_inv U hUdet,
            Matrix.one_mul, Matrix.mul_one]
      _ = (Uᴴ)⁻¹ * (Uᴴ * G * U) * U⁻¹ := by simp [Matrix.mul_assoc]
      _ = (Uᴴ)⁻¹ * 1 * U⁻¹ := by rw [hU]
      _ = (Uᴴ)⁻¹ * U⁻¹ := by rw [Matrix.mul_one]
  have hnorm_eq : vecNormSq h = (star a ⬝ᵥ (G *ᵥ a)).re := by
    rw [vecNormSq_eq_re_dotProduct]
    congr 1
    simp only [h]
    rw [star_mulVec_eq_vecMul_conjTranspose, Matrix.conjTranspose_nonsing_inv,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← hG_eq]
  have hsym_eq : h ⬝ᵥ (C *ᵥ h) = a ⬝ᵥ (K *ᵥ a) := by
    have hUt : (U⁻¹)ᵀ * Uᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv U hUdet, Matrix.transpose_one]
    have h1 : (U⁻¹ *ᵥ a) ⬝ᵥ ((Uᵀ * K * U) *ᵥ (U⁻¹ *ᵥ a)) =
        a ⬝ᵥ (((U⁻¹)ᵀ * (Uᵀ * K * U) * U⁻¹) *ᵥ a) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec]
      simp [Matrix.mul_assoc]
    have hmat : (U⁻¹)ᵀ * (Uᵀ * K * U) * U⁻¹ = K := by
      calc (U⁻¹)ᵀ * (Uᵀ * K * U) * U⁻¹
          = ((U⁻¹)ᵀ * Uᵀ) * K * (U * U⁻¹) := by simp [Matrix.mul_assoc]
        _ = K := by rw [hUt, Matrix.mul_nonsing_inv U hUdet, Matrix.one_mul, Matrix.mul_one]
    exact h1.trans (by rw [hmat])
  exact ⟨hpart1, by rw [hnorm_eq, hsym_eq]⟩

/-! ## Section 5: Cascade Recursion, Transfer Identity (`eq:A4-transfer`), and Torus Moments (`eq:A4-average`) -/

/-- Node data `(G, K, U, L, μ)` satisfying the Section 5.1/5.3 admissibility conditions
(lines 3425–3461 and 4182–4188). -/
structure NodeData (m : ℕ) where
  G : Matrix (Fin m) (Fin m) ℂ
  K : Matrix (Fin m) (Fin m) ℂ
  U : Matrix (Fin m) (Fin m) ℂ
  L : Matrix (Fin m) (Fin m) ℂ
  μ : Fin m → ℂ
  hG : G.PosDef
  hKsym : Kᵀ = K
  hSchur : (G - Kᴴ * (matConj G)⁻¹ * K).PosDef
  hU : Uᴴ * G * U = 1
  hL : Lᴴ * L = G - Kᴴ * (matConj G)⁻¹ * K

namespace NodeData

def C {m : ℕ} (N : NodeData m) : Matrix (Fin m) (Fin m) ℂ := N.Uᵀ * N.K * N.U
def T {m : ℕ} (N : NodeData m) : Matrix (Fin m) (Fin m) ℂ := N.L * N.U

lemma C_symm {m : ℕ} (N : NodeData m) : N.Cᵀ = N.C :=
  (nodeMatrices_setup N.hG N.hKsym N.hSchur N.hU N.hL).1

lemma T_conjTranspose_mul_self {m : ℕ} (N : NodeData m) : N.Tᴴ * N.T = 1 - N.Cᴴ * N.C :=
  (nodeMatrices_setup N.hG N.hKsym N.hSchur N.hU N.hL).2.1

lemma T_isUnit {m : ℕ} (N : NodeData m) : IsUnit N.T :=
  (nodeMatrices_setup N.hG N.hKsym N.hSchur N.hU N.hL).2.2.1

lemma C_opNorm_lt_one {m : ℕ} (N : NodeData m) : ‖N.C‖ < 1 :=
  (nodeMatrices_setup N.hG N.hKsym N.hSchur N.hU N.hL).2.2.2.1

lemma U_isUnit {m : ℕ} (N : NodeData m) : IsUnit N.U :=
  (nodeMatrices_setup N.hG N.hKsym N.hSchur N.hU N.hL).2.2.2.2.1

lemma L_isUnit {m : ℕ} (N : NodeData m) : IsUnit N.L :=
  (nodeMatrices_setup N.hG N.hKsym N.hSchur N.hU N.hL).2.2.2.2.2

/-- Node quadratic energy `Re(z^* G z) - Re(z^t K z)` at centered input `z = a - μ`. -/
def energy {m : ℕ} (N : NodeData m) (z : Fin m → ℂ) : ℝ :=
  (star z ⬝ᵥ (N.G *ᵥ z)).re - (z ⬝ᵥ (N.K *ᵥ z)).re

end NodeData

/-- Cascade data of length `n` with `m` columns: nodes `0..n-1`, positive tail weights
`pTail` (`L_n = diag(√p_{ni})`), and edge log-radii `ρ_{ji}` (`0 ≤ j ≤ n`). -/
structure CascadeData (n m : ℕ) where
  nodes : Fin n → NodeData m
  pTail : Fin m → ℝ
  hpTail : ∀ i, 0 < pTail i
  ρ : Fin (n + 1) → Fin m → ℝ

namespace CascadeData

/-- Tail diagonal matrix `L_n = diag_i √(p_{ni})` (line 4043). -/
def tailL {n m : ℕ} (D : CascadeData n m) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal (fun i => (Real.sqrt (D.pTail i) : ℂ))

lemma tailL_isUnit {n m : ℕ} (D : CascadeData n m) : IsUnit D.tailL := by
  rw [Matrix.isUnit_iff_isUnit_det, tailL, Matrix.det_diagonal]
  rw [isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (D.hpTail i)).ne'

/-- The matrix `L_j` on edge `j` (`0 ≤ j ≤ n`), equal to `(nodes j).L` for `j < n` and
`tailL` for `j = n`. -/
def edgeL {n m : ℕ} (D : CascadeData n m) (j : Fin (n + 1)) : Matrix (Fin m) (Fin m) ℂ :=
  if hj : j.val < n then (D.nodes ⟨j.val, hj⟩).L else D.tailL

lemma edgeL_isUnit {n m : ℕ} (D : CascadeData n m) (j : Fin (n + 1)) : IsUnit (D.edgeL j) := by
  unfold edgeL
  split_ifs with hj
  · exact (D.nodes ⟨j.val, hj⟩).L_isUnit
  · exact D.tailL_isUnit

/-- Edge diagonal scaling matrix `Λ_j(V) = diag_i (e^{-ρ_{ji}} V_{ji})` (line 4267). -/
def edgeDiag {n m : ℕ} (D : CascadeData n m) (V : Fin (n + 1) → Fin m → ℂ)
    (j : Fin (n + 1)) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal (fun i => ((Real.exp (-D.ρ j i) : ℝ) : ℂ) * V j i)

/-- Closed polydisk `|V_{ji}| ≤ e^{ρ_{ji}}` (line 4282). -/
def inClosedPolydisk {n m : ℕ} (D : CascadeData n m) (V : Fin (n + 1) → Fin m → ℂ) : Prop :=
  ∀ j i, ‖V j i‖ ≤ Real.exp (D.ρ j i)

/-- Polytorus `|V_{ji}| = e^{ρ_{ji}}` (line 4076). -/
def onPolytorus {n m : ℕ} (D : CascadeData n m) (V : Fin (n + 1) → Fin m → ℂ) : Prop :=
  ∀ j i, ‖V j i‖ = Real.exp (D.ρ j i)

lemma onPolytorus.inClosedPolydisk {n m : ℕ} {D : CascadeData n m}
    {V : Fin (n + 1) → Fin m → ℂ} (hV : D.onPolytorus V) : D.inClosedPolydisk V :=
  fun j i => (hV j i).le

@[simp]
lemma edgeDiag_zero {n m : ℕ} (D : CascadeData n m) (j : Fin (n + 1)) :
    D.edgeDiag 0 j = 0 := by
  ext i k; simp [edgeDiag, Matrix.diagonal]

lemma edgeDiag_opNorm_le_one {n m : ℕ} {D : CascadeData n m}
    {V : Fin (n + 1) → Fin m → ℂ} (hV : D.inClosedPolydisk V) (j : Fin (n + 1)) :
    ‖D.edgeDiag V j‖ ≤ 1 := by
  rw [edgeDiag, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-D.ρ j i) * ‖V j i‖
      ≤ Real.exp (-D.ρ j i) * Real.exp (D.ρ j i) :=
        mul_le_mul_of_nonneg_left (hV j i) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

lemma edgeDiag_unitary {n m : ℕ} {D : CascadeData n m}
    {V : Fin (n + 1) → Fin m → ℂ} (hV : D.onPolytorus V) (j : Fin (n + 1)) :
    (D.edgeDiag V j)ᴴ * D.edgeDiag V j = 1 := by
  ext i k
  simp only [edgeDiag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte, Pi.star_apply, star_mul', RCLike.star_def, Complex.conj_ofReal]
    have hnorm : star (V j i) * V j i = ((Real.exp (D.ρ j i) ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul', hV j i, Complex.ofReal_pow]
    calc ↑(Real.exp (-D.ρ j i)) * (starRingEnd ℂ) (V j i) * (↑(Real.exp (-D.ρ j i)) * V j i)
        = (↑(Real.exp (-D.ρ j i)) * ↑(Real.exp (-D.ρ j i))) * (star (V j i) * V j i) := by
            simp only [RCLike.star_def]; ring
      _ = ↑(Real.exp (-D.ρ j i) * Real.exp (-D.ρ j i) * Real.exp (D.ρ j i) ^ 2) := by
            rw [hnorm]; push_cast; ring
      _ = 1 := by
            rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            have h0 : -D.ρ j i + -D.ρ j i + (D.ρ j i + D.ρ j i) = 0 := by ring
            rw [h0, Real.exp_zero, Complex.ofReal_one]
  · simp [hik]

/-- Backward recursion for `Ξ` from tail (`k = 0`, edge `n`) to edge `n - k` (`k ≤ n`)
(lines 4268–4276). Independent of the assignment `a`. -/
def xiRev {n m : ℕ} (D : CascadeData n m) (V : Fin (n + 1) → Fin m → ℂ) :
    (k : ℕ) → k ≤ n → Matrix (Fin m) (Fin m) ℂ
  | 0, _ => 0
  | k + 1, hk =>
    let Λ := D.edgeDiag V ⟨n - k, by omega⟩
    let Ξin := Λ * xiRev D V k (by omega) * Λᵀ
    let N := D.nodes ⟨n - (k + 1), by omega⟩
    squeezeXi N.T Ξin N.C

/-- Backward recursion for `W` with arbitrary node centers `μ` from tail (`k = 0`, edge `n`)
to edge `n - k` (`k ≤ n`) (lines 4268–4276). -/
def wRevWithCenters {n m : ℕ} (D : CascadeData n m) (V : Fin (n + 1) → Fin m → ℂ)
    (a : Fin (n + 1) → Fin m → ℂ) (μ : Fin n → Fin m → ℂ) :
    (k : ℕ) → k ≤ n → Fin m → ℂ
  | 0, _ => D.tailL *ᵥ a ⟨n, Nat.lt_succ_self n⟩
  | k + 1, hk =>
    let Λ := D.edgeDiag V ⟨n - k, by omega⟩
    let Win := Λ *ᵥ wRevWithCenters D V a μ k (by omega)
    let Ξin := Λ * xiRev D V k (by omega) * Λᵀ
    let N := D.nodes ⟨n - (k + 1), by omega⟩
    let h := N.U⁻¹ *ᵥ (a ⟨n - (k + 1), by omega⟩ - μ ⟨n - (k + 1), by omega⟩)
    squeezeW N.T Ξin N.C (Win + h + Ξin *ᵥ star h)

/-- Standard cascade vector `W_j` (with node centers `N.μ`). -/
def wRev {n m : ℕ} (D : CascadeData n m) (V : Fin (n + 1) → Fin m → ℂ)
    (a : Fin (n + 1) → Fin m → ℂ) (k : ℕ) (hk : k ≤ n) : Fin m → ℂ :=
  D.wRevWithCenters V a (fun j => (D.nodes j).μ) k hk

/-- Zero-centered cascade vector `W_j^\circ` (all centers `0`, line 4353). -/
def wZeroRev {n m : ℕ} (D : CascadeData n m) (V : Fin (n + 1) → Fin m → ℂ)
    (a : Fin (n + 1) → Fin m → ℂ) (k : ℕ) (hk : k ≤ n) : Fin m → ℂ :=
  D.wRevWithCenters V a 0 k hk

/-- Target matrix `Ξ_tar = Λ₀ Ξ₀ Λ₀^t` (line 4279). -/
def targetXi {n m : ℕ} (D : CascadeData n m) (V : Fin (n + 1) → Fin m → ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  D.edgeDiag V 0 * D.xiRev V n le_rfl * (D.edgeDiag V 0)ᵀ

/-- Target vector `W_tar = Λ₀ W₀` (line 4278). -/
def targetW {n m : ℕ} (D : CascadeData n m) (V : Fin (n + 1) → Fin m → ℂ)
    (a : Fin (n + 1) → Fin m → ℂ) : Fin m → ℂ :=
  D.edgeDiag V 0 *ᵥ D.wRev V a n le_rfl

/-- Target zero-centered vector `Λ₀ W₀^\circ`. -/
def targetWZero {n m : ℕ} (D : CascadeData n m) (V : Fin (n + 1) → Fin m → ℂ)
    (a : Fin (n + 1) → Fin m → ℂ) : Fin m → ℂ :=
  D.edgeDiag V 0 *ᵥ D.wZeroRev V a n le_rfl

/-- Accumulated holomorphic phase `H_asn(V, a)` vanishing at `V = 0` (lines 4293–4310). -/
def phaseRev {n m : ℕ} (D : CascadeData n m) (V : Fin (n + 1) → Fin m → ℂ)
    (a : Fin (n + 1) → Fin m → ℂ) : (k : ℕ) → k ≤ n → ℂ
  | 0, _ => 0
  | k + 1, hk =>
    let Λ := D.edgeDiag V ⟨n - k, by omega⟩
    let Win := Λ *ᵥ D.wRev V a k (by omega)
    let Ξin := Λ * D.xiRev V k (by omega) * Λᵀ
    let N := D.nodes ⟨n - (k + 1), by omega⟩
    let h := N.U⁻¹ *ᵥ (a ⟨n - (k + 1), by omega⟩ - N.μ)
    D.phaseRev V a k (by omega) +
      (nodeStepHolomorphic N.C h Win Ξin - nodeStepHolomorphic N.C h 0 0)

/-- Total holomorphic phase function `H_asn(V, a)` for assignment `a`. -/
def phaseAsn {n m : ℕ} (D : CascadeData n m) (V : Fin (n + 1) → Fin m → ℂ)
    (a : Fin (n + 1) → Fin m → ℂ) : ℂ :=
  D.phaseRev V a n le_rfl

lemma phaseRev_zero {n m : ℕ} (D : CascadeData n m) (a : Fin (n + 1) → Fin m → ℂ) :
    ∀ (k : ℕ) (hk : k ≤ n), D.phaseRev 0 a k hk = 0
  | 0, _ => rfl
  | k + 1, hk => by
    simp [phaseRev, D.phaseRev_zero a k (by omega)]

lemma phaseAsn_zero {n m : ℕ} (D : CascadeData n m) (a : Fin (n + 1) → Fin m → ℂ) :
    D.phaseAsn 0 a = 0 :=
  D.phaseRev_zero a n le_rfl

/-- On the closed polydisk, every `Ξ_j(V)` is symmetric with operator norm `< 1`
(lines 4282–4284). -/
lemma xiRev_symm_and_opNorm_lt_one {n m : ℕ} (D : CascadeData n m)
    {V : Fin (n + 1) → Fin m → ℂ} (hV : D.inClosedPolydisk V) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (D.xiRev V k hk)ᵀ = D.xiRev V k hk ∧ ‖D.xiRev V k hk‖ < 1
  | 0, _ => ⟨Matrix.transpose_zero, by simp [xiRev]⟩
  | k + 1, hk => by
    obtain ⟨hsym, hnorm⟩ := D.xiRev_symm_and_opNorm_lt_one hV k (by omega)
    let Λ := D.edgeDiag V ⟨n - k, by omega⟩
    let N := D.nodes ⟨n - (k + 1), by omega⟩
    have hΛ : ‖Λ‖ ≤ 1 := D.edgeDiag_opNorm_le_one hV ⟨n - k, by omega⟩
    have hΞin_sym : (Λ * D.xiRev V k (by omega) * Λᵀ)ᵀ = Λ * D.xiRev V k (by omega) * Λᵀ :=
      symm_mul_transpose hsym Λ
    have hΞin_norm : ‖Λ * D.xiRev V k (by omega) * Λᵀ‖ < 1 :=
      opNorm_mul_transpose_lt_one hΛ hnorm
    exact ⟨squeezeXi_symm N.C_symm hΞin_sym N.C_opNorm_lt_one hΞin_norm N.T_conjTranspose_mul_self,
      squeezeXi_opNorm_lt_one N.C_symm N.C_opNorm_lt_one hΞin_norm N.T_conjTranspose_mul_self⟩

lemma targetXi_symm_and_opNorm_lt_one {n m : ℕ} (D : CascadeData n m)
    {V : Fin (n + 1) → Fin m → ℂ} (hV : D.inClosedPolydisk V) :
    (D.targetXi V)ᵀ = D.targetXi V ∧ ‖D.targetXi V‖ < 1 := by
  obtain ⟨hsym, hnorm⟩ := D.xiRev_symm_and_opNorm_lt_one hV n le_rfl
  exact ⟨symm_mul_transpose hsym _, opNorm_mul_transpose_lt_one (D.edgeDiag_opNorm_le_one hV 0) hnorm⟩

lemma targetXi_zero {n m : ℕ} (D : CascadeData n m) : D.targetXi 0 = 0 := by
  simp [targetXi]

/-- Exact polytorus telescoping identity for `Q_{Ξ_j}(W_j)` at step `k` (lines 4291–4312). -/
lemma quadForm_rev_polytorus {n m : ℕ} (D : CascadeData n m)
    {V : Fin (n + 1) → Fin m → ℂ} (hV : D.onPolytorus V)
    (a : Fin (n + 1) → Fin m → ℂ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      quadForm (D.xiRev V k hk) (D.wRev V a k hk) =
        (∑ i : Fin m, D.pTail i * ‖a ⟨n, Nat.lt_succ_self n⟩ i‖ ^ 2) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => n - k ≤ j.val),
            (D.nodes j).energy (a ⟨j.val, by omega⟩ - (D.nodes j).μ)) +
          (D.phaseRev V a k hk).re
  | 0, _ => by
    have hfilt : Finset.univ.filter (fun j : Fin n => n - 0 ≤ j.val) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero,
        Finset.notMem_empty, iff_false, not_le]; exact j.isLt
    rw [hfilt, Finset.sum_empty, add_zero]
    simp only [xiRev, wRev, wRevWithCenters, phaseRev, quadForm_zero_matrix, Complex.zero_re,
      add_zero, vecNormSq, tailL, Matrix.mulVec_diagonal, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (D.hpTail _).le]
  | k + 1, hk => by
    have ih := D.quadForm_rev_polytorus hV a k (by omega)
    obtain ⟨hsym, hnorm⟩ := D.xiRev_symm_and_opNorm_lt_one hV.inClosedPolydisk k (by omega)
    let Λ := D.edgeDiag V ⟨n - k, by omega⟩
    have hΛu : Λᴴ * Λ = 1 := D.edgeDiag_unitary hV ⟨n - k, by omega⟩
    have hΛn : ‖Λ‖ ≤ 1 := D.edgeDiag_opNorm_le_one hV.inClosedPolydisk ⟨n - k, by omega⟩
    let Win := Λ *ᵥ D.wRev V a k (by omega)
    let Ξin := Λ * D.xiRev V k (by omega) * Λᵀ
    have hΞin_sym : Ξinᵀ = Ξin := symm_mul_transpose hsym Λ
    have hΞin_norm : ‖Ξin‖ < 1 := opNorm_mul_transpose_lt_one hΛn hnorm
    let j0 : Fin n := ⟨n - (k + 1), by omega⟩
    let N := D.nodes j0
    let z0 := a ⟨n - (k + 1), by omega⟩ - N.μ
    let h := N.U⁻¹ *ᵥ z0
    have hrot : quadForm Ξin Win = quadForm (D.xiRev V k (by omega)) (D.wRev V a k (by omega)) :=
      quadForm_unitary_rot hΛu hnorm _
    have hstep :
        quadForm (squeezeXi N.T Ξin N.C) (squeezeW N.T Ξin N.C (Win + h + Ξin *ᵥ star h)) -
          quadForm Ξin Win = (nodeStepHolomorphic N.C h Win Ξin).re :=
      nodeStep_quadForm_change N.C_symm hΞin_sym N.C_opNorm_lt_one hΞin_norm
        N.T_conjTranspose_mul_self h Win
    have hnode0 : (nodeStepHolomorphic N.C h 0 0).re = N.energy z0 := by
      have heq := (eq_A4_node N.hG N.hKsym N.hSchur N.hU N.hL z0).2
      have h0 : (nodeStepHolomorphic N.C h 0 0).re = vecNormSq h - (h ⬝ᵥ (N.C *ᵥ h)).re := by
        simp [nodeStepHolomorphic, squeezeJ, vecNormSq_eq_re_dotProduct]
      exact h0.trans heq
    -- Split the filtered sum at j0
    have hj0_notmem : j0 ∉ Finset.univ.filter (fun j : Fin n => n - k ≤ j.val) := by
      simp [j0]; omega
    have hfilt_eq :
        Finset.univ.filter (fun j : Fin n => n - (k + 1) ≤ j.val) =
          insert j0 (Finset.univ.filter (fun j : Fin n => n - k ≤ j.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j0]
      omega
    have hsum_split :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => n - (k + 1) ≤ j.val),
          (D.nodes j).energy (a ⟨j.val, by omega⟩ - (D.nodes j).μ) =
        N.energy z0 +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => n - k ≤ j.val),
            (D.nodes j).energy (a ⟨j.val, by omega⟩ - (D.nodes j).μ) := by
      rw [hfilt_eq, Finset.sum_insert hj0_notmem]
    change quadForm (squeezeXi N.T Ξin N.C) (squeezeW N.T Ξin N.C (Win + h + Ξin *ᵥ star h)) = _
    rw [hsum_split]
    have hphase_re :
        (D.phaseRev V a (k + 1) hk).re =
          (D.phaseRev V a k (by omega)).re +
            ((nodeStepHolomorphic N.C h Win Ξin).re - (nodeStepHolomorphic N.C h 0 0).re) := by
      simp only [phaseRev, Complex.add_re, Complex.sub_re, Win, Ξin, Λ, N, j0, h, z0]
    rw [hphase_re, hnode0]
    linarith [ih, hrot, hstep]

/-- Exact polytorus identity for `Q_{Ξ_tar}(W_tar)` (lines 4291–4312):
`Q_{Ξ_tar(V)}(W_tar(V, a)) = ∑_i p_{ni} |a_{ni}|^2 + ∑_{j < n} energy_j(a_j - μ_j) + Re(H_asn(V, a))`
with `H_asn(0, a) = 0`. -/
theorem quadForm_target_polytorus {n m : ℕ} (D : CascadeData n m)
    {V : Fin (n + 1) → Fin m → ℂ} (hV : D.onPolytorus V)
    (a : Fin (n + 1) → Fin m → ℂ) :
    quadForm (D.targetXi V) (D.targetW V a) =
      (∑ i : Fin m, D.pTail i * ‖a ⟨n, Nat.lt_succ_self n⟩ i‖ ^ 2) +
        (∑ j : Fin n, (D.nodes j).energy (a ⟨j.val, by omega⟩ - (D.nodes j).μ)) +
        (D.phaseAsn V a).re := by
  obtain ⟨_, hnorm⟩ := D.xiRev_symm_and_opNorm_lt_one hV.inClosedPolydisk n le_rfl
  have hrot := quadForm_unitary_rot (D.edgeDiag_unitary hV 0) hnorm (D.wRev V a n le_rfl)
  have hrev := D.quadForm_rev_polytorus hV a n le_rfl
  have hfilt : Finset.univ.filter (fun j : Fin n => n - n ≤ j.val) = Finset.univ := by
    ext j; simp
  rw [hfilt] at hrev
  exact hrot.trans hrev

/-- Real-linearity of `wRevWithCenters` in `(a, μ)`: subtracting two pairs `(a₁, μ₁)` and `(a₂, μ₂)`
gives `wRevWithCenters` at `(a₁ - a₂, μ₁ - μ₂)`. -/
lemma wRevWithCenters_sub {n m : ℕ} (D : CascadeData n m) (V : Fin (n + 1) → Fin m → ℂ)
    (a₁ a₂ : Fin (n + 1) → Fin m → ℂ) (μ₁ μ₂ : Fin n → Fin m → ℂ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      D.wRevWithCenters V a₁ μ₁ k hk - D.wRevWithCenters V a₂ μ₂ k hk =
        D.wRevWithCenters V (a₁ - a₂) (μ₁ - μ₂) k hk
  | 0, _ => by
    simp only [wRevWithCenters, Pi.sub_apply, Matrix.mulVec_sub]
  | k + 1, hk => by
    have ih := D.wRevWithCenters_sub V a₁ a₂ μ₁ μ₂ k (by omega)
    simp only [wRevWithCenters, squeezeW, Pi.sub_apply]
    rw [← Matrix.mulVec_sub]
    congr 1
    have hWin :
        D.edgeDiag V ⟨n - k, by omega⟩ *ᵥ D.wRevWithCenters V a₁ μ₁ k (by omega) -
          D.edgeDiag V ⟨n - k, by omega⟩ *ᵥ D.wRevWithCenters V a₂ μ₂ k (by omega) =
        D.edgeDiag V ⟨n - k, by omega⟩ *ᵥ D.wRevWithCenters V (a₁ - a₂) (μ₁ - μ₂) k (by omega) := by
      rw [← Matrix.mulVec_sub, ih]
    set j0 : Fin n := ⟨n - (k + 1), by omega⟩
    set j0' : Fin (n + 1) := ⟨n - (k + 1), by omega⟩
    have hh :
        (D.nodes j0).U⁻¹ *ᵥ (a₁ j0' - μ₁ j0) - (D.nodes j0).U⁻¹ *ᵥ (a₂ j0' - μ₂ j0) =
          (D.nodes j0).U⁻¹ *ᵥ ((a₁ j0' - a₂ j0') - (μ₁ j0 - μ₂ j0)) := by
      rw [← Matrix.mulVec_sub]; congr 1; abel
    have hstar :
        (D.edgeDiag V ⟨n - k, by omega⟩ * D.xiRev V k (by omega) *
            (D.edgeDiag V ⟨n - k, by omega⟩)ᵀ) *ᵥ
            star ((D.nodes j0).U⁻¹ *ᵥ (a₁ j0' - μ₁ j0)) -
          (D.edgeDiag V ⟨n - k, by omega⟩ * D.xiRev V k (by omega) *
            (D.edgeDiag V ⟨n - k, by omega⟩)ᵀ) *ᵥ
            star ((D.nodes j0).U⁻¹ *ᵥ (a₂ j0' - μ₂ j0)) =
        (D.edgeDiag V ⟨n - k, by omega⟩ * D.xiRev V k (by omega) *
            (D.edgeDiag V ⟨n - k, by omega⟩)ᵀ) *ᵥ
            star ((D.nodes j0).U⁻¹ *ᵥ ((a₁ j0' - a₂ j0') - (μ₁ j0 - μ₂ j0))) := by
      rw [← Matrix.mulVec_sub, ← star_sub, hh]
    calc _ = (D.edgeDiag V ⟨n - k, by omega⟩ *ᵥ D.wRevWithCenters V a₁ μ₁ k (by omega) -
                D.edgeDiag V ⟨n - k, by omega⟩ *ᵥ D.wRevWithCenters V a₂ μ₂ k (by omega)) +
              ((D.nodes j0).U⁻¹ *ᵥ (a₁ j0' - μ₁ j0) - (D.nodes j0).U⁻¹ *ᵥ (a₂ j0' - μ₂ j0)) +
              ((D.edgeDiag V ⟨n - k, by omega⟩ * D.xiRev V k (by omega) *
                  (D.edgeDiag V ⟨n - k, by omega⟩)ᵀ) *ᵥ
                  star ((D.nodes j0).U⁻¹ *ᵥ (a₁ j0' - μ₁ j0)) -
                (D.edgeDiag V ⟨n - k, by omega⟩ * D.xiRev V k (by omega) *
                  (D.edgeDiag V ⟨n - k, by omega⟩)ᵀ) *ᵥ
                  star ((D.nodes j0).U⁻¹ *ᵥ (a₂ j0' - μ₂ j0))) := by abel
      _ = _ := by rw [hWin, hh, hstar]

/-- The center offset `W_tar - Λ₀ W₀^\circ` depends ONLY on `D` and `V` (independent of
the assignment `a`) and vanishes at `V = 0` (lines 4451–4456). -/
lemma targetW_sub_zero_independent {n m : ℕ} (D : CascadeData n m)
    (V : Fin (n + 1) → Fin m → ℂ) (a : Fin (n + 1) → Fin m → ℂ) :
    D.targetW V a - D.targetWZero V a =
      D.edgeDiag V 0 *ᵥ D.wRevWithCenters V 0 (fun j => (D.nodes j).μ) n le_rfl := by
  unfold targetW targetWZero wRev wZeroRev
  rw [← Matrix.mulVec_sub, D.wRevWithCenters_sub V a a (fun j => (D.nodes j).μ) 0 n le_rfl,
    sub_self, sub_zero]

lemma targetW_sub_zero_at_zero {n m : ℕ} (D : CascadeData n m)
    (a : Fin (n + 1) → Fin m → ℂ) :
    D.targetW 0 a - D.targetWZero 0 a = 0 := by
  rw [D.targetW_sub_zero_independent 0 a, D.edgeDiag_zero 0, Matrix.zero_mulVec]

/-! ### Transfer Recursion (`eq:A4-transfer`), Triangular Frequency Structure, and Perturbed Sensor -/

/-- Exact transfer recursion identity (`eq:A4-transfer`, lines 4357–4375):
putting `s_j = L_j⁻¹ W_j^\circ`, for any node with `T = L U`, `u = Λ L_next s_next`,
`h = U⁻¹ a`, `J = 1 + Ξ C` with `‖Ξ‖ < 1` and `‖C‖ < 1`:
`L⁻¹ T J⁻¹ (u + h + Ξ h̄) = a + U u + U Ξ (1 + C Ξ)⁻¹ (h̄ - C (u + h))`. -/
theorem eq_A4_transfer {m : ℕ} {U L C Ξ : Matrix (Fin m) (Fin m) ℂ}
    (hU : IsUnit U) (hL : IsUnit L) (hC : ‖C‖ < 1) (hΞ : ‖Ξ‖ < 1)
    (a u : Fin m → ℂ) :
    let T := L * U
    let h := U⁻¹ *ᵥ a
    let J := squeezeJ Ξ C
    (L⁻¹ * (T * J⁻¹)) *ᵥ (u + h + Ξ *ᵥ star h) =
      a + U *ᵥ u + (U * Ξ * (1 + C * Ξ)⁻¹) *ᵥ (star h - C *ᵥ (u + h)) := by
  intro T h J
  have hUdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hLdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hJ : IsUnit J := squeezeJ_isUnit hΞ hC
  have hJdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ
  have hCXi : IsUnit (1 + C * Ξ) := isUnit_one_add_C_mul_Xi hΞ hC
  have hLT : L⁻¹ * (T * J⁻¹) = U * J⁻¹ := by
    simp only [T, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul L hLdet, Matrix.one_mul]
  have hpush : J⁻¹ * Ξ = Ξ * (1 + C * Ξ)⁻¹ := inv_one_add_mul_push hJ hCXi
  have hJinv : J⁻¹ = 1 - Ξ * (1 + C * Ξ)⁻¹ * C := by
    calc J⁻¹ = J⁻¹ * (J - Ξ * C) := by
          have : J - Ξ * C = 1 := by simp [J, squeezeJ]
          rw [this, Matrix.mul_one]
      _ = J⁻¹ * J - J⁻¹ * Ξ * C := by simp [mul_sub, Matrix.mul_assoc]
      _ = 1 - Ξ * (1 + C * Ξ)⁻¹ * C := by rw [Matrix.nonsing_inv_mul J hJdet, hpush]
  rw [hLT]
  have hinner : J⁻¹ *ᵥ (u + h + Ξ *ᵥ star h) =
      h + u + (Ξ * (1 + C * Ξ)⁻¹) *ᵥ (star h - C *ᵥ (u + h)) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hpush]
    conv_lhs => rw [hJinv]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    abel
  rw [← Matrix.mulVec_mulVec, hinner, Matrix.mulVec_add, Matrix.mulVec_add]
  have hUh : U *ᵥ h = a := by
    simp only [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hUdet, Matrix.one_mulVec]
  rw [hUh, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Linear transfer matrix triangularity and exact diagonal coefficient `1` (lines 4382–4388):
if `U` is upper triangular in `l`, `L` is lower triangular in `l`, `l` is injective, and
`e^{ρ_i} = U_{ii} L_{ii}` (`eq:A4-radii`), then the `(k, i)` entry of
`U * diag(e^{-ρ_r} V_r) * L` is `∑_r c_{k,i,r} V_r` where:
1. `c_{k,i,r} ≠ 0 → max (l k) (l i) ≤ l r`;
2. on the diagonal (`k = i`), `c_{i,i,i} = 1` and all other nonzero terms have `l i < l r`. -/
lemma linear_transfer_triangular_structure {m : ℕ} (l ρ : Fin m → ℝ)
    (hl : Function.Injective l)
    (U L : Matrix (Fin m) (Fin m) ℂ)
    (hU_tri : ∀ k r, U k r ≠ 0 → l k ≤ l r)
    (hL_tri : ∀ r i, L r i ≠ 0 → l i ≤ l r)
    (hradii : ∀ i, ((Real.exp (ρ i) : ℝ) : ℂ) = U i i * L i i)
    (V : Fin m → ℂ) :
    (∀ k i, (U * Matrix.diagonal (fun r => ((Real.exp (-ρ r) : ℝ) : ℂ) * V r) * L) k i =
      ∑ r : Fin m, (U k r * ((Real.exp (-ρ r) : ℝ) : ℂ) * L r i) * V r) ∧
    (∀ k i r, U k r * ((Real.exp (-ρ r) : ℝ) : ℂ) * L r i ≠ 0 → max (l k) (l i) ≤ l r) ∧
    (∀ i, U i i * ((Real.exp (-ρ i) : ℝ) : ℂ) * L i i = 1) ∧
    (∀ i r, r ≠ i → U i r * ((Real.exp (-ρ r) : ℝ) : ℂ) * L r i ≠ 0 → l i < l r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_diagonal]
    ring
  · intro k i r hne
    have hU0 : U k r ≠ 0 := by
      intro h; exact hne (by simp [h])
    have hL0 : L r i ≠ 0 := by
      intro h; exact hne (by simp [h])
    exact max_le (hU_tri k r hU0) (hL_tri r i hL0)
  · intro i
    have hprod : U i i * ((Real.exp (-ρ i) : ℝ) : ℂ) * L i i =
        (U i i * L i i) * ((Real.exp (-ρ i) : ℝ) : ℂ) := by ring
    rw [hprod, ← hradii i, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one]
  · intro i r hne hcoeff
    have hU0 : U i r ≠ 0 := by intro h; exact hcoeff (by simp [h])
    have hle : l i ≤ l r := hU_tri i r hU0
    have hlne : l i ≠ l r := fun h => hne (hl h).symm
    exact lt_of_le_of_ne hle hlne

/-- Perturbed sensor recursion (lines 4403–4409) going backward from `k = 0` (`j = n`)
to `k = n` (`j = 0`). -/
def perturbedSensorRev {n m : ℕ} (V a : Fin (n + 1) → Fin m → ℂ) (Dval : ℂ)
    (A P Q : Fin n → Matrix (Fin m) (Fin m) ℂ) : (k : ℕ) → k ≤ n → Fin m → ℂ
  | 0, _ => a ⟨n, Nat.lt_succ_self n⟩
  | k + 1, hk =>
    let j0 : Fin n := ⟨n - (k + 1), by omega⟩
    let jNext : Fin (n + 1) := ⟨n - k, by omega⟩
    let zPrev := perturbedSensorRev V a Dval A P Q k (by omega)
    let aLoc := a ⟨n - (k + 1), by omega⟩
    aLoc + Matrix.diagonal (V jNext) *ᵥ zPrev +
      (1 - Dval) • (A j0 *ᵥ zPrev + P j0 *ᵥ aLoc + Q j0 *ᵥ star aLoc)

/-- Unperturbed sensor recursion `z_n = a_n`, `z_{j-1} = a_{j-1} + V_j^\circ z_j`. -/
def origSensorRev {n m : ℕ} (V a : Fin (n + 1) → Fin m → ℂ) : (k : ℕ) → k ≤ n → Fin m → ℂ
  | 0, _ => a ⟨n, Nat.lt_succ_self n⟩
  | k + 1, hk =>
    let jNext : Fin (n + 1) := ⟨n - k, by omega⟩
    a ⟨n - (k + 1), by omega⟩ + Matrix.diagonal (V jNext) *ᵥ origSensorRev V a k (by omega)

/-- At `D = 1`, the perturbed sensor recursion recovers the original sensor identically
(line 4414). -/
lemma perturbedSensorRev_at_one {n m : ℕ} (V a : Fin (n + 1) → Fin m → ℂ)
    (A P Q : Fin n → Matrix (Fin m) (Fin m) ℂ) :
    ∀ (k : ℕ) (hk : k ≤ n), perturbedSensorRev V a 1 A P Q k hk = origSensorRev V a k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp [perturbedSensorRev, origSensorRev, perturbedSensorRev_at_one V a A P Q k (by omega)]

/-- Uniform error propagation for the finite perturbed recursion (lines 4415–4420):
if the exact vectors `s` satisfy the same recursion at `D = 0` with matrices `Aex, Pex, Qex`,
and `A, P, Q` approximate `Aex, Pex, Qex` within `δ ≥ 0` while `‖Dval‖ ≤ 1` and all
exact matrices, `V`, `s`, `a` are bounded by `M ≥ 1`, then the Euclidean error
`‖z̃_k - s_k‖₂` grows at most linearly in `δ + ‖Dval‖`. -/
lemma perturbedSensorRev_error_bound {n m : ℕ} (V a : Fin (n + 1) → Fin m → ℂ) (Dval : ℂ)
    (A P Q Aex Pex Qex : Fin n → Matrix (Fin m) (Fin m) ℂ)
    (s : (k : ℕ) → k ≤ n → Fin m → ℂ)
    (hs0 : s 0 (Nat.zero_le n) = a ⟨n, Nat.lt_succ_self n⟩)
    (hstep : ∀ (k : ℕ) (hk : k + 1 ≤ n),
      let j0 : Fin n := ⟨n - (k + 1), by omega⟩
      let jNext : Fin (n + 1) := ⟨n - k, by omega⟩
      let aLoc := a ⟨n - (k + 1), by omega⟩
      s (k + 1) hk = aLoc + Matrix.diagonal (V jNext) *ᵥ s k (by omega) +
        (Aex j0 *ᵥ s k (by omega) + Pex j0 *ᵥ aLoc + Qex j0 *ᵥ star aLoc))
    {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 1 ≤ M) (hD : ‖Dval‖ ≤ 1)
    (hV : ∀ j, ‖Matrix.diagonal (V j)‖ ≤ M)
    (hAex : ∀ j, ‖Aex j‖ ≤ M) (hPex : ∀ j, ‖Pex j‖ ≤ M) (hQex : ∀ j, ‖Qex j‖ ≤ M)
    (hA : ∀ j, ‖A j - Aex j‖ ≤ δ) (hP : ∀ j, ‖P j - Pex j‖ ≤ δ) (hQ : ∀ j, ‖Q j - Qex j‖ ≤ δ)
    (ha : ∀ j, ‖WithLp.toLp 2 (a j)‖ ≤ M)
    (hs : ∀ (k : ℕ) (hk : k ≤ n), ‖WithLp.toLp 2 (s k hk)‖ ≤ M) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ‖WithLp.toLp 2 (perturbedSensorRev V a Dval A P Q k hk - s k hk)‖ ≤
        ((3 * M + 2 * δ + 1) ^ k) * (3 * M * (M + 1) * (δ + ‖Dval‖)) := by
  have hD1 : ‖1 - Dval‖ ≤ 2 := by
    calc ‖1 - Dval‖ ≤ ‖(1 : ℂ)‖ + ‖Dval‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by simpa using hD
      _ = 2 := by norm_num
  have hmul : ∀ (B : Matrix (Fin m) (Fin m) ℂ) (x : Fin m → ℂ),
      ‖WithLp.toLp 2 (B *ᵥ x)‖ ≤ ‖B‖ * ‖WithLp.toLp 2 x‖ := fun B x => B.l2_opNorm_mulVec (WithLp.toLp 2 x)
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : perturbedSensorRev V a Dval A P Q 0 hk - s 0 hk = 0 := by
      simp [perturbedSensorRev, hs0]
    rw [h0]
    have hnorm0 : ‖WithLp.toLp 2 (0 : Fin m → ℂ)‖ = 0 := by simp
    rw [hnorm0]
    positivity
  | succ k ih =>
    intro hk
    let j0 : Fin n := ⟨n - (k + 1), by omega⟩
    let jNext : Fin (n + 1) := ⟨n - k, by omega⟩
    let aLoc := a ⟨n - (k + 1), by omega⟩
    let zPrev := perturbedSensorRev V a Dval A P Q k (by omega)
    let sPrev := s k (by omega)
    have hrec := hstep k hk
    dsimp only at hrec
    have hdiff :
        perturbedSensorRev V a Dval A P Q (k + 1) hk - s (k + 1) hk =
          Matrix.diagonal (V jNext) *ᵥ (zPrev - sPrev) +
          (1 - Dval) • (A j0 *ᵥ (zPrev - sPrev)) +
          (1 - Dval) • ((A j0 - Aex j0) *ᵥ sPrev + (P j0 - Pex j0) *ᵥ aLoc +
            (Q j0 - Qex j0) *ᵥ star aLoc) -
          Dval • (Aex j0 *ᵥ sPrev + Pex j0 *ᵥ aLoc + Qex j0 *ᵥ star aLoc) := by
      simp only [perturbedSensorRev, hrec, j0, jNext, aLoc, zPrev, sPrev, Matrix.mulVec_sub,
        Matrix.sub_mulVec, smul_add, smul_sub, sub_smul, one_smul]
      abel
    have hA_norm : ‖A j0‖ ≤ M + δ := by
      calc ‖A j0‖ = ‖(A j0 - Aex j0) + Aex j0‖ := by abel_nf
        _ ≤ ‖A j0 - Aex j0‖ + ‖Aex j0‖ := norm_add_le _ _
        _ ≤ δ + M := add_le_add (hA j0) (hAex j0)
        _ = M + δ := add_comm _ _
    have hstar_a : ‖WithLp.toLp 2 (star aLoc)‖ = ‖WithLp.toLp 2 aLoc‖ := by
      have hsq : ‖WithLp.toLp 2 (star aLoc)‖ ^ 2 = ‖WithLp.toLp 2 aLoc‖ ^ 2 := by
        rw [← vecNormSq_eq_norm_sq_toLp, ← vecNormSq_eq_norm_sq_toLp, vecNormSq_star]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hterm1 : ‖WithLp.toLp 2 (Matrix.diagonal (V jNext) *ᵥ (zPrev - sPrev))‖ ≤
        M * ‖WithLp.toLp 2 (zPrev - sPrev)‖ :=
      (hmul _ _).trans (mul_le_mul_of_nonneg_right (hV jNext) (norm_nonneg _))
    have hterm2 : ‖WithLp.toLp 2 ((1 - Dval) • (A j0 *ᵥ (zPrev - sPrev)))‖ ≤
        2 * (M + δ) * ‖WithLp.toLp 2 (zPrev - sPrev)‖ := by
      change ‖(1 - Dval) • WithLp.toLp 2 (A j0 *ᵥ (zPrev - sPrev))‖ ≤ _
      rw [norm_smul]
      calc ‖1 - Dval‖ * ‖WithLp.toLp 2 (A j0 *ᵥ (zPrev - sPrev))‖
          ≤ 2 * ((M + δ) * ‖WithLp.toLp 2 (zPrev - sPrev)‖) := by
            refine mul_le_mul hD1 ?_ (norm_nonneg _) (by positivity)
            exact (hmul _ _).trans (mul_le_mul_of_nonneg_right hA_norm (norm_nonneg _))
        _ = 2 * (M + δ) * ‖WithLp.toLp 2 (zPrev - sPrev)‖ := by ring
    have hterm3 :
        ‖WithLp.toLp 2 ((1 - Dval) • ((A j0 - Aex j0) *ᵥ sPrev + (P j0 - Pex j0) *ᵥ aLoc +
            (Q j0 - Qex j0) *ᵥ star aLoc))‖ ≤ 6 * M * δ := by
      change ‖(1 - Dval) • (WithLp.toLp 2 ((A j0 - Aex j0) *ᵥ sPrev) +
          WithLp.toLp 2 ((P j0 - Pex j0) *ᵥ aLoc) +
          WithLp.toLp 2 ((Q j0 - Qex j0) *ᵥ star aLoc))‖ ≤ _
      rw [norm_smul]
      have hsum :
          ‖WithLp.toLp 2 ((A j0 - Aex j0) *ᵥ sPrev) +
            WithLp.toLp 2 ((P j0 - Pex j0) *ᵥ aLoc) +
            WithLp.toLp 2 ((Q j0 - Qex j0) *ᵥ star aLoc)‖ ≤ 3 * M * δ := by
        have h1 : ‖WithLp.toLp 2 ((A j0 - Aex j0) *ᵥ sPrev)‖ ≤ δ * M :=
          (hmul _ _).trans (mul_le_mul (hA j0) (hs k (by omega)) (norm_nonneg _) hδ)
        have h2 : ‖WithLp.toLp 2 ((P j0 - Pex j0) *ᵥ aLoc)‖ ≤ δ * M :=
          (hmul _ _).trans (mul_le_mul (hP j0) (ha _) (norm_nonneg _) hδ)
        have h3 : ‖WithLp.toLp 2 ((Q j0 - Qex j0) *ᵥ star aLoc)‖ ≤ δ * M :=
          (hmul _ _).trans (mul_le_mul (hQ j0) (hstar_a.le.trans (ha _)) (norm_nonneg _) hδ)
        have htri1 := norm_add_le
          (WithLp.toLp 2 ((A j0 - Aex j0) *ᵥ sPrev) + WithLp.toLp 2 ((P j0 - Pex j0) *ᵥ aLoc))
          (WithLp.toLp 2 ((Q j0 - Qex j0) *ᵥ star aLoc))
        have htri2 := norm_add_le
          (WithLp.toLp 2 ((A j0 - Aex j0) *ᵥ sPrev))
          (WithLp.toLp 2 ((P j0 - Pex j0) *ᵥ aLoc))
        linarith
      calc ‖1 - Dval‖ * _ ≤ 2 * (3 * M * δ) := mul_le_mul hD1 hsum (norm_nonneg _) (by positivity)
        _ = 6 * M * δ := by ring
    have hterm4 :
        ‖WithLp.toLp 2 (Dval • (Aex j0 *ᵥ sPrev + Pex j0 *ᵥ aLoc + Qex j0 *ᵥ star aLoc))‖ ≤
          3 * M * M * ‖Dval‖ := by
      change ‖Dval • (WithLp.toLp 2 (Aex j0 *ᵥ sPrev) +
          WithLp.toLp 2 (Pex j0 *ᵥ aLoc) +
          WithLp.toLp 2 (Qex j0 *ᵥ star aLoc))‖ ≤ _
      rw [norm_smul]
      have hsum :
          ‖WithLp.toLp 2 (Aex j0 *ᵥ sPrev) + WithLp.toLp 2 (Pex j0 *ᵥ aLoc) +
            WithLp.toLp 2 (Qex j0 *ᵥ star aLoc)‖ ≤ 3 * M * M := by
        have h1 : ‖WithLp.toLp 2 (Aex j0 *ᵥ sPrev)‖ ≤ M * M :=
          (hmul _ _).trans (mul_le_mul (hAex j0) (hs k (by omega)) (norm_nonneg _) (by positivity))
        have h2 : ‖WithLp.toLp 2 (Pex j0 *ᵥ aLoc)‖ ≤ M * M :=
          (hmul _ _).trans (mul_le_mul (hPex j0) (ha _) (norm_nonneg _) (by positivity))
        have h3 : ‖WithLp.toLp 2 (Qex j0 *ᵥ star aLoc)‖ ≤ M * M :=
          (hmul _ _).trans (mul_le_mul (hQex j0) (hstar_a.le.trans (ha _)) (norm_nonneg _) (by positivity))
        have htri1 := norm_add_le
          (WithLp.toLp 2 (Aex j0 *ᵥ sPrev) + WithLp.toLp 2 (Pex j0 *ᵥ aLoc))
          (WithLp.toLp 2 (Qex j0 *ᵥ star aLoc))
        have htri2 := norm_add_le
          (WithLp.toLp 2 (Aex j0 *ᵥ sPrev))
          (WithLp.toLp 2 (Pex j0 *ᵥ aLoc))
        linarith
      calc ‖Dval‖ * _ ≤ ‖Dval‖ * (3 * M * M) :=
            mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
        _ = 3 * M * M * ‖Dval‖ := by ring
    have hstep_norm :
        ‖WithLp.toLp 2 (perturbedSensorRev V a Dval A P Q (k + 1) hk - s (k + 1) hk)‖ ≤
          (3 * M + 2 * δ) * ‖WithLp.toLp 2 (zPrev - sPrev)‖ + 6 * M * δ + 3 * M * M * ‖Dval‖ := by
      rw [hdiff]
      change ‖WithLp.toLp 2 (Matrix.diagonal (V jNext) *ᵥ (zPrev - sPrev)) +
            WithLp.toLp 2 ((1 - Dval) • (A j0 *ᵥ (zPrev - sPrev))) +
            WithLp.toLp 2 ((1 - Dval) • ((A j0 - Aex j0) *ᵥ sPrev +
              (P j0 - Pex j0) *ᵥ aLoc + (Q j0 - Qex j0) *ᵥ star aLoc)) -
            WithLp.toLp 2 (Dval • (Aex j0 *ᵥ sPrev + Pex j0 *ᵥ aLoc + Qex j0 *ᵥ star aLoc))‖ ≤ _
      have htri :
          ‖WithLp.toLp 2 (Matrix.diagonal (V jNext) *ᵥ (zPrev - sPrev)) +
            WithLp.toLp 2 ((1 - Dval) • (A j0 *ᵥ (zPrev - sPrev))) +
            WithLp.toLp 2 ((1 - Dval) • ((A j0 - Aex j0) *ᵥ sPrev +
              (P j0 - Pex j0) *ᵥ aLoc + (Q j0 - Qex j0) *ᵥ star aLoc)) -
            WithLp.toLp 2 (Dval • (Aex j0 *ᵥ sPrev + Pex j0 *ᵥ aLoc + Qex j0 *ᵥ star aLoc))‖ ≤
          ‖WithLp.toLp 2 (Matrix.diagonal (V jNext) *ᵥ (zPrev - sPrev))‖ +
            ‖WithLp.toLp 2 ((1 - Dval) • (A j0 *ᵥ (zPrev - sPrev)))‖ +
            ‖WithLp.toLp 2 ((1 - Dval) • ((A j0 - Aex j0) *ᵥ sPrev +
              (P j0 - Pex j0) *ᵥ aLoc + (Q j0 - Qex j0) *ᵥ star aLoc))‖ +
            ‖WithLp.toLp 2 (Dval • (Aex j0 *ᵥ sPrev + Pex j0 *ᵥ aLoc + Qex j0 *ᵥ star aLoc))‖ := by
        have h1 := norm_sub_le
          (WithLp.toLp 2 (Matrix.diagonal (V jNext) *ᵥ (zPrev - sPrev)) +
            WithLp.toLp 2 ((1 - Dval) • (A j0 *ᵥ (zPrev - sPrev))) +
            WithLp.toLp 2 ((1 - Dval) • ((A j0 - Aex j0) *ᵥ sPrev +
              (P j0 - Pex j0) *ᵥ aLoc + (Q j0 - Qex j0) *ᵥ star aLoc)))
          (WithLp.toLp 2 (Dval • (Aex j0 *ᵥ sPrev + Pex j0 *ᵥ aLoc + Qex j0 *ᵥ star aLoc)))
        have h2 := norm_add_le
          (WithLp.toLp 2 (Matrix.diagonal (V jNext) *ᵥ (zPrev - sPrev)) +
            WithLp.toLp 2 ((1 - Dval) • (A j0 *ᵥ (zPrev - sPrev))))
          (WithLp.toLp 2 ((1 - Dval) • ((A j0 - Aex j0) *ᵥ sPrev +
            (P j0 - Pex j0) *ᵥ aLoc + (Q j0 - Qex j0) *ᵥ star aLoc)))
        have h3 := norm_add_le
          (WithLp.toLp 2 (Matrix.diagonal (V jNext) *ᵥ (zPrev - sPrev)))
          (WithLp.toLp 2 ((1 - Dval) • (A j0 *ᵥ (zPrev - sPrev))))
        linarith
      linarith
    have hih := ih (by omega)
    set C0 : ℝ := 3 * M * (M + 1) * (δ + ‖Dval‖)
    set B : ℝ := 3 * M + 2 * δ
    have hB_nonneg : 0 ≤ B := by positivity
    have hBp1_ge1 : 1 ≤ B + 1 := by linarith
    have hpow_ge1 : 1 ≤ (B + 1) ^ k := one_le_pow₀ hBp1_ge1
    have h6_le : 6 * M * δ + 3 * M * M * ‖Dval‖ ≤ C0 := by
      dsimp only [C0]
      have hD0 : 0 ≤ ‖Dval‖ := norm_nonneg _
      have hM0 : 0 ≤ M := by linarith
      have h1 : 6 * M * δ ≤ 3 * M * (M + 1) * δ := by
        have : 6 * M ≤ 3 * M * (M + 1) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hδ
      have h2 : 3 * M * M * ‖Dval‖ ≤ 3 * M * (M + 1) * ‖Dval‖ := by
        have : 3 * M * M ≤ 3 * M * (M + 1) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hD0
      linarith
    have hC0 : 0 ≤ C0 := by positivity
    have hmul_ih : B * ‖WithLp.toLp 2 (zPrev - sPrev)‖ ≤ B * ((B + 1) ^ k * C0) :=
      mul_le_mul_of_nonneg_left hih hB_nonneg
    have h1_le : C0 ≤ (B + 1) ^ k * C0 := le_mul_of_one_le_left hC0 hpow_ge1
    have hstep2 : B * ‖WithLp.toLp 2 (zPrev - sPrev)‖ + (6 * M * δ + 3 * M * M * ‖Dval‖) ≤
        (B + 1) ^ (k + 1) * C0 := by
      rw [pow_succ']
      linarith
    exact hstep_norm.trans (by linarith)

end CascadeData

/-! ### Noise Moments, Torus Average (`eq:A4-average`), and Finite Noise Alphabets (lines 4290–4323) -/

/-- Ideal unit-circle noise moment calculation at a single node (lines 4297–4303):
if a finite probability distribution `(Ω, p)` on `w : Ω → Fin m → ℂ` satisfies
`E[w] = 0`, `E[w w^*] = I`, `E[w w^t] = 0`, then
`E[Re((z + w)^* G (z + w)) - Re((z + w)^t K (z + w))] = Re(z^* G z) - Re(z^t K z) + Re(Tr G)`. -/
theorem node_noise_expectation {m : ℕ} {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp_sum : ∑ ω : Ω, p ω = 1)
    (w : Ω → Fin m → ℂ)
    (hw_mean : ∀ i, ∑ ω : Ω, (p ω : ℂ) * w ω i = 0)
    (hw_cov : ∀ i k, ∑ ω : Ω, (p ω : ℂ) * (star (w ω i) * w ω k) = if i = k then 1 else 0)
    (hw_sym : ∀ i k, ∑ ω : Ω, (p ω : ℂ) * (w ω i * w ω k) = 0)
    (G K : Matrix (Fin m) (Fin m) ℂ) (z : Fin m → ℂ) :
    ∑ ω : Ω, p ω * ((star (z + w ω) ⬝ᵥ (G *ᵥ (z + w ω))).re -
        ((z + w ω) ⬝ᵥ (K *ᵥ (z + w ω))).re) =
      (star z ⬝ᵥ (G *ᵥ z)).re - (z ⬝ᵥ (K *ᵥ z)).re + G.trace.re := by
  have hp_sumC : ∑ ω : Ω, (p ω : ℂ) = 1 := by exact_mod_cast hp_sum
  have hw_mean_star : ∀ i, ∑ ω : Ω, (p ω : ℂ) * star (w ω i) = 0 := by
    intro i
    have h := congr_arg star (hw_mean i)
    simp only [map_sum, map_mul, RCLike.star_def, Complex.conj_ofReal, map_zero] at h
    simpa [RCLike.star_def] using h
  -- Compute complex expectations of (z + w)^* G (z + w) and (z + w)^t K (z + w)
  have hG_exp :
      ∑ ω : Ω, (p ω : ℂ) * (star (z + w ω) ⬝ᵥ (G *ᵥ (z + w ω))) =
        star z ⬝ᵥ (G *ᵥ z) + G.trace := by
    have hexpand : ∀ ω : Ω,
        star (z + w ω) ⬝ᵥ (G *ᵥ (z + w ω)) =
          star z ⬝ᵥ (G *ᵥ z) +
          (∑ i : Fin m, ∑ k : Fin m, star (z i) * G i k * w ω k) +
          (∑ i : Fin m, ∑ k : Fin m, G i k * z k * star (w ω i)) +
          (∑ i : Fin m, ∑ k : Fin m, G i k * (star (w ω i) * w ω k)) := by
      intro ω
      simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.star_apply, star_add, Finset.mul_sum]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    simp_rw [hexpand, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ ω : Ω, (p ω : ℂ) * (star z ⬝ᵥ (G *ᵥ z)) = star z ⬝ᵥ (G *ᵥ z) := by
      rw [← Finset.sum_mul, hp_sumC, one_mul]
    have h2 : ∑ ω : Ω, (p ω : ℂ) * ∑ i : Fin m, ∑ k : Fin m, star (z i) * G i k * w ω k = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : ∀ ω, (p ω : ℂ) * (star (z i) * G i k * w ω k) =
          (star (z i) * G i k) * ((p ω : ℂ) * w ω k) := fun ω => by ring
      simp_rw [this, ← Finset.mul_sum, hw_mean k, mul_zero]
    have h3 : ∑ ω : Ω, (p ω : ℂ) * ∑ i : Fin m, ∑ k : Fin m, G i k * z k * star (w ω i) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : ∀ ω, (p ω : ℂ) * (G i k * z k * star (w ω i)) =
          (G i k * z k) * ((p ω : ℂ) * star (w ω i)) := fun ω => by ring
      simp_rw [this, ← Finset.mul_sum, hw_mean_star i, mul_zero]
    have h4 : ∑ ω : Ω, (p ω : ℂ) * ∑ i : Fin m, ∑ k : Fin m, G i k * (star (w ω i) * w ω k) = G.trace := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ k : Fin m,
          ∑ ω : Ω, (p ω : ℂ) * (G i k * (star (w ω i) * w ω k)) =
            if i = k then G i k else 0 := by
        intro k
        have : ∀ ω, (p ω : ℂ) * (G i k * (star (w ω i) * w ω k)) =
            G i k * ((p ω : ℂ) * (star (w ω i) * w ω k)) := fun ω => by ring
        simp_rw [this, ← Finset.mul_sum, hw_cov i k]
        split_ifs <;> simp
      simp_rw [hinner]
      simp
    rw [h1, h2, h3, h4, add_zero, add_zero]
  have hK_exp :
      ∑ ω : Ω, (p ω : ℂ) * ((z + w ω) ⬝ᵥ (K *ᵥ (z + w ω))) =
        z ⬝ᵥ (K *ᵥ z) := by
    have hexpand : ∀ ω : Ω,
        (z + w ω) ⬝ᵥ (K *ᵥ (z + w ω)) =
          z ⬝ᵥ (K *ᵥ z) +
          (∑ i : Fin m, ∑ k : Fin m, z i * K i k * w ω k) +
          (∑ i : Fin m, ∑ k : Fin m, K i k * z k * w ω i) +
          (∑ i : Fin m, ∑ k : Fin m, K i k * (w ω i * w ω k)) := by
      intro ω
      simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Finset.mul_sum]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    simp_rw [hexpand, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ ω : Ω, (p ω : ℂ) * (z ⬝ᵥ (K *ᵥ z)) = z ⬝ᵥ (K *ᵥ z) := by
      rw [← Finset.sum_mul, hp_sumC, one_mul]
    have h2 : ∑ ω : Ω, (p ω : ℂ) * ∑ i : Fin m, ∑ k : Fin m, z i * K i k * w ω k = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : ∀ ω, (p ω : ℂ) * (z i * K i k * w ω k) =
          (z i * K i k) * ((p ω : ℂ) * w ω k) := fun ω => by ring
      simp_rw [this, ← Finset.mul_sum, hw_mean k, mul_zero]
    have h3 : ∑ ω : Ω, (p ω : ℂ) * ∑ i : Fin m, ∑ k : Fin m, K i k * z k * w ω i = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : ∀ ω, (p ω : ℂ) * (K i k * z k * w ω i) =
          (K i k * z k) * ((p ω : ℂ) * w ω i) := fun ω => by ring
      simp_rw [this, ← Finset.mul_sum, hw_mean i, mul_zero]
    have h4 : ∑ ω : Ω, (p ω : ℂ) * ∑ i : Fin m, ∑ k : Fin m, K i k * (w ω i * w ω k) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : ∀ ω, (p ω : ℂ) * (K i k * (w ω i * w ω k)) =
          K i k * ((p ω : ℂ) * (w ω i * w ω k)) := fun ω => by ring
      simp_rw [this, ← Finset.mul_sum, hw_sym i k, mul_zero]
    rw [h1, h2, h3, h4, add_zero, add_zero, add_zero]
  have hreG := congr_arg Complex.re hG_exp
  have hreK := congr_arg Complex.re hK_exp
  simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.add_re] at hreG hreK
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hreG, hreK]
  ring

/-- Single-factor finite noise alphabet of size `d + 1` (lines 3558–3564 & 4314–4319):
the `d`-th roots of unity together with an extra copy of `1` at index `0`. -/
def rootAlphabetVal (d : ℕ) (x : Fin (d + 1)) : ℂ :=
  if x.val = 0 then 1
  else Complex.exp (2 * Real.pi * Complex.I * ((x.val - 1 : ℕ) : ℂ) / (d : ℂ))

lemma norm_rootAlphabetVal (d : ℕ) (x : Fin (d + 1)) : ‖rootAlphabetVal d x‖ = 1 := by
  unfold rootAlphabetVal
  split_ifs
  · simp
  · have hre : (2 * Real.pi * Complex.I * ((x.val - 1 : ℕ) : ℂ) / (d : ℂ)).re = 0 := by
      have : 2 * Real.pi * Complex.I * ((x.val - 1 : ℕ) : ℂ) / (d : ℂ) =
          (((2 * Real.pi * ((x.val - 1 : ℕ) : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [Complex.norm_exp, hre, Real.exp_zero]

/-- Power sum `∑_{r < d} ζ^{e r} = 0` for `1 ≤ e < d`. -/
lemma roots_of_unity_power_sum_zero {d e : ℕ} (he1 : 1 ≤ e) (hed : e < d) :
    ∑ r : Fin d, Complex.exp (2 * Real.pi * Complex.I * ((r.val : ℕ) : ℂ) / (d : ℂ)) ^ e = 0 := by
  have hd : 0 < d := lt_of_lt_of_le (by omega) hed.le
  have h1 := discrete_fourier_ortho (M := d) (a := e) (b := 0) hed hd
  have he0 : e ≠ 0 := by omega
  simp only [he0, ↓reduceIte, zero_mul, Nat.cast_zero, mul_zero, zero_div, neg_zero,
    Complex.exp_zero, mul_one] at h1
  convert h1 using 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- First and second moments of the single-factor root alphabet of size `d + 1` (`d ≥ 3`),
invariant under any permutation `σ` of the `d`-th roots of unity (i.e. every extension of
the chosen embedding, lines 4314–4319). -/
lemma rootAlphabet_moments {d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin d)) :
    let val : Fin (d + 1) → ℂ := fun x =>
      if hx : x.val = 0 then 1
      else Complex.exp (2 * Real.pi * Complex.I * ((σ ⟨x.val - 1, by omega⟩).val : ℂ) / (d : ℂ))
    (∀ x, ‖val x‖ = 1) ∧
    (((d + 1 : ℕ) : ℂ)⁻¹ * ∑ x : Fin (d + 1), val x = ((d + 1 : ℕ) : ℂ)⁻¹) ∧
    (((d + 1 : ℕ) : ℂ)⁻¹ * ∑ x : Fin (d + 1), (val x) ^ 2 = ((d + 1 : ℕ) : ℂ)⁻¹) := by
  intro val
  have hnorm : ∀ x, ‖val x‖ = 1 := by
    intro x
    simp only [val]
    split_ifs with hx
    · simp
    · have hre : (2 * Real.pi * Complex.I * ((σ ⟨x.val - 1, by omega⟩).val : ℂ) / (d : ℂ)).re = 0 := by
        have : 2 * Real.pi * Complex.I * ((σ ⟨x.val - 1, by omega⟩).val : ℂ) / (d : ℂ) =
            (((2 * Real.pi * ((σ ⟨x.val - 1, by omega⟩).val : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [Complex.norm_exp, hre, Real.exp_zero]
  have hsum_pow : ∀ e : ℕ, 1 ≤ e → e < d → ∑ x : Fin (d + 1), (val x) ^ e = 1 := by
    intro e he1 hed
    rw [Fin.sum_univ_succ]
    have h0 : (val 0) ^ e = 1 := by simp [val]
    rw [h0]
    have htail : ∑ r : Fin d, (val r.succ) ^ e = 0 := by
      have hrew : ∀ r : Fin d,
          (val r.succ) ^ e =
            Complex.exp (2 * Real.pi * Complex.I * ((σ r).val : ℂ) / (d : ℂ)) ^ e := by
        intro r
        simp [val, Fin.succ]
      simp_rw [hrew]
      rw [Equiv.sum_comp σ (fun r : Fin d =>
        Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) / (d : ℂ)) ^ e)]
      exact roots_of_unity_power_sum_zero he1 hed
    rw [htail, add_zero]
  refine ⟨hnorm, ?_, ?_⟩
  · have h1 := hsum_pow 1 le_rfl (by omega)
    simp only [pow_one] at h1
    rw [h1, mul_one]
  · have h2 := hsum_pow 2 (by omega) (by omega)
    rw [h2, mul_one]

/-- Product noise alphabet over a finite family of factors `d_t ≥ 3`:
`w(x) = ∏_t val_t(x_t)` has `‖w‖ = 1` and first and second moments `(∏_t (d_t + 1))⁻¹`
(lines 4317–4319). -/
lemma prodRootAlphabet_moments {r : ℕ} (d : Fin r → ℕ) (hd : ∀ t, 3 ≤ d t)
    (σ : ∀ t, Equiv.Perm (Fin (d t))) :
    let val : ∀ t, Fin (d t + 1) → ℂ := fun t x =>
      if hx : x.val = 0 then 1
      else Complex.exp (2 * Real.pi * Complex.I * ((σ t ⟨x.val - 1, by omega⟩).val : ℂ) / (d t : ℂ))
    let w : (∀ t, Fin (d t + 1)) → ℂ := fun x => ∏ t : Fin r, val t (x t)
    let N : ℕ := ∏ t : Fin r, (d t + 1)
    (∀ x, ‖w x‖ = 1) ∧
    ((N : ℂ)⁻¹ * ∑ x : (∀ t, Fin (d t + 1)), w x = (N : ℂ)⁻¹) ∧
    ((N : ℂ)⁻¹ * ∑ x : (∀ t, Fin (d t + 1)), (w x) ^ 2 = (N : ℂ)⁻¹) := by
  intro val w N
  have hfac := fun t => rootAlphabet_moments (hd t) (σ t)
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp only [w, norm_prod]
    exact Finset.prod_eq_one fun t _ => (hfac t).1 (x t)
  · have hsum : ∑ x : (∀ t, Fin (d t + 1)), w x = 1 := by
      simp only [w]
      rw [← Fintype.prod_sum (fun t (y : Fin (d t + 1)) => val t y)]
      refine Finset.prod_eq_one fun t _ => ?_
      have ht : ((d t + 1 : ℕ) : ℂ)⁻¹ * ∑ y : Fin (d t + 1), val t y = ((d t + 1 : ℕ) : ℂ)⁻¹ :=
        (hfac t).2.1
      have hne : ((d t + 1 : ℕ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      exact mul_left_cancel₀ hne (ht.trans (mul_one _).symm)
    rw [hsum, mul_one]
  · have hsum2 : ∑ x : (∀ t, Fin (d t + 1)), (w x) ^ 2 = 1 := by
      have hsq : ∀ x : (∀ t, Fin (d t + 1)), (w x) ^ 2 = ∏ t : Fin r, (val t (x t)) ^ 2 :=
        fun x => (Finset.prod_pow _ _ _).symm
      simp_rw [hsq]
      rw [← Fintype.prod_sum (fun t (y : Fin (d t + 1)) => (val t y) ^ 2)]
      refine Finset.prod_eq_one fun t _ => ?_
      have ht : ((d t + 1 : ℕ) : ℂ)⁻¹ * ∑ y : Fin (d t + 1), (val t y) ^ 2 =
          ((d t + 1 : ℕ) : ℂ)⁻¹ := (hfac t).2.2
      have hne : ((d t + 1 : ℕ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      exact mul_left_cancel₀ hne (ht.trans (mul_one _).symm)
    rw [hsum2, mul_one]

/-- Finite-alphabet discrepancy bound for a single node (lines 4319–4322):
if a probability distribution `(Ω, p)` on noise vectors `w : Ω → Fin m → ℂ` satisfies
`‖w ω i‖ = 1`, `‖E[w_i]‖ ≤ ε`, `‖E[w_i w_k]‖ ≤ ε`, and `‖E[w̄_i w_k]‖ ≤ ε` for `i ≠ k`,
then the expectation of `Re((z + w)^* G (z + w)) - Re((z + w)^t K (z + w))` differs from
`Re(z^* G z) - Re(z^t K z) + Re(Tr G)` by at most an explicit `O(ε)` bound. -/
theorem node_finite_alphabet_error {m : ℕ} {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp_sum : ∑ ω : Ω, p ω = 1)
    (w : Ω → Fin m → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hw_unit : ∀ ω i, ‖w ω i‖ = 1)
    (hw_mean : ∀ i, ‖∑ ω : Ω, (p ω : ℂ) * w ω i‖ ≤ ε)
    (hw_cov_off : ∀ i k, i ≠ k → ‖∑ ω : Ω, (p ω : ℂ) * (star (w ω i) * w ω k)‖ ≤ ε)
    (hw_sym : ∀ i k, ‖∑ ω : Ω, (p ω : ℂ) * (w ω i * w ω k)‖ ≤ ε)
    (G K : Matrix (Fin m) (Fin m) ℂ) (z : Fin m → ℂ) :
    |∑ ω : Ω, p ω * ((star (z + w ω) ⬝ᵥ (G *ᵥ (z + w ω))).re -
        ((z + w ω) ⬝ᵥ (K *ᵥ (z + w ω))).re) -
      ((star z ⬝ᵥ (G *ᵥ z)).re - (z ⬝ᵥ (K *ᵥ z)).re + G.trace.re)| ≤
      (∑ i : Fin m, ∑ k : Fin m,
        ((‖z i‖ + ‖z k‖ + 1) * ‖G i k‖ + (‖z i‖ + ‖z k‖ + 1) * ‖K i k‖)) * ε := by
  have hp_sumC : ∑ ω : Ω, (p ω : ℂ) = 1 := by exact_mod_cast hp_sum
  have hw_mean_star : ∀ i, ‖∑ ω : Ω, (p ω : ℂ) * star (w ω i)‖ ≤ ε := by
    intro i
    have hconj : ∑ ω : Ω, (p ω : ℂ) * star (w ω i) = star (∑ ω : Ω, (p ω : ℂ) * w ω i) := by
      simp [RCLike.star_def]
    rw [hconj, norm_star]
    exact hw_mean i
  have hG_err :
      ‖(∑ ω : Ω, (p ω : ℂ) * (star (z + w ω) ⬝ᵥ (G *ᵥ (z + w ω)))) -
          (star z ⬝ᵥ (G *ᵥ z) + G.trace)‖ ≤
        (∑ i : Fin m, ∑ k : Fin m, (‖z i‖ + ‖z k‖ + 1) * ‖G i k‖) * ε := by
    have hdiag : ∀ i, ∑ ω : Ω, (p ω : ℂ) * (star (w ω i) * w ω i) = 1 := by
      intro i
      have h1 : ∀ ω, star (w ω i) * w ω i = 1 := fun ω => by
        rw [RCLike.star_def, Complex.conj_mul', hw_unit ω i]; simp
      simp_rw [h1, mul_one]
      exact hp_sumC
    have hexpand :
        (∑ ω : Ω, (p ω : ℂ) * (star (z + w ω) ⬝ᵥ (G *ᵥ (z + w ω)))) -
          (star z ⬝ᵥ (G *ᵥ z) + G.trace) =
        ∑ i : Fin m, ∑ k : Fin m,
          (star (z i) * G i k * (∑ ω : Ω, (p ω : ℂ) * w ω k) +
            G i k * z k * (∑ ω : Ω, (p ω : ℂ) * star (w ω i)) +
            if i = k then 0 else G i k * (∑ ω : Ω, (p ω : ℂ) * (star (w ω i) * w ω k))) := by
      have hterm : ∀ ω : Ω,
          star (z + w ω) ⬝ᵥ (G *ᵥ (z + w ω)) =
            star z ⬝ᵥ (G *ᵥ z) +
            ∑ i : Fin m, ∑ k : Fin m,
              (star (z i) * G i k * w ω k + G i k * z k * star (w ω i) +
                G i k * (star (w ω i) * w ω k)) := by
        intro ω
        simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.star_apply, star_add, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      have hconst : ∑ ω : Ω, (p ω : ℂ) * (star z ⬝ᵥ (G *ᵥ z)) = star z ⬝ᵥ (G *ᵥ z) := by
        rw [← Finset.sum_mul, hp_sumC, one_mul]
      have htr : G.trace = ∑ i : Fin m, ∑ k : Fin m, if i = k then G i k else 0 := by
        simp [Matrix.trace, Matrix.diag]
      have hswap :
          ∑ ω : Ω, (p ω : ℂ) * ∑ i : Fin m, ∑ k : Fin m,
            (star (z i) * G i k * w ω k + G i k * z k * star (w ω i) +
              G i k * (star (w ω i) * w ω k)) =
          ∑ i : Fin m, ∑ k : Fin m,
            (star (z i) * G i k * (∑ ω : Ω, (p ω : ℂ) * w ω k) +
              G i k * z k * (∑ ω : Ω, (p ω : ℂ) * star (w ω i)) +
              G i k * (∑ ω : Ω, (p ω : ℂ) * (star (w ω i) * w ω k))) := by
        have hstep1 :
            ∑ ω : Ω, (p ω : ℂ) * ∑ i : Fin m, ∑ k : Fin m,
              (star (z i) * G i k * w ω k + G i k * z k * star (w ω i) +
                G i k * (star (w ω i) * w ω k)) =
            ∑ ω : Ω, ∑ i : Fin m, ∑ k : Fin m,
              (p ω : ℂ) * (star (z i) * G i k * w ω k + G i k * z k * star (w ω i) +
                G i k * (star (w ω i) * w ω k)) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        rw [hstep1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        ring
      have hsplit1 :
          ∑ ω : Ω, (p ω : ℂ) * (star (z + w ω) ⬝ᵥ (G *ᵥ (z + w ω))) =
            star z ⬝ᵥ (G *ᵥ z) +
              ∑ ω : Ω, (p ω : ℂ) * ∑ i : Fin m, ∑ k : Fin m,
                (star (z i) * G i k * w ω k + G i k * z k * star (w ω i) +
                  G i k * (star (w ω i) * w ω k)) := by
        calc ∑ ω : Ω, (p ω : ℂ) * (star (z + w ω) ⬝ᵥ (G *ᵥ (z + w ω)))
            = ∑ ω : Ω, ((p ω : ℂ) * (star z ⬝ᵥ (G *ᵥ z)) +
                (p ω : ℂ) * ∑ i : Fin m, ∑ k : Fin m,
                  (star (z i) * G i k * w ω k + G i k * z k * star (w ω i) +
                    G i k * (star (w ω i) * w ω k))) :=
              Finset.sum_congr rfl fun ω _ => by rw [hterm ω, mul_add]
          _ = _ := by rw [Finset.sum_add_distrib, hconst]
      rw [hsplit1, hswap, htr, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hik : i = k
      · subst hik
        simp only [↓reduceIte, add_zero]
        rw [hdiag i, mul_one, add_sub_cancel_right]
      · simp [hik]
    rw [hexpand, Finset.sum_mul]
    calc ‖∑ i : Fin m, ∑ k : Fin m, _‖
        ≤ ∑ i : Fin m, ‖∑ k : Fin m, _‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin m, (∑ k : Fin m, (‖z i‖ + ‖z k‖ + 1) * ‖G i k‖) * ε := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.sum_mul]
          calc ‖∑ k : Fin m, _‖ ≤ ∑ k : Fin m, ‖_‖ := norm_sum_le _ _
            _ ≤ ∑ k : Fin m, (‖z i‖ + ‖z k‖ + 1) * ‖G i k‖ * ε := by
                refine Finset.sum_le_sum fun k _ => ?_
                have h1 : ‖star (z i) * G i k * ∑ ω : Ω, (p ω : ℂ) * w ω k‖ ≤
                    ‖z i‖ * ‖G i k‖ * ε := by
                  rw [norm_mul, norm_mul, norm_star]
                  exact mul_le_mul_of_nonneg_left (hw_mean k) (by positivity)
                have h2 : ‖G i k * z k * ∑ ω : Ω, (p ω : ℂ) * star (w ω i)‖ ≤
                    ‖z k‖ * ‖G i k‖ * ε := by
                  rw [norm_mul, norm_mul, mul_comm ‖G i k‖ ‖z k‖]
                  exact mul_le_mul_of_nonneg_left (hw_mean_star i) (by positivity)
                have h3 : ‖(if i = k then 0 else G i k * ∑ ω : Ω, (p ω : ℂ) * (star (w ω i) * w ω k))‖ ≤
                    ‖G i k‖ * ε := by
                  by_cases hik : i = k
                  · simp only [hik, ↓reduceIte, norm_zero]; positivity
                  · simp only [hik, ↓reduceIte, norm_mul]
                    exact mul_le_mul_of_nonneg_left (hw_cov_off i k hik) (norm_nonneg _)
                have htri1 := norm_add_le
                  (star (z i) * G i k * ∑ ω : Ω, (p ω : ℂ) * w ω k +
                    G i k * z k * ∑ ω : Ω, (p ω : ℂ) * star (w ω i))
                  (if i = k then 0 else G i k * ∑ ω : Ω, (p ω : ℂ) * (star (w ω i) * w ω k))
                have htri2 := norm_add_le
                  (star (z i) * G i k * ∑ ω : Ω, (p ω : ℂ) * w ω k)
                  (G i k * z k * ∑ ω : Ω, (p ω : ℂ) * star (w ω i))
                linarith
  have hK_err :
      ‖(∑ ω : Ω, (p ω : ℂ) * ((z + w ω) ⬝ᵥ (K *ᵥ (z + w ω)))) - (z ⬝ᵥ (K *ᵥ z))‖ ≤
        (∑ i : Fin m, ∑ k : Fin m, (‖z i‖ + ‖z k‖ + 1) * ‖K i k‖) * ε := by
    have hexpand :
        (∑ ω : Ω, (p ω : ℂ) * ((z + w ω) ⬝ᵥ (K *ᵥ (z + w ω)))) - (z ⬝ᵥ (K *ᵥ z)) =
        ∑ i : Fin m, ∑ k : Fin m,
          (z i * K i k * (∑ ω : Ω, (p ω : ℂ) * w ω k) +
            K i k * z k * (∑ ω : Ω, (p ω : ℂ) * w ω i) +
            K i k * (∑ ω : Ω, (p ω : ℂ) * (w ω i * w ω k))) := by
      have hterm : ∀ ω : Ω,
          (z + w ω) ⬝ᵥ (K *ᵥ (z + w ω)) =
            z ⬝ᵥ (K *ᵥ z) +
            ∑ i : Fin m, ∑ k : Fin m,
              (z i * K i k * w ω k + K i k * z k * w ω i + K i k * (w ω i * w ω k)) := by
        intro ω
        simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      have hconst : ∑ ω : Ω, (p ω : ℂ) * (z ⬝ᵥ (K *ᵥ z)) = z ⬝ᵥ (K *ᵥ z) := by
        rw [← Finset.sum_mul, hp_sumC, one_mul]
      have hsplitK :
          ∑ ω : Ω, (p ω : ℂ) * ((z + w ω) ⬝ᵥ (K *ᵥ (z + w ω))) =
            z ⬝ᵥ (K *ᵥ z) +
              ∑ ω : Ω, ∑ i : Fin m, ∑ k : Fin m,
                (p ω : ℂ) * (z i * K i k * w ω k + K i k * z k * w ω i +
                  K i k * (w ω i * w ω k)) := by
        calc ∑ ω : Ω, (p ω : ℂ) * ((z + w ω) ⬝ᵥ (K *ᵥ (z + w ω)))
            = ∑ ω : Ω, ((p ω : ℂ) * (z ⬝ᵥ (K *ᵥ z)) +
                (p ω : ℂ) * ∑ i : Fin m, ∑ k : Fin m,
                  (z i * K i k * w ω k + K i k * z k * w ω i + K i k * (w ω i * w ω k))) :=
              Finset.sum_congr rfl fun ω _ => by rw [hterm ω, mul_add]
          _ = z ⬝ᵥ (K *ᵥ z) + ∑ ω : Ω, (p ω : ℂ) * ∑ i : Fin m, ∑ k : Fin m,
                (z i * K i k * w ω k + K i k * z k * w ω i + K i k * (w ω i * w ω k)) := by
              rw [Finset.sum_add_distrib, hconst]
          _ = _ := by
              congr 1
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hsplitK, add_sub_cancel_left, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      ring
    rw [hexpand, Finset.sum_mul]
    calc ‖∑ i : Fin m, ∑ k : Fin m, _‖
        ≤ ∑ i : Fin m, ‖∑ k : Fin m, _‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin m, (∑ k : Fin m, (‖z i‖ + ‖z k‖ + 1) * ‖K i k‖) * ε := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.sum_mul]
          calc ‖∑ k : Fin m, _‖ ≤ ∑ k : Fin m, ‖_‖ := norm_sum_le _ _
            _ ≤ ∑ k : Fin m, (‖z i‖ + ‖z k‖ + 1) * ‖K i k‖ * ε := by
                refine Finset.sum_le_sum fun k _ => ?_
                have h1 : ‖z i * K i k * ∑ ω : Ω, (p ω : ℂ) * w ω k‖ ≤ ‖z i‖ * ‖K i k‖ * ε := by
                  rw [norm_mul, norm_mul]
                  exact mul_le_mul_of_nonneg_left (hw_mean k) (by positivity)
                have h2 : ‖K i k * z k * ∑ ω : Ω, (p ω : ℂ) * w ω i‖ ≤ ‖z k‖ * ‖K i k‖ * ε := by
                  rw [norm_mul, norm_mul, mul_comm ‖K i k‖ ‖z k‖]
                  exact mul_le_mul_of_nonneg_left (hw_mean i) (by positivity)
                have h3 : ‖K i k * ∑ ω : Ω, (p ω : ℂ) * (w ω i * w ω k)‖ ≤ ‖K i k‖ * ε := by
                  rw [norm_mul]
                  exact mul_le_mul_of_nonneg_left (hw_sym i k) (norm_nonneg _)
                have htri1 := norm_add_le
                  (z i * K i k * ∑ ω : Ω, (p ω : ℂ) * w ω k +
                    K i k * z k * ∑ ω : Ω, (p ω : ℂ) * w ω i)
                  (K i k * ∑ ω : Ω, (p ω : ℂ) * (w ω i * w ω k))
                have htri2 := norm_add_le
                  (z i * K i k * ∑ ω : Ω, (p ω : ℂ) * w ω k)
                  (K i k * z k * ∑ ω : Ω, (p ω : ℂ) * w ω i)
                linarith
  have hreG := (Complex.abs_re_le_norm _).trans hG_err
  have hreK := (Complex.abs_re_le_norm _).trans hK_err
  simp only [Complex.sub_re, Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul] at hreG hreK
  have hsplit :
      ∑ ω : Ω, p ω * ((star (z + w ω) ⬝ᵥ (G *ᵥ (z + w ω))).re -
          ((z + w ω) ⬝ᵥ (K *ᵥ (z + w ω))).re) -
        ((star z ⬝ᵥ (G *ᵥ z)).re - (z ⬝ᵥ (K *ᵥ z)).re + G.trace.re) =
      ((∑ ω : Ω, p ω * (star (z + w ω) ⬝ᵥ (G *ᵥ (z + w ω))).re) -
          ((star z ⬝ᵥ (G *ᵥ z)).re + G.trace.re)) -
      ((∑ ω : Ω, p ω * ((z + w ω) ⬝ᵥ (K *ᵥ (z + w ω))).re) - (z ⬝ᵥ (K *ᵥ z)).re) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hsplit]
  have htri : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := fun a b => by
    simpa [sub_eq_add_neg] using abs_add_le a (-b)
  have hsum_add :
      (∑ i : Fin m, ∑ k : Fin m, (‖z i‖ + ‖z k‖ + 1) * ‖G i k‖) * ε +
        (∑ i : Fin m, ∑ k : Fin m, (‖z i‖ + ‖z k‖ + 1) * ‖K i k‖) * ε =
      (∑ i : Fin m, ∑ k : Fin m,
        ((‖z i‖ + ‖z k‖ + 1) * ‖G i k‖ + (‖z i‖ + ‖z k‖ + 1) * ‖K i k‖)) * ε := by
    rw [← add_mul]
    congr 1
    simp_rw [← Finset.sum_add_distrib]
  have htri_inst := htri
    ((∑ ω : Ω, p ω * (star (z + w ω) ⬝ᵥ (G *ᵥ (z + w ω))).re) -
      ((star z ⬝ᵥ (G *ᵥ z)).re + G.trace.re))
    ((∑ ω : Ω, p ω * ((z + w ω) ⬝ᵥ (K *ᵥ (z + w ω))).re) - (z ⬝ᵥ (K *ᵥ z)).re)
  linarith [htri_inst, hreG, hreK, hsum_add]

/-- Polytorus average of `Q_{Ξ_tar}(W_tar)` (`eq:A4-average`, lines 4305–4312):
averaging `quadForm (D.targetXi V) (D.targetW V (x + w))` over independent signal
assignments `x` and ideal unit-circle-moment noises `w` on the polytorus gives
`∑_i p_{ni} + 2 ∑_{j < n} B_j + Re(H(V))` with `H(0) = 0`. -/
theorem cascade_polytorus_average {n m : ℕ} (D : CascadeData n m)
    {Ω_x Ω_w : Type*} [Fintype Ω_x] [Fintype Ω_w]
    (px : Ω_x → ℝ) (hpx_sum : ∑ ωx : Ω_x, px ωx = 1)
    (pw : Ω_w → ℝ) (hpw_sum : ∑ ωw : Ω_w, pw ωw = 1)
    (x : Ω_x → Fin (n + 1) → Fin m → ℂ)
    (w : Ω_w → Fin (n + 1) → Fin m → ℂ)
    (hx_tail : ∀ ωx, x ωx ⟨n, Nat.lt_succ_self n⟩ = 0)
    (hw_tail : ∀ ωw i, ‖w ωw ⟨n, Nat.lt_succ_self n⟩ i‖ = 1)
    (hw_mean : ∀ (j : Fin n) i, ∑ ωw : Ω_w, (pw ωw : ℂ) * w ωw ⟨j.val, by omega⟩ i = 0)
    (hw_cov : ∀ (j : Fin n) i k,
      ∑ ωw : Ω_w, (pw ωw : ℂ) * (star (w ωw ⟨j.val, by omega⟩ i) * w ωw ⟨j.val, by omega⟩ k) =
        if i = k then 1 else 0)
    (hw_sym : ∀ (j : Fin n) i k,
      ∑ ωw : Ω_w, (pw ωw : ℂ) * (w ωw ⟨j.val, by omega⟩ i * w ωw ⟨j.val, by omega⟩ k) = 0)
    {V : Fin (n + 1) → Fin m → ℂ} (hV : D.onPolytorus V) :
    let B : Fin n → ℝ := fun j =>
      ((∑ ωx : Ω_x, px ωx * (D.nodes j).energy (x ωx ⟨j.val, by omega⟩ - (D.nodes j).μ)) +
        (D.nodes j).G.trace.re) / 2
    let H : (Fin (n + 1) → Fin m → ℂ) → ℂ := fun V' =>
      ∑ ωx : Ω_x, ∑ ωw : Ω_w, ((px ωx * pw ωw : ℝ) : ℂ) * D.phaseAsn V' (x ωx + w ωw)
    H 0 = 0 ∧
      ∑ ωx : Ω_x, ∑ ωw : Ω_w, (px ωx * pw ωw) *
          quadForm (D.targetXi V) (D.targetW V (x ωx + w ωw)) =
        (∑ i : Fin m, D.pTail i) + 2 * (∑ j : Fin n, B j) + (H V).re := by
  intro B H
  refine ⟨?_, ?_⟩
  · simp [H, D.phaseAsn_zero]
  · have hpoint : ∀ ωx ωw,
        quadForm (D.targetXi V) (D.targetW V (x ωx + w ωw)) =
          (∑ i : Fin m, D.pTail i) +
            (∑ j : Fin n, (D.nodes j).energy
              ((x ωx ⟨j.val, by omega⟩ - (D.nodes j).μ) + w ωw ⟨j.val, by omega⟩)) +
            (D.phaseAsn V (x ωx + w ωw)).re := by
      intro ωx ωw
      rw [D.quadForm_target_polytorus hV (x ωx + w ωw)]
      congr 2
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [hx_tail ωx, hw_tail ωw i]
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; simp only [Pi.add_apply]; abel
    simp_rw [hpoint, mul_add, Finset.sum_add_distrib]
    have htail_avg :
        ∑ ωx : Ω_x, ∑ ωw : Ω_w, px ωx * pw ωw * ∑ i : Fin m, D.pTail i =
          ∑ i : Fin m, D.pTail i := by
      have h1 : ∀ ωx, ∑ ωw : Ω_w, px ωx * pw ωw * ∑ i : Fin m, D.pTail i =
          px ωx * (∑ i : Fin m, D.pTail i) := by
        intro ωx
        have : ∀ ωw, px ωx * pw ωw * ∑ i : Fin m, D.pTail i =
            pw ωw * (px ωx * ∑ i : Fin m, D.pTail i) := fun _ => by ring
        simp_rw [this, ← Finset.sum_mul, hpw_sum, one_mul]
      simp_rw [h1, ← Finset.sum_mul, hpx_sum, one_mul]
    have hphase_avg :
        ∑ ωx : Ω_x, ∑ ωw : Ω_w, px ωx * pw ωw * (D.phaseAsn V (x ωx + w ωw)).re = (H V).re := by
      simp [H, Complex.re_sum]
    have hnode_avg :
        ∑ ωx : Ω_x, ∑ ωw : Ω_w, px ωx * pw ωw *
            ∑ j : Fin n, (D.nodes j).energy
              ((x ωx ⟨j.val, by omega⟩ - (D.nodes j).μ) + w ωw ⟨j.val, by omega⟩) =
          2 * ∑ j : Fin n, B j := by
      have hinner : ∀ ωx,
          ∑ ωw : Ω_w, px ωx * pw ωw *
              ∑ j : Fin n, (D.nodes j).energy
                ((x ωx ⟨j.val, by omega⟩ - (D.nodes j).μ) + w ωw ⟨j.val, by omega⟩) =
            ∑ j : Fin n, px ωx *
              ((D.nodes j).energy (x ωx ⟨j.val, by omega⟩ - (D.nodes j).μ) +
                (D.nodes j).G.trace.re) := by
        intro ωx
        have hstep1 :
            ∑ ωw : Ω_w, px ωx * pw ωw *
                ∑ j : Fin n, (D.nodes j).energy
                  ((x ωx ⟨j.val, by omega⟩ - (D.nodes j).μ) + w ωw ⟨j.val, by omega⟩) =
              ∑ j : Fin n, px ωx * ∑ ωw : Ω_w, pw ωw *
                (D.nodes j).energy
                  ((x ωx ⟨j.val, by omega⟩ - (D.nodes j).μ) + w ωw ⟨j.val, by omega⟩) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun ωw _ => by ring
        rw [hstep1]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        exact node_noise_expectation pw hpw_sum (fun ωw => w ωw ⟨j.val, by omega⟩)
          (hw_mean j) (hw_cov j) (hw_sym j) (D.nodes j).G (D.nodes j).K
          (x ωx ⟨j.val, by omega⟩ - (D.nodes j).μ)
      simp_rw [hinner]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [B, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hpx_sum, one_mul]
      ring
    rw [htail_avg, hnode_avg, hphase_avg]

/-! ## Section 6: Polydisk Taylor Approximation, Dense Coefficients, Phase Multiplier (`eq:A4-mult`), and Uniform Norm Estimate -/

/-- Closed polydisk `D(R) = {z : ι → ℂ | ∀ i, ‖z i‖ ≤ R i}`. -/
def closedPolydisk {ι : Type*} (R : ι → ℝ) : Set (ι → ℂ) :=
  {z | ∀ i, ‖z i‖ ≤ R i}

lemma isCompact_closedPolydisk {ι : Type*} [Fintype ι] (R : ι → ℝ) :
    IsCompact (closedPolydisk R) := by
  have heq : closedPolydisk R = Set.univ.pi (fun i => Metric.closedBall (0 : ℂ) (R i)) := by
    ext z
    simp [closedPolydisk, Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  exact isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (R i)

lemma zero_mem_closedPolydisk {ι : Type*} {R : ι → ℝ} (hR : ∀ i, 0 ≤ R i) :
    (0 : ι → ℂ) ∈ closedPolydisk R := by
  intro i; simp [hR i]

/-- Homogeneous degree-`d` polynomial associated to a continuous `d`-multilinear map
on `ι → ℂ`. -/
def homogPolyOfMultilinear {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin d => (ι → ℂ)) ℂ) : MvPolynomial ι ℂ :=
  ∑ σ : Fin d → ι,
    MvPolynomial.C (L fun k => Pi.single (σ k) 1) * ∏ k : Fin d, MvPolynomial.X (σ k)

lemma eval_homogPolyOfMultilinear {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin d => (ι → ℂ)) ℂ) (z : ι → ℂ) :
    MvPolynomial.eval z (homogPolyOfMultilinear L) = L (fun _ => z) := by
  have hz : z = ∑ i : ι, z i • Pi.single i (1 : ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : L (fun _ => z) = L (fun _ : Fin d => ∑ i : ι, z i • Pi.single i (1 : ℂ)) := by
    congr 1; funext _; exact hz
  rw [h1, ContinuousMultilinearMap.map_sum_finset]
  simp only [homogPolyOfMultilinear, map_sum, map_mul, map_prod, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  have hpi : (Fintype.piFinset fun _ : Fin d => (Finset.univ : Finset ι)) = Finset.univ := by
    ext σ; simp
  rw [hpi]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [L.map_smul_univ, smul_eq_mul, mul_comm]

lemma coeff_zero_homogPolyOfMultilinear {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (hd : 0 < d) (L : ContinuousMultilinearMap ℂ (fun _ : Fin d => (ι → ℂ)) ℂ) :
    (homogPolyOfMultilinear L).coeff 0 = 0 := by
  simp only [homogPolyOfMultilinear, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hprod : (∏ k : Fin d, (MvPolynomial.X (σ k) : MvPolynomial ι ℂ)).coeff 0 = 0 := by
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) (by simp)
  rw [hprod, mul_zero]

lemma coeff_zero_homogPolyOfMultilinear_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin 0 => (ι → ℂ)) ℂ) :
    (homogPolyOfMultilinear L).coeff 0 = L (fun _ => 0) := by
  rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, eval_homogPolyOfMultilinear]

/-- Multivariable polydisk Taylor approximation theorem (lines 4339–4347):
if `f : (ι → ℂ) → ℂ` is complex analytic on an open neighborhood `U` of the closed polydisk
`closedPolydisk R` (`R_i > 0`), then for every `ε > 0` there exists a polynomial
`P : MvPolynomial ι ℂ` approximating `f` uniformly within `ε` on `closedPolydisk R`, and
satisfying `P.coeff 0 = f 0` (in particular, `f 0 = 0 → P.coeff 0 = 0`). -/
theorem polydisk_taylor_approx {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ι → ℝ} (hR : ∀ i, 0 < R i) {U : Set (ι → ℂ)} (hU : IsOpen U)
    (hsub : closedPolydisk R ⊆ U) {f : (ι → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial ι ℂ,
      P.coeff 0 = f 0 ∧
      ∀ z ∈ closedPolydisk R, ‖f z - MvPolynomial.eval z P‖ < ε := by
  -- Step 1: Enlarge the polydisk slightly inside the open neighborhood U
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_closedPolydisk R).exists_thickening_subset_open hU hsub
  let Rsum : ℝ := 1 + ∑ i : ι, R i
  have hRsum_pos : 0 < Rsum := by
    have : 0 ≤ ∑ i : ι, R i := Finset.sum_nonneg fun i _ => (hR i).le
    linarith
  let lam : ℝ := 1 + δ / (2 * Rsum)
  have hlam_gt1 : 1 < lam := by
    have : 0 < δ / (2 * Rsum) := by positivity
    linarith
  have hlam_pos : 0 < lam := by linarith
  have hbig_sub : closedPolydisk (fun i => lam * R i) ⊆ U := by
    intro z hz
    refine hthick ?_
    rw [Metric.mem_thickening_iff]
    refine ⟨((lam⁻¹ : ℝ) : ℂ) • z, ?_, ?_⟩
    · intro i
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hlam_pos)]
      calc lam⁻¹ * ‖z i‖ ≤ lam⁻¹ * (lam * R i) := mul_le_mul_of_nonneg_left (hz i) (by positivity)
        _ = R i := by rw [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
    · rw [dist_eq_norm, pi_norm_lt_iff hδ]
      intro i
      have hdiff : z i - ((lam⁻¹ : ℝ) : ℂ) * z i = (((lam - 1) * lam⁻¹ : ℝ) : ℂ) * z i := by
        push_cast; field_simp [hlam_pos.ne']
      change ‖z i - ((lam⁻¹ : ℝ) : ℂ) * z i‖ < δ
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
      have hRi_le : R i ≤ ∑ j : ι, R j :=
        Finset.single_le_sum (fun j _ => (hR j).le) (Finset.mem_univ i)
      have hRi_lt : R i < Rsum := by linarith
      calc (lam - 1) * lam⁻¹ * ‖z i‖
          ≤ (lam - 1) * lam⁻¹ * (lam * R i) :=
            mul_le_mul_of_nonneg_left (hz i) (mul_nonneg (by linarith) (by positivity))
        _ = (lam - 1) * R i := by field_simp [hlam_pos.ne']
        _ = (δ / (2 * Rsum)) * R i := by simp [lam]
        _ < (δ / (2 * Rsum)) * Rsum := mul_lt_mul_of_pos_left hRi_lt (by positivity)
        _ = δ / 2 := by field_simp [hRsum_pos.ne']
        _ < δ := by linarith
  -- Step 2: Uniform bound M on f over the enlarged compact polydisk
  obtain ⟨M, hM_bound⟩ := (isCompact_closedPolydisk (fun i => lam * R i)).exists_bound_of_continuousOn
    (hf.continuousOn.mono hbig_sub)
  let M0 : ℝ := max M 0
  have hM0_nonneg : 0 ≤ M0 := le_max_right _ _
  have hM0_bound : ∀ z ∈ closedPolydisk (fun i => lam * R i), ‖f z‖ ≤ M0 :=
    fun z hz => (hM_bound z hz).trans (le_max_left _ _)
  -- Step 3: Local power series of f at 0
  have h0U : (0 : ι → ℂ) ∈ U := hsub (zero_mem_closedPolydisk fun i => (hR i).le)
  obtain ⟨p, r, hp⟩ := hf 0 h0U
  have hp0 : p 0 (fun _ => 0) = f 0 := by
    have := hp.coeff_zero (fun _ => 0)
    simpa using this
  -- Step 4: Midpoint radius 1 < lamMid < lam for 1D radial Cauchy integral
  set lamMid : ℝ := (1 + lam) / 2
  have hlamMid_gt1 : 1 < lamMid := by dsimp only [lamMid]; linarith
  have hlamMid_lt : lamMid < lam := by dsimp only [lamMid]; linarith
  have hlamMid_pos : 0 < lamMid := by linarith
  let lamNN : NNReal := ⟨lamMid, hlamMid_pos.le⟩
  have hlamNN_pos : (0 : NNReal) < lamNN := hlamMid_pos
  -- Step 5: For every z ∈ closedPolydisk R, radial slice g(t) = f(t • z) identifies p d with
  -- the Cauchy power series and yields uniform geometric decay ‖p d (fun _ => z)‖ ≤ M0 * lamMid⁻¹ ^ d
  have hradial : ∀ z ∈ closedPolydisk R,
      HasSum (fun d : ℕ => p d (fun _ => z)) (f z) ∧
      ∀ d : ℕ, ‖p d (fun _ => z)‖ ≤ M0 * (lamMid⁻¹) ^ d := by
    intro z hz
    let g : ℂ → ℂ := fun t => f (t • z)
    have hg_maps : ∀ t ∈ Metric.closedBall (0 : ℂ) lamMid, t • z ∈ closedPolydisk (fun i => lam * R i) := by
      intro t ht i
      rw [Metric.mem_closedBall, dist_zero_right] at ht
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
      calc ‖t‖ * ‖z i‖ ≤ lamMid * R i := mul_le_mul ht (hz i) (norm_nonneg _) hlamMid_pos.le
        _ ≤ lam * R i := mul_le_mul_of_nonneg_right hlamMid_lt.le (hR i).le
    have hg_diff : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) lamNN) := by
      intro t ht
      have htzU : t • z ∈ U := hbig_sub (hg_maps t ht)
      have hf_diff : DifferentiableAt ℂ f (t • z) := (hf (t • z) htzU).differentiableAt
      have hlin_diff : DifferentiableAt ℂ (fun s : ℂ => s • z) t :=
        differentiableAt_id.smul_const z
      exact (hf_diff.comp t hlin_diff).differentiableWithinAt
    have hg_cauchy : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 lamNN) 0 lamNN :=
      hg_diff.hasFPowerSeriesOnBall hlamNN_pos
    let q : FormalMultilinearSeries ℂ ℂ ℂ :=
      fun d => ContinuousMultilinearMap.mkPiRing ℂ (Fin d) (p d (fun _ => z))
    have hq_apply : ∀ (d : ℕ) (t : ℂ), q d (fun _ => t) = p d (fun _ => t • z) := by
      intro d t
      simp only [q, ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const, smul_eq_mul]
      have hsmul := (p d).map_smul_univ (fun _ : Fin d => t) (fun _ : Fin d => z)
      simpa [Fin.prod_const, smul_eq_mul] using hsmul.symm
    obtain ⟨r0, hr0_pos, hr0_lt⟩ : ∃ r0 : NNReal, 0 < r0 ∧ (r0 : ENNReal) < r := by
      have hne : (0 : ENNReal) < r := hp.r_pos
      obtain ⟨y, hy0, hyr⟩ := exists_between hne
      have hy_top : y ≠ ⊤ := ne_top_of_lt hyr
      refine ⟨y.toNNReal, ?_, ?_⟩
      · exact ENNReal.toNNReal_pos hy0.ne' hy_top
      · rwa [ENNReal.coe_toNNReal hy_top]
    let r1 : NNReal := r0 / (‖z‖₊ + 1)
    have hr1_pos : (0 : NNReal) < r1 := div_pos hr0_pos (by positivity)
    have hr1_bound : ∀ t : ℂ, ‖t‖₊ < r1 → (‖t • z‖ₑ : ENNReal) < r := by
      intro t ht
      have hnn : ‖t • z‖₊ < r0 := by
        rw [nnnorm_smul]
        calc ‖t‖₊ * ‖z‖₊ < r1 * (‖z‖₊ + 1) := by
              have h1 : ‖z‖₊ < ‖z‖₊ + 1 := lt_add_one _
              have h2 : ‖t‖₊ * ‖z‖₊ ≤ ‖t‖₊ * (‖z‖₊ + 1) :=
                mul_le_mul_of_nonneg_left h1.le (by positivity)
              have h3 : ‖t‖₊ * (‖z‖₊ + 1) < r1 * (‖z‖₊ + 1) :=
                mul_lt_mul_of_pos_right ht (by positivity)
              exact lt_of_le_of_lt h2 h3
          _ = r0 := div_mul_cancel₀ _ (by positivity)
      calc ‖t • z‖ₑ = (‖t • z‖₊ : ENNReal) := rfl
        _ < (r0 : ENNReal) := ENNReal.coe_lt_coe.mpr hnn
        _ < r := hr0_lt
    let r2 : NNReal := r1 / 2
    have hr2_pos : (0 : NNReal) < r2 := half_pos hr1_pos
    have hr2_lt : r2 < r1 := NNReal.half_lt_self hr1_pos.ne'
    have hq_rad : (r2 : ENNReal) ≤ q.radius := by
      have hsum_r2 : Summable (fun d : ℕ => p d (fun _ => (r2 : ℂ) • z)) := by
        have hmem : (r2 : ℂ) • z ∈ Metric.eball (0 : ι → ℂ) r := by
          rw [Metric.mem_eball, edist_zero_right]
          exact hr1_bound (r2 : ℂ) (by simpa using hr2_lt)
        exact (hp.hasSum hmem).summable
      have htend : Filter.Tendsto (fun d : ℕ => ‖q d‖ * (r2 : ℝ) ^ d) Filter.atTop (nhds 0) := by
        have hnorm_eq : ∀ d : ℕ, ‖q d‖ * (r2 : ℝ) ^ d = ‖p d (fun _ => (r2 : ℂ) • z)‖ := by
          intro d
          rw [← hq_apply d (r2 : ℂ)]
          simp only [q, ContinuousMultilinearMap.norm_mkPiRing,
            ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const,
            smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg r2.coe_nonneg, mul_comm]
        simp_rw [hnorm_eq]
        simpa using hsum_r2.tendsto_atTop_zero.norm
      exact q.le_radius_of_tendsto htend
    have hg_small : HasFPowerSeriesOnBall g q 0 r2 :=
      { r_le := hq_rad
        r_pos := ENNReal.coe_pos.mpr hr2_pos
        hasSum := by
          intro t ht
          rw [Metric.mem_eball, edist_zero_right] at ht
          have ht_lt : ‖t‖₊ < r1 := lt_trans (ENNReal.coe_lt_coe.mp ht) hr2_lt
          have hmem : t • z ∈ Metric.eball (0 : ι → ℂ) r := by
            rw [Metric.mem_eball, edist_zero_right]
            exact hr1_bound t ht_lt
          have hs := hp.hasSum hmem
          simpa [g, hq_apply] using hs }
    have hseries_eq : cauchyPowerSeries g 0 lamNN = q :=
      hg_cauchy.hasFPowerSeriesAt.eq_formalMultilinearSeries hg_small.hasFPowerSeriesAt
    constructor
    · have h1_mem : (1 : ℂ) ∈ Metric.eball (0 : ℂ) lamNN := by
        rw [Metric.mem_eball, edist_zero_right]
        exact_mod_cast hlamMid_gt1
      have hs := hg_cauchy.hasSum h1_mem
      rw [hseries_eq] at hs
      simpa [g, hq_apply] using hs
    · intro d
      have hnorm_q : ‖p d (fun _ => z)‖ = ‖cauchyPowerSeries g 0 lamNN d‖ := by
        rw [hseries_eq]
        simp [q]
      rw [hnorm_q]
      have hcle := norm_cauchyPowerSeries_le g 0 lamMid d
      have hint_le : ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap 0 lamMid θ)‖ ≤
          (2 * Real.pi) * M0 := by
        have hcont : Continuous (fun θ : ℝ => ‖g (circleMap 0 lamMid θ)‖) := by
          have hcm : Continuous (circleMap (0 : ℂ) lamMid) := continuous_circleMap 0 lamMid
          have hmaps : ∀ θ : ℝ, circleMap (0 : ℂ) lamMid θ ∈ Metric.closedBall (0 : ℂ) lamMid := by
            intro θ
            rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos hlamMid_pos]
          have hcomp : Continuous (fun θ : ℝ => g (circleMap 0 lamMid θ)) :=
            continuousOn_univ.mp
              (hg_diff.continuousOn.comp hcm.continuousOn fun θ _ => hmaps θ)
          exact hcomp.norm
        have hle_pt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖g (circleMap 0 lamMid θ)‖ ≤ M0 := by
          intro θ _
          apply hM0_bound
          apply hg_maps
          rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos hlamMid_pos]
        calc ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap 0 lamMid θ)‖
            ≤ ∫ _θ : ℝ in (0 : ℝ)..2 * Real.pi, M0 :=
              intervalIntegral.integral_mono_on (by positivity) (hcont.intervalIntegrable _ _)
                intervalIntegrable_const hle_pt
          _ = (2 * Real.pi) * M0 := by simp
      have hpi2 : (0 : ℝ) < 2 * Real.pi := by positivity
      calc ‖cauchyPowerSeries g 0 lamMid d‖
          ≤ ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap 0 lamMid θ)‖) *
              |lamMid|⁻¹ ^ d := hcle
        _ ≤ ((2 * Real.pi)⁻¹ * ((2 * Real.pi) * M0)) * |lamMid|⁻¹ ^ d := by
              gcongr
        _ = M0 * (lamMid⁻¹) ^ d := by
              rw [abs_of_pos hlamMid_pos, inv_mul_cancel_left₀ hpi2.ne']
  have hinv_lt1 : lamMid⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlamMid_gt1
  have hinv_nonneg : 0 ≤ lamMid⁻¹ := by positivity
  have h1m_pos : 0 < 1 - lamMid⁻¹ := sub_pos.mpr hinv_lt1
  have htend_geo : Filter.Tendsto (fun D : ℕ => M0 * (lamMid⁻¹ ^ D / (1 - lamMid⁻¹)))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun D : ℕ => (lamMid⁻¹) ^ D) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt1
    simpa using (tendsto_const_nhds (x := M0)).mul (h0.div_const (1 - lamMid⁻¹))
  obtain ⟨D, hD⟩ := Metric.tendsto_atTop.mp htend_geo ε hε
  let D' : ℕ := max D 1
  have hD'_ge1 : 1 ≤ D' := le_max_right D 1
  have hD'_bound : M0 * (lamMid⁻¹ ^ D' / (1 - lamMid⁻¹)) < ε := by
    have hD_le : D ≤ D' := le_max_left D 1
    have hpow : lamMid⁻¹ ^ D' ≤ lamMid⁻¹ ^ D := pow_le_pow_of_le_one hinv_nonneg hinv_lt1.le hD_le
    have hlt : M0 * (lamMid⁻¹ ^ D / (1 - lamMid⁻¹)) < ε := by
      have h1 := hD D le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1
    calc M0 * (lamMid⁻¹ ^ D' / (1 - lamMid⁻¹))
        ≤ M0 * (lamMid⁻¹ ^ D / (1 - lamMid⁻¹)) := by gcongr
      _ < ε := hlt
  let P : MvPolynomial ι ℂ := ∑ d ∈ Finset.range D', homogPolyOfMultilinear (p d)
  refine ⟨P, ?_, ?_⟩
  · -- P.coeff 0 = f 0
    simp only [P, MvPolynomial.coeff_sum]
    have h0mem : 0 ∈ Finset.range D' := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 0]
    · rw [coeff_zero_homogPolyOfMultilinear_zero, hp0]
    · intro d _ hd0
      exact coeff_zero_homogPolyOfMultilinear (Nat.pos_of_ne_zero hd0) (p d)
    · intro hnot; exact absurd h0mem hnot
  · -- Uniform error bound on closedPolydisk R
    intro z hz
    obtain ⟨hsum, hdecay⟩ := hradial z hz
    have heval : MvPolynomial.eval z P = ∑ d ∈ Finset.range D', p d (fun _ => z) := by
      simp only [P, map_sum, eval_homogPolyOfMultilinear]
    rw [heval]
    have hdiff : f z - ∑ d ∈ Finset.range D', p d (fun _ => z) =
        ∑' k : ℕ, p (k + D') (fun _ => z) := by
      have := hsum.summable.sum_add_tsum_nat_add D'
      rw [hsum.tsum_eq] at this
      exact (eq_sub_of_add_eq' this).symm
    rw [hdiff]
    have hsum_shift : Summable (fun k : ℕ => p (k + D') (fun _ => z)) :=
      hsum.summable.comp_injective (add_left_injective D')
    have hsum_geo : Summable (fun k : ℕ => M0 * (lamMid⁻¹) ^ (k + D')) := by
      have hrew : (fun k : ℕ => M0 * (lamMid⁻¹) ^ (k + D')) =
          (fun k : ℕ => (M0 * (lamMid⁻¹) ^ D') * (lamMid⁻¹) ^ k) := by
        funext k; rw [pow_add]; ring
      rw [hrew]
      exact (summable_geometric_of_lt_one hinv_nonneg hinv_lt1).mul_left _
    have htsum_geo : ∑' k : ℕ, M0 * (lamMid⁻¹) ^ (k + D') =
        M0 * (lamMid⁻¹ ^ D' / (1 - lamMid⁻¹)) := by
      have hrew : (fun k : ℕ => M0 * (lamMid⁻¹) ^ (k + D')) =
          (fun k : ℕ => (M0 * (lamMid⁻¹) ^ D') * (lamMid⁻¹) ^ k) := by
        funext k; rw [pow_add]; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hinv_nonneg hinv_lt1]
      ring
    calc ‖∑' k : ℕ, p (k + D') (fun _ => z)‖
        ≤ ∑' k : ℕ, ‖p (k + D') (fun _ => z)‖ := norm_tsum_le_tsum_norm hsum_shift.norm
      _ ≤ ∑' k : ℕ, M0 * (lamMid⁻¹) ^ (k + D') :=
          hsum_shift.norm.tsum_le_tsum (fun k => hdecay (k + D')) hsum_geo
      _ = M0 * (lamMid⁻¹ ^ D' / (1 - lamMid⁻¹)) := htsum_geo
      _ < ε := hD'_bound

/-- Symmetric matrix polydisk Taylor approximation (lines 4345–4346 & 4468–4470):
if `F : (ι → ℂ) → Matrix (Fin m) (Fin m) ℂ` is entrywise complex analytic on an open
neighborhood `U` of `closedPolydisk R` and symmetric (`(F z)ᵀ = F z`), then for every `ε > 0`
there is a symmetric polynomial matrix `P : Matrix (Fin m) (Fin m) (MvPolynomial ι ℂ)`
(`Pᵀ = P`) approximating `F` uniformly within `ε` in L2 operator norm on `closedPolydisk R`,
with `(P i j).coeff 0 = (F 0) i j`. -/
theorem polydisk_taylor_approx_symm_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {R : ι → ℝ} (hR : ∀ i, 0 < R i) {U : Set (ι → ℂ)} (hU : IsOpen U)
    (hsub : closedPolydisk R ⊆ U)
    {F : (ι → ℂ) → Matrix (Fin m) (Fin m) ℂ}
    (hF_an : ∀ i j : Fin m, AnalyticOnNhd ℂ (fun z => F z i j) U)
    (hF_sym : ∀ z ∈ U, (F z)ᵀ = F z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Matrix (Fin m) (Fin m) (MvPolynomial ι ℂ),
      Pᵀ = P ∧
      (∀ i j, (P i j).coeff 0 = F 0 i j) ∧
      ∀ z ∈ closedPolydisk R, ‖F z - Matrix.of (fun i j => MvPolynomial.eval z (P i j))‖ < ε := by
  let δ : ℝ := ε / ((m : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hexists : ∀ i j : Fin m, ∃ Q : MvPolynomial ι ℂ,
      Q.coeff 0 = F 0 i j ∧ ∀ z ∈ closedPolydisk R, ‖F z i j - MvPolynomial.eval z Q‖ < δ :=
    fun i j => polydisk_taylor_approx hR hU hsub (hF_an i j) hδ
  choose Q hQ0 hQerr using hexists
  -- Symmetrize: P i j = (1/2) (Q i j + Q j i)
  let P : Matrix (Fin m) (Fin m) (MvPolynomial ι ℂ) :=
    Matrix.of fun i j => MvPolynomial.C (2 : ℂ)⁻¹ * (Q i j + Q j i)
  have hPsym : Pᵀ = P := by
    ext i j; simp [P, add_comm]
  have hF0sym : ∀ i j, F 0 j i = F 0 i j := fun i j => by
    have h0U : (0 : ι → ℂ) ∈ U := hsub (zero_mem_closedPolydisk fun r => (hR r).le)
    have := congr_fun (congr_fun (hF_sym 0 h0U) i) j
    simpa [Matrix.transpose_apply] using this
  have hP0 : ∀ i j, (P i j).coeff 0 = F 0 i j := by
    intro i j
    simp only [P, Matrix.of_apply, MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hQ0, hF0sym i j]
    ring
  refine ⟨P, hPsym, hP0, ?_⟩
  intro z hz
  have hFsym_z : ∀ i j, F z j i = F z i j := fun i j => by
    have := congr_fun (congr_fun (hF_sym z (hsub hz)) i) j
    simpa [Matrix.transpose_apply] using this
  let E : Matrix (Fin m) (Fin m) ℂ := F z - Matrix.of (fun i j => MvPolynomial.eval z (P i j))
  have hE_entry : ∀ i j, ‖E i j‖ < δ := by
    intro i j
    have hrew : E i j = (2 : ℂ)⁻¹ * ((F z i j - MvPolynomial.eval z (Q i j)) +
        (F z j i - MvPolynomial.eval z (Q j i))) := by
      simp only [E, P, Matrix.sub_apply, Matrix.of_apply, map_mul, map_add, MvPolynomial.eval_C,
        hFsym_z i j]
      ring
    rw [hrew, norm_mul, norm_inv, Complex.norm_ofNat]
    have htri := norm_add_le (F z i j - MvPolynomial.eval z (Q i j))
      (F z j i - MvPolynomial.eval z (Q j i))
    have h1 := hQerr i j z hz
    have h2 := hQerr j i z hz
    linarith
  -- Bound L2 operator norm by Frobenius norm ≤ m * δ < (m + 1) * δ = ε
  have hnorm_le : ‖E‖ ≤ (m : ℝ) * δ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) E x‖ ^ 2 ≤ ((m : ℝ) * δ * ‖x‖) ^ 2 := by
      have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) E x‖ ^ 2 = vecNormSq (E *ᵥ WithLp.ofLp x) := by
        rw [vecNormSq_eq_norm_sq_toLp]; rfl
      rw [h1]
      have hx2 : vecNormSq (WithLp.ofLp x) = ‖x‖ ^ 2 := vecNormSq_eq_norm_sq_toLp _
      calc vecNormSq (E *ᵥ WithLp.ofLp x)
          = ∑ i : Fin m, ‖∑ j : Fin m, E i j * WithLp.ofLp x j‖ ^ 2 := rfl
        _ ≤ ∑ i : Fin m, (∑ j : Fin m, ‖E i j‖ ^ 2) * vecNormSq (WithLp.ofLp x) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hcs := norm_dotProduct_le_sqrt_mul (fun j => E i j) (WithLp.ofLp x)
            have hsqcs := pow_le_pow_left₀ (norm_nonneg _) hcs 2
            rw [mul_pow, Real.sq_sqrt (vecNormSq_nonneg _), Real.sq_sqrt (vecNormSq_nonneg _)] at hsqcs
            exact hsqcs
        _ ≤ ∑ _i : Fin m, ((m : ℝ) * δ ^ 2) * vecNormSq (WithLp.ofLp x) := by
            refine Finset.sum_le_sum fun i _ => ?_
            refine mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg _)
            calc ∑ j : Fin m, ‖E i j‖ ^ 2
                ≤ ∑ _j : Fin m, δ ^ 2 :=
                  Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hE_entry i j).le 2
              _ = (m : ℝ) * δ ^ 2 := by simp [Finset.sum_const]
        _ = ((m : ℝ) * δ * ‖x‖) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hx2]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  calc ‖E‖ ≤ (m : ℝ) * δ := hnorm_le
    _ < ((m : ℝ) + 1) * δ := by nlinarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-! ### Density of `p`-Integral Combinations in `ℂ` and Support-Preserving Coefficient Approximation -/

/-- Rational numbers with denominator coprime to a prime `p` are dense in `ℝ` (line 4344). -/
lemma dense_rat_prime_to_p {p : ℕ} (hp : p.Prime) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, ¬ p ∣ q.den ∧ |(q : ℝ) - x| < ε := by
  have hbase_gt1 : (1 : ℝ) < ((p + 1 : ℕ) : ℝ) := by
    have : 2 ≤ p := hp.two_le
    exact_mod_cast (by omega : 1 < p + 1)
  have htend : Filter.Tendsto (fun k : ℕ => (((p + 1 : ℕ) : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hbase_gt1)
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp htend ε hε
  have hk_lt : (((p + 1 : ℕ) : ℝ)⁻¹) ^ k < ε := by
    have h1 := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1
  let B : ℕ := (p + 1) ^ k
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  let n : ℤ := ⌊x * (B : ℝ)⌋
  let q : ℚ := (n : ℚ) / (B : ℚ)
  refine ⟨q, ?_, ?_⟩
  · -- p does not divide q.den because q.den ∣ B = (p + 1)^k and gcd(p, p + 1) = 1
    have hcop1 : Nat.Coprime p (p + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right p)
    have hcopB : Nat.Coprime p B := hcop1.pow_right k
    have hdvd : q.den ∣ B := by
      have hqB : q * (B : ℚ) = (n : ℚ) := div_mul_cancel₀ (n : ℚ) (by exact_mod_cast (by positivity : B ≠ 0))
      have h1 : (q.num : ℚ) * (B : ℚ) = (n : ℚ) * (q.den : ℚ) := by
        have := Rat.mul_den_eq_num q
        linear_combination (B : ℚ) * this.symm + (q.den : ℚ) * hqB
      have h1z : q.num * (B : ℤ) = n * (q.den : ℤ) := by exact_mod_cast h1
      have h1n : q.num.natAbs * B = n.natAbs * q.den := by
        have := congr_arg Int.natAbs h1z
        simpa [Int.natAbs_mul] using this
      exact q.reduced.symm.dvd_of_dvd_mul_left ⟨n.natAbs, by rw [h1n, mul_comm]⟩
    intro hp_dvd
    have hp_dvd_B : p ∣ B := dvd_trans hp_dvd hdvd
    have hp_dvd_1 : p ∣ 1 := hcopB.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hp_dvd_B
    exact hp.not_dvd_one hp_dvd_1
  · -- |(q : ℝ) - x| < 1 / B < ε
    have hq_real : (q : ℝ) = (n : ℝ) / (B : ℝ) := by simp [q]
    rw [hq_real]
    have hfl_le : (n : ℝ) ≤ x * (B : ℝ) := Int.floor_le (x * (B : ℝ))
    have hfl_lt : x * (B : ℝ) < (n : ℝ) + 1 := Int.lt_floor_add_one (x * (B : ℝ))
    have hdiff_abs : |(n : ℝ) / (B : ℝ) - x| < (B : ℝ)⁻¹ := by
      rw [abs_lt]
      constructor
      · have : -1 < (n : ℝ) - x * (B : ℝ) := by linarith
        have := (div_lt_div_iff_of_pos_right hB_pos).mpr this
        have hrew : ((n : ℝ) - x * (B : ℝ)) / (B : ℝ) = (n : ℝ) / (B : ℝ) - x := by
          field_simp [hB_pos.ne']
        rw [hrew, neg_div, one_div] at this
        linarith
      · have : (n : ℝ) - x * (B : ℝ) ≤ 0 := by linarith
        have := (div_le_div_iff_of_pos_right hB_pos).mpr this
        have hrew : ((n : ℝ) - x * (B : ℝ)) / (B : ℝ) = (n : ℝ) / (B : ℝ) - x := by
          field_simp [hB_pos.ne']
        rw [hrew, zero_div] at this
        linarith [inv_pos.mpr hB_pos]
    have hB_inv : (B : ℝ)⁻¹ = (((p + 1 : ℕ) : ℝ)⁻¹) ^ k := by
      simp [B, inv_pow]
    linarith

/-- For any nonreal `α ∈ ℂ` (e.g., an algebraic integer of a totally imaginary number field `E`
in the chosen embedding) and any rational prime `p`, the set of `ℤ_(p)`-linear combinations
`a + b α` (`a, b ∈ ℚ` with denominators prime to `p`) is dense in `ℂ` (lines 4341–4345). -/
theorem dense_int_loc_span_complex {p : ℕ} (hp : p.Prime) {α : ℂ} (hα : α.im ≠ 0) :
    Dense {z : ℂ | ∃ a b : ℚ, ¬ p ∣ a.den ∧ ¬ p ∣ b.den ∧ z = (a : ℂ) + (b : ℂ) * α} := by
  rw [Metric.dense_iff]
  intro z ε hε
  let y₀ : ℝ := z.im / α.im
  let x₀ : ℝ := z.re - y₀ * α.re
  have hdecomp : (x₀ : ℂ) + (y₀ : ℂ) * α = z := by
    apply Complex.ext
    · simp [x₀]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
        zero_add, add_zero, y₀]
      exact div_mul_cancel₀ z.im hα
  obtain ⟨a, ha_den, ha_err⟩ := dense_rat_prime_to_p hp x₀ (half_pos hε)
  have hε2 : 0 < ε / (2 * (‖α‖ + 1)) := by positivity
  obtain ⟨b, hb_den, hb_err⟩ := dense_rat_prime_to_p hp y₀ hε2
  refine ⟨(a : ℂ) + (b : ℂ) * α, ?_, ⟨a, b, ha_den, hb_den, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, ← hdecomp]
  have hdiff : ((a : ℂ) + (b : ℂ) * α) - ((x₀ : ℂ) + (y₀ : ℂ) * α) =
      (((a : ℝ) - x₀ : ℝ) : ℂ) + (((b : ℝ) - y₀ : ℝ) : ℂ) * α := by
    push_cast; ring
  rw [hdiff]
  calc ‖(((a : ℝ) - x₀ : ℝ) : ℂ) + (((b : ℝ) - y₀ : ℝ) : ℂ) * α‖
      ≤ ‖(((a : ℝ) - x₀ : ℝ) : ℂ)‖ + ‖(((b : ℝ) - y₀ : ℝ) : ℂ) * α‖ := norm_add_le _ _
    _ = |(a : ℝ) - x₀| + |(b : ℝ) - y₀| * ‖α‖ := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ < ε / 2 + (ε / (2 * (‖α‖ + 1))) * ‖α‖ := by
          have h1 : |(b : ℝ) - y₀| * ‖α‖ ≤ (ε / (2 * (‖α‖ + 1))) * ‖α‖ :=
            mul_le_mul_of_nonneg_right hb_err.le (norm_nonneg α)
          linarith
    _ ≤ ε / 2 + ε / 2 := by
          have h2 : (ε / (2 * (‖α‖ + 1))) * ‖α‖ ≤ ε / 2 := by
            have hle : ‖α‖ ≤ ‖α‖ + 1 := le_add_of_nonneg_right zero_le_one
            calc (ε / (2 * (‖α‖ + 1))) * ‖α‖
                ≤ (ε / (2 * (‖α‖ + 1))) * (‖α‖ + 1) :=
                  mul_le_mul_of_nonneg_left hle (by positivity)
              _ = ε / 2 := by field_simp [(by positivity : ‖α‖ + 1 ≠ 0)]
          linarith
    _ = ε := add_halves ε

/-- Support-preserving coefficient approximation on a closed polydisk (lines 4345–4346):
given any dense subset `S ⊆ ℂ` (e.g., `p`-integral elements of `E`), any polynomial `P`,
and any `ε > 0`, there is a polynomial `P'` whose nonzero coefficients all lie in `S`,
with `P'.support ⊆ P.support` (preserving every zero coefficient, zero constant term, and
monomial restriction), and uniformly within `ε` of `P` on `closedPolydisk R`. -/
theorem mvPoly_approx_dense_coeffs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set ℂ} (hS : Dense S) (P : MvPolynomial ι ℂ)
    {R : ι → ℝ} (hR : ∀ i, 0 ≤ R i) {ε : ℝ} (hε : 0 < ε) :
    ∃ P' : MvPolynomial ι ℂ,
      (∀ d ∈ P'.support, P'.coeff d ∈ S) ∧
      P'.support ⊆ P.support ∧
      ∀ z ∈ closedPolydisk R, ‖MvPolynomial.eval z P' - MvPolynomial.eval z P‖ < ε := by
  let N : ℕ := P.support.card
  let M : (ι →₀ ℕ) → ℝ := fun d => ∏ i : ι, (R i) ^ (d i)
  have hM_nonneg : ∀ d, 0 ≤ M d := fun d => Finset.prod_nonneg fun i _ => pow_nonneg (hR i) _
  let δ : (ι →₀ ℕ) → ℝ := fun d => ε / (((N : ℝ) + 1) * (M d + 1))
  have hδ_pos : ∀ d, 0 < δ d := fun d => by
    have := hM_nonneg d
    positivity
  have hpick : ∀ d : ι →₀ ℕ, ∃ c ∈ S, ‖c - P.coeff d‖ < δ d := by
    intro d
    obtain ⟨c, hc_ball, hcS⟩ := Metric.dense_iff.mp hS (P.coeff d) (δ d) (hδ_pos d)
    rw [Metric.mem_ball, dist_eq_norm] at hc_ball
    exact ⟨c, hcS, hc_ball⟩
  choose c hcS hcerr using hpick
  let P' : MvPolynomial ι ℂ := ∑ d ∈ P.support, MvPolynomial.monomial d (c d)
  have hP'_coeff : ∀ d : ι →₀ ℕ, P'.coeff d = if d ∈ P.support then c d else 0 := by
    intro d
    simp only [P', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' P.support d c]
  have hsupp_sub : P'.support ⊆ P.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, hP'_coeff] at hd
    by_contra hnot
    simp [hnot] at hd
  refine ⟨P', ?_, hsupp_sub, ?_⟩
  · intro d hd
    rw [hP'_coeff]
    simp only [hsupp_sub hd, ↓reduceIte]
    exact hcS d
  · intro z hz
    have heval : MvPolynomial.eval z P' - MvPolynomial.eval z P =
        ∑ d ∈ P.support, (c d - P.coeff d) * ∏ i : ι, (z i) ^ (d i) := by
      have h1 : MvPolynomial.eval z P' = ∑ d ∈ P.support, c d * ∏ i : ι, (z i) ^ (d i) := by
        rw [MvPolynomial.eval_eq' z P']
        rw [Finset.sum_subset hsupp_sub]
        · refine Finset.sum_congr rfl fun d hd => ?_
          rw [hP'_coeff]; simp [hd]
        · intro d _ hdnot
          rw [MvPolynomial.notMem_support_iff] at hdnot
          simp [hdnot]
      have h2 : MvPolynomial.eval z P = ∑ d ∈ P.support, P.coeff d * ∏ i : ι, (z i) ^ (d i) :=
        MvPolynomial.eval_eq' z P
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [heval]
    calc ‖∑ d ∈ P.support, (c d - P.coeff d) * ∏ i : ι, (z i) ^ (d i)‖
        ≤ ∑ d ∈ P.support, ‖(c d - P.coeff d) * ∏ i : ι, (z i) ^ (d i)‖ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ P.support, ε / ((N : ℝ) + 1) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [norm_mul, norm_prod]
          have hprod_le : ∏ i : ι, ‖z i ^ d i‖ ≤ M d := by
            simp_rw [norm_pow]
            exact Finset.prod_le_prod₀ (fun i _ => by positivity)
              fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hz i) (d i)
          calc ‖c d - P.coeff d‖ * ∏ i : ι, ‖z i ^ d i‖
              ≤ δ d * M d := mul_le_mul (hcerr d).le hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                (hδ_pos d).le
            _ ≤ δ d * (M d + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
                (hδ_pos d).le
            _ = ε / ((N : ℝ) + 1) := by
                have hMd1 : M d + 1 ≠ 0 := (by linarith [hM_nonneg d])
                simp only [δ]; field_simp [hMd1]
      _ = (N : ℝ) * (ε / ((N : ℝ) + 1)) := by simp [N, Finset.sum_const]
      _ < ((N : ℝ) + 1) * (ε / ((N : ℝ) + 1)) := by
          gcongr; linarith
      _ = ε := mul_div_cancel₀ ε (by positivity)

/-! ### Phase-Cancellation Multiplier `Φ(V, D) = 1 + (1 - D) P(V)` (`eq:A4-mult`) and Uniform Norm Estimate -/

lemma continuous_mvPoly_eval {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℂ) :
    Continuous (fun z : ι → ℂ => MvPolynomial.eval z P) := by
  have heq : (fun z : ι → ℂ => MvPolynomial.eval z P) =
      fun z => ∑ d ∈ P.support, P.coeff d * ∏ i : ι, (z i) ^ (d i) :=
    funext fun z => MvPolynomial.eval_eq' z P
  rw [heq]
  refine continuous_finsetSum _ fun d _ => continuous_const.mul ?_
  exact continuous_finsetProd _ fun i _ => (continuous_apply i).pow (d i)

/-- Phase-cancellation multiplier `Φ(V, D) = 1 + (1 - D) P(V)` (`eq:A4-mult`, line 4329). -/
def phaseMultiplier {ι : Type*} (P : MvPolynomial ι ℂ) (V : ι → ℂ) (D : ℂ) : ℂ :=
  1 + (1 - D) * MvPolynomial.eval V P

@[simp]
lemma phaseMultiplier_at_one {ι : Type*} (P : MvPolynomial ι ℂ) (V : ι → ℂ) :
    phaseMultiplier P V 1 = 1 := by
  simp [phaseMultiplier]

/-- Existence of a phase-cancellation polynomial `P` with zero constant term such that
`log ‖Φ(V, D)‖` uniformly approximates `-Re(H(V)) / 2` on `closedPolydisk R` for all
sufficiently small `‖D‖ ≤ e^{-M}` (lines 4324–4338). -/
theorem exists_phaseMultiplier_approx {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ι → ℝ} (hR : ∀ i, 0 < R i) {U : Set (ι → ℂ)} (hU : IsOpen U)
    (hsub : closedPolydisk R ⊆ U) {H : (ι → ℂ) → ℂ} (hH : AnalyticOnNhd ℂ H U)
    (hH0 : H 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : MvPolynomial ι ℂ) (M₀ : ℝ),
      P.coeff 0 = 0 ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ V ∈ closedPolydisk R, ∀ D : ℂ, ‖D‖ ≤ Real.exp (-M) →
        phaseMultiplier P V D ≠ 0 ∧
        |Real.log ‖phaseMultiplier P V D‖ - (-(H V).re / 2)| < ε := by
  -- Define target analytic function g(V) = exp(-H(V)/2) - 1, with g(0) = 0
  let E : (ι → ℂ) → ℂ := fun V => Complex.exp (-H V / 2)
  let g : (ι → ℂ) → ℂ := fun V => E V - 1
  have hE_an : AnalyticOnNhd ℂ E U := by
    intro V hV
    have h1 : AnalyticAt ℂ (fun W => -H W / 2) V := ((hH V hV).neg).div analyticAt_const (by norm_num)
    exact h1.cexp
  have hg_an : AnalyticOnNhd ℂ g U := fun V hV => (hE_an V hV).sub analyticAt_const
  have hg0 : g 0 = 0 := by simp [g, E, hH0]
  -- E is continuous and nonvanishing on compact closedPolydisk R, hence bounded below by c > 0
  have hne_pd : (closedPolydisk R).Nonempty := ⟨0, zero_mem_closedPolydisk fun i => (hR i).le⟩
  have hE_cont : ContinuousOn (fun V => ‖E V‖) (closedPolydisk R) :=
    (hE_an.continuousOn.mono hsub).norm
  obtain ⟨V₀, hV₀, hV₀_min⟩ := (isCompact_closedPolydisk R).exists_isMinOn hne_pd hE_cont
  let c : ℝ := ‖E V₀‖
  have hc_pos : 0 < c := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hc_le : ∀ V ∈ closedPolydisk R, c ≤ ‖E V‖ := fun V hV => hV₀_min hV
  -- Choose η > 0 so that |r - 1| < η implies |log r| < ε
  let η : ℝ := min (1 / 2) ((1 - Real.exp (-ε)) / 2)
  have hη_pos : 0 < η := by
    refine lt_min (by norm_num) ?_
    have : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)
    linarith
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_lt1 : η < 1 := by linarith
  have hlog_bound : ∀ r : ℝ, |r - 1| < η → |Real.log r| < ε := by
    intro r hr
    have hlow : 1 - η < r := by linarith [(abs_lt.mp hr).1]
    have hhigh : r < 1 + η := by linarith [(abs_lt.mp hr).2]
    have hr_pos : 0 < r := by linarith
    have hexp_neg : Real.exp (-ε) < 1 - η := by
      have h1 : η ≤ (1 - Real.exp (-ε)) / 2 := min_le_right _ _
      have h2 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)
      linarith
    have hexp_pos : 1 + η < Real.exp ε := by
      have hprod_lt : (1 + η) * Real.exp (-ε) < 1 := by
        have h1 : (1 + η) * Real.exp (-ε) < (1 + η) * (1 - η) :=
          mul_lt_mul_of_pos_left hexp_neg (by linarith)
        have h2 : (1 + η) * (1 - η) < 1 := by nlinarith
        exact lt_trans h1 h2
      have hmul := mul_lt_mul_of_pos_right hprod_lt (Real.exp_pos ε)
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
      exact hmul
    rw [abs_lt]
    constructor
    · have := Real.log_lt_log (Real.exp_pos (-ε)) (lt_trans hexp_neg hlow)
      rwa [Real.log_exp] at this
    · have := Real.log_lt_log hr_pos (lt_trans hhigh hexp_pos)
      rwa [Real.log_exp] at this
  have hδ1 : 0 < c * η / 2 := by positivity
  obtain ⟨P, hP0, hPerr⟩ := polydisk_taylor_approx hR hU hsub hg_an hδ1
  rw [hg0] at hP0
  have hPcont : ContinuousOn (fun V => MvPolynomial.eval V P) (closedPolydisk R) :=
    (continuous_mvPoly_eval P).continuousOn
  obtain ⟨B, hB_bound⟩ := (isCompact_closedPolydisk R).exists_bound_of_continuousOn hPcont
  let B0 : ℝ := max B 0 + 1
  have hB0_pos : 0 < B0 := by positivity
  let M₀ : ℝ := -Real.log (c * η / (2 * B0))
  refine ⟨P, M₀, hP0, ?_⟩
  intro M hM V hV D hD
  have hD_bound : ‖D‖ * ‖MvPolynomial.eval V P‖ < c * η / 2 := by
    have hP_le : ‖MvPolynomial.eval V P‖ < B0 := by
      have := hB_bound V hV
      have : B ≤ max B 0 := le_max_left _ _
      linarith
    have hexp_le : Real.exp (-M) ≤ c * η / (2 * B0) := by
      calc Real.exp (-M) ≤ Real.exp (-M₀) := Real.exp_le_exp.mpr (by linarith)
        _ = c * η / (2 * B0) := by
            dsimp only [M₀]
            rw [neg_neg, Real.exp_log (by positivity)]
    have hD_le : ‖D‖ ≤ c * η / (2 * B0) := hD.trans hexp_le
    calc ‖D‖ * ‖MvPolynomial.eval V P‖
        ≤ (c * η / (2 * B0)) * ‖MvPolynomial.eval V P‖ :=
          mul_le_mul_of_nonneg_right hD_le (norm_nonneg _)
      _ < (c * η / (2 * B0)) * B0 := mul_lt_mul_of_pos_left hP_le (by positivity)
      _ = c * η / 2 := by field_simp [hB0_pos.ne']
  have hphi_diff : ‖phaseMultiplier P V D - E V‖ < c * η := by
    have hrew : phaseMultiplier P V D - E V =
        (MvPolynomial.eval V P - g V) - D * MvPolynomial.eval V P := by
      simp only [phaseMultiplier, g]; ring
    rw [hrew]
    have h1 : ‖MvPolynomial.eval V P - g V‖ < c * η / 2 := by
      rw [norm_sub_rev]; exact hPerr V hV
    calc ‖(MvPolynomial.eval V P - g V) - D * MvPolynomial.eval V P‖
        ≤ ‖MvPolynomial.eval V P - g V‖ + ‖D * MvPolynomial.eval V P‖ := norm_sub_le _ _
      _ = ‖MvPolynomial.eval V P - g V‖ + ‖D‖ * ‖MvPolynomial.eval V P‖ := by rw [norm_mul]
      _ < c * η / 2 + c * η / 2 := add_lt_add h1 hD_bound
      _ = c * η := add_halves _
  have hEV_pos : 0 < ‖E V‖ := lt_of_lt_of_le hc_pos (hc_le V hV)
  have hratio : |‖phaseMultiplier P V D‖ / ‖E V‖ - 1| < η := by
    have habs : |‖phaseMultiplier P V D‖ - ‖E V‖| < ‖E V‖ * η := by
      calc |‖phaseMultiplier P V D‖ - ‖E V‖|
          ≤ ‖phaseMultiplier P V D - E V‖ := abs_norm_sub_norm_le _ _
        _ < c * η := hphi_diff
        _ ≤ ‖E V‖ * η := mul_le_mul_of_nonneg_right (hc_le V hV) hη_pos.le
    have hrew : ‖phaseMultiplier P V D‖ / ‖E V‖ - 1 = (‖phaseMultiplier P V D‖ - ‖E V‖) / ‖E V‖ := by
      field_simp [hEV_pos.ne']
    rw [hrew, abs_div, abs_of_pos hEV_pos, div_lt_iff₀ hEV_pos]
    linarith
  have hphi_ne : phaseMultiplier P V D ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_div, zero_sub, abs_neg, abs_one] at hratio
    linarith
  refine ⟨hphi_ne, ?_⟩
  have hlogE : Real.log ‖E V‖ = -(H V).re / 2 := by
    simp only [E, Complex.norm_exp, Real.log_exp]
    have hre : (-H V / 2).re = -(H V).re / 2 := by
      rw [div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, mul_comm,
        Complex.re_ofReal_mul, Complex.neg_re]
      ring
    exact hre
  have hlog_sub : Real.log ‖phaseMultiplier P V D‖ - (-(H V).re / 2) =
      Real.log (‖phaseMultiplier P V D‖ / ‖E V‖) := by
    rw [← hlogE, Real.log_div (norm_ne_zero_iff.mpr hphi_ne) hEV_pos.ne']
  rw [hlog_sub]
  exact hlog_bound _ hratio

/-- Uniform deformed norm estimate (`lem:A4` Part (i), lines 4493–4515):
if `y, Z, Φ` satisfy `‖e^{-2C₀} Z‖_op < 1`, `Zᵀ = Z`, and
`(1/2) Q_{e^{-2C₀} Z}(e^{-C₀} y) + log ‖Φ‖ ≤ (1/2) (Q_{Ξ_tar}(W_tar) - Re(H)) + η / 3`,
then for all sufficiently large `b ≥ 2` (explicitly `4 m log b / b ≤ η / 3`), the penalized
log Frobenius norm of the deformed array `(Φ^b A_k(y, Z))_{0 ≤ k_i < b^2}` is at most
`(b / 2) (Q_{Ξ_tar}(W_tar) - Re(H)) + (2 b η / 3)`. -/
theorem uniform_deformed_norm_estimate {m : ℕ} (C₀ : ℝ) {b : ℕ} (hb : 2 ≤ b)
    (y : Fin m → ℂ) {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : Zᵀ = Z)
    (hΞ : ‖((Real.exp (-2 * C₀) : ℝ) : ℂ) • Z‖ < 1)
    {Φ : ℂ} (hΦ : Φ ≠ 0)
    (Qtar Hre η : ℝ)
    (happrox : quadForm (((Real.exp (-2 * C₀) : ℝ) : ℂ) • Z) (((Real.exp (-C₀) : ℝ) : ℂ) • y) / 2 +
        Real.log ‖Φ‖ ≤ (Qtar - Hre) / 2 + η / 3)
    (hb_large : 4 * (m : ℝ) * Real.log (b : ℝ) ≤ (b : ℝ) * η / 3) :
    Real.log (Real.sqrt (∑ k : Fin m → Fin (b ^ 2),
      ‖Φ ^ b * penalizedHermiteEntry C₀ b y Z (fun i => (k i).val)‖ ^ 2)) ≤
      (b : ℝ) / 2 * (Qtar - Hre) + 2 * (b : ℝ) * η / 3 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hΦ_pos : 0 < ‖Φ‖ := norm_pos_iff.mpr hΦ
  have hnorm_factor :
      Real.sqrt (∑ k : Fin m → Fin (b ^ 2),
        ‖Φ ^ b * penalizedHermiteEntry C₀ b y Z (fun i => (k i).val)‖ ^ 2) =
      ‖Φ‖ ^ b * Real.sqrt (∑ k : Fin m → Fin (b ^ 2),
        ‖penalizedHermiteEntry C₀ b y Z (fun i => (k i).val)‖ ^ 2) := by
    have hsum_eq :
        ∑ k : Fin m → Fin (b ^ 2),
          ‖Φ ^ b * penalizedHermiteEntry C₀ b y Z (fun i => (k i).val)‖ ^ 2 =
        (‖Φ‖ ^ b) ^ 2 * ∑ k : Fin m → Fin (b ^ 2),
          ‖penalizedHermiteEntry C₀ b y Z (fun i => (k i).val)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [norm_mul, norm_pow, mul_pow]
    rw [hsum_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hΦ_pos.le b)]
  have hsum_pos :
      0 < ∑ k : Fin m → Fin (b ^ 2),
        ‖penalizedHermiteEntry C₀ b y Z (fun i => (k i).val)‖ ^ 2 := by
    let k0 : Fin m → Fin (b ^ 2) := fun _ => ⟨0, by positivity⟩
    have h0 : 0 < ‖penalizedHermiteEntry C₀ b y Z (fun i => (k0 i).val)‖ ^ 2 := by
      have hfn : (fun i : Fin m => (k0 i).val) = 0 := rfl
      rw [hfn]
      simp [penalizedHermiteEntry, hermiteArray_zero_index]
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (f := fun k : Fin m → Fin (b ^ 2) =>
        ‖penalizedHermiteEntry C₀ b y Z (fun i => (k i).val)‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ k0))
  rw [hnorm_factor, Real.log_mul (pow_pos hΦ_pos b).ne' (Real.sqrt_pos.mpr hsum_pos).ne',
    Real.log_pow]
  have hA4 := penalized_frobenius_log_norm_le C₀ hb y hZ hΞ
  have hmul : (b : ℝ) * (quadForm (((Real.exp (-2 * C₀) : ℝ) : ℂ) • Z)
      (((Real.exp (-C₀) : ℝ) : ℂ) • y) / 2 + Real.log ‖Φ‖) ≤
      (b : ℝ) * ((Qtar - Hre) / 2 + η / 3) :=
    mul_le_mul_of_nonneg_left happrox hb_pos.le
  linarith

end TwoBand.Archimedean
