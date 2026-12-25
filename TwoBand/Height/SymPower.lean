import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import OAI.NumberTheory.Beal.Jets.FontaineBase
import OAI.NumberTheory.Beal.Jets.Prism
import OAI.NumberTheory.Beal.Jets.PrismSeparation
import OAI.NumberTheory.Beal.Jets.PrismTensor

/-!
# Symmetric Powers and Transfer of the Volume Bound (`spectral-main.tex` §9.1)

Formalizes Section 9.1 of `spectral-main.tex`:
1. Monomial flags `λ^i μ^{n-i}` in `Sym^n(E^2)`, Dynkin index `J(n) = n(n+1)(n+2)/6`,
   order arithmetic `q_i = n t + a (i - n/2)`, mean/sum/weighted/pairing identities,
   local pivot-step identity, and Galois-orbit stability.
2. `SL₂`-action `symPowMat n M` on `Sym^n(R^2)` over any commutative ring `R`:
   explicit binomial expansion, ring-homomorphism functoriality, multiplicativity
   `symPowMat n (M₁ * M₂) = symPowMat n M₁ * symPowMat n M₂`, determinant
   `det (symPowMat n M) = (det M)^(n(n+1)/2)`, triangular divisibility (`lem:E2sym`),
   and column-factor induction.
3. Simultaneous layers (`lem:E2layers`) and change of coefficients / different cancellation
   (`lem:E2base`) directly over the compiled Fontaine prism `F.R K = F.A ⊗_ℤ 𝓞 K`:
   embedding matrix determinant `ν_p(det U) = e δ_p / 2`, parameter ratio
   `ξ_s = w_{s,σ} η_{s,σ}` with exact Galois-symmetric valuation `ν_p(ev(w_{s,σ})) = δ_p`,
   joint layer matrix determinant `e (j + 1/2) δ_p`, summed colength `e q_i^2 δ_p / 2`,
   and the global different–discriminant identity `∑_p δ_p = (log |disc K|) / e`.
4. Archimedean quotient Hermitian metric on `Sym^n(ℂ^2)` induced from `(ℂ^2)^{⊗ n}`:
   Cauchy–Schwarz optimality of the weight-average tensor representative giving norm
   `C(n, i)^{-1/2}`, `U(2)`-isometry of `symPowMat n U`, exact Gram–Schmidt decomposition
   and log-lengths `(2i - n) log ‖λ‖ - (1/2) log C(n, i)` (`eq:E2:GS`), and the volume
   and height identities (`eq:E2:heights`: `G_sym`, `L_∞ - e Δ_sym G_sym`, `S_v = J w_v h(α_v)`).
5. Packet presentation errors (`def:E2presentation`), multiset order preservation,
   weighted frame specialization (`cor:Dframe`), common-profile scaling (`eq:E2:common`),
   and the complete transfer theorem (`prop:E2transfer`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Height

open scoped BigOperators Classical Matrix

/-! ## Section 1: Monomial Flags, Order Arithmetic, and the Dynkin Index `J(n)` -/

section DynkinAndOrders

/-- Dimension `r = n + 1` of the symmetric power `Sym^n(E^2)`. -/
def symRank (n : ℕ) : ℕ := n + 1

/-- The Dynkin index `J(n) = n(n+1)(n+2)/6` of `Sym^n(ℂ^2)` as an `sl₂`-module. -/
def dynkinIndex (n : ℕ) : ℕ := n * (n + 1) * (n + 2) / 6

lemma six_dvd_mul_succ_mul_succ_succ (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : (k + 1) * (k + 2) * (k + 3) = k * (k + 1) * (k + 2) + 3 * ((k + 1) * (k + 2)) := by
      ring
    rw [hsplit]
    refine dvd_add ih ?_
    obtain ⟨m, hm⟩ := Nat.even_mul_succ_self (k + 1)
    refine ⟨m, ?_⟩
    have hm' : (k + 1) * (k + 2) = 2 * m := by
      simpa [two_mul] using hm
    linarith

lemma six_mul_dynkinIndex (n : ℕ) : 6 * dynkinIndex n = n * (n + 1) * (n + 2) :=
  Nat.mul_div_cancel' (six_dvd_mul_succ_mul_succ_succ n)

lemma dynkinIndex_cast_real (n : ℕ) :
    (dynkinIndex n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 6 := by
  have h : (6 : ℝ) * (dynkinIndex n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
    exact_mod_cast six_mul_dynkinIndex n
  linarith

lemma dynkinIndex_pos {n : ℕ} (hn : 0 < n) : 0 < dynkinIndex n := by
  have h6 := six_mul_dynkinIndex n
  have hprod : 6 ≤ n * (n + 1) * (n + 2) := by
    have h1 : 1 ≤ n := hn
    have h2 : 2 ≤ n + 1 := by omega
    have h3 : 3 ≤ n + 2 := by omega
    calc 6 = 1 * 2 * 3 := by norm_num
      _ ≤ n * (n + 1) * (n + 2) := by gcongr
  omega

lemma dynkinIndex_pos_real {n : ℕ} (hn : 0 < n) : (0 : ℝ) < (dynkinIndex n : ℝ) := by
  exact_mod_cast dynkinIndex_pos hn

lemma symTraceRatio_eq {n : ℕ} (hn : 0 < n) :
    ((symRank n : ℝ) * (n : ℝ) ^ 2) / (dynkinIndex n : ℝ) = 6 * (n : ℝ) / ((n : ℝ) + 2) := by
  rw [symRank, dynkinIndex_cast_real]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  push_cast
  field_simp

lemma symTraceRatio_lt_six {n : ℕ} (hn : 0 < n) :
    ((symRank n : ℝ) * (n : ℝ) ^ 2) / (dynkinIndex n : ℝ) < 6 := by
  rw [symTraceRatio_eq hn]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [div_lt_iff₀ (by linarith)]
  linarith

lemma sum_fin_val_real (n : ℕ) :
    ∑ i : Fin (n + 1), (i.val : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma sum_fin_val_sq_real (n : ℕ) :
    ∑ i : Fin (n + 1), (i.val : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma sum_centered_eq_zero (n : ℕ) :
    ∑ i : Fin (n + 1), (2 * (i.val : ℝ) - (n : ℝ)) = 0 := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_fin_val_real,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

lemma sum_half_centered_eq_zero (n : ℕ) :
    ∑ i : Fin (n + 1), ((i.val : ℝ) - (n : ℝ) / 2) = 0 := by
  have h := sum_centered_eq_zero n
  have h2 : ∑ i : Fin (n + 1), (2 * (i.val : ℝ) - (n : ℝ)) =
      2 * ∑ i : Fin (n + 1), ((i.val : ℝ) - (n : ℝ) / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- `J(n) = ∑_{i=0}^n i (2i - n)` (`spectral-main.tex` line 13802). -/
theorem sum_mul_centered_eq_dynkin (n : ℕ) :
    ∑ i : Fin (n + 1), (i.val : ℝ) * (2 * (i.val : ℝ) - (n : ℝ)) = (dynkinIndex n : ℝ) := by
  have hrew : ∑ i : Fin (n + 1), (i.val : ℝ) * (2 * (i.val : ℝ) - (n : ℝ)) =
      2 * ∑ i : Fin (n + 1), (i.val : ℝ) ^ 2 - (n : ℝ) * ∑ i : Fin (n + 1), (i.val : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hrew, sum_fin_val_sq_real, sum_fin_val_real, dynkinIndex_cast_real]
  ring

/-- `J(n) = 2 ∑_{i=0}^n (i - n/2)^2` (`spectral-main.tex` line 13803). -/
theorem two_mul_sum_sq_half_centered_eq_dynkin (n : ℕ) :
    2 * ∑ i : Fin (n + 1), ((i.val : ℝ) - (n : ℝ) / 2) ^ 2 = (dynkinIndex n : ℝ) := by
  have hrew : 2 * ∑ i : Fin (n + 1), ((i.val : ℝ) - (n : ℝ) / 2) ^ 2 =
      2 * ∑ i : Fin (n + 1), (i.val : ℝ) ^ 2
        - 2 * (n : ℝ) * ∑ i : Fin (n + 1), (i.val : ℝ)
        + ((n : ℝ) ^ 2 / 2) * ∑ _i : Fin (n + 1), (1 : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hrew, sum_fin_val_sq_real, sum_fin_val_real, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, dynkinIndex_cast_real]
  push_cast
  ring

theorem sum_sq_centered_eq_two_dynkin (n : ℕ) :
    ∑ i : Fin (n + 1), (2 * (i.val : ℝ) - (n : ℝ)) ^ 2 = 2 * (dynkinIndex n : ℝ) := by
  have h := two_mul_sum_sq_half_centered_eq_dynkin n
  have hrew : ∑ i : Fin (n + 1), (2 * (i.val : ℝ) - (n : ℝ)) ^ 2 =
      4 * ∑ i : Fin (n + 1), ((i.val : ℝ) - (n : ℝ) / 2) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- The monomial flag order `q_i = n t + a (i - n/2)` (`spectral-main.tex` eq. `E2:orders`). -/
def symOrder (n : ℕ) (t a : ℝ) (i : Fin (n + 1)) : ℝ :=
  (n : ℝ) * t + a * ((i.val : ℝ) - (n : ℝ) / 2)

/-- Exact nonnegative integer monomial flag order for even degree `n = 2 m` and `t ≥ a / 2`. -/
def symOrderNat (m t a : ℕ) (i : Fin (2 * m + 1)) : ℕ :=
  2 * m * t - m * a + a * i.val

lemma symOrderNat_cast {m t a : ℕ} (ht : a ≤ 2 * t) (i : Fin (2 * m + 1)) :
    (symOrderNat m t a i : ℝ) = symOrder (2 * m) (t : ℝ) (a : ℝ) i := by
  unfold symOrderNat symOrder
  have hle : m * a ≤ 2 * m * t := by nlinarith
  rw [Nat.cast_add, Nat.cast_sub hle]
  push_cast
  ring

lemma symOrderNat_mono {m t a : ℕ} {i j : Fin (2 * m + 1)} (hij : i ≤ j) :
    symOrderNat m t a i ≤ symOrderNat m t a j := by
  unfold symOrderNat
  have hij' : i.val ≤ j.val := hij
  gcongr

lemma symOrderNat_step {m t a : ℕ} (i : Fin (2 * m)) :
    symOrderNat m t a i.succ = symOrderNat m t a i.castSucc + a := by
  unfold symOrderNat
  simp only [Fin.val_succ, Fin.val_castSucc]
  ring

lemma symOrder_nonneg {n : ℕ} {t a : ℝ} (ha : 0 ≤ a) (ht : a / 2 ≤ t) (i : Fin (n + 1)) :
    0 ≤ symOrder n t a i := by
  unfold symOrder
  have hi : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma symOrder_rev (n : ℕ) (t a : ℝ) (i : Fin (n + 1)) :
    symOrder n t a i.rev = (n : ℝ) * t - a * ((i.val : ℝ) - (n : ℝ) / 2) := by
  unfold symOrder
  have hrev : (i.rev.val : ℝ) = (n : ℝ) - (i.val : ℝ) := by
    rw [Fin.val_rev]
    have hle : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
    have h1 : n + 1 - (i.val + 1) = n - i.val := by omega
    rw [h1, Nat.cast_sub hle]
  rw [hrev]
  ring

lemma symOrder_add_rev (n : ℕ) (t a : ℝ) (i : Fin (n + 1)) :
    symOrder n t a i + symOrder n t a i.rev = 2 * (n : ℝ) * t := by
  rw [symOrder_rev]
  unfold symOrder
  ring

/-- Sum of orders: `∑_{i=0}^n q_i = r n t` (`spectral-main.tex` line 13795). -/
theorem sum_symOrder (n : ℕ) (t a : ℝ) :
    ∑ i : Fin (n + 1), symOrder n t a i = (symRank n : ℝ) * ((n : ℝ) * t) := by
  unfold symOrder symRank
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, sum_half_centered_eq_zero, mul_zero, add_zero]

/-- Mean order: `(∑_{i=0}^n q_i) / r = n t` (`spectral-main.tex` line 13795). -/
theorem mean_symOrder (n : ℕ) (t a : ℝ) :
    (∑ i : Fin (n + 1), symOrder n t a i) / (symRank n : ℝ) = (n : ℝ) * t := by
  rw [sum_symOrder]
  have hr : (symRank n : ℝ) ≠ 0 := by unfold symRank; positivity
  exact mul_div_cancel_left₀ _ hr

/-- Weighted order identity: `∑_{i=0}^n q_i (2i - n) = J(n) a` (`spectral-main.tex` line 13800). -/
theorem sum_symOrder_mul_centered (n : ℕ) (t a : ℝ) :
    ∑ i : Fin (n + 1), symOrder n t a i * (2 * (i.val : ℝ) - (n : ℝ)) = (dynkinIndex n : ℝ) * a := by
  have hrew : ∑ i : Fin (n + 1), symOrder n t a i * (2 * (i.val : ℝ) - (n : ℝ)) =
      (n : ℝ) * t * ∑ i : Fin (n + 1), (2 * (i.val : ℝ) - (n : ℝ))
        + a * (2 * ∑ i : Fin (n + 1), ((i.val : ℝ) - (n : ℝ) / 2) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold symOrder
    ring
  rw [hrew, sum_centered_eq_zero, mul_zero, zero_add, two_mul_sum_sq_half_centered_eq_dynkin,
    mul_comm]

/-- Matched pairing of two order lists (`spectral-main.tex` line 14338, `+` case):
`∑_i q_i(u) q_i(u') = r n^2 t(u) t(u') + (J/2) a(u) a(u')`. -/
theorem sum_symOrder_mul_same (n : ℕ) (t₁ a₁ t₂ a₂ : ℝ) :
    ∑ i : Fin (n + 1), symOrder n t₁ a₁ i * symOrder n t₂ a₂ i =
      (symRank n : ℝ) * (n : ℝ) ^ 2 * t₁ * t₂ + ((dynkinIndex n : ℝ) / 2) * (a₁ * a₂) := by
  have hrew : ∑ i : Fin (n + 1), symOrder n t₁ a₁ i * symOrder n t₂ a₂ i =
      ((n : ℝ) ^ 2 * t₁ * t₂) * ∑ _i : Fin (n + 1), (1 : ℝ)
        + ((n : ℝ) * (t₁ * a₂ + t₂ * a₁)) * ∑ i : Fin (n + 1), ((i.val : ℝ) - (n : ℝ) / 2)
        + (a₁ * a₂) * ∑ i : Fin (n + 1), ((i.val : ℝ) - (n : ℝ) / 2) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold symOrder
    ring
  have hJ : ∑ i : Fin (n + 1), ((i.val : ℝ) - (n : ℝ) / 2) ^ 2 = (dynkinIndex n : ℝ) / 2 := by
    linarith [two_mul_sum_sq_half_centered_eq_dynkin n]
  rw [hrew, sum_half_centered_eq_zero, mul_zero, add_zero, hJ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  unfold symRank
  ring

/-- Reversed pairing of two order lists (`spectral-main.tex` line 14338, `-` case):
`∑_i q_i(u) q_{n-i}(u') = r n^2 t(u) t(u') - (J/2) a(u) a(u')`. -/
theorem sum_symOrder_mul_rev (n : ℕ) (t₁ a₁ t₂ a₂ : ℝ) :
    ∑ i : Fin (n + 1), symOrder n t₁ a₁ i * symOrder n t₂ a₂ i.rev =
      (symRank n : ℝ) * (n : ℝ) ^ 2 * t₁ * t₂ - ((dynkinIndex n : ℝ) / 2) * (a₁ * a₂) := by
  have hrev : ∀ i : Fin (n + 1), symOrder n t₂ a₂ i.rev = symOrder n t₂ (-a₂) i := by
    intro i
    rw [symOrder_rev]
    unfold symOrder
    ring
  simp_rw [hrev]
  rw [sum_symOrder_mul_same]
  ring

/-- Sum of squared orders: `∑_i q_i^2 = r (n t)^2 + (J/2) a^2` (`spectral-main.tex` line 14341). -/
theorem sum_symOrder_sq (n : ℕ) (t a : ℝ) :
    ∑ i : Fin (n + 1), (symOrder n t a i) ^ 2 =
      (symRank n : ℝ) * ((n : ℝ) * t) ^ 2 + ((dynkinIndex n : ℝ) / 2) * a ^ 2 := by
  have h := sum_symOrder_mul_same n t a t a
  simp_rw [sq] at h ⊢
  linarith

/-- Local pivot sum identity from `lem:E2sym` (`spectral-main.tex` line 14175):
`∑_{i=0}^n i (i x + (n - i)(z - x)) = J(n) (x - z/2) + r (n/2)^2 z`. -/
theorem sum_symPivot_step (n : ℕ) (x z : ℝ) :
    ∑ i : Fin (n + 1), (i.val : ℝ) * ((i.val : ℝ) * x + ((n : ℝ) - (i.val : ℝ)) * (z - x)) =
      (dynkinIndex n : ℝ) * (x - z / 2) + (symRank n : ℝ) * ((n : ℝ) / 2) ^ 2 * z := by
  have hrew :
      ∑ i : Fin (n + 1), (i.val : ℝ) * ((i.val : ℝ) * x + ((n : ℝ) - (i.val : ℝ)) * (z - x)) =
        (x - z / 2) * ∑ i : Fin (n + 1), (i.val : ℝ) * (2 * (i.val : ℝ) - (n : ℝ))
          + ((n : ℝ) * z / 2) * ∑ i : Fin (n + 1), (i.val : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hrew, sum_mul_centered_eq_dynkin, sum_fin_val_real]
  unfold symRank
  push_cast
  ring

/-- Galois-orbit mass equidistribution (`spectral-main.tex` lines 13820–13824):
pulling back a mark `P` by `g⁻¹` across a finite group `G` distributes its mass equally
across its orbit, preserving total mass and stability `M(V) ≤ (W + R(a))/2`. -/
theorem symBlock_orbit_mass_le {G X : Type*} [Group G] [Fintype G] [MulAction G X]
    {ι : Type*} (S : Finset ι) (a : ι → ℝ) (P : ι → X)
    (W : ℝ) (flagMass : X → ℝ)
    (hstable : ∀ V : X, flagMass V + ∑ s ∈ S, (if P s = V then a s else 0) ≤
      (W + ∑ s ∈ S, a s) / 2)
    (hflag_inv : ∀ (g : G) (V : X), flagMass (g • V) = flagMass V)
    (V : X) :
    flagMass V + (1 / (Fintype.card G : ℝ)) *
        ∑ g : G, ∑ s ∈ S, (if g⁻¹ • P s = V then a s else 0) ≤
      (W + ∑ s ∈ S, a s) / 2 := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := G)
  have hterm : ∀ g : G,
      flagMass V + ∑ s ∈ S, (if g⁻¹ • P s = V then a s else 0) ≤
        (W + ∑ s ∈ S, a s) / 2 := by
    intro g
    have h1 := hstable (g • V)
    rw [hflag_inv g V] at h1
    have h2 : ∑ s ∈ S, (if g⁻¹ • P s = V then a s else 0) =
        ∑ s ∈ S, (if P s = g • V then a s else 0) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have hiff : g⁻¹ • P s = V ↔ P s = g • V := by
        constructor
        · intro h; rw [← h, smul_inv_smul]
        · intro h; rw [h, inv_smul_smul]
      simp [hiff]
    rw [h2]
    exact h1
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset G)) fun g _ => hterm g
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hdiv := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card G : ℝ))
  have hGne : (Fintype.card G : ℝ) ≠ 0 := hGpos.ne'
  have hlhs : 1 / (Fintype.card G : ℝ) *
      ((Fintype.card G : ℝ) * flagMass V +
        ∑ g : G, ∑ s ∈ S, if g⁻¹ • P s = V then a s else 0) =
      flagMass V + 1 / (Fintype.card G : ℝ) *
        ∑ g : G, ∑ s ∈ S, if g⁻¹ • P s = V then a s else 0 := by
    field_simp
  have hrhs : 1 / (Fintype.card G : ℝ) *
      ((Fintype.card G : ℝ) * ((W + ∑ s ∈ S, a s) / 2)) =
      (W + ∑ s ∈ S, a s) / 2 := by
    field_simp
  linarith

end DynkinAndOrders

/-! ## Section 2: `SL₂`-Action `symPowMat` on `Sym^n(R^2)` and `lem:E2sym` Algebra -/

section SymPowMatrix

/-- Exponent vector `(l, n - l) : Fin 2 →₀ ℕ` of the monomial `X₀^l X₁^{n - l}`. -/
def symMonomExpt (n : ℕ) (l : Fin (n + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 l.val + Finsupp.single 1 (n - l.val)

lemma symMonomExpt_apply_zero (n : ℕ) (l : Fin (n + 1)) :
    symMonomExpt n l 0 = l.val := by
  simp [symMonomExpt]

lemma symMonomExpt_apply_one (n : ℕ) (l : Fin (n + 1)) :
    symMonomExpt n l 1 = n - l.val := by
  simp [symMonomExpt]

lemma symMonomExpt_injective (n : ℕ) : Function.Injective (symMonomExpt n) := by
  intro l₁ l₂ h
  have h0 : symMonomExpt n l₁ 0 = symMonomExpt n l₂ 0 := congrArg (fun f => f 0) h
  simp only [symMonomExpt_apply_zero] at h0
  exact Fin.ext h0

lemma mvPoly_monomial_symMonomExpt {R : Type*} [CommRing R] (n : ℕ) (l : Fin (n + 1)) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ l.val *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ (n - l.val) =
    MvPolynomial.monomial (symMonomExpt n l) 1 := by
  simp [symMonomExpt, MvPolynomial.X_pow_eq_monomial]

/-- Linear substitution algebra endomorphism on `MvPolynomial (Fin 2) R` induced by a `2 × 2`
matrix `M`: `X 0 ↦ M 0 0 * X 0 + M 0 1 * X 1`, `X 1 ↦ M 1 0 * X 0 + M 1 1 * X 1`. -/
def symSubst {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval fun k =>
    MvPolynomial.C (M k 0) * MvPolynomial.X 0 + MvPolynomial.C (M k 1) * MvPolynomial.X 1

lemma symSubst_X {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (k : Fin 2) :
    symSubst M (MvPolynomial.X k) =
      MvPolynomial.C (M k 0) * MvPolynomial.X 0 + MvPolynomial.C (M k 1) * MvPolynomial.X 1 := by
  simp [symSubst]

lemma symSubst_C {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (r : R) :
    symSubst M (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [symSubst]

lemma symSubst_one {R : Type*} [CommRing R] :
    symSubst (1 : Matrix (Fin 2) (Fin 2) R) = AlgHom.id R (MvPolynomial (Fin 2) R) := by
  apply MvPolynomial.algHom_ext
  intro k
  fin_cases k <;> simp [symSubst]

lemma symSubst_mul {R : Type*} [CommRing R] (M₁ M₂ : Matrix (Fin 2) (Fin 2) R) :
    symSubst (M₁ * M₂) = (symSubst M₂).comp (symSubst M₁) := by
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, symSubst_X, map_add, map_mul, symSubst_C,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The `(n + 1) × (n + 1)` symmetric power matrix `ρ_n(M)` of a `2 × 2` matrix `M`
(`spectral-main.tex` lines 14057–14078). Row `i` contains the coefficients of
`(M 0 0 * X₀ + M 0 1 * X₁)^i * (M 1 0 * X₀ + M 1 1 * X₁)^{n - i}` in the monomial basis
`X₀^l X₁^{n - l}`. Defined integrally over any commutative ring `R`. -/
def symPowMat {R : Type*} [CommRing R] (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i l =>
    (symSubst M (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val))).coeff
      (symMonomExpt n l)

/-- Explicit binomial sum expansion of `symSubst M (X₀^i X₁^{n-i})`. -/
lemma symSubst_monom_binomial {R : Type*} [CommRing R] (n : ℕ)
    (M : Matrix (Fin 2) (Fin 2) R) (i : Fin (n + 1)) :
    symSubst M (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val)) =
      ∑ j ∈ Finset.range (i.val + 1), ∑ k ∈ Finset.range (n - i.val + 1),
        MvPolynomial.monomial
          (Finsupp.single 0 (j + k) + Finsupp.single 1 (n - (j + k)))
          ((i.val.choose j : R) * ((n - i.val).choose k : R) *
            M 0 0 ^ j * M 0 1 ^ (i.val - j) * M 1 0 ^ k * M 1 1 ^ (n - i.val - k)) := by
  rw [map_mul, map_pow, map_pow, symSubst_X, symSubst_X, add_pow, add_pow,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hj_le : j ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hk_le : k ≤ n - i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hi_le : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
  have h1 : (i.val - j) + (n - i.val - k) = n - (j + k) := by omega
  simp only [mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    mul_one, ← MvPolynomial.C_eq_coe_nat]
  rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]
  rw [mul_comm _ (MvPolynomial.C (i.val.choose j : R)), MvPolynomial.C_mul_monomial]
  rw [mul_comm _ (MvPolynomial.C ((n - i.val).choose k : R)), MvPolynomial.C_mul_monomial]
  rw [MvPolynomial.monomial_mul_monomial]
  have hs :
      (Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (i.val - j)) +
        (Finsupp.single 0 k + Finsupp.single 1 (n - i.val - k)) =
      Finsupp.single 0 (j + k) + Finsupp.single 1 (n - (j + k)) := by
    ext t
    fin_cases t <;> simp [h1]
  rw [hs]
  congr 1
  ring

/-- Explicit binomial sum formula for the entries of `symPowMat n M`. -/
theorem symPowMat_eq_sum {R : Type*} [CommRing R] (n : ℕ)
    (M : Matrix (Fin 2) (Fin 2) R) (i l : Fin (n + 1)) :
    symPowMat n M i l =
      ∑ j ∈ Finset.range (i.val + 1), ∑ k ∈ Finset.range (n - i.val + 1),
        if j + k = l.val then
          (i.val.choose j : R) * ((n - i.val).choose k : R) *
            M 0 0 ^ j * M 0 1 ^ (i.val - j) * M 1 0 ^ k * M 1 1 ^ (n - i.val - k)
        else 0 := by
  change (symSubst M (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val))).coeff
      (symMonomExpt n l) = _
  rw [symSubst_monom_binomial, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.coeff_monomial]
  have hiff : Finsupp.single (0 : Fin 2) (j + k) + Finsupp.single 1 (n - (j + k)) =
      symMonomExpt n l ↔ j + k = l.val := by
    constructor
    · intro h
      have h0 := congrArg (fun f => f 0) h
      simpa [symMonomExpt] using h0
    · intro h
      simp [symMonomExpt, h]
  exact if_congr hiff rfl rfl

/-- Homogeneity expansion: `symSubst M (X₀^i X₁^{n-i}) = ∑ l, C (symPowMat n M i l) * X₀^l X₁^{n-l}`. -/
lemma symSubst_monom_eq_sum {R : Type*} [CommRing R] (n : ℕ)
    (M : Matrix (Fin 2) (Fin 2) R) (i : Fin (n + 1)) :
    symSubst M (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val)) =
      ∑ l : Fin (n + 1),
        MvPolynomial.C (symPowMat n M i l) *
          (MvPolynomial.X 0 ^ l.val * MvPolynomial.X 1 ^ (n - l.val)) := by
  rw [symSubst_monom_binomial]
  have hrhs :
      ∑ l : Fin (n + 1),
        MvPolynomial.C (symPowMat n M i l) *
          (MvPolynomial.X 0 ^ l.val * MvPolynomial.X 1 ^ (n - l.val)) =
      ∑ l : Fin (n + 1), ∑ j ∈ Finset.range (i.val + 1), ∑ k ∈ Finset.range (n - i.val + 1),
        MvPolynomial.monomial (symMonomExpt n l)
          (if j + k = l.val then
            (i.val.choose j : R) * ((n - i.val).choose k : R) *
              M 0 0 ^ j * M 0 1 ^ (i.val - j) * M 1 0 ^ k * M 1 1 ^ (n - i.val - k)
          else 0) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mvPoly_monomial_symMonomExpt, MvPolynomial.C_mul_monomial, mul_one, symPowMat_eq_sum,
      map_sum]
    refine Finset.sum_congr rfl fun j _ => map_sum _ _ _
  rw [hrhs]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hj_le : j ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hk_le : k ≤ n - i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hi_le : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hjk : j + k < n + 1 := by omega
  let l₀ : Fin (n + 1) := ⟨j + k, hjk⟩
  rw [Finset.sum_eq_single l₀]
  · simp [l₀, symMonomExpt]
  · intro l _ hl
    have hne : j + k ≠ l.val := fun heq => hl (Fin.ext heq.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ l₀) h

/-- Functoriality of `symPowMat` under any ring homomorphism `f : R →+* S`. -/
theorem symPowMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (M : Matrix (Fin 2) (Fin 2) R) :
    (symPowMat n M).map f = symPowMat n (M.map f) := by
  ext i l
  simp only [Matrix.map_apply, symPowMat_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- `symPowMat n 1 = 1`. -/
theorem symPowMat_one {R : Type*} [CommRing R] (n : ℕ) :
    symPowMat n (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i l
  change (symSubst 1 (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val))).coeff
      (symMonomExpt n l) = _
  rw [symSubst_one, AlgHom.id_apply, mvPoly_monomial_symMonomExpt, MvPolynomial.coeff_monomial,
    Matrix.one_apply]
  have hiff : symMonomExpt n i = symMonomExpt n l ↔ i = l :=
    (symMonomExpt_injective n).eq_iff
  simp [hiff]

/-- Multiplicativity of the symmetric power representation:
`symPowMat n (M₁ * M₂) = symPowMat n M₁ * symPowMat n M₂` (`spectral-main.tex` line 14073). -/
theorem symPowMat_mul {R : Type*} [CommRing R] (n : ℕ)
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) R) :
    symPowMat n (M₁ * M₂) = symPowMat n M₁ * symPowMat n M₂ := by
  ext i l
  change (symSubst (M₁ * M₂) (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val))).coeff
      (symMonomExpt n l) = _
  rw [symSubst_mul, AlgHom.comp_apply, symSubst_monom_eq_sum, map_sum, MvPolynomial.coeff_sum,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, symSubst_C, symSubst_monom_eq_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single l]
  · rw [← mul_assoc, ← MvPolynomial.C_mul, mvPoly_monomial_symMonomExpt,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, ite_eq_left rfl]
  · intro l' _ hne
    rw [← mul_assoc, ← MvPolynomial.C_mul, mvPoly_monomial_symMonomExpt,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    exact ite_eq_right fun h => hne (symMonomExpt_injective n h)
  · intro h; exact absurd (Finset.mem_univ l) h

/-- `symPowMat` as a monoid homomorphism `M₂(R) →* M_{n+1}(R)`. -/
def symPowMatHom {R : Type*} [CommRing R] (n : ℕ) :
    Matrix (Fin 2) (Fin 2) R →* Matrix (Fin (n + 1)) (Fin (n + 1)) R where
  toFun := symPowMat n
  map_one' := symPowMat_one n
  map_mul' := symPowMat_mul n

/-- `symPowMat` preserves invertibility (`GL₂(R) → GL_{n+1}(R)`). -/
lemma symPowMat_isUnit {R : Type*} [CommRing R] (n : ℕ) {M : Matrix (Fin 2) (Fin 2) R}
    (hM : IsUnit M) : IsUnit (symPowMat n M) :=
  hM.map (symPowMatHom n)

/-- Divisibility from `lem:E2sym` (`spectral-main.tex` line 14135):
if `ξ ∣ M 0 1`, then `ξ ^ (i - l) ∣ symPowMat n M i l` (in `ℕ`, `i - l = max(i - l, 0)`). -/
theorem symPowMat_dvd_of_dvd_01 {R : Type*} [CommRing R] (n : ℕ)
    (M : Matrix (Fin 2) (Fin 2) R) {ξ : R} (hξ : ξ ∣ M 0 1) (i l : Fin (n + 1)) :
    ξ ^ (i.val - l.val) ∣ symPowMat n M i l := by
  rw [symPowMat_eq_sum]
  refine Finset.dvd_sum fun j _ => Finset.dvd_sum fun k _ => ?_
  split_ifs with hjk
  · have hle : i.val - l.val ≤ i.val - j := by omega
    have h1 : ξ ^ (i.val - l.val) ∣ ξ ^ (i.val - j) := pow_dvd_pow ξ hle
    have h2 : ξ ^ (i.val - j) ∣ M 0 1 ^ (i.val - j) := pow_dvd_pow_of_dvd hξ _
    have h3 : ξ ^ (i.val - l.val) ∣ M 0 1 ^ (i.val - j) := h1.trans h2
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _) _
  · exact dvd_zero _

/-- When `M 0 1 = 0` (lower triangular `2 × 2` matrix), `symPowMat n M` vanishes for `l < i`. -/
lemma symPowMat_eq_zero_of_01_eq_zero {R : Type*} [CommRing R] (n : ℕ)
    {M : Matrix (Fin 2) (Fin 2) R} (h01 : M 0 1 = 0) {i l : Fin (n + 1)} (hli : l < i) :
    symPowMat n M i l = 0 := by
  have hdvd := symPowMat_dvd_of_dvd_01 n M (ξ := 0) (by simp [h01]) i l
  have hpos : 0 < i.val - l.val := Nat.sub_pos_of_lt hli
  rw [zero_pow hpos.ne'] at hdvd
  exact zero_dvd_iff.mp hdvd

/-- When `M 0 1 = 0`, the diagonal entries of `symPowMat n M` are `M 0 0 ^ i * M 1 1 ^ (n - i)`. -/
lemma symPowMat_diag_of_01_eq_zero {R : Type*} [CommRing R] (n : ℕ)
    {M : Matrix (Fin 2) (Fin 2) R} (h01 : M 0 1 = 0) (i : Fin (n + 1)) :
    symPowMat n M i i = M 0 0 ^ i.val * M 1 1 ^ (n - i.val) := by
  rw [symPowMat_eq_sum]
  rw [Finset.sum_eq_single i.val]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      simp [hk0]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  · intro j hj hji
    refine Finset.sum_eq_zero fun k _ => ?_
    have hj_lt : j < i.val := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hji
    have hpos : i.val - j ≠ 0 := by omega
    simp [h01, zero_pow hpos]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

/-- When `M 1 0 = 0` (upper triangular `2 × 2` matrix), `symPowMat n M` vanishes for `i < l`. -/
lemma symPowMat_eq_zero_of_10_eq_zero {R : Type*} [CommRing R] (n : ℕ)
    {M : Matrix (Fin 2) (Fin 2) R} (h10 : M 1 0 = 0) {i l : Fin (n + 1)} (hil : i < l) :
    symPowMat n M i l = 0 := by
  rw [symPowMat_eq_sum]
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k _ => ?_
  split_ifs with hjk
  · have hj_le : j ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hk_ne : k ≠ 0 := by
      have : i.val < l.val := hil
      omega
    simp [h10, zero_pow hk_ne]
  · rfl

/-- When `M 1 0 = 0`, the diagonal entries of `symPowMat n M` are `M 0 0 ^ i * M 1 1 ^ (n - i)`. -/
lemma symPowMat_diag_of_10_eq_zero {R : Type*} [CommRing R] (n : ℕ)
    {M : Matrix (Fin 2) (Fin 2) R} (h10 : M 1 0 = 0) (i : Fin (n + 1)) :
    symPowMat n M i i = M 0 0 ^ i.val * M 1 1 ^ (n - i.val) := by
  rw [symPowMat_eq_sum]
  rw [Finset.sum_eq_single i.val]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      simp [hk0]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  · intro j hj hji
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hjk
    · have hj_lt : j < i.val := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hji
      have hk_ne : k ≠ 0 := by omega
      simp [h10, zero_pow hk_ne]
    · rfl
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

/-- Symmetric power of a diagonal `2 × 2` matrix. -/
theorem symPowMat_diagonal {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    symPowMat n !![x, 0; 0, y] = Matrix.diagonal (fun i : Fin (n + 1) => x ^ i.val * y ^ (n - i.val)) := by
  ext i l
  by_cases h : i = l
  · subst h
    simp [symPowMat_diag_of_01_eq_zero n (M := !![x, 0; 0, y]) rfl]
  · rw [Matrix.diagonal_apply_ne _ h]
    rcases lt_or_gt_of_ne h with hil | hli
    · exact symPowMat_eq_zero_of_10_eq_zero n (M := !![x, 0; 0, y]) rfl hil
    · exact symPowMat_eq_zero_of_01_eq_zero n (M := !![x, 0; 0, y]) rfl hli

private lemma sum_fin_val_nat (n : ℕ) :
    ∑ i : Fin (n + 1), i.val = n * (n + 1) / 2 := by
  have h2 : 2 * ∑ i : Fin (n + 1), i.val = n * (n + 1) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring
  omega

private lemma sum_fin_sub_val_nat (n : ℕ) :
    ∑ i : Fin (n + 1), (n - i.val) = n * (n + 1) / 2 := by
  have heq : ∑ i : Fin (n + 1), (n - i.val) = ∑ i : Fin (n + 1), i.val := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have hlt := i.isLt
    omega
  rw [heq, sum_fin_val_nat]

private lemma symPowMat_det_of_01_eq_zero {R : Type*} [CommRing R] (n : ℕ)
    {M : Matrix (Fin 2) (Fin 2) R} (h01 : M 0 1 = 0) :
    (symPowMat n M).det = M.det ^ (n * (n + 1) / 2) := by
  have htri : (symPowMat n M).BlockTriangular id := by
    intro i l hli
    exact symPowMat_eq_zero_of_01_eq_zero n h01 hli
  rw [Matrix.det_of_isUpperTriangular htri]
  simp_rw [symPowMat_diag_of_01_eq_zero n h01, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    sum_fin_val_nat, sum_fin_sub_val_nat, ← mul_pow, Matrix.det_fin_two, h01, zero_mul, sub_zero]

private lemma symPowMat_det_of_10_eq_zero {R : Type*} [CommRing R] (n : ℕ)
    {M : Matrix (Fin 2) (Fin 2) R} (h10 : M 1 0 = 0) :
    (symPowMat n M).det = M.det ^ (n * (n + 1) / 2) := by
  have htri : (symPowMat n M).BlockTriangular OrderDual.toDual := by
    intro i l hil
    exact symPowMat_eq_zero_of_10_eq_zero n h10 hil
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp_rw [symPowMat_diag_of_10_eq_zero n h10, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    sum_fin_val_nat, sum_fin_sub_val_nat, ← mul_pow, Matrix.det_fin_two, h10, mul_zero, sub_zero]

/-- Determinant formula over a field whenever `M 0 0 ≠ 0`, via the LDU factorization
`M = L(c/a) * D(a, det(M)/a) * U(b/a)`. -/
private lemma symPowMat_det_of_field_00_ne_zero {K : Type*} [Field K] (n : ℕ)
    (M : Matrix (Fin 2) (Fin 2) K) (h00 : M 0 0 ≠ 0) :
    (symPowMat n M).det = M.det ^ (n * (n + 1) / 2) := by
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  let L : Matrix (Fin 2) (Fin 2) K := !![1, 0; c / a, 1]
  let D : Matrix (Fin 2) (Fin 2) K := !![a, 0; 0, (a * d - b * c) / a]
  let U : Matrix (Fin 2) (Fin 2) K := !![1, b / a; 0, 1]
  have hfac : M = L * D * U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, D, U, a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two]
    · exact (mul_div_cancel₀ (M 0 1) h00).symm
    · exact (div_mul_cancel₀ (M 1 0) h00).symm
    · field_simp [h00]; ring
  rw [hfac, symPowMat_mul, symPowMat_mul, Matrix.det_mul, Matrix.det_mul,
    symPowMat_det_of_01_eq_zero n (M := L) rfl,
    symPowMat_det_of_01_eq_zero n (M := D) rfl,
    symPowMat_det_of_10_eq_zero n (M := U) rfl,
    ← mul_pow, ← mul_pow, Matrix.det_mul, Matrix.det_mul]

/-- Universal determinant formula over any commutative ring `R`
(`spectral-main.tex` line 14074): `det (symPowMat n M) = (det M) ^ (n * (n + 1) / 2)`. -/
theorem symPowMat_det {R : Type*} [CommRing R] (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    (symPowMat n M).det = M.det ^ (n * (n + 1) / 2) := by
  let P := MvPolynomial (Fin 2 × Fin 2) ℤ
  let K := FractionRing P
  let Mgen : Matrix (Fin 2) (Fin 2) P := Matrix.of fun i j => MvPolynomial.X (i, j)
  have h00_P : Mgen 0 0 ≠ 0 := MvPolynomial.X_ne_zero (0, 0)
  have hinj : Function.Injective (algebraMap P K) := IsFractionRing.injective P K
  have h00_K : (Mgen.map (algebraMap P K)) 0 0 ≠ 0 := by
    simp only [Matrix.map_apply]
    intro h
    exact h00_P (hinj (h.trans (map_zero _).symm))
  have hK := symPowMat_det_of_field_00_ne_zero n (Mgen.map (algebraMap P K)) h00_K
  rw [← symPowMat_map] at hK
  change ((algebraMap P K).mapMatrix (symPowMat n Mgen)).det =
      ((algebraMap P K).mapMatrix Mgen).det ^ (n * (n + 1) / 2) at hK
  rw [← RingHom.map_det, ← RingHom.map_det, ← map_pow] at hK
  have hP : (symPowMat n Mgen).det = Mgen.det ^ (n * (n + 1) / 2) := hinj hK
  let ev : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p => M p.1 p.2)
  have hevM : Mgen.map ev = M := by
    ext i j
    exact MvPolynomial.eval₂Hom_X' _ _ (i, j)
  have hR := congrArg ev hP
  rw [RingHom.map_det, map_pow, RingHom.map_det] at hR
  change ((symPowMat n Mgen).map ev).det = (Mgen.map ev).det ^ (n * (n + 1) / 2) at hR
  rw [symPowMat_map, hevM] at hR
  exact hR

/-- `lem:E2sym` column-factor divisibility at offset `b < n` (`spectral-main.tex` lines 14130–14153):
if `ξ ∣ T 0 1`, then multiplying column `l` of `symPowMat n T` by `ξ ^ (min b l)` yields:
- divisibility by `ξ ^ (b + 1)` whenever `l ≤ b < i` (those columns vanish modulo `ξ` on layer `b`),
- divisibility by `ξ ^ b` whenever `b < l` (the factor `ξ ^ b` cancels the layer division). -/
lemma symPowMat_offset_column_dvd {R : Type*} [CommRing R] (n : ℕ)
    (T : Matrix (Fin 2) (Fin 2) R) {ξ : R} (hξ : ξ ∣ T 0 1) (b : ℕ) (i l : Fin (n + 1)) :
    (l.val ≤ b → b < i.val → ξ ^ (b + 1) ∣ ξ ^ min b l.val * symPowMat n T i l) ∧
    (b < l.val → ξ ^ b ∣ ξ ^ min b l.val * symPowMat n T i l) := by
  constructor
  · intro hlb hbi
    have hmin : min b l.val = l.val := min_eq_right hlb
    rw [hmin]
    have hdvd := symPowMat_dvd_of_dvd_01 n T hξ i l
    have hmul : ξ ^ l.val * ξ ^ (i.val - l.val) ∣ ξ ^ l.val * symPowMat n T i l :=
      mul_dvd_mul_left _ hdvd
    rw [← pow_add] at hmul
    have hexp : b + 1 ≤ l.val + (i.val - l.val) := by omega
    exact (pow_dvd_pow ξ hexp).trans hmul
  · intro hbl
    have hmin : min b l.val = b := min_eq_left hbl.le
    rw [hmin]
    exact dvd_mul_right _ _

/-- Determinant of the active submatrix of `symPowMat n T` on `{i | b < i}` when `T 0 1 = 0`:
it equals `∏_{i > b} (T 0 0)^i (T 1 1)^{n - i}` (`spectral-main.tex` lines 14147–14150). -/
theorem symPowMat_active_submatrix_det {R : Type*} [CommRing R] (n : ℕ)
    {T : Matrix (Fin 2) (Fin 2) R} (h01 : T 0 1 = 0) (b : ℕ) :
    ((symPowMat n T).submatrix
      (fun i : {i : Fin (n + 1) // b < i.val} => i.val)
      (fun l : {l : Fin (n + 1) // b < l.val} => l.val)).det =
    ∏ i : {i : Fin (n + 1) // b < i.val}, T 0 0 ^ i.val.val * T 1 1 ^ (n - i.val.val) := by
  have htri :
      ((symPowMat n T).submatrix
        (fun i : {i : Fin (n + 1) // b < i.val} => i.val)
        (fun l : {l : Fin (n + 1) // b < l.val} => l.val)).BlockTriangular
        (fun i : {i : Fin (n + 1) // b < i.val} => i.val) := by
    intro i l hli
    exact symPowMat_eq_zero_of_01_eq_zero n h01 hli
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact symPowMat_diag_of_01_eq_zero n h01 i.val

/-- Summing a function `f : Fin (n + 1) → ℝ` over all offsets `b = 0, ..., n - 1` and active
rows `i > b` counts each `f i` exactly `i` times (`spectral-main.tex` line 14173). -/
theorem sum_offsets_active_eq_mul (n : ℕ) (f : Fin (n + 1) → ℝ) :
    ∑ b ∈ Finset.range n, ∑ i : Fin (n + 1), (if b < i.val then f i else 0) =
      ∑ i : Fin (n + 1), (i.val : ℝ) * f i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range n).filter (fun b => b < i.val) = Finset.range i.val := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range]
    have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
    omega
  rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Complete algebraic pivot-sum identity for `lem:E2sym` (`spectral-main.tex` lines 14169–14177):
summing the diagonal valuations `i x + (n - i)(z - x)` over all offsets `b = 0, ..., n - 1` and
active indices `i > b` equals `J(n)(x - z/2) + r (n/2)^2 z`. -/
theorem lem_E2sym_step_valuation_sum (n : ℕ) (x z : ℝ) :
    ∑ b ∈ Finset.range n,
      ∑ i : Fin (n + 1),
        (if b < i.val then (i.val : ℝ) * x + ((n : ℝ) - (i.val : ℝ)) * (z - x) else 0) =
      (dynkinIndex n : ℝ) * (x - z / 2) + (symRank n : ℝ) * ((n : ℝ) / 2) ^ 2 * z := by
  rw [sum_offsets_active_eq_mul]
  exact sum_symPivot_step n x z

end SymPowMatrix

/-! ## Section 3: Simultaneous Layers (`lem:E2layers`) and Base Change / Different Cancellation (`lem:E2base`) -/

section SimultaneousLayersAndBaseChange

open OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local
open NumberField

/-- Any unit in `OC p` has unit norm in `ℂ_[p]`. -/
lemma norm_algebraMap_OC_eq_one_of_isUnit {p : Nat.Primes} {u : OC p} (hu : IsUnit u) :
    ‖algebraMap (OC p) ℂ_[p] u‖ = 1 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hmul : ‖algebraMap (OC p) ℂ_[p] u‖ * ‖algebraMap (OC p) ℂ_[p] v‖ = 1 := by
    rw [← norm_mul, ← map_mul, hv, map_one, norm_one]
  have hu_le : ‖algebraMap (OC p) ℂ_[p] u‖ ≤ 1 := u.property
  have hv_le : ‖algebraMap (OC p) ℂ_[p] v‖ ≤ 1 := v.property
  have hu_nn : 0 ≤ ‖algebraMap (OC p) ℂ_[p] u‖ := norm_nonneg _
  have hv_nn : 0 ≤ ‖algebraMap (OC p) ℂ_[p] v‖ := norm_nonneg _
  nlinarith

/-- Helper: elementary column elimination over `OC p` for `lem:E2layers`.
Given `M : Matrix (Fin m) (Fin m) ℂ_[p]` with `M.det ≠ 0`, there exist a unimodular matrix
`U : Matrix (Fin m) (Fin m) (OC p)` (`IsUnit U.det`) and a lower-triangular matrix `L`
(`L.BlockTriangular OrderDual.toDual`, i.e., `i < j → L i j = 0`) such that
`M * U.map (algebraMap (OC p) ℂ_[p]) = L`. -/
theorem lem_E2layers_triangular (p : Nat.Primes) :
    ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ_[p]), M.det ≠ 0 →
      ∃ (U : Matrix (Fin m) (Fin m) (OC p)) (L : Matrix (Fin m) (Fin m) ℂ_[p]),
        IsUnit U.det ∧
        L.BlockTriangular OrderDual.toDual ∧
        M * U.map (algebraMap (OC p) ℂ_[p]) = L := by
  intro m
  induction m with
  | zero =>
    intro M _
    refine ⟨1, M, by simp, fun i _ _ => Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
  | succ k ih =>
    intro M hM
    -- Row 0 is nonzero since `M.det ≠ 0`.
    have hrow0 : ∃ j : Fin (k + 1), M 0 j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hM (Matrix.det_eq_zero_of_row_eq_zero 0 hall)
    -- Pick `j₀` maximizing `‖M 0 j‖` (least valuation in row 0).
    obtain ⟨j₀, _, hj₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun j : Fin (k + 1) => ‖M 0 j‖) Finset.univ_nonempty
    have hj₀_ne : M 0 j₀ ≠ 0 := by
      obtain ⟨j, hj⟩ := hrow0
      have hpos : 0 < ‖M 0 j‖ := norm_pos_iff.mpr hj
      exact norm_pos_iff.mp (lt_of_lt_of_le hpos (hj₀_max j (Finset.mem_univ j)))
    -- Column swap matrix `P` moving column `j₀` to column `0`.
    let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 j₀
    let P : Matrix (Fin (k + 1)) (Fin (k + 1)) (OC p) :=
      Matrix.of fun r c => if r = σ c then 1 else 0
    have hP_sq : P * P = 1 := by
      ext r c
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ r)]
      · simp [P, σ, Matrix.one_apply]
      · intro x _ hx
        have hne : r ≠ σ x := fun h => hx (by rw [h, Equiv.swap_apply_self])
        simp [P, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP_unit : IsUnit P.det := by
      refine isUnit_iff_exists_inv.mpr ⟨P.det, ?_⟩
      rw [← Matrix.det_mul, hP_sq, Matrix.det_one]
    let M₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ_[p] :=
      M * P.map (algebraMap (OC p) ℂ_[p])
    have hM₁_apply : ∀ r c, M₁ r c = M r (σ c) := by
      intro r c
      simp only [M₁, Matrix.mul_apply, Matrix.map_apply, P, Matrix.of_apply]
      rw [Finset.sum_eq_single (σ c)]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hM₁_00 : M₁ 0 0 ≠ 0 := by
      rw [hM₁_apply]; simp [σ, hj₀_ne]
    have hM₁_max : ∀ c, ‖M₁ 0 c‖ ≤ ‖M₁ 0 0‖ := by
      intro c
      rw [hM₁_apply, hM₁_apply]
      simpa [σ] using hj₀_max (σ c) (Finset.mem_univ _)
    -- Unipotent upper-triangular column matrix `E` clearing row 0 off-diagonal entries.
    let q : Fin (k + 1) → OC p := fun c =>
      ⟨-(M₁ 0 c / M₁ 0 0), by
        change ‖-(M₁ 0 c / M₁ 0 0)‖ ≤ 1
        rw [norm_neg, norm_div]
        exact (div_le_one (norm_pos_iff.mpr hM₁_00)).mpr (hM₁_max c)⟩
    let E : Matrix (Fin (k + 1)) (Fin (k + 1)) (OC p) :=
      Matrix.of fun r c => if r = c then 1 else if r = 0 then q c else 0
    have hE_tri : E.BlockTriangular id := by
      intro r c hcr
      have hne : r ≠ c := ne_of_gt hcr
      have hr0 : r ≠ 0 := by
        intro h
        subst h
        exact absurd hcr (not_lt_of_ge (Fin.zero_le c))
      simp [E, hne, hr0]
    have hE_det : E.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hE_tri]
      refine Finset.prod_eq_one fun i _ => ?_
      simp [E]
    have hE_unit : IsUnit E.det := by rw [hE_det]; exact isUnit_one
    let M₂ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ_[p] :=
      M₁ * E.map (algebraMap (OC p) ℂ_[p])
    have hM₂_00 : M₂ 0 0 = M₁ 0 0 := by
      simp only [M₂, Matrix.mul_apply, Matrix.map_apply, E, Matrix.of_apply]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hM₂_0succ : ∀ j : Fin k, M₂ 0 j.succ = 0 := by
      intro j
      simp only [M₂, Matrix.mul_apply, Matrix.map_apply, E, Matrix.of_apply]
      have hsplit :
          ∑ x : Fin (k + 1),
            M₁ 0 x * (algebraMap (OC p) ℂ_[p]) (if x = j.succ then 1 else if x = 0 then q j.succ else 0) =
          M₁ 0 0 * (algebraMap (OC p) ℂ_[p]) (q j.succ) + M₁ 0 j.succ * 1 := by
        rw [Fin.sum_univ_succ]
        have h0ne : (0 : Fin (k + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        simp only [h0ne, ↓reduceIte]
        congr 1
        rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hx
          have h1 : x.succ ≠ j.succ := fun h => hx (Fin.succ_injective _ h)
          have h2 : x.succ ≠ 0 := Fin.succ_ne_zero x
          simp [h1, h2]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsplit]
      change M₁ 0 0 * -(M₁ 0 j.succ / M₁ 0 0) + M₁ 0 j.succ * 1 = 0
      field_simp [hM₁_00]
      ring
    -- The bottom-right `k × k` submatrix `M'` is invertible.
    let M' : Matrix (Fin k) (Fin k) ℂ_[p] := M₂.submatrix Fin.succ Fin.succ
    have hM₂_det_eq : M₂.det = M₁ 0 0 * M'.det := by
      rw [Matrix.det_succ_row_zero M₂]
      rw [Fin.sum_univ_succ]
      have hrest :
          ∑ x : Fin k, (-1 : ℂ_[p]) ^ x.succ.val * M₂ 0 x.succ *
            (M₂.submatrix Fin.succ x.succ.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [hM₂_0succ x, mul_zero, zero_mul]
      rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, hM₂_00]
      rfl
    have hM₂_det_ne : M₂.det ≠ 0 := by
      simp only [M₂, M₁, Matrix.det_mul]
      have hP_ne : (P.map (algebraMap (OC p) ℂ_[p])).det ≠ 0 := by
        change ((algebraMap (OC p) ℂ_[p]).mapMatrix P).det ≠ 0
        rw [← RingHom.map_det]
        exact norm_ne_zero_iff.mp (by rw [norm_algebraMap_OC_eq_one_of_isUnit hP_unit]; norm_num)
      have hE_ne : (E.map (algebraMap (OC p) ℂ_[p])).det ≠ 0 := by
        change ((algebraMap (OC p) ℂ_[p]).mapMatrix E).det ≠ 0
        rw [← RingHom.map_det, hE_det, map_one]
        exact one_ne_zero
      exact mul_ne_zero (mul_ne_zero hM hP_ne) hE_ne
    have hM'_det_ne : M'.det ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hM₂_det_eq
      exact hM₂_det_ne hM₂_det_eq
    -- Apply induction hypothesis to `M'`.
    obtain ⟨U', L', hU'_unit, hL'_tri, hM'U'⟩ := ih M' hM'_det_ne
    -- Lift `U'` to a `(k + 1) × (k + 1)` block-diagonal matrix `U₂`.
    let U₂ : Matrix (Fin (k + 1)) (Fin (k + 1)) (OC p) :=
      Matrix.of fun r c =>
        Fin.cases (Fin.cases 1 (fun _ => 0) c) (fun r' => Fin.cases 0 (fun c' => U' r' c') c) r
    have hU₂_det : U₂.det = U'.det := by
      rw [Matrix.det_succ_row_zero U₂, Fin.sum_univ_succ]
      have hrest :
          ∑ x : Fin k, (-1 : OC p) ^ x.succ.val * U₂ 0 x.succ *
            (U₂.submatrix Fin.succ x.succ.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have h0x : U₂ 0 x.succ = 0 := by simp [U₂]
        rw [h0x, mul_zero, zero_mul]
      rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul]
      have h00 : U₂ 0 0 = 1 := by simp [U₂]
      rw [h00, one_mul]
      have hsub : U₂.submatrix Fin.succ (0 : Fin (k + 1)).succAbove = U' := by
        ext r c
        simp [U₂, Matrix.submatrix_apply]
      rw [hsub]
    have hU₂_unit : IsUnit U₂.det := by rw [hU₂_det]; exact hU'_unit
    -- Assemble `U = P * E * U₂` and `L = M₂ * U₂.map _`.
    let U : Matrix (Fin (k + 1)) (Fin (k + 1)) (OC p) := P * E * U₂
    let L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ_[p] := M₂ * U₂.map (algebraMap (OC p) ℂ_[p])
    refine ⟨U, L, ?_, ?_, ?_⟩
    · simp only [U, Matrix.det_mul]
      exact (hP_unit.mul hE_unit).mul hU₂_unit
    · -- Prove `L` is lower triangular (`r < c → L r c = 0`).
      intro r c hrc
      change r < c at hrc
      revert hrc
      refine Fin.cases ?_ ?_ r
      · -- `r = 0`, so `c = c'.succ`.
        refine Fin.cases (fun h => absurd h (lt_irrefl 0)) (fun c' _ => ?_) c
        simp only [L, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_succ]
        have h00 : U₂ 0 c'.succ = 0 := by simp [U₂]
        rw [h00, map_zero, mul_zero, zero_add]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [hM₂_0succ x, zero_mul]
      · -- `r = r'.succ`, so `c = c'.succ` with `r' < c'`.
        intro r'
        refine Fin.cases (fun h => absurd h (not_lt_of_ge (Fin.zero_le _))) (fun c' hrc' => ?_) c
        have hr'c' : r' < c' := Fin.succ_lt_succ_iff.mp hrc'
        have hL_succ : L r'.succ c'.succ = L' r' c' := by
          rw [← hM'U']
          simp only [L, M', Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply,
            Fin.sum_univ_succ]
          have h0c : U₂ 0 c'.succ = 0 := by simp [U₂]
          rw [h0c, map_zero, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [U₂]
        rw [hL_succ]
        exact hL'_tri hr'c'
    · simp only [U, L, M₂, M₁]
      change M * ((algebraMap (OC p) ℂ_[p]).mapMatrix (P * E * U₂)) =
        M * ((algebraMap (OC p) ℂ_[p]).mapMatrix P) *
          ((algebraMap (OC p) ℂ_[p]).mapMatrix E) *
          ((algebraMap (OC p) ℂ_[p]).mapMatrix U₂)
      simp only [map_mul, Matrix.mul_assoc]

/-- **`lem:E2layers` (Simultaneous layers, `spectral-main.tex` lines 13871–13889):**
For any invertible `m × m` joint layer matrix `M` over `ℂ_[p]` acting on `(OC p)^m`,
there exists a unimodular basis change `U ∈ GL_m(OC p)` triangularizing `M` to `L` with
nonzero diagonal pivots `L i i`, whose discounted valuation sum equals `p^{-s} ν_p(det M)`. -/
theorem lem_E2layers (p : Nat.Primes) {m : ℕ} (s : ℤ) (M : Matrix (Fin m) (Fin m) ℂ_[p])
    (hM : M.det ≠ 0) :
    ∃ (U : Matrix (Fin m) (Fin m) (OC p)) (L : Matrix (Fin m) (Fin m) ℂ_[p]),
      IsUnit U.det ∧
      L.BlockTriangular OrderDual.toDual ∧
      M * U.map (algebraMap (OC p) ℂ_[p]) = L ∧
      (∀ i, L i i ≠ 0) ∧
      ∑ i : Fin m, (p.val : ℝ) ^ (-s) * (-Real.log ‖L i i‖) =
        (p.val : ℝ) ^ (-s) * (-Real.log ‖M.det‖) := by
  obtain ⟨U, L, hU, hL_tri, hMU⟩ := lem_E2layers_triangular p M hM
  have hU_norm : ‖(U.map (algebraMap (OC p) ℂ_[p])).det‖ = 1 := by
    change ‖((algebraMap (OC p) ℂ_[p]).mapMatrix U).det‖ = 1
    rw [← RingHom.map_det]
    exact norm_algebraMap_OC_eq_one_of_isUnit hU
  have hL_det : L.det = ∏ i : Fin m, L i i := Matrix.det_of_isLowerTriangular L hL_tri
  have hnorm_eq : ∏ i : Fin m, ‖L i i‖ = ‖M.det‖ := by
    rw [← norm_prod, ← hL_det, ← hMU, Matrix.det_mul, norm_mul, hU_norm, mul_one]
  have hdiag_ne : ∀ i : Fin m, L i i ≠ 0 := by
    intro i hi
    have h0 : ∏ j : Fin m, ‖L j j‖ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hnorm_eq] at h0
    exact hM (norm_eq_zero.mp h0)
  have hlog : ∑ i : Fin m, (-Real.log ‖L i i‖) = -Real.log ‖M.det‖ := by
    rw [Finset.sum_neg_distrib, ← Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (hdiag_ne i)),
      hnorm_eq]
  refine ⟨U, L, hU, hL_tri, hMU, hdiag_ne, ?_⟩
  rw [← Finset.mul_sum, hlog]

/-! ### Base Change and Different Cancellation on `Fontaine.R K = F.A ⊗[ℤ] 𝓞 K` (`lem:E2base`) -/

section BaseChangeDifferent

variable {p : Nat.Primes} (F : Fontaine p)
variable (K : Type) [Field K] [NumberField K]

/-- The local different valuation `δ_p = ν_p(disc K) / [K : ℚ]` (`spectral-main.tex` eq. `E2:different`). -/
def differentVal (p : Nat.Primes) (K : Type) [Field K] [NumberField K] : ℝ :=
  -Real.log ‖(NumberField.discr K : ℂ_[p])‖ / (Module.finrank ℚ K : ℝ)

/-- The embedding matrix `U = (σ(b_τ))_{σ,τ}` of an integral basis of `𝓞 K`
(`spectral-main.tex` lines 13932–13940). -/
def embedMatrix (p : Nat.Primes) (K : Type) [Field K] [NumberField K] :
    Matrix (Fontaine.Branch p K) (Fontaine.Branch p K) ℂ_[p] :=
  Matrix.of fun σ τ => σ (Fontaine.arithBasis p K τ)

lemma branch_card_eq_finrank (p : Nat.Primes) (K : Type) [Field K] [NumberField K] :
    Fintype.card (Fontaine.Branch p K) = Module.finrank ℚ K := by
  simpa [NumberField.RingOfIntegers.rank] using Fontaine.branch_card p K

lemma discr_cast_padic_ne_zero (p : Nat.Primes) (K : Type) [Field K] [NumberField K] :
    (NumberField.discr K : ℂ_[p]) ≠ 0 := by
  exact Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)

/-- `‖det U‖^2 = ‖discr K‖_p` (`spectral-main.tex` eq. `E2:different`). -/
theorem embedMatrix_det_norm_sq (p : Nat.Primes) (K : Type) [Field K] [NumberField K] :
    ‖(embedMatrix p K).det‖ ^ 2 = ‖(NumberField.discr K : ℂ_[p])‖ := by
  rw [← norm_pow]
  exact congrArg norm (Fontaine.branch_det (p := p) (K := K))

lemma embedMatrix_det_ne_zero (p : Nat.Primes) (K : Type) [Field K] [NumberField K] :
    (embedMatrix p K).det ≠ 0 := by
  intro h
  have h0 := embedMatrix_det_norm_sq p K
  rw [h, norm_zero, zero_pow two_ne_zero] at h0
  exact discr_cast_padic_ne_zero p K (norm_eq_zero.mp h0.symm)

/-- **`E2:different` (Embedding matrix valuation):**
`ν_p(det U) = e δ_p / 2` (`spectral-main.tex` line 13939). -/
theorem embedMatrix_det_val (p : Nat.Primes) (K : Type) [Field K] [NumberField K] :
    -Real.log ‖(embedMatrix p K).det‖ =
      (Module.finrank ℚ K : ℝ) * differentVal p K / 2 := by
  unfold differentVal
  have hfin : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hlog : Real.log ‖(NumberField.discr K : ℂ_[p])‖ = 2 * Real.log ‖(embedMatrix p K).det‖ := by
    rw [← embedMatrix_det_norm_sq p K, Real.log_pow]
    norm_num
  rw [hlog]
  field_simp

/-- At each prime `q`, `differentVal q K = (|disc K|.factorization q * log q) / [K : ℚ]`. -/
lemma differentVal_eq_factorization (q : Nat.Primes) (K : Type) [Field K] [NumberField K] :
    differentVal q K =
      ((NumberField.discr K).natAbs.factorization q.val : ℝ) * Real.log q.val /
        (Module.finrank ℚ K : ℝ) := by
  unfold differentVal
  congr 1
  set D : ℤ := NumberField.discr K
  have hD_ne : D ≠ 0 := NumberField.discr_ne_zero K
  have hnat_ne : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD_ne
  have : Fact (Nat.Prime q.val) := ⟨q.prop⟩
  set m : ℕ := D.natAbs / q.val ^ (D.natAbs.factorization q.val)
  have hfac : q.val ^ (D.natAbs.factorization q.val) * m = D.natAbs :=
    Nat.ordProj_mul_ordCompl_eq_self D.natAbs q.val
  have hndvd : ¬ q.val ∣ m := Nat.not_dvd_ordCompl q.prop hnat_ne
  have hcompl_norm : ‖(m : ℚ_[q.val])‖ = 1 := by
    have hle : ‖(m : ℚ_[q.val])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
    refine hle.eq_or_lt.resolve_right fun hlt => hndvd ?_
    have hlt' : ‖((m : ℤ) : ℚ_[q.val])‖ < 1 := by rwa [Int.cast_natCast]
    rw [Padic.norm_intCast_lt_one_iff] at hlt'
    exact Int.natCast_dvd_natCast.mp hlt'
  have h1 : ‖(D : ℂ_[q])‖ = ‖(D : ℚ_[q.val])‖ := by
    rw [← map_intCast (algebraMap ℚ_[q.val] ℂ_[q]), norm_algebraMap']
  have h2 : ‖(D : ℚ_[q.val])‖ = ‖(D.natAbs : ℚ_[q.val])‖ := by
    rcases Int.natAbs_eq D with hD | hD
    · conv_lhs => rw [hD]
      rw [Int.cast_natCast]
    · conv_lhs => rw [hD]
      rw [Int.cast_neg, Int.cast_natCast, norm_neg]
  have hnorm_eq : ‖(D : ℂ_[q])‖ = (q.val : ℝ) ^ (-(D.natAbs.factorization q.val : ℤ)) := by
    rw [h1, h2]
    conv_lhs => rw [← hfac]
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, Padic.norm_p,
      hcompl_norm, mul_one, zpow_neg, zpow_natCast, inv_pow]
  rw [hnorm_eq, Real.log_zpow, Int.cast_neg, Int.cast_natCast]
  ring

/-- Global product-formula cancellation between local differents and the root discriminant
(`spectral-main.tex` eq. `E2:different`):
`∑_{p ∣ disc K} δ_p = (log |disc K|) / [K : ℚ]`. -/
theorem sum_differentVal_eq_logRootDiscr (K : Type) [Field K] [NumberField K] :
    ∑ q ∈ (NumberField.discr K).natAbs.primeFactors.attach,
        differentVal ⟨q.val, Nat.prime_of_mem_primeFactors q.property⟩ K =
      Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) := by
  set D : ℤ := NumberField.discr K
  have hD_ne : D ≠ 0 := NumberField.discr_ne_zero K
  have hnat_ne : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD_ne
  have hrew :
      ∑ q ∈ D.natAbs.primeFactors.attach,
        differentVal ⟨q.val, Nat.prime_of_mem_primeFactors q.property⟩ K =
      ∑ q ∈ D.natAbs.primeFactors.attach,
        ((D.natAbs.factorization q.val : ℝ) * Real.log q.val / (Module.finrank ℚ K : ℝ)) :=
    Finset.sum_congr rfl fun q _ =>
      differentVal_eq_factorization ⟨q.val, Nat.prime_of_mem_primeFactors q.property⟩ K
  rw [hrew, Finset.sum_attach D.natAbs.primeFactors
    (fun q => (D.natAbs.factorization q : ℝ) * Real.log q / (Module.finrank ℚ K : ℝ)),
    ← Finset.sum_div]
  congr 1
  have hprod : (D.natAbs : ℝ) = ∏ q ∈ D.natAbs.primeFactors, (q : ℝ) ^ (D.natAbs.factorization q) := by
    have hnat := Nat.prod_factorization_pow_eq_self hnat_ne
    have hnat' : ∏ q ∈ D.natAbs.primeFactors, q ^ (D.natAbs.factorization q) = D.natAbs := by
      simpa [Finsupp.prod, Nat.support_factorization] using hnat
    exact_mod_cast hnat'.symm
  have habs : |(D : ℝ)| = (D.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [habs, hprod, Real.log_prod]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Real.log_pow]
  · intro q hq
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero)

variable [IsGalois ℚ K]

/-- Component parameter `η_{s,σ}` factoring `F.xi K s = ∏ σ, symEta F K s σ`. -/
def symEta (s : ℕ) : Fontaine.Branch p K → F.R K :=
  (F.factor K s).choose

/-- Parameter ratio `w_{s,σ} = ∏_{τ ≠ σ} η_{s,τ}` satisfying `ξ_s = w_{s,σ} η_{s,σ}`
(`spectral-main.tex` eq. `E2:generator`). -/
def symParamRatio (s : ℕ) (σ : Fontaine.Branch p K) : F.R K :=
  ∏ τ ∈ Finset.univ.erase σ, symEta F K s τ

lemma xi_eq_prod_symEta (s : ℕ) : F.xi K s = ∏ σ, symEta F K s σ :=
  (F.factor K s).choose_spec.1

lemma ev_symEta_self (s : ℕ) (σ : Fontaine.Branch p K) :
    F.ev s σ (symEta F K s σ) = 0 :=
  (F.factor K s).choose_spec.2 σ

/-- `ξ_s = w_{s,σ} * η_{s,σ}` (`spectral-main.tex` eq. `E2:generator`). -/
theorem xi_eq_symParamRatio_mul_symEta (s : ℕ) (σ : Fontaine.Branch p K) :
    F.xi K s = symParamRatio F K s σ * symEta F K s σ := by
  rw [xi_eq_prod_symEta, mul_comm, symParamRatio]
  exact (Finset.mul_prod_erase Finset.univ (symEta F K s) (Finset.mem_univ σ)).symm

lemma symEta_kernel (s : ℕ) (σ : Fontaine.Branch p K) (x : F.R K) :
    F.ev s σ x = 0 ↔ symEta F K s σ ∣ x := by
  constructor
  · intro hx
    have hc : F.xi K s = symEta F K s σ * symParamRatio F K s σ := by
      rw [xi_eq_symParamRatio_mul_symEta, mul_comm]
    have reg := F.xi_regular K s
    rw [hc, mul_mem_nonZeroDivisors] at reg
    have h (τ : Fontaine.Branch p K) : F.ev s τ (x * symParamRatio F K s σ) = 0 := by
      rw [map_mul, mul_eq_zero]
      by_cases hτ : τ = σ
      · exact Or.inl (by rwa [hτ])
      · right
        unfold symParamRatio
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hτ, Finset.mem_univ _⟩)
          (ev_symEta_self F K s τ)
    obtain ⟨y, hy⟩ := F.xi_dvd s _ h
    exact ⟨y, (mul_cancel_right_mem_nonZeroDivisors reg.2).mp
      (by rw [hy, hc, mul_right_comm])⟩
  · rintro ⟨y, rfl⟩
    rw [map_mul, ev_symEta_self, zero_mul]

lemma ev_symEta_ne_zero (s : ℕ) {σ τ : Fontaine.Branch p K} (hne : σ ≠ τ) :
    F.ev s σ (symEta F K s τ) ≠ 0 := by
  intro h
  have vanish : ∀ {x : F.R K}, symEta F K s τ ∣ x → F.ev s σ x = 0 := by
    rintro x ⟨y, rfl⟩
    rw [map_mul, h, zero_mul]
  refine hne (Fontaine.branch_ext fun x => sub_eq_zero.mp ?_)
  rw [← F.ev_test s τ σ x]
  exact vanish ((symEta_kernel F K s τ _).mp (F.ev_test_self s τ x))

lemma ev_symParamRatio_ne_zero (s : ℕ) (σ : Fontaine.Branch p K) :
    F.ev s σ (symParamRatio F K s σ) ≠ 0 := by
  unfold symParamRatio
  rw [map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun τ hτ =>
    ev_symEta_ne_zero F K s (Finset.ne_of_mem_erase hτ).symm

/-- Inductive decomposition modulo a product of `symEta` factors along any list of branches. -/
private lemma list_eta_decomp (s : ℕ) :
    ∀ (L : List (Fontaine.Branch p K)) (y : F.R K),
      ∃ (c : Fin L.length → F.A) (z : F.R K),
        y = (∑ i : Fin L.length, F.incl K (c i) *
              ∏ j ∈ Finset.univ.filter (fun j : Fin L.length => j < i),
                symEta F K s (L.get j)) +
            (∏ j : Fin L.length, symEta F K s (L.get j)) * z := by
  intro L
  induction L with
  | nil =>
    intro y
    refine ⟨Fin.elim0, y, by simp⟩
  | cons σ L' ih =>
    intro y
    let c₀ : F.A := F.br s (F.ev s σ y)
    have hvan : F.ev s σ (y - F.incl K c₀) = 0 := by
      rw [map_sub, F.ev_incl, F.br_spec s (F.norm_ev_le s σ y), sub_self]
    obtain ⟨y₁, hy₁⟩ := (symEta_kernel F K s σ _).mp hvan
    obtain ⟨c', z, hy₁_eq⟩ := ih y₁
    refine ⟨Fin.cons c₀ c', z, ?_⟩
    have hy : y = F.incl K c₀ + symEta F K s σ * y₁ := by
      rw [← hy₁]; ring
    rw [hy, hy₁_eq, mul_add]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, List.get_eq_getElem]
    have h0 : Finset.univ.filter (fun j : Fin (L'.length + 1) => j < 0) = ∅ := by
      ext j; simp
    rw [h0, Finset.prod_empty, mul_one, Finset.mul_sum, add_assoc]
    congr 1
    rw [mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfilt :
        ∏ j ∈ Finset.univ.filter (fun j : Fin (L'.length + 1) => j < i.succ),
          symEta F K s ((σ :: L')[j.val]) =
        symEta F K s σ *
          ∏ j ∈ Finset.univ.filter (fun j : Fin L'.length => j < i),
            symEta F K s (L'[j.val]) := by
      have h0mem : (0 : Fin (L'.length + 1)) ∈
          Finset.univ.filter (fun j : Fin (L'.length + 1) => j < i.succ) := by
        simp [Fin.pos_iff_ne_zero]
      rw [← Finset.mul_prod_erase _ _ h0mem]
      congr 1
      symm
      refine Finset.prod_bij (fun j _ => j.succ) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨Fin.succ_ne_zero j, Fin.succ_lt_succ_iff.mpr hj⟩
      · intro j₁ _ j₂ _ h; exact Fin.succ_injective _ h
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj.1
        exact ⟨j', by simp [Fin.succ_lt_succ_iff.mp hj.2], rfl⟩
      · intro j _; simp
    rw [hfilt]
    ring

/-- Exact equality in `contact_discr`: for any linear order on `Branch p K`, the triangular
products `∏_{τ < σ} ‖ev(s, σ, η_{s, τ})‖` have squared product equal to `‖discr K‖_p`. -/
theorem triangular_eta_prod_norm_sq [LinearOrder (Fontaine.Branch p K)] (s : ℕ) :
    (∏ σ : Fontaine.Branch p K,
      ∏ τ ∈ Finset.univ.filter (· < σ), ‖F.ev s σ (symEta F K s τ)‖) ^ 2 =
    ‖(NumberField.discr K : ℂ_[p])‖ := by
  let x : Fontaine.Branch p K → F.R K := fun τ =>
    ∏ υ ∈ Finset.univ.filter (· < τ), symEta F K s υ
  let X : Matrix (Fontaine.Branch p K) (Fontaine.Branch p K) ℂ_[p] :=
    Matrix.of fun σ τ => F.ev s σ (x τ)
  have hX_tri : X.BlockTriangular OrderDual.toDual := by
    intro σ τ h
    change σ < τ at h
    change F.ev s σ (∏ υ ∈ Finset.univ.filter (· < τ), symEta F K s υ) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, h⟩)
      (ev_symEta_self F K s σ)
  have hX_det_norm :
      ‖X.det‖ = ∏ σ : Fontaine.Branch p K,
        ∏ τ ∈ Finset.univ.filter (· < σ), ‖F.ev s σ (symEta F K s τ)‖ := by
    rw [Matrix.det_of_isLowerTriangular X hX_tri, norm_prod]
    refine Finset.prod_congr rfl fun σ _ => ?_
    change ‖F.ev s σ (∏ τ ∈ Finset.univ.filter (· < σ), symEta F K s τ)‖ = _
    rw [map_prod, norm_prod]
  rw [← hX_det_norm]
  apply le_antisymm
  · exact F.ev_det_bound s x
  · -- Lower bound: expand `F.basis K τ` in terms of `x υ` mod `F.xi K s`.
    let e_iso : Fin (Fintype.card (Fontaine.Branch p K)) ≃o Fontaine.Branch p K :=
      (Finset.orderIsoOfFin Finset.univ Finset.card_univ).trans
        { toFun := Subtype.val
          invFun := fun σ => ⟨σ, Finset.mem_univ σ⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
    let L : List (Fontaine.Branch p K) := List.ofFn e_iso
    have hL_len : L.length = Fintype.card (Fontaine.Branch p K) := List.length_ofFn
    have hdecomp : ∀ τ : Fontaine.Branch p K,
        ∃ (n : Fontaine.Branch p K → F.A) (z : F.R K),
          F.basis K τ = (∑ υ : Fontaine.Branch p K, F.incl K (n υ) * x υ) + F.xi K s * z := by
      intro τ
      obtain ⟨c, z, hτ⟩ := list_eta_decomp F K s L (F.basis K τ)
      let eL : Fin L.length ≃o Fontaine.Branch p K :=
        (Fin.castOrderIso hL_len).trans e_iso
      have hget : ∀ j : Fin L.length, L.get j = eL j := by
        intro j
        simp only [L, eL, List.get_eq_getElem, List.getElem_ofFn, OrderIso.trans_apply,
          Fin.castOrderIso_apply]
        congr 1
      refine ⟨fun υ => c (eL.symm υ), z, ?_⟩
      rw [hτ]
      congr 1
      · refine Fintype.sum_equiv eL.toEquiv _ _ fun i => ?_
        change F.incl K (c i) *
            ∏ j ∈ Finset.univ.filter (fun j : Fin L.length => j < i), symEta F K s (L.get j) =
          F.incl K (c (eL.symm (eL i))) * x (eL i)
        rw [OrderIso.symm_apply_apply]
        congr 1
        dsimp only [x]
        refine Finset.prod_bij (fun j _ => eL j) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact eL.strictMono hj
        · intro j₁ _ j₂ _ h; exact eL.injective h
        · intro υ hυ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hυ
          refine ⟨eL.symm υ, ?_, eL.apply_symm_apply υ⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact eL.lt_iff_lt.mp (by simpa using hυ)
        · intro j _; rw [hget]
      · congr 1
        rw [xi_eq_prod_symEta]
        refine Fintype.prod_equiv eL.toEquiv _ _ fun j => ?_
        change symEta F K s (L.get j) = symEta F K s (eL j)
        rw [hget]
    choose N z hNz using hdecomp
    let Nmat : Matrix (Fontaine.Branch p K) (Fontaine.Branch p K) F.A := Matrix.of fun υ τ => N τ υ
    have hU_eq : embedMatrix p K = X * (F.atShift s).mapMatrix Nmat := by
      ext σ τ
      change σ (Fontaine.arithBasis p K τ) = _
      have h1 : σ (Fontaine.arithBasis p K τ) = F.ev s σ (F.basis K τ) := by
        rw [Fontaine.basis_apply, F.ev_const]
      rw [h1, hNz τ, map_add, map_mul, F.ev_xi, zero_mul, add_zero, map_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun υ _ => ?_
      rw [map_mul, F.ev_incl]
      simp [X, Nmat, mul_comm]
    have hnorm_le : ‖(embedMatrix p K).det‖ ≤ ‖X.det‖ := by
      rw [hU_eq, Matrix.det_mul, ← RingHom.map_det, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_atShift_le s Nmat.det)
    rw [← embedMatrix_det_norm_sq p K]
    convert pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

/-- Product of `‖ev(s, σ, w_{s,σ})‖` over all branches equals `‖discr K‖_p`. -/
theorem prod_norm_ev_symParamRatio (s : ℕ) :
    ∏ σ : Fontaine.Branch p K, ‖F.ev s σ (symParamRatio F K s σ)‖ =
      ‖(NumberField.discr K : ℂ_[p])‖ := by
  -- Equip `Branch p K` with an arbitrary linear order and its dual.
  let eF := Fintype.equivFin (Fontaine.Branch p K)
  let lo : LinearOrder (Fontaine.Branch p K) :=
    LinearOrder.lift' eF eF.injective
  let loDual : LinearOrder (Fontaine.Branch p K) :=
    LinearOrder.lift' (fun σ => Fin.rev (eF σ)) (Fin.rev_injective.comp eF.injective)
  have h1 := @triangular_eta_prod_norm_sq p F K _ _ _ lo s
  have h2 := @triangular_eta_prod_norm_sq p F K _ _ _ loDual s
  have hlt2 : ∀ σ τ : Fontaine.Branch p K,
      (@LT.lt _ loDual.toLT τ σ) ↔ eF σ < eF τ := fun _ _ => Fin.rev_lt_rev
  have h1' :
      (∏ σ : Fontaine.Branch p K,
        ∏ τ ∈ Finset.univ.filter (fun τ => eF τ < eF σ), ‖F.ev s σ (symEta F K s τ)‖) ^ 2 =
      ‖(NumberField.discr K : ℂ_[p])‖ := by
    convert h1 using 2
  have h2' :
      (∏ σ : Fontaine.Branch p K,
        ∏ τ ∈ Finset.univ.filter (fun τ => eF σ < eF τ), ‖F.ev s σ (symEta F K s τ)‖) ^ 2 =
      ‖(NumberField.discr K : ℂ_[p])‖ := by
    convert h2 using 2
    refine Finset.prod_congr rfl fun σ _ => Finset.prod_congr ?_ fun _ _ => rfl
    ext τ
    simp [hlt2]
  have hprod_mul :
      (∏ σ : Fontaine.Branch p K,
        ∏ τ ∈ Finset.univ.filter (fun τ => eF τ < eF σ), ‖F.ev s σ (symEta F K s τ)‖) *
      (∏ σ : Fontaine.Branch p K,
        ∏ τ ∈ Finset.univ.filter (fun τ => eF σ < eF τ), ‖F.ev s σ (symEta F K s τ)‖) =
      ∏ σ : Fontaine.Branch p K, ‖F.ev s σ (symParamRatio F K s σ)‖ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    unfold symParamRatio
    rw [map_prod, norm_prod, ← Finset.prod_union]
    · congr 1
      ext τ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        and_true]
      rw [← ne_iff_lt_or_gt]
      exact eF.injective.ne_iff
    · rw [Finset.disjoint_left]
      intro τ hτ1 hτ2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ1 hτ2
      exact absurd (lt_trans hτ1 hτ2) (lt_irrefl _)
  have hsq :
      (∏ σ : Fontaine.Branch p K, ‖F.ev s σ (symParamRatio F K s σ)‖) ^ 2 =
      ‖(NumberField.discr K : ℂ_[p])‖ ^ 2 := by
    rw [← hprod_mul, mul_pow, h1', h2', sq]
  exact (sq_eq_sq₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Galois equivariance of `‖ev(s, σ, w_{s,σ})‖`: it is independent of `σ : Branch p K`. -/
lemma norm_ev_symParamRatio_const (s : ℕ) (σ σ' : Fontaine.Branch p K) :
    ‖F.ev s σ (symParamRatio F K s σ)‖ = ‖F.ev s σ' (symParamRatio F K s σ')‖ := by
  -- Use Galois transitivity `Normal.algHomEquivAut ℚ ℂ_[p] K` to find `g : K ≃ₐ[ℚ] K` with `σ ∘ g = σ'`.
  let _ : Algebra K ℂ_[p] := σ.toAlgebra
  let eG : Fontaine.Branch p K ≃ (K ≃ₐ[ℚ] K) :=
    (RingHom.equivRatAlgHom K ℂ_[p]).trans (Normal.algHomEquivAut ℚ ℂ_[p] K)
  let g : K ≃ₐ[ℚ] K := eG σ'
  have hg_apply : ∀ x : K, σ (g x) = σ' x :=
    fun x => RingHom.congr_fun (eG.symm_apply_apply σ') x
  have hg_comp : σ.comp g.toRingHom = σ' := RingHom.ext hg_apply
  -- Restrict `g` and `g.symm` to `𝓞 K`.
  let gO : 𝓞 K →+* 𝓞 K := (NumberField.RingOfIntegers.mapAlgEquiv g).toRingHom
  let gO_inv : 𝓞 K →+* 𝓞 K := (NumberField.RingOfIntegers.mapAlgEquiv g.symm).toRingHom
  -- Lift to automorphisms `Φ, Φ_inv : F.R K →+* F.R K`.
  let Φ : F.R K →+* F.R K := F.pair (F.incl K) ((F.const K).comp gO)
  let Φ_inv : F.R K →+* F.R K := F.pair (F.incl K) ((F.const K).comp gO_inv)
  have hΦ_inv : Φ.comp Φ_inv = RingHom.id (F.R K) := by
    apply F.pair_ext
    · intro a; simp [Φ, Φ_inv]
    · intro x
      change Φ (Φ_inv (F.const K x)) = F.const K x
      dsimp only [Φ, Φ_inv]
      rw [F.pair_const, RingHom.comp_apply, F.pair_const, RingHom.comp_apply]
      congr 1
      apply Subtype.ext
      change g (g.symm (x : K)) = (x : K)
      exact g.apply_symm_apply x
  have hΦ_inv' : Φ_inv.comp Φ = RingHom.id (F.R K) := by
    apply F.pair_ext
    · intro a; simp [Φ, Φ_inv]
    · intro x
      change Φ_inv (Φ (F.const K x)) = F.const K x
      dsimp only [Φ, Φ_inv]
      rw [F.pair_const, RingHom.comp_apply, F.pair_const, RingHom.comp_apply]
      congr 1
      apply Subtype.ext
      change g.symm (g (x : K)) = (x : K)
      exact g.symm_apply_apply x
  have hev_Φ : ∀ (τ : Fontaine.Branch p K) (y : F.R K),
      F.ev s τ (Φ y) = F.ev s (τ.comp g.toRingHom) y := by
    intro τ y
    have h : (F.ev s τ).comp Φ = F.ev s (τ.comp g.toRingHom) := by
      apply F.pair_ext
      · intro a; simp [Φ]
      · intro x
        change F.ev s τ (Φ (F.const K x)) = F.ev s (τ.comp g.toRingHom) (F.const K x)
        dsimp only [Φ]
        rw [F.pair_const, RingHom.comp_apply, F.ev_const, F.ev_const]
        rfl
    exact RingHom.congr_fun h y
  have hev_Φ_inv : ∀ (τ : Fontaine.Branch p K) (y : F.R K),
      F.ev s τ (Φ_inv y) = F.ev s (τ.comp g.symm.toRingHom) y := by
    intro τ y
    have h : (F.ev s τ).comp Φ_inv = F.ev s (τ.comp g.symm.toRingHom) := by
      apply F.pair_ext
      · intro a; simp [Φ_inv]
      · intro x
        change F.ev s τ (Φ_inv (F.const K x)) = F.ev s (τ.comp g.symm.toRingHom) (F.const K x)
        dsimp only [Φ_inv]
        rw [F.pair_const, RingHom.comp_apply, F.ev_const, F.ev_const]
        rfl
    exact RingHom.congr_fun h y
  -- Mutual divisibility between `symEta F K s τ` and `Φ (symEta F K s (τ ∘ g))`.
  have heta_norm : ∀ τ : Fontaine.Branch p K,
      ‖F.ev s σ (symEta F K s τ)‖ = ‖F.ev s σ' (symEta F K s (τ.comp g.toRingHom))‖ := by
    intro τ
    have hd1 : symEta F K s τ ∣ Φ (symEta F K s (τ.comp g.toRingHom)) := by
      rw [← symEta_kernel, hev_Φ, ev_symEta_self]
    have hd2' : symEta F K s (τ.comp g.toRingHom) ∣ Φ_inv (symEta F K s τ) := by
      rw [← symEta_kernel, hev_Φ_inv]
      have hcomp : (τ.comp g.toRingHom).comp g.symm.toRingHom = τ := by
        ext x; exact congrArg τ (g.apply_symm_apply x)
      rw [hcomp, ev_symEta_self]
    have hd2 : Φ (symEta F K s (τ.comp g.toRingHom)) ∣ symEta F K s τ := by
      have := map_dvd Φ hd2'
      rwa [show Φ (Φ_inv (symEta F K s τ)) = symEta F K s τ from RingHom.congr_fun hΦ_inv _] at this
    have heq : ‖F.ev s σ (symEta F K s τ)‖ = ‖F.ev s σ (Φ (symEta F K s (τ.comp g.toRingHom)))‖ :=
      le_antisymm (F.norm_ev_le_of_dvd s σ hd2) (F.norm_ev_le_of_dvd s σ hd1)
    rw [heq, hev_Φ, hg_comp]
  unfold symParamRatio
  rw [map_prod, norm_prod, map_prod, norm_prod]
  refine Finset.prod_bij (fun τ _ => τ.comp g.toRingHom) ?_ ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hτ ⊢
    intro h
    apply hτ
    rw [← hg_comp] at h
    ext x
    have hx := RingHom.congr_fun h (g.symm x)
    simpa using hx
  · intro τ₁ _ τ₂ _ h
    ext x
    have hx := RingHom.congr_fun h (g.symm x)
    simpa using hx
  · intro υ hυ
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hυ
    refine ⟨υ.comp g.symm.toRingHom, ?_, ?_⟩
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro h
      apply hυ
      rw [← hg_comp, ← h]
      ext x
      simp
    · ext x; simp
  · intro τ _; exact heta_norm τ

/-- **`E2:generator` (Parameter ratio norm and valuation):**
For every branch `σ : Branch p K`, `‖ev(s, σ, w_{s,σ})‖ ^ [K : ℚ] = ‖discr K‖_p`
and `ν_p(ev(s, σ, w_{s,σ})) = δ_p` (`spectral-main.tex` eq. `E2:generator`). -/
theorem norm_ev_symParamRatio_pow (s : ℕ) (σ : Fontaine.Branch p K) :
    ‖F.ev s σ (symParamRatio F K s σ)‖ ^ Module.finrank ℚ K =
      ‖(NumberField.discr K : ℂ_[p])‖ := by
  have hprod := prod_norm_ev_symParamRatio F K s
  have hconst :
      ∏ τ : Fontaine.Branch p K, ‖F.ev s τ (symParamRatio F K s τ)‖ =
      ‖F.ev s σ (symParamRatio F K s σ)‖ ^ Fintype.card (Fontaine.Branch p K) := by
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun τ _ => norm_ev_symParamRatio_const F K s τ σ
  rw [hconst, branch_card_eq_finrank] at hprod
  exact hprod

theorem val_ev_symParamRatio (s : ℕ) (σ : Fontaine.Branch p K) :
    -Real.log ‖F.ev s σ (symParamRatio F K s σ)‖ = differentVal p K := by
  unfold differentVal
  have hfin : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hlog : Real.log ‖(NumberField.discr K : ℂ_[p])‖ =
      (Module.finrank ℚ K : ℝ) * Real.log ‖F.ev s σ (symParamRatio F K s σ)‖ := by
    rw [← norm_ev_symParamRatio_pow F K s σ, Real.log_pow]
  rw [hlog]
  field_simp

/-- The joint layer matrix `diag_σ(ev(s, σ, w_{s,σ})^j) * U` at layer `j`
(`spectral-main.tex` line 13997). -/
def jointLayerMatrix (s j : ℕ) :
    Matrix (Fontaine.Branch p K) (Fontaine.Branch p K) ℂ_[p] :=
  Matrix.diagonal (fun σ => F.ev s σ (symParamRatio F K s σ) ^ j) * embedMatrix p K

/-- Algebraic action of the joint layer map (`spectral-main.tex` lines 13992–13999):
for `e` base layer values `y : Branch p K → F.A`, dividing `∑_ℓ (ξ_s^j y_ℓ) ⊗ b_ℓ` by `η_{s,σ}^j`
leaves `w_{s,σ}^j * ∑_ℓ y_ℓ ⊗ b_ℓ`, whose evaluation at `(s, σ)` equals
`(jointLayerMatrix F K s j *ᵥ (F.atShift s ∘ y)) σ`. -/
theorem jointLayerMatrix_action (s j : ℕ) (σ : Fontaine.Branch p K)
    (y : Fontaine.Branch p K → F.A) :
    (∑ ℓ : Fontaine.Branch p K, F.incl K (F.ξ s ^ j * y ℓ) * F.basis K ℓ =
      symEta F K s σ ^ j *
        (symParamRatio F K s σ ^ j * ∑ ℓ : Fontaine.Branch p K, F.incl K (y ℓ) * F.basis K ℓ)) ∧
    F.ev s σ (symParamRatio F K s σ ^ j * ∑ ℓ : Fontaine.Branch p K, F.incl K (y ℓ) * F.basis K ℓ) =
      (jointLayerMatrix F K s j).mulVec (fun ℓ => F.atShift s (y ℓ)) σ := by
  constructor
  · have hxi : F.incl K (F.ξ s ^ j) = symEta F K s σ ^ j * symParamRatio F K s σ ^ j := by
      rw [map_pow, ← Fontaine.xi, xi_eq_symParamRatio_mul_symEta F K s σ, mul_pow, mul_comm]
    rw [← mul_assoc, ← hxi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [map_mul, mul_assoc]
  · rw [map_mul, map_pow, map_sum, Finset.mul_sum]
    simp only [jointLayerMatrix, Matrix.mulVec, dotProduct, Matrix.diagonal_mul,
      embedMatrix, Matrix.of_apply]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [map_mul, F.ev_incl, Fontaine.basis_apply, F.ev_const]
    ring

/-- The joint layer matrix is invertible over `ℂ_[p]` (`spectral-main.tex` line 14000). -/
lemma jointLayerMatrix_det_ne_zero (s j : ℕ) :
    (jointLayerMatrix F K s j).det ≠ 0 := by
  unfold jointLayerMatrix
  rw [Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero ?_ (embedMatrix_det_ne_zero p K)
  exact Finset.prod_ne_zero_iff.mpr fun σ _ => pow_ne_zero j (ev_symParamRatio_ne_zero F K s σ)

/-- Kernel induction step (`spectral-main.tex` lines 14000–14001):
vanishing of the joint layer output forces every base copy `F.atShift s (y ℓ)` to vanish. -/
theorem jointLayerMatrix_ker_eq_zero (s j : ℕ) (v : Fontaine.Branch p K → ℂ_[p])
    (hv : (jointLayerMatrix F K s j).mulVec v = 0) : v = 0 := by
  have hunit : IsUnit (jointLayerMatrix F K s j).det :=
    isUnit_iff_ne_zero.mpr (jointLayerMatrix_det_ne_zero F K s j)
  have hinv := Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_iff_isUnit_det _ |>.mpr hunit)
  exact hinv (by simpa using hv)

/-- **`lem:E2base` layer-`j` determinant valuation (`spectral-main.tex` line 14007):**
`ν_p(det(jointLayerMatrix F K s j)) = e * (j + 1/2) * δ_p`. -/
theorem jointLayerMatrix_det_val (s j : ℕ) :
    -Real.log ‖(jointLayerMatrix F K s j).det‖ =
      (Module.finrank ℚ K : ℝ) * ((j : ℝ) + 1 / 2) * differentVal p K := by
  unfold jointLayerMatrix
  have hdiag_ne : (∏ σ : Fontaine.Branch p K, F.ev s σ (symParamRatio F K s σ) ^ j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun σ _ => pow_ne_zero j (ev_symParamRatio_ne_zero F K s σ)
  rw [Matrix.det_mul, Matrix.det_diagonal, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hdiag_ne) (norm_ne_zero_iff.mpr (embedMatrix_det_ne_zero p K)),
    neg_add, embedMatrix_det_val, norm_prod,
    Real.log_prod (fun σ _ => norm_ne_zero_iff.mpr (pow_ne_zero j (ev_symParamRatio_ne_zero F K s σ)))]
  have hsum :
      -(∑ σ : Fontaine.Branch p K, Real.log ‖F.ev s σ (symParamRatio F K s σ) ^ j‖) =
      (Module.finrank ℚ K : ℝ) * (j : ℝ) * differentVal p K := by
    rw [← Finset.sum_neg_distrib]
    have hterm : ∀ σ : Fontaine.Branch p K,
        -Real.log ‖F.ev s σ (symParamRatio F K s σ) ^ j‖ = (j : ℝ) * differentVal p K := by
      intro σ
      rw [norm_pow, Real.log_pow, ← val_ev_symParamRatio F K s σ]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, branch_card_eq_finrank, nsmul_eq_mul]
    ring
  rw [hsum]
  ring

/-- **`lem:E2base` summed colength identity (`spectral-main.tex` line 14009):**
`∑_{j=0}^{q-1} ν_p(det(jointLayerMatrix F K s j)) = e * q^2 * δ_p / 2`. -/
theorem lem_E2base_colength_sum (s q : ℕ) :
    ∑ j ∈ Finset.range q, (-Real.log ‖(jointLayerMatrix F K s j).det‖) =
      (Module.finrank ℚ K : ℝ) * (q : ℝ) ^ 2 * differentVal p K / 2 := by
  simp_rw [jointLayerMatrix_det_val]
  have hsum_half : ∑ j ∈ Finset.range q, ((j : ℝ) + 1 / 2) = (q : ℝ) ^ 2 / 2 := by
    induction q with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hfac :
      ∑ j ∈ Finset.range q, (Module.finrank ℚ K : ℝ) * ((j : ℝ) + 1 / 2) * differentVal p K =
      (Module.finrank ℚ K : ℝ) * differentVal p K * ∑ j ∈ Finset.range q, ((j : ℝ) + 1 / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfac, hsum_half]
  ring

/-- **`lem:E2base` multi-row discounted base-change identity (`spectral-main.tex` eq. `E2:base`):**
Summing over `d` rows of orders `q i` with discount `p^{-s}`, the excess over `e` base copies
equals `(e * δ_p / 2) * p^{-s} * ∑_i (q i)^2`. -/
theorem lem_E2base_rows_discounted {d : ℕ} (s : ℕ) (q : Fin d → ℕ) :
    (∑ i : Fin d, ∑ j ∈ Finset.range (q i),
      (p.val : ℝ) ^ (-(s : ℤ)) * (-Real.log ‖(jointLayerMatrix F K s j).det‖)) /
        (Module.finrank ℚ K : ℝ) =
      (differentVal p K / 2) * (p.val : ℝ) ^ (-(s : ℤ)) * ∑ i : Fin d, (q i : ℝ) ^ 2 := by
  have hfin : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have h1 :
      ∑ i : Fin d, ∑ j ∈ Finset.range (q i),
        (p.val : ℝ) ^ (-(s : ℤ)) * (-Real.log ‖(jointLayerMatrix F K s j).det‖) =
      (Module.finrank ℚ K : ℝ) *
        ((differentVal p K / 2) * (p.val : ℝ) ^ (-(s : ℤ)) * ∑ i : Fin d, (q i : ℝ) ^ 2) := by
    simp_rw [← Finset.mul_sum, lem_E2base_colength_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, mul_div_cancel_left₀ _ hfin]

end BaseChangeDifferent

end SimultaneousLayersAndBaseChange

/-! ## Section 4: Archimedean Quotient Metric on `Sym^n(ℂ^2)`, `eq:E2:GS`, and `eq:E2:heights` -/

section ArchimedeanSymMetric

/-- Number of `0`-entries in a binary word `w : Fin n → Fin 2`. -/
def wordWeight {n : ℕ} (w : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => w k = 0)).card

lemma wordWeight_le {n : ℕ} (w : Fin n → Fin 2) : wordWeight w ≤ n := by
  unfold wordWeight
  calc (Finset.univ.filter (fun k : Fin n => w k = 0)).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

/-- Weight of a binary word as an element of `Fin (n + 1)`. -/
def wordWeightFin {n : ℕ} (w : Fin n → Fin 2) : Fin (n + 1) :=
  ⟨wordWeight w, Nat.lt_succ_of_le (wordWeight_le w)⟩

private lemma fin_two_eq (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- Number of binary words of length `n` and weight `i` equals `n.choose i`. -/
lemma card_words_of_weight (n : ℕ) (i : Fin (n + 1)) :
    (Finset.univ.filter (fun w : Fin n → Fin 2 => wordWeight w = i.val)).card = n.choose i.val := by
  have hbij :
      (Finset.univ.filter (fun w : Fin n → Fin 2 => wordWeight w = i.val)).card =
      ((Finset.univ : Finset (Fin n)).powersetCard i.val).card := by
    refine Finset.card_bij
      (fun w _ => Finset.univ.filter (fun k : Fin n => w k = 0)) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hw⟩
    · intro w₁ _ w₂ _ heq
      funext k
      have hiff : w₁ k = 0 ↔ w₂ k = 0 := by
        have hk := Finset.ext_iff.mp heq k
        simpa using hk
      rcases fin_two_eq (w₁ k) with h1 | h1 <;> rcases fin_two_eq (w₂ k) with h2 | h2
      · rw [h1, h2]
      · exact absurd (hiff.mp h1) (by rw [h2]; decide)
      · exact absurd (hiff.mpr h2) (by rw [h1]; decide)
      · rw [h1, h2]
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨fun k => if k ∈ S then 0 else 1, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold wordWeight
        convert hS.2 using 2
        ext k
        simp
      · ext k
        simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The `n`-th tensor power matrix `M^{⊗ n}` acting on `(Fin n → Fin 2) → ℂ`. -/
def tensorPowMat (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun w w' => ∏ k : Fin n, M (w k) (w' k)

lemma tensorPowMat_one (n : ℕ) :
    tensorPowMat n (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext w w'
  simp only [tensorPowMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : w = w'
  · subst h
    simp
  · rw [ite_eq_right h]
    have hex : ∃ k : Fin n, w k ≠ w' k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨k, hk⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

lemma tensorPowMat_mul (n : ℕ) (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorPowMat n (M₁ * M₂) = tensorPowMat n M₁ * tensorPowMat n M₂ := by
  ext w w'
  simp only [tensorPowMat, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tensorPowMat_conjTranspose (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorPowMat n Mᴴ = (tensorPowMat n M)ᴴ := by
  ext w w'
  simp [tensorPowMat, Matrix.conjTranspose_apply]

lemma tensorPowMat_unitary (n : ℕ) {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U * Uᴴ = 1) :
    tensorPowMat n U * (tensorPowMat n U)ᴴ = 1 := by
  rw [← tensorPowMat_conjTranspose, ← tensorPowMat_mul, hU, tensorPowMat_one]

/-- Standard Hermitian inner product on `(ℂ^2)^{⊗ n}` (`(Fin n → Fin 2) → ℂ`). -/
def tensorInner (n : ℕ) (x y : (Fin n → Fin 2) → ℂ) : ℂ :=
  ∑ w : Fin n → Fin 2, star (x w) * y w

lemma tensorInner_vecMul_unitary (n : ℕ) {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U * Uᴴ = 1)
    (x y : (Fin n → Fin 2) → ℂ) :
    tensorInner n (Matrix.vecMul x (tensorPowMat n U)) (Matrix.vecMul y (tensorPowMat n U)) =
      tensorInner n x y := by
  have hTU := tensorPowMat_unitary n hU
  unfold tensorInner
  simp only [Matrix.vecMul, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w₂ _ => ?_
  rw [Finset.sum_comm]
  have hinner :
      ∑ w₁ : Fin n → Fin 2,
        ∑ w' : Fin n → Fin 2,
          star (x w₁) * star (tensorPowMat n U w₁ w') * (y w₂ * tensorPowMat n U w₂ w') =
      ∑ w₁ : Fin n → Fin 2,
        star (x w₁) * y w₂ *
          ((tensorPowMat n U * (tensorPowMat n U)ᴴ) w₂ w₁) := by
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    simp only [Matrix.conjTranspose_apply]
    ring
  rw [hinner, hTU]
  rw [Finset.sum_eq_single w₂]
  · simp
  · intro w₁ _ hne
    simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ w₂) h

/-- Shortest tensor representative of the `i`-th monomial `e₀^i e₁^{n-i}`: the average of all
`C(n, i)` orthogonal words of weight `i` (`spectral-main.tex` lines 14277–14279). -/
def symAvgVec (n : ℕ) (i : Fin (n + 1)) : (Fin n → Fin 2) → ℂ :=
  fun w => if wordWeight w = i.val then ((n.choose i.val : ℝ)⁻¹ : ℂ) else 0

lemma choose_pos_of_fin {n : ℕ} (i : Fin (n + 1)) : 0 < n.choose i.val :=
  Nat.choose_pos (Nat.lt_succ_iff.mp i.isLt)

/-- Orthonormality with weight `C(n, i)⁻¹` of the average tensor representatives. -/
lemma tensorInner_symAvgVec (n : ℕ) (i j : Fin (n + 1)) :
    tensorInner n (symAvgVec n i) (symAvgVec n j) =
      if i = j then ((n.choose i.val : ℝ)⁻¹ : ℂ) else 0 := by
  unfold tensorInner symAvgVec
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    have hrew :
        ∑ w : Fin n → Fin 2,
          star (if wordWeight w = i.val then ((n.choose i.val : ℝ)⁻¹ : ℂ) else 0) *
            (if wordWeight w = i.val then ((n.choose i.val : ℝ)⁻¹ : ℂ) else 0) =
        ∑ _w ∈ Finset.univ.filter (fun w : Fin n → Fin 2 => wordWeight w = i.val),
          (((n.choose i.val : ℝ)⁻¹ : ℂ) * ((n.choose i.val : ℝ)⁻¹ : ℂ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> simp
    rw [hrew, Finset.sum_const, card_words_of_weight, nsmul_eq_mul]
    have hpos : (n.choose i.val : ℂ) ≠ 0 := by exact_mod_cast (choose_pos_of_fin i).ne'
    norm_cast
    field_simp [hpos]
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs with h1 h2
    · exact absurd (Fin.ext (h1.symm.trans h2)) hij
    · simp
    · simp
    · simp

/-- **Cauchy–Schwarz optimality (`spectral-main.tex` lines 14276–14279):**
The average `symAvgVec n i` has squared norm `C(n, i)⁻¹`, and every tensor `t` mapping to
the `i`-th monomial (`∑_{wt(w)=i} t w = 1`) has squared norm at least `C(n, i)⁻¹`. -/
theorem symAvgVec_shortest_representative (n : ℕ) (i : Fin (n + 1)) :
    (∑ w : Fin n → Fin 2, ‖symAvgVec n i w‖ ^ 2 = (n.choose i.val : ℝ)⁻¹) ∧
    ∀ t : (Fin n → Fin 2) → ℂ,
      (∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 2 => wordWeight w = i.val), t w) = 1 →
      (n.choose i.val : ℝ)⁻¹ ≤ ∑ w : Fin n → Fin 2, ‖t w‖ ^ 2 := by
  constructor
  · have h := congrArg Complex.re (tensorInner_symAvgVec n i i)
    rw [ite_eq_left rfl, ← Complex.ofReal_inv, Complex.ofReal_re] at h
    rw [← h]
    unfold tensorInner
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  · intro t ht
    set S := Finset.univ.filter (fun w : Fin n → Fin 2 => wordWeight w = i.val)
    have hcard : (S.card : ℝ) = (n.choose i.val : ℝ) := by
      exact_mod_cast card_words_of_weight n i
    have hpos : (0 : ℝ) < (n.choose i.val : ℝ) := by exact_mod_cast choose_pos_of_fin i
    have h1 : (1 : ℝ) ≤ ∑ w ∈ S, ‖t w‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖∑ w ∈ S, t w‖ := by rw [ht]
        _ ≤ ∑ w ∈ S, ‖t w‖ := norm_sum_le _ _
    have h2 : (1 : ℝ) ≤ (∑ w ∈ S, ‖t w‖) ^ 2 := by nlinarith
    have hcs : (∑ w ∈ S, ‖t w‖) ^ 2 ≤ (S.card : ℝ) * ∑ w ∈ S, ‖t w‖ ^ 2 := by
      have hnn : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (‖t x‖ - ‖t y‖) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ x ∈ S, ∑ y ∈ S, (‖t x‖ - ‖t y‖) ^ 2 =
          2 * (S.card : ℝ) * ∑ x ∈ S, ‖t x‖ ^ 2 - 2 * (∑ x ∈ S, ‖t x‖) ^ 2 := by
        have h1 : ∀ x ∈ S, ∑ y ∈ S, (‖t x‖ - ‖t y‖) ^ 2 =
            (S.card : ℝ) * ‖t x‖ ^ 2 - 2 * ‖t x‖ * ∑ y ∈ S, ‖t y‖ + ∑ y ∈ S, ‖t y‖ ^ 2 := by
          intro x _
          have hsub : ∑ y ∈ S, (‖t x‖ - ‖t y‖) ^ 2 =
              ∑ _y ∈ S, ‖t x‖ ^ 2 - 2 * ‖t x‖ * ∑ y ∈ S, ‖t y‖ + ∑ y ∈ S, ‖t y‖ ^ 2 := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ => by ring
          rw [hsub, Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ x ∈ S, 2 * ‖t x‖ = 2 * ∑ x ∈ S, ‖t x‖ := (Finset.mul_sum _ _ _).symm
        rw [h2]
        ring
      linarith
    have hsub : ∑ w ∈ S, ‖t w‖ ^ 2 ≤ ∑ w : Fin n → Fin 2, ‖t w‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun w => sq_nonneg _
    rw [hcard] at hcs
    have h3 : (1 : ℝ) ≤ (n.choose i.val : ℝ) * ∑ w : Fin n → Fin 2, ‖t w‖ ^ 2 := by
      calc (1 : ℝ) ≤ (n.choose i.val : ℝ) * ∑ w ∈ S, ‖t w‖ ^ 2 := h2.trans hcs
        _ ≤ (n.choose i.val : ℝ) * ∑ w : Fin n → Fin 2, ‖t w‖ ^ 2 := by gcongr
    exact (inv_le_iff_one_le_mul₀' hpos).mpr h3

/-- The quotient Hermitian inner product on `Sym^n(ℂ^2)` induced from `(ℂ^2)^{⊗ n}`:
`⟪u, v⟫_{Sym^n} = ∑_{l=0}^n C(n, l)⁻¹ ū_l v_l`. -/
def symQuotInner (n : ℕ) (u v : Fin (n + 1) → ℂ) : ℂ :=
  ∑ l : Fin (n + 1), ((n.choose l.val : ℝ)⁻¹ : ℂ) * star (u l) * v l

/-- Squared quotient norm on `Sym^n(ℂ^2)`: `‖u‖_{Sym^n}^2 = ∑_{l=0}^n C(n, l)⁻¹ ‖u_l‖^2`. -/
def symQuotNormSq (n : ℕ) (u : Fin (n + 1) → ℂ) : ℝ :=
  ∑ l : Fin (n + 1), (n.choose l.val : ℝ)⁻¹ * ‖u l‖ ^ 2

/-- Quotient norm on `Sym^n(ℂ^2)`: `‖u‖_{Sym^n} = √(∑_{l=0}^n C(n, l)⁻¹ ‖u_l‖^2)`. -/
def symQuotNorm (n : ℕ) (u : Fin (n + 1) → ℂ) : ℝ :=
  Real.sqrt (symQuotNormSq n u)

lemma symQuotNormSq_nonneg (n : ℕ) (u : Fin (n + 1) → ℂ) : 0 ≤ symQuotNormSq n u :=
  Finset.sum_nonneg fun l _ => mul_nonneg (by positivity) (sq_nonneg _)

lemma symQuotInner_self (n : ℕ) (u : Fin (n + 1) → ℂ) :
    symQuotInner n u u = (symQuotNormSq n u : ℂ) := by
  unfold symQuotInner symQuotNormSq
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, RCLike.star_def, Complex.conj_mul']
  push_cast
  ring

lemma symQuotInner_smul_left (n : ℕ) (c : ℂ) (u v : Fin (n + 1) → ℂ) :
    symQuotInner n (c • u) v = star c * symQuotInner n u v := by
  unfold symQuotInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

lemma symQuotInner_smul_right (n : ℕ) (c : ℂ) (u v : Fin (n + 1) → ℂ) :
    symQuotInner n u (c • v) = c * symQuotInner n u v := by
  unfold symQuotInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma symQuotNorm_smul (n : ℕ) (c : ℂ) (u : Fin (n + 1) → ℂ) :
    symQuotNorm n (c • u) = ‖c‖ * symQuotNorm n u := by
  unfold symQuotNorm symQuotNormSq
  have h :
      ∑ l : Fin (n + 1), (n.choose l.val : ℝ)⁻¹ * ‖(c • u) l‖ ^ 2 =
      ‖c‖ ^ 2 * ∑ l : Fin (n + 1), (n.choose l.val : ℝ)⁻¹ * ‖u l‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    ring
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Symmetric multinomial identity:
`C(n, l) * C(l, j) * C(n - l, i - j) = C(n, i) * C(i, j) * C(n - i, l - j)`. -/
private lemma choose_multinomial_symm {n i l j : ℕ} (hi : i ≤ n) (hl : l ≤ n)
    (hji : j ≤ i) (hjl : j ≤ l) (hil : i + l ≤ n + j) :
    n.choose l * l.choose j * (n - l).choose (i - j) =
      n.choose i * i.choose j * (n - i).choose (l - j) := by
  have hsym : ∀ a b : ℕ, a ≤ n → b ≤ n → j ≤ a → j ≤ b → a + b ≤ n + j →
      n.choose b * b.choose j * (n - b).choose (a - j) =
        n.choose j * (n - j).choose ((a - j) + (b - j)) * ((a - j) + (b - j)).choose (b - j) := by
    intro a b _ hb hja hjb hab
    have h1 : n.choose b * b.choose j = n.choose j * (n - j).choose (b - j) := by
      have hcard_pos : 0 < j.factorial * (b - j).factorial * (n - b).factorial := by positivity
      have hL : n.choose b * b.choose j * (j.factorial * (b - j).factorial * (n - b).factorial) =
          n.factorial := by
        calc n.choose b * b.choose j * (j.factorial * (b - j).factorial * (n - b).factorial)
            = n.choose b * (b.choose j * j.factorial * (b - j).factorial) * (n - b).factorial := by ring
          _ = n.choose b * b.factorial * (n - b).factorial := by rw [Nat.choose_mul_factorial_mul_factorial hjb]
          _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hb
      have hR : n.choose j * (n - j).choose (b - j) * (j.factorial * (b - j).factorial * (n - b).factorial) =
          n.factorial := by
        have hsub : (n - j) - (b - j) = n - b := by omega
        calc n.choose j * (n - j).choose (b - j) * (j.factorial * (b - j).factorial * (n - b).factorial)
            = n.choose j * j.factorial * ((n - j).choose (b - j) * (b - j).factorial * ((n - j) - (b - j)).factorial) := by
              rw [hsub]; ring
          _ = n.choose j * j.factorial * (n - j).factorial := by
              rw [Nat.choose_mul_factorial_mul_factorial (by omega : b - j ≤ n - j)]
          _ = n.factorial := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ n)
      exact Nat.eq_of_mul_eq_mul_right hcard_pos (hL.trans hR.symm)
    rw [h1, mul_assoc, mul_assoc]
    congr 1
    have hcard_pos : 0 < (b - j).factorial * (a - j).factorial * (n - j - ((a - j) + (b - j))).factorial := by
      positivity
    have hsub1 : (n - j) - (b - j) = n - b := by omega
    have hsub2 : (n - b) - (a - j) = n - j - ((a - j) + (b - j)) := by omega
    have hsub3 : ((a - j) + (b - j)) - (b - j) = a - j := by omega
    have hL : (n - j).choose (b - j) * (n - b).choose (a - j) *
        ((b - j).factorial * (a - j).factorial * (n - j - ((a - j) + (b - j))).factorial) =
        (n - j).factorial := by
      calc (n - j).choose (b - j) * (n - b).choose (a - j) *
            ((b - j).factorial * (a - j).factorial * (n - j - ((a - j) + (b - j))).factorial)
          = (n - j).choose (b - j) * (b - j).factorial *
              ((n - b).choose (a - j) * (a - j).factorial * ((n - b) - (a - j)).factorial) := by
            rw [hsub2]; ring
        _ = (n - j).choose (b - j) * (b - j).factorial * ((n - j) - (b - j)).factorial := by
            rw [Nat.choose_mul_factorial_mul_factorial (by omega : a - j ≤ n - b), hsub1]
        _ = (n - j).factorial := Nat.choose_mul_factorial_mul_factorial (by omega : b - j ≤ n - j)
    have hR : (n - j).choose ((a - j) + (b - j)) * ((a - j) + (b - j)).choose (b - j) *
        ((b - j).factorial * (a - j).factorial * (n - j - ((a - j) + (b - j))).factorial) =
        (n - j).factorial := by
      calc (n - j).choose ((a - j) + (b - j)) * ((a - j) + (b - j)).choose (b - j) *
            ((b - j).factorial * (a - j).factorial * (n - j - ((a - j) + (b - j))).factorial)
          = (n - j).choose ((a - j) + (b - j)) *
              (((a - j) + (b - j)).choose (b - j) * (b - j).factorial * (((a - j) + (b - j)) - (b - j)).factorial) *
              (n - j - ((a - j) + (b - j))).factorial := by
            rw [hsub3]; ring
        _ = (n - j).choose ((a - j) + (b - j)) * ((a - j) + (b - j)).factorial *
              (n - j - ((a - j) + (b - j))).factorial := by
            rw [Nat.choose_mul_factorial_mul_factorial (by omega : b - j ≤ (a - j) + (b - j))]
        _ = (n - j).factorial := Nat.choose_mul_factorial_mul_factorial (by omega : (a - j) + (b - j) ≤ n - j)
    exact Nat.eq_of_mul_eq_mul_right hcard_pos (hL.trans hR.symm)
  rw [hsym i l hi hl hji hjl hil, hsym l i hl hi hjl hji (by omega)]
  have hcomm : (i - j) + (l - j) = (l - j) + (i - j) := add_comm _ _
  have hsymc : ((l - j) + (i - j)).choose (l - j) = ((l - j) + (i - j)).choose (i - j) :=
    Nat.choose_symm_of_eq_add rfl
  rw [hcomm, hsymc]

/-- Key intertwining identity between `tensorPowMat n M` and `symPowMat n M`:
for any `2 × 2` matrix `M` over `ℂ`,
`symAvgVec n i ᵥ* tensorPowMat n M = ∑ l, symPowMat n M i l • symAvgVec n l`. -/
lemma symAvgVec_vecMul_tensorPowMat (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin (n + 1)) :
    Matrix.vecMul (symAvgVec n i) (tensorPowMat n M) =
      fun w' => ∑ l : Fin (n + 1), symPowMat n M i l * symAvgVec n l w' := by
  funext w'
  set l : Fin (n + 1) := wordWeightFin w'
  have hl_val : wordWeight w' = l.val := rfl
  -- Simplify RHS to `(n.choose l)⁻¹ * symPowMat n M i l`.
  have hrhs :
      ∑ l' : Fin (n + 1), symPowMat n M i l' * symAvgVec n l' w' =
      ((n.choose l.val : ℝ)⁻¹ : ℂ) * symPowMat n M i l := by
    rw [Finset.sum_eq_single l]
    · simp [symAvgVec, hl_val, mul_comm]
    · intro l' _ hne
      have hne' : wordWeight w' ≠ l'.val := fun h => hne (Fin.ext (hl_val.symm.trans h)).symm
      simp [symAvgVec, hne']
    · intro h; exact absurd (Finset.mem_univ l) h
  rw [hrhs]
  -- Simplify LHS to `(n.choose i)⁻¹ * ∑_{wt(w)=i} ∏_k M (w k) (w' k)`.
  have hlhs :
      Matrix.vecMul (symAvgVec n i) (tensorPowMat n M) w' =
      ((n.choose i.val : ℝ)⁻¹ : ℂ) *
        ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 2 => wordWeight w = i.val),
          ∏ k : Fin n, M (w k) (w' k) := by
    simp only [Matrix.vecMul, dotProduct, tensorPowMat, Matrix.of_apply, symAvgVec]
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  rw [hlhs]
  -- Reduce to clearing denominators: `C(n, l) * ∑_{wt(w)=i} ∏ M = C(n, i) * symPowMat n M i l`.
  have hi_pos : (n.choose i.val : ℂ) ≠ 0 := by exact_mod_cast (choose_pos_of_fin i).ne'
  have hl_pos : (n.choose l.val : ℂ) ≠ 0 := by exact_mod_cast (choose_pos_of_fin l).ne'
  suffices hclear :
      (n.choose l.val : ℂ) *
        ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 2 => wordWeight w = i.val),
          ∏ k : Fin n, M (w k) (w' k) =
      (n.choose i.val : ℂ) * symPowMat n M i l by
    have hclear' : ((n.choose i.val : ℝ) : ℂ)⁻¹ *
        ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 2 => wordWeight w = i.val),
          ∏ k : Fin n, M (w k) (w' k) =
        ((n.choose l.val : ℝ) : ℂ)⁻¹ * symPowMat n M i l := by
      have hi_pos' : ((n.choose i.val : ℝ) : ℂ) ≠ 0 := by simpa using hi_pos
      have hl_pos' : ((n.choose l.val : ℝ) : ℂ) ≠ 0 := by simpa using hl_pos
      rw [inv_mul_eq_iff_eq_mul₀ hi_pos', ← mul_assoc, mul_comm ((n.choose i.val : ℝ) : ℂ),
        mul_assoc, eq_inv_mul_iff_mul_eq₀ hl_pos']
      simpa using hclear
    simpa only [Complex.ofReal_inv] using hclear'
  -- Compute `∑_{wt(w)=i} ∏_k M (w k) (w' k)` by partitioning `A = {k | w k = 0}` against `S = {k | w' k = 0}`.
  set S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => w' k = 0)
  have hS_card : S.card = l.val := hl_val
  have hSc_card : Sᶜ.card = n - l.val := by
    rw [Finset.card_compl, Fintype.card_fin, hS_card]
  have hword_sum :
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 2 => wordWeight w = i.val),
        ∏ k : Fin n, M (w k) (w' k) =
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard i.val,
        M 0 0 ^ (A ∩ S).card * M 0 1 ^ (A ∩ Sᶜ).card *
          M 1 0 ^ (Aᶜ ∩ S).card * M 1 1 ^ (Aᶜ ∩ Sᶜ).card := by
    refine Finset.sum_bij (fun w _ => Finset.univ.filter (fun k : Fin n => w k = 0)) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hw⟩
    · intro w₁ _ w₂ _ heq
      funext k
      have hiff : w₁ k = 0 ↔ w₂ k = 0 := by
        have hk := Finset.ext_iff.mp heq k; simpa using hk
      rcases fin_two_eq (w₁ k) with h1 | h1 <;>
        rcases fin_two_eq (w₂ k) with h2 | h2
      · rw [h1, h2]
      · exact absurd (hiff.mp h1) (by rw [h2]; decide)
      · exact absurd (hiff.mpr h2) (by rw [h1]; decide)
      · rw [h1, h2]
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      refine ⟨fun k => if k ∈ A then 0 else 1, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold wordWeight
        convert hA.2 using 2; ext k; simp
      · ext k; simp
    · intro w _
      set A := Finset.univ.filter (fun k : Fin n => w k = 0)
      have hpart1 : (Finset.univ : Finset (Fin n)) = (A ∩ S) ∪ (A ∩ Sᶜ) ∪ (Aᶜ ∩ S) ∪ (Aᶜ ∩ Sᶜ) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_inter, Finset.mem_compl,
          true_iff]
        by_cases h1 : k ∈ A <;> by_cases h2 : k ∈ S <;> simp [h1, h2]
      have hd1 : Disjoint (A ∩ S) (A ∩ Sᶜ) :=
        Finset.disjoint_left.mpr fun k h1 h2 => (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
      have hd2 : Disjoint ((A ∩ S) ∪ (A ∩ Sᶜ)) (Aᶜ ∩ S) :=
        Finset.disjoint_left.mpr fun k h1 h2 => by
          have hA : k ∈ A := by
            rcases Finset.mem_union.mp h1 with h | h <;> exact (Finset.mem_inter.mp h).1
          exact (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) hA
      have hd3 : Disjoint ((A ∩ S) ∪ (A ∩ Sᶜ) ∪ (Aᶜ ∩ S)) (Aᶜ ∩ Sᶜ) :=
        Finset.disjoint_left.mpr fun k h1 h2 => by
          have hnA := Finset.mem_compl.mp (Finset.mem_inter.mp h2).1
          have hnS := Finset.mem_compl.mp (Finset.mem_inter.mp h2).2
          rcases Finset.mem_union.mp h1 with h1' | h1'
          · rcases Finset.mem_union.mp h1' with h | h <;> exact hnA (Finset.mem_inter.mp h).1
          · exact hnS (Finset.mem_inter.mp h1').2
      conv_lhs => rw [hpart1]
      rw [Finset.prod_union hd3, Finset.prod_union hd2, Finset.prod_union hd1]
      have h00 : ∏ k ∈ A ∩ S, M (w k) (w' k) = M 0 0 ^ (A ∩ S).card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun k hk => ?_
        have h1 : w k = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hk).1).2
        have h2 : w' k = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hk).2).2
        rw [h1, h2]
      have h01 : ∏ k ∈ A ∩ Sᶜ, M (w k) (w' k) = M 0 1 ^ (A ∩ Sᶜ).card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun k hk => ?_
        have h1 : w k = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hk).1).2
        have h2 : w' k ≠ 0 := by
          have := Finset.mem_compl.mp (Finset.mem_inter.mp hk).2
          simpa [S] using this
        have h2' : w' k = 1 := (fin_two_eq (w' k)).resolve_left h2
        rw [h1, h2']
      have h10 : ∏ k ∈ Aᶜ ∩ S, M (w k) (w' k) = M 1 0 ^ (Aᶜ ∩ S).card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun k hk => ?_
        have h1 : w k ≠ 0 := by
          have := Finset.mem_compl.mp (Finset.mem_inter.mp hk).1
          simpa [A] using this
        have h1' : w k = 1 := (fin_two_eq (w k)).resolve_left h1
        have h2 : w' k = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hk).2).2
        rw [h1', h2]
      have h11 : ∏ k ∈ Aᶜ ∩ Sᶜ, M (w k) (w' k) = M 1 1 ^ (Aᶜ ∩ Sᶜ).card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun k hk => ?_
        have h1 : w k ≠ 0 := by
          have := Finset.mem_compl.mp (Finset.mem_inter.mp hk).1
          simpa [A] using this
        have h2 : w' k ≠ 0 := by
          have := Finset.mem_compl.mp (Finset.mem_inter.mp hk).2
          simpa [S] using this
        have h1' : w k = 1 := (fin_two_eq (w k)).resolve_left h1
        have h2' : w' k = 1 := (fin_two_eq (w' k)).resolve_left h2
        rw [h1', h2']
      rw [h00, h01, h10, h11]
  -- Group subsets `A` of size `i` by `j = (A ∩ S).card`.
  have hgroup :
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard i.val,
        M 0 0 ^ (A ∩ S).card * M 0 1 ^ (A ∩ Sᶜ).card *
          M 1 0 ^ (Aᶜ ∩ S).card * M 1 1 ^ (Aᶜ ∩ Sᶜ).card =
      ∑ j ∈ Finset.range (i.val + 1),
        (l.val.choose j : ℂ) * ((n - l.val).choose (i.val - j) : ℂ) *
          M 0 0 ^ j * M 0 1 ^ (i.val - j) * M 1 0 ^ (l.val - j) * M 1 1 ^ (n - i.val - (l.val - j)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun A : Finset (Fin n) => (A ∩ S).card)
      (t := Finset.range (i.val + 1)) (fun A hA => by
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact (Finset.card_le_card Finset.inter_subset_left).trans (Finset.mem_powersetCard.mp hA).2.le)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hconst : ∀ A ∈ ((Finset.univ : Finset (Fin n)).powersetCard i.val).filter
        (fun A => (A ∩ S).card = j),
        M 0 0 ^ (A ∩ S).card * M 0 1 ^ (A ∩ Sᶜ).card *
          M 1 0 ^ (Aᶜ ∩ S).card * M 1 1 ^ (Aᶜ ∩ Sᶜ).card =
        M 0 0 ^ j * M 0 1 ^ (i.val - j) * M 1 0 ^ (l.val - j) * M 1 1 ^ (n - i.val - (l.val - j)) := by
      intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAp, hAj⟩
      have hA_card : A.card = i.val := (Finset.mem_powersetCard.mp hAp).2
      have hASc : (A ∩ Sᶜ).card = i.val - j := by
        have h := Finset.card_inter_add_card_sdiff A S
        rw [Finset.sdiff_eq_inter_compl] at h
        omega
      have hAcS : (Aᶜ ∩ S).card = l.val - j := by
        have h := Finset.card_inter_add_card_sdiff S A
        rw [Finset.sdiff_eq_inter_compl, Finset.inter_comm S A, Finset.inter_comm S Aᶜ, hS_card] at h
        omega
      have hAcSc : (Aᶜ ∩ Sᶜ).card = n - i.val - (l.val - j) := by
        have h1 : (Aᶜ).card = n - i.val := by rw [Finset.card_compl, Fintype.card_fin, hA_card]
        have h2 := Finset.card_inter_add_card_sdiff Aᶜ S
        rw [Finset.sdiff_eq_inter_compl] at h2
        omega
      rw [hAj, hASc, hAcS, hAcSc]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    -- Count `{A ⊆ Fin n | A.card = i ∧ (A ∩ S).card = j} ≃ powersetCard j S × powersetCard (i - j) Sᶜ`.
    have hcount :
        (((Finset.univ : Finset (Fin n)).powersetCard i.val).filter (fun A => (A ∩ S).card = j)).card =
        l.val.choose j * (n - l.val).choose (i.val - j) := by
      have hbij :
          (((Finset.univ : Finset (Fin n)).powersetCard i.val).filter (fun A => (A ∩ S).card = j)).card =
          (S.powersetCard j ×ˢ Sᶜ.powersetCard (i.val - j)).card := by
        refine Finset.card_bij (fun A _ => (A ∩ S, A ∩ Sᶜ)) ?_ ?_ ?_
        · intro A hA
          rcases Finset.mem_filter.mp hA with ⟨hAp, hAj⟩
          have hA_card : A.card = i.val := (Finset.mem_powersetCard.mp hAp).2
          have hASc : (A ∩ Sᶜ).card = i.val - j := by
            have h := Finset.card_inter_add_card_sdiff A S
            rw [Finset.sdiff_eq_inter_compl] at h
            omega
          exact Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hAj⟩,
             Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hASc⟩⟩
        · intro A₁ _ A₂ _ heq
          rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
          ext k
          by_cases hk : k ∈ S
          · have := Finset.ext_iff.mp h1 k; simpa [hk] using this
          · have := Finset.ext_iff.mp h2 k; simpa [hk] using this
        · intro P hP
          rcases Finset.mem_product.mp hP with ⟨hP1, hP2⟩
          rcases Finset.mem_powersetCard.mp hP1 with ⟨hP1s, hP1c⟩
          rcases Finset.mem_powersetCard.mp hP2 with ⟨hP2s, hP2c⟩
          have hdisj : Disjoint P.1 P.2 :=
            Finset.disjoint_left.mpr fun k hk1 hk2 => (Finset.mem_compl.mp (hP2s hk2)) (hP1s hk1)
          refine ⟨P.1 ∪ P.2, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
            · rw [Finset.card_union_of_disjoint hdisj, hP1c, hP2c]; omega
            · have hinter : (P.1 ∪ P.2) ∩ S = P.1 := by
                ext k
                simp only [Finset.mem_inter, Finset.mem_union]
                constructor
                · rintro ⟨h | h, hkS⟩
                  · exact h
                  · exact absurd hkS (Finset.mem_compl.mp (hP2s h))
                · intro h; exact ⟨Or.inl h, hP1s h⟩
              rw [hinter, hP1c]
          · apply Prod.ext
            · ext k
              simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨h | h, hkS⟩
                · exact h
                · exact absurd hkS (Finset.mem_compl.mp (hP2s h))
              · intro h; exact ⟨Or.inl h, hP1s h⟩
            · ext k
              simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
              constructor
              · rintro ⟨h | h, hkS⟩
                · exact absurd (hP1s h) hkS
                · exact h
              · intro h; exact ⟨Or.inr h, Finset.mem_compl.mp (hP2s h)⟩
      rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        hS_card, hSc_card]
    rw [hcount, Nat.cast_mul]
    ring
  rw [hword_sum, hgroup, symPowMat_eq_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hi_le : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hl_le : l.val ≤ n := Nat.lt_succ_iff.mp l.isLt
  by_cases hjl : j ≤ l.val
  · by_cases hil : i.val + l.val ≤ n + j
    · -- Only `k = l.val - j` survives on the RHS.
      have hk_mem : l.val - j ∈ Finset.range (n - i.val + 1) := by
        rw [Finset.mem_range]; omega
      rw [Finset.sum_eq_single (l.val - j)]
      · rw [ite_eq_left (by omega : j + (l.val - j) = l.val)]
        have hsym := choose_multinomial_symm hi_le hl_le hj_le hjl hil
        have hsymC :
            (n.choose l.val : ℂ) * (l.val.choose j : ℂ) * ((n - l.val).choose (i.val - j) : ℂ) =
            (n.choose i.val : ℂ) * (i.val.choose j : ℂ) * ((n - i.val).choose (l.val - j) : ℂ) := by
          exact_mod_cast hsym
        linear_combination hsymC *
          (M 0 0 ^ j * M 0 1 ^ (i.val - j) * M 1 0 ^ (l.val - j) * M 1 1 ^ (n - i.val - (l.val - j)))
      · intro k _ hkne
        exact ite_eq_right (by omega : j + k ≠ l.val)
      · intro h; exact absurd hk_mem h
    · -- Both sides vanish: `n - l < i - j` on LHS, and `l - j > n - i` on RHS.
      have hzeroL : (n - l.val).choose (i.val - j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hzeroR :
          ∑ k ∈ Finset.range (n - i.val + 1),
            (if j + k = l.val then
              (i.val.choose j : ℂ) * ((n - i.val).choose k : ℂ) *
                M 0 0 ^ j * M 0 1 ^ (i.val - j) * M 1 0 ^ k * M 1 1 ^ (n - i.val - k)
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk_le : k ≤ n - i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact ite_eq_right (by omega : j + k ≠ l.val)
      rw [hzeroL, hzeroR]
      simp
  · -- `l < j`: both sides vanish (`l.choose j = 0` on LHS, `j + k ≠ l` on RHS).
    have hzeroL : l.val.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hzeroR :
        ∑ k ∈ Finset.range (n - i.val + 1),
          (if j + k = l.val then
            (i.val.choose j : ℂ) * ((n - i.val).choose k : ℂ) *
              M 0 0 ^ j * M 0 1 ^ (i.val - j) * M 1 0 ^ k * M 1 1 ^ (n - i.val - k)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ite_eq_right (by omega : j + k ≠ l.val)
    rw [hzeroL, hzeroR]
    simp

/-- **`U(2)`-isometry of `symPowMat`:**
For any unitary `2 × 2` matrix `U` (`U * Uᴴ = 1`), the rows of `symPowMat n U` are orthogonal
with respect to `symQuotInner n` and have squared norms `C(n, i)⁻¹`. -/
theorem symPowMat_unitary_rows (n : ℕ) {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U * Uᴴ = 1)
    (i j : Fin (n + 1)) :
    symQuotInner n (symPowMat n U i) (symPowMat n U j) =
      if i = j then ((n.choose i.val : ℝ)⁻¹ : ℂ) else 0 := by
  have h1 := tensorInner_vecMul_unitary n hU (symAvgVec n i) (symAvgVec n j)
  rw [tensorInner_symAvgVec, symAvgVec_vecMul_tensorPowMat, symAvgVec_vecMul_tensorPowMat] at h1
  rw [← h1]
  unfold tensorInner symQuotInner
  symm
  simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  rw [Finset.sum_comm]
  have hinner :
      ∑ l₁ : Fin (n + 1),
        ∑ w : Fin n → Fin 2,
          star (symAvgVec n l₁ w) * star (symPowMat n U i l₁) *
            (symPowMat n U j l₂ * symAvgVec n l₂ w) =
      ∑ l₁ : Fin (n + 1),
        star (symPowMat n U i l₁) * symPowMat n U j l₂ *
          tensorInner n (symAvgVec n l₁) (symAvgVec n l₂) := by
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    unfold tensorInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring
  have hinner' :
      ∑ l₁ : Fin (n + 1),
        ∑ w : Fin n → Fin 2,
          star (symPowMat n U i l₁) * star (symAvgVec n l₁ w) *
            (symPowMat n U j l₂ * symAvgVec n l₂ w) =
      ∑ l₁ : Fin (n + 1),
        star (symPowMat n U i l₁) * symPowMat n U j l₂ *
          tensorInner n (symAvgVec n l₁) (symAvgVec n l₂) := by
    rw [← hinner]
    refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun w _ => by ring
  rw [hinner']
  rw [Finset.sum_eq_single l₂]
  · rw [tensorInner_symAvgVec, ite_eq_left rfl]
    ring
  · intro l₁ _ hne
    rw [tensorInner_symAvgVec, ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ l₂) h

/-- **Lagrange identity in `ℂ^2`:**
`(‖a‖^2 + ‖b‖^2)(‖c‖^2 + ‖d‖^2) = ‖a d - b c‖^2 + ‖ā c + b̄ d‖^2`. -/
private lemma complex_lagrange_two (a b c d : ℂ) :
    (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖c‖ ^ 2 + ‖d‖ ^ 2) =
      ‖a * d - b * c‖ ^ 2 + ‖star a * c + star b * d‖ ^ 2 := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.normSq z := fun z => Complex.sq_norm z
  simp only [hsq, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, RCLike.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Rank-2 Gram–Schmidt factorization of any `2 × 2` complex matrix `M` with `‖M.det‖ = 1`:
`M = !![1, 0; c, 1] * !![r, 0; 0, r⁻¹] * U` with `r = √(‖M 0 0‖^2 + ‖M 0 1‖^2) > 0` and
`U * Uᴴ = 1` (`spectral-main.tex` lines 14272–14275). -/
theorem rank2_gramSchmidt_factorization (M : Matrix (Fin 2) (Fin 2) ℂ) (hdet : ‖M.det‖ = 1) :
    let r : ℝ := Real.sqrt (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2)
    0 < r ∧
    ∃ (c : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ),
      U * Uᴴ = 1 ∧
      M = !![1, 0; c, 1] * !![(r : ℂ), 0; 0, (r⁻¹ : ℂ)] * U := by
  intro r
  have hr_sq_pos : 0 < ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have h00_norm : ‖M 0 0‖ = 0 := by nlinarith [sq_nonneg ‖M 0 0‖, sq_nonneg ‖M 0 1‖, norm_nonneg (M 0 0)]
    have h01_norm : ‖M 0 1‖ = 0 := by nlinarith [sq_nonneg ‖M 0 0‖, sq_nonneg ‖M 0 1‖, norm_nonneg (M 0 1)]
    have h00 : M 0 0 = 0 := norm_eq_zero.mp h00_norm
    have h01 : M 0 1 = 0 := norm_eq_zero.mp h01_norm
    have h0 : M.det = 0 := by simp [Matrix.det_fin_two, h00, h01]
    rw [h0, norm_zero] at hdet
    norm_num at hdet
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_sq_pos
  have hr_sq : r ^ 2 = ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 := Real.sq_sqrt hr_sq_pos.le
  have hrC_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
  have hrC_sq : (r : ℂ) ^ 2 = star (M 0 0) * M 0 0 + star (M 0 1) * M 0 1 := by
    have h : ((r ^ 2 : ℝ) : ℂ) = ((‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 : ℝ) : ℂ) := by rw [hr_sq]
    simp only [Complex.ofReal_pow, Complex.ofReal_add, ← Complex.conj_mul', ← RCLike.star_def] at h
    exact h
  let c : ℂ := (star (M 0 0) * M 1 0 + star (M 0 1) * M 1 1) / ((r : ℂ) ^ 2)
  let μ0 : ℂ := M 1 0 - c * M 0 0
  let μ1 : ℂ := M 1 1 - c * M 0 1
  -- Orthogonality: `star (M 0 0) * μ0 + star (M 0 1) * μ1 = 0`.
  have horth : star (M 0 0) * μ0 + star (M 0 1) * μ1 = 0 := by
    dsimp only [μ0, μ1, c]
    have hne2 : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hrC_ne
    have h1 :
        star (M 0 0) * (M 1 0 - (star (M 0 0) * M 1 0 + star (M 0 1) * M 1 1) / (r : ℂ) ^ 2 * M 0 0) +
        star (M 0 1) * (M 1 1 - (star (M 0 0) * M 1 0 + star (M 0 1) * M 1 1) / (r : ℂ) ^ 2 * M 0 1) =
        (star (M 0 0) * M 1 0 + star (M 0 1) * M 1 1) *
          (1 - (star (M 0 0) * M 0 0 + star (M 0 1) * M 0 1) / (r : ℂ) ^ 2) := by ring
    rw [h1, ← hrC_sq, div_self hne2, sub_self, mul_zero]
  -- Residual squared norm: `‖μ0‖^2 + ‖μ1‖^2 = r⁻²` via Lagrange identity.
  have hdet_μ : M 0 0 * μ1 - M 0 1 * μ0 = M.det := by
    dsimp only [μ0, μ1]
    rw [Matrix.det_fin_two]
    ring
  have hμ_sq : ‖μ0‖ ^ 2 + ‖μ1‖ ^ 2 = (r ^ 2)⁻¹ := by
    have hL := complex_lagrange_two (M 0 0) (M 0 1) μ0 μ1
    rw [← hr_sq, hdet_μ, hdet, horth, norm_zero, zero_pow two_ne_zero, add_zero, one_pow] at hL
    have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
    exact eq_inv_of_mul_eq_one_right hL
  have hμC_sq : star μ0 * μ0 + star μ1 * μ1 = ((r : ℂ) ^ 2)⁻¹ := by
    have h : ((‖μ0‖ ^ 2 + ‖μ1‖ ^ 2 : ℝ) : ℂ) = (((r ^ 2)⁻¹ : ℝ) : ℂ) := by rw [hμ_sq]
    simp only [Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_pow, ← Complex.conj_mul',
      ← RCLike.star_def] at h
    exact h
  let U : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(r⁻¹ : ℂ) * M 0 0, (r⁻¹ : ℂ) * M 0 1; (r : ℂ) * μ0, (r : ℂ) * μ1]
  refine ⟨hr_pos, c, U, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · simp only [← RCLike.star_def]
      have h1 : (r : ℂ)⁻¹ * M 0 0 * ((r : ℂ)⁻¹ * star (M 0 0)) +
          (r : ℂ)⁻¹ * M 0 1 * ((r : ℂ)⁻¹ * star (M 0 1)) =
          (star (M 0 0) * M 0 0 + star (M 0 1) * M 0 1) / (r : ℂ) ^ 2 := by ring
      rw [h1, ← hrC_sq, div_self (pow_ne_zero 2 hrC_ne)]
    · simp only [← RCLike.star_def]
      have horth' : M 0 0 * star μ0 + M 0 1 * star μ1 = 0 := by
        have := congrArg star horth
        simpa [star_add, star_mul', mul_comm] using this
      have h1 : (r : ℂ)⁻¹ * M 0 0 * ((r : ℂ) * star μ0) +
          (r : ℂ)⁻¹ * M 0 1 * ((r : ℂ) * star μ1) =
          ((r : ℂ)⁻¹ * (r : ℂ)) * (M 0 0 * star μ0 + M 0 1 * star μ1) := by ring
      rw [h1, horth', mul_zero]
    · simp only [← RCLike.star_def]
      have h1 : (r : ℂ) * μ0 * ((r : ℂ)⁻¹ * star (M 0 0)) +
          (r : ℂ) * μ1 * ((r : ℂ)⁻¹ * star (M 0 1)) =
          ((r : ℂ) * (r : ℂ)⁻¹) * (star (M 0 0) * μ0 + star (M 0 1) * μ1) := by ring
      rw [h1, horth, mul_zero]
    · simp only [← RCLike.star_def]
      have h1 : (r : ℂ) * μ0 * ((r : ℂ) * star μ0) + (r : ℂ) * μ1 * ((r : ℂ) * star μ1) =
          (r : ℂ) ^ 2 * (star μ0 * μ0 + star μ1 * μ1) := by ring
      rw [h1, hμC_sq, mul_inv_cancel₀ (pow_ne_zero 2 hrC_ne)]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, μ0, μ1, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hrC_ne]
    · field_simp [hrC_ne]
    · field_simp [hrC_ne]; ring
    · field_simp [hrC_ne]; ring

/-- Logarithmic Gram–Schmidt length formula (`spectral-main.tex` eq. `E2:GS`):
`(2i - n) log ‖λ‖ - (1/2) log C(n, i)`. -/
def symGSLogLen (n : ℕ) (logNorm : ℝ) (i : Fin (n + 1)) : ℝ :=
  (2 * (i.val : ℝ) - (n : ℝ)) * logNorm - (1 / 2) * Real.log (n.choose i.val)

/-- **`eq:E2:GS` (Gram–Schmidt orthogonalization of the monomial flag in `Sym^n(ℂ^2)`,
`spectral-main.tex` lines 14266–14280):**
For any `2 × 2` complex matrix `M` with `‖M.det‖ = 1` (representing `(λ, μ)` in a
determinant-one Hermitian metric), `symPowMat n M` admits a unitriangular Gram–Schmidt
decomposition in decreasing monomial order (`λ^n, λ^{n-1}μ, ..., μ^n`) whose orthogonal
residuals `gsRows i` have exact log-norms
`log ‖gsRows i‖_{Sym^n} = (2i - n) log ‖λ‖ - (1/2) log C(n, i)`. -/
theorem symPowMat_gramSchmidt_log_lengths (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : ‖M.det‖ = 1) :
    let r : ℝ := Real.sqrt (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2)
    0 < r ∧
    ∃ (gsRows : Fin (n + 1) → Fin (n + 1) → ℂ) (tri : Fin (n + 1) → Fin (n + 1) → ℂ),
      (∀ i, symPowMat n M i = gsRows i + ∑ j ∈ Finset.univ.filter (fun j => i < j), tri i j • gsRows j) ∧
      (∀ i j, i ≠ j → symQuotInner n (gsRows i) (gsRows j) = 0) ∧
      (∀ i, Real.log (symQuotNorm n (gsRows i)) = symGSLogLen n (Real.log r) i) := by
  intro r
  obtain ⟨hr_pos, c, U, hU, hfac⟩ := rank2_gramSchmidt_factorization M hdet
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; c, 1]
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![(r : ℂ), 0; 0, (r⁻¹ : ℂ)]
  let gsMat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := symPowMat n D * symPowMat n U
  have hsym_fac : symPowMat n M = symPowMat n L * gsMat := by
    rw [hfac, symPowMat_mul, symPowMat_mul, Matrix.mul_assoc]
  have hD_diag : symPowMat n D =
      Matrix.diagonal (fun i : Fin (n + 1) => (r : ℂ) ^ i.val * (r⁻¹ : ℂ) ^ (n - i.val)) :=
    symPowMat_diagonal n (r : ℂ) (r⁻¹ : ℂ)
  have hgs_row : ∀ i : Fin (n + 1),
      gsMat i = ((r : ℂ) ^ i.val * (r⁻¹ : ℂ) ^ (n - i.val)) • symPowMat n U i := by
    intro i
    ext l
    simp only [gsMat, hD_diag, Matrix.diagonal_mul, Pi.smul_apply, smul_eq_mul]
  refine ⟨hr_pos, gsMat, symPowMat n L, ?_, ?_, ?_⟩
  · -- Unitriangular expansion in decreasing order (`j > i` are predecessors).
    intro i
    ext l
    rw [hsym_fac, Matrix.mul_apply]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsplit :
        ∑ j : Fin (n + 1), symPowMat n L i j * gsMat j l =
        symPowMat n L i i * gsMat i l +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => i < j), symPowMat n L i j * gsMat j l := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (n + 1) => i < j)]
      rw [add_comm]
      congr 1
      rw [Finset.sum_eq_single i]
      · intro j hj hne
        have hnotgt : ¬ i < j := (Finset.mem_filter.mp hj).2
        have hlt : j < i := lt_of_le_of_ne (not_lt.mp hnotgt) hne
        rw [symPowMat_eq_zero_of_01_eq_zero n (M := L) rfl hlt, zero_mul]
      · intro h
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl i⟩) h
    rw [hsplit, symPowMat_diag_of_01_eq_zero n (M := L) rfl i]
    simp [L]
  · -- Pairwise orthogonality of `gsMat i` and `gsMat j`.
    intro i j hij
    rw [hgs_row i, hgs_row j, symQuotInner_smul_left, symQuotInner_smul_right,
      symPowMat_unitary_rows n hU i j, ite_eq_right hij, mul_zero, mul_zero]
  · -- Exact logarithmic Gram–Schmidt lengths `eq:E2:GS`.
    intro i
    have hnorm_U : symQuotNorm n (symPowMat n U i) = (Real.sqrt (n.choose i.val))⁻¹ := by
      have hsq : symQuotNormSq n (symPowMat n U i) = (n.choose i.val : ℝ)⁻¹ := by
        have h := congrArg Complex.re (symQuotInner_self n (symPowMat n U i))
        rw [symPowMat_unitary_rows n hU i i, ite_eq_left rfl, ← Complex.ofReal_inv,
          Complex.ofReal_re, Complex.ofReal_re] at h
        exact h.symm
      unfold symQuotNorm
      rw [hsq, Real.sqrt_inv]
    rw [hgs_row i, symQuotNorm_smul, hnorm_U]
    have hscalar_norm :
        ‖(r : ℂ) ^ i.val * (r⁻¹ : ℂ) ^ (n - i.val)‖ = r ^ i.val * (r⁻¹) ^ (n - i.val) := by
      rw [norm_mul, norm_pow, norm_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le]
    rw [hscalar_norm]
    have hchoose_pos : (0 : ℝ) < (n.choose i.val : ℝ) := by exact_mod_cast choose_pos_of_fin i
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (n.choose i.val) := Real.sqrt_pos.mpr hchoose_pos
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_inv, Real.log_inv, Real.log_sqrt hchoose_pos.le]
    unfold symGSLogLen
    have hi_le : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
    rw [Nat.cast_sub hi_le]
    ring

/-- Mean coordinate log-volume `G_sym(n) = -(1/2) ∑_{i=0}^n log C(n, i)`
(`spectral-main.tex` line 14282). -/
def G_sym (n : ℕ) : ℝ :=
  -(1 / 2) * ∑ i : Fin (n + 1), Real.log (n.choose i.val)

/-- Sum of `symGSLogLen` equals `G_sym n` (`spectral-main.tex` line 14282). -/
theorem sum_symGSLogLen_eq_G_sym (n : ℕ) (logNorm : ℝ) :
    ∑ i : Fin (n + 1), symGSLogLen n logNorm i = G_sym n := by
  unfold symGSLogLen G_sym
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_centered_eq_zero, zero_mul, zero_sub,
    ← Finset.mul_sum]
  ring

private lemma choose_rev_eq (n : ℕ) (i : Fin (n + 1)) :
    n.choose i.rev.val = n.choose i.val := by
  have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hrev : i.rev.val = n - i.val := by rw [Fin.val_rev]; omega
  rw [hrev, Nat.choose_symm hi]

/-- Binomial symmetry cancellation: `∑_i (i - n/2) * log C(n, i) = 0`
(`spectral-main.tex` line 14301). -/
lemma sum_half_centered_mul_log_choose (n : ℕ) :
    ∑ i : Fin (n + 1), ((i.val : ℝ) - (n : ℝ) / 2) * Real.log (n.choose i.val) = 0 := by
  have hrev :
      ∑ i : Fin (n + 1), ((i.val : ℝ) - (n : ℝ) / 2) * Real.log (n.choose i.val) =
      ∑ i : Fin (n + 1), -(((i.val : ℝ) - (n : ℝ) / 2) * Real.log (n.choose i.val)) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    simp only [Fin.revPerm_apply]
    rw [choose_rev_eq]
    have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
    have hval : (i.rev.val : ℝ) = (n : ℝ) - (i.val : ℝ) := by
      rw [Fin.val_rev]
      have h1 : n + 1 - (i.val + 1) = n - i.val := by omega
      rw [h1, Nat.cast_sub hi]
    rw [hval]
    ring
  rw [Finset.sum_neg_distrib] at hrev
  linarith

/-- **Slot log-volume identity (`spectral-main.tex` lines 14283–14295, first eq. of `E2:heights`):**
Weighting `symGSLogLen n logNorm i` by the monomial orders `q_i = symOrder n t a i` gives
`J(n) * a * logNorm + n * t * G_sym(n)`. -/
theorem sum_symOrder_mul_symGSLogLen (n : ℕ) (t a logNorm : ℝ) :
    ∑ i : Fin (n + 1), symOrder n t a i * symGSLogLen n logNorm i =
      (dynkinIndex n : ℝ) * a * logNorm + (n : ℝ) * t * G_sym n := by
  have hsplit :
      ∑ i : Fin (n + 1), symOrder n t a i * symGSLogLen n logNorm i =
      (∑ i : Fin (n + 1), symOrder n t a i * (2 * (i.val : ℝ) - (n : ℝ))) * logNorm
        - (1 / 2) * ∑ i : Fin (n + 1), symOrder n t a i * Real.log (n.choose i.val) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold symGSLogLen
    ring
  have hbin :
      ∑ i : Fin (n + 1), symOrder n t a i * Real.log (n.choose i.val) =
      (n : ℝ) * t * ∑ i : Fin (n + 1), Real.log (n.choose i.val) := by
    have hrew :
        ∑ i : Fin (n + 1), symOrder n t a i * Real.log (n.choose i.val) =
        (n : ℝ) * t * ∑ i : Fin (n + 1), Real.log (n.choose i.val) +
          a * ∑ i : Fin (n + 1), ((i.val : ℝ) - (n : ℝ) / 2) * Real.log (n.choose i.val) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold symOrder
      ring
    rw [hrew, sum_half_centered_mul_log_choose, mul_zero, add_zero]
  rw [hsplit, sum_symOrder_mul_centered, hbin]
  unfold G_sym
  ring

/-- **Flag weight height identity (`spectral-main.tex` lines 14296, 14300–14305, second eq. of `E2:heights`):**
`S_v = ∑_{i=0}^n w_v (i - n/2) * symGSLogLen n (h α_v) i = J(n) * w_v * h(α_v)`. -/
theorem sum_flagWeight_mul_symGSLogLen (n : ℕ) (w_v h_alpha : ℝ) :
    ∑ i : Fin (n + 1), (w_v * ((i.val : ℝ) - (n : ℝ) / 2)) * symGSLogLen n h_alpha i =
      (dynkinIndex n : ℝ) * w_v * h_alpha := by
  have hsplit :
      ∑ i : Fin (n + 1), (w_v * ((i.val : ℝ) - (n : ℝ) / 2)) * symGSLogLen n h_alpha i =
      w_v * h_alpha * (2 * ∑ i : Fin (n + 1), ((i.val : ℝ) - (n : ℝ) / 2) ^ 2)
        - (w_v / 2) * ∑ i : Fin (n + 1), ((i.val : ℝ) - (n : ℝ) / 2) * Real.log (n.choose i.val) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold symGSLogLen
    ring
  rw [hsplit, two_mul_sum_sq_half_centered_eq_dynkin, sum_half_centered_mul_log_choose]
  ring

/-- `U(2)`-isometry of `symQuotInner` on arbitrary vectors `u, v : Fin (n + 1) → ℂ`. -/
theorem symPowMat_unitary_isometry (n : ℕ) {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U * Uᴴ = 1)
    (u v : Fin (n + 1) → ℂ) :
    symQuotInner n (Matrix.vecMul u (symPowMat n U)) (Matrix.vecMul v (symPowMat n U)) =
      symQuotInner n u v := by
  unfold symQuotInner
  simp only [Matrix.vecMul, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have hinner :
      ∑ i : Fin (n + 1),
        ∑ l : Fin (n + 1),
          ((n.choose l.val : ℝ)⁻¹ : ℂ) * star (u i) * star (symPowMat n U i l) *
            (v j * symPowMat n U j l) =
      ∑ i : Fin (n + 1),
        star (u i) * v j * symQuotInner n (symPowMat n U i) (symPowMat n U j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold symQuotInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hstep :
      ∑ i : Fin (n + 1),
        star (u i) * v j * symQuotInner n (symPowMat n U i) (symPowMat n U j) =
      ((n.choose j.val : ℝ)⁻¹ : ℂ) * star (u j) * v j := by
    rw [Finset.sum_eq_single j]
    · rw [symPowMat_unitary_rows n hU j j, ite_eq_left rfl]; ring
    · intro i _ hne
      rw [symPowMat_unitary_rows n hU i j, ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [← hstep, ← hinner]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

/-- **`eq:E2:GS` with an explicit determinant-one Hermitian metric matrix `L`:**
For any `L ∈ GL₂(ℂ)` with `‖L.det‖ = 1` and any pair `P = !![λ₀, λ₁; μ₀, μ₁]` with `‖P.det‖ = 1`,
applying `symPowMat n (P * L)` produces Gram–Schmidt log-lengths `symGSLogLen n (log ‖λ L‖₂) i`. -/
theorem symPowMat_gramSchmidt_metric_L (n : ℕ) (P L : Matrix (Fin 2) (Fin 2) ℂ)
    (hP : ‖P.det‖ = 1) (hL : ‖L.det‖ = 1) :
    let M := P * L
    let r : ℝ := Real.sqrt (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2)
    0 < r ∧
    ∃ (gsRows : Fin (n + 1) → Fin (n + 1) → ℂ) (tri : Fin (n + 1) → Fin (n + 1) → ℂ),
      (∀ i, symPowMat n M i = gsRows i + ∑ j ∈ Finset.univ.filter (fun j => i < j), tri i j • gsRows j) ∧
      (∀ i j, i ≠ j → symQuotInner n (gsRows i) (gsRows j) = 0) ∧
      (∀ i, Real.log (symQuotNorm n (gsRows i)) = symGSLogLen n (Real.log r) i) := by
  have hdet : ‖(P * L).det‖ = 1 := by
    rw [Matrix.det_mul, norm_mul, hP, hL, mul_one]
  exact symPowMat_gramSchmidt_log_lengths n (P * L) hdet

/-- Galois-pullback invariance of the embedding average (`spectral-main.tex` lines 14289–14291):
replacing `λ` by `g⁻¹ • λ` permutes the Galois group `G`, leaving the average log-norm unchanged. -/
lemma avg_galois_pullback_eq {G : Type*} [Group G] [Fintype G] (f : G → ℝ) (g : G) :
    (∑ σ : G, f (σ * g⁻¹)) / (Fintype.card G : ℝ) =
      (∑ σ : G, f σ) / (Fintype.card G : ℝ) := by
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun _ => rfl

end ArchimedeanSymMetric

/-! ## Section 5: Packet Presentations, Multiset Order Preservation, and `prop:E2transfer` -/

section TransferProposition

/-- Level-by-level decomposition of a natural number: `q = ∑_{b < M} 1_{b < q}`. -/
lemma nat_eq_level_sum {q M : ℕ} (hM : q ≤ M) :
    (q : ℝ) = ∑ b ∈ Finset.range M, if b < q then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range M).filter (fun b => b < q) = Finset.range q := by
    ext b; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Level-by-level decomposition of `q^2`: `q^2 = ∑_{b < M} (2b + 1) * 1_{b < q}`. -/
lemma nat_sq_eq_level_sum {q M : ℕ} (hM : q ≤ M) :
    (q : ℝ) ^ 2 = ∑ b ∈ Finset.range M, if b < q then (2 * (b : ℝ) + 1) else 0 := by
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range M).filter (fun b => b < q) = Finset.range q := by
    ext b; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt]
  clear hM hfilt
  induction q with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    push_cast
    ring

/-- General telescoping decomposition: any function `φ : ℕ → ℝ` with `φ 0 = 0` decomposes as
`φ q = ∑_{b < M} (φ (b + 1) - φ b) * 1_{b < q}` for `q ≤ M`. -/
lemma fn_eq_level_sum (φ : ℕ → ℝ) (h0 : φ 0 = 0) {q M : ℕ} (hM : q ≤ M) :
    φ q = ∑ b ∈ Finset.range M, if b < q then (φ (b + 1) - φ b) else 0 := by
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range M).filter (fun b => b < q) = Finset.range q := by
    ext b; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt]
  clear hM hfilt
  induction q with
  | zero => simp [h0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    ring

/-- **Multiset preservation of positive orders (`spectral-main.tex` lines 14448–14456):**
If two finite lists of nonnegative integer orders have the same number of entries `≥ b` at every
positive level `b ≥ 1`, then for ANY function `φ : ℕ → ℝ` with `φ 0 = 0`, their `φ`-sums agree. -/
theorem multiset_sum_eq_of_level_counts {ι₁ ι₂ : Type*} (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (p : ι₁ → ℕ) (f : ι₂ → ℕ)
    (hlevel : ∀ b : ℕ, 1 ≤ b →
      (S₁.filter (fun j => b ≤ p j)).card = (S₂.filter (fun k => b ≤ f k)).card)
    (φ : ℕ → ℝ) (hφ0 : φ 0 = 0) :
    ∑ j ∈ S₁, φ (p j) = ∑ k ∈ S₂, φ (f k) := by
  let M : ℕ := (S₁.sup p) ⊔ (S₂.sup f)
  have hpM : ∀ j ∈ S₁, p j ≤ M := fun j hj => (Finset.le_sup hj).trans le_sup_left
  have hfM : ∀ k ∈ S₂, f k ≤ M := fun k hk => (Finset.le_sup hk).trans le_sup_right
  have h1 : ∑ j ∈ S₁, φ (p j) =
      ∑ b ∈ Finset.range M, ((S₁.filter (fun j => b + 1 ≤ p j)).card : ℝ) * (φ (b + 1) - φ b) := by
    calc ∑ j ∈ S₁, φ (p j)
        = ∑ j ∈ S₁, ∑ b ∈ Finset.range M, if b < p j then (φ (b + 1) - φ b) else 0 :=
            Finset.sum_congr rfl fun j hj => fn_eq_level_sum φ hφ0 (hpM j hj)
      _ = ∑ b ∈ Finset.range M, ∑ j ∈ S₁, if b + 1 ≤ p j then (φ (b + 1) - φ b) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [Nat.succ_le_iff]
      _ = ∑ b ∈ Finset.range M, ((S₁.filter (fun j => b + 1 ≤ p j)).card : ℝ) * (φ (b + 1) - φ b) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ k ∈ S₂, φ (f k) =
      ∑ b ∈ Finset.range M, ((S₂.filter (fun k => b + 1 ≤ f k)).card : ℝ) * (φ (b + 1) - φ b) := by
    calc ∑ k ∈ S₂, φ (f k)
        = ∑ k ∈ S₂, ∑ b ∈ Finset.range M, if b < f k then (φ (b + 1) - φ b) else 0 :=
            Finset.sum_congr rfl fun k hk => fn_eq_level_sum φ hφ0 (hfM k hk)
      _ = ∑ b ∈ Finset.range M, ∑ k ∈ S₂, if b + 1 ≤ f k then (φ (b + 1) - φ b) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
            simp only [Nat.succ_le_iff]
      _ = ∑ b ∈ Finset.range M, ((S₂.filter (fun k => b + 1 ≤ f k)).card : ℝ) * (φ (b + 1) - φ b) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hlevel (b + 1) (Nat.succ_pos b)]

/-- Conservation of total order mass (`eq:Dmass`). -/
theorem multiset_sum_orders_eq {ι₁ ι₂ : Type*} (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (p : ι₁ → ℕ) (f : ι₂ → ℕ)
    (hlevel : ∀ b : ℕ, 1 ≤ b →
      (S₁.filter (fun j => b ≤ p j)).card = (S₂.filter (fun k => b ≤ f k)).card) :
    ∑ j ∈ S₁, (p j : ℝ) = ∑ k ∈ S₂, (f k : ℝ) :=
  multiset_sum_eq_of_level_counts S₁ S₂ p f hlevel (fun m => (m : ℝ)) (by simp)

/-- Conservation of squared order mass (`spectral-main.tex` line 14453). -/
theorem multiset_sum_sq_orders_eq {ι₁ ι₂ : Type*} (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (p : ι₁ → ℕ) (f : ι₂ → ℕ)
    (hlevel : ∀ b : ℕ, 1 ≤ b →
      (S₁.filter (fun j => b ≤ p j)).card = (S₂.filter (fun k => b ≤ f k)).card) :
    ∑ j ∈ S₁, (p j : ℝ) ^ 2 = ∑ k ∈ S₂, (f k : ℝ) ^ 2 :=
  multiset_sum_eq_of_level_counts S₁ S₂ p f hlevel (fun m => (m : ℝ) ^ 2) (by simp)

/-- **Weighted frame specialization (`cor:Dframe`, `spectral-main.tex` lines 14414–14418):**
Given `Λ ≥ 1` bounding the Euclidean packet operator norm (`∑_j |L_j y|^2 ≤ Λ^2 ‖y‖_*^2`),
setting `t_j = Λ⁻¹` satisfies the weighted frame condition `∑_j t_j^2 |L_j y|^2 ≤ ‖y‖_*^2`
and gives `- ∑_j R_j log t_j = (log Λ) ∑_j R_j`. -/
theorem weighted_frame_uniform_Lambda {ιP Y : Type*} [Fintype ιP]
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (rowValSq : ιP → Y → ℝ) (dualNormSq : Y → ℝ)
    (hframe : ∀ y : Y, ∑ j : ιP, rowValSq j y ≤ Λ ^ 2 * dualNormSq y)
    (R_j : ιP → ℝ) :
    let t : ιP → ℝ := fun _ => Λ⁻¹
    (∀ j, 0 < t j) ∧
    (∀ y : Y, ∑ j : ιP, (t j) ^ 2 * rowValSq j y ≤ dualNormSq y) ∧
    (-(∑ j : ιP, R_j j * Real.log (t j)) = Real.log Λ * ∑ j : ιP, R_j j) := by
  have hΛpos : 0 < Λ := by linarith
  have hΛsq_pos : 0 < Λ ^ 2 := sq_pos_of_pos hΛpos
  refine ⟨fun _ => inv_pos.mpr hΛpos, ?_, ?_⟩
  · intro y
    rw [← Finset.mul_sum]
    calc (Λ⁻¹) ^ 2 * ∑ j : ιP, rowValSq j y
        ≤ (Λ⁻¹) ^ 2 * (Λ ^ 2 * dualNormSq y) := by gcongr; exact hframe y
      _ = dualNormSq y := by field_simp [hΛpos.ne']
  · simp_rw [Real.log_inv, mul_neg, Finset.sum_neg_distrib, neg_neg, ← Finset.sum_mul, mul_comm]

/-- **Common-profile energy scaling (`spectral-main.tex` eq. `E2:common`, lines 14309–14328):**
For a common frequency profile `f̂(g, u) = f(u)` over a Galois extension `E/ℚ` of degree `e`,
the different terms in `C_v(f̂)` cancel the discriminant term `(D_E/2) R(f̂^2)` identically,
giving `W(f̂) = e W_ℚ(f)`. -/
theorem W_Q_common_scaling {ιV ιP : Type*} [Fintype ιV] [Fintype ιP]
    (e : ℝ) (he : e ≠ 0)
    (B_f R_f R2_f A_real_f : ℝ)
    (B_hat R_hat R2_hat A_Gamma_hat D_E : ℝ)
    (n_v δ_v C_v_hat : ιV → ℝ) (p_of : ιV → ιP) (C_p0 : ιP → ℝ)
    (hB : B_hat = e * B_f)
    (hR : R_hat = e * R_f)
    (hR2 : R2_hat = e * R2_f)
    (hA : A_Gamma_hat = e * A_real_f)
    (hC : ∀ v, C_v_hat v / e = C_p0 (p_of v) + (δ_v v / 2) * R2_f)
    (hdiscr : ∑ v : ιV, n_v v * δ_v v = D_E)
    (hlocal_deg : ∀ p : ιP, ∑ v ∈ Finset.univ.filter (fun v => p_of v = p), n_v v = 1) :
    A_Gamma_hat + (D_E / 2) * R2_hat + B_hat * R_hat / e - ∑ v : ιV, n_v v * C_v_hat v =
      e * (A_real_f + B_f * R_f - ∑ p : ιP, C_p0 p) := by
  have hCv : ∀ v, C_v_hat v = e * C_p0 (p_of v) + e * (δ_v v / 2) * R2_f := by
    intro v
    have hv := congrArg (fun x => e * x) (hC v)
    rw [mul_div_cancel₀ _ he] at hv
    linarith
  have hsum_C :
      ∑ v : ιV, n_v v * C_v_hat v =
      e * ∑ p : ιP, C_p0 p + (e * R2_f / 2) * D_E := by
    simp_rw [hCv, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_fiberwise_of_maps_to (g := p_of) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hfib :
          ∑ v ∈ Finset.univ.filter (fun v => p_of v = p), n_v v * (e * C_p0 (p_of v)) =
          (∑ v ∈ Finset.univ.filter (fun v => p_of v = p), n_v v) * (e * C_p0 p) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [(Finset.mem_filter.mp hv).2]
      rw [hfib, hlocal_deg p, one_mul]
    · rw [← hdiscr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
  rw [hB, hR, hR2, hA, hsum_C]
  field_simp [he]
  ring

/-- Packet-term decomposition (`spectral-main.tex` lines 14441–14447):
`C(q) - B R / e + ∑_l W(d_l)/c_l = A_Γ(q) + (D_E/2) R(q^2) + (∑_l W(d_l)/c_l - W(q))`. -/
lemma packet_term_eq_arch_discr_disp (e D_E B_q R_q R2_q A_Gamma_q C_q W_q leafSum : ℝ)
    (hW : W_q = A_Gamma_q + (D_E / 2) * R2_q + B_q * R_q / e - C_q) :
    C_q - B_q * R_q / e + leafSum =
      A_Gamma_q + (D_E / 2) * R2_q + (leafSum - W_q) := by
  linarith

/-- Scalar-block net contribution (`spectral-main.tex` lines 14466–14473):
`A_Γ(f_h) + (D_E/2) R(f_h^2) + R(f_h) B(f_h) / e - C(f_h) = W(f_h)`. -/
def scalarBlockEnergy (e D_E B_h R_h R2_h A_Gamma_h C_h : ℝ) : ℝ :=
  A_Gamma_h + (D_E / 2) * R2_h + B_h * R_h / e - C_h

/-- Target archimedean budget for the symmetric block (`spectral-main.tex` eq. `E2:budget`):
`A_sym = e * (r * n^2 * A_real(t) + (J / 2) * (C_P(a) + D_P(a)))`. -/
def symBlockBudget (n e : ℕ) (A_real_t C_P_val D_P_val : ℝ) : ℝ :=
  (e : ℝ) * ((symRank n : ℝ) * (n : ℝ) ^ 2 * A_real_t +
    ((dynkinIndex n : ℝ) / 2) * (C_P_val + D_P_val))

/-- **Symmetric-block local volume formula (`spectral-main.tex` eq. `E2:volume`):**
Combines `lem:E2sym` (with representative correction `repCorr_v`) and `lem:E2base`
(with different excess `(δ_v / 2) * qSqInt`) to yield
`D_v(sym) / e = J * (G_v + repCorr_v) + r * C_p^0(n t) + (δ_v / 2) * qSqInt`. -/
lemma symBlock_local_volume_combine (n e : ℕ) (he : e ≠ 0)
    (D_v_sym D_v_A D_v_0 C_p0_a C_p0_nt repCorr_v δ_v qSqInt : ℝ)
    (h_E2base : D_v_sym / (e : ℝ) = D_v_A + (δ_v / 2) * qSqInt)
    (h_E2sym : D_v_A = (dynkinIndex n : ℝ) * ((D_v_0 + repCorr_v) - C_p0_a / 2) +
      (symRank n : ℝ) * C_p0_nt) :
    D_v_sym / (e : ℝ) =
      (dynkinIndex n : ℝ) * ((D_v_0 - C_p0_a / 2) + repCorr_v) +
        (symRank n : ℝ) * C_p0_nt + (δ_v / 2) * qSqInt := by
  have _ : (e : ℝ) ≠ 0 := by exact_mod_cast he
  linarith

/-- Numerical identities entering the symmetric-power comparison.
No global volume inequality is included in these inputs. -/
structure SymTransferInputs (n e : ℕ) (ιV ιP ιH : Type*) [Fintype ιV] [Fintype ιP] [Fintype ιH] where
  /-- Positive degree `n > 0` (so `J(n) > 0`). -/
  hn : 0 < n
  /-- Extension degree `e = [E : ℚ] > 0`. -/
  he : 0 < e
  /-- Finite-place local degree weights `n_v`. -/
  n_v : ιV → ℝ
  /-- Rank-two local gains `G_v = D_v^0 - C_p^0(a)/2`. -/
  G_v : ιV → ℝ
  /-- Flag weights `w_v`. -/
  w_v : ιV → ℝ
  /-- Flag heights `h(α_v)`. -/
  h_alpha : ιV → ℝ
  /-- Local different valuations `δ_v`. -/
  δ_v : ιV → ℝ
  /-- Symmetric-block local volumes `D_v(sym)`. -/
  D_v_sym : ιV → ℝ
  /-- Finite representative corrections `∫ a d_v(λ) dR`. -/
  repCorr_v : ιV → ℝ
  /-- Scalar contact `C_p^0(n t)` at the prime below `v`. -/
  C_p0_nt : ιV → ℝ
  /-- Logarithmic root discriminant `D_E = (log |disc E|) / e`. -/
  D_E : ℝ
  /-- Discriminant–different identity `∑_v n_v δ_v = D_E` (`eq:E2:different`). -/
  h_discr : ∑ v : ιV, n_v v * δ_v v = D_E
  /-- Symmetric-block quantities `Δ_sym`, `B_sym`, `G_sym`, `L_∞`, and `∫ ∑_i q_i^2 dR`. -/
  Δ_sym : ℝ
  B_sym : ℝ
  G_sym_val : ℝ
  L_inf : ℝ
  qSqInt : ℝ
  /-- Trace profile scalar functionals `B(t)`, `R(t)`, `A_real(t)`, `∑_p C_p^0(t)`. -/
  B_t : ℝ
  R_t : ℝ
  A_real_t : ℝ
  C_p0_t_sum : ℝ
  /-- Archimedean mark forms `C_P(a)`, `D_P(a)` and integrated mark norm/height. -/
  C_P_val : ℝ
  D_P_val : ℝ
  markLogNormInt : ℝ
  markHeightInt : ℝ
  /-- Packet profiles `j : ιP` and weighted-frame data. -/
  R_pkt : ιP → ℝ
  B_pkt : ιP → ℝ
  R2_pkt : ιP → ℝ
  A_Gamma_pkt : ιP → ℝ
  C_pkt : ιP → ℝ
  W_pkt : ιP → ℝ
  leafEnergySum : ιP → ℝ
  D_mult_int : ℝ
  logLambda : ℝ
  /-- Scalar auxiliary blocks `h : ιH`. -/
  R_sc : ιH → ℝ
  B_sc : ιH → ℝ
  R2_sc : ιH → ℝ
  A_Gamma_sc : ιH → ℝ
  C_sc : ιH → ℝ
  /-- Symmetric-block local volume identity (`eq:E2:volume`). -/
  h_D_v_sym : ∀ v : ιV,
    D_v_sym v / (e : ℝ) =
      (dynkinIndex n : ℝ) * (G_v v + repCorr_v v) +
        (symRank n : ℝ) * C_p0_nt v + (δ_v v / 2) * qSqInt
  /-- Quadratic scaling of the scalar contact sum: `∑_v n_v C_p^0(n t) = n^2 ∑_p C_p^0(t)`. -/
  h_C_p0_nt_sum : ∑ v : ιV, n_v v * C_p0_nt v = (n : ℝ) ^ 2 * C_p0_t_sum
  /-- Mean-order product identity: `Δ_sym B_sym = e r n^2 B(t) R(t)`. -/
  h_ΔB_sym : Δ_sym * B_sym = (e : ℝ) * (symRank n : ℝ) * (n : ℝ) ^ 2 * B_t * R_t
  /-- Archimedean leading-row volume identity (`eq:E2:heights`). -/
  h_L_inf : L_inf - (e : ℝ) * Δ_sym * G_sym_val = (e : ℝ) * (dynkinIndex n : ℝ) * markLogNormInt
  /-- Projective height assembly: `∫ a h(P) dR = ∫ a avg log ‖λ‖ dR - ∑_v n_v ∫ a d_v(λ) dR`. -/
  h_markHeight : markHeightInt = markLogNormInt - ∑ v : ιV, n_v v * repCorr_v v
  /-- Multiset squared-order preservation (`spectral-main.tex` line 14453). -/
  h_multiset_sq : ∑ j : ιP, R2_pkt j = (e : ℝ) * qSqInt + ∑ h : ιH, R2_sc h
  /-- Packet energy definition `W(q_j) = A_Γ(q_j) + (D_E/2) R(q_j^2) + B_j R_j / e - C(q_j)`. -/
  h_W_pkt : ∀ j : ιP,
    W_pkt j = A_Gamma_pkt j + (D_E / 2) * R2_pkt j + B_pkt j * R_pkt j / (e : ℝ) - C_pkt j

/-- Complete data package for Proposition `prop:E2transfer` (`spectral-main.tex` lines 14370–14511),
designed to be instantiated directly from `Volume.VolumeIneq`, `NullProfiles`, and `LocalLayers`. -/
structure SymTransferData (n e : ℕ) (ιV ιP ιH : Type*) [Fintype ιV] [Fintype ιP] [Fintype ιH]
    extends SymTransferInputs n e ιV ιP ιH where
  /-- Weighted-frame volume comparison (`cor:Dframe` / `eq:Dcomparison` with `t_j = Λ⁻¹`). -/
  h_vol_comp :
    ∑ v : ιV, n_v v * D_v_sym v + ∑ h : ιH, C_sc h ≤
      Δ_sym * (B_sym - (e : ℝ) * G_sym_val)
      + ∑ h : ιH, B_sc h * R_sc h / (e : ℝ)
      + (e : ℝ) * ∑ v : ιV, n_v v * ((dynkinIndex n : ℝ) * w_v v * h_alpha v)
      + ∑ j : ιP, (C_pkt j - B_pkt j * R_pkt j / (e : ℝ) + leafEnergySum j)
      + D_mult_int + logLambda * ∑ j : ιP, R_pkt j

namespace SymTransferData

variable {n e : ℕ} {ιV ιP ιH : Type*} [Fintype ιV] [Fintype ιP] [Fintype ιH]
variable (D : SymTransferData n e ιV ιP ιH)

/-- Scalar energy `W_ℚ(t) = A_real(t) + B(t) R(t) - ∑_p C_p^0(t)`. -/
def W_Q_t : ℝ := D.A_real_t + D.B_t * D.R_t - D.C_p0_t_sum

/-- Target archimedean budget `A_sym` (`eq:E2:budget`). -/
def A_sym : ℝ := symBlockBudget n e D.A_real_t D.C_P_val D.D_P_val

/-- Dispersion error `ε_disp = ∑_j (∑_l W(d_{jl})/c_l - W(q_j^{pkt}))` (`def:E2presentation`). -/
def epsDisp : ℝ := ∑ j : ιP, (D.leafEnergySum j - D.W_pkt j)

/-- Residue error `ε_res = ∑_h W(f_h)` (`def:E2presentation`). -/
def epsRes : ℝ :=
  ∑ h : ιH, scalarBlockEnergy (e : ℝ) D.D_E (D.B_sc h) (D.R_sc h) (D.R2_sc h) (D.A_Gamma_sc h) (D.C_sc h)

/-- Archimedean error `ε_Γ = ∑_j A_Γ(q_j^{pkt}) - ∑_h A_Γ(f_h) - A_sym` (`def:E2presentation`). -/
def epsGamma : ℝ := ∑ j : ιP, D.A_Gamma_pkt j - ∑ h : ιH, D.A_Gamma_sc h - D.A_sym

/-- Metric error `ε_met = ∫ avg log |D_mult| dR + (log Λ) ∑_j R_j - L_∞` (`def:E2presentation`). -/
def epsMet : ℝ := D.D_mult_int + D.logLambda * ∑ j : ιP, D.R_pkt j - D.L_inf

/-- Sum of the four presentation errors `ε = ε_disp + ε_res + ε_Γ + ε_met`. -/
def totalErr : ℝ := D.epsDisp + D.epsRes + D.epsGamma + D.epsMet

/-- Intermediate symmetric-block-only volume inequality (`spectral-main.tex` lines 14477–14483). -/
theorem symBlock_volume_ineq :
    ∑ v : ιV, D.n_v v * D.D_v_sym v ≤
      (e : ℝ) * ∑ v : ιV, D.n_v v * ((dynkinIndex n : ℝ) * D.w_v v * D.h_alpha v)
      + D.L_inf - (e : ℝ) * D.Δ_sym * D.G_sym_val
      + D.Δ_sym * D.B_sym
      + D.A_sym
      + ((e : ℝ) * D.D_E / 2) * D.qSqInt
      + D.totalErr := by
  have hpkt_sum :
      ∑ j : ιP, (D.C_pkt j - D.B_pkt j * D.R_pkt j / (e : ℝ) + D.leafEnergySum j) =
      ∑ j : ιP, D.A_Gamma_pkt j + (D.D_E / 2) * ∑ j : ιP, D.R2_pkt j + D.epsDisp := by
    unfold epsDisp
    have h1 : ∀ j : ιP,
        D.C_pkt j - D.B_pkt j * D.R_pkt j / (e : ℝ) + D.leafEnergySum j =
        D.A_Gamma_pkt j + (D.D_E / 2) * D.R2_pkt j + (D.leafEnergySum j - D.W_pkt j) :=
      fun j => packet_term_eq_arch_discr_disp _ _ _ _ _ _ _ _ _ (D.h_W_pkt j)
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hres_expand :
      D.epsRes =
      ∑ h : ιH, D.A_Gamma_sc h + (D.D_E / 2) * ∑ h : ιH, D.R2_sc h +
        ∑ h : ιH, D.B_sc h * D.R_sc h / (e : ℝ) - ∑ h : ιH, D.C_sc h := by
    unfold epsRes scalarBlockEnergy
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcomp := D.h_vol_comp
  rw [hpkt_sum, D.h_multiset_sq] at hcomp
  unfold totalErr epsGamma epsMet
  linarith

/-- **`prop:E2transfer` (Transfer to the absolute spectral height inequality,
`spectral-main.tex` eq. `E2:transfer`, lines 14422–14505):**
```
∑_v n_v (G_v - w_v h(α_v))
  ≤ ∫ a h(P) dR + (1/2)(C_P(a) + D_P(a))
    + (r n^2 / J) W_ℚ(t) + (ε_disp + ε_res + ε_Γ + ε_met) / (e J).
``` -/
theorem prop_E2transfer :
    ∑ v : ιV, D.n_v v * (D.G_v v - D.w_v v * D.h_alpha v) ≤
      D.markHeightInt + (1 / 2) * (D.C_P_val + D.D_P_val)
      + ((symRank n : ℝ) * (n : ℝ) ^ 2 / (dynkinIndex n : ℝ)) * D.W_Q_t
      + D.totalErr / ((e : ℝ) * (dynkinIndex n : ℝ)) := by
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast D.he
  have hJ_pos : (0 : ℝ) < (dynkinIndex n : ℝ) := dynkinIndex_pos_real D.hn
  have heJ_pos : (0 : ℝ) < (e : ℝ) * (dynkinIndex n : ℝ) := mul_pos he_pos hJ_pos
  have hDv_mul : ∀ v : ιV,
      D.D_v_sym v =
        (e : ℝ) * (dynkinIndex n : ℝ) * (D.G_v v + D.repCorr_v v)
        + (e : ℝ) * (symRank n : ℝ) * D.C_p0_nt v
        + ((e : ℝ) * D.qSqInt / 2) * D.δ_v v := by
    intro v
    have hv := congrArg (fun x => (e : ℝ) * x) (D.h_D_v_sym v)
    rw [mul_div_cancel₀ _ he_pos.ne'] at hv
    linarith
  have hlhs_expand :
      ∑ v : ιV, D.n_v v * D.D_v_sym v =
      (e : ℝ) * (dynkinIndex n : ℝ) * ∑ v : ιV, D.n_v v * D.G_v v
      + (e : ℝ) * (dynkinIndex n : ℝ) * ∑ v : ιV, D.n_v v * D.repCorr_v v
      + (e : ℝ) * (symRank n : ℝ) * (n : ℝ) ^ 2 * D.C_p0_t_sum
      + ((e : ℝ) * D.D_E / 2) * D.qSqInt := by
    have h1 : ∀ v : ιV,
        D.n_v v * D.D_v_sym v =
        ((e : ℝ) * (dynkinIndex n : ℝ)) * (D.n_v v * D.G_v v)
        + ((e : ℝ) * (dynkinIndex n : ℝ)) * (D.n_v v * D.repCorr_v v)
        + ((e : ℝ) * (symRank n : ℝ)) * (D.n_v v * D.C_p0_nt v)
        + ((e : ℝ) * D.qSqInt / 2) * (D.n_v v * D.δ_v v) := fun v => by
      rw [hDv_mul v]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [D.h_C_p0_nt_sum, D.h_discr]
    ring
  have hflag_expand :
      (e : ℝ) * ∑ v : ιV, D.n_v v * ((dynkinIndex n : ℝ) * D.w_v v * D.h_alpha v) =
      (e : ℝ) * (dynkinIndex n : ℝ) * ∑ v : ιV, D.n_v v * (D.w_v v * D.h_alpha v) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hmain := D.symBlock_volume_ineq
  rw [hlhs_expand, hflag_expand, D.h_ΔB_sym] at hmain
  -- The `((e * D_E) / 2) * qSqInt` terms cancel identically between LHS and RHS!
  have hscaled :
      (e : ℝ) * (dynkinIndex n : ℝ) * ∑ v : ιV, D.n_v v * (D.G_v v - D.w_v v * D.h_alpha v) ≤
      (e : ℝ) * (dynkinIndex n : ℝ) * (D.markHeightInt + (1 / 2) * (D.C_P_val + D.D_P_val))
      + (e : ℝ) * (symRank n : ℝ) * (n : ℝ) ^ 2 * D.W_Q_t
      + D.totalErr := by
    have hdiff :
        ∑ v : ιV, D.n_v v * (D.G_v v - D.w_v v * D.h_alpha v) =
        ∑ v : ιV, D.n_v v * D.G_v v - ∑ v : ιV, D.n_v v * (D.w_v v * D.h_alpha v) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hdiff, D.h_markHeight]
    unfold W_Q_t
    unfold A_sym symBlockBudget at hmain
    linarith [D.h_L_inf]
  -- Divide by `e * J > 0`.
  have hdiv := div_le_div_of_nonneg_right hscaled heJ_pos.le
  rw [mul_div_cancel_left₀ _ heJ_pos.ne'] at hdiv
  refine hdiv.trans (le_of_eq ?_)
  field_simp [he_pos.ne', hJ_pos.ne']

/-- Corollary of `prop:E2transfer` using `r n^2 / J = 6 n / (n + 2) < 6`
(`spectral-main.tex` lines 14507–14511): if `|W_ℚ(t)| ≤ ε₁` and `totalErr / (e J) ≤ ε₂`, then
`∑_v n_v (G_v - w_v h(α_v)) ≤ ∫ a h(P) dR + (1/2)(C_P(a) + D_P(a)) + 6 ε₁ + ε₂`. -/
theorem prop_E2transfer_of_small_errors {ε₁ ε₂ : ℝ} (hε₁ : |D.W_Q_t| ≤ ε₁)
    (hε₂ : D.totalErr / ((e : ℝ) * (dynkinIndex n : ℝ)) ≤ ε₂) :
    ∑ v : ιV, D.n_v v * (D.G_v v - D.w_v v * D.h_alpha v) ≤
      D.markHeightInt + (1 / 2) * (D.C_P_val + D.D_P_val) + 6 * ε₁ + ε₂ := by
  have htr := D.prop_E2transfer
  have hratio_lt : ((symRank n : ℝ) * (n : ℝ) ^ 2) / (dynkinIndex n : ℝ) < 6 :=
    symTraceRatio_lt_six D.hn
  have hratio_nn : 0 ≤ ((symRank n : ℝ) * (n : ℝ) ^ 2) / (dynkinIndex n : ℝ) := by
    have := dynkinIndex_pos_real D.hn
    positivity
  have hW_le : D.W_Q_t ≤ ε₁ := (le_abs_self _).trans hε₁
  have hε₁_nn : 0 ≤ ε₁ := (abs_nonneg _).trans hε₁
  have hterm : ((symRank n : ℝ) * (n : ℝ) ^ 2 / (dynkinIndex n : ℝ)) * D.W_Q_t ≤ 6 * ε₁ := by
    calc ((symRank n : ℝ) * (n : ℝ) ^ 2 / (dynkinIndex n : ℝ)) * D.W_Q_t
        ≤ ((symRank n : ℝ) * (n : ℝ) ^ 2 / (dynkinIndex n : ℝ)) * ε₁ :=
            mul_le_mul_of_nonneg_left hW_le hratio_nn
      _ ≤ 6 * ε₁ := mul_le_mul_of_nonneg_right hratio_lt.le hε₁_nn
  linarith

end SymTransferData

/-- Lightweight structure-free form of `prop:E2transfer` for direct composition in `Interlacing.lean`. -/
theorem prop_E2transfer_direct {n e : ℕ} (hn : 0 < n) (he : 0 < e)
    (G_sum flag_sum repCorr_sum markLogNormInt markHeightInt : ℝ)
    (C_P_val D_P_val W_Q_t totalErr : ℝ)
    (D_sym_sum C_p0_t_sum B_t R_t A_real_t D_E qSqInt L_inf Δ_sym B_sym G_sym_val : ℝ)
    (h_W_Q : W_Q_t = A_real_t + B_t * R_t - C_p0_t_sum)
    (h_sym_ineq :
      D_sym_sum ≤
        (e : ℝ) * (dynkinIndex n : ℝ) * flag_sum
        + L_inf - (e : ℝ) * Δ_sym * G_sym_val
        + Δ_sym * B_sym
        + symBlockBudget n e A_real_t C_P_val D_P_val
        + ((e : ℝ) * D_E / 2) * qSqInt
        + totalErr)
    (h_D_sym :
      D_sym_sum =
        (e : ℝ) * (dynkinIndex n : ℝ) * (G_sum + repCorr_sum)
        + (e : ℝ) * (symRank n : ℝ) * (n : ℝ) ^ 2 * C_p0_t_sum
        + ((e : ℝ) * D_E / 2) * qSqInt)
    (h_ΔB : Δ_sym * B_sym = (e : ℝ) * (symRank n : ℝ) * (n : ℝ) ^ 2 * B_t * R_t)
    (h_L_inf : L_inf - (e : ℝ) * Δ_sym * G_sym_val = (e : ℝ) * (dynkinIndex n : ℝ) * markLogNormInt)
    (h_mh : markHeightInt = markLogNormInt - repCorr_sum) :
    G_sum - flag_sum ≤
      markHeightInt + (1 / 2) * (C_P_val + D_P_val)
      + ((symRank n : ℝ) * (n : ℝ) ^ 2 / (dynkinIndex n : ℝ)) * W_Q_t
      + totalErr / ((e : ℝ) * (dynkinIndex n : ℝ)) := by
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hJ_pos : (0 : ℝ) < (dynkinIndex n : ℝ) := dynkinIndex_pos_real hn
  have heJ_pos : (0 : ℝ) < (e : ℝ) * (dynkinIndex n : ℝ) := mul_pos he_pos hJ_pos
  rw [h_D_sym, h_ΔB] at h_sym_ineq
  unfold symBlockBudget at h_sym_ineq
  have hscaled :
      (e : ℝ) * (dynkinIndex n : ℝ) * (G_sum - flag_sum) ≤
      (e : ℝ) * (dynkinIndex n : ℝ) * (markHeightInt + (1 / 2) * (C_P_val + D_P_val))
      + (e : ℝ) * (symRank n : ℝ) * (n : ℝ) ^ 2 * W_Q_t
      + totalErr := by
    rw [h_W_Q, h_mh]
    linarith [h_L_inf]
  have hdiv := div_le_div_of_nonneg_right hscaled heJ_pos.le
  rw [mul_div_cancel_left₀ _ heJ_pos.ne'] at hdiv
  refine hdiv.trans (le_of_eq ?_)
  field_simp [he_pos.ne', hJ_pos.ne']

end TransferProposition

end TwoBand.Height



