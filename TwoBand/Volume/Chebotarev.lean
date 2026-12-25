import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.Frobenius
import OAI.NumberTheory.Beal.Frobenius
import OAI.NumberTheory.Beal.PrimeEstimate.Disk
import OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm
import OAI.NumberTheory.Beal.PrimeEstimate.Laplace
import OAI.NumberTheory.Beal.PrimeEstimate.Right
import OAI.NumberTheory.Transcendence.Arith.Place.Below
import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas

/-!
# M3.1 · Fixed-Field Chebotarev / Mertens Prime-Class Estimates (`spectral-main.tex` §§7–8)

Proves quantitative fixed-field Chebotarev and Mertens prime-class estimates with
de la Vallée Poussin error `exp(-c_E √(log X))` for any finite Galois number field
`E / ℚ` whose Galois group decomposes as `G₀ × (ℤ/Mℤ)ˣ` where `G₀` is a rational
finite group and `M = 1` or `M` is a prime unramified in the fixed field `E₀`,
together with:
* `isRationalGroup_a274721`: any group with a normal subgroup `N` of order dividing `3`,
  elementary abelian 2-group quotient `G / N`, and an element inverting `N` is rational;
* `ChebotarevResult E`: Part (i) `theta` prime-class sum, Part (ii) uniform endpoint-flexible
  `mertens` estimate, short-interval `split_prime_exists`, and divergence of
  `∑_{p split} 1 / log p`.

## Four-Stage Architecture
1. Quantitative shifted-lattice and ideal-norm counting in residue classes modulo `M`
   via Lipschitz boundary covering of the orthants of `normLeOne K` and
   `FiniteField.unitsMap_norm_surjective`.
2. Holomorphic continuation of twisted Dedekind L-functions `L_K(s, χ)` to
   `Re s > 1 - 1/[K:ℚ]`, clearing `s = 1` for real quadratic `χ` via `dedekindZeta`
   on the quadratic subextension `K'/K`, and de la Vallée Poussin zero-free strip
   reusing `OAI.NumberTheory.Beal.PrimeEstimate.{Laplace, Disk}`.
3. Complex Fourier inversion, rectangle contour shift, and complex desmoothing
   yielding `θ_{K, χ}^{(1)}(x) = 1_{χ=1} e^x + O(e^{x - c √x})`.
4. Rational-group class-function inversion (strong induction on `orderOf`),
   Dirichlet character orthogonality, Frobenius-place dictionary, and partial summation.
-/

noncomputable section
set_option autoImplicit false

open scoped Classical BigOperators Real Pointwise Topology
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Filter MeasureTheory Complex Set Metric

namespace TwoBand.Volume

/-! ## Section 1 · Public Interface & Rational Group Predicate -/

/-- A group `G` is rational if every element is conjugate to every generator of its cyclic
subgroup (equivalently, every complex character of `G` is `ℚ`-valued). -/
def IsRationalGroup (G : Type*) [Group G] : Prop :=
  ∀ (g : G) (k : ℕ), Nat.Coprime k (orderOf g) → IsConj g (g ^ k)

/-- Total place weight above `p` on unramified places with arithmetic Frobenius `φ`. -/
def frobWeight (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    (φ : Gal(E/ℚ)) (p : Nat.Primes) : ℝ :=
  ∑ v ∈ (pPlaces E p.val).filter (fun v => v.abv (NumberField.discr E) = 1 ∧ frob v = φ),
    v.place.weight

/-- A rational prime `p` is completely split and unramified in `E` if every place `v | p`
satisfies `v.abv (discr E) = 1` and `frob v = 1`. -/
def IsSplitUnramified (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    (p : Nat.Primes) : Prop :=
  ∀ v ∈ pPlaces E p.val, v.abv (NumberField.discr E) = 1 ∧ frob v = 1

/-- Fixed-field Chebotarev / Mertens prime-class estimates with de la Vallée Poussin error
`exp(-c √(log X))` for a Galois number field `E / ℚ`. -/
structure ChebotarevResult (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E] where
  c : ℝ
  c_pos : 0 < c
  /-- Part (i): Weighted Chebyshev prime-class sum up to `X ≥ 2`. -/
  theta : ∀ φ : Gal(E/ℚ), ∃ C > 0, ∀ X : ℝ, 2 ≤ X →
    |∑ p ∈ PrimeEstimate.primes (Real.log X), Real.log p.val * frobWeight E φ p -
      X / (Module.finrank ℚ E : ℝ)| ≤ C * X * Real.exp (-c * Real.sqrt (Real.log X))
  /-- Part (ii): Uniform endpoint-flexible Mertens prime-class estimate for `2 ≤ A ≤ B`. -/
  mertens : ∀ φ : Gal(E/ℚ), ∃ C > 0, ∀ A B : ℝ, 2 ≤ A → A ≤ B →
    ∀ s : Finset Nat.Primes,
      (∀ p : Nat.Primes, A < (p.val : ℝ) → (p.val : ℝ) < B → p ∈ s) →
      (∀ p ∈ s, A ≤ (p.val : ℝ) ∧ (p.val : ℝ) ≤ B) →
      |∑ p ∈ s, (Real.log p.val / p.val) * frobWeight E φ p -
        Real.log (B / A) / (Module.finrank ℚ E : ℝ)| ≤ C * Real.exp (-c * Real.sqrt (Real.log A))
  /-- Short-interval existence of completely split unramified primes. -/
  split_prime_exists : ∃ c' > 0, ∀ᶠ x : ℝ in atTop,
    ∃ p : Nat.Primes, x < (p.val : ℝ) ∧
      (p.val : ℝ) ≤ x * (1 + Real.exp (-c' * Real.sqrt (Real.log x))) ∧
      IsSplitUnramified E p
  /-- Divergence of `∑_{p split} 1 / log p`. -/
  split_prime_inv_log_diverges :
    Tendsto (fun X : ℝ => ∑ p ∈ (PrimeEstimate.primes (Real.log X)).filter (IsSplitUnramified E),
      (Real.log p.val)⁻¹) atTop atTop

/-- Every group with a normal subgroup `N` of order dividing `3`, elementary abelian 2-group
quotient `G / N` (`∀ g, g ^ 2 ∈ N`), and an element inverting `N` is a rational group.
Covers A274721's base field `E₀ = ℚ(i, ζ₃, √(k²+1), U)`. -/
theorem isRationalGroup_a274721 {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hN : Nat.card N ∣ 3) (hQ : ∀ g : G, g ^ 2 ∈ N)
    (hinv : ∃ τ : G, ∀ x ∈ N, τ * x * τ⁻¹ = x⁻¹) : IsRationalGroup G := by
  have hN_pow3 : ∀ x ∈ N, x ^ 3 = 1 := by
    intro x hx
    have hfin : Finite N := Nat.finite_of_card_ne_zero (by
      intro h0
      rw [h0] at hN
      exact absurd (zero_dvd_iff.mp hN) (by decide))
    have : Fintype N := Fintype.ofFinite N
    have hcard : Fintype.card N ∣ 3 := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨m, hm⟩ := hcard
    have hx1 : (⟨x, hx⟩ : N) ^ Fintype.card N = 1 := pow_card_eq_one
    have hx3 : (⟨x, hx⟩ : N) ^ 3 = 1 := by
      rw [hm, pow_mul, hx1, one_pow]
    exact congrArg Subtype.val hx3
  have hcomm_mod : ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ N := by
    intro a b
    have hq : ∀ q : G ⧸ N, q ^ 2 = 1 := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact hQ g
    have hab : (QuotientGroup.mk a : G ⧸ N) * QuotientGroup.mk b =
        QuotientGroup.mk b * QuotientGroup.mk a := by
      have h1 : ∀ q : G ⧸ N, q⁻¹ = q := fun q => by
        rw [inv_eq_iff_mul_eq_one, ← sq]
        exact hq q
      calc (QuotientGroup.mk a : G ⧸ N) * QuotientGroup.mk b
          = ((QuotientGroup.mk a : G ⧸ N) * QuotientGroup.mk b)⁻¹ := (h1 _).symm
        _ = (QuotientGroup.mk b)⁻¹ * (QuotientGroup.mk a)⁻¹ := mul_inv_rev _ _
        _ = QuotientGroup.mk b * QuotientGroup.mk a := by rw [h1, h1]
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [hab]
    group
  have hconj_inv : ∀ g : G, IsConj g g⁻¹ := by
    intro g
    by_cases hg2 : g ^ 2 = 1
    · have hgi : g⁻¹ = g := by
        rw [inv_eq_iff_mul_eq_one, ← sq]
        exact hg2
      rw [hgi]
    · have hg6 : g ^ 6 = 1 := by
        have h := hN_pow3 (g ^ 2) (hQ g)
        rwa [← pow_mul] at h
      have hcard3 : Nat.card N = 3 := by
        have hpos : 0 < Nat.card N := Nat.pos_of_dvd_of_pos hN (by decide)
        have hne1 : Nat.card N ≠ 1 := by
          intro h1
          have hfin : Finite N := Nat.finite_of_card_ne_zero (by omega)
          have : Fintype N := Fintype.ofFinite N
          have hsub : Subsingleton N := Fintype.card_le_one_iff_subsingleton.mp
            (by rw [← Nat.card_eq_fintype_card]; omega)
          have : (⟨g ^ 2, hQ g⟩ : N) = 1 := Subsingleton.elim _ _
          exact hg2 (congrArg Subtype.val this)
        have hle := Nat.le_of_dvd (by decide) hN
        have := Nat.dvd_prime (by decide : Nat.Prime 3) |>.mp hN
        rcases this with h1 | h3
        · exact (hne1 h1).elim
        · exact h3
      have hN_sub : ∀ m ∈ N, m = 1 ∨ m = g ^ 2 ∨ m = (g ^ 2) ^ 2 := by
        intro m hm
        have hfin : Finite N := Nat.finite_of_card_ne_zero (by omega)
        have : Fintype N := Fintype.ofFinite N
        have hcardN : Fintype.card N = 3 := by rwa [← Nat.card_eq_fintype_card]
        let a : N := ⟨g ^ 2, hQ g⟩
        have ha1 : a ≠ 1 := fun h => hg2 (congrArg Subtype.val h)
        have ha3 : a ^ 3 = 1 := Subtype.ext (hN_pow3 (g ^ 2) (hQ g))
        have ha2_ne1 : a ^ 2 ≠ 1 := by
          intro h2
          have : a = 1 := by
            calc a = a ^ 3 * (a ^ 2)⁻¹ := by group
              _ = 1 := by rw [ha3, h2]; simp
          exact ha1 this
        have ha2_nea : a ^ 2 ≠ a := by
          intro h
          have : a = 1 := by
            calc a = a ^ 2 * a⁻¹ := by group
              _ = a * a⁻¹ := by rw [h]
              _ = 1 := by group
          exact ha1 this
        let S : Finset N := {1, a, a ^ 2}
        have hScard : S.card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [ha2_nea.symm]
          · simp [ha1.symm, ha2_ne1.symm]
        have hSuniv : S = Finset.univ :=
          Finset.eq_univ_of_card S (by rw [hScard, hcardN])
        have hmem : (⟨m, hm⟩ : N) ∈ S := by rw [hSuniv]; exact Finset.mem_univ _
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · exact Or.inr (Or.inr (congrArg Subtype.val h))
      obtain ⟨τ, hτ⟩ := hinv
      let z := g ^ 3
      let x := (g ^ 2) ^ 2
      have hxN : x ∈ N := N.pow_mem (hQ g) 2
      have hgzx : g = z * x := by
        dsimp [z, x]
        rw [← pow_mul, ← pow_add]
        calc g = g ^ 1 * 1 := by simp
          _ = g ^ 1 * g ^ 6 := by rw [hg6]
          _ = g ^ (3 + 2 * 2) := by rw [← pow_add]
      have hz2 : z ^ 2 = 1 := by
        dsimp [z]
        rw [← pow_mul]
        exact hg6
      have hz_comm : ∀ m ∈ N, z * m = m * z := by
        intro m hm
        rcases hN_sub m hm with rfl | rfl | rfl
        · simp
        · dsimp [z]; rw [← pow_add, ← pow_add, add_comm]
        · dsimp [z]; rw [← pow_mul, ← pow_add, ← pow_add, add_comm]
      let m := (τ * z * τ⁻¹) * z⁻¹
      have hmN : m ∈ N := hcomm_mod τ z
      have hτz : τ * z * τ⁻¹ = m * z := by dsimp [m]; group
      have hm2 : m ^ 2 = 1 := by
        have h1 : (τ * z * τ⁻¹) ^ 2 = 1 := by
          calc (τ * z * τ⁻¹) ^ 2 = (τ * z * τ⁻¹) * (τ * z * τ⁻¹) := sq _
            _ = τ * z ^ 2 * τ⁻¹ := by rw [sq]; group
            _ = 1 := by rw [hz2]; group
        rw [hτz] at h1
        have h2 : (m * z) ^ 2 = m ^ 2 * z ^ 2 := by
          rw [sq, sq, sq, mul_assoc, ← mul_assoc z m z, hz_comm m hmN]
          group
        rw [h2, hz2, mul_one] at h1
        exact h1
      have hm1 : m = 1 := by
        have hm3 := hN_pow3 m hmN
        calc m = m ^ 3 * (m ^ 2)⁻¹ := by group
          _ = 1 := by rw [hm3, hm2]; simp
      have hτz' : τ * z * τ⁻¹ = z := by rw [hτz, hm1, one_mul]
      have hτx : τ * x * τ⁻¹ = x⁻¹ := hτ x hxN
      have hτg : τ * g * τ⁻¹ = g⁻¹ := by
        have hzx_comm : z * x = x * z := hz_comm x hxN
        have hzi : z⁻¹ = z := by
          rw [inv_eq_iff_mul_eq_one, ← sq]
          exact hz2
        calc τ * g * τ⁻¹ = τ * (z * x) * τ⁻¹ := by rw [hgzx]
          _ = (τ * z * τ⁻¹) * (τ * x * τ⁻¹) := by group
          _ = z * x⁻¹ := by rw [hτz', hτx]
          _ = x⁻¹ * z⁻¹ := by
            rw [hzi]
            have := congrArg (fun u => x⁻¹ * u * x⁻¹) hzx_comm
            simpa [mul_assoc] using this.symm
          _ = (z * x)⁻¹ := (mul_inv_rev z x).symm
          _ = g⁻¹ := by rw [← hgzx]
      exact isConj_iff.mpr ⟨τ, hτg⟩
  intro g k hk
  have hg6 : g ^ 6 = 1 := by
    have h := hN_pow3 (g ^ 2) (hQ g)
    rwa [← pow_mul] at h
  have hdvd : orderOf g ∣ 6 := orderOf_dvd_of_pow_eq_one hg6
  have hpos : 0 < orderOf g := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hmod : g ^ k = g ^ (k % orderOf g) := by
    conv_lhs => rw [← Nat.div_add_mod k (orderOf g)]
    rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
  have hk' : Nat.Coprime (k % orderOf g) (orderOf g) := by
    rwa [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
  have hlt : k % orderOf g < orderOf g := Nat.mod_lt k hpos
  have hord_cases : orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 6 := by
    have hle : orderOf g ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    interval_cases h : orderOf g <;> simp_all
  rw [hmod]
  rcases hord_cases with ho | ho | ho | ho
  · have : k % orderOf g = 0 := by omega
    rw [this, pow_zero]
    have hg1 : g = 1 := orderOf_eq_one_iff.mp ho
    rw [hg1]
  · have hlt2 : k % orderOf g < 2 := ho ▸ hlt
    have hk2 : Nat.Coprime (k % orderOf g) 2 := ho ▸ hk'
    have : k % orderOf g = 1 := by
      interval_cases r : k % orderOf g
      · simp at hk2
      · rfl
    rw [this, pow_one]
  · have hlt3 : k % orderOf g < 3 := ho ▸ hlt
    have hk3 : Nat.Coprime (k % orderOf g) 3 := ho ▸ hk'
    have : k % orderOf g = 1 ∨ k % orderOf g = 2 := by
      interval_cases r : k % orderOf g
      · simp at hk3
      · left; rfl
      · right; rfl
    rcases this with hr | hr
    · rw [hr, pow_one]
    · rw [hr]
      have hg3 : g ^ 3 = 1 := by rw [← ho]; exact pow_orderOf_eq_one g
      have hinv_eq : g ^ 2 = g⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← pow_succ]
        exact hg3
      rw [hinv_eq]
      exact hconj_inv g
  · have hlt6 : k % orderOf g < 6 := ho ▸ hlt
    have hk6 : Nat.Coprime (k % orderOf g) 6 := ho ▸ hk'
    have : k % orderOf g = 1 ∨ k % orderOf g = 5 := by
      interval_cases r : k % orderOf g
      · simp at hk6
      · left; rfl
      · exact absurd hk6 (by decide)
      · exact absurd hk6 (by decide)
      · exact absurd hk6 (by decide)
      · right; rfl
    rcases this with hr | hr
    · rw [hr, pow_one]
    · rw [hr]
      have hinv_eq : g ^ 5 = g⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← pow_succ]
        exact hg6
      rw [hinv_eq]
      exact hconj_inv g

/-! ## Section 1b · Rational-Group Class-Function Span -/

/-- Averaged subgroup indicator on a finite group `G`:
`subClassAvg H g = (1 / |G|) · #{x ∈ G : x g x⁻¹ ∈ H}`. -/
def subClassAvg {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (g : G) : ℝ :=
  (((Finset.univ.filter fun x : G => x * g * x⁻¹ ∈ H).card : ℕ) : ℝ) / (Fintype.card G : ℝ)

lemma subClassAvg_conj {G : Type*} [Group G] [Fintype G] (H : Subgroup G) {g₁ g₂ : G}
    (h : IsConj g₁ g₂) : subClassAvg H g₁ = subClassAvg H g₂ := by
  obtain ⟨u, rfl⟩ := isConj_iff.mp h
  unfold subClassAvg
  congr 2
  refine Finset.card_bij (fun x _ => x * u⁻¹) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    convert hx using 1
    group
  · intro x₁ _ x₂ _ he
    exact mul_right_cancel he
  · intro y hy
    refine ⟨y * u, ?_, by group⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    convert hy using 1
    group

lemma subClassAvg_self_pos {G : Type*} [Group G] [Fintype G] (H : Subgroup G) {g : G}
    (hg : g ∈ H) : 0 < subClassAvg H g := by
  unfold subClassAvg
  apply div_pos
  · exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, by simp [hg]⟩)
  · exact Nat.cast_pos.mpr Fintype.card_pos

lemma sum_subClassAvg {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    (∑ g : G, subClassAvg H g) / (Fintype.card G : ℝ) =
      (Fintype.card H : ℝ) / (Fintype.card G : ℝ) := by
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold subClassAvg
  rw [← Finset.sum_div, div_div]
  have hsum : (∑ g : G, ((Finset.univ.filter fun x : G => x * g * x⁻¹ ∈ H).card : ℝ)) =
      (Fintype.card G : ℝ) * (Fintype.card H : ℝ) := by
    have h1 : ∀ g : G, ((Finset.univ.filter fun x : G => x * g * x⁻¹ ∈ H).card : ℝ) =
        ∑ x : G, if x * g * x⁻¹ ∈ H then (1 : ℝ) else 0 := fun g => by
      simp [Finset.sum_boole]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ x : G, (∑ g : G, if x * g * x⁻¹ ∈ H then (1 : ℝ) else 0) = (Fintype.card H : ℝ) := by
      intro x
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨g, hg⟩ => ⟨x * g * x⁻¹, (Finset.mem_filter.mp hg).2⟩
          invFun := fun ⟨h, hh⟩ => ⟨x⁻¹ * h * x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            convert hh using 1; group⟩⟩
          left_inv := fun ⟨g, _⟩ => Subtype.ext (by group)
          right_inv := fun ⟨h, _⟩ => Subtype.ext (by group) }
    simp [h2]
  rw [hsum]
  field_simp

/-- In any finite rational group `G`, the indicator of any conjugacy class is an `ℝ`-linear
combination of the averaged subgroup indicators `subClassAvg H`. -/
theorem rationalGroup_class_span {G : Type*} [Group G] [Fintype G]
    (hG : IsRationalGroup G) (φ : G) :
    ∃ coeff : Subgroup G → ℝ,
      ∀ g : G, (if IsConj g φ then (1 : ℝ) else 0) = ∑ H : Subgroup G, coeff H * subClassAvg H g := by
  suffices h : ∀ n : ℕ, ∀ φ : G, orderOf φ = n →
      ∃ coeff : Subgroup G → ℝ,
        ∀ g : G, (if IsConj g φ then (1 : ℝ) else 0) =
          ∑ H : Subgroup G, coeff H * subClassAvg H g from
    h (orderOf φ) φ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro φ hφ
    let H₀ : Subgroup G := Subgroup.zpowers φ
    have hφH₀ : φ ∈ H₀ := Subgroup.mem_zpowers φ
    have hd₀ : 0 < subClassAvg H₀ φ := subClassAvg_self_pos H₀ hφH₀
    let f : G → ℝ := fun g =>
      (subClassAvg H₀ φ)⁻¹ * subClassAvg H₀ g - if IsConj g φ then 1 else 0
    have hf_supp : ∀ g : G, f g ≠ 0 → orderOf g < n := by
      intro g hfg
      have hnc : ¬ IsConj g φ := by
        intro hc
        apply hfg
        dsimp [f]
        rw [subClassAvg_conj H₀ hc, ite_eq_left hc, inv_mul_cancel₀ hd₀.ne', sub_self]
      have hpos : subClassAvg H₀ g ≠ 0 := by
        intro h0
        apply hfg
        dsimp [f]
        rw [h0, mul_zero, ite_eq_right hnc, sub_zero]
      have hne : (Finset.univ.filter fun x : G => x * g * x⁻¹ ∈ H₀).Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty] at he
        apply hpos
        simp [subClassAvg, he]
      obtain ⟨x, hx⟩ := hne
      have hxH : x * g * x⁻¹ ∈ Subgroup.zpowers φ := (Finset.mem_filter.mp hx).2
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hxH
      have hfin : IsOfFinOrder φ := isOfFinOrder_of_finite φ
      have hord_pos : 0 < orderOf φ := hfin.orderOf_pos
      let m : ℕ := (k % (orderOf φ : ℤ)).toNat
      have hm_eq : φ ^ m = φ ^ k := by
        have h1 : (m : ℤ) = k % (orderOf φ : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg k (by exact_mod_cast hord_pos.ne'))
        rw [← zpow_natCast, h1]
        have h2 := Int.emod_add_mul_ediv k (orderOf φ : ℤ)
        conv_rhs => rw [← h2]
        rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
      have hconj_m : IsConj g (φ ^ m) := by
        rw [hm_eq, hk]
        exact isConj_iff.mpr ⟨x, rfl⟩
      have hord_eq : orderOf g = orderOf (φ ^ m) := by
        obtain ⟨u, hu⟩ := isConj_iff.mp hconj_m
        rw [← hu]
        exact (MulAut.conj u).orderOf_eq g |>.symm
      have hdvd : orderOf g ∣ n := by
        rw [hord_eq, ← hφ]
        exact orderOf_pow_dvd m
      have hle : orderOf g ≤ n := Nat.le_of_dvd (hφ ▸ hord_pos) hdvd
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hcop : Nat.Coprime m (orderOf φ) := by
        have h1 : orderOf (φ ^ m) = orderOf φ / Nat.gcd (orderOf φ) m :=
          orderOf_pow' φ (by
            intro hm0
            rw [hm0, pow_zero, orderOf_one] at hord_eq
            have hφ1 : orderOf φ = 1 := by omega
            have hφ_eq1 : φ = 1 := orderOf_eq_one_iff.mp hφ1
            have hg_eq1 : g = 1 := orderOf_eq_one_iff.mp hord_eq
            exact hnc (by rw [hg_eq1, hφ_eq1]))
        rw [← hord_eq, heq, ← hφ] at h1
        have hg_dvd : Nat.gcd (orderOf φ) m ∣ orderOf φ := Nat.gcd_dvd_left _ _
        have hg_pos : 0 < Nat.gcd (orderOf φ) m := Nat.gcd_pos_of_pos_left m hord_pos
        have hg1 : Nat.gcd (orderOf φ) m = 1 := by
          have hmul := Nat.div_mul_cancel hg_dvd
          rw [← h1] at hmul
          nlinarith
        rwa [Nat.Coprime, Nat.gcd_comm]
      have hconj_φ : IsConj φ (φ ^ m) := hG φ m hcop
      exact hnc (hconj_m.trans hconj_φ.symm)
    -- Express `f` as a sum over elements `a` with `orderOf a < n`, weighted by `1 / |C(a)|`
    let S := Finset.univ.filter fun a : G => orderOf a < n
    have hcoeff_each : ∀ a ∈ S, ∃ c : Subgroup G → ℝ,
        ∀ g : G, (if IsConj g a then (1 : ℝ) else 0) = ∑ H : Subgroup G, c H * subClassAvg H g :=
      fun a ha => ih (orderOf a) (Finset.mem_filter.mp ha).2 a rfl
    choose ca hca using hcoeff_each
    let classCard (a : G) : ℝ :=
      ((Finset.univ.filter fun b : G => IsConj b a).card : ℝ)
    have hcc_pos : ∀ a : G, 0 < classCard a := fun a =>
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, IsConj.refl a⟩⟩)
    let coeff : Subgroup G → ℝ := fun H =>
      (if H = H₀ then (subClassAvg H₀ φ)⁻¹ else 0) -
        ∑ a ∈ S.attach, (f a.1 / classCard a.1) * ca a.1 a.2 H
    refine ⟨coeff, fun g => ?_⟩
    have hfg_sum : f g = ∑ a ∈ S.attach, (f a.1 / classCard a.1) *
        (if IsConj g a.1 then (1 : ℝ) else 0) := by
      have hf_conj : ∀ a : G, IsConj g a → f a = f g := by
        intro a ha
        dsimp [f]
        rw [subClassAvg_conj H₀ ha.symm]
        congr 1
        exact if_congr ⟨fun h => ha.trans h, fun h => ha.symm.trans h⟩ rfl rfl
      by_cases hfg : f g = 0
      · rw [hfg]
        symm
        apply Finset.sum_eq_zero
        intro a _
        split_ifs with hga
        · rw [hf_conj a.1 hga, hfg, zero_div, zero_mul]
        · rw [mul_zero]
      · have hgS : g ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_supp g hfg⟩
        have hstep : ∑ a ∈ S.attach, (f a.1 / classCard a.1) *
            (if IsConj g a.1 then (1 : ℝ) else 0) =
            ∑ a ∈ Finset.univ.filter (fun b : G => IsConj b g), f g / classCard g := by
          rw [Finset.sum_attach S (fun a => (f a / classCard a) * if IsConj g a then 1 else 0)]
          simp_rw [mul_ite, mul_one, mul_zero]
          rw [← Finset.sum_filter]
          have hset : S.filter (fun a => IsConj g a) = Finset.univ.filter (fun b : G => IsConj b g) := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
            constructor
            · intro h; exact h.2.symm
            · intro h
              have ho : orderOf a = orderOf g := by
                obtain ⟨u, hu⟩ := isConj_iff.mp h
                rw [← hu]
                exact (MulAut.conj u).orderOf_eq a |>.symm
              exact ⟨ho ▸ hf_supp g hfg, h.symm⟩
          rw [hset]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hga : IsConj g a := (Finset.mem_filter.mp ha).2.symm
          rw [hf_conj a hga]
          congr 1
          dsimp [classCard]
          congr 2
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.trans hga.symm, fun h => h.trans hga⟩
        rw [hstep, Finset.sum_const, nsmul_eq_mul]
        change f g = classCard g * (f g / classCard g)
        rw [mul_div_cancel₀ _ (hcc_pos g).ne']
    have hlin : ∑ H : Subgroup G, coeff H * subClassAvg H g =
        (subClassAvg H₀ φ)⁻¹ * subClassAvg H₀ g - f g := by
      simp_rw [coeff, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [hfg_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hca a.1 a.2 g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun H _ => ?_
      ring
    rw [hlin]
    dsimp [f]
    ring

/-! ## Section 2 · Stage 1: Quantitative Shifted-Lattice & Ideal Counting mod `M` -/

section LatticeCounting

private def unitCube {d : ℕ} (z : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun j => Set.Ico (z j) (z j + 1)

private lemma mem_unitCube {d : ℕ} {z x : Fin d → ℝ} :
    x ∈ unitCube z ↔ ∀ j, z j ≤ x j ∧ x j < z j + 1 := by
  simp [unitCube]

private lemma self_mem_unitCube {d : ℕ} (z : Fin d → ℝ) : z ∈ unitCube z :=
  mem_unitCube.mpr fun j => ⟨le_rfl, by linarith⟩

private lemma measurableSet_unitCube {d : ℕ} (z : Fin d → ℝ) :
    MeasurableSet (unitCube z) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private lemma volume_unitCube {d : ℕ} (z : Fin d → ℝ) :
    volume (unitCube z) = 1 := by
  rw [unitCube, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico]

private lemma isPreconnected_unitCube {d : ℕ} (z : Fin d → ℝ) :
    IsPreconnected (unitCube z) :=
  (convex_pi fun _ _ => convex_Ico _ _).isPreconnected

private lemma unitCube_meets_frontier {d : ℕ} {z x y : Fin d → ℝ} {S : Set (Fin d → ℝ)}
    (hx : x ∈ unitCube z) (hxS : x ∈ S) (hy : y ∈ unitCube z) (hyS : y ∉ S) :
    (unitCube z ∩ frontier S).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hsub : unitCube z ⊆ interior S ∪ (closure S)ᶜ := by
    intro w hw
    by_cases hwc : w ∈ closure S
    · left
      by_contra hwi
      have hwf : w ∈ frontier S := ⟨hwc, hwi⟩
      exact Set.eq_empty_iff_forall_notMem.mp h w ⟨hw, hwf⟩
    · exact Or.inr hwc
  have hxi : x ∈ interior S := by
    by_contra hni
    have hxf : x ∈ frontier S := ⟨subset_closure hxS, hni⟩
    exact Set.eq_empty_iff_forall_notMem.mp h x ⟨hx, hxf⟩
  have hyc : y ∈ (closure S)ᶜ := by
    intro hycl
    have hyi : y ∉ interior S := fun hi => hyS (interior_subset hi)
    exact Set.eq_empty_iff_forall_notMem.mp h y ⟨hy, ⟨hycl, hyi⟩⟩
  have hnon := (isPreconnected_unitCube z) (interior S) (closure S)ᶜ isOpen_interior
    isClosed_closure.isOpen_compl hsub ⟨x, hx, hxi⟩ ⟨y, hy, hyc⟩
  obtain ⟨w, _, hwi, hwc⟩ := hnon
  exact hwc (interior_subset_closure hwi)

private def intShift {d : ℕ} (v : Fin d → ℝ) (k : Fin d → ℤ) : Fin d → ℝ :=
  fun j => v j + (k j : ℝ)

private lemma unitCube_intShift_disjoint {d : ℕ} (v : Fin d → ℝ) {k₁ k₂ : Fin d → ℤ}
    (hne : k₁ ≠ k₂) : Disjoint (unitCube (intShift v k₁)) (unitCube (intShift v k₂)) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext j
  have h1 := mem_unitCube.mp hx₁ j
  have h2 := mem_unitCube.mp hx₂ j
  dsimp [intShift] at h1 h2
  have hlt1 : (k₁ j : ℝ) < (k₂ j : ℝ) + 1 := by linarith
  have hlt2 : (k₂ j : ℝ) < (k₁ j : ℝ) + 1 := by linarith
  have hi1 : k₁ j < k₂ j + 1 := by exact_mod_cast hlt1
  have hi2 : k₂ j < k₁ j + 1 := by exact_mod_cast hlt2
  omega

private lemma mem_unitCube_intShift_floor {d : ℕ} (v x : Fin d → ℝ) :
    x ∈ unitCube (intShift v (fun j => ⌊x j - v j⌋)) := by
  rw [mem_unitCube]
  intro j
  dsimp [intShift]
  constructor
  · linarith [Int.floor_le (x j - v j)]
  · linarith [Int.lt_floor_add_one (x j - v j)]

private def intBox {d : ℕ} (v p : Fin d → ℝ) (R : ℝ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j => Finset.Icc ⌊p j - R - v j⌋ ⌈p j + R - v j⌉

private lemma card_intBox_le {d : ℕ} (v p : Fin d → ℝ) (R : ℝ) :
    (intBox v p R).card ≤ (⌈2 * R⌉₊ + 3) ^ d := by
  unfold intBox
  rw [Fintype.card_piFinset]
  calc ∏ j : Fin d, (Finset.Icc ⌊p j - R - v j⌋ ⌈p j + R - v j⌉).card
      ≤ ∏ _j : Fin d, (⌈2 * R⌉₊ + 3) := by
        refine Finset.prod_le_prod fun j _ => ?_
        rw [Int.card_Icc]
        have h1 : (⌈p j + R - v j⌉ : ℝ) < p j + R - v j + 1 := Int.ceil_lt_add_one _
        have h2 : p j - R - v j - 1 < (⌊p j - R - v j⌋ : ℝ) := Int.sub_one_lt_floor _
        have h3 : (⌈p j + R - v j⌉ : ℝ) - (⌊p j - R - v j⌋ : ℝ) < 2 * R + 2 := by linarith
        have h4 : 2 * R ≤ (⌈2 * R⌉₊ : ℝ) := Nat.le_ceil (2 * R)
        have h5 : (⌈p j + R - v j⌉ + 1 - ⌊p j - R - v j⌋ : ℤ) ≤ ((⌈2 * R⌉₊ + 3 : ℕ) : ℤ) := by
          have : ((⌈p j + R - v j⌉ + 1 - ⌊p j - R - v j⌋ : ℤ) : ℝ) < ((⌈2 * R⌉₊ + 3 : ℕ) : ℝ) := by
            push_cast
            linarith
          exact_mod_cast this.le
        omega
    _ = (⌈2 * R⌉₊ + 3) ^ d := by simp

private lemma mem_intBox_of_norm_sub_le {d : ℕ} {v p : Fin d → ℝ} {k : Fin d → ℤ} {R : ℝ}
    (h : ∀ j, |intShift v k j - p j| ≤ R) : k ∈ intBox v p R := by
  unfold intBox
  rw [Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_Icc]
  have hj := abs_le.mp (h j)
  dsimp [intShift] at hj
  constructor
  · exact Int.floor_le_iff.mpr (by linarith)
  · exact Int.le_ceil_iff.mpr (by linarith)

/-- Quantitative shifted `ℤ^{m+1}`-lattice point counting inside `t • Ω` when `frontier Ω` is
covered by finitely many Lipschitz images of `[0, 1]^m`. The error constant `C` is uniform
in the shift `v` and all `t ≥ 1`. -/
theorem card_shifted_lattice_sub_vol_le {m : ℕ} {Ω : Set (Fin (m + 1) → ℝ)}
    (hΩb : Bornology.IsBounded Ω)
    {ι : Type*} [Fintype ι] {L : NNReal} (γ : ι → (Fin m → ℝ) → (Fin (m + 1) → ℝ))
    (hγ : ∀ i, LipschitzOnWith L (γ i) (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1))
    (hcov : frontier Ω ⊆ ⋃ i : ι, γ i '' (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Fin (m + 1) → ℝ) (t : ℝ), 1 ≤ t →
      |(Nat.card {k : Fin (m + 1) → ℤ // intShift v k ∈ t • Ω} : ℝ) -
        volume.real Ω * t ^ (m + 1)| ≤ C * t ^ m := by
  let R : ℝ := (L : ℝ) + 1
  let C : ℝ := (Fintype.card ι : ℝ) * (2 : ℝ) ^ m * ((⌈2 * R⌉₊ + 3 : ℕ) : ℝ) ^ (m + 1)
  refine ⟨C, by positivity, fun v t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  let S : Set (Fin (m + 1) → ℝ) := t • Ω
  let N : ℕ := ⌈t⌉₊
  have hN_pos : 0 < N := Nat.ceil_pos.mpr ht0
  have ht_le_N : t ≤ (N : ℝ) := Nat.le_ceil t
  have hN_le : (N : ℝ) ≤ 2 * t := by
    have h1 : (N : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0.le
    linarith
  let gridPt (q : ι × (Fin m → Fin N)) : Fin (m + 1) → ℝ :=
    t • γ q.1 (fun r => (q.2 r : ℝ) / (N : ℝ))
  let Bfin : Finset (Fin (m + 1) → ℤ) :=
    Finset.univ.biUnion fun q : ι × (Fin m → Fin N) => intBox v (gridPt q) R
  -- Every lattice cube meeting `frontier S` lies in `Bfin`
  have hB_sub : ∀ k : Fin (m + 1) → ℤ, (unitCube (intShift v k) ∩ frontier S).Nonempty →
      k ∈ Bfin := by
    rintro k ⟨x, hxk, hxf⟩
    have hfr : frontier S = t • frontier Ω := by
      have hhomeo : Homeomorph.smulOfNeZero t ht0.ne' '' frontier Ω = frontier (t • Ω) := by
        simpa [Set.image_smul] using (Homeomorph.smulOfNeZero t ht0.ne').image_frontier Ω
      exact hhomeo.symm
    rw [hfr] at hxf
    obtain ⟨y, hyf, rfl⟩ := Set.mem_smul_set.mp hxf
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hyf)
    obtain ⟨u, hu, rfl⟩ := hi
    let a : Fin m → Fin N := fun r =>
      ⟨min (N - 1) ⌊u r * (N : ℝ)⌋₊, by omega⟩
    have ha_mem : (fun r => (a r : ℝ) / (N : ℝ)) ∈ Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := by
      rw [Set.mem_univ_pi]
      intro r
      constructor
      · positivity
      · rw [div_le_one (by positivity)]
        exact_mod_cast (a r).isLt.le
    have hdist_u : dist u (fun r => (a r : ℝ) / (N : ℝ)) ≤ 1 / (N : ℝ) := by
      rw [dist_pi_le_iff (by positivity)]
      intro r
      have hur : 0 ≤ u r ∧ u r ≤ 1 := Set.mem_univ_pi.mp hu r
      rw [Real.dist_eq, abs_le]
      by_cases hlt : ⌊u r * (N : ℝ)⌋₊ ≤ N - 1
      · have har : (a r : ℕ) = ⌊u r * (N : ℝ)⌋₊ := Nat.min_eq_right hlt
        rw [har]
        have hfl1 : (⌊u r * (N : ℝ)⌋₊ : ℝ) ≤ u r * (N : ℝ) :=
          Nat.floor_le (mul_nonneg hur.1 (by positivity))
        have hfl2 : u r * (N : ℝ) < (⌊u r * (N : ℝ)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
        constructor
        · rw [le_sub_iff_add_le, ← neg_div, ← add_div, div_le_iff₀ hN']
          nlinarith
        · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN']
          linarith
      · have har : (a r : ℕ) = N - 1 := Nat.min_eq_left (by omega)
        rw [har]
        have hge : (N : ℝ) ≤ u r * (N : ℝ) + 1 := by
          have : N ≤ ⌊u r * (N : ℝ)⌋₊ := by omega
          have h1 : (N : ℝ) ≤ (⌊u r * (N : ℝ)⌋₊ : ℝ) := by exact_mod_cast this
          have h2 : (⌊u r * (N : ℝ)⌋₊ : ℝ) ≤ u r * (N : ℝ) :=
            Nat.floor_le (mul_nonneg hur.1 (by positivity))
          linarith
        have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
        have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) hN_pos
        rw [hsub]
        constructor
        · rw [le_sub_iff_add_le, ← neg_div, ← add_div, div_le_iff₀ hN']
          nlinarith
        · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN']
          nlinarith
    have hlip : dist (γ i u) (γ i (fun r => (a r : ℝ) / (N : ℝ))) ≤ (L : ℝ) / t := by
      have h1 := (hγ i).dist_le_mul u hu _ ha_mem
      calc dist (γ i u) (γ i (fun r => (a r : ℝ) / (N : ℝ)))
          ≤ (L : ℝ) * dist u (fun r => (a r : ℝ) / (N : ℝ)) := h1
        _ ≤ (L : ℝ) * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hdist_u L.coe_nonneg
        _ ≤ (L : ℝ) * (1 / t) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le ht0 ht_le_N) L.coe_nonneg
        _ = (L : ℝ) / t := by ring
    refine Finset.mem_biUnion.mpr ⟨(i, a), Finset.mem_univ _, ?_⟩
    refine mem_intBox_of_norm_sub_le fun j => ?_
    have hxj := mem_unitCube.mp hxk j
    dsimp [Pi.smul_apply, smul_eq_mul] at hxj
    have hdj : |γ i u j - γ i (fun r => (a r : ℝ) / (N : ℝ)) j| ≤ (L : ℝ) / t := by
      have h := dist_le_pi_dist (γ i u) (γ i (fun r => (a r : ℝ) / (N : ℝ))) j
      rw [Real.dist_eq] at h
      exact h.trans hlip
    have hts : |t * γ i u j - t * γ i (fun r => (a r : ℝ) / (N : ℝ)) j| ≤ (L : ℝ) := by
      rw [← mul_sub, abs_mul, abs_of_pos ht0]
      exact (mul_le_mul_of_nonneg_left hdj ht0.le).trans (by rw [mul_div_cancel₀ _ ht0.ne'])
    have hjk : |intShift v k j - t * γ i u j| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have htri := abs_sub_le (intShift v k j) (t * γ i u j) (gridPt (i, a) j)
    dsimp [gridPt, Pi.smul_apply, smul_eq_mul] at htri ⊢
    linarith
  -- Cardinality bound on `Bfin`
  have hB_card : (Bfin.card : ℝ) ≤ C * t ^ m := by
    have h1 : Bfin.card ≤ ∑ q : ι × (Fin m → Fin N), (intBox v (gridPt q) R).card :=
      Finset.card_biUnion_le
    have h2 : ∑ q : ι × (Fin m → Fin N), (intBox v (gridPt q) R).card ≤
        Fintype.card (ι × (Fin m → Fin N)) * (⌈2 * R⌉₊ + 3) ^ (m + 1) := by
      calc ∑ q : ι × (Fin m → Fin N), (intBox v (gridPt q) R).card
          ≤ ∑ _q : ι × (Fin m → Fin N), (⌈2 * R⌉₊ + 3) ^ (m + 1) :=
            Finset.sum_le_sum fun q _ => card_intBox_le v (gridPt q) R
        _ = _ := by simp
    have h3 : (Bfin.card : ℝ) ≤
        (Fintype.card ι : ℝ) * (N : ℝ) ^ m * ((⌈2 * R⌉₊ + 3 : ℕ) : ℝ) ^ (m + 1) := by
      have hc : Bfin.card ≤ Fintype.card ι * N ^ m * (⌈2 * R⌉₊ + 3) ^ (m + 1) := by
        refine (h1.trans h2).trans_eq ?_
        simp [Fintype.card_prod, Fintype.card_fin]
      exact_mod_cast hc
    calc (Bfin.card : ℝ)
        ≤ (Fintype.card ι : ℝ) * (N : ℝ) ^ m * ((⌈2 * R⌉₊ + 3 : ℕ) : ℝ) ^ (m + 1) := h3
      _ ≤ (Fintype.card ι : ℝ) * (2 * t) ^ m * ((⌈2 * R⌉₊ + 3 : ℕ) : ℝ) ^ (m + 1) := by
        gcongr
      _ = C * t ^ m := by
        dsimp [C]
        rw [mul_pow]
        ring
  -- Finiteness of `K_in := {k | intShift v k ∈ S}`
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hΩb
  have hM₀' : 0 ≤ max M₀ 0 := le_max_right _ _
  have hKin_fin : {k : Fin (m + 1) → ℤ | intShift v k ∈ S}.Finite := by
    refine (intBox v 0 (t * max M₀ 0)).finite_toSet.subset fun k hk => ?_
    obtain ⟨y, hy, he⟩ := Set.mem_smul_set.mp hk
    refine mem_intBox_of_norm_sub_le fun j => ?_
    rw [Pi.zero_apply, sub_zero, ← he, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht0]
    have hyj : |y j| ≤ M₀ := (norm_le_pi_norm y j).trans (hM₀ y hy)
    exact mul_le_mul_of_nonneg_left (hyj.trans (le_max_left _ _)) ht0.le
  let Kin : Finset (Fin (m + 1) → ℤ) := hKin_fin.toFinset
  have hKin_card : Nat.card {k : Fin (m + 1) → ℤ // intShift v k ∈ S} = Kin.card := by
    change Nat.card ({k : Fin (m + 1) → ℤ | intShift v k ∈ S} : Set (Fin (m + 1) → ℤ)) = Kin.card
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hKin_fin]
  -- Volume of `S = t • Ω`
  have hvol_Ω_lt : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  have hvol_S : volume S = ENNReal.ofReal (volume.real Ω * t ^ (m + 1)) := by
    dsimp [S]
    rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos ht0 _),
      ENNReal.ofReal_mul (MeasureTheory.measureReal_nonneg),
      MeasureTheory.measureReal_def, ENNReal.ofReal_toReal hvol_Ω_lt, mul_comm]
  -- Measure inclusions: `⋃_{k ∈ Kin \ Bfin} cube k ⊆ S ⊆ ⋃_{k ∈ Kin ∪ Bfin} cube k`
  have hsub_lo : (⋃ k ∈ Kin \ Bfin, unitCube (intShift v k)) ⊆ S := by
    rintro x hx
    simp only [Set.mem_iUnion, Finset.mem_sdiff] at hx
    obtain ⟨k, ⟨hkIn, hkB⟩, hxk⟩ := hx
    by_contra hxS
    have hkS : intShift v k ∈ S := hKin_fin.mem_toFinset.mp hkIn
    exact hkB (hB_sub k (unitCube_meets_frontier (self_mem_unitCube _) hkS hxk hxS))
  have hsub_hi : S ⊆ ⋃ k ∈ Kin ∪ Bfin, unitCube (intShift v k) := by
    intro x hxS
    let k : Fin (m + 1) → ℤ := fun j => ⌊x j - v j⌋
    have hxk : x ∈ unitCube (intShift v k) := mem_unitCube_intShift_floor v x
    refine Set.mem_iUnion₂.mpr ⟨k, ?_, hxk⟩
    by_cases hkS : intShift v k ∈ S
    · exact Finset.mem_union_left _ (hKin_fin.mem_toFinset.mpr hkS)
    · exact Finset.mem_union_right _
        (hB_sub k (unitCube_meets_frontier hxk hxS (self_mem_unitCube _) hkS))
  have hvol_union : ∀ A : Finset (Fin (m + 1) → ℤ),
      volume (⋃ k ∈ A, unitCube (intShift v k)) = (A.card : ENNReal) := by
    intro A
    rw [measure_biUnion_finset]
    · simp [volume_unitCube]
    · intro k₁ _ k₂ _ hne
      exact unitCube_intShift_disjoint v hne
    · intro k _
      exact measurableSet_unitCube _
  have hlo_enn : ((Kin \ Bfin).card : ENNReal) ≤ ENNReal.ofReal (volume.real Ω * t ^ (m + 1)) := by
    rw [← hvol_union, ← hvol_S]
    exact measure_mono hsub_lo
  have hhi_enn : ENNReal.ofReal (volume.real Ω * t ^ (m + 1)) ≤ ((Kin ∪ Bfin).card : ENNReal) := by
    rw [← hvol_S, ← hvol_union]
    exact measure_mono hsub_hi
  have hlo_real : ((Kin \ Bfin).card : ℝ) ≤ volume.real Ω * t ^ (m + 1) := by
    have h := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hlo_enn
    rwa [ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (mul_nonneg MeasureTheory.measureReal_nonneg (by positivity))] at h
  have hhi_real : volume.real Ω * t ^ (m + 1) ≤ ((Kin ∪ Bfin).card : ℝ) := by
    have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hhi_enn
    rwa [ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (mul_nonneg MeasureTheory.measureReal_nonneg (by positivity))] at h
  have hcard_lo : (Kin.card : ℝ) - (Bfin.card : ℝ) ≤ ((Kin \ Bfin).card : ℝ) := by
    have h1 : Kin.card ≤ (Kin \ Bfin).card + Bfin.card := by
      have : Kin ⊆ (Kin \ Bfin) ∪ Bfin := fun x hx => by
        by_cases hxB : x ∈ Bfin
        · exact Finset.mem_union_right _ hxB
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxB⟩)
      exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    have h2 : (Kin.card : ℝ) ≤ ((Kin \ Bfin).card : ℝ) + (Bfin.card : ℝ) := by exact_mod_cast h1
    linarith
  have hcard_hi : ((Kin ∪ Bfin).card : ℝ) ≤ (Kin.card : ℝ) + (Bfin.card : ℝ) := by
    exact_mod_cast Finset.card_union_le Kin Bfin
  rw [hKin_card, abs_le]
  constructor <;> linarith

end LatticeCounting

section OrthantParam

open NumberField.InfinitePlace NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone NumberField.Units
open scoped nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

private def orthantSign (b : Bool) : ℝ := if b then 1 else -1

private lemma orthantSign_mul_self (b : Bool) : orthantSign b * orthantSign b = 1 := by
  cases b <;> norm_num [orthantSign]

private lemma abs_orthantSign (b : Bool) : |orthantSign b| = 1 := by
  cases b <;> norm_num [orthantSign]

private abbrev OrthantType : Type _ := {w : InfinitePlace K // IsReal w} → Bool

private def normLeOneOrthant (ε : OrthantType K) : Set (mixedSpace K) :=
  normLeOne K ∩ {x : mixedSpace K | ∀ w : {w : InfinitePlace K // IsReal w},
    0 < orthantSign (ε w) * x.1 w}

private lemma measurableSet_normLeOneOrthant (ε : OrthantType K) :
    MeasurableSet (normLeOneOrthant K ε) := by
  refine (measurableSet_normLeOne K).inter ?_
  have h : {x : mixedSpace K | ∀ w : {w : InfinitePlace K // IsReal w},
      0 < orthantSign (ε w) * x.1 w} =
      ⋂ w : {w : InfinitePlace K // IsReal w},
        {x : mixedSpace K | 0 < orthantSign (ε w) * x.1 w} := by
    ext x; simp
  rw [h]
  refine MeasurableSet.iInter fun w => ?_
  exact (isOpen_lt continuous_const (continuous_const.mul ((continuous_apply w).comp continuous_fst))).measurableSet

private lemma normLeOneOrthant_disjoint {ε₁ ε₂ : OrthantType K} (hne : ε₁ ≠ ε₂) :
    Disjoint (normLeOneOrthant K ε₁) (normLeOneOrthant K ε₂) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  apply hne
  funext w
  have hw1 := h1.2 w
  have hw2 := h2.2 w
  cases hε1 : ε₁ w <;> cases hε2 : ε₂ w <;> simp_all [orthantSign] <;> linarith

private lemma iUnion_normLeOneOrthant :
    (⋃ ε : OrthantType K, normLeOneOrthant K ε) = normLeOne K := by
  ext x
  simp only [Set.mem_iUnion, normLeOneOrthant, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hx, _⟩; exact hx
  · intro hx
    refine ⟨fun w => decide (0 < x.1 w), hx, fun w => ?_⟩
    have hpos : 0 < normAtPlace w.1 x := fundamentalCone.normAtPlace_pos_of_mem hx.1 w.1
    rw [normAtPlace_apply_of_isReal w.2] at hpos
    have hne : x.1 w ≠ 0 := norm_pos_iff.mp hpos
    by_cases h : 0 < x.1 w
    · simp [h, orthantSign]
    · have hlt : x.1 w < 0 := lt_of_le_of_ne (not_lt.mp h) hne
      simp [h, orthantSign, hlt]

private abbrev ParamIdx : Type _ :=
  Unit ⊕ {w : InfinitePlace K // w ≠ dirichletUnitTheorem.w₀ (K := K)} ⊕
    {w : InfinitePlace K // IsComplex w}

private lemma card_paramIdx : Fintype.card (ParamIdx K) = Module.finrank ℚ K := by
  have h1 : Fintype.card {w : InfinitePlace K // w ≠ dirichletUnitTheorem.w₀ (K := K)} + 1 =
      Fintype.card (InfinitePlace K) := by
    have hc := Fintype.card_subtype_compl (fun w : InfinitePlace K => w = dirichletUnitTheorem.w₀ (K := K))
    have hs : Fintype.card {w : InfinitePlace K // w = dirichletUnitTheorem.w₀ (K := K)} = 1 :=
      Fintype.card_ofSubsingleton _
    have hpos : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
    change Fintype.card {w : InfinitePlace K // ¬ w = dirichletUnitTheorem.w₀ (K := K)} + 1 = _
    omega
  have h2 : Fintype.card (InfinitePlace K) = nrRealPlaces K + nrComplexPlaces K := by
    have hcompl := Fintype.card_subtype_compl (IsReal (K := K))
    have hcx : Fintype.card {w : InfinitePlace K // ¬ IsReal w} = nrComplexPlaces K := by
      unfold nrComplexPlaces
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun w => ?_)
      exact not_isReal_iff_isComplex
    have hle : nrRealPlaces K ≤ Fintype.card (InfinitePlace K) := Fintype.card_subtype_le _
    unfold nrRealPlaces at hle ⊢
    omega
  have h3 : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
    card_add_two_mul_card_eq_rank K
  simp only [ParamIdx, Fintype.card_sum, Fintype.card_unit]
  change 1 + (Fintype.card {w : InfinitePlace K // w ≠ dirichletUnitTheorem.w₀ (K := K)} +
      nrComplexPlaces K) = Module.finrank ℚ K
  omega

private def paramMap (ε : OrthantType K) (p : ParamIdx K → ℝ) : mixedSpace K :=
  let s : ℝ := p (Sum.inl ())
  let u : realSpace K := fun w =>
    if hw : w = dirichletUnitTheorem.w₀ (K := K) then 0 else p (Sum.inr (Sum.inl ⟨w, hw⟩))
  let θ : {w : InfinitePlace K // IsComplex w} → ℝ := fun w => p (Sum.inr (Sum.inr w))
  (fun w => orthantSign (ε w) * s * expMapBasis u w.1,
   fun w => ((s * expMapBasis u w.1 : ℝ) : ℂ) * Complex.exp (↑(2 * π * θ w) * Complex.I))

private lemma exp_lipschitzOn_Icc (a b : ℝ) :
    LipschitzOnWith (Real.exp b).toNNReal Real.exp (Set.Icc a b) := by
  refine Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun x _ => Real.differentiableAt_exp)
    (fun x hx => ?_) (convex_Icc a b)
  rw [Real.deriv_exp, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg (Real.exp_pos x).le,
    Real.coe_toNNReal _ (Real.exp_pos b).le]
  exact Real.exp_le_exp.mpr hx.2

private lemma cexp_two_pi_I_lipschitz :
    LipschitzWith (2 * π).toNNReal (fun t : ℝ => Complex.exp (↑(2 * π * t) * Complex.I)) := by
  refine lipschitzWith_of_nnnorm_deriv_le (fun t => by fun_prop) (fun t => ?_)
  have hd : HasDerivAt (fun x : ℝ => Complex.exp (↑(2 * π * x) * Complex.I))
      (Complex.exp (↑(2 * π * t) * Complex.I) * (↑(2 * π) * Complex.I)) t := by
    have h1 : HasDerivAt (fun x : ℝ => (↑(2 * π * x) : ℂ) * Complex.I) (↑(2 * π) * Complex.I) t := by
      have h0 : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 * π)
      exact (h0.ofReal_comp).mul_const Complex.I
    simpa using h1.cexp
  rw [hd.deriv, ← NNReal.coe_le_coe, coe_nnnorm, norm_mul, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.coe_toNNReal _ (by positivity)]

private lemma lipOn_mul {α R : Type*} [PseudoMetricSpace α] [NormedCommRing R]
    {f g : α → R} {s : Set α} {Lf Lg : NNReal} {Cf Cg : ℝ}
    (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hf : LipschitzOnWith Lf f s) (hg : LipschitzOnWith Lg g s)
    (hbf : ∀ x ∈ s, ‖f x‖ ≤ Cf) (hbg : ∀ x ∈ s, ‖g x‖ ≤ Cg) :
    LipschitzOnWith (Cf.toNNReal * Lg + Cg.toNNReal * Lf) (fun x => f x * g x) s := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [dist_eq_norm, show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by ring]
  have h1 : ‖f x * (g x - g y)‖ ≤ Cf * (Lg * dist x y) := by
    calc ‖f x * (g x - g y)‖ ≤ ‖f x‖ * ‖g x - g y‖ := norm_mul_le _ _
      _ ≤ Cf * (Lg * dist x y) := by
        rw [← dist_eq_norm]
        exact mul_le_mul (hbf x hx) (hg.dist_le_mul x hx y hy) dist_nonneg hCf
  have h2 : ‖(f x - f y) * g y‖ ≤ (Lf * dist x y) * Cg := by
    calc ‖(f x - f y) * g y‖ ≤ ‖f x - f y‖ * ‖g y‖ := norm_mul_le _ _
      _ ≤ (Lf * dist x y) * Cg := by
        rw [← dist_eq_norm]
        exact mul_le_mul (hf.dist_le_mul x hx y hy) (hbg y hy) (norm_nonneg _)
          (mul_nonneg Lf.coe_nonneg dist_nonneg)
  calc ‖f x * (g x - g y) + (f x - f y) * g y‖
      ≤ ‖f x * (g x - g y)‖ + ‖(f x - f y) * g y‖ := norm_add_le _ _
    _ ≤ Cf * (Lg * dist x y) + (Lf * dist x y) * Cg := add_le_add h1 h2
    _ = ((Cf.toNNReal * Lg + Cg.toNNReal * Lf : NNReal) : ℝ) * dist x y := by
      push_cast
      rw [Real.coe_toNNReal Cf hCf, Real.coe_toNNReal Cg hCg]
      ring

private lemma paramMap_lipschitzOn (ε : OrthantType K) :
    ∃ L : NNReal, LipschitzOnWith L (paramMap K ε) (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) := by
  let Q : Set (ParamIdx K → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hQ_comp : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  let uLin : (ParamIdx K → ℝ) →L[ℝ] realSpace K :=
    (completeBasis K).equivFunL.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun w =>
        if hw : w = dirichletUnitTheorem.w₀ (K := K) then 0
        else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ParamIdx K => ℝ)
          (Sum.inr (Sum.inl ⟨w, hw⟩)))
  have huLin_eq : ∀ p w, (completeBasis K).equivFun.symm
      (fun w' => if hw : w' = dirichletUnitTheorem.w₀ (K := K) then 0 else p (Sum.inr (Sum.inl ⟨w', hw⟩))) w =
      uLin p w := by
    intro p w
    simp only [uLin, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_apply]
    have harg : (fun w' => if hw : w' = dirichletUnitTheorem.w₀ (K := K) then 0
        else p (Sum.inr (Sum.inl ⟨w', hw⟩))) =
        (ContinuousLinearMap.pi fun w' =>
          if hw : w' = dirichletUnitTheorem.w₀ (K := K) then 0
          else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ParamIdx K => ℝ)
            (Sum.inr (Sum.inl ⟨w', hw⟩))) p := by
      funext w'
      by_cases hw : w' = dirichletUnitTheorem.w₀ (K := K) <;> simp [hw]
    rw [← harg]
    rfl
  have hcomp_lip : ∀ w : InfinitePlace K,
      ∃ L : NNReal, LipschitzOnWith L
        (fun p : ParamIdx K → ℝ => expMapBasis
          (fun w' => if hw : w' = dirichletUnitTheorem.w₀ (K := K) then 0
            else p (Sum.inr (Sum.inl ⟨w', hw⟩))) w) Q := by
    intro w
    let hL : (ParamIdx K → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (w.mult : ℝ)⁻¹).comp
        ((ContinuousLinearMap.proj w).comp uLin)
    have hLg : LipschitzWith ‖hL‖₊ hL := hL.lipschitzWith
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (hQ_comp.image hL.continuous).isBounded
    have hmap : Set.MapsTo hL Q (Set.Icc (-|B|) |B|) := by
      intro p hp
      have h1 : |hL p| ≤ B := hB (hL p) ⟨p, hp, rfl⟩
      exact abs_le.mp (h1.trans (le_abs_self B))
    have hlip := (exp_lipschitzOn_Icc (-|B|) |B|).comp (hLg.lipschitzOnWith (s := Q)) hmap
    refine ⟨(Real.exp |B|).toNNReal * ‖hL‖₊, fun p hp q hq => ?_⟩
    have heq : ∀ r : ParamIdx K → ℝ, expMapBasis
        (fun w' => if hw : w' = dirichletUnitTheorem.w₀ (K := K) then 0
          else r (Sum.inr (Sum.inl ⟨w', hw⟩))) w = Real.exp (hL r) := fun r => by
      simp only [expMapBasis_apply, expMap_apply, huLin_eq, hL, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
    dsimp only
    rw [heq p, heq q]
    exact hlip hp hq
  have hs_lip : LipschitzOnWith 1 (fun p : ParamIdx K → ℝ => p (Sum.inl ())) Q :=
    (LipschitzWith.eval (Sum.inl ())).lipschitzOnWith
  have hs_bdd : ∀ p ∈ Q, ‖p (Sum.inl ())‖ ≤ 1 := fun p hp => by
    have h := Set.mem_univ_pi.mp hp (Sum.inl ())
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hreal_lip : ∀ w : {w : InfinitePlace K // IsReal w},
      ∃ L : NNReal, LipschitzOnWith L (fun p => (paramMap K ε p).1 w) Q := by
    intro w
    obtain ⟨Le, hLe⟩ := hcomp_lip w.1
    have hcont_e : ContinuousOn (fun p : ParamIdx K → ℝ => expMapBasis
        (fun w' => if hw : w' = dirichletUnitTheorem.w₀ (K := K) then 0
          else p (Sum.inr (Sum.inl ⟨w', hw⟩))) w.1) Q := hLe.continuousOn
    obtain ⟨Me, hMe⟩ := isBounded_iff_forall_norm_le.mp (hQ_comp.image_of_continuousOn hcont_e).isBounded
    have hmul := lipOn_mul zero_le_one (le_max_right Me 0) hs_lip hLe hs_bdd (fun p hp =>
      (hMe _ ⟨p, hp, rfl⟩).trans (le_max_left _ _))
    refine ⟨Real.toNNReal 1 * Le + (max Me 0).toNNReal * 1, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro p hp q hq
    dsimp [paramMap]
    rw [Real.dist_eq, mul_assoc, mul_assoc, ← mul_sub, abs_mul, abs_orthantSign, one_mul,
      ← Real.dist_eq]
    exact hmul.dist_le_mul p hp q hq
  have hcmplx_lip : ∀ w : {w : InfinitePlace K // IsComplex w},
      ∃ L : NNReal, LipschitzOnWith L (fun p => (paramMap K ε p).2 w) Q := by
    intro w
    obtain ⟨Le, hLe⟩ := hcomp_lip w.1
    have hcont_e : ContinuousOn (fun p : ParamIdx K → ℝ => expMapBasis
        (fun w' => if hw : w' = dirichletUnitTheorem.w₀ (K := K) then 0
          else p (Sum.inr (Sum.inl ⟨w', hw⟩))) w.1) Q := hLe.continuousOn
    obtain ⟨Me, hMe⟩ := isBounded_iff_forall_norm_le.mp (hQ_comp.image_of_continuousOn hcont_e).isBounded
    have hmul_r := lipOn_mul zero_le_one (le_max_right Me 0) hs_lip hLe hs_bdd (fun p hp =>
      (hMe _ ⟨p, hp, rfl⟩).trans (le_max_left _ _))
    have hmul_c := (Complex.isometry_ofReal.lipschitzWith.lipschitzOnWith (s := Set.univ)).comp
      hmul_r (Set.mapsTo_univ _ _)
    have hθ_lip : LipschitzOnWith ((2 * π).toNNReal * 1)
        (fun p : ParamIdx K → ℝ => Complex.exp (↑(2 * π * p (Sum.inr (Sum.inr w))) * Complex.I)) Q := by
      have h1 := cexp_two_pi_I_lipschitz.comp
        (LipschitzWith.eval (α := fun _ : ParamIdx K => ℝ) (Sum.inr (Sum.inr w)))
      exact h1.lipschitzOnWith (s := Q)
    have hmul_bdd : ∀ p ∈ Q, ‖((p (Sum.inl ()) * expMapBasis
        (fun w' => if hw : w' = dirichletUnitTheorem.w₀ (K := K) then 0
          else p (Sum.inr (Sum.inl ⟨w', hw⟩))) w.1 : ℝ) : ℂ)‖ ≤ max Me 0 := by
      intro p hp
      rw [Complex.norm_real, norm_mul]
      have h1 := hs_bdd p hp
      have h2 : ‖expMapBasis (fun w' => if hw : w' = dirichletUnitTheorem.w₀ (K := K) then 0
          else p (Sum.inr (Sum.inl ⟨w', hw⟩))) w.1‖ ≤ max Me 0 :=
        (hMe _ ⟨p, hp, rfl⟩).trans (le_max_left _ _)
      nlinarith [norm_nonneg (expMapBasis (fun w' => if hw : w' = dirichletUnitTheorem.w₀ (K := K) then 0
          else p (Sum.inr (Sum.inl ⟨w', hw⟩))) w.1)]
    have hθ_bdd : ∀ p ∈ Q, ‖Complex.exp (↑(2 * π * p (Sum.inr (Sum.inr w))) * Complex.I)‖ ≤ 1 := by
      intro p _
      rw [Complex.norm_exp_ofReal_mul_I]
    exact ⟨_, lipOn_mul (le_max_right Me 0) zero_le_one hmul_c hθ_lip hmul_bdd hθ_bdd⟩
  choose Lr hLr using hreal_lip
  choose Lc hLc using hcmplx_lip
  let L : NNReal := max (Finset.univ.sup Lr) (Finset.univ.sup Lc)
  refine ⟨L, fun p hp q hq => ?_⟩
  rw [Prod.edist_eq]
  refine max_le ?_ ?_
  · rw [edist_pi_le_iff]
    intro w
    calc edist ((paramMap K ε p).1 w) ((paramMap K ε q).1 w)
        ≤ Lr w * edist p q := hLr w hp hq
      _ ≤ L * edist p q := by
        gcongr
        exact (Finset.le_sup (Finset.mem_univ w)).trans (le_max_left _ _)
  · rw [edist_pi_le_iff]
    intro w
    calc edist ((paramMap K ε p).2 w) ((paramMap K ε q).2 w)
        ≤ Lc w * edist p q := hLc w hp hq
      _ ≤ L * edist p q := by
        gcongr
        exact (Finset.le_sup (Finset.mem_univ w)).trans (le_max_right _ _)

private lemma closure_normLeOneOrthant_subset_paramMap (ε : OrthantType K) :
    closure (normLeOneOrthant K ε) ⊆
      paramMap K ε '' (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) := by
  intro x hx
  have hx_cl : x ∈ closure (normLeOne K) :=
    closure_mono Set.inter_subset_left hx
  have hx_comp : normAtAllPlaces x ∈ compactSet K :=
    closure_normLeOne_subset K hx_cl
  obtain ⟨s, hs, ⟨_, ⟨y, hy, rfl⟩, hnorm_eq⟩⟩ := hx_comp
  have hy0 : y (dirichletUnitTheorem.w₀ (K := K)) = 0 := by
    have h := Set.mem_univ_pi.mp hy (dirichletUnitTheorem.w₀ (K := K))
    simpa using h
  have hreal_nonneg : ∀ w : {w : InfinitePlace K // IsReal w},
      0 ≤ orthantSign (ε w) * x.1 w := by
    intro w
    have hclosed : IsClosed {z : mixedSpace K | 0 ≤ orthantSign (ε w) * z.1 w} :=
      isClosed_le continuous_const (continuous_const.mul ((continuous_apply w).comp continuous_fst))
    have hsub : normLeOneOrthant K ε ⊆ {z : mixedSpace K | 0 ≤ orthantSign (ε w) * z.1 w} :=
      fun z hz => (hz.2 w).le
    exact (hclosed.closure_subset_iff.mpr hsub) hx
  let θ : {w : InfinitePlace K // IsComplex w} → ℝ := fun w =>
    if 0 ≤ Complex.arg (x.2 w) then Complex.arg (x.2 w) / (2 * π)
    else (Complex.arg (x.2 w) + 2 * π) / (2 * π)
  let p : ParamIdx K → ℝ := fun idx =>
    match idx with
    | Sum.inl () => s
    | Sum.inr (Sum.inl w) => y w.1
    | Sum.inr (Sum.inr w) => θ w
  refine ⟨p, ?_, ?_⟩
  · rw [Set.mem_univ_pi]
    rintro (_ | ⟨w | w⟩)
    · exact hs
    · have h := Set.mem_univ_pi.mp hy w.1
      simpa [w.2] using h
    · dsimp [p, θ]
      have harg_lo : -π < Complex.arg (x.2 w) := Complex.neg_pi_lt_arg _
      have harg_hi : Complex.arg (x.2 w) ≤ π := Complex.arg_le_pi _
      split_ifs with h0
      · constructor
        · positivity
        · rw [div_le_one (by positivity)]; linarith [Real.pi_pos]
      · constructor
        · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_pos]
        · rw [div_le_one (by positivity)]; linarith [Real.pi_pos]
  · have hu_eq : (fun w => if w = dirichletUnitTheorem.w₀ (K := K) then 0 else y w) = y := by
      funext w
      split_ifs with hw
      · rw [hw, hy0]
      · rfl
    apply Prod.ext
    · funext w
      dsimp [paramMap, p]
      rw [hu_eq]
      have hnw : |x.1 w| = s * expMapBasis y w.1 := by
        have h := congrFun hnorm_eq w.1
        rw [normAtAllPlaces_apply, normAtPlace_apply_of_isReal w.2, Real.norm_eq_abs] at h
        exact h.symm
      have hnn := hreal_nonneg w
      have habs : |orthantSign (ε w) * x.1 w| = |x.1 w| := by
        rw [abs_mul, abs_orthantSign, one_mul]
      have h1 : orthantSign (ε w) * x.1 w = s * expMapBasis y w.1 := by
        rw [← abs_of_nonneg hnn, habs, hnw]
      calc orthantSign (ε w) * s * expMapBasis y w.1
          = orthantSign (ε w) * (s * expMapBasis y w.1) := by ring
        _ = orthantSign (ε w) * (orthantSign (ε w) * x.1 w) := by rw [← h1]
        _ = (orthantSign (ε w) * orthantSign (ε w)) * x.1 w := by ring
        _ = x.1 w := by rw [orthantSign_mul_self, one_mul]
    · funext w
      dsimp [paramMap, p]
      rw [hu_eq]
      have hnw : ‖x.2 w‖ = s * expMapBasis y w.1 := by
        have h := congrFun hnorm_eq w.1
        rw [normAtAllPlaces_apply, normAtPlace_apply_of_isComplex w.2] at h
        exact h.symm
      rw [← hnw]
      have hexp : Complex.exp (↑(2 * π * θ w) * Complex.I) =
          Complex.exp (↑(Complex.arg (x.2 w)) * Complex.I) := by
        dsimp [θ]
        split_ifs with h0
        · rw [mul_div_cancel₀ _ (by positivity)]
        · rw [mul_div_cancel₀ _ (by positivity), Complex.ofReal_add, add_mul,
            Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
            Complex.exp_two_pi_mul_I, mul_one]
      rw [hexp, Complex.norm_mul_exp_arg_mul_I]

private lemma paramMap_mem_interior (ε : OrthantType K) {p : ParamIdx K → ℝ}
    (hs : p (Sum.inl ()) ∈ Set.Ioo (0 : ℝ) 1)
    (hu : ∀ w : {w : InfinitePlace K // w ≠ dirichletUnitTheorem.w₀ (K := K)},
      p (Sum.inr (Sum.inl w)) ∈ Set.Ioo (0 : ℝ) 1) :
    paramMap K ε p ∈ interior (normLeOneOrthant K ε) := by
  have h1 : paramMap K ε p ∈ interior (normLeOne K) := by
    apply subset_interior_normLeOne K
    rw [Set.mem_preimage]
    let y : realSpace K := fun w =>
      if hw : w = dirichletUnitTheorem.w₀ (K := K) then Real.log (p (Sum.inl ()))
      else p (Sum.inr (Sum.inl ⟨w, hw⟩))
    refine ⟨y, ?_, ?_⟩
    · rw [interior_paramSet, Set.mem_univ_pi]
      intro w
      dsimp [y]
      split_ifs with hw
      · exact Real.log_neg hs.1 hs.2
      · exact hu ⟨w, hw⟩
    · funext w
      rw [normAtAllPlaces_apply]
      have hy' : expMapBasis y w = p (Sum.inl ()) * expMapBasis
          (fun w' => if hw : w' = dirichletUnitTheorem.w₀ (K := K) then 0
            else p (Sum.inr (Sum.inl ⟨w', hw⟩))) w := by
        rw [expMapBasis_apply'' y]
        dsimp [y]
        rw [dite_eq_left rfl, Real.exp_log hs.1]
        have hfun : (fun i => if i = dirichletUnitTheorem.w₀ (K := K) then (0 : ℝ)
            else if hw : i = dirichletUnitTheorem.w₀ (K := K) then Real.log (p (Sum.inl ()))
              else p (Sum.inr (Sum.inl ⟨i, hw⟩))) =
            (fun w' => if hw : w' = dirichletUnitTheorem.w₀ (K := K) then 0
              else p (Sum.inr (Sum.inl ⟨w', hw⟩))) := by
          funext w'
          split_ifs with hw' <;> rfl
        rw [hfun]
      rw [hy']
      rcases isReal_or_isComplex w with hr | hc
      · rw [normAtPlace_apply_of_isReal hr]
        dsimp [paramMap]
        rw [mul_assoc, abs_mul, abs_orthantSign, one_mul,
          abs_of_pos (mul_pos hs.1 (expMapBasis_pos _ _))]
      · rw [normAtPlace_apply_of_isComplex hc]
        dsimp [paramMap]
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_pos hs.1 (expMapBasis_pos _ _)).le]
  have h2 : paramMap K ε p ∈ interior {x : mixedSpace K |
      ∀ w : {w : InfinitePlace K // IsReal w}, 0 < orthantSign (ε w) * x.1 w} := by
    have hopen : IsOpen {x : mixedSpace K |
        ∀ w : {w : InfinitePlace K // IsReal w}, 0 < orthantSign (ε w) * x.1 w} := by
      have heq : {x : mixedSpace K |
          ∀ w : {w : InfinitePlace K // IsReal w}, 0 < orthantSign (ε w) * x.1 w} =
          ⋂ w : {w : InfinitePlace K // IsReal w},
            {x : mixedSpace K | 0 < orthantSign (ε w) * x.1 w} := by ext; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun w =>
        isOpen_lt continuous_const (continuous_const.mul ((continuous_apply w).comp continuous_fst))
    rw [hopen.interior_eq]
    intro w
    dsimp [paramMap]
    rw [← mul_assoc, ← mul_assoc, orthantSign_mul_self, one_mul]
    exact mul_pos hs.1 (expMapBasis_pos _ _)
  rw [normLeOneOrthant, interior_inter]
  exact ⟨h1, h2⟩

private lemma frontier_normLeOneOrthant_covered (ε : OrthantType K)
    {m : ℕ} (hm : m + 1 = Module.finrank ℚ K) :
    ∃ (L : NNReal) (γ : (Fin (m + 1) × Bool) → (Fin m → ℝ) → mixedSpace K),
      (∀ i, LipschitzOnWith L (γ i) (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1)) ∧
      frontier (normLeOneOrthant K ε) ⊆
        ⋃ i : Fin (m + 1) × Bool, γ i '' (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) := by
  let eIdx : Fin (m + 1) ≃ ParamIdx K :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_paramIdx, hm])
  obtain ⟨L, hL⟩ := paramMap_lipschitzOn K ε
  let face (i : Fin (m + 1) × Bool) (u : Fin m → ℝ) : ParamIdx K → ℝ :=
    fun idx => Fin.insertNth (α := fun _ => ℝ) i.1 (if i.2 then (1 : ℝ) else 0) u (eIdx.symm idx)
  let γ (i : Fin (m + 1) × Bool) (u : Fin m → ℝ) : mixedSpace K :=
    paramMap K ε (face i u)
  refine ⟨L, γ, ?_, ?_⟩
  · intro i
    have hface_lip : LipschitzWith 1 (face i) := by
      refine LipschitzWith.of_dist_le_mul fun u v => ?_
      rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
      intro idx
      dsimp [face]
      by_cases hje : eIdx.symm idx = i.1
      · rw [hje, Fin.insertNth_apply_same, Fin.insertNth_apply_same, dist_self]
        exact dist_nonneg
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hje
        rw [← hk, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        exact dist_le_pi_dist u v k
    have hface_maps : Set.MapsTo (face i) (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1)
        (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) := by
      intro u hu
      rw [Set.mem_univ_pi] at hu ⊢
      intro idx
      dsimp [face]
      by_cases hje : eIdx.symm idx = i.1
      · rw [hje, Fin.insertNth_apply_same]
        split_ifs <;> simp
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hje
        rw [← hk, Fin.insertNth_apply_succAbove]
        exact hu k
    have hcomp := hL.comp (hface_lip.lipschitzOnWith (s := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1))
      hface_maps
    simpa only [mul_one] using (show LipschitzOnWith (L * 1) (γ i) _ from hcomp)
  · intro x hx
    obtain ⟨p, hpQ, rfl⟩ := closure_normLeOneOrthant_subset_paramMap K ε hx.1
    have hnot_int : ∃ j : Fin (m + 1), p (eIdx j) = 0 ∨ p (eIdx j) = 1 := by
      by_contra hall
      push Not at hall
      apply hx.2
      refine paramMap_mem_interior K ε ?_ ?_
      · have h0 := Set.mem_univ_pi.mp hpQ (Sum.inl ())
        have hne := hall (eIdx.symm (Sum.inl ()))
        rw [Equiv.apply_symm_apply] at hne
        exact ⟨lt_of_le_of_ne h0.1 (Ne.symm hne.1), lt_of_le_of_ne h0.2 hne.2⟩
      · intro w
        have h0 := Set.mem_univ_pi.mp hpQ (Sum.inr (Sum.inl w))
        have hne := hall (eIdx.symm (Sum.inr (Sum.inl w)))
        rw [Equiv.apply_symm_apply] at hne
        exact ⟨lt_of_le_of_ne h0.1 (Ne.symm hne.1), lt_of_le_of_ne h0.2 hne.2⟩
    obtain ⟨j, hj⟩ := hnot_int
    let b : Bool := decide (p (eIdx j) = 1)
    have hjb : p (eIdx j) = if b then 1 else 0 := by
      rcases hj with h0 | h1
      · simp [b, h0]
      · simp [b, h1]
    let u : Fin m → ℝ := fun k => p (eIdx (j.succAbove k))
    refine Set.mem_iUnion.mpr ⟨(j, b), u, ?_, ?_⟩
    · rw [Set.mem_univ_pi]
      intro k
      exact Set.mem_univ_pi.mp hpQ (eIdx (j.succAbove k))
    · dsimp [γ, face]
      congr 1
      funext idx
      have hidx : eIdx (eIdx.symm idx) = idx := Equiv.apply_symm_apply eIdx idx
      conv_rhs => rw [← hidx]
      by_cases hje : eIdx.symm idx = j
      · rw [hje, Fin.insertNth_apply_same, hjb]
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hje
        rw [← hk, Fin.insertNth_apply_succAbove]

/-- Quantitative shifted-lattice counting for `M • idealLattice K J` inside `t • normLeOneOrthant K ε`.
The main-term density `vol` is independent of the shift `r`, and sums over `ε` to a strictly
positive constant. -/
private lemma card_idealLattice_orthant_asymp (J : (Ideal (𝓞 K))⁰) (M : ℕ) (hM : 0 < M) :
    ∃ (vol : OrthantType K → ℝ) (C : ℝ),
      0 < (∑ ε : OrthantType K, vol ε) ∧ 0 ≤ C ∧
      ∀ (ε : OrthantType K) (r : J.1) (t : ℝ), 1 ≤ t →
        |(Nat.card {y : J.1 // mixedEmbedding K ((r.1 : K) + (M : K) * (y.1 : K)) ∈
            t • normLeOneOrthant K ε} : ℝ) -
          vol ε * t ^ (Module.finrank ℚ K)| ≤ C * t ^ (Module.finrank ℚ K - 1) := by
  let d := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  let m := d - 1
  have hm : m + 1 = d := Nat.sub_add_cancel hd_pos
  let I := FractionalIdeal.mk0 K J
  let b0 := mixedEmbedding.fractionalIdealLatticeBasis K I
  have hcard_idx : Fintype.card (Module.Free.ChooseBasisIndex ℤ I) = m + 1 := by
    rw [hm, ← Module.finrank_eq_card_chooseBasisIndex, fractionalIdeal_rank,
      RingOfIntegers.rank K]
  let eFin : Module.Free.ChooseBasisIndex ℤ I ≃ Fin (m + 1) :=
    Fintype.equivOfCardEq (by rw [hcard_idx, Fintype.card_fin])
  let b : Module.Basis (Fin (m + 1)) ℝ (mixedSpace K) :=
    (b0.reindex eFin).unitsSMul (fun _ => Units.mk0 (M : ℝ) (by positivity))
  let Φ : mixedSpace K ≃L[ℝ] (Fin (m + 1) → ℝ) := b.equivFunL
  -- Volume of each orthant image under `Φ`
  let vol (ε : OrthantType K) : ℝ := volume.real (Φ '' normLeOneOrthant K ε)
  -- Positive total volume
  have hvol_pos : 0 < ∑ ε : OrthantType K, vol ε := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (OrthantType K))
        (fun ε => Φ '' normLeOneOrthant K ε) := by
      intro ε₁ _ ε₂ _ hne
      exact Set.disjoint_image_of_injective Φ.injective (normLeOneOrthant_disjoint K hne)
    have hmeas : ∀ ε : OrthantType K, MeasurableSet (Φ '' normLeOneOrthant K ε) := fun ε =>
      Φ.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr (measurableSet_normLeOneOrthant K ε)
    have hfin : ∀ ε : OrthantType K, volume (Φ '' normLeOneOrthant K ε) ≠ ⊤ := fun ε => by
      have hb : Bornology.IsBounded (Φ '' normLeOneOrthant K ε) := by
        rw [← NormedSpace.isVonNBounded_iff ℝ]
        exact ((NormedSpace.isVonNBounded_iff ℝ).mpr
          ((isBounded_normLeOne K).subset Set.inter_subset_left)).image Φ.toContinuousLinearMap
      exact hb.measure_lt_top.ne
    have hU : (⋃ ε ∈ (Finset.univ : Finset (OrthantType K)), Φ '' normLeOneOrthant K ε) =
        Φ '' normLeOne K := by
      ext z
      simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_image]
      constructor
      · rintro ⟨ε, _, x, hx, rfl⟩
        exact ⟨x, hx.1, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rw [← iUnion_normLeOneOrthant K] at hx
        obtain ⟨ε, hε⟩ := Set.mem_iUnion.mp hx
        exact ⟨ε, trivial, x, hε, rfl⟩
    have hsum_eq : (∑ ε : OrthantType K, vol ε) = volume.real (Φ '' normLeOne K) := by
      simp only [vol, MeasureTheory.measureReal_def]
      rw [← ENNReal.toReal_sum (fun ε _ => hfin ε),
        ← measure_biUnion_finset hdisj (fun ε _ => hmeas ε), hU]
    rw [hsum_eq]
    have hlt_top : volume (Φ '' normLeOne K) ≠ ⊤ := by
      have hb : Bornology.IsBounded (Φ '' normLeOne K) := by
        rw [← NormedSpace.isVonNBounded_iff ℝ]
        exact ((NormedSpace.isVonNBounded_iff ℝ).mpr (isBounded_normLeOne K)).image
          Φ.toContinuousLinearMap
      exact hb.measure_lt_top.ne
    rw [MeasureTheory.measureReal_def]
    refine ENNReal.toReal_pos ?_ hlt_top
    have hne_int : (Φ '' interior (normLeOne K)).Nonempty := by
      let ε0 : OrthantType K := fun _ => true
      have hx := paramMap_mem_interior K ε0 (p := fun _ => (1 : ℝ) / 2)
        (by norm_num) (fun _ => by norm_num)
      exact ⟨Φ (paramMap K ε0 (fun _ => 1 / 2)), _, interior_mono Set.inter_subset_left hx, rfl⟩
    have hopen : IsOpen (Φ '' interior (normLeOne K)) :=
      Φ.toHomeomorph.isOpenMap _ isOpen_interior
    exact (hopen.measure_pos volume hne_int).trans_le
      (measure_mono (Set.image_mono interior_subset)) |>.ne'
  -- Apply `card_shifted_lattice_sub_vol_le` to each orthant `ε`
  have horth : ∀ ε : OrthantType K, ∃ Cε : ℝ, 0 ≤ Cε ∧
      ∀ (v : Fin (m + 1) → ℝ) (t : ℝ), 1 ≤ t →
        |(Nat.card {k : Fin (m + 1) → ℤ // intShift v k ∈ t • (Φ '' normLeOneOrthant K ε)} : ℝ) -
          vol ε * t ^ (m + 1)| ≤ Cε * t ^ m := by
    intro ε
    have hΩb : Bornology.IsBounded (Φ '' normLeOneOrthant K ε) := by
      rw [← NormedSpace.isVonNBounded_iff ℝ]
      exact ((NormedSpace.isVonNBounded_iff ℝ).mpr
        ((isBounded_normLeOne K).subset Set.inter_subset_left)).image Φ.toContinuousLinearMap
    obtain ⟨L, γ, hγ, hcov⟩ := frontier_normLeOneOrthant_covered K ε hm
    refine card_shifted_lattice_sub_vol_le hΩb (L := ‖Φ.toContinuousLinearMap‖₊ * L)
      (fun i u => Φ (γ i u)) ?_ ?_
    · intro i
      exact (Φ.toContinuousLinearMap.lipschitzWith.lipschitzOnWith (s := Set.univ)).comp (hγ i)
        (Set.mapsTo_univ _ _)
    · have hfr : frontier (Φ '' normLeOneOrthant K ε) = Φ '' frontier (normLeOneOrthant K ε) :=
        (Φ.toHomeomorph.image_frontier (normLeOneOrthant K ε)).symm
      rw [hfr]
      intro z hz
      obtain ⟨x, hx, rfl⟩ := hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
      obtain ⟨u, hu, rfl⟩ := hi
      exact Set.mem_iUnion.mpr ⟨i, u, hu, rfl⟩
  choose Cε hCε_nn hCε using horth
  let C : ℝ := ∑ ε : OrthantType K, Cε ε
  refine ⟨vol, C, hvol_pos, Finset.sum_nonneg fun ε _ => hCε_nn ε, fun ε r t ht => ?_⟩
  have hcard_eq : Nat.card {y : J.1 // mixedEmbedding K ((r.1 : K) + (M : K) * (y.1 : K)) ∈
        t • normLeOneOrthant K ε} =
      Nat.card {k : Fin (m + 1) → ℤ //
        intShift (Φ (mixedEmbedding K (r.1 : K))) k ∈ t • (Φ '' normLeOneOrthant K ε)} := by
    have hI_iff : ∀ x : K, x ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ↔
        ∃ a : 𝓞 K, a ∈ J.1 ∧ (a : K) = x := fun x => by
      change x ∈ (J.1 : FractionalIdeal (𝓞 K)⁰ K) ↔ _
      exact FractionalIdeal.mem_coeIdeal _
    let eI : (I.1 : FractionalIdeal (𝓞 K)⁰ K) ≃ J.1 :=
      { toFun := fun x =>
          let h := (hI_iff x.1).mp x.2
          ⟨h.choose, h.choose_spec.1⟩
        invFun := fun y =>
          ⟨(y.1 : K), (hI_iff (y.1 : K)).mpr ⟨y.1, y.2, rfl⟩⟩
        left_inv := fun x => Subtype.ext ((hI_iff x.1).mp x.2).choose_spec.2
        right_inv := fun y => Subtype.ext (RingOfIntegers.coe_injective
          ((hI_iff (y.1 : K)).mp ((hI_iff (y.1 : K)).mpr ⟨y.1, y.2, rfl⟩)).choose_spec.2) }
    let eILin : (I.1 : FractionalIdeal (𝓞 K)⁰ K) ≃ₗ[ℤ] J.1 :=
      { toEquiv := eI
        map_add' := fun x₁ x₂ => Subtype.ext (RingOfIntegers.coe_injective (by
          have h1 := ((hI_iff x₁.1).mp x₁.2).choose_spec.2
          have h2 := ((hI_iff x₂.1).mp x₂.2).choose_spec.2
          have h12 := ((hI_iff (x₁ + x₂).1).mp (x₁ + x₂).2).choose_spec.2
          change (((hI_iff (x₁.1 + x₂.1)).mp (x₁ + x₂).2).choose : K) =
            (((hI_iff x₁.1).mp x₁.2).choose : K) + (((hI_iff x₂.1).mp x₂.2).choose : K)
          rw [h12, h1, h2]; rfl))
        map_smul' := fun n x => Subtype.ext (RingOfIntegers.coe_injective (by
          have h1 := ((hI_iff x.1).mp x.2).choose_spec.2
          have h2 := ((hI_iff (n • x).1).mp (n • x).2).choose_spec.2
          change (((hI_iff (n • x.1)).mp (n • x).2).choose : K) =
            n • (((hI_iff x.1).mp x.2).choose : K)
          rw [h2, h1]; rfl)) }
    let bInt : Module.Basis (Fin (m + 1)) ℤ J.1 :=
      ((NumberField.fractionalIdealBasis K I.1).reindex eFin).map eILin
    have hbInt_coe : ∀ j : Fin (m + 1),
        ((bInt j).1 : K) = NumberField.basisOfFractionalIdeal K I (eFin.symm j) := by
      intro j
      dsimp [bInt]
      rw [Module.Basis.reindex_apply, NumberField.basisOfFractionalIdeal_apply]
      exact ((hI_iff _).mp (NumberField.fractionalIdealBasis K I.1 (eFin.symm j)).2).choose_spec.2
    have hΦ_eq : ∀ y : J.1,
        Φ (mixedEmbedding K ((r.1 : K) + (M : K) * (y.1 : K))) =
          intShift (Φ (mixedEmbedding K (r.1 : K))) (fun j => bInt.equivFun y j) := by
      intro y
      have hME : mixedEmbedding K ((M : K) * (y.1 : K)) =
          ∑ j : Fin (m + 1), (bInt.equivFun y j : ℝ) • b j := by
        have hy_sum : (y.1 : K) = ∑ j : Fin (m + 1), (bInt.equivFun y j : K) * ((bInt j).1 : K) := by
          have h1 := (bInt.sum_equivFun y).symm
          have h2 : ((∑ j : Fin (m + 1), bInt.equivFun y j • bInt j : J.1).1 : K) = (y.1 : K) := by
            rw [← h1]
          rw [← h2]
          have hcoe_sum : ∀ s : Finset (Fin (m + 1)),
              ((∑ j ∈ s, bInt.equivFun y j • bInt j : J.1).1 : K) =
                ∑ j ∈ s, (bInt.equivFun y j : K) * ((bInt j).1 : K) := by
            intro s
            induction s using Finset.induction with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              change (((bInt.equivFun y a • bInt a).1 : 𝓞 K) : K) +
                ((∑ j ∈ s, bInt.equivFun y j • bInt j : J.1).1 : K) = _
              rw [ih]
              simp [zsmul_eq_mul]
          exact hcoe_sum Finset.univ
        rw [hy_sum, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_mul, map_natCast, map_intCast, hbInt_coe j]
        dsimp [b, b0]
        rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply,
          mixedEmbedding.fractionalIdealLatticeBasis_apply]
        simp only [Units.smul_def, Units.val_mk0, smul_smul]
        apply Prod.ext
        · funext w
          simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Prod.fst_mul, Pi.mul_apply,
            Prod.fst_natCast, Prod.fst_intCast, Pi.natCast_apply, Pi.intCast_apply]
          ring
        · funext w
          simp only [Prod.smul_snd, Pi.smul_apply, Complex.real_smul, Prod.snd_mul, Pi.mul_apply,
            Prod.snd_natCast, Prod.snd_intCast, Pi.natCast_apply, Pi.intCast_apply,
            Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_natCast]
          ring
      rw [map_add, map_add, hME, map_sum]
      funext j
      dsimp [intShift, Φ]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Module.Basis.equivFunL_apply, Module.Basis.repr_self, Finsupp.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Nat.card_congr ?_
    refine Equiv.subtypeEquiv bInt.equivFun.toEquiv (fun y => ?_)
    have h1 : mixedEmbedding K ((r.1 : K) + (M : K) * (y.1 : K)) ∈ t • normLeOneOrthant K ε ↔
        Φ (mixedEmbedding K ((r.1 : K) + (M : K) * (y.1 : K))) ∈ t • (Φ '' normLeOneOrthant K ε) := by
      constructor
      · rintro ⟨x, hx, he⟩
        exact ⟨Φ x, ⟨x, hx, rfl⟩, by change t • Φ x = _; rw [← map_smul]; exact congrArg Φ he⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
        exact ⟨x, hx, Φ.injective (by change Φ (t • x) = _; rw [map_smul]; exact he)⟩
    rw [h1, hΦ_eq y]
    rfl
  rw [hcard_eq]
  change |(Nat.card {k : Fin (m + 1) → ℤ //
      intShift (Φ (mixedEmbedding K (r.1 : K))) k ∈ t • (Φ '' normLeOneOrthant K ε)} : ℝ) -
      vol ε * t ^ d| ≤ C * t ^ m
  rw [← hm]
  have hle : Cε ε ≤ C :=
    Finset.single_le_sum (fun ε' _ => hCε_nn ε') (Finset.mem_univ ε)
  exact (hCε ε (Φ (mixedEmbedding K (r.1 : K))) t ht).trans
    (mul_le_mul_of_nonneg_right hle (by positivity))

end OrthantParam

section IdealCountingModM

open Ideal NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone NumberField.Units
open scoped nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

/-- Number of integral ideals of `𝓞 K` of absolute norm `n` (defined as `0` for `n = 0`). -/
def idealCount (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

private lemma idealCount_eq_card_pos {n : ℕ} (hn : 0 < n) :
    idealCount K n = Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n} := by
  simp only [idealCount, hn.ne', ite_false]
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨I, hI⟩ => ⟨⟨I, mem_nonZeroDivisors_of_ne_zero (fun h0 => by
        rw [h0, Ideal.zero_eq_bot, Ideal.absNorm_bot] at hI; omega)⟩, hI⟩
      invFun := fun ⟨I, hI⟩ => ⟨I.1, hI⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }

/-- Every ideal class contains a nonzero integral ideal coprime to `Ideal.span {(M : 𝓞 K)}`. -/
private lemma exists_ideal_mk0_coprime (C : ClassGroup (𝓞 K)) (M : ℕ) (hM : 0 < M) :
    ∃ J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 J = C ∧
      IsCoprime J.1 (Ideal.span {(M : 𝓞 K)}) ∧ Nat.Coprime (Ideal.absNorm J.1) M := by
  let I₀ : Ideal (𝓞 K) := Ideal.span {(M : 𝓞 K)}
  have hM0 : (M : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hI₀_ne : I₀ ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hM0
  have hcop_absNorm : ∀ J : Ideal (𝓞 K), IsCoprime J I₀ → Nat.Coprime (Ideal.absNorm J) M := by
    intro J hcop
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpJ : p ∣ Ideal.absNorm J := hdvd.trans (Nat.gcd_dvd_left _ _)
    have hpM : p ∣ M := hdvd.trans (Nat.gcd_dvd_right _ _)
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    obtain ⟨P, hPmax, hPunder, hPJ⟩ :=
      Ideal.exists_isMaximal_dvd_of_dvd_absNorm hpZ J (by exact_mod_cast hpJ)
    have hP_le_J : J ≤ P := Ideal.dvd_iff_le.mp hPJ
    have hpP : (p : 𝓞 K) ∈ P := by
      have : (p : ℤ) ∈ P.under ℤ := by rw [hPunder]; exact Ideal.mem_span_singleton_self _
      simpa using this
    have hMP : (M : 𝓞 K) ∈ P := by
      obtain ⟨k, rfl⟩ := hpM
      rw [Nat.cast_mul]
      exact P.mul_mem_right _ hpP
    have hI₀_le_P : I₀ ≤ P := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hMP)
    have htop : (⊤ : Ideal (𝓞 K)) ≤ P := by
      rw [← Ideal.isCoprime_iff_sup_eq.mp hcop]
      exact sup_le hP_le_J hI₀_le_P
    exact hPmax.ne_top (top_le_iff.mp htop)
  let S : Finset (Ideal (𝓞 K)) :=
    (UniqueFactorizationMonoid.normalizedFactors I₀).toFinset
  by_cases hSe : S = ∅
  · obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C
    have hI₀_top : I₀ = ⊤ := by
      by_contra hnt
      obtain ⟨P, hPmax, hPI₀⟩ := Ideal.exists_le_maximal I₀ hnt
      have hPdvd : P ∣ I₀ := Ideal.dvd_iff_le.mpr hPI₀
      have hPprime : Prime P := Ideal.prime_of_isPrime (fun h0 => by
        rw [h0] at hPI₀; exact hI₀_ne (le_bot_iff.mp hPI₀)) hPmax.isPrime
      obtain ⟨Q, hQmem, _⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
        hI₀_ne hPprime.irreducible hPdvd
      have : Q ∈ S := Multiset.mem_toFinset.mpr hQmem
      rw [hSe] at this
      exact Finset.notMem_empty _ this
    have hcop : IsCoprime J.1 I₀ :=
      Ideal.isCoprime_iff_sup_eq.mpr (by rw [hI₀_top, sup_top_eq])
    exact ⟨J, hJ, hcop, hcop_absNorm J.1 hcop⟩
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
    obtain ⟨A, hA⟩ := ClassGroup.mk0_surjective C⁻¹
    have hS_max : ∀ P ∈ S, P.IsMaximal ∧ P ≠ ⊥ := by
      intro P hP
      have hPm := Multiset.mem_toFinset.mp hP
      have hPprime := UniqueFactorizationMonoid.prime_of_normalized_factor P hPm
      have hPne : P ≠ ⊥ := hPprime.ne_zero
      have hP_isPrime : P.IsPrime := Ideal.isPrime_of_prime hPprime
      exact ⟨hP_isPrime.isMaximal hPne, hPne⟩
    have hy_ex : ∀ P ∈ S, ∃ y : 𝓞 K, y ∈ A.1 ∧ y ∉ P * A.1 := by
      intro P hP
      obtain ⟨hPmax, hPne⟩ := hS_max P hP
      have hne : P * A.1 ≠ A.1 := by
        intro heq
        have hnorm := congrArg Ideal.absNorm heq
        rw [map_mul] at hnorm
        have hAn : 0 < Ideal.absNorm A.1 := Ideal.absNorm_pos_of_nonZeroDivisors A
        have hPn_pos : 0 < Ideal.absNorm P :=
          Ideal.absNorm_pos_of_nonZeroDivisors ⟨P, mem_nonZeroDivisors_of_ne_zero hPne⟩
        have hPn_ne1 : Ideal.absNorm P ≠ 1 := fun h1 =>
          hPmax.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
        have hPn : 1 < Ideal.absNorm P := by omega
        nlinarith
      have hle : P * A.1 ≤ A.1 := Ideal.mul_le_right
      by_contra hall
      push Not at hall
      exact hne (le_antisymm hle fun a ha => hall a ha)
    choose y hyA hyPA using hy_ex
    have he_ex : ∀ P ∈ S, ∃ e : 𝓞 K, e ∈ ∏ Q ∈ S.erase P, Q ∧ 1 - e ∈ P := by
      intro P hP
      have hcop : IsCoprime P (∏ Q ∈ S.erase P, Q) := by
        refine IsCoprime.prod_right fun Q hQ => ?_
        have hQP : P ≠ Q := (Finset.mem_erase.mp hQ).1.symm
        have hQS : Q ∈ S := (Finset.mem_erase.mp hQ).2
        rw [Ideal.isCoprime_iff_sup_eq]
        exact (hS_max P hP).1.coprime_of_ne (hS_max Q hQS).1 hQP
      rw [Ideal.isCoprime_iff_exists] at hcop
      obtain ⟨a, ha, b, hb, hab⟩ := hcop
      refine ⟨b, hb, ?_⟩
      have : 1 - b = a := by linear_combination -hab
      rw [this]; exact ha
    choose e heQ heP using he_ex
    let x : 𝓞 K := ∑ P ∈ S.attach, e P.1 P.2 * y P.1 P.2
    have hxA : x ∈ A.1 := by
      refine Ideal.sum_mem _ fun P _ => Ideal.mul_mem_left _ _ (hyA P.1 P.2)
    have hx_notPA : ∀ P ∈ S, x ∉ P * A.1 := by
      intro P hP hxP
      have hdiff : x - y P hP ∈ P * A.1 := by
        have hsplit : x = e P hP * y P hP +
            ∑ Q ∈ S.attach.erase ⟨P, hP⟩, e Q.1 Q.2 * y Q.1 Q.2 := by
          dsimp [x]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_attach S ⟨P, hP⟩)]
        rw [hsplit, show e P hP * y P hP +
            (∑ Q ∈ S.attach.erase ⟨P, hP⟩, e Q.1 Q.2 * y Q.1 Q.2) - y P hP =
            -(1 - e P hP) * y P hP +
            ∑ Q ∈ S.attach.erase ⟨P, hP⟩, e Q.1 Q.2 * y Q.1 Q.2 by ring]
        refine Ideal.add_mem _ ?_ ?_
        · exact Ideal.mul_mem_mul (P.neg_mem (heP P hP)) (hyA P hP)
        · refine Ideal.sum_mem _ fun Q hQ => ?_
          have hQP : Q.1 ≠ P := fun he => (Finset.mem_erase.mp hQ).1 (Subtype.ext he)
          have hPmem : P ∈ S.erase Q.1 := Finset.mem_erase.mpr ⟨hQP.symm, hP⟩
          have heP_mem : e Q.1 Q.2 ∈ P := by
            have hle : ∏ R ∈ S.erase Q.1, R ≤ P :=
              Ideal.dvd_iff_le.mp (Finset.dvd_prod_of_mem id hPmem)
            exact hle (heQ Q.1 Q.2)
          exact Ideal.mul_mem_mul heP_mem (hyA Q.1 Q.2)
      have hyP : y P hP ∈ P * A.1 := by
        have := (P * A.1).sub_mem hxP hdiff
        rwa [sub_sub_cancel] at this
      exact hyPA P hP hyP
    have hx0 : x ≠ 0 := by
      intro h0
      obtain ⟨P, hP⟩ := hSne
      exact hx_notPA P hP (h0 ▸ (P * A.1).zero_mem)
    have hdvd : A.1 ∣ Ideal.span {x} := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxA))
    obtain ⟨B, hAB⟩ := hdvd
    have hB_ne : B ≠ ⊥ := by
      intro h0
      rw [h0, Ideal.mul_bot] at hAB
      exact Ideal.span_singleton_eq_bot.not.mpr hx0 hAB
    let B0 : (Ideal (𝓞 K))⁰ := ⟨B, mem_nonZeroDivisors_of_ne_zero hB_ne⟩
    have hmk : ClassGroup.mk0 B0 = C := by
      have h1 : ClassGroup.mk0 (A * B0) = 1 := by
        rw [ClassGroup.mk0_eq_one_iff]
        exact ⟨x, hAB.symm⟩
      rw [map_mul, hA, inv_mul_eq_one] at h1
      exact h1.symm
    have hcop : IsCoprime B I₀ := by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hnt
      obtain ⟨P, hPmax, hPtop⟩ := Ideal.exists_le_maximal (B ⊔ I₀) hnt
      have hPB : B ≤ P := le_sup_left.trans hPtop
      have hPI₀ : I₀ ≤ P := le_sup_right.trans hPtop
      have hPne : P ≠ ⊥ := fun h0 => hI₀_ne (le_bot_iff.mp (h0 ▸ hPI₀))
      have hPprime : Prime P := Ideal.prime_of_isPrime hPne hPmax.isPrime
      obtain ⟨Q, hQmem, hQass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
        hI₀_ne hPprime.irreducible (Ideal.dvd_iff_le.mpr hPI₀)
      have hQP : Q = P := associated_iff_eq.mp hQass.symm
      have hPS : P ∈ S := hQP ▸ Multiset.mem_toFinset.mpr hQmem
      have hPA_dvd : P * A.1 ∣ Ideal.span {x} := by
        rw [hAB, mul_comm A.1 B]
        exact mul_dvd_mul_right (Ideal.dvd_iff_le.mpr hPB) A.1
      have hxPA : x ∈ P * A.1 :=
        (Ideal.dvd_iff_le.mp hPA_dvd) (Ideal.mem_span_singleton_self x)
      exact hx_notPA P hPS hxPA
    exact ⟨B0, hmk, hcop, hcop_absNorm B hcop⟩

private def zmodRingHom {M : ℕ} [NeZero M] {R : Type*} [CommRing R] (hM : (M : R) = 0) :
    ZMod M →+* R :=
  let f : ZMod M →+ R := ZMod.lift (M : ℕ) ⟨(Int.castRingHom R).toAddMonoidHom, by
    change ((M : ℤ) : R) = 0; simpa using hM⟩
  { toAddMonoidHom := f
    map_one' := by
      change f (1 : ZMod M) = 1
      rw [show (1 : ZMod M) = ((1 : ℤ) : ZMod M) by simp, ZMod.lift_coe]
      simp
    map_mul' := fun x y => by
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
      obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
      change f ((a : ZMod M) * (b : ZMod M)) = f (a : ZMod M) * f (b : ZMod M)
      rw [← Int.cast_mul, ZMod.lift_coe, ZMod.lift_coe, ZMod.lift_coe]
      simp }

private lemma zmodRingHom_intCast {M : ℕ} [NeZero M] {R : Type*} [CommRing R]
    (hM : (M : R) = 0) (n : ℤ) : zmodRingHom hM (n : ZMod M) = (n : R) :=
  map_intCast (zmodRingHom hM) n

private lemma algebra_norm_algEquiv {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (x : A) :
    Algebra.norm R x = Algebra.norm R (e x) := by
  rw [Algebra.norm_apply, Algebra.norm_apply]
  have he : Algebra.lmul R A x =
      (e.toLinearEquiv.symm.toLinearMap.comp ((Algebra.lmul R B (e x)).comp
        e.toLinearEquiv.toLinearMap)) := by
    apply LinearMap.ext
    intro y
    change x * y = e.symm (e x * e y)
    rw [← map_mul, AlgEquiv.symm_apply_apply]
  rw [he]
  simpa using LinearMap.det_conj (Algebra.lmul R B (e x)) e.toLinearEquiv.symm

private lemma linearMap_det_pi_dep {R : Type*} [Field R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Finite R (M i)] (f : ∀ i, M i →ₗ[R] M i) :
    LinearMap.det (LinearMap.pi fun i : ι => (f i).comp (LinearMap.proj i)) =
      ∏ i : ι, LinearMap.det (f i) := by
  suffices hsub : ∀ s : Finset ι,
      LinearMap.det (LinearMap.pi fun i : s => (f i.1).comp (LinearMap.proj i)) =
        ∏ i ∈ s, LinearMap.det (f i) by
    let e : (Π i : ι, M i) ≃ₗ[R] (Π i : (Finset.univ : Finset ι), M i.1) :=
      { toFun := fun x i => x i.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y i => y ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hconj : (LinearMap.pi fun i : ι => (f i).comp (LinearMap.proj i)) =
        e.symm.toLinearMap.comp
          ((LinearMap.pi fun i : (Finset.univ : Finset ι) => (f i.1).comp (LinearMap.proj i)).comp
            e.toLinearMap) := by
      apply LinearMap.ext; intro x; funext i; rfl
    rw [hconj]
    have hdet : LinearMap.det (e.symm.toLinearMap.comp
        ((LinearMap.pi fun i : (Finset.univ : Finset ι) => (f i.1).comp (LinearMap.proj i)).comp
          e.toLinearMap)) =
        LinearMap.det (LinearMap.pi fun i : (Finset.univ : Finset ι) =>
          (f i.1).comp (LinearMap.proj i)) := by
      simpa using LinearMap.det_conj
        (LinearMap.pi fun i : (Finset.univ : Finset ι) => (f i.1).comp (LinearMap.proj i)) e.symm
    rw [hdet, hsub Finset.univ]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : Subsingleton (Π i : (∅ : Finset ι), M i.1) :=
      ⟨fun x y => funext fun i => (Finset.notMem_empty i.1 i.2).elim⟩
    have hid : (LinearMap.pi fun i : (∅ : Finset ι) => (f i.1).comp (LinearMap.proj i)) =
        LinearMap.id := by
      apply LinearMap.ext; intro x; exact Subsingleton.elim _ _
    rw [hid, LinearMap.det_id]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih]
    let e : (Π i : (insert a s : Finset ι), M i.1) ≃ₗ[R] (M a × Π i : s, M i.1) :=
      { toFun := fun x => (x ⟨a, Finset.mem_insert_self a s⟩,
          fun i => x ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun p i =>
          if h : i.1 = a then cast (congrArg M h.symm) p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun x => by
          funext i
          dsimp
          split_ifs with h
          · cases i with | mk iv hi => dsimp at h; subst h; rfl
          · rfl
        right_inv := fun p => by
          apply Prod.ext
          · simp
          · funext i
            have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
            simp [hne] }
    have hconj : (LinearMap.pi fun i : (insert a s : Finset ι) => (f i.1).comp (LinearMap.proj i)) =
        e.symm.toLinearMap.comp
          ((LinearMap.prodMap (f a)
            (LinearMap.pi fun i : s => (f i.1).comp (LinearMap.proj i))).comp e.toLinearMap) := by
      apply LinearMap.ext
      intro x
      funext i
      dsimp [e]
      split_ifs with h
      · cases i with | mk iv hi => dsimp at h; subst h; rfl
      · rfl
    rw [hconj]
    have hdet : LinearMap.det (e.symm.toLinearMap.comp
        ((LinearMap.prodMap (f a)
          (LinearMap.pi fun i : s => (f i.1).comp (LinearMap.proj i))).comp e.toLinearMap)) =
        LinearMap.det (LinearMap.prodMap (f a)
          (LinearMap.pi fun i : s => (f i.1).comp (LinearMap.proj i))) := by
      simpa using LinearMap.det_conj
        (LinearMap.prodMap (f a) (LinearMap.pi fun i : s => (f i.1).comp (LinearMap.proj i))) e.symm
    rw [hdet, LinearMap.det_prodMap]

/-- Reduction of `Algebra.norm ℤ` modulo `M` as a monoid homomorphism on `𝓞 K ⧸ M 𝓞 K`. -/
private def normMod (M : ℕ) : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)}) →* ZMod M where
  toFun := Quotient.lift (fun a : 𝓞 K => (Algebra.norm ℤ a : ZMod M)) (by
    intro a b hab
    have hsub : a - b ∈ Ideal.span {(M : 𝓞 K)} :=
      Ideal.Quotient.eq.mp (Quotient.sound hab)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hsub
    have hab' : a = b + (M : 𝓞 K) * c := by linear_combination hc
    let bas := RingOfIntegers.basis K
    have hmat : ∀ x : 𝓞 K, (Algebra.norm ℤ x : ZMod M) =
        ((LinearMap.toMatrix bas bas (Algebra.lmul ℤ (𝓞 K) x)).map (Int.castRingHom (ZMod M))).det := by
      intro x
      rw [Algebra.norm_apply, ← LinearMap.det_toMatrix bas]
      exact RingHom.map_det (Int.castRingHom (ZMod M)) _
    rw [hmat a, hmat b]
    congr 1
    ext i j
    rw [hab', map_add, map_add, Matrix.map_apply, Matrix.map_apply]
    change Int.castRingHom (ZMod M) ((LinearMap.toMatrix bas bas (Algebra.lmul ℤ (𝓞 K) b)) i j +
        (LinearMap.toMatrix bas bas (Algebra.lmul ℤ (𝓞 K) ((M : 𝓞 K) * c))) i j) = _
    have hMc : (LinearMap.toMatrix bas bas (Algebra.lmul ℤ (𝓞 K) ((M : 𝓞 K) * c))) i j =
        (M : ℤ) * (LinearMap.toMatrix bas bas (Algebra.lmul ℤ (𝓞 K) c)) i j := by
      have hlm : Algebra.lmul ℤ (𝓞 K) ((M : 𝓞 K) * c) =
          (M : ℤ) • Algebra.lmul ℤ (𝓞 K) c := by
        apply LinearMap.ext
        intro x
        change ((M : 𝓞 K) * c) * x = (M : ℤ) • (c * x)
        rw [zsmul_eq_mul, Int.cast_natCast, mul_assoc]
      rw [hlm, map_smul, Matrix.smul_apply, smul_eq_mul]
    rw [hMc, map_add, map_mul]
    change (Int.castRingHom (ZMod M)) _ + ((M : ℤ) : ZMod M) * _ = _
    rw [Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero])
  map_one' := by
    change (Algebra.norm ℤ (1 : 𝓞 K) : ZMod M) = 1
    simp
  map_mul' := by
    intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change (Algebra.norm ℤ (a * b) : ZMod M) =
      (Algebra.norm ℤ a : ZMod M) * (Algebra.norm ℤ b : ZMod M)
    rw [map_mul, Int.cast_mul]

private lemma normMod_mk (M : ℕ) (a : 𝓞 K) :
    normMod K M (Ideal.Quotient.mk _ a) = (Algebra.norm ℤ a : ZMod M) := rfl

/-- When `M` is a prime unramified in `K`, the norm map `(𝓞 K ⧸ M 𝓞 K) →* ZMod M`
reflects units and is surjective on unit groups. -/
private lemma normMod_units_surjective {M : ℕ} (hM : M.Prime)
    (hunram : ¬ (M : ℤ) ∣ NumberField.discr K) :
    (∀ u : 𝓞 K ⧸ Ideal.span {(M : 𝓞 K)}, IsUnit (normMod K M u) ↔ IsUnit u) ∧
      Function.Surjective (Units.map (normMod K M)) := by
  have : Fact M.Prime := ⟨hM⟩
  have : NeZero M := ⟨hM.ne_zero⟩
  let I₀ : Ideal (𝓞 K) := Ideal.span {(M : 𝓞 K)}
  have hM0 : (M : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne_zero
  have hI₀_ne : I₀ ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hM0
  let S : Finset (Ideal (𝓞 K)) :=
    (UniqueFactorizationMonoid.normalizedFactors I₀).toFinset
  have hS_max : ∀ P : S, P.1.IsMaximal ∧ P.1 ≠ ⊥ := by
    intro P
    have hPm := Multiset.mem_toFinset.mp P.2
    have hPprime := UniqueFactorizationMonoid.prime_of_normalized_factor P.1 hPm
    exact ⟨(Ideal.isPrime_of_prime hPprime).isMaximal hPprime.ne_zero, hPprime.ne_zero⟩
  have hI₀_eq_inf : I₀ = ⨅ P : S, P.1 := by
    have hI₀_map : I₀ = (Ideal.span {(M : ℤ)}).map (algebraMap ℤ (𝓞 K)) := by
      simp [I₀, Ideal.map_span]
    have hcount : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I₀,
        (UniqueFactorizationMonoid.normalizedFactors I₀).count P = 1 := by
      intro P hP
      have hPprime := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
      have hPisPrime : P.IsPrime := Ideal.isPrime_of_prime hPprime
      have hPdvd : P ∣ I₀ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
      have hMP : ((M : ℤ) : 𝓞 K) ∈ P := by
        simpa using (Ideal.dvd_iff_le.mp hPdvd) (Ideal.mem_span_singleton_self _)
      have hMZ : Prime (M : ℤ) := Nat.prime_iff_prime_int.mp hM
      have : Algebra.IsUnramifiedAt ℤ P :=
        (NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) hMZ).mp hunram P hPisPrime hMP
      have hram : P.ramificationIdx ℤ = 1 :=
        Ideal.ramificationIdx_eq_one_of_isUnramifiedAt (R := ℤ) (p := P)
      have hI₀_map_ne : (Ideal.span {(M : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ :=
        hI₀_map ▸ hI₀_ne
      have hlo : P.LiesOver (Ideal.span {(M : ℤ)}) :=
        (Ideal.liesOver_span_iff hPisPrime.ne_top hMZ).mpr hMP
      have hc := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
        (R := ℤ) (S := 𝓞 K) (Ideal.span {(M : ℤ)}) P hI₀_map_ne
      rw [← hI₀_map] at hc
      omega
    have hnodup : (UniqueFactorizationMonoid.normalizedFactors I₀).Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro P
      by_cases hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I₀
      · rw [hcount P hP]
      · rw [Multiset.count_eq_zero.mpr hP]; omega
    have hprod_eq : I₀ = ∏ P ∈ S, P := by
      have h1 : Associated (UniqueFactorizationMonoid.normalizedFactors I₀).prod I₀ :=
        UniqueFactorizationMonoid.prod_normalizedFactors hI₀_ne
      have h2 := associated_iff_eq.mp h1
      show I₀ = (S.val.map id).prod
      rw [Multiset.map_id]
      change I₀ = (UniqueFactorizationMonoid.normalizedFactors I₀).dedup.prod
      rw [Multiset.dedup_eq_self.mpr hnodup, h2]
    rw [hprod_eq]
    have hcop_pair : Set.Pairwise (S : Set (Ideal (𝓞 K))) (fun P Q => IsCoprime P Q) := by
      intro P hP Q hQ hne
      rw [Ideal.isCoprime_iff_sup_eq]
      exact (hS_max ⟨P, hP⟩).1.coprime_of_ne (hS_max ⟨Q, hQ⟩).1 hne
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop_pair]
    simp [iInf_subtype]
  have hS_nonempty : Nonempty S := by
    by_contra he
    rw [not_nonempty_iff] at he
    have htop : I₀ = ⊤ := by rw [hI₀_eq_inf]; simp
    have hunit : IsUnit (M : 𝓞 K) := Ideal.span_singleton_eq_top.mp htop
    have hnorm := congrArg (fun x : 𝓞 K => (Algebra.norm ℤ x).natAbs) (hunit.mul_val_inv)
    have hnormM : (Algebra.norm ℤ (M : 𝓞 K)).natAbs = M ^ Module.finrank ℚ K := by
      have h1 : (M : 𝓞 K) = algebraMap ℤ (𝓞 K) (M : ℤ) := by simp
      rw [h1, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
    rw [map_mul, map_one, Int.natAbs_mul, Int.natAbs_one, hnormM] at hnorm
    have hMdvd : M ∣ 1 := by
      have h1 : M ^ Module.finrank ℚ K ∣ 1 := ⟨_, hnorm.symm⟩
      exact (dvd_pow_self M Module.finrank_pos.ne').trans h1
    exact hM.not_dvd_one hMdvd
  -- ZMod M-algebra structure on `Q := 𝓞 K ⧸ I₀` and each factor `𝓞 K ⧸ P`
  let Q := 𝓞 K ⧸ I₀
  have hMQ : (M : Q) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I₀), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  let hAlgQ : Algebra (ZMod M) Q := (zmodRingHom hMQ).toAlgebra
  have hZMod_alg_Q : ∀ n : ℤ, algebraMap (ZMod M) Q (n : ZMod M) = Ideal.Quotient.mk I₀ (n : 𝓞 K) := by
    intro n
    change zmodRingHom hMQ (n : ZMod M) = Ideal.Quotient.mk I₀ (n : 𝓞 K)
    rw [zmodRingHom_intCast hMQ n, map_intCast]
  have hMP_zero : ∀ P : S, (M : 𝓞 K ⧸ P.1) = 0 := fun P => by
    rw [← map_natCast (Ideal.Quotient.mk P.1), Ideal.Quotient.eq_zero_iff_mem]
    have hle : I₀ ≤ P.1 := hI₀_eq_inf.le.trans (iInf_le _ P)
    exact hle (Ideal.mem_span_singleton_self _)
  let hAlgP : ∀ P : S, Algebra (ZMod M) (𝓞 K ⧸ P.1) := fun P =>
    (zmodRingHom (hMP_zero P)).toAlgebra
  -- Show `normMod K M x = Algebra.norm (ZMod M) x` via the reduced integral basis
  let basZ := RingOfIntegers.basis K
  let basQFun : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → Q :=
    fun i => Ideal.Quotient.mk I₀ (basZ i)
  have hbasQ_linInd : LinearIndependent (ZMod M) basQFun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hlift : ∀ i, ∃ z : ℤ, (z : ZMod M) = c i := fun i => ZMod.intCast_surjective (c i)
    choose z hz using hlift
    have hsum_mem : (∑ i, z i • basZ i) ∈ I₀ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      rw [← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hz i, zsmul_eq_mul, map_mul, Algebra.smul_def, hZMod_alg_Q]
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hsum_mem
    intro i
    rw [← hz i]
    have hcoord := congrArg (fun u => basZ.repr u i) hy
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hcoord
    have hMy : (M : 𝓞 K) * y = (M : ℤ) • y := by simp [zsmul_eq_mul]
    rw [hMy, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hcoord
    rw [hcoord, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  have hbasQ_span : ⊤ ≤ Submodule.span (ZMod M) (Set.range basQFun) := by
    intro q _
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    have ha := (basZ.sum_repr a).symm
    rw [ha, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hterm : Ideal.Quotient.mk I₀ (basZ.repr a i • basZ i) =
        (basZ.repr a i : ZMod M) • basQFun i := by
      rw [zsmul_eq_mul, map_mul, Algebra.smul_def, hZMod_alg_Q]
    rw [hterm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let basQ : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (ZMod M) Q :=
    Module.Basis.mk hbasQ_linInd hbasQ_span
  have hnormMod_eq : ∀ q : Q, normMod K M q = Algebra.norm (ZMod M) q := by
    intro q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [normMod_mk, Algebra.norm_apply, Algebra.norm_apply,
      ← LinearMap.det_toMatrix basZ, ← LinearMap.det_toMatrix basQ]
    rw [show (((LinearMap.toMatrix basZ basZ (Algebra.lmul ℤ (𝓞 K) a)).det : ℤ) : ZMod M) =
        ((LinearMap.toMatrix basZ basZ (Algebra.lmul ℤ (𝓞 K) a)).map (Int.castRingHom (ZMod M))).det
      from RingHom.map_det (Int.castRingHom (ZMod M)) _]
    congr 1
    ext i j
    rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    change (((basZ.repr (a * basZ j)) i : ℤ) : ZMod M) =
      (basQ.repr (Ideal.Quotient.mk I₀ a * basQ j)) i
    have hbas_j : basQ j = Ideal.Quotient.mk I₀ (basZ j) := by
      simp [basQ, basQFun]
    rw [hbas_j, ← map_mul]
    have hrep := (basZ.sum_repr (a * basZ j)).symm
    have hrepQ : Ideal.Quotient.mk I₀ (a * basZ j) =
        ∑ k, (basZ.repr (a * basZ j) k : ZMod M) • basQ k := by
      conv_lhs => rw [hrep]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [zsmul_eq_mul, map_mul, Algebra.smul_def, hZMod_alg_Q]
      simp [basQ, basQFun]
    rw [hrepQ, map_sum]
    simp [Finsupp.single_apply]
  -- CRT isomorphism `Q ≃ₐ[ZMod M] Π P : S, 𝓞 K ⧸ P.1`
  have hcop_S : Pairwise fun P₁ P₂ : S => IsCoprime P₁.1 P₂.1 := by
    intro P₁ P₂ hne
    rw [Ideal.isCoprime_iff_sup_eq]
    exact (hS_max P₁).1.coprime_of_ne (hS_max P₂).1 (fun h => hne (Subtype.ext h))
  let crtRing : Q ≃+* (Π P : S, 𝓞 K ⧸ P.1) :=
    (Ideal.quotEquivOfEq hI₀_eq_inf).trans (Ideal.quotientInfRingEquivPiQuotient (fun P : S => P.1) hcop_S)
  let crtAlg : Q ≃ₐ[ZMod M] (Π P : S, 𝓞 K ⧸ P.1) :=
    { crtRing with
      commutes' := fun r => by
        obtain ⟨n, rfl⟩ := ZMod.intCast_surjective r
        funext P
        change crtRing (zmodRingHom hMQ (n : ZMod M)) P = zmodRingHom (hMP_zero P) (n : ZMod M)
        rw [zmodRingHom_intCast hMQ n, zmodRingHom_intCast (hMP_zero P) n, map_intCast]
        rfl }
  have hfinP : ∀ P : S, Module.Finite (ZMod M) (𝓞 K ⧸ P.1) := fun P => by
    have : Module.Finite (ZMod M) Q := Module.Finite.of_basis basQ
    have hsurj : Function.Surjective (fun x : Q => crtAlg x P) := fun y =>
      ⟨crtAlg.symm (Function.update 0 P y), by simp⟩
    let f : Q →ₗ[ZMod M] (𝓞 K ⧸ P.1) := (LinearMap.proj P).comp crtAlg.toLinearMap
    exact Module.Finite.of_surjective f hsurj
  have hnorm_crt : ∀ q : Q, normMod K M q = ∏ P : S, Algebra.norm (ZMod M) (crtAlg q P) := by
    intro q
    rw [hnormMod_eq q, algebra_norm_algEquiv crtAlg q, Algebra.norm_apply]
    have hpi : Algebra.lmul (ZMod M) (Π P : S, 𝓞 K ⧸ P.1) (crtAlg q) =
        LinearMap.pi fun P : S => (Algebra.lmul (ZMod M) (𝓞 K ⧸ P.1) (crtAlg q P)).comp
          (LinearMap.proj P) := by
      apply LinearMap.ext
      intro x
      funext P
      rfl
    rw [hpi]
    simpa [Algebra.norm_apply] using
      linearMap_det_pi_dep (R := ZMod M) (M := fun P : S => 𝓞 K ⧸ P.1)
        (fun P : S => Algebra.lmul (ZMod M) (𝓞 K ⧸ P.1) (crtAlg q P))
  let hFieldP : ∀ P : S, Field (𝓞 K ⧸ P.1) := fun P =>
    @Ideal.Quotient.field _ _ P.1 (hS_max P).1
  have hFiniteP : ∀ P : S, Finite (𝓞 K ⧸ P.1) := fun P => by
    apply Nat.finite_of_card_ne_zero
    change Ideal.absNorm P.1 ≠ 0
    exact (Ideal.absNorm_pos_of_nonZeroDivisors ⟨P.1, mem_nonZeroDivisors_of_ne_zero (hS_max P).2⟩).ne'
  let hFintypeP : ∀ P : S, Fintype (𝓞 K ⧸ P.1) := fun P => Fintype.ofFinite _
  constructor
  · intro u
    rw [hnorm_crt u, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    have hcrt_unit : IsUnit u ↔ IsUnit (crtAlg u) :=
      ⟨fun h => h.map crtAlg.toRingHom, fun h => by
        simpa using h.map crtAlg.symm.toRingHom⟩
    rw [hcrt_unit, Pi.isUnit_iff]
    refine forall_congr' fun P => ?_
    simp only [Finset.mem_univ, forall_true_left, Algebra.norm_eq_zero_iff.not, isUnit_iff_ne_zero]
  · intro a
    obtain ⟨P₀⟩ := hS_nonempty
    obtain ⟨u₀, hu₀⟩ := FiniteField.unitsMap_norm_surjective (ZMod M) (𝓞 K ⧸ P₀.1) a
    let tup : Π P : S, 𝓞 K ⧸ P.1 := fun P => if hP : P = P₀ then hP ▸ (u₀ : 𝓞 K ⧸ P₀.1) else 1
    have htup_unit : IsUnit tup := by
      rw [Pi.isUnit_iff]
      intro P
      dsimp [tup]
      split_ifs with hP
      · subst hP; exact u₀.isUnit
      · exact isUnit_one
    let q : Q := crtAlg.symm tup
    have hq_unit : IsUnit q := htup_unit.map crtAlg.symm.toRingHom
    refine ⟨hq_unit.unit, ?_⟩
    apply Units.ext
    change normMod K M q = (a : ZMod M)
    rw [hnorm_crt q]
    have hq_apply : ∀ P : S, crtAlg q P = tup P := fun P => by simp [q]
    simp_rw [hq_apply]
    rw [Finset.prod_eq_single P₀]
    · dsimp [tup]
      simp only [↓reduceIte]
      exact congrArg Units.val hu₀
    · intro P _ hPne
      dsimp [tup]
      simp only [hPne, ↓reduceDIte, map_one]
    · intro h; exact (h (Finset.mem_univ P₀)).elim

/-- Orthant sign product `∏_{w real} ε(w) ∈ {±1}` controlling the sign of `Algebra.norm ℤ a`
on `t • normLeOneOrthant K ε`. -/
private def orthantProdSign (ε : OrthantType K) : ℤ :=
  ∏ w : {w : InfinitePlace K // IsReal w}, if ε w then 1 else -1

private lemma orthantProdSign_sq (ε : OrthantType K) :
    orthantProdSign K ε * orthantProdSign K ε = 1 := by
  unfold orthantProdSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w _ => ?_
  cases ε w <;> norm_num

private lemma natAbs_norm_eq_on_orthant {ε : OrthantType K} {t : ℝ} (ht : 0 < t) {a : 𝓞 K}
    (ha : mixedEmbedding K (a : K) ∈ t • normLeOneOrthant K ε) :
    ((Algebra.norm ℤ a).natAbs : ℤ) = orthantProdSign K ε * Algebra.norm ℤ a := by
  suffices hpos : 0 < (orthantProdSign K ε : ℝ) * (Algebra.norm ℤ a : ℝ) by
    have hposZ : 0 < orthantProdSign K ε * Algebra.norm ℤ a := by exact_mod_cast hpos
    have hsq := orthantProdSign_sq K ε
    have habs : (orthantProdSign K ε * Algebra.norm ℤ a).natAbs = (Algebra.norm ℤ a).natAbs := by
      rw [Int.natAbs_mul]
      have h1 : (orthantProdSign K ε).natAbs = 1 := by
        have := congrArg Int.natAbs hsq
        rw [Int.natAbs_mul, Int.natAbs_one] at this
        exact Nat.eq_one_of_mul_eq_one_right this
      rw [h1, one_mul]
    rw [← habs]
    exact Int.natAbs_of_nonneg hposZ.le
  obtain ⟨x, hx, htx⟩ := Set.mem_smul_set.mp ha
  have ha0 : (a : K) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at htx
    have hx0 : x = 0 := by
      have := congrArg (fun z : mixedSpace K => t⁻¹ • z) htx
      simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using this
    have hnz : mixedEmbedding.norm x ≠ 0 := hx.1.1.2
    rw [hx0, map_zero] at hnz
    exact hnz rfl
  have hnorm_prod : (Algebra.norm ℤ a : ℝ) =
      (∏ w : {w : InfinitePlace K // IsReal w}, (mixedEmbedding K (a : K)).1 w) *
      (∏ w : {w : InfinitePlace K // IsComplex w}, ‖(mixedEmbedding K (a : K)).2 w‖ ^ 2) := by
    have h1 : ((Algebra.norm ℤ a : ℚ) : ℂ) = ∏ σ : K →+* ℂ, σ (a : K) := by
      rw [Algebra.coe_norm_int]
      have h0 := Algebra.norm_eq_prod_embeddings ℚ ℂ (a : K)
      rw [show (algebraMap ℚ ℂ) ((Algebra.norm ℚ) (a : K)) = ((Algebra.norm ℚ (a : K) : ℚ) : ℂ) from rfl] at h0
      rw [h0]
      let eEmb : (K →ₐ[ℚ] ℂ) ≃ (K →+* ℂ) :=
        { toFun := AlgHom.toRingHom
          invFun := RingHom.toRatAlgHom
          left_inv := fun _ => AlgHom.ext fun _ => rfl
          right_inv := fun _ => RingHom.ext fun _ => rfl }
      exact Fintype.prod_equiv eEmb _ _ fun _ => rfl
    have h2 : ((Algebra.norm ℤ a : ℝ) : ℂ) = ∏ σ : K →+* ℂ, σ (a : K) := by
      simpa using h1
    have hfib : (∏ σ : K →+* ℂ, σ (a : K)) =
        ∏ w : InfinitePlace K, ∏ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => InfinitePlace.mk σ = w),
          σ (a : K) :=
      (Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    rw [hfib, InfinitePlace.prod_eq_prod_mul_prod] at h2
    have hreal_fac : ∀ w : {w : InfinitePlace K // IsReal w},
        (∏ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => InfinitePlace.mk σ = w.1), σ (a : K)) =
          ((mixedEmbedding K (a : K)).1 w : ℂ) := by
      intro w
      have hcard : (Finset.univ.filter (fun σ : K →+* ℂ => InfinitePlace.mk σ = w.1)).card = 1 := by
        rw [w.1.card_filter_mk_eq, mult_isReal w]
      obtain ⟨σ, hσ⟩ := Finset.card_eq_one.mp hcard
      have hmem : w.1.embedding ∈ Finset.univ.filter (fun τ : K →+* ℂ => InfinitePlace.mk τ = w.1) := by
        simp [InfinitePlace.mk_embedding]
      rw [hσ, Finset.mem_singleton] at hmem
      rw [hσ, Finset.prod_singleton, ← hmem]
      have hconj_eq : starRingEnd ℂ (w.1.embedding (a : K)) = w.1.embedding (a : K) := by
        have h := InfinitePlace.isReal_iff.mp w.2
        exact RingHom.congr_fun h (a : K)
      have him : (w.1.embedding (a : K)).im = 0 := by
        have := congrArg Complex.im hconj_eq
        simp only [Complex.conj_im] at this
        linarith
      apply Complex.ext
      · rfl
      · simp [him]
    have hcmplx_fac : ∀ w : {w : InfinitePlace K // IsComplex w},
        (∏ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => InfinitePlace.mk σ = w.1), σ (a : K)) =
          ((‖(mixedEmbedding K (a : K)).2 w‖ ^ 2 : ℝ) : ℂ) := by
      intro w
      let σbar : K →+* ℂ := (starRingEnd ℂ).comp w.1.embedding
      have hne : w.1.embedding ≠ σbar := by
        intro heq
        exact (not_isReal_iff_isComplex.mpr w.2) (InfinitePlace.isReal_iff.mpr heq.symm)
      have hmk_bar : InfinitePlace.mk σbar = w.1 := by
        apply InfinitePlace.ext
        intro z
        change ‖starRingEnd ℂ (w.1.embedding z)‖ = w.1 z
        rw [Complex.norm_conj, InfinitePlace.norm_embedding_eq]
      have hsub : {w.1.embedding, σbar} ⊆
          Finset.univ.filter (fun τ : K →+* ℂ => InfinitePlace.mk τ = w.1) := by
        intro τ hτ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hτ with rfl | rfl
        · exact InfinitePlace.mk_embedding w.1
        · exact hmk_bar
      have hcard : (Finset.univ.filter (fun τ : K →+* ℂ => InfinitePlace.mk τ = w.1)).card = 2 := by
        rw [w.1.card_filter_mk_eq, mult_isComplex w]
      have heq : Finset.univ.filter (fun τ : K →+* ℂ => InfinitePlace.mk τ = w.1) =
          {w.1.embedding, σbar} :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne])).symm
      rw [heq, Finset.prod_pair hne]
      change w.1.embedding (a : K) * starRingEnd ℂ (w.1.embedding (a : K)) = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rfl
    have hprod_cmplx :
        (∏ w : {w : InfinitePlace K // IsComplex w},
          ∏ σ ∈ Finset.univ.filter (fun τ : K →+* ℂ => InfinitePlace.mk τ = w.1), σ (a : K)) =
        ∏ w : {w : InfinitePlace K // IsComplex w}, ((‖(mixedEmbedding K (a : K)).2 w‖ ^ 2 : ℝ) : ℂ) :=
      Finset.prod_congr rfl fun w _ => hcmplx_fac w
    rw [hprod_cmplx] at h2
    have h2' : ((Algebra.norm ℤ a : ℝ) : ℂ) =
        (((∏ w : {w : InfinitePlace K // IsReal w}, (mixedEmbedding K (a : K)).1 w) *
          (∏ w : {w : InfinitePlace K // IsComplex w}, ‖(mixedEmbedding K (a : K)).2 w‖ ^ 2) : ℝ) : ℂ) := by
      rw [h2]
      push_cast
      congr 1
      refine Finset.prod_congr rfl fun w _ => hreal_fac w
    exact Complex.ofReal_injective h2'
  rw [hnorm_prod, ← mul_assoc]
  have hreal_pos : 0 < (orthantProdSign K ε : ℝ) *
      ∏ w : {w : InfinitePlace K // IsReal w}, (mixedEmbedding K (a : K)).1 w := by
    unfold orthantProdSign
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun w _ => ?_
    have hwx : 0 < orthantSign (ε w) * x.1 w := hx.2 w
    have htxw : (mixedEmbedding K (a : K)).1 w = t * x.1 w := by
      have := congrArg (fun z : mixedSpace K => z.1 w) htx
      simpa using this.symm
    rw [htxw]
    have hsign : (if ε w then (1 : ℝ) else -1) = orthantSign (ε w) := by
      cases ε w <;> simp [orthantSign]
    rw [hsign]
    have : orthantSign (ε w) * (t * x.1 w) = t * (orthantSign (ε w) * x.1 w) := by ring
    rw [this]
    exact mul_pos ht hwx
  have hcmplx_pos : 0 < ∏ w : {w : InfinitePlace K // IsComplex w},
      ‖(mixedEmbedding K (a : K)).2 w‖ ^ 2 := by
    refine Finset.prod_pos fun w _ => ?_
    have hpos : 0 < normAtPlace w.1 (mixedEmbedding K (a : K)) := by
      rw [normAtPlace_apply]
      exact InfinitePlace.pos_iff.mpr ha0
    rw [normAtPlace_apply_of_isComplex w.2] at hpos
    positivity
  exact mul_pos hreal_pos hcmplx_pos

/-- Helper lemma expressing the weighted ideal-class count in terms of shifted orthant lattice
counts over `J / M J ≃ 𝓞 K ⧸ M 𝓞 K`. -/
private lemma idealSum_class_ident {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (C : ClassGroup (𝓞 K)) (J : (Ideal (𝓞 K))⁰)
    (hJmk : ClassGroup.mk0 J = C⁻¹)
    (hJcop : IsCoprime J.1 (Ideal.span {(M : 𝓞 K)}))
    (hJabsCop : Nat.Coprime (Ideal.absNorm J.1) M)
    (rep : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)}) → J.1)
    (hrep : ∀ q, Ideal.Quotient.mk (Ideal.span {(M : 𝓞 K)}) (rep q).1 = q)
    [Fintype (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})]
    {x : ℝ} (_hx : 0 ≤ x) :
    ((torsionOrder K : ℝ) : ℂ) *
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊,
        χ n * (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n ∧
          ClassGroup.mk0 I = C} : ℂ)) =
    ∑ ε : OrthantType K, ∑ q : 𝓞 K ⧸ Ideal.span {(M : 𝓞 K)},
      (χ (orthantProdSign K ε) * (χ (Ideal.absNorm J.1))⁻¹ * χ (normMod K M q)) *
        (Nat.card {y : J.1 // mixedEmbedding K (((rep q).1 : K) + (M : K) * (y.1 : K)) ∈
          ((Real.exp x * (Ideal.absNorm J.1 : ℝ)) ^ (Module.finrank ℚ K : ℝ)⁻¹) •
            normLeOneOrthant K ε} : ℂ) := by
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hM_pos : 0 < M := NeZero.pos M
  let I₀ : Ideal (𝓞 K) := Ideal.span {(M : 𝓞 K)}
  let Q := 𝓞 K ⧸ I₀
  have hJnorm_pos : 0 < Ideal.absNorm J.1 := Ideal.absNorm_pos_of_nonZeroDivisors J
  have hJunit : IsUnit (Ideal.absNorm J.1 : ZMod M) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hJabsCop
  have hdecomp : ∀ a : J.1, ∃! p : Q × J.1, a.1 = (rep p.1).1 + (M : 𝓞 K) * p.2.1 := by
    intro a
    let q : Q := Ideal.Quotient.mk I₀ a.1
    have hdiff_I₀ : a.1 - (rep q).1 ∈ I₀ := by rw [← Ideal.Quotient.eq, hrep q]
    have hdiff_J : a.1 - (rep q).1 ∈ J.1 := J.1.sub_mem a.2 (rep q).2
    have hdiff_inf : a.1 - (rep q).1 ∈ J.1 ⊓ I₀ := ⟨hdiff_J, hdiff_I₀⟩
    rw [← Ideal.mul_eq_inf_of_isCoprime hJcop, mul_comm] at hdiff_inf
    have hy_mem : ∃ y ∈ J.1, a.1 - (rep q).1 = (M : 𝓞 K) * y := by
      have hle : I₀ * J.1 ≤ Submodule.map (LinearMap.mulLeft (𝓞 K) (M : 𝓞 K)) J.1 := by
        rw [Ideal.mul_le]
        intro r hr s hs
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
        exact ⟨c * s, J.1.mul_mem_left c hs, by simp [mul_assoc]⟩
      obtain ⟨y, hyJ, hy⟩ := hle hdiff_inf
      exact ⟨y, hyJ, hy.symm⟩
    obtain ⟨y, hyJ, hy_eq⟩ := hy_mem
    refine ⟨(q, ⟨y, hyJ⟩), by linear_combination hy_eq, ?_⟩
    rintro ⟨q', y'⟩ heq
    have hq' : q' = q := by
      have := congrArg (Ideal.Quotient.mk I₀) heq
      rw [map_add, map_mul, hrep q'] at this
      have hM0' : Ideal.Quotient.mk I₀ (M : 𝓞 K) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      rw [hM0', zero_mul, add_zero] at this
      exact this.symm
    subst hq'
    have hy' : (M : 𝓞 K) * y'.1 = (M : 𝓞 K) * y := by linear_combination -heq + hy_eq
    have hy_eq' : y'.1 = y := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hM_pos.ne') hy'
    exact Prod.ext rfl (Subtype.ext hy_eq')
  let X : ℝ := Real.exp x
  have hX_pos : 0 < X := Real.exp_pos x
  let t : ℝ := (X * (Ideal.absNorm J.1 : ℝ)) ^ (d : ℝ)⁻¹
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (mul_pos hX_pos (Nat.cast_pos.mpr hJnorm_pos)) _
  have ht_pow : t ^ d = X * (Ideal.absNorm J.1 : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne'), Real.rpow_one]
  have hlhs_n : ∀ n : ℕ, 1 ≤ n →
      (torsionOrder K : ℕ) *
        Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n ∧ ClassGroup.mk0 I = C} =
      Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) =
        (n * Ideal.absNorm J.1 : ℕ)} := by
    intro n _
    rw [mul_comm, torsionOrder, ← Nat.card_prod]
    refine Nat.card_congr ?_
    let e1a : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n ∧ ClassGroup.mk0 I = C} ≃
        {I : {x : (Ideal (𝓞 K))⁰ // J ∣ x} //
          I.1.1.IsPrincipal ∧ Ideal.absNorm I.1.1 = n * Ideal.absNorm J.1} :=
      (Equiv.dvd J).subtypeEquiv fun I => by
        rw [Equiv.dvd_apply]
        have hJI : (J * I).1.IsPrincipal ↔ ClassGroup.mk0 (J * I) = 1 :=
          (ClassGroup.mk0_eq_one_iff (SetLike.coe_mem (J * I))).symm
        rw [hJI, map_mul, hJmk, inv_mul_eq_one, Submonoid.coe_mul, map_mul,
          mul_comm (Ideal.absNorm J.1)]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, by rw [h1]⟩,
          fun ⟨h1, h2⟩ => ⟨mul_right_cancel₀ hJnorm_pos.ne' h2, h1.symm⟩⟩
    let e1 : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n ∧ ClassGroup.mk0 I = C} ≃
        {I : (Ideal (𝓞 K))⁰ // J.1 ∣ I.1 ∧ I.1.IsPrincipal ∧
          Ideal.absNorm I.1 = n * Ideal.absNorm J.1} :=
      (e1a.trans (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun I : (Ideal (𝓞 K))⁰ => J ∣ I)
        (fun I : (Ideal (𝓞 K))⁰ => I.1.IsPrincipal ∧ Ideal.absNorm I.1 = n * Ideal.absNorm J.1))).trans
        (Equiv.subtypeEquivRight fun I => by simp only [← nonZeroDivisors_dvd_iff_dvd_coe])
    exact (Equiv.prodCongrLeft (fun _ => e1)).trans (idealSetEquivNorm K J (n * Ideal.absNorm J.1)).symm
  have hcard_all : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊,
      ((torsionOrder K : ℝ) : ℂ) * (χ n * (Nat.card {I : (Ideal (𝓞 K))⁰ //
        Ideal.absNorm I.1 = n ∧ ClassGroup.mk0 I = C} : ℂ)) =
      χ n * (Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) =
        (n * Ideal.absNorm J.1 : ℕ)} : ℂ) := by
    intro n hn
    rw [mul_left_comm]
    congr 1
    exact_mod_cast hlhs_n n (Finset.mem_Icc.mp hn).1
  rw [Finset.mul_sum, Finset.sum_congr rfl hcard_all]
  have hcone_scale : ∀ z : mixedSpace K,
      z ∈ t • normLeOne K ↔ z ∈ fundamentalCone K ∧ mixedEmbedding.norm z ≤ X * (Ideal.absNorm J.1 : ℝ) := by
    intro z
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht_pos.ne', mem_normLeOne,
      fundamentalCone.smul_mem_iff_mem (inv_pos.mpr ht_pos).ne',
      mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr ht_pos), inv_pow,
      inv_mul_le_iff₀ (pow_pos ht_pos _), mul_one, ht_pow]
  let A := {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ X * (Ideal.absNorm J.1 : ℝ)}
  have hA_fin : Finite A := by
    have hfib_fin : ∀ m : ℕ, {a : idealSet K J | mixedEmbedding.norm (a : mixedSpace K) = m}.Finite := by
      intro m
      have hfin_le : Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 ≤ m} :=
        (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) m).to_subtype
      have hsub_fin : Finite {I : (Ideal (𝓞 K))⁰ // J.1 ∣ I.1 ∧ I.1.IsPrincipal ∧ Ideal.absNorm I.1 = m} :=
        Finite.of_injective
          (f := fun I : {I : (Ideal (𝓞 K))⁰ // J.1 ∣ I.1 ∧ I.1.IsPrincipal ∧ Ideal.absNorm I.1 = m} =>
            (⟨I.1, I.2.2.2.le⟩ : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 ≤ m}))
          (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
      have : Finite {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) = m} :=
        Finite.of_equiv _ (idealSetEquivNorm K J m).symm
      exact Set.finite_coe_iff.mp this
    have hset_fin : {a : idealSet K J | mixedEmbedding.norm (a : mixedSpace K) ≤ X * (Ideal.absNorm J.1 : ℝ)}.Finite := by
      refine ((Finset.finite_toSet (Finset.Iic ⌊X * (Ideal.absNorm J.1 : ℝ)⌋₊)).biUnion
        (fun m _ => hfib_fin m)).subset ?_
      intro a ha
      refine Set.mem_biUnion ?_ (intNorm_idealSetEquiv_apply a).symm
      rw [Finset.mem_coe, Finset.mem_Iic, Nat.le_floor_iff (by positivity), intNorm_idealSetEquiv_apply]
      exact ha
    exact hset_fin.to_subtype
  have : Fintype A := Fintype.ofFinite A
  have hJ_fin_orth : ∀ (ε : OrthantType K) (q : Q),
      {y : J.1 | mixedEmbedding K (((rep q).1 : K) + (M : K) * (y.1 : K)) ∈
        t • normLeOneOrthant K ε}.Finite := by
    intro ε q
    refine Set.Finite.of_finite_image (f := fun y : J.1 =>
        mixedEmbedding K (((rep q).1 : K) + (M : K) * (y.1 : K))) ?_ ?_
    · refine (Set.finite_range (fun a : A => (a.1 : mixedSpace K))).subset ?_
      rintro z ⟨y, hy, rfl⟩
      have hmem_cone : mixedEmbedding K (((rep q).1 : K) + (M : K) * (y.1 : K)) ∈ t • normLeOne K :=
        (Set.smul_set_mono Set.inter_subset_left) hy
      obtain ⟨hfc, hle⟩ := (hcone_scale _).mp hmem_cone
      have ha_J : (rep q).1 + (M : 𝓞 K) * y.1 ∈ J.1 :=
        J.1.add_mem (rep q).2 (J.1.mul_mem_left _ y.2)
      have hme_eq : mixedEmbedding K (((rep q).1 + (M : 𝓞 K) * y.1 : 𝓞 K) : K) =
          mixedEmbedding K (((rep q).1 : K) + (M : K) * (y.1 : K)) := by
        simp [map_add, map_mul]
      exact ⟨⟨⟨_, mem_idealSet.mpr ⟨hfc, _, ha_J, hme_eq⟩⟩, hle⟩, rfl⟩
    · intro y₁ _ y₂ _ heq
      have h1 := (mixedEmbedding K).injective heq
      have h2 : (M : K) * (y₁.1 : K) = (M : K) * (y₂.1 : K) := add_left_cancel h1
      have h3 : (y₁.1 : K) = (y₂.1 : K) := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hM_pos.ne') h2
      exact Subtype.ext (RingOfIntegers.coe_injective h3)
  have ha_dvd : ∀ a : A, Ideal.absNorm J.1 ∣ intNorm (idealSetEquiv K J a.1).1 := by
    intro a
    let m := intNorm (idealSetEquiv K J a.1).1
    have hm : mixedEmbedding.norm (a.1 : mixedSpace K) = m := (intNorm_idealSetEquiv_apply a.1).symm
    let I := (idealSetEquivNorm K J m ⟨a.1, hm⟩).1
    have h1 := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp I.2.1)
    rwa [I.2.2.2] at h1
  have ha_pos : ∀ a : A, 0 < intNorm (idealSetEquiv K J a.1).1 := by
    intro a
    have hnz : mixedEmbedding.norm (a.1 : mixedSpace K) ≠ 0 := a.1.2.1.2
    rw [← intNorm_idealSetEquiv_apply] at hnz
    exact Nat.pos_of_ne_zero (by exact_mod_cast hnz)
  have ha_mem_Icc : ∀ a : A, intNorm (idealSetEquiv K J a.1).1 / Ideal.absNorm J.1 ∈
      Finset.Icc 1 ⌊X⌋₊ := by
    intro a
    rw [Finset.mem_Icc]
    have hd := ha_dvd a
    have hp := ha_pos a
    have hmul : (intNorm (idealSetEquiv K J a.1).1 / Ideal.absNorm J.1) * Ideal.absNorm J.1 =
        intNorm (idealSetEquiv K J a.1).1 := Nat.div_mul_cancel hd
    constructor
    · exact Nat.div_pos (Nat.le_of_dvd hp hd) hJnorm_pos
    · rw [Nat.le_floor_iff hX_pos.le]
      have hle : (intNorm (idealSetEquiv K J a.1).1 : ℝ) ≤ X * (Ideal.absNorm J.1 : ℝ) := by
        rw [intNorm_idealSetEquiv_apply]; exact a.2
      rw [← hmul, Nat.cast_mul] at hle
      exact le_of_mul_le_mul_right hle (Nat.cast_pos.mpr hJnorm_pos)
  have hlhs_eq_A :
      (∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        χ n * (Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) =
          (n * Ideal.absNorm J.1 : ℕ)} : ℂ)) =
      ∑ a : A, χ (intNorm (idealSetEquiv K J a.1).1 / Ideal.absNorm J.1) := by
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : A =>
        intNorm (idealSetEquiv K J a.1).1 / Ideal.absNorm J.1)
        (fun a _ => ha_mem_Icc a)]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hcongr : (∑ a ∈ Finset.univ.filter (fun a : A =>
        intNorm (idealSetEquiv K J a.1).1 / Ideal.absNorm J.1 = n),
        χ (intNorm (idealSetEquiv K J a.1).1 / Ideal.absNorm J.1)) =
        χ n * ((Finset.univ.filter (fun a : A =>
          intNorm (idealSetEquiv K J a.1).1 / Ideal.absNorm J.1 = n)).card : ℂ) := by
      rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2]),
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hcongr]
    congr 1
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    congr 1
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨a, ha⟩ => ⟨a.1, by
          have hq := (Finset.mem_filter.mp ha).2
          rw [← intNorm_idealSetEquiv_apply, ← Nat.div_mul_cancel (ha_dvd a), hq]⟩
        invFun := fun ⟨a, ha⟩ =>
          ⟨⟨a, by
            rw [ha]
            have hn_le : (n : ℝ) ≤ X := (Nat.le_floor_iff hX_pos.le).mp (Finset.mem_Icc.mp hn).2
            push_cast
            exact mul_le_mul_of_nonneg_right hn_le (Nat.cast_nonneg _)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have h1 : (intNorm (idealSetEquiv K J a).1 : ℝ) = ((n * Ideal.absNorm J.1 : ℕ) : ℝ) := by
                rw [intNorm_idealSetEquiv_apply, ha]
              have h2 : intNorm (idealSetEquiv K J a).1 = n * Ideal.absNorm J.1 := by
                exact_mod_cast h1
              rw [h2, Nat.mul_div_cancel _ hJnorm_pos]⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [hlhs_eq_A]
  let Y (ε : OrthantType K) (q : Q) :=
    {y : J.1 // mixedEmbedding K (((rep q).1 : K) + (M : K) * (y.1 : K)) ∈ t • normLeOneOrthant K ε}
  let hFY : ∀ ε q, Fintype (Y ε q) := fun ε q => @Fintype.ofFinite _ (hJ_fin_orth ε q).to_subtype
  let toA (ε : OrthantType K) (q : Q) (y : Y ε q) : A :=
    ⟨⟨mixedEmbedding K (((rep q).1 : K) + (M : K) * (y.1.1 : K)), by
      have hmem_cone : mixedEmbedding K (((rep q).1 : K) + (M : K) * (y.1.1 : K)) ∈ t • normLeOne K :=
        (Set.smul_set_mono Set.inter_subset_left) y.2
      refine mem_idealSet.mpr ⟨((hcone_scale _).mp hmem_cone).1,
        (rep q).1 + (M : 𝓞 K) * y.1.1, J.1.add_mem (rep q).2 (J.1.mul_mem_left _ y.1.2), ?_⟩
      simp [map_add, map_mul]⟩,
      ((hcone_scale _).mp ((Set.smul_set_mono Set.inter_subset_left) y.2)).2⟩
  have hbi_eq : (∑ ε : OrthantType K, ∑ q : Q,
      (χ (orthantProdSign K ε) * (χ (Ideal.absNorm J.1))⁻¹ * χ (normMod K M q)) *
        (Nat.card (Y ε q) : ℂ)) =
      ∑ p : (Σ (ε : OrthantType K) (q : Q), Y ε q),
        χ (intNorm (idealSetEquiv K J (toA p.1 p.2.1 p.2.2).1).1 / Ideal.absNorm J.1) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Nat.card_eq_fintype_card, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const]
    refine Finset.sum_congr rfl fun y _ => ?_
    let a_el : 𝓞 K := (rep q).1 + (M : 𝓞 K) * y.1.1
    have hme_a : mixedEmbedding K (a_el : K) = ((toA ε q y).1 : mixedSpace K) := by
      simp [a_el, toA, map_add, map_mul]
    have hnorm_a : intNorm (idealSetEquiv K J (toA ε q y).1).1 = (Algebra.norm ℤ a_el).natAbs := by
      have h1 : (intNorm (idealSetEquiv K J (toA ε q y).1).1 : ℝ) =
          mixedEmbedding.norm (mixedEmbedding K (a_el : K)) := by
        rw [intNorm_idealSetEquiv_apply, hme_a]
      rw [mixedEmbedding.norm_eq_norm, ← Algebra.coe_norm_int, ← Int.cast_abs,
        Int.abs_eq_natAbs, Rat.cast_intCast, Int.cast_natCast] at h1
      exact_mod_cast h1
    have hchi_J_ne : χ (Ideal.absNorm J.1) ≠ 0 := by
      have h1 : χ (Ideal.absNorm J.1 : ZMod M) * χ (hJunit.unit⁻¹ : (ZMod M)ˣ) = 1 := by
        rw [← map_mul]
        have hu : (Ideal.absNorm J.1 : ZMod M) * ((hJunit.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
          change (hJunit.unit : ZMod M) * ((hJunit.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [hu, map_one]
      exact left_ne_zero_of_mul_eq_one h1
    have hchi_mul : χ (intNorm (idealSetEquiv K J (toA ε q y).1).1 / Ideal.absNorm J.1) *
        χ (Ideal.absNorm J.1) = χ (intNorm (idealSetEquiv K J (toA ε q y).1).1) := by
      rw [← map_mul, ← Nat.cast_mul, Nat.div_mul_cancel (ha_dvd (toA ε q y))]
    have hmod_a : ((Algebra.norm ℤ a_el).natAbs : ZMod M) =
        (orthantProdSign K ε : ZMod M) * normMod K M q := by
      have hsign := natAbs_norm_eq_on_orthant K ht_pos (a := a_el) (by
        simpa [a_el, map_add, map_mul] using y.2)
      have h1 := congrArg (Int.cast : ℤ → ZMod M) hsign
      rw [Int.cast_natCast, Int.cast_mul] at h1
      rw [h1, ← normMod_mk K M a_el]
      congr 2
      dsimp [a_el]
      rw [map_add, map_mul, hrep q]
      have hM0' : Ideal.Quotient.mk I₀ (M : 𝓞 K) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      rw [hM0', zero_mul, add_zero]
    have hchi_nat : χ (intNorm (idealSetEquiv K J (toA ε q y).1).1) =
        χ (orthantProdSign K ε) * χ (normMod K M q) := by
      rw [hnorm_a, hmod_a, map_mul]
    calc χ (orthantProdSign K ε) * (χ (Ideal.absNorm J.1))⁻¹ * χ (normMod K M q)
        = (χ (orthantProdSign K ε) * χ (normMod K M q)) * (χ (Ideal.absNorm J.1))⁻¹ := by ring
      _ = χ (intNorm (idealSetEquiv K J (toA ε q y).1).1) * (χ (Ideal.absNorm J.1))⁻¹ := by
          rw [← hchi_nat]
      _ = χ (intNorm (idealSetEquiv K J (toA ε q y).1).1 / Ideal.absNorm J.1) := by
          rw [← hchi_mul, mul_inv_cancel_right₀ hchi_J_ne]
  rw [hbi_eq]
  symm
  refine Fintype.sum_bijective (fun p : (Σ (ε : OrthantType K) (q : Q), Y ε q) =>
      toA p.1 p.2.1 p.2.2) ?_ _ _ fun _ => rfl
  constructor
  · rintro ⟨ε₁, q₁, y₁⟩ ⟨ε₂, q₂, y₂⟩ heq
    have hme : mixedEmbedding K (((rep q₁).1 : K) + (M : K) * (y₁.1.1 : K)) =
        mixedEmbedding K (((rep q₂).1 : K) + (M : K) * (y₂.1.1 : K)) :=
      congrArg (fun a : A => (a.1 : mixedSpace K)) heq
    have hε : ε₁ = ε₂ := by
      by_contra hne
      have hdisj : Disjoint (t • normLeOneOrthant K ε₁) (t • normLeOneOrthant K ε₂) := by
        rw [Set.disjoint_left]
        rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hxx⟩
        have : x₁ = x₂ := smul_right_injective _ ht_pos.ne' hxx.symm
        exact Set.disjoint_left.mp (normLeOneOrthant_disjoint K hne) hx₁ (this ▸ hx₂)
      exact Set.disjoint_left.mp hdisj y₁.2 (hme ▸ y₂.2)
    subst hε
    have ha_eq : (rep q₁).1 + (M : 𝓞 K) * y₁.1.1 = (rep q₂).1 + (M : 𝓞 K) * y₂.1.1 := by
      apply RingOfIntegers.coe_injective
      have h := (mixedEmbedding K).injective hme
      simpa [map_add, map_mul] using h
    obtain ⟨_, _, huniq⟩ := hdecomp ⟨(rep q₁).1 + (M : 𝓞 K) * y₁.1.1,
      J.1.add_mem (rep q₁).2 (J.1.mul_mem_left _ y₁.1.2)⟩
    have h1 : (q₁, y₁.1) = (q₂, y₂.1) :=
      (huniq (q₁, y₁.1) rfl).trans (huniq (q₂, y₂.1) ha_eq).symm
    have hq : q₁ = q₂ := congrArg Prod.fst h1
    subst hq
    have hy : y₁.1 = y₂.1 := congrArg Prod.snd h1
    have hy' : y₁ = y₂ := Subtype.ext hy
    rw [hy']
  · intro a
    have ha_mem : (a.1 : mixedSpace K) ∈ t • normLeOne K :=
      (hcone_scale _).mpr ⟨a.1.2.1, a.2⟩
    obtain ⟨x, hx, htx⟩ := Set.mem_smul_set.mp ha_mem
    rw [← iUnion_normLeOneOrthant K] at hx
    obtain ⟨ε, hε⟩ := Set.mem_iUnion.mp hx
    obtain ⟨_, ⟨r0, hr0J, hr0_eq⟩⟩ := mem_idealSet.mp a.1.2
    obtain ⟨⟨q, y⟩, hqy, _⟩ := hdecomp ⟨r0, hr0J⟩
    have hme_eq : mixedEmbedding K (((rep q).1 : K) + (M : K) * (y.1 : K)) = (a.1 : mixedSpace K) := by
      rw [← hr0_eq]
      congr 1
      have := congrArg (fun u : 𝓞 K => (u : K)) hqy
      simpa [map_add, map_mul] using this.symm
    refine ⟨⟨ε, q, ⟨y, hme_eq.symm ▸ ⟨x, hε, htx⟩⟩⟩, ?_⟩
    exact Subtype.ext (Subtype.ext hme_eq)

/-- **Stage 1 Main Theorem (combined):** Quantitative ideal counting in norm residue classes
weighted by any Dirichlet character `χ mod M`, for `M = 1` or `M` prime unramified in `K`. -/
private theorem idealSum_character_asymp {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ (M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K))
    (χ : DirichletCharacter ℂ M) :
    ∃ (κ : ℝ) (C : ℝ),
      (χ = 1 → 0 < κ) ∧ (χ ≠ 1 → κ = 0) ∧ 0 < C ∧
      ∀ x : ℝ, 0 ≤ x →
        ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, χ n * (idealCount K n : ℂ)) -
          (κ : ℂ) * (Real.exp x : ℂ)‖ ≤ C * Real.exp ((1 - 1 / (Module.finrank ℚ K : ℝ)) * x) := by
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hM_pos : 0 < M := NeZero.pos M
  let I₀ : Ideal (𝓞 K) := Ideal.span {(M : 𝓞 K)}
  let Q := 𝓞 K ⧸ I₀
  have hQ_fin : Finite Q := by
    apply Nat.finite_of_card_ne_zero
    change Ideal.absNorm I₀ ≠ 0
    exact (Ideal.absNorm_pos_of_nonZeroDivisors ⟨I₀, mem_nonZeroDivisors_of_ne_zero
      (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hM_pos.ne'))⟩).ne'
  have : Fintype Q := Fintype.ofFinite Q
  let charSum : ℂ := ∑ q : Q, χ (normMod K M q)
  have hcharSum_one : χ = 1 → ∃ r : ℝ, 0 < r ∧ charSum = (r : ℂ) := by
    intro hχ1
    subst hχ1
    rcases hM with rfl | ⟨hMp, hunram⟩
    · refine ⟨(Fintype.card Q : ℝ), Nat.cast_pos.mpr Fintype.card_pos, ?_⟩
      dsimp [charSum]
      have h1 : ∀ q : Q, (1 : DirichletCharacter ℂ 1) (normMod K 1 q) = 1 := fun q => by
        rw [Subsingleton.elim (normMod K 1 q) 1, map_one]
      simp [h1]
    · obtain ⟨hunit_iff, _⟩ := normMod_units_surjective K hMp hunram
      refine ⟨(Fintype.card Qˣ : ℝ), Nat.cast_pos.mpr Fintype.card_pos, ?_⟩
      dsimp [charSum]
      have hterm : ∀ q : Q, (1 : DirichletCharacter ℂ M) (normMod K M q) =
          if IsUnit q then (1 : ℂ) else 0 := by
        intro q
        by_cases hu : IsUnit q
        · rw [ite_eq_left hu]
          exact MulChar.one_apply ((hunit_iff q).mpr hu)
        · rw [ite_eq_right hu]
          exact MulChar.map_nonunit _ (mt (hunit_iff q).mp hu)
      simp_rw [hterm, Finset.sum_boole]
      congr 1
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨q, hq⟩ => ((Finset.mem_filter.mp hq).2).unit
          invFun := fun u => ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩⟩
          left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
          right_inv := fun u => Units.ext rfl }
  have hcharSum_ne : χ ≠ 1 → charSum = 0 := by
    intro hχne
    rcases hM with rfl | ⟨hMp, hunram⟩
    · exfalso
      apply hχne
      ext a
      have ha : (a : ZMod 1) = 1 := Subsingleton.elim _ 1
      rw [ha, map_one, map_one]
    · obtain ⟨_, hsurj⟩ := normMod_units_surjective K hMp hunram
      have hex_a : ∃ a : (ZMod M)ˣ, χ a ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hχne
        ext x
        rw [hall x, MulChar.one_apply x.isUnit]
      obtain ⟨a, ha⟩ := hex_a
      obtain ⟨u₀, hu₀⟩ := hsurj a
      have hu₀_ne : χ (normMod K M u₀.1) ≠ 1 := by
        have : normMod K M u₀.1 = (a : ZMod M) := congrArg Units.val hu₀
        rwa [this]
      refine eq_zero_of_mul_eq_self_left hu₀_ne ?_
      dsimp [charSum]
      rw [Finset.mul_sum]
      have hterm : ∀ q : Q, χ (normMod K M u₀.1) * χ (normMod K M q) =
          χ (normMod K M (u₀.1 * q)) := fun q => by
        rw [map_mul, map_mul]
      simp_rw [hterm]
      refine Fintype.sum_bijective (fun q : Q => u₀.1 * q)
        (Units.mulLeft_bijective u₀) _ _ fun _ => rfl
  -- Extract single ideal-class asymptotic to keep elaboration fast and avoid duplication
  have hclass : ∀ C : ClassGroup (𝓞 K),
      ∃ (κC : ℝ) (CC : ℝ), (χ = 1 → 0 < κC) ∧ (χ ≠ 1 → κC = 0) ∧ 0 ≤ CC ∧
        ∀ x : ℝ, 0 ≤ x →
          ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊,
              χ n * (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n ∧
                ClassGroup.mk0 I = C} : ℂ)) -
            (κC : ℂ) * (Real.exp x : ℂ)‖ ≤
            CC * Real.exp ((1 - 1 / (d : ℝ)) * x) := by
    intro C
    obtain ⟨J, hJmk, hJcop, hJabsCop⟩ := exists_ideal_mk0_coprime K C⁻¹ M hM_pos
    obtain ⟨vol, Clat, hvol_pos, hClat_nn, hlat⟩ := card_idealLattice_orthant_asymp K J M hM_pos
    have hJnorm_pos : 0 < Ideal.absNorm J.1 := Ideal.absNorm_pos_of_nonZeroDivisors J
    have hJunit : IsUnit (Ideal.absNorm J.1 : ZMod M) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hJabsCop
    have hcoset_ex : ∀ q : Q, ∃ r : J.1, Ideal.Quotient.mk I₀ r.1 = q := by
      intro q
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hsup : J.1 ⊔ I₀ = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hJcop
      have hmem : a ∈ J.1 ⊔ I₀ := hsup ▸ Submodule.mem_top
      obtain ⟨r, hr, b, hb, hrba⟩ := Submodule.mem_sup.mp hmem
      refine ⟨⟨r, hr⟩, ?_⟩
      rw [Ideal.Quotient.eq]
      have : r - a = -b := by linear_combination hrba
      rw [this]
      exact I₀.neg_mem hb
    choose rep hrep using hcoset_ex
    have hsum_ident := fun (x : ℝ) (hx : 0 ≤ x) => by
      have h := idealSum_class_ident K χ C J hJmk hJcop hJabsCop rep hrep hx
      rwa [Complex.ofReal_natCast] at h
    let Vtot : ℝ := ∑ ε : OrthantType K, vol ε
    have hVtot_pos : 0 < Vtot := hvol_pos
    have htor_pos : (0 : ℝ) < (torsionOrder K : ℝ) := Nat.cast_pos.mpr (torsionOrder_pos K)
    let CC : ℝ := (Fintype.card (OrthantType K) : ℝ) * (Fintype.card Q : ℝ) *
      Clat * (Ideal.absNorm J.1 : ℝ) ^ (1 - 1 / (d : ℝ)) / (torsionOrder K : ℝ)
    have hCC_nn' : 0 ≤ CC := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) hClat_nn) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) htor_pos.le
    -- Unified error estimate: for any `κC` whose main term matches the lattice-volume sum,
    -- the difference is bounded by `CC * exp ((1 - 1/d) x)`.
    have herr_of_main : ∀ (κC : ℝ),
        (∀ x : ℝ, 0 ≤ x →
          ((torsionOrder K : ℂ) * ((κC : ℂ) * (Real.exp x : ℂ))) =
          ∑ ε : OrthantType K, ∑ q : Q,
            (χ (orthantProdSign K ε) * (χ (Ideal.absNorm J.1))⁻¹ * χ (normMod K M q)) *
              ((vol ε * ((Real.exp x * (Ideal.absNorm J.1 : ℝ)) ^ (d : ℝ)⁻¹) ^ d : ℝ) : ℂ)) →
        ∀ x : ℝ, 0 ≤ x →
          ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊,
              χ n * (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n ∧
                ClassGroup.mk0 I = C} : ℂ)) -
            (κC : ℂ) * (Real.exp x : ℂ)‖ ≤
            CC * Real.exp ((1 - 1 / (d : ℝ)) * x) := by
      intro κC hmain x hx
      let t : ℝ := (Real.exp x * (Ideal.absNorm J.1 : ℝ)) ^ (d : ℝ)⁻¹
      have ht_ge1 : 1 ≤ t := Real.one_le_rpow
        (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hx) (by exact_mod_cast hJnorm_pos)) (by positivity)
      have ht_pow_m : t ^ (d - 1) = (Ideal.absNorm J.1 : ℝ) ^ (1 - 1 / (d : ℝ)) *
          Real.exp ((1 - 1 / (d : ℝ)) * x) := by
        have hdm : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) hd_pos
        have hexp : (d : ℝ)⁻¹ * ((d - 1 : ℕ) : ℝ) = 1 - 1 / (d : ℝ) := by
          rw [hdm]; field_simp
        dsimp [t]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hexp,
          Real.mul_rpow (Real.exp_pos x).le (Nat.cast_nonneg _), ← Real.exp_mul, mul_comm x]
        ring
      rw [← mul_le_mul_iff_right₀ htor_pos]
      have hnorm_mul : (torsionOrder K : ℝ) *
          ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊,
              χ n * (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n ∧
                ClassGroup.mk0 I = C} : ℂ)) - (κC : ℂ) * (Real.exp x : ℂ)‖ =
          ‖(torsionOrder K : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊,
              χ n * (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n ∧
                ClassGroup.mk0 I = C} : ℂ)) -
            (torsionOrder K : ℂ) * ((κC : ℂ) * (Real.exp x : ℂ))‖ := by
        rw [← Complex.norm_natCast, ← norm_mul, mul_sub]
      rw [hnorm_mul, hsum_ident x hx, hmain x hx, ← Finset.sum_sub_distrib]
      have hchi_le : ∀ (ε : OrthantType K) (q : Q),
          ‖χ (orthantProdSign K ε) * (χ (Ideal.absNorm J.1))⁻¹ * χ (normMod K M q)‖ ≤ 1 := by
        intro ε q
        rw [norm_mul, norm_mul, norm_inv]
        have h1 := DirichletCharacter.norm_le_one χ (orthantProdSign K ε)
        have h2 : ‖χ (Ideal.absNorm J.1)‖ = 1 := by
          have ha := DirichletCharacter.norm_le_one χ (Ideal.absNorm J.1)
          have hb := DirichletCharacter.norm_le_one χ (hJunit.unit⁻¹ : (ZMod M)ˣ)
          have hmul : ‖χ (Ideal.absNorm J.1)‖ * ‖χ (hJunit.unit⁻¹ : (ZMod M)ˣ)‖ = 1 := by
            rw [← norm_mul, ← map_mul]
            have hu : (Ideal.absNorm J.1 : ZMod M) * ((hJunit.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
              change (hJunit.unit : ZMod M) * ((hJunit.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
            rw [hu, map_one, norm_one]
          nlinarith [norm_nonneg (χ (Ideal.absNorm J.1)),
            norm_nonneg (χ (hJunit.unit⁻¹ : (ZMod M)ˣ))]
        have h3 := DirichletCharacter.norm_le_one χ (normMod K M q)
        rw [h2, inv_one, mul_one]
        exact (mul_le_mul h1 h3 (norm_nonneg _) zero_le_one).trans (by norm_num)
      calc ‖∑ ε : OrthantType K,
              ((∑ q : Q, (χ (orthantProdSign K ε) * (χ (Ideal.absNorm J.1))⁻¹ * χ (normMod K M q)) *
                (Nat.card {y : J.1 // mixedEmbedding K (((rep q).1 : K) + (M : K) * (y.1 : K)) ∈
                  t • normLeOneOrthant K ε} : ℂ)) -
               (∑ q : Q, (χ (orthantProdSign K ε) * (χ (Ideal.absNorm J.1))⁻¹ * χ (normMod K M q)) *
                ((vol ε * t ^ d : ℝ) : ℂ)))‖
          ≤ ∑ ε : OrthantType K, ∑ q : Q,
              ‖(χ (orthantProdSign K ε) * (χ (Ideal.absNorm J.1))⁻¹ * χ (normMod K M q)) *
                ((Nat.card {y : J.1 // mixedEmbedding K (((rep q).1 : K) + (M : K) * (y.1 : K)) ∈
                  t • normLeOneOrthant K ε} : ℂ) - ((vol ε * t ^ d : ℝ) : ℂ))‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ε _ => ?_)
            rw [← Finset.sum_sub_distrib]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
            rw [mul_sub]
        _ ≤ ∑ _ε : OrthantType K, ∑ _q : Q, Clat * t ^ (d - 1) := by
            refine Finset.sum_le_sum fun ε _ => Finset.sum_le_sum fun q _ => ?_
            rw [norm_mul]
            have hdiff_le : ‖(Nat.card {y : J.1 // mixedEmbedding K (((rep q).1 : K) + (M : K) * (y.1 : K)) ∈
                t • normLeOneOrthant K ε} : ℂ) - ((vol ε * t ^ d : ℝ) : ℂ)‖ ≤ Clat * t ^ (d - 1) := by
              rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              exact hlat ε (rep q) t ht_ge1
            calc _ ≤ 1 * (Clat * t ^ (d - 1)) :=
                  mul_le_mul (hchi_le ε q) hdiff_le (norm_nonneg _) zero_le_one
              _ = Clat * t ^ (d - 1) := one_mul _
        _ = (torsionOrder K : ℝ) * (CC * Real.exp ((1 - 1 / (d : ℝ)) * x)) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ht_pow_m, CC]
            field_simp [htor_pos.ne']
    by_cases hχ1 : χ = 1
    · obtain ⟨r, hr_pos, hchar_eq⟩ := hcharSum_one hχ1
      let κC : ℝ := (r * Vtot * (Ideal.absNorm J.1 : ℝ)) / (torsionOrder K : ℝ)
      have hκC_pos' : 0 < κC := div_pos (mul_pos (mul_pos hr_pos hVtot_pos)
        (Nat.cast_pos.mpr hJnorm_pos)) htor_pos
      refine ⟨κC, CC, fun _ => hκC_pos', fun h => (h hχ1).elim, hCC_nn', herr_of_main κC fun x hx => ?_⟩
      have ht_pow : ((Real.exp x * (Ideal.absNorm J.1 : ℝ)) ^ (d : ℝ)⁻¹) ^ d =
          Real.exp x * (Ideal.absNorm J.1 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne'), Real.rpow_one]
      have hchi_sign : ∀ ε : OrthantType K, χ (orthantProdSign K ε) = 1 := fun ε => by
        subst hχ1
        apply MulChar.one_apply
        have hsq : (orthantProdSign K ε : ZMod M) * (orthantProdSign K ε : ZMod M) = 1 := by
          rw [← Int.cast_mul, orthantProdSign_sq, Int.cast_one]
        exact isUnit_iff_exists_inv.mpr ⟨_, hsq⟩
      have hchi_J : χ (Ideal.absNorm J.1) = 1 := by
        subst hχ1; exact MulChar.one_apply hJunit
      simp_rw [hchi_sign, hchi_J, inv_one, one_mul, ← Finset.sum_mul, ht_pow]
      change _ = ∑ ε : OrthantType K, charSum * ((vol ε * (Real.exp x * (Ideal.absNorm J.1 : ℝ)) : ℝ) : ℂ)
      rw [← Finset.mul_sum, hchar_eq]
      have htor_c : (torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_pos K).ne'
      simp only [κC, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
        ← Finset.sum_mul, Vtot, Complex.ofReal_sum]
      field_simp [htor_c]
    · have hchar0 : charSum = 0 := hcharSum_ne hχ1
      refine ⟨0, CC, fun h => (hχ1 h).elim, fun _ => rfl, hCC_nn', herr_of_main 0 fun x _ => ?_⟩
      simp only [Complex.ofReal_zero, zero_mul, mul_zero]
      symm
      refine Finset.sum_eq_zero fun ε _ => ?_
      have hfact : (∑ q : Q,
          (χ (orthantProdSign K ε) * (χ (Ideal.absNorm J.1))⁻¹ * χ (normMod K M q)) *
            ((vol ε * ((Real.exp x * (Ideal.absNorm J.1 : ℝ)) ^ (d : ℝ)⁻¹) ^ d : ℝ) : ℂ)) =
          (χ (orthantProdSign K ε) * (χ (Ideal.absNorm J.1))⁻¹ *
            ((vol ε * ((Real.exp x * (Ideal.absNorm J.1 : ℝ)) ^ (d : ℝ)⁻¹) ^ d : ℝ) : ℂ)) *
            charSum := by
        dsimp [charSum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hfact, hchar0, mul_zero]
  -- Sum over all ideal classes `C : ClassGroup (𝓞 K)`!
  choose κC CC hκC_pos hκC_zero hCC_nn hCC_bd using hclass
  let κ : ℝ := ∑ C : ClassGroup (𝓞 K), κC C
  let Ctot : ℝ := (∑ C : ClassGroup (𝓞 K), CC C) + 1
  refine ⟨κ, Ctot, ?_, ?_, ?_, fun x hx => ?_⟩
  · intro hχ1
    exact Finset.sum_pos (fun C _ => hκC_pos C hχ1) Finset.univ_nonempty
  · intro hχne
    exact Finset.sum_eq_zero fun C _ => hκC_zero C hχne
  · have : 0 ≤ ∑ C : ClassGroup (𝓞 K), CC C := Finset.sum_nonneg fun C _ => hCC_nn C
    linarith
  · have hsplit_count : ∀ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊,
        (idealCount K n : ℂ) = ∑ C : ClassGroup (𝓞 K),
          (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n ∧ ClassGroup.mk0 I = C} : ℂ) := by
      intro n hn
      rw [idealCount_eq_card_pos K (Finset.mem_Icc.mp hn).1]
      have : Fintype {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n} := by
        have hfin_le : Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 ≤ n} :=
          (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) n).to_subtype
        exact @Fintype.ofFinite _ (Finite.of_injective
          (f := fun I : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n} =>
            (⟨I.1, I.2.le⟩ : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 ≤ n}))
          (fun _ _ h => Subtype.ext (Subtype.mk.inj h)))
      have hcard_sum : Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n} =
          ∑ C : ClassGroup (𝓞 K),
            Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n ∧ ClassGroup.mk0 I = C} := by
        rw [Nat.card_eq_fintype_card, Fintype.card,
          Finset.card_eq_sum_card_fiberwise (f := fun I : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n} =>
            ClassGroup.mk0 I.1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
        refine Nat.card_congr ?_
        exact
          { toFun := fun ⟨⟨I, hI⟩, hC⟩ => ⟨I, hI, (Finset.mem_filter.mp hC).2⟩
            invFun := fun ⟨I, hI, hC⟩ => ⟨⟨I, hI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
      rw [hcard_sum, Nat.cast_sum]
    have hsum_split : (∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, χ n * (idealCount K n : ℂ)) -
        (κ : ℂ) * (Real.exp x : ℂ) =
        ∑ C : ClassGroup (𝓞 K),
          ((∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊,
              χ n * (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n ∧
                ClassGroup.mk0 I = C} : ℂ)) - (κC C : ℂ) * (Real.exp x : ℂ)) := by
      have h1 : (∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, χ n * (idealCount K n : ℂ)) =
          ∑ C : ClassGroup (𝓞 K), ∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊,
            χ n * (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n ∧
              ClassGroup.mk0 I = C} : ℂ) := by
        rw [Finset.sum_congr rfl (fun n hn => by rw [hsplit_count n hn, Finset.mul_sum]),
          Finset.sum_comm]
      rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
      simp [κ]
    rw [hsum_split]
    calc ‖∑ C : ClassGroup (𝓞 K), _‖
        ≤ ∑ C : ClassGroup (𝓞 K), CC C * Real.exp ((1 - 1 / (d : ℝ)) * x) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun C _ => hCC_bd C x hx)
      _ = (∑ C : ClassGroup (𝓞 K), CC C) * Real.exp ((1 - 1 / (d : ℝ)) * x) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ Ctot * Real.exp ((1 - 1 / (d : ℝ)) * x) := by
          gcongr
          dsimp [Ctot]
          linarith

end IdealCountingModM

/-! ## Section 3 · Twisted Dedekind L-Functions, Analytic Continuation, and Zero-Free Strip -/

section IdealArithmetic

open Ideal NumberField UniqueFactorizationMonoid

variable (K : Type*) [Field K] [NumberField K]

/-- Finset of integral ideals of `𝓞 K` with absolute norm `n` (empty for `n = 0`). -/
private def idealsOfNorm (n : ℕ) : Finset (Ideal (𝓞 K)) :=
  if n = 0 then ∅ else (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset

private lemma mem_idealsOfNorm {n : ℕ} {I : Ideal (𝓞 K)} :
    I ∈ idealsOfNorm K n ↔ n ≠ 0 ∧ Ideal.absNorm I = n := by
  unfold idealsOfNorm
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

private lemma ne_bot_of_mem_idealsOfNorm {n : ℕ} {I : Ideal (𝓞 K)} (hI : I ∈ idealsOfNorm K n) :
    I ≠ ⊥ := by
  intro h0
  obtain ⟨hn0, hnorm⟩ := (mem_idealsOfNorm K).mp hI
  rw [h0, Ideal.absNorm_bot] at hnorm
  exact hn0 hnorm.symm

private lemma card_idealsOfNorm (n : ℕ) : (idealsOfNorm K n).card = idealCount K n := by
  unfold idealsOfNorm idealCount
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ite_false]
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ?_
    exact
      { toFun := fun ⟨I, hI⟩ => ⟨I, (Set.Finite.mem_toFinset (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n)).mp hI⟩
        invFun := fun ⟨I, hI⟩ => ⟨I, (Set.Finite.mem_toFinset (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n)).mpr hI⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }

private lemma idealCount_zero : idealCount K 0 = 0 := by simp [idealCount]

private lemma idealCount_one : idealCount K 1 = 1 := by
  rw [← card_idealsOfNorm]
  have heq : idealsOfNorm K 1 = {⊤} := by
    ext I
    rw [mem_idealsOfNorm, Finset.mem_singleton, Ideal.absNorm_eq_one_iff]
    simp
  rw [heq, Finset.card_singleton]

/-- Finset of all ideal divisors `J ∣ I` of a nonzero integral ideal `I`. -/
private def idealDivisors (I : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  if I = ⊥ then ∅
  else ((Finset.Icc 1 (Ideal.absNorm I)).biUnion (idealsOfNorm K)).filter (· ∣ I)

private lemma ideal_ne_bot_of_dvd {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJI : J ∣ I) : J ≠ ⊥ :=
  fun h0 => hI (le_bot_iff.mp (h0 ▸ Ideal.dvd_iff_le.mp hJI))

private lemma mem_idealDivisors {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    J ∈ idealDivisors K I ↔ J ∣ I := by
  unfold idealDivisors
  simp only [hI, ite_false, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc,
    mem_idealsOfNorm]
  constructor
  · exact And.right
  · intro hJI
    have hJne : J ≠ ⊥ := ideal_ne_bot_of_dvd K hI hJI
    refine ⟨⟨Ideal.absNorm J, ⟨?_, ?_⟩, ?_, rfl⟩, hJI⟩
    · exact Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJne)
    · have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
      exact Nat.le_of_dvd hpos (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hJI))
    · exact mt Ideal.absNorm_eq_zero_iff.mp hJne

private lemma ideal_normalize_eq (I : Ideal (𝓞 K)) : normalize I = I :=
  associated_iff_eq.mp (normalize_associated I)

private lemma ideal_prod_normalizedFactors_eq {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (normalizedFactors I).prod = I :=
  associated_iff_eq.mp (prod_normalizedFactors (show I ≠ 0 from hI))

private lemma ideal_normalizedFactors_prime {P : Ideal (𝓞 K)} (hP : Prime P) :
    normalizedFactors P = {P} := by
  rw [normalizedFactors_irreducible hP.irreducible, ideal_normalize_eq]

omit [NumberField K] in
private lemma ideal_prod_ne_bot_of_prime {T : Finset (Ideal (𝓞 K))} (hT : ∀ P ∈ T, Prime P) :
    ∏ P ∈ T, P ≠ ⊥ := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top]
    exact top_ne_bot
  | @insert P S hPS ih =>
    rw [Finset.prod_insert hPS]
    have hPne : P ≠ 0 := (hT P (Finset.mem_insert_self P S)).ne_zero
    have hSne : ∏ Q ∈ S, Q ≠ 0 := ih fun Q hQ => hT Q (Finset.mem_insert_of_mem hQ)
    exact mul_ne_zero hPne hSne

private lemma ideal_normalizedFactors_prod_finset {T : Finset (Ideal (𝓞 K))}
    (hT : ∀ P ∈ T, Prime P) :
    normalizedFactors (∏ P ∈ T, P) = T.val := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact normalizedFactors_one
  | @insert P S hPS ih =>
    have hPp : Prime P := hT P (Finset.mem_insert_self P S)
    have hSne : ∏ Q ∈ S, Q ≠ 0 := ideal_prod_ne_bot_of_prime K fun Q hQ =>
      hT Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.prod_insert hPS, normalizedFactors_mul hPp.ne_zero hSne,
      ideal_normalizedFactors_prime K hPp, ih fun Q hQ => hT Q (Finset.mem_insert_of_mem hQ)]
    simp [Finset.insert_val_of_notMem hPS]

/-- Master Dirichlet-convolution identity for ideal sums against `a_K = idealCount K`. -/
private lemma ideal_conv_one_right {R : Type*} [CommRing R]
    (f : Ideal (𝓞 K) → R) {n : ℕ} (hn : 0 < n) :
    (∑ ab ∈ n.divisorsAntidiagonal,
      (∑ J ∈ idealsOfNorm K ab.1, f J) * (idealCount K ab.2 : R)) =
    ∑ I ∈ idealsOfNorm K n, ∑ J ∈ idealDivisors K I, f J := by
  have hlhs : (∑ ab ∈ n.divisorsAntidiagonal,
      (∑ J ∈ idealsOfNorm K ab.1, f J) * (idealCount K ab.2 : R)) =
      ∑ ab ∈ n.divisorsAntidiagonal, ∑ J ∈ idealsOfNorm K ab.1, ∑ _L ∈ idealsOfNorm K ab.2, f J := by
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [← card_idealsOfNorm K ab.2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hlhs]
  let LHS_set := (n.divisorsAntidiagonal.sigma fun ab =>
    (idealsOfNorm K ab.1) ×ˢ (idealsOfNorm K ab.2))
  let RHS_set := (idealsOfNorm K n).sigma fun I => idealDivisors K I
  have h1 : (∑ ab ∈ n.divisorsAntidiagonal, ∑ J ∈ idealsOfNorm K ab.1,
      ∑ _L ∈ idealsOfNorm K ab.2, f J) =
      ∑ x ∈ LHS_set, f x.2.1 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [Finset.sum_product]
  have h2 : (∑ I ∈ idealsOfNorm K n, ∑ J ∈ idealDivisors K I, f J) =
      ∑ y ∈ RHS_set, f y.2 := by
    rw [Finset.sum_sigma]
  rw [h1, h2]
  refine Finset.sum_bij (fun x _ => ⟨x.2.1 * x.2.2, x.2.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_product] at hx
    obtain ⟨hab, hJ, hL⟩ := hx
    rw [Nat.mem_divisorsAntidiagonal] at hab
    obtain ⟨_, hJn⟩ := (mem_idealsOfNorm K).mp hJ
    obtain ⟨_, hLn⟩ := (mem_idealsOfNorm K).mp hL
    have hnorm : Ideal.absNorm (x.2.1 * x.2.2) = n := by
      rw [map_mul, hJn, hLn, hab.1]
    have hmemI : x.2.1 * x.2.2 ∈ idealsOfNorm K n := (mem_idealsOfNorm K).mpr ⟨hn.ne', hnorm⟩
    rw [Finset.mem_sigma]
    exact ⟨hmemI, (mem_idealDivisors K (ne_bot_of_mem_idealsOfNorm K hmemI)).mpr (dvd_mul_right _ _)⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_sigma, Finset.mem_product] at hx₁ hx₂
    have hJ : x₁.2.1 = x₂.2.1 := congrArg Sigma.snd heq
    have hmul : x₁.2.1 * x₁.2.2 = x₂.2.1 * x₂.2.2 := congrArg Sigma.fst heq
    rw [hJ] at hmul
    have hJne : x₂.2.1 ≠ 0 := ne_bot_of_mem_idealsOfNorm K hx₂.2.1
    have hL : x₁.2.2 = x₂.2.2 := mul_left_cancel₀ hJne hmul
    have ha : x₁.1.1 = x₂.1.1 := by
      rw [← ((mem_idealsOfNorm K).mp hx₁.2.1).2, ← ((mem_idealsOfNorm K).mp hx₂.2.1).2, hJ]
    have hb : x₁.1.2 = x₂.1.2 := by
      rw [← ((mem_idealsOfNorm K).mp hx₁.2.2).2, ← ((mem_idealsOfNorm K).mp hx₂.2.2).2, hL]
    cases x₁ with | mk ab₁ p₁ =>
    cases x₂ with | mk ab₂ p₂ =>
    cases ab₁; cases ab₂; cases p₁; cases p₂
    dsimp at ha hb hJ hL
    subst ha; subst hb; subst hJ; subst hL; rfl
  · intro y hy
    rw [Finset.mem_sigma] at hy
    have hIne : y.1 ≠ ⊥ := ne_bot_of_mem_idealsOfNorm K hy.1
    have hJI : y.2 ∣ y.1 := (mem_idealDivisors K hIne).mp hy.2
    obtain ⟨L, hIL⟩ := hJI
    have hnorm : Ideal.absNorm y.2 * Ideal.absNorm L = n := by
      rw [← map_mul, ← hIL, ((mem_idealsOfNorm K).mp hy.1).2]
    have hJne : Ideal.absNorm y.2 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hnorm; omega
    have hLne : Ideal.absNorm L ≠ 0 := fun h0 => by rw [h0, mul_zero] at hnorm; omega
    refine ⟨⟨(Ideal.absNorm y.2, Ideal.absNorm L), (y.2, L)⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Finset.mem_product,
        mem_idealsOfNorm, mem_idealsOfNorm]
      exact ⟨⟨hnorm, hn.ne'⟩, ⟨hJne, rfl⟩, ⟨hLne, rfl⟩⟩
    · exact Sigma.ext hIL.symm (by simp)

/-- Ideal Möbius function `μ_K(I) ∈ {-1, 0, 1}`. -/
private def idealMoebius (I : Ideal (𝓞 K)) : ℤ :=
  if I = ⊥ then 0
  else if (normalizedFactors I).Nodup then (-1 : ℤ) ^ (normalizedFactors I).card
  else 0

private lemma abs_idealMoebius_le_one (I : Ideal (𝓞 K)) : |idealMoebius K I| ≤ 1 := by
  unfold idealMoebius
  split_ifs <;> simp

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (S : Finset α) :
    (∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq => by
        have ha₁ : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
        have ha₂ : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
        have := congrArg (fun U => U.erase a) heq
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this)]
      have hterm : ∑ T ∈ S.powerset, (-1 : ℤ) ^ (insert a T).card =
          -(∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun T hT => ?_
        have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem haT, pow_succ]; ring
      rw [hterm, add_neg_cancel]
      simp [Finset.insert_ne_empty]
    · rw [Finset.disjoint_left]
      intro U hU₁ hU₂
      rw [Finset.mem_image] at hU₂
      obtain ⟨T, _, rfl⟩ := hU₂
      exact ha (Finset.mem_powerset.mp hU₁ (Finset.mem_insert_self a T))

private lemma sum_idealMoebius_dvd {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (∑ J ∈ idealDivisors K I, idealMoebius K J) = if I = ⊤ then 1 else 0 := by
  let S : Finset (Ideal (𝓞 K)) := (normalizedFactors I).toFinset
  have hS_prime : ∀ P ∈ S, Prime P := fun P hP =>
    prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  have hsupp : ∑ J ∈ idealDivisors K I, idealMoebius K J =
      ∑ J ∈ (idealDivisors K I).filter (fun J => (normalizedFactors J).Nodup),
        idealMoebius K J := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun J _ => ?_
    unfold idealMoebius
    split_ifs <;> rfl
  rw [hsupp]
  have hbij : (∑ J ∈ (idealDivisors K I).filter (fun J => (normalizedFactors J).Nodup),
      idealMoebius K J) = ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card := by
    symm
    refine Finset.sum_bij (fun T _ => ∏ P ∈ T, P) ?_ ?_ ?_ ?_
    · intro T hT
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      have hTp : ∀ P ∈ T, Prime P := fun P hP => hS_prime P (hTS hP)
      have hTne : ∏ P ∈ T, P ≠ ⊥ := ideal_prod_ne_bot_of_prime K hTp
      have hnf : normalizedFactors (∏ P ∈ T, P) = T.val :=
        ideal_normalizedFactors_prod_finset K hTp
      rw [Finset.mem_filter, mem_idealDivisors K hI,
        dvd_iff_normalizedFactors_le_normalizedFactors (show ∏ P ∈ T, P ≠ 0 from hTne)
          (show I ≠ 0 from hI), hnf]
      refine ⟨?_, T.nodup⟩
      rw [Multiset.le_iff_count]
      intro P
      by_cases hPT : P ∈ T
      · rw [Multiset.nodup_iff_count_le_one.mp T.nodup P |> fun h =>
            le_antisymm h (Multiset.count_pos.mpr hPT)]
        exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hTS hPT))
      · rw [Multiset.count_eq_zero.mpr hPT]; exact Nat.zero_le _
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 := ideal_normalizedFactors_prod_finset K
        (fun P hP => hS_prime P (Finset.mem_powerset.mp hT₁ hP))
      have h2 := ideal_normalizedFactors_prod_finset K
        (fun P hP => hS_prime P (Finset.mem_powerset.mp hT₂ hP))
      rw [heq] at h1
      exact Finset.val_injective (h1.symm.trans h2)
    · intro J hJ
      rw [Finset.mem_filter, mem_idealDivisors K hI] at hJ
      obtain ⟨hJI, hnodup⟩ := hJ
      have hJne : J ≠ ⊥ := ideal_ne_bot_of_dvd K hI hJI
      have hle : normalizedFactors J ≤ normalizedFactors I :=
        (dvd_iff_normalizedFactors_le_normalizedFactors (show J ≠ 0 from hJne)
          (show I ≠ 0 from hI)).mp hJI
      refine ⟨(normalizedFactors J).toFinset, Finset.mem_powerset.mpr ?_, ?_⟩
      · intro P hP
        exact Multiset.mem_toFinset.mpr (Multiset.subset_of_le hle (Multiset.mem_toFinset.mp hP))
      · change ((normalizedFactors J).dedup.map id).prod = J
        rw [Multiset.map_id, Multiset.dedup_eq_self.mpr hnodup,
          ideal_prod_normalizedFactors_eq K hJne]
    · intro T hT
      have hTp : ∀ P ∈ T, Prime P := fun P hP => hS_prime P (Finset.mem_powerset.mp hT hP)
      have hTne : ∏ P ∈ T, P ≠ ⊥ := ideal_prod_ne_bot_of_prime K hTp
      have hnf : normalizedFactors (∏ P ∈ T, P) = T.val :=
        ideal_normalizedFactors_prod_finset K hTp
      simp [idealMoebius, hTne, hnf, T.nodup]
  rw [hbij, sum_powerset_neg_one_pow]
  have hS_empty : S = ∅ ↔ I = ⊤ := by
    have h1 : S = ∅ ↔ normalizedFactors I = 0 := by
      rw [Finset.eq_empty_iff_forall_notMem, Multiset.eq_zero_iff_forall_notMem]
      exact forall_congr' fun P => Multiset.mem_toFinset.not
    rw [h1, normalizedFactors_eq_zero_iff (show I ≠ 0 from hI), Ideal.isUnit_iff]
  by_cases htop : I = ⊤
  · simp [htop, hS_empty.mpr htop]
  · simp [htop, mt hS_empty.mp htop]

/-- Norm-grouped ideal Möbius sum `μ_K(n) = ∑_{N I = n} μ_K(I)`. -/
private def idealMoebiusSum (n : ℕ) : ℤ :=
  ∑ I ∈ idealsOfNorm K n, idealMoebius K I

private lemma abs_idealMoebiusSum_le (n : ℕ) :
    |(idealMoebiusSum K n : ℝ)| ≤ (idealCount K n : ℝ) := by
  rw [idealMoebiusSum, Int.cast_sum, ← card_idealsOfNorm K n]
  calc |∑ I ∈ idealsOfNorm K n, (idealMoebius K I : ℝ)|
      ≤ ∑ I ∈ idealsOfNorm K n, |(idealMoebius K I : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _I ∈ idealsOfNorm K n, (1 : ℝ) := Finset.sum_le_sum fun I _ => by
        exact_mod_cast abs_idealMoebius_le_one K I
    _ = ((idealsOfNorm K n).card : ℝ) := by simp

private lemma conv_idealMoebiusSum_idealCount {n : ℕ} (hn : 0 < n) :
    (∑ ab ∈ n.divisorsAntidiagonal,
      (idealMoebiusSum K ab.1 : ℂ) * (idealCount K ab.2 : ℂ)) =
    if n = 1 then 1 else 0 := by
  have h := ideal_conv_one_right K (fun I => (idealMoebius K I : ℂ)) hn
  have hlhs : (∑ ab ∈ n.divisorsAntidiagonal,
      (idealMoebiusSum K ab.1 : ℂ) * (idealCount K ab.2 : ℂ)) =
      ∑ ab ∈ n.divisorsAntidiagonal,
        (∑ J ∈ idealsOfNorm K ab.1, (idealMoebius K J : ℂ)) * (idealCount K ab.2 : ℂ) := by
    refine Finset.sum_congr rfl fun ab _ => by simp [idealMoebiusSum]
  rw [hlhs, h]
  have hinner : ∀ I ∈ idealsOfNorm K n,
      (∑ J ∈ idealDivisors K I, (idealMoebius K J : ℂ)) = if I = ⊤ then 1 else 0 := by
    intro I hI
    have hsum := sum_idealMoebius_dvd K (ne_bot_of_mem_idealsOfNorm K hI)
    rw [← Int.cast_sum, hsum]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hinner]
  by_cases hn1 : n = 1
  · subst hn1
    have heq : idealsOfNorm K 1 = {⊤} := by
      ext I; rw [mem_idealsOfNorm, Finset.mem_singleton, Ideal.absNorm_eq_one_iff]; simp
    simp [heq]
  · simp only [hn1, ite_false]
    refine Finset.sum_eq_zero fun I hI => ?_
    have hne : I ≠ ⊤ := fun htop => hn1 (by
      have := ((mem_idealsOfNorm K).mp hI).2
      rw [htop, Ideal.absNorm_top] at this
      exact this.symm)
    simp [hne]

/-- Ideal von Mangoldt function `Λ_K(I) = log (N P)` if `I = P^k` (`k ≥ 1`), else `0`. -/
private def idealVonMangoldtIdeal (I : Ideal (𝓞 K)) : ℝ :=
  if I = ⊥ then 0
  else ∑ P ∈ (normalizedFactors I).toFinset,
    if (normalizedFactors I).toFinset = {P} then Real.log (Ideal.absNorm P) else 0

private lemma idealVonMangoldtIdeal_nonneg (I : Ideal (𝓞 K)) :
    0 ≤ idealVonMangoldtIdeal K I := by
  unfold idealVonMangoldtIdeal
  split_ifs with hI
  · exact le_rfl
  · refine Finset.sum_nonneg fun P hP => ?_
    split_ifs
    · have hPp := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
      have hpos : 1 ≤ Ideal.absNorm P :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hPp.ne_zero)
      exact Real.log_nonneg (by exact_mod_cast hpos)
    · exact le_rfl

private lemma idealVonMangoldtIdeal_prime_pow {P : Ideal (𝓞 K)} (hP : Prime P) {k : ℕ}
    (hk : 0 < k) :
    idealVonMangoldtIdeal K (P ^ k) = Real.log (Ideal.absNorm P) := by
  have hne : P ^ k ≠ ⊥ := pow_ne_zero k hP.ne_zero
  have hnf : normalizedFactors (P ^ k) = k • ({P} : Multiset (Ideal (𝓞 K))) := by
    rw [normalizedFactors_pow, ideal_normalizedFactors_prime K hP]
  have hto : (normalizedFactors (P ^ k)).toFinset = {P} := by
    ext Q
    rw [Multiset.mem_toFinset, hnf, Multiset.mem_nsmul, Multiset.mem_singleton, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨hk.ne', h⟩⟩
  unfold idealVonMangoldtIdeal
  rw [ite_eq_right (fun h => hne h), hto]
  simp

private lemma sum_idealVonMangoldtIdeal_dvd {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (∑ J ∈ idealDivisors K I, idealVonMangoldtIdeal K J) = Real.log (Ideal.absNorm I) := by
  let S : Finset (Ideal (𝓞 K)) := (normalizedFactors I).toFinset
  have hS_prime : ∀ P ∈ S, Prime P := fun P hP =>
    prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  -- Only prime-power divisors `J = P ^ k` (`P ∈ S`, `1 ≤ k ≤ count P (normalizedFactors I)`) contribute
  let PP : Finset (Ideal (𝓞 K)) :=
    S.biUnion fun P => (Finset.Icc 1 ((normalizedFactors I).count P)).image fun k => P ^ k
  have hPP_sub : PP ⊆ idealDivisors K I := by
    intro J hJ
    rw [Finset.mem_biUnion] at hJ
    obtain ⟨P, hPS, hJk⟩ := hJ
    rw [Finset.mem_image] at hJk
    obtain ⟨k, hk, rfl⟩ := hJk
    rw [mem_idealDivisors K hI,
      dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero k (hS_prime P hPS).ne_zero) (show I ≠ 0 from hI),
      normalizedFactors_pow, ideal_normalizedFactors_prime K (hS_prime P hPS),
      Multiset.le_iff_count]
    intro Q
    rw [Multiset.count_nsmul, Multiset.count_singleton]
    split_ifs with hQP
    · subst hQP; simp [(Finset.mem_Icc.mp hk).2]
    · simp
  have hzero_outside : ∀ J ∈ idealDivisors K I, J ∉ PP → idealVonMangoldtIdeal K J = 0 := by
    intro J hJ hJnot
    have hJI := (mem_idealDivisors K hI).mp hJ
    have hJne : J ≠ ⊥ := ideal_ne_bot_of_dvd K hI hJI
    unfold idealVonMangoldtIdeal
    rw [ite_eq_right (fun h => (hJne h).elim)]
    refine Finset.sum_eq_zero fun P hP => ?_
    split_ifs with hsing
    · exfalso
      apply hJnot
      have hle : normalizedFactors J ≤ normalizedFactors I :=
        (dvd_iff_normalizedFactors_le_normalizedFactors (show J ≠ 0 from hJne)
          (show I ≠ 0 from hI)).mp hJI
      have hPS : P ∈ S := Multiset.mem_toFinset.mpr
        (Multiset.subset_of_le hle (Multiset.mem_toFinset.mp hP))
      let k := (normalizedFactors J).count P
      have hk_pos : 1 ≤ k := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hP)
      have hk_le : k ≤ (normalizedFactors I).count P := (Multiset.le_iff_count.mp hle) P
      have hnf_J : normalizedFactors J = k • ({P} : Multiset (Ideal (𝓞 K))) := by
        ext Q
        rw [Multiset.count_nsmul, Multiset.count_singleton]
        split_ifs with hQP
        · subst hQP; simp [k]
        · rw [mul_zero, Multiset.count_eq_zero]
          intro hQJ
          have : Q ∈ (normalizedFactors J).toFinset := Multiset.mem_toFinset.mpr hQJ
          rw [hsing, Finset.mem_singleton] at this
          exact hQP this
      have hJeq : J = P ^ k := by
        rw [← ideal_prod_normalizedFactors_eq K hJne, hnf_J, Multiset.prod_nsmul,
          Multiset.prod_singleton]
      rw [Finset.mem_biUnion]
      exact ⟨P, hPS, Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hJeq.symm⟩⟩
    · rfl
  rw [← Finset.sum_subset hPP_sub hzero_outside]
  rw [Finset.sum_biUnion]
  · have hstep : ∀ P ∈ S,
        (∑ J ∈ (Finset.Icc 1 ((normalizedFactors I).count P)).image (fun k => P ^ k),
          idealVonMangoldtIdeal K J) =
        ((normalizedFactors I).count P : ℝ) * Real.log (Ideal.absNorm P) := by
      intro P hPS
      have hPp := hS_prime P hPS
      rw [Finset.sum_image]
      · have hcongr : ∀ k ∈ Finset.Icc 1 ((normalizedFactors I).count P),
            idealVonMangoldtIdeal K (P ^ k) = Real.log (Ideal.absNorm P) := fun k hk =>
          idealVonMangoldtIdeal_prime_pow K hPp (Finset.mem_Icc.mp hk).1
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        simp
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := congrArg (fun J => (normalizedFactors J).count P) heq
        simp only [normalizedFactors_pow, ideal_normalizedFactors_prime K hPp,
          Multiset.count_nsmul, Multiset.count_singleton_self, mul_one] at h1
        exact h1
    rw [Finset.sum_congr rfl hstep]
    have hnorm_prod : (Ideal.absNorm I : ℝ) =
        ∏ P ∈ S, ((Ideal.absNorm P : ℝ) ^ ((normalizedFactors I).count P)) := by
      have hI_prod : I = ∏ P ∈ S, P ^ ((normalizedFactors I).count P) := by
        conv_lhs => rw [← ideal_prod_normalizedFactors_eq K hI]
        exact Finset.prod_multiset_count (normalizedFactors I)
      conv_lhs => rw [hI_prod]
      rw [map_prod, Nat.cast_prod]
      refine Finset.prod_congr rfl fun P _ => by rw [map_pow, Nat.cast_pow]
    rw [hnorm_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun P _ => (Real.log_pow _ _).symm
    · intro P hPS
      have hPne : Ideal.absNorm P ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp (hS_prime P hPS).ne_zero
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hPne)
  · intro P₁ hP₁ P₂ hP₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro J hJ₁ hJ₂
    rw [Finset.mem_image] at hJ₁ hJ₂
    obtain ⟨k₁, hk₁, rfl⟩ := hJ₁
    obtain ⟨k₂, hk₂, heq⟩ := hJ₂
    have hmem : P₂ ∈ normalizedFactors (P₁ ^ k₁) := by
      rw [← heq, normalizedFactors_pow, ideal_normalizedFactors_prime K (hS_prime P₂ hP₂),
        Multiset.mem_nsmul]
      exact ⟨by have := (Finset.mem_Icc.mp hk₂).1; omega, Multiset.mem_singleton_self P₂⟩
    rw [normalizedFactors_pow, ideal_normalizedFactors_prime K (hS_prime P₁ hP₁),
      Multiset.mem_nsmul, Multiset.mem_singleton] at hmem
    exact hne hmem.2.symm

/-- Norm-grouped ideal von Mangoldt function `Λ_K(n) = ∑_{N I = n} Λ_K(I)`. -/
private def idealVonMangoldt (n : ℕ) : ℝ :=
  ∑ I ∈ idealsOfNorm K n, idealVonMangoldtIdeal K I

private lemma idealVonMangoldt_nonneg (n : ℕ) : 0 ≤ idealVonMangoldt K n :=
  Finset.sum_nonneg fun I _ => idealVonMangoldtIdeal_nonneg K I

private lemma conv_idealVonMangoldt_idealCount {n : ℕ} (hn : 0 < n) :
    (∑ ab ∈ n.divisorsAntidiagonal,
      (idealVonMangoldt K ab.1 : ℂ) * (idealCount K ab.2 : ℂ)) =
    (Real.log n : ℂ) * (idealCount K n : ℂ) := by
  have h := ideal_conv_one_right K (fun I => (idealVonMangoldtIdeal K I : ℂ)) hn
  have hlhs : (∑ ab ∈ n.divisorsAntidiagonal,
      (idealVonMangoldt K ab.1 : ℂ) * (idealCount K ab.2 : ℂ)) =
      ∑ ab ∈ n.divisorsAntidiagonal,
        (∑ J ∈ idealsOfNorm K ab.1, (idealVonMangoldtIdeal K J : ℂ)) * (idealCount K ab.2 : ℂ) := by
    refine Finset.sum_congr rfl fun ab _ => by simp [idealVonMangoldt]
  rw [hlhs, h]
  have hinner : ∀ I ∈ idealsOfNorm K n,
      (∑ J ∈ idealDivisors K I, (idealVonMangoldtIdeal K J : ℂ)) = (Real.log n : ℂ) := by
    intro I hI
    rw [← Complex.ofReal_sum, sum_idealVonMangoldtIdeal_dvd K (ne_bot_of_mem_idealsOfNorm K hI),
      ((mem_idealsOfNorm K).mp hI).2]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, card_idealsOfNorm, mul_comm]

private lemma sum_weight_pPlaces (p : Nat.Primes) :
    (∑ v ∈ pPlaces K p.val, v.place.weight) = 1 := by
  have h := Place.sum_weight_base K (some p)
  rw [← h]
  have hfin : Function.HasFiniteSupport (fun w : Place K =>
      if w.base = some p then w.weight else 0) :=
    (Place.finite_base K (some p)).subset fun w hw =>
      of_not_not fun h0 => hw (ite_eq_right h0)
  rw [Place.finsum_split hfin]
  have hinf : (∑ w : InfinitePlace K,
      if (Place.inf w).base = some p then (Place.inf w).weight else 0) = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    change (if none = some p then _ else 0) = 0
    simp
  rw [hinf, zero_add]
  have hfin_f : Function.HasFiniteSupport (fun v : FinPlace K =>
      if (Place.fin v).base = some p then (Place.fin v).weight else 0) :=
    (FinPlace.finite_resPrime K p.val).subset fun v hv => by
      by_contra hne
      apply hv
      change (if some v.resPrime = some p then _ else 0) = 0
      rw [ite_eq_right]
      intro hEq
      exact hne (congrArg Subtype.val (Option.some.inj hEq))
  rw [finsum_eq_sum_of_support_subset _ (s := pPlaces K p.val)]
  · refine Finset.sum_congr rfl fun v hv => ?_
    have hbase : (Place.fin v).base = some p := congrArg some (Subtype.ext (mem_pPlaces.mp hv))
    simp [hbase]
  · intro v hv
    rw [Finset.mem_coe, mem_pPlaces]
    by_contra hne
    apply hv
    change (if some v.resPrime = some p then _ else 0) = 0
    rw [ite_eq_right]
    intro hEq
    exact hne (congrArg Subtype.val (Option.some.inj hEq))

private lemma sum_deg_pPlaces (p : Nat.Primes) :
    (∑ v ∈ pPlaces K p.val, v.deg) = Module.finrank ℚ K := by
  have h := sum_weight_pPlaces K p
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have h2 : (∑ v ∈ pPlaces K p.val, (v.deg : ℝ)) = (Module.finrank ℚ K : ℝ) := by
    have hterm : ∀ v : FinPlace K, v.place.weight = (v.deg : ℝ) / (Module.finrank ℚ K : ℝ) :=
      fun _ => rfl
    simp_rw [hterm, ← Finset.sum_div] at h
    exact (div_eq_one_iff_eq hd.ne').mp h
  exact_mod_cast h2

/-- Convert a nonzero prime ideal `P` of `𝓞 K` to a `FinPlace K`. -/
private def primeToFinPlace {P : Ideal (𝓞 K)} (hP : Prime P) : FinPlace K :=
  ⟨P, Ideal.isPrime_of_prime hP, hP.ne_zero⟩

/-- Every prime ideal `P` of `𝓞 K` with `Ideal.absNorm P = p ^ f` has `v.resPrime = p` and `v.f = f`. -/
private lemma idealVonMangoldt_le_finrank_mul_vonMangoldt (n : ℕ) :
    idealVonMangoldt K n ≤ (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n := by
  by_cases hn0 : n = 0
  · subst hn0; simp [idealVonMangoldt, idealsOfNorm]
  by_cases hn1 : n = 1
  · subst hn1
    have heq : idealsOfNorm K 1 = {⊤} := by
      ext I; rw [mem_idealsOfNorm, Finset.mem_singleton, Ideal.absNorm_eq_one_iff]; simp
    have htop : idealVonMangoldtIdeal K ⊤ = 0 := by
      unfold idealVonMangoldtIdeal
      have hnf_top : normalizedFactors (⊤ : Ideal (𝓞 K)) = 0 := by
        rw [← Ideal.one_eq_top]
        exact normalizedFactors_one
      rw [ite_eq_right (fun h => top_ne_bot h), hnf_top]
      simp
    simp [idealVonMangoldt, heq, htop]
  -- Nonzero `idealVonMangoldtIdeal K I` occurs only for `I = P ^ k` with `P` prime, `k ≥ 1`,
  -- whose norm is `p ^ (v.f * k) = n`, forcing `n` to be a prime power!
  let supp := (idealsOfNorm K n).filter (fun I => idealVonMangoldtIdeal K I ≠ 0)
  have hsum_supp : idealVonMangoldt K n = ∑ I ∈ supp, idealVonMangoldtIdeal K I := by
    rw [idealVonMangoldt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs with h
    · rfl
    · exact not_not.mp h
  rw [hsum_supp]
  by_cases hsupp_empty : supp = ∅
  · rw [hsupp_empty, Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
  -- Extract a witness `I₀ ∈ supp` to identify the unique rational prime `p` with `n = p ^ m`
  have hchar : ∀ I ∈ supp, ∃ (v : FinPlace K) (k : ℕ), 0 < k ∧ I = v.asIdeal ^ k ∧
      n = v.resPrime.val ^ (v.f * k) ∧ idealVonMangoldtIdeal K I = (v.f : ℝ) * Real.log v.resPrime.val := by
    intro I hI
    rw [Finset.mem_filter] at hI
    have hIne := ne_bot_of_mem_idealsOfNorm K hI.1
    have hnorm := ((mem_idealsOfNorm K).mp hI.1).2
    have hexP : ∃ P ∈ (normalizedFactors I).toFinset, (normalizedFactors I).toFinset = {P} := by
      by_contra hall
      push Not at hall
      apply hI.2
      unfold idealVonMangoldtIdeal
      rw [ite_eq_right (fun h => hIne h)]
      exact Finset.sum_eq_zero fun P hP => ite_eq_right (hall P hP)
    obtain ⟨P, hPmem, hsing⟩ := hexP
    have hPp := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hPmem)
    let v : FinPlace K := primeToFinPlace K hPp
    let k := (normalizedFactors I).count P
    have hk_pos : 0 < k := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hPmem)
    have hnf_I : normalizedFactors I = k • ({P} : Multiset (Ideal (𝓞 K))) := by
      ext Q
      rw [Multiset.count_nsmul, Multiset.count_singleton]
      split_ifs with hQP
      · subst hQP; simp [k]
      · rw [mul_zero, Multiset.count_eq_zero]
        intro hQI
        have : Q ∈ (normalizedFactors I).toFinset := Multiset.mem_toFinset.mpr hQI
        rw [hsing, Finset.mem_singleton] at this
        exact hQP this
    have hIeq : I = v.asIdeal ^ k := by
      change I = P ^ k
      rw [← ideal_prod_normalizedFactors_eq K hIne, hnf_I, Multiset.prod_nsmul,
        Multiset.prod_singleton]
    have hn_eq : n = v.resPrime.val ^ (v.f * k) := by
      rw [← hnorm, hIeq, map_pow, v.absNorm_eq, ← pow_mul]
    have hval : idealVonMangoldtIdeal K I = (v.f : ℝ) * Real.log v.resPrime.val := by
      have h1 := idealVonMangoldtIdeal_prime_pow K hPp hk_pos
      have hv_id : v.asIdeal = P := rfl
      rw [hIeq, hv_id, h1, ← hv_id, v.absNorm_eq, Nat.cast_pow, Real.log_pow]
    exact ⟨v, k, hk_pos, hIeq, hn_eq, hval⟩
  obtain ⟨I₀, hI₀⟩ := Finset.nonempty_iff_ne_empty.mpr hsupp_empty
  obtain ⟨v₀, k₀, hk₀, _, hn_eq₀, _⟩ := hchar I₀ hI₀
  let p : Nat.Primes := v₀.resPrime
  have hvm_n : ArithmeticFunction.vonMangoldt n = Real.log p.val := by
    rw [hn_eq₀, ArithmeticFunction.vonMangoldt_apply_pow (Nat.mul_pos v₀.f_pos hk₀).ne',
      ArithmeticFunction.vonMangoldt_apply_prime p.property]
  rw [hvm_n]
  -- Map `supp` injectively into `pPlaces K p.val`
  choose v_of k_of hk_of hI_of hn_of hval_of using hchar
  have hv_mem : ∀ I (hI : I ∈ supp), v_of I hI ∈ pPlaces K p.val := by
    intro I hI
    rw [mem_pPlaces]
    have h1 := hn_of I hI
    rw [hn_eq₀] at h1
    have hdvd : (v_of I hI).resPrime.val ∣ p.val ^ (v₀.f * k₀) := by
      rw [h1]
      exact dvd_pow_self _ (Nat.mul_pos (v_of I hI).f_pos (hk_of I hI)).ne'
    exact (Nat.prime_dvd_prime_iff_eq (v_of I hI).resPrime.property p.property).mp
      ((v_of I hI).resPrime.property.dvd_of_dvd_pow hdvd)
  have hv_inj : ∀ I₁ (hI₁ : I₁ ∈ supp) I₂ (hI₂ : I₂ ∈ supp),
      v_of I₁ hI₁ = v_of I₂ hI₂ → I₁ = I₂ := by
    intro I₁ hI₁ I₂ hI₂ hv
    have h1 := hn_of I₁ hI₁
    have h2 := hn_of I₂ hI₂
    rw [hv] at h1
    have hpow : (v_of I₂ hI₂).resPrime.val ^ ((v_of I₂ hI₂).f * k_of I₁ hI₁) =
        (v_of I₂ hI₂).resPrime.val ^ ((v_of I₂ hI₂).f * k_of I₂ hI₂) := h1.symm.trans h2
    have hexp : (v_of I₂ hI₂).f * k_of I₁ hI₁ = (v_of I₂ hI₂).f * k_of I₂ hI₂ :=
      Nat.pow_right_injective (v_of I₂ hI₂).resPrime.property.two_le hpow
    have hk_eq : k_of I₁ hI₁ = k_of I₂ hI₂ := mul_left_cancel₀ (v_of I₂ hI₂).f_pos.ne' hexp
    rw [hI_of I₁ hI₁, hI_of I₂ hI₂, hv, hk_eq]
  calc ∑ I ∈ supp, idealVonMangoldtIdeal K I
      = ∑ I ∈ supp.attach, ((v_of I.1 I.2).f : ℝ) * Real.log p.val := by
        rw [← Finset.sum_attach supp]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [hval_of I.1 I.2, mem_pPlaces.mp (hv_mem I.1 I.2)]
    _ = (∑ I ∈ supp.attach, ((v_of I.1 I.2).f : ℝ)) * Real.log p.val := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ v ∈ pPlaces K p.val, (v.f : ℝ)) * Real.log p.val := by
        have hlog_nn : 0 ≤ Real.log p.val := Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
        refine mul_le_mul_of_nonneg_right ?_ hlog_nn
        have hinj : Function.Injective (fun I : supp => v_of I.1 I.2) :=
          fun a b h => Subtype.ext (hv_inj a.1 a.2 b.1 b.2 h)
        rw [← Finset.sum_image (f := fun v : FinPlace K => (v.f : ℝ))
          (fun a _ b _ h => hinj h)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
        intro v hv
        obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hv
        exact hv_mem I.1 I.2
    _ ≤ (∑ v ∈ pPlaces K p.val, (v.deg : ℝ)) * Real.log p.val := by
        have hlog_nn : 0 ≤ Real.log p.val := Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun v _ => ?_) hlog_nn
        have : v.f ≤ v.deg := by
          rw [FinPlace.deg]
          exact Nat.le_mul_of_pos_left v.f v.e_pos
        exact_mod_cast this
    _ = (Module.finrank ℚ K : ℝ) * Real.log p.val := by
        rw [← Nat.cast_sum, sum_deg_pPlaces K p]

/-- At a rational prime `p`, `Λ_K(p) = log p * #{v ∈ pPlaces K p | v.f = 1}`. -/
private lemma idealVonMangoldt_prime (p : Nat.Primes) :
    idealVonMangoldt K p.val =
      Real.log p.val * (((pPlaces K p.val).filter (fun v => v.f = 1)).card : ℝ) := by
  rw [idealVonMangoldt]
  have heq : idealsOfNorm K p.val =
      ((pPlaces K p.val).filter (fun v => v.f = 1)).image (fun v => v.asIdeal) := by
    ext I
    rw [mem_idealsOfNorm, Finset.mem_image]
    constructor
    · rintro ⟨_, hnorm⟩
      have hIne : I ≠ ⊥ := fun h0 => by rw [h0, Ideal.absNorm_bot] at hnorm; exact p.property.ne_zero hnorm.symm
      have hprod := ideal_prod_normalizedFactors_eq K hIne
      have hcard : (normalizedFactors I).card = 1 := by
        by_contra hne
        have hpos : 0 < (normalizedFactors I).card := by
          by_contra h0
          have hnf0 : normalizedFactors I = 0 := Multiset.card_eq_zero.mp (by omega)
          rw [hnf0, Multiset.prod_zero] at hprod
          rw [← hprod, Ideal.one_eq_top, Ideal.absNorm_top] at hnorm
          exact p.property.ne_one hnorm.symm
        have hge2 : 2 ≤ (normalizedFactors I).card := by omega
        obtain ⟨P, hPmem⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
        obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem hPmem
        have hm_pos : 0 < m.card := by
          have := congrArg Multiset.card hm; simp at this; omega
        obtain ⟨Q, hQmem⟩ := Multiset.card_pos_iff_exists_mem.mp hm_pos
        have hPp := prime_of_normalized_factor P hPmem
        have hQp := prime_of_normalized_factor Q (hm ▸ Multiset.mem_cons_of_mem hQmem)
        have hPgt : 1 < Ideal.absNorm P := by
          have hne0 : Ideal.absNorm P ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hPp.ne_zero
          have hne1 : Ideal.absNorm P ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp
            (Ideal.isPrime_of_prime hPp).ne_top
          omega
        have hQgt : 1 < Ideal.absNorm Q := by
          have hne0 : Ideal.absNorm Q ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hQp.ne_zero
          have hne1 : Ideal.absNorm Q ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp
            (Ideal.isPrime_of_prime hQp).ne_top
          omega
        have hPQ_dvd : P * Q ∣ I := by
          rw [← hprod, hm, Multiset.prod_cons]
          obtain ⟨m', hm'⟩ := Multiset.exists_cons_of_mem hQmem
          rw [hm', Multiset.prod_cons, ← mul_assoc]
          exact dvd_mul_right _ _
        have hnorm_dvd : Ideal.absNorm P * Ideal.absNorm Q ∣ p.val := by
          rw [← map_mul, ← hnorm]
          exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hPQ_dvd)
        have hP_dvd : Ideal.absNorm P ∣ p.val := (dvd_mul_right _ _).trans hnorm_dvd
        have hPeq : Ideal.absNorm P = p.val := (p.property.eq_one_or_self_of_dvd _ hP_dvd).resolve_left hPgt.ne'
        rw [hPeq] at hnorm_dvd
        have hQ_dvd : Ideal.absNorm Q ∣ 1 := by
          obtain ⟨c, hc⟩ := hnorm_dvd
          have : 1 = Ideal.absNorm Q * c := mul_left_cancel₀ p.property.ne_zero (by linarith)
          exact ⟨c, this⟩
        exact hQgt.ne' (Nat.eq_one_of_dvd_one hQ_dvd)
      obtain ⟨P, hnf⟩ := Multiset.card_eq_one.mp hcard
      have hPp := prime_of_normalized_factor P (hnf ▸ Multiset.mem_singleton_self P)
      have hIeq : I = P := by rw [← hprod, hnf, Multiset.prod_singleton]
      let v : FinPlace K := primeToFinPlace K hPp
      have hnorm_v : v.resPrime.val ^ v.f = p.val := by
        rw [← v.absNorm_eq, show v.asIdeal = I from hIeq.symm, hnorm]
      have hp_eq : v.resPrime.val = p.val := by
        have hdvd : v.resPrime.val ∣ p.val := hnorm_v ▸ dvd_pow_self _ v.f_pos.ne'
        exact (Nat.prime_dvd_prime_iff_eq v.resPrime.property p.property).mp hdvd
      have hf_eq : v.f = 1 := by
        rw [hp_eq] at hnorm_v
        have h1 : p.val ^ v.f = p.val ^ 1 := by simpa using hnorm_v
        exact Nat.pow_right_injective p.property.two_le h1
      exact ⟨v, Finset.mem_filter.mpr ⟨mem_pPlaces.mpr hp_eq, hf_eq⟩, hIeq.symm⟩
    · rintro ⟨v, hv, rfl⟩
      rw [Finset.mem_filter, mem_pPlaces] at hv
      exact ⟨p.property.ne_zero, by rw [v.absNorm_eq, hv.1, hv.2, pow_one]⟩
  rw [heq, Finset.sum_image (fun v₁ _ v₂ _ h => IsDedekindDomain.HeightOneSpectrum.ext h)]
  have hterm : ∀ v ∈ (pPlaces K p.val).filter (fun v => v.f = 1),
      idealVonMangoldtIdeal K v.asIdeal = Real.log p.val := by
    intro v hv
    rw [Finset.mem_filter, mem_pPlaces] at hv
    have hPp : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
    have h1 := idealVonMangoldtIdeal_prime_pow K hPp Nat.one_pos
    rw [pow_one, v.absNorm_eq, hv.1, hv.2, pow_one] at h1
    exact h1
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]

end IdealArithmetic

section TwistedLStrip

open Complex Filter MeasureTheory Set Metric Asymptotics

/-! ### Complex Laplace transform (reusing `PrimeEstimate.Growth` & `PrimeEstimate.lap`) -/

private def clap (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in Ioi 0, f x * exp (-s * x)

private structure CGrowth (f : ℝ → ℂ) (a C : ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, 0 ≤ x → ‖f x‖ ≤ C * Real.exp (a * x)

private lemma CGrowth.nonneg {f : ℝ → ℂ} {a C : ℝ} (h : CGrowth f a C) : 0 ≤ C := by
  simpa using (norm_nonneg (f 0)).trans (h.bound 0 le_rfl)

private lemma CGrowth.re {f : ℝ → ℂ} {a C : ℝ} (h : CGrowth f a C) :
    PrimeEstimate.Growth (fun x => (f x).re) a C :=
  ⟨Complex.continuous_re.measurable.comp h.meas, fun x hx =>
    (Complex.abs_re_le_norm (f x)).trans (h.bound x hx)⟩

private lemma CGrowth.im {f : ℝ → ℂ} {a C : ℝ} (h : CGrowth f a C) :
    PrimeEstimate.Growth (fun x => (f x).im) a C :=
  ⟨Complex.continuous_im.measurable.comp h.meas, fun x hx =>
    (Complex.abs_im_le_norm (f x)).trans (h.bound x hx)⟩

private lemma CGrowth.bound_mul {f : ℝ → ℂ} {a C : ℝ} (h : CGrowth f a C)
    (s : ℂ) (x : ℝ) (hx : 0 ≤ x) :
    ‖f x * exp (-s * x)‖ ≤ C * Real.exp ((a - s.re) * x) := by
  rw [norm_mul, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_re,
    sub_eq_add_neg, add_mul, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.bound x hx) (by positivity)

private lemma CGrowth.integrable {f : ℝ → ℂ} {a C : ℝ} (h : CGrowth f a C)
    {s : ℂ} (hs : a < s.re) :
    Integrable (fun x : ℝ => f x * exp (-s * x)) (volume.restrict (Ioi 0)) := by
  have hm := h.meas
  exact ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).integrable.const_mul C).mono'
    (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => h.bound_mul s x hx.le)

private lemma CGrowth.clap_eq_lap {f : ℝ → ℂ} {a C : ℝ} (h : CGrowth f a C)
    {s : ℂ} (hs : a < s.re) :
    clap f s = PrimeEstimate.lap (fun x => (f x).re) s +
      I * PrimeEstimate.lap (fun x => (f x).im) s := by
  unfold clap PrimeEstimate.lap
  rw [← integral_const_mul, ← integral_add (h.re.integrable hs) ((h.im.integrable hs).const_mul I)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  have hz : ((f x).re : ℂ) + I * ((f x).im : ℂ) = f x := by
    rw [mul_comm I]; exact Complex.re_add_im (f x)
  calc f x * exp (-s * x)
      = (((f x).re : ℂ) + I * ((f x).im : ℂ)) * exp (-s * x) := by rw [hz]
    _ = ((f x).re : ℂ) * exp (-s * x) + I * (((f x).im : ℂ) * exp (-s * x)) := by ring

private lemma CGrowth.differentiable {f : ℝ → ℂ} {a C : ℝ} (h : CGrowth f a C)
    {s : ℂ} (hs : a < s.re) : DifferentiableAt ℂ (clap f) s := by
  have heq : clap f =ᶠ[nhds s] fun z =>
      PrimeEstimate.lap (fun x => (f x).re) z + I * PrimeEstimate.lap (fun x => (f x).im) z :=
    Eventually.mono ((isOpen_lt continuous_const continuous_re).mem_nhds hs)
      fun _ hz => h.clap_eq_lap hz
  exact ((h.re.differentiable hs).add
    ((h.im.differentiable hs).const_mul I)).congr_of_eventuallyEq heq

private lemma CGrowth.norm_clap {f : ℝ → ℂ} {a C : ℝ} (h : CGrowth f a C)
    {s : ℂ} (hs : a < s.re) : ‖clap f s‖ ≤ C / (s.re - a) := by
  apply (norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).integrable.const_mul C)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => h.bound_mul s x hx.le)).trans
  rw [integral_const_mul, integral_exp_mul_Ioi (sub_neg.mpr hs), mul_zero, Real.exp_zero,
    neg_div, ← div_neg, neg_sub, mul_one_div]

private lemma CGrowth.sub {f g : ℝ → ℂ} {a C D : ℝ} (hf : CGrowth f a C) (hg : CGrowth g a D) :
    CGrowth (fun x => f x - g x) a (C + D) :=
  ⟨hf.meas.sub hg.meas, fun x hx => by
    rw [add_mul]; exact (norm_sub_le _ _).trans (add_le_add (hf.bound x hx) (hg.bound x hx))⟩

private lemma cgrowth_const_exp (κ : ℝ) : CGrowth (fun x : ℝ => (κ : ℂ) * (Real.exp x : ℂ)) 1 |κ| :=
  ⟨by fun_prop, fun x _ => by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.exp_pos x).le, one_mul]⟩

private lemma clap_sub_const_exp {f : ℝ → ℂ} {C : ℝ} (hf : CGrowth f 1 C) (κ : ℝ)
    {s : ℂ} (hs : 1 < s.re) :
    clap (fun x => f x - (κ : ℂ) * (Real.exp x : ℂ)) s = clap f s - (κ : ℂ) / (s - 1) := by
  have hexp : clap (fun x : ℝ => (κ : ℂ) * (Real.exp x : ℂ)) s = (κ : ℂ) / (s - 1) := by
    have h1 : ∀ x : ℝ, ((κ : ℂ) * (Real.exp x : ℂ)) * exp (-s * x) =
        (κ : ℂ) * exp ((1 - s) * x) := fun x => by
      rw [mul_assoc, ofReal_exp, ← exp_add]; congr 2; ring
    simp_rw [clap, h1, integral_const_mul]
    rw [integral_exp_mul_complex_Ioi (by simpa using hs), ← neg_sub s 1]
    simp only [ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq, mul_one_div]
  rw [← hexp]
  unfold clap
  simp_rw [sub_mul]
  exact integral_sub (hf.integrable hs) ((cgrowth_const_exp κ).integrable hs)

private lemma measurable_sum_floor_exp (c : ℕ → ℂ) :
    Measurable (fun x : ℝ => ∑ k ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, c k) :=
  (measurable_of_countable (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, c k)).comp
    (Nat.measurable_floor.comp Real.measurable_exp)

private lemma lseries_clap {c : ℕ → ℂ} {C : ℝ}
    (hO : ∀ x : ℝ, 0 ≤ x → (∑ k ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, ‖c k‖) ≤ C * Real.exp x)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries c s = s * clap (fun x => ∑ k ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, c k) s := by
  have hbigO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖c k‖) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h := hO (Real.log n) (Real.log_nonneg hn')
    rw [Real.exp_log (by linarith), Nat.floor_natCast] at h
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _), Real.rpow_one,
      Real.norm_of_nonneg (by positivity)]
    exact h
  have hi : Real.exp '' Ioi 0 = Ioi 1 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩; exact Real.one_lt_exp_iff.mpr hx
    · intro (ht : 1 < t); exact ⟨Real.log t, Real.log_pos ht, Real.exp_log (by linarith)⟩
  rw [LSeries_eq_mul_integral' c zero_le_one hs hbigO, ← hi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  congr 1
  unfold clap
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [abs_of_pos (Real.exp_pos _), real_smul, mul_left_comm,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
    ← ofReal_log (Real.exp_pos x).le, Real.log_exp, ofReal_exp, ← exp_add]
  rw [show (x : ℂ) + (x : ℂ) * -(s + 1) = -s * x by ring]

/-! ### Twisted Dedekind L-functions and logarithmic derivatives -/

section FieldTwisted

variable (K : Type*) [Field K] [NumberField K]

/-- Linear growth of `∑_{n ≤ e^x} a_K(n)` extracted from Stage 1 at modulus `M = 1`. -/
private lemma idealCount_sum_bound :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x →
      (∑ k ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, (idealCount K k : ℝ)) ≤ C * Real.exp x := by
  obtain ⟨κ, C, hκ, _, hC, hbd⟩ :=
    idealSum_character_asymp K (M := 1) (Or.inl rfl) (1 : DirichletCharacter ℂ 1)
  have hκpos : 0 < κ := hκ rfl
  refine ⟨κ + C, by positivity, fun x hx => ?_⟩
  have h1 := hbd x hx
  have hsum_eq : (∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊,
      (1 : DirichletCharacter ℂ 1) n * (idealCount K n : ℂ)) =
      ((∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, (idealCount K n : ℝ) : ℝ) : ℂ) := by
    rw [ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hu : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
    rw [MulChar.one_apply hu, one_mul, ofReal_natCast]
  rw [hsum_eq, ← ofReal_mul, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
  have hexp_le : Real.exp ((1 - 1 / (Module.finrank ℚ K : ℝ)) * x) ≤ Real.exp x := by
    refine Real.exp_le_exp.mpr ?_
    have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    nlinarith [div_pos one_pos hd]
  linarith [(abs_le.mp h1).2, mul_le_mul_of_nonneg_left hexp_le hC.le]

private lemma idealCount_LSeriesSummable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (idealCount K n : ℂ)) s := by
  obtain ⟨C, _, hC⟩ := idealCount_sum_bound K
  refine LSeriesSummable_of_sum_norm_bigO ?_ zero_le_one hs
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := hC (Real.log n) (Real.log_nonneg hn')
  rw [Real.exp_log (by linarith), Nat.floor_natCast] at h
  simp only [Complex.norm_natCast, Real.rpow_one]
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  exact h

private lemma LSeriesSummable_of_norm_le_idealCount {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ (idealCount K n : ℝ)) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable f s := by
  have hs' : LSeriesSummable (fun n => (idealCount K n : ℂ)) s := idealCount_LSeriesSummable K hs
  refine Summable.of_norm_bounded (g := fun n => ‖LSeries.term (fun k => (idealCount K k : ℂ)) s n‖)
    hs'.norm fun n => ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs
  · exact le_rfl
  · simp only [Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hf n) (by positivity)

/-- Twisted Dedekind L-series `L_K(s, χ) = ∑_{n ≥ 1} χ(n) a_K(n) n^{-s}`. -/
private def twistedL (M : ℕ) (χ : DirichletCharacter ℂ M) (s : ℂ) : ℂ :=
  LSeries (fun n => χ n * (idealCount K n : ℂ)) s

/-- Twisted ideal von Mangoldt Dirichlet series `W_K(s, χ) = ∑_{n ≥ 1} χ(n) Λ_K(n) n^{-s}`. -/
private def twistedW (M : ℕ) (χ : DirichletCharacter ℂ M) (s : ℂ) : ℂ :=
  LSeries (fun n => χ n * (idealVonMangoldt K n : ℂ)) s

private lemma twistedL_summable {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => χ n * (idealCount K n : ℂ)) s := by
  refine LSeriesSummable_of_norm_le_idealCount K (fun n => ?_) hs
  rw [norm_mul, Complex.norm_natCast]
  calc ‖χ n‖ * (idealCount K n : ℝ) ≤ 1 * (idealCount K n : ℝ) :=
        mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ n) (Nat.cast_nonneg _)
    _ = (idealCount K n : ℝ) := one_mul _

private lemma twistedMoebius_summable {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => χ n * (idealMoebiusSum K n : ℂ)) s := by
  refine LSeriesSummable_of_norm_le_idealCount K (fun n => ?_) hs
  rw [norm_mul, Complex.norm_intCast]
  calc ‖χ n‖ * |(idealMoebiusSum K n : ℝ)|
      ≤ 1 * (idealCount K n : ℝ) :=
        mul_le_mul (DirichletCharacter.norm_le_one χ n) (abs_idealMoebiusSum_le K n)
          (abs_nonneg _) zero_le_one
    _ = (idealCount K n : ℝ) := one_mul _

private lemma twistedW_summable {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => χ n * (idealVonMangoldt K n : ℂ)) s := by
  have hvm : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  refine Summable.of_norm_bounded
    (g := fun n => (Module.finrank ℚ K : ℝ) *
      ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖)
    (hvm.norm.mul_left _) fun n => ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs
  · simp
  · rw [norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (idealVonMangoldt_nonneg K n),
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) s.re)
    calc ‖χ n‖ * idealVonMangoldt K n
        ≤ 1 * ((Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n) :=
          mul_le_mul (DirichletCharacter.norm_le_one χ n)
            (idealVonMangoldt_le_finrank_mul_vonMangoldt K n) (idealVonMangoldt_nonneg K n) zero_le_one
      _ = _ := one_mul _

private lemma twistedL_mul_moebius_eq_one {M : ℕ} (χ : DirichletCharacter ℂ M)
    {s : ℂ} (hs : 1 < s.re) :
    twistedL K M χ s * LSeries (fun n => χ n * (idealMoebiusSum K n : ℂ)) s = 1 := by
  rw [mul_comm, twistedL, ← LSeries_convolution' (twistedMoebius_summable K χ hs)
    (twistedL_summable K χ hs)]
  have hcongr : ∀ {n : ℕ}, n ≠ 0 →
      LSeries.convolution (fun k => χ k * (idealMoebiusSum K k : ℂ))
        (fun k => χ k * (idealCount K k : ℂ)) n = LSeries.delta n := by
    intro n hn
    rw [LSeries.convolution_def, LSeries.delta]
    dsimp only
    have hterm : ∀ ab ∈ n.divisorsAntidiagonal,
        (χ ab.1 * (idealMoebiusSum K ab.1 : ℂ)) * (χ ab.2 * (idealCount K ab.2 : ℂ)) =
        χ n * ((idealMoebiusSum K ab.1 : ℂ) * (idealCount K ab.2 : ℂ)) := by
      intro ab hab
      have hmul : ab.1 * ab.2 = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
      rw [show χ ab.1 * (idealMoebiusSum K ab.1 : ℂ) * (χ ab.2 * (idealCount K ab.2 : ℂ)) =
          (χ ab.1 * χ ab.2) * ((idealMoebiusSum K ab.1 : ℂ) * (idealCount K ab.2 : ℂ)) by ring,
        ← map_mul, ← Nat.cast_mul, hmul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      conv_idealMoebiusSum_idealCount K (Nat.pos_of_ne_zero hn)]
    split_ifs with hn1
    · subst hn1; simp
    · simp
  rw [LSeries_congr hcongr, LSeries_delta]; rfl

private lemma twistedL_ne_zero {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    twistedL K M χ s ≠ 0 :=
  left_ne_zero_of_mul_eq_one (twistedL_mul_moebius_eq_one K χ hs)

private lemma twistedL_lower_const :
    ∃ C > 0, ∀ {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℂ},
      1 < s.re → s.re ≤ 2 → (s.re - 1) ≤ C * ‖twistedL K M χ s‖ := by
  obtain ⟨CA, hCA_pos, hCA⟩ := idealCount_sum_bound K
  refine ⟨2 * CA, by positivity, fun {M} χ {s} hs hs2 => ?_⟩
  have hpos : 0 < s.re - 1 := sub_pos.mpr hs
  have hre : 1 < (s.re : ℂ).re := hs
  have hmoeb : ‖LSeries (fun n => χ n * (idealMoebiusSum K n : ℂ)) s‖ ≤
      ‖LSeries (fun n => (idealCount K n : ℂ)) s.re‖ := by
    refine PrimeEstimate.norm_series_le (fun n => (idealCount K n : ℝ))
      (fun n => ?_) (twistedMoebius_summable K χ hs) (idealCount_LSeriesSummable K hre)
    rw [norm_mul, Complex.norm_intCast]
    calc ‖χ n‖ * |(idealMoebiusSum K n : ℝ)|
        ≤ 1 * (idealCount K n : ℝ) :=
          mul_le_mul (DirichletCharacter.norm_le_one χ n) (abs_idealMoebiusSum_le K n)
            (abs_nonneg _) zero_le_one
      _ = (idealCount K n : ℝ) := one_mul _
  have hA_growth : PrimeEstimate.Growth
      (fun x => ∑ k ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, (idealCount K k : ℝ)) 1 CA :=
    ⟨(measurable_of_countable (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ))).comp
      (Nat.measurable_floor.comp Real.measurable_exp),
     fun x hx => by
       rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _), one_mul]
       exact hCA x hx⟩
  have hA_lap : LSeries (fun n => (idealCount K n : ℂ)) s.re =
      (s.re : ℂ) * PrimeEstimate.lap
        (fun x => ∑ k ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, (idealCount K k : ℝ)) s.re := by
    have h := PrimeEstimate.lseries_lap (fun n => (idealCount K n : ℝ))
      (fun n => Nat.cast_nonneg _) hA_growth (fun _ => rfl) hre
    simpa only [ofReal_natCast] using h
  have hmoeb_bd : ‖LSeries (fun n => χ n * (idealMoebiusSum K n : ℂ)) s‖ * (s.re - 1) ≤ 2 * CA := by
    rw [← le_div_iff₀ hpos]
    refine hmoeb.trans ?_
    rw [hA_lap, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc s.re * ‖PrimeEstimate.lap _ s.re‖
        ≤ 2 * (CA / (s.re - 1)) :=
          mul_le_mul hs2 (hA_growth.norm_lap hre) (norm_nonneg _) (by norm_num)
      _ = 2 * CA / (s.re - 1) := by ring
  have hprod : ‖twistedL K M χ s‖ * ‖LSeries (fun n => χ n * (idealMoebiusSum K n : ℂ)) s‖ = 1 := by
    rw [← norm_mul, twistedL_mul_moebius_eq_one K χ hs, norm_one]
  calc s.re - 1
      = (‖LSeries (fun n => χ n * (idealMoebiusSum K n : ℂ)) s‖ * (s.re - 1)) * ‖twistedL K M χ s‖ := by
        linear_combination -(s.re - 1) * hprod
    _ ≤ (2 * CA) * ‖twistedL K M χ s‖ := mul_le_mul_of_nonneg_right hmoeb_bd (norm_nonneg _)

private lemma twistedW_eq_neg_logDeriv {M : ℕ} (χ : DirichletCharacter ℂ M)
    {s : ℂ} (hs : 1 < s.re) :
    twistedW K M χ s = -logDeriv (twistedL K M χ) s := by
  have habs : LSeries.abscissaOfAbsConv (fun n => χ n * (idealCount K n : ℂ)) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      twistedL_summable K χ (by simpa using hy)
  have habs_lt : LSeries.abscissaOfAbsConv (fun n => χ n * (idealCount K n : ℂ)) < s.re :=
    habs.trans_lt (by exact_mod_cast hs)
  have hderiv : deriv (twistedL K M χ) s =
      -LSeries (LSeries.logMul (fun n => χ n * (idealCount K n : ℂ))) s :=
    LSeries_deriv habs_lt
  have hconv : twistedW K M χ s * twistedL K M χ s =
      LSeries (LSeries.logMul (fun n => χ n * (idealCount K n : ℂ))) s := by
    rw [twistedW, twistedL, ← LSeries_convolution' (twistedW_summable K χ hs)
      (twistedL_summable K χ hs)]
    refine LSeries_congr (fun {n} hn => ?_) s
    rw [LSeries.convolution_def, LSeries.logMul]
    dsimp only
    have hterm : ∀ ab ∈ n.divisorsAntidiagonal,
        (χ ab.1 * (idealVonMangoldt K ab.1 : ℂ)) * (χ ab.2 * (idealCount K ab.2 : ℂ)) =
        χ n * ((idealVonMangoldt K ab.1 : ℂ) * (idealCount K ab.2 : ℂ)) := by
      intro ab hab
      have hmul : ab.1 * ab.2 = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
      rw [show (χ ab.1 * (idealVonMangoldt K ab.1 : ℂ)) * (χ ab.2 * (idealCount K ab.2 : ℂ)) =
          (χ ab.1 * χ ab.2) * ((idealVonMangoldt K ab.1 : ℂ) * (idealCount K ab.2 : ℂ)) by ring,
        ← map_mul, ← Nat.cast_mul, hmul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      conv_idealVonMangoldt_idealCount K (Nat.pos_of_ne_zero hn),
      show Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]]
    ring
  rw [logDeriv_apply, hderiv, ← hconv, neg_div, neg_neg,
    mul_div_cancel_right₀ _ (twistedL_ne_zero K χ hs)]

private lemma twistedW_bound {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    ‖twistedW K M χ s‖ ≤ (Module.finrank ℚ K : ℝ) * (Real.log 4 + 4) * s.re / (s.re - 1) := by
  have hre : 1 < (s.re : ℂ).re := hs
  have h1 : ‖twistedW K M χ s‖ ≤
      ‖LSeries (fun n => (((Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) s.re‖ := by
    refine PrimeEstimate.norm_series_le
      (fun n => (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n)
      (fun n => ?_) (twistedW_summable K χ hs) ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (idealVonMangoldt_nonneg K n)]
      calc ‖χ n‖ * idealVonMangoldt K n
          ≤ 1 * ((Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n) :=
            mul_le_mul (DirichletCharacter.norm_le_one χ n)
              (idealVonMangoldt_le_finrank_mul_vonMangoldt K n)
              (idealVonMangoldt_nonneg K n) zero_le_one
        _ = _ := one_mul _
    · have hvm : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s.re :=
        ArithmeticFunction.LSeriesSummable_vonMangoldt hre
      refine (hvm.mul_left ((Module.finrank ℚ K : ℝ) : ℂ)).congr fun n => ?_
      simp only [LSeries.term_def]
      split_ifs
      · simp
      · push_cast; ring
  have hL_mul : LSeries (fun n => (((Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) s.re =
      ((Module.finrank ℚ K : ℝ) : ℂ) * PrimeEstimate.W s.re := by
    rw [PrimeEstimate.W, LSeries, LSeries, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [LSeries.term_def]
    split_ifs
    · simp
    · push_cast; ring
  rw [hL_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h1
  have hw := PrimeEstimate.W_bound hre
  calc ‖twistedW K M χ s‖
      ≤ (Module.finrank ℚ K : ℝ) * ‖PrimeEstimate.W s.re‖ := h1
    _ ≤ (Module.finrank ℚ K : ℝ) * (s.re * ((Real.log 4 + 4) / (s.re - 1))) :=
        mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
    _ = (Module.finrank ℚ K : ℝ) * (Real.log 4 + 4) * s.re / (s.re - 1) := by ring

/-- Twisted de la Vallée Poussin 3-4-1 positivity inequality. -/
private lemma twistedW_three_four_one {M : ℕ} (χ : DirichletCharacter ℂ M)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (twistedW K M 1 ⟨σ, 0⟩).re + 4 * (twistedW K M χ ⟨σ, t⟩).re +
      (twistedW K M (χ ^ 2) ⟨σ, 2 * t⟩).re := by
  have hs (ψ : DirichletCharacter ℂ M) (u : ℝ) :
      HasSum (fun n => (LSeries.term (fun k => ψ k * (idealVonMangoldt K k : ℂ)) ⟨σ, u⟩ n).re)
        (twistedW K M ψ ⟨σ, u⟩).re :=
    Complex.reCLM.hasSum (twistedW_summable K ψ (show 1 < (⟨σ, u⟩ : ℂ).re from hσ)).hasSum
  rw [← ((((hs 1 0).mul_left 3).add ((hs χ t).mul_left 4)).add (hs (χ ^ 2) (2 * t))).tsum_eq]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hpow : ∀ (u : ℝ), ((n : ℂ) ^ (⟨σ, u⟩ : ℂ))⁻¹ =
      ((n : ℝ) ^ (-σ) : ℝ) * exp (-(I * ((u * Real.log n : ℝ) : ℂ))) := by
    intro u
    rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), ← exp_neg,
      Real.rpow_def_of_pos hn_pos, ofReal_exp, ← exp_add, ← ofReal_natCast,
      ← ofReal_log hn_pos.le]
    congr 1
    apply Complex.ext <;> simp <;> ring
  have hterm_eq : ∀ (ψ : DirichletCharacter ℂ M) (u : ℝ),
      (LSeries.term (fun k => ψ k * (idealVonMangoldt K k : ℂ)) ⟨σ, u⟩ n).re =
      (idealVonMangoldt K n * (n : ℝ) ^ (-σ)) *
        (ψ n * exp (-(I * ((u * Real.log n : ℝ) : ℂ)))).re := by
    intro ψ u
    rw [LSeries.term_def, ite_eq_right hn, div_eq_mul_inv, hpow u]
    have hcomm : ψ n * (idealVonMangoldt K n : ℂ) *
        (((n : ℝ) ^ (-σ) : ℝ) * exp (-(I * ((u * Real.log n : ℝ) : ℂ)))) =
        ((idealVonMangoldt K n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
          (ψ n * exp (-(I * ((u * Real.log n : ℝ) : ℂ)))) := by
      push_cast; ring
    rw [hcomm, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [hterm_eq 1 0, hterm_eq χ t, hterm_eq (χ ^ 2) (2 * t)]
  have hwt_nn : 0 ≤ idealVonMangoldt K n * (n : ℝ) ^ (-σ) :=
    mul_nonneg (idealVonMangoldt_nonneg K n) (Real.rpow_nonneg hn_pos.le _)
  have hfact : 3 * (idealVonMangoldt K n * (n : ℝ) ^ (-σ) *
        ((1 : DirichletCharacter ℂ M) n * exp (-(I * ((0 * Real.log n : ℝ) : ℂ)))).re) +
      4 * (idealVonMangoldt K n * (n : ℝ) ^ (-σ) *
        (χ n * exp (-(I * ((t * Real.log n : ℝ) : ℂ)))).re) +
      idealVonMangoldt K n * (n : ℝ) ^ (-σ) *
        ((χ ^ 2) n * exp (-(I * ((2 * t * Real.log n : ℝ) : ℂ)))).re =
      (idealVonMangoldt K n * (n : ℝ) ^ (-σ)) *
        (3 * ((1 : DirichletCharacter ℂ M) n * exp (-(I * ((0 * Real.log n : ℝ) : ℂ)))).re +
         4 * (χ n * exp (-(I * ((t * Real.log n : ℝ) : ℂ)))).re +
         ((χ ^ 2) n * exp (-(I * ((2 * t * Real.log n : ℝ) : ℂ)))).re) := by ring
  rw [hfact]
  refine mul_nonneg hwt_nn ?_
  by_cases hu : IsUnit (n : ZMod M)
  · let z : ℂ := χ n * exp (-(I * ((t * Real.log n : ℝ) : ℂ)))
    have hz_norm : ‖z‖ = 1 := by
      rw [norm_mul]
      have h1 : ‖χ n‖ = 1 := by
        have ha := DirichletCharacter.norm_le_one χ n
        have hb := DirichletCharacter.norm_le_one χ (hu.unit⁻¹ : (ZMod M)ˣ)
        have hmul : ‖χ n‖ * ‖χ (hu.unit⁻¹ : (ZMod M)ˣ)‖ = 1 := by
          rw [← norm_mul, ← map_mul]
          have hinv : (n : ZMod M) * ((hu.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
            change (hu.unit : ZMod M) * ((hu.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          rw [hinv, map_one, norm_one]
        nlinarith [norm_nonneg (χ n), norm_nonneg (χ (hu.unit⁻¹ : (ZMod M)ˣ))]
      have h2 : ‖exp (-(I * ((t * Real.log n : ℝ) : ℂ)))‖ = 1 := by
        rw [norm_exp, neg_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]
        simp
      rw [h1, h2, mul_one]
    have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq z
      rw [hz_norm, one_pow, Complex.normSq_apply] at this
      linarith
    have h1_val : ((1 : DirichletCharacter ℂ M) n * exp (-(I * ((0 * Real.log n : ℝ) : ℂ)))).re = 1 := by
      rw [MulChar.one_apply hu]; simp
    have h2_val : (χ ^ 2) n * exp (-(I * ((2 * t * Real.log n : ℝ) : ℂ))) = z ^ 2 := by
      rw [sq, MulChar.mul_apply, sq, show χ n * exp (-(I * ((t * Real.log n : ℝ) : ℂ))) *
          (χ n * exp (-(I * ((t * Real.log n : ℝ) : ℂ)))) =
          (χ n * χ n) * (exp (-(I * ((t * Real.log n : ℝ) : ℂ))) *
            exp (-(I * ((t * Real.log n : ℝ) : ℂ)))) by ring,
        ← exp_add]
      congr 2; push_cast; ring
    change 0 ≤ 3 * ((1 : DirichletCharacter ℂ M) n * exp (-(I * ((0 * Real.log n : ℝ) : ℂ)))).re +
      4 * z.re + ((χ ^ 2) n * exp (-(I * ((2 * t * Real.log n : ℝ) : ℂ)))).re
    rw [h1_val, h2_val]
    have hquad : ∀ w : ℂ, w.re ^ 2 + w.im ^ 2 = 1 → 0 ≤ 3 * 1 + 4 * w.re + (w ^ 2).re := by
      intro w hw
      rw [sq, mul_re]
      nlinarith [sq_nonneg (1 + w.re)]
    exact hquad z hz_sq
  · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu]
    simp

/-! ### Holomorphic continuation `twistedF` and `twistedD` on `Re s > 1 - 1/[K:ℚ]` -/

private def twistedA (M : ℕ) (χ : DirichletCharacter ℂ M) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, χ n * (idealCount K n : ℂ)

private def twistedPsi (M : ℕ) (χ : DirichletCharacter ℂ M) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, χ n * (idealVonMangoldt K n : ℂ)

private def twistedKappa {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K) (χ : DirichletCharacter ℂ M) : ℝ :=
  (idealSum_character_asymp K hM χ).choose

private def twistedErrC {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K) (χ : DirichletCharacter ℂ M) : ℝ :=
  (idealSum_character_asymp K hM χ).choose_spec.choose

private lemma twistedKappa_pos {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K) (χ : DirichletCharacter ℂ M)
    (hχ : χ = 1) : 0 < twistedKappa K hM χ :=
  (idealSum_character_asymp K hM χ).choose_spec.choose_spec.1 hχ

private lemma twistedKappa_zero {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K) (χ : DirichletCharacter ℂ M)
    (hχ : χ ≠ 1) : twistedKappa K hM χ = 0 :=
  (idealSum_character_asymp K hM χ).choose_spec.choose_spec.2.1 hχ

private lemma twistedErrC_pos {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K) (χ : DirichletCharacter ℂ M) :
    0 < twistedErrC K hM χ :=
  (idealSum_character_asymp K hM χ).choose_spec.choose_spec.2.2.1

private lemma twistedA_asymp {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K) (χ : DirichletCharacter ℂ M)
    {x : ℝ} (hx : 0 ≤ x) :
    ‖twistedA K M χ x - (twistedKappa K hM χ : ℂ) * (Real.exp x : ℂ)‖ ≤
      twistedErrC K hM χ * Real.exp ((1 - 1 / (Module.finrank ℚ K : ℝ)) * x) :=
  (idealSum_character_asymp K hM χ).choose_spec.choose_spec.2.2.2 x hx

private lemma cgrowth_twistedA_err {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K) (χ : DirichletCharacter ℂ M) :
    CGrowth (fun x => twistedA K M χ x - (twistedKappa K hM χ : ℂ) * (Real.exp x : ℂ))
      (1 - 1 / (Module.finrank ℚ K : ℝ)) (twistedErrC K hM χ) :=
  ⟨(measurable_sum_floor_exp _).sub (by fun_prop), fun _ hx => twistedA_asymp K hM χ hx⟩

private lemma cgrowth_twistedA {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K) (χ : DirichletCharacter ℂ M) :
    CGrowth (twistedA K M χ) 1 (|twistedKappa K hM χ| + twistedErrC K hM χ) := by
  refine ⟨measurable_sum_floor_exp _, fun x hx => ?_⟩
  have h1 := twistedA_asymp K hM χ hx
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hexp_le : Real.exp ((1 - 1 / (Module.finrank ℚ K : ℝ)) * x) ≤ Real.exp x :=
    Real.exp_le_exp.mpr (by nlinarith [div_pos one_pos hd])
  have htri : ‖twistedA K M χ x‖ ≤
      ‖(twistedKappa K hM χ : ℂ) * (Real.exp x : ℂ)‖ +
        ‖twistedA K M χ x - (twistedKappa K hM χ : ℂ) * (Real.exp x : ℂ)‖ := by
    have := norm_add_le ((twistedKappa K hM χ : ℂ) * (Real.exp x : ℂ))
      (twistedA K M χ x - (twistedKappa K hM χ : ℂ) * (Real.exp x : ℂ))
    simpa only [add_sub_cancel] using this
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.exp_pos x).le] at htri
  rw [one_mul, add_mul]
  linarith [mul_le_mul_of_nonneg_left hexp_le (twistedErrC_pos K hM χ).le]

private lemma twistedL_lap {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    twistedL K M χ s = s * clap (twistedA K M χ) s := by
  obtain ⟨CA, _, hCA⟩ := idealCount_sum_bound K
  refine lseries_clap (C := CA) (fun x hx => ?_) hs
  calc ∑ k ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, ‖χ k * (idealCount K k : ℂ)‖
      ≤ ∑ k ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, (idealCount K k : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, Complex.norm_natCast]
        calc ‖χ k‖ * (idealCount K k : ℝ) ≤ 1 * (idealCount K k : ℝ) :=
              mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ k) (Nat.cast_nonneg _)
          _ = (idealCount K k : ℝ) := one_mul _
    _ ≤ CA * Real.exp x := hCA x hx

private lemma cgrowth_twistedPsi {M : ℕ} (χ : DirichletCharacter ℂ M) :
    CGrowth (twistedPsi K M χ) 1 ((Module.finrank ℚ K : ℝ) * (Real.log 4 + 4)) := by
  refine ⟨measurable_sum_floor_exp _, fun x _ => ?_⟩
  rw [one_mul, twistedPsi]
  calc ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, χ n * (idealVonMangoldt K n : ℂ)‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, ‖χ n * (idealVonMangoldt K n : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (idealVonMangoldt_nonneg K n)]
        calc ‖χ n‖ * idealVonMangoldt K n
            ≤ 1 * ((Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n) :=
              mul_le_mul (DirichletCharacter.norm_le_one χ n)
                (idealVonMangoldt_le_finrank_mul_vonMangoldt K n)
                (idealVonMangoldt_nonneg K n) zero_le_one
          _ = _ := one_mul _
    _ = (Module.finrank ℚ K : ℝ) * Chebyshev.psi (Real.exp x) := by
        rw [← Finset.mul_sum, Chebyshev.psi, ← Finset.Icc_succ_left_eq_Ioc]; rfl
    _ ≤ (Module.finrank ℚ K : ℝ) * ((Real.log 4 + 4) * Real.exp x) :=
        mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (Real.exp_pos x).le) (Nat.cast_nonneg _)
    _ = _ := by ring

private lemma twistedW_lap {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    twistedW K M χ s = s * clap (twistedPsi K M χ) s := by
  refine lseries_clap (C := (Module.finrank ℚ K : ℝ) * (Real.log 4 + 4)) (fun x _ => ?_) hs
  calc ∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, ‖χ n * (idealVonMangoldt K n : ℂ)‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (idealVonMangoldt_nonneg K n)]
        calc ‖χ n‖ * idealVonMangoldt K n
            ≤ 1 * ((Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n) :=
              mul_le_mul (DirichletCharacter.norm_le_one χ n)
                (idealVonMangoldt_le_finrank_mul_vonMangoldt K n)
                (idealVonMangoldt_nonneg K n) zero_le_one
          _ = _ := one_mul _
    _ = (Module.finrank ℚ K : ℝ) * Chebyshev.psi (Real.exp x) := by
        rw [← Finset.mul_sum, Chebyshev.psi, ← Finset.Icc_succ_left_eq_Ioc]; rfl
    _ ≤ (Module.finrank ℚ K : ℝ) * ((Real.log 4 + 4) * Real.exp x) :=
        mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (Real.exp_pos x).le) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Holomorphic continuation of `(s - 1) L_K(s, 1)` (if `χ = 1`) or `L_K(s, χ)` (if `χ ≠ 1`)
to the half-plane `Re s > 1 - 1/[K:ℚ]`. -/
private def twistedF {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (χ : DirichletCharacter ℂ M) (s : ℂ) : ℂ :=
  if χ = 1 then
    s * ((twistedKappa K hM χ : ℂ) +
      (s - 1) * clap (fun x => twistedA K M χ x - (twistedKappa K hM χ : ℂ) * (Real.exp x : ℂ)) s)
  else
    s * clap (twistedA K M χ) s

private lemma twistedF_diff {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (χ : DirichletCharacter ℂ M) {s : ℂ}
    (hs : 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re) :
    DifferentiableAt ℂ (twistedF K hM χ) s := by
  unfold twistedF
  split_ifs with hχ
  · exact differentiableAt_id.mul ((differentiableAt_const _).add
      ((differentiableAt_id.sub_const _).mul ((cgrowth_twistedA_err K hM χ).differentiable hs)))
  · have hcg : CGrowth (twistedA K M χ) (1 - 1 / (Module.finrank ℚ K : ℝ)) (twistedErrC K hM χ) := by
      have h0 := twistedKappa_zero K hM χ hχ
      simpa [h0] using cgrowth_twistedA_err K hM χ
    exact differentiableAt_id.mul (hcg.differentiable hs)

private lemma twistedF_eq {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    twistedF K hM χ s = if χ = 1 then (s - 1) * twistedL K M χ s else twistedL K M χ s := by
  unfold twistedF
  split_ifs with hχ
  · rw [twistedL_lap K χ hs, clap_sub_const_exp (cgrowth_twistedA K hM χ) _ hs]
    have hne : s - 1 ≠ 0 := by intro h; rw [sub_eq_zero.mp h, one_re] at hs; exact lt_irrefl _ hs
    field_simp [hne]
    ring
  · exact (twistedL_lap K χ hs).symm

private lemma twistedF_ne {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    twistedF K hM χ s ≠ 0 := by
  rw [twistedF_eq K hM χ hs]
  split_ifs
  · have hne : s - 1 ≠ 0 := by intro h; rw [sub_eq_zero.mp h, one_re] at hs; exact lt_irrefl _ hs
    exact mul_ne_zero hne (twistedL_ne_zero K χ hs)
  · exact twistedL_ne_zero K χ hs

private lemma twistedF_one_principal {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K) :
    twistedF K hM (1 : DirichletCharacter ℂ M) 1 ≠ 0 := by
  simp only [twistedF, ite_true, sub_self, zero_mul, add_zero, one_mul]
  exact ofReal_ne_zero.mpr (twistedKappa_pos K hM 1 rfl).ne'

private lemma twistedF_bound {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (χ : DirichletCharacter ℂ M) :
    ∃ CF > 0, ∀ {s : ℂ}, 1 - 1 / (2 * (Module.finrank ℚ K : ℝ)) ≤ s.re →
      ‖twistedF K hM χ s‖ ≤ CF * (‖s‖ + 1) ^ 2 := by
  let d : ℝ := (Module.finrank ℚ K : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))
  let C := twistedErrC K hM χ
  have hC : 0 < C := twistedErrC_pos K hM χ
  refine ⟨|twistedKappa K hM χ| + 2 * d * C + 1, by positivity, fun {s} hs => ?_⟩
  have hgap : 1 / (2 * d) ≤ s.re - (1 - 1 / d) := by
    have : 1 / d - 1 / (2 * d) = 1 / (2 * d) := by field_simp; ring
    linarith
  have hgt : 1 - 1 / d < s.re := by linarith [div_pos one_pos (mul_pos two_pos hd)]
  have hlap_bd : ‖clap (fun x => twistedA K M χ x - (twistedKappa K hM χ : ℂ) * (Real.exp x : ℂ)) s‖ ≤
      2 * d * C := by
    refine ((cgrowth_twistedA_err K hM χ).norm_clap hgt).trans ?_
    rw [div_le_iff₀ (by linarith)]
    calc C = (2 * d * C) * (1 / (2 * d)) := by field_simp
      _ ≤ (2 * d * C) * (s.re - (1 - 1 / d)) := mul_le_mul_of_nonneg_left hgap (by positivity)
  unfold twistedF
  split_ifs with hχ
  · rw [norm_mul]
    have h1 : ‖(twistedKappa K hM χ : ℂ) + (s - 1) *
        clap (fun x => twistedA K M χ x - (twistedKappa K hM χ : ℂ) * (Real.exp x : ℂ)) s‖ ≤
        |twistedKappa K hM χ| + (‖s‖ + 1) * (2 * d * C) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Complex.norm_real, Real.norm_eq_abs]
      · rw [norm_mul]
        exact mul_le_mul (by simpa using norm_sub_le s 1) hlap_bd (norm_nonneg _) (by positivity)
    calc ‖s‖ * ‖(twistedKappa K hM χ : ℂ) + _‖
        ≤ (‖s‖ + 1) * (|twistedKappa K hM χ| + (‖s‖ + 1) * (2 * d * C)) :=
          mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
      _ ≤ (‖s‖ + 1) * ((|twistedKappa K hM χ| + 2 * d * C + 1) * (‖s‖ + 1)) := by
          gcongr; nlinarith [norm_nonneg s, abs_nonneg (twistedKappa K hM χ)]
      _ = (|twistedKappa K hM χ| + 2 * d * C + 1) * (‖s‖ + 1) ^ 2 := by ring
  · have h0 := twistedKappa_zero K hM χ hχ
    have hlap_bd' : ‖clap (twistedA K M χ) s‖ ≤ 2 * d * C := by
      simpa [h0] using hlap_bd
    rw [norm_mul]
    have hsn : 1 ≤ ‖s‖ + 1 := by linarith [norm_nonneg s]
    have h2dC : 0 ≤ 2 * d * C := by positivity
    calc ‖s‖ * ‖clap (twistedA K M χ) s‖
        ≤ (‖s‖ + 1) * (2 * d * C) := mul_le_mul (by linarith) hlap_bd' (norm_nonneg _) (by positivity)
      _ ≤ (|twistedKappa K hM χ| + 2 * d * C + 1) * (‖s‖ + 1) ^ 2 := by
          nlinarith [abs_nonneg (twistedKappa K hM χ), mul_nonneg (show 0 ≤ ‖s‖ + 1 by linarith) h2dC]

private lemma twistedW_eq_twistedF {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    twistedW K M χ s = (if χ = 1 then 1 / (s - 1) else 0) - logDeriv (twistedF K hM χ) s := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hne1 : s - 1 ≠ 0 := by intro h; rw [sub_eq_zero.mp h, one_re] at hs; exact lt_irrefl _ hs
  have hs_gt : 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re := by linarith [div_pos one_pos hd]
  have hF_diff : DifferentiableAt ℂ (twistedF K hM χ) s := twistedF_diff K hM χ hs_gt
  by_cases hχ : χ = 1
  · subst hχ
    have hL_eq : twistedL K M 1 =ᶠ[nhds s] fun z => twistedF K hM 1 z / (z - 1) :=
      Eventually.mono ((isOpen_lt continuous_const continuous_re).mem_nhds hs) fun z hz => by
        dsimp only
        have hne : z - 1 ≠ 0 := by intro h; rw [sub_eq_zero.mp h, one_re] at hz; exact lt_irrefl _ hz
        rw [twistedF_eq K hM 1 hz]
        simp only [↓reduceIte, mul_div_cancel_left₀ _ hne]
    have hL_diff : DifferentiableAt ℂ (twistedL K M 1) s :=
      (hF_diff.div (differentiableAt_id.sub_const 1) hne1).congr_of_eventuallyEq hL_eq
    have he : twistedF K hM 1 =ᶠ[nhds s] fun z => (z - 1) * twistedL K M 1 z :=
      Eventually.mono ((isOpen_lt continuous_const continuous_re).mem_nhds hs) fun z hz => by
        dsimp only
        rw [twistedF_eq K hM 1 hz]
        simp only [↓reduceIte]
    have hlog : logDeriv (twistedF K hM 1) s =
        logDeriv ((fun z => z - 1) * twistedL K M 1) s := by
      rw [logDeriv_apply, logDeriv_apply, he.deriv_eq, he.self_of_nhds]; rfl
    simp only [↓reduceIte]
    rw [twistedW_eq_neg_logDeriv K 1 hs, hlog,
      logDeriv_mul (f := fun z => z - 1) s hne1 (twistedL_ne_zero K 1 hs) (by fun_prop) hL_diff,
      logDeriv_apply, logDeriv_apply, deriv_sub_const, deriv_id'']
    ring
  · have he : twistedF K hM χ =ᶠ[nhds s] twistedL K M χ :=
      Eventually.mono ((isOpen_lt continuous_const continuous_re).mem_nhds hs) fun z hz => by
        rw [twistedF_eq K hM χ hz, ite_eq_right hχ]
    have hlog : logDeriv (twistedF K hM χ) s = logDeriv (twistedL K M χ) s := by
      rw [logDeriv_apply, logDeriv_apply, he.deriv_eq, he.self_of_nhds]
    rw [ite_eq_right hχ, zero_sub, twistedW_eq_neg_logDeriv K χ hs, hlog]

/-- Error function on log scale: `ψ_{K, 1}(e^x) - e^x` (for `χ = 1`) or `ψ_{K, χ}(e^x)` (`χ ≠ 1`). -/
private def twistedError (M : ℕ) (χ : DirichletCharacter ℂ M) (x : ℝ) : ℂ :=
  if χ = 1 then twistedPsi K M χ x - (Real.exp x : ℂ) else twistedPsi K M χ x

private lemma cgrowth_twistedError {M : ℕ} (χ : DirichletCharacter ℂ M) :
    CGrowth (twistedError K M χ) 1 ((Module.finrank ℚ K : ℝ) * (Real.log 4 + 4) + 1) := by
  unfold twistedError
  split_ifs
  · simpa [abs_one] using (cgrowth_twistedPsi K χ).sub (cgrowth_const_exp 1)
  · refine ⟨(cgrowth_twistedPsi K χ).meas, fun x hx =>
      ((cgrowth_twistedPsi K χ).bound x hx).trans ?_⟩
    gcongr; linarith

/-- Regularized transform numerator `D_{K, χ}(s)` with `D_{K, χ}(s) = s * clap (twistedError) s`
for `Re s > 1`. -/
private def twistedD {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (χ : DirichletCharacter ℂ M) (s : ℂ) : ℂ :=
  (if χ = 1 then (-1 : ℂ) else 0) - logDeriv (twistedF K hM χ) s

private lemma twistedD_eq {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    twistedD K hM χ s =
      if χ = 1 then twistedW K M χ s - 1 / (s - 1) - 1 else twistedW K M χ s := by
  rw [twistedD, twistedW_eq_twistedF K hM χ hs]
  split_ifs <;> ring

private lemma twistedD_lap {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    twistedD K hM χ s = s * clap (twistedError K M χ) s := by
  rw [twistedD_eq K hM χ hs]
  unfold twistedError
  split_ifs with hχ
  · have h1 : clap (fun x => twistedPsi K M χ x - (Real.exp x : ℂ)) s =
        clap (twistedPsi K M χ) s - 1 / (s - 1) := by
      simpa using clap_sub_const_exp (cgrowth_twistedPsi K χ) 1 hs
    rw [h1, twistedW_lap K χ hs]
    have hne : s - 1 ≠ 0 := by intro h; rw [sub_eq_zero.mp h, one_re] at hs; exact lt_irrefl _ hs
    field_simp [hne]; ring
  · exact twistedW_lap K χ hs

private lemma twistedD_diff {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (χ : DirichletCharacter ℂ M) {s : ℂ}
    (hs : 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re)
    (hne : twistedF K hM χ s ≠ 0) :
    DifferentiableAt ℂ (twistedD K hM χ) s := by
  have hd : DifferentiableOn ℂ (twistedF K hM χ)
      {z : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re} :=
    fun _ hz => (twistedF_diff K hM χ hz).differentiableWithinAt
  have ho : IsOpen {z : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re} :=
    isOpen_lt continuous_const continuous_re
  exact (differentiableAt_const _).sub
    (((hd.deriv ho).differentiableAt (ho.mem_nhds hs)).div (twistedF_diff K hM χ hs) hne)

private lemma twistedD_bound {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    ‖twistedD K hM χ s‖ ≤ (16 * (Module.finrank ℚ K : ℝ) + 4) / (s.re - 1) := by
  have hW : ‖twistedW K M χ s‖ ≤ (16 * (Module.finrank ℚ K : ℝ)) / (s.re - 1) := by
    refine (twistedW_bound K χ hs).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have hlog4 : Real.log 4 + 4 ≤ 8 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hd_nn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hlog4 hd_nn]
  rw [twistedD_eq K hM χ hs]
  split_ifs
  · have h1 : ‖1 / (s - 1)‖ ≤ 1 / (s.re - 1) := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le (by linarith) (by simpa using re_le_norm (s - 1))
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    apply (add_le_add ((norm_sub_le _ _).trans (add_le_add hW h1)) le_rfl).trans
    have hpos : 0 < s.re - 1 := by linarith
    rw [← add_div, div_add' _ _ _ hpos.ne']
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  · refine hW.trans (div_le_div_of_nonneg_right (by linarith) (by linarith))

/-! ### Clearing `s = 1` for real quadratic `χ` via `dedekindZeta` on a quadratic extension -/

/-- Bad-prime finite Euler polynomial `∏_{P ∈ badPrimes} (1 - χ(N P) (N P)^{-s})` as an L-series. -/
private lemma badPrimes_finPoly_props {M : ℕ} (χ : DirichletCharacter ℂ M)
    (badPrimes : Finset (Ideal (𝓞 K))) (hbad_prime : ∀ P ∈ badPrimes, Prime P) :
    let fBad : Ideal (𝓞 K) → ℂ := fun I =>
      if I ∈ badPrimes.powerset.image (fun T => ∏ P ∈ T, P) then
        χ (Ideal.absNorm I) * ((-1 : ℂ) ^ (UniqueFactorizationMonoid.normalizedFactors I).card)
      else 0
    let coeffBad : ℕ → ℂ := fun n => ∑ I ∈ idealsOfNorm K n, fBad I
    let Ppoly : ℂ → ℂ := fun z =>
      ∏ P ∈ badPrimes, (1 - χ (Ideal.absNorm P) * (Ideal.absNorm P : ℂ) ^ (-z))
    ContinuousAt Ppoly 1 ∧ Ppoly 1 ≠ 0 ∧
      (∀ s : ℂ, LSeries coeffBad s = Ppoly s) ∧
      (∀ s : ℂ, LSeriesSummable coeffBad s) := by
  intro fBad coeffBad Ppoly
  let Nmax : ℕ := ∏ P ∈ badPrimes, Ideal.absNorm P
  have hpos_bad : ∀ P ∈ badPrimes, 1 ≤ Ideal.absNorm P := fun P hP =>
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (hbad_prime P hP).ne_zero)
  have hle_Nmax : ∀ T ∈ badPrimes.powerset, Ideal.absNorm (∏ P ∈ T, P) ≤ Nmax := by
    intro T hT
    have hTsub : T ⊆ badPrimes := Finset.mem_powerset.mp hT
    dsimp [Nmax]
    rw [map_prod, ← Finset.prod_sdiff hTsub]
    exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun P hP => hpos_bad P (Finset.mem_sdiff.mp hP).1)
  have hsupp : ∀ n, Nmax < n → coeffBad n = 0 := by
    intro n hn
    refine Finset.sum_eq_zero fun I hI => ?_
    dsimp [fBad]
    split_ifs with hmem
    · exfalso
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hmem
      have hnorm := ((mem_idealsOfNorm K).mp hI).2
      have hle := hle_Nmax T hT
      omega
    · rfl
  have hP_cont : ContinuousAt Ppoly 1 := by
    have hfin_cont : ∀ U : Finset (Ideal (𝓞 K)), U ⊆ badPrimes →
        ContinuousAt (fun z : ℂ => ∏ P ∈ U, (1 - χ (Ideal.absNorm P) * (Ideal.absNorm P : ℂ) ^ (-z))) 1 := by
      intro U hU
      induction U using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert P S hPS ih =>
        have hPpos : (0 : ℝ) < Ideal.absNorm P :=
          Nat.cast_pos.mpr (hpos_bad P (hU (Finset.mem_insert_self P S)))
        have h1 : ContinuousAt (fun z : ℂ => 1 - χ (Ideal.absNorm P) * (Ideal.absNorm P : ℂ) ^ (-z)) 1 :=
          continuousAt_const.sub (continuousAt_const.mul
            (continuousAt_const.cpow continuousAt_id.neg (Or.inl (by simp [hPpos]))))
        have h2 := ih (Finset.Subset.trans (Finset.subset_insert P S) hU)
        have h3 := h1.mul h2
        refine h3.congr (Eventually.of_forall fun z => ?_)
        dsimp only [Pi.mul_apply]
        rw [Finset.prod_insert hPS]
    exact hfin_cont badPrimes (Finset.Subset.refl _)
  have hP_ne : Ppoly 1 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun P hP => ?_
    have hPp := hbad_prime P hP
    have hPgt : 1 < Ideal.absNorm P := by
      have hne0 : Ideal.absNorm P ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hPp.ne_zero
      have hne1 : Ideal.absNorm P ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp
        (Ideal.isPrime_of_prime hPp).ne_top
      omega
    have hlt1 : ‖χ (Ideal.absNorm P) * (Ideal.absNorm P : ℂ) ^ (-(1 : ℂ))‖ < 1 := by
      rw [norm_mul, cpow_neg_one, norm_inv, Complex.norm_natCast]
      calc ‖χ (Ideal.absNorm P)‖ * (Ideal.absNorm P : ℝ)⁻¹
          ≤ 1 * (Ideal.absNorm P : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (by positivity)
        _ = (Ideal.absNorm P : ℝ)⁻¹ := one_mul _
        _ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hPgt)
    intro h0
    have heq : χ (Ideal.absNorm P) * (Ideal.absNorm P : ℂ) ^ (-(1 : ℂ)) = 1 :=
      (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hlt1
    exact lt_irrefl 1 hlt1
  have hP_eq_L : ∀ s : ℂ, LSeries coeffBad s = Ppoly s := by
    intro s
    have hL_fin : LSeries coeffBad s = ∑ n ∈ Finset.Icc 1 Nmax, coeffBad n / (n : ℂ) ^ s := by
      rw [LSeries, tsum_eq_sum (s := Finset.Icc 1 Nmax)]
      · refine Finset.sum_congr rfl fun n hn => ?_
        rw [LSeries.term_def, ite_eq_right (Nat.pos_of_ne_zero (by have := (Finset.mem_Icc.mp hn).1; omega)).ne']
      · intro n hn
        rw [Finset.mem_Icc] at hn
        rw [LSeries.term_def]
        split_ifs with hn0
        · rfl
        · rw [hsupp n (by omega), zero_div]
    rw [hL_fin]
    have hP_expand : Ppoly s =
        ∑ T ∈ badPrimes.powerset,
          ((-1 : ℂ) ^ T.card * χ (Ideal.absNorm (∏ P ∈ T, P))) / (Ideal.absNorm (∏ P ∈ T, P) : ℂ) ^ s := by
      dsimp [Ppoly]
      have h1 : (∏ P ∈ badPrimes, (1 - χ (Ideal.absNorm P) * (Ideal.absNorm P : ℂ) ^ (-s))) =
          ∏ P ∈ badPrimes, (1 + (-(χ (Ideal.absNorm P) * (Ideal.absNorm P : ℂ) ^ (-s)))) :=
        Finset.prod_congr rfl fun P _ => by ring
      rw [h1, Finset.prod_one_add]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTsub : T ⊆ badPrimes := Finset.mem_powerset.mp hT
      have hprod_neg : (∏ P ∈ T, -(χ (Ideal.absNorm P) * (Ideal.absNorm P : ℂ) ^ (-s))) =
          (-1 : ℂ) ^ T.card * ((∏ P ∈ T, χ (Ideal.absNorm P)) * ∏ P ∈ T, (Ideal.absNorm P : ℂ) ^ (-s)) := by
        rw [Finset.prod_neg, Finset.prod_mul_distrib]
      rw [hprod_neg, map_prod, Nat.cast_prod, map_prod]
      have hpow_prod : ∀ U : Finset (Ideal (𝓞 K)), U ⊆ badPrimes →
          (∏ P ∈ U, (Ideal.absNorm P : ℂ) ^ (-s)) =
          ((∏ P ∈ U, Ideal.absNorm P : ℕ) : ℂ) ^ (-s) := by
        intro U hU
        induction U using Finset.induction_on with
        | empty => simp
        | @insert P V hPV ih =>
          have hPpos : (0 : ℝ) < Ideal.absNorm P :=
            Nat.cast_pos.mpr (hpos_bad P (hU (Finset.mem_insert_self P V)))
          have hVpos : (0 : ℝ) < (∏ Q ∈ V, Ideal.absNorm Q : ℕ) :=
            Nat.cast_pos.mpr (Finset.prod_pos fun Q hQ => hpos_bad Q (hU (Finset.mem_insert_of_mem hQ)))
          rw [Finset.prod_insert hPV, ih (Finset.Subset.trans (Finset.subset_insert P V) hU),
            Finset.prod_insert hPV, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
            Complex.mul_cpow_ofReal_nonneg hPpos.le hVpos.le]
      rw [hpow_prod T hTsub, cpow_neg, div_eq_mul_inv, mul_assoc]
    rw [hP_expand]
    have hmap_Icc : ∀ T ∈ badPrimes.powerset, Ideal.absNorm (∏ P ∈ T, P) ∈ Finset.Icc 1 Nmax := by
      intro T hT
      have hTsub : T ⊆ badPrimes := Finset.mem_powerset.mp hT
      rw [Finset.mem_Icc]
      refine ⟨Nat.succ_le_of_lt (by rw [map_prod]; exact Finset.prod_pos fun P hP => hpos_bad P (hTsub hP)),
        hle_Nmax T hT⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap_Icc]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]), ← Finset.sum_div]
    congr 1
    dsimp [coeffBad]
    have hfilt : (∑ I ∈ idealsOfNorm K n, fBad I) =
        ∑ I ∈ (idealsOfNorm K n).filter (fun I => I ∈ badPrimes.powerset.image (fun T => ∏ P ∈ T, P)),
          fBad I := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun I _ => ?_
      dsimp [fBad]; split_ifs <;> rfl
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun T _ => ∏ P ∈ T, P) ?_ ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_filter] at hT
      rw [Finset.mem_filter, mem_idealsOfNorm]
      exact ⟨⟨(Nat.pos_of_ne_zero (by have := (Finset.mem_Icc.mp hn).1; omega)).ne', hT.2⟩,
        Finset.mem_image.mpr ⟨T, hT.1, rfl⟩⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 := ideal_normalizedFactors_prod_finset K
        (fun P hP => hbad_prime P (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1 hP))
      have h2 := ideal_normalizedFactors_prod_finset K
        (fun P hP => hbad_prime P (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1 hP))
      rw [heq] at h1
      exact Finset.val_injective (h1.symm.trans h2)
    · intro I hI
      rw [Finset.mem_filter, mem_idealsOfNorm] at hI
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hI.2
      exact ⟨T, Finset.mem_filter.mpr ⟨hT, hI.1.2⟩, rfl⟩
    · intro T hT
      have hTsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hnf := ideal_normalizedFactors_prod_finset K (fun P hP => hbad_prime P (hTsub hP))
      have hmem : (∏ P ∈ T, P) ∈ badPrimes.powerset.image (fun U => ∏ P ∈ U, P) :=
        Finset.mem_image.mpr ⟨T, (Finset.mem_filter.mp hT).1, rfl⟩
      dsimp [fBad]
      simp only [hmem, ↓reduceIte, hnf, Finset.card_def, (Finset.mem_filter.mp hT).2, mul_comm]
  have hbad_summ : ∀ s : ℂ, LSeriesSummable coeffBad s := by
    intro s
    refine summable_of_ne_finset_zero (s := Finset.Icc 1 Nmax) fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    rw [LSeries.term_def]
    split_ifs with hn0
    · rfl
    · rw [hsupp n (by omega), zero_div]
  exact ⟨hP_cont, hP_ne, hP_eq_L, hbad_summ⟩

/-- Finite Dirichlet polynomial removing the bad prime ideals dividing `B > 0` from `a_K` (twisted by `χ`). -/
private lemma LSeries_coprime_eq_mul_finPoly {M : ℕ} (χ : DirichletCharacter ℂ M)
    {B : ℕ} (hB : 0 < B) :
    ∃ P : ℂ → ℂ, ContinuousAt P 1 ∧ P 1 ≠ 0 ∧
      ∀ {s : ℂ}, 1 < s.re →
        LSeries (fun n => if Nat.Coprime n B then χ n * (idealCount K n : ℂ) else 0) s =
          twistedL K M χ s * P s := by
  let I_B : Ideal (𝓞 K) := Ideal.span {(B : 𝓞 K)}
  have hIB_ne : I_B ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hB.ne')
  let badPrimes : Finset (Ideal (𝓞 K)) :=
    (UniqueFactorizationMonoid.normalizedFactors I_B).toFinset
  have hbad_prime : ∀ P ∈ badPrimes, Prime P := fun P hP =>
    UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  have hbad_iff : ∀ (I : Ideal (𝓞 K)), I ≠ ⊥ →
      (Nat.Coprime (Ideal.absNorm I) B ↔ ∀ P ∈ badPrimes, ¬ (P ∣ I)) := by
    intro I hI
    constructor
    · intro hcop P hP hPI
      have hPp := hbad_prime P hP
      have hPIB : P ∣ I_B :=
        UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hP)
      let v : FinPlace K := primeToFinPlace K hPp
      have hp_mem : (B : 𝓞 K) ∈ P :=
        (Ideal.dvd_iff_le.mp hPIB) (Ideal.mem_span_singleton_self _)
      have hp_dvd_B : v.resPrime.val ∣ B := (v.natCast_mem B).mp hp_mem
      have hp_dvd_NI : v.resPrime.val ∣ Ideal.absNorm I := by
        have h1 : Ideal.absNorm P ∣ Ideal.absNorm I :=
          Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hPI)
        have h2 : v.resPrime.val ∣ Ideal.absNorm P := by
          change v.resPrime.val ∣ Ideal.absNorm v.asIdeal
          rw [v.absNorm_eq]; exact dvd_pow_self _ v.f_pos.ne'
        exact h2.trans h1
      have hdvd1 : v.resPrime.val ∣ 1 := by
        rw [← Nat.coprime_iff_gcd_eq_one.mp hcop]
        exact Nat.dvd_gcd hp_dvd_NI hp_dvd_B
      exact v.resPrime.property.not_dvd_one hdvd1
    · intro hno
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
      have hpI : p ∣ Ideal.absNorm I := hdvd.trans (Nat.gcd_dvd_left _ _)
      have hpB : p ∣ B := hdvd.trans (Nat.gcd_dvd_right _ _)
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      obtain ⟨P, hPmax, hPunder, hPI⟩ :=
        Ideal.exists_isMaximal_dvd_of_dvd_absNorm hpZ I (by exact_mod_cast hpI)
      have hPne : P ≠ ⊥ := ideal_ne_bot_of_dvd K hI hPI
      have hPp : Prime P := Ideal.prime_of_isPrime hPne hPmax.isPrime
      have hpP : (p : 𝓞 K) ∈ P := by
        have : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
        rw [← hPunder] at this
        simpa using this
      have hBP : (B : 𝓞 K) ∈ P := by
        obtain ⟨c, rfl⟩ := hpB
        rw [Nat.cast_mul]; exact P.mul_mem_right _ hpP
      have hPIB : P ∣ I_B := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hBP))
      have hPmem : P ∈ badPrimes := by
        rw [Multiset.mem_toFinset]
        have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          hPp.ne_zero (show I_B ≠ 0 from hIB_ne)).mp hPIB
        rw [ideal_normalizedFactors_prime K hPp] at hle
        exact Multiset.subset_of_le hle (Multiset.mem_singleton_self P)
      exact hno P hPmem hPI
  obtain ⟨hP_cont, hP_ne, hP_eq_L, hbad_summ⟩ := badPrimes_finPoly_props K χ badPrimes hbad_prime
  dsimp only at hP_eq_L hbad_summ
  refine ⟨_, hP_cont, hP_ne, fun {s} hs => ?_⟩
  rw [← hP_eq_L s, mul_comm, twistedL, ← LSeries_convolution' (hbad_summ s) (twistedL_summable K χ hs)]
  refine LSeries_congr (fun {n} hn => ?_) s
  rw [LSeries.convolution_def]
  dsimp only
  let indBad : Ideal (𝓞 K) → ℂ := fun J =>
    if J ∈ badPrimes.powerset.image (fun T => ∏ P ∈ T, P) then
      (-1 : ℂ) ^ (UniqueFactorizationMonoid.normalizedFactors J).card
    else 0
  have hterm : ∀ ab ∈ n.divisorsAntidiagonal,
      (∑ I ∈ idealsOfNorm K ab.1,
        if I ∈ badPrimes.powerset.image (fun T => ∏ P ∈ T, P) then
          χ (Ideal.absNorm I) * (-1 : ℂ) ^ (UniqueFactorizationMonoid.normalizedFactors I).card
        else 0) * (χ ab.2 * (idealCount K ab.2 : ℂ)) =
      χ n * ((∑ J ∈ idealsOfNorm K ab.1, indBad J) * (idealCount K ab.2 : ℂ)) := by
    intro ab hab
    have hmul : ab.1 * ab.2 = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have h1 : (∑ I ∈ idealsOfNorm K ab.1,
        if I ∈ badPrimes.powerset.image (fun T => ∏ P ∈ T, P) then
          χ (Ideal.absNorm I) * (-1 : ℂ) ^ (UniqueFactorizationMonoid.normalizedFactors I).card
        else 0) = χ ab.1 * ∑ J ∈ idealsOfNorm K ab.1, indBad J := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J hJ => ?_
      dsimp [indBad]
      rw [((mem_idealsOfNorm K).mp hJ).2]
      split_ifs <;> ring
    calc _ = (χ ab.1 * ∑ J ∈ idealsOfNorm K ab.1, indBad J) * (χ ab.2 * (idealCount K ab.2 : ℂ)) := by rw [h1]
      _ = (χ ab.1 * χ ab.2) * ((∑ J ∈ idealsOfNorm K ab.1, indBad J) * (idealCount K ab.2 : ℂ)) := by ring
      _ = χ n * ((∑ J ∈ idealsOfNorm K ab.1, indBad J) * (idealCount K ab.2 : ℂ)) := by
          rw [← map_mul, ← Nat.cast_mul, hmul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ideal_conv_one_right K indBad (Nat.pos_of_ne_zero hn)]
  have hinner : ∀ I ∈ idealsOfNorm K n,
      (∑ J ∈ idealDivisors K I, indBad J) = if Nat.Coprime n B then 1 else 0 := by
    intro I hI
    have hIne := ne_bot_of_mem_idealsOfNorm K hI
    have hnorm := ((mem_idealsOfNorm K).mp hI).2
    let S_I : Finset (Ideal (𝓞 K)) := badPrimes.filter (fun P => P ∣ I)
    have hfilt : (∑ J ∈ idealDivisors K I, indBad J) = ∑ T ∈ S_I.powerset, (-1 : ℂ) ^ T.card := by
      dsimp [indBad]
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun T _ => ∏ P ∈ T, P) ?_ ?_ ?_ ?_
      · intro T hT
        have hTsub : T ⊆ S_I := Finset.mem_powerset.mp hT
        have hTbad : T ⊆ badPrimes := fun P hP => (Finset.mem_filter.mp (hTsub hP)).1
        have hTp : ∀ P ∈ T, Prime P := fun P hP => hbad_prime P (hTbad hP)
        have hTne := ideal_prod_ne_bot_of_prime K hTp
        have hnf := ideal_normalizedFactors_prod_finset K hTp
        rw [Finset.mem_filter, mem_idealDivisors K hIne,
          UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
            (show ∏ P ∈ T, P ≠ 0 from hTne) (show I ≠ 0 from hIne), hnf]
        refine ⟨?_, Finset.mem_image.mpr ⟨T, Finset.mem_powerset.mpr hTbad, rfl⟩⟩
        rw [Multiset.le_iff_count]
        intro P
        by_cases hPT : P ∈ T
        · have h1 : Multiset.count P T.val = 1 :=
            le_antisymm (Multiset.nodup_iff_count_le_one.mp T.nodup P) (Multiset.count_pos.mpr hPT)
          rw [h1]
          have hPI : P ∣ I := (Finset.mem_filter.mp (hTsub hPT)).2
          have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
            (hTp P hPT).ne_zero (show I ≠ 0 from hIne)).mp hPI
          rw [ideal_normalizedFactors_prime K (hTp P hPT)] at hle
          exact Multiset.count_pos.mpr (Multiset.subset_of_le hle (Multiset.mem_singleton_self P))
        · rw [Multiset.count_eq_zero.mpr hPT]; exact Nat.zero_le _
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 := ideal_normalizedFactors_prod_finset K
          (fun P hP => hbad_prime P (Finset.mem_filter.mp (Finset.mem_powerset.mp hT₁ hP)).1)
        have h2 := ideal_normalizedFactors_prod_finset K
          (fun P hP => hbad_prime P (Finset.mem_filter.mp (Finset.mem_powerset.mp hT₂ hP)).1)
        rw [heq] at h1
        exact Finset.val_injective (h1.symm.trans h2)
      · intro J hJ
        rw [Finset.mem_filter, mem_idealDivisors K hIne] at hJ
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hJ.2
        refine ⟨T, Finset.mem_powerset.mpr fun P hP => Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mp hT hP, ?_⟩, rfl⟩
        have hPdvd : P ∣ ∏ Q ∈ T, Q := Finset.dvd_prod_of_mem (fun Q : Ideal (𝓞 K) => Q) hP
        exact dvd_trans hPdvd hJ.1
      · intro T hT
        have hTbad : T ⊆ badPrimes := fun P hP => (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hP)).1
        rw [ideal_normalizedFactors_prod_finset K (fun P hP => hbad_prime P (hTbad hP)),
          Finset.card_def]
    rw [hfilt]
    have hpow_int : (∑ T ∈ S_I.powerset, (-1 : ℂ) ^ T.card) =
        ((∑ T ∈ S_I.powerset, (-1 : ℤ) ^ T.card : ℤ) : ℂ) := by
      rw [Int.cast_sum]; refine Finset.sum_congr rfl fun T _ => by simp
    rw [hpow_int, sum_powerset_neg_one_pow]
    have hSI_empty : S_I = ∅ ↔ Nat.Coprime n B := by
      rw [← hnorm, hbad_iff I hIne, Finset.eq_empty_iff_forall_notMem]
      simp [S_I]
    by_cases hcop : Nat.Coprime n B
    · simp [hcop, hSI_empty.mpr hcop]
    · simp [hcop, mt hSI_empty.mp hcop]
  rw [Finset.sum_congr rfl hinner]
  split_ifs with hcop
  · rw [Finset.sum_const, nsmul_eq_mul, card_idealsOfNorm, mul_one]
  · simp

private lemma twistedL_one_eq_dedekindZeta (s : ℂ) :
    twistedL K 1 (1 : DirichletCharacter ℂ 1) s = NumberField.dedekindZeta K s := by
  rw [twistedL, NumberField.dedekindZeta]
  refine LSeries_congr (fun {n} hn => ?_) s
  have hu : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
  rw [MulChar.one_apply hu, one_mul, idealCount, ite_eq_right hn]

/-- Clearing `s = 1` for a nonprincipal character `χ` whenever there exists an extension `K'`
whose ideal counts satisfy `a_{K'}(n) = (a_K * (χ · a_K))(n)` for all `n` coprime to `B > 0`. -/
private lemma twistedF_one_ne_zero_of_coprime_conv {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (χ : DirichletCharacter ℂ M) (hχ : χ ≠ 1)
    (K' : Type*) [Field K'] [NumberField K']
    (B : ℕ) (hB : 0 < B)
    (hconv : ∀ n : ℕ, 0 < n → Nat.Coprime n B →
      (idealCount K' n : ℂ) =
        ∑ ab ∈ n.divisorsAntidiagonal,
          (idealCount K ab.1 : ℂ) * (χ ab.2 * (idealCount K ab.2 : ℂ))) :
    twistedF K hM χ 1 ≠ 0 := by
  obtain ⟨PK', hPK'_cont, hPK'_ne, hPK'_eq⟩ :=
    LSeries_coprime_eq_mul_finPoly K' (1 : DirichletCharacter ℂ 1) hB
  obtain ⟨PK, hPK_cont, hPK_ne, hPK_eq⟩ :=
    LSeries_coprime_eq_mul_finPoly K (1 : DirichletCharacter ℂ 1) hB
  obtain ⟨PKχ, hPKχ_cont, hPKχ_ne, hPKχ_eq⟩ :=
    LSeries_coprime_eq_mul_finPoly K χ hB
  have hident : ∀ s : ℝ, 1 < s →
      (((s : ℂ) - 1) * NumberField.dedekindZeta K' s) * PK' s =
      (((s : ℂ) - 1) * NumberField.dedekindZeta K s) * twistedF K hM χ s * (PK s * PKχ s) := by
    intro s hs
    have hs' : 1 < (s : ℂ).re := by simpa using hs
    have h1 := hPK'_eq hs'
    have h2 := hPK_eq hs'
    have h3 := hPKχ_eq hs'
    rw [twistedL_one_eq_dedekindZeta K'] at h1
    rw [twistedL_one_eq_dedekindZeta K] at h2
    have hF : twistedF K hM χ s = twistedL K M χ s := by
      rw [twistedF_eq K hM χ hs', ite_eq_right hχ]
    -- Show `LSeries (coprime a_{K'}) s = LSeries (coprime a_K) s * LSeries (coprime (χ · a_K)) s`
    have hs_aK : LSeriesSummable
        (fun n => if Nat.Coprime n B then (1 : DirichletCharacter ℂ 1) n * (idealCount K n : ℂ) else 0) s := by
      refine LSeriesSummable_of_norm_le_idealCount K (fun n => ?_) hs'
      split_ifs
      · rw [norm_mul, Complex.norm_natCast]
        calc ‖(1 : DirichletCharacter ℂ 1) n‖ * (idealCount K n : ℝ) ≤ 1 * (idealCount K n : ℝ) :=
              mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one (1 : DirichletCharacter ℂ 1) n)
                (Nat.cast_nonneg _)
          _ = (idealCount K n : ℝ) := one_mul _
      · simp
    have hs_aKχ : LSeriesSummable
        (fun n => if Nat.Coprime n B then χ n * (idealCount K n : ℂ) else 0) s := by
      refine LSeriesSummable_of_norm_le_idealCount K (fun n => ?_) hs'
      split_ifs
      · rw [norm_mul, Complex.norm_natCast]
        calc ‖χ n‖ * (idealCount K n : ℝ) ≤ 1 * (idealCount K n : ℝ) :=
              mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ n) (Nat.cast_nonneg _)
          _ = (idealCount K n : ℝ) := one_mul _
      · simp
    have hconv_L :
        LSeries (fun n => if Nat.Coprime n B then (1 : DirichletCharacter ℂ 1) n * (idealCount K' n : ℂ) else 0) s =
        LSeries (fun n => if Nat.Coprime n B then (1 : DirichletCharacter ℂ 1) n * (idealCount K n : ℂ) else 0) s *
        LSeries (fun n => if Nat.Coprime n B then χ n * (idealCount K n : ℂ) else 0) s := by
      rw [← LSeries_convolution' hs_aK hs_aKχ]
      refine LSeries_congr (fun {n} hn => ?_) s
      rw [LSeries.convolution_def]
      dsimp only
      by_cases hcop : Nat.Coprime n B
      · have hu1 : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
        split_ifs
        rw [MulChar.one_apply hu1, one_mul, hconv n (Nat.pos_of_ne_zero hn) hcop]
        refine Finset.sum_congr rfl fun ab hab => ?_
        have hmul : ab.1 * ab.2 = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
        have hcop1 : Nat.Coprime ab.1 B := hcop.coprime_dvd_left ⟨ab.2, hmul.symm⟩
        have hcop2 : Nat.Coprime ab.2 B := hcop.coprime_dvd_left ⟨ab.1, by linarith⟩
        have hu1' : IsUnit (ab.1 : ZMod 1) := isUnit_of_subsingleton _
        split_ifs
        rw [MulChar.one_apply hu1', one_mul]
      · rw [ite_eq_right hcop]
        symm
        refine Finset.sum_eq_zero fun ab hab => ?_
        have hmul : ab.1 * ab.2 = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
        by_cases h1 : Nat.Coprime ab.1 B
        · have h2 : ¬ Nat.Coprime ab.2 B := fun h2 => hcop (hmul ▸ h1.mul_left h2)
          rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
    rw [h1, h2, h3] at hconv_L
    rw [hF]
    calc (((s : ℂ) - 1) * NumberField.dedekindZeta K' s) * PK' s
        = ((s : ℂ) - 1) * (NumberField.dedekindZeta K' s * PK' s) := by ring
      _ = ((s : ℂ) - 1) * ((NumberField.dedekindZeta K s * PK s) * (twistedL K M χ s * PKχ s)) := by
          rw [hconv_L]
      _ = (((s : ℂ) - 1) * NumberField.dedekindZeta K s) * twistedL K M χ s * (PK s * PKχ s) := by ring
  -- Take limit as `s → 1⁺` using Mathlib's Dedekind zeta residue formula!
  have hofReal : Tendsto (fun s : ℝ => (s : ℂ)) (nhdsWithin 1 (Ioi 1)) (nhds (1 : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hlhs : Tendsto (fun s : ℝ => (((s : ℂ) - 1) * NumberField.dedekindZeta K' s) * PK' s)
      (nhdsWithin 1 (Ioi 1)) (nhds ((NumberField.dedekindZeta_residue K' : ℂ) * PK' 1)) :=
    (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K').mul (hPK'_cont.tendsto.comp hofReal)
  have hF_cont : ContinuousAt (twistedF K hM χ) 1 := by
    have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    exact (twistedF_diff K hM χ (by rw [one_re]; linarith [div_pos one_pos hd])).continuousAt
  have hrhs : Tendsto (fun s : ℝ =>
      (((s : ℂ) - 1) * NumberField.dedekindZeta K s) * twistedF K hM χ s * (PK s * PKχ s))
      (nhdsWithin 1 (Ioi 1))
      (nhds ((NumberField.dedekindZeta_residue K : ℂ) * twistedF K hM χ 1 * (PK 1 * PKχ 1))) :=
    ((NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).mul (hF_cont.tendsto.comp hofReal)).mul
      ((hPK_cont.tendsto.comp hofReal).mul (hPKχ_cont.tendsto.comp hofReal))
  have hlhs' : Tendsto (fun s : ℝ =>
      (((s : ℂ) - 1) * NumberField.dedekindZeta K s) * twistedF K hM χ s * (PK s * PKχ s))
      (nhdsWithin 1 (Ioi 1)) (nhds ((NumberField.dedekindZeta_residue K' : ℂ) * PK' 1)) :=
    hlhs.congr' (eventually_nhdsWithin_of_forall fun s hs => hident s hs)
  have heq : (NumberField.dedekindZeta_residue K' : ℂ) * PK' 1 =
      (NumberField.dedekindZeta_residue K : ℂ) * twistedF K hM χ 1 * (PK 1 * PKχ 1) :=
    tendsto_nhds_unique hlhs' hrhs
  intro hF0
  rw [hF0, mul_zero, zero_mul] at heq
  exact mul_ne_zero (ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_pos K').ne') hPK'_ne heq

/-! ### Zero-free strip and `twistedD` bound (reusing `PrimeEstimate.{disk_lower, disk_free}`) -/

private def widthK (d : ℕ) (L : ℝ) : ℝ := 1 / (10^9 * (d : ℝ) * L)
private def heightK (L : ℝ) : ℝ := Real.exp (10 * L)

private lemma disk_re_lt {c z : ℂ} {r : ℝ} (hz : z ∈ ball c r) : c.re - r < z.re := by
  have := re_le_norm (c - z)
  rw [sub_re, ← dist_eq, dist_comm] at this
  linarith [mem_ball.mp hz]

private lemma twisted_ratio_bound {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (ψ : DirichletCharacter ℂ M) :
    ∀ᶠ L : ℝ in atTop, ∀ c : ℂ,
      1 + widthK (Module.finrank ℚ K) L ≤ c.re → c.re ≤ 2 → |c.im| ≤ 4 * heightK L →
      ∀ z ∈ ball c (1 / (2 * (Module.finrank ℚ K : ℝ))),
        ‖twistedF K hM ψ z‖ ≤ Real.exp (21 * L) * ‖twistedF K hM ψ c‖ := by
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  obtain ⟨CF, hCF_pos, hCF⟩ := twistedF_bound K hM ψ
  obtain ⟨Clow, hClow_pos, hClow⟩ := twistedL_lower_const K
  let Kbig : ℝ := 64 * CF * Clow * (10^9 * (d : ℝ)) ^ 2
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (Real.tendsto_exp_div_pow_atTop 2).eventually (eventually_ge_atTop Kbig)] with L hL hbig
  intro c hc hc2 him z hz
  have hw_pos : 0 < widthK d L := by unfold widthK; positivity
  have hc_gt1 : 1 < c.re := by linarith
  have hR_le : 1 / (2 * (d : ℝ)) ≤ 1 / 2 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hz_re : 1 - 1 / (2 * (d : ℝ)) ≤ z.re := by linarith [disk_re_lt hz]
  have hH_ge1 : 1 ≤ heightK L := Real.one_le_exp (by linarith)
  have hz_norm : ‖z‖ + 1 ≤ 8 * heightK L := by
    have h1 : ‖z‖ ≤ ‖c‖ + 1 / (2 * (d : ℝ)) := by
      have htri := dist_triangle z c 0
      rw [dist_zero_right, dist_zero_right] at htri
      linarith [mem_ball.mp hz]
    have h2 : ‖c‖ ≤ 2 + 4 * heightK L := by
      have hn := norm_le_abs_re_add_abs_im c
      rw [abs_of_pos (by linarith)] at hn
      linarith
    linarith
  have hFz : ‖twistedF K hM ψ z‖ ≤ 64 * CF * (heightK L) ^ 2 := by
    calc ‖twistedF K hM ψ z‖ ≤ CF * (‖z‖ + 1) ^ 2 := hCF hz_re
      _ ≤ CF * (8 * heightK L) ^ 2 := by gcongr
      _ = 64 * CF * (heightK L) ^ 2 := by ring
  have hFc_low : (widthK d L) ^ 2 / Clow ≤ ‖twistedF K hM ψ c‖ := by
    have hLlow : (c.re - 1) / Clow ≤ ‖twistedL K M ψ c‖ :=
      (div_le_iff₀ hClow_pos).mpr (by linarith [hClow ψ hc_gt1 hc2])
    have hw_le : widthK d L ≤ c.re - 1 := by linarith
    have hw_sq : (widthK d L) ^ 2 ≤ (c.re - 1) ^ 2 := pow_le_pow_left₀ hw_pos.le hw_le 2
    rw [twistedF_eq K hM ψ hc_gt1]
    split_ifs
    · rw [norm_mul]
      have hsub : c.re - 1 ≤ ‖c - 1‖ := by simpa using re_le_norm (c - 1)
      calc (widthK d L) ^ 2 / Clow
          ≤ (c.re - 1) ^ 2 / Clow := div_le_div_of_nonneg_right hw_sq hClow_pos.le
        _ = (c.re - 1) * ((c.re - 1) / Clow) := by ring
        _ ≤ ‖c - 1‖ * ‖twistedL K M ψ c‖ := mul_le_mul hsub hLlow (by positivity) (norm_nonneg _)
    · have hle1 : c.re - 1 ≤ 1 := by linarith
      have hsq_le : (c.re - 1) ^ 2 ≤ c.re - 1 := by nlinarith
      calc (widthK d L) ^ 2 / Clow
          ≤ (c.re - 1) / Clow := div_le_div_of_nonneg_right (hw_sq.trans hsq_le) hClow_pos.le
        _ ≤ ‖twistedL K M ψ c‖ := hLlow
  have hcenter : 64 * CF ≤ Real.exp L * ‖twistedF K hM ψ c‖ := by
    have hexp_ge : Kbig * L ^ 2 ≤ Real.exp L := (le_div_iff₀ (by positivity)).mp hbig
    calc 64 * CF
        = (Kbig * L ^ 2) * ((widthK d L) ^ 2 / Clow) := by
          dsimp [Kbig, widthK]
          have hL0 : L ≠ 0 := by linarith
          field_simp [hL0, hd_pos.ne', hClow_pos.ne']
      _ ≤ Real.exp L * ‖twistedF K hM ψ c‖ :=
          mul_le_mul hexp_ge hFc_low (by positivity) (Real.exp_pos L).le
  calc ‖twistedF K hM ψ z‖
      ≤ 64 * CF * (heightK L) ^ 2 := hFz
    _ ≤ (Real.exp L * ‖twistedF K hM ψ c‖) * (heightK L) ^ 2 :=
        mul_le_mul_of_nonneg_right hcenter (by positivity)
    _ = Real.exp (21 * L) * ‖twistedF K hM ψ c‖ := by
        rw [heightK, sq, show Real.exp L * ‖twistedF K hM ψ c‖ * (Real.exp (10 * L) * Real.exp (10 * L)) =
          (Real.exp L * Real.exp (10 * L) * Real.exp (10 * L)) * ‖twistedF K hM ψ c‖ by ring,
          ← Real.exp_add, ← Real.exp_add]
        congr 2; ring

private lemma twistedW_strip {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (ψ : DirichletCharacter ℂ M) :
    ∀ᶠ L : ℝ in atTop, ∀ c : ℂ,
      1 + widthK (Module.finrank ℚ K) L ≤ c.re → c.re ≤ 2 → |c.im| ≤ 4 * heightK L →
      (twistedW K M ψ c).re ≤ (if ψ = 1 then ‖c - 1‖⁻¹ else 0) + 2688 * (Module.finrank ℚ K : ℝ) * L ∧
        ∀ ρ : ℂ, dist ρ c < 1 / (8 * (Module.finrank ℚ K : ℝ)) → twistedF K hM ψ ρ = 0 →
          (twistedW K M ψ c).re ≤ (if ψ = 1 then ‖c - 1‖⁻¹ else 0) +
            2688 * (Module.finrank ℚ K : ℝ) * L - (1 / (c - ρ)).re := by
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  filter_upwards [eventually_ge_atTop (1 : ℝ), twisted_ratio_bound K hM ψ] with L hL hrat
  intro c hc hc2 him
  have hw_pos : 0 < widthK d L := by unfold widthK; positivity
  have hc_gt1 : 1 < c.re := by linarith
  have hR_pos : (0 : ℝ) < 1 / (2 * (d : ℝ)) := by positivity
  have hFdiff : DifferentiableOn ℂ (twistedF K hM ψ) (ball c (1 / (2 * (d : ℝ)))) := fun z hz => by
    have hzre : 1 - 1 / (d : ℝ) < z.re := by
      have : 1 / (2 * (d : ℝ)) < 1 / (d : ℝ) := by
        exact one_div_lt_one_div_of_lt hd_pos (by linarith)
      linarith [disk_re_lt hz]
    exact (twistedF_diff K hM ψ hzre).differentiableWithinAt
  have hl : ∀ z ∈ ball c (1 / (2 * (d : ℝ))), twistedF K hM ψ z = 0 → z.re ≤ c.re :=
    fun z _ hz0 => le_of_not_gt fun hgt => twistedF_ne K hM ψ (hc_gt1.trans hgt) hz0
  obtain ⟨h1, h2⟩ := PrimeEstimate.disk_lower hR_pos (by linarith : 0 < 21 * L)
    hFdiff (twistedF_ne K hM ψ hc_gt1) hl (hrat c hc hc2 him)
  have hconst : 64 * (21 * L) / (1 / (2 * (d : ℝ))) = 2688 * (d : ℝ) * L := by
    field_simp; ring
  rw [hconst] at h1 h2
  rw [twistedW_eq_twistedF K hM ψ hc_gt1, sub_re]
  have hpole : ((if ψ = 1 then 1 / (c - 1) else (0 : ℂ))).re ≤
      (if ψ = 1 then ‖c - 1‖⁻¹ else 0) := by
    split_ifs
    · have hp := re_le_norm (1 / (c - 1))
      rw [norm_div, norm_one, one_div ‖c - 1‖] at hp
      exact hp
    · simp
  refine ⟨by linarith, fun ρ hρ hFρ => ?_⟩
  have hρ' : ρ ∈ ball c ((1 / (2 * (d : ℝ))) / 4) := by
    rw [mem_ball]
    calc dist ρ c < 1 / (8 * (d : ℝ)) := hρ
      _ = (1 / (2 * (d : ℝ))) / 4 := by ring
  linarith [h2 ρ hρ' hFρ]

/-- Zero-free strip and logarithmic derivative bound for `twistedD K hM χ`, assuming only
`twistedF K hM χ 1 ≠ 0` when `χ` is a real quadratic character. -/
private lemma twistedD_strip {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (χ : DirichletCharacter ℂ M)
    (hF1 : χ ≠ 1 → χ ^ 2 = 1 → twistedF K hM χ 1 ≠ 0) :
    ∀ᶠ L : ℝ in atTop,
      1 ≤ L ∧ 10^14 * (Module.finrank ℚ K : ℝ) * L ^ 2 ≤ Real.exp L ∧
      ∀ z : ℂ, 1 - widthK (Module.finrank ℚ K) L ≤ z.re →
        z.re ≤ 1 + widthK (Module.finrank ℚ K) L → |z.im| ≤ heightK L →
        DifferentiableAt ℂ (twistedD K hM χ) z ∧ ‖twistedD K hM χ z‖ ≤ Real.exp L := by
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  -- When `χ ^ 2 = 1`, `twistedF K hM χ 1 ≠ 0` holds, so continuity gives a fixed ball `‖z - 1‖ < 2 δ` free of zeros
  have hdelta : ∃ δ : ℝ, 0 < δ ∧ (χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ < 2 * δ → twistedF K hM χ z ≠ 0) := by
    by_cases hsq : χ ^ 2 = 1
    · have hne1 : twistedF K hM χ 1 ≠ 0 := by
        by_cases hχ1 : χ = 1
        · subst hχ1; exact twistedF_one_principal K hM
        · exact hF1 hχ1 hsq
      have hcont : ContinuousAt (twistedF K hM χ) 1 :=
        (twistedF_diff K hM χ (by rw [one_re]; linarith [div_pos one_pos hd_pos])).continuousAt
      have hev : ∀ᶠ z in nhds (1 : ℂ), twistedF K hM χ z ≠ 0 := hcont.eventually_ne hne1
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨r / 2, by positivity, fun _ z hz => hr (by rw [dist_eq_norm]; linarith)⟩
    · exact ⟨1, one_pos, fun h => (hsq h).elim⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := hdelta
  -- Eventually large `L` ensuring all strip inequalities hold simultaneously
  let Kexp : ℝ := max (10^14 * (d : ℝ)) (42 * 10^9 * (d : ℝ) + 1)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (δ⁻¹),
    eventually_ge_atTop (1 / (10^6 * (d : ℝ) * δ)),
    (Real.tendsto_exp_div_pow_atTop 2).eventually (eventually_ge_atTop Kexp),
    twisted_ratio_bound K hM χ,
    twistedW_strip K hM 1,
    twistedW_strip K hM χ,
    twistedW_strip K hM (χ ^ 2)] with L hL hLδ hLwδ hbig hrat hW1 hWχ hWχ2
  have hw_pos : 0 < widthK d L := by unfold widthK; positivity
  have hw_le : widthK d L ≤ 1 / (10^9 * (d : ℝ)) := by
    unfold widthK
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hH_ge1 : 1 ≤ heightK L := Real.one_le_exp (by linarith)
  have hexp_ge : Kexp * L ^ 2 ≤ Real.exp L := (le_div_iff₀ (by positivity)).mp hbig
  -- Step 1: Zero-free region `1 - 100 * widthK d L ≤ ρ.re`, `|ρ.im| ≤ 2 * heightK L`
  have hzf : ∀ ρ : ℂ, 1 - 100 * widthK d L ≤ ρ.re → |ρ.im| ≤ 2 * heightK L →
      twistedF K hM χ ρ ≠ 0 := by
    intro ρ hre him hFρ
    have hρ_le1 : ρ.re ≤ 1 := le_of_not_gt fun hgt => twistedF_ne K hM χ hgt hFρ
    let t := ρ.im
    let σ := 1 + 1000 * widthK d L
    have hσ_gt1 : 1 < σ := by dsimp [σ]; linarith
    have hσ_ge : 1 + widthK d L ≤ σ := by dsimp [σ]; linarith
    have hσ_le2 : σ ≤ 2 := by
      dsimp [σ]
      have : widthK d L ≤ 1 / 10^9 := hw_le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
      linarith
    have h341 := twistedW_three_four_one K χ hσ_gt1 t
    have h1 := (hW1 ⟨σ, 0⟩ hσ_ge hσ_le2 (by simp; linarith)).1
    have h2 := (hWχ ⟨σ, t⟩ hσ_ge hσ_le2 (by dsimp [t]; linarith)).2 ρ
    have h3 := (hWχ2 ⟨σ, 2 * t⟩ hσ_ge hσ_le2 (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; dsimp [t]; linarith)).1
    have hp : 0 < σ - ρ.re := by dsimp [σ]; linarith
    have hp' : σ - ρ.re ≤ 1100 * widthK d L := by dsimp [σ]; linarith
    have he_diff : (⟨σ, t⟩ : ℂ) - ρ = ((σ - ρ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [t]
    have hdist : dist ρ ⟨σ, t⟩ < 1 / (8 * (d : ℝ)) := by
      rw [dist_comm, dist_eq, he_diff, Complex.norm_real, Real.norm_of_nonneg hp.le]
      calc σ - ρ.re ≤ 1100 * widthK d L := hp'
        _ ≤ 1100 * (1 / (10^9 * (d : ℝ))) := mul_le_mul_of_nonneg_left hw_le (by norm_num)
        _ < 1 / (8 * (d : ℝ)) := by
            rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
            linarith
    specialize h2 hdist hFρ
    rw [he_diff, ← ofReal_one, ← ofReal_div, ofReal_re, ofReal_one] at h2
    have he1 : ‖(⟨σ, 0⟩ : ℂ) - 1‖⁻¹ = 1000000 * (d : ℝ) * L := by
      have hmk : (⟨σ, 0⟩ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by apply Complex.ext <;> simp
      rw [hmk, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      dsimp [σ, widthK]
      rw [add_sub_cancel_left]
      field_simp [hd_pos.ne', (show L ≠ 0 by linarith)]
      ring
    have hinv : 900000 * (d : ℝ) * L ≤ 1 / (σ - ρ.re) := by
      refine le_trans ?_ (one_div_le_one_div_of_le hp hp')
      dsimp [widthK]
      rw [mul_one_div, one_div_div]
      have : 900000 * (d : ℝ) * L * 1100 ≤ 10^9 * (d : ℝ) * L := by nlinarith [mul_pos hd_pos (show 0 < L by linarith)]
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 1100)).mpr this
    -- Bound the pole terms at `⟨σ, t⟩` (only if `χ = 1`) and `⟨σ, 2 * t⟩` (only if `χ ^ 2 = 1`)
    have hpole_t : (if χ = 1 then ‖(⟨σ, t⟩ : ℂ) - 1‖⁻¹ else 0) ≤ (d : ℝ) * L := by
      split_ifs with hχ1
      · have hsq : χ ^ 2 = 1 := by simp [hχ1]
        have hnorm_ge : 2 * δ ≤ ‖ρ - 1‖ := not_lt.mp fun hlt => hδ hsq ρ hlt hFρ
        have hw100 : 100 * widthK d L ≤ δ := by
          dsimp [widthK]
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          have h2 : 1 ≤ L * (10^6 * (d : ℝ) * δ) := (div_le_iff₀ (by positivity)).mp hLwδ
          nlinarith
        have ht_ge : δ ≤ |t| := by
          have hn := norm_le_abs_re_add_abs_im (ρ - 1)
          rw [sub_re, one_re, abs_of_nonpos (by linarith), sub_im, one_im, sub_zero] at hn
          dsimp [t]; linarith
        have hct : δ ≤ ‖(⟨σ, t⟩ : ℂ) - 1‖ :=
          ht_ge.trans (by simpa using abs_im_le_norm ((⟨σ, t⟩ : ℂ) - 1))
        calc ‖(⟨σ, t⟩ : ℂ) - 1‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ_pos hct
          _ ≤ L := hLδ
          _ ≤ (d : ℝ) * L := le_mul_of_one_le_left (by linarith) hd_ge1
      · positivity
    have hpole_2t : (if χ ^ 2 = 1 then ‖(⟨σ, 2 * t⟩ : ℂ) - 1‖⁻¹ else 0) ≤ (d : ℝ) * L := by
      split_ifs with hsq
      · have hnorm_ge : 2 * δ ≤ ‖ρ - 1‖ := not_lt.mp fun hlt => hδ hsq ρ hlt hFρ
        have hw100 : 100 * widthK d L ≤ δ := by
          dsimp [widthK]
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          have h2 : 1 ≤ L * (10^6 * (d : ℝ) * δ) := (div_le_iff₀ (by positivity)).mp hLwδ
          nlinarith
        have ht_ge : δ ≤ |t| := by
          have hn := norm_le_abs_re_add_abs_im (ρ - 1)
          rw [sub_re, one_re, abs_of_nonpos (by linarith), sub_im, one_im, sub_zero] at hn
          dsimp [t]; linarith
        have h2t : δ ≤ |2 * t| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        have hct : δ ≤ ‖(⟨σ, 2 * t⟩ : ℂ) - 1‖ :=
          h2t.trans (by simpa using abs_im_le_norm ((⟨σ, 2 * t⟩ : ℂ) - 1))
        calc ‖(⟨σ, 2 * t⟩ : ℂ) - 1‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ_pos hct
          _ ≤ L := hLδ
          _ ≤ (d : ℝ) * L := le_mul_of_one_le_left (by linarith) hd_ge1
      · positivity
    simp only [ite_true] at h1
    have hdL_pos : 0 < (d : ℝ) * L := mul_pos hd_pos (by linarith)
    linarith only [h341, h1, h2, h3, he1, hinv, hpole_t, hpole_2t, hdL_pos]
  -- Step 2: Deduce `DifferentiableAt` and `‖twistedD z‖ ≤ exp L` on `1 - w ≤ z.re ≤ 1 + w`, `|z.im| ≤ H`
  refine ⟨hL, (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg L)).trans hexp_ge,
    fun z hl hr hi => ?_⟩
  let c : ℂ := ⟨1 + widthK d L, z.im⟩
  have hc_re : c.re = 1 + widthK d L := rfl
  have hz_dist : dist z c ≤ 2 * widthK d L := by
    rw [dist_eq]
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [sub_re, sub_im, hc_re, show z.im - c.im = 0 by simp [c],
      abs_zero, add_zero, abs_of_nonpos (by linarith)]
    linarith
  have h8w_lt : 8 * widthK d L ≤ 1 / (2 * (d : ℝ)) := by
    calc 8 * widthK d L ≤ 8 * (1 / (10^9 * (d : ℝ))) := mul_le_mul_of_nonneg_left hw_le (by norm_num)
      _ ≤ 1 / (2 * (d : ℝ)) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
  have hn : ∀ w ∈ ball c (8 * widthK d L), twistedF K hM χ w ≠ 0 := by
    intro w hw
    apply hzf w (by linarith [disk_re_lt hw])
    have hi' := abs_im_le_norm (w - c)
    rw [sub_im, ← dist_eq, show c.im = z.im from rfl] at hi'
    have h8w_le1 : 8 * widthK d L ≤ 1 := h8w_lt.trans ((div_le_one (by positivity)).mpr (by linarith))
    linarith [abs_sub_abs_le_abs_sub w.im z.im, mem_ball.mp hw]
  have hz_re_gt : 1 - 1 / (d : ℝ) < z.re := by
    have : widthK d L < 1 / (d : ℝ) := hw_le.trans_lt
      (one_div_lt_one_div_of_lt hd_pos (by linarith))
    linarith
  refine ⟨twistedD_diff K hM χ hz_re_gt (hn z (mem_ball.mpr (by linarith))), ?_⟩
  have hsub : ball c (8 * widthK d L) ⊆ ball c (1 / (2 * (d : ℝ))) := ball_subset_ball h8w_lt
  have hFdiff : DifferentiableOn ℂ (twistedF K hM χ) (ball c (1 / (2 * (d : ℝ)))) := fun w hw => by
    have hwre : 1 - 1 / (d : ℝ) < w.re := by
      have : 1 / (2 * (d : ℝ)) < 1 / (d : ℝ) := one_div_lt_one_div_of_lt hd_pos (by linarith)
      linarith [disk_re_lt hw, hc_re]
    exact (twistedF_diff K hM χ hwre).differentiableWithinAt
  have hc_le2 : c.re ≤ 2 := by
    rw [hc_re]
    have : widthK d L ≤ 1 := hw_le.trans ((div_le_one (by positivity)).mpr (by linarith))
    linarith
  have hb := hrat c hc_re.ge hc_le2 (by change |z.im| ≤ _; linarith)
  have hlog := PrimeEstimate.disk_free (z := z) (by positivity) (by linarith : 0 < 21 * L)
    (hFdiff.mono hsub) hn (fun w hw => hb w (hsub hw)) (by linarith)
  rw [twistedD]
  apply (norm_sub_le _ _).trans
  have hconst_le : ‖(if χ = 1 then (-1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  refine (add_le_add hconst_le hlog).trans ?_
  have hcalc : 16 * (21 * L) / (8 * widthK d L) = 42 * 10^9 * (d : ℝ) * L ^ 2 := by
    unfold widthK; field_simp [hd_pos.ne', (show L ≠ 0 by linarith)]; ring
  rw [hcalc]
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  calc 1 + 42 * 10^9 * (d : ℝ) * L ^ 2
      ≤ (42 * 10^9 * (d : ℝ) + 1) * L ^ 2 := by nlinarith
    _ ≤ Kexp * L ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg L)
    _ ≤ Real.exp L := hexp_ge

end FieldTwisted

end TwistedLStrip

/-! ## Section 4 · Complex Fourier Inversion, Contour Shift, and Complex Desmoothing -/

section ContourDesmooth

open Complex MeasureTheory FourierTransform Convolution Filter Set
open scoped Real

private lemma contour_shifted {a b T M : ℝ} (hab : a ≤ b) (hw : b - a ≤ T) (hM : 0 ≤ M)
    (f : ℂ → ℂ)
    (hd : ∀ s : ℂ, s.re ∈ Icc a b → |s.im| ≤ T → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, s.re ∈ Icc a b → |s.im| ≤ T → (s.re = a ∨ |s.im| = T) → ‖f s‖ ≤ M) :
    ‖∫ t in Ioc (-T) T, f ⟨b, t⟩‖ ≤ 4 * T * M := by
  have hT : 0 ≤ T := by linarith
  have ht : -T ≤ T := by linarith
  let h (y : ℝ) := ∫ x in a..b, f ⟨x, y⟩
  let v (x : ℝ) := ∫ y in -T..T, f ⟨x, y⟩
  have he : h (-T) - h T + I * v b - I * v a = 0 := by
    simp only [h, v, mk_eq_add_mul_I]
    apply integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, -T⟩ ⟨b, T⟩
    simp only [uIcc_of_le hab, uIcc_of_le ht]
    exact fun s hs => (hd s hs.1 (abs_le.mpr hs.2)).differentiableWithinAt
  have hh (y : ℝ) (hy : |y| = T) : ‖h y‖ ≤ M * T := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans
    · gcongr
      rwa [abs_of_nonneg (sub_nonneg.mpr hab)]
    rw [uIoc_of_le hab]
    exact fun x hx => hb _ ⟨hx.1.le, hx.2⟩ hy.le (.inr hy)
  have hv : ‖v a‖ ≤ M * |T - -T| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le ht]
    exact fun y hy => hb _ ⟨le_rfl, hab⟩ (abs_le.mpr ⟨hy.1.le, hy.2⟩) (.inl rfl)
  rw [abs_of_nonneg (by linarith)] at hv
  rw [← intervalIntegral.integral_of_le ht]
  calc
    ‖v b‖ = ‖I * v b‖ := by simp
    _ ≤ ‖I * v a‖ + ‖h (-T) - h T‖ := by
      rw [show I * v b = I * v a - (h (-T) - h T) by linear_combination he]
      exact norm_sub_le ..
    _ ≤ _ := by
      rw [norm_mul, norm_I]
      linarith [hh T (abs_of_nonneg hT), hh (-T) (by simp [abs_of_nonneg hT]),
        norm_sub_le (h (-T)) (h T)]

private lemma contour_tail {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B) (f : ℝ → ℂ)
    (hf : ∀ v, ‖f v‖ ≤ B / (1 + v ^ 2)) :
    ‖∫ v in (Ioc (-T) T)ᶜ, f v‖ ≤ 2 * B / T := by
  apply (norm_integral_le_of_norm_le
    (integrable_inv_one_add_sq.const_mul B).integrableOn
    (Filter.Eventually.of_forall fun v => by simpa only [div_eq_mul_inv] using hf v)).trans
  rw [integral_const_mul, mul_comm 2, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  have he := integral_add_compl (s := Ioc (-T) T) measurableSet_Ioc integrable_inv_one_add_sq
  rw [integral_univ_inv_one_add_sq, ← intervalIntegral.integral_of_le (by linarith),
    integral_inv_one_add_sq, Real.arctan_neg] at he
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := T⁻¹) (C := 1) (f := fun v => (1 + v ^ 2)⁻¹)
    (fun v _ => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by nlinarith))
  rw [integral_inv_one_add_sq, Real.arctan_zero, sub_zero, sub_zero, Real.arctan_inv_of_pos hT,
    abs_of_pos (by positivity), Real.norm_eq_abs] at h
  rw [div_eq_mul_inv]
  linarith [(le_abs_self _).trans h]

/-- General real desmoothing lemma: if `err(x) + exp x` is monotone and `sm(x) = ∫_0^x err`
is `≤ δ B` on `[x - δ, x + δ]`, then `|err x| ≤ 2 B + δ exp (x + δ)`. -/
private lemma desmooth_of_mono {err sm : ℝ → ℝ} {x δ B : ℝ}
    (hmono : Monotone (fun t => err t + Real.exp t))
    (hsm : ∀ t, sm t = ∫ u in (0 : ℝ)..t, err u)
    (hδ : 0 < δ)
    (hb : ∀ t ∈ Icc (x - δ) (x + δ), |sm t| ≤ δ * B) :
    |err x| ≤ 2 * B + δ * Real.exp (x + δ) := by
  have hii : ∀ a b : ℝ, IntervalIntegrable err volume a b := fun a b => by
    have h1 : err = fun t => (err t + Real.exp t) - Real.exp t := by ext t; ring
    rw [h1]
    exact hmono.intervalIntegrable.sub (Real.continuous_exp.intervalIntegrable _ _)
  have hchg : ∀ {s t : ℝ}, s ≤ t → err s ≤ err t + (t - s) * Real.exp t := by
    intro s t hst
    have he : (s - t + 1) * Real.exp t ≤ Real.exp s := by
      apply (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s - t)) (Real.exp_pos _).le).trans
      rw [← Real.exp_add, sub_add_cancel]
    have hm := hmono hst
    linarith
  let D := δ * Real.exp (x + δ)
  have he : ∀ a b : ℝ, ∫ t in a..b, err t = sm b - sm a := fun a b => by
    rw [hsm b, hsm a]
    exact eq_sub_iff_add_eq'.mpr (intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _))
  have hl : x - δ ≤ x := by linarith
  have hr : x ≤ x + δ := by linarith
  have hx := abs_le.mp (hb x ⟨hl, hr⟩)
  apply abs_le.mpr
  constructor
  · have h : (∫ t in x - δ..x, err t) ≤ ∫ _t : ℝ in x - δ..x, err x + D :=
      intervalIntegral.integral_mono_on hl (hii _ _) intervalIntegrable_const
        (fun t ht => (hchg ht.2).trans (add_le_add le_rfl
          (mul_le_mul (by linarith [ht.1]) (Real.exp_le_exp.mpr hr) (Real.exp_pos _).le hδ.le)))
    rw [he, intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at h
    change -(2 * B + D) ≤ _
    apply le_of_mul_le_mul_left _ hδ
    linarith [(abs_le.mp (hb _ ⟨le_rfl, hl.trans hr⟩)).2]
  · have h : (∫ _t : ℝ in x..x + δ, err x - D) ≤ ∫ t in x..x + δ, err t :=
      intervalIntegral.integral_mono_on hr intervalIntegrable_const (hii _ _)
        (fun t ht => sub_le_iff_le_add.mpr ((hchg ht.1).trans (add_le_add le_rfl
          (mul_le_mul (by linarith [ht.2]) (Real.exp_le_exp.mpr ht.2) (Real.exp_pos _).le hδ.le))))
    rw [he, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at h
    change _ ≤ 2 * B + D
    apply le_of_mul_le_mul_left _ hδ
    linarith [(abs_le.mp (hb _ ⟨hl.trans hr, le_rfl⟩)).2]

section FieldContour

variable (K : Type*) [Field K] [NumberField K]

private def twistedKernel {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (χ : DirichletCharacter ℂ M) (s : ℂ) : ℂ :=
  twistedD K hM χ s / s ^ 2

private def twistedIntegrand {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (χ : DirichletCharacter ℂ M) (x : ℝ) (s : ℂ) : ℂ :=
  exp ((s - 1) * x) * twistedKernel K hM χ s

private lemma twistedPsi_ii {M : ℕ} (χ : DirichletCharacter ℂ M) (a b : ℝ) :
    IntervalIntegrable (twistedPsi K M χ) volume a b := by
  have hbound : ∀ t : ℝ, ‖twistedPsi K M χ t‖ ≤
      ((Module.finrank ℚ K : ℝ) * (Real.log 4 + 4)) * Real.exp (max t 0) := by
    intro t
    by_cases ht : 0 ≤ t
    · rw [max_eq_left ht]
      simpa [one_mul] using (cgrowth_twistedPsi K χ).bound t ht
    · have hfl : ⌊Real.exp t⌋₊ = 0 := Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr (not_le.mp ht))
      rw [twistedPsi, hfl]
      simp only [Finset.Icc_eq_empty (by norm_num : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty, norm_zero]
      have hlog4 : 0 ≤ Real.log 4 + 4 := by
        linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
      positivity
  have hint : ∀ u v : ℝ, IntegrableOn (twistedPsi K M χ) (Ioc u v) volume := fun u v => by
    let C := ((Module.finrank ℚ K : ℝ) * (Real.log 4 + 4)) * Real.exp (max v 0)
    refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
      (cgrowth_twistedPsi K χ).meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hbound t).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (max_le_max ht.2 le_rfl)) (by positivity))
  exact ⟨hint a b, hint b a⟩

private lemma twistedError_ii {M : ℕ} (χ : DirichletCharacter ℂ M) (a b : ℝ) :
    IntervalIntegrable (twistedError K M χ) volume a b := by
  unfold twistedError
  split_ifs
  · exact (twistedPsi_ii K χ a b).sub
      ((Complex.continuous_ofReal.comp Real.continuous_exp).intervalIntegrable a b)
  · exact twistedPsi_ii K χ a b

private def twistedSmooth (M : ℕ) (χ : DirichletCharacter ℂ M) (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..x, twistedError K M χ t

private lemma twistedSmooth_cont {M : ℕ} (χ : DirichletCharacter ℂ M) :
    Continuous (twistedSmooth K M χ) :=
  intervalIntegral.continuous_primitive (twistedError_ii K χ) 0

private def cweight (f : ℝ → ℂ) (σ : ℝ) : ℝ → ℂ :=
  (Ioi 0).indicator fun x => f x * exp (-(σ : ℂ) * x)

private lemma cweight_transform (f : ℝ → ℂ) (σ t : ℝ) :
    𝓕 (cweight f σ) t = clap f ⟨σ, 2 * π * t⟩ := by
  rw [Real.fourier_eq', clap, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext x
  simp only [cweight, smul_eq_mul, Real.inner_apply]
  by_cases h : x ∈ Ioi 0
  · rw [indicator_of_mem h, indicator_of_mem h, mul_left_comm, ← exp_add, mk_eq_add_mul_I]
    congr 2; push_cast; ring
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

private lemma twisted_inversion {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (χ : DirichletCharacter ℂ M) {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    ((Real.exp (-x) : ℝ) : ℂ) * twistedSmooth K M χ x =
      |(2 * π)⁻¹| • ∫ v : ℝ, twistedIntegrand K hM χ x ⟨σ, v⟩ := by
  let wErr := cweight (twistedError K M χ) σ
  let wOne := cweight (fun _ => (1 : ℂ)) σ
  have hwErr_int : Integrable wErr :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((cgrowth_twistedError K χ).integrable (show 1 < (σ : ℂ).re from hσ))
  have hwOne_int : Integrable wOne := by
    have hone : CGrowth (fun _ : ℝ => (1 : ℂ)) 0 1 := ⟨measurable_const, by simp⟩
    exact (integrable_indicator_iff measurableSet_Ioi).mpr
      (hone.integrable (show 0 < (σ : ℂ).re by simpa using zero_lt_one.trans hσ))
  let u : ℝ → ℂ := wErr ⋆[ContinuousLinearMap.mul ℂ ℂ] wOne
  have hu_int : Integrable u := hwErr_int.integrable_convolution _ hwOne_int
  have hu_apply : ∀ {y : ℝ}, 0 ≤ y → u y = twistedSmooth K M χ y * exp (-(σ : ℂ) * y) := by
    intro y hy
    dsimp only [u]
    rw [convolution_def, twistedSmooth, intervalIntegral.integral_of_le hy,
      integral_Ioc_eq_integral_Ioo, ← integral_mul_const, ← integral_indicator measurableSet_Ioo]
    congr 1
    funext t
    simp only [ContinuousLinearMap.mul_apply', wErr, wOne, cweight, indicator, mem_Ioi, mem_Ioo,
      sub_pos, one_mul]
    split_ifs with h1 h2 <;> try simp_all
    rw [mul_assoc, ← exp_add]
    congr 2; ring
  have hu_cont : ContinuousAt u x :=
    ((twistedSmooth_cont K χ).continuousAt.mul
      (show ContinuousAt (fun t : ℝ => exp (-(σ : ℂ) * t)) x by fun_prop)).congr
      ((eventually_ge_nhds hx).mono fun _ h => (hu_apply h).symm)
  have hline_ne : ∀ {s : ℂ}, 0 < s.re → s ≠ 0 := fun hs he => by
    rw [he, zero_re] at hs; exact lt_irrefl _ hs
  have hclap_one : ∀ {s : ℂ}, 0 < s.re → clap (fun _ => (1 : ℂ)) s = 1 / s := fun hs => by
    unfold clap
    simp only [one_mul]
    rw [integral_exp_mul_complex_Ioi (by simpa using hs), ofReal_zero, mul_zero, exp_zero,
      neg_div_neg_eq]
  have htrans : ∀ t : ℝ, 𝓕 u t = twistedKernel K hM χ ⟨σ, 2 * π * t⟩ := fun t => by
    have hs : 0 < (⟨σ, 2 * π * t⟩ : ℂ).re := zero_lt_one.trans hσ
    have hs1 : 1 < (⟨σ, 2 * π * t⟩ : ℂ).re := hσ
    rw [show 𝓕 u t = 𝓕 wErr t * 𝓕 wOne t from
      Real.fourier_mul_convolution_eq hwErr_int hwOne_int t,
      cweight_transform, cweight_transform, twistedKernel, twistedD_lap K hM χ hs1, hclap_one hs]
    have hne := hline_ne hs
    field_simp [hne]
  have hkern_right : ∀ v : ℝ,
      ‖twistedKernel K hM χ ⟨σ, v⟩‖ ≤ ((16 * (Module.finrank ℚ K : ℝ) + 4) / (σ - 1)) / (1 + v ^ 2) := by
    intro v
    rw [twistedKernel, norm_div, norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    refine div_le_div₀ (div_nonneg (by positivity) (by linarith))
      (twistedD_bound K hM χ hσ hσ2) (by positivity) ?_
    nlinarith
  have hline_cont : Continuous (fun v : ℝ => (⟨σ, v⟩ : ℂ)) := by
    simp only [mk_eq_add_mul_I]; fun_prop
  have hkern_cont : Continuous (fun v : ℝ => twistedKernel K hM χ ⟨σ, v⟩) := by
    refine continuous_iff_continuousAt.mpr fun v => ?_
    have hs : 0 < (⟨σ, v⟩ : ℂ).re := zero_lt_one.trans hσ
    have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    have hgt : 1 - 1 / (Module.finrank ℚ K : ℝ) < (⟨σ, v⟩ : ℂ).re := by
      change 1 - 1 / _ < σ; linarith [div_pos one_pos hd]
    exact (((twistedD_diff K hM χ hgt (twistedF_ne K hM χ hσ)).continuousAt.div
      (continuousAt_id.pow _) (pow_ne_zero _ (hline_ne hs))).comp hline_cont.continuousAt)
  have hkern_int : Integrable (fun v : ℝ => twistedKernel K hM χ ⟨σ, v⟩) :=
    (integrable_inv_one_add_sq.const_mul ((16 * (Module.finrank ℚ K : ℝ) + 4) / (σ - 1))).mono'
      hkern_cont.aestronglyMeasurable
      (Eventually.of_forall fun v => by simpa only [div_eq_mul_inv] using hkern_right v)
  have hi : Integrable (𝓕 u) := by
    rw [funext htrans]
    exact hkern_int.comp_mul_left' (by positivity)
  have he : ((Real.exp (-x) : ℝ) : ℂ) * twistedSmooth K M χ x = exp (((σ : ℂ) - 1) * x) * u x := by
    rw [hu_apply hx.le, mul_comm (twistedSmooth K M χ x), ← mul_assoc, ← exp_add, ofReal_exp]
    congr 1
    congr 1
    push_cast; ring
  rw [he, ← hu_int.fourierInv_fourier_eq hi hu_cont, Real.fourierInv_eq',
    ← integral_const_mul, ← Measure.integral_comp_mul_left]
  congr 1
  funext v
  rw [htrans, twistedIntegrand, smul_eq_mul, ← mul_assoc, ← exp_add]
  congr 2
  rw [Real.inner_apply, mk_eq_add_mul_I]
  push_cast; ring

private lemma twistedSmooth_bound {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (χ : DirichletCharacter ℂ M)
    (hF1 : χ ≠ 1 → χ ^ 2 = 1 → twistedF K hM χ 1 ≠ 0) :
    ∀ᶠ L : ℝ in atTop, ∀ x : ℝ,
      10^11 * (Module.finrank ℚ K : ℝ) * L ^ 2 ≤ x →
      x ≤ 10^13 * (Module.finrank ℚ K : ℝ) * L ^ 2 →
      ‖twistedSmooth K M χ x‖ ≤ Real.exp (x - 6 * L) := by
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  let CD : ℝ := 16 * (d : ℝ) + 4
  filter_upwards [twistedD_strip K hM χ hF1,
    eventually_ge_atTop (Real.log (6 * CD + 100))] with L ⟨hL, hbig, hstrip⟩ hLlog
  intro x hx hx'
  have hw_pos : 0 < widthK d L := by unfold widthK; positivity
  have hw_le : widthK d L ≤ 1 / 10^9 := by
    unfold widthK
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hH_ge1 : 1 ≤ heightK L := Real.one_le_exp (by linarith)
  have hexp_ge : 6 * CD + 100 ≤ Real.exp L := by
    have := Real.exp_le_exp.mpr hLlog
    rwa [Real.exp_log (by positivity)] at this
  let b : ℝ := 1 + (Real.exp L)⁻¹
  have he : b - 1 = (Real.exp L)⁻¹ := by dsimp [b]; ring
  have hb : 1 < b := by rw [← sub_pos, he]; positivity
  have hb' : b ≤ 1 + widthK d L := by
    refine add_le_add le_rfl ?_
    rw [widthK, one_div]
    refine inv_anti₀ (by positivity) ?_
    have hL2 : L ≤ L ^ 2 := by nlinarith
    nlinarith
  have hb2 : b ≤ 2 := by linarith
  have hr : (b - 1) * x ≤ 1 := by
    rw [he, inv_mul_le_iff₀ (Real.exp_pos L)]
    nlinarith
  have hl : 100 * L ≤ widthK d L * x := by
    rw [widthK, one_div, le_inv_mul_iff₀ (by positivity)]
    nlinarith
  have hx0 : 0 < x := by nlinarith [mul_pos hd_pos (show 0 < L ^ 2 by positivity)]
  have hnorm_int : ∀ s : ℂ, ‖twistedIntegrand K hM χ x s‖ =
      Real.exp ((s.re - 1) * x) * ‖twistedKernel K hM χ s‖ := fun s => by
    simp [twistedIntegrand, norm_exp, mul_re]
  have hrect : ‖∫ t in Ioc (-heightK L) (heightK L), twistedIntegrand K hM χ x ⟨b, t⟩‖ ≤
      4 * heightK L * Real.exp (-18 * L) := by
    refine contour_shifted (a := 1 - widthK d L) (by linarith) (by linarith) (by positivity) _ ?_ ?_
    · intro s hs hi
      have hd_s := (hstrip s hs.1 (hs.2.trans hb') hi).1
      have hne : s ^ 2 ≠ 0 := pow_ne_zero _ (fun h0 => by
        rw [h0, zero_re] at hs; linarith [hs.1])
      unfold twistedIntegrand twistedKernel
      fun_prop
    · intro s hs hi hedge
      have hD := (hstrip s hs.1 (hs.2.trans hb') hi).2
      have hn : 1 / 2 ≤ ‖s‖ := by linarith [hs.1, re_le_norm s]
      rw [hnorm_int, twistedKernel, norm_div, norm_pow, ← mul_div_assoc,
        div_le_iff₀ (pow_pos (by linarith) _)]
      refine (mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      rcases hedge with hedge | hedge
      · have hh : Real.exp (-L) ≤ ‖s‖ ^ 2 := by
          rw [Real.exp_neg]
          have h4 : (4 : ℝ) ≤ Real.exp L := by linarith
          exact (inv_anti₀ (by norm_num) h4).trans (by nlinarith)
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
        rw [← Real.exp_add, Real.exp_le_exp, hedge]
        linarith
      · have hh : (heightK L) ^ 2 ≤ ‖s‖ ^ 2 := by
          rw [← hedge]
          gcongr
          exact abs_im_le_norm s
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
        rw [heightK, sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_right hs.2 hx0.le]
  have hright : ∀ v : ℝ,
      ‖twistedIntegrand K hM χ x ⟨b, v⟩‖ ≤ (3 * CD * Real.exp L) / (1 + v ^ 2) := by
    intro v
    rw [hnorm_int]
    have hkern : ‖twistedKernel K hM χ ⟨b, v⟩‖ ≤ (CD / (b - 1)) / (1 + v ^ 2) := by
      rw [twistedKernel, norm_div, norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      refine div_le_div₀ (div_nonneg (by positivity) (by linarith))
        (twistedD_bound K hM χ hb hb2) (by positivity) (by nlinarith)
    have hexp3 : Real.exp ((b - 1) * x) ≤ 3 :=
      (Real.exp_le_exp.mpr hr).trans Real.exp_one_lt_three.le
    calc Real.exp ((b - 1) * x) * ‖twistedKernel K hM χ ⟨b, v⟩‖
        ≤ 3 * ((CD / (b - 1)) / (1 + v ^ 2)) :=
          mul_le_mul hexp3 hkern (norm_nonneg _) (by norm_num)
      _ = (3 * CD * Real.exp L) / (1 + v ^ 2) := by
          rw [he, div_inv_eq_mul]; ring
  have hint_all : Integrable (fun v : ℝ => twistedIntegrand K hM χ x ⟨b, v⟩) := by
    refine (integrable_inv_one_add_sq.const_mul (3 * CD * Real.exp L)).mono' ?_
      (Eventually.of_forall fun v => by simpa only [div_eq_mul_inv] using hright v)
    have hcont : Continuous (fun v : ℝ => twistedIntegrand K hM χ x ⟨b, v⟩) := by
      refine continuous_iff_continuousAt.mpr fun v => ?_
      have hline : Continuous (fun w : ℝ => (⟨b, w⟩ : ℂ)) := by simp only [mk_eq_add_mul_I]; fun_prop
      have hgt : 1 - 1 / (d : ℝ) < (⟨b, v⟩ : ℂ).re := by
        change 1 - 1 / (d : ℝ) < b; linarith [div_pos one_pos hd_pos]
      have hne : (⟨b, v⟩ : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith)
      have hK : ContinuousAt (twistedKernel K hM χ) ⟨b, v⟩ :=
        (twistedD_diff K hM χ hgt (twistedF_ne K hM χ hb)).continuousAt.div
          (continuousAt_id.pow _) hne
      have hE : ContinuousAt (fun s : ℂ => exp ((s - 1) * x)) ⟨b, v⟩ := by fun_prop
      exact (hE.mul hK).comp hline.continuousAt
    exact hcont.aestronglyMeasurable
  rw [← mul_le_mul_iff_right₀ (Real.exp_pos (-x)), ← Real.exp_add,
    ← Complex.norm_of_nonneg (Real.exp_pos (-x)).le, ← norm_mul,
    twisted_inversion K hM χ hx0 hb hb2, norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by
    rw [Real.norm_eq_abs, abs_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi]))).trans ?_
  rw [← integral_add_compl (s := Ioc (-heightK L) (heightK L)) measurableSet_Ioc hint_all]
  refine ((norm_add_le _ _).trans (add_le_add hrect
    (contour_tail (zero_lt_one.trans_le hH_ge1) (by positivity) _ hright))).trans ?_
  rw [heightK, mul_assoc, ← Real.exp_add,
    show 2 * (3 * CD * Real.exp L) / Real.exp (10 * L) = (6 * CD) * Real.exp (-9 * L) by
      rw [mul_div_assoc, mul_div_assoc, ← Real.exp_sub]; ring_nf]
  calc 4 * Real.exp (10 * L + -18 * L) + 6 * CD * Real.exp (-9 * L)
      ≤ 4 * Real.exp (-8 * L) + Real.exp L * Real.exp (-9 * L) := by
        refine add_le_add (le_of_eq (by ring_nf)) ?_
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = 5 * Real.exp (-8 * L) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp L * Real.exp (-8 * L) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp (-x + (x - 6 * L)) := by rw [← Real.exp_add, Real.exp_le_exp]; linarith

private lemma twistedError_estimate {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (χ : DirichletCharacter ℂ M)
    (hF1 : χ ≠ 1 → χ ^ 2 = 1 → twistedF K hM χ 1 ≠ 0) :
    ∀ᶠ L : ℝ in atTop,
      ‖twistedError K M χ (10^12 * (Module.finrank ℚ K : ℝ) * L ^ 2)‖ ≤
        16 * Real.exp (10^12 * (Module.finrank ℚ K : ℝ) * L ^ 2 - 2 * L) := by
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have h1_bound := twistedSmooth_bound K hM (1 : DirichletCharacter ℂ M) (fun h => (h rfl).elim)
  have hχ_bound := twistedSmooth_bound K hM χ hF1
  -- Monotonicity helper for `∑_{n ≤ e^x} w(n) * Λ_K(n)` with `w(n) ≥ 0`
  have hsum_mono : ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) →
      Monotone (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, w n * idealVonMangoldt K n) := by
    intro w hw a b hab
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.floor_mono (Real.exp_le_exp.mpr hab)))
      (fun n _ _ => mul_nonneg (hw n) (idealVonMangoldt_nonneg K n))
  have hchi1_nn : ∀ n : ℕ, 0 ≤ ((1 : DirichletCharacter ℂ M) n).re := fun n => by
    by_cases hu : IsUnit (n : ZMod M)
    · rw [MulChar.one_apply hu]; simp
    · rw [MulChar.map_nonunit _ hu]; simp
  have hchi_re_nn : ∀ n : ℕ, 0 ≤ (χ n).re + ((1 : DirichletCharacter ℂ M) n).re := fun n => by
    by_cases hu : IsUnit (n : ZMod M)
    · rw [MulChar.one_apply hu, one_re]
      have := (abs_le.mp ((Complex.abs_re_le_norm (χ n)).trans (DirichletCharacter.norm_le_one χ n))).1
      linarith
    · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu]; simp
  have hchi_im_nn : ∀ n : ℕ, 0 ≤ (χ n).im + ((1 : DirichletCharacter ℂ M) n).re := fun n => by
    by_cases hu : IsUnit (n : ZMod M)
    · rw [MulChar.one_apply hu, one_re]
      have := (abs_le.mp ((Complex.abs_im_le_norm (χ n)).trans (DirichletCharacter.norm_le_one χ n))).1
      linarith
    · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu]; simp
  filter_upwards [eventually_ge_atTop (1 : ℝ), h1_bound, hχ_bound] with L hL hsm1 hsmχ
  let x : ℝ := 10^12 * (d : ℝ) * L ^ 2
  let δ : ℝ := Real.exp (-3 * L)
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_le1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hrange : ∀ t ∈ Icc (x - δ) (x + δ),
      10^11 * (d : ℝ) * L ^ 2 ≤ t ∧ t ≤ 10^13 * (d : ℝ) * L ^ 2 := fun t ⟨hl, hr⟩ => by
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
    have hdL2 : 1 ≤ (d : ℝ) * L ^ 2 := one_le_mul_of_one_le_of_one_le hd_ge1 hL2
    constructor <;> dsimp [x] at hl hr <;> nlinarith
  -- Step 1: Bound `|(twistedError K M 1 x).re| ≤ 3 * exp (x - 2 * L)`
  have herr1_re : |(twistedError K M 1 x).re| ≤ 3 * Real.exp (x - 2 * L) := by
    have hmono1 : Monotone (fun t : ℝ => (twistedError K M 1 t).re + Real.exp t) := by
      have hfun : (fun t : ℝ => (twistedError K M 1 t).re + Real.exp t) =
          (fun t : ℝ => ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, ((1 : DirichletCharacter ℂ M) n).re * idealVonMangoldt K n) := by
        funext t
        simp only [twistedError, ↓reduceIte, twistedPsi, sub_re, ofReal_re, sub_add_cancel, Complex.re_sum,
          mul_re, ofReal_im, mul_zero, sub_zero]
      rw [hfun]
      exact hsum_mono (fun n => ((1 : DirichletCharacter ℂ M) n).re) hchi1_nn
    have hsm1_re : ∀ t, (twistedSmooth K M 1 t).re = ∫ u in (0 : ℝ)..t, (twistedError K M 1 u).re := fun t => by
      exact (Complex.reCLM.intervalIntegral_comp_comm (twistedError_ii K (1 : DirichletCharacter ℂ M) 0 t)).symm
    have hbd1 := desmooth_of_mono hmono1 hsm1_re hδ_pos (B := Real.exp (x - 2 * L)) fun t ht => by
      refine (Complex.abs_re_le_norm _).trans ?_
      have := hsm1 t (hrange t ht).1 (hrange t ht).2
      refine this.trans ?_
      dsimp [δ]; rw [← Real.exp_add, Real.exp_le_exp]
      linarith [ht.2]
    refine hbd1.trans ?_
    dsimp [δ]; rw [← Real.exp_add]
    linarith [Real.exp_le_exp.mpr (show -3 * L + (x + Real.exp (-3 * L)) ≤ x - 2 * L by linarith)]
  by_cases hχ1 : χ = 1
  · subst hχ1
    have him0 : (twistedError K M 1 x).im = 0 := by
      simp only [twistedError, ↓reduceIte, twistedPsi, sub_im, ofReal_im, sub_zero, Complex.im_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      by_cases hu : IsUnit (n : ZMod M)
      · rw [MulChar.one_apply hu]; simp
      · rw [MulChar.map_nonunit _ hu]; simp
    have hnorm : ‖twistedError K M 1 x‖ = |(twistedError K M 1 x).re| := by
      conv_lhs => rw [← Complex.re_add_im (twistedError K M 1 x)]
      rw [him0, ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    linarith [Real.exp_pos (x - 2 * L)]
  · -- Nonprincipal `χ ≠ 1`: desmooth `Re(err_χ) + Re(err_1)` and `Im(err_χ) + Re(err_1)`
    have hmono_re : Monotone (fun t : ℝ => ((twistedError K M χ t).re + (twistedError K M 1 t).re) + Real.exp t) := by
      have hfun : (fun t : ℝ => ((twistedError K M χ t).re + (twistedError K M 1 t).re) + Real.exp t) =
          (fun t : ℝ => ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, ((χ n).re + ((1 : DirichletCharacter ℂ M) n).re) * idealVonMangoldt K n) := by
        funext t
        simp only [twistedError, hχ1, ↓reduceIte, twistedPsi, sub_re, ofReal_re, Complex.re_sum,
          mul_re, ofReal_im, mul_zero, sub_zero, add_mul, Finset.sum_add_distrib]
        ring
      rw [hfun]
      exact hsum_mono (fun n => (χ n).re + ((1 : DirichletCharacter ℂ M) n).re) hchi_re_nn
    have hmono_im : Monotone (fun t : ℝ => ((twistedError K M χ t).im + (twistedError K M 1 t).re) + Real.exp t) := by
      have hfun : (fun t : ℝ => ((twistedError K M χ t).im + (twistedError K M 1 t).re) + Real.exp t) =
          (fun t : ℝ => ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, ((χ n).im + ((1 : DirichletCharacter ℂ M) n).re) * idealVonMangoldt K n) := by
        funext t
        simp only [twistedError, hχ1, ↓reduceIte, twistedPsi, sub_re, ofReal_re, Complex.im_sum,
          Complex.re_sum, mul_im, mul_re, ofReal_im, mul_zero, sub_zero, zero_add, add_mul,
          Finset.sum_add_distrib]
        ring
      rw [hfun]
      exact hsum_mono (fun n => (χ n).im + ((1 : DirichletCharacter ℂ M) n).re) hchi_im_nn
    have hsm_re : ∀ t, (twistedSmooth K M χ t).re + (twistedSmooth K M 1 t).re =
        ∫ u in (0 : ℝ)..t, ((twistedError K M χ u).re + (twistedError K M 1 u).re) := fun t => by
      have h1 := (Complex.reCLM.intervalIntegral_comp_comm (twistedError_ii K χ 0 t)).symm
      have h2 := (Complex.reCLM.intervalIntegral_comp_comm (twistedError_ii K (1 : DirichletCharacter ℂ M) 0 t)).symm
      change Complex.reCLM (∫ u in (0 : ℝ)..t, twistedError K M χ u) +
        Complex.reCLM (∫ u in (0 : ℝ)..t, twistedError K M 1 u) = _
      rw [h1, h2, ← intervalIntegral.integral_add
        ⟨Complex.reCLM.integrable_comp (twistedError_ii K χ 0 t).1,
         Complex.reCLM.integrable_comp (twistedError_ii K χ 0 t).2⟩
        ⟨Complex.reCLM.integrable_comp (twistedError_ii K (1 : DirichletCharacter ℂ M) 0 t).1,
         Complex.reCLM.integrable_comp (twistedError_ii K (1 : DirichletCharacter ℂ M) 0 t).2⟩]
      rfl
    have hsm_im : ∀ t, (twistedSmooth K M χ t).im + (twistedSmooth K M 1 t).re =
        ∫ u in (0 : ℝ)..t, ((twistedError K M χ u).im + (twistedError K M 1 u).re) := fun t => by
      have h1 := (Complex.imCLM.intervalIntegral_comp_comm (twistedError_ii K χ 0 t)).symm
      have h2 := (Complex.reCLM.intervalIntegral_comp_comm (twistedError_ii K (1 : DirichletCharacter ℂ M) 0 t)).symm
      change Complex.imCLM (∫ u in (0 : ℝ)..t, twistedError K M χ u) +
        Complex.reCLM (∫ u in (0 : ℝ)..t, twistedError K M 1 u) = _
      rw [h1, h2, ← intervalIntegral.integral_add
        ⟨Complex.imCLM.integrable_comp (twistedError_ii K χ 0 t).1,
         Complex.imCLM.integrable_comp (twistedError_ii K χ 0 t).2⟩
        ⟨Complex.reCLM.integrable_comp (twistedError_ii K (1 : DirichletCharacter ℂ M) 0 t).1,
         Complex.reCLM.integrable_comp (twistedError_ii K (1 : DirichletCharacter ℂ M) 0 t).2⟩]
      rfl
    have hbd_re := desmooth_of_mono hmono_re hsm_re hδ_pos (B := 2 * Real.exp (x - 2 * L)) fun t ht => by
      refine (abs_add_le _ _).trans ?_
      have h1 := (Complex.abs_re_le_norm _).trans (hsmχ t (hrange t ht).1 (hrange t ht).2)
      have h2 := (Complex.abs_re_le_norm _).trans (hsm1 t (hrange t ht).1 (hrange t ht).2)
      have hexp_le : Real.exp (t - 6 * L) ≤ δ * Real.exp (x - 2 * L) := by
        dsimp [δ]; rw [← Real.exp_add, Real.exp_le_exp]; linarith [ht.2]
      linarith
    have hbd_im := desmooth_of_mono hmono_im hsm_im hδ_pos (B := 2 * Real.exp (x - 2 * L)) fun t ht => by
      refine (abs_add_le _ _).trans ?_
      have h1 := (Complex.abs_im_le_norm _).trans (hsmχ t (hrange t ht).1 (hrange t ht).2)
      have h2 := (Complex.abs_re_le_norm _).trans (hsm1 t (hrange t ht).1 (hrange t ht).2)
      have hexp_le : Real.exp (t - 6 * L) ≤ δ * Real.exp (x - 2 * L) := by
        dsimp [δ]; rw [← Real.exp_add, Real.exp_le_exp]; linarith [ht.2]
      linarith
    have hδexp : δ * Real.exp (x + δ) ≤ Real.exp (x - 2 * L) := by
      dsimp [δ]; rw [← Real.exp_add, Real.exp_le_exp]; linarith
    have hre_le : |(twistedError K M χ x).re| ≤ 8 * Real.exp (x - 2 * L) := by
      have := abs_sub_le ((twistedError K M χ x).re + (twistedError K M 1 x).re)
        (twistedError K M 1 x).re 0
      have htri : |(twistedError K M χ x).re| ≤
          |(twistedError K M χ x).re + (twistedError K M 1 x).re| + |(twistedError K M 1 x).re| := by
        have h := abs_sub ((twistedError K M χ x).re + (twistedError K M 1 x).re) (twistedError K M 1 x).re
        simpa [add_sub_cancel_right] using h
      linarith
    have him_le : |(twistedError K M χ x).im| ≤ 8 * Real.exp (x - 2 * L) := by
      have htri : |(twistedError K M χ x).im| ≤
          |(twistedError K M χ x).im + (twistedError K M 1 x).re| + |(twistedError K M 1 x).re| := by
        have h := abs_sub ((twistedError K M χ x).im + (twistedError K M 1 x).re) (twistedError K M 1 x).re
        simpa [add_sub_cancel_right] using h
      linarith
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

/-- Degree-one prime Chebyshev sum twisted by `χ`:
`θ_{K, χ}^{(1)}(x) = ∑_{p ≤ e^x} χ(p) (log p) #{v | p in K : v.f = 1}`. -/
private def twistedThetaDegOne (M : ℕ) (χ : DirichletCharacter ℂ M) (x : ℝ) : ℂ :=
  ∑ p ∈ PrimeEstimate.primes x,
    χ p.val * ((Real.log p.val * (((pPlaces K p.val).filter (fun v => v.f = 1)).card : ℝ) : ℝ) : ℂ)

private lemma twistedPsi_sub_thetaDegOne_le {M : ℕ} (χ : DirichletCharacter ℂ M)
    {x : ℝ} (hx : 0 ≤ x) :
    ‖twistedPsi K M χ x - twistedThetaDegOne K M χ x‖ ≤
      (Module.finrank ℚ K : ℝ) * (2 * Real.sqrt (Real.exp x) * Real.log (Real.exp x)) := by
  have htheta_eq : twistedThetaDegOne K M χ x =
      ∑ n ∈ (Finset.Icc 1 ⌊Real.exp x⌋₊).filter Nat.Prime,
        χ n * (idealVonMangoldt K n : ℂ) := by
    unfold twistedThetaDegOne
    refine Finset.sum_bij (fun p _ => p.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨p.property.pos, Nat.le_floor ?_⟩, p.property⟩
      exact (Real.log_le_iff_le_exp (by exact_mod_cast p.property.pos)).mp
        (PrimeEstimate.mem_primes.mp hp)
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      refine ⟨⟨n, hn.2⟩, PrimeEstimate.mem_primes.mpr ?_, rfl⟩
      exact (Real.log_le_iff_le_exp (by exact_mod_cast hn.2.pos)).mpr
        ((Nat.le_floor_iff (Real.exp_pos x).le).mp hn.1.2)
    · intro p _
      rw [idealVonMangoldt_prime K p]
  have hdiff : twistedPsi K M χ x - twistedThetaDegOne K M χ x =
      ∑ n ∈ (Finset.Icc 1 ⌊Real.exp x⌋₊).filter (fun n => ¬ Nat.Prime n),
        χ n * (idealVonMangoldt K n : ℂ) := by
    rw [twistedPsi, htheta_eq, sub_eq_iff_eq_add, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hdiff]
  have hcomp_sum : (∑ n ∈ (Finset.Icc 1 ⌊Real.exp x⌋₊).filter (fun n => ¬ Nat.Prime n),
      ArithmeticFunction.vonMangoldt n) =
      Chebyshev.psi (Real.exp x) - Chebyshev.theta (Real.exp x) := by
    have hth : Chebyshev.theta (Real.exp x) =
        ∑ n ∈ (Finset.Icc 1 ⌊Real.exp x⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt n := by
      rw [Chebyshev.theta, ← Finset.Icc_succ_left_eq_Ioc]
      refine Finset.sum_congr rfl fun n hn => ?_
      exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2).symm
    have hps : Chebyshev.psi (Real.exp x) =
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, ArithmeticFunction.vonMangoldt n := by
      rw [Chebyshev.psi, ← Finset.Icc_succ_left_eq_Ioc]; rfl
    rw [hps, hth, eq_sub_iff_add_eq, add_comm]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  calc ‖∑ n ∈ (Finset.Icc 1 ⌊Real.exp x⌋₊).filter (fun n => ¬ Nat.Prime n),
          χ n * (idealVonMangoldt K n : ℂ)‖
      ≤ ∑ n ∈ (Finset.Icc 1 ⌊Real.exp x⌋₊).filter (fun n => ¬ Nat.Prime n),
          ‖χ n * (idealVonMangoldt K n : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ (Finset.Icc 1 ⌊Real.exp x⌋₊).filter (fun n => ¬ Nat.Prime n),
          (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (idealVonMangoldt_nonneg K n)]
        calc ‖χ n‖ * idealVonMangoldt K n
            ≤ 1 * ((Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n) :=
              mul_le_mul (DirichletCharacter.norm_le_one χ n)
                (idealVonMangoldt_le_finrank_mul_vonMangoldt K n)
                (idealVonMangoldt_nonneg K n) zero_le_one
          _ = _ := one_mul _
    _ = (Module.finrank ℚ K : ℝ) * (Chebyshev.psi (Real.exp x) - Chebyshev.theta (Real.exp x)) := by
        rw [← Finset.mul_sum, hcomp_sum]
    _ ≤ (Module.finrank ℚ K : ℝ) * |Chebyshev.psi (Real.exp x) - Chebyshev.theta (Real.exp x)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
    _ ≤ (Module.finrank ℚ K : ℝ) * (2 * Real.sqrt (Real.exp x) * Real.log (Real.exp x)) :=
        mul_le_mul_of_nonneg_left (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (Real.one_le_exp hx))
          (Nat.cast_nonneg _)

/-- Stage 3 main theorem: de la Vallée Poussin asymptotic for the degree-one prime sum
`θ_{K, χ}^{(1)}(x)` for any number field `K`, unramified prime `M` (or `M = 1`), and character `χ mod M`. -/
private theorem theta_K_chi_estimate {M : ℕ} [NeZero M]
    (hM : M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr K)
    (χ : DirichletCharacter ℂ M)
    (hF1 : χ ≠ 1 → χ ^ 2 = 1 → twistedF K hM χ 1 ≠ 0) :
    ∃ c > 0, ∀ᶠ x : ℝ in atTop,
      ‖twistedThetaDegOne K M χ x - (if χ = 1 then (Real.exp x : ℂ) else 0)‖ ≤
        Real.exp (x - c * Real.sqrt x) := by
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  let c : ℝ := 1 / (10^6 * Real.sqrt (d : ℝ))
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, ?_⟩
  have hL_ev : ∀ᶠ L : ℝ in atTop,
      1 ≤ L ∧ 17 ≤ Real.exp L ∧ 2 * (d : ℝ) * (10^12 * (d : ℝ) * L ^ 2) ≤ Real.exp L ∧
      ‖twistedError K M χ (10^12 * (d : ℝ) * L ^ 2)‖ ≤
        16 * Real.exp (10^12 * (d : ℝ) * L ^ 2 - 2 * L) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop (Real.log 17),
      (Real.tendsto_exp_div_pow_atTop 2).eventually
        (eventually_ge_atTop (2 * 10^12 * (d : ℝ) ^ 2)),
      twistedError_estimate K hM χ hF1] with L hL h17 hpoly herr
    refine ⟨hL, ?_, ?_, herr⟩
    · have := Real.exp_le_exp.mpr h17; rwa [Real.exp_log (by norm_num)] at this
    · have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 2)).mp hpoly
      nlinarith
  filter_upwards [(Real.tendsto_sqrt_atTop.const_mul_atTop hc_pos).eventually hL_ev,
    eventually_ge_atTop (0 : ℝ)] with x ⟨hL1, hL17, hLpoly, herr⟩ hx
  let L : ℝ := c * Real.sqrt x
  have hx_eq : 10^12 * (d : ℝ) * L ^ 2 = x := by
    dsimp [L, c]
    rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt hd_pos.le, Real.sq_sqrt hx]
    field_simp [hd_pos.ne']
  rw [hx_eq] at herr hLpoly
  have hsqrt : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]; ring_nf
  have hdiff := twistedPsi_sub_thetaDegOne_le K χ hx
  rw [hsqrt, Real.log_exp] at hdiff
  have hdiff_le : ‖twistedPsi K M χ x - twistedThetaDegOne K M χ x‖ ≤ Real.exp (x - 2 * L) := by
    have h1 : (d : ℝ) * (2 * Real.exp (x / 2) * x) = (2 * (d : ℝ) * x) * Real.exp (x / 2) := by ring
    rw [h1] at hdiff
    refine hdiff.trans ?_
    calc (2 * (d : ℝ) * x) * Real.exp (x / 2)
        ≤ Real.exp L * Real.exp (x / 2) := mul_le_mul_of_nonneg_right hLpoly (Real.exp_pos _).le
      _ = Real.exp (L + x / 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (x - 2 * L) := by
          rw [Real.exp_le_exp]
          have hL2 : L ≤ L ^ 2 := by nlinarith
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
          nlinarith [hx_eq]
  have htri : twistedThetaDegOne K M χ x - (if χ = 1 then (Real.exp x : ℂ) else 0) =
      -(twistedPsi K M χ x - twistedThetaDegOne K M χ x) + twistedError K M χ x := by
    unfold twistedError; split_ifs <;> ring
  rw [htri]
  calc ‖-(twistedPsi K M χ x - twistedThetaDegOne K M χ x) + twistedError K M χ x‖
      ≤ ‖twistedPsi K M χ x - twistedThetaDegOne K M χ x‖ + ‖twistedError K M χ x‖ := by
        rw [← norm_neg (twistedPsi K M χ x - twistedThetaDegOne K M χ x)]
        exact norm_add_le _ _
    _ ≤ Real.exp (x - 2 * L) + 16 * Real.exp (x - 2 * L) := add_le_add hdiff_le herr
    _ = 17 * Real.exp (x - 2 * L) := by ring
    _ ≤ Real.exp L * Real.exp (x - 2 * L) := mul_le_mul_of_nonneg_right hL17 (Real.exp_pos _).le
    _ = Real.exp (x - L) := by rw [← Real.exp_add]; congr 1; ring

end FieldContour

end ContourDesmooth

/-! ## Section 5 · Stage 4: Frobenius Dictionary, Partial Summation, and Main Chebotarev Theorems -/

section FrobeniusDict

open NumberField Ideal OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal

variable (E : Type*) [Field E] [NumberField E]

private lemma abv_discr_eq_one_iff (v : FinPlace E) :
    v.abv (NumberField.discr E) = 1 ↔ ¬ (v.resPrime.val : ℤ) ∣ NumberField.discr E := by
  have hcoe : (((NumberField.discr E : 𝓞 E) : E)) = (NumberField.discr E : E) := by simp
  rw [← hcoe, v.abv_eq_one_iff, v.intCast_mem]

private lemma not_dvd_discr_of_algebra (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] {p : ℤ}
    (h : ¬ p ∣ NumberField.discr L) : ¬ p ∣ NumberField.discr K :=
  fun hdvd => h (hdvd.trans (NumberField.discr_dvd_discr K L))

private lemma isUnramifiedAt_of_not_dvd_discr {v : FinPlace E}
    (hv : ¬ (v.resPrime.val : ℤ) ∣ NumberField.discr E) :
    Algebra.IsUnramifiedAt ℤ v.asIdeal := by
  have hpZ : Prime (v.resPrime.val : ℤ) := Nat.prime_iff_prime_int.mp v.resPrime.property
  exact (NumberField.not_dvd_discr_iff_forall_mem E (𝓞 E) hpZ).mp hv v.asIdeal v.isPrime
    (by simpa using v.resPrime_mem)

private lemma e_eq_one_of_not_dvd_discr {v : FinPlace E}
    (hv : ¬ (v.resPrime.val : ℤ) ∣ NumberField.discr E) : v.e = 1 := by
  have := isUnramifiedAt_of_not_dvd_discr E hv
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt (R := ℤ) (p := v.asIdeal)

section GaloisFrob

variable [IsGalois ℚ E]

/-- `Gal(E/ℚ)` acts on `𝓞 E` via `galRestrict`, with `ℤ` as invariant subring. -/
private lemma isInvariant_gal : Algebra.IsInvariant ℤ (𝓞 E) Gal(E/ℚ) := by
  let inv := Algebra.isInvariant_of_isGalois ℤ ℚ E (𝓞 E)
  refine ⟨fun b hb => inv.1 b fun g => ?_⟩
  apply RingOfIntegers.coe_injective
  exact (algebraMap_galRestrict_apply ℤ g b).trans (congrArg (fun z : 𝓞 E => (z : E)) (hb g))

private lemma frob_isArithFrobAt (v : FinPlace E) :
    (galRestrict ℤ ℚ E (𝓞 E) (frob v)).toAlgHom.IsArithFrobAt v.asIdeal := by
  intro x
  have hcard : Nat.card (ℤ ⧸ v.asIdeal.under ℤ) = v.resPrime.val := rfl
  rw [hcard]
  have h1 := frob_spec v x
  have hcoe : (((galRestrict ℤ ℚ E (𝓞 E) (frob v)) x - x ^ v.resPrime.val : 𝓞 E) : E) =
      frob v (x : E) - (x : E) ^ v.resPrime.val := by
    change algebraMap (𝓞 E) E ((galRestrict ℤ ℚ E (𝓞 E) (frob v)) x - x ^ v.resPrime.val) = _
    rw [map_sub, map_pow, algebraMap_galRestrict_apply ℤ (frob v) x]
  exact (v.abv_lt_one_iff _).mp (hcoe.symm ▸ h1)

private lemma frob_eq_of_isArithFrobAt {v : FinPlace E}
    (hv : ¬ (v.resPrime.val : ℤ) ∣ NumberField.discr E)
    {σ : Gal(E/ℚ)} (hσ : (galRestrict ℤ ℚ E (𝓞 E) σ).toAlgHom.IsArithFrobAt v.asIdeal) :
    σ = frob v := by
  have hunram : Algebra.IsUnramifiedAt ℤ v.asIdeal := isUnramifiedAt_of_not_dvd_discr E hv
  have heq := hσ.eq_of_isUnramifiedAt (frob_isArithFrobAt E v) v.asIdeal.primeCompl_le_nonZeroDivisors
  have hgal : galRestrict ℤ ℚ E (𝓞 E) σ = galRestrict ℤ ℚ E (𝓞 E) (frob v) :=
    AlgEquiv.ext fun x => DFunLike.congr_fun heq x
  exact (galRestrict ℤ ℚ E (𝓞 E)).injective hgal

private lemma inertia_eq_one_of_unramified {v : FinPlace E}
    (hv : ¬ (v.resPrime.val : ℤ) ∣ NumberField.discr E)
    {g : Gal(E/ℚ)}
    (hg : ∀ x : 𝓞 E, galRestrict ℤ ℚ E (𝓞 E) g x - x ∈ v.asIdeal) :
    g = 1 := by
  have hgf : (galRestrict ℤ ℚ E (𝓞 E) (g * frob v)).toAlgHom.IsArithFrobAt v.asIdeal := by
    intro x
    have hmul : (galRestrict ℤ ℚ E (𝓞 E) (g * frob v)) x =
        (galRestrict ℤ ℚ E (𝓞 E) g) ((galRestrict ℤ ℚ E (𝓞 E) (frob v)) x) := by
      rw [map_mul]; rfl
    change (galRestrict ℤ ℚ E (𝓞 E) (g * frob v)) x - x ^ Nat.card (ℤ ⧸ v.asIdeal.under ℤ) ∈ v.asIdeal
    rw [hmul]
    have h1 := hg ((galRestrict ℤ ℚ E (𝓞 E) (frob v)) x)
    have h2 := frob_isArithFrobAt E v x
    have hadd : (galRestrict ℤ ℚ E (𝓞 E) g) ((galRestrict ℤ ℚ E (𝓞 E) (frob v)) x) -
        x ^ Nat.card (ℤ ⧸ v.asIdeal.under ℤ) =
        ((galRestrict ℤ ℚ E (𝓞 E) g) ((galRestrict ℤ ℚ E (𝓞 E) (frob v)) x) -
          (galRestrict ℤ ℚ E (𝓞 E) (frob v)) x) +
        ((galRestrict ℤ ℚ E (𝓞 E) (frob v)) x - x ^ Nat.card (ℤ ⧸ v.asIdeal.under ℤ)) := by ring
    rw [hadd]
    exact v.asIdeal.add_mem h1 h2
  have heq : g * frob v = frob v := frob_eq_of_isArithFrobAt E hv hgf
  exact mul_right_cancel (heq.trans (one_mul (frob v)).symm)

private lemma mem_smul_finPlace_iff (g : Gal(E/ℚ)) (v : FinPlace E) (x : 𝓞 E) :
    x ∈ (g • v).asIdeal ↔ (galRestrict ℤ ℚ E (𝓞 E) g⁻¹) x ∈ v.asIdeal := by
  change x ∈ (v.comap (g.symm : E →+* E)).asIdeal ↔ _
  rw [FinPlace.mem_comap_asIdeal]
  have hmap : RingOfIntegers.mapRingHom (g.symm : E →+* E) x = (galRestrict ℤ ℚ E (𝓞 E) g⁻¹) x := by
    apply RingOfIntegers.coe_injective
    exact (algebraMap_galRestrict_apply ℤ g⁻¹ x).symm
  rw [hmap]

private lemma frob_smul {v : FinPlace E}
    (hv : ¬ (v.resPrime.val : ℤ) ∣ NumberField.discr E) (g : Gal(E/ℚ)) :
    frob (g • v) = g * frob v * g⁻¹ := by
  have hres : (g • v).resPrime = v.resPrime := FinPlace.resPrime_comap (g.symm : E →+* E) v
  have hgv : ¬ ((g • v).resPrime.val : ℤ) ∣ NumberField.discr E := hres ▸ hv
  symm
  refine frob_eq_of_isArithFrobAt E hgv fun x => ?_
  have hcard : Nat.card (ℤ ⧸ (g • v).asIdeal.under ℤ) = Nat.card (ℤ ⧸ v.asIdeal.under ℤ) := by
    change (g • v).resPrime.val = v.resPrime.val
    rw [hres]
  rw [hcard, mem_smul_finPlace_iff]
  have h1 : (galRestrict ℤ ℚ E (𝓞 E) g⁻¹)
      ((galRestrict ℤ ℚ E (𝓞 E) (g * frob v * g⁻¹)) x - x ^ Nat.card (ℤ ⧸ v.asIdeal.under ℤ)) =
      (galRestrict ℤ ℚ E (𝓞 E) (frob v)) ((galRestrict ℤ ℚ E (𝓞 E) g⁻¹) x) -
        ((galRestrict ℤ ℚ E (𝓞 E) g⁻¹) x) ^ Nat.card (ℤ ⧸ v.asIdeal.under ℤ) := by
    rw [map_sub, map_pow]
    congr 1
    have hmul : g⁻¹ * (g * frob v * g⁻¹) = frob v * g⁻¹ := by group
    rw [← AlgEquiv.mul_apply, ← map_mul, hmul, map_mul, AlgEquiv.mul_apply]
  change (galRestrict ℤ ℚ E (𝓞 E) g⁻¹)
    ((galRestrict ℤ ℚ E (𝓞 E) (g * frob v * g⁻¹)) x - x ^ Nat.card (ℤ ⧸ v.asIdeal.under ℤ)) ∈ v.asIdeal
  rw [h1]
  exact frob_isArithFrobAt E v ((galRestrict ℤ ℚ E (𝓞 E) g⁻¹) x)

private lemma exists_smul_pPlaces {p : Nat.Primes} {v w : FinPlace E}
    (hv : v ∈ pPlaces E p.val) (hw : w ∈ pPlaces E p.val) :
    ∃ g : Gal(E/ℚ), g • v = w := by
  have : Algebra.IsInvariant ℤ (𝓞 E) Gal(E/ℚ) := isInvariant_gal E
  have hunder : v.asIdeal.under ℤ = w.asIdeal.under ℤ := by
    rw [v.under_int, w.under_int, mem_pPlaces.mp hv, mem_pPlaces.mp hw]
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 E) Gal(E/ℚ)
    v.asIdeal w.asIdeal hunder
  refine ⟨g, IsDedekindDomain.HeightOneSpectrum.ext ?_⟩
  ext x
  rw [mem_smul_finPlace_iff]
  -- `hg : w.asIdeal = g • v.asIdeal`
  have hmem_smul : x ∈ g • v.asIdeal ↔ (galRestrict ℤ ℚ E (𝓞 E) g⁻¹) x ∈ v.asIdeal := by
    have hact : ∀ (h : Gal(E/ℚ)) (y : 𝓞 E), h • y = (galRestrict ℤ ℚ E (𝓞 E) h) y := fun h y => by
      apply RingOfIntegers.coe_injective
      exact (algebraMap_galRestrict_apply ℤ h y).symm
    constructor
    · intro hx
      obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ (MulAction.surjective g)).mp hx
      have hgy : g • y = x := hyx
      have hinv : (galRestrict ℤ ℚ E (𝓞 E) g⁻¹) x = y := by
        rw [← hgy, hact g y, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl
      rwa [hinv]
    · intro hx
      rw [← show g • ((galRestrict ℤ ℚ E (𝓞 E) g⁻¹) x) = x by
        rw [hact g, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl]
      exact Ideal.mem_map_of_mem _ hx
  rw [hg, hmem_smul]

omit [IsGalois ℚ E] in
private lemma deg_smul (g : Gal(E/ℚ)) (v : FinPlace E) : (g • v).deg = v.deg := by
  have h := Place.deg_eq (i := (g.symm : E →+* E)) (w := Place.fin v) (v := Place.fin (g • v)) rfl
  have hrel : (Place.fin v).relDeg (g.symm : E →+* E) = 1 :=
    Place.relDeg_equiv g.symm.toRingEquiv (Place.fin v)
  rw [hrel, mul_one] at h
  exact h.symm

private lemma sum_weight_frob_eq_avg {p : Nat.Primes}
    (hp : ¬ (p.val : ℤ) ∣ NumberField.discr E)
    {v₀ : FinPlace E} (hv₀ : v₀ ∈ pPlaces E p.val) (F : Gal(E/ℚ) → ℝ) :
    (∑ v ∈ pPlaces E p.val, v.place.weight * F (frob v)) =
      (∑ g : Gal(E/ℚ), F (g * frob v₀ * g⁻¹)) / (Fintype.card Gal(E/ℚ) : ℝ) := by
  have hmaps : ∀ g ∈ (Finset.univ : Finset Gal(E/ℚ)), g • v₀ ∈ pPlaces E p.val := fun g _ => by
    rw [mem_pPlaces, FinPlace.smul_def, FinPlace.resPrime_comap]
    exact mem_pPlaces.mp hv₀
  have hcard_gal : (Fintype.card Gal(E/ℚ) : ℝ) = (Module.finrank ℚ E : ℝ) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ E]
  have hdeg_all : ∀ v ∈ pPlaces E p.val, v.deg = v₀.deg := by
    intro v hv
    obtain ⟨g, rfl⟩ := exists_smul_pPlaces E hv₀ hv
    exact deg_smul E g v₀
  have hcard_pPlaces : (pPlaces E p.val).card * v₀.deg = Fintype.card Gal(E/ℚ) := by
    have h1 := sum_deg_pPlaces E p
    rw [Finset.sum_congr rfl hdeg_all, Finset.sum_const, smul_eq_mul] at h1
    rw [h1, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ E]
  have hfib_card : ∀ v ∈ pPlaces E p.val,
      (Finset.univ.filter fun g : Gal(E/ℚ) => g • v₀ = v).card = v₀.deg := by
    intro v hv
    obtain ⟨g₀, rfl⟩ := exists_smul_pPlaces E hv₀ hv
    have heq_stab : ∀ w ∈ pPlaces E p.val,
        (Finset.univ.filter fun g : Gal(E/ℚ) => g • v₀ = w).card =
        (Finset.univ.filter fun g : Gal(E/ℚ) => g • v₀ = v₀).card := by
      intro w hw
      obtain ⟨h, rfl⟩ := exists_smul_pPlaces E hv₀ hw
      refine Finset.card_bij (fun g _ => h⁻¹ * g) ?_ ?_ ?_
      · intro g hg
        rw [Finset.mem_filter] at hg ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [mul_smul, hg.2, inv_smul_smul]
      · intro g₁ _ g₂ _ heq; exact mul_left_cancel heq
      · intro g hg
        rw [Finset.mem_filter] at hg
        exact ⟨h * g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [mul_smul, hg.2]⟩, by group⟩
    have hsum_fib : (∑ w ∈ pPlaces E p.val,
        (Finset.univ.filter fun g : Gal(E/ℚ) => g • v₀ = w).card) = Fintype.card Gal(E/ℚ) := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun g : Gal(E/ℚ) => g • v₀)
        (fun g hg => hmaps g hg), Finset.card_univ]
    rw [Finset.sum_congr rfl heq_stab, Finset.sum_const, smul_eq_mul] at hsum_fib
    have hp_pos : 0 < (pPlaces E p.val).card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
    have hstab_eq : (Finset.univ.filter fun g : Gal(E/ℚ) => g • v₀ = v₀).card = v₀.deg :=
      mul_left_cancel₀ hp_pos.ne' (hsum_fib.trans hcard_pPlaces.symm)
    rw [heq_stab (g₀ • v₀) (hmaps g₀ (Finset.mem_univ _)), hstab_eq]
  -- Group `∑ g, F (g * frob v₀ * g⁻¹)` by fiber `g • v₀ = v`
  have hgroup : (∑ g : Gal(E/ℚ), F (g * frob v₀ * g⁻¹)) =
      ∑ v ∈ pPlaces E p.val, (v.deg : ℝ) * F (frob v) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : Gal(E/ℚ) => g • v₀) hmaps]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv₀_unram : ¬ (v₀.resPrime.val : ℤ) ∣ NumberField.discr E := by
      rwa [mem_pPlaces.mp hv₀]
    have hconst : ∀ g ∈ Finset.univ.filter (fun g : Gal(E/ℚ) => g • v₀ = v),
        F (g * frob v₀ * g⁻¹) = F (frob v) := fun g hg => by
      rw [← frob_smul E hv₀_unram g, (Finset.mem_filter.mp hg).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib_card v hv, hdeg_all v hv]
  rw [hgroup, hcard_gal, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  change ((v.deg : ℝ) / (Module.finrank ℚ E : ℝ)) * F (frob v) =
    ((v.deg : ℝ) * F (frob v)) / (Module.finrank ℚ E : ℝ)
  ring

private lemma frobWeight_eq_class_indicator (φ : Gal(E/ℚ)) {p : Nat.Primes}
    (hp : ¬ (p.val : ℤ) ∣ NumberField.discr E)
    {v₀ : FinPlace E} (hv₀ : v₀ ∈ pPlaces E p.val) :
    frobWeight E φ p =
      (if IsConj (frob v₀) φ then (1 : ℝ) else 0) /
        ((Finset.univ.filter fun ψ : Gal(E/ℚ) => IsConj ψ φ).card : ℝ) := by
  have hfw : frobWeight E φ p =
      ∑ v ∈ pPlaces E p.val, v.place.weight * (if frob v = φ then (1 : ℝ) else 0) := by
    unfold frobWeight
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv => ?_
    have habv : v.abv (NumberField.discr E) = 1 :=
      (abv_discr_eq_one_iff E v).mpr (by rwa [mem_pPlaces.mp hv])
    simp [habv]
  rw [hfw, sum_weight_frob_eq_avg E hp hv₀ (fun ψ => if ψ = φ then (1 : ℝ) else 0)]
  by_cases hconj : IsConj (frob v₀) φ
  · simp only [hconj, ↓reduceIte]
    obtain ⟨g₀, hg₀⟩ := isConj_iff.mp hconj
    -- Orbit-stabilizer: `#{g | g (frob v₀) g⁻¹ = φ} * #{ψ | IsConj ψ φ} = |G|`
    have hcard_mul :
        (Finset.univ.filter fun g : Gal(E/ℚ) => g * frob v₀ * g⁻¹ = φ).card *
          (Finset.univ.filter fun ψ : Gal(E/ℚ) => IsConj ψ φ).card =
        Fintype.card Gal(E/ℚ) := by
      have hmaps : ∀ g ∈ (Finset.univ : Finset Gal(E/ℚ)),
          g * frob v₀ * g⁻¹ ∈ Finset.univ.filter (fun ψ : Gal(E/ℚ) => IsConj ψ φ) := fun g _ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isConj_iff.mpr ⟨g, rfl⟩).symm.trans hconj⟩
      have hfib : ∀ ψ ∈ Finset.univ.filter (fun ψ : Gal(E/ℚ) => IsConj ψ φ),
          (Finset.univ.filter fun g : Gal(E/ℚ) => g * frob v₀ * g⁻¹ = ψ).card =
          (Finset.univ.filter fun g : Gal(E/ℚ) => g * frob v₀ * g⁻¹ = φ).card := by
        intro ψ hψ
        obtain ⟨u, hu⟩ := isConj_iff.mp (Finset.mem_filter.mp hψ).2
        refine Finset.card_bij (fun g _ => u * g) ?_ ?_ ?_
        · intro g hg
          rw [Finset.mem_filter] at hg ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have : (u * g) * frob v₀ * (u * g)⁻¹ = u * (g * frob v₀ * g⁻¹) * u⁻¹ := by group
          rw [this, hg.2, hu]
        · intro g₁ _ g₂ _ heq; exact mul_left_cancel heq
        · intro g hg
          rw [Finset.mem_filter] at hg
          refine ⟨u⁻¹ * g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
          have : (u⁻¹ * g) * frob v₀ * (u⁻¹ * g)⁻¹ = u⁻¹ * (g * frob v₀ * g⁻¹) * u := by group
          rw [this, hg.2, ← hu]; group
      have hsum := Finset.card_eq_sum_card_fiberwise
        (f := fun g : Gal(E/ℚ) => g * frob v₀ * g⁻¹) hmaps
      rw [Finset.card_univ, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
      exact hsum.symm
    have hnum : (∑ g : Gal(E/ℚ), if g * frob v₀ * g⁻¹ = φ then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun g : Gal(E/ℚ) => g * frob v₀ * g⁻¹ = φ).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hnum]
    have hcc_pos : (0 : ℝ) < ((Finset.univ.filter fun ψ : Gal(E/ℚ) => IsConj ψ φ).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, IsConj.refl φ⟩⟩)
    have hG_pos : (0 : ℝ) < (Fintype.card Gal(E/ℚ) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_eq_div_iff hG_pos.ne' hcc_pos.ne', one_mul]
    exact_mod_cast hcard_mul
  · rw [ite_eq_right hconj, zero_div]
    refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun g _ => ?_))
    exact ite_eq_right fun heq => hconj (isConj_iff.mpr ⟨g, heq⟩)

/-- Fundamental Frobenius-inertia criterion: for `K = fixedField H` and unramified `v | u | p`,
`u.f ∣ m ↔ (frob v) ^ m ∈ H` for every `m > 0`. -/
private lemma inertiaDeg_dvd_iff_frob_pow_mem (H : Subgroup Gal(E/ℚ))
    {v : FinPlace E} (hv : ¬ (v.resPrime.val : ℤ) ∣ NumberField.discr E)
    {m : ℕ} (hm : 0 < m) :
    (v.comap (algebraMap (IntermediateField.fixedField H) E)).f ∣ m ↔ (frob v) ^ m ∈ H := by
  let K := IntermediateField.fixedField H
  let u : FinPlace K := v.comap (algebraMap K E)
  have hres : u.resPrime = v.resPrime := FinPlace.resPrime_comap (algebraMap K E) v
  have hp_gt1 : 1 < v.resPrime.val := v.resPrime.property.one_lt
  have hfrob_pow : ∀ (k : ℕ) (x : 𝓞 E),
      (galRestrict ℤ ℚ E (𝓞 E) ((frob v) ^ k)) x - x ^ (v.resPrime.val ^ k) ∈ v.asIdeal := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', map_mul, AlgEquiv.mul_apply, pow_succ, pow_mul]
      have h1 : (galRestrict ℤ ℚ E (𝓞 E) (frob v)) ((galRestrict ℤ ℚ E (𝓞 E) ((frob v) ^ k)) x) -
          ((galRestrict ℤ ℚ E (𝓞 E) ((frob v) ^ k)) x) ^ v.resPrime.val ∈ v.asIdeal :=
        frob_isArithFrobAt E v ((galRestrict ℤ ℚ E (𝓞 E) ((frob v) ^ k)) x)
      have h2 : ((galRestrict ℤ ℚ E (𝓞 E) ((frob v) ^ k)) x) ^ v.resPrime.val -
          (x ^ (v.resPrime.val ^ k)) ^ v.resPrime.val ∈ v.asIdeal := by
        rw [← Ideal.Quotient.eq, RingHom.map_pow, RingHom.map_pow, Ideal.Quotient.eq.mpr (ih x)]
      have hsum : (galRestrict ℤ ℚ E (𝓞 E) (frob v)) ((galRestrict ℤ ℚ E (𝓞 E) ((frob v) ^ k)) x) -
          (x ^ (v.resPrime.val ^ k)) ^ v.resPrime.val =
          ((galRestrict ℤ ℚ E (𝓞 E) (frob v)) ((galRestrict ℤ ℚ E (𝓞 E) ((frob v) ^ k)) x) -
            ((galRestrict ℤ ℚ E (𝓞 E) ((frob v) ^ k)) x) ^ v.resPrime.val) +
          (((galRestrict ℤ ℚ E (𝓞 E) ((frob v) ^ k)) x) ^ v.resPrime.val -
            (x ^ (v.resPrime.val ^ k)) ^ v.resPrime.val) := by ring
      rw [hsum]
      exact v.asIdeal.add_mem h1 h2
  -- Step 1: `(frob v) ^ u.f ∈ H` via existence of relative arithmetic Frobenius in `Gal(E/K)`
  have hfrob_uf_mem : (frob v) ^ u.f ∈ H := by
    have hfinQ : Finite (𝓞 E ⧸ v.asIdeal) := by
      apply Nat.finite_of_card_ne_zero
      change Ideal.absNorm v.asIdeal ≠ 0
      rw [v.absNorm_eq]; exact pow_ne_zero _ v.resPrime.property.ne_zero
    have : IsGalois K E := IsGalois.tower_top_of_isGalois ℚ K E
    let invK := Algebra.isInvariant_of_isGalois (𝓞 K) K E (𝓞 E)
    have : Algebra.IsInvariant (𝓞 K) (𝓞 E) Gal(E/K) := ⟨fun b hb =>
      invK.1 b fun g => by
        apply RingOfIntegers.coe_injective
        exact (algebraMap_galRestrict_apply (𝓞 K) g b).trans
          (congrArg (fun z : 𝓞 E => (z : E)) (hb g))⟩
    obtain ⟨τ, hτ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(E/K) v.asIdeal
    let τQ : Gal(E/ℚ) := τ.restrictScalars ℚ
    have hτQ_mem : τQ ∈ H := by
      rw [← IntermediateField.fixingSubgroup_fixedField H]
      intro x
      exact τ.commutes x
    -- Check `Nat.card (𝓞 K ⧸ v.asIdeal.under (𝓞 K)) = v.resPrime.val ^ u.f`
    have hcard_K : Nat.card (𝓞 K ⧸ v.asIdeal.under (𝓞 K)) = v.resPrime.val ^ u.f := by
      have hunder : v.asIdeal.under (𝓞 K) = u.asIdeal := rfl
      rw [hunder]
      change Ideal.absNorm u.asIdeal = v.resPrime.val ^ u.f
      rw [u.absNorm_eq, hres]
    have hτ_mod : ∀ x : 𝓞 E,
        (galRestrict ℤ ℚ E (𝓞 E) τQ) x - x ^ (v.resPrime.val ^ u.f) ∈ v.asIdeal := by
      intro x
      have h1 := hτ x
      rw [hcard_K] at h1
      have heq : (galRestrict ℤ ℚ E (𝓞 E) τQ) x = τ • x := by
        apply RingOfIntegers.coe_injective
        exact (algebraMap_galRestrict_apply ℤ τQ x).trans rfl
      rwa [heq]
    -- Deduce `τQ⁻¹ * (frob v) ^ u.f = 1` by triviality of inertia at unramified `v`
    have hdiff_one : (frob v) ^ u.f * τQ⁻¹ = 1 := by
      refine inertia_eq_one_of_unramified E hv fun x => ?_
      let y := (galRestrict ℤ ℚ E (𝓞 E) τQ⁻¹) x
      have hxy : (galRestrict ℤ ℚ E (𝓞 E) τQ) y = x := by
        dsimp [y]
        rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      have h1 := hfrob_pow u.f y
      have h2 := hτ_mod y
      have hsub : (galRestrict ℤ ℚ E (𝓞 E) ((frob v) ^ u.f * τQ⁻¹)) x - x =
          ((galRestrict ℤ ℚ E (𝓞 E) ((frob v) ^ u.f)) y - y ^ (v.resPrime.val ^ u.f)) -
          ((galRestrict ℤ ℚ E (𝓞 E) τQ) y - y ^ (v.resPrime.val ^ u.f)) := by
        rw [map_mul, AlgEquiv.mul_apply, hxy]; dsimp [y]; ring
      rw [hsub]
      exact v.asIdeal.sub_mem h1 h2
    have heq : (frob v) ^ u.f = τQ := mul_inv_eq_one.mp hdiff_one
    rwa [heq]
  constructor
  · rintro ⟨k, rfl⟩
    rw [pow_mul]
    exact H.pow_mem hfrob_uf_mem k
  · intro hmem
    -- Show every element of the finite field `𝓞 K ⧸ u.asIdeal` satisfies `y ^ (p ^ m) = y`
    have hfix : ∀ x : 𝓞 K, (galRestrict ℤ ℚ E (𝓞 E) ((frob v) ^ m))
        (RingOfIntegers.mapRingHom (algebraMap K E) x) =
        RingOfIntegers.mapRingHom (algebraMap K E) x := by
      intro x
      apply RingOfIntegers.coe_injective
      rw [algebraMap_galRestrict_apply ℤ]
      exact x.1.2 ⟨(frob v) ^ m, hmem⟩
    have hpow_quot : ∀ y : 𝓞 K ⧸ u.asIdeal, y ^ (v.resPrime.val ^ m) = y := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_pow, Ideal.Quotient.eq, ← Ideal.neg_mem_iff, neg_sub]
      change x - x ^ (v.resPrime.val ^ m) ∈ (v.comap (algebraMap K E)).asIdeal
      rw [FinPlace.mem_comap_asIdeal, map_sub, map_pow]
      have hsub := hfrob_pow m (RingOfIntegers.mapRingHom (algebraMap K E) x)
      rwa [hfix x] at hsub
    -- `𝓞 K ⧸ u.asIdeal` is a finite field of cardinality `p ^ u.f`; its unit group is cyclic of order `p ^ u.f - 1`
    let : Field (𝓞 K ⧸ u.asIdeal) := Ideal.Quotient.field u.asIdeal
    have hcard_u : Nat.card (𝓞 K ⧸ u.asIdeal) = v.resPrime.val ^ u.f := by
      change Ideal.absNorm u.asIdeal = v.resPrime.val ^ u.f
      rw [u.absNorm_eq, hres]
    have hfin_u : Finite (𝓞 K ⧸ u.asIdeal) := Nat.finite_of_card_ne_zero
      (hcard_u ▸ pow_ne_zero _ v.resPrime.property.ne_zero)
    let : Fintype (𝓞 K ⧸ u.asIdeal) := Fintype.ofFinite _
    have hfcard_u : Fintype.card (𝓞 K ⧸ u.asIdeal) = v.resPrime.val ^ u.f := by
      rw [← Nat.card_eq_fintype_card, hcard_u]
    obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := (𝓞 K ⧸ u.asIdeal)ˣ)
    have hord_α : orderOf α = v.resPrime.val ^ u.f - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hα, Nat.card_eq_fintype_card,
        Fintype.card_units, hfcard_u]
    have hα_pow : α ^ (v.resPrime.val ^ m - 1) = 1 := by
      apply Units.ext
      have h1 : (α : 𝓞 K ⧸ u.asIdeal) ^ (v.resPrime.val ^ m) = (α : 𝓞 K ⧸ u.asIdeal) := hpow_quot α.1
      have hpos : 1 ≤ v.resPrime.val ^ m := Nat.one_le_pow m _ v.resPrime.property.pos
      have hmul : (α : 𝓞 K ⧸ u.asIdeal) ^ (v.resPrime.val ^ m - 1) * (α : 𝓞 K ⧸ u.asIdeal) =
          1 * (α : 𝓞 K ⧸ u.asIdeal) := by
        rw [← pow_succ, Nat.sub_add_cancel hpos, h1, one_mul]
      exact mul_right_cancel₀ α.ne_zero hmul
    have hdvd_pow : v.resPrime.val ^ u.f - 1 ∣ v.resPrime.val ^ m - 1 := by
      rw [← hord_α]
      exact orderOf_dvd_of_pow_eq_one hα_pow
    -- Elementary arithmetic: `p^a - 1 ∣ p^b - 1 → a ∣ b` for `p > 1`
    have hrem : m % u.f = 0 := by
      let r := m % u.f
      let q := m / u.f
      have hdiv : u.f * q + r = m := Nat.div_add_mod m u.f
      have hr_lt : r < u.f := Nat.mod_lt m u.f_pos
      have hp_le_pow : v.resPrime.val ≤ v.resPrime.val ^ u.f := by
        simpa [pow_one] using Nat.pow_le_pow_right hp_gt1.le u.f_pos
      have hge : 1 ≤ v.resPrime.val ^ u.f := by omega
      have hmod1 : v.resPrime.val ^ u.f ≡ 1 [MOD (v.resPrime.val ^ u.f - 1)] := by
        rw [Nat.ModEq]
        conv_lhs => arg 1; rw [← Nat.sub_add_cancel hge]
        rw [Nat.add_mod_left]
      have hmod_m : v.resPrime.val ^ m ≡ 1 [MOD (v.resPrime.val ^ u.f - 1)] := by
        have hge_m : 1 ≤ v.resPrime.val ^ m := Nat.one_le_pow _ _ v.resPrime.property.pos
        have := Nat.modEq_zero_iff_dvd.mpr hdvd_pow
        have hadd := this.add_right 1
        rwa [Nat.sub_add_cancel hge_m, zero_add] at hadd
      have hmod_r : v.resPrime.val ^ r ≡ 1 [MOD (v.resPrime.val ^ u.f - 1)] := by
        have h1 : v.resPrime.val ^ m = (v.resPrime.val ^ u.f) ^ q * v.resPrime.val ^ r := by
          rw [← hdiv, pow_add, pow_mul]
        have h2 : (v.resPrime.val ^ u.f) ^ q * v.resPrime.val ^ r ≡
            1 ^ q * v.resPrime.val ^ r [MOD (v.resPrime.val ^ u.f - 1)] :=
          (hmod1.pow q).mul_right _
        rw [one_pow, one_mul, ← h1] at h2
        exact h2.symm.trans hmod_m
      have hlt_pow : v.resPrime.val ^ r < v.resPrime.val ^ u.f :=
        Nat.pow_lt_pow_right hp_gt1 hr_lt
      have h1_lt : 1 < v.resPrime.val ^ u.f - 1 ∨ v.resPrime.val ^ u.f = 2 := by omega
      rcases h1_lt with hlt | heq2
      · have hmod_eq : v.resPrime.val ^ r % (v.resPrime.val ^ u.f - 1) = 1 := by
          rw [hmod_r, Nat.mod_eq_of_lt hlt]
        have hpr_eq1 : v.resPrime.val ^ r = 1 := by
          have hle : v.resPrime.val ^ r ≤ v.resPrime.val ^ u.f - 1 := by omega
          rcases hle.eq_or_lt with hEq | hLt
          · rw [hEq, Nat.mod_self] at hmod_eq; omega
          · rwa [Nat.mod_eq_of_lt hLt] at hmod_eq
        by_contra hr0
        have : 1 < v.resPrime.val ^ r := one_lt_pow₀ hp_gt1 hr0
        omega
      · have : u.f = 1 := by
          by_contra hne
          have h2 : 2 ≤ u.f := by have := u.f_pos; omega
          have h4 : 4 ≤ v.resPrime.val ^ u.f := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ v.resPrime.val ^ 2 := Nat.pow_le_pow_left hp_gt1 2
              _ ≤ v.resPrime.val ^ u.f := Nat.pow_le_pow_right v.resPrime.property.pos h2
          omega
        omega
    exact Nat.dvd_of_mod_eq_zero hrem

private lemma inertiaDeg_eq_one_iff_frob_mem (H : Subgroup Gal(E/ℚ))
    {v : FinPlace E} (hv : ¬ (v.resPrime.val : ℤ) ∣ NumberField.discr E) :
    (v.comap (algebraMap (IntermediateField.fixedField H) E)).f = 1 ↔ frob v ∈ H := by
  have h := inertiaDeg_dvd_iff_frob_pow_mem E H hv Nat.one_pos
  rw [Nat.dvd_one, pow_one] at h
  exact h

private lemma degOne_count_eq_subClassAvg (H : Subgroup Gal(E/ℚ))
    {p : Nat.Primes} (hp : ¬ (p.val : ℤ) ∣ NumberField.discr E)
    {v₀ : FinPlace E} (hv₀ : v₀ ∈ pPlaces E p.val) :
    (((pPlaces (IntermediateField.fixedField H) p.val).filter (fun u => u.f = 1)).card : ℝ) /
      (Module.finrank ℚ (IntermediateField.fixedField H) : ℝ) =
      subClassAvg H (frob v₀) := by
  let K := IntermediateField.fixedField H
  have hK_unram : ¬ (p.val : ℤ) ∣ NumberField.discr K := not_dvd_discr_of_algebra K E hp
  have hlhs : (((pPlaces K p.val).filter (fun u => u.f = 1)).card : ℝ) / (Module.finrank ℚ K : ℝ) =
      ∑ u ∈ (pPlaces K p.val).filter (fun u => u.f = 1), u.place.weight := by
    have hterm : ∀ u ∈ (pPlaces K p.val).filter (fun u => u.f = 1),
        u.place.weight = 1 / (Module.finrank ℚ K : ℝ) := by
      intro u hu
      rw [Finset.mem_filter, mem_pPlaces] at hu
      have he1 : u.e = 1 := e_eq_one_of_not_dvd_discr K (by rwa [hu.1])
      change (u.deg : ℝ) / (Module.finrank ℚ K : ℝ) = 1 / (Module.finrank ℚ K : ℝ)
      rw [FinPlace.deg, he1, hu.2, mul_one, Nat.cast_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [hlhs]
  have hpush : (∑ u ∈ (pPlaces K p.val).filter (fun u => u.f = 1), u.place.weight) =
      ∑ v ∈ pPlaces E p.val, v.place.weight * (if frob v ∈ H then (1 : ℝ) else 0) := by
    have hcomap : ∀ u ∈ pPlaces K p.val,
        u.place.weight = ∑ v ∈ (pPlaces E p.val).filter (fun v => v.comap (algebraMap K E) = u),
          v.place.weight := by
      intro u hu
      have h := Place.sum_weight_comap (algebraMap K E) u.place
      rw [← h]
      symm
      have hfin : Function.HasFiniteSupport (fun w : Place E =>
          if w.comap (algebraMap K E) = u.place then w.weight else 0) :=
        (Place.finite_comap (algebraMap K E) u.place).subset fun w hw =>
          of_not_not fun h0 => hw (ite_eq_right h0)
      rw [Place.finsum_split hfin]
      have hinf : (∑ w : InfinitePlace E,
          if (Place.inf w).comap (algebraMap K E) = u.place then (Place.inf w).weight else 0) = 0 := by
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [ite_eq_right]
        intro h0
        cases h0
      rw [hinf, zero_add]
      rw [finsum_eq_sum_of_support_subset _ (s := pPlaces E p.val)]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hiff : (Place.fin v).comap (algebraMap K E) = u.place ↔ v.comap (algebraMap K E) = u := by
          change Place.fin (v.comap (algebraMap K E)) = Place.fin u ↔ _
          exact Place.fin.injEq _ _ |>.to_iff
        exact if_congr hiff.symm rfl rfl
      · intro v hv
        rw [Finset.mem_coe, mem_pPlaces]
        by_contra hne
        apply hv
        dsimp only
        rw [ite_eq_right]
        intro h0
        have hveq : v.comap (algebraMap K E) = u := Place.fin.inj h0
        have := congrArg (fun w : FinPlace K => w.resPrime.val) hveq
        rw [FinPlace.resPrime_comap, mem_pPlaces.mp hu] at this
        exact hne this
    rw [Finset.sum_congr rfl (fun u hu => hcomap u (Finset.mem_filter.mp hu).1)]
    rw [← Finset.sum_biUnion (by
      intro u₁ _ u₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2))]
    have hset : ((pPlaces K p.val).filter (fun u => u.f = 1)).biUnion
        (fun u => (pPlaces E p.val).filter (fun v => v.comap (algebraMap K E) = u)) =
        (pPlaces E p.val).filter (fun v => frob v ∈ H) := by
      ext v
      rw [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨u, hu, hv⟩
        rw [Finset.mem_filter] at hu hv
        refine ⟨hv.1, ?_⟩
        have hv_unram : ¬ (v.resPrime.val : ℤ) ∣ NumberField.discr E := by rwa [mem_pPlaces.mp hv.1]
        exact (inertiaDeg_eq_one_iff_frob_mem E H hv_unram).mp (hv.2 ▸ hu.2)
      · rintro ⟨hv, hfrob⟩
        refine ⟨v.comap (algebraMap K E), Finset.mem_filter.mpr ⟨?_, ?_⟩,
          Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
        · rw [mem_pPlaces, FinPlace.resPrime_comap]; exact mem_pPlaces.mp hv
        · have hv_unram : ¬ (v.resPrime.val : ℤ) ∣ NumberField.discr E := by rwa [mem_pPlaces.mp hv]
          exact (inertiaDeg_eq_one_iff_frob_mem E H hv_unram).mpr hfrob
    rw [hset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  rw [hpush, sum_weight_frob_eq_avg E hp hv₀ (fun ψ => if ψ ∈ H then (1 : ℝ) else 0), subClassAvg]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Multiplicativity of `idealCount` on coprime positive integers. -/
private lemma idealCount_mul_of_coprime (F : Type*) [Field F] [NumberField F]
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    idealCount F (a * b) = idealCount F a * idealCount F b := by
  rw [← card_idealsOfNorm, ← card_idealsOfNorm, ← card_idealsOfNorm, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_
  · rintro ⟨A, B⟩ hp
    rw [Finset.mem_product, mem_idealsOfNorm, mem_idealsOfNorm] at hp
    rw [mem_idealsOfNorm, map_mul, hp.1.2, hp.2.2]
    exact ⟨(Nat.mul_pos ha hb).ne', rfl⟩
  · rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ heq
    rw [Finset.mem_product] at hp₁ hp₂
    have hA₁ := ne_bot_of_mem_idealsOfNorm F hp₁.1
    have hB₁ := ne_bot_of_mem_idealsOfNorm F hp₁.2
    have hA₂ := ne_bot_of_mem_idealsOfNorm F hp₂.1
    have hB₂ := ne_bot_of_mem_idealsOfNorm F hp₂.2
    have hnf : UniqueFactorizationMonoid.normalizedFactors A₁ +
        UniqueFactorizationMonoid.normalizedFactors B₁ =
        UniqueFactorizationMonoid.normalizedFactors A₂ +
        UniqueFactorizationMonoid.normalizedFactors B₂ := by
      rw [← UniqueFactorizationMonoid.normalizedFactors_mul (show A₁ ≠ 0 from hA₁) (show B₁ ≠ 0 from hB₁),
        ← UniqueFactorizationMonoid.normalizedFactors_mul (show A₂ ≠ 0 from hA₂) (show B₂ ≠ 0 from hB₂), heq]
    have hcop_P : ∀ (I : Ideal (𝓞 F)) (k : ℕ), I ∈ idealsOfNorm F k →
        ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I, Ideal.absNorm P ∣ k := by
      intro I k hI P hP
      have hPdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
      rw [← ((mem_idealsOfNorm F).mp hI).2]
      exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hPdvd)
    have hfilt_a : ∀ (A B : Ideal (𝓞 F)), A ∈ idealsOfNorm F a → B ∈ idealsOfNorm F b →
        (UniqueFactorizationMonoid.normalizedFactors A + UniqueFactorizationMonoid.normalizedFactors B).filter
          (fun P => Nat.Coprime (Ideal.absNorm P) b) = UniqueFactorizationMonoid.normalizedFactors A := by
      intro A B hA hB
      rw [Multiset.filter_add]
      have h1 : (UniqueFactorizationMonoid.normalizedFactors A).filter
          (fun P => Nat.Coprime (Ideal.absNorm P) b) = UniqueFactorizationMonoid.normalizedFactors A :=
        Multiset.filter_eq_self.mpr fun P hP => hcop.coprime_dvd_left (hcop_P A a hA P hP)
      have h2 : (UniqueFactorizationMonoid.normalizedFactors B).filter
          (fun P => Nat.Coprime (Ideal.absNorm P) b) = 0 := by
        refine Multiset.filter_eq_nil.mpr fun P hP hcopP => ?_
        have hdvd := hcop_P B b hB P hP
        have hPgt : 1 < Ideal.absNorm P := by
          have hPp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
          have hne0 : Ideal.absNorm P ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hPp.ne_zero
          have hne1 : Ideal.absNorm P ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp
            (Ideal.isPrime_of_prime hPp).ne_top
          omega
        have h1' : Ideal.absNorm P ∣ 1 := by
          rw [← Nat.coprime_iff_gcd_eq_one.mp hcopP]; exact Nat.dvd_gcd dvd_rfl hdvd
        exact hPgt.ne' (Nat.eq_one_of_dvd_one h1')
      rw [h1, h2, add_zero]
    have hnfA : UniqueFactorizationMonoid.normalizedFactors A₁ =
        UniqueFactorizationMonoid.normalizedFactors A₂ := by
      rw [← hfilt_a A₁ B₁ hp₁.1 hp₁.2, hnf, hfilt_a A₂ B₂ hp₂.1 hp₂.2]
    have hAeq : A₁ = A₂ := by
      have hA₁' : A₁ ≠ ⊥ := hA₁
      have hA₂' : A₂ ≠ ⊥ := hA₂
      rw [← ideal_prod_normalizedFactors_eq F hA₁', ← ideal_prod_normalizedFactors_eq F hA₂', hnfA]
    have hBeq : B₁ = B₂ := mul_left_cancel₀ (show A₁ ≠ 0 from hA₁) (by rw [← hAeq] at heq; exact heq)
    exact Prod.ext hAeq hBeq
  · intro I hI
    have hIne := ne_bot_of_mem_idealsOfNorm F hI
    have hnorm := ((mem_idealsOfNorm F).mp hI).2
    have hms_cop : ∀ (s : Multiset ℕ) (m : ℕ), (∀ x ∈ s, Nat.Coprime x m) → Nat.Coprime s.prod m := by
      intro s m
      induction s using Multiset.induction_on with
      | empty => intro _; exact Nat.coprime_one_left m
      | @cons x t ih =>
        intro hx
        rw [Multiset.prod_cons]
        exact (hx x (Multiset.mem_cons_self x t)).mul_left
          (ih fun y hy => hx y (Multiset.mem_cons_of_mem hy))
    let ma := (UniqueFactorizationMonoid.normalizedFactors I).filter (fun P => Nat.Coprime (Ideal.absNorm P) b)
    let mb := (UniqueFactorizationMonoid.normalizedFactors I).filter (fun P => ¬ Nat.Coprime (Ideal.absNorm P) b)
    have hmab : ma + mb = UniqueFactorizationMonoid.normalizedFactors I :=
      Multiset.filter_add_not _ _
    have hprod_eq : ma.prod * mb.prod = I := by
      rw [← Multiset.prod_add, hmab, ideal_prod_normalizedFactors_eq F hIne]
    have hnorm_ab : Ideal.absNorm ma.prod * Ideal.absNorm mb.prod = a * b := by
      rw [← map_mul, hprod_eq, hnorm]
    have hcop_ma : Nat.Coprime (Ideal.absNorm ma.prod) b := by
      have hprod_norm : Ideal.absNorm ma.prod = (ma.map Ideal.absNorm).prod := map_multiset_prod _ _
      rw [hprod_norm]
      exact hms_cop _ _ fun x hx => by
        obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hx
        exact (Multiset.mem_filter.mp hP).2
    have hcop_mb : Nat.Coprime (Ideal.absNorm mb.prod) a := by
      have hprod_norm : Ideal.absNorm mb.prod = (mb.map Ideal.absNorm).prod := map_multiset_prod _ _
      rw [hprod_norm]
      refine hms_cop _ _ fun x hx => ?_
      obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hx
      obtain ⟨hPI, hncop⟩ := Multiset.mem_filter.mp hP
      have hPp := UniqueFactorizationMonoid.prime_of_normalized_factor P hPI
      let v : FinPlace F := primeToFinPlace F hPp
      have hnormP : Ideal.absNorm P = v.resPrime.val ^ v.f := v.absNorm_eq
      rw [hnormP] at hncop ⊢
      have hp_dvd_b : v.resPrime.val ∣ b := by
        by_contra hndvd
        have hcop_p : Nat.Coprime v.resPrime.val b := (v.resPrime.property.coprime_iff_not_dvd).mpr hndvd
        exact hncop (hcop_p.pow_left v.f)
      have hp_ndvd_a : ¬ v.resPrime.val ∣ a := fun hdvd =>
        v.resPrime.property.not_dvd_one (by rw [← Nat.coprime_iff_gcd_eq_one.mp hcop]; exact Nat.dvd_gcd hdvd hp_dvd_b)
      exact ((v.resPrime.property.coprime_iff_not_dvd).mpr hp_ndvd_a).pow_left v.f
    have hdvd_a : Ideal.absNorm ma.prod ∣ a :=
      hcop_ma.dvd_of_dvd_mul_right ⟨Ideal.absNorm mb.prod, hnorm_ab.symm⟩
    have hdvd_b : Ideal.absNorm mb.prod ∣ b :=
      hcop_mb.dvd_of_dvd_mul_left ⟨Ideal.absNorm ma.prod, by linarith⟩
    have hma_eq : Ideal.absNorm ma.prod = a := by
      have hle : Ideal.absNorm ma.prod ≤ a := Nat.le_of_dvd ha hdvd_a
      have hmb_le : Ideal.absNorm mb.prod ≤ b := Nat.le_of_dvd hb hdvd_b
      have hmb_pos : 0 < Ideal.absNorm mb.prod := by
        by_contra h0; rw [show Ideal.absNorm mb.prod = 0 by omega, mul_zero] at hnorm_ab; nlinarith
      nlinarith
    have hmb_eq : Ideal.absNorm mb.prod = b :=
      mul_left_cancel₀ ha.ne' (hma_eq ▸ hnorm_ab)
    exact ⟨(ma.prod, mb.prod), Finset.mem_product.mpr
      ⟨(mem_idealsOfNorm F).mpr ⟨ha.ne', hma_eq⟩, (mem_idealsOfNorm F).mpr ⟨hb.ne', hmb_eq⟩⟩, hprod_eq⟩

/-- Dirichlet convolution of two multiplicative functions is multiplicative on coprime positive integers. -/
private lemma conv_mul_of_coprime {f g : ℕ → ℂ}
    (hf : ∀ {x y : ℕ}, 0 < x → 0 < y → Nat.Coprime x y → f (x * y) = f x * f y)
    (hg : ∀ {x y : ℕ}, 0 < x → 0 < y → Nat.Coprime x y → g (x * y) = g x * g y)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    (∑ ab ∈ (a * b).divisorsAntidiagonal, f ab.1 * g ab.2) =
      (∑ x ∈ a.divisorsAntidiagonal, f x.1 * g x.2) *
      (∑ y ∈ b.divisorsAntidiagonal, f y.1 * g y.2) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => (p.1.1 * p.2.1, p.1.2 * p.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hp
    rw [Finset.mem_product, Nat.mem_divisorsAntidiagonal, Nat.mem_divisorsAntidiagonal] at hp
    rw [Nat.mem_divisorsAntidiagonal]
    refine ⟨?_, (Nat.mul_pos ha hb).ne'⟩
    calc (a₁ * b₁) * (a₂ * b₂) = (a₁ * a₂) * (b₁ * b₂) := by ring
      _ = a * b := by rw [hp.1.1, hp.2.1]
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hp₁ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩ hp₂ heq
    rw [Finset.mem_product, Nat.mem_divisorsAntidiagonal, Nat.mem_divisorsAntidiagonal] at hp₁ hp₂
    have h1 : a₁ * b₁ = a₁' * b₁' := congrArg Prod.fst heq
    have h2 : a₂ * b₂ = a₂' * b₂' := congrArg Prod.snd heq
    have hcop_a1_b1' : Nat.Coprime a₁ b₁' :=
      (hcop.coprime_dvd_left ⟨a₂, hp₁.1.1.symm⟩).coprime_dvd_right ⟨b₂', hp₂.2.1.symm⟩
    have hcop_a1'_b1 : Nat.Coprime a₁' b₁ :=
      (hcop.coprime_dvd_left ⟨a₂', hp₂.1.1.symm⟩).coprime_dvd_right ⟨b₂, hp₁.2.1.symm⟩
    have ha1 : a₁ = a₁' := Nat.dvd_antisymm
      (hcop_a1_b1'.dvd_of_dvd_mul_right ⟨b₁, h1.symm⟩)
      (hcop_a1'_b1.dvd_of_dvd_mul_right ⟨b₁', h1⟩)
    have ha1_pos : 0 < a₁ := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hp₁; exact hp₁.1.2 hp₁.1.1.symm)
    have hb1 : b₁ = b₁' := mul_left_cancel₀ ha1_pos.ne' (ha1 ▸ h1)
    have ha2 : a₂ = a₂' := mul_left_cancel₀ ha1_pos.ne' (hp₁.1.1.trans (ha1 ▸ hp₂.1.1.symm))
    have hb1_pos : 0 < b₁ := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hp₁; exact hp₁.2.2 hp₁.2.1.symm)
    have hb2 : b₂ = b₂' := mul_left_cancel₀ hb1_pos.ne' (hp₁.2.1.trans (hb1 ▸ hp₂.2.1.symm))
    subst ha1; subst ha2; subst hb1; subst hb2; rfl
  · rintro ⟨d₁, d₂⟩ hd
    rw [Nat.mem_divisorsAntidiagonal] at hd
    let a₁ := Nat.gcd d₁ a
    let b₁ := Nat.gcd d₁ b
    let a₂ := Nat.gcd d₂ a
    let b₂ := Nat.gcd d₂ b
    have hcop_ab1 : a₁ * b₁ = d₁ := by
      have hd1_dvd : d₁ ∣ a * b := ⟨d₂, hd.1.symm⟩
      have h1 := Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hcop rfl
      rw [← hcop.gcd_mul d₁, Nat.gcd_eq_left hd1_dvd]
    have hcop_ab2 : a₂ * b₂ = d₂ := by
      have hd2_dvd : d₂ ∣ a * b := ⟨d₁, by linarith [hd.1]⟩
      rw [← hcop.gcd_mul d₂, Nat.gcd_eq_left hd2_dvd]
    have ha12 : a₁ * a₂ = a := by
      have hmul : (a₁ * a₂) * (b₁ * b₂) = a * b := by
        calc (a₁ * a₂) * (b₁ * b₂) = (a₁ * b₁) * (a₂ * b₂) := by ring
          _ = d₁ * d₂ := by rw [hcop_ab1, hcop_ab2]
          _ = a * b := hd.1
      have hda : a₁ * a₂ ∣ a := by
        have hcop1 : Nat.Coprime (a₁ * a₂) b :=
          (hcop.coprime_dvd_left (Nat.gcd_dvd_right d₁ a)).mul_left
            (hcop.coprime_dvd_left (Nat.gcd_dvd_right d₂ a))
        exact hcop1.dvd_of_dvd_mul_right ⟨b₁ * b₂, hmul.symm⟩
      have hdb : b₁ * b₂ ∣ b := by
        have hcop2 : Nat.Coprime (b₁ * b₂) a :=
          (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right d₁ b)).mul_left
            (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right d₂ b))
        exact hcop2.dvd_of_dvd_mul_left ⟨a₁ * a₂, by linarith [hmul]⟩
      have hle_a : a₁ * a₂ ≤ a := Nat.le_of_dvd ha hda
      have hle_b : b₁ * b₂ ≤ b := Nat.le_of_dvd hb hdb
      have hpos_b : 0 < b₁ * b₂ := by
        by_contra h0; rw [show b₁ * b₂ = 0 by omega, mul_zero] at hmul; nlinarith
      nlinarith
    have hb12 : b₁ * b₂ = b := by
      have hmul : (a₁ * a₂) * (b₁ * b₂) = a * b := by
        calc (a₁ * a₂) * (b₁ * b₂) = (a₁ * b₁) * (a₂ * b₂) := by ring
          _ = d₁ * d₂ := by rw [hcop_ab1, hcop_ab2]
          _ = a * b := hd.1
      exact mul_left_cancel₀ ha.ne' (ha12 ▸ hmul)
    exact ⟨((a₁, a₂), (b₁, b₂)), Finset.mem_product.mpr
      ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨ha12, ha.ne'⟩,
       Nat.mem_divisorsAntidiagonal.mpr ⟨hb12, hb.ne'⟩⟩, Prod.ext hcop_ab1 hcop_ab2⟩
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hp
    rw [Finset.mem_product, Nat.mem_divisorsAntidiagonal, Nat.mem_divisorsAntidiagonal] at hp
    have ha1_pos : 0 < a₁ := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hp; exact hp.1.2 hp.1.1.symm
    have ha2_pos : 0 < a₂ := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hp; exact hp.1.2 hp.1.1.symm
    have hb1_pos : 0 < b₁ := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hp; exact hp.2.2 hp.2.1.symm
    have hb2_pos : 0 < b₂ := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hp; exact hp.2.2 hp.2.1.symm
    have hc1 : Nat.Coprime a₁ b₁ :=
      (hcop.coprime_dvd_left ⟨a₂, hp.1.1.symm⟩).coprime_dvd_right ⟨b₂, hp.2.1.symm⟩
    have hc2 : Nat.Coprime a₂ b₂ :=
      (hcop.coprime_dvd_left ⟨a₁, by linarith [hp.1.1]⟩).coprime_dvd_right ⟨b₁, by linarith [hp.2.1]⟩
    rw [hf ha1_pos hb1_pos hc1, hg ha2_pos hb2_pos hc2]
    ring

/-- Number of exponent tuples on a finite set of places `S` with weighted degree sum `k`. -/
private def countOn {F : Type*} [Field F] [NumberField F] (S : Finset (FinPlace F)) (k : ℕ) : ℕ :=
  Nat.card {e : S → ℕ // (∑ v : S, v.1.f * e v) = k}

private lemma countOn_empty {F : Type*} [Field F] [NumberField F] (k : ℕ) :
    (countOn (∅ : Finset (FinPlace F)) k : ℂ) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte]
    have huniq : Unique {e : (∅ : Finset (FinPlace F)) → ℕ // (∑ v : (∅ : Finset (FinPlace F)), v.1.f * e v) = 0} :=
      { default := ⟨fun v => (Finset.notMem_empty v.1 v.2).elim, by simp⟩
        uniq := fun ⟨e, _⟩ => Subtype.ext (funext fun v => (Finset.notMem_empty v.1 v.2).elim) }
    change (Nat.card {e : (∅ : Finset (FinPlace F)) → ℕ // (∑ v : (∅ : Finset (FinPlace F)), v.1.f * e v) = 0} : ℂ) = 1
    rw [Nat.card_unique, Nat.cast_one]
  · rw [ite_eq_right hk]
    have hemp : IsEmpty {e : (∅ : Finset (FinPlace F)) → ℕ // (∑ v : (∅ : Finset (FinPlace F)), v.1.f * e v) = k} :=
      ⟨fun ⟨_, he⟩ => hk (by simpa using he.symm)⟩
    change (Nat.card {e : (∅ : Finset (FinPlace F)) → ℕ // (∑ v : (∅ : Finset (FinPlace F)), v.1.f * e v) = k} : ℂ) = 0
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

private lemma range_conv_assoc (f g h : ℕ → ℂ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (∑ i ∈ Finset.range (j + 1), f i * g (j - i)) * h (k - j)) =
    ∑ i ∈ Finset.range (k + 1), f i * ∑ r ∈ Finset.range (k - i + 1), g r * h (k - i - r) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx ⊢
    dsimp only; omega
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx₁ hx₂
    have h2 : x₁.2 = x₂.2 := congrArg Sigma.fst heq
    have h1 : x₁.1 - x₁.2 = x₂.1 - x₂.2 := congrArg Sigma.snd heq
    exact Sigma.ext (by omega) (by simp [h2])
  · intro y hy
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hy
    refine ⟨⟨y.1 + y.2, y.1⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp only; omega
    · exact Sigma.ext rfl (by simp)
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx
    have hsub : k - x.2 - (x.1 - x.2) = k - x.1 := by omega
    rw [hsub]; ring

private lemma range_conv_comm (f g : ℕ → ℂ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), f j * g (k - j)) =
    ∑ j ∈ Finset.range (k + 1), g j * f (k - j) := by
  refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj; rw [Finset.mem_range] at hj
    rw [show k - (k - j) = j by omega, mul_comm]

private lemma countOn_insert {F : Type*} [Field F] [NumberField F]
    (S : Finset (FinPlace F)) (v : FinPlace F) (hv : v ∉ S) (k : ℕ) :
    (countOn (insert v S) k : ℂ) =
      ∑ j ∈ Finset.range (k + 1),
        (if v.f ∣ j then (1 : ℂ) else 0) * (countOn S (k - j) : ℂ) := by
  let VS : Finset (FinPlace F) := insert v S
  have hfin_set : ∀ (T : Finset (FinPlace F)) (r : ℕ),
      Finite {e : T → ℕ // (∑ w : T, w.1.f * e w) = r} := fun T r => by
    refine Finite.of_injective (f := fun e : {e : T → ℕ // (∑ w : T, w.1.f * e w) = r} =>
      (fun w : T => (⟨e.1 w, Nat.lt_succ_of_le (by
        have h1 : w.1.f * e.1 w ≤ ∑ u : T, u.1.f * e.1 u :=
          Finset.single_le_sum (f := fun u : T => u.1.f * e.1 u) (fun u _ => Nat.zero_le _) (Finset.mem_univ w)
        rw [e.2] at h1
        exact (Nat.le_mul_of_pos_left (e.1 w) w.1.f_pos).trans h1)⟩ : Fin (r + 1)))) ?_
    intro a b h
    exact Subtype.ext (funext fun w => Fin.mk.inj (congrFun h w))
  have hsplit_sum : ∀ (e : VS → ℕ),
      (∑ w : VS, w.1.f * e w) =
      v.f * e ⟨v, Finset.mem_insert_self v S⟩ +
        ∑ w : S, w.1.f * e ⟨w.1, Finset.mem_insert_of_mem w.2⟩ := by
    intro e
    let v' : VS := ⟨v, Finset.mem_insert_self v S⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v')]
    congr 1
    refine Finset.sum_bij (fun w hw => ⟨w.1, (Finset.mem_insert.mp w.2).resolve_left (by
      intro h0
      exact (Finset.mem_erase.mp hw).1 (Subtype.ext h0))⟩) ?_ ?_ ?_ ?_
    · intro w _; exact Finset.mem_univ _
    · intro w₁ _ w₂ _ heq; exact Subtype.ext (congrArg (Subtype.val : S → FinPlace F) heq)
    · intro w _
      refine ⟨⟨w.1, Finset.mem_insert_of_mem w.2⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
      intro h0
      have hweq : w.1 = v := congrArg Subtype.val h0
      exact hv (hweq ▸ w.2)
    · intro w _; rfl
  let ESet := {e : VS → ℕ // (∑ w : VS, w.1.f * e w) = k}
  let : Fintype ESet := Fintype.ofFinite _
  have hnat : countOn VS k =
      ∑ j ∈ Finset.range (k + 1), (if v.f ∣ j then 1 else 0) * countOn S (k - j) := by
    change Nat.card ESet = _
    rw [Nat.card_eq_fintype_card]
    have hsum_card : Fintype.card ESet =
        ∑ j ∈ Finset.range (k + 1),
          (Finset.univ.filter fun e : ESet =>
            v.f * e.1 ⟨v, Finset.mem_insert_self v S⟩ = j).card := by
      rw [← Finset.card_eq_sum_card_fiberwise
        (f := fun e : ESet => v.f * e.1 ⟨v, Finset.mem_insert_self v S⟩)
        (fun e _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          have hle := Finset.single_le_sum (f := fun w : VS => w.1.f * e.1 w) (fun w _ => Nat.zero_le _)
            (Finset.mem_univ (⟨v, Finset.mem_insert_self v S⟩ : VS))
          rw [e.2] at hle
          exact hle))),
        Finset.card_univ]
    rw [hsum_card]
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases hdvd : v.f ∣ j
    · simp only [hdvd, ↓reduceIte, one_mul]
      obtain ⟨q, rfl⟩ := hdvd
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr ?_
      refine
        { toFun := fun ⟨⟨e, he⟩, hfilt⟩ =>
            ⟨fun w => e ⟨w.1, Finset.mem_insert_of_mem w.2⟩, by
              have hq : v.f * e ⟨v, Finset.mem_insert_self v S⟩ = v.f * q := (Finset.mem_filter.mp hfilt).2
              have hs := hsplit_sum e
              dsimp only
              omega⟩
          invFun := fun ⟨e', he'⟩ =>
            ⟨⟨fun w => if h : w.1 = v then q else e' ⟨w.1, (Finset.mem_insert.mp w.2).resolve_left h⟩, by
              rw [hsplit_sum]
              have hle : v.f * q ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
              have hsumS : (∑ w : S, w.1.f * (if h : w.1 = v then q
                  else e' ⟨w.1, (Finset.mem_insert.mp (Finset.mem_insert_of_mem w.2)).resolve_left h⟩)) =
                  ∑ w : S, w.1.f * e' w := by
                refine Finset.sum_congr rfl fun w _ => ?_
                have hne : w.1 ≠ v := fun h0 => hv (h0 ▸ w.2)
                simp [hne]
              simp only [↓reduceDIte, hsumS, he']
              omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
          left_inv := fun ⟨⟨e, he⟩, hfilt⟩ => by
            apply Subtype.ext; apply Subtype.ext; funext w
            dsimp
            split_ifs with hw
            · have hq : v.f * e ⟨v, Finset.mem_insert_self v S⟩ = v.f * q := (Finset.mem_filter.mp hfilt).2
              have hev : e ⟨v, Finset.mem_insert_self v S⟩ = q := mul_left_cancel₀ v.f_pos.ne' hq
              have hweq : w = ⟨v, Finset.mem_insert_self v S⟩ := Subtype.ext hw
              rw [hweq, hev]
            · rfl
          right_inv := fun ⟨e', he'⟩ => by
            apply Subtype.ext; funext w
            have hne : w.1 ≠ v := fun h0 => hv (h0 ▸ w.2)
            simp [hne] }
    · rw [ite_eq_right hdvd, zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ heq
      exact hdvd ⟨e.1 ⟨v, Finset.mem_insert_self v S⟩, heq.symm⟩
  exact_mod_cast hnat

private lemma countOn_union {F : Type*} [Field F] [NumberField F]
    (S T : Finset (FinPlace F)) (hdisj : Disjoint S T) (k : ℕ) :
    (countOn (S ∪ T) k : ℂ) =
      ∑ j ∈ Finset.range (k + 1), (countOn S j : ℂ) * (countOn T (k - j) : ℂ) := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.empty_union]
    simp_rw [countOn_empty]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0; simp [hj0]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos k))).elim
  | @insert v U hv ih =>
    have hvT : v ∉ T := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self v U)
    have hvUT : v ∉ U ∪ T := by simp [hv, hvT]
    have hdisj' : Disjoint U T := hdisj.mono_left (Finset.subset_insert v U)
    rw [Finset.insert_union, countOn_insert (U ∪ T) v hvUT k]
    simp_rw [ih hdisj', countOn_insert U v hv]
    exact (range_conv_assoc (fun i => if v.f ∣ i then (1 : ℂ) else 0)
      (fun r => (countOn U r : ℂ)) (fun r => (countOn T r : ℂ)) k).symm

/-- Number of ideals of prime-power norm `p^k` equals `countOn (pPlaces F p) k`. -/
private lemma idealCount_prime_pow_eq_countOn (F : Type*) [Field F] [NumberField F]
    (p : Nat.Primes) (k : ℕ) :
    idealCount F (p.val ^ k) = countOn (pPlaces F p.val) k := by
  rw [← card_idealsOfNorm F (p.val ^ k), ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨I, hI⟩ =>
        ⟨fun v => (UniqueFactorizationMonoid.normalizedFactors I).count v.1.asIdeal, by
          have hIne := ne_bot_of_mem_idealsOfNorm F hI
          have hnorm := ((mem_idealsOfNorm F).mp hI).2
          have hsupp : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I,
              ∃ v ∈ pPlaces F p.val, v.asIdeal = P := by
            intro P hP
            have hPp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
            let v : FinPlace F := primeToFinPlace F hPp
            have hPdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
            have hndvd : Ideal.absNorm P ∣ p.val ^ k :=
              hnorm ▸ Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hPdvd)
            have hpeq : v.resPrime.val = p.val := by
              have h1 : v.resPrime.val ∣ p.val ^ k :=
                (v.absNorm_eq ▸ dvd_pow_self _ v.f_pos.ne').trans hndvd
              exact (Nat.prime_dvd_prime_iff_eq v.resPrime.property p.property).mp
                (v.resPrime.property.dvd_of_dvd_pow h1)
            exact ⟨v, mem_pPlaces.mpr hpeq, rfl⟩
          have hprod : Ideal.absNorm I = ∏ v : pPlaces F p.val,
              p.val ^ (v.1.f * (UniqueFactorizationMonoid.normalizedFactors I).count v.1.asIdeal) := by
            have hIeq : I = ∏ v : pPlaces F p.val,
                v.1.asIdeal ^ (UniqueFactorizationMonoid.normalizedFactors I).count v.1.asIdeal := by
              conv_lhs => rw [← ideal_prod_normalizedFactors_eq F hIne]
              rw [Finset.prod_multiset_count (UniqueFactorizationMonoid.normalizedFactors I),
                Finset.prod_coe_sort (pPlaces F p.val) (fun v => v.asIdeal ^ (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal),
                ← Finset.prod_image (f := fun m : Ideal (𝓞 F) => m ^ (UniqueFactorizationMonoid.normalizedFactors I).count m)
                  (g := fun v : FinPlace F => v.asIdeal)
                  (fun v₁ _ v₂ _ h => IsDedekindDomain.HeightOneSpectrum.ext h)]
              refine Finset.prod_subset ?_ fun P _ hPnot => ?_
              · intro P hP
                obtain ⟨v, hv, rfl⟩ := hsupp P (Multiset.mem_toFinset.mp hP)
                exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
              · rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hPnot), pow_zero]
            conv_lhs => rw [hIeq]
            rw [map_prod]
            refine Finset.prod_congr rfl fun v _ => by
              rw [map_pow, v.1.absNorm_eq, mem_pPlaces.mp v.2, ← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum] at hprod
          exact Nat.pow_right_injective p.property.two_le (hprod.symm.trans hnorm)⟩
      invFun := fun ⟨e, he⟩ =>
        ⟨∏ v : pPlaces F p.val, v.1.asIdeal ^ e v, (mem_idealsOfNorm F).mpr
          ⟨(pow_pos p.property.pos k).ne', by
            rw [map_prod]
            have hterm : ∀ v : pPlaces F p.val,
                Ideal.absNorm (v.1.asIdeal ^ e v) = p.val ^ (v.1.f * e v) := fun v => by
              rw [map_pow, v.1.absNorm_eq, mem_pPlaces.mp v.2, ← pow_mul]
            simp_rw [hterm, Finset.prod_pow_eq_pow_sum, he]⟩⟩
      left_inv := fun ⟨I, hI⟩ => by
        apply Subtype.ext
        change (∏ v : pPlaces F p.val,
          v.1.asIdeal ^ (UniqueFactorizationMonoid.normalizedFactors I).count v.1.asIdeal) = I
        have hIne := ne_bot_of_mem_idealsOfNorm F hI
        have hnorm := ((mem_idealsOfNorm F).mp hI).2
        have hsupp : (UniqueFactorizationMonoid.normalizedFactors I).toFinset ⊆
            (pPlaces F p.val).image (fun v : FinPlace F => v.asIdeal) := by
          intro P hP
          have hPm := Multiset.mem_toFinset.mp hP
          have hPp := UniqueFactorizationMonoid.prime_of_normalized_factor P hPm
          let v : FinPlace F := primeToFinPlace F hPp
          have hndvd : Ideal.absNorm P ∣ p.val ^ k :=
            hnorm ▸ Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp
              (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPm))
          have hpeq : v.resPrime.val = p.val :=
            (Nat.prime_dvd_prime_iff_eq v.resPrime.property p.property).mp
              (v.resPrime.property.dvd_of_dvd_pow
                ((v.absNorm_eq ▸ dvd_pow_self _ v.f_pos.ne').trans hndvd))
          exact Finset.mem_image.mpr ⟨v, mem_pPlaces.mpr hpeq, rfl⟩
        conv_rhs => rw [← ideal_prod_normalizedFactors_eq F hIne]
        rw [Finset.prod_multiset_count (UniqueFactorizationMonoid.normalizedFactors I),
          Finset.prod_coe_sort (pPlaces F p.val) (fun v => v.asIdeal ^ (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal),
          ← Finset.prod_image (f := fun m : Ideal (𝓞 F) => m ^ (UniqueFactorizationMonoid.normalizedFactors I).count m)
            (g := fun v : FinPlace F => v.asIdeal)
            (fun v₁ _ v₂ _ h => IsDedekindDomain.HeightOneSpectrum.ext h)]
        exact (Finset.prod_subset hsupp fun P _ hPnot => by
          rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hPnot), pow_zero]).symm
      right_inv := fun ⟨e, he⟩ => by
        apply Subtype.ext
        funext v
        have hprod_ne : ∀ S : Finset (pPlaces F p.val),
            (∏ w ∈ S, w.1.asIdeal ^ e w) ≠ 0 := fun S =>
          Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ w.1.ne_bot
        have hnf_prod : ∀ S : Finset (pPlaces F p.val),
            UniqueFactorizationMonoid.normalizedFactors (∏ w ∈ S, w.1.asIdeal ^ e w) =
            ∑ w ∈ S, e w • ({w.1.asIdeal} : Multiset (Ideal (𝓞 F))) := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            rw [Finset.prod_empty, Finset.sum_empty]
            exact UniqueFactorizationMonoid.normalizedFactors_one
          | @insert w U hw ih =>
            have hwP : Prime w.1.asIdeal := Ideal.prime_of_isPrime w.1.ne_bot w.1.isPrime
            rw [Finset.prod_insert hw, Finset.sum_insert hw,
              UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ hwP.ne_zero) (hprod_ne U),
              UniqueFactorizationMonoid.normalizedFactors_pow,
              ideal_normalizedFactors_prime F hwP, ih]
        dsimp only
        rw [hnf_prod Finset.univ, Multiset.count_sum']
        rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hne
          have hne_id : w.1.asIdeal ≠ v.1.asIdeal := fun h =>
            hne (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext h))
          rw [Multiset.count_nsmul, Multiset.count_singleton, ite_eq_right hne_id.symm, mul_zero]
        · intro h; exact (h (Finset.mem_univ v)).elim }

/-- Quadratic-extension coprime convolution identity: for `K = fixedField H`, real quadratic `χ`,
and `K' = fixedField {g ∈ H | χ (ρ g) = 1}`, we have `a_{K'}(n) = (a_K * (χ · a_K))(n)` for all
`n ≥ 1` coprime to `M * |discr E|`. -/
private lemma quad_ext_coprime_conv {M : ℕ} [NeZero M]
    (ρ : Gal(E/ℚ) →* (ZMod M)ˣ)
    (hρ_frob : ∀ v : FinPlace E, Nat.Coprime v.resPrime.val M →
      (ρ (frob v) : ZMod M) = (v.resPrime.val : ZMod M))
    (H : Subgroup Gal(E/ℚ))
    (hρ_surj : ∀ a : (ZMod M)ˣ, ∃ g ∈ H, ρ g = a)
    (χ : DirichletCharacter ℂ M) (hχ_ne : χ ≠ 1) (hχ_sq : χ ^ 2 = 1) :
    let H' : Subgroup Gal(E/ℚ) :=
      { carrier := {g | g ∈ H ∧ χ (ρ g) = 1}
        mul_mem' := fun {a b} ha hb => ⟨H.mul_mem ha.1 hb.1, by rw [map_mul, Units.val_mul, map_mul, ha.2, hb.2, mul_one]⟩
        one_mem' := ⟨H.one_mem, by simp⟩
        inv_mem' := fun {a} ha => ⟨H.inv_mem ha.1, by
          have h1 : χ (ρ a) * χ (ρ a⁻¹) = 1 := by
            rw [← map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, map_one]
          rwa [ha.2, one_mul] at h1⟩ }
    ∀ n : ℕ, 0 < n → Nat.Coprime n (M * (NumberField.discr E).natAbs) →
      (idealCount (IntermediateField.fixedField H') n : ℂ) =
        ∑ ab ∈ n.divisorsAntidiagonal,
          (idealCount (IntermediateField.fixedField H) ab.1 : ℂ) *
            (χ ab.2 * (idealCount (IntermediateField.fixedField H) ab.2 : ℂ)) := by
  intro H'
  let K := IntermediateField.fixedField H
  let K' := IntermediateField.fixedField H'
  have hH'_le : H' ≤ H := fun _ hg => hg.1
  have hK_le : K ≤ K' := IntermediateField.fixedField_antitone hH'_le
  let : Algebra K K' := (Subsemiring.inclusion hK_le).toAlgebra
  have : IsScalarTower K K' E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℚ K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- Compute `[K' : K] = 2` via `|H| = 2 * |H'|`
  have hcard_H : Nat.card H = 2 * Nat.card H' := by
    have hex_a : ∃ a : (ZMod M)ˣ, χ a ≠ 1 := by
      by_contra hall; push Not at hall
      exact hχ_ne (MulChar.ext fun x => by rw [hall x, MulChar.one_apply x.isUnit])
    obtain ⟨a, ha⟩ := hex_a
    obtain ⟨g₀, hg₀H, hg₀ρ⟩ := hρ_surj a
    have hg₀_val : χ (ρ g₀) = -1 := by
      have hsq : χ (ρ g₀) * χ (ρ g₀) = 1 := by
        have := congrArg (fun ψ : DirichletCharacter ℂ M => ψ (ρ g₀)) hχ_sq
        rw [sq, MulChar.mul_apply, MulChar.one_apply (ρ g₀).isUnit] at this
        exact this
      rcases mul_self_eq_one_iff.mp hsq with h1 | hm1
      · exact (ha (hg₀ρ ▸ h1)).elim
      · exact hm1
    have hbij : H ≃ Bool × H' :=
      { toFun := fun ⟨g, hg⟩ =>
          if h : χ (ρ g) = 1 then (false, ⟨g, hg, h⟩)
          else (true, ⟨g₀⁻¹ * g, H.mul_mem (H.inv_mem hg₀H) hg, by
            have hsq : χ (ρ g) * χ (ρ g) = 1 := by
              have := congrArg (fun ψ : DirichletCharacter ℂ M => ψ (ρ g)) hχ_sq
              rw [sq, MulChar.mul_apply, MulChar.one_apply (ρ g).isUnit] at this
              exact this
            have hg_val : χ (ρ g) = -1 := (mul_self_eq_one_iff.mp hsq).resolve_left h
            have hinv : χ (ρ g₀⁻¹) = -1 := by
              have h1 : χ (ρ g₀) * χ (ρ g₀⁻¹) = 1 := by
                rw [← map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, map_one]
              rw [hg₀_val] at h1; linear_combination -h1
            rw [map_mul, Units.val_mul, map_mul, hinv, hg_val]; ring⟩)
        invFun := fun ⟨b, ⟨h, hh⟩⟩ =>
          if b then ⟨g₀ * h, H.mul_mem hg₀H hh.1⟩ else ⟨h, hh.1⟩
        left_inv := fun ⟨g, hg⟩ => by
          dsimp
          by_cases h : χ (ρ g) = 1
          · simp [h]
          · simp only [h, ↓reduceDIte, ↓reduceIte]
            exact Subtype.ext (by group)
        right_inv := fun ⟨b, ⟨h, hh⟩⟩ => by
          cases b
          · dsimp; simp [hh.2]
          · dsimp
            have hne : χ (ρ (g₀ * h)) ≠ 1 := by
              rw [map_mul, Units.val_mul, map_mul, hg₀_val, hh.2, mul_one]; norm_num
            rw [dite_eq_right hne]
            exact Prod.ext rfl (Subtype.ext (by group)) }
    rw [Nat.card_congr hbij, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  have hfinrank_KK' : Module.finrank K K' = 2 := by
    have h1 := Module.finrank_mul_finrank K K' E
    rw [IntermediateField.finrank_fixedField_eq_card H,
      IntermediateField.finrank_fixedField_eq_card H', hcard_H] at h1
    have hH'_pos : 0 < Nat.card H' := Nat.card_pos
    exact mul_right_cancel₀ hH'_pos.ne' h1
  -- Prove the identity at any single prime power `n = p ^ m` with `p` prime, `p ∤ M * |discr E|`
  have hprime_pow : ∀ (p : Nat.Primes) (m : ℕ),
      Nat.Coprime p.val (M * (NumberField.discr E).natAbs) →
      (idealCount K' (p.val ^ m) : ℂ) =
        ∑ ab ∈ (p.val ^ m).divisorsAntidiagonal,
          (idealCount K ab.1 : ℂ) * (χ ab.2 * (idealCount K ab.2 : ℂ)) := by
    intro p m hcop_p
    have hcop_M : Nat.Coprime p.val M := hcop_p.coprime_dvd_right (dvd_mul_right M _)
    have hp_unram : ¬ (p.val : ℤ) ∣ NumberField.discr E := by
      intro hdvd
      have hdvd_nat : p.val ∣ (NumberField.discr E).natAbs := Int.natCast_dvd.mp hdvd
      have hdvd1 : p.val ∣ 1 := by
        rw [← Nat.coprime_iff_gcd_eq_one.mp hcop_p]
        exact Nat.dvd_gcd dvd_rfl (hdvd_nat.trans (dvd_mul_left _ _))
      exact p.property.not_dvd_one hdvd1
    have hK_unram : ¬ (p.val : ℤ) ∣ NumberField.discr K := not_dvd_discr_of_algebra K E hp_unram
    have hK'_unram : ¬ (p.val : ℤ) ∣ NumberField.discr K' := not_dvd_discr_of_algebra K' E hp_unram
    -- Fiber `W u := {w ∈ pPlaces K' p | w lies over u}` for each `u ∈ pPlaces K p`
    let W (u : FinPlace K) : Finset (FinPlace K') :=
      (pPlaces K' p.val).filter (fun w => w.comap (algebraMap K K') = u)
    -- Single-prime local identity at each `u ∈ pPlaces K p.val`
    have hlocal : ∀ u ∈ pPlaces K p.val, ∀ k : ℕ,
        (countOn (W u) k : ℂ) =
          ∑ j ∈ Finset.range (k + 1),
            (if u.f ∣ j then (1 : ℂ) else 0) *
              (if u.f ∣ (k - j) then χ (p.val ^ (k - j)) else 0) := by
      intro u hu k
      have hu_e : u.e = 1 := e_eq_one_of_not_dvd_discr K (by rwa [mem_pPlaces.mp hu])
      have hsum_rel : ∑ w ∈ W u, (Place.fin w).relDeg (algebraMap K K') = 2 := by
        have h := Place.sum_relDeg K K' u.place
        rw [hfinrank_KK'] at h
        rw [← h]
        refine Finset.sum_bij (fun w hw => ⟨Place.fin w, by
          change Place.fin (w.comap (algebraMap K K')) = Place.fin u
          rw [(Finset.mem_filter.mp hw).2]⟩) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro _ _; exact Finset.mem_univ _
        · intro w₁ _ w₂ _ heq; exact Place.fin.inj (congrArg Subtype.val heq)
        · rintro ⟨w, hw⟩ _
          cases w with
          | inf wi => cases hw
          | fin wf =>
            have hwf : wf.comap (algebraMap K K') = u := Place.fin.inj hw
            have hwp : wf ∈ pPlaces K' p.val := by
              rw [mem_pPlaces, ← FinPlace.resPrime_comap (algebraMap K K') wf, hwf]
              exact mem_pPlaces.mp hu
            exact ⟨wf, Finset.mem_filter.mpr ⟨hwp, hwf⟩, rfl⟩
      have hrel_eq : ∀ w ∈ W u, w.f = u.f * (Place.fin w).relDeg (algebraMap K K') := by
        intro w hw
        have hw_e : w.e = 1 := e_eq_one_of_not_dvd_discr K' (by rwa [mem_pPlaces.mp (Finset.mem_filter.mp hw).1])
        have hdeg := Place.deg_eq (i := algebraMap K K') (w := Place.fin w) (v := Place.fin u) (by
          change Place.fin (w.comap (algebraMap K K')) = Place.fin u
          rw [(Finset.mem_filter.mp hw).2])
        change w.deg = u.deg * _ at hdeg
        rwa [FinPlace.deg, FinPlace.deg, hw_e, hu_e, one_mul, one_mul] at hdeg
      have hW_ne : (W u).Nonempty := by
        by_contra h0
        rw [Finset.not_nonempty_iff_eq_empty] at h0
        rw [h0, Finset.sum_empty] at hsum_rel
        omega
      obtain ⟨w₀, hw₀⟩ := hW_ne
      obtain ⟨vP, hvP⟩ := Place.comap_surjective (algebraMap K' E) w₀.place
      cases vP with
      | inf _ => cases hvP
      | fin v =>
        have hvw₀ : v.comap (algebraMap K' E) = w₀ := Place.fin.inj hvP
        have hvu : v.comap (algebraMap K E) = u := by
          have h1 : v.comap (algebraMap K E) = (v.comap (algebraMap K' E)).comap (algebraMap K K') := by
            apply Place.fin.inj
            change (Place.fin v).comap ((algebraMap K' E).comp (algebraMap K K')) = _
            exact Place.comap_comp (Place.fin v) (algebraMap K' E) (algebraMap K K')
          rw [h1, hvw₀, (Finset.mem_filter.mp hw₀).2]
        have hv_res : v.resPrime.val = p.val := by
          rw [← FinPlace.resPrime_comap (algebraMap K E) v, hvu, mem_pPlaces.mp hu]
        have hv_unram : ¬ (v.resPrime.val : ℤ) ∣ NumberField.discr E := hv_res ▸ hp_unram
        have hχ_pow : χ (ρ ((frob v) ^ u.f)) = χ ((p.val : ZMod M) ^ u.f) := by
          rw [map_pow, Units.val_pow_eq_pow_val, hρ_frob v (hv_res ▸ hcop_M), hv_res]
        have huf_H : (frob v) ^ u.f ∈ H :=
          (inertiaDeg_dvd_iff_frob_pow_mem E H hv_unram u.f_pos).mp (hvu ▸ dvd_rfl)
        have hsplit_iff : w₀.f ∣ u.f ↔ χ ((p.val : ZMod M) ^ u.f) = 1 := by
          rw [← hvw₀, inertiaDeg_dvd_iff_frob_pow_mem E H' hv_unram u.f_pos]
          change ((frob v) ^ u.f ∈ H ∧ χ (ρ ((frob v) ^ u.f)) = 1) ↔ _
          rw [hχ_pow]
          exact ⟨And.right, fun h => ⟨huf_H, h⟩⟩
        have hrel0_pos : 0 < (Place.fin w₀).relDeg (algebraMap K K') := Place.relDeg_pos _ _
        have hrel0_le2 : (Place.fin w₀).relDeg (algebraMap K K') ≤ 2 := by
          rw [← hsum_rel]
          exact Finset.single_le_sum (f := fun w => (Place.fin w).relDeg (algebraMap K K'))
            (fun w _ => Nat.zero_le _) hw₀
        by_cases hχ1 : χ ((p.val : ZMod M) ^ u.f) = 1
        · -- Case 1: `u` splits into two primes `w₀ ≠ w₁` with `w₀.f = w₁.f = u.f`
          have hdvd0 : w₀.f ∣ u.f := hsplit_iff.mpr hχ1
          have hrel0 : (Place.fin w₀).relDeg (algebraMap K K') = 1 := by
            have h1 := hrel_eq w₀ hw₀
            have hle : w₀.f ≤ u.f := Nat.le_of_dvd u.f_pos hdvd0
            nlinarith [u.f_pos]
          have hsum_er : ∑ w ∈ (W u).erase w₀, (Place.fin w).relDeg (algebraMap K K') = 1 := by
            have h1 := Finset.add_sum_erase (W u) (fun w => (Place.fin w).relDeg (algebraMap K K')) hw₀
            omega
          have her_ne : ((W u).erase w₀).Nonempty := by
            by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
            rw [h0, Finset.sum_empty] at hsum_er; omega
          obtain ⟨w₁, hw₁⟩ := her_ne
          have hrel1_pos : 0 < (Place.fin w₁).relDeg (algebraMap K K') := Place.relDeg_pos _ _
          have hrel1_le : (Place.fin w₁).relDeg (algebraMap K K') ≤ 1 := by
            rw [← hsum_er]
            exact Finset.single_le_sum (f := fun w => (Place.fin w).relDeg (algebraMap K K'))
              (fun w _ => Nat.zero_le _) hw₁
          have hrel1 : (Place.fin w₁).relDeg (algebraMap K K') = 1 := by omega
          have hW_eq : W u = {w₀, w₁} := by
            ext w
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hw
              by_contra hneither
              push Not at hneither
              have hw_er : w ∈ ((W u).erase w₀).erase w₁ :=
                Finset.mem_erase.mpr ⟨hneither.2, Finset.mem_erase.mpr ⟨hneither.1, hw⟩⟩
              have h2 := Finset.add_sum_erase ((W u).erase w₀)
                (fun w => (Place.fin w).relDeg (algebraMap K K')) hw₁
              have h3 : 1 ≤ ∑ w ∈ ((W u).erase w₀).erase w₁, (Place.fin w).relDeg (algebraMap K K') :=
                (Place.relDeg_pos (algebraMap K K') (Place.fin w)).trans_le
                  (Finset.single_le_sum (f := fun w => (Place.fin w).relDeg (algebraMap K K'))
                    (fun _ _ => Nat.zero_le _) hw_er)
              omega
            · rintro (rfl | rfl)
              · exact hw₀
              · exact Finset.mem_of_mem_erase hw₁
          have hne01 : w₀ ≠ w₁ := (Finset.mem_erase.mp hw₁).1.symm
          have hw0f : w₀.f = u.f := by rw [hrel_eq w₀ hw₀, hrel0, mul_one]
          have hw1f : w₁.f = u.f := by rw [hrel_eq w₁ (Finset.mem_of_mem_erase hw₁), hrel1, mul_one]
          rw [hW_eq, countOn_insert {w₁} w₀ (by simp [hne01]) k]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hw0f]
          congr 1
          change (countOn (insert w₁ ∅) (k - j) : ℂ) = _
          rw [countOn_insert ∅ w₁ (by simp) (k - j)]
          simp_rw [countOn_empty, hw1f]
          have hsum_single : (∑ i ∈ Finset.range (k - j + 1),
              (if u.f ∣ i then (1 : ℂ) else 0) * (if k - j - i = 0 then (1 : ℂ) else 0)) =
              if u.f ∣ (k - j) then (1 : ℂ) else 0 := by
            rw [Finset.sum_eq_single (k - j)]
            · simp
            · intro i hi hne
              rw [Finset.mem_range] at hi
              have hnz : k - j - i ≠ 0 := by omega
              simp [hnz]
            · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
          rw [hsum_single]
          by_cases hdvd : u.f ∣ (k - j)
          · obtain ⟨r, hr⟩ := hdvd
            simp only [hr, dvd_mul_right, ↓reduceIte, pow_mul, map_pow, hχ1, one_pow]
          · simp only [hdvd, ↓reduceIte]
        · -- Case 2: `u` is inert (`W u = {w₀}` with `w₀.f = 2 * u.f` and `χ (p ^ u.f) = -1`)
          have hχ_m1 : χ ((p.val : ZMod M) ^ u.f) = -1 := by
            have hu_p : IsUnit ((p.val : ZMod M) ^ u.f) :=
              ((ZMod.isUnit_iff_coprime _ _).mpr hcop_M).pow u.f
            have hsq : χ ((p.val : ZMod M) ^ u.f) * χ ((p.val : ZMod M) ^ u.f) = 1 := by
              have := congrArg (fun ψ : DirichletCharacter ℂ M => ψ ((p.val : ZMod M) ^ u.f)) hχ_sq
              rw [sq, MulChar.mul_apply, MulChar.one_apply hu_p] at this
              exact this
            exact (mul_self_eq_one_iff.mp hsq).resolve_left hχ1
          have hndvd0 : ¬ w₀.f ∣ u.f := mt hsplit_iff.mp hχ1
          have hrel0_ne1 : (Place.fin w₀).relDeg (algebraMap K K') ≠ 1 := fun h1 =>
            hndvd0 (by rw [hrel_eq w₀ hw₀, h1, mul_one])
          have hrel0 : (Place.fin w₀).relDeg (algebraMap K K') = 2 := by omega
          have hW_eq : W u = {w₀} := by
            ext w
            simp only [Finset.mem_singleton]
            constructor
            · intro hw
              by_contra hne
              have hw_er : w ∈ (W u).erase w₀ := Finset.mem_erase.mpr ⟨hne, hw⟩
              have h1 := Finset.add_sum_erase (W u) (fun w => (Place.fin w).relDeg (algebraMap K K')) hw₀
              have h2 : 1 ≤ ∑ w ∈ (W u).erase w₀, (Place.fin w).relDeg (algebraMap K K') :=
                (Place.relDeg_pos (algebraMap K K') (Place.fin w)).trans_le
                  (Finset.single_le_sum (f := fun w => (Place.fin w).relDeg (algebraMap K K'))
                    (fun _ _ => Nat.zero_le _) hw_er)
              omega
            · rintro rfl; exact hw₀
          have hw0f : w₀.f = 2 * u.f := by rw [hrel_eq w₀ hw₀, hrel0]; ring
          rw [hW_eq]
          change (countOn (insert w₀ ∅) k : ℂ) = _
          rw [countOn_insert ∅ w₀ (by simp) k]
          simp_rw [countOn_empty, hw0f]
          have hlhs : (∑ j ∈ Finset.range (k + 1),
              (if 2 * u.f ∣ j then (1 : ℂ) else 0) * (if k - j = 0 then (1 : ℂ) else 0)) =
              if 2 * u.f ∣ k then (1 : ℂ) else 0 := by
            rw [Finset.sum_eq_single k]
            · simp
            · intro j hj hne; rw [Finset.mem_range] at hj
              have hnz : k - j ≠ 0 := by omega
              simp [hnz]
            · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
          rw [hlhs]
          by_cases huf_k : u.f ∣ k
          · obtain ⟨q, rfl⟩ := huf_k
            have hsum_alt : (∑ j ∈ Finset.range (u.f * q + 1),
                (if u.f ∣ j then (1 : ℂ) else 0) * (if u.f ∣ (u.f * q - j) then χ (p.val ^ (u.f * q - j)) else 0)) =
                ∑ r ∈ Finset.range (q + 1), (-1 : ℂ) ^ r := by
              have hsupp : (∑ j ∈ Finset.range (u.f * q + 1),
                  (if u.f ∣ j then (1 : ℂ) else 0) * (if u.f ∣ (u.f * q - j) then χ (p.val ^ (u.f * q - j)) else 0)) =
                  ∑ j ∈ (Finset.range (u.f * q + 1)).filter (fun j => u.f ∣ j),
                    χ (p.val ^ (u.f * q - j)) := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun j hj => ?_
                by_cases h1 : u.f ∣ j
                · have h2 : u.f ∣ (u.f * q - j) := Nat.dvd_sub (dvd_mul_right u.f q) h1
                  simp only [h1, h2, ↓reduceIte, one_mul]
                · simp only [h1, ↓reduceIte, zero_mul]
              rw [hsupp]
              symm
              refine Finset.sum_bij (fun r _ => u.f * (q - r)) ?_ ?_ ?_ ?_
              · intro r hr
                rw [Finset.mem_range] at hr
                rw [Finset.mem_filter, Finset.mem_range]
                exact ⟨Nat.lt_succ_of_le (Nat.mul_le_mul_left u.f (by omega)), dvd_mul_right _ _⟩
              · intro r₁ hr₁ r₂ hr₂ heq
                rw [Finset.mem_range] at hr₁ hr₂
                have := mul_left_cancel₀ u.f_pos.ne' heq
                omega
              · intro j hj
                rw [Finset.mem_filter, Finset.mem_range] at hj
                obtain ⟨s, rfl⟩ := hj.2
                have hs_le : s ≤ q := by nlinarith [u.f_pos]
                exact ⟨q - s, Finset.mem_range.mpr (by omega), by rw [Nat.sub_sub_self hs_le]⟩
              · intro r hr
                rw [Finset.mem_range] at hr
                have hsub : u.f * q - u.f * (q - r) = u.f * r := by
                  rw [← Nat.mul_sub, Nat.sub_sub_self (Nat.le_of_lt_succ hr)]
                rw [hsub, pow_mul, map_pow, hχ_m1]
            rw [hsum_alt]
            have halt_eval : ∀ n : ℕ, (∑ r ∈ Finset.range (n + 1), (-1 : ℂ) ^ r) =
                if Even n then 1 else 0 := by
              intro n
              induction n with
              | zero => simp
              | succ n ih =>
                rw [Finset.sum_range_succ, ih]
                by_cases he : Even n
                · have ho : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
                  simp only [he, ho, ↓reduceIte, pow_succ, he.neg_one_pow]; ring
                · have he' : Even (n + 1) := by rwa [Nat.even_add_one]
                  simp only [he, he', ↓reduceIte, zero_add, he'.neg_one_pow]
            rw [halt_eval]
            have h2dvd : 2 * u.f ∣ u.f * q ↔ Even q := by
              rw [even_iff_two_dvd, mul_comm 2 u.f]
              exact mul_dvd_mul_iff_left u.f_pos.ne'
            exact if_congr h2dvd rfl rfl
          · have hnot2 : ¬ 2 * u.f ∣ k := fun h => huf_k ((dvd_mul_left u.f 2).trans h)
            rw [ite_eq_right hnot2]
            symm
            refine Finset.sum_eq_zero fun j hj => ?_
            by_cases h1 : u.f ∣ j
            · have h2 : ¬ u.f ∣ (k - j) := fun h2 => huf_k (by
                have hle : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
                rw [← Nat.add_sub_of_le hle]; exact dvd_add h1 h2)
              rw [ite_eq_right h2, mul_zero]
            · rw [ite_eq_right h1, zero_mul]
    -- Induct over `S ⊆ pPlaces K p.val` to assemble the global prime-power convolution
    have hsubset_conv : ∀ S : Finset (FinPlace K), S ⊆ pPlaces K p.val → ∀ k : ℕ,
        (countOn (S.biUnion W) k : ℂ) =
          ∑ j ∈ Finset.range (k + 1),
            (countOn S j : ℂ) * (χ ((p.val : ZMod M) ^ (k - j)) * (countOn S (k - j) : ℂ)) := by
      intro S hS
      induction S using Finset.induction_on with
      | empty =>
        intro k
        rw [Finset.biUnion_empty]
        simp_rw [countOn_empty]
        rw [Finset.sum_eq_single 0]
        · by_cases hk : k = 0 <;> simp [hk]
        · intro j _ hj0; simp [hj0]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos k))).elim
      | @insert u U hu ih =>
        intro k
        have hUsub : U ⊆ pPlaces K p.val := Finset.Subset.trans (Finset.subset_insert u U) hS
        have hdisj : Disjoint (W u) (U.biUnion W) := by
          rw [Finset.disjoint_left]
          intro w hw₁ hw₂
          rw [Finset.mem_biUnion] at hw₂
          obtain ⟨u', hu', hw'⟩ := hw₂
          have heq : u = u' := (Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw').2
          exact hu (heq ▸ hu')
        rw [Finset.biUnion_insert, countOn_union (W u) (U.biUnion W) hdisj k]
        simp_rw [hlocal u (hS (Finset.mem_insert_self u U)), ih hUsub, countOn_insert U u hu]
        -- Both sides equal the 4-fold convolution of `(1_{u.f ∣ ·}, χ(p^·) 1_{u.f ∣ ·}, countOn U, χ(p^·) countOn U)`!
        let f₁ : ℕ → ℂ := fun a => if u.f ∣ a then 1 else 0
        let f₂ : ℕ → ℂ := fun a => if u.f ∣ a then χ ((p.val : ZMod M) ^ a) else 0
        let g₁ : ℕ → ℂ := fun a => (countOn U a : ℂ)
        let g₂ : ℕ → ℂ := fun a => χ ((p.val : ZMod M) ^ a) * (countOn U a : ℂ)
        have hmul_chi : ∀ a b : ℕ,
            χ ((p.val : ZMod M) ^ (a + b)) = χ ((p.val : ZMod M) ^ a) * χ ((p.val : ZMod M) ^ b) :=
          fun a b => by rw [pow_add, map_mul]
        have hrhs_eq : (∑ j ∈ Finset.range (k + 1),
            (∑ i ∈ Finset.range (j + 1), f₁ i * g₁ (j - i)) *
            (χ ((p.val : ZMod M) ^ (k - j)) * ∑ r ∈ Finset.range (k - j + 1), f₁ r * g₁ (k - j - r))) =
            ∑ j ∈ Finset.range (k + 1),
              (∑ i ∈ Finset.range (j + 1), f₁ i * g₁ (j - i)) *
              (∑ r ∈ Finset.range (k - j + 1), f₂ r * g₂ (k - j - r)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hadd : r + (k - j - r) = k - j := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
          have hχsplit : χ ((p.val : ZMod M) ^ (k - j)) =
              χ ((p.val : ZMod M) ^ r) * χ ((p.val : ZMod M) ^ (k - j - r)) := by
            rw [← hmul_chi, hadd]
          dsimp [f₁, f₂, g₁, g₂]
          rw [hχsplit]
          split_ifs <;> ring
        change (∑ j ∈ Finset.range (k + 1),
            (∑ i ∈ Finset.range (j + 1), f₁ i * f₂ (j - i)) *
            (∑ r ∈ Finset.range (k - j + 1), g₁ r * g₂ (k - j - r))) = _
        rw [hrhs_eq]
        -- Both sides are `(f₁ * f₂) * (g₁ * g₂)` vs `(f₁ * g₁) * (f₂ * g₂)` in range convolution!
        have hstep1 : ∀ a b c d : ℕ → ℂ, ∀ n : ℕ,
            (∑ j ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (j + 1), a i * b (j - i)) *
              (∑ r ∈ Finset.range (n - j + 1), c r * d (n - j - r))) =
            ∑ i ∈ Finset.range (n + 1), a i *
              ∑ r ∈ Finset.range (n - i + 1), c r *
                ∑ s ∈ Finset.range (n - i - r + 1), b s * d (n - i - r - s) := by
          intro a b c d n
          rw [range_conv_assoc a b (fun t => ∑ r ∈ Finset.range (t + 1), c r * d (t - r)) n]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          rw [range_conv_comm b (fun t => ∑ r ∈ Finset.range (t + 1), c r * d (t - r)) (n - i)]
          rw [range_conv_assoc c d b (n - i)]
          refine Finset.sum_congr rfl fun r _ => ?_
          congr 1
          exact range_conv_comm d b (n - i - r)
        rw [hstep1 f₁ f₂ g₁ g₂ k, hstep1 f₁ g₁ f₂ g₂ k]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        let m' := k - i
        have hswap : (∑ r ∈ Finset.range (m' + 1), g₁ r *
              ∑ s ∈ Finset.range (m' - r + 1), f₂ s * g₂ (m' - r - s)) =
            ∑ s ∈ Finset.range (m' + 1), f₂ s *
              ∑ r ∈ Finset.range (m' - s + 1), g₁ r * g₂ (m' - s - r) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
          · intro x hx; rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx ⊢; dsimp only; omega
          · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
            exact Sigma.ext (by simpa using congrArg Sigma.snd heq) (by simpa using congrArg Sigma.fst heq)
          · intro y hy; rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hy
            exact ⟨⟨y.2, y.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
              Finset.mem_range.mpr (by dsimp only; omega)⟩, rfl⟩
          · intro x hx; rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx
            have hsub : m' - x.1 - x.2 = m' - x.2 - x.1 := by omega
            rw [hsub]; ring
        exact hswap
    have hbiUnion_eq : (pPlaces K p.val).biUnion W = pPlaces K' p.val := by
      ext w
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨_, _, hw⟩; exact (Finset.mem_filter.mp hw).1
      · intro hw
        exact ⟨w.comap (algebraMap K K'),
          mem_pPlaces.mpr (by rw [FinPlace.resPrime_comap]; exact mem_pPlaces.mp hw),
          Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
    rw [idealCount_prime_pow_eq_countOn K' p m, ← hbiUnion_eq,
      hsubset_conv (pPlaces K p.val) (Finset.Subset.refl _) m]
    symm
    have : Fact p.val.Prime := ⟨p.property⟩
    refine Finset.sum_bij (fun ab _ => padicValNat p.val ab.1) ?_ ?_ ?_ ?_
    · intro ab hab
      rw [Nat.mem_divisorsAntidiagonal] at hab
      have hdvd : ab.1 ∣ p.val ^ m := ⟨ab.2, hab.1.symm⟩
      have hle : padicValNat p.val ab.1 ≤ m := by
        obtain ⟨k, hk, hakeq⟩ := (Nat.dvd_prime_pow p.property).mp hdvd
        rw [hakeq, padicValNat.prime_pow]; exact hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    · intro ab₁ hab₁ ab₂ hab₂ heq
      rw [Nat.mem_divisorsAntidiagonal] at hab₁ hab₂
      obtain ⟨k₁, hk₁, ha₁⟩ := (Nat.dvd_prime_pow p.property).mp ⟨ab₁.2, hab₁.1.symm⟩
      obtain ⟨k₂, hk₂, ha₂⟩ := (Nat.dvd_prime_pow p.property).mp ⟨ab₂.2, hab₂.1.symm⟩
      rw [ha₁, ha₂, padicValNat.prime_pow, padicValNat.prime_pow] at heq
      have h1 : ab₁.1 = ab₂.1 := by rw [ha₁, ha₂, heq]
      have hpos : 0 < ab₁.1 := by rw [ha₁]; exact pow_pos p.property.pos _
      have h2 : ab₁.2 = ab₂.2 := mul_left_cancel₀ hpos.ne' (hab₁.1.trans (h1 ▸ hab₂.1.symm))
      exact Prod.ext h1 h2
    · intro j hj
      have hj_le : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      refine ⟨(p.val ^ j, p.val ^ (m - j)), Nat.mem_divisorsAntidiagonal.mpr
        ⟨by rw [← pow_add, Nat.add_sub_of_le hj_le], (pow_pos p.property.pos m).ne'⟩, ?_⟩
      exact padicValNat.prime_pow j
    · intro ab hab
      rw [Nat.mem_divisorsAntidiagonal] at hab
      obtain ⟨k, hk, ha⟩ := (Nat.dvd_prime_pow p.property).mp ⟨ab.2, hab.1.symm⟩
      have hb : ab.2 = p.val ^ (m - k) := by
        have hmul : p.val ^ k * ab.2 = p.val ^ k * p.val ^ (m - k) := by
          calc p.val ^ k * ab.2 = ab.1 * ab.2 := by rw [ha]
            _ = p.val ^ m := hab.1
            _ = p.val ^ (k + (m - k)) := by rw [Nat.add_sub_of_le hk]
            _ = p.val ^ k * p.val ^ (m - k) := pow_add _ _ _
        exact mul_left_cancel₀ (pow_pos p.property.pos k).ne' hmul
      rw [ha, hb, padicValNat.prime_pow, idealCount_prime_pow_eq_countOn K p k,
        idealCount_prime_pow_eq_countOn K p (m - k), Nat.cast_pow]
  -- Combine `hprime_pow` with multiplicativity (`idealCount_mul_of_coprime` & `conv_mul_of_coprime`)
  intro n hn hcop
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp [idealCount_one]
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hn1
    have : Fact p.Prime := ⟨hp⟩
    let k := padicValNat p n
    have hk_pos : 0 < k := by
      have := one_le_padicValNat_of_dvd hn.ne' hdvd; omega
    have hpk_dvd : p ^ k ∣ n := pow_padicValNat_dvd
    let m := n / p ^ k
    have hnm : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hnm; omega
    have hcop_pm : Nat.Coprime (p ^ k) m := by
      refine Nat.Coprime.pow_left k ((hp.coprime_iff_not_dvd).mpr fun hpm => ?_)
      have hsucc : p ^ (k + 1) ∣ n := by
        obtain ⟨c, hc⟩ := hpm
        exact ⟨c, by rw [← hnm, hc, pow_succ]; ring⟩
      have hle : k + 1 ≤ k := (padicValNat_dvd_iff_le hn.ne').mp hsucc
      omega
    have hcop_p : Nat.Coprime p (M * (NumberField.discr E).natAbs) :=
      hcop.coprime_dvd_left hdvd
    have hcop_m : Nat.Coprime m (M * (NumberField.discr E).natAbs) :=
      hcop.coprime_dvd_left ⟨p ^ k, by linarith⟩
    have hpp := hprime_pow ⟨p, hp⟩ k hcop_p
    by_cases hm1 : m = 1
    · rw [← hnm, hm1, mul_one]; exact hpp
    have hm_lt : m < n := by
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
      nlinarith
    have ihm := ih m hm_lt hm_pos hcop_m
    rw [← hnm, idealCount_mul_of_coprime K' (pow_pos hp.pos k) hm_pos hcop_pm, Nat.cast_mul,
      hpp, ihm, ← conv_mul_of_coprime
        (f := fun r => (idealCount K r : ℂ))
        (g := fun r => χ r * (idealCount K r : ℂ))
        (fun hx hy hc => by rw [idealCount_mul_of_coprime K hx hy hc, Nat.cast_mul])
        (fun hx hy hc => by rw [idealCount_mul_of_coprime K hx hy hc, Nat.cast_mul, Nat.cast_mul, map_mul]; ring)
        (pow_pos hp.pos k) hm_pos hcop_pm]

end GaloisFrob

end FrobeniusDict

section PartialSummation

open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal

private lemma frobWeight_nonneg (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    (φ : Gal(E/ℚ)) (p : Nat.Primes) : 0 ≤ frobWeight E φ p := by
  unfold frobWeight
  exact Finset.sum_nonneg fun v _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma frobWeight_le_one (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    (φ : Gal(E/ℚ)) (p : Nat.Primes) : frobWeight E φ p ≤ 1 := by
  unfold frobWeight
  calc ∑ v ∈ (pPlaces E p.val).filter (fun v => v.abv (NumberField.discr E) = 1 ∧ frob v = φ),
          v.place.weight
      ≤ ∑ v ∈ pPlaces E p.val, v.place.weight :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun v _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = 1 := sum_weight_pPlaces E p

private lemma isSplitUnramified_of_frobWeight_one_pos
    (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    {p : Nat.Primes} (hpos : 0 < frobWeight E 1 p) : IsSplitUnramified E p := by
  unfold frobWeight at hpos
  obtain ⟨v₀, hv₀, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  rw [Finset.mem_filter] at hv₀
  have hp_unram : ¬ (p.val : ℤ) ∣ NumberField.discr E := by
    have := (abv_discr_eq_one_iff E v₀).mp hv₀.2.1
    rwa [mem_pPlaces.mp hv₀.1] at this
  intro v hv
  refine ⟨(abv_discr_eq_one_iff E v).mpr (by rwa [mem_pPlaces.mp hv]), ?_⟩
  obtain ⟨g, rfl⟩ := exists_smul_pPlaces E hv₀.1 hv
  have hv₀_unram : ¬ (v₀.resPrime.val : ℤ) ∣ NumberField.discr E := by
    rwa [mem_pPlaces.mp hv₀.1]
  rw [frob_smul E hv₀_unram g, hv₀.2.2]
  group

private lemma frobWeight_one_eq_ite (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    (p : Nat.Primes) :
    frobWeight E 1 p = if IsSplitUnramified E p then 1 else 0 := by
  by_cases h : IsSplitUnramified E p
  · simp only [h, ↓reduceIte]
    unfold frobWeight
    have hfilt : (pPlaces E p.val).filter (fun v => v.abv (NumberField.discr E) = 1 ∧ frob v = 1) =
        pPlaces E p.val := Finset.filter_true_of_mem fun v hv => h v hv
    rw [hfilt, sum_weight_pPlaces E p]
  · simp only [h, ↓reduceIte]
    have hle : frobWeight E 1 p ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact h (isSplitUnramified_of_frobWeight_one_pos E hpos)
    exact le_antisymm hle (frobWeight_nonneg E 1 p)

/-- Assemble `ChebotarevResult E` from the asymptotic prime-class Chebyshev estimate
`θ_φ(x) = e^x / [E : ℚ] + O(e^{x - c₀ √x})` via partial summation (mirroring
`OAI/NumberTheory/Beal/PrimeEstimate/Main.lean`) and compactness on `[2, X₀]`. -/
private def chebotarevResult_of_theta_asymp
    (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    (c₀ : ℝ) (hc₀ : 0 < c₀)
    (htheta : ∀ φ : Gal(E/ℚ), ∀ᶠ x : ℝ in atTop,
      |∑ p ∈ PrimeEstimate.primes x, Real.log p.val * frobWeight E φ p -
        Real.exp x / (Module.finrank ℚ E : ℝ)| ≤ Real.exp (x - c₀ * Real.sqrt x)) :
    ChebotarevResult E := by
  let c : ℝ := c₀ / 2
  have hc_pos : 0 < c := by positivity
  let dE : ℝ := (Module.finrank ℚ E : ℝ)
  have hdE_pos : 0 < dE := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := E))
  have hlog_pos : ∀ p : Nat.Primes, 0 < Real.log p.val := fun p =>
    Real.log_pos (by exact_mod_cast p.property.one_lt)
  have hpp_pos : ∀ p : Nat.Primes, (0 : ℝ) < p.val := fun p => by exact_mod_cast p.property.pos
  -- Uniform `theta` on `2 ≤ X`
  have htheta_unif : ∀ φ : Gal(E/ℚ), ∃ C > 0, ∀ X : ℝ, 2 ≤ X →
      |∑ p ∈ PrimeEstimate.primes (Real.log X), Real.log p.val * frobWeight E φ p -
        X / dE| ≤ C * X * Real.exp (-c * Real.sqrt (Real.log X)) := by
    intro φ
    obtain ⟨a, ha⟩ := eventually_atTop.mp (htheta φ)
    let x₀ : ℝ := max a (Real.log 2)
    have hx₀_ge_a : a ≤ x₀ := le_max_left _ _
    have hx₀_pos : 0 < x₀ := (Real.log_pos (by norm_num)).trans_le (le_max_right _ _)
    let th_x₀ : ℝ := ∑ p ∈ PrimeEstimate.primes x₀, Real.log p.val * frobWeight E φ p
    have hth_x₀_nn : 0 ≤ th_x₀ := Finset.sum_nonneg fun p _ =>
      mul_nonneg (hlog_pos p).le (frobWeight_nonneg E φ p)
    let C : ℝ := max 1 ((th_x₀ + Real.exp x₀ / dE) / (2 * Real.exp (-c * Real.sqrt x₀)))
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨C, hC_pos, fun X hX => ?_⟩
    have hX_pos : 0 < X := by linarith
    let x := Real.log X
    have hx_nn : 0 ≤ x := Real.log_nonneg (by linarith)
    have hexp_x : Real.exp x = X := Real.exp_log hX_pos
    by_cases hx_ge : x₀ ≤ x
    · have h1 := ha x (hx₀_ge_a.trans hx_ge)
      rw [hexp_x] at h1
      calc |∑ p ∈ PrimeEstimate.primes x, Real.log p.val * frobWeight E φ p - X / dE|
          ≤ Real.exp (x - c₀ * Real.sqrt x) := h1
        _ = X * Real.exp (-c₀ * Real.sqrt x) := by
            rw [sub_eq_add_neg, Real.exp_add, hexp_x, neg_mul]
        _ ≤ X * Real.exp (-c * Real.sqrt x) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hX_pos.le
            have : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
            dsimp [c]
            nlinarith
        _ ≤ C * X * Real.exp (-c * Real.sqrt x) := by
            rw [mul_assoc]
            exact le_mul_of_one_le_left (mul_nonneg hX_pos.le (Real.exp_pos _).le) (le_max_left _ _)
    · push Not at hx_ge
      have hsub : PrimeEstimate.primes x ⊆ PrimeEstimate.primes x₀ := fun p hp =>
        PrimeEstimate.mem_primes.mpr ((PrimeEstimate.mem_primes.mp hp).trans hx_ge.le)
      have hth_le : ∑ p ∈ PrimeEstimate.primes x, Real.log p.val * frobWeight E φ p ≤ th_x₀ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
          mul_nonneg (hlog_pos p).le (frobWeight_nonneg E φ p)
      have hth_nn : 0 ≤ ∑ p ∈ PrimeEstimate.primes x, Real.log p.val * frobWeight E φ p :=
        Finset.sum_nonneg fun p _ => mul_nonneg (hlog_pos p).le (frobWeight_nonneg E φ p)
      have hX_le : X ≤ Real.exp x₀ := by rw [← hexp_x]; exact Real.exp_le_exp.mpr hx_ge.le
      have habs_le : |∑ p ∈ PrimeEstimate.primes x, Real.log p.val * frobWeight E φ p - X / dE| ≤
          th_x₀ + Real.exp x₀ / dE := by
        rw [abs_le]
        have : 0 ≤ X / dE := div_nonneg hX_pos.le hdE_pos.le
        have : X / dE ≤ Real.exp x₀ / dE := div_le_div_of_nonneg_right hX_le hdE_pos.le
        constructor <;> linarith
      have hexp_lb : 2 * Real.exp (-c * Real.sqrt x₀) ≤ X * Real.exp (-c * Real.sqrt x) := by
        have hsqrt : Real.sqrt x ≤ Real.sqrt x₀ := Real.sqrt_le_sqrt hx_ge.le
        have he : Real.exp (-c * Real.sqrt x₀) ≤ Real.exp (-c * Real.sqrt x) :=
          Real.exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul hX he (Real.exp_pos _).le hX_pos.le
      have hC_ge : (th_x₀ + Real.exp x₀ / dE) / (2 * Real.exp (-c * Real.sqrt x₀)) ≤ C :=
        le_max_right _ _
      have hden_pos : 0 < 2 * Real.exp (-c * Real.sqrt x₀) := by positivity
      calc |∑ p ∈ PrimeEstimate.primes x, Real.log p.val * frobWeight E φ p - X / dE|
          ≤ th_x₀ + Real.exp x₀ / dE := habs_le
        _ = ((th_x₀ + Real.exp x₀ / dE) / (2 * Real.exp (-c * Real.sqrt x₀))) *
              (2 * Real.exp (-c * Real.sqrt x₀)) := by
            rw [div_mul_cancel₀ _ hden_pos.ne']
        _ ≤ C * (X * Real.exp (-c * Real.sqrt x)) :=
            mul_le_mul hC_ge hexp_lb hden_pos.le hC_pos.le
        _ = C * X * Real.exp (-c * Real.sqrt x) := by ring
  -- Uniform endpoint-flexible `mertens` on `2 ≤ A ≤ B`
  have hmertens_unif : ∀ φ : Gal(E/ℚ), ∃ C > 0, ∀ A B : ℝ, 2 ≤ A → A ≤ B →
      ∀ s : Finset Nat.Primes,
        (∀ p : Nat.Primes, A < (p.val : ℝ) → (p.val : ℝ) < B → p ∈ s) →
        (∀ p ∈ s, A ≤ (p.val : ℝ) ∧ (p.val : ℝ) ≤ B) →
        |∑ p ∈ s, (Real.log p.val / p.val) * frobWeight E φ p -
          Real.log (B / A) / dE| ≤ C * Real.exp (-c * Real.sqrt (Real.log A)) := by
    intro φ
    let th : ℝ → ℝ := fun t => ∑ p ∈ PrimeEstimate.primes t, Real.log p.val * frobWeight E φ p
    let wt : Nat.Primes → ℝ := fun p => (Real.log p.val / p.val) * frobWeight E φ p
    have hwt_nn : ∀ p : Nat.Primes, 0 ≤ wt p := fun p =>
      mul_nonneg (div_nonneg (hlog_pos p).le (hpp_pos p).le) (frobWeight_nonneg E φ p)
    have hwt_mono : ∀ {s t : Finset Nat.Primes}, s ⊆ t → ∑ p ∈ s, wt p ≤ ∑ p ∈ t, wt p :=
      fun hst => Finset.sum_le_sum_of_subset_of_nonneg hst fun p _ _ => hwt_nn p
    have hth_mono : Monotone th := fun x y hxy =>
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => PrimeEstimate.mem_primes.mpr ((PrimeEstimate.mem_primes.mp hp).trans hxy))
        fun p _ _ => mul_nonneg (hlog_pos p).le (frobWeight_nonneg E φ p)
    let e : ℝ → ℝ := fun t => th t * Real.exp (-t) - 1 / dE
    have he_ii : ∀ a b : ℝ, IntervalIntegrable e volume a b := fun a b =>
      ((hth_mono.intervalIntegrable.mul_continuousOn
        (continuous_id'.neg.rexp.continuousOn)).sub intervalIntegrable_const)
    let step : Nat.Primes → ℝ → ℝ := fun p =>
      (Ici (Real.log p.val)).indicator (fun t => (Real.log p.val * frobWeight E φ p) * Real.exp (-t))
    have hstep_int : ∀ {p : Nat.Primes} {x : ℝ}, p ∈ PrimeEstimate.primes x →
        ∫ t in Ioc 0 x, step p t = wt p - (Real.log p.val * frobWeight E φ p) * Real.exp (-x) := by
      intro p x hp
      have hx : Real.log p.val ≤ x := PrimeEstimate.mem_primes.mp hp
      have hset : Ioc 0 x ∩ Ici (Real.log p.val) = Icc (Real.log p.val) x := by
        ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(hlog_pos p).trans_le h.1, h.2⟩, h.1⟩⟩
      rw [setIntegral_indicator measurableSet_Ici, hset, integral_const_mul,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -Real.exp (-t))
          (f' := fun t => Real.exp (-t))
          (fun t _ => by convert (hasDerivAt_id' t).neg.exp.neg using 1; simp)
          (continuous_id'.neg.rexp.intervalIntegrable _ _)]
      rw [Real.exp_neg (Real.log p.val), Real.exp_log (hpp_pos p)]
      dsimp [wt]; ring
    have hstep_sum : ∀ {x t : ℝ}, t ≤ x →
        th t * Real.exp (-t) = ∑ p ∈ PrimeEstimate.primes x, step p t := by
      intro x t ht
      have hfilt : PrimeEstimate.primes t =
          (PrimeEstimate.primes x).filter (fun p => Real.log p.val ≤ t) := by
        ext p
        rw [Finset.mem_filter, PrimeEstimate.mem_primes, PrimeEstimate.mem_primes]
        exact ⟨fun h => ⟨h.trans ht, h⟩, And.right⟩
      dsimp [th]
      rw [hfilt, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp [step]
      split_ifs with hle
      · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hle)]
      · rw [Set.indicator_of_notMem (mt Set.mem_Ici.mp hle)]
    have hcum : ∀ {x : ℝ}, 0 ≤ x →
        ∑ p ∈ PrimeEstimate.primes x, wt p = x / dE + 1 / dE + e x + ∫ t in 0..x, e t := by
      intro x hx
      have he1 : (∫ t in 0..x, e t) + x / dE = (∑ p ∈ PrimeEstimate.primes x, wt p) - th x * Real.exp (-x) := by
        calc (∫ t in 0..x, e t) + x / dE
            = ∫ t in 0..x, (e t + 1 / dE) := by
              rw [intervalIntegral.integral_add (he_ii 0 x) intervalIntegrable_const]
              simp [div_eq_mul_inv]
          _ = ∫ t in Ioc 0 x, ∑ p ∈ PrimeEstimate.primes x, step p t := by
              rw [intervalIntegral.integral_of_le hx]
              refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
              dsimp [e]; rw [sub_add_cancel, hstep_sum ht.2]
          _ = ∑ p ∈ PrimeEstimate.primes x, wt p - th x * Real.exp (-x) := by
              rw [integral_finsetSum, Finset.sum_mul, ← Finset.sum_sub_distrib]
              · exact Finset.sum_congr rfl fun _ hp => hstep_int hp
              · exact fun p _ =>
                  ((continuous_const.mul continuous_id'.neg.rexp).intervalIntegrable 0 x).1.integrable.indicator
                    measurableSet_Ici
      have hthx : th x * Real.exp (-x) = e x + 1 / dE := by dsimp [e]; ring
      linarith
    let δ : ℝ → ℝ := fun t => Real.exp (-c * Real.sqrt t)
    let major : ℝ → ℝ := fun t => δ t * (c / (4 * Real.sqrt t))
    have hδ_cont : Continuous δ := by dsimp [δ]; fun_prop
    have hmajor_ev : ∀ᶠ t : ℝ in atTop, 0 < t ∧ |e t| ≤ major t ∧ |e t| ≤ δ t / 2 := by
      have hexp_ratio : Tendsto (fun t : ℝ => Real.exp (c * Real.sqrt t) / (c * Real.sqrt t) ^ 1) atTop atTop :=
        (Real.tendsto_exp_div_pow_atTop 1).comp (Real.tendsto_sqrt_atTop.const_mul_atTop hc_pos)
      filter_upwards [htheta φ, Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop c),
        eventually_gt_atTop (0 : ℝ),
        hexp_ratio.eventually (eventually_ge_atTop (4 / c ^ 2))]
        with t he ht ht₀ hb
      rw [pow_one] at hb
      have he' : |e t| ≤ major t := by
        calc |e t|
            = |th t - Real.exp t / dE| * Real.exp (-t) := by
              rw [← abs_of_pos (Real.exp_pos (-t)), ← abs_mul]
              congr 1; dsimp [e]
              rw [sub_mul, div_mul_eq_mul_div, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ Real.exp (t - c₀ * Real.sqrt t) * Real.exp (-t) :=
              mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
          _ = δ t * (1 / Real.exp (c * Real.sqrt t)) := by
              dsimp [δ, c]
              rw [mul_one_div, ← Real.exp_sub, ← Real.exp_add]
              congr 1; ring
          _ ≤ major t := by
              dsimp [major]
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              have hcs_pos : 0 < c * Real.sqrt t := mul_pos hc_pos (Real.sqrt_pos.mpr ht₀)
              have hb1 : (4 / c ^ 2) * (c * Real.sqrt t) ≤ Real.exp (c * Real.sqrt t) :=
                (le_div_iff₀ hcs_pos).mp hb
              have hb2 : 4 * Real.sqrt t / c ≤ Real.exp (c * Real.sqrt t) := by
                have heq : (4 / c ^ 2) * (c * Real.sqrt t) = 4 * Real.sqrt t / c := by field_simp
                rwa [heq] at hb1
              rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
              have := (div_le_iff₀ hc_pos).mp hb2
              linarith
      refine ⟨ht₀, he', he'.trans ?_⟩
      dsimp [major]
      rw [div_eq_mul_one_div (δ t)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hmajor_ii : ∀ {x y : ℝ}, 0 < x → x ≤ y → IntervalIntegrable major volume x y := by
      intro x y hx hy
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hy]
      refine hδ_cont.continuousOn.mul (continuousOn_const.div
        (continuousOn_const.mul continuousOn_id.sqrt) fun t ht => ?_)
      have := hx.trans_le ht.1
      positivity
    have hmajor_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt (fun s => -(δ s / 2)) (major t) t := by
      intro t ht
      have hd := ((((Real.hasDerivAt_sqrt ht.ne').const_mul (-c)).exp).div_const 2).neg
      convert hd using 1
      dsimp [major, δ]
      ring
    obtain ⟨a, ha⟩ := eventually_atTop.mp hmajor_ev
    have hmert_ivl : ∀ x y : ℝ, a ≤ x → x ≤ y →
        |(∑ p ∈ PrimeEstimate.primes y \ PrimeEstimate.primes x, wt p) - (y - x) / dE| ≤ δ x := by
      intro x y hx hy
      obtain ⟨hx₀, _, hx'⟩ := ha x hx
      have hy' := (ha y (hx.trans hy)).2.2
      have hi := intervalIntegral.norm_integral_le_of_norm_le hy (f := e)
        (Eventually.of_forall fun t ht => (ha t (hx.trans ht.1.le)).2.1)
        (hmajor_ii hx₀ hy)
      rw [Real.norm_eq_abs, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => -(δ t / 2))
        (fun t ht => hmajor_deriv (hx₀.trans_le ((uIcc_of_le hy ▸ ht).1)))
        (hmajor_ii hx₀ hy)] at hi
      have hs : PrimeEstimate.primes x ⊆ PrimeEstimate.primes y := fun _ hp =>
        PrimeEstimate.mem_primes.mpr ((PrimeEstimate.mem_primes.mp hp).trans hy)
      rw [Finset.sum_sdiff_eq_sub hs, hcum hx₀.le, hcum (hx₀.le.trans hy), abs_le]
      have hadj := intervalIntegral.integral_add_adjacent_intervals (he_ii 0 x) (he_ii x y)
      rw [abs_le] at hx' hy' hi
      have hsub : (y - x) / dE = y / dE - x / dE := sub_div y x dE
      constructor <;> linarith
    have hmert_asymp : ∀ x y : ℝ, a < x → x ≤ y → ∀ s : Finset Nat.Primes,
        (∀ p : Nat.Primes, x < Real.log p.val → Real.log p.val < y → p ∈ s) →
        (∀ p ∈ s, x ≤ Real.log p.val ∧ Real.log p.val ≤ y) →
        |(∑ p ∈ s, wt p) - (y - x) / dE| ≤ δ x := by
      intro x y hx hy s h₁ h₂
      let W := ∑ p ∈ s, wt p
      refine abs_le.mpr ⟨?_, ?_⟩
      · rcases hy.eq_or_lt with rfl | hy
        · rw [sub_self, zero_div, sub_zero]
          exact (neg_nonpos.mpr (Real.exp_pos _).le).trans (Finset.sum_nonneg fun p _ => hwt_nn p)
        have hcont : Continuous (fun t => W - (t - x) / dE) := by fun_prop
        apply ge_of_tendsto (hcont.continuousWithinAt (s := Iio y) (x := y))
        filter_upwards [Ioo_mem_nhdsLT hy] with t ht
        refine (abs_le.mp (hmert_ivl x t hx.le ht.1.le)).1.trans (sub_le_sub (hwt_mono ?_) le_rfl)
        intro p hp
        rw [Finset.mem_sdiff, PrimeEstimate.mem_primes, PrimeEstimate.mem_primes, not_le] at hp
        exact h₁ p hp.2 (hp.1.trans_lt ht.2)
      · have hcont : Continuous (fun t => W - (y - t) / dE) := by fun_prop
        apply le_of_tendsto_of_tendsto (hcont.continuousWithinAt (s := Iio x) (x := x))
          hδ_cont.continuousWithinAt
        filter_upwards [Ioo_mem_nhdsLT hx] with t ht
        have hs : s ⊆ PrimeEstimate.primes y \ PrimeEstimate.primes t := by
          intro p hp
          rw [Finset.mem_sdiff, PrimeEstimate.mem_primes, PrimeEstimate.mem_primes, not_le]
          exact ⟨(h₂ p hp).2, ht.2.trans_le (h₂ p hp).1⟩
        exact (sub_le_sub (hwt_mono hs) le_rfl).trans
          (abs_le.mp (hmert_ivl t y ht.1.le (ht.2.le.trans hy))).2
    -- Promote from `a < x` to all `2 ≤ A ≤ B` via 3-case split at `x₀ = max (a + 1) (log 2)`
    let x₀ : ℝ := max (a + 1) (Real.log 2)
    have ha_lt_x₀ : a < x₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hx₀_pos : 0 < x₀ := (Real.log_pos (by norm_num)).trans_le (le_max_right _ _)
    let K₁ : ℝ := ∑ p ∈ PrimeEstimate.primes x₀, wt p
    let K₂ : ℝ := x₀ / dE
    have hK₁_nn : 0 ≤ K₁ := Finset.sum_nonneg fun p _ => hwt_nn p
    have hK₂_nn : 0 ≤ K₂ := div_nonneg hx₀_pos.le hdE_pos.le
    let C : ℝ := max 1 ((K₁ + K₂ + 1) * Real.exp (c * Real.sqrt x₀))
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨C, hC_pos, fun A B hA hAB s h₁ h₂ => ?_⟩
    have hA_pos : 0 < A := by linarith
    have hB_pos : 0 < B := by linarith
    let A' := Real.log A
    let B' := Real.log B
    have hA'_pos : 0 < A' := Real.log_pos (by linarith)
    have hA'B' : A' ≤ B' := Real.log_le_log hA_pos hAB
    have hlog_div : Real.log (B / A) = B' - A' := Real.log_div hB_pos.ne' hA_pos.ne'
    rw [hlog_div]
    have h₁' : ∀ p : Nat.Primes, A' < Real.log p.val → Real.log p.val < B' → p ∈ s := by
      intro p hAp hpB
      exact h₁ p ((Real.log_lt_log_iff hA_pos (hpp_pos p)).mp hAp)
        ((Real.log_lt_log_iff (hpp_pos p) hB_pos).mp hpB)
    have h₂' : ∀ p ∈ s, A' ≤ Real.log p.val ∧ Real.log p.val ≤ B' := fun p hp =>
      ⟨Real.log_le_log hA_pos (h₂ p hp).1, Real.log_le_log (hpp_pos p) (h₂ p hp).2⟩
    by_cases hA'_ge : x₀ ≤ A'
    · -- Case 1: `x₀ ≤ A' ≤ B'`
      calc |∑ p ∈ s, wt p - (B' - A') / dE|
          ≤ δ A' := hmert_asymp A' B' (ha_lt_x₀.trans_le hA'_ge) hA'B' s h₁' h₂'
        _ ≤ C * δ A' := le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)
    · push Not at hA'_ge
      have hδ_lb : Real.exp (-c * Real.sqrt x₀) ≤ δ A' :=
        Real.exp_le_exp.mpr (by have := Real.sqrt_le_sqrt hA'_ge.le; nlinarith)
      have hC_mul : K₁ + K₂ + 1 ≤ C * δ A' := by
        have hC_ge : (K₁ + K₂ + 1) * Real.exp (c * Real.sqrt x₀) ≤ C := le_max_right _ _
        calc K₁ + K₂ + 1
            = ((K₁ + K₂ + 1) * Real.exp (c * Real.sqrt x₀)) * Real.exp (-c * Real.sqrt x₀) := by
              rw [mul_assoc, ← Real.exp_add,
                show c * Real.sqrt x₀ + -c * Real.sqrt x₀ = 0 by ring, Real.exp_zero, mul_one]
          _ ≤ C * δ A' := mul_le_mul hC_ge hδ_lb (Real.exp_pos _).le hC_pos.le
      by_cases hB'_le : B' ≤ x₀
      · -- Case 2: `A' ≤ B' ≤ x₀`
        have hs_sub : s ⊆ PrimeEstimate.primes x₀ := fun p hp =>
          PrimeEstimate.mem_primes.mpr ((h₂' p hp).2.trans hB'_le)
        have hW_le : ∑ p ∈ s, wt p ≤ K₁ := hwt_mono hs_sub
        have hW_nn : 0 ≤ ∑ p ∈ s, wt p := Finset.sum_nonneg fun p _ => hwt_nn p
        have hM_nn : 0 ≤ (B' - A') / dE := div_nonneg (sub_nonneg.mpr hA'B') hdE_pos.le
        have hM_le : (B' - A') / dE ≤ K₂ := div_le_div_of_nonneg_right (by linarith) hdE_pos.le
        have habs : |∑ p ∈ s, wt p - (B' - A') / dE| ≤ K₁ + K₂ := by
          rw [abs_le]; constructor <;> linarith
        linarith
      · -- Case 3: `A' < x₀ < B'`
        push Not at hB'_le
        let s₁ := s.filter (fun p => Real.log p.val ≤ x₀)
        let s₂ := s.filter (fun p => x₀ < Real.log p.val)
        have hsplit : ∑ p ∈ s, wt p = ∑ p ∈ s₁, wt p + ∑ p ∈ s₂, wt p := by
          have := Finset.sum_filter_add_sum_filter_not s (fun p : Nat.Primes => Real.log p.val ≤ x₀) wt
          rw [← this]; congr 1
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext p; simp [s₂, not_le]
        have hs₁_sub : s₁ ⊆ PrimeEstimate.primes x₀ := fun p hp =>
          PrimeEstimate.mem_primes.mpr (Finset.mem_filter.mp hp).2
        have hW₁_le : ∑ p ∈ s₁, wt p ≤ K₁ := hwt_mono hs₁_sub
        have hW₁_nn : 0 ≤ ∑ p ∈ s₁, wt p := Finset.sum_nonneg fun p _ => hwt_nn p
        have hM₁_nn : 0 ≤ (x₀ - A') / dE := div_nonneg (by linarith) hdE_pos.le
        have hM₁_le : (x₀ - A') / dE ≤ K₂ := div_le_div_of_nonneg_right (by linarith) hdE_pos.le
        have h1_err : |∑ p ∈ s₁, wt p - (x₀ - A') / dE| ≤ K₁ + K₂ := by
          rw [abs_le]; constructor <;> linarith
        have h2_err : |∑ p ∈ s₂, wt p - (B' - x₀) / dE| ≤ 1 := by
          have h2 := hmert_asymp x₀ B' ha_lt_x₀ hB'_le.le s₂
            (fun p h1 h2 => Finset.mem_filter.mpr ⟨h₁' p (hA'_ge.trans h1) h2, h1⟩)
            (fun p hp => ⟨(Finset.mem_filter.mp hp).2.le, (h₂' p (Finset.mem_filter.mp hp).1).2⟩)
          exact h2.trans (Real.exp_le_one_iff.mpr (by
            have := Real.sqrt_nonneg x₀; nlinarith))
        have hdecomp : ∑ p ∈ s, wt p - (B' - A') / dE =
            (∑ p ∈ s₁, wt p - (x₀ - A') / dE) + (∑ p ∈ s₂, wt p - (B' - x₀) / dE) := by
          rw [hsplit]; ring
        rw [hdecomp]
        calc |(∑ p ∈ s₁, wt p - (x₀ - A') / dE) + (∑ p ∈ s₂, wt p - (B' - x₀) / dE)|
            ≤ |∑ p ∈ s₁, wt p - (x₀ - A') / dE| + |∑ p ∈ s₂, wt p - (B' - x₀) / dE| :=
              abs_add_le _ _
          _ ≤ (K₁ + K₂) + 1 := add_le_add h1_err h2_err
          _ ≤ C * δ A' := hC_mul
  -- Assemble the `ChebotarevResult E` structure
  refine
    { c := c
      c_pos := hc_pos
      theta := htheta_unif
      mertens := hmertens_unif
      split_prime_exists := ?_
      split_prime_inv_log_diverges := ?_ }
  · -- Short-interval existence of completely split unramified primes
    obtain ⟨C, hC_pos, hmert1⟩ := hmertens_unif 1
    let c' : ℝ := c / 2
    have hc'_pos : 0 < c' := by positivity
    refine ⟨c', hc'_pos, ?_⟩
    have hsmall : Tendsto (fun x : ℝ => Real.exp (-c' * Real.sqrt (Real.log x))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc'_pos))
          (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop))
    have hlt_min : 0 < min (1 : ℝ) (1 / (4 * dE * C)) := by positivity
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      hsmall.eventually (Iio_mem_nhds hlt_min)] with x hx hδ_lt
    let δx := Real.exp (-c' * Real.sqrt (Real.log x))
    have hδ_pos : 0 < δx := Real.exp_pos _
    have hδ_lt1 : δx < 1 := lt_of_lt_of_le hδ_lt (min_le_left _ _)
    have hδ_ltC : δx < 1 / (4 * dE * C) := lt_of_lt_of_le hδ_lt (min_le_right _ _)
    let B := x * (1 + δx)
    have hx_pos : 0 < x := by linarith
    have hx_le_B : x ≤ B := by dsimp [B]; nlinarith
    have hB_div : B / x = 1 + δx := by dsimp [B]; field_simp [hx_pos.ne']
    have hlog_lb : δx / 2 ≤ Real.log (B / x) := by
      rw [hB_div]
      have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + δx)
      have h2 : δx / 2 ≤ 1 - (1 + δx)⁻¹ := by
        have hpos : 0 < 1 + δx := by linarith
        have heq : 1 - (1 + δx)⁻¹ = δx / (1 + δx) := by field_simp; ring
        rw [heq]
        exact div_le_div_of_nonneg_left hδ_pos.le hpos (by linarith)
      exact h2.trans h1
    let s := (PrimeEstimate.primes (Real.log B)).filter (fun p => x < (p.val : ℝ))
    have hB_pos : 0 < B := by linarith
    have hm := hmert1 x B hx hx_le_B s
      (fun p h1 h2 => Finset.mem_filter.mpr
        ⟨PrimeEstimate.mem_primes.mpr (Real.log_le_log (hpp_pos p) h2.le), h1⟩)
      (fun p hp => by
        rw [Finset.mem_filter, PrimeEstimate.mem_primes] at hp
        exact ⟨hp.2.le, (Real.log_le_log_iff (hpp_pos p) hB_pos).mp hp.1⟩)
    have hδ_sq : Real.exp (-c * Real.sqrt (Real.log x)) = δx * δx := by
      dsimp [δx, c']; rw [← Real.exp_add]; congr 1; ring
    have herr_lt : C * Real.exp (-c * Real.sqrt (Real.log x)) < Real.log (B / x) / dE := by
      rw [hδ_sq]
      have h1 : C * δx < 1 / (4 * dE) := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * dE * C)).mp hδ_ltC
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * dE)]
        linarith
      have h2 : C * (δx * δx) < (1 / (4 * dE)) * δx := by
        rw [← mul_assoc]; exact mul_lt_mul_of_pos_right h1 hδ_pos
      have h3 : (1 / (4 * dE)) * δx < (δx / 2) / dE := by
        have : (δx / 2) / dE - (1 / (4 * dE)) * δx = δx / (4 * dE) := by field_simp; ring
        have : 0 < δx / (4 * dE) := by positivity
        linarith
      have h4 : (δx / 2) / dE ≤ Real.log (B / x) / dE :=
        div_le_div_of_nonneg_right hlog_lb hdE_pos.le
      linarith
    have hsum_pos : 0 < ∑ p ∈ s, (Real.log p.val / p.val) * frobWeight E 1 p := by
      have := (abs_le.mp hm).1
      linarith
    obtain ⟨p, hp, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
    have hfw_pos : 0 < frobWeight E 1 p := by
      have hnn := frobWeight_nonneg E 1 p
      rcases hnn.eq_or_lt with h0 | hgt
      · exfalso; exact hp_ne (by rw [← h0, mul_zero])
      · exact hgt
    rw [Finset.mem_filter, PrimeEstimate.mem_primes] at hp
    exact ⟨p, hp.2, (Real.log_le_log_iff (hpp_pos p) hB_pos).mp hp.1,
      isSplitUnramified_of_frobWeight_one_pos E hfw_pos⟩
  · -- Divergence of `∑_{p ≤ X, split} 1 / log p`
    obtain ⟨C, _, hmert1⟩ := hmertens_unif 1
    have htend : Tendsto (fun X : ℝ => (Real.log (X / 2) / dE - C * Real.exp (-c * Real.sqrt (Real.log 2))) / 4)
        atTop atTop := by
      have h1 : Tendsto (fun X : ℝ => Real.log (X / 2)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      have h2 : Tendsto (fun X : ℝ => Real.log (X / 2) / dE) atTop atTop :=
        h1.atTop_div_const hdE_pos
      have h3 := h2.atTop_add (tendsto_const_nhds (x := -(C * Real.exp (-c * Real.sqrt (Real.log 2)))))
      simpa [sub_eq_add_neg] using h3.atTop_div_const (by norm_num : (0 : ℝ) < 4)
    refine tendsto_atTop_mono' atTop ?_ htend
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
    have hX_pos : 0 < X := by linarith
    have hm := hmert1 2 X le_rfl hX (PrimeEstimate.primes (Real.log X))
      (fun p _ hpX => PrimeEstimate.mem_primes.mpr (Real.log_le_log (hpp_pos p) hpX.le))
      (fun p hp => ⟨by exact_mod_cast p.property.two_le,
        (Real.log_le_log_iff (hpp_pos p) hX_pos).mp (PrimeEstimate.mem_primes.mp hp)⟩)
    have hlb : Real.log (X / 2) / dE - C * Real.exp (-c * Real.sqrt (Real.log 2)) ≤
        ∑ p ∈ PrimeEstimate.primes (Real.log X), (Real.log p.val / p.val) * frobWeight E 1 p := by
      have := (abs_le.mp hm).1; linarith
    have hstep : ∑ p ∈ PrimeEstimate.primes (Real.log X), (Real.log p.val / p.val) * frobWeight E 1 p ≤
        4 * ∑ p ∈ (PrimeEstimate.primes (Real.log X)).filter (IsSplitUnramified E), (Real.log p.val)⁻¹ := by
      simp_rw [frobWeight_one_eq_ite, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      have hlp : 0 < Real.log p.val := hlog_pos p
      have hsq : (Real.log p.val) ^ 2 ≤ 4 * (p.val : ℝ) := by
        have ht_pos : 0 < Real.sqrt (p.val : ℝ) := Real.sqrt_pos.mpr (hpp_pos p)
        have hlog_sq : Real.log p.val = 2 * Real.log (Real.sqrt p.val) := by
          rw [Real.log_sqrt (hpp_pos p).le]; ring
        have hle : Real.log (Real.sqrt p.val) ≤ Real.sqrt p.val := by
          have := Real.log_le_sub_one_of_pos ht_pos; linarith
        have hlp_le : Real.log p.val ≤ 2 * Real.sqrt p.val := by linarith
        calc (Real.log p.val) ^ 2
            ≤ (2 * Real.sqrt p.val) ^ 2 := by nlinarith
          _ = 4 * (Real.sqrt p.val) ^ 2 := by ring
          _ = 4 * (p.val : ℝ) := by rw [Real.sq_sqrt (hpp_pos p).le]
      rw [div_le_iff₀ (hpp_pos p)]
      have : 4 * (Real.log p.val)⁻¹ * (p.val : ℝ) = (4 * (p.val : ℝ)) / Real.log p.val := by ring
      rw [this, le_div_iff₀ hlp, ← sq]
      exact hsq
    linarith

end PartialSummation

section MainTheorems

open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal

/-- Main analytic theorem: fixed-field Chebotarev and Mertens estimates with de la Vallée Poussin
error `exp(-c_E √(log X))` for any Galois number field `E / ℚ` whose Galois group decomposes as
`G₀ × (ℤ/Mℤ)ˣ` with `G₀` a rational finite group, `M = 1` or `M` a prime unramified in the fixed
field `E₀` of `⊥ × (ℤ/Mℤ)ˣ`, and Frobenius acting as `p mod M` on the cyclotomic factor. -/
def chebotarev_of_product_decomp
    (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    {G₀ : Type*} [Group G₀] [Finite G₀] (hG₀ : IsRationalGroup G₀)
    {M : ℕ} [NeZero M] (hM_prime : M = 1 ∨ M.Prime)
    (e : Gal(E/ℚ) ≃* G₀ × (ZMod M)ˣ)
    (h_frob : ∀ v : FinPlace E, Nat.Coprime v.resPrime.val M →
      ((e (frob v)).2 : ZMod M) = (v.resPrime.val : ZMod M))
    (h_unram : M = 1 ∨
      ¬ (M : ℤ) ∣ NumberField.discr
        (IntermediateField.fixedField
          (((⊥ : Subgroup G₀).prod (⊤ : Subgroup (ZMod M)ˣ)).comap e.toMonoidHom))) :
    ChebotarevResult E := by
  let : Fintype G₀ := Fintype.ofFinite G₀
  let H (H₀ : Subgroup G₀) : Subgroup Gal(E/ℚ) :=
    (H₀.prod (⊤ : Subgroup (ZMod M)ˣ)).comap e.toMonoidHom
  let K (H₀ : Subgroup G₀) : IntermediateField ℚ E := IntermediateField.fixedField (H H₀)
  let E₀ : IntermediateField ℚ E := K ⊥
  let ρ : Gal(E/ℚ) →* (ZMod M)ˣ := (MonoidHom.snd G₀ (ZMod M)ˣ).comp e.toMonoidHom
  -- Unramifiedness of `M` in every subfield `K H₀ ≤ E₀`
  have hM_K : ∀ H₀ : Subgroup G₀, M = 1 ∨ M.Prime ∧ ¬ (M : ℤ) ∣ NumberField.discr (K H₀) := by
    intro H₀
    rcases hM_prime with rfl | hMp
    · exact Or.inl rfl
    · right
      refine ⟨hMp, ?_⟩
      have hE₀_unram : ¬ (M : ℤ) ∣ NumberField.discr E₀ :=
        h_unram.resolve_left hMp.ne_one
      have hHle : H ⊥ ≤ H H₀ := fun g hg => ⟨(bot_le : (⊥ : Subgroup G₀) ≤ H₀) hg.1, trivial⟩
      have hKle : K H₀ ≤ E₀ := IntermediateField.fixedField_antitone hHle
      let : Algebra (K H₀) E₀ := (Subsemiring.inclusion hKle).toAlgebra
      exact not_dvd_discr_of_algebra (K H₀) E₀ hE₀_unram
  -- Stage 3 estimate for every pair `(H₀, χ)`
  have hB_pos : 0 < M * (NumberField.discr E).natAbs :=
    Nat.mul_pos (NeZero.pos M) (Int.natAbs_pos.mpr (NumberField.discr_ne_zero E))
  have htheta_pair : ∀ p : Subgroup G₀ × DirichletCharacter ℂ M,
      ∃ c > 0, ∀ᶠ x : ℝ in atTop,
        ‖twistedThetaDegOne (K p.1) M p.2 x - (if p.2 = 1 then (Real.exp x : ℂ) else 0)‖ ≤
          Real.exp (x - c * Real.sqrt x) := by
    rintro ⟨H₀, χ⟩
    refine theta_K_chi_estimate (K H₀) (hM_K H₀) χ fun hχ_ne hχ_sq => ?_
    have hρ_surj : ∀ a : (ZMod M)ˣ, ∃ g ∈ H H₀, ρ g = a := fun a =>
      ⟨e.symm (1, a), by simp [H, Subgroup.mem_prod], by simp [ρ]⟩
    let H' : Subgroup Gal(E/ℚ) :=
      { carrier := {g | g ∈ H H₀ ∧ χ (ρ g) = 1}
        mul_mem' := fun {a b} ha hb => ⟨(H H₀).mul_mem ha.1 hb.1, by
          rw [map_mul, Units.val_mul, map_mul, ha.2, hb.2, mul_one]⟩
        one_mem' := ⟨(H H₀).one_mem, by simp⟩
        inv_mem' := fun {a} ha => ⟨(H H₀).inv_mem ha.1, by
          have h1 : χ (ρ a) * χ (ρ a⁻¹) = 1 := by
            rw [← map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, map_one]
          rwa [ha.2, one_mul] at h1⟩ }
    have hconv := quad_ext_coprime_conv E ρ h_frob (H H₀) hρ_surj χ hχ_ne hχ_sq
    exact twistedF_one_ne_zero_of_coprime_conv (K H₀) (hM_K H₀) χ hχ_ne
      (IntermediateField.fixedField H') (M * (NumberField.discr E).natAbs) hB_pos hconv
  choose cPair hcPair_pos hcPair_ev using htheta_pair
  let cMin : ℝ := Finset.univ.inf' Finset.univ_nonempty cPair
  have hcMin_pos : 0 < cMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ => hcPair_pos p
  let c₀ : ℝ := cMin / 2
  have hc₀_pos : 0 < c₀ := by positivity
  -- Assemble the asymptotic prime-class Chebyshev bound for every `φ : Gal(E/ℚ)`
  refine chebotarevResult_of_theta_asymp E c₀ hc₀_pos fun φ => ?_
  let φ₀ : G₀ := (e φ).1
  let a : (ZMod M)ˣ := (e φ).2
  obtain ⟨coeff, hcoeff⟩ := rationalGroup_class_span hG₀ φ₀
  -- Cardinality relations
  have hcard_gal : Fintype.card Gal(E/ℚ) = Fintype.card G₀ * Fintype.card (ZMod M)ˣ := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_prod]
  have hfinrank_E : (Module.finrank ℚ E : ℝ) = (Fintype.card G₀ : ℝ) * (M.totient : ℝ) := by
    have h1 : Module.finrank ℚ E = Fintype.card Gal(E/ℚ) := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ E]
    rw [h1, hcard_gal, ZMod.card_units_eq_totient M, Nat.cast_mul]
  have hcard_H : ∀ H₀ : Subgroup G₀, Nat.card (H H₀) = Fintype.card H₀ * Fintype.card (ZMod M)ˣ := by
    intro H₀
    rw [Nat.card_eq_fintype_card]
    have heq : H H₀ ≃ H₀ × (ZMod M)ˣ :=
      { toFun := fun ⟨g, hg⟩ => (⟨(e g).1, hg.1⟩, (e g).2)
        invFun := fun ⟨⟨x, hx⟩, b⟩ => ⟨e.symm (x, b), by simp [H, Subgroup.mem_prod, hx]⟩
        left_inv := fun ⟨g, _⟩ => Subtype.ext (by simp)
        right_inv := fun ⟨⟨x, _⟩, b⟩ => by simp }
    rw [Fintype.card_congr heq, Fintype.card_prod]
  have hfinrank_K : ∀ H₀ : Subgroup G₀,
      (Module.finrank ℚ (K H₀) : ℝ) * (Fintype.card H₀ : ℝ) = (Fintype.card G₀ : ℝ) := by
    intro H₀
    have h1 := Module.finrank_mul_finrank ℚ (K H₀) E
    rw [IntermediateField.finrank_fixedField_eq_card (H H₀), hcard_H H₀] at h1
    have h2 : Module.finrank ℚ E = Fintype.card G₀ * Fintype.card (ZMod M)ˣ := by
      rw [← IsGalois.card_aut_eq_finrank ℚ E, Nat.card_eq_fintype_card, hcard_gal]
    rw [h2] at h1
    have hu_pos : 0 < Fintype.card (ZMod M)ˣ := Fintype.card_pos
    have h3 : Module.finrank ℚ (K H₀) * Fintype.card H₀ = Fintype.card G₀ :=
      mul_right_cancel₀ hu_pos.ne' (by linarith)
    exact_mod_cast h3
  have hclass_card :
      (Finset.univ.filter fun ψ : Gal(E/ℚ) => IsConj ψ φ).card =
      (Finset.univ.filter fun ψ₀ : G₀ => IsConj ψ₀ φ₀).card := by
    refine Finset.card_bij (fun ψ _ => (e ψ).1) ?_ ?_ ?_
    · intro ψ hψ
      rw [Finset.mem_filter] at hψ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨u, hu⟩ := isConj_iff.mp hψ.2
      refine isConj_iff.mpr ⟨(e u).1, ?_⟩
      have := congrArg (fun g => (e g).1) hu
      simpa [map_mul, map_inv, φ₀] using this
    · intro ψ₁ hψ₁ ψ₂ hψ₂ heq1
      rw [Finset.mem_filter] at hψ₁ hψ₂
      obtain ⟨u₁, hu₁⟩ := isConj_iff.mp hψ₁.2
      obtain ⟨u₂, hu₂⟩ := isConj_iff.mp hψ₂.2
      have h2₁ : (e ψ₁).2 = a := by
        have := congrArg (fun g => (e g).2) hu₁
        simp only [map_mul, map_inv, Prod.snd_mul, Prod.snd_inv] at this
        rwa [mul_comm (e u₁).2 (e ψ₁).2, mul_assoc, mul_inv_cancel, mul_one] at this
      have h2₂ : (e ψ₂).2 = a := by
        have := congrArg (fun g => (e g).2) hu₂
        simp only [map_mul, map_inv, Prod.snd_mul, Prod.snd_inv] at this
        rwa [mul_comm (e u₂).2 (e ψ₂).2, mul_assoc, mul_inv_cancel, mul_one] at this
      exact e.injective (Prod.ext heq1 (h2₁.trans h2₂.symm))
    · intro ψ₀ hψ₀
      rw [Finset.mem_filter] at hψ₀
      obtain ⟨u₀, hu₀⟩ := isConj_iff.mp hψ₀.2
      refine ⟨e.symm (ψ₀, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      refine isConj_iff.mpr ⟨e.symm (u₀, 1), e.injective ?_⟩
      apply Prod.ext
      · simpa [φ₀] using hu₀
      · simp [a]
  let cardC : ℝ := ((Finset.univ.filter fun ψ₀ : G₀ => IsConj ψ₀ φ₀).card : ℝ)
  have hcardC_pos : 0 < cardC :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨φ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, IsConj.refl φ₀⟩⟩)
  have htot_pos : (0 : ℝ) < (M.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos M))
  have hG₀_pos : (0 : ℝ) < (Fintype.card G₀ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Lift `subClassAvg`: `subClassAvg (H H₀) g = subClassAvg H₀ (e g).1`
  have hsubAvg_lift : ∀ (H₀ : Subgroup G₀) (g : Gal(E/ℚ)),
      subClassAvg (H H₀) g = subClassAvg H₀ (e g).1 := by
    intro H₀ g
    unfold subClassAvg
    have hnum : (Finset.univ.filter fun u : Gal(E/ℚ) => u * g * u⁻¹ ∈ H H₀).card =
        (Finset.univ.filter fun x : G₀ => x * (e g).1 * x⁻¹ ∈ H₀).card * Fintype.card (ZMod M)ˣ := by
      rw [← Finset.card_univ (α := (ZMod M)ˣ), ← Finset.card_product]
      refine Finset.card_bij (fun u _ => e u) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro u hu
        rw [Finset.mem_filter] at hu
        rw [Finset.mem_product, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        have hmem : e (u * g * u⁻¹) ∈ H₀.prod (⊤ : Subgroup (ZMod M)ˣ) := hu.2
        simpa [map_mul, map_inv, Subgroup.mem_prod] using hmem.1
      · rintro ⟨x, b⟩ hxb
        rw [Finset.mem_product, Finset.mem_filter] at hxb
        refine ⟨e.symm (x, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        change e (e.symm (x, b) * g * (e.symm (x, b))⁻¹) ∈ H₀.prod (⊤ : Subgroup (ZMod M)ˣ)
        simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, Subgroup.mem_prod, Subgroup.mem_top, and_true]
        exact hxb.1.2
    rw [hnum, hcard_gal, Nat.cast_mul, Nat.cast_mul]
    have hu_ne : (Fintype.card (ZMod M)ˣ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact mul_div_mul_right _ _ hu_ne
  -- Define linear-combination weights `w (H₀, χ)`
  let w : Subgroup G₀ × DirichletCharacter ℂ M → ℂ := fun p =>
    ((coeff p.1 / (cardC * (M.totient : ℝ) * (Module.finrank ℚ (K p.1) : ℝ)) : ℝ) : ℂ) *
      p.2 (a : ZMod M)⁻¹
  -- Main term identity: `∑_{H₀} w(H₀, 1) = 1 / [E : ℚ]`
  have hmain_sum : (∑ p : Subgroup G₀ × DirichletCharacter ℂ M,
      w p * (if p.2 = 1 then (1 : ℂ) else 0)) = ((1 / (Module.finrank ℚ E : ℝ) : ℝ) : ℂ) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ H₀ : Subgroup G₀,
        (∑ χ : DirichletCharacter ℂ M, w (H₀, χ) * (if χ = 1 then (1 : ℂ) else 0)) =
        ((coeff H₀ / (cardC * (M.totient : ℝ) * (Module.finrank ℚ (K H₀) : ℝ)) : ℝ) : ℂ) := by
      intro H₀
      rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ M)]
      · simp only [↓reduceIte, mul_one, w]
        have ha_inv : IsUnit ((a : ZMod M)⁻¹) :=
          isUnit_iff_exists_inv.mpr ⟨(a : ZMod M),
            by rw [mul_comm]; exact ZMod.mul_inv_of_unit (a : ZMod M) a.isUnit⟩
        rw [MulChar.one_apply ha_inv, mul_one]
      · intro χ _ hχ1; simp [hχ1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner, ← Complex.ofReal_sum]
    congr 1
    -- Sum `coeff H₀ / [K H₀ : ℚ] = cardC / |G₀|` via `sum_subClassAvg`
    have hcoeff_sum : (∑ H₀ : Subgroup G₀, coeff H₀ / (Module.finrank ℚ (K H₀) : ℝ)) =
        cardC / (Fintype.card G₀ : ℝ) := by
      have h1 : ∀ H₀ : Subgroup G₀,
          coeff H₀ / (Module.finrank ℚ (K H₀) : ℝ) =
            coeff H₀ * ((∑ g : G₀, subClassAvg H₀ g) / (Fintype.card G₀ : ℝ)) := by
        intro H₀
        rw [sum_subClassAvg H₀]
        have hdK_ne : (Module.finrank ℚ (K H₀) : ℝ) ≠ 0 := by
          exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K H₀)).ne'
        have hfk := hfinrank_K H₀
        field_simp [hdK_ne, hG₀_pos.ne']
        rw [← hfk]; ring
      simp_rw [h1, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h2 : (∑ g : G₀, ∑ H₀ : Subgroup G₀, coeff H₀ * subClassAvg H₀ g) = cardC := by
        rw [Finset.sum_congr rfl fun g _ => (hcoeff g).symm]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h2]
    calc ∑ H₀ : Subgroup G₀, coeff H₀ / (cardC * (M.totient : ℝ) * (Module.finrank ℚ (K H₀) : ℝ))
        = (1 / (cardC * (M.totient : ℝ))) *
            ∑ H₀ : Subgroup G₀, coeff H₀ / (Module.finrank ℚ (K H₀) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun H₀ _ => by ring
      _ = (1 / (cardC * (M.totient : ℝ))) * (cardC / (Fintype.card G₀ : ℝ)) := by rw [hcoeff_sum]
      _ = 1 / (Module.finrank ℚ E : ℝ) := by
          rw [hfinrank_E]; field_simp [hcardC_pos.ne', htot_pos.ne', hG₀_pos.ne']
  -- Good-prime exact pointwise identity
  have hgood_prime : ∀ p : Nat.Primes,
      ¬ (p.val : ℤ) ∣ NumberField.discr E → Nat.Coprime p.val M →
      ((Real.log p.val * frobWeight E φ p : ℝ) : ℂ) =
        ∑ q : Subgroup G₀ × DirichletCharacter ℂ M,
          w q * (q.2 p.val *
            ((Real.log p.val * (((pPlaces (K q.1) p.val).filter (fun u => u.f = 1)).card : ℝ) : ℝ) : ℂ)) := by
    intro p hp_unram hp_cop
    have hne_pPlaces : (pPlaces E p.val).Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      have h1 := sum_deg_pPlaces E p
      rw [h0, Finset.sum_empty] at h1
      exact (Module.finrank_pos (R := ℚ) (M := E)).ne' h1.symm
    obtain ⟨v₀, hv₀⟩ := hne_pPlaces
    have hv₀_res : v₀.resPrime.val = p.val := mem_pPlaces.mp hv₀
    have hfw := frobWeight_eq_class_indicator E φ hp_unram hv₀
    rw [hclass_card] at hfw
    -- Split `IsConj (frob v₀) φ` into `G₀` and `(ZMod M)ˣ` coordinates
    have hconj_iff : IsConj (frob v₀) φ ↔ IsConj (e (frob v₀)).1 φ₀ ∧ (a : ZMod M) = (p.val : ZMod M) := by
      constructor
      · intro hc
        obtain ⟨u, hu⟩ := isConj_iff.mp hc
        refine ⟨isConj_iff.mpr ⟨(e u).1, by
          have := congrArg (fun g => (e g).1) hu
          simpa [map_mul, map_inv, φ₀] using this⟩, ?_⟩
        have h2 : (e (frob v₀)).2 = a := by
          have := congrArg (fun g => (e g).2) hu
          simp only [map_mul, map_inv, Prod.snd_mul, Prod.snd_inv] at this
          rwa [mul_comm (e u).2 (e (frob v₀)).2, mul_assoc, mul_inv_cancel, mul_one] at this
        have hf := h_frob v₀ (hv₀_res ▸ hp_cop)
        rw [hv₀_res, h2] at hf
        exact hf
      · rintro ⟨hc0, ha_eq⟩
        obtain ⟨u₀, hu₀⟩ := isConj_iff.mp hc0
        have h2 : (e (frob v₀)).2 = a := by
          apply Units.ext
          have hf := h_frob v₀ (hv₀_res ▸ hp_cop)
          rw [hv₀_res] at hf
          exact hf.trans ha_eq.symm
        refine isConj_iff.mpr ⟨e.symm (u₀, 1), e.injective ?_⟩
        apply Prod.ext
        · simpa [φ₀] using hu₀
        · simpa [a] using h2
    have horth : (if (a : ZMod M) = (p.val : ZMod M) then (1 : ℂ) else 0) =
        ((M.totient : ℂ)⁻¹) * ∑ χ : DirichletCharacter ℂ M, χ (a : ZMod M)⁻¹ * χ p.val := by
      have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod M)ˣ) :=
        ⟨⟨Complex.exp (2 * Real.pi * Complex.I / (Monoid.exponent (ZMod M)ˣ)),
          Complex.isPrimitiveRoot_exp _ Monoid.exponent_ne_zero_of_finite⟩, inferInstance⟩
      have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit (p.val : ZMod M)
      rw [h]
      have htot_ne : (M.totient : ℂ) ≠ 0 := by exact_mod_cast htot_pos.ne'
      split_ifs <;> simp [htot_ne]
    have hfwC : (frobWeight E φ p : ℂ) =
        ∑ q : Subgroup G₀ × DirichletCharacter ℂ M,
          w q * (q.2 p.val *
            ((((pPlaces (K q.1) p.val).filter (fun u => u.f = 1)).card : ℝ) : ℂ)) := by
      rw [hfw, Complex.ofReal_div]
      have hind_split : ((if IsConj (frob v₀) φ then (1 : ℝ) else 0 : ℝ) : ℂ) =
          ((if IsConj (e (frob v₀)).1 φ₀ then (1 : ℝ) else 0 : ℝ) : ℂ) *
          (if (a : ZMod M) = (p.val : ZMod M) then (1 : ℂ) else 0) := by
        rw [hconj_iff]
        by_cases h1 : IsConj (e (frob v₀)).1 φ₀
        · by_cases h2 : (a : ZMod M) = (p.val : ZMod M)
          · simp only [h1, h2, and_self, ↓reduceIte, Complex.ofReal_one, mul_one]
          · simp only [h1, h2, and_false, ↓reduceIte, Complex.ofReal_zero, mul_zero]
        · simp only [h1, false_and, ↓reduceIte, Complex.ofReal_zero, zero_mul]
      rw [hind_split, hcoeff (e (frob v₀)).1, horth, Complex.ofReal_sum]
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun H₀ _ => ?_
      refine Finset.sum_congr rfl fun χ _ => ?_
      have hdeg := degOne_count_eq_subClassAvg E (H H₀) hp_unram hv₀
      rw [hsubAvg_lift H₀ (frob v₀)] at hdeg
      rw [← hdeg]
      dsimp only [w, cardC, K]
      push_cast
      ring
    rw [Complex.ofReal_mul, hfwC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    push_cast
    ring
  -- Bound the contribution of the finitely many bad primes `p ∣ M * |discr E|` by a constant `Cbad`
  let badPrimes : Finset Nat.Primes :=
    (PrimeEstimate.primes (Real.log (M * (NumberField.discr E).natAbs : ℝ)))
  have hbad_mem : ∀ p : Nat.Primes,
      ¬ (¬ (p.val : ℤ) ∣ NumberField.discr E ∧ Nat.Coprime p.val M) → p ∈ badPrimes := by
    intro p hbad
    rw [PrimeEstimate.mem_primes]
    have hdvd : p.val ∣ M * (NumberField.discr E).natAbs := by
      by_cases hd : (p.val : ℤ) ∣ NumberField.discr E
      · exact (Int.natCast_dvd.mp hd).trans (dvd_mul_left _ _)
      · have hncop : ¬ Nat.Coprime p.val M := fun hc => hbad ⟨hd, hc⟩
        have hpm : p.val ∣ M := by
          by_contra hndvd
          exact hncop ((p.property.coprime_iff_not_dvd).mpr hndvd)
        exact hpm.trans (dvd_mul_right _ _)
    have hle : p.val ≤ M * (NumberField.discr E).natAbs := Nat.le_of_dvd hB_pos hdvd
    exact Real.log_le_log (by exact_mod_cast p.property.pos) (by exact_mod_cast hle)
  let termDiff (p : Nat.Primes) : ℂ :=
    ((Real.log p.val * frobWeight E φ p : ℝ) : ℂ) -
      ∑ q : Subgroup G₀ × DirichletCharacter ℂ M,
        w q * (q.2 p.val *
          ((Real.log p.val * (((pPlaces (K q.1) p.val).filter (fun u => u.f = 1)).card : ℝ) : ℝ) : ℂ))
  let Cbad : ℝ := ∑ p ∈ badPrimes, ‖termDiff p‖
  let Wsum : ℝ := ∑ q : Subgroup G₀ × DirichletCharacter ℂ M, ‖w q‖
  have hCbad_nn : 0 ≤ Cbad := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hWsum_nn : 0 ≤ Wsum := Finset.sum_nonneg fun _ _ => norm_nonneg _
  -- Combine all finitely many `(H₀, χ)` eventually-holds estimates
  have hall_ev : ∀ᶠ x : ℝ in atTop, ∀ q : Subgroup G₀ × DirichletCharacter ℂ M,
      ‖twistedThetaDegOne (K q.1) M q.2 x - (if q.2 = 1 then (Real.exp x : ℂ) else 0)‖ ≤
        Real.exp (x - cMin * Real.sqrt x) := by
    rw [Filter.eventually_all]
    intro q
    filter_upwards [hcPair_ev q] with x hx
    refine hx.trans (Real.exp_le_exp.mpr ?_)
    have hle : cMin ≤ cPair q := Finset.inf'_le cPair (Finset.mem_univ q)
    have hsq : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    nlinarith
  have hdecay : Tendsto (fun x : ℝ => Wsum * Real.exp (-c₀ * Real.sqrt x)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.exp (-c₀ * Real.sqrt x)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₀_pos)) Real.tendsto_sqrt_atTop)
    simpa using h1.const_mul Wsum
  filter_upwards [hall_ev, eventually_ge_atTop (max (4 * c₀ ^ 2) (2 * Real.log (2 * Cbad + 1))),
    hdecay.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hq_err hx_ge hsmallW
  have hx_nn : 0 ≤ x := (le_max_left _ _).trans hx_ge |> le_trans (by positivity)
  have hx_quad : 4 * c₀ ^ 2 ≤ x := (le_max_left _ _).trans hx_ge
  have hx_log : 2 * Real.log (2 * Cbad + 1) ≤ x := (le_max_right _ _).trans hx_ge
  -- Bound the bad-prime difference sum at `x`
  have hdiff_le :
      ‖(∑ p ∈ PrimeEstimate.primes x, ((Real.log p.val * frobWeight E φ p : ℝ) : ℂ)) -
        ∑ q : Subgroup G₀ × DirichletCharacter ℂ M, w q * twistedThetaDegOne (K q.1) M q.2 x‖ ≤
      Cbad := by
    have hrew : (∑ q : Subgroup G₀ × DirichletCharacter ℂ M, w q * twistedThetaDegOne (K q.1) M q.2 x) =
        ∑ p ∈ PrimeEstimate.primes x, ∑ q : Subgroup G₀ × DirichletCharacter ℂ M,
          w q * (q.2 p.val *
            ((Real.log p.val * (((pPlaces (K q.1) p.val).filter (fun u => u.f = 1)).card : ℝ) : ℝ) : ℂ)) := by
      simp_rw [twistedThetaDegOne, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hrew, ← Finset.sum_sub_distrib]
    calc ‖∑ p ∈ PrimeEstimate.primes x, termDiff p‖
        ≤ ∑ p ∈ PrimeEstimate.primes x, ‖termDiff p‖ := norm_sum_le _ _
      _ = ∑ p ∈ (PrimeEstimate.primes x).filter (fun p => p ∈ badPrimes), ‖termDiff p‖ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hmem : p ∈ badPrimes
          · simp [hmem]
          · simp only [hmem, ↓reduceIte]
            have hgood : ¬ (p.val : ℤ) ∣ NumberField.discr E ∧ Nat.Coprime p.val M :=
              of_not_not fun hnb => hmem (hbad_mem p hnb)
            dsimp [termDiff]
            rw [hgood_prime p hgood.1 hgood.2, sub_self, norm_zero]
      _ ≤ Cbad := Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => (Finset.mem_filter.mp hp).2) (fun _ _ _ => norm_nonneg _)
  -- Combine via triangle inequality in `ℂ`
  have hmain_eq : ((Real.exp x / (Module.finrank ℚ E : ℝ) : ℝ) : ℂ) =
      ∑ q : Subgroup G₀ × DirichletCharacter ℂ M,
        w q * (if q.2 = 1 then (Real.exp x : ℂ) else 0) := by
    have h1 : (∑ q : Subgroup G₀ × DirichletCharacter ℂ M,
        w q * (if q.2 = 1 then (Real.exp x : ℂ) else 0)) =
        (Real.exp x : ℂ) * ∑ q : Subgroup G₀ × DirichletCharacter ℂ M,
          w q * (if q.2 = 1 then (1 : ℂ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    rw [h1, hmain_sum]
    push_cast
    ring
  have hnorm_eq :
      |∑ p ∈ PrimeEstimate.primes x, Real.log p.val * frobWeight E φ p -
        Real.exp x / (Module.finrank ℚ E : ℝ)| =
      ‖(∑ p ∈ PrimeEstimate.primes x, ((Real.log p.val * frobWeight E φ p : ℝ) : ℂ)) -
        ((Real.exp x / (Module.finrank ℚ E : ℝ) : ℝ) : ℂ)‖ := by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  have htri : (∑ p ∈ PrimeEstimate.primes x, ((Real.log p.val * frobWeight E φ p : ℝ) : ℂ)) -
      ((Real.exp x / (Module.finrank ℚ E : ℝ) : ℝ) : ℂ) =
      ((∑ p ∈ PrimeEstimate.primes x, ((Real.log p.val * frobWeight E φ p : ℝ) : ℂ)) -
        ∑ q : Subgroup G₀ × DirichletCharacter ℂ M, w q * twistedThetaDegOne (K q.1) M q.2 x) +
      ∑ q : Subgroup G₀ × DirichletCharacter ℂ M,
        w q * (twistedThetaDegOne (K q.1) M q.2 x - (if q.2 = 1 then (Real.exp x : ℂ) else 0)) := by
    rw [hmain_eq]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [htri]
  have hsum_err :
      ‖∑ q : Subgroup G₀ × DirichletCharacter ℂ M,
          w q * (twistedThetaDegOne (K q.1) M q.2 x - (if q.2 = 1 then (Real.exp x : ℂ) else 0))‖ ≤
      Wsum * Real.exp (x - cMin * Real.sqrt x) := by
    calc ‖∑ q : Subgroup G₀ × DirichletCharacter ℂ M,
            w q * (twistedThetaDegOne (K q.1) M q.2 x - (if q.2 = 1 then (Real.exp x : ℂ) else 0))‖
        ≤ ∑ q : Subgroup G₀ × DirichletCharacter ℂ M,
            ‖w q * (twistedThetaDegOne (K q.1) M q.2 x - (if q.2 = 1 then (Real.exp x : ℂ) else 0))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ q : Subgroup G₀ × DirichletCharacter ℂ M,
            ‖w q‖ * Real.exp (x - cMin * Real.sqrt x) :=
          Finset.sum_le_sum fun q _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hq_err q) (norm_nonneg _)
      _ = Wsum * Real.exp (x - cMin * Real.sqrt x) := (Finset.sum_mul _ _ _).symm
  have hW_half : Wsum * Real.exp (x - cMin * Real.sqrt x) ≤ Real.exp (x - c₀ * Real.sqrt x) / 2 := by
    have hsplit : Real.exp (x - cMin * Real.sqrt x) =
        Real.exp (-c₀ * Real.sqrt x) * Real.exp (x - c₀ * Real.sqrt x) := by
      rw [← Real.exp_add]; congr 1; dsimp [c₀]; ring
    rw [hsplit, ← mul_assoc]
    have hle := mul_le_mul_of_nonneg_right hsmallW (Real.exp_pos (x - c₀ * Real.sqrt x)).le
    linarith
  have hC_half : Cbad ≤ Real.exp (x - c₀ * Real.sqrt x) / 2 := by
    have hsqrt_le : c₀ * Real.sqrt x ≤ x / 2 := by
      have hsq : (c₀ * Real.sqrt x) ^ 2 ≤ (x / 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hx_nn]; nlinarith
      nlinarith [Real.sqrt_nonneg x]
    have hhalf_le : Real.log (2 * Cbad + 1) ≤ x - c₀ * Real.sqrt x := by linarith
    have hexp_ge : 2 * Cbad + 1 ≤ Real.exp (x - c₀ * Real.sqrt x) := by
      calc 2 * Cbad + 1 = Real.exp (Real.log (2 * Cbad + 1)) :=
            (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (x - c₀ * Real.sqrt x) := Real.exp_le_exp.mpr hhalf_le
    linarith
  exact (norm_add_le _ _).trans (by linarith)

/-- Corollary for a Galois number field `E / ℚ` with rational Galois group (`M = 1`). -/
def chebotarev_of_rational
    (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    (hE : IsRationalGroup Gal(E/ℚ)) : ChebotarevResult E := by
  let e : Gal(E/ℚ) ≃* Gal(E/ℚ) × (ZMod 1)ˣ :=
    { toFun := fun g => (g, 1)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, b⟩ => Prod.ext rfl (Subsingleton.elim _ _)
      map_mul' := fun _ _ => Prod.ext rfl (mul_one 1).symm }
  exact chebotarev_of_product_decomp E hE (M := 1) (Or.inl rfl) e
    (fun _ _ => Subsingleton.elim _ _) (Or.inl rfl)

/-- Field-level Chebotarev / Mertens theorem for a cyclotomic join `E = E₀(ζ_M)` where `E₀ / ℚ`
is Galois with rational Galois group and `M` is a prime unramified in `E₀`. -/
def chebotarev_of_cyclotomic_join
    (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    (E₀ : IntermediateField ℚ E) [IsGalois ℚ E₀]
    (hE₀ : IsRationalGroup Gal(E₀/ℚ))
    {M : ℕ} (hM : M.Prime)
    (h_unram : ¬ (M : ℤ) ∣ NumberField.discr E₀)
    {ζ : E} (hζ : IsPrimitiveRoot ζ M)
    (hjoin : E₀ ⊔ IntermediateField.adjoin ℚ ({ζ} : Set E) = ⊤) :
    ChebotarevResult E := by
  have : NeZero M := ⟨hM.ne_zero⟩
  have : Fact M.Prime := ⟨hM⟩
  have : Fact (1 < M) := ⟨hM.one_lt⟩
  let E_M : IntermediateField ℚ E := IntermediateField.adjoin ℚ ({ζ} : Set E)
  let Φ : Gal(E/ℚ) →* Gal(E₀/ℚ) × (ZMod M)ˣ :=
    (AlgEquiv.restrictNormalHom E₀).prod (IsPrimitiveRoot.autToPow ℚ hζ)
  -- Step 1: `Φ` is injective because `E = E₀ ⊔ ℚ(ζ)`
  have hΦ_inj : Function.Injective Φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [MonoidHom.mem_ker, Prod.ext_iff] at hg
    have hg_E₀ : g ∈ E₀.fixingSubgroup := by
      intro x
      have hcomm := AlgEquiv.restrictNormal_commutes g E₀ x
      have h1 : AlgEquiv.restrictNormalHom E₀ g = 1 := hg.1
      change g.restrictNormal E₀ = 1 at h1
      rw [h1, AlgEquiv.one_apply] at hcomm
      exact hcomm.symm
    have hg_ζ : g ζ = ζ := by
      have hspec := IsPrimitiveRoot.autToPow_spec ℚ hζ g
      have h2 : IsPrimitiveRoot.autToPow ℚ hζ g = 1 := hg.2
      rw [h2, Units.val_one, ZMod.val_one, pow_one] at hspec
      exact hspec.symm
    have hginv_ζ : g⁻¹ ζ = ζ := by
      calc g⁻¹ ζ = g⁻¹ (g ζ) := by rw [hg_ζ]
        _ = (g⁻¹ * g) ζ := (AlgEquiv.mul_apply g⁻¹ g ζ).symm
        _ = ζ := by simp
    have hzpow_ζ : ∀ n : ℤ, (g ^ n) ζ = ζ := fun n => by
      induction n with
      | zero => simp
      | succ k ih => rw [zpow_add_one, AlgEquiv.mul_apply, hg_ζ, ih]
      | pred k ih => rw [zpow_sub_one, AlgEquiv.mul_apply, hginv_ζ, ih]
    have hg_EM : g ∈ E_M.fixingSubgroup := by
      intro x
      have hle : E_M ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        intro ⟨h, hh⟩
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
        exact hzpow_ζ n
      exact (hle x.2) ⟨g, Subgroup.mem_zpowers g⟩
    have hg_top : g ∈ (⊤ : IntermediateField ℚ E).fixingSubgroup := by
      rw [← hjoin, IntermediateField.fixingSubgroup_sup]
      exact ⟨hg_E₀, hg_EM⟩
    ext x
    exact hg_top ⟨x, trivial⟩
  -- Step 2: `M - 1 ≤ [E : E₀]` from total ramification of `M` in `E_M` vs unramifiedness in `E₀`
  have hfinrank_lb : M - 1 ≤ Module.finrank E₀ E := by
    let ζM : E_M := ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩
    have hζM : IsPrimitiveRoot ζM (M ^ (0 + 1)) := by
      rw [pow_one]
      exact ⟨Subtype.ext hζ.pow_eq_one, fun l hl => hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
    have hcyc : IsCyclotomicExtension {M ^ (0 + 1)} ℚ E_M := by
      rw [IsCyclotomicExtension.iff_adjoin_eq_top]
      refine ⟨fun n hn _ => ⟨ζM, by rwa [Set.mem_singleton_iff.mp hn]⟩, ?_⟩
      -- Show `Algebra.adjoin ℚ {ζ}` is closed under inverses (finite-dimensional over `ℚ`), so equals `E_M.toSubalgebra`
      have hinv : ∀ y ∈ Algebra.adjoin ℚ ({ζ} : Set E), y⁻¹ ∈ Algebra.adjoin ℚ ({ζ} : Set E) := by
        intro y hy
        by_cases hy0 : y = 0
        · rw [hy0, inv_zero]; exact Subalgebra.zero_mem _
        · let A := Algebra.adjoin ℚ ({ζ} : Set E)
          let f : A →ₗ[ℚ] A := LinearMap.mulLeft ℚ (⟨y, hy⟩ : A)
          have hfinj : Function.Injective f := fun a b hab => Subtype.ext (mul_left_cancel₀ hy0 (congrArg Subtype.val hab))
          have hfsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hfinj
          obtain ⟨z, hz⟩ := hfsurj 1
          have hyz : y * (z : E) = 1 := congrArg Subtype.val hz
          have hzeq : y⁻¹ = (z : E) := inv_eq_of_mul_eq_one_right hyz
          rw [hzeq]; exact z.2
      have hsub_eq : E_M.toSubalgebra = Algebra.adjoin ℚ ({ζ} : Set E) :=
        IntermediateField.adjoin_eq_algebra_adjoin ℚ {ζ} hinv
      rw [eq_top_iff]
      intro x _
      have hx_adj : (x : E) ∈ Algebra.adjoin ℚ ({ζ} : Set E) := hsub_eq ▸ x.2
      have hmap : ∀ y ∈ Algebra.adjoin ℚ ({ζ} : Set E),
          ∃ z ∈ Algebra.adjoin ℚ {b : E_M | ∃ n ∈ ({M ^ (0 + 1)} : Set ℕ), n ≠ 0 ∧ b ^ n = 1},
            (z : E) = y := by
        intro y hy
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
        · intro u hu
          rw [Set.mem_singleton_iff.mp hu]
          exact ⟨ζM, Algebra.subset_adjoin ⟨M ^ (0 + 1), Set.mem_singleton _, by simpa using hM.ne_zero,
            hζM.pow_eq_one⟩, rfl⟩
        · intro r
          exact ⟨algebraMap ℚ E_M r, Subalgebra.algebraMap_mem _ r, rfl⟩
        · rintro _ _ _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
          exact ⟨z₁ + z₂, Subalgebra.add_mem _ hz₁ hz₂, rfl⟩
        · rintro _ _ _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
          exact ⟨z₁ * z₂, Subalgebra.mul_mem _ hz₁ hz₂, rfl⟩
      obtain ⟨z, hz, hzx⟩ := hmap x.1 hx_adj
      have : z = x := Subtype.ext hzx
      rwa [← this]
    let P_M : Ideal (𝓞 E_M) := Ideal.span {hζM.toInteger - 1}
    have hPM_prime : P_M.IsPrime := IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one M 0 hζM
    have hPM_norm : Ideal.absNorm P_M = M := IsCyclotomicExtension.Rat.absNorm_span_zeta_sub_one M 0 hζM
    have hPM_ram : P_M.ramificationIdx ℤ = M - 1 := by
      simpa using IsCyclotomicExtension.Rat.ramificationIdx_span_zeta_sub_one M 0 hζM
    have hPM_ne_bot : P_M ≠ ⊥ := fun h0 => by rw [h0, Ideal.absNorm_bot] at hPM_norm; exact hM.ne_zero hPM_norm.symm
    let v_M : FinPlace E_M := ⟨P_M, hPM_prime, hPM_ne_bot⟩
    have hvM_res : v_M.resPrime.val = M := by
      have h1 : v_M.resPrime.val ^ v_M.f = M := by rw [← v_M.absNorm_eq]; exact hPM_norm
      have hdvd : v_M.resPrime.val ∣ M := h1 ▸ dvd_pow_self _ v_M.f_pos.ne'
      exact (Nat.prime_dvd_prime_iff_eq v_M.resPrime.property hM).mp hdvd
    obtain ⟨vP, hvP⟩ := Place.comap_surjective (algebraMap E_M E) v_M.place
    cases vP with
    | inf _ => cases hvP
    | fin v =>
      have hv_comap : v.comap (algebraMap E_M E) = v_M := Place.fin.inj hvP
      have hv_lies : v.asIdeal.LiesOver P_M := ⟨by
        have h1 : (v.comap (algebraMap E_M E)).asIdeal = v.asIdeal.under (𝓞 E_M) := rfl
        rw [← h1, hv_comap]⟩
      have hv_ram_lb : M - 1 ≤ v.e := by
        change M - 1 ≤ v.asIdeal.ramificationIdx ℤ
        rw [Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 E_M) (T := 𝓞 E) P_M v.asIdeal, hPM_ram]
        have hpos : 0 < v.asIdeal.ramificationIdx (𝓞 E_M) := Ideal.ramificationIdx_pos v.asIdeal (𝓞 E_M)
        exact Nat.le_mul_of_pos_right _ hpos
      let u : FinPlace E₀ := v.comap (algebraMap E₀ E)
      have hv_res : v.resPrime.val = M := by
        rw [← FinPlace.resPrime_comap (algebraMap E_M E) v, hv_comap, hvM_res]
      have hu_res : u.resPrime.val = M := by
        rw [FinPlace.resPrime_comap, hv_res]
      have hu_e : u.e = 1 := e_eq_one_of_not_dvd_discr E₀ (hu_res.symm ▸ h_unram)
      -- `u.f ≤ v.f` via injectivity of residue field hom `𝓞 E₀ ⧸ u.asIdeal →+* 𝓞 E ⧸ v.asIdeal`
      have huf_le_vf : u.f ≤ v.f := by
        let φres : 𝓞 E₀ ⧸ u.asIdeal →+* 𝓞 E ⧸ v.asIdeal :=
          Ideal.Quotient.lift u.asIdeal ((Ideal.Quotient.mk v.asIdeal).comp
            (RingOfIntegers.mapRingHom (algebraMap E₀ E))) fun x hx => by
              rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
              exact (FinPlace.mem_comap_asIdeal (algebraMap E₀ E) v x).mp hx
        let : Field (𝓞 E₀ ⧸ u.asIdeal) := Ideal.Quotient.field u.asIdeal
        have hcard_u : Nat.card (𝓞 E₀ ⧸ u.asIdeal) = M ^ u.f := by
          change Ideal.absNorm u.asIdeal = M ^ u.f; rw [u.absNorm_eq, hu_res]
        have hcard_v : Nat.card (𝓞 E ⧸ v.asIdeal) = M ^ v.f := by
          change Ideal.absNorm v.asIdeal = M ^ v.f; rw [v.absNorm_eq, hv_res]
        have hfin_v : Finite (𝓞 E ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero
          (hcard_v ▸ pow_ne_zero _ hM.ne_zero)
        have hle_pow : M ^ u.f ≤ M ^ v.f := by
          rw [← hcard_u, ← hcard_v]
          exact Nat.card_le_card_of_injective φres φres.injective
        exact (Nat.pow_le_pow_iff_right hM.one_lt).mp hle_pow
      have hdeg := Place.deg_eq (i := algebraMap E₀ E) (w := Place.fin v) (v := Place.fin u) rfl
      change v.deg = u.deg * (Place.fin v).relDeg (algebraMap E₀ E) at hdeg
      rw [FinPlace.deg, FinPlace.deg, hu_e, one_mul] at hdeg
      have hve_le_rel : v.e ≤ (Place.fin v).relDeg (algebraMap E₀ E) := by
        nlinarith [u.f_pos, v.e_pos]
      have hrel_le_fin : (Place.fin v).relDeg (algebraMap E₀ E) ≤ Module.finrank E₀ E := by
        rw [← Place.sum_relDeg E₀ E u.place]
        exact Finset.single_le_sum
          (f := fun w : {w : Place E // w.comap (algebraMap E₀ E) = u.place} => w.1.relDeg (algebraMap E₀ E))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨Place.fin v, rfl⟩)
      exact hv_ram_lb.trans (hve_le_rel.trans hrel_le_fin)
  -- Step 3: Cardinality match promotes injective `Φ` to `MulEquiv`
  have hΦ_bij : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, ?_⟩
    have hle := Fintype.card_le_of_injective Φ hΦ_inj
    have hge : Fintype.card (Gal(E₀/ℚ) × (ZMod M)ˣ) ≤ Fintype.card Gal(E/ℚ) := by
      rw [Fintype.card_prod, ZMod.card_units_eq_totient M, Nat.totient_prime hM,
        ← Nat.card_eq_fintype_card (α := Gal(E₀/ℚ)), ← Nat.card_eq_fintype_card (α := Gal(E/ℚ)),
        IsGalois.card_aut_eq_finrank ℚ E₀, IsGalois.card_aut_eq_finrank ℚ E,
        ← Module.finrank_mul_finrank ℚ E₀ E]
      exact Nat.mul_le_mul_left _ hfinrank_lb
    exact le_antisymm hle hge
  let e : Gal(E/ℚ) ≃* Gal(E₀/ℚ) × (ZMod M)ˣ := MulEquiv.ofBijective Φ hΦ_bij
  -- Step 4: Cyclotomic Frobenius compatibility `((e (frob v)).2 : ZMod M) = v.resPrime.val`
  have h_frob : ∀ v : FinPlace E, Nat.Coprime v.resPrime.val M →
      ((e (frob v)).2 : ZMod M) = (v.resPrime.val : ZMod M) := by
    intro v hcop
    let a : (ZMod M)ˣ := (e (frob v)).2
    have ha_eq : a = IsPrimitiveRoot.autToPow ℚ hζ (frob v) := rfl
    let z : 𝓞 E := hζ.toInteger
    have hz_coe : algebraMap (𝓞 E) E z = ζ := rfl
    have hz_prim : IsPrimitiveRoot z M :=
      ⟨RingOfIntegers.coe_injective (by
        change algebraMap (𝓞 E) E (z ^ M) = 1
        rw [map_pow, hz_coe]
        exact hζ.pow_eq_one),
       fun l hl => hζ.dvd_of_pow_eq_one l (by
        have h1 : algebraMap (𝓞 E) E (z ^ l) = 1 := congrArg (algebraMap (𝓞 E) E) hl
        rwa [map_pow, hz_coe] at h1)⟩
    have hfrob_z : (galRestrict ℤ ℚ E (𝓞 E) (frob v)) z = z ^ (a : ZMod M).val := by
      apply RingOfIntegers.coe_injective
      rw [algebraMap_galRestrict_apply ℤ]
      change frob v ζ = algebraMap (𝓞 E) E (z ^ (a : ZMod M).val)
      rw [map_pow, hz_coe, ha_eq]
      exact (IsPrimitiveRoot.autToPow_spec ℚ hζ (frob v)).symm
    have hmem_diff : z ^ (a : ZMod M).val - z ^ v.resPrime.val ∈ v.asIdeal := by
      rw [← hfrob_z]
      exact frob_isArithFrobAt E v z
    by_contra hne
    let d : ZMod M := (a : ZMod M) - (v.resPrime.val : ZMod M)
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
    let r : ℕ := d.val
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 => hd_ne (by
      have := ZMod.natCast_zmod_val d; rw [show d.val = 0 from h0, Nat.cast_zero] at this; exact this.symm)
    have hr_lt : r < M := ZMod.val_lt d
    have hmodeq : (a : ZMod M).val ≡ v.resPrime.val + r [MOD M] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp [r, d]
    have hpow_eq : z ^ (a : ZMod M).val = z ^ v.resPrime.val * z ^ r := by
      have hz_mod : ∀ n : ℕ, z ^ n = z ^ (n % M) := fun n => by
        conv_lhs => rw [← Nat.div_add_mod n M]
        rw [pow_add, pow_mul, hz_prim.pow_eq_one, one_pow, one_mul]
      rw [← pow_add, hz_mod (a : ZMod M).val, hz_mod (v.resPrime.val + r), hmodeq]
    rw [hpow_eq] at hmem_diff
    have hfac : z ^ v.resPrime.val * (z ^ r - 1) ∈ v.asIdeal := by
      have : z ^ v.resPrime.val * (z ^ r - 1) = z ^ v.resPrime.val * z ^ r - z ^ v.resPrime.val := by ring
      rwa [this]
    have hzr_mem : z ^ r - 1 ∈ v.asIdeal := by
      rcases v.isPrime.mem_or_mem hfac with hzp | hzr
      · exfalso
        have h1mem : (1 : 𝓞 E) ∈ v.asIdeal := by
          have : (z ^ v.resPrime.val) ^ M = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz_prim.pow_eq_one, one_pow]
          rw [← this]
          exact Ideal.pow_mem_of_mem v.asIdeal hzp M hM.pos
        exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal h1mem isUnit_one)
      · exact hzr
    let w : 𝓞 E := z ^ r
    have hw_ne1 : w ≠ 1 := fun h1 => by
      have hdvd := hz_prim.dvd_of_pow_eq_one r h1
      have := Nat.le_of_dvd hr_pos hdvd
      omega
    have hw_pow : w ^ M = 1 := by dsimp [w]; rw [← pow_mul, mul_comm, pow_mul, hz_prim.pow_eq_one, one_pow]
    have hgeom : ∑ i ∈ Finset.range M, w ^ i = 0 := by
      have h1 : (∑ i ∈ Finset.range M, w ^ i) * (w - 1) = w ^ M - 1 := geom_sum_mul w M
      rw [hw_pow, sub_self] at h1
      exact (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hw_ne1)
    have hM_mem : (M : 𝓞 E) ∈ v.asIdeal := by
      have hM_eq : (M : 𝓞 E) = ∑ i ∈ Finset.range M, (1 - w ^ i) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          hgeom, sub_zero]
      rw [hM_eq]
      refine Ideal.sum_mem v.asIdeal fun i _ => ?_
      have hdvd : 1 - w ∣ 1 - w ^ i := by
        simpa [one_pow] using sub_dvd_pow_sub_pow (1 : 𝓞 E) w i
      obtain ⟨q, hq⟩ := hdvd
      rw [hq]
      have h1w : 1 - w ∈ v.asIdeal := by
        have : 1 - w = -(w - 1) := by ring
        rw [this]; exact v.asIdeal.neg_mem hzr_mem
      exact v.asIdeal.mul_mem_right q h1w
    have hp_dvd_M : v.resPrime.val ∣ M := (v.natCast_mem M).mp hM_mem
    have hp_dvd1 : v.resPrime.val ∣ 1 := by
      rw [← Nat.coprime_iff_gcd_eq_one.mp hcop]
      exact Nat.dvd_gcd dvd_rfl hp_dvd_M
    exact v.resPrime.property.not_dvd_one hp_dvd1
  -- Step 5: Identify the fixed field of `(⊥ × ⊤).comap e` with `E₀` and invoke `chebotarev_of_product_decomp`
  have hsub_eq : (((⊥ : Subgroup Gal(E₀/ℚ)).prod (⊤ : Subgroup (ZMod M)ˣ)).comap e.toMonoidHom) =
      E₀.fixingSubgroup := by
    ext g
    simp only [Subgroup.mem_comap, Subgroup.mem_prod, Subgroup.mem_bot, Subgroup.mem_top, and_true]
    change g.restrictNormal E₀ = 1 ↔ ∀ x : E₀, g (x : E) = (x : E)
    constructor
    · intro h1 x
      have hc := AlgEquiv.restrictNormal_commutes g E₀ x
      rw [h1, AlgEquiv.one_apply] at hc
      exact hc.symm
    · intro hfix
      ext x
      have hc : ((g.restrictNormal E₀) x : E) = g (x : E) :=
        AlgEquiv.restrictNormal_commutes g E₀ x
      rw [hfix x] at hc
      exact hc
  have hfix_eq : IntermediateField.fixedField
      (((⊥ : Subgroup Gal(E₀/ℚ)).prod (⊤ : Subgroup (ZMod M)ˣ)).comap e.toMonoidHom) = E₀ := by
    rw [hsub_eq]
    exact IsGalois.fixedField_fixingSubgroup E₀
  have h_unram' : M = 1 ∨ ¬ (M : ℤ) ∣ NumberField.discr
      (IntermediateField.fixedField
        (((⊥ : Subgroup Gal(E₀/ℚ)).prod (⊤ : Subgroup (ZMod M)ˣ)).comap e.toMonoidHom)) := by
    right
    rw [hfix_eq]
    exact h_unram
  exact chebotarev_of_product_decomp E hE₀ (Or.inr hM) e h_frob h_unram'

end MainTheorems

end TwoBand.Volume
