import TwoBand.Core.NestedBands
import TwoBand.Core.MetricAndFlags
import TwoBand.Core.BaseField
import OAI.NumberTheory.Beal.Jets.FontaineBase
import OAI.NumberTheory.Beal.Jets.FontaineDual

/-!
# Core · `TwoBandSpec`: Complete Problem Specification for the Two-Band Spectral Machine

Packages all problem-specific arithmetic and local data needed to drive the generic
two-band spectral machine (`PresentedFrame` + calibrated graph assembly):
- `base : RationalBaseField` (a finite Galois subfield `K₀ ⊆ ℂ` with rational Galois group and
  nontrivial complex conjugation),
- `bands : NestedTwoBand` (nested intervals `0 < a₁ ≤ a₂ ≤ b₂ ≤ b₁`),
- `L_mat : Matrix (Fin 2) (Fin 2) ℝ` with `L_mat.det = 1` (Hermitian archimedean metric),
- `markP : Fin 2 → base.K₀` with `markP ≠ 0` (marked projective point),
- local data `placeFlag`, `placeWeight`, `placeC`, `placeD` over all finite places `v : FinPlace K₀`,
- a finite prime set `badPrimes : Finset Nat.Primes` outside which weights/contacts/derivatives
  vanish and flags agree with the canonical coordinate flags,
- local contact and Fontaine derivative bounds, and
- global half-mass stability (`halfMassStable`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Core

open scoped BigOperators Classical Matrix Real
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open TwoBand.Height

/-- Complete problem specification for the generic two-band spectral machine. -/
structure TwoBandSpec where
  /-- Rational-Galois base number field `K₀ ⊆ ℂ` with complex conjugation. -/
  base : RationalBaseField
  /-- Nested two-band profile `0 < a₁ ≤ a₂ ≤ b₂ ≤ b₁`. -/
  bands : NestedTwoBand
  /-- Determinant-1 real `2 × 2` Hermitian metric factor `L`. -/
  L_mat : Matrix (Fin 2) (Fin 2) ℝ
  hL_det : L_mat.det = 1
  /-- Nonzero marked projective point `P ∈ K₀²`. -/
  markP : Fin 2 → base.K₀
  hmarkP_ne : markP ≠ 0
  /-- Local unimodular integer flag at each finite place `v` of `K₀`. -/
  placeFlag : FinPlace base.K₀ → UnimodFlag
  /-- Nonnegative local flag weight `w_v` at each finite place `v` of `K₀`. -/
  placeWeight : FinPlace base.K₀ → ℝ
  /-- Nonnegative local contact lower bound `c_v` at each finite place `v` of `K₀`. -/
  placeC : FinPlace base.K₀ → ℝ
  /-- Local Fontaine derivative lower bound `d_v` at each finite place `v` of `K₀`. -/
  placeD : FinPlace base.K₀ → ℝ
  /-- Finite set of primes outside which local weights, contacts, and derivatives vanish and
  `placeFlag` agrees with the canonical coordinate flags. -/
  badPrimes : Finset Nat.Primes
  hplaceWeight_nonneg : ∀ v : FinPlace base.K₀, 0 ≤ placeWeight v
  hplaceC_nonneg : ∀ v : FinPlace base.K₀, 0 ≤ placeC v
  hplaceSlope_pivot_ne : ∀ v : FinPlace base.K₀, (placeFlag v).pivot markP ≠ 0
  hplaceSlope_integral : ∀ v : FinPlace base.K₀, v.abv ((placeFlag v).slope markP) ≤ 1
  hplaceSlope_contact : ∀ v : FinPlace base.K₀,
    (placeFlag v).slope markP = 0 ∨
      placeC v ≤ -Real.log (v.abv ((placeFlag v).slope markP))
  hplaceD_le_val_D : ∀ {p : Nat.Primes} (F : Fontaine p) (v : FinPlace base.K₀),
    v.resPrime = p → ∀ (σ : base.K₀ →+* ℂ_[p]), (∀ x, ‖σ x‖ = v.abv x) →
      F.D (σ ((placeFlag v).slope markP)) = 0 ∨
        placeD v ≤ TwoBand.Height.νR (F.D (σ ((placeFlag v).slope markP)))
  hplaceWeight_outside : ∀ v : FinPlace base.K₀, v.resPrime ∉ badPrimes → placeWeight v = 0
  hplaceC_outside : ∀ v : FinPlace base.K₀, v.resPrime ∉ badPrimes → placeC v = 0
  hplaceD_outside : ∀ v : FinPlace base.K₀, v.resPrime ∉ badPrimes → placeD v = 0
  hplaceFlag_outside : ∀ v : FinPlace base.K₀, v.resPrime ∉ badPrimes →
    placeFlag v = if v.abv (markP 1) ≤ v.abv (markP 0) then coordFlag0 else coordFlag1
  /-- Global half-mass stability on `K₀`: for every nonzero line `z ∈ K₀²`,
  the total flag weight aligned with `z` plus `bands.markMass` is at most
  half of the total flag weight. -/
  halfMassStable : ∀ z : Fin 2 → base.K₀, z ≠ 0 →
    (∑ᶠ w : FinPlace base.K₀,
      if (placeFlag w).cross z = 0 then w.place.weight * placeWeight w else 0) +
      bands.markMass ≤
      (∑ᶠ w : FinPlace base.K₀, w.place.weight * placeWeight w) / 2

namespace TwoBandSpec

variable (S : TwoBandSpec)

/-- Canonical isometric embedding `S.base.K₀ →+* ℂ_[v.resPrime]` at any finite place `v`. -/
def placeEmbCp (v : FinPlace S.base.K₀) : S.base.K₀ →+* ℂ_[v.resPrime] :=
  (algebraMap (PadicAlgCl v.resPrime.val) ℂ_[v.resPrime]).comp v.embedding

lemma norm_placeEmbCp (v : FinPlace S.base.K₀) (x : S.base.K₀) :
    ‖S.placeEmbCp v x‖ = v.abv x := by
  unfold placeEmbCp
  rw [RingHom.comp_apply, ← PadicComplex.coe_eq, PadicComplex.norm_extends v.resPrime.val,
    FinPlace.norm_embedding]

/-- Integrated two-band local contribution
`W_v = B₁(c_v, w_v; [a₁, a₂)) + B₂(c_v, d_v, w_v; [a₂, b₂)) + B₁(c_v, w_v; [b₂, b₁))`. -/
def placeW (v : FinPlace S.base.K₀) : ℝ :=
  TwoBand.Height.B₁ (S.placeC v) (S.placeWeight v) S.bands.a₁ S.bands.a₂ +
  TwoBand.Height.B₂ (S.placeC v) (S.placeD v) (S.placeWeight v) S.bands.a₂ S.bands.b₂ +
  TwoBand.Height.B₁ (S.placeC v) (S.placeWeight v) S.bands.b₂ S.bands.b₁

/-- Net local spectral term `W_v - w_v * hMetric(L, α_v)` at finite place `v`. -/
def placeNet (v : FinPlace S.base.K₀) : ℝ :=
  S.placeW v - S.placeWeight v * hMetric S.L_mat ((S.placeFlag v).alphaK S.base.K₀)

/-- Outside `S.badPrimes`, the integrated local contribution `placeW` vanishes. -/
lemma placeW_eq_zero_of_not_mem_badPrimes {v : FinPlace S.base.K₀}
    (hv : v.resPrime ∉ S.badPrimes) : S.placeW v = 0 := by
  unfold placeW
  rw [S.hplaceC_outside v hv, S.hplaceWeight_outside v hv, S.hplaceD_outside v hv,
    TwoBand.Height.B₁_zero_weight le_rfl, TwoBand.Height.B₁_zero_weight le_rfl,
    TwoBand.Height.B₂_zero_weight le_rfl le_rfl]
  ring

/-- Outside `S.badPrimes`, the net local spectral term `placeNet` vanishes. -/
lemma placeNet_eq_zero_of_not_mem_badPrimes {v : FinPlace S.base.K₀}
    (hv : v.resPrime ∉ S.badPrimes) : S.placeNet v = 0 := by
  unfold placeNet
  rw [S.placeW_eq_zero_of_not_mem_badPrimes hv, S.hplaceWeight_outside v hv]
  ring

/-- The weighted `placeWeight` function has finite support on `FinPlace S.base.K₀`. -/
lemma hasFiniteSupport_placeWeight :
    Function.HasFiniteSupport (fun v : FinPlace S.base.K₀ => v.place.weight * S.placeWeight v) := by
  let V : Finset (FinPlace S.base.K₀) := S.badPrimes.biUnion (fun p => pPlaces S.base.K₀ p.val)
  refine V.finite_toSet.subset fun v hv => ?_
  simp only [Function.mem_support, ne_eq] at hv
  have hw_ne : S.placeWeight v ≠ 0 := fun h0 => hv (by rw [h0, mul_zero])
  have hp_mem : v.resPrime ∈ S.badPrimes := by
    by_contra hnot
    exact hw_ne (S.hplaceWeight_outside v hnot)
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v.resPrime, hp_mem, mem_pPlaces.mpr rfl⟩)

/-- The weighted `placeNet` function has finite support on `FinPlace S.base.K₀`. -/
lemma hasFiniteSupport_placeNet :
    Function.HasFiniteSupport (fun v : FinPlace S.base.K₀ => v.place.weight * S.placeNet v) := by
  let V : Finset (FinPlace S.base.K₀) := S.badPrimes.biUnion (fun p => pPlaces S.base.K₀ p.val)
  refine V.finite_toSet.subset fun v hv => ?_
  simp only [Function.mem_support, ne_eq] at hv
  have hnet_ne : S.placeNet v ≠ 0 := fun h0 => hv (by rw [h0, mul_zero])
  have hp_mem : v.resPrime ∈ S.badPrimes := by
    by_contra hnot
    exact hnet_ne (S.placeNet_eq_zero_of_not_mem_badPrimes hnot)
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v.resPrime, hp_mem, mem_pPlaces.mpr rfl⟩)

/-- The aligned weighted flag mass has finite support for every vector `z`. -/
lemma hasFiniteSupport_alignedFlagWeight (z : Fin 2 → S.base.K₀) :
    Function.HasFiniteSupport (fun w : FinPlace S.base.K₀ =>
      if (S.placeFlag w).cross z = 0 then w.place.weight * S.placeWeight w else 0) :=
  S.hasFiniteSupport_placeWeight.subset fun w hw => by
    simp only [Function.mem_support, ne_eq] at hw ⊢
    intro h0
    apply hw
    split_ifs <;> simp [h0]

/-- Consequence of `halfMassStable`: `S.bands.markMass` is at most half the total flag weight. -/
lemma markMass_le_half_totalFlagWeight :
    S.bands.markMass ≤ (∑ᶠ w : FinPlace S.base.K₀, w.place.weight * S.placeWeight w) / 2 := by
  let z₀ : Fin 2 → S.base.K₀ := ![1, 0]
  have hz₀ : z₀ ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hstab := S.halfMassStable z₀ hz₀
  have hnn : 0 ≤ ∑ᶠ w : FinPlace S.base.K₀,
      if (S.placeFlag w).cross z₀ = 0 then w.place.weight * S.placeWeight w else 0 := by
    refine finsum_nonneg fun w => ?_
    split_ifs
    · exact mul_nonneg w.place.weight_pos.le (S.hplaceWeight_nonneg w)
    · exact le_rfl
  linarith

/-- Direct bridge from `S.placeW v` to the Fontaine isolated-layer integrals in `LocalLayers.lean`
(`lem_E1layers_order1_integral_ge` and `lem_E1layers_order2_integral_ge` at slot `s = 0`). -/
theorem placeW_le_isolated_layer_sum (v : FinPlace S.base.K₀) (F : Fontaine v.resPrime) :
    S.placeW v ≤
      (∫ u in S.bands.a₁..S.bands.a₂,
        TwoBand.Height.realWeightedPivotSum F
          (TwoBand.Height.isolatedMarkSystem F (S.placeEmbCp v) 0 1 (by omega)
            ((S.placeFlag v).slope S.markP))
          ![u * S.placeWeight v / 2, -(u * S.placeWeight v / 2)] / u ^ 2) +
      (∫ u in S.bands.a₂..S.bands.b₂,
        TwoBand.Height.realWeightedPivotSum F
          (TwoBand.Height.isolatedMarkSystem F (S.placeEmbCp v) 0 2 (by omega)
            ((S.placeFlag v).slope S.markP))
          ![u * S.placeWeight v / 2, -(u * S.placeWeight v / 2)] / u ^ 2) +
      (∫ u in S.bands.b₂..S.bands.b₁,
        TwoBand.Height.realWeightedPivotSum F
          (TwoBand.Height.isolatedMarkSystem F (S.placeEmbCp v) 0 1 (by omega)
            ((S.placeFlag v).slope S.markP))
          ![u * S.placeWeight v / 2, -(u * S.placeWeight v / 2)] / u ^ 2) := by
  unfold placeW
  set σ := S.placeEmbCp v
  set t := (S.placeFlag v).slope S.markP
  have ht_norm : ‖σ t‖ ≤ 1 := by rw [S.norm_placeEmbCp]; exact S.hplaceSlope_integral v
  have hc : σ t = 0 ∨ S.placeC v ≤ TwoBand.Height.νR (σ t) := by
    rcases S.hplaceSlope_contact v with ht0 | hcle
    · exact Or.inl (by dsimp [t]; rw [ht0, map_zero])
    · refine Or.inr ?_
      unfold TwoBand.Height.νR
      rwa [S.norm_placeEmbCp]
  have hd : F.D (σ t) = 0 ∨ S.placeD v ≤ TwoBand.Height.νR (F.D (σ t)) :=
    S.hplaceD_le_val_D F v rfl σ (S.norm_placeEmbCp v)
  have h1 := TwoBand.Height.lem_E1layers_order1_integral_ge F σ 0 hc
    (w := S.placeWeight v) (a := S.bands.a₁) (b := S.bands.a₂) S.bands.ha₁ S.bands.h12
  have h2 := TwoBand.Height.lem_E1layers_order2_integral_ge F σ 0 ht_norm hc hd
    (w := S.placeWeight v) (a := S.bands.a₂) (b := S.bands.b₂) S.bands.ha₂ S.bands.h22
  have h3 := TwoBand.Height.lem_E1layers_order1_integral_ge F σ 0 hc
    (w := S.placeWeight v) (a := S.bands.b₂) (b := S.bands.b₁) S.bands.hb₂ S.bands.h21
  simp only [zpow_zero, one_mul] at h1 h2 h3
  linarith

end TwoBandSpec

end TwoBand.Core
