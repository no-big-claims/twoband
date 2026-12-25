import TwoBand.Jets.TruncWittScale
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# M1.4a · Contacts, Local Volumes, Pivots, and Truncated Colengths (`spectral-main.tex` §6.6–6.7)

Establishes the algebraic local-volume calculus over `S = (fontaineModel p).R K`:
* Slot parameters `etaSlot`, regularity `etaSlot_mem_nonZeroDivisors`, kernel characterization
  `evOC_eq_zero_iff_etaSlot_dvd`, and distinct-slot nonvanishing `evOC_etaSlot_ne_zero`.
* Pair contacts `slotContact` (`eq:B1contact`) and `pairContactSum` (`eq:B6contact`).
* Local volume map `localVolMap` (`def:B6volume`, `eq:B6map`) and iterative pivot elimination
  (`lem:B3 (a)`): free rank-`r` kernels over `S`, exact discounted pivot sum `localColengthVal`,
  and exact equality with `wlen (coker (localVolMap req z))`.
* Depth bound `eq:B6depth`, finite-energy truncation `eq:B6trunc`, common shift rule,
  Lipschitz continuity, and unique real-shift extension `localColength` (`def:B6volume`).
* Scalar input identity `localColength_scalar_eq_pairContactSum` (`D_v = C_v(q)`).
* Filtration-preserving row change (`lem:B3 (b)`), row scaling, and global multiplier scaling.
* Block separation (`lem:B3 (c)`, `eq:B6split`) for block-triangular rows with large shift gaps.
* Finite-depth truncated colength `truncColength` (`eq:B6finite`) for arbitrary (possibly dependent)
  row lists, joint Lipschitz continuity, and stabilization (`eq:B6threshold`, `eq:B6stable`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Jets

open scoped Classical BigOperators TensorProduct OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith NumberField

section SlotPrimitives

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

local instance : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun hu => by
    have h1 : ‖((p.val : OC p) : ℂ_[p])‖ = 1 := Local.isUnit_iff_norm.mp hu
    have h2 : ((p.val : OC p) : ℂ_[p]) = (p.val : ℂ_[p]) := map_natCast (OC p).subtype p.val
    rw [h2] at h1
    exact (Local.norm_p_lt_one p.val ℂ_[p]).ne h1⟩

/-- Abbreviate the coefficient ring `S = A_inf ⊗ 𝓞_K` of `fontaineModel p`. -/
abbrev SCoef (p : Nat.Primes) (K : Type) [Field K] [NumberField K] :=
  (fontaineModel p).R K

/-- Aligned slot index `τ = (s, σ)` with nonnegative shift `s : ℕ` and branch `σ : K →+* ℂ_[p]`. -/
abbrev AlignedSlot (p : Nat.Primes) (K : Type) [Field K] [NumberField K] :=
  ℕ × Fontaine.Branch p K

/-- The regular generator `ξ_τ ∈ S` of `ker (evOC τ.1 τ.2)`. -/
def etaSlot (τ : AlignedSlot p K) : SCoef p K :=
  ((fontaineModel p).factor K τ.1).choose τ.2

lemma ev_etaSlot (τ : AlignedSlot p K) :
    (fontaineModel p).ev τ.1 τ.2 (etaSlot (p := p) (K := K) τ) = 0 :=
  ((fontaineModel p).factor K τ.1).choose_spec.2 τ.2

lemma evOC_etaSlot (τ : AlignedSlot p K) :
    evOC (p := p) (K := K) τ.1 τ.2 (etaSlot (p := p) (K := K) τ) = 0 :=
  Subtype.ext (ev_etaSlot τ)

lemma etaSlot_dvd_xi (τ : AlignedSlot p K) :
    etaSlot (p := p) (K := K) τ ∣ (fontaineModel p).xi K τ.1 := by
  rw [((fontaineModel p).factor K τ.1).choose_spec.1]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ τ.2)

lemma etaSlot_mem_nonZeroDivisors (τ : AlignedSlot p K) :
    etaSlot (p := p) (K := K) τ ∈ nonZeroDivisors (SCoef p K) := by
  obtain ⟨c, hc⟩ := etaSlot_dvd_xi (p := p) (K := K) τ
  have hreg := (fontaineModel p).xi_regular K τ.1
  rw [hc, mul_mem_nonZeroDivisors] at hreg
  exact hreg.1

lemma etaSlot_pow_mem_nonZeroDivisors (τ : AlignedSlot p K) (k : ℕ) :
    etaSlot (p := p) (K := K) τ ^ k ∈ nonZeroDivisors (SCoef p K) :=
  Submonoid.pow_mem (nonZeroDivisors (SCoef p K)) (etaSlot_mem_nonZeroDivisors τ) k

lemma evOC_eq_zero_iff_etaSlot_dvd (τ : AlignedSlot p K) (x : SCoef p K) :
    evOC (p := p) (K := K) τ.1 τ.2 x = 0 ↔ etaSlot (p := p) (K := K) τ ∣ x := by
  unfold etaSlot
  rw [← fontaine_ev_eq_zero_iff (fontaineModel p) τ.1 τ.2 x]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- Distinct aligned slots have nonzero evaluation of each other's kernel generator. -/
lemma evOC_etaSlot_ne_zero {τ₁ τ₂ : AlignedSlot p K} (hne : τ₁ ≠ τ₂) :
    evOC (p := p) (K := K) τ₂.1 τ₂.2 (etaSlot (p := p) (K := K) τ₁) ≠ 0 := by
  intro h
  have h0 : (fontaineModel p).ev τ₂.1 τ₂.2 (etaSlot (p := p) (K := K) τ₁) = 0 :=
    congrArg Subtype.val h
  have hvan : ∀ x : SCoef p K, etaSlot (p := p) (K := K) τ₁ ∣ x →
      (fontaineModel p).ev τ₂.1 τ₂.2 x = 0 := by
    rintro x ⟨c, rfl⟩
    rw [map_mul, h0, zero_mul]
  by_cases hs : τ₁.1 = τ₂.1
  · apply hne
    refine Prod.ext hs ?_
    apply Fontaine.branch_ext
    intro x
    have htest : etaSlot (p := p) (K := K) τ₁ ∣ (fontaineModel p).test τ₁.1 τ₁.2 x :=
      (fontaine_ev_eq_zero_iff (fontaineModel p) τ₁.1 τ₁.2 _).mp
        ((fontaineModel p).ev_test_self τ₁.1 τ₁.2 x)
    have hsub := hvan _ htest
    rw [← hs, (fontaineModel p).ev_test] at hsub
    exact (sub_eq_zero.mp hsub).symm
  · have hxi := hvan _ (etaSlot_dvd_xi (p := p) (K := K) τ₁)
    rw [Fontaine.xi, (fontaineModel p).ev_incl] at hxi
    exact (fontaineModel p).atShift_ξ_ne (Ne.symm hs) hxi

/-- Discounted contact `c(τ₁, τ₂) = p^{-s₂} ν(θ_{τ₂}(ξ_{τ₁}))` between two aligned slots (`eq:B1contact`). -/
def slotContact (τ₁ τ₂ : AlignedSlot p K) : ℝ :=
  if τ₁ = τ₂ then 0
  else ((p.val : ℝ) ^ τ₂.1)⁻¹ * (valDomainOC p).val (evOC (p := p) (K := K) τ₂.1 τ₂.2 (etaSlot τ₁))

lemma slotContact_nonneg (τ₁ τ₂ : AlignedSlot p K) : 0 ≤ slotContact (p := p) (K := K) τ₁ τ₂ := by
  unfold slotContact
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
      ((valDomainOC p).val_nonneg _)

@[simp] lemma slotContact_self (τ : AlignedSlot p K) : slotContact (p := p) (K := K) τ τ = 0 := by
  simp [slotContact]

/-- Unordered pair contact sum for an indexed list of slots and weights (`eq:B6contact`). -/
def pairContactSum {α : Type*} [Fintype α] [LinearOrder α]
    (τ : α → AlignedSlot p K) (q : α → ℝ) : ℝ :=
  ∑ a : α, ∑ b ∈ Finset.univ.filter (fun b : α => b < a),
    q a * q b * slotContact (p := p) (K := K) (τ b) (τ a)

lemma pairContactSum_nonneg {α : Type*} [Fintype α] [LinearOrder α]
    (τ : α → AlignedSlot p K) {q : α → ℝ} (hq : ∀ a, 0 ≤ q a) :
    0 ≤ pairContactSum (p := p) (K := K) τ q :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hq a) (hq b)) (slotContact_nonneg _ _)

/-- The value group `Γ_p = {val z | z : V0 p, z ≠ 0} ⊆ ℝ≥0`. -/
def ValGroupV0 (p : Nat.Primes) : Set ℝ :=
  {x : ℝ | ∃ z : V0 p, z ≠ 0 ∧ (valDomainV0 p).val z = x}

lemma zero_mem_valGroupV0 : (0 : ℝ) ∈ ValGroupV0 p :=
  ⟨1, one_ne_zero, (valDomainV0 p).val_one⟩

lemma valGroupV0_nonneg {x : ℝ} (hx : x ∈ ValGroupV0 p) : 0 ≤ x := by
  obtain ⟨z, _, rfl⟩ := hx
  exact (valDomainV0 p).val_nonneg z

lemma valGroupV0_add {x y : ℝ} (hx : x ∈ ValGroupV0 p) (hy : y ∈ ValGroupV0 p) :
    x + y ∈ ValGroupV0 p := by
  obtain ⟨z₁, hz₁, rfl⟩ := hx
  obtain ⟨z₂, hz₂, rfl⟩ := hy
  exact ⟨z₁ * z₂, mul_ne_zero hz₁ hz₂, (valDomainV0 p).val_mul hz₁ hz₂⟩

private lemma val_pow_eq {V : Type*} [CommRing V] [IsDomain V] (D : ValDomain V)
    {x : V} (hx : x ≠ 0) (m : ℕ) : D.val (x ^ m) = (m : ℝ) * D.val x := by
  induction m with
  | zero => simp [D.val_one]
  | succ m ih =>
    rw [pow_succ, D.val_mul (pow_ne_zero m hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

private lemma oc_p_ne_zero : (p.val : OC p) ≠ 0 := by
  intro h0
  have h1 : ((p.val : OC p) : ℂ_[p]) = 0 := congrArg Subtype.val h0
  have h2 : ((p.val : OC p) : ℂ_[p]) = (p.val : ℂ_[p]) := map_natCast (OC p).subtype p.val
  rw [h2] at h1
  exact (Nat.cast_ne_zero.mpr p.prop.ne_zero) h1

private lemma valDomainOC_p : (valDomainOC p).val (p.val : OC p) = Real.log p.val := by
  have hp_ne := oc_p_ne_zero (p := p)
  have h2 : ((p.val : OC p) : ℂ_[p]) = (p.val : ℂ_[p]) := map_natCast (OC p).subtype p.val
  change (if (p.val : OC p) = 0 then 0 else -Real.log ‖((p.val : OC p) : ℂ_[p])‖) = Real.log p.val
  rw [ite_eq_right_iff.mpr (fun h => absurd h hp_ne), h2, Local.norm_p p.val ℂ_[p],
    Real.log_inv, neg_neg]

/-- Existence of a `z ∈ V0 p` with `val z = m / p^k * log p` for any `m, k : ℕ`. -/
lemma exists_v0_val_dyadic (m k : ℕ) :
    ∃ z : V0 p, z ≠ 0 ∧ (valDomainV0 p).val z = (m : ℝ) * ((p.val : ℝ) ^ k)⁻¹ * Real.log p.val := by
  have h1 : ∃ u : V0 p, u ≠ 0 ∧ (valDomainV0 p).val u = Real.log p.val := by
    obtain ⟨u, hu⟩ := atShiftOC_surjective_teich p 0 (p.val : OC p)
    have hp_ne := oc_p_ne_zero (p := p)
    have hu_ne : u ≠ 0 := by
      rintro rfl
      rw [WittVector.teichmuller_zero, map_zero] at hu
      exact hp_ne hu.symm
    have hval := (val_v0_of_atShiftOC_teich p hp_ne hu).2
    rw [pow_zero, inv_one, one_mul, valDomainOC_p (p := p)] at hval
    exact ⟨u, hu_ne, hval⟩
  obtain ⟨u, hu_ne, hu_val⟩ := h1
  have hu_untilt_ne : u.untilt ≠ 0 := by
    intro h0
    have hval0 : (valDomainV0 p).val u = 0 := by
      change (if u = 0 then 0 else -Real.log ‖(u.untilt : ℂ_[p])‖) = 0
      rw [ite_eq_right_iff.mpr (fun h => absurd h hu_ne), h0]; simp
    have hlog_pos : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.prop.one_lt)
    linarith
  obtain ⟨w, hw⟩ := atShiftOC_surjective_teich p k u.untilt
  have hw_ne : w ≠ 0 := by
    rintro rfl
    rw [WittVector.teichmuller_zero, map_zero] at hw
    exact hu_untilt_ne hw.symm
  have hw_val : (valDomainV0 p).val w = ((p.val : ℝ) ^ k)⁻¹ * Real.log p.val := by
    have h2 := (val_v0_of_atShiftOC_teich p hu_untilt_ne hw).2
    have h3 : (valDomainOC p).val u.untilt = (valDomainV0 p).val u := by
      change (if u.untilt = 0 then 0 else -Real.log ‖(u.untilt : ℂ_[p])‖) =
        (if u = 0 then 0 else -Real.log ‖(u.untilt : ℂ_[p])‖)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hu_untilt_ne),
        ite_eq_right_iff.mpr (fun h => absurd h hu_ne)]
    rw [h3, hu_val] at h2
    exact h2
  refine ⟨w ^ m, pow_ne_zero m hw_ne, ?_⟩
  rw [val_pow_eq (valDomainV0 p) hw_ne m, hw_val, mul_assoc]

/-- Density of `ValGroupV0 p` in `[0, ∞)`: for any `x ≥ 0` and `ε > 0`, there exists
`y ∈ ValGroupV0 p` with `x ≤ y < x + ε` (and also `x - ε < y ≤ x` if `0 < x`). -/
lemma exists_valGroupV0_between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ z : V0 p, z ≠ 0 ∧ a ≤ (valDomainV0 p).val z ∧ (valDomainV0 p).val z < b := by
  have hlog : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.prop.one_lt)
  have hgap : 0 < b - a := sub_pos.mpr hab
  have htend : Filter.Tendsto (fun k : ℕ => ((p.val : ℝ) ^ k)⁻¹ * Real.log p.val)
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun k : ℕ => (p.val : ℝ) ^ k) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast p.prop.one_lt)
    simpa using (tendsto_inv_atTop_zero.comp hpow).mul_const (Real.log p.val)
  obtain ⟨k, hk⟩ := (htend.eventually (Iio_mem_nhds hgap)).exists
  set step := ((p.val : ℝ) ^ k)⁻¹ * Real.log p.val
  have hstep_pos : 0 < step :=
    mul_pos (inv_pos.mpr (pow_pos (by exact_mod_cast p.prop.pos) k)) hlog
  let m : ℕ := Nat.ceil (a / step)
  obtain ⟨z, hz, hval⟩ := exists_v0_val_dyadic (p := p) m k
  refine ⟨z, hz, ?_, ?_⟩
  · rw [hval, mul_assoc]
    have h1 : a / step ≤ (m : ℝ) := Nat.le_ceil (a / step)
    exact (div_le_iff₀ hstep_pos).mp h1 |> fun h => by linarith
  · rw [hval, mul_assoc]
    have h2 : (m : ℝ) < a / step + 1 := Nat.ceil_lt_add_one (div_nonneg ha hstep_pos.le)
    have h3 : (m : ℝ) * step < (a / step + 1) * step := mul_lt_mul_of_pos_right h2 hstep_pos
    rw [add_mul, div_mul_cancel₀ _ hstep_pos.ne', one_mul] at h3
    linarith

lemma exists_valGroupV0_ge (x : ℝ) :
    ∃ z : V0 p, z ≠ 0 ∧ x ≤ (valDomainV0 p).val z := by
  obtain ⟨z, hz, h1, _⟩ := exists_valGroupV0_between (p := p) (le_max_left 0 x)
    (lt_add_one (max 0 x))
  exact ⟨z, hz, (le_max_right 0 x).trans h1⟩

end SlotPrimitives

/-! ## Iterative Pivot Elimination on Free Rank-`r` `S`-Submodules (`lem:B3 (a)`) -/

section PivotEngine

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

local instance : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun hu => by
    have h1 : ‖((p.val : OC p) : ℂ_[p])‖ = 1 := Local.isUnit_iff_norm.mp hu
    have h2 : ((p.val : OC p) : ℂ_[p]) = (p.val : ℂ_[p]) := map_natCast (OC p).subtype p.val
    rw [h2] at h1
    exact (Local.norm_p_lt_one p.val ℂ_[p]).ne h1⟩

/-- Clean pivot step lemma over `S = SCoef p K` (`lem:B3 (a)`). -/
lemma pivotStep_free {r : ℕ} (τ : AlignedSlot p K)
    (B : Fin r → (Fin r → SCoef p K))
    (hB : LinearIndependent (SCoef p K) B)
    (φ : (Fin r → SCoef p K) →ₗ[SCoef p K] SCoef p K)
    (hφ : ∃ k : Fin r, evOC (p := p) (K := K) τ.1 τ.2 (φ (B k)) ≠ 0) :
    ∃ (B' : Fin r → (Fin r → SCoef p K)) (g : OC p),
      LinearIndependent (SCoef p K) B' ∧
      g ≠ 0 ∧
      (∀ v : Fin r → SCoef p K,
        v ∈ Submodule.span (SCoef p K) (Set.range B') ↔
          v ∈ Submodule.span (SCoef p K) (Set.range B) ∧
          evOC (p := p) (K := K) τ.1 τ.2 (φ v) = 0) ∧
      (∀ y : OC p,
        (∃ v ∈ Submodule.span (SCoef p K) (Set.range B),
          evOC (p := p) (K := K) τ.1 τ.2 (φ v) = y) ↔ g ∣ y) := by
  let ev := evOC (p := p) (K := K) τ.1 τ.2
  let ξ := etaSlot (p := p) (K := K) τ
  have hξ_reg := etaSlot_mem_nonZeroDivisors (p := p) (K := K) τ
  -- Choose `k*` with minimal valuation among nonzero `ev (φ (B k))`.
  let S_nz : Finset (Fin r) := Finset.univ.filter fun k => ev (φ (B k)) ≠ 0
  have hSnz : S_nz.Nonempty := by
    obtain ⟨k, hk⟩ := hφ
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  obtain ⟨kstar, hkstar_mem, hkstar_min⟩ :=
    Finset.exists_min_image S_nz (fun k => (valDomainOC p).val (ev (φ (B k)))) hSnz
  have hg_ne : ev (φ (B kstar)) ≠ 0 := (Finset.mem_filter.mp hkstar_mem).2
  set g : OC p := ev (φ (B kstar))
  -- For every `k : Fin r`, `g ∣ ev (φ (B k))`, so lift ratios `c k ∈ OC p` to `a k ∈ S`.
  have hdvd : ∀ k : Fin r, g ∣ ev (φ (B k)) := fun k => by
    by_cases hk : ev (φ (B k)) = 0
    · exact hk ▸ dvd_zero g
    · exact (valDomainOC p).dvd_of_val_le hg_ne
        (Or.inr (hkstar_min k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)))
  choose c hc using hdvd
  choose a ha using fun k : Fin r => evOC_surjective (p := p) (K := K) τ.1 τ.2 (c k)
  -- Define the transformed basis `B'`: multiply `B kstar` by `ξ`, eliminate `B k` for `k ≠ kstar`.
  let B' : Fin r → (Fin r → SCoef p K) := fun k =>
    if k = kstar then ξ • B kstar else B k - a k • B kstar
  have hB'_in_span : ∀ k, B' k ∈ Submodule.span (SCoef p K) (Set.range B) := fun k => by
    dsimp only [B']
    split_ifs
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨kstar, rfl⟩)
    · exact Submodule.sub_mem _ (Submodule.subset_span ⟨k, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨kstar, rfl⟩))
  have hB'_ker : ∀ k, ev (φ (B' k)) = 0 := fun k => by
    dsimp only [B']
    split_ifs with hkk
    · rw [map_smul, smul_eq_mul, map_mul, evOC_etaSlot, zero_mul]
    · rw [map_sub, map_smul, smul_eq_mul, map_sub, map_mul, ha k, hc k, mul_comm, sub_self]
  -- 1. Linear independence of `B'`.
  have hB'_indep : LinearIndependent (SCoef p K) B' := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum
    -- Rewrite `∑ k, coeff k • B' k = 0` in the `B` basis.
    have hB_sum : ∑ k : Fin r,
        (if k = kstar then coeff kstar * ξ - ∑ j ∈ Finset.univ.erase kstar, coeff j * a j
         else coeff k) • B k = 0 := by
      rw [← hsum]
      calc
        ∑ k : Fin r,
            (if k = kstar then coeff kstar * ξ - ∑ j ∈ Finset.univ.erase kstar, coeff j * a j
             else coeff k) • B k
          = (coeff kstar * ξ - ∑ j ∈ Finset.univ.erase kstar, coeff j * a j) • B kstar +
            ∑ j ∈ Finset.univ.erase kstar, coeff j • B j := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kstar)]
              congr 1
              · simp
              · exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
        _ = coeff kstar • (ξ • B kstar) +
            ∑ j ∈ Finset.univ.erase kstar, coeff j • (B j - a j • B kstar) := by
              simp only [sub_smul, mul_smul, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
              abel
        _ = ∑ k : Fin r, coeff k • B' k := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kstar)]
              congr 1
              · simp [B']
              · exact Finset.sum_congr rfl fun j hj => by simp [B', (Finset.mem_erase.mp hj).1]
    have hcoeff := Fintype.linearIndependent_iff.mp hB _ hB_sum
    have hne_zero : ∀ k : Fin r, k ≠ kstar → coeff k = 0 := fun k hk => by
      simpa [hk] using hcoeff k
    intro k
    by_cases hkk : k = kstar
    · subst hkk
      have hk0 := hcoeff k
      simp only [↓reduceIte] at hk0
      have herase : ∑ j ∈ Finset.univ.erase k, coeff j * a j = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hne_zero j (Finset.mem_erase.mp hj).1, zero_mul]
      rw [herase, sub_zero] at hk0
      exact (mul_cancel_right_mem_nonZeroDivisors hξ_reg).mp (by simpa using hk0)
    · exact hne_zero k hkk
  -- 2. Kernel characterization.
  have hspan_eq : ∀ v, v ∈ Submodule.span (SCoef p K) (Set.range B') ↔
      v ∈ Submodule.span (SCoef p K) (Set.range B) ∧ ev (φ v) = 0 := by
    intro v
    constructor
    · intro hv
      refine ⟨Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hB'_in_span k) hv, ?_⟩
      refine Submodule.span_induction (p := fun w _ => ev (φ w) = 0) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨k, rfl⟩; exact hB'_ker k
      · simp
      · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy, add_zero]
      · intro s x _ hx; rw [map_smul, smul_eq_mul, map_mul, hx, mul_zero]
    · rintro ⟨hv, hker⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hv ⊢
      obtain ⟨coeff, rfl⟩ := hv
      -- Evaluate `ev (φ (∑ coeff k • B k)) = 0` to show `ev (coeff kstar + ∑_{j≠k*} coeff j * a j) = 0`.
      let d_sum : SCoef p K := coeff kstar + ∑ j ∈ Finset.univ.erase kstar, coeff j * a j
      have hd0 : ev d_sum * g = 0 := by
        have h1 : ev (φ (∑ k, coeff k • B k)) = ev d_sum * g := by
          rw [map_sum, map_sum]
          simp only [map_smul, smul_eq_mul, map_mul]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kstar)]
          dsimp only [d_sum]
          rw [map_add, add_mul, map_sum, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, ha j, hc j]; ring
        rw [← h1, hker]
      have hevd : ev d_sum = 0 := (mul_eq_zero.mp hd0).resolve_right hg_ne
      obtain ⟨q, hq⟩ := (evOC_eq_zero_iff_etaSlot_dvd (p := p) (K := K) τ d_sum).mp hevd
      refine ⟨fun k => if k = kstar then q else coeff k, ?_⟩
      calc
        ∑ k : Fin r, (if k = kstar then q else coeff k) • B' k
          = q • (ξ • B kstar) +
            ∑ j ∈ Finset.univ.erase kstar, coeff j • (B j - a j • B kstar) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kstar)]
              congr 1
              · simp [B']
              · exact Finset.sum_congr rfl fun j hj => by simp [B', (Finset.mem_erase.mp hj).1]
        _ = (q * ξ - ∑ j ∈ Finset.univ.erase kstar, coeff j * a j) • B kstar +
            ∑ j ∈ Finset.univ.erase kstar, coeff j • B j := by
              simp only [sub_smul, mul_smul, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
              abel
        _ = coeff kstar • B kstar + ∑ j ∈ Finset.univ.erase kstar, coeff j • B j := by
              congr 2
              have hq' : q * ξ = d_sum := by rw [mul_comm, ← hq]
              dsimp only [d_sum] at hq'
              linear_combination hq'
        _ = ∑ k : Fin r, coeff k • B k := Finset.add_sum_erase _ _ (Finset.mem_univ kstar)
  -- 3. Image equals `Ideal.span {g}`.
  have him_eq : ∀ y : OC p,
      (∃ v ∈ Submodule.span (SCoef p K) (Set.range B), ev (φ v) = y) ↔ g ∣ y := by
    intro y
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨coeff, rfl⟩ := hv
      rw [map_sum, map_sum]
      refine Finset.dvd_sum fun k _ => ?_
      rw [map_smul, smul_eq_mul, map_mul]
      exact dvd_mul_of_dvd_right ⟨c k, hc k⟩ _
    · rintro ⟨u, rfl⟩
      obtain ⟨s, hs⟩ := evOC_surjective (p := p) (K := K) τ.1 τ.2 u
      refine ⟨s • B kstar, Submodule.smul_mem _ s (Submodule.subset_span ⟨kstar, rfl⟩), ?_⟩
      rw [map_smul, smul_eq_mul, map_mul, hs, mul_comm]
  exact ⟨B', g, hB'_indep, hg_ne, hspan_eq, him_eq⟩

end PivotEngine

/-! ## Local Volume Request Systems, Cokernels, and `lem:B3` -/

section LocalVolumeDef

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

local instance : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun hu => by
    have h1 : ‖((p.val : OC p) : ℂ_[p])‖ = 1 := Local.isUnit_iff_norm.mp hu
    have h2 : ((p.val : OC p) : ℂ_[p]) = (p.val : ℂ_[p]) := map_natCast (OC p).subtype p.val
    rw [h2] at h1
    exact (Local.norm_p_lt_one p.val ℂ_[p]).ne h1⟩

/-- A finite list of local jet requests on `r` coordinates over `S = SCoef p K` (`def:B6volume`).
The row `row a` already incorporates `b_a F_v⁻¹`. -/
structure LocalReq (p : Nat.Primes) (K : Type) [Field K] [NumberField K] (α : Type*) (r : ℕ) where
  slot : α → AlignedSlot p K
  row : α → Fin r → SCoef p K
  order : α → ℕ

/-- Independence of rows at each slot (`def:B6volume`): for each request `a` with positive order,
there exists a column `v : Fin r → S` killed by every other request at the same slot and
with `evOC (slot a) (row a · v) ≠ 0`. -/
def LocalReq.Indep {α : Type*} {r : ℕ} (req : LocalReq p K α r) : Prop :=
  ∀ a : α, 0 < req.order a →
    ∃ v : Fin r → SCoef p K,
      evOC (p := p) (K := K) (req.slot a).1 (req.slot a).2 (∑ j, req.row a j * v j) ≠ 0 ∧
      ∀ b : α, b ≠ a → req.slot b = req.slot a → 0 < req.order b →
        ∑ j, req.row b j * v j = 0

/-- Target module `N = ∀ a : α, S ⧸ (ξ_{τ a}^{q a})` of Equation `eq:B6map`. -/
abbrev LocalTarget {α : Type*} {r : ℕ} (req : LocalReq p K α r) : Type _ :=
  ∀ a : α, SCoef p K ⧸ Ideal.span {etaSlot (p := p) (K := K) (req.slot a) ^ req.order a}

local instance (I : Ideal (SCoef p K)) : AddCommGroup (SCoef p K ⧸ I) :=
  Submodule.Quotient.addCommGroup I

local instance {α : Type*} {r : ℕ} (req : LocalReq p K α r) :
    AddCommGroup (LocalTarget (p := p) (K := K) req) :=
  Pi.addCommGroup

local instance {α : Type*} {r : ℕ} (req : LocalReq p K α r) :
    Module (SCoef p K) (LocalTarget (p := p) (K := K) req) :=
  Pi.module _ _ _

/-- Linear dot-product map `c ↦ ∑ j, row a j * (Tz j * c j)` into `S`. -/
def shiftedRowMap {r : ℕ} (row : Fin r → SCoef p K) (z : Fin r → V0 p) :
    (Fin r → SCoef p K) →ₗ[SCoef p K] SCoef p K where
  toFun c := ∑ j : Fin r, row j * ((fontaineModel p).incl K (WittVector.teichmuller p (z j)) * c j)
  map_add' c₁ c₂ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring
  map_smul' s c := by
    change (∑ j, row j * (_ * (s * c j))) = s * (∑ j, _)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The local volume map `Φ_z : S^r →ₗ[S] N` of Equation `eq:B6map`. -/
def localVolMap {α : Type*} {r : ℕ} (req : LocalReq p K α r) (z : Fin r → V0 p) :
    (Fin r → SCoef p K) →ₗ[SCoef p K] LocalTarget req :=
  LinearMap.pi fun a =>
    (Ideal.Quotient.mkₐ (SCoef p K)
      (Ideal.span {etaSlot (p := p) (K := K) (req.slot a) ^ req.order a})).toLinearMap.comp
      (shiftedRowMap (req.row a) z)

/-- Scale a request list by an integer multiplier `P : ℕ` (for `P I(d)` in `eq:B6finite`). -/
def LocalReq.scaleNat {α : Type*} {r : ℕ} (req : LocalReq p K α r) (P : ℕ) : LocalReq p K α r where
  slot := req.slot
  row a j := (P : SCoef p K) * req.row a j
  order := req.order

/-! ### `TruncWitt p L z`-module structure on annihilated `S`-modules -/

set_option warn.classDefReducibility false in
/-- Equip any `S`-module `M` killed by `(p : S)^L` and `F.incl K [z]` with its canonical
`TruncWitt p L z`-module structure via `F.incl K : Ainf p →+* S`. -/
def truncWittModuleOfSMod {L : ℕ} {z : V0 p} {M : Type*} [AddCommGroup M]
    [Module (SCoef p K) M]
    (hpL : ∀ m : M, ((p.val : SCoef p K) ^ L) • m = 0)
    (hzM : ∀ m : M, (fontaineModel p).incl K (WittVector.teichmuller p z) • m = 0) :
    Module (TruncWitt p L z) M := by
  let F := fontaineModel p
  let f : Ainf p →+* AddMonoid.End M :=
    (Module.toAddMonoidEnd (SCoef p K) M).comp (F.incl K)
  have hker : truncIdeal p L z ≤ RingHom.ker f := by
    rw [truncIdeal, Ideal.span_le]
    intro a ha
    rw [SetLike.mem_coe, RingHom.mem_ker]
    ext m
    rcases ha with rfl | rfl
    · change (F.incl K ((p.val : F.A) ^ L)) • m = 0
      rw [map_pow, map_natCast]
      exact hpL m
    · change (F.incl K (WittVector.teichmuller p z)) • m = 0
      exact hzM m
  let g : TruncWitt p L z →+* AddMonoid.End M := Ideal.Quotient.lift (truncIdeal p L z) f hker
  exact
    { smul := fun r m => g r m
      one_smul := fun m => by change g 1 m = m; rw [map_one]; rfl
      mul_smul := fun r s m => by change g (r * s) m = g r (g s m); rw [map_mul]; rfl
      smul_zero := fun r => map_zero (g r)
      smul_add := fun r m₁ m₂ => map_add (g r) m₁ m₂
      add_smul := fun r s m => by change g (r + s) m = g r m + g s m; rw [map_add]; rfl
      zero_smul := fun m => by change g 0 m = 0; rw [map_zero]; rfl }

omit [IsGalois ℚ K] in
lemma truncWittModuleOfSMod_smul {L : ℕ} {z : V0 p} {M : Type*} [AddCommGroup M]
    [Module (SCoef p K) M]
    (hpL : ∀ m : M, ((p.val : SCoef p K) ^ L) • m = 0)
    (hzM : ∀ m : M, (fontaineModel p).incl K (WittVector.teichmuller p z) • m = 0)
    (a : Ainf p) (m : M) :
    letI := truncWittModuleOfSMod (p := p) (K := K) hpL hzM
    (Ideal.Quotient.mk (truncIdeal p L z) a) • m = (fontaineModel p).incl K a • m := rfl

/-- Any `S`-linear map between annihilated `S`-modules is `TruncWitt p L z`-linear. -/
def toTruncWittLinearMap {L : ℕ} {z : V0 p} {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module (SCoef p K) M₁] [AddCommGroup M₂] [Module (SCoef p K) M₂]
    (hp₁ : ∀ m : M₁, ((p.val : SCoef p K) ^ L) • m = 0)
    (hz₁ : ∀ m : M₁, (fontaineModel p).incl K (WittVector.teichmuller p z) • m = 0)
    (hp₂ : ∀ m : M₂, ((p.val : SCoef p K) ^ L) • m = 0)
    (hz₂ : ∀ m : M₂, (fontaineModel p).incl K (WittVector.teichmuller p z) • m = 0)
    (f : M₁ →ₗ[SCoef p K] M₂) :
    letI := truncWittModuleOfSMod (p := p) (K := K) hp₁ hz₁
    letI := truncWittModuleOfSMod (p := p) (K := K) hp₂ hz₂
    M₁ →ₗ[TruncWitt p L z] M₂ :=
  letI := truncWittModuleOfSMod (p := p) (K := K) hp₁ hz₁
  letI := truncWittModuleOfSMod (p := p) (K := K) hp₂ hz₂
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun r m => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact f.map_smul ((fontaineModel p).incl K a) m }

omit [IsGalois ℚ K] in
/-- Helper: every nonzero `g : OC p` divides `p^L` for some `L ≥ 1` and equals `atShiftOC p s [zg]`
for some nonzero `zg : V0 p`. -/
lemma exists_ann_oc_cyclic (s : ℕ) {g : OC p} (hg : g ≠ 0) :
    ∃ (L₀ : ℕ) (z₀ : V0 p), 1 ≤ L₀ ∧ z₀ ≠ 0 ∧
      g ∣ (p.val : OC p) ^ L₀ ∧ atShiftOC p s (WittVector.teichmuller p z₀) = g := by
  obtain ⟨z₀, hz₀⟩ := atShiftOC_surjective_teich p s g
  have hz₀_ne : z₀ ≠ 0 := by
    rintro rfl
    rw [WittVector.teichmuller_zero, map_zero] at hz₀
    exact hg hz₀.symm
  have hlog_pos : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.prop.one_lt)
  let L₀ : ℕ := max 1 (Nat.ceil ((valDomainOC p).val g / Real.log p.val))
  have hL₀ : 1 ≤ L₀ := le_max_left _ _
  have hdvd : g ∣ (p.val : OC p) ^ L₀ := by
    apply (valDomainOC p).dvd_of_val_le hg
    right
    rw [val_pow_eq (valDomainOC p) (oc_p_ne_zero (p := p)) L₀, valDomainOC_p (p := p)]
    have h1 : (valDomainOC p).val g / Real.log p.val ≤ (L₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    exact (div_le_iff₀ hlog_pos).mp h1
  exact ⟨L₀, z₀, hL₀, hz₀_ne, hdvd, hz₀⟩

/-- An `S`-module `M` has intrinsic Witt length `W : ℝ` if it is annihilated by some `(p^L₀, [z₀])`
and for EVERY `(L, z)` (`1 ≤ L`, `z ≠ 0`) annihilating `M`, `M` is `IsFP (TruncWitt p L z)` with
`wlen = W`. -/
def HasWittLen {M : Type*} [AddCommGroup M] [Module (SCoef p K) M] (W : ℝ) : Prop :=
  (∃ (L₀ : ℕ) (z₀ : V0 p), 1 ≤ L₀ ∧ z₀ ≠ 0 ∧
    (∀ m : M, ((p.val : SCoef p K) ^ L₀) • m = 0) ∧
    (∀ m : M, (fontaineModel p).incl K (WittVector.teichmuller p z₀) • m = 0)) ∧
  (∀ {L : ℕ} {z : V0 p} (hz : z ≠ 0) (hL : 1 ≤ L)
      (hpL : ∀ m : M, ((p.val : SCoef p K) ^ L) • m = 0)
      (hzM : ∀ m : M, (fontaineModel p).incl K (WittVector.teichmuller p z) • m = 0),
    letI := truncWittModuleOfSMod (p := p) (K := K) hpL hzM
    ∃ hFP : IsFP (TruncWitt p L z) M, wlen hz hL hFP = W)

omit [NumberField K] [IsGalois ℚ K] in
private lemma incl_teich_mul (z₁ z₂ : V0 p) :
    (fontaineModel p).incl K (WittVector.teichmuller p (z₁ * z₂)) =
    (fontaineModel p).incl K (WittVector.teichmuller p z₁) *
    (fontaineModel p).incl K (WittVector.teichmuller p z₂) := by
  rw [map_mul]
  exact ((fontaineModel p).incl K).map_mul (WittVector.teichmuller p z₁) (WittVector.teichmuller p z₂)

omit [IsGalois ℚ K] in
lemma HasWittLen.unique {M : Type*} [AddCommGroup M] [Module (SCoef p K) M] {W₁ W₂ : ℝ}
    (h₁ : HasWittLen (p := p) (K := K) (M := M) W₁)
    (h₂ : HasWittLen (p := p) (K := K) (M := M) W₂) : W₁ = W₂ := by
  obtain ⟨⟨L₁, z₁, hL₁, hz₁, hp₁, hzm₁⟩, hw₁⟩ := h₁
  obtain ⟨⟨L₂, z₂, hL₂, hz₂, hp₂, hzm₂⟩, hw₂⟩ := h₂
  let L := max L₁ L₂
  let z := z₁ * z₂
  have hL : 1 ≤ L := hL₁.trans (le_max_left _ _)
  have hz : z ≠ 0 := mul_ne_zero hz₁ hz₂
  have hpL : ∀ m : M, ((p.val : SCoef p K) ^ L) • m = 0 := fun m => by
    have hpow : (p.val : SCoef p K) ^ L = (p.val : SCoef p K) ^ (L - L₁) * (p.val : SCoef p K) ^ L₁ := by
      rw [← pow_add, Nat.sub_add_cancel (le_max_left L₁ L₂)]
    rw [hpow, mul_smul, hp₁ m, smul_zero]
  have hzM : ∀ m : M, (fontaineModel p).incl K (WittVector.teichmuller p z) • m = 0 := fun m => by
    dsimp only [z]
    rw [incl_teich_mul, mul_smul, hzm₂ m, smul_zero]
  obtain ⟨hFP₁, hlen₁⟩ := hw₁ hz hL hpL hzM
  obtain ⟨hFP₂, hlen₂⟩ := hw₂ hz hL hpL hzM
  rw [← hlen₁, ← hlen₂]

omit [IsGalois ℚ K] in
lemma HasWittLen.nonneg {M : Type*} [AddCommGroup M] [Module (SCoef p K) M] {W : ℝ}
    (h : HasWittLen (p := p) (K := K) (M := M) W) : 0 ≤ W := by
  obtain ⟨⟨L₀, z₀, hL₀, hz₀, hp₀, hzm₀⟩, hw⟩ := h
  obtain ⟨hFP, hlen⟩ := hw hz₀ hL₀ hp₀ hzm₀
  rw [← hlen]
  exact Finset.sum_nonneg fun k _ => by
    unfold factorVLen
    exact @ValDomain.vlen_nonneg (V0 p) _ _ (valDomainV0 p) _ _ (v0ModuleOfPKilled _ hL₀) _

omit [IsGalois ℚ K] in
lemma HasWittLen.subsingleton {M : Type*} [AddCommGroup M] [Module (SCoef p K) M]
    [Subsingleton M] : HasWittLen (p := p) (K := K) (M := M) 0 := by
  refine ⟨⟨1, 1, le_rfl, one_ne_zero, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
    fun {L} {z} hz hL hpL hzM => ?_⟩
  let _ := truncWittModuleOfSMod (p := p) (K := K) hpL hzM
  let e : (Fin 0 → TruncWitt p L z) ≃ₗ[TruncWitt p L z] M :=
    { toFun := fun _ => 0, invFun := fun _ i => i.elim0
      left_inv := fun _ => funext fun i => i.elim0
      right_inv := fun m => Subsingleton.elim 0 m
      map_add' := fun _ _ => (add_zero 0).symm
      map_smul' := fun _ _ => (smul_zero _).symm }
  have hFP : IsFP (TruncWitt p L z) M := isFP_of_equiv (isFP_free _ 0) e
  exact ⟨hFP, wlen_zero_of_subsingleton hz hL hFP⟩

omit [IsGalois ℚ K] in
lemma HasWittLen.congr {M₁ M₂ : Type*} [AddCommGroup M₁] [Module (SCoef p K) M₁]
    [AddCommGroup M₂] [Module (SCoef p K) M₂] {W : ℝ}
    (e : M₁ ≃ₗ[SCoef p K] M₂)
    (h : HasWittLen (p := p) (K := K) (M := M₁) W) :
    HasWittLen (p := p) (K := K) (M := M₂) W := by
  obtain ⟨⟨L₀, z₀, hL₀, hz₀, hp₀, hzm₀⟩, hw⟩ := h
  refine ⟨⟨L₀, z₀, hL₀, hz₀, fun m => ?_, fun m => ?_⟩, fun {L} {z} hz hL hpL hzM => ?_⟩
  · rw [← e.apply_symm_apply m, ← e.map_smul, hp₀, map_zero]
  · rw [← e.apply_symm_apply m, ← e.map_smul, hzm₀, map_zero]
  · have hp₁ : ∀ m : M₁, ((p.val : SCoef p K) ^ L) • m = 0 := fun m =>
      e.injective (by rw [e.map_smul, map_zero, hpL])
    have hz₁ : ∀ m : M₁, (fontaineModel p).incl K (WittVector.teichmuller p z) • m = 0 := fun m =>
      e.injective (by rw [e.map_smul, map_zero, hzM])
    let _ := truncWittModuleOfSMod (p := p) (K := K) hp₁ hz₁
    let _ := truncWittModuleOfSMod (p := p) (K := K) hpL hzM
    let eT : M₁ ≃ₗ[TruncWitt p L z] M₂ :=
      { toFun := e, invFun := e.symm, left_inv := e.symm_apply_apply,
        right_inv := e.apply_symm_apply, map_add' := e.map_add,
        map_smul' := fun r m => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
          exact e.map_smul ((fontaineModel p).incl K a) m }
    obtain ⟨hFP₁, hlen₁⟩ := hw hz hL hp₁ hz₁
    have hFP₂ : IsFP (TruncWitt p L z) M₂ := isFP_of_equiv hFP₁ eT
    exact ⟨hFP₂, (wlen_congr hz hL hFP₁ hFP₂ eT).symm.trans hlen₁⟩

omit [IsGalois ℚ K] in
lemma HasWittLen.of_exact {A B C : Type*}
    [AddCommGroup A] [Module (SCoef p K) A]
    [AddCommGroup B] [Module (SCoef p K) B]
    [AddCommGroup C] [Module (SCoef p K) C]
    {W₁ W₂ : ℝ}
    (ι : A →ₗ[SCoef p K] B) (π : B →ₗ[SCoef p K] C)
    (hinj : Function.Injective ι) (hsurj : Function.Surjective π)
    (hex : LinearMap.range ι = LinearMap.ker π)
    (hA : HasWittLen (p := p) (K := K) (M := A) W₁)
    (hC : HasWittLen (p := p) (K := K) (M := C) W₂) :
    HasWittLen (p := p) (K := K) (M := B) (W₁ + W₂) := by
  obtain ⟨⟨L₁, z₁, hL₁, hz₁, hp₁, hzm₁⟩, hwA⟩ := hA
  obtain ⟨⟨L₂, z₂, hL₂, hz₂, hp₂, hzm₂⟩, hwC⟩ := hC
  have hpB : ∀ b : B, ((p.val : SCoef p K) ^ (L₁ + L₂)) • b = 0 := fun b => by
    have hker : ((p.val : SCoef p K) ^ L₂) • b ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_smul, hp₂]
    rw [← hex] at hker
    obtain ⟨a, ha⟩ := hker
    rw [pow_add, mul_smul, ← ha, ← map_smul, hp₁, map_zero]
  have hzB : ∀ b : B, (fontaineModel p).incl K (WittVector.teichmuller p (z₁ * z₂)) • b = 0 := fun b => by
    have hker : (fontaineModel p).incl K (WittVector.teichmuller p z₂) • b ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_smul, hzm₂]
    rw [← hex] at hker
    obtain ⟨a, ha⟩ := hker
    rw [incl_teich_mul, mul_smul, ← ha, ← map_smul, hzm₁, map_zero]
  refine ⟨⟨L₁ + L₂, z₁ * z₂, by omega, mul_ne_zero hz₁ hz₂, hpB, hzB⟩,
    fun {L} {z} hz hL hpL hzM => ?_⟩
  have hpA : ∀ a : A, ((p.val : SCoef p K) ^ L) • a = 0 := fun a =>
    hinj (by rw [map_smul, map_zero, hpL])
  have hzA : ∀ a : A, (fontaineModel p).incl K (WittVector.teichmuller p z) • a = 0 := fun a =>
    hinj (by rw [map_smul, map_zero, hzM])
  have hpC : ∀ c : C, ((p.val : SCoef p K) ^ L) • c = 0 := fun c => by
    obtain ⟨b, rfl⟩ := hsurj c
    rw [← map_smul, hpL, map_zero]
  have hzC : ∀ c : C, (fontaineModel p).incl K (WittVector.teichmuller p z) • c = 0 := fun c => by
    obtain ⟨b, rfl⟩ := hsurj c
    rw [← map_smul, hzM, map_zero]
  let _ := truncWittModuleOfSMod (p := p) (K := K) hpA hzA
  let _ := truncWittModuleOfSMod (p := p) (K := K) hpL hzM
  let _ := truncWittModuleOfSMod (p := p) (K := K) hpC hzC
  let ιT := toTruncWittLinearMap hpA hzA hpL hzM ι
  let πT := toTruncWittLinearMap hpL hzM hpC hzC π
  have hexT : LinearMap.range ιT = LinearMap.ker πT := by
    ext b; exact SetLike.ext_iff.mp hex b
  obtain ⟨hFPA, hlenA⟩ := hwA hz hL hpA hzA
  obtain ⟨hFPC, hlenC⟩ := hwC hz hL hpC hzC
  have hFPB : IsFP (TruncWitt p L z) B := isFP_of_exact hFPA hFPC ιT πT hinj hsurj hexT
  refine ⟨hFPB, ?_⟩
  rw [wlen_add_of_exact hz hL hFPA hFPB hFPC ιT πT hinj hsurj hexT, hlenA, hlenC]

omit [IsGalois ℚ K] in
/-- Annihilation by any `[z]` with `val z ≥ W` (`eq:B2annihilator`). -/
lemma HasWittLen.teich_annihilator {M : Type*} [AddCommGroup M] [Module (SCoef p K) M] {W : ℝ}
    (h : HasWittLen (p := p) (K := K) (M := M) W)
    {z : V0 p} (hz : z ≠ 0) (hWz : W ≤ (valDomainV0 p).val z) :
    ∀ m : M, (fontaineModel p).incl K (WittVector.teichmuller p z) • m = 0 := by
  obtain ⟨⟨L₀, z₀, hL₀, hz₀, hp₀, hzm₀⟩, hw⟩ := h
  let z' := z₀ * z
  have hz' : z' ≠ 0 := mul_ne_zero hz₀ hz
  have hzm' : ∀ m : M, (fontaineModel p).incl K (WittVector.teichmuller p z') • m = 0 := fun m => by
    dsimp only [z']
    rw [incl_teich_mul, mul_comm, mul_smul, hzm₀ m, smul_zero]
  let _ := truncWittModuleOfSMod (p := p) (K := K) hp₀ hzm'
  obtain ⟨hFP, hlen⟩ := hw hz' hL₀ hp₀ hzm'
  obtain ⟨d, hd_ne, hd_val, hd_kill⟩ := exists_teich_annihilator hz' hL₀ hFP
  have hdz : d ∣ z := (valDomainV0 p).dvd_of_val_le hd_ne (Or.inr (by linarith))
  obtain ⟨u, rfl⟩ := hdz
  intro m
  rw [incl_teich_mul, mul_comm, mul_smul]
  have hk := hd_kill m
  rw [truncWittModuleOfSMod_smul hp₀ hzm'] at hk
  rw [hk, smul_zero]

/-- Wrapper equipping an `OC p`-module `Q` with the `S`-module structure via `evOC τ.1 τ.2`
without creating `Module` typeclass diamonds. -/
structure AtSlotMod (τ : AlignedSlot p K) (Q : Type*) where
  val : Q

instance {τ : AlignedSlot p K} {Q : Type*} [AddCommGroup Q] : AddCommGroup (AtSlotMod (p := p) (K := K) τ Q) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  nsmul_zero a := congrArg AtSlotMod.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg AtSlotMod.mk (AddMonoid.nsmul_succ n a.val)
  zsmul_zero' a := congrArg AtSlotMod.mk (SubNegMonoid.zsmul_zero' a.val)
  zsmul_succ' n a := congrArg AtSlotMod.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg AtSlotMod.mk (SubNegMonoid.zsmul_neg' n a.val)
  add_assoc a b c := congrArg AtSlotMod.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg AtSlotMod.mk (zero_add a.val)
  add_zero a := congrArg AtSlotMod.mk (add_zero a.val)
  neg_add_cancel a := congrArg AtSlotMod.mk (neg_add_cancel a.val)
  add_comm a b := congrArg AtSlotMod.mk (add_comm a.val b.val)

instance {τ : AlignedSlot p K} {Q : Type*} [AddCommGroup Q] [Module (OC p) Q] :
    Module (SCoef p K) (AtSlotMod (p := p) (K := K) τ Q) where
  smul s a := ⟨evOC (p := p) (K := K) τ.1 τ.2 s • a.val⟩
  one_smul a := congrArg AtSlotMod.mk (by rw [map_one, one_smul])
  mul_smul s₁ s₂ a := congrArg AtSlotMod.mk (by rw [map_mul, mul_smul]; rfl)
  smul_zero s := congrArg AtSlotMod.mk (smul_zero _)
  smul_add s a b := congrArg AtSlotMod.mk (smul_add _ _ _)
  add_smul s₁ s₂ a := congrArg AtSlotMod.mk (by rw [map_add, add_smul]; rfl)
  zero_smul a := congrArg AtSlotMod.mk (by rw [map_zero, zero_smul])

omit [IsGalois ℚ K] in
/-- Scaling law (`eq:B1scale`) packaged as `HasWittLen` for any finitely presented torsion
`OC p`-module `Q` acting at slot `τ = (s, σ)`. -/
lemma HasWittLen.of_oc_fptorsion (τ : AlignedSlot p K) {Q : Type*} [AddCommGroup Q]
    [Module (OC p) Q] (hQ : ValDomain.IsFPTorsion (OC p) Q) :
    HasWittLen (p := p) (K := K) (M := AtSlotMod (p := p) (K := K) τ Q)
      (((p.val : ℝ) ^ τ.1)⁻¹ * (valDomainOC p).vlen hQ) := by
  -- Extract cyclic decomposition `Q ≃ ∏ i, OC p ⧸ (g i)` to get a common annihilator `(p^L₀, [z₀])`.
  obtain ⟨m, g, hg_ne, ⟨eQ⟩, _⟩ := (valDomainOC p).cyclic_decomp hQ
  choose Lg zg hLg hzg hgdvd hgz using fun i : Fin m => exists_ann_oc_cyclic (p := p) τ.1 (hg_ne i)
  let L₀ : ℕ := 1 + ∑ i : Fin m, Lg i
  let z₀ : V0 p := ∏ i : Fin m, zg i
  have hL₀ : 1 ≤ L₀ := Nat.le_add_right 1 _
  have hz₀ : z₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hzg i
  have hpQ₀ : ∀ q : Q, ((p.val : OC p) ^ L₀) • q = 0 := fun q => by
    apply eQ.symm.injective
    rw [map_smul, map_zero]
    ext i
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (eQ.symm q i)
    change (p.val : OC p) ^ L₀ • (eQ.symm q i) = 0
    rw [← hx]
    change Ideal.Quotient.mk _ ((p.val : OC p) ^ L₀ * x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hle : Lg i ≤ L₀ := (Finset.single_le_sum (fun j _ => Nat.zero_le (Lg j)) (Finset.mem_univ i)).trans (Nat.le_add_left _ 1)
    exact (hgdvd i).trans (dvd_mul_of_dvd_left (pow_dvd_pow _ hle) x)
  have hzQ₀ : ∀ q : Q, atShiftOC p τ.1 (WittVector.teichmuller p z₀) • q = 0 := fun q => by
    apply eQ.symm.injective
    rw [map_smul, map_zero]
    ext i
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (eQ.symm q i)
    change atShiftOC p τ.1 (WittVector.teichmuller p z₀) • (eQ.symm q i) = 0
    rw [← hx]
    change Ideal.Quotient.mk _ (atShiftOC p τ.1 (WittVector.teichmuller p z₀) * x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hdvd_z : zg i ∣ z₀ := Finset.dvd_prod_of_mem zg (Finset.mem_univ i)
    obtain ⟨w, hw⟩ := hdvd_z
    rw [hw, map_mul, map_mul, hgz i]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) x
  have hp₀ : ∀ a : AtSlotMod (p := p) (K := K) τ Q, ((p.val : SCoef p K) ^ L₀) • a = 0 := fun a => by
    apply congrArg AtSlotMod.mk
    change evOC (p := p) (K := K) τ.1 τ.2 ((p.val : SCoef p K) ^ L₀) • a.val = 0
    rw [map_pow, map_natCast]
    exact hpQ₀ a.val
  have hzm₀ : ∀ a : AtSlotMod (p := p) (K := K) τ Q,
      (fontaineModel p).incl K (WittVector.teichmuller p z₀) • a = 0 := fun a => by
    apply congrArg AtSlotMod.mk
    change evOC (p := p) (K := K) τ.1 τ.2 ((fontaineModel p).incl K (WittVector.teichmuller p z₀)) • a.val = 0
    rw [evOC_incl]
    exact hzQ₀ a.val
  refine ⟨⟨L₀, z₀, hL₀, hz₀, hp₀, hzm₀⟩, fun {L} {z} hz hL hpL hzM => ?_⟩
  have hpQ : ∀ q : Q, ((p.val : OC p) ^ L) • q = 0 := fun q => by
    have h := congrArg AtSlotMod.val (hpL ⟨q⟩)
    change evOC (p := p) (K := K) τ.1 τ.2 ((p.val : SCoef p K) ^ L) • q = 0 at h
    rwa [map_pow, map_natCast] at h
  have hzQ : ∀ q : Q, atShiftOC p τ.1 (WittVector.teichmuller p z) • q = 0 := fun q => by
    have h := congrArg AtSlotMod.val (hzM ⟨q⟩)
    change evOC (p := p) (K := K) τ.1 τ.2 ((fontaineModel p).incl K (WittVector.teichmuller p z)) • q = 0 at h
    rwa [evOC_incl] at h
  let _ := truncWittModuleOfSMod (p := p) (K := K) hpL hzM
  let _ := truncWittModuleOfOC p τ.1 hpQ hzQ
  obtain ⟨hFPQ, hlenQ⟩ := wlen_of_oc_scale p hz hL τ.1
    (fun a m => truncWittModuleOfOC_smul p τ.1 hpQ hzQ a m) hQ
  let e : AtSlotMod (p := p) (K := K) τ Q ≃ₗ[TruncWitt p L z] Q :=
    { toFun := AtSlotMod.val
      invFun := AtSlotMod.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r a => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
        change evOC (p := p) (K := K) τ.1 τ.2 ((fontaineModel p).incl K x) • a.val =
          (Ideal.Quotient.mk (truncIdeal p L z) x) • a.val
        rw [truncWittModuleOfOC_smul p τ.1 hpQ hzQ, evOC_incl] }
  have hFP : IsFP (TruncWitt p L z) (AtSlotMod (p := p) (K := K) τ Q) := isFP_of_equiv hFPQ e.symm
  exact ⟨hFP, (wlen_congr hz hL hFP hFPQ e).trans hlenQ⟩

omit [IsGalois ℚ K] in
lemma HasWittLen.of_oc_cyclic (τ : AlignedSlot p K) {g : OC p} (hg : g ≠ 0) :
    HasWittLen (p := p) (K := K) (M := AtSlotMod (p := p) (K := K) τ (OC p ⧸ Ideal.span {g}))
      (((p.val : ℝ) ^ τ.1)⁻¹ * (valDomainOC p).val g) := by
  have h := HasWittLen.of_oc_fptorsion (p := p) (K := K) τ (ValDomain.isFPTorsion_cyclic hg)
  rwa [(valDomainOC p).vlen_cyclic hg] at h

/-! ### Layer-by-layer induction (`lem:B3 (a)`) -/

/-- Partial-order request list obtained by replacing `req.order` with `ord`. -/
def LocalReq.withOrder {α : Type*} {r : ℕ} (req : LocalReq p K α r) (ord : α → ℕ) :
    LocalReq p K α r where
  slot := req.slot
  row := req.row
  order := ord

/-- Existence of a nonvanishing column in `ker (localVolMap (req.withOrder ord) z)` at request `a₀`
when `req.Indep` and `ord ≤ req.order` (`lem:B3 (a)` proof). -/
lemma exists_nonvanishing_in_ker {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep)
    (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0)
    (ord : α → ℕ) (hord : ∀ a, ord a ≤ req.order a)
    (a₀ : α) (ha₀ : ord a₀ < req.order a₀) :
    ∃ v : Fin r → SCoef p K,
      v ∈ LinearMap.ker (localVolMap (req.withOrder ord) z) ∧
      ∃ q : SCoef p K,
        shiftedRowMap (req.row a₀) z v = etaSlot (p := p) (K := K) (req.slot a₀) ^ ord a₀ * q ∧
        evOC (p := p) (K := K) (req.slot a₀).1 (req.slot a₀).2 q ≠ 0 := by
  obtain ⟨w, hw_ne, hw_kill⟩ := hInd a₀ (Nat.lt_of_le_of_lt (Nat.zero_le _) ha₀)
  let τ₀ := req.slot a₀
  let P_other : SCoef p K :=
    ∏ b ∈ Finset.univ.filter (fun b : α => req.slot b ≠ τ₀),
      etaSlot (p := p) (K := K) (req.slot b) ^ ord b
  let z_prod : V0 p := ∏ j : Fin r, z j
  have hz_prod_ne : z_prod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hz j
  let z_cof : Fin r → V0 p := fun j => ∏ j' ∈ Finset.univ.erase j, z j'
  have hz_split : ∀ j : Fin r, z j * z_cof j = z_prod := fun j =>
    Finset.mul_prod_erase Finset.univ z (Finset.mem_univ j)
  let F := fontaineModel p
  let v : Fin r → SCoef p K := fun j =>
    F.incl K (WittVector.teichmuller p (z_cof j)) * (etaSlot τ₀ ^ ord a₀ * P_other) * w j
  have hv_row : ∀ b : α, shiftedRowMap (req.row b) z v =
      F.incl K (WittVector.teichmuller p z_prod) * (etaSlot τ₀ ^ ord a₀ * P_other) *
        (∑ j : Fin r, req.row b j * w j) := fun b => by
    change (∑ j : Fin r, req.row b j * (F.incl K (WittVector.teichmuller p (z j)) * v j)) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [v]
    have hmul : F.incl K (WittVector.teichmuller p (z j)) *
        F.incl K (WittVector.teichmuller p (z_cof j)) =
        F.incl K (WittVector.teichmuller p z_prod) := by
      rw [← incl_teich_mul, hz_split j]
    calc
      req.row b j * (F.incl K (WittVector.teichmuller p (z j)) *
          (F.incl K (WittVector.teichmuller p (z_cof j)) * (etaSlot τ₀ ^ ord a₀ * P_other) * w j))
        = (F.incl K (WittVector.teichmuller p (z j)) *
            F.incl K (WittVector.teichmuller p (z_cof j))) *
            (etaSlot τ₀ ^ ord a₀ * P_other) * (req.row b j * w j) := by ring
      _ = F.incl K (WittVector.teichmuller p z_prod) *
            (etaSlot τ₀ ^ ord a₀ * P_other) * (req.row b j * w j) := by rw [hmul]
  have hv_ker : v ∈ LinearMap.ker (localVolMap (req.withOrder ord) z) := by
    rw [LinearMap.mem_ker]
    ext b
    change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot b) ^ ord b})
      (shiftedRowMap (req.row b) z v) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hv_row b]
    by_cases hslot : req.slot b = τ₀
    · by_cases hba : b = a₀
      · subst hba
        exact ⟨F.incl K (WittVector.teichmuller p z_prod) * P_other * (∑ j, req.row b j * w j), by ring⟩
      · by_cases hord_b : ord b = 0
        · rw [hord_b, pow_zero]; exact one_dvd _
        · have hpos : 0 < req.order b := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hord_b) (hord b)
          rw [hw_kill b hba hslot hpos, mul_zero]; exact dvd_zero _
    · have hdvd_P : etaSlot (p := p) (K := K) (req.slot b) ^ ord b ∣ P_other :=
        Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hslot⟩)
      obtain ⟨c, hc⟩ := hdvd_P
      rw [hc]
      exact ⟨F.incl K (WittVector.teichmuller p z_prod) * etaSlot τ₀ ^ ord a₀ * c *
        (∑ j, req.row b j * w j), by ring⟩
  let q : SCoef p K :=
    F.incl K (WittVector.teichmuller p z_prod) * P_other * (∑ j : Fin r, req.row a₀ j * w j)
  refine ⟨v, hv_ker, q, ?_, ?_⟩
  · rw [hv_row a₀]; dsimp only [q]; ring
  · dsimp only [q]
    rw [map_mul, map_mul]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) hw_ne
    · rw [evOC_incl]
      intro h0
      have h1 := congrArg (fun x : OC p => (x : ℂ_[p])) h0
      rw [atShiftOC_teich] at h1
      have hu0 : (z_prod.untilt : ℂ_[p]) = 0 := eq_zero_of_pow_eq_zero h1
      have h0u : ((0 : V0 p).untilt : ℂ_[p]) = 0 := by
        have : (0 : V0 p).untilt = 0 := by
          rw [← WittVector.fontaineTheta_teichmuller, WittVector.teichmuller_zero, map_zero]
        simp [this]
      exact hz_prod_ne (zero_dvd_iff.mp (v0_dvd_of_untilt p (by rw [hu0, h0u])))
    · dsimp only [P_other]
      rw [map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun b hb => ?_
      rw [map_pow]
      exact pow_ne_zero _ (evOC_etaSlot_ne_zero (Finset.mem_filter.mp hb).2)

set_option maxHeartbeats 600000 in
/-- Adding one layer at `a₀` preserves freeness of the kernel and extends the cokernel by a
cyclic `OC p`-module of discounted length `p^{-s₀} val_{OC}(g)` (`lem:B3 (a)` step). -/
lemma add_layer_step {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep)
    (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0)
    (ord : α → ℕ) (hord : ∀ a, ord a ≤ req.order a)
    (a₀ : α) (ha₀ : ord a₀ < req.order a₀)
    (B : Fin r → (Fin r → SCoef p K))
    (hB_ind : LinearIndependent (SCoef p K) B)
    (hB_ker : Submodule.span (SCoef p K) (Set.range B) =
      LinearMap.ker (localVolMap (req.withOrder ord) z))
    {W : ℝ}
    (hW : HasWittLen (p := p) (K := K)
      (M := LocalTarget (req.withOrder ord) ⧸ LinearMap.range (localVolMap (req.withOrder ord) z)) W) :
    let ord' := Function.update ord a₀ (ord a₀ + 1)
    ∃ (B' : Fin r → (Fin r → SCoef p K)) (g : OC p),
      LinearIndependent (SCoef p K) B' ∧
      Submodule.span (SCoef p K) (Set.range B') =
        LinearMap.ker (localVolMap (req.withOrder ord') z) ∧
      g ≠ 0 ∧
      HasWittLen (p := p) (K := K)
        (M := LocalTarget (req.withOrder ord') ⧸ LinearMap.range (localVolMap (req.withOrder ord') z))
        (W + ((p.val : ℝ) ^ (req.slot a₀).1)⁻¹ * (valDomainOC p).val g) := by
  intro ord'
  let τ₀ := req.slot a₀
  let ξ₀ := etaSlot (p := p) (K := K) τ₀
  let k₀ := ord a₀
  have hξk_reg := etaSlot_pow_mem_nonZeroDivisors (p := p) (K := K) τ₀ k₀
  -- On every `B i`, `shiftedRowMap (req.row a₀) z (B i)` is divisible by `ξ₀^k₀`.
  have hB_dvd : ∀ i : Fin r, ξ₀ ^ k₀ ∣ shiftedRowMap (req.row a₀) z (B i) := fun i => by
    have hmem : B i ∈ LinearMap.ker (localVolMap (req.withOrder ord) z) :=
      hB_ker ▸ Submodule.subset_span ⟨i, rfl⟩
    rw [LinearMap.mem_ker] at hmem
    have h0 := congrFun hmem a₀
    change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k₀}) (shiftedRowMap (req.row a₀) z (B i)) = 0 at h0
    rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  choose qB hqB using hB_dvd
  -- Define `ψ : (Fin r → S) →ₗ[S] S` on basis coordinates `c ↦ ∑ i, c i * qB i`.
  let ψ : (Fin r → SCoef p K) →ₗ[SCoef p K] SCoef p K :=
    { toFun := fun c => ∑ i : Fin r, c i * qB i
      map_add' := fun c₁ c₂ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
      map_smul' := fun s c => by
        change (∑ i, (s * c i) * qB i) = s * (∑ i, c i * qB i)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  have hψ_mul : ∀ c : Fin r → SCoef p K,
      ξ₀ ^ k₀ * ψ c = shiftedRowMap (req.row a₀) z (∑ i : Fin r, c i • B i) := fun c => by
    change ξ₀ ^ k₀ * (∑ i : Fin r, c i * qB i) = _
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hqB i]; ring
  -- Nonvanishing of `evOC τ₀ ∘ ψ` on the standard basis `Pi.single i 1` of `Fin r → S`.
  have hψ_nz : ∃ i : Fin r, evOC (p := p) (K := K) τ₀.1 τ₀.2 (ψ (Pi.single i 1)) ≠ 0 := by
    obtain ⟨v₀, hv₀_ker, q₀, hv₀_eq, hq₀_ne⟩ := exists_nonvanishing_in_ker req hInd z hz ord hord a₀ ha₀
    rw [← hB_ker, Submodule.mem_span_range_iff_exists_fun] at hv₀_ker
    obtain ⟨c₀, rfl⟩ := hv₀_ker
    have hq_eq : ψ c₀ = q₀ :=
      (mul_cancel_left_mem_nonZeroDivisors hξk_reg).mp ((hψ_mul c₀).trans hv₀_eq)
    by_contra hall
    push Not at hall
    apply hq₀_ne
    rw [← hq_eq]
    have hdecomp : c₀ = ∑ i : Fin r, c₀ i • Pi.single i (1 : SCoef p K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, smul_eq_mul, map_mul, hall i, mul_zero]
  -- Run `pivotStep_free` on the standard basis `std` of `Fin r → S`.
  let std : Fin r → (Fin r → SCoef p K) := fun i => Pi.single i 1
  have hstd_ind : LinearIndependent (SCoef p K) std := Pi.linearIndependent_single_one (Fin r) (SCoef p K)
  have hstd_top : Submodule.span (SCoef p K) (Set.range std) = ⊤ := by
    rw [eq_top_iff]
    intro c _
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, by ext j; simp [std, Finset.sum_apply, Pi.single_apply]⟩
  obtain ⟨U, g, hU_ind, hg_ne, hU_ker, hU_im⟩ := pivotStep_free τ₀ std hstd_ind ψ hψ_nz
  -- Transport `U` back to `Fin r → S` via `B`: `B' j := ∑ i, U j i • B i`.
  let B' : Fin r → (Fin r → SCoef p K) := fun j => ∑ i : Fin r, U j i • B i
  have hB'_ind : LinearIndependent (SCoef p K) B' := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum
    have h1 : ∑ i : Fin r, (∑ j : Fin r, coeff j * U j i) • B i = 0 := by
      rw [← hsum]
      simp only [B', Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_smul ..
    have h2 := Fintype.linearIndependent_iff.mp hB_ind _ h1
    have hUsum : ∑ j : Fin r, coeff j • U j = 0 := by
      ext i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h2 i
    exact Fintype.linearIndependent_iff.mp hU_ind coeff hUsum
  have hB'_ker : Submodule.span (SCoef p K) (Set.range B') =
      LinearMap.ker (localVolMap (req.withOrder ord') z) := by
    ext v
    constructor
    · intro hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨coeff, rfl⟩ := hv
      let c : Fin r → SCoef p K := ∑ j : Fin r, coeff j • U j
      have hv_eq : ∑ j : Fin r, coeff j • B' j = ∑ i : Fin r, c i • B i := by
        simp only [B', c, Finset.smul_sum, smul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.sum_smul ..).symm
      rw [hv_eq, LinearMap.mem_ker]
      have hc_mem : c ∈ Submodule.span (SCoef p K) (Set.range U) :=
        (Submodule.mem_span_range_iff_exists_fun (R := SCoef p K)).mpr ⟨coeff, rfl⟩
      have hψc0 : evOC (p := p) (K := K) τ₀.1 τ₀.2 (ψ c) = 0 := ((hU_ker c).mp hc_mem).2
      obtain ⟨u, hu⟩ := (evOC_eq_zero_iff_etaSlot_dvd (p := p) (K := K) τ₀ (ψ c)).mp hψc0
      have hv_old : ∑ i : Fin r, c i • B i ∈ LinearMap.ker (localVolMap (req.withOrder ord) z) :=
        hB_ker ▸ (Submodule.mem_span_range_iff_exists_fun (R := SCoef p K)).mpr ⟨c, rfl⟩
      ext b
      change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot b) ^ ord' b})
        (shiftedRowMap (req.row b) z (∑ i, c i • B i)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      by_cases hb : b = a₀
      · subst hb
        simp only [ord', Function.update_self]
        rw [← hψ_mul c, hu, pow_succ]
        exact ⟨u, by ring⟩
      · simp only [ord', Function.update_of_ne hb]
        rw [LinearMap.mem_ker] at hv_old
        have h0 := congrFun hv_old b
        change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot b) ^ ord b}) _ = 0 at h0
        rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    · intro hv
      have hv_old : v ∈ LinearMap.ker (localVolMap (req.withOrder ord) z) := by
        rw [LinearMap.mem_ker] at hv ⊢
        ext b
        have h0 := congrFun hv b
        change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot b) ^ ord' b}) (shiftedRowMap (req.row b) z v) = 0 at h0
        change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot b) ^ ord b}) (shiftedRowMap (req.row b) z v) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0 ⊢
        by_cases hb : b = a₀
        · subst hb
          simp only [ord', Function.update_self, pow_succ] at h0
          exact (dvd_mul_right _ _).trans h0
        · simpa only [ord', Function.update_of_ne hb] using h0
      rw [← hB_ker, Submodule.mem_span_range_iff_exists_fun] at hv_old
      obtain ⟨c, rfl⟩ := hv_old
      have h0 := congrFun (LinearMap.mem_ker.mp hv) a₀
      change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ ord' a₀}) (shiftedRowMap (req.row a₀) z _) = 0 at h0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
      simp only [ord', Function.update_self, pow_succ] at h0
      obtain ⟨u, hu⟩ := h0
      have hψ_dvd : ξ₀ ∣ ψ c := ⟨u, (mul_cancel_left_mem_nonZeroDivisors hξk_reg).mp
        ((hψ_mul c).trans (by rw [hu]; ring))⟩
      have hc_mem : c ∈ Submodule.span (SCoef p K) (Set.range U) :=
        (hU_ker c).mpr ⟨hstd_top ▸ trivial, (evOC_eq_zero_iff_etaSlot_dvd τ₀ _).mpr hψ_dvd⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hc_mem ⊢
      obtain ⟨coeff, rfl⟩ := hc_mem
      refine ⟨coeff, ?_⟩
      simp only [B', Finset.smul_sum, smul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_smul ..).symm
  -- Build the exact sequence `0 → AtSlotMod τ₀ (OC p ⧸ (g)) → coker' → coker → 0`!
  let N_old := LocalTarget (req.withOrder ord)
  let N_new := LocalTarget (req.withOrder ord')
  let f_old := localVolMap (req.withOrder ord) z
  let f_new := localVolMap (req.withOrder ord') z
  -- Canonical surjection `projN : N_new →ₗ[S] N_old`.
  let projCoord : ∀ a : α,
      (SCoef p K ⧸ Ideal.span {etaSlot (req.slot a) ^ ord' a}) →ₗ[SCoef p K]
      (SCoef p K ⧸ Ideal.span {etaSlot (req.slot a) ^ ord a}) := fun a =>
    Submodule.factor (by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      by_cases ha : a = a₀
      · subst ha; simp only [ord', Function.update_self, pow_succ]; exact dvd_mul_right _ _
      · simp only [ord', Function.update_of_ne ha]; exact dvd_rfl)
  let projN : N_new →ₗ[SCoef p K] N_old :=
    LinearMap.pi fun a => (projCoord a).comp (LinearMap.proj a)
  have hproj_comp : projN.comp f_new = f_old := by
    ext c a; rfl
  have hproj_surj : Function.Surjective projN := fun y => by
    choose x hx using fun a => Ideal.Quotient.mk_surjective (y a)
    refine ⟨fun a => Ideal.Quotient.mk _ (x a), funext fun a => hx a⟩
  -- Induced surjection `π : coker' →ₗ[S] coker`.
  let π : (N_new ⧸ LinearMap.range f_new) →ₗ[SCoef p K] (N_old ⧸ LinearMap.range f_old) :=
    Submodule.mapQ (LinearMap.range f_new) (LinearMap.range f_old) projN (by
      rintro _ ⟨c, rfl⟩
      rw [Submodule.mem_comap]
      exact ⟨c, congrArg (fun h => h c) hproj_comp.symm⟩)
  have hπ_surj : Function.Surjective π := fun y => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨x', rfl⟩ := hproj_surj x
    exact ⟨Submodule.Quotient.mk x', rfl⟩
  -- Injection `ι : AtSlotMod τ₀ (OC p ⧸ (g)) →ₗ[S] coker'`:
  -- send `q ∈ OC p ⧸ (g)` (lift `s ∈ S` with `evOC τ₀ s = y`) to `single a₀ (ξ₀^k₀ * s)` mod `range f_new`.
  let layerLift (y : OC p) : N_new := fun a =>
    if h : a = a₀ then
      h ▸ Ideal.Quotient.mk _ (ξ₀ ^ k₀ * (evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 y).choose)
    else 0
  have hlayerLift_indep : ∀ y : OC p, ∀ s : SCoef p K, evOC (p := p) (K := K) τ₀.1 τ₀.2 s = y →
      layerLift y = (fun a => if h : a = a₀ then h ▸ Ideal.Quotient.mk _ (ξ₀ ^ k₀ * s) else 0) := by
    intro y s hs
    ext a
    dsimp only [layerLift]
    split_ifs with h
    · subst h
      change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      have hdiff : evOC (p := p) (K := K) τ₀.1 τ₀.2
          ((evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 y).choose - s) = 0 := by
        rw [map_sub, (evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 y).choose_spec, hs, sub_self]
      obtain ⟨u, hu⟩ := (evOC_eq_zero_iff_etaSlot_dvd τ₀ _).mp hdiff
      change etaSlot (req.slot a) ^ (ord' a) ∣ _
      simp only [ord', Function.update_self, pow_succ]
      exact ⟨u, by rw [← mul_sub, hu]; ring⟩
    · rfl
  let ιOC : (OC p ⧸ Ideal.span {g}) →+ (N_new ⧸ LinearMap.range f_new) :=
    QuotientAddGroup.lift (Ideal.span {g}).toAddSubgroup
      { toFun := fun y => Submodule.Quotient.mk (layerLift y)
        map_zero' := by
          rw [hlayerLift_indep 0 0 (map_zero _)]
          have h0 : (fun a : α => if h : a = a₀ then h ▸ Ideal.Quotient.mk _ (ξ₀ ^ k₀ * (0 : SCoef p K)) else 0 : N_new) = 0 := by
            ext a; split_ifs with h
            · subst h; simp
            · rfl
          rw [h0]; rfl
        map_add' := fun y₁ y₂ => by
          obtain ⟨s₁, hs₁⟩ := evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 y₁
          obtain ⟨s₂, hs₂⟩ := evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 y₂
          rw [hlayerLift_indep (y₁ + y₂) (s₁ + s₂) (by rw [map_add, hs₁, hs₂]),
            hlayerLift_indep y₁ s₁ hs₁, hlayerLift_indep y₂ s₂ hs₂]
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_add]
          congr 1; ext a; rw [Pi.add_apply]; split_ifs with h
          · subst h; change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ + Ideal.Quotient.mk _ _
            rw [← map_add, mul_add]
          · simp }
      (by
        intro y hy
        rw [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton] at hy
        obtain ⟨c, _, hc⟩ := (hU_im y).mpr hy
        change Submodule.Quotient.mk (layerLift y) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨∑ i : Fin r, c i • B i, ?_⟩
        rw [hlayerLift_indep y (ψ c) hc]
        have hv_old : ∑ i : Fin r, c i • B i ∈ LinearMap.ker f_old :=
          hB_ker ▸ (Submodule.mem_span_range_iff_exists_fun (R := SCoef p K)).mpr ⟨c, rfl⟩
        ext a
        split_ifs with ha
        · subst ha
          change Ideal.Quotient.mk _ (shiftedRowMap (req.row a) z _) = Ideal.Quotient.mk _ (ξ₀ ^ k₀ * ψ c)
          rw [hψ_mul c]
        · rw [LinearMap.mem_ker] at hv_old
          have h0 := congrFun hv_old a
          change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot a) ^ ord a}) _ = 0 at h0
          change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot a) ^ ord' a}) _ = 0
          have hord_eq : ord' a = ord a := Function.update_of_ne ha _ _
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0 ⊢
          rwa [hord_eq])
  let ι : AtSlotMod (p := p) (K := K) τ₀ (OC p ⧸ Ideal.span {g}) →ₗ[SCoef p K]
      (N_new ⧸ LinearMap.range f_new) :=
    { toFun := fun x => ιOC x.val
      map_add' := fun x₁ x₂ => ιOC.map_add x₁.val x₂.val
      map_smul' := fun r x => by
        obtain ⟨q⟩ := x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
        obtain ⟨s, hs⟩ := evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 y
        change Submodule.Quotient.mk (layerLift (evOC (p := p) (K := K) τ₀.1 τ₀.2 r * y)) =
          r • Submodule.Quotient.mk (layerLift y)
        rw [hlayerLift_indep _ (r * s) (by rw [map_mul, hs]), hlayerLift_indep y s hs,
          ← Submodule.Quotient.mk_smul]
        congr 1; ext a; rw [Pi.smul_apply]; split_ifs with h
        · subst h
          change Ideal.Quotient.mk _ (ξ₀ ^ k₀ * (r * s)) = r • Ideal.Quotient.mk _ (ξ₀ ^ k₀ * s)
          change Ideal.Quotient.mk _ (ξ₀ ^ k₀ * (r * s)) = Ideal.Quotient.mk _ (r * (ξ₀ ^ k₀ * s))
          congr 1; ring
        · simp }
  have hι_inj : Function.Injective ι := by
    intro x₁ x₂ h
    suffices h0 : ∀ x, ι x = 0 → x = 0 by
      have hsub := h0 (x₁ - x₂) (by rw [map_sub, h, sub_self])
      exact sub_eq_zero.mp hsub
    intro ⟨q⟩ hq
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨s, hs⟩ := evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 y
    change Submodule.Quotient.mk (layerLift y) = 0 at hq
    rw [Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨v, hv⟩ := hq
    rw [hlayerLift_indep y s hs] at hv
    -- `v ∈ ker f_old` since `projN (f_new v) = projN (layerLift y) = 0`!
    have hv_old : v ∈ LinearMap.ker f_old := by
      rw [LinearMap.mem_ker, ← hproj_comp, LinearMap.comp_apply, hv]
      ext a
      change projCoord a (if h : a = a₀ then h ▸ Ideal.Quotient.mk _ (ξ₀ ^ k₀ * s) else 0) = 0
      split_ifs with ha
      · subst ha
        change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k₀}) (ξ₀ ^ k₀ * s) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact dvd_mul_right _ _
      · exact map_zero _
    rw [← hB_ker, Submodule.mem_span_range_iff_exists_fun] at hv_old
    obtain ⟨c, rfl⟩ := hv_old
    have ha₀_eq := congrFun hv a₀
    simp only [↓reduceDIte] at ha₀_eq
    change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ ord' a₀}) (shiftedRowMap (req.row a₀) z _) =
      Ideal.Quotient.mk (Ideal.span {ξ₀ ^ ord' a₀}) (ξ₀ ^ k₀ * s) at ha₀_eq
    rw [← hψ_mul c, Ideal.Quotient.eq, Ideal.mem_span_singleton] at ha₀_eq
    simp only [ord', Function.update_self, pow_succ] at ha₀_eq
    obtain ⟨u, hu⟩ := ha₀_eq
    have hψ_s : ξ₀ ∣ ψ c - s := ⟨u, (mul_cancel_left_mem_nonZeroDivisors hξk_reg).mp
      (by rw [mul_sub, hu]; ring)⟩
    have hev_eq : evOC (p := p) (K := K) τ₀.1 τ₀.2 (ψ c) = y := by
      have hsub0 := (evOC_eq_zero_iff_etaSlot_dvd τ₀ _).mpr hψ_s
      rw [map_sub, hs] at hsub0
      exact sub_eq_zero.mp hsub0
    have hgdvd : g ∣ y := (hU_im y).mp ⟨c, hstd_top ▸ trivial, hev_eq⟩
    exact congrArg AtSlotMod.mk (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hgdvd))
  have hex : LinearMap.range ι = LinearMap.ker π := by
    ext q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨q'⟩, hq'⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q'
      obtain ⟨s, hs⟩ := evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 y
      rw [← hq']
      change Submodule.Quotient.mk (projN (layerLift y)) = 0
      rw [hlayerLift_indep y s hs]
      have h0 : projN (fun a => if h : a = a₀ then h ▸ Ideal.Quotient.mk _ (ξ₀ ^ k₀ * s) else 0) = 0 := by
        ext a
        change projCoord a (if h : a = a₀ then h ▸ Ideal.Quotient.mk _ (ξ₀ ^ k₀ * s) else 0) = 0
        split_ifs with ha
        · subst ha
          change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k₀}) (ξ₀ ^ k₀ * s) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          exact dvd_mul_right _ _
        · exact map_zero _
      rw [h0]; rfl
    · intro hker
      change Submodule.Quotient.mk (projN x) = 0 at hker
      rw [Submodule.Quotient.mk_eq_zero] at hker
      obtain ⟨v, hv⟩ := hker
      -- Replace `x` by `x' = x - f_new v`, which satisfies `projN x' = 0`.
      let x' : N_new := x - f_new v
      have hx'_proj : projN x' = 0 := by
        rw [map_sub, show projN (f_new v) = f_old v from rfl, hv, sub_self]
      -- For `a ≠ a₀`, `x' a = 0`; for `a = a₀`, `x' a₀ = mk (ξ₀^k₀ * s)` for some `s : S`!
      obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (x' a₀)
      have ht_dvd : ξ₀ ^ k₀ ∣ t := by
        have h0 := congrFun hx'_proj a₀
        change projCoord a₀ (x' a₀) = 0 at h0
        rw [← ht] at h0
        change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k₀}) t = 0 at h0
        rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
      obtain ⟨s, hs⟩ := ht_dvd
      refine ⟨⟨Ideal.Quotient.mk _ (evOC (p := p) (K := K) τ₀.1 τ₀.2 s)⟩, ?_⟩
      change Submodule.Quotient.mk (layerLift (evOC (p := p) (K := K) τ₀.1 τ₀.2 s)) =
        Submodule.Quotient.mk x
      rw [hlayerLift_indep _ s rfl, Submodule.Quotient.eq]
      refine ⟨-v, ?_⟩
      rw [map_neg]
      have hx'_eq : (fun a => if h : a = a₀ then h ▸ Ideal.Quotient.mk _ (ξ₀ ^ k₀ * s) else 0) = x' := by
        ext a
        split_ifs with ha
        · subst ha; rw [← hs, ht]
        · have h0 := congrFun hx'_proj a
          change projCoord a (x' a) = 0 at h0
          obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (x' a)
          rw [← hu] at h0 ⊢
          change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot a) ^ ord a}) u = 0 at h0
          change (0 : _) = Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot a) ^ ord' a}) u
          symm
          have hord_eq : ord' a = ord a := Function.update_of_ne ha _ _
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0 ⊢
          rwa [hord_eq]
      rw [hx'_eq]
      dsimp only [x']; abel
  have hW' := HasWittLen.of_exact ι π hι_inj hπ_surj hex
    (HasWittLen.of_oc_cyclic (p := p) (K := K) τ₀ hg_ne) hW
  rw [add_comm] at hW'
  exact ⟨B', g, hB'_ind, hB'_ker, hg_ne, hW'⟩

/-- **`lem:B3 (a)` (Full inductive pivot theorem)**: for any independent request list `req` and
nonzero value-group shifts `z : Fin r → V0 p`, `ker (localVolMap req z)` is free of rank `r` over
`S` and `coker (localVolMap req z)` has a unique nonnegative intrinsic Witt length `W`. -/
theorem lem_B3_pivots {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep)
    (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0) :
    (∃ B : Fin r → (Fin r → SCoef p K),
      LinearIndependent (SCoef p K) B ∧
      Submodule.span (SCoef p K) (Set.range B) = LinearMap.ker (localVolMap req z)) ∧
    ∃ W : ℝ, 0 ≤ W ∧
      HasWittLen (p := p) (K := K)
        (M := LocalTarget req ⧸ LinearMap.range (localVolMap req z)) W := by
  have hind : ∀ (n : ℕ) (ord : α → ℕ), (∀ a, ord a ≤ req.order a) → (∑ a : α, ord a) = n →
      (∃ B : Fin r → (Fin r → SCoef p K),
        LinearIndependent (SCoef p K) B ∧
        Submodule.span (SCoef p K) (Set.range B) =
          LinearMap.ker (localVolMap (req.withOrder ord) z)) ∧
      ∃ W : ℝ, 0 ≤ W ∧
        HasWittLen (p := p) (K := K)
          (M := LocalTarget (req.withOrder ord) ⧸ LinearMap.range (localVolMap (req.withOrder ord) z)) W := by
    intro n
    induction n with
    | zero =>
      intro ord _ hsum
      have hord0 : ∀ a, ord a = 0 := fun a =>
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun b _ => Nat.zero_le (ord b))
          (Finset.mem_univ a)).trans_eq hsum)
      have hsub : Subsingleton (LocalTarget (req.withOrder ord)) := by
        refine ⟨fun x y => funext fun a => ?_⟩
        obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (x a)
        obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (y a)
        rw [← hu, ← hv, Ideal.Quotient.eq]
        change u - v ∈ Ideal.span {etaSlot (req.slot a) ^ ord a}
        rw [hord0 a, pow_zero]
        exact Ideal.mem_span_singleton.mpr (one_dvd _)
      have hsubQ : Subsingleton (LocalTarget (req.withOrder ord) ⧸
          LinearMap.range (localVolMap (req.withOrder ord) z)) :=
        ⟨fun x y => by
          obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ x
          obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
          exact congrArg Submodule.Quotient.mk (Subsingleton.elim u v)⟩
      refine ⟨⟨fun i => Pi.single i 1, Pi.linearIndependent_single_one (Fin r) (SCoef p K), ?_⟩,
        0, le_rfl, HasWittLen.subsingleton⟩
      ext v
      constructor
      · intro _; rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
      · intro _; rw [Submodule.mem_span_range_iff_exists_fun]
        exact ⟨v, by ext j; simp [Finset.sum_apply, Pi.single_apply]⟩
    | succ n ih =>
      intro ord hord hsum
      have hex_pos : ∃ a₀ : α, 0 < ord a₀ := by
        by_contra hall; push Not at hall
        have : ∑ a : α, ord a = 0 := Finset.sum_eq_zero fun a _ => Nat.eq_zero_of_le_zero (hall a)
        omega
      obtain ⟨a₀, ha₀_pos⟩ := hex_pos
      let ord_prev : α → ℕ := Function.update ord a₀ (ord a₀ - 1)
      have hord_prev : ∀ a, ord_prev a ≤ req.order a := fun a => by
        dsimp only [ord_prev]; by_cases h : a = a₀
        · subst h; simp only [Function.update_self]; have := hord a; omega
        · simp [h]; exact hord a
      have hsum_prev : ∑ a : α, ord_prev a = n := by
        have h1 := Finset.add_sum_erase Finset.univ ord (Finset.mem_univ a₀)
        have h2 := Finset.add_sum_erase Finset.univ ord_prev (Finset.mem_univ a₀)
        have herase : ∑ a ∈ Finset.univ.erase a₀, ord_prev a = ∑ a ∈ Finset.univ.erase a₀, ord a :=
          Finset.sum_congr rfl fun a ha => by simp [ord_prev, (Finset.mem_erase.mp ha).1]
        have ha₀' : ord_prev a₀ = ord a₀ - 1 := by simp [ord_prev]
        omega
      have hupdate : Function.update ord_prev a₀ (ord_prev a₀ + 1) = ord := by
        ext a; by_cases h : a = a₀
        · subst h; simp [ord_prev]; omega
        · simp [ord_prev, h]
      obtain ⟨⟨B, hB_ind, hB_ker⟩, W, hW_nn, hW⟩ := ih ord_prev hord_prev hsum_prev
      have hlt : ord_prev a₀ < req.order a₀ := by
        simp only [ord_prev, Function.update_self]; have := hord a₀; omega
      obtain ⟨B', g, hB'_ind, hB'_ker, hg_ne, hW'⟩ :=
        add_layer_step req hInd z hz ord_prev hord_prev a₀ hlt B hB_ind hB_ker hW
      rw [hupdate] at hB'_ker hW'
      refine ⟨⟨B', hB'_ind, hB'_ker⟩, _, ?_, hW'⟩
      exact add_nonneg hW_nn (mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
        ((valDomainOC p).val_nonneg g))
  have heq : req.withOrder req.order = req := by cases req; rfl
  have h := hind (∑ a : α, req.order a) req.order (fun _ => le_rfl) rfl
  rwa [heq] at h

/-- The canonical local colength `ℓ_u(z)` for value-group shifts `z : Fin r → V0 p` (`def:B6volume`). -/
def localColengthVal {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep)
    (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0) : ℝ :=
  (lem_B3_pivots req hInd z hz).2.choose

lemma localColengthVal_nonneg {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep) (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0) :
    0 ≤ localColengthVal req hInd z hz :=
  (lem_B3_pivots req hInd z hz).2.choose_spec.1

lemma localColengthVal_hasWittLen {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep) (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0) :
    HasWittLen (p := p) (K := K)
      (M := LocalTarget req ⧸ LinearMap.range (localVolMap req z))
      (localColengthVal req hInd z hz) :=
  (lem_B3_pivots req hInd z hz).2.choose_spec.2

lemma localColengthVal_eq_of_hasWittLen {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep) (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0)
    {W : ℝ} (hW : HasWittLen (p := p) (K := K)
      (M := LocalTarget req ⧸ LinearMap.range (localVolMap req z)) W) :
    localColengthVal req hInd z hz = W :=
  (localColengthVal_hasWittLen req hInd z hz).unique hW

end LocalVolumeDef

end TwoBand.Jets
