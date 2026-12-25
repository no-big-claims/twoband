import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import OAI.NumberTheory.Beal.Band
import OAI.NumberTheory.Beal.Frobenius
import OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm
import OAI.NumberTheory.Transcendence.Arith.Gauge.Minkowski
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Geometry.MinimaBasic
import OAI.NumberTheory.Transcendence.Arith.Place.Below
import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-!
# Short Auxiliary Rows via Minkowski's Second Theorem and Half-Mass Stability (`spectral-main.tex` §8.2)

Formalizes Section 8.2 (`lem:Drows`, `def:Dblocks`, Equations `eq:Dprime`, `eq:Dminima`,
`eq:Dranktwo`, `eq:Dline`, and Remark `rem:Dhalf`) of `spectral-main.tex` over a Galois number
field `E / ℚ`:

1. **Adelic box gauges and successive minima (`eq:Dminima`)**: `d`-dimensional local boxes
   `LocalBox d E`, global adelic gauges `boxGauge`, exact covolume formula, and comparison
   between `‖·‖_∞` lattice successive minima `latticeMin` and adelic `minHeight` via Minkowski's
   second theorem (`Good.sum_minHeight`, `Good.represent`).
2. **Slot partitions, resonant primes, and Chebotarev pole counting (`eq:Dprime`)**: weighted
   Frobenius-class prime sums over resonant bands and derivation of the full Chebyshev asymptotic
   from `HasChebotarevTheta E`.
3. **Scalar blocks**: short rows on every sufficiently high band.
4. **Rank-two lattices and half-mass stability**: covolume sum of minima (`eq:Dranktwo`),
   uniform line restriction lower/upper bound (`eq:Dline`), persistence of the shortest line on
   consecutive bad bands via an explicit clearing integer, bounded-gap run length under equality-
   permitting half-mass stability (`HalfMassStable`), and sharpness (`rem:Dhalf`).
5. **`Sym^N(E^2)` symmetric power blocks and unified Lemma 8.6 (`lem_Drows`)**: functorial
   `symMatrix` representation, archimedean and ultrametric coefficient bounds, reduction to
   rank-two plus scalar offset, and unified `AdmissibleBlock` theorem.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Volume

open Real NumberField Filter
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open OAI.NumberTheory.Beal
open scoped Classical BigOperators Topology

/-! ## Section 1 · Archimedean Sup Norm, Galois Action, and `d`-Dimensional Local Boxes -/

section LocalGeometry

variable {E : Type} [Field E] [NumberField E]

/-- Maximum archimedean coordinate norm `‖x‖_∞ = max_{w | ∞, j} |x_j|_w`. -/
def infNorm {d : ℕ} (x : Fin d → E) : ℝ :=
  ⨆ w : InfinitePlace E, Gauge.sup (Place.inf w) x

lemma infNorm_nonneg {d : ℕ} (x : Fin d → E) : 0 ≤ infNorm x :=
  iSup_nonneg fun w => Gauge.sup_nonneg (Place.inf w) x

lemma le_infNorm {d : ℕ} (x : Fin d → E) (w : InfinitePlace E) (j : Fin d) :
    w (x j) ≤ infNorm x :=
  (Gauge.le_sup (Place.inf w) x j).trans
    (le_ciSup (f := fun w' : InfinitePlace E => Gauge.sup (Place.inf w') x)
      (Set.finite_range _).bddAbove w)

lemma sup_inf_le_infNorm {d : ℕ} (x : Fin d → E) (w : InfinitePlace E) :
    Gauge.sup (Place.inf w) x ≤ infNorm x :=
  le_ciSup (f := fun w' : InfinitePlace E => Gauge.sup (Place.inf w') x)
    (Set.finite_range _).bddAbove w

lemma infNorm_le {d : ℕ} {x : Fin d → E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (w : InfinitePlace E) (j : Fin d), w (x j) ≤ C) : infNorm x ≤ C :=
  Real.iSup_le (fun w => Gauge.sup_le hC (h w)) hC

lemma infNorm_le_of_sup {d : ℕ} {x : Fin d → E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w : InfinitePlace E, Gauge.sup (Place.inf w) x ≤ C) : infNorm x ≤ C :=
  Real.iSup_le h hC

lemma embedding_norm_le_infNorm {d : ℕ} (x : Fin d → E) (ι : E →+* ℂ) (j : Fin d) :
    ‖ι (x j)‖ ≤ infNorm x :=
  le_infNorm x (InfinitePlace.mk ι) j

lemma infNorm_le_iff_embeddings {d : ℕ} {x : Fin d → E} {C : ℝ} (hC : 0 ≤ C) :
    infNorm x ≤ C ↔ ∀ (ι : E →+* ℂ) (j : Fin d), ‖ι (x j)‖ ≤ C := by
  refine ⟨fun h ι j => (embedding_norm_le_infNorm x ι j).trans h, fun h => infNorm_le hC ?_⟩
  intro w j
  rw [← InfinitePlace.mk_embedding w]
  exact h w.embedding j

lemma infNorm_zero {d : ℕ} : infNorm (0 : Fin d → E) = 0 :=
  le_antisymm (infNorm_le le_rfl (fun _ _ => by simp)) (infNorm_nonneg _)

lemma infNorm_pos {d : ℕ} {x : Fin d → E} (hx : x ≠ 0) : 0 < infNorm x := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := by
    obtain ⟨v, hv⟩ := Place.base_surjective (K := E) none
    cases v with
    | inf w => exact ⟨w⟩
    | fin _ => cases hv
  exact lt_of_lt_of_le ((Place.inf w).abv.pos hj) (le_infNorm x w j)

lemma infNorm_smul_nat {d : ℕ} (D : ℕ) (x : Fin d → E) :
    infNorm ((D : E) • x) = (D : ℝ) * infNorm x := by
  apply le_antisymm
  · refine infNorm_le (mul_nonneg (Nat.cast_nonneg D) (infNorm_nonneg x)) fun w j => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, InfinitePlace.map_natCast]
    exact mul_le_mul_of_nonneg_left (le_infNorm x w j) (Nat.cast_nonneg D)
  · rcases Nat.eq_zero_or_pos D with rfl | hD
    · simp [infNorm_zero]
    have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    rw [← le_div_iff₀' hD']
    refine infNorm_le (div_nonneg (infNorm_nonneg _) hD'.le) fun w j => ?_
    rw [le_div_iff₀' hD']
    have h := le_infNorm ((D : E) • x) w j
    simpa [Pi.smul_apply, smul_eq_mul, map_mul, InfinitePlace.map_natCast] using h

lemma log_infNorm_smul_nat {d : ℕ} {D : ℕ} (hD : 0 < D) {x : Fin d → E} (hx : x ≠ 0) :
    Real.log (infNorm ((D : E) • x)) = Real.log D + Real.log (infNorm x) := by
  rw [infNorm_smul_nat, Real.log_mul (Nat.cast_pos.mpr hD).ne' (infNorm_pos hx).ne']

/-- Componentwise Galois action on `E^d`. -/
def galVec {d : ℕ} (σ : Gal(E/ℚ)) (x : Fin d → E) : Fin d → E :=
  fun j => σ (x j)

@[simp] lemma galVec_apply {d : ℕ} (σ : Gal(E/ℚ)) (x : Fin d → E) (j : Fin d) :
    galVec σ x j = σ (x j) := rfl

lemma galVec_one {d : ℕ} (x : Fin d → E) : galVec (1 : Gal(E/ℚ)) x = x := by
  ext j; rfl

lemma galVec_mul {d : ℕ} (σ τ : Gal(E/ℚ)) (x : Fin d → E) :
    galVec (σ * τ) x = galVec σ (galVec τ x) := by
  ext j; rfl

lemma galVec_add {d : ℕ} (σ : Gal(E/ℚ)) (x y : Fin d → E) :
    galVec σ (x + y) = galVec σ x + galVec σ y := by
  ext j; simp [galVec]

lemma galVec_smul {d : ℕ} (σ : Gal(E/ℚ)) (c : E) (x : Fin d → E) :
    galVec σ (c • x) = (σ c) • galVec σ x := by
  ext j; simp [galVec]

lemma galVec_zero {d : ℕ} (σ : Gal(E/ℚ)) : galVec σ (0 : Fin d → E) = 0 := by
  ext j; simp [galVec]

lemma galVec_inv_galVec {d : ℕ} (σ : Gal(E/ℚ)) (x : Fin d → E) :
    galVec σ⁻¹ (galVec σ x) = x := by
  rw [← galVec_mul, inv_mul_cancel, galVec_one]

lemma galVec_galVec_inv {d : ℕ} (σ : Gal(E/ℚ)) (x : Fin d → E) :
    galVec σ (galVec σ⁻¹ x) = x := by
  rw [← galVec_mul, mul_inv_cancel, galVec_one]

lemma galVec_ne_zero {d : ℕ} (σ : Gal(E/ℚ)) {x : Fin d → E} (hx : x ≠ 0) :
    galVec σ x ≠ 0 := by
  intro h
  exact hx (by rw [← galVec_inv_galVec σ x, h, galVec_zero])

lemma span_galVec_eq_iff {d : ℕ} (σ : Gal(E/ℚ)) (x y : Fin d → E) :
    Submodule.span E {galVec σ⁻¹ x} = Submodule.span E {y} ↔
      Submodule.span E {x} = Submodule.span E {galVec σ y} := by
  constructor
  · intro h
    have h1 : galVec σ⁻¹ x ∈ Submodule.span E {y} :=
      h ▸ Submodule.mem_span_singleton_self _
    have h2 : y ∈ Submodule.span E {galVec σ⁻¹ x} :=
      h.symm ▸ Submodule.mem_span_singleton_self _
    rw [Submodule.mem_span_singleton] at h1 h2
    obtain ⟨c, hc⟩ := h1
    obtain ⟨c', hc'⟩ := h2
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      refine ⟨σ c, ?_⟩
      rw [← galVec_smul, hc, galVec_galVec_inv]
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      refine ⟨σ c', ?_⟩
      have := congrArg (galVec σ) hc'
      rw [galVec_smul, galVec_galVec_inv] at this
      exact this
  · intro h
    have h1 : x ∈ Submodule.span E {galVec σ y} :=
      h ▸ Submodule.mem_span_singleton_self _
    have h2 : galVec σ y ∈ Submodule.span E {x} :=
      h.symm ▸ Submodule.mem_span_singleton_self _
    rw [Submodule.mem_span_singleton] at h1 h2
    obtain ⟨c, hc⟩ := h1
    obtain ⟨c', hc'⟩ := h2
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      refine ⟨σ⁻¹ c, ?_⟩
      have := congrArg (galVec σ⁻¹) hc
      rw [galVec_smul, galVec_inv_galVec] at this
      exact this
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      refine ⟨σ⁻¹ c', ?_⟩
      have := congrArg (galVec σ⁻¹) hc'
      rw [galVec_smul, galVec_inv_galVec] at this
      exact this

lemma gal_isIntegral (σ : Gal(E/ℚ)) (x : 𝓞 E) : IsIntegral ℤ (σ (x : E)) :=
  (RingOfIntegers.mapRingHom σ.toRingHom x).2

lemma finPlace_abv_gal_le_one (v : FinPlace E) (σ : Gal(E/ℚ)) (x : 𝓞 E) :
    v.abv (σ (x : E)) ≤ 1 :=
  (FinPlace.isIntegral_iff _).mp (gal_isIntegral σ x) v

lemma finPlace_abv_gal_unit (v : FinPlace E) (σ : Gal(E/ℚ)) {x : 𝓞 E} (hx : IsUnit x) :
    v.abv (σ (x : E)) = 1 := by
  obtain ⟨u, rfl⟩ := hx
  have h1 : v.abv (σ ((u : 𝓞 E) : E)) ≤ 1 := finPlace_abv_gal_le_one v σ u
  have h2 : v.abv (σ ((↑u⁻¹ : 𝓞 E) : E)) ≤ 1 := finPlace_abv_gal_le_one v σ (↑u⁻¹ : 𝓞 E)
  have hmul : v.abv (σ ((u : 𝓞 E) : E)) * v.abv (σ ((↑u⁻¹ : 𝓞 E) : E)) = 1 := by
    rw [← map_mul, ← map_mul]
    have hprod : ((u : 𝓞 E) : E) * ((↑u⁻¹ : 𝓞 E) : E) = 1 := by
      exact_mod_cast Units.mul_inv u
    rw [hprod, map_one, map_one]
  nlinarith [v.abv.nonneg (σ ((u : 𝓞 E) : E)), v.abv.nonneg (σ ((↑u⁻¹ : 𝓞 E) : E))]

/-! ### `d`-dimensional local boxes and adelic box gauges -/

/-- A `d`-dimensional local box: frame vectors `b` and logarithmic coefficient radii `w`. -/
structure LocalBox (d : ℕ) (E : Type) where
  b : Fin d → (Fin d → E)
  w : Fin d → ℝ

namespace LocalBox

variable {d : ℕ}

/-- Standard unit box `𝓞_v^d`. -/
def std : LocalBox d E := ⟨Pi.basisFun E (Fin d), 0⟩

/-- Frame determinant in the standard basis. -/
def det (B : LocalBox d E) : E := (Pi.basisFun E (Fin d)).det B.b

/-- Total logarithmic volume `∑ j, w j`. -/
def vol (B : LocalBox d E) : ℝ := ∑ j, B.w j

/-- Unimodular determinant at `v`. -/
def UnitDet (B : LocalBox d E) (v : FinPlace E) : Prop := v.abv B.det = 1

/-- Unimodular integral frame at `v`: entries integral and determinant a unit. -/
structure Unimodular (B : LocalBox d E) (v : FinPlace E) : Prop where
  unitDet : B.UnitDet v
  integral : ∀ i j, v.abv (B.b i j) ≤ 1

/-- All log-radii lie in the value group at `v`. -/
def Exact (B : LocalBox d E) (v : FinPlace E) : Prop :=
  ∀ i, ∃ a : E, v.abv a = Real.exp (B.w i)

/-- Membership in the local box lattice at `v`. -/
def Contains (B : LocalBox d E) (v : FinPlace E) (x : Fin d → E) : Prop :=
  ∃ c : Fin d → E, (∀ i, v.abv (c i) ≤ Real.exp (B.w i)) ∧ x = ∑ i, c i • B.b i

omit [NumberField E] in
@[simp] lemma det_std : (std (d := d) (E := E)).det = 1 :=
  Module.Basis.det_self (Pi.basisFun E (Fin d))

@[simp] lemma unitDet_std (v : FinPlace E) : (std (d := d) (E := E)).UnitDet v := by
  simp [UnitDet]

lemma unimodular_std (v : FinPlace E) : (std (d := d) (E := E)).Unimodular v := by
  refine ⟨unitDet_std v, fun i j => ?_⟩
  simp only [std, Pi.basisFun_apply, Pi.single_apply]
  split <;> simp

omit [NumberField E] in
@[simp] lemma vol_std : (std (d := d) (E := E)).vol = 0 := by
  simp [std, vol]

@[simp] lemma exact_std (v : FinPlace E) : (std (d := d) (E := E)).Exact v :=
  fun _ => ⟨1, by simp [std]⟩

lemma contains_std_iff (v : FinPlace E) (x : Fin d → E) :
    (std (d := d) (E := E)).Contains v x ↔ ∀ i, v.abv (x i) ≤ 1 := by
  constructor
  · rintro ⟨c, hc, rfl⟩ i
    simpa [std, Finset.sum_apply, Pi.single_apply] using hc i
  · intro h
    refine ⟨x, fun i => by simpa [std] using h i, ?_⟩
    ext i
    simp [std, Finset.sum_apply, Pi.single_apply]

omit [NumberField E] in
lemma det_fin_two (B : LocalBox 2 E) :
    B.det = B.b 0 0 * B.b 1 1 - B.b 0 1 * B.b 1 0 := by
  simp only [det, Pi.basisFun_repr, Module.Basis.det_apply, Matrix.det_fin_two,
    Module.Basis.toMatrix_apply]
  ring

lemma det_ne_zero_of_unitDet (B : LocalBox d E) (v : FinPlace E) (hd : B.UnitDet v) :
    (Pi.basisFun E (Fin d)).det B.b ≠ 0 := by
  intro h
  rw [UnitDet, det, h, map_zero] at hd
  exact zero_ne_one hd

/-- The basis induced by a local box with nonzero determinant at `v`. -/
def basisOfUnitDet (B : LocalBox d E) (v : FinPlace E) (hd : B.UnitDet v) :
    Module.Basis (Fin d) E (Fin d → E) :=
  (exists_basis_det (Pi.basisFun E (Fin d)) (B.det_ne_zero_of_unitDet v hd)).choose

lemma coe_basisOfUnitDet (B : LocalBox d E) (v : FinPlace E) (hd : B.UnitDet v) :
    ⇑(B.basisOfUnitDet v hd) = B.b :=
  (exists_basis_det (Pi.basisFun E (Fin d)) (B.det_ne_zero_of_unitDet v hd)).choose_spec

/-- Canonical local gauge associated to a `UnitDet` local box. -/
def localGauge (B : LocalBox d E) (v : FinPlace E) (hd : B.UnitDet v) (x : Fin d → E) : ℝ :=
  ⨆ i : Fin d, Real.exp (-B.w i) * v.abv ((B.basisOfUnitDet v hd).repr x i)

lemma localGauge_isGauge (B : LocalBox d E) (v : FinPlace E) (hd : B.UnitDet v) :
    IsGauge v.place (B.localGauge v hd) := by
  let b := B.basisOfUnitDet v hd
  have hs : IsSeminorm v.place (B.localGauge v hd) :=
    isSeminorm_iSup (fun i =>
      ((isSeminorm_abv v.place).comp (b.coord i)).scale (Real.exp_pos _).le)
      (fun _ => (Set.finite_range _).bddAbove)
  have hl : ∀ x i, v.abv (b.repr x i) ≤ Real.exp (B.w i) * B.localGauge v hd x := by
    intro x i
    rw [← inv_mul_le_iff₀ (Real.exp_pos _), ← Real.exp_neg]
    exact le_ciSup (f := fun j => Real.exp (-B.w j) * v.abv (b.repr x j))
      (Set.finite_range _).bddAbove i
  obtain ⟨c, hc⟩ := exists_exp_upper (Real.exp ∘ B.w)
  exact isGauge_of_basis hs b c fun x i =>
    (hl x i).trans (mul_le_mul_of_nonneg_right (hc i) (hs.nonneg x))

lemma localGauge_logDet_eq (B : LocalBox d E) (v : FinPlace E) (hd : B.UnitDet v) :
    logDet v.place (B.localGauge v hd) (Pi.basisFun E (Fin d)) = -B.vol := by
  let b := B.basisOfUnitDet v hd
  have hg := B.localGauge_isGauge v hd
  have hd' : abv v.place ((Pi.basisFun E (Fin d)).det b) = 1 := by
    rw [B.coe_basisOfUnitDet v hd]; exact hd
  have hchg := hg.logDet_change (Pi.basisFun E (Fin d)) b
  rw [hd', Real.log_one, add_zero] at hchg
  rw [← hchg, vol, ← Finset.sum_neg_distrib]
  apply le_antisymm
  · refine hg.logDet_le_of_basis b (fun i => -B.w i) fun i => ?_
    refine Real.iSup_le (fun j => ?_) (Real.exp_pos _).le
    by_cases hij : j = i
    · subst hij; simp [b]
    · simp [b, hij, (Real.exp_pos _).le]
  · have hrepr : ∀ x i, abv v.place (b.repr x i) ≤ Real.exp (-(-B.w i)) * B.localGauge v hd x := by
      intro x i
      rw [neg_neg, ← inv_mul_le_iff₀ (Real.exp_pos _), ← Real.exp_neg]
      exact le_ciSup (f := fun j => Real.exp (-B.w j) * v.abv (b.repr x j))
        (Set.finite_range _).bddAbove i
    have hlo := le_logDet_of_repr (v := v.place) (g := B.localGauge v hd) b (fun i => -B.w i) hrepr
    simpa [arch_eq_zero] using hlo

lemma localGauge_exact (B : LocalBox d E) (v : FinPlace E) (hd : B.UnitDet v)
    (he : B.Exact v) (x : Fin d → E) : ∃ a : E, v.abv a = B.localGauge v hd x := by
  choose a ha using he
  simpa [Gauge.sup, localGauge, ha, Real.exp_neg] using
    sup_mem_value v.place (fun i => (a i)⁻¹ * (B.basisOfUnitDet v hd).repr x i)

lemma localGauge_std (B : LocalBox d E) (v : FinPlace E) (hd : B.UnitDet v)
    (hstd : B = std) : B.localGauge v hd = Gauge.sup v.place := by
  subst hstd
  have hb : (std (d := d) (E := E)).basisOfUnitDet v hd = Pi.basisFun E (Fin d) :=
    DFunLike.coe_injective ((std (d := d) (E := E)).coe_basisOfUnitDet v hd)
  funext x
  rw [localGauge, hb]
  simp [std, Gauge.sup]

lemma localGauge_le_one_iff (B : LocalBox d E) (v : FinPlace E) (hd : B.UnitDet v)
    (x : Fin d → E) : B.localGauge v hd x ≤ 1 ↔ B.Contains v x := by
  let b := B.basisOfUnitDet v hd
  constructor
  · intro hx
    refine ⟨fun i => b.repr x i, fun i => ?_, ?_⟩
    · have hl : Real.exp (-B.w i) * v.abv (b.repr x i) ≤ 1 :=
        (le_ciSup (f := fun j => Real.exp (-B.w j) * v.abv (b.repr x j))
          (Set.finite_range _).bddAbove i).trans hx
      rwa [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at hl
    · rw [← B.coe_basisOfUnitDet v hd, b.sum_repr]
  · rintro ⟨c, hc, rfl⟩
    have hrepr : ∀ i, b.repr (∑ j, c j • B.b j) i = c i := by
      intro i
      rw [← B.coe_basisOfUnitDet v hd]
      simp [b, Finsupp.single_apply]
    refine Real.iSup_le (fun i => ?_) zero_le_one
    rw [hrepr i, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    exact hc i

lemma contains_of_localGauge_le_one (B : LocalBox d E) (v : FinPlace E) (hd : B.UnitDet v)
    {x : Fin d → E} (hx : B.localGauge v hd x ≤ 1) : B.Contains v x :=
  (B.localGauge_le_one_iff v hd x).mp hx

/-- Global adelic gauge built from a family of finite-place `LocalBox`es. -/
def boxGauge (F : FinPlace E → LocalBox d E) (hd : ∀ v, (F v).UnitDet v) :
    Place E → (Fin d → E) → ℝ
  | .inf w => Gauge.sup (Place.inf w)
  | .fin v => (F v).localGauge v (hd v)

/-- Global `𝓞 E`-lattice cut out by a family of finite-place `LocalBox`es. -/
def boxLattice (F : FinPlace E → LocalBox d E) : Set (Fin d → E) :=
  {x | ∀ v : FinPlace E, (F v).Contains v x}

lemma mem_boxLattice_iff (F : FinPlace E → LocalBox d E) (hd : ∀ v, (F v).UnitDet v)
    (x : Fin d → E) :
    x ∈ boxLattice F ↔ ∀ v : FinPlace E, boxGauge F hd (Place.fin v) x ≤ 1 :=
  forall_congr' fun v => ((F v).localGauge_le_one_iff v (hd v) x).symm

lemma mem_ball_boxGauge_iff (F : FinPlace E → LocalBox d E) (hd : ∀ v, (F v).UnitDet v)
    (t : ℝ) (x : Fin d → E) :
    x ∈ ball (boxGauge F hd) t ↔ x ∈ boxLattice F ∧ infNorm x ≤ Real.exp t := by
  constructor
  · intro hx
    refine ⟨(mem_boxLattice_iff F hd x).mpr fun v => ?_, ?_⟩
    · simpa [arch_eq_zero] using hx (Place.fin v)
    · refine infNorm_le_of_sup (Real.exp_pos t).le fun w => ?_
      simpa [boxGauge, arch_eq] using hx (Place.inf w)
  · rintro ⟨hlat, hinf⟩ v
    cases v with
    | inf w =>
      simpa [boxGauge, arch_eq] using (sup_inf_le_infNorm x w).trans hinf
    | fin v =>
      simpa [arch_eq_zero] using (mem_boxLattice_iff F hd x).mp hlat v

lemma boxGauge_good (F : FinPlace E → LocalBox d E) (hd : ∀ v, (F v).UnitDet v)
    (hcof : ∀ᶠ v in cofinite, F v = std) :
    Good (boxGauge F hd) := by
  refine good_of_eventuallyEq ?_ good_sup (Place.eventually_iff_fin.mpr ?_)
  · rintro (w | v)
    · exact isGauge_sup (Place.inf w)
    · exact (F v).localGauge_isGauge v (hd v)
  · exact hcof.mono fun v hv => (F v).localGauge_std v (hd v) hv

/-- Exact covolume bounds for a `boxGauge` whose boxes are standard outside a finite set `T`. -/
lemma boxGauge_cost_bounds (F : FinPlace E → LocalBox d E) (hd : ∀ v, (F v).UnitDet v)
    (T : Finset (FinPlace E)) (hT : ∀ v ∉ T, F v = std) :
    -(d : ℝ) * Real.log d - (∑ v ∈ T, v.place.weight * (F v).vol) ≤ cost (boxGauge F hd) ∧
      cost (boxGauge F hd) ≤ -(∑ v ∈ T, v.place.weight * (F v).vol) := by
  set V := ∑ v ∈ T, v.place.weight * (F v).vol
  have hcof : ∀ᶠ v in cofinite, F v = std :=
    T.finite_toSet.eventually_cofinite_notMem.mono hT
  have hG := boxGauge_good F hd hcof
  let f : Place E → ℝ := fun v => match v with
    | .inf _ => 0
    | .fin w => if w ∈ T then -(F w).vol else 0
  have hf_light : Light f := by
    rw [light_iff_eventually, Place.eventually_iff_fin]
    filter_upwards [T.finite_toSet.eventually_cofinite_notMem] with v hv
    exact ite_eq_right hv
  have hf_mean : HasMean f (-V) := by
    refine ⟨hf_light, ?_⟩
    have hs : Function.HasFiniteSupport (fun w : Place E => w.weight * f w) :=
      hf_light.hasFiniteSupport.mul_right Place.weight
    rw [mean_place, Place.finsum_split hs]
    simp only [f, mul_zero, Finset.sum_const_zero, zero_add]
    rw [finsum_eq_sum_of_support_subset _ (s := T)]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v hv => by simp [hv]
    · intro v hv
      by_contra h
      have hv' : v ∉ T := h
      exact hv (by simp [hv'])
  have hlogDet_fin : ∀ v : FinPlace E,
      logDet (Place.fin v) (boxGauge F hd (Place.fin v)) (Pi.basisFun E (Fin d)) = f (Place.fin v) := by
    intro v
    change logDet v.place ((F v).localGauge v (hd v)) (Pi.basisFun E (Fin d)) = _
    rw [(F v).localGauge_logDet_eq v (hd v)]
    dsimp only [f]
    split
    · rfl
    · rename_i hnv; rw [hT v hnv, vol_std, neg_zero]
  constructor
  · have hlo := ((hasMean_arch (-(d : ℝ) * Real.log d)).add hf_mean).le
      (hG.hasMean_logDet (Pi.basisFun E (Fin d))) (by
        rintro (w | v)
        · simp only [f, add_zero, boxGauge, neg_mul]
          simpa [Fintype.card_fin, arch_eq] using le_logDet_sup (P := Place E) (ι := Fin d) (Place.inf w)
        · rw [arch_eq_zero (by simp), zero_add, hlogDet_fin v])
    linarith
  · exact (hG.hasMean_logDet (Pi.basisFun E (Fin d))).le hf_mean (by
      rintro (w | v)
      · exact logDet_sup_le_zero (Place.inf w)
      · rw [hlogDet_fin v])

lemma boxGauge_rounds (F : FinPlace E → LocalBox d E) (hd : ∀ v, (F v).UnitDet v)
    (A : Finset (FinPlace E)) (hE_exact : ∀ v ∉ A, (F v).Exact v)
    {E_round : Place E → ℝ}
    (hbudget : ∀ {X : Type} (g : Place E → X → ℝ), (∀ v x, 0 ≤ g v x) →
      (∀ v ∉ (A : Set (FinPlace E)).image Place.fin, ¬ v.IsInf → ∀ x, ∃ a : E, v.abv a = g v x) →
      Rounds g E_round) :
    Rounds (boxGauge F hd) E_round := by
  refine hbudget (boxGauge F hd) ?_ ?_
  · rintro (w | v) x
    · exact Gauge.sup_nonneg (Place.inf w) x
    · exact ((F v).localGauge_isGauge v (hd v)).nonneg x
  · rintro (w | v) hv hnf x
    · exact (hnf rfl).elim
    · exact (F v).localGauge_exact v (hd v) (hE_exact v fun h => hv ⟨v, h, rfl⟩) x

/-! ### Lattice successive minima `l_j` and Minkowski's Second Theorem (`eq:Dminima`) -/

/-- The `i`-th logarithmic lattice minimum (0-indexed: `i = 0` is `l_1`, `i = 1` is `l_2`)
for the lattice `boxLattice F` in the `‖·‖_∞` norm. -/
def latticeMin (F : FinPlace E → LocalBox d E) (i : ℕ) : ℝ :=
  minimum E {x ∈ boxLattice F | x ≠ 0} (fun x => Real.log (infNorm x)) i

lemma discreteCost_boxLattice (F : FinPlace E → LocalBox d E) (hd : ∀ v, (F v).UnitDet v)
    (hcof : ∀ᶠ v in cofinite, F v = std) :
    DiscreteCost E {x ∈ boxLattice F | x ≠ 0} (fun x => Real.log (infNorm x)) := by
  have hG := boxGauge_good F hd hcof
  obtain ⟨Er, hEr⟩ := hG.exists_rounds
  refine ⟨?_, ?_⟩
  · refine eq_top_iff.mpr fun x _ => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · exact Submodule.zero_mem _
    obtain ⟨a, ha0, ha⟩ := hG.represent hEr x
    have hmem : a • x ∈ {y ∈ boxLattice F | y ≠ 0} :=
      ⟨((mem_ball_boxGauge_iff F hd _ _).mp ha).1, smul_ne_zero ha0 hx⟩
    have hx' : x = a⁻¹ • (a • x) := by rw [inv_smul_smul₀ ha0]
    rw [hx']
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
  · intro t
    refine ((hG.finite t).image (fun x => Real.log (infNorm x))).subset ?_
    rintro _ ⟨x, ⟨⟨hxlat, hx0⟩, hxt⟩, rfl⟩
    refine ⟨x, (mem_ball_boxGauge_iff F hd t x).mpr ⟨hxlat, ?_⟩, rfl⟩
    exact (Real.log_le_iff_le_exp (infNorm_pos hx0)).mp hxt

lemma minHeight_le_latticeMin (F : FinPlace E → LocalBox d E) (hd : ∀ v, (F v).UnitDet v)
    (hcof : ∀ᶠ v in cofinite, F v = std) {i : ℕ} (hi : i < d) :
    minHeight (boxGauge F hd) i ≤ latticeMin F i := by
  have hG := boxGauge_good F hd hcof
  have hdL := discreteCost_boxLattice F hd hcof
  have hfr : Module.finrank E (Fin d → E) = d := by simp
  refine hG.discrete.minimum_compare hdL (hfr.symm ▸ hi) (lowSpan_le fun x hx hxt => ?_)
  refine mem_lowSpan (Set.mem_univ x) ?_
  have hxball : x ∈ ball (boxGauge F hd) (latticeMin F i) :=
    (mem_ball_boxGauge_iff F hd _ x).mpr
      ⟨hx.1, (Real.log_le_iff_le_exp (infNorm_pos hx.2)).mp hxt⟩
  exact hG.height_le_of_mem hxball hx.2

lemma latticeMin_le_minHeight_add (F : FinPlace E → LocalBox d E) (hd : ∀ v, (F v).UnitDet v)
    (hcof : ∀ᶠ v in cofinite, F v = std) {Er : Place E → ℝ} (hEr : Rounds (boxGauge F hd) Er)
    {i : ℕ} (hi : i < d) :
    latticeMin F i ≤ minHeight (boxGauge F hd) i + fieldLoss E + mean Er := by
  have hG := boxGauge_good F hd hcof
  have hdL := discreteCost_boxLattice F hd hcof
  have hfr : Module.finrank E (Fin d → E) = d := by simp
  refine hdL.minimum_compare hG.discrete (hfr.symm ▸ hi) (lowSpan_le fun x _ hxt => ?_)
  rcases eq_or_ne x 0 with rfl | hx
  · exact Submodule.zero_mem _
  obtain ⟨a, ha0, ha⟩ := hG.represent hEr x
  have hball := (mem_ball_boxGauge_iff F hd _ _).mp ha
  have hmem : a • x ∈ lowSpan E {y ∈ boxLattice F | y ≠ 0} (fun y => Real.log (infNorm y))
      (minHeight (boxGauge F hd) i + fieldLoss E + mean Er) := by
    refine mem_lowSpan ⟨hball.1, smul_ne_zero ha0 hx⟩ ?_
    have hlog := (Real.log_le_iff_le_exp (infNorm_pos (smul_ne_zero ha0 hx))).mpr hball.2
    linarith
  have hx' : x = a⁻¹ • (a • x) := by rw [inv_smul_smul₀ ha0]
  rw [hx']
  exact Submodule.smul_mem _ _ hmem

/-- **Minkowski's Second Theorem for `LocalBox` lattices (`spectral-main.tex` eq. `eq:Dminima`)**:
the sum of the `d` logarithmic successive minima equals `-∑_{v fin} n_v vol(F v)` up to
an explicit constant depending only on `E`, `d`, and the rounding budget `Er`. -/
theorem sum_latticeMin_bounds (F : FinPlace E → LocalBox d E) (hd : ∀ v, (F v).UnitDet v)
    (T : Finset (FinPlace E)) (hT : ∀ v ∉ T, F v = std)
    {Er : Place E → ℝ} (hEr : Rounds (boxGauge F hd) Er) :
    -(d : ℝ) * Real.log d - (∑ v ∈ T, v.place.weight * (F v).vol) ≤
        ∑ i ∈ Finset.range d, latticeMin F i ∧
      ∑ i ∈ Finset.range d, latticeMin F i ≤
        -(∑ v ∈ T, v.place.weight * (F v).vol) + d * (loss d Er + fieldLoss E + mean Er) := by
  have hcof : ∀ᶠ v in cofinite, F v = std :=
    T.finite_toSet.eventually_cofinite_notMem.mono hT
  have hG := boxGauge_good F hd hcof
  have hfr : Module.finrank E (Fin d → E) = d := by simp
  have hsum := hG.sum_minHeight hEr
  rw [hfr] at hsum
  have hcost := boxGauge_cost_bounds F hd T hT
  have hlo : ∑ i ∈ Finset.range d, minHeight (boxGauge F hd) i ≤
      ∑ i ∈ Finset.range d, latticeMin F i :=
    Finset.sum_le_sum fun i hi => minHeight_le_latticeMin F hd hcof (Finset.mem_range.mp hi)
  have hhi : ∑ i ∈ Finset.range d, latticeMin F i ≤
      ∑ i ∈ Finset.range d, (minHeight (boxGauge F hd) i + fieldLoss E + mean Er) :=
    Finset.sum_le_sum fun i hi => latticeMin_le_minHeight_add F hd hcof hEr (Finset.mem_range.mp hi)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hhi
  constructor
  · linarith [hsum.1, hcost.1, hlo]
  · linarith [hsum.2, hcost.2, hhi]

/-- Existence of an `E`-basis inside `boxLattice F` realizing all successive minima `latticeMin`. -/
theorem exists_latticeMin_basis (F : FinPlace E → LocalBox d E) (hd : ∀ v, (F v).UnitDet v)
    (hcof : ∀ᶠ v in cofinite, F v = std) :
    ∃ B : Module.Basis (Fin d) E (Fin d → E),
      (∀ i, B i ∈ boxLattice F) ∧
      (∀ i, Real.log (infNorm (B i)) = latticeMin F i) := by
  have hdL := discreteCost_boxLattice F hd hcof
  obtain ⟨B, hBmem, hBlog⟩ := hdL.exists_basis (n := d) (by simp)
  exact ⟨B, fun i => (hBmem i).1, hBlog⟩

/-! ### Restriction to a line (`m_U(s)` and projective height `h_max(U)`) -/

/-- Logarithmic projective sup-height `h_max(U)` of a nonzero vector `z ∈ E^d`. -/
def projHeight {d : ℕ} (z : Fin d → E) : ℝ :=
  height (Gauge.sup (P := Place E)) z

lemma projHeight_nonneg {d : ℕ} (z : Fin d → E) : 0 ≤ projHeight z :=
  height_sup_nonneg z

lemma projHeight_smul {d : ℕ} {a : E} (ha : a ≠ 0) (z : Fin d → E) :
    projHeight (a • z) = projHeight z :=
  good_sup.height_smul ha z

/-- Minimum logarithmic `‖·‖_∞` norm of a nonzero lattice vector on the line `E ∙ z`:
`m_U = inf { log ‖x‖_∞ : 0 ≠ x ∈ (E ∙ z) ∩ boxLattice F }`. -/
def lineMin (F : FinPlace E → LocalBox d E) (z : Fin d → E) : ℝ :=
  sInf ((fun x => Real.log (infNorm x)) '' {x ∈ boxLattice F | x ≠ 0 ∧ x ∈ Submodule.span E {z}})

lemma lineMin_set_nonempty (F : FinPlace E → LocalBox d E) (hd : ∀ v, (F v).UnitDet v)
    (hcof : ∀ᶠ v in cofinite, F v = std) {z : Fin d → E} (hz : z ≠ 0) :
    {x ∈ boxLattice F | x ≠ 0 ∧ x ∈ Submodule.span E {z}}.Nonempty := by
  have hG := boxGauge_good F hd hcof
  obtain ⟨Er, hEr⟩ := hG.exists_rounds
  obtain ⟨a, ha0, ha⟩ := hG.represent hEr z
  exact ⟨a • z, ((mem_ball_boxGauge_iff F hd _ _).mp ha).1, smul_ne_zero ha0 hz,
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)⟩

lemma height_le_log_infNorm_of_mem_line (F : FinPlace E → LocalBox d E)
    (hd : ∀ v, (F v).UnitDet v) (hcof : ∀ᶠ v in cofinite, F v = std)
    {z x : Fin d → E} (hxlat : x ∈ boxLattice F) (hx0 : x ≠ 0)
    (hxline : x ∈ Submodule.span E {z}) :
    height (boxGauge F hd) z ≤ Real.log (infNorm x) := by
  have hG := boxGauge_good F hd hcof
  rw [Submodule.mem_span_singleton] at hxline
  obtain ⟨a, rfl⟩ := hxline
  have ha0 : a ≠ 0 := by rintro rfl; exact hx0 (zero_smul _ _)
  rw [← hG.height_smul ha0 z]
  have hxball : a • z ∈ ball (boxGauge F hd) (Real.log (infNorm (a • z))) :=
    (mem_ball_boxGauge_iff F hd _ _).mpr ⟨hxlat, (Real.exp_log (infNorm_pos hx0)).symm.le⟩
  exact hG.height_le_of_mem hxball hx0

/-- Lower bound `height (boxGauge F) z ≤ lineMin F z`. -/
lemma height_le_lineMin (F : FinPlace E → LocalBox d E) (hd : ∀ v, (F v).UnitDet v)
    (hcof : ∀ᶠ v in cofinite, F v = std) {z : Fin d → E} (hz : z ≠ 0) :
    height (boxGauge F hd) z ≤ lineMin F z := by
  refine le_csInf ((lineMin_set_nonempty F hd hcof hz).image _) ?_
  rintro _ ⟨x, ⟨hxlat, hx0, hxline⟩, rfl⟩
  exact height_le_log_infNorm_of_mem_line F hd hcof hxlat hx0 hxline

/-- Upper bound `lineMin F z ≤ height (boxGauge F) z + fieldLoss E + mean Er`. -/
lemma lineMin_le_height_add (F : FinPlace E → LocalBox d E) (hd : ∀ v, (F v).UnitDet v)
    (hcof : ∀ᶠ v in cofinite, F v = std) {Er : Place E → ℝ} (hEr : Rounds (boxGauge F hd) Er)
    {z : Fin d → E} (hz : z ≠ 0) :
    lineMin F z ≤ height (boxGauge F hd) z + fieldLoss E + mean Er := by
  have hG := boxGauge_good F hd hcof
  obtain ⟨a, ha0, ha⟩ := hG.represent hEr z
  have hball := (mem_ball_boxGauge_iff F hd _ _).mp ha
  have hbdd : BddBelow ((fun x => Real.log (infNorm x)) ''
      {x ∈ boxLattice F | x ≠ 0 ∧ x ∈ Submodule.span E {z}}) := by
    refine ⟨height (boxGauge F hd) z, ?_⟩
    rintro _ ⟨x, ⟨hxlat, hx0, hxline⟩, rfl⟩
    exact height_le_log_infNorm_of_mem_line F hd hcof hxlat hx0 hxline
  refine (csInf_le hbdd ⟨a • z, ⟨hball.1, smul_ne_zero ha0 hz,
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)⟩, rfl⟩).trans ?_
  exact (Real.log_le_iff_le_exp (infNorm_pos (smul_ne_zero ha0 hz))).mpr hball.2

lemma latticeMin_zero_le_lineMin (F : FinPlace E → LocalBox d E) (hd : ∀ v, (F v).UnitDet v)
    (hcof : ∀ᶠ v in cofinite, F v = std) {z : Fin d → E} (hz : z ≠ 0) :
    latticeMin F 0 ≤ lineMin F z := by
  have hdL := discreteCost_boxLattice F hd hcof
  refine le_csInf ((lineMin_set_nonempty F hd hcof hz).image _) ?_
  rintro _ ⟨x, ⟨hxlat, hx0, _⟩, rfl⟩
  exact hdL.minimum_zero_le ⟨hxlat, hx0⟩ hx0

lemma lineMin_eq_latticeMin_zero_of_mem (F : FinPlace E → LocalBox d E)
    (hd : ∀ v, (F v).UnitDet v) (hcof : ∀ᶠ v in cofinite, F v = std)
    {z : Fin d → E} (hzlat : z ∈ boxLattice F) (hz0 : z ≠ 0)
    (hzmin : Real.log (infNorm z) = latticeMin F 0) :
    lineMin F z = latticeMin F 0 := by
  apply le_antisymm
  · have hbdd : BddBelow ((fun x => Real.log (infNorm x)) ''
        {x ∈ boxLattice F | x ≠ 0 ∧ x ∈ Submodule.span E {z}}) :=
      ⟨latticeMin F 0, by
        rintro _ ⟨x, ⟨hxlat, hx0, _⟩, rfl⟩
        exact (discreteCost_boxLattice F hd hcof).minimum_zero_le ⟨hxlat, hx0⟩ hx0⟩
    refine (csInf_le hbdd ⟨z, ⟨hzlat, hz0, Submodule.mem_span_singleton_self z⟩, rfl⟩).trans ?_
    exact hzmin.le
  · exact latticeMin_zero_le_lineMin F hd hcof hz0

/-! ### Explicit 2D unimodular box coordinate estimates (for `eq:Dline`) -/

/-- Explicit linear form extracting the second coordinate `c_1` in a 2D frame `(b 0, b 1)`:
`c_1 = det⁻¹ * (b 0 0 * x 1 - b 0 1 * x 0)`. -/
def coord1Form (b : Fin 2 → Fin 2 → E) (d_val : E) : (Fin 2 → E) →ₗ[E] E :=
  d_val⁻¹ • ((b 0 0) • LinearMap.proj (R := E) (φ := fun _ : Fin 2 => E) 1 -
    (b 0 1) • LinearMap.proj (R := E) (φ := fun _ : Fin 2 => E) 0)

omit [NumberField E] in
lemma coord1Form_apply (b : Fin 2 → Fin 2 → E) (d_val : E) (x : Fin 2 → E) :
    coord1Form b d_val x = d_val⁻¹ * (b 0 0 * x 1 - b 0 1 * x 0) := by
  simp [coord1Form, smul_eq_mul]

lemma repr_one_eq_coord1Form (B : LocalBox 2 E) (v : FinPlace E) (hd : B.UnitDet v)
    (x : Fin 2 → E) :
    (B.basisOfUnitDet v hd).repr x 1 = coord1Form B.b B.det x := by
  let b := B.basisOfUnitDet v hd
  have hx := (b.sum_repr x).symm
  rw [Fin.sum_univ_two, B.coe_basisOfUnitDet v hd] at hx
  have hx0 : x 0 = b.repr x 0 * B.b 0 0 + b.repr x 1 * B.b 1 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hx 0
  have hx1 : x 1 = b.repr x 0 * B.b 0 1 + b.repr x 1 * B.b 1 1 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hx 1
  have hdet0 : B.det ≠ 0 := by
    intro h; rw [UnitDet, h, map_zero] at hd; exact zero_ne_one hd
  rw [coord1Form_apply, eq_inv_mul_iff_mul_eq₀ hdet0, B.det_fin_two, hx0, hx1]
  ring

lemma repr_zero_eq_cramer (B : LocalBox 2 E) (v : FinPlace E) (hd : B.UnitDet v)
    (x : Fin 2 → E) :
    (B.basisOfUnitDet v hd).repr x 0 = B.det⁻¹ * (x 0 * B.b 1 1 - x 1 * B.b 1 0) := by
  let b := B.basisOfUnitDet v hd
  have hx := (b.sum_repr x).symm
  rw [Fin.sum_univ_two, B.coe_basisOfUnitDet v hd] at hx
  have hx0 : x 0 = b.repr x 0 * B.b 0 0 + b.repr x 1 * B.b 1 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hx 0
  have hx1 : x 1 = b.repr x 0 * B.b 0 1 + b.repr x 1 * B.b 1 1 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hx 1
  have hdet0 : B.det ≠ 0 := by
    intro h; rw [UnitDet, h, map_zero] at hd; exact zero_ne_one hd
  rw [eq_inv_mul_iff_mul_eq₀ hdet0, B.det_fin_two, hx0, hx1]
  ring

lemma repr_one_eq_zero_iff (B : LocalBox 2 E) (v : FinPlace E) (hd : B.UnitDet v)
    {x : Fin 2 → E} (hx : x ≠ 0) :
    (B.basisOfUnitDet v hd).repr x 1 = 0 ↔ Submodule.span E {x} = Submodule.span E {B.b 0} := by
  let b := B.basisOfUnitDet v hd
  have hb0 : b 0 = B.b 0 := congrFun (B.coe_basisOfUnitDet v hd) 0
  constructor
  · intro h1
    set c0 := b.repr x 0
    have hsum : x = c0 • B.b 0 := by
      have := (b.sum_repr x).symm
      rw [Fin.sum_univ_two, h1, zero_smul, add_zero, hb0] at this
      exact this
    have hc0 : c0 ≠ 0 := by
      rintro h0; rw [h0, zero_smul] at hsum; exact hx hsum
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      exact ⟨c0, hsum.symm⟩
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      exact ⟨c0⁻¹, by rw [hsum, inv_smul_smul₀ hc0]⟩
  · intro hspan
    have hmem : x ∈ Submodule.span E {B.b 0} := hspan ▸ Submodule.mem_span_singleton_self x
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, rfl⟩ := hmem
    rw [← hb0, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_of_ne (by decide),
      smul_zero]

lemma sup_repr_eq_of_unimodular (B : LocalBox 2 E) (v : FinPlace E) (hu : B.Unimodular v)
    (x : Fin 2 → E) :
    Gauge.sup v.place (fun i => (B.basisOfUnitDet v hu.unitDet).repr x i) = Gauge.sup v.place x := by
  let b := B.basisOfUnitDet v hu.unitDet
  have hdet : v.abv B.det = 1 := hu.unitDet
  have h0 : v.abv (b.repr x 0) ≤ Gauge.sup v.place x := by
    have hc := B.repr_zero_eq_cramer v hu.unitDet x
    change v.abv ((B.basisOfUnitDet v hu.unitDet).repr x 0) ≤ Gauge.sup v.place x
    rw [hc, map_mul, map_inv₀, hdet, inv_one, one_mul, sub_eq_add_neg]
    refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_right (v.abv.nonneg _) (hu.integral 1 1)).trans (Gauge.le_sup v.place x 0)
    · rw [v.abv.map_neg, map_mul]
      exact (mul_le_of_le_one_right (v.abv.nonneg _) (hu.integral 1 0)).trans (Gauge.le_sup v.place x 1)
  have h1 : v.abv (b.repr x 1) ≤ Gauge.sup v.place x := by
    have hc := B.repr_one_eq_coord1Form v hu.unitDet x
    change v.abv ((B.basisOfUnitDet v hu.unitDet).repr x 1) ≤ Gauge.sup v.place x
    rw [hc, coord1Form_apply, map_mul, map_inv₀, hdet, inv_one, one_mul, sub_eq_add_neg]
    refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_left (v.abv.nonneg _) (hu.integral 0 0)).trans (Gauge.le_sup v.place x 1)
    · rw [v.abv.map_neg, map_mul]
      exact (mul_le_of_le_one_left (v.abv.nonneg _) (hu.integral 0 1)).trans (Gauge.le_sup v.place x 0)
  apply le_antisymm
  · refine Gauge.sup_le (Gauge.sup_nonneg _ _) fun i => ?_
    fin_cases i
    · exact h0
    · exact h1
  · refine Gauge.sup_le (Gauge.sup_nonneg _ _) fun j => ?_
    have hx := (b.sum_repr x).symm
    rw [Fin.sum_univ_two, B.coe_basisOfUnitDet v hu.unitDet] at hx
    have hxj : x j = b.repr x 0 * B.b 0 j + b.repr x 1 * B.b 1 j := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hx j
    change v.abv (x j) ≤ Gauge.sup v.place (fun i => b.repr x i)
    rw [hxj]
    refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_right (v.abv.nonneg _) (hu.integral 0 j)).trans
        (Gauge.le_sup v.place (fun i => b.repr x i) 0)
    · rw [map_mul]
      exact (mul_le_of_le_one_right (v.abv.nonneg _) (hu.integral 1 j)).trans
        (Gauge.le_sup v.place (fun i => b.repr x i) 1)

lemma localGauge_eq_of_snd_zero (B : LocalBox 2 E) (v : FinPlace E) (hu : B.Unimodular v)
    {x : Fin 2 → E} (h1 : (B.basisOfUnitDet v hu.unitDet).repr x 1 = 0) :
    B.localGauge v hu.unitDet x = Real.exp (-B.w 0) * Gauge.sup v.place x := by
  let b := B.basisOfUnitDet v hu.unitDet
  have hsup : Gauge.sup v.place x = v.abv (b.repr x 0) := by
    rw [← B.sup_repr_eq_of_unimodular v hu x]
    apply le_antisymm
    · refine Gauge.sup_le (v.abv.nonneg _) fun i => ?_
      fin_cases i
      · exact le_rfl
      · simp [b, h1]
    · exact Gauge.le_sup v.place (fun i => b.repr x i) 0
  rw [hsup]
  apply le_antisymm
  · refine Real.iSup_le (fun i => ?_) (mul_nonneg (Real.exp_pos _).le (v.abv.nonneg _))
    fin_cases i
    · exact le_rfl
    · simp [b, h1, mul_nonneg (Real.exp_pos _).le (v.abv.nonneg _)]
  · exact le_ciSup (f := fun i : Fin 2 => Real.exp (-B.w i) * v.abv (b.repr x i))
      (Set.finite_range _).bddAbove 0

lemma localGauge_le_of_antitone (B : LocalBox 2 E) (v : FinPlace E) (hu : B.Unimodular v)
    (hw : B.w 1 ≤ B.w 0) (x : Fin 2 → E) :
    B.localGauge v hu.unitDet x ≤ Real.exp (-B.w 1) * Gauge.sup v.place x := by
  let b := B.basisOfUnitDet v hu.unitDet
  rw [← B.sup_repr_eq_of_unimodular v hu x]
  refine Real.iSup_le (fun i => ?_) (mul_nonneg (Real.exp_pos _).le (Gauge.sup_nonneg _ _))
  have hexp : Real.exp (-B.w i) ≤ Real.exp (-B.w 1) := by
    fin_cases i
    · exact Real.exp_le_exp.mpr (neg_le_neg hw)
    · exact le_rfl
  exact mul_le_mul hexp (Gauge.le_sup v.place (fun j => b.repr x j) i)
    (v.abv.nonneg _) (Real.exp_pos _).le

lemma localGauge_ge_coord1 (B : LocalBox 2 E) (v : FinPlace E) (hd : B.UnitDet v) (x : Fin 2 → E) :
    Real.exp (-B.w 1) * v.abv (coord1Form B.b B.det x) ≤ B.localGauge v hd x := by
  rw [← B.repr_one_eq_coord1Form v hd x]
  exact le_ciSup (f := fun i : Fin 2 => Real.exp (-B.w i) * v.abv ((B.basisOfUnitDet v hd).repr x i))
    (Set.finite_range _).bddAbove 1

lemma localGauge_le_max_exp (B : LocalBox 2 E) (v : FinPlace E) (hu : B.Unimodular v)
    (hw : B.w 1 ≤ B.w 0) {x : Fin 2 → E} (hx : B.Contains v x) :
    Gauge.sup v.place x ≤ Real.exp (B.w 0) := by
  have hx' := (B.localGauge_le_one_iff v hu.unitDet x).mpr hx
  rw [← B.sup_repr_eq_of_unimodular v hu x]
  refine Gauge.sup_le (Real.exp_pos _).le fun i => ?_
  have hi := (le_ciSup (f := fun j : Fin 2 =>
    Real.exp (-B.w j) * v.abv ((B.basisOfUnitDet v hu.unitDet).repr x j))
    (Set.finite_range _).bddAbove i).trans hx'
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at hi
  refine hi.trans (Real.exp_le_exp.mpr ?_)
  fin_cases i
  · exact le_rfl
  · exact hw

end LocalBox

abbrev projHeight {d : ℕ} (z : Fin d → E) : ℝ := LocalBox.projHeight z

lemma projHeight_nonneg {d : ℕ} (z : Fin d → E) : 0 ≤ projHeight z :=
  LocalBox.projHeight_nonneg z

end LocalGeometry

/-! ## Section 2 · Slot Partitions, Resonant Primes, and Chebotarev Pole Counting (`eq:Dprime`) -/

section ChebotarevCounting

/-- A finite partition of `[u_min, u_max] ⊂ (0, ∞)` into bands with pairwise disjoint open
interiors. -/
structure SlotPartition (ι : Type) [Fintype ι] where
  piece : ι → Band
  disjoint_Ioo : ∀ i j, i ≠ j →
    Disjoint (Set.Ioo (piece i).lo (piece i).hi) (Set.Ioo (piece j).lo (piece j).hi)

/-- Reciprocal-frequency integral `R(f) = ∑_g ∫ f(g, u) du/u²` of a piecewise-constant profile. -/
def profileR {E ι : Type} [Field E] [NumberField E] [Fintype ι]
    (P : SlotPartition ι) (f : ι → Gal(E/ℚ) → ℝ) : ℝ :=
  ∑ i : ι, ∑ g : Gal(E/ℚ), f i g * (P.piece i).width

lemma profileR_nonneg {E ι : Type} [Field E] [NumberField E] [Fintype ι]
    (P : SlotPartition ι) {f : ι → Gal(E/ℚ) → ℝ} (hf : ∀ i g, 0 ≤ f i g) :
    0 ≤ profileR P f :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun g _ =>
    mul_nonneg (hf i g) (P.piece i).width_pos.le

/-- Resonant primes for a band `I` at `[s, ρ * s]`: primes `p` with `[s/p, ρ*s/p] ⊆ [I.lo, I.hi]`,
equivalently `ρ * s / I.hi ≤ p ≤ s / I.lo`. -/
def resPrimes (I : Band) (s ρ : ℝ) : Finset Nat.Primes :=
  (PrimeEstimate.primes (Real.log (s / I.lo))).filter (fun p => ρ * s / I.hi ≤ (p.val : ℝ))

lemma prime_pos_real (p : Nat.Primes) : (0 : ℝ) < (p.val : ℝ) := by
  exact_mod_cast p.property.pos

lemma prime_one_lt_real (p : Nat.Primes) : (1 : ℝ) < (p.val : ℝ) := by
  exact_mod_cast p.property.one_lt

lemma prime_log_pos_real (p : Nat.Primes) : 0 < Real.log (p.val : ℝ) :=
  Real.log_pos (prime_one_lt_real p)

lemma mem_resPrimes {I : Band} {s ρ : ℝ} (hs : 0 < s) {p : Nat.Primes} :
    p ∈ resPrimes I s ρ ↔ ρ * s / I.hi ≤ (p.val : ℝ) ∧ (p.val : ℝ) ≤ s / I.lo := by
  rw [resPrimes, Finset.mem_filter, PrimeEstimate.mem_primes,
    Real.log_le_log_iff (prime_pos_real p) (div_pos hs I.pos), and_comm]

lemma mem_resPrimes_iff_Icc {I : Band} {s ρ : ℝ} (hs : 0 < s) {p : Nat.Primes} :
    p ∈ resPrimes I s ρ ↔ I.lo ≤ s / (p.val : ℝ) ∧ ρ * s / (p.val : ℝ) ≤ I.hi := by
  rw [mem_resPrimes hs, div_le_iff₀ I.hi_pos, div_le_iff₀ (prime_pos_real p),
    le_div_iff₀ I.pos, le_div_iff₀ (prime_pos_real p), mul_comm (p.val : ℝ) I.hi,
    mul_comm I.lo (p.val : ℝ), and_comm]

lemma resPrimes_disjoint {ι : Type} [Fintype ι] (P : SlotPartition ι)
    {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ) {i j : ι} (hij : i ≠ j) :
    Disjoint (resPrimes (P.piece i) s ρ) (resPrimes (P.piece j) s ρ) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  have hi := (mem_resPrimes_iff_Icc hs).mp hpi
  have hj := (mem_resPrimes_iff_Icc hs).mp hpj
  have hlt : s / (p.val : ℝ) < ρ * s / (p.val : ℝ) := by
    have hsp : 0 < s / (p.val : ℝ) := div_pos hs (prime_pos_real p)
    rw [mul_div_assoc]
    exact lt_mul_of_one_lt_left hsp hρ
  let m := (s / (p.val : ℝ) + ρ * s / (p.val : ℝ)) / 2
  have hmi : m ∈ Set.Ioo (P.piece i).lo (P.piece i).hi :=
    ⟨by dsimp only [m]; linarith [hi.1, hlt], by dsimp only [m]; linarith [hi.2, hlt]⟩
  have hmj : m ∈ Set.Ioo (P.piece j).lo (P.piece j).hi :=
    ⟨by dsimp only [m]; linarith [hj.1, hlt], by dsimp only [m]; linarith [hj.2, hlt]⟩
  exact Set.disjoint_left.mp (P.disjoint_Ioo i j hij) hmi hmj

/-- All resonant primes across the partition pieces. -/
def allResPrimes {ι : Type} [Fintype ι] (P : SlotPartition ι) (s ρ : ℝ) : Finset Nat.Primes :=
  Finset.univ.biUnion fun i => resPrimes (P.piece i) s ρ

/-- All finite places of `E` lying above resonant primes of `P` at `[s, ρ * s]`. -/
def allResPlaces (E : Type) [Field E] [NumberField E] {ι : Type} [Fintype ι]
    (P : SlotPartition ι) (s ρ : ℝ) : Finset (FinPlace E) :=
  (allResPrimes P s ρ).biUnion fun p => pPlaces E p.val

lemma mem_allResPlaces {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι]
    (P : SlotPartition ι) (s ρ : ℝ) (v : FinPlace E) :
    v ∈ allResPlaces E P s ρ ↔ ∃ i : ι, v.resPrime ∈ resPrimes (P.piece i) s ρ := by
  simp only [allResPlaces, allResPrimes, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_pPlaces]
  constructor
  · rintro ⟨p, ⟨i, hpi⟩, hpv⟩
    have hpeq : v.resPrime = p := Subtype.ext hpv
    exact ⟨i, hpeq.symm ▸ hpi⟩
  · rintro ⟨i, hi⟩
    exact ⟨v.resPrime, ⟨i, hi⟩, rfl⟩

lemma resPrimes_large {ι : Type} [Fintype ι] (P : SlotPartition ι) (A : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {s ρ : ℝ}, B ≤ s → 1 ≤ ρ → ∀ (i : ι) (p : Nat.Primes),
      p ∈ resPrimes (P.piece i) s ρ → A ≤ (p.val : ℝ) := by
  let M : ℝ := ∑ i : ι, (P.piece i).hi
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => (P.piece i).hi_pos.le
  refine ⟨max 1 (max A 0 * (M + 1)), by positivity, fun {s ρ} hs hρ i p hp => ?_⟩
  have hspos : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hlo := (mem_resPrimes hspos).mp hp |>.1
  have hhi_le : (P.piece i).hi ≤ M + 1 :=
    (Finset.single_le_sum (f := fun j => (P.piece j).hi)
      (fun j _ => (P.piece j).hi_pos.le) (Finset.mem_univ i)).trans (by linarith)
  have h1 : max A 0 * (P.piece i).hi ≤ s :=
    (mul_le_mul_of_nonneg_left hhi_le (le_max_right A 0)).trans ((le_max_right 1 _).trans hs)
  have h2 : A * (P.piece i).hi ≤ ρ * s :=
    ((mul_le_mul_of_nonneg_right (le_max_left A 0) (P.piece i).hi_pos.le).trans h1).trans
      (le_mul_of_one_le_left hspos.le hρ)
  exact ((le_div_iff₀ (P.piece i).hi_pos).mpr h2).trans hlo

lemma allResPlaces_eventually {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι]
    (P : SlotPartition ι) {Q : FinPlace E → Prop} (hQ : ∀ᶠ v in cofinite, Q v) :
    ∃ B : ℝ, 0 < B ∧ ∀ {s ρ : ℝ}, B ≤ s → 1 ≤ ρ →
      ∀ v ∈ allResPlaces E P s ρ, Q v := by
  obtain ⟨A, hA⟩ := ((eventually_cofinite.mp hQ).image
    (fun v : FinPlace E => (v.resPrime.val : ℝ))).bddAbove
  obtain ⟨B, hBpos, hB⟩ := resPrimes_large P (A + 1)
  refine ⟨B, hBpos, fun {s ρ} hs hρ v hv => ?_⟩
  obtain ⟨i, hi⟩ := (mem_allResPlaces P s ρ v).mp hv
  by_contra hnv
  have hge := hB hs hρ i v.resPrime hi
  have hle : (v.resPrime.val : ℝ) ≤ A := hA ⟨v, hnv, rfl⟩
  linarith

lemma exists_delta_lt_len {ι : Type} [Fintype ι] (P : SlotPartition ι) :
    ∃ δ₁ > (0 : ℝ), δ₁ ≤ 1 ∧ ∀ i : ι, δ₁ < (P.piece i).len := by
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · let m := (Finset.univ : Finset ι).inf' hne fun i => (P.piece i).len
    have hm : 0 < m := (Finset.lt_inf'_iff hne).mpr fun i _ => (P.piece i).len_pos
    refine ⟨min 1 (m / 2), lt_min zero_lt_one (half_pos hm), min_le_left _ _, fun i => ?_⟩
    have hi : m ≤ (P.piece i).len := Finset.inf'_le (fun j => (P.piece j).len) (Finset.mem_univ i)
    exact (min_le_right _ _).trans_lt (by linarith)
  · exact ⟨1, zero_lt_one, le_rfl, fun i => (hne ⟨i, Finset.mem_univ i⟩).elim⟩

lemma exp_delta_ratio_le {I : Band} {δ : ℝ} (hδ : δ ≤ I.len) :
    Real.exp δ / I.hi ≤ 1 / I.lo := by
  rw [div_le_div_iff₀ I.hi_pos I.pos, one_mul, ← le_div_iff₀ I.pos, ← Band.exp_len]
  exact Real.exp_le_exp.mpr hδ

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- Unramified place weight above `p` on places with arithmetic Frobenius `φ`. -/
def unramFrobWeight (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (φ : Gal(E/ℚ)) (p : Nat.Primes) : ℝ :=
  ∑ v ∈ (pPlaces E p.val).filter (fun v => v.abv (NumberField.discr E) = 1 ∧ frob v = φ),
    v.place.weight

/-- Fixed-field Chebotarev asymptotic (Part (i) of `ChebotarevResult`):
for each `φ ∈ Gal(E/ℚ)`, `(∑_{p ≤ X} log p · unramFrobWeight E φ p) / X → 1 / [E : ℚ]`. -/
def HasChebotarevTheta (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] : Prop :=
  ∀ φ : Gal(E/ℚ),
    Tendsto (fun X : ℝ =>
      (∑ p ∈ PrimeEstimate.primes (Real.log X), Real.log p.val * unramFrobWeight E φ p) / X)
      atTop (𝓝 ((Module.finrank ℚ E : ℝ)⁻¹))

lemma unramFrobWeight_nonneg (φ : Gal(E/ℚ)) (p : Nat.Primes) :
    0 ≤ unramFrobWeight E φ p :=
  Finset.sum_nonneg fun v _ => v.place.weight_pos.le

omit [IsGalois ℚ E] in
lemma sum_weight_pPlaces (p : Nat.Primes) :
    ∑ v ∈ pPlaces E p.val, v.place.weight = 1 := by
  have hf : Function.HasFiniteSupport (fun w : Place E => if w.base = some p then w.weight else 0) :=
    (Place.finite_base E (some p)).subset fun w hw =>
      of_not_not fun h => hw (ite_eq_right h)
  have hbase := Place.sum_weight_base E (some p)
  rw [Place.finsum_split hf] at hbase
  simp only [Place.base_inf, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, zero_add] at hbase
  rw [← hbase]
  symm
  rw [finsum_eq_sum_of_support_subset _ (s := pPlaces E p.val)]
  · refine Finset.sum_congr rfl fun v hv => ?_
    have hres : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
    simp [Place.base_fin, hres]
  · intro v hv
    by_contra h
    have hne : v.resPrime ≠ p := fun heq => h (mem_pPlaces.mpr (congrArg Subtype.val heq))
    exact hv (by simp [Place.base_fin, hne])

lemma unramFrobWeight_le_one (φ : Gal(E/ℚ)) (p : Nat.Primes) :
    unramFrobWeight E φ p ≤ 1 := by
  rw [← sum_weight_pPlaces (E := E) p]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun v _ _ => v.place.weight_pos.le)

lemma sum_unramFrobWeight_eq_one_of_unram {p : Nat.Primes}
    (hunram : ∀ v ∈ pPlaces E p.val, v.abv (NumberField.discr E) = 1) :
    ∑ φ : Gal(E/ℚ), unramFrobWeight E φ p = 1 := by
  rw [← sum_weight_pPlaces (E := E) p]
  unfold unramFrobWeight
  calc
    ∑ φ : Gal(E/ℚ),
        ∑ v ∈ (pPlaces E p.val).filter (fun v => v.abv (NumberField.discr E) = 1 ∧ frob v = φ),
          v.place.weight
      = ∑ φ : Gal(E/ℚ),
          ∑ v ∈ (pPlaces E p.val).filter (fun v => frob v = φ), v.place.weight := by
        refine Finset.sum_congr rfl fun φ _ => Finset.sum_congr ?_ (fun _ _ => rfl)
        ext v
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hv, _, hf⟩ => ⟨hv, hf⟩, fun ⟨hv, hf⟩ => ⟨hv, hunram v hv, hf⟩⟩
    _ = ∑ v ∈ pPlaces E p.val, v.place.weight :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

lemma eventually_unramified_prime (E : Type) [Field E] [NumberField E] :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ p : Nat.Primes, B ≤ (p.val : ℝ) →
      ∀ v ∈ pPlaces E p.val, v.abv (NumberField.discr E) = 1 := by
  have hfin : {v : FinPlace E | v.abv (NumberField.discr E) ≠ 1}.Finite :=
    eventually_cofinite.mp (Place.eventually_iff_fin.mp
      (Place.eventually_one (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero E))))
  obtain ⟨A, hA⟩ := (hfin.image (fun v : FinPlace E => (v.resPrime.val : ℝ))).bddAbove
  refine ⟨max 2 (A + 1), le_max_left _ _, fun p hp v hv => ?_⟩
  by_contra hne
  have hle : (v.resPrime.val : ℝ) ≤ A := hA ⟨v, hne, rfl⟩
  have heq : v.resPrime.val = p.val := mem_pPlaces.mp hv
  rw [heq] at hle
  linarith [le_max_right 2 (A + 1)]

/-- Full Chebyshev prime-number asymptotic `(∑_{p ≤ X} log p) / X → 1`, deduced directly from
`HasChebotarevTheta E` by summing over `φ ∈ Gal(E/ℚ)`. -/
theorem chebyshev_of_chebotarevTheta (hCheb : HasChebotarevTheta E) :
    Tendsto (fun X : ℝ => (∑ p ∈ PrimeEstimate.primes (Real.log X), Real.log p.val) / X)
      atTop (𝓝 1) := by
  obtain ⟨B, hB2, hBunram⟩ := eventually_unramified_prime E
  have hsum_tend : Tendsto (fun X : ℝ =>
      (∑ φ : Gal(E/ℚ),
        ∑ p ∈ PrimeEstimate.primes (Real.log X), Real.log p.val * unramFrobWeight E φ p) / X)
      atTop (𝓝 1) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset Gal(E/ℚ)) (fun φ _ => hCheb φ)
    have hcard : (Finset.univ : Finset Gal(E/ℚ)).card = Module.finrank ℚ E := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    have hval : ∑ _φ : Gal(E/ℚ), (Module.finrank ℚ E : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
    rw [hval] at h1
    refine h1.congr' (.of_forall fun X => ?_)
    exact (Finset.sum_div ..).symm
  let C : ℝ := ∑ p ∈ PrimeEstimate.primes (Real.log B), Real.log p.val
  have hdiff : Tendsto (fun X : ℝ =>
      ((∑ p ∈ PrimeEstimate.primes (Real.log X), Real.log p.val) -
        ∑ φ : Gal(E/ℚ),
          ∑ p ∈ PrimeEstimate.primes (Real.log X), Real.log p.val * unramFrobWeight E φ p) / X)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := C) |>.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hX]
    refine div_le_div_of_nonneg_right ?_ hX.le
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ p ∈ PrimeEstimate.primes (Real.log X),
        0 ≤ Real.log p.val - Real.log p.val * ∑ φ : Gal(E/ℚ), unramFrobWeight E φ p := by
      intro p _
      have hle : ∑ φ : Gal(E/ℚ), unramFrobWeight E φ p ≤ 1 := by
        rw [← sum_weight_pPlaces (E := E) p]
        unfold unramFrobWeight
        calc
          ∑ φ : Gal(E/ℚ),
              ∑ v ∈ (pPlaces E p.val).filter (fun v => v.abv (NumberField.discr E) = 1 ∧ frob v = φ),
                v.place.weight
            ≤ ∑ φ : Gal(E/ℚ),
                ∑ v ∈ (pPlaces E p.val).filter (fun v => frob v = φ), v.place.weight :=
              Finset.sum_le_sum fun φ _ => Finset.sum_le_sum_of_subset_of_nonneg
                (fun v hv => by
                  simp only [Finset.mem_filter] at hv ⊢
                  exact ⟨hv.1, hv.2.2⟩)
                (fun v _ _ => v.place.weight_pos.le)
          _ = ∑ v ∈ pPlaces E p.val, v.place.weight :=
              Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      nlinarith [prime_log_pos_real p]
    rw [abs_of_nonneg (Finset.sum_nonneg hterm)]
    calc
      ∑ p ∈ PrimeEstimate.primes (Real.log X),
          (Real.log p.val - Real.log p.val * ∑ φ : Gal(E/ℚ), unramFrobWeight E φ p)
        ≤ ∑ p ∈ (PrimeEstimate.primes (Real.log X)).filter (fun p => (p.val : ℝ) ≤ B),
            Real.log p.val := by
          rw [← Finset.sum_filter_add_sum_filter_not (PrimeEstimate.primes (Real.log X))
            (fun p => (p.val : ℝ) ≤ B)]
          have hzero : ∑ p ∈ (PrimeEstimate.primes (Real.log X)).filter (fun p => ¬ (p.val : ℝ) ≤ B),
              (Real.log p.val - Real.log p.val * ∑ φ : Gal(E/ℚ), unramFrobWeight E φ p) = 0 := by
            refine Finset.sum_eq_zero fun p hp => ?_
            have hge : B ≤ (p.val : ℝ) := le_of_not_ge (Finset.mem_filter.mp hp).2
            rw [sum_unramFrobWeight_eq_one_of_unram (hBunram p hge), mul_one, sub_self]
          rw [hzero, add_zero]
          refine Finset.sum_le_sum fun p _ => ?_
          have hnn : 0 ≤ ∑ φ : Gal(E/ℚ), unramFrobWeight E φ p :=
            Finset.sum_nonneg fun φ _ => unramFrobWeight_nonneg φ p
          nlinarith [prime_log_pos_real p]
      _ ≤ C := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => (prime_log_pos_real p).le)
          intro p hp
          rw [PrimeEstimate.mem_primes]
          exact Real.log_le_log (prime_pos_real p) (Finset.mem_filter.mp hp).2
  have hadd := hsum_tend.add hdiff
  rw [add_zero] at hadd
  refine hadd.congr' (.of_forall fun X => ?_)
  ring

private lemma tendsto_scaled_theta {w : Nat.Primes → ℝ} {L a : ℝ}
    (hw : Tendsto (fun X : ℝ => (∑ p ∈ PrimeEstimate.primes (Real.log X), Real.log p.val * w p) / X)
      atTop (𝓝 L))
    (ha : 0 < a) :
    Tendsto (fun s : ℝ =>
      (∑ p ∈ PrimeEstimate.primes (Real.log (a * s)), Real.log p.val * w p) / s)
      atTop (𝓝 (a * L)) := by
  have h1 := (hw.comp (Tendsto.const_mul_atTop ha tendsto_id)).const_mul a
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  simp only [Function.comp_apply, id_eq]
  field_simp

private lemma interval_sum_tendsto {w : Nat.Primes → ℝ} {L a b : ℝ}
    (hw_nn : ∀ p, 0 ≤ w p) (hw_le : ∀ p, w p ≤ 1)
    (hw : Tendsto (fun X : ℝ => (∑ p ∈ PrimeEstimate.primes (Real.log X), Real.log p.val * w p) / X)
      atTop (𝓝 L))
    (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun s : ℝ =>
      (∑ p ∈ (PrimeEstimate.primes (Real.log (b * s))).filter (fun p => a * s ≤ (p.val : ℝ)),
        Real.log p.val * w p) / s)
      atTop (𝓝 ((b - a) * L)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hsub := (tendsto_scaled_theta hw hb).sub (tendsto_scaled_theta hw ha)
  rw [← sub_mul] at hsub
  have hlog_div : Tendsto (fun s : ℝ => Real.log (a * s) / s) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (Tendsto.const_mul_atTop ha tendsto_id)
    have h2 := h1.const_mul a
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    simp only [Function.comp_apply, id_eq, pow_one, one_mul, add_zero]
    field_simp
  have hbd_diff : Tendsto (fun s : ℝ =>
      ((∑ p ∈ (PrimeEstimate.primes (Real.log (b * s))).filter (fun p => a * s ≤ (p.val : ℝ)),
          Real.log p.val * w p) -
       ((∑ p ∈ PrimeEstimate.primes (Real.log (b * s)), Real.log p.val * w p) -
        (∑ p ∈ PrimeEstimate.primes (Real.log (a * s)), Real.log p.val * w p))) / s)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlog_div
    filter_upwards [eventually_gt_atTop (max 0 (1 / a))] with s hs
    have hs0 : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs
    have has1 : 1 < a * s := by
      have : 1 / a < s := lt_of_le_of_lt (le_max_right _ _) hs
      rwa [div_lt_iff₀ ha, mul_comm] at this
    have hsub_fin : PrimeEstimate.primes (Real.log (a * s)) ⊆ PrimeEstimate.primes (Real.log (b * s)) := by
      intro p hp
      rw [PrimeEstimate.mem_primes] at hp ⊢
      exact hp.trans (Real.log_le_log (mul_pos ha hs0) (mul_le_mul_of_nonneg_right hab hs0.le))
    rw [← Finset.sum_sdiff_eq_sub hsub_fin]
    have hpart : (PrimeEstimate.primes (Real.log (b * s))).filter (fun p => a * s ≤ (p.val : ℝ)) =
        (PrimeEstimate.primes (Real.log (b * s)) \ PrimeEstimate.primes (Real.log (a * s))) ∪
        (PrimeEstimate.primes (Real.log (b * s))).filter (fun p => (p.val : ℝ) = a * s) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, PrimeEstimate.mem_primes,
        Real.log_le_log_iff (prime_pos_real p) (mul_pos ha hs0),
        Real.log_le_log_iff (prime_pos_real p) (mul_pos hb hs0)]
      constructor
      · rintro ⟨hpb, hpa⟩
        rcases eq_or_lt_of_le hpa with h | h
        · exact Or.inr ⟨hpb, h.symm⟩
        · exact Or.inl ⟨hpb, not_le.mpr h⟩
      · rintro (⟨hpb, hpa⟩ | ⟨hpb, hpa⟩)
        · exact ⟨hpb, le_of_lt (not_le.mp hpa)⟩
        · exact ⟨hpb, hpa.ge⟩
    have hdisj : Disjoint
        (PrimeEstimate.primes (Real.log (b * s)) \ PrimeEstimate.primes (Real.log (a * s)))
        ((PrimeEstimate.primes (Real.log (b * s))).filter (fun p => (p.val : ℝ) = a * s)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_sdiff.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      rw [PrimeEstimate.mem_primes, Real.log_le_log_iff (prime_pos_real p) (mul_pos ha hs0)] at h1
      exact h1 h2.le
    rw [hpart, Finset.sum_union hdisj, add_sub_cancel_left]
    let S_eq := (PrimeEstimate.primes (Real.log (b * s))).filter (fun p => (p.val : ℝ) = a * s)
    have hcard_le : S_eq.card ≤ 1 := Finset.card_le_one.mpr fun p hp q hq => by
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      exact Subtype.ext (Nat.cast_injective (hp'.trans hq'.symm))
    have hsum_nn : 0 ≤ ∑ p ∈ S_eq, Real.log p.val * w p :=
      Finset.sum_nonneg fun p _ => mul_nonneg (prime_log_pos_real p).le (hw_nn p)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs0, abs_of_nonneg hsum_nn]
    gcongr
    calc
      ∑ p ∈ S_eq, Real.log p.val * w p
        ≤ ∑ p ∈ S_eq, Real.log (a * s) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpeq := (Finset.mem_filter.mp hp).2
          rw [hpeq]
          exact mul_le_of_le_one_right (Real.log_nonneg has1.le) (hw_le p)
      _ = S_eq.card * Real.log (a * s) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * Real.log (a * s) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (Real.log_nonneg has1.le)
      _ = Real.log (a * s) := one_mul _
  have hcomb := hsub.add hbd_diff
  rw [add_zero] at hcomb
  refine hcomb.congr' (.of_forall fun s => ?_)
  ring

/-- Weighted resonant-prime sum for a piecewise-constant profile `f` twisted by `σ`:
`∑_i ∑_{p resonant for i} (log p) · ∑_{v | p} n_v f(i, φ_v⁻¹ σ)`. -/
def poleSum {ι : Type} [Fintype ι] (P : SlotPartition ι)
    (f : ι → Gal(E/ℚ) → ℝ) (σ : Gal(E/ℚ)) (s ρ : ℝ) : ℝ :=
  ∑ i : ι, ∑ p ∈ resPrimes (P.piece i) s ρ,
    Real.log p.val * ∑ v ∈ pPlaces E p.val, v.place.weight * f i ((frob v)⁻¹ * σ)

/-- **Fixed-field Chebotarev pole counting (`spectral-main.tex` eq. `eq:Dprime`)**:
as `s → ∞` at fixed `ρ = exp δ` (with `ρ / I.hi ≤ 1 / I.lo` for every piece `I`),
`poleSum P f σ s ρ / s → (1 / e) ∑_{i, g} f(i, g) (1 / I_i.lo - ρ / I_i.hi)`. -/
theorem chebotarev_pole_sum (hCheb : HasChebotarevTheta E)
    {ι : Type} [Fintype ι] (P : SlotPartition ι)
    (f : ι → Gal(E/ℚ) → ℝ) (σ : Gal(E/ℚ)) {ρ : ℝ} (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i : ι, ρ / (P.piece i).hi ≤ 1 / (P.piece i).lo) :
    Tendsto (fun s : ℝ => poleSum P f σ s ρ / s) atTop
      (𝓝 ((∑ i : ι, ∑ g : Gal(E/ℚ),
        f i g * (1 / (P.piece i).lo - ρ / (P.piece i).hi)) / (Module.finrank ℚ E : ℝ))) := by
  obtain ⟨B_unram, _, hBunram⟩ := eventually_unramified_prime E
  obtain ⟨B_res, _, hBres⟩ := resPrimes_large P B_unram
  have hpiece : ∀ i : ι,
      Tendsto (fun s : ℝ =>
        (∑ p ∈ resPrimes (P.piece i) s ρ,
          Real.log p.val * ∑ v ∈ pPlaces E p.val, v.place.weight * f i ((frob v)⁻¹ * σ)) / s)
        atTop (𝓝 ((∑ g : Gal(E/ℚ),
          f i g * (1 / (P.piece i).lo - ρ / (P.piece i).hi)) / (Module.finrank ℚ E : ℝ))) := by
    intro i
    have hphi : ∀ φ : Gal(E/ℚ),
        Tendsto (fun s : ℝ =>
          (∑ p ∈ resPrimes (P.piece i) s ρ,
            Real.log p.val * unramFrobWeight E φ p) / s)
          atTop (𝓝 ((1 / (P.piece i).lo - ρ / (P.piece i).hi) *
            (Module.finrank ℚ E : ℝ)⁻¹)) := by
      intro φ
      have h1 := interval_sum_tendsto (unramFrobWeight_nonneg (E := E) φ)
        (unramFrobWeight_le_one (E := E) φ) (hCheb φ)
        (div_pos (zero_lt_one.trans_le hρ1) (P.piece i).hi_pos) (hρ i)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [resPrimes, Finset.mem_filter, PrimeEstimate.mem_primes]
      rw [one_div_mul_eq_div, div_mul_eq_mul_div]
    have hsum_phi := tendsto_finsetSum (Finset.univ : Finset Gal(E/ℚ))
      (fun φ _ => (hphi φ).const_mul (f i (φ⁻¹ * σ)))
    have hlim_eq :
        ∑ φ : Gal(E/ℚ), f i (φ⁻¹ * σ) *
            ((1 / (P.piece i).lo - ρ / (P.piece i).hi) * (Module.finrank ℚ E : ℝ)⁻¹) =
        (∑ g : Gal(E/ℚ), f i g * (1 / (P.piece i).lo - ρ / (P.piece i).hi)) /
          (Module.finrank ℚ E : ℝ) := by
      let e : Gal(E/ℚ) ≃ Gal(E/ℚ) :=
        { toFun := fun φ => φ⁻¹ * σ
          invFun := fun g => σ * g⁻¹
          left_inv := fun φ => by simp
          right_inv := fun g => by simp [mul_assoc] }
      conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
      simp_rw [← mul_assoc]
      exact Equiv.sum_comp e (fun g => f i g * (1 / (P.piece i).lo - ρ / (P.piece i).hi) *
        (Module.finrank ℚ E : ℝ)⁻¹)
    rw [hlim_eq] at hsum_phi
    refine hsum_phi.congr' ?_
    filter_upwards [eventually_ge_atTop B_res] with s hs
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hunr := hBunram p (hBres hs hρ1 i p hp)
    rw [← Finset.mul_sum]
    have hinner : ∑ φ : Gal(E/ℚ), f i (φ⁻¹ * σ) * (Real.log p.val * unramFrobWeight E φ p) =
        Real.log p.val * ∑ v ∈ pPlaces E p.val, v.place.weight * f i ((frob v)⁻¹ * σ) := by
      simp_rw [mul_left_comm (f i _), ← Finset.mul_sum]
      congr 1
      unfold unramFrobWeight
      calc
        ∑ φ : Gal(E/ℚ), f i (φ⁻¹ * σ) *
            ∑ v ∈ (pPlaces E p.val).filter (fun v => v.abv (NumberField.discr E) = 1 ∧ frob v = φ),
              v.place.weight
          = ∑ φ : Gal(E/ℚ),
              ∑ v ∈ (pPlaces E p.val).filter (fun v => frob v = φ),
                v.place.weight * f i ((frob v)⁻¹ * σ) := by
            refine Finset.sum_congr rfl fun φ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr ?_ ?_
            · ext v
              simp only [Finset.mem_filter]
              exact ⟨fun ⟨hv, _, hf⟩ => ⟨hv, hf⟩, fun ⟨hv, hf⟩ => ⟨hv, hunr v hv, hf⟩⟩
            · intro v hv
              rw [(Finset.mem_filter.mp hv).2, mul_comm]
        _ = ∑ v ∈ pPlaces E p.val, v.place.weight * f i ((frob v)⁻¹ * σ) :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    exact hinner
  have htot := tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ => hpiece i)
  rw [← Finset.sum_div] at htot
  refine htot.congr' (.of_forall fun s => ?_)
  dsimp only [poleSum]
  exact (Finset.sum_div ..).symm

omit [IsGalois ℚ E] in
/-- Uniform `O(ρ - 1)` error between the Chebotarev pole-sum limit and `profileR P f / e`. -/
lemma poleSum_limit_sub_profileR_le {ι : Type} [Fintype ι] (P : SlotPartition ι)
    (f : ι → Gal(E/ℚ) → ℝ) {ρ : ℝ} (hρ1 : 1 ≤ ρ) :
    |(∑ i : ι, ∑ g : Gal(E/ℚ),
        f i g * (1 / (P.piece i).lo - ρ / (P.piece i).hi)) / (Module.finrank ℚ E : ℝ) -
      profileR P f / (Module.finrank ℚ E : ℝ)| ≤
    (ρ - 1) * (∑ i : ι, ∑ g : Gal(E/ℚ), |f i g| / (P.piece i).hi) / (Module.finrank ℚ E : ℝ) := by
  have he : (0 : ℝ) < Module.finrank ℚ E := Nat.cast_pos.mpr Module.finrank_pos
  rw [← sub_div, abs_div, abs_of_pos he]
  gcongr
  have hrew : (∑ i : ι, ∑ g : Gal(E/ℚ), f i g * (1 / (P.piece i).lo - ρ / (P.piece i).hi)) -
      profileR P f = -(ρ - 1) * ∑ i : ι, ∑ g : Gal(E/ℚ), f i g / (P.piece i).hi := by
    unfold profileR Band.width
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
    ring
  rw [hrew, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hρ1)]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  rw [abs_div, abs_of_pos (P.piece i).hi_pos]

/-- Primes leaving some piece in the step `s ↦ ρ * s` lie in `[ρ * s / I.hi, ρ^2 * s / I.hi]`. -/
def leavingPrimes {ι : Type} [Fintype ι] (P : SlotPartition ι) (s ρ : ℝ) : Finset Nat.Primes :=
  Finset.univ.biUnion fun i =>
    (PrimeEstimate.primes (Real.log (ρ ^ 2 * s / (P.piece i).hi))).filter
      (fun p => ρ * s / (P.piece i).hi ≤ (p.val : ℝ))

lemma mem_leavingPrimes_of_leave {ι : Type} [Fintype ι] (P : SlotPartition ι)
    {s ρ : ℝ} (hs : 0 < s) (hρ1 : 1 ≤ ρ) {i : ι} {p : Nat.Primes}
    (hp1 : p ∈ resPrimes (P.piece i) s ρ)
    (hp2 : p ∉ resPrimes (P.piece i) (ρ * s) ρ) :
    p ∈ leavingPrimes P s ρ := by
  have h1 := (mem_resPrimes hs).mp hp1
  have hρs : 0 < ρ * s := mul_pos (zero_lt_one.trans_le hρ1) hs
  have hhi_le : (p.val : ℝ) ≤ ρ * s / (P.piece i).lo :=
    h1.2.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left hs.le hρ1) (P.piece i).pos.le)
  have hlt : (p.val : ℝ) < ρ * (ρ * s) / (P.piece i).hi := by
    by_contra hge
    exact hp2 ((mem_resPrimes hρs).mpr ⟨not_lt.mp hge, hhi_le⟩)
  rw [leavingPrimes, Finset.mem_biUnion]
  refine ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨?_, h1.1⟩⟩
  rw [PrimeEstimate.mem_primes,
    Real.log_le_log_iff (prime_pos_real p)
      (div_pos (mul_pos (pow_pos (zero_lt_one.trans_le hρ1) 2) hs) (P.piece i).hi_pos)]
  have hsq : ρ ^ 2 * s / (P.piece i).hi = ρ * (ρ * s) / (P.piece i).hi := by ring
  rw [hsq]
  exact hlt.le

/-- Chebyshev bound on the total log size of primes leaving in one step `s ↦ ρ * s`:
`(∑_{p ∈ leavingPrimes P s ρ} log p) / s` is eventually bounded by `((ρ² - ρ) ∑ 1/I.hi) + ε`. -/
lemma leavingPrimes_log_sum_eventually (hCheb : HasChebotarevTheta E)
    {ι : Type} [Fintype ι] (P : SlotPartition ι) {ρ : ℝ} (hρ1 : 1 ≤ ρ) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ s : ℝ in atTop,
      (∑ p ∈ leavingPrimes P s ρ, Real.log p.val) ≤
        ((ρ ^ 2 - ρ) * (∑ i : ι, (1 / (P.piece i).hi)) + γ) * s := by
  have hcheb := chebyshev_of_chebotarevTheta hCheb
  have hpiece : ∀ i : ι,
      Tendsto (fun s : ℝ =>
        (∑ p ∈ (PrimeEstimate.primes (Real.log (ρ ^ 2 * s / (P.piece i).hi))).filter
          (fun p => ρ * s / (P.piece i).hi ≤ (p.val : ℝ)), Real.log p.val) / s)
        atTop (𝓝 ((ρ ^ 2 - ρ) * (1 / (P.piece i).hi))) := by
    intro i
    have hρpos : 0 < ρ := zero_lt_one.trans_le hρ1
    have hρle : ρ ≤ ρ ^ 2 := by nlinarith
    have h1 := interval_sum_tendsto (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (fun _ => le_rfl) (by simpa using hcheb)
      (div_pos hρpos (P.piece i).hi_pos)
      (div_le_div_of_nonneg_right hρle (P.piece i).hi_pos.le)
    rw [mul_one] at h1
    have heq_lim : ρ ^ 2 / (P.piece i).hi - ρ / (P.piece i).hi =
        (ρ ^ 2 - ρ) * (1 / (P.piece i).hi) := by ring
    rw [heq_lim] at h1
    refine h1.congr' (.of_forall fun s => ?_)
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => by ring)
    ext p
    simp only [Finset.mem_filter, PrimeEstimate.mem_primes]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  have hsum := tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ => hpiece i)
  rw [← Finset.mul_sum] at hsum
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hsum.eventually (ge_mem_nhds (lt_add_of_pos_right _ hγ))] with s hs hbd
  rw [← Finset.sum_div, div_le_iff₀ hs] at hbd
  refine le_trans ?_ hbd
  have hbiUnion_le : ∀ (S : Finset ι) (t : ι → Finset Nat.Primes),
      ∑ p ∈ S.biUnion t, Real.log p.val ≤ ∑ i ∈ S, ∑ p ∈ t i, Real.log p.val := by
    intro S t
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion : ∑ p ∈ t a ∪ S.biUnion t, Real.log p.val ≤
          (∑ p ∈ t a, Real.log p.val) + ∑ p ∈ S.biUnion t, Real.log p.val := by
        have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := S.biUnion t) (f := fun p => Real.log p.val)
        have h2 : 0 ≤ ∑ p ∈ t a ∩ S.biUnion t, Real.log p.val :=
          Finset.sum_nonneg fun p _ => (prime_log_pos_real p).le
        linarith
      exact hunion.trans (add_le_add le_rfl ih)
  exact hbiUnion_le Finset.univ _

end ChebotarevCounting

/-! ## Section 3 · Scalar Blocks (`lem:Drows` for `r_h = 1`) -/

section ScalarBlock

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- Data for a scalar block (`r_h = 1`): a slot partition, nonnegative integer order profile `q`,
and leading restrictions `r_lead` (nonzero whenever `q > 0`). -/
structure ScalarBlockData (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (ι : Type) [Fintype ι] where
  partition : SlotPartition ι
  q : ι → Gal(E/ℚ) → ℕ
  r_lead : ι → Gal(E/ℚ) → E
  r_lead_ne_zero : ∀ i g, 0 < q i g → r_lead i g ≠ 0

/-- Target tap-depth saving `Δ_h = R(q) / e` for a scalar block. -/
def ScalarBlockData.delta {ι : Type} [Fintype ι] (D : ScalarBlockData E ι) : ℝ :=
  profileR D.partition (fun i g => (D.q i g : ℝ)) / (Module.finrank ℚ E : ℝ)

lemma ScalarBlockData.delta_nonneg {ι : Type} [Fintype ι] (D : ScalarBlockData E ι) :
    0 ≤ D.delta :=
  div_nonneg (profileR_nonneg D.partition fun _ _ => Nat.cast_nonneg _)
    (Nat.cast_pos.mpr Module.finrank_pos).le

/-- Local condition at a resonant place `v | p` for a scalar block:
`x ∈ 𝓞_v + (if q > 0 then 𝓞_v · p^{-q} · σ(r_lead) else 0)`. -/
def ScalarResContains (v : FinPlace E) (r_v : E) (q : ℕ) (x : E) : Prop :=
  ∃ (a b : E), v.abv a ≤ 1 ∧ (q = 0 → b = 0) ∧
    v.abv b ≤ (v.resPrime.val : ℝ) ^ q ∧ x = a + b * r_v

/-- Global lattice `Λ_{h, σ}(s) ⊂ E^1` for a scalar block at band `[s, ρ * s]`. -/
def ScalarBlockData.lattice {ι : Type} [Fintype ι] (D : ScalarBlockData E ι)
    (σ : Gal(E/ℚ)) (s ρ : ℝ) (x : Fin 1 → E) : Prop :=
  ∀ v : FinPlace E,
    (∀ i : ι, v.resPrime ∈ resPrimes (D.partition.piece i) s ρ →
      ScalarResContains v (σ (D.r_lead i ((frob v)⁻¹ * σ))) (D.q i ((frob v)⁻¹ * σ)) (x 0)) ∧
    ((∀ i : ι, v.resPrime ∉ resPrimes (D.partition.piece i) s ρ) → v.abv (x 0) ≤ 1)

/-- **Scalar block short rows (`spectral-main.tex` §8.2, `r_h = 1`)**:
for every `σ`, `η > 0`, and all sufficiently small `δ > 0`, on EVERY sufficiently high band
`s = (exp δ)^n` there exists a nonzero scalar row `x ∈ Λ_{h, σ}(s)` (hence an `E`-basis of `E^1`)
with `log ‖x‖_∞ ≤ s * (-Δ_h + η)`. -/
theorem scalar_short_rows (hCheb : HasChebotarevTheta E)
    {ι : Type} [Fintype ι] (D : ScalarBlockData E ι) (σ : Gal(E/ℚ))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        let ρ := Real.exp δ
        let s := ρ ^ n
        ∃ x : Fin 1 → E, x ≠ 0 ∧ D.lattice σ s ρ x ∧
          Real.log (infNorm x) ≤ s * (-D.delta + η) := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le1, hδ₁_len⟩ := exists_delta_lt_len D.partition
  -- Uniform `O(ρ - 1)` error coefficient for `q`.
  let C_q : ℝ := (∑ i : ι, ∑ g : Gal(E/ℚ), (D.q i g : ℝ) / (D.partition.piece i).hi) /
    (Module.finrank ℚ E : ℝ)
  have hCq_nn : 0 ≤ C_q := div_nonneg
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun g _ =>
      div_nonneg (Nat.cast_nonneg _) (D.partition.piece i).hi_pos.le)
    (Nat.cast_pos.mpr Module.finrank_pos).le
  -- Choose `δ₀ ≤ δ₁` small enough that `(exp δ₀ - 1) * C_q < η / 3`.
  have hcont : ContinuousAt (fun t : ℝ => (Real.exp t - 1) * C_q) 0 := by fun_prop
  have hlt0 : (Real.exp 0 - 1) * C_q < η / 3 := by simp; linarith
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_lt continuousAt_const hlt0)
  refine ⟨min δ₁ (δ₂ / 2), lt_min hδ₁_pos (half_pos hδ₂_pos), fun {δ} hδ_pos hδ_le => ?_⟩
  let ρ := Real.exp δ
  have hρ1 : 1 < ρ := Real.one_lt_exp_iff.mpr hδ_pos
  have hδ_lt_len : ∀ i : ι, δ < (D.partition.piece i).len :=
    fun i => lt_of_le_of_lt (hδ_le.trans (min_le_left _ _)) (hδ₁_len i)
  have hρ_ratio : ∀ i : ι, ρ / (D.partition.piece i).hi ≤ 1 / (D.partition.piece i).lo :=
    fun i => exp_delta_ratio_le (hδ_lt_len i).le
  have hρ_err : (ρ - 1) * C_q < η / 3 := by
    have hdist : dist δ 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (hδ_le.trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂_pos)
    exact hδ₂ hdist
  -- All nonzero `σ (D.r_lead i g)` are local units at sufficiently large resonant places.
  have hunit_cof : ∀ᶠ v : FinPlace E in cofinite,
      ∀ i g, 0 < D.q i g → v.abv (σ (D.r_lead i g)) = 1 := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun g => ?_
    by_cases hq : 0 < D.q i g
    · have hne : σ (D.r_lead i g) ≠ 0 := (map_ne_zero _).mpr (D.r_lead_ne_zero i g hq)
      exact (Place.eventually_iff_fin.mp (Place.eventually_one hne)).mono fun v hv _ => hv
    · exact Filter.Eventually.of_forall fun _ h => (hq h).elim
  obtain ⟨B_u, _, hBu⟩ := allResPlaces_eventually D.partition hunit_cof
  -- Rounding budget on empty exceptional set (all radii are exact powers of `p` or `1`).
  obtain ⟨Er, -, -, hEr_budget⟩ := exists_roundBudget (K := E) ∅ Set.finite_empty
  let C_min : ℝ := loss 1 Er + fieldLoss E + mean Er
  -- Chebotarev pole-sum convergence for `q`.
  have hpole := chebotarev_pole_sum hCheb D.partition (fun i g => (D.q i g : ℝ)) σ hρ1.le hρ_ratio
  have hlim_ge : D.delta - η / 3 <
      (∑ i : ι, ∑ g : Gal(E/ℚ),
        (D.q i g : ℝ) * (1 / (D.partition.piece i).lo - ρ / (D.partition.piece i).hi)) /
        (Module.finrank ℚ E : ℝ) := by
    have herr := poleSum_limit_sub_profileR_le D.partition (fun i g => (D.q i g : ℝ)) hρ1.le
    have habs : (∑ i : ι, ∑ g : Gal(E/ℚ), |(D.q i g : ℝ)| / (D.partition.piece i).hi) /
        (Module.finrank ℚ E : ℝ) = C_q := by
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hdiff := (abs_sub_le_iff.mp herr).2
    rw [mul_div_assoc, habs] at hdiff
    unfold ScalarBlockData.delta
    linarith
  have hev_s : ∀ᶠ s : ℝ in atTop,
      B_u ≤ s ∧ 0 < s ∧ C_min ≤ (η / 3) * s ∧
      (D.delta - η / 3) * s ≤ poleSum D.partition (fun i g => (D.q i g : ℝ)) σ s ρ := by
    filter_upwards [eventually_ge_atTop B_u, eventually_gt_atTop (0 : ℝ),
      eventually_ge_atTop (3 * max C_min 0 / η),
      hpole.eventually (le_mem_nhds hlim_ge)] with s hsB hs0 hsC hps
    refine ⟨hsB, hs0, ?_, (le_div_iff₀ hs0).mp hps⟩
    have : max C_min 0 ≤ (η / 3) * s := by
      have h1 : 3 * max C_min 0 / η ≤ s := hsC
      rw [div_le_iff₀ hη] at h1
      linarith
    exact (le_max_left _ _).trans this
  have htend_pow : Tendsto (fun n : ℕ => ρ ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hρ1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend_pow.eventually hev_s)
  refine ⟨N₀, fun n hn => ?_⟩
  dsimp only
  obtain ⟨hsB, hs0, hsC, hps⟩ := hN₀ n hn
  set s := ρ ^ n
  -- Build the 1D `LocalBox` family for `s`.
  let pieceOf (v : FinPlace E) : Option ι :=
    if h : ∃ i : ι, v.resPrime ∈ resPrimes (D.partition.piece i) s ρ then some h.choose else none
  let boxW (v : FinPlace E) : ℝ :=
    match pieceOf v with
    | some i => (D.q i ((frob v)⁻¹ * σ) : ℝ) * Real.log (v.resPrime.val : ℝ)
    | none => 0
  let F : FinPlace E → LocalBox 1 E := fun v =>
    if v ∈ allResPlaces E D.partition s ρ then ⟨Pi.basisFun E (Fin 1), fun _ => boxW v⟩
    else LocalBox.std
  have hF_std : ∀ v ∉ allResPlaces E D.partition s ρ, F v = LocalBox.std :=
    fun v hv => ite_eq_right hv
  have hF_det : ∀ v, (F v).UnitDet v := by
    intro v
    dsimp only [F]
    split
    · change v.abv ((Pi.basisFun E (Fin 1)).det (Pi.basisFun E (Fin 1))) = 1
      rw [Module.Basis.det_self, map_one]
    · exact LocalBox.unitDet_std v
  have hF_exact : ∀ v ∉ (∅ : Finset (FinPlace E)), (F v).Exact v := by
    intro v _
    dsimp only [F]
    split
    · intro _
      dsimp only [boxW]
      cases hpo : pieceOf v with
      | none => exact ⟨1, by simp⟩
      | some i =>
        let qv := D.q i ((frob v)⁻¹ * σ)
        refine ⟨((v.resPrime.val : E)⁻¹) ^ qv, ?_⟩
        rw [map_pow, map_inv₀, v.abv_resPrime, inv_inv, Real.exp_nat_mul,
          Real.exp_log (prime_pos_real v.resPrime)]
    · exact LocalBox.exact_std v
  have hEr : Rounds (LocalBox.boxGauge F hF_det) Er :=
    LocalBox.boxGauge_rounds F hF_det ∅ hF_exact (fun g hnn hex => hEr_budget g hnn (by
      intro v hv hnf x
      exact hex v (by simp) hnf x))
  -- Compute total volume of `F`.
  have hvol_eq : ∑ v ∈ allResPlaces E D.partition s ρ, v.place.weight * (F v).vol =
      poleSum D.partition (fun i g => (D.q i g : ℝ)) σ s ρ := by
    have hdisj_places : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
        (fun i => (resPrimes (D.partition.piece i) s ρ).biUnion fun p => pPlaces E p.val) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hvi hvj
      rw [Finset.mem_biUnion] at hvi hvj
      obtain ⟨p1, hp1, hv1⟩ := hvi
      obtain ⟨p2, hp2, hv2⟩ := hvj
      have hp12 : p1 = p2 := Subtype.ext ((mem_pPlaces.mp hv1).symm.trans (mem_pPlaces.mp hv2))
      subst hp12
      exact Finset.disjoint_left.mp (resPrimes_disjoint D.partition hs0 hρ1 hij) hp1 hp2
    have hall_eq : allResPlaces E D.partition s ρ =
        Finset.univ.biUnion (fun i => (resPrimes (D.partition.piece i) s ρ).biUnion
          fun p => pPlaces E p.val) := by
      ext v
      simp only [allResPlaces, allResPrimes, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨p, ⟨i, hi⟩, hp⟩ => ⟨i, p, hi, hp⟩, fun ⟨i, p, hi, hp⟩ => ⟨p, ⟨i, hi⟩, hp⟩⟩
    rw [hall_eq, Finset.sum_biUnion hdisj_places]
    unfold poleSum
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdisj_p : (resPrimes (D.partition.piece i) s ρ : Set Nat.Primes).PairwiseDisjoint
        (fun p => pPlaces E p.val) := by
      intro p1 _ p2 _ hp12
      change Disjoint (pPlaces E p1.val) (pPlaces E p2.val)
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hp12 (Subtype.ext ((mem_pPlaces.mp hv1).symm.trans (mem_pPlaces.mp hv2)))
    rw [Finset.sum_biUnion hdisj_p]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hres_eq : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
    have hmem_all : v ∈ allResPlaces E D.partition s ρ :=
      (mem_allResPlaces D.partition s ρ v).mpr ⟨i, hres_eq.symm ▸ hp⟩
    have hpo_eq : pieceOf v = some i := by
      have hex : ∃ j : ι, v.resPrime ∈ resPrimes (D.partition.piece j) s ρ := ⟨i, hres_eq.symm ▸ hp⟩
      simp only [pieceOf, dite_eq_left hex]
      congr 1
      by_contra hne
      exact Finset.disjoint_left.mp (resPrimes_disjoint D.partition hs0 hρ1 hne)
        hex.choose_spec (hres_eq.symm ▸ hp)
    simp only [F, ite_eq_left hmem_all, LocalBox.vol, Fin.sum_univ_one, boxW, hpo_eq, hres_eq]
    ring
  -- Apply Minkowski (`sum_latticeMin_bounds` for `d = 1`) and extract the minimal basis vector.
  have hmin := LocalBox.sum_latticeMin_bounds F hF_det (allResPlaces E D.partition s ρ) hF_std hEr
  rw [Finset.sum_range_one, hvol_eq, Nat.cast_one, one_mul] at hmin
  obtain ⟨B, hBmem, hBlog⟩ := LocalBox.exists_latticeMin_basis F hF_det
    ((allResPlaces E D.partition s ρ).finite_toSet.eventually_cofinite_notMem.mono hF_std)
  refine ⟨B 0, B.ne_zero 0, ?_, ?_⟩
  · -- Verify `D.lattice σ s ρ (B 0)` from `B 0 ∈ boxLattice F`.
    intro v
    have hBv := hBmem 0 v
    constructor
    · intro i hi
      have hmem_all : v ∈ allResPlaces E D.partition s ρ :=
        (mem_allResPlaces D.partition s ρ v).mpr ⟨i, hi⟩
      have hpo_eq : pieceOf v = some i := by
        have hex : ∃ j : ι, v.resPrime ∈ resPrimes (D.partition.piece j) s ρ := ⟨i, hi⟩
        simp only [pieceOf, dite_eq_left hex]
        congr 1
        by_contra hne
        exact Finset.disjoint_left.mp (resPrimes_disjoint D.partition hs0 hρ1 hne) hex.choose_spec hi
      simp only [F, ite_eq_left hmem_all] at hBv
      obtain ⟨c, hc, hceq⟩ := hBv
      have hx0 : B 0 0 = c 0 := by
        simpa [Fin.sum_univ_one, Pi.basisFun_apply] using congrFun hceq 0
      have hc0 : v.abv (B 0 0) ≤ (v.resPrime.val : ℝ) ^ D.q i ((frob v)⁻¹ * σ) := by
        rw [hx0]
        simpa [boxW, hpo_eq, Real.exp_nat_mul, Real.exp_log (prime_pos_real v.resPrime)] using hc 0
      by_cases hq0 : D.q i ((frob v)⁻¹ * σ) = 0
      · refine ⟨B 0 0, 0, by simpa [hq0] using hc0, fun _ => rfl, by simp, by simp⟩
      · have hqpos : 0 < D.q i ((frob v)⁻¹ * σ) := Nat.pos_of_ne_zero hq0
        have hr_unit : v.abv (σ (D.r_lead i ((frob v)⁻¹ * σ))) = 1 :=
          hBu hsB hρ1.le v hmem_all i ((frob v)⁻¹ * σ) hqpos
        have hr_ne : σ (D.r_lead i ((frob v)⁻¹ * σ)) ≠ 0 := by
          intro h0; rw [h0, map_zero] at hr_unit; exact zero_ne_one hr_unit
        refine ⟨0, B 0 0 * (σ (D.r_lead i ((frob v)⁻¹ * σ)))⁻¹, by simp,
          fun h => (hq0 h).elim, ?_, by rw [zero_add, mul_assoc, inv_mul_cancel₀ hr_ne, mul_one]⟩
        rw [map_mul, map_inv₀, hr_unit, inv_one, mul_one]
        exact hc0
    · intro hnot
      have hnv : v ∉ allResPlaces E D.partition s ρ := by
        rw [mem_allResPlaces]; push Not; exact hnot
      rw [hF_std v hnv, LocalBox.contains_std_iff] at hBv
      exact hBv 0
  · -- Norm bound from `hmin.2`, `hps`, and `hsC`.
    rw [hBlog 0]
    change LocalBox.latticeMin F 0 ≤ s * (-D.delta + η)
    dsimp only [C_min] at hsC
    nlinarith [hmin.2, hps, hsC, hs0, hη]

end ScalarBlock

/-! ## Section 4 · Rank-Two Lattices, Half-Mass Stability, Persistence, and Sharpness -/

section RankTwoBlock

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- Rank-two admissible block data (`spectral-main.tex` Definition 8.3):
finitely many weighted flags `(α_v, β_v) ∈ GL_2(𝓞 E)` with `w_v ≥ 0`, a finite slot partition,
nonnegative integer pole orders `a`, and slot bases `(λ, μ)` of `E^2`. -/
structure RankTwoBlockData (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (ι : Type) [Fintype ι] where
  S_flag : Finset (FinPlace E)
  flagBasis : FinPlace E → Fin 2 → Fin 2 → 𝓞 E
  flagBasis_unitDet : ∀ v ∈ S_flag,
    IsUnit (flagBasis v 0 0 * flagBasis v 1 1 - flagBasis v 0 1 * flagBasis v 1 0)
  w_flag : FinPlace E → ℝ
  w_flag_nonneg : ∀ v, 0 ≤ w_flag v
  w_flag_zero_outside : ∀ v ∉ S_flag, w_flag v = 0
  partition : SlotPartition ι
  a : ι → Gal(E/ℚ) → ℕ
  slotBasis : ι → Gal(E/ℚ) → Fin 2 → Fin 2 → E
  slotBasis_det_ne_zero : ∀ i g,
    slotBasis i g 0 0 * slotBasis i g 1 1 - slotBasis i g 0 1 * slotBasis i g 1 0 ≠ 0

namespace RankTwoBlockData

variable {ι : Type} [Fintype ι] (D : RankTwoBlockData E ι)

/-- The `j`-th flag basis vector at `v`, coerced to `E^2`. -/
def flagRow (v : FinPlace E) (j : Fin 2) : Fin 2 → E :=
  fun k => (D.flagBasis v j k : E)

/-- Total finite-flag mass `W = ∑_v n_v w_v`. -/
def totalFlagWeight : ℝ :=
  ∑ v ∈ D.S_flag, v.place.weight * D.w_flag v

lemma totalFlagWeight_nonneg : 0 ≤ D.totalFlagWeight :=
  Finset.sum_nonneg fun v _ => mul_nonneg v.place.weight_pos.le (D.w_flag_nonneg v)

/-- Rank-two tap-depth saving `Δ' = R(a) / (2e)`. -/
def delta' : ℝ :=
  profileR D.partition (fun i g => (D.a i g : ℝ)) / (2 * (Module.finrank ℚ E : ℝ))

lemma delta'_nonneg : 0 ≤ D.delta' :=
  div_nonneg (profileR_nonneg D.partition fun _ _ => Nat.cast_nonneg _)
    (mul_pos zero_lt_two (Nat.cast_pos.mpr Module.finrank_pos)).le

/-- Mass `M(V)` carried by an `E`-line `V ⊂ E^2` (`spectral-main.tex` Def. 8.3(iii)):
`M(V) = ∑_{v : E α_v = V} n_v w_v + (1/e) R(a · 1_{E λ = V})`. -/
def lineMass (V : Submodule E (Fin 2 → E)) : ℝ :=
  (∑ v ∈ D.S_flag.filter (fun v => Submodule.span E {D.flagRow v 0} = V),
    v.place.weight * D.w_flag v) +
  profileR D.partition
    (fun i g => if Submodule.span E {D.slotBasis i g 0} = V then (D.a i g : ℝ) else 0) /
    (Module.finrank ℚ E : ℝ)

lemma halfMass_eq :
    (D.totalFlagWeight +
      profileR D.partition (fun i g => (D.a i g : ℝ)) / (Module.finrank ℚ E : ℝ)) / 2 =
    D.totalFlagWeight / 2 + D.delta' := by
  unfold delta'
  ring

/-- **Half-mass stability condition** (`spectral-main.tex` Def. 8.3(iii), allowing equality):
every `E`-line `V ⊂ E^2` carries at most `(W + R(a)/e) / 2 = W / 2 + Δ'`. -/
def HalfMassStable : Prop :=
  ∀ z : Fin 2 → E, z ≠ 0 →
    D.lineMass (Submodule.span E {z}) ≤ D.totalFlagWeight / 2 + D.delta'

/-- Local resonant lattice `𝓞_v^2 + (if a > 0 then 𝓞_v · p^{-a} · lam_v else 0)` at `v | p`. -/
def ResContains (v : FinPlace E) (lam_v : Fin 2 → E) (a : ℕ) (x : Fin 2 → E) : Prop :=
  ∃ (r : Fin 2 → E) (c : E),
    (∀ k, v.abv (r k) ≤ 1) ∧ (a = 0 → c = 0) ∧
    v.abv c ≤ (v.resPrime.val : ℝ) ^ a ∧ x = r + c • lam_v

/-- Local box at a weighted flag place `v ∈ D.S_flag` for band `[s, ρ * s]`. -/
def flagLocalBox (σ : Gal(E/ℚ)) (s ρ : ℝ) (v : FinPlace E) : LocalBox 2 E :=
  ⟨fun j => galVec σ (D.flagRow v j), ![s * (D.w_flag v / 2), -(ρ * s * (D.w_flag v / 2))]⟩

/-- Local box at a resonant place `v | p` (piece `i`, label `g = (frob v)⁻¹ * σ`). -/
def slotLocalBox (σ : Gal(E/ℚ)) (i : ι) (g : Gal(E/ℚ)) (p : Nat.Primes) : LocalBox 2 E :=
  ⟨fun j => galVec σ (D.slotBasis i g j), ![(D.a i g : ℝ) * Real.log (p.val : ℝ), 0]⟩

/-- Global rank-two lattice `Λ_2(s)` (`spectral-main.tex` §8.2, rules (i)–(iii)). -/
def lattice (σ : Gal(E/ℚ)) (s ρ : ℝ) (x : Fin 2 → E) : Prop :=
  ∀ v : FinPlace E,
    (v ∈ D.S_flag → (D.flagLocalBox σ s ρ v).Contains v x) ∧
    (v ∉ D.S_flag → ∀ i : ι, v.resPrime ∈ resPrimes (D.partition.piece i) s ρ →
      ResContains v (galVec σ (D.slotBasis i ((frob v)⁻¹ * σ) 0))
        (D.a i ((frob v)⁻¹ * σ)) x) ∧
    (v ∉ D.S_flag → (∀ i : ι, v.resPrime ∉ resPrimes (D.partition.piece i) s ρ) →
      ∀ k, v.abv (x k) ≤ 1)

lemma flagLocalBox_unimodular (σ : Gal(E/ℚ)) (s ρ : ℝ) {v : FinPlace E} (hv : v ∈ D.S_flag) :
    (D.flagLocalBox σ s ρ v).Unimodular v := by
  refine ⟨?_, fun i j => finPlace_abv_gal_le_one v σ (D.flagBasis v i j)⟩
  rw [LocalBox.UnitDet, LocalBox.det_fin_two]
  have heq : (D.flagLocalBox σ s ρ v).b 0 0 * (D.flagLocalBox σ s ρ v).b 1 1 -
      (D.flagLocalBox σ s ρ v).b 0 1 * (D.flagLocalBox σ s ρ v).b 1 0 =
      σ ((D.flagBasis v 0 0 * D.flagBasis v 1 1 - D.flagBasis v 0 1 * D.flagBasis v 1 0 : 𝓞 E) : E) := by
    simp [flagLocalBox, flagRow, galVec]
  rw [heq]
  exact finPlace_abv_gal_unit v σ (D.flagBasis_unitDet v hv)

lemma flagLocalBox_vol (σ : Gal(E/ℚ)) (s ρ : ℝ) (v : FinPlace E) :
    (D.flagLocalBox σ s ρ v).vol = -((ρ - 1) * s * (D.w_flag v / 2)) := by
  simp only [LocalBox.vol, flagLocalBox, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

lemma flagLocalBox_w_antitone (σ : Gal(E/ℚ)) {s ρ : ℝ} (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (v : FinPlace E) :
    (D.flagLocalBox σ s ρ v).w 1 ≤ (D.flagLocalBox σ s ρ v).w 0 := by
  simp only [flagLocalBox, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hw : 0 ≤ D.w_flag v / 2 := div_nonneg (D.w_flag_nonneg v) zero_le_two
  have h1 : 0 ≤ s * (D.w_flag v / 2) := mul_nonneg hs hw
  have h2 : 0 ≤ ρ * s * (D.w_flag v / 2) := mul_nonneg (mul_nonneg hρ hs) hw
  linarith

lemma slotLocalBox_vol (σ : Gal(E/ℚ)) (i : ι) (g : Gal(E/ℚ)) (p : Nat.Primes) :
    (D.slotLocalBox σ i g p).vol = (D.a i g : ℝ) * Real.log (p.val : ℝ) := by
  simp [LocalBox.vol, slotLocalBox, Fin.sum_univ_two]

lemma slotLocalBox_w_antitone (σ : Gal(E/ℚ)) (i : ι) (g : Gal(E/ℚ)) (p : Nat.Primes) :
    (D.slotLocalBox σ i g p).w 1 ≤ (D.slotLocalBox σ i g p).w 0 := by
  simp only [slotLocalBox, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact mul_nonneg (Nat.cast_nonneg _) (prime_log_pos_real p).le

lemma slotLocalBox_exact (σ : Gal(E/ℚ)) (i : ι) (g : Gal(E/ℚ)) (v : FinPlace E) :
    (D.slotLocalBox σ i g v.resPrime).Exact v := by
  intro j
  fin_cases j
  · change ∃ a : E, v.abv a = Real.exp ((D.slotLocalBox σ i g v.resPrime).w 0)
    refine ⟨((v.resPrime.val : E)⁻¹) ^ D.a i g, ?_⟩
    simp only [slotLocalBox, Matrix.cons_val_zero, map_pow, map_inv₀, v.abv_resPrime, inv_inv,
      Real.exp_nat_mul, Real.exp_log (prime_pos_real v.resPrime)]
  · change ∃ a : E, v.abv a = Real.exp ((D.slotLocalBox σ i g v.resPrime).w 1)
    exact ⟨1, by simp [slotLocalBox]⟩

lemma slotLocalBox_contains_iff_resContains (σ : Gal(E/ℚ)) (i : ι) (g : Gal(E/ℚ)) (v : FinPlace E)
    (hu : (D.slotLocalBox σ i g v.resPrime).Unimodular v) (x : Fin 2 → E) :
    (D.slotLocalBox σ i g v.resPrime).Contains v x ↔
      ResContains v (galVec σ (D.slotBasis i g 0)) (D.a i g) x := by
  let B := D.slotLocalBox σ i g v.resPrime
  have hexp0 : Real.exp (B.w 0) = (v.resPrime.val : ℝ) ^ D.a i g := by
    simp only [B, slotLocalBox, Matrix.cons_val_zero, Real.exp_nat_mul,
      Real.exp_log (prime_pos_real v.resPrime)]
  have hexp1 : Real.exp (B.w 1) = 1 := by simp [B, slotLocalBox]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hc0 : v.abv (c 0) ≤ (v.resPrime.val : ℝ) ^ D.a i g := hexp0 ▸ hc 0
    have hc1 : v.abv (c 1) ≤ 1 := hexp1 ▸ hc 1
    by_cases ha0 : D.a i g = 0
    · refine ⟨∑ j, c j • B.b j, 0, fun k => ?_, fun _ => rfl, by simp, by simp [B]⟩
      rw [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        have hc0' : v.abv (c 0) ≤ 1 := by simpa [ha0] using hc0
        exact (mul_le_of_le_one_right (v.abv.nonneg _) (hu.integral 0 k)).trans hc0'
      · rw [map_mul]
        exact (mul_le_of_le_one_right (v.abv.nonneg _) (hu.integral 1 k)).trans hc1
    · refine ⟨c 1 • B.b 1, c 0, fun k => ?_, fun h => (ha0 h).elim, hc0, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, map_mul]
        exact (mul_le_of_le_one_right (v.abv.nonneg _) (hu.integral 1 k)).trans hc1
      · rw [Fin.sum_univ_two, add_comm]
        rfl
  · rintro ⟨r, c, hr, _, hc, rfl⟩
    let b := B.basisOfUnitDet v hu.unitDet
    have hr_sup : Gauge.sup v.place r ≤ 1 := Gauge.sup_le zero_le_one hr
    have hr_repr : ∀ j, v.abv (b.repr r j) ≤ 1 := fun j => by
      have h1 := Gauge.le_sup v.place (fun k => b.repr r k) j
      rw [B.sup_repr_eq_of_unimodular v hu r] at h1
      exact h1.trans hr_sup
    set r0 := b.repr r 0
    set r1 := b.repr r 1
    have hr_sum : r = r0 • B.b 0 + r1 • B.b 1 := by
      have := (b.sum_repr r).symm
      rwa [Fin.sum_univ_two, B.coe_basisOfUnitDet v hu.unitDet] at this
    refine ⟨![r0 + c, r1], fun j => ?_, ?_⟩
    · fin_cases j
      · change v.abv (r0 + c) ≤ Real.exp (B.w 0)
        rw [hexp0]
        have hp_ge1 : (1 : ℝ) ≤ (v.resPrime.val : ℝ) ^ D.a i g :=
          one_le_pow₀ (prime_one_lt_real v.resPrime).le
        exact (v.isNonarchimedean _ _).trans (max_le ((hr_repr 0).trans hp_ge1) hc)
      · change v.abv r1 ≤ Real.exp (B.w 1)
        rw [hexp1]
        exact hr_repr 1
    · rw [Fin.sum_univ_two]
      change r + c • B.b 0 = (r0 + c) • B.b 0 + r1 • B.b 1
      rw [hr_sum, add_smul]
      abel

/-- Cutoff `B_unim` above which all resonant places avoid `D.S_flag` and make all conjugated
slot bases unimodular. -/
lemma exists_unimodular_cutoff (σ : Gal(E/ℚ)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {s ρ : ℝ}, B ≤ s → 1 ≤ ρ →
      ∀ v ∈ allResPlaces E D.partition s ρ,
        v ∉ D.S_flag ∧ ∀ i g, (D.slotLocalBox σ i g v.resPrime).Unimodular v := by
  have hcof : ∀ᶠ v : FinPlace E in cofinite,
      v ∉ D.S_flag ∧ ∀ i g, (D.slotLocalBox σ i g v.resPrime).Unimodular v := by
    refine D.S_flag.finite_toSet.eventually_cofinite_notMem.and ?_
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun g => ?_
    have hdet0 : σ (D.slotBasis i g 0 0 * D.slotBasis i g 1 1 -
        D.slotBasis i g 0 1 * D.slotBasis i g 1 0) ≠ 0 :=
      (map_ne_zero _).mpr (D.slotBasis_det_ne_zero i g)
    have hdet_ev : ∀ᶠ v : FinPlace E in cofinite, (D.slotLocalBox σ i g v.resPrime).UnitDet v := by
      refine (Place.eventually_iff_fin.mp (Place.eventually_one hdet0)).mono fun v hv => ?_
      rw [LocalBox.UnitDet, LocalBox.det_fin_two]
      simpa [slotLocalBox, galVec] using hv
    have hint_ev : ∀ᶠ v : FinPlace E in cofinite,
        ∀ j k : Fin 2, v.abv ((D.slotLocalBox σ i g v.resPrime).b j k) ≤ 1 := by
      refine Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun k => ?_
      exact Place.eventually_iff_fin.mp (Place.eventually_le_one (σ (D.slotBasis i g j k)))
    exact (hdet_ev.and hint_ev).mono fun v ⟨hd, hi⟩ => ⟨hd, hi⟩
  obtain ⟨B, _, hB⟩ := allResPlaces_eventually D.partition hcof
  exact ⟨max 1 B, le_max_left _ _, fun hs hρ v hv => hB ((le_max_right 1 B).trans hs) hρ v hv⟩

/-- Canonical `LocalBox 2 E` family realizing `D.lattice σ s ρ` for large `s`. -/
def rankTwoBoxes (σ : Gal(E/ℚ)) (s ρ : ℝ) (v : FinPlace E) : LocalBox 2 E :=
  if v ∈ D.S_flag then D.flagLocalBox σ s ρ v
  else if h : ∃ i : ι, v.resPrime ∈ resPrimes (D.partition.piece i) s ρ then
    D.slotLocalBox σ h.choose ((frob v)⁻¹ * σ) v.resPrime
  else LocalBox.std

lemma rankTwoBoxes_std_outside (σ : Gal(E/ℚ)) (s ρ : ℝ) {v : FinPlace E}
    (hv : v ∉ D.S_flag ∪ allResPlaces E D.partition s ρ) :
    D.rankTwoBoxes σ s ρ v = LocalBox.std := by
  rw [Finset.mem_union, not_or] at hv
  have hno : ¬ ∃ i : ι, v.resPrime ∈ resPrimes (D.partition.piece i) s ρ :=
    fun h => hv.2 ((mem_allResPlaces D.partition s ρ v).mpr h)
  simp [rankTwoBoxes, hv.1, hno]

lemma rankTwoBoxes_eq_flag (σ : Gal(E/ℚ)) (s ρ : ℝ) {v : FinPlace E} (hv : v ∈ D.S_flag) :
    D.rankTwoBoxes σ s ρ v = D.flagLocalBox σ s ρ v := by
  simp [rankTwoBoxes, hv]

lemma rankTwoBoxes_eq_slot (σ : Gal(E/ℚ)) {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ)
    {v : FinPlace E} (hnf : v ∉ D.S_flag) {i : ι}
    (hi : v.resPrime ∈ resPrimes (D.partition.piece i) s ρ) :
    D.rankTwoBoxes σ s ρ v = D.slotLocalBox σ i ((frob v)⁻¹ * σ) v.resPrime := by
  have hex : ∃ j : ι, v.resPrime ∈ resPrimes (D.partition.piece j) s ρ := ⟨i, hi⟩
  have hch : hex.choose = i := by
    by_contra hne
    exact Finset.disjoint_left.mp (resPrimes_disjoint D.partition hs hρ hne) hex.choose_spec hi
  simp only [rankTwoBoxes, ite_eq_right hnf, dite_eq_left hex, hch]

lemma rankTwoBoxes_unimodular (σ : Gal(E/ℚ)) {s ρ : ℝ}
    (hunim : ∀ v ∈ allResPlaces E D.partition s ρ,
      v ∉ D.S_flag ∧ ∀ i g, (D.slotLocalBox σ i g v.resPrime).Unimodular v)
    (v : FinPlace E) : (D.rankTwoBoxes σ s ρ v).Unimodular v := by
  by_cases hvf : v ∈ D.S_flag
  · rw [D.rankTwoBoxes_eq_flag σ s ρ hvf]
    exact D.flagLocalBox_unimodular σ s ρ hvf
  · by_cases hvr : ∃ i : ι, v.resPrime ∈ resPrimes (D.partition.piece i) s ρ
    · have hvall : v ∈ allResPlaces E D.partition s ρ :=
        (mem_allResPlaces D.partition s ρ v).mpr hvr
      simp only [rankTwoBoxes, ite_eq_right hvf, dite_eq_left hvr]
      exact (hunim v hvall).2 hvr.choose ((frob v)⁻¹ * σ)
    · simp only [rankTwoBoxes, ite_eq_right hvf, dite_eq_right hvr]
      exact LocalBox.unimodular_std v

lemma rankTwoBoxes_exact_outside_flag (σ : Gal(E/ℚ)) (s ρ : ℝ) {v : FinPlace E}
    (hv : v ∉ D.S_flag) : (D.rankTwoBoxes σ s ρ v).Exact v := by
  by_cases hvr : ∃ i : ι, v.resPrime ∈ resPrimes (D.partition.piece i) s ρ
  · simp only [rankTwoBoxes, ite_eq_right hv, dite_eq_left hvr]
    exact D.slotLocalBox_exact σ hvr.choose ((frob v)⁻¹ * σ) v
  · simp only [rankTwoBoxes, ite_eq_right hv, dite_eq_right hvr]
    exact LocalBox.exact_std v

lemma mem_boxLattice_rankTwoBoxes_iff (σ : Gal(E/ℚ)) {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ)
    (hunim : ∀ v ∈ allResPlaces E D.partition s ρ,
      v ∉ D.S_flag ∧ ∀ i g, (D.slotLocalBox σ i g v.resPrime).Unimodular v)
    (x : Fin 2 → E) :
    x ∈ LocalBox.boxLattice (D.rankTwoBoxes σ s ρ) ↔ D.lattice σ s ρ x := by
  constructor
  · intro hx v
    have hxv := hx v
    refine ⟨fun hvf => ?_, fun hnf i hi => ?_, fun hnf hnr => ?_⟩
    · rwa [D.rankTwoBoxes_eq_flag σ s ρ hvf] at hxv
    · rw [D.rankTwoBoxes_eq_slot σ hs hρ hnf hi] at hxv
      have hvall : v ∈ allResPlaces E D.partition s ρ :=
        (mem_allResPlaces D.partition s ρ v).mpr ⟨i, hi⟩
      exact (D.slotLocalBox_contains_iff_resContains σ i ((frob v)⁻¹ * σ) v
        ((hunim v hvall).2 i ((frob v)⁻¹ * σ)) x).mp hxv
    · have hnv : v ∉ D.S_flag ∪ allResPlaces E D.partition s ρ := by
        rw [Finset.mem_union, mem_allResPlaces]; push Not; exact ⟨hnf, hnr⟩
      rw [D.rankTwoBoxes_std_outside σ s ρ hnv, LocalBox.contains_std_iff] at hxv
      exact hxv
  · intro hx v
    obtain ⟨h1, h2, h3⟩ := hx v
    by_cases hvf : v ∈ D.S_flag
    · rw [D.rankTwoBoxes_eq_flag σ s ρ hvf]; exact h1 hvf
    · by_cases hvr : ∃ i : ι, v.resPrime ∈ resPrimes (D.partition.piece i) s ρ
      · obtain ⟨i, hi⟩ := hvr
        rw [D.rankTwoBoxes_eq_slot σ hs hρ hvf hi]
        have hvall : v ∈ allResPlaces E D.partition s ρ :=
          (mem_allResPlaces D.partition s ρ v).mpr ⟨i, hi⟩
        exact (D.slotLocalBox_contains_iff_resContains σ i ((frob v)⁻¹ * σ) v
          ((hunim v hvall).2 i ((frob v)⁻¹ * σ)) x).mpr (h2 hvf i hi)
      · have hnv : v ∉ D.S_flag ∪ allResPlaces E D.partition s ρ := by
          rw [Finset.mem_union, mem_allResPlaces]; exact not_or.mpr ⟨hvf, hvr⟩
        rw [D.rankTwoBoxes_std_outside σ s ρ hnv, LocalBox.contains_std_iff]
        push Not at hvr
        exact h3 hvf hvr

/-- Total weighted volume of `D.rankTwoBoxes σ s ρ` on `S_flag ∪ allResPlaces`. -/
lemma rankTwoBoxes_vol_sum (σ : Gal(E/ℚ)) {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ)
    (hdisj : Disjoint D.S_flag (allResPlaces E D.partition s ρ)) :
    ∑ v ∈ D.S_flag ∪ allResPlaces E D.partition s ρ,
        v.place.weight * (D.rankTwoBoxes σ s ρ v).vol =
      -((ρ - 1) * s * (D.totalFlagWeight / 2)) +
        poleSum D.partition (fun i g => (D.a i g : ℝ)) σ s ρ := by
  rw [Finset.sum_union hdisj]
  congr 1
  · calc
      ∑ v ∈ D.S_flag, v.place.weight * (D.rankTwoBoxes σ s ρ v).vol
        = ∑ v ∈ D.S_flag, v.place.weight * -((ρ - 1) * s * (D.w_flag v / 2)) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [D.rankTwoBoxes_eq_flag σ s ρ hv, D.flagLocalBox_vol]
      _ = -((ρ - 1) * s * (D.totalFlagWeight / 2)) := by
          unfold totalFlagWeight
          rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun v _ => by ring
  · have hdisj_places : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
        (fun i => (resPrimes (D.partition.piece i) s ρ).biUnion fun p => pPlaces E p.val) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hvi hvj
      rw [Finset.mem_biUnion] at hvi hvj
      obtain ⟨p1, hp1, hv1⟩ := hvi
      obtain ⟨p2, hp2, hv2⟩ := hvj
      have hp12 : p1 = p2 := Subtype.ext ((mem_pPlaces.mp hv1).symm.trans (mem_pPlaces.mp hv2))
      subst hp12
      exact Finset.disjoint_left.mp (resPrimes_disjoint D.partition hs hρ hij) hp1 hp2
    have hall_eq : allResPlaces E D.partition s ρ =
        Finset.univ.biUnion (fun i => (resPrimes (D.partition.piece i) s ρ).biUnion
          fun p => pPlaces E p.val) := by
      ext v
      simp only [allResPlaces, allResPrimes, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨p, ⟨i, hi⟩, hp⟩ => ⟨i, p, hi, hp⟩, fun ⟨i, p, hi, hp⟩ => ⟨p, ⟨i, hi⟩, hp⟩⟩
    rw [hall_eq, Finset.sum_biUnion hdisj_places]
    unfold poleSum
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdisj_p : (resPrimes (D.partition.piece i) s ρ : Set Nat.Primes).PairwiseDisjoint
        (fun p => pPlaces E p.val) := by
      intro p1 _ p2 _ hp12
      change Disjoint (pPlaces E p1.val) (pPlaces E p2.val)
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hp12 (Subtype.ext ((mem_pPlaces.mp hv1).symm.trans (mem_pPlaces.mp hv2)))
    rw [Finset.sum_biUnion hdisj_p]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hres_eq : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
    have hvall : v ∈ allResPlaces E D.partition s ρ :=
      (mem_allResPlaces D.partition s ρ v).mpr ⟨i, hres_eq.symm ▸ hp⟩
    have hnf : v ∉ D.S_flag := Finset.disjoint_right.mp hdisj hvall
    rw [D.rankTwoBoxes_eq_slot σ hs hρ hnf (hres_eq.symm ▸ hp), D.slotLocalBox_vol, hres_eq]
    ring

/-- **Sum of logarithmic minima for the rank-two lattice (`spectral-main.tex` eq. `eq:Dranktwo`)**:
exact finite bounds before taking the `s → ∞` limit. -/
theorem rankTwo_sum_minima_bounds (σ : Gal(E/ℚ)) {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ)
    (hunim : ∀ v ∈ allResPlaces E D.partition s ρ,
      v ∉ D.S_flag ∧ ∀ i g, (D.slotLocalBox σ i g v.resPrime).Unimodular v)
    {Er : Place E → ℝ}
    (hEr : Rounds (LocalBox.boxGauge (D.rankTwoBoxes σ s ρ)
      (fun v => (D.rankTwoBoxes_unimodular σ hunim v).unitDet)) Er) :
    -2 * Real.log 2 - (-((ρ - 1) * s * (D.totalFlagWeight / 2)) +
        poleSum D.partition (fun i g => (D.a i g : ℝ)) σ s ρ) ≤
      LocalBox.latticeMin (D.rankTwoBoxes σ s ρ) 0 + LocalBox.latticeMin (D.rankTwoBoxes σ s ρ) 1 ∧
    LocalBox.latticeMin (D.rankTwoBoxes σ s ρ) 0 + LocalBox.latticeMin (D.rankTwoBoxes σ s ρ) 1 ≤
      -(-((ρ - 1) * s * (D.totalFlagWeight / 2)) +
        poleSum D.partition (fun i g => (D.a i g : ℝ)) σ s ρ) +
        2 * (loss 2 Er + fieldLoss E + mean Er) := by
  have hdisj : Disjoint D.S_flag (allResPlaces E D.partition s ρ) :=
    Finset.disjoint_right.mpr fun v hv => (hunim v hv).1
  have hbounds := LocalBox.sum_latticeMin_bounds (D.rankTwoBoxes σ s ρ)
    (fun v => (D.rankTwoBoxes_unimodular σ hunim v).unitDet)
    (D.S_flag ∪ allResPlaces E D.partition s ρ) (fun _ hv => D.rankTwoBoxes_std_outside σ s ρ hv) hEr
  rw [Finset.sum_range_succ, Finset.sum_range_one,
    D.rankTwoBoxes_vol_sum σ hs hρ hdisj] at hbounds
  simpa using hbounds

/-- Height bound on a shortest row at the start of a bad run: `h_max(U) ≤ s W / 2 + poleSum(a)`. -/
lemma shortest_projHeight_le (σ : Gal(E/ℚ)) {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ)
    (hunim : ∀ v ∈ allResPlaces E D.partition s ρ,
      v ∉ D.S_flag ∧ ∀ i g, (D.slotLocalBox σ i g v.resPrime).Unimodular v)
    {x : Fin 2 → E} (hx0 : x ≠ 0)
    (hxlat : x ∈ LocalBox.boxLattice (D.rankTwoBoxes σ s ρ))
    (hxinf : Real.log (infNorm x) ≤ 0) :
    projHeight x ≤ s * (D.totalFlagWeight / 2) +
      poleSum D.partition (fun i g => (D.a i g : ℝ)) σ s ρ := by
  have hdisj : Disjoint D.S_flag (allResPlaces E D.partition s ρ) :=
    Finset.disjoint_right.mpr fun v hv => (hunim v hv).1
  let T := D.S_flag ∪ allResPlaces E D.partition s ρ
  let E_hi : Place E → ℝ := fun w => match w with
    | .inf _ => 0
    | .fin v => if v ∈ T then (D.rankTwoBoxes σ s ρ v).w 0 else 0
  have hE_light : Light E_hi := by
    rw [light_iff_eventually, Place.eventually_iff_fin]
    filter_upwards [T.finite_toSet.eventually_cofinite_notMem] with v hv
    exact ite_eq_right hv
  have hsup_le : ∀ w : Place E, Gauge.sup w x ≤ Real.exp (E_hi w) := by
    rintro (w | v)
    · simp only [E_hi, Real.exp_zero]
      exact (sup_inf_le_infNorm x w).trans ((Real.log_le_iff_le_exp (infNorm_pos hx0)).mp hxinf |>.trans (by simp))
    · dsimp only [E_hi]
      by_cases hvT : v ∈ T
      · rw [ite_eq_left hvT]
        have hu := D.rankTwoBoxes_unimodular σ hunim v
        have hant : (D.rankTwoBoxes σ s ρ v).w 1 ≤ (D.rankTwoBoxes σ s ρ v).w 0 := by
          by_cases hvf : v ∈ D.S_flag
          · rw [D.rankTwoBoxes_eq_flag σ s ρ hvf]
            exact D.flagLocalBox_w_antitone σ hs.le (zero_lt_one.trans hρ).le v
          · have hvall : v ∈ allResPlaces E D.partition s ρ :=
              (Finset.mem_union.mp hvT).resolve_left hvf
            obtain ⟨i, hi⟩ := (mem_allResPlaces D.partition s ρ v).mp hvall
            rw [D.rankTwoBoxes_eq_slot σ hs hρ hvf hi]
            exact D.slotLocalBox_w_antitone σ i ((frob v)⁻¹ * σ) v.resPrime
        exact (D.rankTwoBoxes σ s ρ v).localGauge_le_max_exp v hu hant (hxlat v)
      · rw [ite_eq_right hvT, Real.exp_zero]
        have hstd := D.rankTwoBoxes_std_outside σ s ρ hvT
        have hxv := hxlat v
        rw [hstd, LocalBox.contains_std_iff] at hxv
        exact Gauge.sup_le zero_le_one hxv
  have hmean_E : mean E_hi = s * (D.totalFlagWeight / 2) +
      poleSum D.partition (fun i g => (D.a i g : ℝ)) σ s ρ := by
    have hfs : Function.HasFiniteSupport (fun w : Place E => w.weight * E_hi w) :=
      hE_light.hasFiniteSupport.mul_right Place.weight
    rw [mean_place, Place.finsum_split hfs]
    simp only [E_hi, mul_zero, Finset.sum_const_zero, zero_add]
    rw [finsum_eq_sum_of_support_subset _ (s := T)]
    · calc
        ∑ v ∈ T, v.place.weight * (if v ∈ T then (D.rankTwoBoxes σ s ρ v).w 0 else 0)
          = ∑ v ∈ T, v.place.weight * (D.rankTwoBoxes σ s ρ v).w 0 :=
            Finset.sum_congr rfl fun v hv => by simp [hv]
        _ = (∑ v ∈ D.S_flag, v.place.weight * (D.rankTwoBoxes σ s ρ v).w 0) +
            (∑ v ∈ allResPlaces E D.partition s ρ, v.place.weight * (D.rankTwoBoxes σ s ρ v).w 0) :=
            Finset.sum_union hdisj
        _ = s * (D.totalFlagWeight / 2) +
            poleSum D.partition (fun i g => (D.a i g : ℝ)) σ s ρ := by
          congr 1
          · unfold totalFlagWeight
            rw [Finset.sum_div, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v hv => ?_
            rw [D.rankTwoBoxes_eq_flag σ s ρ hv]
            simp only [flagLocalBox, Matrix.cons_val_zero]
            ring
          · have hsum_vol := D.rankTwoBoxes_vol_sum σ hs hρ hdisj
            rw [Finset.sum_union hdisj] at hsum_vol
            have hflag_vol : ∑ v ∈ D.S_flag, v.place.weight * (D.rankTwoBoxes σ s ρ v).vol =
                -((ρ - 1) * s * (D.totalFlagWeight / 2)) := by
              unfold totalFlagWeight
              rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun v hv => ?_
              rw [D.rankTwoBoxes_eq_flag σ s ρ hv, D.flagLocalBox_vol]; ring
            have hres_vol : ∑ v ∈ allResPlaces E D.partition s ρ,
                v.place.weight * (D.rankTwoBoxes σ s ρ v).vol =
                poleSum D.partition (fun i g => (D.a i g : ℝ)) σ s ρ := by linarith
            rw [← hres_vol]
            refine Finset.sum_congr rfl fun v hv => ?_
            have hnf : v ∉ D.S_flag := Finset.disjoint_right.mp hdisj hv
            obtain ⟨i, hi⟩ := (mem_allResPlaces D.partition s ρ v).mp hv
            rw [D.rankTwoBoxes_eq_slot σ hs hρ hnf hi, D.slotLocalBox_vol]
            simp [slotLocalBox]
    · intro v hv
      by_contra h
      have hv' : v ∉ T := h
      exact hv (by simp [hv'])
  exact (good_sup.height_le hx0 hE_light hsup_le).trans_eq hmean_E

/-! ### Line restriction estimate (`eq:Dline`), uniform in `U` -/

/-- Exact weighted sum `∑_v n_v A_v(z, s, ρ)` for the line `V = σ⁻¹(E ∙ z)`. -/
def lineAllowanceSum (σ : Gal(E/ℚ)) (s ρ : ℝ) (z : Fin 2 → E) : ℝ :=
  let V := Submodule.span E {galVec σ⁻¹ z}
  (∑ v ∈ D.S_flag, v.place.weight *
    (if Submodule.span E {D.flagRow v 0} = V then s * (D.w_flag v / 2)
      else -(ρ * s * (D.w_flag v / 2)))) +
  poleSum D.partition
    (fun i g => if Submodule.span E {D.slotBasis i g 0} = V then (D.a i g : ℝ) else 0) σ s ρ

/-- **Finite adelic line-height comparison** (the product-formula core of `eq:Dline`):
there is a constant `C_form ≥ 0` (independent of `z, s, ρ`) such that for ALL `z ≠ 0` and
all sufficiently large `s`,
`-lineAllowanceSum - C_form * (1 + h_max(z)) ≤ height (boxGauge) z ≤ -lineAllowanceSum + h_max(z)`. -/
lemma rankTwo_line_height_bounds (σ : Gal(E/ℚ)) :
    ∃ C_form : ℝ, 0 ≤ C_form ∧ ∀ {s ρ : ℝ}, 0 < s → 1 < ρ →
      ∀ (hunim : ∀ v ∈ allResPlaces E D.partition s ρ,
        v ∉ D.S_flag ∧ ∀ i g, (D.slotLocalBox σ i g v.resPrime).Unimodular v),
      ∀ z : Fin 2 → E, z ≠ 0 →
        -D.lineAllowanceSum σ s ρ z - C_form * (1 + projHeight z) ≤
          height (LocalBox.boxGauge (D.rankTwoBoxes σ s ρ)
            (fun v => (D.rankTwoBoxes_unimodular σ hunim v).unitDet)) z ∧
        height (LocalBox.boxGauge (D.rankTwoBoxes σ s ρ)
            (fun v => (D.rankTwoBoxes_unimodular σ hunim v).unitDet)) z ≤
          -D.lineAllowanceSum σ s ρ z + projHeight z := by
  -- Finite index type for all second-coordinate linear forms appearing at flags and slots.
  let FormIdx := {v : FinPlace E // v ∈ D.S_flag} ⊕ (ι × Gal(E/ℚ))
  let form : FormIdx → (Fin 2 → E) →ₗ[E] E := fun idx =>
    match idx with
    | Sum.inl v =>
      let B := D.flagLocalBox σ 1 1 v.1
      LocalBox.coord1Form B.b B.det
    | Sum.inr ig =>
      let b_vec : Fin 2 → Fin 2 → E := fun j => galVec σ (D.slotBasis ig.1 ig.2 j)
      let d_val : E := (Pi.basisFun E (Fin 2)).det b_vec
      LocalBox.coord1Form b_vec d_val
  -- For each form `f`, pick a nonnegative light `E_f` with `abv w (f z) ≤ exp (E_f w) * sup w z`.
  have hlow : ∀ idx : FormIdx, ∃ Ef : Place E → ℝ,
      Light Ef ∧ (∀ w, 0 ≤ Ef w) ∧
      ∀ (w : Place E) (x : Fin 2 → E), w.abv (form idx x) ≤ Real.exp (Ef w) * Gauge.sup w x := by
    intro idx
    obtain ⟨Ef, hEf, hle⟩ := good_sup.lower (P := Place E) (form idx)
    refine ⟨fun w => max (Ef w) 0, hEf.max light_zero, fun w => le_max_right _ _, fun w x => ?_⟩
    exact (hle w x).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (le_max_left _ _)) (Gauge.sup_nonneg w x))
  choose Ef hEf_light hEf_nn hEf_le using hlow
  let C_form : ℝ := (Fintype.card FormIdx : ℝ) + ∑ idx : FormIdx, mean (Ef idx)
  have hC_nn : 0 ≤ C_form := add_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun idx _ => mean_nonneg (hEf_light idx) (hEf_nn idx))
  refine ⟨C_form, hC_nn, fun {s ρ} hs hρ hunim z hz => ?_⟩
  have hdisj : Disjoint D.S_flag (allResPlaces E D.partition s ρ) :=
    Finset.disjoint_right.mpr fun v hv => (hunim v hv).1
  let F := D.rankTwoBoxes σ s ρ
  let hd : ∀ v, (F v).UnitDet v := fun v => (D.rankTwoBoxes_unimodular σ hunim v).unitDet
  let g := LocalBox.boxGauge F hd
  let T := D.S_flag ∪ allResPlaces E D.partition s ρ
  have hcof : ∀ᶠ v in cofinite, F v = LocalBox.std :=
    T.finite_toSet.eventually_cofinite_notMem.mono (fun _ hv => D.rankTwoBoxes_std_outside σ s ρ hv)
  have hG := LocalBox.boxGauge_good F hd hcof
  -- Express `height g z - projHeight z` as a finite sum over `T`.
  have hdiff_eq : height g z - projHeight z =
      ∑ v ∈ T, v.place.weight * (Real.log (g (Place.fin v) z) - Real.log (Gauge.sup (Place.fin v) z)) := by
    have hmean := (hG.hasMean_height z).sub (good_sup.hasMean_height z)
    change height (LocalBox.boxGauge F hd) z - height Gauge.sup z = _
    rw [← hmean.eq, mean_place]
    have hfs : Function.HasFiniteSupport
        (fun w : Place E => w.weight * (Real.log (g w z) - Real.log (Gauge.sup w z))) :=
      hmean.light.hasFiniteSupport.mul_right Place.weight
    rw [Place.finsum_split hfs]
    have hinf_zero : ∑ w : InfinitePlace E,
        (Place.inf w).weight * (Real.log (g (Place.inf w) z) - Real.log (Gauge.sup (Place.inf w) z)) = 0 :=
      Finset.sum_eq_zero fun w _ => by simp [g, LocalBox.boxGauge]
    rw [hinf_zero, zero_add]
    rw [finsum_eq_sum_of_support_subset _ (s := T)]
    intro v hv
    by_contra h
    have hv' : v ∉ T := h
    have hstd := D.rankTwoBoxes_std_outside σ s ρ hv'
    have hgeq : g (Place.fin v) z = Gauge.sup (Place.fin v) z := by
      change (F v).localGauge v (hd v) z = Gauge.sup v.place z
      rw [(F v).localGauge_std v (hd v) hstd]
    exact hv (by simp [hgeq])
  -- Local allowance `Av v` at each `v ∈ T`.
  let V := Submodule.span E {galVec σ⁻¹ z}
  let Av : FinPlace E → ℝ := fun v =>
    if Submodule.span E {(F v).b 0} = Submodule.span E {z} then (F v).w 0 else (F v).w 1
  -- Show `∑ v ∈ T, v.place.weight * Av v = D.lineAllowanceSum σ s ρ z`.
  have hAv_sum : ∑ v ∈ T, v.place.weight * Av v = D.lineAllowanceSum σ s ρ z := by
    dsimp only [T]
    rw [Finset.sum_union hdisj, lineAllowanceSum]
    congr 1
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hFv : F v = D.flagLocalBox σ s ρ v := D.rankTwoBoxes_eq_flag σ s ρ hv
      have hiff : Submodule.span E {(F v).b 0} = Submodule.span E {z} ↔
          Submodule.span E {D.flagRow v 0} = V := by
        rw [hFv]
        change Submodule.span E {galVec σ (D.flagRow v 0)} = Submodule.span E {z} ↔
          Submodule.span E {D.flagRow v 0} = Submodule.span E {galVec σ⁻¹ z}
        rw [eq_comm, ← span_galVec_eq_iff, eq_comm]
      dsimp only [Av]
      by_cases hc : Submodule.span E {(F v).b 0} = Submodule.span E {z}
      · have hc' : Submodule.span E {D.flagRow v 0} = Submodule.span E {galVec σ⁻¹ z} := hiff.mp hc
        rw [ite_eq_left hc, ite_eq_left hc', hFv]
        rfl
      · have hc' : Submodule.span E {D.flagRow v 0} ≠ Submodule.span E {galVec σ⁻¹ z} := mt hiff.mpr hc
        rw [ite_eq_right hc, ite_eq_right hc', hFv]
        rfl
    · -- Resonant sum matches `poleSum`.
      have hdisj_places : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
          (fun i => (resPrimes (D.partition.piece i) s ρ).biUnion fun p => pPlaces E p.val) := by
        intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v hvi hvj
        rw [Finset.mem_biUnion] at hvi hvj
        obtain ⟨p1, hp1, hv1⟩ := hvi
        obtain ⟨p2, hp2, hv2⟩ := hvj
        have hp12 : p1 = p2 := Subtype.ext ((mem_pPlaces.mp hv1).symm.trans (mem_pPlaces.mp hv2))
        subst hp12
        exact Finset.disjoint_left.mp (resPrimes_disjoint D.partition hs hρ hij) hp1 hp2
      have hall_eq : allResPlaces E D.partition s ρ =
          Finset.univ.biUnion (fun i => (resPrimes (D.partition.piece i) s ρ).biUnion
            fun p => pPlaces E p.val) := by
        ext v
        simp only [allResPlaces, allResPrimes, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨p, ⟨i, hi⟩, hp⟩ => ⟨i, p, hi, hp⟩, fun ⟨i, p, hi, hp⟩ => ⟨p, ⟨i, hi⟩, hp⟩⟩
      rw [hall_eq, Finset.sum_biUnion hdisj_places]
      unfold poleSum
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdisj_p : (resPrimes (D.partition.piece i) s ρ : Set Nat.Primes).PairwiseDisjoint
          (fun p => pPlaces E p.val) := by
        intro p1 _ p2 _ hp12
        change Disjoint (pPlaces E p1.val) (pPlaces E p2.val)
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact hp12 (Subtype.ext ((mem_pPlaces.mp hv1).symm.trans (mem_pPlaces.mp hv2)))
      rw [Finset.sum_biUnion hdisj_p]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hres_eq : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
      have hvall : v ∈ allResPlaces E D.partition s ρ :=
        (mem_allResPlaces D.partition s ρ v).mpr ⟨i, hres_eq.symm ▸ hp⟩
      have hnf : v ∉ D.S_flag := Finset.disjoint_right.mp hdisj hvall
      have hFv : F v = D.slotLocalBox σ i ((frob v)⁻¹ * σ) p := by
        rw [← hres_eq]; exact D.rankTwoBoxes_eq_slot σ hs hρ hnf (hres_eq.symm ▸ hp)
      have hiff : Submodule.span E {(F v).b 0} = Submodule.span E {z} ↔
          Submodule.span E {D.slotBasis i ((frob v)⁻¹ * σ) 0} = V := by
        rw [hFv]
        change Submodule.span E {galVec σ (D.slotBasis i ((frob v)⁻¹ * σ) 0)} = Submodule.span E {z} ↔
          Submodule.span E {D.slotBasis i ((frob v)⁻¹ * σ) 0} = Submodule.span E {galVec σ⁻¹ z}
        rw [eq_comm, ← span_galVec_eq_iff, eq_comm]
      dsimp only [Av]
      by_cases hc : Submodule.span E {(F v).b 0} = Submodule.span E {z}
      · have hc' : Submodule.span E {D.slotBasis i ((frob v)⁻¹ * σ) 0} =
            Submodule.span E {galVec σ⁻¹ z} := hiff.mp hc
        rw [ite_eq_left hc, ite_eq_left hc', hFv]
        simp only [slotLocalBox, Matrix.cons_val_zero]
        ring
      · have hc' : Submodule.span E {D.slotBasis i ((frob v)⁻¹ * σ) 0} ≠
            Submodule.span E {galVec σ⁻¹ z} := mt hiff.mpr hc
        rw [ite_eq_right hc, ite_eq_right hc', hFv]
        simp only [slotLocalBox, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
  -- Local helper: `F v` has `w 1 ≤ w 0` for all `v ∈ T`.
  have hant : ∀ v ∈ T, (F v).w 1 ≤ (F v).w 0 := by
    intro v hv
    by_cases hvf : v ∈ D.S_flag
    · change (D.rankTwoBoxes σ s ρ v).w 1 ≤ (D.rankTwoBoxes σ s ρ v).w 0
      rw [D.rankTwoBoxes_eq_flag σ s ρ hvf]
      exact D.flagLocalBox_w_antitone σ hs.le (zero_lt_one.trans hρ).le v
    · have hvall : v ∈ allResPlaces E D.partition s ρ := (Finset.mem_union.mp hv).resolve_left hvf
      obtain ⟨i, hi⟩ := (mem_allResPlaces D.partition s ρ v).mp hvall
      change (D.rankTwoBoxes σ s ρ v).w 1 ≤ (D.rankTwoBoxes σ s ρ v).w 0
      rw [D.rankTwoBoxes_eq_slot σ hs hρ hvf hi]
      exact D.slotLocalBox_w_antitone σ i ((frob v)⁻¹ * σ) v.resPrime
  -- Local upper bound at every `v ∈ T`: `log (g v z) - log (sup v z) ≤ -Av v`.
  have hloc_upper : ∀ v ∈ T,
      Real.log (g (Place.fin v) z) - Real.log (Gauge.sup (Place.fin v) z) ≤ -Av v := by
    intro v hv
    have hu := D.rankTwoBoxes_unimodular σ hunim v
    have hpos_g : 0 < g (Place.fin v) z := hG.pos (Place.fin v) hz
    have hpos_sup : 0 < Gauge.sup (Place.fin v) z := good_sup.pos (Place.fin v) hz
    dsimp only [Av]
    by_cases hspan : Submodule.span E {(F v).b 0} = Submodule.span E {z}
    · rw [ite_eq_left hspan]
      have h1 : ((F v).basisOfUnitDet v hu.unitDet).repr z 1 = 0 :=
        ((F v).repr_one_eq_zero_iff v hu.unitDet hz).mpr hspan.symm
      have heq : g (Place.fin v) z = Real.exp (-(F v).w 0) * Gauge.sup v.place z :=
        (F v).localGauge_eq_of_snd_zero v hu h1
      rw [heq, Real.log_mul (Real.exp_pos _).ne' hpos_sup.ne', Real.log_exp]
      linarith
    · rw [ite_eq_right hspan]
      have hle : g (Place.fin v) z ≤ Real.exp (-(F v).w 1) * Gauge.sup v.place z :=
        (F v).localGauge_le_of_antitone v hu (hant v hv) z
      have hlog := log_le_of_le_exp_mul hpos_g hle
      linarith
  -- Upper bound on `height g z` follows immediately!
  have h_upper : height g z ≤ -D.lineAllowanceSum σ s ρ z + projHeight z := by
    have hsum_le : ∑ v ∈ T, v.place.weight *
        (Real.log (g (Place.fin v) z) - Real.log (Gauge.sup (Place.fin v) z)) ≤
        -∑ v ∈ T, v.place.weight * Av v := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun v hv => ?_
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (hloc_upper v hv) v.place.weight_pos.le
    rw [hAv_sum] at hsum_le
    linarith
  -- Assign each `v ∈ T` to its `idxOf v : FormIdx` so that `coord1Form (F v).b (F v).det = form (idxOf v)`.
  let idxOf (v : FinPlace E) (hv : v ∈ T) : FormIdx :=
    if hvf : v ∈ D.S_flag then Sum.inl ⟨v, hvf⟩
    else
      have hvr : ∃ i : ι, v.resPrime ∈ resPrimes (D.partition.piece i) s ρ :=
        (mem_allResPlaces D.partition s ρ v).mp ((Finset.mem_union.mp hv).resolve_left hvf)
      Sum.inr (hvr.choose, (frob v)⁻¹ * σ)
  have hform_eq : ∀ (v : FinPlace E) (hv : v ∈ T),
      LocalBox.coord1Form (F v).b (F v).det z = form (idxOf v hv) z := by
    intro v hv
    dsimp only [idxOf]
    split
    · rename_i hvf
      have hFv : F v = D.flagLocalBox σ s ρ v := D.rankTwoBoxes_eq_flag σ s ρ hvf
      simp only [hFv, form, flagLocalBox, LocalBox.det]
    · rename_i hvf
      have hvr : ∃ i : ι, v.resPrime ∈ resPrimes (D.partition.piece i) s ρ :=
        (mem_allResPlaces D.partition s ρ v).mp ((Finset.mem_union.mp hv).resolve_left hvf)
      have hFv : F v = D.slotLocalBox σ hvr.choose ((frob v)⁻¹ * σ) v.resPrime :=
        D.rankTwoBoxes_eq_slot σ hs hρ hvf hvr.choose_spec
      simp only [hFv, form, slotLocalBox, LocalBox.det]
  -- Local lower bound at `v ∈ T` via `form (idxOf v hv)`.
  have hloc_lower : ∀ (v : FinPlace E) (hv : v ∈ T),
      (form (idxOf v hv) z = 0 →
        Real.log (g (Place.fin v) z) - Real.log (Gauge.sup (Place.fin v) z) + Av v = 0) ∧
      (form (idxOf v hv) z ≠ 0 →
        Real.log (v.abv (form (idxOf v hv) z)) - Real.log (Gauge.sup (Place.fin v) z) ≤
          Real.log (g (Place.fin v) z) - Real.log (Gauge.sup (Place.fin v) z) + Av v) := by
    intro v hv
    have hu := D.rankTwoBoxes_unimodular σ hunim v
    have hpos_g : 0 < g (Place.fin v) z := hG.pos (Place.fin v) hz
    have hpos_sup : 0 < Gauge.sup (Place.fin v) z := good_sup.pos (Place.fin v) hz
    have hrepr1 : ((F v).basisOfUnitDet v hu.unitDet).repr z 1 = form (idxOf v hv) z :=
      ((F v).repr_one_eq_coord1Form v hu.unitDet z).trans (hform_eq v hv)
    constructor
    · intro hf0
      have hspan : Submodule.span E {(F v).b 0} = Submodule.span E {z} :=
        (((F v).repr_one_eq_zero_iff v hu.unitDet hz).mp (hrepr1.trans hf0)).symm
      have heq : g (Place.fin v) z = Real.exp (-(F v).w 0) * Gauge.sup v.place z :=
        (F v).localGauge_eq_of_snd_zero v hu (hrepr1.trans hf0)
      simp only [Av, ite_eq_left hspan]
      rw [heq, Real.log_mul (Real.exp_pos _).ne' hpos_sup.ne', Real.log_exp]
      ring
    · intro hfne
      have hspan : Submodule.span E {(F v).b 0} ≠ Submodule.span E {z} := fun h =>
        hfne (hrepr1.symm.trans (((F v).repr_one_eq_zero_iff v hu.unitDet hz).mpr h.symm))
      simp only [Av, ite_eq_right hspan]
      have hge : Real.exp (-(F v).w 1) * v.abv (form (idxOf v hv) z) ≤ g (Place.fin v) z := by
        rw [← hform_eq v hv]
        exact (F v).localGauge_ge_coord1 v hu.unitDet z
      have hpos_f : 0 < v.abv (form (idxOf v hv) z) := v.abv.pos hfne
      have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hpos_f) hge
      rw [Real.log_mul (Real.exp_pos _).ne' hpos_f.ne', Real.log_exp] at hlog
      linarith
  -- Group places in `T` by `idx : FormIdx` and apply the product formula to each `form idx`.
  have h_lower : -D.lineAllowanceSum σ s ρ z - C_form * (1 + projHeight z) ≤ height g z := by
    by_cases hT : T = ∅
    · have hS0 : D.S_flag = ∅ := Finset.subset_empty.mp (hT ▸ Finset.subset_union_left)
      have hAv0 : D.lineAllowanceSum σ s ρ z = 0 := by rw [← hAv_sum, hT, Finset.sum_empty]
      have hdiff0 : height g z - projHeight z = 0 := by rw [hdiff_eq, hT, Finset.sum_empty]
      have hh_nn : 0 ≤ projHeight z := projHeight_nonneg z
      have hC_prod : 0 ≤ C_form * (1 + projHeight z) := mul_nonneg hC_nn (by linarith)
      linarith
    · obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      let defaultIdx : FormIdx := idxOf v₀ hv₀
      let T_idx (idx : FormIdx) : Finset (FinPlace E) :=
        T.filter fun v => if hv : v ∈ T then idxOf v hv = idx else False
      have hfiber_sum : ∀ (φ : FinPlace E → ℝ),
          ∑ v ∈ T, φ v = ∑ idx : FormIdx, ∑ v ∈ T_idx idx, φ v := by
        intro φ
        symm
        have hmap : ∀ v ∈ T, (if hv : v ∈ T then idxOf v hv else defaultIdx) ∈
            (Finset.univ : Finset FormIdx) := fun _ _ => Finset.mem_univ _
        have hfib := Finset.sum_fiberwise_of_maps_to hmap φ
        rw [← hfib]
        refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr ?_ (fun _ _ => rfl)
        ext v
        simp only [T_idx, Finset.mem_filter]
        constructor
        · rintro ⟨hv, h⟩; exact ⟨hv, by simpa [hv] using h⟩
        · rintro ⟨hv, h⟩; exact ⟨hv, by simpa [hv] using h⟩
      have hidx_bound : ∀ idx : FormIdx,
          -(mean (Ef idx) + projHeight z) ≤
            ∑ v ∈ T_idx idx, v.place.weight *
              (Real.log (g (Place.fin v) z) - Real.log (Gauge.sup (Place.fin v) z) + Av v) := by
        intro idx
        by_cases hfz : form idx z = 0
        · have hzero : ∑ v ∈ T_idx idx, v.place.weight *
              (Real.log (g (Place.fin v) z) - Real.log (Gauge.sup (Place.fin v) z) + Av v) = 0 := by
            refine Finset.sum_eq_zero fun v hv => ?_
            have hvT : v ∈ T := (Finset.mem_filter.mp hv).1
            have hidx_eq : idxOf v hvT = idx := by simpa [hvT] using (Finset.mem_filter.mp hv).2
            rw [(hloc_lower v hvT).1 (hidx_eq.symm ▸ hfz), mul_zero]
          rw [hzero]
          linarith [mean_nonneg (hEf_light idx) (hEf_nn idx), projHeight_nonneg z]
        · let ψ : Place E → ℝ := fun w =>
            Ef idx w + Real.log (Gauge.sup w z) - Real.log (w.abv (form idx z))
          have hψ_nn : ∀ w : Place E, 0 ≤ ψ w := by
            intro w
            have h1 := log_le_of_le_exp_mul (w.abv.pos hfz) (hEf_le idx w z)
            dsimp only [ψ]; linarith
          have hψ_mean : HasMean ψ (mean (Ef idx) + projHeight z - 0) :=
            ((hEf_light idx).hasMean.add (good_sup.hasMean_height z)).sub (hasMean_log (form idx z))
          have hsum_ψ_le : ∑ v ∈ T_idx idx, v.place.weight * ψ (Place.fin v) ≤
              mean (Ef idx) + projHeight z := by
            have hfs : Function.HasFiniteSupport (fun w : Place E => w.weight * ψ w) :=
              hψ_mean.light.hasFiniteSupport.mul_right Place.weight
            have heq_m := hψ_mean.eq
            rw [sub_zero, mean_place, Place.finsum_split hfs] at heq_m
            have hinf_nn : 0 ≤ ∑ w : InfinitePlace E, (Place.inf w).weight * ψ (Place.inf w) :=
              Finset.sum_nonneg fun w _ => mul_nonneg (Place.inf w).weight_pos.le (hψ_nn _)
            have hfin_ge : ∑ v ∈ T_idx idx, v.place.weight * ψ (Place.fin v) ≤
                ∑ᶠ v : FinPlace E, v.place.weight * ψ (Place.fin v) := by
              have hfs_fin : Function.HasFiniteSupport
                  (fun v : FinPlace E => v.place.weight * ψ (Place.fin v)) :=
                hfs.preimage Place.fin_injective.injOn
              rw [finsum_eq_sum_of_support_subset _ (s := T_idx idx ∪ hfs_fin.toFinset)
                (fun v hv => Finset.mem_union_right _ (hfs_fin.mem_toFinset.mpr hv))]
              exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
                (fun v _ _ => mul_nonneg v.place.weight_pos.le (hψ_nn _))
            linarith
          have hneg_le : -(∑ v ∈ T_idx idx, v.place.weight *
              (Real.log (g (Place.fin v) z) - Real.log (Gauge.sup (Place.fin v) z) + Av v)) ≤
              ∑ v ∈ T_idx idx, v.place.weight * ψ (Place.fin v) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_le_sum fun v hv => ?_
            have hvT : v ∈ T := (Finset.mem_filter.mp hv).1
            have hidx_eq : idxOf v hvT = idx := by simpa [hvT] using (Finset.mem_filter.mp hv).2
            have hlow_v := (hloc_lower v hvT).2 (hidx_eq.symm ▸ hfz)
            rw [hidx_eq] at hlow_v
            rw [← mul_neg]
            refine mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
            dsimp only [ψ]
            rw [Place.abv_fin]
            linarith [hEf_nn idx (Place.fin v), hlow_v]
          linarith
      have htot_lo : -(∑ idx : FormIdx, (mean (Ef idx) + projHeight z)) ≤
          ∑ v ∈ T, v.place.weight *
            (Real.log (g (Place.fin v) z) - Real.log (Gauge.sup (Place.fin v) z) + Av v) := by
        rw [hfiber_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun idx _ => hidx_bound idx
      have htot_eq : ∑ v ∈ T, v.place.weight *
            (Real.log (g (Place.fin v) z) - Real.log (Gauge.sup (Place.fin v) z) + Av v) =
          (height g z - projHeight z) + D.lineAllowanceSum σ s ρ z := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, hdiff_eq, hAv_sum]
      have hsum_idx_eq : ∑ idx : FormIdx, (mean (Ef idx) + projHeight z) =
          (∑ idx : FormIdx, mean (Ef idx)) + (Fintype.card FormIdx : ℝ) * projHeight z := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hmean_nn : 0 ≤ ∑ idx : FormIdx, mean (Ef idx) :=
        Finset.sum_nonneg fun idx _ => mean_nonneg (hEf_light idx) (hEf_nn idx)
      have hh_nn : 0 ≤ projHeight z := projHeight_nonneg z
      have hC_ge : (∑ idx : FormIdx, mean (Ef idx)) + (Fintype.card FormIdx : ℝ) * projHeight z ≤
          C_form * (1 + projHeight z) := by
        dsimp only [C_form]
        nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card FormIdx)]
      linarith
  exact ⟨h_lower, h_upper⟩

/-- **Uniform line restriction estimate (`spectral-main.tex` eq. `eq:Dline`)**:
there exist fixed constants `C_h ≥ 1`, `C_δ ≥ 0` (independent of `δ`, `s`, and `z`) such that
for any `0 < δ ≤ δ₁` (with `δ₁ < min_i piece_i.len`) and any `γ > 0`, eventually as `s → ∞`,
for ALL nonzero `z : Fin 2 → E` simultaneously (with `ρ = exp δ`),
`|lineMin (D.rankTwoBoxes σ s ρ) z - s * (W / 2 - M(σ⁻¹(E ∙ z)))| ≤ C_h * (1 + h_max(z)) + C_δ * (ρ - 1) * s + γ * s`. -/
theorem rankTwo_line_min_uniform (hCheb : HasChebotarevTheta E) (σ : Gal(E/ℚ)) :
    ∃ (δ₁ : ℝ), 0 < δ₁ ∧ δ₁ ≤ 1 ∧ (∀ i : ι, δ₁ < (D.partition.piece i).len) ∧
    ∃ (C_h C_δ : ℝ), 1 ≤ C_h ∧ 0 ≤ C_δ ∧
      ∀ {δ γ : ℝ}, 0 < δ → δ ≤ δ₁ → 0 < γ →
        ∀ᶠ s : ℝ in atTop,
          ∀ z : Fin 2 → E, z ≠ 0 →
            |LocalBox.lineMin (D.rankTwoBoxes σ s (Real.exp δ)) z -
              s * (D.totalFlagWeight / 2 - D.lineMass (Submodule.span E {galVec σ⁻¹ z}))| ≤
              C_h * (1 + projHeight z) + C_δ * (Real.exp δ - 1) * s + γ * s := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le1, hδ₁_len⟩ := exists_delta_lt_len D.partition
  obtain ⟨B_unim, hB_unim1, hB_unim⟩ := D.exists_unimodular_cutoff σ
  obtain ⟨C_form, hC_form_nn, hline_h⟩ := D.rankTwo_line_height_bounds σ
  obtain ⟨Er, -, -, hEr_budget⟩ := exists_roundBudget (K := E)
    ((D.S_flag : Set (FinPlace E)).image Place.fin) (D.S_flag.finite_toSet.image _)
  let C_h : ℝ := max 1 (C_form + fieldLoss E + mean Er + 1)
  let C_δ : ℝ := D.totalFlagWeight / 2 +
    (∑ i : ι, ∑ g : Gal(E/ℚ), (D.a i g : ℝ) / (D.partition.piece i).hi) / (Module.finrank ℚ E : ℝ)
  have hCh_ge1 : 1 ≤ C_h := le_max_left _ _
  have hCδ_nn : 0 ≤ C_δ := add_nonneg (div_nonneg D.totalFlagWeight_nonneg zero_le_two)
    (div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun g _ =>
      div_nonneg (Nat.cast_nonneg _) (D.partition.piece i).hi_pos.le)
      (Nat.cast_pos.mpr Module.finrank_pos).le)
  have hEr_mean_nn : 0 ≤ mean Er := by
    have hR : Rounds (Gauge.sup (P := Place E) (ι := Fin 2)) Er :=
      hEr_budget Gauge.sup (fun v x => Gauge.sup_nonneg v x)
        (fun v _ _ x => sup_mem_value v x)
    exact hR.mean_nonneg
  refine ⟨δ₁, hδ₁_pos, hδ₁_le1, hδ₁_len, C_h, C_δ, hCh_ge1, hCδ_nn,
    fun {δ γ} hδ_pos hδ_le hγ => ?_⟩
  let ρ := Real.exp δ
  have hρ1 : 1 < ρ := Real.one_lt_exp_iff.mpr hδ_pos
  have hρ_ratio : ∀ i : ι, ρ / (D.partition.piece i).hi ≤ 1 / (D.partition.piece i).lo :=
    fun i => exp_delta_ratio_le (hδ_le.trans_lt (hδ₁_len i)).le
  -- Uniform Chebotarev error across all boolean masks `ι × Gal(E/ℚ) → Bool`!
  let maskedA (mask : ι × Gal(E/ℚ) → Bool) (i : ι) (g : Gal(E/ℚ)) : ℝ :=
    if mask (i, g) then (D.a i g : ℝ) else 0
  have hmask_ev : ∀ᶠ s : ℝ in atTop, ∀ mask : ι × Gal(E/ℚ) → Bool,
      |poleSum D.partition (maskedA mask) σ s ρ / s -
        (∑ i : ι, ∑ g : Gal(E/ℚ),
          maskedA mask i g * (1 / (D.partition.piece i).lo - ρ / (D.partition.piece i).hi)) /
          (Module.finrank ℚ E : ℝ)| ≤ γ := by
    refine Filter.eventually_all.mpr fun mask => ?_
    have hp := chebotarev_pole_sum hCheb D.partition (maskedA mask) σ hρ1.le hρ_ratio
    exact (hp.eventually (Metric.ball_mem_nhds _ hγ)).mono fun s hs => by
      simpa [Real.dist_eq] using (Metric.mem_ball.mp hs).le
  filter_upwards [eventually_ge_atTop B_unim, hmask_ev] with s hsB hmask
  have hs0 : 0 < s := lt_of_lt_of_le (by linarith) hsB
  have hunim := hB_unim hsB hρ1.le
  let F := D.rankTwoBoxes σ s ρ
  let hd : ∀ v, (F v).UnitDet v := fun v => (D.rankTwoBoxes_unimodular σ hunim v).unitDet
  have hcof : ∀ᶠ v in cofinite, F v = LocalBox.std :=
    (D.S_flag ∪ allResPlaces E D.partition s ρ).finite_toSet.eventually_cofinite_notMem.mono
      (fun _ hv => D.rankTwoBoxes_std_outside σ s ρ hv)
  have hEr : Rounds (LocalBox.boxGauge F hd) Er :=
    LocalBox.boxGauge_rounds F hd D.S_flag (fun v hv => D.rankTwoBoxes_exact_outside_flag σ s ρ hv)
      (fun g hnn hex => hEr_budget g hnn hex)
  intro z hz
  obtain ⟨hlo_h, hhi_h⟩ := hline_h hs0 hρ1 hunim z hz
  have hlm_lo := LocalBox.height_le_lineMin F hd hcof hz
  have hlm_hi := LocalBox.lineMin_le_height_add F hd hcof hEr hz
  -- Compare `-lineAllowanceSum` with `s * (W / 2 - lineMass V)`.
  let V := Submodule.span E {galVec σ⁻¹ z}
  let mask : ι × Gal(E/ℚ) → Bool :=
    fun ig => decide (Submodule.span E {D.slotBasis ig.1 ig.2 0} = V)
  have hmask_eq : (fun i g => if Submodule.span E {D.slotBasis i g 0} = V then (D.a i g : ℝ) else 0) =
      maskedA mask := by
    funext i g; simp [maskedA, mask]
  -- Flag contribution identity:
  have hflag_diff :
      -(∑ v ∈ D.S_flag, v.place.weight *
          (if Submodule.span E {D.flagRow v 0} = V then s * (D.w_flag v / 2)
            else -(ρ * s * (D.w_flag v / 2)))) -
        s * (D.totalFlagWeight / 2 -
          ∑ v ∈ D.S_flag.filter (fun v => Submodule.span E {D.flagRow v 0} = V),
            v.place.weight * D.w_flag v) =
      (ρ - 1) * s * ∑ v ∈ D.S_flag.filter (fun v => Submodule.span E {D.flagRow v 0} ≠ V),
        v.place.weight * (D.w_flag v / 2) := by
    have hsplit_W : D.totalFlagWeight =
        (∑ v ∈ D.S_flag.filter (fun v => Submodule.span E {D.flagRow v 0} = V),
          v.place.weight * D.w_flag v) +
        (∑ v ∈ D.S_flag.filter (fun v => Submodule.span E {D.flagRow v 0} ≠ V),
          v.place.weight * D.w_flag v) :=
      (Finset.sum_filter_add_sum_filter_not D.S_flag
        (fun v => Submodule.span E {D.flagRow v 0} = V) _).symm
    have hsplit_flag : ∑ v ∈ D.S_flag, v.place.weight *
          (if Submodule.span E {D.flagRow v 0} = V then s * (D.w_flag v / 2)
            else -(ρ * s * (D.w_flag v / 2))) =
        (∑ v ∈ D.S_flag.filter (fun v => Submodule.span E {D.flagRow v 0} = V),
          v.place.weight * (s * (D.w_flag v / 2))) +
        (∑ v ∈ D.S_flag.filter (fun v => Submodule.span E {D.flagRow v 0} ≠ V),
          v.place.weight * (-(ρ * s * (D.w_flag v / 2)))) := by
      rw [← Finset.sum_filter_add_sum_filter_not D.S_flag
        (fun v => Submodule.span E {D.flagRow v 0} = V)]
      congr 1
      · refine Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_filter.mp hv).2]
      · refine Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_filter.mp hv).2]
    set S_eq := ∑ v ∈ D.S_flag.filter (fun v => Submodule.span E {D.flagRow v 0} = V),
      v.place.weight * D.w_flag v
    set S_ne := ∑ v ∈ D.S_flag.filter (fun v => Submodule.span E {D.flagRow v 0} ≠ V),
      v.place.weight * D.w_flag v
    have h1 : ∑ v ∈ D.S_flag.filter (fun v => Submodule.span E {D.flagRow v 0} = V),
        v.place.weight * (s * (D.w_flag v / 2)) = (s / 2) * S_eq := by
      dsimp only [S_eq]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    have h2 : ∑ v ∈ D.S_flag.filter (fun v => Submodule.span E {D.flagRow v 0} ≠ V),
        v.place.weight * (-(ρ * s * (D.w_flag v / 2))) = -(ρ * s / 2) * S_ne := by
      dsimp only [S_ne]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    have h3 : ∑ v ∈ D.S_flag.filter (fun v => Submodule.span E {D.flagRow v 0} ≠ V),
        v.place.weight * (D.w_flag v / 2) = S_ne / 2 := by
      dsimp only [S_ne]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun v _ => by ring
    rw [hsplit_flag, h1, h2, h3, hsplit_W]
    ring
  have hflag_abs :
      |-(∑ v ∈ D.S_flag, v.place.weight *
          (if Submodule.span E {D.flagRow v 0} = V then s * (D.w_flag v / 2)
            else -(ρ * s * (D.w_flag v / 2)))) -
        s * (D.totalFlagWeight / 2 -
          ∑ v ∈ D.S_flag.filter (fun v => Submodule.span E {D.flagRow v 0} = V),
            v.place.weight * D.w_flag v)| ≤ (D.totalFlagWeight / 2) * (ρ - 1) * s := by
    rw [hflag_diff]
    have hnn : 0 ≤ ∑ v ∈ D.S_flag.filter (fun v => Submodule.span E {D.flagRow v 0} ≠ V),
        v.place.weight * (D.w_flag v / 2) :=
      Finset.sum_nonneg fun v _ => mul_nonneg v.place.weight_pos.le (div_nonneg (D.w_flag_nonneg v) zero_le_two)
    have hle : ∑ v ∈ D.S_flag.filter (fun v => Submodule.span E {D.flagRow v 0} ≠ V),
        v.place.weight * (D.w_flag v / 2) ≤ D.totalFlagWeight / 2 := by
      unfold totalFlagWeight
      rw [Finset.sum_div]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun v _ _ => mul_nonneg v.place.weight_pos.le (div_nonneg (D.w_flag_nonneg v) zero_le_two))).trans_eq ?_
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hρ1.le) hs0.le) hnn)]
    exact (mul_le_mul_of_nonneg_left hle (mul_nonneg (sub_nonneg.mpr hρ1.le) hs0.le)).trans_eq (by ring)
  -- Resonant pole-sum comparison:
  have hres_abs :
      |poleSum D.partition (maskedA mask) σ s ρ -
        s * (profileR D.partition (maskedA mask) / (Module.finrank ℚ E : ℝ))| ≤
      ((∑ i : ι, ∑ g : Gal(E/ℚ), (D.a i g : ℝ) / (D.partition.piece i).hi) /
        (Module.finrank ℚ E : ℝ)) * (ρ - 1) * s + γ * s := by
    have hm1 := hmask mask
    have hm2 := poleSum_limit_sub_profileR_le D.partition (maskedA mask) hρ1.le
    have htri : |poleSum D.partition (maskedA mask) σ s ρ / s -
        profileR D.partition (maskedA mask) / (Module.finrank ℚ E : ℝ)| ≤
      (ρ - 1) * (∑ i : ι, ∑ g : Gal(E/ℚ), |maskedA mask i g| / (D.partition.piece i).hi) /
        (Module.finrank ℚ E : ℝ) + γ := by
      calc
        |poleSum D.partition (maskedA mask) σ s ρ / s -
            profileR D.partition (maskedA mask) / (Module.finrank ℚ E : ℝ)|
          ≤ |poleSum D.partition (maskedA mask) σ s ρ / s -
              (∑ i : ι, ∑ g : Gal(E/ℚ),
                maskedA mask i g * (1 / (D.partition.piece i).lo - ρ / (D.partition.piece i).hi)) /
                (Module.finrank ℚ E : ℝ)| +
            |(∑ i : ι, ∑ g : Gal(E/ℚ),
                maskedA mask i g * (1 / (D.partition.piece i).lo - ρ / (D.partition.piece i).hi)) /
                (Module.finrank ℚ E : ℝ) -
              profileR D.partition (maskedA mask) / (Module.finrank ℚ E : ℝ)| := abs_sub_le ..
        _ ≤ γ + (ρ - 1) * (∑ i : ι, ∑ g : Gal(E/ℚ), |maskedA mask i g| / (D.partition.piece i).hi) /
              (Module.finrank ℚ E : ℝ) := add_le_add hm1 hm2
        _ = _ := add_comm _ _
    have habs_le : ∑ i : ι, ∑ g : Gal(E/ℚ), |maskedA mask i g| / (D.partition.piece i).hi ≤
        ∑ i : ι, ∑ g : Gal(E/ℚ), (D.a i g : ℝ) / (D.partition.piece i).hi := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun g _ => ?_
      refine div_le_div_of_nonneg_right ?_ (D.partition.piece i).hi_pos.le
      dsimp only [maskedA]
      split
      · rw [abs_of_nonneg (Nat.cast_nonneg _)]
      · rw [abs_zero]; exact Nat.cast_nonneg _
    have he_pos : (0 : ℝ) < Module.finrank ℚ E := Nat.cast_pos.mpr Module.finrank_pos
    have htri' : |poleSum D.partition (maskedA mask) σ s ρ / s -
        profileR D.partition (maskedA mask) / (Module.finrank ℚ E : ℝ)| ≤
      ((∑ i : ι, ∑ g : Gal(E/ℚ), (D.a i g : ℝ) / (D.partition.piece i).hi) /
        (Module.finrank ℚ E : ℝ)) * (ρ - 1) + γ := by
      refine htri.trans ?_
      have : (ρ - 1) * (∑ i : ι, ∑ g : Gal(E/ℚ), |maskedA mask i g| / (D.partition.piece i).hi) /
          (Module.finrank ℚ E : ℝ) ≤
          ((∑ i : ι, ∑ g : Gal(E/ℚ), (D.a i g : ℝ) / (D.partition.piece i).hi) /
          (Module.finrank ℚ E : ℝ)) * (ρ - 1) := by
        rw [mul_comm _ (ρ - 1), mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right habs_le he_pos.le)
          (sub_nonneg.mpr hρ1.le)
      linarith
    calc
      |poleSum D.partition (maskedA mask) σ s ρ -
          s * (profileR D.partition (maskedA mask) / (Module.finrank ℚ E : ℝ))|
        = |(poleSum D.partition (maskedA mask) σ s ρ / s -
            profileR D.partition (maskedA mask) / (Module.finrank ℚ E : ℝ)) * s| := by
          congr 1; field_simp
      _ = |poleSum D.partition (maskedA mask) σ s ρ / s -
            profileR D.partition (maskedA mask) / (Module.finrank ℚ E : ℝ)| * s := by
          rw [abs_mul, abs_of_pos hs0]
      _ ≤ (((∑ i : ι, ∑ g : Gal(E/ℚ), (D.a i g : ℝ) / (D.partition.piece i).hi) /
            (Module.finrank ℚ E : ℝ)) * (ρ - 1) + γ) * s :=
          mul_le_mul_of_nonneg_right htri' hs0.le
      _ = _ := by ring
  -- Combine allowance difference with `hline_h` and `hlm_lo`/`hlm_hi`.
  have hallow_abs : |-D.lineAllowanceSum σ s ρ z -
      s * (D.totalFlagWeight / 2 - D.lineMass V)| ≤ C_δ * (ρ - 1) * s + γ * s := by
    have hdecomp : -D.lineAllowanceSum σ s ρ z - s * (D.totalFlagWeight / 2 - D.lineMass V) =
        (-(∑ v ∈ D.S_flag, v.place.weight *
            (if Submodule.span E {D.flagRow v 0} = V then s * (D.w_flag v / 2)
              else -(ρ * s * (D.w_flag v / 2)))) -
          s * (D.totalFlagWeight / 2 -
            ∑ v ∈ D.S_flag.filter (fun v => Submodule.span E {D.flagRow v 0} = V),
              v.place.weight * D.w_flag v)) -
        (poleSum D.partition (maskedA mask) σ s ρ -
          s * (profileR D.partition (maskedA mask) / (Module.finrank ℚ E : ℝ))) := by
      unfold lineAllowanceSum lineMass
      dsimp only
      change -((∑ v ∈ D.S_flag, v.place.weight *
            (if Submodule.span E {D.flagRow v 0} = V then s * (D.w_flag v / 2)
              else -(ρ * s * (D.w_flag v / 2)))) +
          poleSum D.partition (fun i g => if Submodule.span E {D.slotBasis i g 0} = V then (D.a i g : ℝ) else 0) σ s ρ) -
        s * (D.totalFlagWeight / 2 - ((∑ v ∈ D.S_flag.filter (fun v => Submodule.span E {D.flagRow v 0} = V),
              v.place.weight * D.w_flag v) +
          profileR D.partition (fun i g => if Submodule.span E {D.slotBasis i g 0} = V then (D.a i g : ℝ) else 0) /
            (Module.finrank ℚ E : ℝ))) = _
      rw [hmask_eq]
      ring
    rw [hdecomp]
    refine (abs_sub _ _).trans ((add_le_add hflag_abs hres_abs).trans_eq ?_)
    dsimp only [C_δ]; ring
  have hlm_diff : |LocalBox.lineMin F z - (-D.lineAllowanceSum σ s ρ z)| ≤
      C_h * (1 + projHeight z) := by
    have hhh : 0 ≤ projHeight z := projHeight_nonneg z
    have hfl : 0 ≤ fieldLoss E := by linarith [fieldLoss_ge E]
    have hCh_ge : C_form + fieldLoss E + mean Er + 1 ≤ C_h := le_max_right _ _
    rw [abs_le]
    constructor <;> nlinarith [hlo_h, hhi_h, hlm_lo, hlm_hi]
  have hfinal := (abs_sub_le (LocalBox.lineMin F z) (-D.lineAllowanceSum σ s ρ z)
    (s * (D.totalFlagWeight / 2 - D.lineMass V))).trans (add_le_add hlm_diff hallow_abs)
  simpa only [V, ρ, F, add_assoc] using hfinal

/-- Maximum pole order `a_max` occurring in the rank-two block. -/
def maxA : ℕ :=
  Finset.univ.sup fun ig : ι × Gal(E/ℚ) => D.a ig.1 ig.2

lemma le_maxA (i : ι) (g : Gal(E/ℚ)) : D.a i g ≤ D.maxA :=
  Finset.le_sup (f := fun ig : ι × Gal(E/ℚ) => D.a ig.1 ig.2) (Finset.mem_univ (i, g))

/-- **Clearing integer for the step `s ↦ ρ * s`** (`spectral-main.tex` §8.2, persistence):
constructs an explicit positive integer `D_clear` taking `D.lattice σ s ρ` into
`D.lattice σ (ρ * s) ρ` with controlled logarithmic size. -/
lemma rankTwo_clearing_integer (σ : Gal(E/ℚ)) {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ)
    (hunim : ∀ v ∈ allResPlaces E D.partition s ρ,
      v ∉ D.S_flag ∧ ∀ i g, (D.slotLocalBox σ i g v.resPrime).Unimodular v) :
    ∃ D_clear : ℕ, 0 < D_clear ∧
      (∀ x : Fin 2 → E, D.lattice σ s ρ x → D.lattice σ (ρ * s) ρ ((D_clear : E) • x)) ∧
      Real.log (D_clear : ℝ) ≤
        ((ρ - 1) * ρ / 2) * s * (∑ v ∈ D.S_flag, D.w_flag v) +
        (∑ v ∈ D.S_flag, Real.log (v.resPrime.val : ℝ)) +
        (D.maxA : ℝ) * (∑ p ∈ leavingPrimes D.partition s ρ, Real.log (p.val : ℝ)) := by
  let kv (v : FinPlace E) : ℕ :=
    ⌈((ρ - 1) * ρ * s * (D.w_flag v / 2)) / Real.log (v.resPrime.val : ℝ)⌉₊
  let D_flag : ℕ := ∏ v ∈ D.S_flag, v.resPrime.val ^ kv v
  let D_leave : ℕ := ∏ p ∈ leavingPrimes D.partition s ρ, p.val ^ D.maxA
  let D_clear : ℕ := D_flag * D_leave
  have hDf_pos : 0 < D_flag :=
    Finset.prod_pos fun v _ => pow_pos v.resPrime.property.pos _
  have hDl_pos : 0 < D_leave :=
    Finset.prod_pos fun p _ => pow_pos p.property.pos _
  have hDc_pos : 0 < D_clear := Nat.mul_pos hDf_pos hDl_pos
  have hnat_abv_le : ∀ (v : FinPlace E) (n : ℕ), v.abv (n : E) ≤ 1 := fun v n => by
    have h := v.abv_le_one (n : 𝓞 E)
    simpa using h
  refine ⟨D_clear, hDc_pos, ?_, ?_⟩
  · -- Verify `D.lattice σ (ρ * s) ρ ((D_clear : E) • x)`.
    intro x hx v
    obtain ⟨h1, h2, h3⟩ := hx v
    refine ⟨fun hvf => ?_, fun hnf i hi => ?_, fun hnf hnr k => ?_⟩
    · -- Weighted flag place `v ∈ D.S_flag`: `v.resPrime ^ kv v ∣ D_clear`.
      obtain ⟨c, hc, rfl⟩ := h1 hvf
      refine ⟨fun j => (D_clear : E) * c j, fun j => ?_, ?_⟩
      · fin_cases j
        · -- First coordinate: `v.abv D_clear ≤ 1` and `s w_v / 2 ≤ ρ s w_v / 2`.
          change v.abv ((D_clear : E) * c 0) ≤ Real.exp (ρ * s * (D.w_flag v / 2))
          rw [map_mul]
          refine (mul_le_of_le_one_left (v.abv.nonneg _) (hnat_abv_le v D_clear)).trans ?_
          refine (hc 0).trans (Real.exp_le_exp.mpr ?_)
          change s * (D.w_flag v / 2) ≤ ρ * s * (D.w_flag v / 2)
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hs.le hρ.le)
            (div_nonneg (D.w_flag_nonneg v) zero_le_two)
        · -- Second coordinate: tightened by `(ρ - 1) * ρ * s * (w_v / 2)`.
          change v.abv ((D_clear : E) * c 1) ≤ Real.exp (-(ρ * (ρ * s) * (D.w_flag v / 2)))
          rw [map_mul]
          have hdvd : v.resPrime.val ^ kv v ∣ D_clear :=
            dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hvf) D_leave
          obtain ⟨m, hm⟩ := hdvd
          have hDc_abv : v.abv (D_clear : E) ≤
              Real.exp (-((ρ - 1) * ρ * s * (D.w_flag v / 2))) := by
            rw [hm, Nat.cast_mul, map_mul, Nat.cast_pow, map_pow, v.abv_resPrime]
            refine (mul_le_of_le_one_right (by positivity) (hnat_abv_le v m)).trans ?_
            have hkv_ge : ((ρ - 1) * ρ * s * (D.w_flag v / 2)) / Real.log (v.resPrime.val : ℝ) ≤
                (kv v : ℝ) := Nat.le_ceil _
            have hlog_pos := prime_log_pos_real v.resPrime
            have hmul_ge : (ρ - 1) * ρ * s * (D.w_flag v / 2) ≤ (kv v : ℝ) * Real.log (v.resPrime.val : ℝ) :=
              (div_le_iff₀ hlog_pos).mp hkv_ge
            rw [← Real.exp_log (prime_pos_real v.resPrime), ← Real.exp_neg, ← Real.exp_nat_mul]
            exact Real.exp_le_exp.mpr (by linarith)
          refine (mul_le_mul hDc_abv (hc 1) (v.abv.nonneg _) (Real.exp_pos _).le).trans ?_
          change Real.exp (-((ρ - 1) * ρ * s * (D.w_flag v / 2))) *
              Real.exp (-(ρ * s * (D.w_flag v / 2))) ≤ _
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by ring_nf; exact le_rfl)
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]; rfl
    · -- Resonant place at `ρ * s` (not in `S_flag`).
      by_cases hi_old : v.resPrime ∈ resPrimes (D.partition.piece i) s ρ
      · -- Unchanged piece `i`: `D_clear` is integral, so `ResContains` is preserved.
        obtain ⟨r, c, hr, ha0, hc, rfl⟩ := h2 hnf i hi_old
        refine ⟨(D_clear : E) • r, (D_clear : E) * c, fun k => ?_,
          fun h => by rw [ha0 h, mul_zero], ?_, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul, map_mul]
          exact (mul_le_of_le_one_left (v.abv.nonneg _) (hnat_abv_le v D_clear)).trans (hr k)
        · rw [map_mul]
          exact (mul_le_of_le_one_left (v.abv.nonneg _) (hnat_abv_le v D_clear)).trans hc
        · rw [smul_add, smul_smul]
      · -- Either `v` was not resonant at `s` at all, or it left some other piece `j ≠ i`.
        have hint : ∀ k, v.abv (((D_clear : E) • x) k) ≤ 1 := by
          by_cases hex_old : ∃ j : ι, v.resPrime ∈ resPrimes (D.partition.piece j) s ρ
          · obtain ⟨j, hj⟩ := hex_old
            have hj_leave : v.resPrime ∉ resPrimes (D.partition.piece j) (ρ * s) ρ := by
              intro hj2
              have hρs : 0 < ρ * s := mul_pos (zero_lt_one.trans hρ) hs
              by_cases hji : j = i
              · exact hi_old (hji ▸ hj)
              · exact Finset.disjoint_left.mp (resPrimes_disjoint D.partition hρs hρ hji) hj2 hi
            have hmem_leave : v.resPrime ∈ leavingPrimes D.partition s ρ :=
              mem_leavingPrimes_of_leave D.partition hs hρ.le hj hj_leave
            have hdvd : v.resPrime.val ^ D.maxA ∣ D_clear :=
              dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hmem_leave) D_flag
            obtain ⟨m, hm⟩ := hdvd
            have hDc_abv : v.abv (D_clear : E) ≤ ((v.resPrime.val : ℝ) ^ D.maxA)⁻¹ := by
              rw [hm, Nat.cast_mul, map_mul, Nat.cast_pow, map_pow, v.abv_resPrime, inv_pow]
              exact mul_le_of_le_one_right (by positivity) (hnat_abv_le v m)
            have hvall : v ∈ allResPlaces E D.partition s ρ :=
              (mem_allResPlaces D.partition s ρ v).mpr ⟨j, hj⟩
            have hu := (hunim v hvall).2 j ((frob v)⁻¹ * σ)
            obtain ⟨r, c, hr, _, hc, hxeq⟩ := h2 hnf j hj
            intro k
            simp only [Pi.smul_apply, smul_eq_mul, map_mul]
            have hxk : v.abv (x k) ≤ (v.resPrime.val : ℝ) ^ D.maxA := by
              rw [hxeq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
              · exact (hr k).trans (one_le_pow₀ (prime_one_lt_real v.resPrime).le)
              · rw [map_mul]
                refine (mul_le_of_le_one_right (v.abv.nonneg _) (hu.integral 0 k)).trans ?_
                exact hc.trans (pow_le_pow_right₀ (prime_one_lt_real v.resPrime).le
                  (D.le_maxA j ((frob v)⁻¹ * σ)))
            refine (mul_le_mul hDc_abv hxk (v.abv.nonneg _) (by positivity)).trans ?_
            rw [inv_mul_cancel₀ (pow_pos (prime_pos_real v.resPrime) _).ne']
          · push Not at hex_old
            intro k
            simp only [Pi.smul_apply, smul_eq_mul, map_mul]
            exact (mul_le_of_le_one_left (v.abv.nonneg _) (hnat_abv_le v D_clear)).trans
              (h3 hnf hex_old k)
        exact ⟨(D_clear : E) • x, 0, hint, fun _ => rfl, by simp, by simp⟩
    · -- Non-flag, non-resonant place at `ρ * s`: either non-resonant at `s` or left its piece.
      by_cases hex_old : ∃ j : ι, v.resPrime ∈ resPrimes (D.partition.piece j) s ρ
      · obtain ⟨j, hj⟩ := hex_old
        have hmem_leave : v.resPrime ∈ leavingPrimes D.partition s ρ :=
          mem_leavingPrimes_of_leave D.partition hs hρ.le hj (hnr j)
        have hdvd : v.resPrime.val ^ D.maxA ∣ D_clear :=
          dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hmem_leave) D_flag
        obtain ⟨m, hm⟩ := hdvd
        have hDc_abv : v.abv (D_clear : E) ≤ ((v.resPrime.val : ℝ) ^ D.maxA)⁻¹ := by
          rw [hm, Nat.cast_mul, map_mul, Nat.cast_pow, map_pow, v.abv_resPrime, inv_pow]
          exact mul_le_of_le_one_right (by positivity) (hnat_abv_le v m)
        have hvall : v ∈ allResPlaces E D.partition s ρ :=
          (mem_allResPlaces D.partition s ρ v).mpr ⟨j, hj⟩
        have hu := (hunim v hvall).2 j ((frob v)⁻¹ * σ)
        obtain ⟨r, c, hr, _, hc, hxeq⟩ := h2 hnf j hj
        simp only [Pi.smul_apply, smul_eq_mul, map_mul]
        have hxk : v.abv (x k) ≤ (v.resPrime.val : ℝ) ^ D.maxA := by
          rw [hxeq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
          · exact (hr k).trans (one_le_pow₀ (prime_one_lt_real v.resPrime).le)
          · rw [map_mul]
            refine (mul_le_of_le_one_right (v.abv.nonneg _) (hu.integral 0 k)).trans ?_
            exact hc.trans (pow_le_pow_right₀ (prime_one_lt_real v.resPrime).le
              (D.le_maxA j ((frob v)⁻¹ * σ)))
        refine (mul_le_mul hDc_abv hxk (v.abv.nonneg _) (by positivity)).trans ?_
        rw [inv_mul_cancel₀ (pow_pos (prime_pos_real v.resPrime) _).ne']
      · push Not at hex_old
        simp only [Pi.smul_apply, smul_eq_mul, map_mul]
        exact (mul_le_of_le_one_left (v.abv.nonneg _) (hnat_abv_le v D_clear)).trans
          (h3 hnf hex_old k)
  · -- Log bound on `D_clear = D_flag * D_leave`.
    have hlog_clear : Real.log (D_clear : ℝ) = Real.log (D_flag : ℝ) + Real.log (D_leave : ℝ) := by
      dsimp only [D_clear]
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hDf_pos).ne' (Nat.cast_pos.mpr hDl_pos).ne']
    have hlog_flag : Real.log (D_flag : ℝ) ≤
        ((ρ - 1) * ρ / 2) * s * (∑ v ∈ D.S_flag, D.w_flag v) +
        ∑ v ∈ D.S_flag, Real.log (v.resPrime.val : ℝ) := by
      have hprod_cast : (D_flag : ℝ) = ∏ v ∈ D.S_flag, ((v.resPrime.val : ℝ) ^ kv v) := by
        dsimp only [D_flag]; push_cast; rfl
      rw [hprod_cast, Real.log_prod (fun v _ => (pow_pos (prime_pos_real v.resPrime) _).ne')]
      simp_rw [Real.log_pow]
      have hterm : ∀ v ∈ D.S_flag, (kv v : ℝ) * Real.log (v.resPrime.val : ℝ) ≤
          ((ρ - 1) * ρ / 2) * s * D.w_flag v + Real.log (v.resPrime.val : ℝ) := by
        intro v _
        have harg_nn : 0 ≤ ((ρ - 1) * ρ * s * (D.w_flag v / 2)) / Real.log (v.resPrime.val : ℝ) :=
          div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hρ.le)
            (zero_lt_one.trans hρ).le) hs.le) (div_nonneg (D.w_flag_nonneg v) zero_le_two))
            (prime_log_pos_real v.resPrime).le
        have hlt := Nat.ceil_lt_add_one harg_nn
        have hmul := mul_le_mul_of_nonneg_right hlt.le (prime_log_pos_real v.resPrime).le
        rw [add_mul, one_mul, div_mul_cancel₀ _ (prime_log_pos_real v.resPrime).ne'] at hmul
        exact hmul.trans_eq (by ring)
      exact (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_add_distrib, ← Finset.mul_sum])
    have hlog_leave : Real.log (D_leave : ℝ) =
        (D.maxA : ℝ) * ∑ p ∈ leavingPrimes D.partition s ρ, Real.log (p.val : ℝ) := by
      have hprod_cast : (D_leave : ℝ) =
          ∏ p ∈ leavingPrimes D.partition s ρ, ((p.val : ℝ) ^ D.maxA) := by
        dsimp only [D_leave]; push_cast; rfl
      rw [hprod_cast, Real.log_prod (fun p _ => (pow_pos (prime_pos_real p) _).ne')]
      simp_rw [Real.log_pow]
      rw [← Finset.mul_sum]
    linarith

/-- **Rank-two short rows at bounded gaps (`spectral-main.tex` §8.2, core of Lemma 8.6)**:
assuming `D.HalfMassStable` (with equality allowed!) and `HasChebotarevTheta E`, for every `σ`,
every `ε > 0`, and all sufficiently small `δ > 0`, there exist `N₀` and `G > 0` such that
every interval `[n, n + G]` (`n ≥ N₀`) contains an index `m` where `D.lattice σ ((exp δ)^m) (exp δ)`
contains an `E`-basis of `E^2` with `log ‖B k‖_∞ ≤ (exp δ)^m * (-D.delta' + ε)`. -/
theorem rankTwo_short_rows_bounded_gaps (hCheb : HasChebotarevTheta E)
    (hStab : D.HalfMassStable) (σ : Gal(E/ℚ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
      ∃ (N₀ G : ℕ), 0 < G ∧ ∀ n : ℕ, N₀ ≤ n →
        ∃ m : ℕ, n ≤ m ∧ m ≤ n + G ∧
          let ρ := Real.exp δ
          let s := ρ ^ m
          ∃ B : Module.Basis (Fin 2) E (Fin 2 → E),
            (∀ k, D.lattice σ s ρ (B k)) ∧
            (∀ k, Real.log (infNorm (B k)) ≤ s * (-D.delta' + ε)) := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le1, hδ₁_len, C_h, C_δ, hCh_ge1, hCδ_nn, hline_unif⟩ :=
    D.rankTwo_line_min_uniform hCheb σ
  obtain ⟨B_unim, hB_unim1, hB_unim⟩ := D.exists_unimodular_cutoff σ
  obtain ⟨Er, -, -, hEr_budget⟩ := exists_roundBudget (K := E)
    ((D.S_flag : Set (FinPlace E)).image Place.fin) (D.S_flag.finite_toSet.image _)
  -- Uniform `O(ρ - 1)` coefficients for:
  -- (1) sum of minima (`eq:Dranktwo`),
  -- (2) clearing integer (`log D_clear`),
  -- (3) line restriction (`eq:Dline`).
  let C_a : ℝ := (∑ i : ι, ∑ g : Gal(E/ℚ), (D.a i g : ℝ) / (D.partition.piece i).hi) /
    (Module.finrank ℚ E : ℝ)
  have hCa_nn : 0 ≤ C_a := div_nonneg
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun g _ =>
      div_nonneg (Nat.cast_nonneg _) (D.partition.piece i).hi_pos.le)
    (Nat.cast_pos.mpr Module.finrank_pos).le
  let C_sum : ℝ := D.totalFlagWeight / 2 + C_a
  let C_clear : ℝ := (∑ v ∈ D.S_flag, D.w_flag v) / 2 +
    (D.maxA : ℝ) * ∑ i : ι, (1 / (D.partition.piece i).hi)
  have hCsum_nn : 0 ≤ C_sum := add_nonneg (div_nonneg D.totalFlagWeight_nonneg zero_le_two) hCa_nn
  have hCclear_nn : 0 ≤ C_clear := add_nonneg
    (div_nonneg (Finset.sum_nonneg fun v _ => D.w_flag_nonneg v) zero_le_two)
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ =>
      div_nonneg zero_le_one (D.partition.piece i).hi_pos.le))
  -- Choose `δ₀ ≤ δ₁` small enough that all `O(ρ - 1)` terms are strictly below the required fractions of `ε`.
  let K_δ : ℝ := C_sum + C_δ + D.delta' + Real.exp 1 * C_clear + 1
  have hKδ_pos : 0 < K_δ := by
    have : 0 ≤ Real.exp 1 * C_clear := mul_nonneg (Real.exp_pos _).le hCclear_nn
    linarith [D.delta'_nonneg]
  have hcont : ContinuousAt (fun t : ℝ => (Real.exp t - 1) * K_δ) 0 := by fun_prop
  have hlt0 : (Real.exp 0 - 1) * K_δ < ε / 8 := by simp; linarith
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_lt continuousAt_const hlt0)
  refine ⟨min δ₁ (δ₂ / 2), lt_min hδ₁_pos (half_pos hδ₂_pos), fun {δ} hδ_pos hδ_le => ?_⟩
  let ρ := Real.exp δ
  have hρ1 : 1 < ρ := Real.one_lt_exp_iff.mpr hδ_pos
  have hδ_le1 : δ ≤ 1 := (hδ_le.trans (min_le_left _ _)).trans hδ₁_le1
  have hρ_le_e : ρ ≤ Real.exp 1 := Real.exp_le_exp.mpr hδ_le1
  have hδ_le_δ₁ : δ ≤ δ₁ := hδ_le.trans (min_le_left _ _)
  have hρ_ratio : ∀ i : ι, ρ / (D.partition.piece i).hi ≤ 1 / (D.partition.piece i).lo :=
    fun i => exp_delta_ratio_le (hδ_le_δ₁.trans_lt (hδ₁_len i)).le
  have hK_small : (ρ - 1) * K_δ < ε / 8 := by
    have hdist : dist δ 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (hδ_le.trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂_pos)
    exact hδ₂ hdist
  have hρm1_nn : 0 ≤ ρ - 1 := sub_nonneg.mpr hρ1.le
  have hCsum_small : (ρ - 1) * C_sum < ε / 8 := by
    have : C_sum ≤ K_δ := by
      dsimp only [K_δ]
      linarith [hCδ_nn, D.delta'_nonneg, mul_nonneg (Real.exp_pos 1).le hCclear_nn]
    nlinarith
  have hCδ_small : C_δ * (ρ - 1) < ε / 8 := by
    have : C_δ ≤ K_δ := by
      dsimp only [K_δ]
      linarith [hCsum_nn, D.delta'_nonneg, mul_nonneg (Real.exp_pos 1).le hCclear_nn]
    nlinarith
  have hΔ'_small : (ρ - 1) * D.delta' < ε / 8 := by
    have : D.delta' ≤ K_δ := by
      dsimp only [K_δ]
      linarith [hCsum_nn, hCδ_nn, mul_nonneg (Real.exp_pos 1).le hCclear_nn]
    nlinarith
  have hCclear_small : (ρ - 1) * ρ * C_clear < ε / 8 := by
    have : ρ * C_clear ≤ Real.exp 1 * C_clear := mul_le_mul_of_nonneg_right hρ_le_e hCclear_nn
    have : Real.exp 1 * C_clear ≤ K_δ := by
      dsimp only [K_δ]; linarith [hCsum_nn, hCδ_nn, D.delta'_nonneg]
    nlinarith
  -- Collect all asymptotic `s → ∞` bounds at this fixed `δ`.
  let C_min2 : ℝ := 2 * (loss 2 Er + fieldLoss E + mean Er)
  let C_flag_log : ℝ := ∑ v ∈ D.S_flag, Real.log (v.resPrime.val : ℝ)
  have hpole_a := chebotarev_pole_sum hCheb D.partition (fun i g => (D.a i g : ℝ)) σ hρ1.le hρ_ratio
  have hpole_lo_lim : 2 * D.delta' - (ρ - 1) * C_a - ε / 8 <
      (∑ i : ι, ∑ g : Gal(E/ℚ),
        (D.a i g : ℝ) * (1 / (D.partition.piece i).lo - ρ / (D.partition.piece i).hi)) /
        (Module.finrank ℚ E : ℝ) := by
    have herr := poleSum_limit_sub_profileR_le D.partition (fun i g => (D.a i g : ℝ)) hρ1.le
    have habs : (∑ i : ι, ∑ g : Gal(E/ℚ), |(D.a i g : ℝ)| / (D.partition.piece i).hi) /
        (Module.finrank ℚ E : ℝ) = C_a := by
      congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hdiff := (abs_sub_le_iff.mp herr).2
    rw [mul_div_assoc, habs] at hdiff
    have h2 : profileR D.partition (fun i g => (D.a i g : ℝ)) / (Module.finrank ℚ E : ℝ) = 2 * D.delta' := by
      unfold delta'; ring
    linarith
  have hpole_hi_lim : (∑ i : ι, ∑ g : Gal(E/ℚ),
        (D.a i g : ℝ) * (1 / (D.partition.piece i).lo - ρ / (D.partition.piece i).hi)) /
        (Module.finrank ℚ E : ℝ) < 2 * D.delta' + (ρ - 1) * C_a + 1 := by
    have herr := poleSum_limit_sub_profileR_le D.partition (fun i g => (D.a i g : ℝ)) hρ1.le
    have habs : (∑ i : ι, ∑ g : Gal(E/ℚ), |(D.a i g : ℝ)| / (D.partition.piece i).hi) /
        (Module.finrank ℚ E : ℝ) = C_a := by
      congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hdiff := (abs_sub_le_iff.mp herr).1
    rw [mul_div_assoc, habs] at hdiff
    have h2 : profileR D.partition (fun i g => (D.a i g : ℝ)) / (Module.finrank ℚ E : ℝ) = 2 * D.delta' := by
      unfold delta'; ring
    linarith
  let C_slope : ℝ := D.totalFlagWeight / 2 + 2 * D.delta' + (ρ - 1) * C_a + 1
  have hCslope_pos : 0 < C_slope := by
    dsimp only [C_slope]
    linarith [div_nonneg D.totalFlagWeight_nonneg zero_le_two, D.delta'_nonneg, mul_nonneg hρm1_nn hCa_nn]
  have hleave_ev := leavingPrimes_log_sum_eventually hCheb D.partition hρ1.le
    (γ := ε / (8 * ((D.maxA : ℝ) + 1))) (by positivity)
  have hline_ev := hline_unif hδ_pos hδ_le_δ₁ (γ := ε / 8) (by positivity)
  have hev_s : ∀ᶠ s : ℝ in atTop,
      B_unim ≤ s ∧ 0 < s ∧
      C_min2 ≤ (ε / 4) * s ∧
      C_flag_log ≤ (ε / 8) * s ∧
      C_h ≤ (ε / 8) * s ∧
      (2 * D.delta' - (ρ - 1) * C_a - ε / 8) * s ≤
        poleSum D.partition (fun i g => (D.a i g : ℝ)) σ s ρ ∧
      poleSum D.partition (fun i g => (D.a i g : ℝ)) σ s ρ ≤
        (2 * D.delta' + (ρ - 1) * C_a + 1) * s ∧
      (∑ p ∈ leavingPrimes D.partition s ρ, Real.log p.val) ≤
        ((ρ ^ 2 - ρ) * (∑ i : ι, 1 / (D.partition.piece i).hi) +
          ε / (8 * ((D.maxA : ℝ) + 1))) * s ∧
      (∀ z : Fin 2 → E, z ≠ 0 →
        |LocalBox.lineMin (D.rankTwoBoxes σ s ρ) z -
          s * (D.totalFlagWeight / 2 - D.lineMass (Submodule.span E {galVec σ⁻¹ z}))| ≤
          C_h * (1 + projHeight z) + C_δ * (ρ - 1) * s + (ε / 8) * s) := by
    filter_upwards [eventually_ge_atTop B_unim, eventually_gt_atTop (0 : ℝ),
      eventually_ge_atTop (4 * max C_min2 0 / ε),
      eventually_ge_atTop (8 * max C_flag_log 0 / ε),
      eventually_ge_atTop (8 * C_h / ε),
      hpole_a.eventually (le_mem_nhds hpole_lo_lim),
      hpole_a.eventually (ge_mem_nhds hpole_hi_lim),
      hleave_ev, hline_ev]
      with s hsB hs0 hs1 hs2 hs3 hplo hphi hlv hln
    refine ⟨hsB, hs0, ?_, ?_, ?_, (le_div_iff₀ hs0).mp hplo, (div_le_iff₀ hs0).mp hphi, hlv, hln⟩
    · have : max C_min2 0 ≤ (ε / 4) * s := by rw [div_le_iff₀ hε] at hs1; linarith
      exact (le_max_left _ _).trans this
    · have : max C_flag_log 0 ≤ (ε / 8) * s := by rw [div_le_iff₀ hε] at hs2; linarith
      exact (le_max_left _ _).trans this
    · rw [div_le_iff₀ hε] at hs3; linarith
  have htend_pow : Tendsto (fun n : ℕ => ρ ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hρ1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend_pow.eventually hev_s)
  let G : ℕ := ⌈Real.log (8 * C_h * C_slope / ε) / δ⌉₊ + 1
  have hG_pos : 0 < G := Nat.succ_pos _
  refine ⟨N₀, G, hG_pos, fun n hn => ?_⟩
  -- Local shorthand for the lattice minima at index `m`.
  let F_at (m : ℕ) := D.rankTwoBoxes σ (ρ ^ m) ρ
  let l1 (m : ℕ) := LocalBox.latticeMin (F_at m) 0
  let l2 (m : ℕ) := LocalBox.latticeMin (F_at m) 1
  have hprops : ∀ m : ℕ, N₀ ≤ m →
      let s := ρ ^ m
      (∀ v ∈ allResPlaces E D.partition s ρ,
        v ∉ D.S_flag ∧ ∀ i g, (D.slotLocalBox σ i g v.resPrime).Unimodular v) ∧
      0 < s ∧
      l1 m + l2 m < s * (-2 * D.delta' + ε / 2) ∧
      (∀ z : Fin 2 → E, z ≠ 0 →
        -s * D.delta' - C_h * projHeight z - (3 * ε / 8) * s ≤
          LocalBox.lineMin (F_at m) z) ∧
      (∀ x : Fin 2 → E, x ≠ 0 → x ∈ LocalBox.boxLattice (F_at m) →
        Real.log (infNorm x) ≤ 0 → projHeight x ≤ C_slope * s) ∧
      (∃ D_clear : ℕ, 0 < D_clear ∧
        (∀ x : Fin 2 → E, x ∈ LocalBox.boxLattice (F_at m) →
          (D_clear : E) • x ∈ LocalBox.boxLattice (F_at (m + 1))) ∧
        Real.log (D_clear : ℝ) < (3 * ε / 8) * s) := by
    intro m hm
    obtain ⟨hsB, hs0, hsCmin, hsCflag, hsCh, hplo, hphi, hlv, hln⟩ := hN₀ m hm
    set s := ρ ^ m
    have hunim := hB_unim hsB hρ1.le
    have hunim_next : ∀ v ∈ allResPlaces E D.partition (ρ * s) ρ,
        v ∉ D.S_flag ∧ ∀ i g, (D.slotLocalBox σ i g v.resPrime).Unimodular v :=
      hB_unim (hsB.trans (le_mul_of_one_le_left hs0.le hρ1.le)) hρ1.le
    let hd : ∀ v, (F_at m v).UnitDet v := fun v => (D.rankTwoBoxes_unimodular σ hunim v).unitDet
    have hEr : Rounds (LocalBox.boxGauge (F_at m) hd) Er :=
      LocalBox.boxGauge_rounds (F_at m) hd D.S_flag
        (fun v hv => D.rankTwoBoxes_exact_outside_flag σ s ρ hv)
        (fun g hnn hex => hEr_budget g hnn hex)
    refine ⟨hunim, hs0, ?_, ?_, ?_, ?_⟩
    · -- `l1 m + l2 m < s * (-2 * D.delta' + ε / 2)`.
      have hsum := (D.rankTwo_sum_minima_bounds σ hs0 hρ1 hunim hEr).2
      change l1 m + l2 m ≤ -(-((ρ - 1) * s * (D.totalFlagWeight / 2)) +
        poleSum D.partition (fun i g => (D.a i g : ℝ)) σ s ρ) + C_min2 at hsum
      have h1 : (ρ - 1) * s * (D.totalFlagWeight / 2) + (ρ - 1) * C_a * s =
          (ρ - 1) * C_sum * s := by dsimp only [C_sum]; ring
      have hCsum_s : (ρ - 1) * C_sum * s < (ε / 8) * s := mul_lt_mul_of_pos_right hCsum_small hs0
      have hplo' : 2 * D.delta' * s - (ρ - 1) * C_a * s - (ε / 8) * s ≤
          poleSum D.partition (fun i g => (D.a i g : ℝ)) σ s ρ := by linarith
      have hrhs : s * (-2 * D.delta' + ε / 2) = -2 * D.delta' * s + (ε / 2) * s := by ring
      linarith [hsum, hplo', hsCmin, hCsum_s, h1, hrhs]
    · -- Uniform lower bound on `lineMin (F_at m) z` using `hStab`.
      intro z hz
      change -s * D.delta' - C_h * projHeight z - (3 * ε / 8) * s ≤
        LocalBox.lineMin (D.rankTwoBoxes σ s ρ) z
      have hlnz := (abs_sub_le_iff.mp (hln z hz)).2
      have hst : -D.delta' ≤ D.totalFlagWeight / 2 - D.lineMass (Submodule.span E {galVec σ⁻¹ z}) := by
        linarith [hStab (galVec σ⁻¹ z) (galVec_ne_zero σ⁻¹ hz)]
      have hst_mul : -s * D.delta' ≤
          s * (D.totalFlagWeight / 2 - D.lineMass (Submodule.span E {galVec σ⁻¹ z})) := by
        calc -s * D.delta' = s * (-D.delta') := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hst hs0.le
      have hCδ_mul : C_δ * (ρ - 1) * s ≤ (ε / 8) * s := (mul_lt_mul_of_pos_right hCδ_small hs0).le
      linarith [hlnz, hst_mul, hsCh, hCδ_mul]
    · -- Height bound `projHeight x ≤ C_slope * s`.
      intro x hx0 hxlat hxinf
      have hh := D.shortest_projHeight_le σ hs0 hρ1 hunim hx0 hxlat hxinf
      have hcs : C_slope * s = s * (D.totalFlagWeight / 2) +
          (2 * D.delta' + (ρ - 1) * C_a + 1) * s := by dsimp only [C_slope]; ring
      linarith [hh, hphi, hcs]
    · -- Clearing integer `D_clear` taking `boxLattice (F_at m)` into `boxLattice (F_at (m + 1))`.
      obtain ⟨D_clear, hDc_pos, hDc_map, hDc_log⟩ := D.rankTwo_clearing_integer σ hs0 hρ1 hunim
      refine ⟨D_clear, hDc_pos, fun x hx => ?_, ?_⟩
      · have hlat1 : D.lattice σ s ρ x :=
          (D.mem_boxLattice_rankTwoBoxes_iff σ hs0 hρ1 hunim x).mp hx
        have hlat2 : D.lattice σ (ρ * s) ρ ((D_clear : E) • x) := hDc_map x hlat1
        have hpow_succ : ρ ^ (m + 1) = ρ * s := by rw [pow_succ']
        change (D_clear : E) • x ∈ LocalBox.boxLattice (D.rankTwoBoxes σ (ρ ^ (m + 1)) ρ)
        rw [hpow_succ]
        exact (D.mem_boxLattice_rankTwoBoxes_iff σ (mul_pos (zero_lt_one.trans hρ1) hs0) hρ1
          hunim_next _).mpr hlat2
      · have hmaxA_div : (D.maxA : ℝ) * (ε / (8 * ((D.maxA : ℝ) + 1))) ≤ ε / 8 := by
          have hpos : (0 : ℝ) < (D.maxA : ℝ) + 1 := by positivity
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have hle1 : (D.maxA : ℝ) ≤ (D.maxA : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
          calc (D.maxA : ℝ) * ε ≤ ((D.maxA : ℝ) + 1) * ε := mul_le_mul_of_nonneg_right hle1 hε.le
            _ = ε / 8 * (8 * ((D.maxA : ℝ) + 1)) := by ring
        have hmaxA_div_s : ((D.maxA : ℝ) * (ε / (8 * ((D.maxA : ℝ) + 1)))) * s ≤ (ε / 8) * s :=
          mul_le_mul_of_nonneg_right hmaxA_div hs0.le
        have hmaxA_mul := mul_le_mul_of_nonneg_left hlv (Nat.cast_nonneg (α := ℝ) D.maxA)
        have hcomb : ((ρ - 1) * ρ / 2) * s * (∑ v ∈ D.S_flag, D.w_flag v) +
            (D.maxA : ℝ) * ((ρ ^ 2 - ρ) * ∑ i : ι, 1 / (D.partition.piece i).hi) * s =
            (ρ - 1) * ρ * C_clear * s := by
          dsimp only [C_clear]; ring
        have hmaxA_expand : (D.maxA : ℝ) * (((ρ ^ 2 - ρ) * ∑ i : ι, 1 / (D.partition.piece i).hi +
            ε / (8 * ((D.maxA : ℝ) + 1))) * s) =
            (D.maxA : ℝ) * ((ρ ^ 2 - ρ) * ∑ i : ι, 1 / (D.partition.piece i).hi) * s +
            ((D.maxA : ℝ) * (ε / (8 * ((D.maxA : ℝ) + 1)))) * s := by ring
        have hCclear_s : (ρ - 1) * ρ * C_clear * s < (ε / 8) * s :=
          mul_lt_mul_of_pos_right hCclear_small hs0
        linarith [hDc_log, hmaxA_mul, hmaxA_expand, hmaxA_div_s, hsCflag, hcomb, hCclear_s]
  -- Helper: if `x, y ∈ boxLattice (F_at m) \ {0}` both have `log ‖·‖_∞ < l2 m`, they span the same line.
  have hsame_line : ∀ (m : ℕ), N₀ ≤ m → ∀ {x y : Fin 2 → E},
      x ∈ LocalBox.boxLattice (F_at m) → x ≠ 0 → Real.log (infNorm x) < l2 m →
      y ∈ LocalBox.boxLattice (F_at m) → y ≠ 0 → Real.log (infNorm y) < l2 m →
      Submodule.span E {x} = Submodule.span E {y} := by
    intro m hm x y hxlat hx0 hxl hylat hy0 hyl
    obtain ⟨hunim, -, -, -, -, -⟩ := hprops m hm
    have hcof : ∀ᶠ v in cofinite, F_at m v = LocalBox.std :=
      (D.S_flag ∪ allResPlaces E D.partition (ρ ^ m) ρ).finite_toSet.eventually_cofinite_notMem.mono
        (fun _ hv => D.rankTwoBoxes_std_outside σ (ρ ^ m) ρ hv)
    have hdL := LocalBox.discreteCost_boxLattice (F_at m)
      (fun v => (D.rankTwoBoxes_unimodular σ hunim v).unitDet) hcof
    have hdep : ¬ LinearIndependent E ![x, y] := by
      intro hli
      have hle := hdL.minimum_le_of_li (i := 1) (t := max (Real.log (infNorm x)) (Real.log (infNorm y)))
        (by simp) hli
        (fun i => by fin_cases i <;> exact ⟨‹_›, ‹_›⟩)
        (fun i => by fin_cases i; exact le_max_left _ _; exact le_max_right _ _)
      exact (max_lt hxl hyl).not_ge hle
    rw [LinearIndependent.pair_iff' hx0] at hdep
    push Not at hdep
    obtain ⟨a, ha⟩ := hdep
    have ha0 : a ≠ 0 := by rintro rfl; exact hy0 (by simpa using ha.symm)
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      exact ⟨a⁻¹, by rw [← ha, inv_smul_smul₀ ha0]⟩
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      exact ⟨a, ha⟩
  -- Suppose for contradiction that every `m ∈ [n, n + G]` is bad (`l2 m > ρ^m * (-Δ' + ε)`).
  by_contra! hno_good
  have hbad : ∀ k : ℕ, k ≤ G → ρ ^ (n + k) * (-D.delta' + ε) < l2 (n + k) := by
    intro k hk
    by_contra hgood
    push Not at hgood
    have hmk : N₀ ≤ n + k := hn.trans (Nat.le_add_right n k)
    obtain ⟨hunim, hs0, -, -, -, -⟩ := hprops (n + k) hmk
    have hcof : ∀ᶠ v in cofinite, F_at (n + k) v = LocalBox.std :=
      (D.S_flag ∪ allResPlaces E D.partition (ρ ^ (n + k)) ρ).finite_toSet.eventually_cofinite_notMem.mono
        (fun _ hv => D.rankTwoBoxes_std_outside σ (ρ ^ (n + k)) ρ hv)
    obtain ⟨B, hBmem, hBlog⟩ := LocalBox.exists_latticeMin_basis (F_at (n + k))
      (fun v => (D.rankTwoBoxes_unimodular σ hunim v).unitDet) hcof
    have hdL := LocalBox.discreteCost_boxLattice (F_at (n + k))
      (fun v => (D.rankTwoBoxes_unimodular σ hunim v).unitDet) hcof
    have hl1_le_l2 : l1 (n + k) ≤ l2 (n + k) :=
      hdL.minimum_mono zero_le_one (by simp)
    exact hno_good (n + k) (Nat.le_add_right n k) (Nat.add_le_add_left hk n) ⟨B,
      (fun j => (D.mem_boxLattice_rankTwoBoxes_iff σ hs0 hρ1 hunim (B j)).mp (hBmem j)),
      (fun j => by
        rw [hBlog j]
        fin_cases j
        · exact hl1_le_l2.trans hgood
        · exact hgood)⟩
  -- Pick a shortest vector `x_at k` at every `n + k` (`k ≤ G`).
  have hex_short : ∀ k : ℕ, k ≤ G →
      ∃ x : Fin 2 → E, x ∈ LocalBox.boxLattice (F_at (n + k)) ∧ x ≠ 0 ∧
        Real.log (infNorm x) = l1 (n + k) := by
    intro k _
    have hmk : N₀ ≤ n + k := hn.trans (Nat.le_add_right n k)
    obtain ⟨hunim, -, -, -, -, -⟩ := hprops (n + k) hmk
    have hcof : ∀ᶠ v in cofinite, F_at (n + k) v = LocalBox.std :=
      (D.S_flag ∪ allResPlaces E D.partition (ρ ^ (n + k)) ρ).finite_toSet.eventually_cofinite_notMem.mono
        (fun _ hv => D.rankTwoBoxes_std_outside σ (ρ ^ (n + k)) ρ hv)
    obtain ⟨B, hBmem, hBlog⟩ := LocalBox.exists_latticeMin_basis (F_at (n + k))
      (fun v => (D.rankTwoBoxes_unimodular σ hunim v).unitDet) hcof
    exact ⟨B 0, hBmem 0, B.ne_zero 0, hBlog 0⟩
  choose x_at hx_lat hx_ne hx_log using hex_short
  -- Induction: all `x_at k` (`k ≤ G`) lie on the SAME line as `x_at 0`!
  have hpersist : ∀ k : ℕ, (hk : k ≤ G) →
      Submodule.span E {x_at k hk} = Submodule.span E {x_at 0 (Nat.zero_le G)} := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k ≤ G := Nat.le_of_succ_le hk
      rw [← ih hk']
      have hmk : N₀ ≤ n + k := hn.trans (Nat.le_add_right n k)
      have hmk1 : N₀ ≤ n + (k + 1) := hn.trans (Nat.le_add_right n (k + 1))
      obtain ⟨-, hs0, hsum_k, -, -, D_clear, hDc_pos, hDc_map, hDc_log⟩ := hprops (n + k) hmk
      obtain ⟨-, hs1, hsum_k1, -, -, -⟩ := hprops (n + (k + 1)) hmk1
      have hl2_k := hbad k hk'
      have hl2_k1 := hbad (k + 1) hk
      have hl1_k : l1 (n + k) < ρ ^ (n + k) * (-D.delta' - ε / 2) := by linarith
      have hl1_k1 : l1 (n + (k + 1)) < l2 (n + (k + 1)) := by
        have hlt_c : ρ ^ (n + (k + 1)) * (-2 * D.delta' + ε / 2) <
            ρ ^ (n + (k + 1)) * (2 * (-D.delta' + ε)) :=
          mul_lt_mul_of_pos_left (by linarith) hs1
        linarith [hsum_k1, hl2_k1, hlt_c]
      let y := (D_clear : E) • x_at k hk'
      have hy_lat : y ∈ LocalBox.boxLattice (F_at (n + (k + 1))) := by
        rw [← Nat.add_assoc]
        exact hDc_map (x_at k hk') (hx_lat k hk')
      have hy_ne : y ≠ 0 := smul_ne_zero (Nat.cast_ne_zero.mpr hDc_pos.ne') (hx_ne k hk')
      have hy_log : Real.log (infNorm y) < l2 (n + (k + 1)) := by
        rw [log_infNorm_smul_nat hDc_pos (hx_ne k hk'), hx_log k hk']
        have hpow : ρ ^ (n + (k + 1)) = ρ * ρ ^ (n + k) := by
          rw [← Nat.add_assoc, pow_succ']
        rw [hpow] at hl2_k1
        have hcoeff : (-D.delta' - ε / 2) + 3 * ε / 8 < ρ * (-D.delta' + ε) := by
          have hρε : ε < ρ * ε := lt_mul_of_one_lt_left hε hρ1
          have hexp_r : ρ * (-D.delta' + ε) = -D.delta' - (ρ - 1) * D.delta' + ρ * ε := by ring
          linarith [hΔ'_small, hρε, hexp_r]
        have hgap_mul := mul_lt_mul_of_pos_left hcoeff hs0
        have hgap : ρ ^ (n + k) * (-D.delta' - ε / 2) + (3 * ε / 8) * ρ ^ (n + k) <
            ρ * ρ ^ (n + k) * (-D.delta' + ε) := by linarith [hgap_mul]
        linarith
      have hspan_eq := hsame_line (n + (k + 1)) hmk1 (hx_lat (k + 1) hk) (hx_ne (k + 1) hk)
        (by rw [hx_log (k + 1) hk]; exact hl1_k1) hy_lat hy_ne hy_log
      have hspan_y : Submodule.span E {y} = Submodule.span E {x_at k hk'} := by
        dsimp only [y]
        have hD0 : (D_clear : E) ≠ 0 := Nat.cast_ne_zero.mpr hDc_pos.ne'
        apply le_antisymm
        · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
          exact ⟨(D_clear : E), rfl⟩
        · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
          exact ⟨((D_clear : E))⁻¹, inv_smul_smul₀ hD0 _⟩
      exact hspan_eq.trans hspan_y
  -- Now compare `lineMin` at the end `n + G` with the height at the start `n`!
  set x₀ := x_at 0 (Nat.zero_le G)
  have hx₀_ne : x₀ ≠ 0 := hx_ne 0 (Nat.zero_le G)
  obtain ⟨-, hs0, hsum0, -, hht0, -⟩ := hprops n hn
  have hl2_0 := hbad 0 (Nat.zero_le G)
  rw [Nat.add_zero] at hl2_0
  have hl1_0_neg : Real.log (infNorm x₀) ≤ 0 := by
    have h0 := hx_log 0 (Nat.zero_le G)
    rw [Nat.add_zero] at h0
    have hnp : ρ ^ n * (-D.delta' - ε / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs0.le (by linarith [D.delta'_nonneg, hε])
    linarith [h0, hsum0, hl2_0, hnp]
  have hproj_x₀ : projHeight x₀ ≤ C_slope * ρ ^ n :=
    hht0 x₀ hx₀_ne (by simpa [x₀] using hx_lat 0 (Nat.zero_le G)) hl1_0_neg
  have hmkG : N₀ ≤ n + G := hn.trans (Nat.le_add_right n G)
  obtain ⟨hunimG, hsG, hsumG, hlineG, -, -⟩ := hprops (n + G) hmkG
  have hl2_G := hbad G le_rfl
  have hl1_G : l1 (n + G) < ρ ^ (n + G) * (-D.delta' - ε / 2) := by linarith
  -- `lineMin (F_at (n + G)) x₀ = l1 (n + G)` because `E ∙ x_G = E ∙ x₀`.
  have hlineMin_eq : LocalBox.lineMin (F_at (n + G)) x₀ = l1 (n + G) := by
    have hsp : Submodule.span E {x_at G le_rfl} = Submodule.span E {x₀} := hpersist G le_rfl
    have hcofG : ∀ᶠ v in cofinite, F_at (n + G) v = LocalBox.std :=
      (D.S_flag ∪ allResPlaces E D.partition (ρ ^ (n + G)) ρ).finite_toSet.eventually_cofinite_notMem.mono
        (fun _ hv => D.rankTwoBoxes_std_outside σ (ρ ^ (n + G)) ρ hv)
    have h1 := LocalBox.lineMin_eq_latticeMin_zero_of_mem (F_at (n + G))
      (fun v => (D.rankTwoBoxes_unimodular σ hunimG v).unitDet) hcofG
      (hx_lat G le_rfl) (hx_ne G le_rfl) (hx_log G le_rfl)
    simpa only [LocalBox.lineMin, hsp] using h1
  have hlowG := hlineG x₀ hx₀_ne
  rw [hlineMin_eq] at hlowG
  -- Combine: `(ε / 8) * ρ ^ (n + G) < C_h * C_slope * ρ ^ n`.
  have hcontra_ineq : (ε / 8) * ρ ^ (n + G) < C_h * C_slope * ρ ^ n := by
    have hCh_p : C_h * projHeight x₀ ≤ C_h * (C_slope * ρ ^ n) :=
      mul_le_mul_of_nonneg_left hproj_x₀ (by linarith [hCh_ge1])
    linarith [hlowG, hl1_G, hCh_p]
  have hpow_split : ρ ^ (n + G) = ρ ^ G * ρ ^ n := by rw [pow_add, mul_comm]
  rw [hpow_split] at hcontra_ineq
  have hratio_lt : ρ ^ G < 8 * C_h * C_slope / ε := by
    rw [lt_div_iff₀ hε]
    have h1 : (ε / 8) * ρ ^ G < C_h * C_slope :=
      lt_of_mul_lt_mul_right (by linarith [hcontra_ineq] : (ε / 8) * ρ ^ G * ρ ^ n < C_h * C_slope * ρ ^ n) hs0.le
    linarith
  have hratio_ge : 8 * C_h * C_slope / ε ≤ ρ ^ G := by
    have hpos_rhs : 0 < 8 * C_h * C_slope / ε := by positivity
    rw [← Real.exp_log hpos_rhs]
    have hexp_G : ρ ^ G = Real.exp ((G : ℝ) * δ) := by
      dsimp only [ρ]; rw [← Real.exp_nat_mul]
    rw [hexp_G, Real.exp_le_exp]
    have hG_ge : Real.log (8 * C_h * C_slope / ε) / δ ≤ (G : ℝ) := by
      dsimp only [G]
      exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ hδ_pos).mp hG_ge
  linarith

/-- **Sharpness at and above half-mass (`spectral-main.tex` Remark 8.7 `rem:Dhalf`)**:
if a fixed line `V = E ∙ z₀` carries mass `M(V) = W / 2 + Δ' + τ` with `τ ≥ 0`, then for every
`ε > 0` and all sufficiently small `δ > 0`, on EVERY sufficiently high band `s = (exp δ)^n` we have
`|l_2(s) - (-s * (Δ' - τ))| ≤ ε * s`.
In particular, at equality `τ = 0`, two independent short rows exist on EVERY sufficiently high
band, while for `τ > 0` the target saving `Δ'` fails for all tolerances `< τ`. -/
theorem rankTwo_sharpness (hCheb : HasChebotarevTheta E) (σ : Gal(E/ℚ))
    {z₀ : Fin 2 → E} (hz₀ : z₀ ≠ 0)
    (hτ : 0 ≤ D.lineMass (Submodule.span E {z₀}) - (D.totalFlagWeight / 2 + D.delta'))
    {ε : ℝ} (hε : 0 < ε) :
    let τ := D.lineMass (Submodule.span E {z₀}) - (D.totalFlagWeight / 2 + D.delta')
    ∃ δ₀ > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        let ρ := Real.exp δ
        let s := ρ ^ n
        |LocalBox.latticeMin (D.rankTwoBoxes σ s ρ) 1 - (-s * (D.delta' - τ))| ≤ ε * s := by
  dsimp only
  set τ := D.lineMass (Submodule.span E {z₀}) - (D.totalFlagWeight / 2 + D.delta')
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le1, hδ₁_len, C_h, C_δ, hCh_ge1, hCδ_nn, hline_unif⟩ :=
    D.rankTwo_line_min_uniform hCheb σ
  obtain ⟨B_unim, _, hB_unim⟩ := D.exists_unimodular_cutoff σ
  obtain ⟨Er, -, -, hEr_budget⟩ := exists_roundBudget (K := E)
    ((D.S_flag : Set (FinPlace E)).image Place.fin) (D.S_flag.finite_toSet.image _)
  let C_a : ℝ := (∑ i : ι, ∑ g : Gal(E/ℚ), (D.a i g : ℝ) / (D.partition.piece i).hi) /
    (Module.finrank ℚ E : ℝ)
  have hCa_nn : 0 ≤ C_a := div_nonneg
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun g _ =>
      div_nonneg (Nat.cast_nonneg _) (D.partition.piece i).hi_pos.le)
    (Nat.cast_pos.mpr Module.finrank_pos).le
  let K_δ : ℝ := D.totalFlagWeight / 2 + C_a + C_δ + 1
  have hKδ_pos : 0 < K_δ := by
    dsimp only [K_δ]
    linarith [div_nonneg D.totalFlagWeight_nonneg zero_le_two, hCa_nn, hCδ_nn]
  have hcont : ContinuousAt (fun t : ℝ => (Real.exp t - 1) * K_δ) 0 := by fun_prop
  have hlt0 : (Real.exp 0 - 1) * K_δ < ε / 6 := by simp; linarith
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_lt continuousAt_const hlt0)
  refine ⟨min δ₁ (δ₂ / 2), lt_min hδ₁_pos (half_pos hδ₂_pos), fun {δ} hδ_pos hδ_le => ?_⟩
  let ρ := Real.exp δ
  have hρ1 : 1 < ρ := Real.one_lt_exp_iff.mpr hδ_pos
  have hδ_le_δ₁ : δ ≤ δ₁ := hδ_le.trans (min_le_left _ _)
  have hρ_ratio : ∀ i : ι, ρ / (D.partition.piece i).hi ≤ 1 / (D.partition.piece i).lo :=
    fun i => exp_delta_ratio_le (hδ_le_δ₁.trans_lt (hδ₁_len i)).le
  have hK_small : (ρ - 1) * K_δ < ε / 6 := by
    have hdist : dist δ 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (hδ_le.trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂_pos)
    exact hδ₂ hdist
  have hρm1_nn : 0 ≤ ρ - 1 := sub_nonneg.mpr hρ1.le
  have hCsum_small : (ρ - 1) * (D.totalFlagWeight / 2 + C_a) < ε / 6 := by
    have : D.totalFlagWeight / 2 + C_a ≤ K_δ := by dsimp only [K_δ]; linarith
    nlinarith
  have hCδ_small : C_δ * (ρ - 1) < ε / 6 := by
    have : C_δ ≤ K_δ := by dsimp only [K_δ]; linarith [div_nonneg D.totalFlagWeight_nonneg zero_le_two]
    nlinarith
  let u₀ : Fin 2 → E := galVec σ z₀
  have hu₀_ne : u₀ ≠ 0 := galVec_ne_zero σ hz₀
  let C_min2 : ℝ := max (2 * Real.log 2) (2 * (loss 2 Er + fieldLoss E + mean Er))
  let C_u₀ : ℝ := C_h * (1 + projHeight u₀)
  have hpole_a := chebotarev_pole_sum hCheb D.partition (fun i g => (D.a i g : ℝ)) σ hρ1.le hρ_ratio
  have hpole_abs_ev : ∀ᶠ s : ℝ in atTop,
      |poleSum D.partition (fun i g => (D.a i g : ℝ)) σ s ρ - 2 * D.delta' * s| ≤
        ((ρ - 1) * C_a + ε / 6) * s := by
    have hp_ev : ∀ᶠ s : ℝ in atTop,
        |poleSum D.partition (fun i g => (D.a i g : ℝ)) σ s ρ / s -
          (∑ i : ι, ∑ g : Gal(E/ℚ),
            (D.a i g : ℝ) * (1 / (D.partition.piece i).lo - ρ / (D.partition.piece i).hi)) /
            (Module.finrank ℚ E : ℝ)| ≤ ε / 6 :=
      (hpole_a.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 6 by positivity))).mono fun s hs => by
        simpa [Real.dist_eq] using (Metric.mem_ball.mp hs).le
    filter_upwards [eventually_gt_atTop (0 : ℝ), hp_ev] with s hs0 hs_lim
    have herr := poleSum_limit_sub_profileR_le D.partition (fun i g => (D.a i g : ℝ)) hρ1.le
    have habs : (∑ i : ι, ∑ g : Gal(E/ℚ), |(D.a i g : ℝ)| / (D.partition.piece i).hi) /
        (Module.finrank ℚ E : ℝ) = C_a := by
      congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
    rw [mul_div_assoc, habs] at herr
    have h2 : profileR D.partition (fun i g => (D.a i g : ℝ)) / (Module.finrank ℚ E : ℝ) = 2 * D.delta' := by
      unfold delta'; ring
    rw [h2] at herr
    have htri := (abs_sub_le (poleSum D.partition (fun i g => (D.a i g : ℝ)) σ s ρ / s) _ (2 * D.delta')).trans
      (add_le_add hs_lim herr)
    calc
      |poleSum D.partition (fun i g => (D.a i g : ℝ)) σ s ρ - 2 * D.delta' * s|
        = |(poleSum D.partition (fun i g => (D.a i g : ℝ)) σ s ρ / s - 2 * D.delta') * s| := by
          congr 1; field_simp
      _ = |poleSum D.partition (fun i g => (D.a i g : ℝ)) σ s ρ / s - 2 * D.delta'| * s := by
          rw [abs_mul, abs_of_pos hs0]
      _ ≤ (ε / 6 + (ρ - 1) * C_a) * s := mul_le_mul_of_nonneg_right htri hs0.le
      _ = ((ρ - 1) * C_a + ε / 6) * s := by ring
  have hline_ev := hline_unif hδ_pos hδ_le_δ₁ (γ := ε / 6) (by positivity)
  have hev_s : ∀ᶠ s : ℝ in atTop,
      B_unim ≤ s ∧ 0 < s ∧
      C_min2 ≤ (ε / 6) * s ∧
      C_u₀ ≤ (ε / 6) * s ∧
      |poleSum D.partition (fun i g => (D.a i g : ℝ)) σ s ρ - 2 * D.delta' * s| ≤
        ((ρ - 1) * C_a + ε / 6) * s ∧
      |LocalBox.lineMin (D.rankTwoBoxes σ s ρ) u₀ -
        s * (D.totalFlagWeight / 2 - D.lineMass (Submodule.span E {galVec σ⁻¹ u₀}))| ≤
        C_u₀ + C_δ * (ρ - 1) * s + (ε / 6) * s := by
    filter_upwards [eventually_ge_atTop B_unim, eventually_gt_atTop (0 : ℝ),
      eventually_ge_atTop (6 * max C_min2 0 / ε),
      eventually_ge_atTop (6 * max C_u₀ 0 / ε),
      hpole_abs_ev, hline_ev] with s hsB hs0 hs1 hs2 hp_abs hln
    refine ⟨hsB, hs0, ?_, ?_, hp_abs, hln u₀ hu₀_ne⟩
    · have : max C_min2 0 ≤ (ε / 6) * s := by rw [div_le_iff₀ hε] at hs1; linarith
      exact (le_max_left _ _).trans this
    · have : max C_u₀ 0 ≤ (ε / 6) * s := by rw [div_le_iff₀ hε] at hs2; linarith
      exact (le_max_left _ _).trans this
  have htend_pow : Tendsto (fun n : ℕ => ρ ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hρ1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend_pow.eventually hev_s)
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨hsB, hs0, hsCmin, hsCu, hp_abs, hln⟩ := hN₀ n hn
  set s := ρ ^ n
  have hunim := hB_unim hsB hρ1.le
  let F := D.rankTwoBoxes σ s ρ
  let hd : ∀ v, (F v).UnitDet v := fun v => (D.rankTwoBoxes_unimodular σ hunim v).unitDet
  have hcof : ∀ᶠ v in cofinite, F v = LocalBox.std :=
    (D.S_flag ∪ allResPlaces E D.partition s ρ).finite_toSet.eventually_cofinite_notMem.mono
      (fun _ hv => D.rankTwoBoxes_std_outside σ s ρ hv)
  have hEr : Rounds (LocalBox.boxGauge F hd) Er :=
    LocalBox.boxGauge_rounds F hd D.S_flag (fun v hv => D.rankTwoBoxes_exact_outside_flag σ s ρ hv)
      (fun g hnn hex => hEr_budget g hnn hex)
  let l1 := LocalBox.latticeMin F 0
  let l2 := LocalBox.latticeMin F 1
  let mU := LocalBox.lineMin F u₀
  -- Step 1: `|l1 + l2 - (-2 * s * D.delta')| ≤ (ε / 2) * s`.
  have hsum_abs : |l1 + l2 - (-2 * s * D.delta')| ≤ (ε / 2) * s := by
    have hsb := D.rankTwo_sum_minima_bounds σ hs0 hρ1 hunim hEr
    change -2 * Real.log 2 - (-((ρ - 1) * s * (D.totalFlagWeight / 2)) +
        poleSum D.partition (fun i g => (D.a i g : ℝ)) σ s ρ) ≤ l1 + l2 ∧
      l1 + l2 ≤ -(-((ρ - 1) * s * (D.totalFlagWeight / 2)) +
        poleSum D.partition (fun i g => (D.a i g : ℝ)) σ s ρ) +
        2 * (loss 2 Er + fieldLoss E + mean Er) at hsb
    have hlo_c : 2 * Real.log 2 ≤ C_min2 := le_max_left _ _
    have hhi_c : 2 * (loss 2 Er + fieldLoss E + mean Er) ≤ C_min2 := le_max_right _ _
    have hp_lr := abs_sub_le_iff.mp hp_abs
    have hCsum_s : (ρ - 1) * (D.totalFlagWeight / 2 + C_a) * s < (ε / 6) * s :=
      mul_lt_mul_of_pos_right hCsum_small hs0
    have hW_nn : 0 ≤ (ρ - 1) * s * (D.totalFlagWeight / 2) :=
      mul_nonneg (mul_nonneg hρm1_nn hs0.le) (div_nonneg D.totalFlagWeight_nonneg zero_le_two)
    have hCa_s : (ρ - 1) * C_a * s ≤ (ρ - 1) * (D.totalFlagWeight / 2 + C_a) * s := by
      have : (ρ - 1) * (D.totalFlagWeight / 2 + C_a) * s - (ρ - 1) * C_a * s =
          (ρ - 1) * s * (D.totalFlagWeight / 2) := by ring
      linarith
    have hsum_s : (ρ - 1) * s * (D.totalFlagWeight / 2) + (ρ - 1) * C_a * s =
        (ρ - 1) * (D.totalFlagWeight / 2 + C_a) * s := by ring
    have h2ds : 2 * D.delta' * s = 2 * s * D.delta' := by ring
    have hexp_hp : ((ρ - 1) * C_a + ε / 6) * s = (ρ - 1) * C_a * s + (ε / 6) * s := by ring
    rw [abs_le]
    constructor <;> linarith [hsb.1, hsb.2, hlo_c, hhi_c, hsCmin, hp_lr.1, hp_lr.2,
      hCsum_s, hW_nn, hCa_s, hsum_s, h2ds, hexp_hp]
  -- Step 2: `|mU - (-s * (D.delta' + τ))| ≤ (ε / 2) * s`.
  have hmU_abs : |mU - (-s * (D.delta' + τ))| ≤ (ε / 2) * s := by
    have hgal : galVec σ⁻¹ u₀ = z₀ := galVec_inv_galVec σ z₀
    rw [hgal] at hln
    have heq_target : s * (D.totalFlagWeight / 2 - D.lineMass (Submodule.span E {z₀})) =
        -s * (D.delta' + τ) := by dsimp only [τ]; ring
    rw [heq_target] at hln
    have hCδ_s : C_δ * (ρ - 1) * s < (ε / 6) * s := mul_lt_mul_of_pos_right hCδ_small hs0
    have hle_tot : C_u₀ + C_δ * (ρ - 1) * s + (ε / 6) * s ≤ (ε / 2) * s := by linarith
    exact hln.trans hle_tot
  -- Step 3: Split on whether a shortest vector `x` lies in `E ∙ u₀` or not!
  obtain ⟨B, hBmem, hBlog⟩ := LocalBox.exists_latticeMin_basis F hd hcof
  have hdL := LocalBox.discreteCost_boxLattice F hd hcof
  have hl1_le_l2 : l1 ≤ l2 := hdL.minimum_mono zero_le_one (by simp)
  by_cases hmem_u₀ : B 0 ∈ Submodule.span E {u₀}
  · -- Shortest row lies on `σ V`, so `l1 = mU`.
    have hl1_eq_mU : l1 = mU := by
      apply le_antisymm
      · exact LocalBox.latticeMin_zero_le_lineMin F hd hcof hu₀_ne
      · have hbdd : BddBelow ((fun x => Real.log (infNorm x)) ''
            {x ∈ LocalBox.boxLattice F | x ≠ 0 ∧ x ∈ Submodule.span E {u₀}}) :=
          ⟨l1, by rintro _ ⟨x, ⟨hxlat, hx0, _⟩, rfl⟩; exact hdL.minimum_zero_le ⟨hxlat, hx0⟩ hx0⟩
        exact (csInf_le hbdd ⟨B 0, ⟨hBmem 0, B.ne_zero 0, hmem_u₀⟩, rfl⟩).trans (hBlog 0).le
    rw [abs_le] at hsum_abs hmU_abs ⊢
    rw [hl1_eq_mU] at hsum_abs
    constructor <;> linarith [hsum_abs.1, hsum_abs.2, hmU_abs.1, hmU_abs.2]
  · -- Shortest row misses `σ V`, so `(l1 + l2)/2 ≤ l2 ≤ mU`.
    have hl2_le_mU : l2 ≤ mU := by
      refine le_csInf ((LocalBox.lineMin_set_nonempty F hd hcof hu₀_ne).image _) ?_
      rintro _ ⟨y, ⟨hylat, hy0, hyline⟩, rfl⟩
      have hli : LinearIndependent E ![B 0, y] := by
        rw [LinearIndependent.pair_iff' (B.ne_zero 0)]
        rintro a ha
        have ha0 : a ≠ 0 := by rintro rfl; exact hy0 (by simpa using ha.symm)
        have : B 0 = a⁻¹ • y := by rw [← ha, inv_smul_smul₀ ha0]
        exact hmem_u₀ (this ▸ Submodule.smul_mem _ _ hyline)
      have hl1_le_y : Real.log (infNorm (B 0)) ≤ Real.log (infNorm y) := by
        rw [hBlog 0]
        exact hdL.minimum_zero_le ⟨hylat, hy0⟩ hy0
      exact hdL.minimum_le_of_li (i := 1) (t := Real.log (infNorm y)) (by simp) hli
        (fun j => by fin_cases j; exact ⟨hBmem 0, B.ne_zero 0⟩; exact ⟨hylat, hy0⟩)
        (fun j => by fin_cases j; exact hl1_le_y; exact le_rfl)
    rw [abs_le] at hsum_abs hmU_abs ⊢
    constructor <;> nlinarith [hl1_le_l2, hl2_le_mU, hsum_abs.1, hsum_abs.2, hmU_abs.1, hmU_abs.2,
      hτ, hs0]

end RankTwoBlockData

end RankTwoBlock

/-! ## Section 5 · `Sym^N(E^2)` Symmetric Power Blocks and Unified Lemma 8.6 (`lem_Drows`) -/

section SymBlock

variable {E : Type} [Field E]

/-- Linear polynomial `u 0 + u 1 * X ∈ E[X]` associated to `u ∈ E^2`. -/
def linPoly (u : Fin 2 → E) : Polynomial E :=
  Polynomial.C (u 0) + Polynomial.C (u 1) * Polynomial.X

lemma linPoly_linear (a b : E) (α β : Fin 2 → E) :
    linPoly (a • α + b • β) = Polynomial.C a * linPoly α + Polynomial.C b * linPoly β := by
  simp only [linPoly, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
  ring

/-- Degree-`N` monomial polynomial `(u 0 + u 1 X)^{N-k} (w 0 + w 1 X)^k`. -/
def symPoly (N : ℕ) (u w : Fin 2 → E) (k : Fin (N + 1)) : Polynomial E :=
  (linPoly u) ^ (N - k.val) * (linPoly w) ^ k.val

/-- Degree-`N` symmetric-power monomial row `u^{N-k} w^k ∈ Sym^N(E^2) ≅ E^{N+1}`
in the standard monomial basis `X^{N-j} Y^j`. -/
def symMonomial (N : ℕ) (u w : Fin 2 → E) (k : Fin (N + 1)) : Fin (N + 1) → E :=
  fun j => (symPoly N u w k).coeff j.val

/-- Functorial symmetric-power matrix `Sym^N(A) ∈ Mat_{N+1}(E)` for `A ∈ Mat_2(E)`:
entry `(k, j)` is the coefficient of `α^{N-j} β^j` in
`(A 0 0 · α + A 0 1 · β)^{N-k} (A 1 0 · α + A 1 1 · β)^k`. -/
def symMatrix (N : ℕ) (A : Matrix (Fin 2) (Fin 2) E) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) E :=
  fun k j =>
    ∑ r ∈ Finset.range (N - k.val + 1), ∑ s ∈ Finset.range (k.val + 1),
      if r + s = j.val then
        (Nat.choose (N - k.val) r : E) * (Nat.choose k.val s : E) *
          A 0 0 ^ (N - k.val - r) * A 0 1 ^ r * A 1 0 ^ (k.val - s) * A 1 1 ^ s
      else 0

lemma symPoly_expand (N : ℕ) (A : Matrix (Fin 2) (Fin 2) E) (α β : Fin 2 → E) (k : Fin (N + 1)) :
    symPoly N (A 0 0 • α + A 0 1 • β) (A 1 0 • α + A 1 1 • β) k =
      ∑ j : Fin (N + 1), Polynomial.C (symMatrix N A k j) * symPoly N α β j := by
  have hk : k.val ≤ N := Nat.le_of_lt_succ k.isLt
  unfold symPoly
  rw [linPoly_linear, linPoly_linear,
    add_comm (Polynomial.C (A 0 0) * linPoly α),
    add_comm (Polynomial.C (A 1 0) * linPoly α),
    add_pow, add_pow, Finset.sum_mul_sum]
  symm
  unfold symMatrix
  simp_rw [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hr_le : r ≤ N - k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hs_le : s ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hrs_lt : r + s < N + 1 := by omega
  let j₀ : Fin (N + 1) := ⟨r + s, hrs_lt⟩
  have hsingle : ∀ j : Fin (N + 1), j ≠ j₀ →
      Polynomial.C (if r + s = j.val then
        (Nat.choose (N - k.val) r : E) * (Nat.choose k.val s : E) *
          A 0 0 ^ (N - k.val - r) * A 0 1 ^ r * A 1 0 ^ (k.val - s) * A 1 1 ^ s
        else 0) * ((linPoly α) ^ (N - j.val) * (linPoly β) ^ j.val) = 0 := by
    intro j hj
    have hne : r + s ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [hne]
  rw [Finset.sum_eq_single j₀ (fun j _ hj => hsingle j hj) (fun h => (h (Finset.mem_univ j₀)).elim)]
  have hj₀_eq : r + s = j₀.val := rfl
  rw [ite_eq_left hj₀_eq]
  dsimp only [j₀]
  have hexp_α : (N - k.val - r) + (k.val - s) = N - (r + s) := by omega
  simp only [mul_pow, map_mul, map_pow, map_natCast]
  calc
    (Nat.choose (N - k.val) r : Polynomial E) * (Nat.choose k.val s : Polynomial E) *
        Polynomial.C (A 0 0) ^ (N - k.val - r) * Polynomial.C (A 0 1) ^ r *
        Polynomial.C (A 1 0) ^ (k.val - s) * Polynomial.C (A 1 1) ^ s *
        (linPoly α ^ (N - (r + s)) * linPoly β ^ (r + s))
      = (Nat.choose (N - k.val) r : Polynomial E) * (Nat.choose k.val s : Polynomial E) *
        Polynomial.C (A 0 0) ^ (N - k.val - r) * Polynomial.C (A 0 1) ^ r *
        Polynomial.C (A 1 0) ^ (k.val - s) * Polynomial.C (A 1 1) ^ s *
        ((linPoly α ^ (N - k.val - r) * linPoly α ^ (k.val - s)) *
          (linPoly β ^ r * linPoly β ^ s)) := by
        rw [← pow_add, ← pow_add, hexp_α]
    _ = _ := by ring

lemma symMonomial_expand (N : ℕ) (A : Matrix (Fin 2) (Fin 2) E) (α β : Fin 2 → E) (k : Fin (N + 1)) :
    symMonomial N (A 0 0 • α + A 0 1 • β) (A 1 0 • α + A 1 1 • β) k =
      ∑ j : Fin (N + 1), symMatrix N A k j • symMonomial N α β j := by
  ext m
  simp only [symMonomial, symPoly_expand, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]

lemma symMonomial_std (N : ℕ) (k : Fin (N + 1)) :
    symMonomial N (Pi.single 0 (1 : E)) (Pi.single 1 (1 : E)) k = Pi.single k (1 : E) := by
  ext j
  have hl0 : linPoly (Pi.single 0 (1 : E)) = 1 := by simp [linPoly]
  have hl1 : linPoly (Pi.single 1 (1 : E)) = Polynomial.X := by simp [linPoly]
  simp only [symMonomial, symPoly, hl0, hl1, one_pow, one_mul, Polynomial.coeff_X_pow,
    Pi.single_apply, Fin.ext_iff, eq_comm]

lemma symMonomial_eq_symMatrix (N : ℕ) (A : Matrix (Fin 2) (Fin 2) E) (k j : Fin (N + 1)) :
    symMonomial N (A 0) (A 1) k j = symMatrix N A k j := by
  have h0 : A 0 = A 0 0 • Pi.single 0 (1 : E) + A 0 1 • Pi.single 1 (1 : E) := by
    ext i; fin_cases i <;> simp
  have h1 : A 1 = A 1 0 • Pi.single 0 (1 : E) + A 1 1 • Pi.single 1 (1 : E) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [h0, h1, symMonomial_expand]
  simp [symMonomial_std, Pi.single_apply]

lemma symMatrix_one (N : ℕ) : symMatrix N (1 : Matrix (Fin 2) (Fin 2) E) = 1 := by
  ext k j
  rw [← symMonomial_eq_symMatrix]
  have h0 : (1 : Matrix (Fin 2) (Fin 2) E) 0 = Pi.single 0 1 := by
    ext i; fin_cases i <;> simp [Matrix.one_apply]
  have h1 : (1 : Matrix (Fin 2) (Fin 2) E) 1 = Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [Matrix.one_apply]
  rw [h0, h1, symMonomial_std, Pi.single_apply, Matrix.one_apply]
  by_cases hkj : k = j
  · subst hkj; simp
  · have hjk : j ≠ k := Ne.symm hkj; simp [hkj, hjk]

lemma symMatrix_mul (N : ℕ) (A B : Matrix (Fin 2) (Fin 2) E) :
    symMatrix N (A * B) = symMatrix N A * symMatrix N B := by
  ext k j
  have h0 : (A * B) 0 = A 0 0 • B 0 + A 0 1 • B 1 := by
    ext i; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : (A * B) 1 = A 1 0 • B 0 + A 1 1 • B 1 := by
    ext i; simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [← symMonomial_eq_symMatrix, h0, h1, symMonomial_expand]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, symMonomial_eq_symMatrix,
    Matrix.mul_apply]

/-- If `(u, w)` is a basis of `E^2` (nonzero determinant), then `symMonomial N u w` is a
basis of `Sym^N(E^2) ≅ E^{N+1}`. -/
lemma symMonomial_linearIndependent (N : ℕ) {u w : Fin 2 → E}
    (hdet : u 0 * w 1 - u 1 * w 0 ≠ 0) :
    LinearIndependent E (symMonomial N u w) := by
  let A : Matrix (Fin 2) (Fin 2) E := Matrix.of ![u, w]
  have hAdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
    exact hdet
  have hmul : symMatrix N A * symMatrix N A⁻¹ = 1 := by
    rw [← symMatrix_mul, Matrix.mul_nonsing_inv A hAdet, symMatrix_one]
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvm : Matrix.vecMul c (symMatrix N A) = 0 := by
    ext j
    have hcj := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcj
    have hA0 : A 0 = u := rfl
    have hA1 : A 1 = w := rfl
    rw [Matrix.vecMul, dotProduct]
    simpa [← symMonomial_eq_symMatrix N A, hA0, hA1] using hcj
  have hc0 : c = 0 := by
    have h1 := congrArg (fun v => Matrix.vecMul v (symMatrix N A⁻¹)) hvm
    rw [Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one, Matrix.zero_vecMul] at h1
    exact h1
  intro k
  exact congrFun hc0 k

/-- The `E`-basis of `Fin (N + 1) → E` given by degree-`N` monomials in a basis `(u, w)` of `E^2`. -/
def symMonomialBasis (N : ℕ) {u w : Fin 2 → E} (hdet : u 0 * w 1 - u 1 * w 0 ≠ 0) :
    Module.Basis (Fin (N + 1)) E (Fin (N + 1) → E) :=
  basisOfLinearIndependentOfCardEqFinrank (symMonomial_linearIndependent N hdet) (by simp)

@[simp] lemma coe_symMonomialBasis (N : ℕ) {u w : Fin 2 → E} (hdet : u 0 * w 1 - u 1 * w 0 ≠ 0) :
    ⇑(symMonomialBasis N hdet) = symMonomial N u w :=
  coe_basisOfLinearIndependentOfCardEqFinrank ..

section SymBounds

variable [NumberField E]

lemma symMonomial_galVec (N : ℕ) (σ : Gal(E/ℚ)) (u w : Fin 2 → E) (k : Fin (N + 1)) :
    galVec σ (symMonomial N u w k) = symMonomial N (galVec σ u) (galVec σ w) k := by
  ext j
  let f : E →+* E := (σ : E →+* E)
  have hlin : ∀ v : Fin 2 → E, Polynomial.map f (linPoly v) = linPoly (galVec σ v) := by
    intro v
    simp [f, linPoly, galVec, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X]
  have hpoly : Polynomial.map f (symPoly N u w k) =
      symPoly N (galVec σ u) (galVec σ w) k := by
    simp only [symPoly, Polynomial.map_mul, Polynomial.map_pow, hlin]
  change f ((symPoly N u w k).coeff j.val) = (symPoly N (galVec σ u) (galVec σ w) k).coeff j.val
  rw [← hpoly, Polynomial.coeff_map]

/-- Unified ultrametric entry bound on `symMatrix N A`:
if column 0 of `A` has `v.abv ≤ exp c0` and column 1 has `v.abv ≤ exp c1`, then
`v.abv (symMatrix N A k j) ≤ exp ((N - j) * c0 + j * c1)`. -/
lemma symMatrix_abv_le (N : ℕ) (v : FinPlace E) (A : Matrix (Fin 2) (Fin 2) E)
    {c0 c1 : ℝ}
    (h00 : v.abv (A 0 0) ≤ Real.exp c0) (h10 : v.abv (A 1 0) ≤ Real.exp c0)
    (h01 : v.abv (A 0 1) ≤ Real.exp c1) (h11 : v.abv (A 1 1) ≤ Real.exp c1)
    (k j : Fin (N + 1)) :
    v.abv (symMatrix N A k j) ≤ Real.exp (((N - j.val : ℕ) : ℝ) * c0 + (j.val : ℝ) * c1) := by
  have hk : k.val ≤ N := Nat.le_of_lt_succ k.isLt
  have hnat_le : ∀ n : ℕ, v.abv (n : E) ≤ 1 := fun n => by
    have h := v.abv_le_one (n : 𝓞 E)
    simpa using h
  let bound := Real.exp (((N - j.val : ℕ) : ℝ) * c0 + (j.val : ℝ) * c1)
  have hbound_nn : 0 ≤ bound := (Real.exp_pos _).le
  have hsum_nonarch : ∀ {α : Type} (S : Finset α) (f : α → E),
      (∀ a ∈ S, v.abv (f a) ≤ bound) → v.abv (∑ a ∈ S, f a) ≤ bound := by
    intro α S f hf
    exact (isSeminorm_abv v.place).sum_bound_nonarch (by simp) hbound_nn hf
  unfold symMatrix
  refine hsum_nonarch _ _ fun r hr => hsum_nonarch _ _ fun s hs => ?_
  split
  · rename_i hrs
    have hr_le : r ≤ N - k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hs_le : s ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hexp0 : (N - k.val - r) + (k.val - s) = N - j.val := by omega
    rw [v.abv.map_mul, v.abv.map_mul, v.abv.map_mul, v.abv.map_mul, v.abv.map_mul,
      map_pow, map_pow, map_pow, map_pow]
    have hpow00 : v.abv (A 0 0) ^ (N - k.val - r) ≤ Real.exp (((N - k.val - r : ℕ) : ℝ) * c0) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (v.abv.nonneg _) h00 _
    have hpow01 : v.abv (A 0 1) ^ r ≤ Real.exp ((r : ℝ) * c1) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (v.abv.nonneg _) h01 _
    have hpow10 : v.abv (A 1 0) ^ (k.val - s) ≤ Real.exp (((k.val - s : ℕ) : ℝ) * c0) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (v.abv.nonneg _) h10 _
    have hpow11 : v.abv (A 1 1) ^ s ≤ Real.exp ((s : ℝ) * c1) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (v.abv.nonneg _) h11 _
    have h1 : v.abv (Nat.choose (N - k.val) r : E) * v.abv (Nat.choose k.val s : E) ≤ 1 :=
      (mul_le_of_le_one_left (v.abv.nonneg _) (hnat_le _)).trans (hnat_le _)
    have h2 : v.abv (Nat.choose (N - k.val) r : E) * v.abv (Nat.choose k.val s : E) *
        v.abv (A 0 0) ^ (N - k.val - r) ≤ Real.exp (((N - k.val - r : ℕ) : ℝ) * c0) :=
      (mul_le_of_le_one_left (pow_nonneg (v.abv.nonneg _) _) h1).trans hpow00
    have h3 := mul_le_mul h2 hpow01 (pow_nonneg (v.abv.nonneg _) _) (Real.exp_pos _).le
    have h4 := mul_le_mul h3 hpow10 (pow_nonneg (v.abv.nonneg _) _) (by positivity)
    have h5 := mul_le_mul h4 hpow11 (pow_nonneg (v.abv.nonneg _) _) (by positivity)
    refine h5.trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hexp0_r : ((N - k.val - r : ℕ) : ℝ) + ((k.val - s : ℕ) : ℝ) = ((N - j.val : ℕ) : ℝ) := by
      exact_mod_cast hexp0
    have hrs_r : (r : ℝ) + (s : ℝ) = (j.val : ℝ) := by exact_mod_cast hrs
    rw [← hexp0_r, ← hrs_r]
    ring
  · simp [hbound_nn]

omit [NumberField E] in
/-- Archimedean coefficient bound for multiplying a polynomial by `linPoly v`. -/
private lemma poly_mul_linPoly_coeff_le (w : InfinitePlace E) (p : Polynomial E) (v : Fin 2 → E)
    {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hp : ∀ m, w (p.coeff m) ≤ B) (hv : ∀ i, w (v i) ≤ R) (m : ℕ) :
    w ((p * linPoly v).coeff m) ≤ 2 * R * B := by
  have h2RB : 2 * R * B = B * R + B * R := by ring
  cases m with
  | zero =>
    have hcoeff : (p * linPoly v).coeff 0 = p.coeff 0 * v 0 := by
      unfold linPoly
      rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc,
        Polynomial.coeff_mul_X_zero, add_zero]
    rw [hcoeff, map_mul]
    have h1 : w (p.coeff 0) * w (v 0) ≤ B * R :=
      mul_le_mul (hp 0) (hv 0) (w.1.nonneg _) hB
    have hBR : 0 ≤ B * R := mul_nonneg hB hR
    linarith
  | succ m =>
    have hcoeff : (p * linPoly v).coeff (m + 1) = p.coeff (m + 1) * v 0 + p.coeff m * v 1 := by
      unfold linPoly
      rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc,
        Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
    rw [hcoeff]
    refine (w.1.add_le _ _).trans ?_
    have h1 : w (p.coeff (m + 1) * v 0) ≤ B * R := by
      rw [map_mul]; exact mul_le_mul (hp (m + 1)) (hv 0) (w.1.nonneg _) hB
    have h2 : w (p.coeff m * v 1) ≤ B * R := by
      rw [map_mul]; exact mul_le_mul (hp m) (hv 1) (w.1.nonneg _) hB
    exact (add_le_add h1 h2).trans_eq h2RB.symm

omit [NumberField E] in
private lemma poly_mul_linPoly_pow_coeff_le (w : InfinitePlace E) (p : Polynomial E)
    (v : Fin 2 → E) {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hp : ∀ m, w (p.coeff m) ≤ B) (hv : ∀ i, w (v i) ≤ R) (n : ℕ) :
    ∀ m, w ((p * (linPoly v) ^ n).coeff m) ≤ (2 * R) ^ n * B := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    intro m
    rw [pow_succ, ← mul_assoc]
    refine (poly_mul_linPoly_coeff_le w _ v (mul_nonneg (pow_nonneg (by linarith) n) hB) hR ih hv m).trans_eq ?_
    ring

/-- Archimedean sup-norm bound for degree-`N` symmetric power monomials (`spectral-main.tex` line 12340):
`‖u^{N-k} w^k‖_∞ ≤ (2 · R)^N = 2^N · R^N` whenever `‖u‖_∞ ≤ R` and `‖w‖_∞ ≤ R`. -/
lemma symMonomial_infNorm_le (N : ℕ) (u v : Fin 2 → E) {R : ℝ} (hR : 0 ≤ R)
    (hu : infNorm u ≤ R) (hv : infNorm v ≤ R) (k : Fin (N + 1)) :
    infNorm (symMonomial N u v k) ≤ (2 * R) ^ N := by
  have hk : k.val ≤ N := Nat.le_of_lt_succ k.isLt
  refine infNorm_le (pow_nonneg (by linarith) N) fun w j => ?_
  have huw : ∀ i, w (u i) ≤ R := fun i => (le_infNorm u w i).trans hu
  have hvw : ∀ i, w (v i) ≤ R := fun i => (le_infNorm v w i).trans hv
  have h1 : ∀ m, w (((1 : Polynomial E) * (linPoly u) ^ (N - k.val)).coeff m) ≤
      (2 * R) ^ (N - k.val) * 1 :=
    poly_mul_linPoly_pow_coeff_le w 1 u zero_le_one hR
      (fun m => by
        rw [Polynomial.coeff_one]
        split <;> simp)
      huw (N - k.val)
  simp only [one_mul, mul_one] at h1
  have h2 := poly_mul_linPoly_pow_coeff_le w ((linPoly u) ^ (N - k.val)) v
    (pow_nonneg (by linarith) _) hR h1 hvw k.val j.val
  have hexp : (2 * R) ^ k.val * (2 * R) ^ (N - k.val) = (2 * R) ^ N := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  exact h2.trans_eq hexp

end SymBounds

section SymBlockMain

variable [NumberField E] [IsGalois ℚ E]

/-- Data for a `Sym^N(E^2)` admissible block (`r_h = N + 1`, `spectral-main.tex` Definition 8.3):
rank-two flag/slot data plus a nonnegative integer common offset profile `b`. -/
structure SymBlockData (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (ι : Type) [Fintype ι] (N : ℕ) extends RankTwoBlockData E ι where
  b : ι → Gal(E/ℚ) → ℕ

namespace SymBlockData

variable {ι : Type} [Fintype ι] {N : ℕ} (D : SymBlockData E ι N)

/-- Target tap-depth saving `Δ_h = R(b)/e + N Δ' = R(b)/e + N R(a)/(2e)`. -/
def delta : ℝ :=
  profileR D.partition (fun i g => (D.b i g : ℝ)) / (Module.finrank ℚ E : ℝ) +
    (N : ℝ) * D.toRankTwoBlockData.delta'

/-- Verification of `spectral-main.tex` line 12319:
averaging the `N + 1` monomial orders `b + a(N - j)` over `0 ≤ j ≤ N` gives `R(b)/e + N Δ'`. -/
lemma delta_eq_avg_orders :
    D.delta =
      (∑ j : Fin (N + 1),
        profileR D.partition (fun i g => ((D.b i g + D.a i g * (N - j.val) : ℕ) : ℝ))) /
        ((Module.finrank ℚ E : ℝ) * ((N + 1 : ℕ) : ℝ)) := by
  have he : (Module.finrank ℚ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  have hsum_j : ∑ j : Fin (N + 1), ((N - j.val : ℕ) : ℝ) = (N : ℝ) * ((N + 1 : ℕ) : ℝ) / 2 := by
    have htri : ∀ k : ℕ, 2 * ∑ j ∈ Finset.range (k + 1), j = k * (k + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
    have hnat : 2 * ∑ j : Fin (N + 1), (N - j.val) = N * (N + 1) := by
      have hrev : ∑ j : Fin (N + 1), (N - j.val) = ∑ j ∈ Finset.range (N + 1), j := by
        calc
          ∑ j : Fin (N + 1), (N - j.val)
            = ∑ j : Fin (N + 1), (j.rev : ℕ) :=
              Finset.sum_congr rfl fun j _ => by simp [Fin.val_rev]
          _ = ∑ j : Fin (N + 1), j.val := Equiv.sum_comp Fin.revPerm (fun j : Fin (N + 1) => j.val)
          _ = ∑ j ∈ Finset.range (N + 1), j := Fin.sum_univ_eq_sum_range id (N + 1)
      rw [hrev]
      exact htri N
    have hcast : (2 : ℝ) * ∑ j : Fin (N + 1), ((N - j.val : ℕ) : ℝ) =
        (N : ℝ) * ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hnum : ∑ j : Fin (N + 1),
        profileR D.partition (fun i g => ((D.b i g + D.a i g * (N - j.val) : ℕ) : ℝ)) =
      ((N + 1 : ℕ) : ℝ) * profileR D.partition (fun i g => (D.b i g : ℝ)) +
        ((N : ℝ) * ((N + 1 : ℕ) : ℝ) / 2) * profileR D.partition (fun i g => (D.a i g : ℝ)) := by
    unfold profileR
    simp only [Nat.cast_add, Nat.cast_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    · rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      calc
        ∑ j : Fin (N + 1), (D.a i g : ℝ) * ((N - j.val : ℕ) : ℝ) * (D.partition.piece i).width
          = (∑ j : Fin (N + 1), ((N - j.val : ℕ) : ℝ)) * ((D.a i g : ℝ) * (D.partition.piece i).width) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by rw [hsum_j]; push_cast; rfl
  rw [hnum, delta, RankTwoBlockData.delta']
  field_simp

/-- Condition (i) of `Λ_{h, σ}(s)` at a weighted flag place `v ∈ D.S_flag` for `Sym^N(E^2)`:
in the conjugated flag basis `σ(α_v^{N-j} β_v^j)`, the `j`-th coefficient satisfies
`log |x_j|_v ≤ min (s · w_v (N/2 - j)) (ρ · s · w_v (N/2 - j))`. -/
def FlagContains (σ : Gal(E/ℚ)) (s ρ : ℝ) (v : FinPlace E) (χ : Fin (N + 1) → E) : Prop :=
  ∃ c : Fin (N + 1) → E,
    (∀ j : Fin (N + 1),
      v.abv (c j) ≤ Real.exp (min (s * (D.w_flag v * ((N : ℝ) / 2 - j.val)))
        (ρ * s * (D.w_flag v * ((N : ℝ) / 2 - j.val))))) ∧
    χ = ∑ j : Fin (N + 1),
      c j • symMonomial N (galVec σ (D.flagRow v 0)) (galVec σ (D.flagRow v 1)) j

/-- Condition (ii) of `Λ_{h, σ}(s)` at a resonant place `v | p` (piece `i`, `g = φ_v⁻¹ σ`)
for `Sym^N(E^2)`:
`χ ∈ 𝓞_v^{N+1} + ∑_{j : b + a(N-j) > 0} 𝓞_v · p^{-(b + a(N-j))} · σ(λ^{N-j} μ^j)`. -/
def SymResContains (v : FinPlace E) (lam_v mu_v : Fin 2 → E) (a b : ℕ)
    (χ : Fin (N + 1) → E) : Prop :=
  ∃ (r c : Fin (N + 1) → E),
    (∀ m, v.abv (r m) ≤ 1) ∧
    (∀ j : Fin (N + 1),
      (b + a * (N - j.val) = 0 → c j = 0) ∧
      v.abv (c j) ≤ (v.resPrime.val : ℝ) ^ (b + a * (N - j.val))) ∧
    χ = r + ∑ j : Fin (N + 1), c j • symMonomial N lam_v mu_v j

/-- Global lattice `Λ_{h, σ}(s) ⊂ E^{N+1}` for a `Sym^N(E^2)` block (`spectral-main.tex` §8.2,
rules (i)–(iii)). -/
def lattice (σ : Gal(E/ℚ)) (s ρ : ℝ) (χ : Fin (N + 1) → E) : Prop :=
  ∀ v : FinPlace E,
    (v ∈ D.S_flag → D.FlagContains σ s ρ v χ) ∧
    (v ∉ D.S_flag → ∀ i : ι, v.resPrime ∈ resPrimes (D.partition.piece i) s ρ →
      SymResContains (N := N) v
        (galVec σ (D.slotBasis i ((frob v)⁻¹ * σ) 0))
        (galVec σ (D.slotBasis i ((frob v)⁻¹ * σ) 1))
        (D.a i ((frob v)⁻¹ * σ)) (D.b i ((frob v)⁻¹ * σ)) χ) ∧
    (v ∉ D.S_flag → (∀ i : ι, v.resPrime ∉ resPrimes (D.partition.piece i) s ρ) →
      ∀ m, v.abv (χ m) ≤ 1)

/-- **Symmetric-power block short rows at bounded gaps (`spectral-main.tex` Lemma 8.6 for `Sym^N(E^2)`)**:
under `HalfMassStable` and `HasChebotarevTheta E`, for every `σ`, `η > 0`, and all sufficiently
small `δ > 0`, there exist `N₀` and `G > 0` such that every interval `[n, n + G]` (`n ≥ N₀`)
contains an index `m` where `D.lattice σ ((exp δ)^m) (exp δ)` contains an `E`-basis of `E^{N+1}`
whose rows all satisfy `log ‖χ‖_∞ ≤ (exp δ)^m * (-D.delta + η)`. -/
theorem short_rows_bounded_gaps (hCheb : HasChebotarevTheta E)
    (hStab : D.toRankTwoBlockData.HalfMassStable) (σ : Gal(E/ℚ)) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
      ∃ (N₀ G : ℕ), 0 < G ∧ ∀ n : ℕ, N₀ ≤ n →
        ∃ m : ℕ, n ≤ m ∧ m ≤ n + G ∧
          let ρ := Real.exp δ
          let s := ρ ^ m
          ∃ B : Module.Basis (Fin (N + 1)) E (Fin (N + 1) → E),
            (∀ k, D.lattice σ s ρ (B k)) ∧
            (∀ k, Real.log (infNorm (B k)) ≤ s * (-D.delta + η)) := by
  -- Auxiliary scalar block for the common offset profile `b`.
  let D_b : ScalarBlockData E ι :=
    ⟨D.partition, D.b, fun _ _ => 1, fun _ _ _ => one_ne_zero⟩
  have hDb_delta : D_b.delta =
      profileR D.partition (fun i g => (D.b i g : ℝ)) / (Module.finrank ℚ E : ℝ) := rfl
  let ε : ℝ := η / (4 * ((N : ℝ) + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨δ_b, hδb_pos, hscalar⟩ := scalar_short_rows hCheb D_b σ (η := η / 3) (by positivity)
  obtain ⟨δ_2, hδ2_pos, hrank2⟩ := D.toRankTwoBlockData.rankTwo_short_rows_bounded_gaps
    hCheb hStab σ hε
  obtain ⟨B_unim, _, hB_unim⟩ := D.toRankTwoBlockData.exists_unimodular_cutoff σ
  refine ⟨min δ_b δ_2, lt_min hδb_pos hδ2_pos, fun {δ} hδ_pos hδ_le => ?_⟩
  let ρ := Real.exp δ
  have hρ1 : 1 < ρ := Real.one_lt_exp_iff.mpr hδ_pos
  obtain ⟨N_b, hNb⟩ := hscalar hδ_pos (hδ_le.trans (min_le_left _ _))
  obtain ⟨N_2, G, hG_pos, hN2⟩ := hrank2 hδ_pos (hδ_le.trans (min_le_right _ _))
  -- Ensure `ρ^n ≥ max B_unim (3 * (N * log 2) / η + 1)` so slots are unimodular and `N log 2 ≤ (η/3) s`.
  let S_cut : ℝ := max B_unim (3 * ((N : ℝ) * Real.log 2) / η + 1)
  have htend_pow : Tendsto (fun n : ℕ => ρ ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hρ1
  obtain ⟨N_cut, hNcut⟩ := eventually_atTop.mp (htend_pow.eventually (eventually_ge_atTop S_cut))
  refine ⟨max (max N_b N_2) N_cut, G, hG_pos, fun n hn => ?_⟩
  have hn2 : N_2 ≤ n := (le_max_right N_b N_2).trans ((le_max_left _ N_cut).trans hn)
  obtain ⟨m, hnm, hmnG, U, hUlat, hUlog⟩ := hN2 n hn2
  have hmb : N_b ≤ m := ((le_max_left N_b N_2).trans ((le_max_left _ N_cut).trans hn)).trans hnm
  have hmcut : N_cut ≤ m := ((le_max_right _ N_cut).trans hn).trans hnm
  obtain ⟨cvec, hc_ne, hclat, hclog⟩ := hNb m hmb
  set s := ρ ^ m
  have hs_cut : S_cut ≤ s := hNcut m hmcut
  have hsB : B_unim ≤ s := (le_max_left _ _).trans hs_cut
  have hs0 : 0 < s := pow_pos (zero_lt_one.trans hρ1) m
  have hNlog2_le : (N : ℝ) * Real.log 2 ≤ (η / 3) * s := by
    have h1 : 3 * ((N : ℝ) * Real.log 2) / η ≤ s := by
      have := (le_max_right B_unim _).trans hs_cut; linarith
    rw [div_le_iff₀ hη] at h1
    linarith
  have hunim := hB_unim hsB hρ1.le
  -- Extract the scalar `c₀ = cvec 0 ≠ 0` and verify its local bounds.
  set c₀ : E := cvec 0
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0; exact hc_ne (funext fun j => by fin_cases j; exact h0)
  have hc₀_res : ∀ (v : FinPlace E) (i : ι), v.resPrime ∈ resPrimes (D.partition.piece i) s ρ →
      v.abv c₀ ≤ (v.resPrime.val : ℝ) ^ D.b i ((frob v)⁻¹ * σ) := by
    intro v i hi
    obtain ⟨a, b_val, ha, _, hb, hceq⟩ := (hclat v).1 i hi
    dsimp only [c₀]
    rw [hceq]
    have h1 : (σ (D_b.r_lead i ((frob v)⁻¹ * σ))) = 1 := by simp [D_b]
    rw [h1, mul_one]
    have hp_ge1 : (1 : ℝ) ≤ (v.resPrime.val : ℝ) ^ D.b i ((frob v)⁻¹ * σ) :=
      one_le_pow₀ (prime_one_lt_real v.resPrime).le
    exact (v.isNonarchimedean _ _).trans (max_le (ha.trans hp_ge1) hb)
  have hc₀_int : ∀ v : FinPlace E,
      (∀ i : ι, v.resPrime ∉ resPrimes (D.partition.piece i) s ρ) → v.abv c₀ ≤ 1 :=
    fun v hnr => (hclat v).2 hnr
  -- The rank-two basis `(U 0, U 1)` has nonzero determinant, so `c₀ • symMonomial N (U 0) (U 1)` is a basis!
  have hU_det : U 0 0 * U 1 1 - U 0 1 * U 1 0 ≠ 0 := by
    have hd := ((Pi.basisFun E (Fin 2)).isUnit_det U).ne_zero
    have heq : (Pi.basisFun E (Fin 2)).det U = U 0 0 * U 1 1 - U 0 1 * U 1 0 := by
      simp only [Pi.basisFun_repr, Module.Basis.det_apply, Matrix.det_fin_two,
        Module.Basis.toMatrix_apply]
      ring
    rwa [heq] at hd
  let B₀ := symMonomialBasis N hU_det
  have hB_li : LinearIndependent E (fun k : Fin (N + 1) => c₀ • symMonomial N (U 0) (U 1) k) := by
    have h1 := B₀.linearIndependent
    rw [coe_symMonomialBasis] at h1
    exact h1.units_smul (fun _ => Units.mk0 c₀ hc₀_ne)
  let B : Module.Basis (Fin (N + 1)) E (Fin (N + 1) → E) :=
    basisOfLinearIndependentOfCardEqFinrank hB_li (by simp)
  have hB_apply : ∀ k, B k = c₀ • symMonomial N (U 0) (U 1) k := fun k =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hB_li (by simp)) k
  refine ⟨m, hnm, hmnG, B, ?_, ?_⟩
  · -- Verify `D.lattice σ s ρ (B k)` at every finite place `v`.
    intro k v
    rw [hB_apply k]
    refine ⟨fun hvf => ?_, fun hnf i hi => ?_, fun hnf hnr j => ?_⟩
    · -- (i) Weighted flag place `v ∈ D.S_flag`.
      have hvnr : ∀ i : ι, v.resPrime ∉ resPrimes (D.partition.piece i) s ρ := by
        intro i hi
        exact (hunim v ((mem_allResPlaces D.partition s ρ v).mpr ⟨i, hi⟩)).1 hvf
      have hc₀_v : v.abv c₀ ≤ 1 := hc₀_int v hvnr
      obtain ⟨cU0, hcU0, hU0_eq⟩ := (hUlat 0 v).1 hvf
      obtain ⟨cU1, hcU1, hU1_eq⟩ := (hUlat 1 v).1 hvf
      let A : Matrix (Fin 2) (Fin 2) E := Matrix.of ![cU0, cU1]
      have hU0_sum : U 0 = A 0 0 • galVec σ (D.flagRow v 0) + A 0 1 • galVec σ (D.flagRow v 1) := by
        simpa [A, RankTwoBlockData.flagLocalBox, Fin.sum_univ_two] using hU0_eq
      have hU1_sum : U 1 = A 1 0 • galVec σ (D.flagRow v 0) + A 1 1 • galVec σ (D.flagRow v 1) := by
        simpa [A, RankTwoBlockData.flagLocalBox, Fin.sum_univ_two] using hU1_eq
      refine ⟨fun j => c₀ * symMatrix N A k j, fun j => ?_, ?_⟩
      · rw [map_mul]
        refine (mul_le_of_le_one_left (v.abv.nonneg _) hc₀_v).trans ?_
        have hbound_u : ∀ u : ℝ, s ≤ u → u ≤ ρ * s →
            v.abv (symMatrix N A k j) ≤ Real.exp (u * (D.w_flag v * ((N : ℝ) / 2 - j.val))) := by
          intro u hsu huρs
          have hw_nn : 0 ≤ D.w_flag v / 2 := div_nonneg (D.w_flag_nonneg v) zero_le_two
          have h00 : v.abv (A 0 0) ≤ Real.exp (u * (D.w_flag v / 2)) :=
            (hcU0 0).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsu hw_nn))
          have h10 : v.abv (A 1 0) ≤ Real.exp (u * (D.w_flag v / 2)) :=
            (hcU1 0).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsu hw_nn))
          have h01 : v.abv (A 0 1) ≤ Real.exp (-(u * (D.w_flag v / 2))) :=
            (hcU0 1).trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right huρs hw_nn)))
          have h11 : v.abv (A 1 1) ≤ Real.exp (-(u * (D.w_flag v / 2))) :=
            (hcU1 1).trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right huρs hw_nn)))
          have hsm := symMatrix_abv_le N v A h00 h10 h01 h11 k j
          have hj_le : j.val ≤ N := Nat.le_of_lt_succ j.isLt
          have hexp_eq : ((N - j.val : ℕ) : ℝ) * (u * (D.w_flag v / 2)) +
              (j.val : ℝ) * -(u * (D.w_flag v / 2)) = u * (D.w_flag v * ((N : ℝ) / 2 - j.val)) := by
            rw [Nat.cast_sub hj_le]; ring
          rwa [hexp_eq] at hsm
        rcases le_total (s * (D.w_flag v * ((N : ℝ) / 2 - j.val)))
            (ρ * s * (D.w_flag v * ((N : ℝ) / 2 - j.val))) with hmin | hmin
        · rw [min_eq_left hmin]
          exact hbound_u s le_rfl (le_mul_of_one_le_left hs0.le hρ1.le)
        · rw [min_eq_right hmin]
          exact hbound_u (ρ * s) (le_mul_of_one_le_left hs0.le hρ1.le) le_rfl
      · rw [hU0_sum, hU1_sum, symMonomial_expand, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]
    · -- (ii) Resonant place `v | p` (not in `S_flag`).
      let g := (frob v)⁻¹ * σ
      have hvall : v ∈ allResPlaces E D.partition s ρ :=
        (mem_allResPlaces D.partition s ρ v).mpr ⟨i, hi⟩
      have hu := (hunim v hvall).2 i g
      have hU0_box : (D.toRankTwoBlockData.slotLocalBox σ i g v.resPrime).Contains v (U 0) :=
        (D.toRankTwoBlockData.slotLocalBox_contains_iff_resContains σ i g v hu (U 0)).mpr
          ((hUlat 0 v).2.1 hnf i hi)
      have hU1_box : (D.toRankTwoBlockData.slotLocalBox σ i g v.resPrime).Contains v (U 1) :=
        (D.toRankTwoBlockData.slotLocalBox_contains_iff_resContains σ i g v hu (U 1)).mpr
          ((hUlat 1 v).2.1 hnf i hi)
      obtain ⟨cU0, hcU0, hU0_eq⟩ := hU0_box
      obtain ⟨cU1, hcU1, hU1_eq⟩ := hU1_box
      let A : Matrix (Fin 2) (Fin 2) E := Matrix.of ![cU0, cU1]
      have hU0_sum : U 0 = A 0 0 • galVec σ (D.slotBasis i g 0) +
          A 0 1 • galVec σ (D.slotBasis i g 1) := by
        simpa [A, RankTwoBlockData.slotLocalBox, Fin.sum_univ_two] using hU0_eq
      have hU1_sum : U 1 = A 1 0 • galVec σ (D.slotBasis i g 0) +
          A 1 1 • galVec σ (D.slotBasis i g 1) := by
        simpa [A, RankTwoBlockData.slotLocalBox, Fin.sum_univ_two] using hU1_eq
      have hcoeff_bd : ∀ j : Fin (N + 1),
          v.abv (c₀ * symMatrix N A k j) ≤ (v.resPrime.val : ℝ) ^ (D.b i g + D.a i g * (N - j.val)) := by
        intro j
        rw [map_mul]
        have hsm := symMatrix_abv_le N v A
          (c0 := (D.a i g : ℝ) * Real.log (v.resPrime.val : ℝ)) (c1 := 0)
          (hcU0 0) (hcU1 0) (hcU0 1) (hcU1 1) k j
        have hexp_a : Real.exp (((N - j.val : ℕ) : ℝ) * ((D.a i g : ℝ) * Real.log (v.resPrime.val : ℝ)) +
            (j.val : ℝ) * 0) = (v.resPrime.val : ℝ) ^ (D.a i g * (N - j.val)) := by
          rw [mul_zero, add_zero, ← mul_assoc, mul_comm ((N - j.val : ℕ) : ℝ),
            ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (prime_pos_real v.resPrime)]
        rw [hexp_a] at hsm
        rw [pow_add]
        exact mul_le_mul (hc₀_res v i hi) hsm (v.abv.nonneg _) (by positivity)
      -- Split zero-order terms into the integral remainder `r`, keeping positive-order terms in `c`.
      let d_coeff (j : Fin (N + 1)) : E := c₀ * symMatrix N A k j
      let r_vec : Fin (N + 1) → E :=
        ∑ j : Fin (N + 1),
          if D.b i g + D.a i g * (N - j.val) = 0 then
            d_coeff j • symMonomial N (galVec σ (D.slotBasis i g 0)) (galVec σ (D.slotBasis i g 1)) j
          else 0
      let c_vec (j : Fin (N + 1)) : E :=
        if D.b i g + D.a i g * (N - j.val) = 0 then 0 else d_coeff j
      -- Note `symMonomial N (galVec σ λ) (galVec σ μ) j` is integral at `v` because `(λ, μ)` is unimodular!
      have hsym_int : ∀ j m : Fin (N + 1),
          v.abv (symMonomial N (galVec σ (D.slotBasis i g 0)) (galVec σ (D.slotBasis i g 1)) j m) ≤ 1 := by
        intro j m
        let M : Matrix (Fin 2) (Fin 2) E :=
          Matrix.of ![galVec σ (D.slotBasis i g 0), galVec σ (D.slotBasis i g 1)]
        have heq : symMonomial N (galVec σ (D.slotBasis i g 0)) (galVec σ (D.slotBasis i g 1)) j m =
            symMatrix N M j m := symMonomial_eq_symMatrix N M j m
        rw [heq]
        have hM : ∀ a b : Fin 2, v.abv (M a b) ≤ Real.exp 0 := fun a b => by
          rw [Real.exp_zero]
          fin_cases a
          · exact hu.integral 0 b
          · exact hu.integral 1 b
        simpa using symMatrix_abv_le N v M (hM 0 0) (hM 1 0) (hM 0 1) (hM 1 1) j m
      refine ⟨r_vec, c_vec, fun m => ?_, fun j => ?_, ?_⟩
      · -- `v.abv (r_vec m) ≤ 1`.
        dsimp only [r_vec]
        rw [Finset.sum_apply]
        refine (isSeminorm_abv v.place).sum_bound_nonarch (by simp) zero_le_one fun j _ => ?_
        split
        · rename_i hq0
          simp only [Pi.smul_apply, smul_eq_mul, map_mul]
          have hd_le1 : v.abv (d_coeff j) ≤ 1 := by
            dsimp only [d_coeff]
            simpa [hq0] using hcoeff_bd j
          exact (mul_le_of_le_one_left (v.abv.nonneg _) hd_le1).trans (hsym_int j m)
        · simp
      · -- `c_vec j` vanishes when order is 0 and satisfies the pole bound.
        dsimp only [c_vec]
        split
        · rename_i hq0
          exact ⟨fun _ => rfl, by simp⟩
        · rename_i hqne
          exact ⟨fun h => (hqne h).elim, hcoeff_bd j⟩
      · -- Sum identity.
        rw [hU0_sum, hU1_sum, symMonomial_expand, Finset.smul_sum]
        dsimp only [r_vec, c_vec]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]
        split <;> simp [d_coeff, g]
    · -- (iii) Standard place (neither flag nor resonant): integrality preserved.
      have hc₀_v : v.abv c₀ ≤ 1 := hc₀_int v hnr
      have hU0_v : ∀ l, v.abv (U 0 l) ≤ 1 := (hUlat 0 v).2.2 hnf hnr
      have hU1_v : ∀ l, v.abv (U 1 l) ≤ 1 := (hUlat 1 v).2.2 hnf hnr
      let M : Matrix (Fin 2) (Fin 2) E := Matrix.of ![U 0, U 1]
      have heq : symMonomial N (U 0) (U 1) k j = symMatrix N M k j :=
        symMonomial_eq_symMatrix N M k j
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, heq]
      have hM : ∀ a b : Fin 2, v.abv (M a b) ≤ Real.exp 0 := fun a b => by
        rw [Real.exp_zero]
        fin_cases a
        · exact hU0_v b
        · exact hU1_v b
      have hsm : v.abv (symMatrix N M k j) ≤ 1 := by
        simpa using symMatrix_abv_le N v M (hM 0 0) (hM 1 0) (hM 0 1) (hM 1 1) k j
      exact (mul_le_of_le_one_left (v.abv.nonneg _) hc₀_v).trans hsm
  · -- Archimedean norm bound: `log ‖B k‖_∞ ≤ s * (-D.delta + η)`.
    intro k
    rw [hB_apply k]
    have hR_pos : 0 < Real.exp (s * (-D.toRankTwoBlockData.delta' + ε)) := Real.exp_pos _
    have hU0_inf : infNorm (U 0) ≤ Real.exp (s * (-D.toRankTwoBlockData.delta' + ε)) :=
      (Real.log_le_iff_le_exp (infNorm_pos (U.ne_zero 0))).mp (hUlog 0)
    have hU1_inf : infNorm (U 1) ≤ Real.exp (s * (-D.toRankTwoBlockData.delta' + ε)) :=
      (Real.log_le_iff_le_exp (infNorm_pos (U.ne_zero 1))).mp (hUlog 1)
    have hsym_inf : infNorm (symMonomial N (U 0) (U 1) k) ≤
        (2 * Real.exp (s * (-D.toRankTwoBlockData.delta' + ε))) ^ N :=
      symMonomial_infNorm_le N (U 0) (U 1) hR_pos.le hU0_inf hU1_inf k
    have hc_inf : infNorm cvec ≤ Real.exp (s * (-D_b.delta + η / 3)) :=
      (Real.log_le_iff_le_exp (infNorm_pos hc_ne)).mp hclog
    have hBk_inf : infNorm (c₀ • symMonomial N (U 0) (U 1) k) ≤
        Real.exp (s * (-D_b.delta + η / 3)) *
          (2 * Real.exp (s * (-D.toRankTwoBlockData.delta' + ε))) ^ N := by
      refine infNorm_le (mul_nonneg (Real.exp_pos _).le (pow_nonneg (by positivity) N)) fun w j => ?_
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      have hwc₀ : w c₀ ≤ Real.exp (s * (-D_b.delta + η / 3)) :=
        (le_infNorm cvec w 0).trans hc_inf
      have hwsym : w (symMonomial N (U 0) (U 1) k j) ≤
          (2 * Real.exp (s * (-D.toRankTwoBlockData.delta' + ε))) ^ N :=
        (le_infNorm (symMonomial N (U 0) (U 1) k) w j).trans hsym_inf
      exact mul_le_mul hwc₀ hwsym (w.1.nonneg _) (Real.exp_pos _).le
    have hBk_ne : c₀ • symMonomial N (U 0) (U 1) k ≠ 0 := by
      rw [← hB_apply k]; exact B.ne_zero k
    have hlog_le : Real.log (infNorm (c₀ • symMonomial N (U 0) (U 1) k)) ≤
        s * (-D_b.delta + η / 3) + (N : ℝ) * Real.log 2 +
          (N : ℝ) * (s * (-D.toRankTwoBlockData.delta' + ε)) := by
      have h1 := Real.log_le_log (infNorm_pos hBk_ne) hBk_inf
      rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos (by positivity) N).ne',
        Real.log_exp, Real.log_pow, Real.log_mul two_ne_zero (Real.exp_pos _).ne',
        Real.log_exp] at h1
      linarith
    have hNε : (N : ℝ) * ε ≤ η / 3 := by
      dsimp only [ε]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have hNle : (N : ℝ) ≤ (N : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      have h1 : (N : ℝ) * η ≤ ((N : ℝ) + 1) * η := mul_le_mul_of_nonneg_right hNle hη.le
      have h2 : 0 ≤ ((N : ℝ) + 1) * η := by positivity
      have h3 : η / 3 * (4 * ((N : ℝ) + 1)) = (4 / 3) * (((N : ℝ) + 1) * η) := by ring
      linarith
    have hNε_s : (N : ℝ) * ε * s ≤ (η / 3) * s := mul_le_mul_of_nonneg_right hNε hs0.le
    have hexp_all : s * (-D_b.delta + η / 3) + (N : ℝ) * (s * (-D.toRankTwoBlockData.delta' + ε)) =
        s * (-D.delta) + (η / 3) * s + (N : ℝ) * ε * s := by
      unfold delta; rw [hDb_delta]; ring
    linarith [hlog_le, hNlog2_le, hNε_s, hexp_all]

end SymBlockData

/-! ### Unified Admissible Block API and Main Theorem (`spectral-main.tex` Lemma 8.6 / `lem:Drows`) -/

/-- An admissible block in the sense of `spectral-main.tex` Definition 8.3 (`def:Dblocks`):
either a scalar block (`r_h = 1`) or a symmetric-power block `Sym^N(E^2)` (`r_h = N + 1`). -/
inductive AdmissibleBlock (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (ι : Type) [Fintype ι] where
  | scalar (D : ScalarBlockData E ι)
  | sym (N : ℕ) (D : SymBlockData E ι N)

namespace AdmissibleBlock

variable {ι : Type} [Fintype ι]

/-- Block rank `r_h` (`1` for scalar, `N + 1` for `Sym^N(E^2)`). -/
def rank : AdmissibleBlock E ι → ℕ
  | .scalar _ => 1
  | .sym N _ => N + 1

/-- Target tap-depth saving `Δ_h`. -/
def delta : AdmissibleBlock E ι → ℝ
  | .scalar D => D.delta
  | .sym _ D => D.delta

/-- Half-mass stability criterion (vacuously satisfied on scalar blocks; `HalfMassStable` on
`Sym^N(E^2)` blocks). -/
def IsStable : AdmissibleBlock E ι → Prop
  | .scalar _ => True
  | .sym _ D => D.toRankTwoBlockData.HalfMassStable

/-- Global `𝓞 E`-lattice `Λ_{h, σ}(s) ⊂ E^{r_h}` for band `[s, ρ * s]`. -/
def lattice : (B : AdmissibleBlock E ι) → Gal(E/ℚ) → ℝ → ℝ → (Fin B.rank → E) → Prop
  | .scalar D => D.lattice
  | .sym _ D => D.lattice

/-- **Lemma 8.6 (`spectral-main.tex` `lem:Drows` / short auxiliary rows at bounded gaps)**:
for any stable admissible block `B` (scalar or `Sym^N(E^2)`), any `σ ∈ Gal(E/ℚ)`, any `η > 0`,
and all sufficiently small `δ > 0`, there is an unbounded set of positive integers `m` with
bounded gaps such that `B.lattice σ ((exp δ)^m) (exp δ)` contains an `E`-basis of `E^{B.rank}`
whose rows all satisfy `log ‖χ‖_∞ ≤ (exp δ)^m * (-B.delta + η)` (equivalently,
`‖emb (χ j)‖ ≤ exp ((exp δ)^m * (-B.delta + η))` at every embedding `emb : E →+* ℂ` and
coordinate `j`). -/
theorem lem_Drows (hCheb : HasChebotarevTheta E) (B : AdmissibleBlock E ι)
    (hStab : B.IsStable) (σ : Gal(E/ℚ)) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
      ∃ (N₀ G : ℕ), 0 < G ∧ ∀ n : ℕ, N₀ ≤ n →
        ∃ m : ℕ, n ≤ m ∧ m ≤ n + G ∧
          let ρ := Real.exp δ
          let s := ρ ^ m
          ∃ basis : Module.Basis (Fin B.rank) E (Fin B.rank → E),
            (∀ k, B.lattice σ s ρ (basis k)) ∧
            (∀ k, Real.log (infNorm (basis k)) ≤ s * (-B.delta + η)) ∧
            (∀ k (emb : E →+* ℂ) j, ‖emb (basis k j)‖ ≤ Real.exp (s * (-B.delta + η))) := by
  cases B with
  | scalar D =>
    dsimp only [rank, delta, lattice]
    obtain ⟨δ₀, hδ₀_pos, hsc⟩ := scalar_short_rows hCheb D σ hη
    refine ⟨δ₀, hδ₀_pos, fun {δ} hδ_pos hδ_le => ?_⟩
    obtain ⟨N₀, hN₀⟩ := hsc hδ_pos hδ_le
    refine ⟨N₀, 1, zero_lt_one, fun n hn => ?_⟩
    obtain ⟨x, hx0, hxlat, hxlog⟩ := hN₀ n hn
    have hli : LinearIndependent E (fun _ : Fin 1 => x) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      fin_cases i
      simp only [Fin.sum_univ_one] at hc
      exact (smul_eq_zero.mp hc).resolve_right hx0
    let basis : Module.Basis (Fin 1) E (Fin 1 → E) :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hbasis_eq : ∀ k : Fin 1, basis k = x := fun k =>
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp)) k
    have hlat : ∀ k : Fin 1, D.lattice σ (Real.exp δ ^ n) (Real.exp δ) (basis k) := fun k => by
      rw [hbasis_eq k]; exact hxlat
    have hlog : ∀ k : Fin 1, Real.log (infNorm (basis k)) ≤ Real.exp δ ^ n * (-D.delta + η) :=
      fun k => by rw [hbasis_eq k]; exact hxlog
    have hemb : ∀ (k : Fin 1) (emb : E →+* ℂ) (j : Fin 1),
        ‖emb (basis k j)‖ ≤ Real.exp (Real.exp δ ^ n * (-D.delta + η)) := fun k emb j => by
      rw [hbasis_eq k]
      exact (embedding_norm_le_infNorm x emb j).trans
        ((Real.log_le_iff_le_exp (infNorm_pos hx0)).mp hxlog)
    exact ⟨n, le_rfl, Nat.le_succ n, basis, hlat, hlog, hemb⟩
  | sym N D =>
    dsimp only [rank, delta, lattice]
    obtain ⟨δ₀, hδ₀_pos, hsym⟩ := D.short_rows_bounded_gaps hCheb hStab σ hη
    refine ⟨δ₀, hδ₀_pos, fun {δ} hδ_pos hδ_le => ?_⟩
    obtain ⟨N₀, G, hG_pos, hN₀⟩ := hsym hδ_pos hδ_le
    refine ⟨N₀, G, hG_pos, fun n hn => ?_⟩
    obtain ⟨m, hnm, hmnG, basis, hlat, hlog⟩ := hN₀ n hn
    refine ⟨m, hnm, hmnG, basis, hlat, hlog, fun k emb j => ?_⟩
    exact (embedding_norm_le_infNorm (basis k) emb j).trans
      ((Real.log_le_iff_le_exp (infNorm_pos (basis.ne_zero k))).mp (hlog k))

end AdmissibleBlock

end SymBlockMain

end SymBlock

end TwoBand.Volume


