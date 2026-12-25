import TwoBand.Core.MetricAndFlags
import TwoBand.Calibration.CalibratedPacket
import TwoBand.Height.PresentationBounds
import TwoBand.Volume.Chebotarev
import OAI.NumberTheory.Beal.Frobenius
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.Cyclotomic.Discriminant
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.Nakayama

/-!
# Core · Rational-Galois Base Fields, Cyclotomic Joins, and `BaseFieldData`

Generic extraction of the algebraic number field and cyclotomic-join layer:
1. `RationalBaseField`: packages a finite Galois subfield `K₀ ⊆ ℂ` with rational Galois group
   `IsRationalGroup Gal(K₀/ℚ)` and nontrivial complex conjugation `conjAut`.
2. Generic cyclotomic join `EM B M = K₀(ζ_M) ⊆ ℂ`, splitting field `isSplittingField_EM`,
   total complexity `instIsTotallyComplexEM`, discriminant/degree formulas `natAbs_discr_EM`,
   `finrank_EM`, `logRootDiscr_EM`, Galois product isomorphism `galEMEquiv`, Chebotarev
   `chebotarev_EM`, and calibrated packet comparison `packetComparison_EM`.
3. Generic local decomposition/inertia subgroups, ramification contact weight `placeContactWeight`,
   Neukirch local different identity `sum_placeContactWeight_eq_multiplicity_mul_log_step`,
   `sum_pPlaces_placeContactWeight_eq_differentVal`, `baseFieldData B`, and exact logarithmic
   root discriminant identity `D_E_adjoinCyclotomic_eq_logRootDiscr B`.
4. Embedding-average invariance `archAvg_embK₀ToEM` and fiber weight sums
   `sum_weight_V_fiber_prime`, `sum_weight_V_fiber_comap`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Core

open scoped BigOperators Classical Polynomial Real Pointwise
open NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal
open TwoBand.Height TwoBand.Volume
open TwoBand.Calibration.Period.Schedule TwoBand.Calibration.Period.Schedule.CorrectedRoute

/-! ## Section 1 · `RationalBaseField` and Generic Cyclotomic Join `EM B M` -/

/-- A finite Galois number field `K₀ ⊆ ℂ` whose Galois group over `ℚ` is rational and on which
complex conjugation restricts to a nontrivial involution. -/
structure RationalBaseField where
  K₀Subfield : IntermediateField ℚ ℂ
  [finDim : FiniteDimensional ℚ ↥K₀Subfield]
  [isGalois : IsGalois ℚ ↥K₀Subfield]
  hRat : IsRationalGroup (↥K₀Subfield ≃ₐ[ℚ] ↥K₀Subfield)
  conjAut : ↥K₀Subfield ≃ₐ[ℚ] ↥K₀Subfield
  conjAut_invol : conjAut * conjAut = 1
  conjAut_ne_one : conjAut ≠ 1
  coe_conjAut : ∀ x : ↥K₀Subfield, ((conjAut x : ↥K₀Subfield) : ℂ) = starRingEnd ℂ (x : ℂ)

attribute [instance] RationalBaseField.finDim RationalBaseField.isGalois

/-- The underlying type `K₀` of a `RationalBaseField`. -/
abbrev RationalBaseField.K₀ (B : RationalBaseField) : Type := ↥B.K₀Subfield

instance instNumberFieldK₀ (B : RationalBaseField) : NumberField B.K₀ where
  to_charZero := inferInstance
  to_finiteDimensional := B.finDim

/-- Canonical bijection `Gal(K/ℚ) ≃ (K →+* ℂ)` for any Galois subfield `K ⊆ ℂ`. -/
def galEquivComplexEmbeddings {K : IntermediateField ℚ ℂ} [NumberField K]
    [IsGalois ℚ K] : Gal(K/ℚ) ≃ (K →+* ℂ) :=
  Equiv.ofBijective (fun g => K.val.toRingHom.comp g.toRingHom) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro g₁ g₂ h
      ext x
      have hx := RingHom.congr_fun h x
      simpa using hx
    · rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
        NumberField.Embeddings.card K ℂ])

/-- Any `RationalBaseField` is totally complex (since `conjAut ≠ 1` and `K₀ / ℚ` is Galois). -/
instance instIsTotallyComplexK₀ (B : RationalBaseField) : NumberField.IsTotallyComplex B.K₀ where
  isComplex v := by
    rw [← NumberField.InfinitePlace.not_isReal_iff_isComplex]
    intro hreal
    have hreal_emb : NumberField.ComplexEmbedding.IsReal v.embedding :=
      NumberField.InfinitePlace.isReal_iff.mp hreal
    obtain ⟨g, hg⟩ := (galEquivComplexEmbeddings (K := B.K₀Subfield)).surjective v.embedding
    apply B.conjAut_ne_one
    ext y
    obtain ⟨x, rfl⟩ := g.surjective y
    have hconj : starRingEnd ℂ (v.embedding x) = v.embedding x := by
      have h := congrFun (congrArg DFunLike.coe hreal_emb) x
      simpa using h
    have hvx : v.embedding x = ((g x : B.K₀) : ℂ) := by
      rw [← hg]; rfl
    rw [hvx] at hconj
    change ((B.conjAut (g x) : B.K₀) : ℂ) = ((g x : B.K₀) : ℂ)
    rw [B.coe_conjAut, hconj]

/-- A chosen primitive element of `B.K₀ / ℚ`. -/
def RationalBaseField.primElem (B : RationalBaseField) : B.K₀ :=
  (Field.exists_primitive_element ℚ B.K₀).choose

lemma RationalBaseField.primElem_adjoin_eq_top (B : RationalBaseField) :
    IntermediateField.adjoin ℚ ({B.primElem} : Set B.K₀) = ⊤ :=
  (Field.exists_primitive_element ℚ B.K₀).choose_spec

/-- Minimal polynomial of `B.primElem` over `ℚ`; its splitting field is `B.K₀`. -/
def RationalBaseField.definingPoly (B : RationalBaseField) : ℚ[X] :=
  minpoly ℚ B.primElem

lemma RationalBaseField.definingPoly_ne_zero (B : RationalBaseField) : B.definingPoly ≠ 0 :=
  minpoly.ne_zero (Algebra.IsIntegral.isIntegral B.primElem)

lemma RationalBaseField.K₀Subfield_eq_adjoin_primElem (B : RationalBaseField) :
    B.K₀Subfield = IntermediateField.adjoin ℚ ({(B.primElem : ℂ)} : Set ℂ) := by
  apply le_antisymm
  · intro c hc
    have hmem : (⟨c, hc⟩ : B.K₀) ∈ IntermediateField.adjoin ℚ ({B.primElem} : Set B.K₀) := by
      rw [B.primElem_adjoin_eq_top]; trivial
    have hmap : c ∈ (IntermediateField.adjoin ℚ ({B.primElem} : Set B.K₀)).map B.K₀Subfield.val :=
      ⟨⟨c, hc⟩, hmem, rfl⟩
    have hle : (IntermediateField.adjoin ℚ ({B.primElem} : Set B.K₀)).map B.K₀Subfield.val ≤
        IntermediateField.adjoin ℚ ({(B.primElem : ℂ)} : Set ℂ) := by
      rw [IntermediateField.map_le_iff_le_comap, IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
    exact hle hmap
  · rw [IntermediateField.adjoin_le_iff]
    intro c hc
    rw [Set.mem_singleton_iff.mp hc]
    exact B.primElem.2

/-- Explicit primitive `M`-th root of unity `exp(2πi / M)` in `ℂ`. -/
def zetaMC (M : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))

lemma isPrimitiveRoot_zetaMC {M : ℕ} (hM : M ≠ 0) : IsPrimitiveRoot (zetaMC M) M :=
  Complex.isPrimitiveRoot_exp M hM

lemma isIntegral_rat_zetaMC (M : ℕ) : IsIntegral ℚ (zetaMC M) := by
  by_cases hM : M = 0
  · subst hM
    simp only [zetaMC, Nat.cast_zero, div_zero, Complex.exp_zero]
    exact isIntegral_one
  · refine ⟨Polynomial.X ^ M - 1, Polynomial.monic_X_pow_sub_C 1 hM, ?_⟩
    simp [(isPrimitiveRoot_zetaMC hM).pow_eq_one]

/-- The cyclotomic join `K₀(ζ_M)` as an intermediate field of `ℂ / ℚ`. -/
def EMSubfield (B : RationalBaseField) (M : ℕ) : IntermediateField ℚ ℂ :=
  B.K₀Subfield ⊔ IntermediateField.adjoin ℚ ({zetaMC M} : Set ℂ)

/-- The concrete Galois number field `E = K₀(ζ_M)` as a `Type` (universe 0). -/
abbrev EM (B : RationalBaseField) (M : ℕ) : Type := ↥(EMSubfield B M)

/-- The canonical primitive `M`-th root of unity inside `EM B M`. -/
def zetaEM (B : RationalBaseField) (M : ℕ) : EM B M :=
  ⟨zetaMC M, SetLike.le_def.mp le_sup_right
    (IntermediateField.subset_adjoin ℚ ({zetaMC M} : Set ℂ) (Set.mem_singleton _))⟩

@[simp] lemma coe_zetaEM (B : RationalBaseField) (M : ℕ) : ((zetaEM B M : EM B M) : ℂ) = zetaMC M := rfl

lemma isPrimitiveRoot_zetaEM (B : RationalBaseField) {M : ℕ} (hM : M ≠ 0) :
    IsPrimitiveRoot (zetaEM B M) M := by
  have h := isPrimitiveRoot_zetaMC hM
  refine ⟨Subtype.ext (by simpa [coe_zetaEM] using h.pow_eq_one), fun l hl => ?_⟩
  exact h.dvd_of_pow_eq_one l (by simpa [coe_zetaEM] using congrArg Subtype.val hl)

/-- The copy of `B.K₀` inside `EM B M`. -/
def K₀InEM (B : RationalBaseField) (M : ℕ) : IntermediateField ℚ (EM B M) :=
  B.K₀Subfield.comap (EMSubfield B M).val

lemma mem_K₀InEM_iff {B : RationalBaseField} {M : ℕ} {x : EM B M} :
    x ∈ K₀InEM B M ↔ (x : ℂ) ∈ B.K₀Subfield :=
  Iff.rfl

/-- Canonical `ℚ`-algebra isomorphism identifying `K₀InEM B M` with `B.K₀`. -/
def K₀InEMEquiv (B : RationalBaseField) (M : ℕ) : K₀InEM B M ≃ₐ[ℚ] B.K₀ where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, SetLike.le_def.mp le_sup_left y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Canonical field embedding `B.K₀ →+* EM B M`. -/
def embK₀ToEM (B : RationalBaseField) (M : ℕ) : B.K₀ →+* EM B M :=
  (K₀InEM B M).val.toRingHom.comp (K₀InEMEquiv B M).symm.toAlgHom.toRingHom

@[simp] lemma coe_embK₀ToEM (B : RationalBaseField) (M : ℕ) (x : B.K₀) :
    ((embK₀ToEM B M x : EM B M) : ℂ) = (x : ℂ) := rfl

lemma EMSubfield_eq_adjoin (B : RationalBaseField) (M : ℕ) :
    EMSubfield B M = IntermediateField.adjoin ℚ ({(B.primElem : ℂ), zetaMC M} : Set ℂ) := by
  unfold EMSubfield
  calc B.K₀Subfield ⊔ IntermediateField.adjoin ℚ ({zetaMC M} : Set ℂ)
      = IntermediateField.adjoin ℚ ({(B.primElem : ℂ)} : Set ℂ) ⊔
          IntermediateField.adjoin ℚ ({zetaMC M} : Set ℂ) :=
        congrArg (· ⊔ IntermediateField.adjoin ℚ ({zetaMC M} : Set ℂ)) B.K₀Subfield_eq_adjoin_primElem
    _ = IntermediateField.adjoin ℚ ({(B.primElem : ℂ), zetaMC M} : Set ℂ) := by
        rw [← IntermediateField.adjoin_union]; congr 1

instance instFiniteDimensionalEM (B : RationalBaseField) (M : ℕ) :
    FiniteDimensional ℚ (EM B M) := by
  unfold EM
  rw [EMSubfield_eq_adjoin]
  have hfin : ({(B.primElem : ℂ), zetaMC M} : Set ℂ).Finite := by simp
  have : Finite ({(B.primElem : ℂ), zetaMC M} : Set ℂ) := hfin.to_subtype
  refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact (Algebra.IsIntegral.isIntegral (R := ℚ) B.primElem).map B.K₀Subfield.val
  · exact isIntegral_rat_zetaMC M

instance instNumberFieldEM (B : RationalBaseField) (M : ℕ) : NumberField (EM B M) where
  to_charZero := inferInstance
  to_finiteDimensional := instFiniteDimensionalEM B M

lemma K₀InEM_sup_adjoin_zetaEM (B : RationalBaseField) (M : ℕ) :
    K₀InEM B M ⊔ IntermediateField.adjoin ℚ ({zetaEM B M} : Set (EM B M)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let S : IntermediateField ℚ ℂ :=
    (K₀InEM B M ⊔ IntermediateField.adjoin ℚ ({zetaEM B M} : Set (EM B M))).map
      (EMSubfield B M).val
  have hle : EMSubfield B M ≤ S := by
    unfold EMSubfield
    refine sup_le ?_ ?_
    · intro c hc
      exact ⟨⟨c, SetLike.le_def.mp le_sup_left hc⟩,
        SetLike.le_def.mp (le_sup_left : K₀InEM B M ≤ _) hc, rfl⟩
    · rw [IntermediateField.adjoin_le_iff]
      intro c hc
      rw [Set.mem_singleton_iff.mp hc]
      exact ⟨zetaEM B M,
        SetLike.le_def.mp le_sup_right
          (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)), rfl⟩
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have : y = x := Subtype.ext hyx
  rwa [← this]

private lemma splits_X_pow_sub_one_EM (B : RationalBaseField) {M : ℕ} (hM : M ≠ 0) :
    Polynomial.Splits (Polynomial.map (algebraMap ℚ (EM B M)) (Polynomial.X ^ M - 1)) := by
  have hprim := isPrimitiveRoot_zetaEM B hM
  have hmap : Polynomial.map (algebraMap ℚ (EM B M)) (Polynomial.X ^ M - 1) =
      Polynomial.X ^ M - 1 := by simp
  rw [hmap]
  have hmonic : (Polynomial.X ^ M - 1 : (EM B M)[X]).Monic := Polynomial.monic_X_pow_sub_C 1 hM
  rw [Polynomial.splits_iff_card_roots]
  have hdeg : (Polynomial.X ^ M - 1 : (EM B M)[X]).natDegree = M := Polynomial.natDegree_X_pow_sub_C
  rw [hdeg]
  apply le_antisymm
  · exact (Polynomial.card_roots' _).trans hdeg.le
  · let S : Finset (EM B M) := (Finset.range M).image (fun j => zetaEM B M ^ j)
    have hcardS : S.card = M := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      exact hprim.injOn_pow ha hb hab
    have hsub : S ⊆ (Polynomial.X ^ M - 1 : (EM B M)[X]).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hmonic.ne_zero, Polynomial.IsRoot.def]
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      rw [← pow_mul, mul_comm j M, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    calc M = S.card := hcardS.symm
      _ ≤ (Polynomial.X ^ M - 1 : (EM B M)[X]).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (Polynomial.X ^ M - 1 : (EM B M)[X]).roots.card := Multiset.toFinset_card_le _

/-- Polynomial whose splitting field is `EM B M` (works uniformly for all `M`, including `M = 0`). -/
def definingPolyEM (B : RationalBaseField) (M : ℕ) : ℚ[X] :=
  B.definingPoly * if M = 0 then 1 else Polynomial.X ^ M - 1

private lemma aeval_embK₀ToEM_eq_zero {B : RationalBaseField} {M : ℕ} {x : B.K₀}
    (hx : Polynomial.aeval x B.definingPoly = 0) :
    Polynomial.aeval (embK₀ToEM B M x) B.definingPoly = 0 := by
  have hcomp : algebraMap ℚ (EM B M) = (embK₀ToEM B M).comp (algebraMap ℚ B.K₀) := by
    ext q; rfl
  rw [Polynomial.aeval_def, hcomp, ← Polynomial.hom_eval₂]
  have h0 : Polynomial.eval₂ (algebraMap ℚ B.K₀) x B.definingPoly = 0 := hx
  rw [h0, map_zero]

/-- Splitting field characterization of `EM B M`. -/
theorem isSplittingField_EM (B : RationalBaseField) (M : ℕ) :
    Polynomial.IsSplittingField ℚ (EM B M) (definingPolyEM B M) := by
  have hdef_ne : B.definingPoly ≠ 0 := B.definingPoly_ne_zero
  have hfac_ne : (if M = 0 then (1 : ℚ[X]) else Polynomial.X ^ M - 1) ≠ 0 := by
    split_ifs with hM
    · exact one_ne_zero
    · exact (Polynomial.monic_X_pow_sub_C (1 : ℚ) hM).ne_zero
  have hprod_ne : definingPolyEM B M ≠ 0 := mul_ne_zero hdef_ne hfac_ne
  refine ⟨?_, ?_⟩
  · unfold definingPolyEM
    rw [Polynomial.map_mul]
    refine Polynomial.Splits.mul ?_ ?_
    · have hK₀_splits : Polynomial.Splits (Polynomial.map (algebraMap ℚ B.K₀) B.definingPoly) :=
        Normal.splits (inferInstance : Normal ℚ B.K₀) B.primElem
      have hcomp : algebraMap ℚ (EM B M) = (embK₀ToEM B M).comp (algebraMap ℚ B.K₀) := by
        ext q; rfl
      rw [hcomp, ← Polynomial.map_map]
      exact hK₀_splits.map (embK₀ToEM B M)
    · split_ifs with hM
      · simp
      · exact splits_X_pow_sub_one_EM B hM
  · have hprim_mem : embK₀ToEM B M B.primElem ∈ (definingPolyEM B M).rootSet (EM B M) := by
      rw [Polynomial.mem_rootSet_of_ne hprod_ne]
      unfold definingPolyEM
      rw [map_mul]
      have h0 : Polynomial.aeval (embK₀ToEM B M B.primElem) B.definingPoly = 0 :=
        aeval_embK₀ToEM_eq_zero (minpoly.aeval ℚ B.primElem)
      rw [h0, zero_mul]
    have hzeta_mem : zetaEM B M ∈ IntermediateField.adjoin ℚ ((definingPolyEM B M).rootSet (EM B M)) := by
      by_cases hM : M = 0
      · subst hM
        have hz1 : zetaEM B 0 = 1 := Subtype.ext (by simp [zetaMC])
        rw [hz1]
        exact IntermediateField.one_mem _
      · apply IntermediateField.subset_adjoin
        rw [Polynomial.mem_rootSet_of_ne hprod_ne]
        unfold definingPolyEM
        rw [ite_eq_right hM, map_mul]
        simp [(isPrimitiveRoot_zetaEM B hM).pow_eq_one]
    have hadj_top : IntermediateField.adjoin ℚ ({embK₀ToEM B M B.primElem, zetaEM B M} : Set (EM B M)) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      let S : IntermediateField ℚ ℂ :=
        (IntermediateField.adjoin ℚ ({embK₀ToEM B M B.primElem, zetaEM B M} : Set (EM B M))).map
          (EMSubfield B M).val
      have hsub : EMSubfield B M ≤ S := by
        rw [EMSubfield_eq_adjoin, IntermediateField.adjoin_le_iff]
        intro c hc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        rcases hc with rfl | rfl
        · exact ⟨embK₀ToEM B M B.primElem, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨zetaEM B M, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
      obtain ⟨y, hy, hyx⟩ := hsub x.2
      have : y = x := Subtype.ext hyx
      rwa [← this]
    have halg : ∀ x ∈ (definingPolyEM B M).rootSet (EM B M), IsAlgebraic ℚ x :=
      fun x _ => Algebra.IsAlgebraic.isAlgebraic x
    apply Algebra.adjoin_eq_top_of_intermediateField halg
    rw [eq_top_iff, ← hadj_top, IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact IntermediateField.subset_adjoin _ _ hprim_mem
    · exact hzeta_mem

instance instNormalEM (B : RationalBaseField) (M : ℕ) : Normal ℚ (EM B M) :=
  letI := isSplittingField_EM B M
  Normal.of_isSplittingField (definingPolyEM B M)

instance instIsGaloisEM (B : RationalBaseField) (M : ℕ) : IsGalois ℚ (EM B M) where

instance instIsGaloisK₀InEM (B : RationalBaseField) (M : ℕ) : IsGalois ℚ (K₀InEM B M) := by
  have : Normal ℚ (K₀InEM B M) := Normal.of_algEquiv (K₀InEMEquiv B M).symm
  exact {}

/-- `EM B M` is totally complex since it contains the totally complex subfield `B.K₀`. -/
instance instIsTotallyComplexEM (B : RationalBaseField) (M : ℕ) :
    NumberField.IsTotallyComplex (EM B M) where
  isComplex v := by
    rw [← NumberField.InfinitePlace.not_isReal_iff_isComplex]
    intro hreal
    have hreal_emb : NumberField.ComplexEmbedding.IsReal v.embedding :=
      NumberField.InfinitePlace.isReal_iff.mp hreal
    let σ₀ : B.K₀ →+* ℂ := v.embedding.comp (embK₀ToEM B M)
    have hreal₀ : NumberField.ComplexEmbedding.IsReal σ₀ := by
      ext x
      have h := congrFun (congrArg DFunLike.coe hreal_emb) (embK₀ToEM B M x)
      simpa [σ₀] using h
    exact (NumberField.IsTotallyComplex.complexEmbedding_not_isReal σ₀) hreal₀

/-- Conjugating Galois automorphisms along a `ℚ`-algebra equivalence. -/
def galEquivOfAlgEquiv {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [Algebra ℚ K₁] [Algebra ℚ K₂] (e : K₁ ≃ₐ[ℚ] K₂) :
    Gal(K₁/ℚ) ≃* Gal(K₂/ℚ) where
  toFun g := (e.symm.trans g).trans e
  invFun h := (e.trans h).trans e.symm
  left_inv g := by ext x; simp
  right_inv h := by ext x; simp
  map_mul' g₁ g₂ := by ext x; simp

lemma isRationalGroup_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (h : IsRationalGroup G₁) : IsRationalGroup G₂ := by
  intro g a ha
  have ha' : a.Coprime (orderOf (e.symm g)) := by
    rwa [MulEquiv.orderOf_eq]
  obtain ⟨x, hx⟩ := h (e.symm g) a ha'
  refine ⟨Units.map e.toMonoidHom x, ?_⟩
  have h1 := congrArg e hx
  simp only [map_mul, map_pow, MulEquiv.apply_symm_apply] at h1
  exact h1

theorem isRationalGroup_K₀InEM (B : RationalBaseField) (M : ℕ) :
    IsRationalGroup Gal(K₀InEM B M / ℚ) :=
  isRationalGroup_of_mulEquiv (galEquivOfAlgEquiv (K₀InEMEquiv B M).symm) B.hRat

/-- The discriminant of a number field is invariant under `ℚ`-algebra isomorphisms. -/
theorem discr_eq_of_algEquiv {K₁ K₂ : Type*} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (e : K₁ ≃ₐ[ℚ] K₂) :
    NumberField.discr K₁ = NumberField.discr K₂ := by
  let eO : 𝓞 K₁ ≃ₐ[ℤ] 𝓞 K₂ := {
    toFun := fun x => ⟨e x, (x.2).map e.toAlgHom⟩
    invFun := fun y => ⟨e.symm y, (y.2).map e.symm.toAlgHom⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
    map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1)
    map_add' := fun x y => Subtype.ext (map_add e x.1 y.1)
    commutes' := fun z => Subtype.ext (by
      change e (z : K₁) = (z : K₂)
      exact map_intCast e z)
  }
  let b₁ := RingOfIntegers.basis K₁
  let b₂ := b₁.map eO.toLinearEquiv
  rw [← NumberField.discr_eq_discr K₁ b₁, ← NumberField.discr_eq_discr K₂ b₂]
  unfold Algebra.discr
  congr 1
  ext i j
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b₂, Module.Basis.map_apply,
    AlgEquiv.coe_toLinearEquiv, ← map_mul]
  exact (Algebra.trace_eq_of_algEquiv eO (b₁ i * b₁ j)).symm

lemma discr_K₀InEM (B : RationalBaseField) (M : ℕ) :
    NumberField.discr (K₀InEM B M) = NumberField.discr B.K₀ :=
  discr_eq_of_algEquiv (K₀InEMEquiv B M)

/-- Chebotarev theorem for `EM B M` whenever `M` is a prime not dividing `discr B.K₀`. -/
def chebotarev_EM (B : RationalBaseField) {M : ℕ} (hM : M.Prime)
    (h_unram : ¬ (M : ℤ) ∣ NumberField.discr B.K₀) :
    ChebotarevResult (EM B M) :=
  chebotarev_of_cyclotomic_join (EM B M) (K₀InEM B M) (isRationalGroup_K₀InEM B M) hM
    (by rwa [discr_K₀InEM]) (isPrimitiveRoot_zetaEM B hM.ne_zero) (K₀InEM_sup_adjoin_zetaEM B M)

/-- Growing calibrated packet comparison for `EM B M`. -/
theorem packetComparison_EM (B : RationalBaseField) {M : ℕ} (hM : M.Prime)
    (h_unram : ¬ (M : ℤ) ∣ NumberField.discr B.K₀) :
    HasPacketComparison (EM B M) :=
  packet_comparison (raw_windows_of_cyclotomic_join (EM B M) (K₀InEM B M)
    (isRationalGroup_K₀InEM B M) hM (by rwa [discr_K₀InEM])
    (isPrimitiveRoot_zetaEM B hM.ne_zero) (K₀InEM_sup_adjoin_zetaEM B M))

/-- Cyclotomic subfield `ℚ(ζ_M)` inside `EM B M`. -/
def cycInEM (B : RationalBaseField) (M : ℕ) : IntermediateField ℚ (EM B M) :=
  IntermediateField.adjoin ℚ ({zetaEM B M} : Set (EM B M))

lemma isCyclotomicExtension_cycInEM (B : RationalBaseField) {M : ℕ} (hM : M.Prime) :
    IsCyclotomicExtension {M} ℚ (cycInEM B M) := by
  have : NeZero M := ⟨hM.ne_zero⟩
  have hζ := isPrimitiveRoot_zetaEM B hM.ne_zero
  let ζM : cycInEM B M :=
    ⟨zetaEM B M, IntermediateField.subset_adjoin ℚ ({zetaEM B M} : Set (EM B M)) (Set.mem_singleton _)⟩
  have hζM : IsPrimitiveRoot ζM M :=
    ⟨Subtype.ext hζ.pow_eq_one, fun l hl => hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  rw [IsCyclotomicExtension.iff_adjoin_eq_top]
  refine ⟨fun n hn _ => ⟨ζM, by rwa [Set.mem_singleton_iff.mp hn]⟩, ?_⟩
  have hinv : ∀ y ∈ Algebra.adjoin ℚ ({zetaEM B M} : Set (EM B M)),
      y⁻¹ ∈ Algebra.adjoin ℚ ({zetaEM B M} : Set (EM B M)) := by
    intro y hy
    by_cases hy0 : y = 0
    · rw [hy0, inv_zero]; exact Subalgebra.zero_mem _
    · let A := Algebra.adjoin ℚ ({zetaEM B M} : Set (EM B M))
      let f : A →ₗ[ℚ] A := LinearMap.mulLeft ℚ (⟨y, hy⟩ : A)
      have hfinj : Function.Injective f := fun a b hab =>
        Subtype.ext (mul_left_cancel₀ hy0 (congrArg Subtype.val hab))
      have hfsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hfinj
      obtain ⟨z, hz⟩ := hfsurj 1
      have hzeq : y⁻¹ = (z : EM B M) := inv_eq_of_mul_eq_one_right (congrArg Subtype.val hz)
      rw [hzeq]; exact z.2
  have hsub_eq : (cycInEM B M).toSubalgebra = Algebra.adjoin ℚ ({zetaEM B M} : Set (EM B M)) :=
    IntermediateField.adjoin_eq_algebra_adjoin ℚ {zetaEM B M} hinv
  rw [eq_top_iff]
  intro x _
  have hx_adj : (x : EM B M) ∈ Algebra.adjoin ℚ ({zetaEM B M} : Set (EM B M)) := hsub_eq ▸ x.2
  have hmap : ∀ y ∈ Algebra.adjoin ℚ ({zetaEM B M} : Set (EM B M)),
      ∃ z ∈ Algebra.adjoin ℚ {b : cycInEM B M | ∃ n ∈ ({M} : Set ℕ), n ≠ 0 ∧ b ^ n = 1},
        (z : EM B M) = y := by
    intro y hy
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · intro u hu
      rw [Set.mem_singleton_iff.mp hu]
      exact ⟨ζM, Algebra.subset_adjoin ⟨M, Set.mem_singleton _, hM.ne_zero, hζM.pow_eq_one⟩, rfl⟩
    · intro r
      exact ⟨algebraMap ℚ (cycInEM B M) r, Subalgebra.algebraMap_mem _ r, rfl⟩
    · rintro _ _ _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
      exact ⟨z₁ + z₂, Subalgebra.add_mem _ hz₁ hz₂, rfl⟩
    · rintro _ _ _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
      exact ⟨z₁ * z₂, Subalgebra.mul_mem _ hz₁ hz₂, rfl⟩
  obtain ⟨z, hz, hzx⟩ := hmap x.1 hx_adj
  have : z = x := Subtype.ext hzx
  rwa [← this]

lemma discr_cycInEM (B : RationalBaseField) {M : ℕ} (hM : M.Prime) :
    NumberField.discr (cycInEM B M) = (-1 : ℤ) ^ ((M - 1) / 2) * (M : ℤ) ^ (M - 2) := by
  have : Fact M.Prime := ⟨hM⟩
  have : IsCyclotomicExtension {M} ℚ (cycInEM B M) := isCyclotomicExtension_cycInEM B hM
  exact IsCyclotomicExtension.Rat.discr_prime M (cycInEM B M)

lemma finrank_cycInEM (B : RationalBaseField) {M : ℕ} (hM : M.Prime) :
    Module.finrank ℚ (cycInEM B M) = M - 1 := by
  have : Fact M.Prime := ⟨hM⟩
  have : IsCyclotomicExtension {M} ℚ (cycInEM B M) := isCyclotomicExtension_cycInEM B hM
  rw [IsCyclotomicExtension.finrank (cycInEM B M) (Polynomial.cyclotomic.irreducible_rat hM.pos),
    Nat.totient_prime hM]

lemma isCoprime_discr_K₀_cyc (B : RationalBaseField) {M : ℕ} (hM : M.Prime)
    (h_unram : ¬ (M : ℤ) ∣ NumberField.discr B.K₀) :
    IsCoprime (NumberField.discr (K₀InEM B M)) (NumberField.discr (cycInEM B M)) := by
  rw [discr_K₀InEM, discr_cycInEM B hM]
  refine IsCoprime.mul_right ?_ ?_
  · exact IsCoprime.pow_right (IsCoprime.neg_right isCoprime_one_right)
  · refine IsCoprime.pow_right ?_
    exact ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hM)).mpr h_unram).symm

/-- Exact discriminant formula for `EM B M = K₀(ζ_M)` when `M ∤ discr B.K₀`. -/
theorem natAbs_discr_EM (B : RationalBaseField) {M : ℕ} (hM : M.Prime)
    (h_unram : ¬ (M : ℤ) ∣ NumberField.discr B.K₀) :
    (NumberField.discr (EM B M)).natAbs =
      (NumberField.discr B.K₀).natAbs ^ (M - 1) *
        M ^ ((M - 2) * Module.finrank ℚ B.K₀) := by
  have hcop := isCoprime_discr_K₀_cyc B hM h_unram
  have hld : (K₀InEM B M).LinearDisjoint (cycInEM B M) :=
    NumberField.linearDisjoint_of_isGalois_isCoprime_discr (EM B M) (K₀InEM B M) (cycInEM B M) hcop
  have hsup : K₀InEM B M ⊔ cycInEM B M = ⊤ := K₀InEM_sup_adjoin_zetaEM B M
  have hcop_diff : IsCoprime
      ((differentIdeal ℤ (𝓞 (K₀InEM B M))).map (algebraMap (𝓞 (K₀InEM B M)) (𝓞 (EM B M))))
      ((differentIdeal ℤ (𝓞 (cycInEM B M))).map (algebraMap (𝓞 (cycInEM B M)) (𝓞 (EM B M)))) := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    obtain ⟨a, b, hab⟩ := hcop
    have h1 : ((NumberField.discr (K₀InEM B M) : ℤ) : 𝓞 (EM B M)) ∈
        (differentIdeal ℤ (𝓞 (K₀InEM B M))).map (algebraMap (𝓞 (K₀InEM B M)) (𝓞 (EM B M))) := by
      have hm := NumberField.discr_mem_differentIdeal (K := K₀InEM B M) (𝒪 := 𝓞 (K₀InEM B M))
      have hmem := Ideal.mem_map_of_mem (algebraMap (𝓞 (K₀InEM B M)) (𝓞 (EM B M))) hm
      simpa only [map_intCast] using hmem
    have h2 : ((NumberField.discr (cycInEM B M) : ℤ) : 𝓞 (EM B M)) ∈
        (differentIdeal ℤ (𝓞 (cycInEM B M))).map (algebraMap (𝓞 (cycInEM B M)) (𝓞 (EM B M))) := by
      have hm := NumberField.discr_mem_differentIdeal (K := cycInEM B M) (𝒪 := 𝓞 (cycInEM B M))
      have hmem := Ideal.mem_map_of_mem (algebraMap (𝓞 (cycInEM B M)) (𝓞 (EM B M))) hm
      simpa only [map_intCast] using hmem
    have hone : (1 : 𝓞 (EM B M)) =
        (a : 𝓞 (EM B M)) * (NumberField.discr (K₀InEM B M) : 𝓞 (EM B M)) +
        (b : 𝓞 (EM B M)) * (NumberField.discr (cycInEM B M) : 𝓞 (EM B M)) := by
      exact_mod_cast hab.symm
    rw [hone]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
  have hmain := NumberField.natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow
    (EM B M) (K₀InEM B M) (cycInEM B M) hld hsup hcop_diff
  have hfr0 : Module.finrank ℚ (K₀InEM B M) = Module.finrank ℚ B.K₀ :=
    (K₀InEMEquiv B M).toLinearEquiv.finrank_eq
  have hcyc_abs : (NumberField.discr (cycInEM B M)).natAbs = M ^ (M - 2) := by
    rw [discr_cycInEM B hM, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
      one_pow, one_mul, Int.natAbs_pow, Int.natAbs_natCast]
  rw [hmain, discr_K₀InEM, finrank_cycInEM B hM, hfr0, hcyc_abs, ← pow_mul]

/-- Exact degree formula `[EM B M : ℚ] = [B.K₀ : ℚ] * (M - 1)` when `M ∤ discr B.K₀`. -/
theorem finrank_EM (B : RationalBaseField) {M : ℕ} (hM : M.Prime)
    (h_unram : ¬ (M : ℤ) ∣ NumberField.discr B.K₀) :
    Module.finrank ℚ (EM B M) = Module.finrank ℚ B.K₀ * (M - 1) := by
  have hcop := isCoprime_discr_K₀_cyc B hM h_unram
  have hld : (K₀InEM B M).LinearDisjoint (cycInEM B M) :=
    NumberField.linearDisjoint_of_isGalois_isCoprime_discr (EM B M) (K₀InEM B M) (cycInEM B M) hcop
  have hsup : K₀InEM B M ⊔ cycInEM B M = ⊤ := K₀InEM_sup_adjoin_zetaEM B M
  have hfr0 : Module.finrank ℚ (K₀InEM B M) = Module.finrank ℚ B.K₀ :=
    (K₀InEMEquiv B M).toLinearEquiv.finrank_eq
  have hrel : Module.finrank (cycInEM B M) (EM B M) = Module.finrank ℚ (K₀InEM B M) :=
    hld.finrank_right_eq_finrank hsup
  rw [← Module.finrank_mul_finrank ℚ (cycInEM B M) (EM B M), hrel, hfr0, finrank_cycInEM B hM,
    mul_comm]

/-- Exact logarithmic root discriminant of `EM B M`. -/
theorem logRootDiscr_EM (B : RationalBaseField) {M : ℕ} (hM : M.Prime)
    (h_unram : ¬ (M : ℤ) ∣ NumberField.discr B.K₀) :
    Real.log |(NumberField.discr (EM B M) : ℝ)| / (Module.finrank ℚ (EM B M) : ℝ) =
      Real.log |(NumberField.discr B.K₀ : ℝ)| / (Module.finrank ℚ B.K₀ : ℝ) +
        ((M - 2 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ) * Real.log (M : ℝ) := by
  have he0_pos : (0 : ℝ) < Module.finrank ℚ B.K₀ := Nat.cast_pos.mpr Module.finrank_pos
  have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by
    have := hM.two_le; exact Nat.cast_pos.mpr (by omega)
  have hd0_ne : ((NumberField.discr B.K₀).natAbs : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero B.K₀))
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne_zero
  have habs_EM : |(NumberField.discr (EM B M) : ℝ)| = ((NumberField.discr (EM B M)).natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have habs_K₀ : |(NumberField.discr B.K₀ : ℝ)| = ((NumberField.discr B.K₀).natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [habs_EM, habs_K₀, natAbs_discr_EM B hM h_unram, finrank_EM B hM h_unram]
  push_cast
  rw [Real.log_mul (pow_ne_zero _ hd0_ne) (pow_ne_zero _ hM_ne), Real.log_pow, Real.log_pow]
  push_cast
  field_simp [he0_pos.ne', hM1_pos.ne']

/-- Canonical Galois group isomorphism `Gal(EM B M / ℚ) ≃* Gal(B.K₀ / ℚ) × (ZMod M)ˣ`. -/
def galEMEquiv (B : RationalBaseField) {M : ℕ} (hM : M.Prime)
    (h_unram : ¬ (M : ℤ) ∣ NumberField.discr B.K₀) :
    Gal(EM B M / ℚ) ≃* Gal(B.K₀ / ℚ) × (ZMod M)ˣ := by
  haveI : NeZero M := ⟨hM.ne_zero⟩
  haveI : Fact M.Prime := ⟨hM⟩
  let hζ := isPrimitiveRoot_zetaEM B hM.ne_zero
  let rK₀ : Gal(EM B M / ℚ) →* Gal(B.K₀ / ℚ) :=
    (galEquivOfAlgEquiv (K₀InEMEquiv B M)).toMonoidHom.comp
      (AlgEquiv.restrictNormalHom (K₀InEM B M))
  let Φ : Gal(EM B M / ℚ) →* Gal(B.K₀ / ℚ) × (ZMod M)ˣ :=
    rK₀.prod (IsPrimitiveRoot.autToPow ℚ hζ)
  have hΦ_inj : Function.Injective Φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [MonoidHom.mem_ker, Prod.ext_iff] at hg
    have hg_K₀ : g ∈ (K₀InEM B M).fixingSubgroup := by
      have h1 : AlgEquiv.restrictNormalHom (K₀InEM B M) g = 1 := by
        apply (galEquivOfAlgEquiv (K₀InEMEquiv B M)).injective
        rw [map_one]
        exact hg.1
      intro x
      have hcomm := AlgEquiv.restrictNormal_commutes g (K₀InEM B M) x
      change g.restrictNormal (K₀InEM B M) = 1 at h1
      rw [h1, AlgEquiv.one_apply] at hcomm
      exact hcomm.symm
    have hg_ζ : g (zetaEM B M) = zetaEM B M := by
      have hspec := IsPrimitiveRoot.autToPow_spec ℚ hζ g
      have h2 : IsPrimitiveRoot.autToPow ℚ hζ g = 1 := hg.2
      rw [h2, Units.val_one, ZMod.val_one, pow_one] at hspec
      exact hspec.symm
    have hginv_ζ : g⁻¹ (zetaEM B M) = zetaEM B M := by
      calc g⁻¹ (zetaEM B M) = g⁻¹ (g (zetaEM B M)) := by rw [hg_ζ]
        _ = (g⁻¹ * g) (zetaEM B M) := (AlgEquiv.mul_apply g⁻¹ g _).symm
        _ = zetaEM B M := by simp
    have hzpow : ∀ n : ℤ, (g ^ n) (zetaEM B M) = zetaEM B M := fun n => by
      induction n with
      | zero => simp
      | succ m ih => rw [zpow_add_one, AlgEquiv.mul_apply, hg_ζ, ih]
      | pred m ih => rw [zpow_sub_one, AlgEquiv.mul_apply, hginv_ζ, ih]
    have hg_cyc : g ∈ (cycInEM B M).fixingSubgroup := by
      intro x
      have hle : cycInEM B M ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
        rw [cycInEM, IntermediateField.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        intro ⟨h, hh⟩
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
        exact hzpow n
      exact (hle x.2) ⟨g, Subgroup.mem_zpowers g⟩
    have hg_top : g ∈ (⊤ : IntermediateField ℚ (EM B M)).fixingSubgroup := by
      rw [← K₀InEM_sup_adjoin_zetaEM B M, IntermediateField.fixingSubgroup_sup]
      exact ⟨hg_K₀, hg_cyc⟩
    ext x
    exact congrArg Subtype.val (hg_top ⟨x, trivial⟩)
  have hΦ_bij : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, ?_⟩
    rw [Fintype.card_prod, ZMod.card_units_eq_totient M, Nat.totient_prime hM,
      ← Nat.card_eq_fintype_card (α := Gal(B.K₀ / ℚ)),
      ← Nat.card_eq_fintype_card (α := Gal(EM B M / ℚ)),
      IsGalois.card_aut_eq_finrank ℚ B.K₀,
      IsGalois.card_aut_eq_finrank ℚ (EM B M),
      finrank_EM B hM h_unram]
  exact MulEquiv.ofBijective Φ hΦ_bij

lemma galEMEquiv_fst_apply (B : RationalBaseField) {M : ℕ} (hM : M.Prime)
    (h_unram : ¬ (M : ℤ) ∣ NumberField.discr B.K₀)
    (g : Gal(EM B M / ℚ)) (x : B.K₀) :
    embK₀ToEM B M ((galEMEquiv B hM h_unram g).1 x) = g (embK₀ToEM B M x) := by
  have hcomm := AlgEquiv.restrictNormal_commutes g (K₀InEM B M) ((K₀InEMEquiv B M).symm x)
  change embK₀ToEM B M ((K₀InEMEquiv B M) ((g.restrictNormal (K₀InEM B M)) ((K₀InEMEquiv B M).symm x))) = _
  dsimp only [embK₀ToEM]
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  exact hcomm

/-! ## Section 2 · Local Ramification, Contact Weights, and `baseFieldData` -/

section RamificationAndBaseFieldData

variable {K : Type} [Field K] [NumberField K]

/-- Decomposition subgroup of a finite place `v` in `Gal(K/ℚ)`. -/
def decompSubgroup (v : FinPlace K) : Subgroup Gal(K/ℚ) where
  carrier := {σ | v.comap σ.toRingHom = v}
  mul_mem' {σ τ} hσ hτ := by
    change v.comap (σ.toRingHom.comp τ.toRingHom) = v
    rw [FinPlace.comap_comp, hσ, hτ]
  one_mem' := by
    change v.comap (RingHom.id K) = v
    exact FinPlace.comap_id v
  inv_mem' {σ} hσ := by
    change v.comap σ.symm.toRingHom = v
    have h := congrArg (FinPlace.comap σ.symm.toRingHom) hσ.symm
    rw [← FinPlace.comap_comp] at h
    have hcomp : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id K := by
      ext x; simp
    rw [hcomp, FinPlace.comap_id] at h
    exact h

lemma abv_apply_of_mem_decompSubgroup {v : FinPlace K} {σ : Gal(K/ℚ)}
    (hσ : σ ∈ decompSubgroup v) (x : K) : v.abv (σ x) = v.abv x := by
  have h1 : (v.comap σ.toRingHom).abv x = v.abv (σ x) := FinPlace.abv_comap σ.toRingHom v x
  rw [← h1, hσ]

lemma mem_asIdeal_smul_iff_of_mem_decompSubgroup {v : FinPlace K} {σ : Gal(K/ℚ)}
    (hσ : σ ∈ decompSubgroup v) (x : 𝓞 K) :
    σ • x ∈ v.asIdeal ↔ x ∈ v.asIdeal := by
  rw [← v.abv_lt_one_iff, ← v.abv_lt_one_iff]
  change v.abv (σ (x : K)) < 1 ↔ v.abv (x : K) < 1
  rw [abv_apply_of_mem_decompSubgroup hσ]

private lemma mem_decompSubgroup_of_abv_sub_lt_one {v : FinPlace K} {σ : Gal(K/ℚ)}
    (hσ : ∀ x : 𝓞 K, v.abv (σ x - x) < 1) : σ ∈ decompSubgroup v := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  apply Ideal.ext
  intro y
  rw [FinPlace.mem_comap_asIdeal, ← v.abv_lt_one_iff, ← v.abv_lt_one_iff]
  change v.abv (σ y) < 1 ↔ v.abv y < 1
  have hdiff : v.abv (σ y - y) < 1 := hσ y
  constructor
  · intro hlt
    have hy_eq : (y : K) = σ y + (-(σ y - y)) := by ring
    rw [hy_eq]
    refine (v.isNonarchimedean _ _).trans_lt ?_
    rw [map_neg_eq_map]
    exact max_lt hlt hdiff
  · intro hlt
    have hsy_eq : σ (y : K) = (σ y - y) + y := by ring
    rw [hsy_eq]
    exact (v.isNonarchimedean _ _).trans_lt (max_lt hdiff hlt)

/-- Inertia subgroup of a finite place `v` in `Gal(K/ℚ)`. -/
def inertiaSubgroup (v : FinPlace K) : Subgroup Gal(K/ℚ) where
  carrier := {σ | ∀ x : 𝓞 K, v.abv (σ x - x) < 1}
  mul_mem' {σ τ} hσ hτ x := by
    have hσ_decomp : σ ∈ decompSubgroup v := mem_decompSubgroup_of_abv_sub_lt_one hσ
    have hrewrite : (σ * τ) (x : K) - x = σ (τ x - x) + (σ x - x) := by
      simp [AlgEquiv.mul_apply, map_sub]
    rw [hrewrite]
    refine (v.isNonarchimedean _ _).trans_lt (max_lt ?_ (hσ x))
    rw [abv_apply_of_mem_decompSubgroup hσ_decomp]
    exact hτ x
  one_mem' x := by simp
  inv_mem' {σ} hσ x := by
    have hσ_decomp : σ ∈ decompSubgroup v := mem_decompSubgroup_of_abv_sub_lt_one hσ
    have hinv_eq : v.abv (σ⁻¹ (x : K) - x) = v.abv (σ (σ⁻¹ (x : K) - x)) :=
      (abv_apply_of_mem_decompSubgroup hσ_decomp _).symm
    rw [hinv_eq, map_sub]
    have hcancel : σ (σ⁻¹ (x : K)) = x := σ.apply_symm_apply x
    rw [hcancel, ← neg_sub, map_neg_eq_map]
    exact hσ x

lemma inertiaSubgroup_le_decompSubgroup (v : FinPlace K) :
    inertiaSubgroup v ≤ decompSubgroup v :=
  fun _ hσ => mem_decompSubgroup_of_abv_sub_lt_one hσ

lemma abv_apply_of_mem_inertiaSubgroup {v : FinPlace K} {σ : Gal(K/ℚ)}
    (hσ : σ ∈ inertiaSubgroup v) (x : K) : v.abv (σ x) = v.abv x :=
  abv_apply_of_mem_decompSubgroup (inertiaSubgroup_le_decompSubgroup v hσ) x

private lemma charP_of_prime_cast_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    {p : ℕ} (hp : p.Prime) (h0 : (p : R) = 0) : CharP R p := by
  constructor
  intro n
  constructor
  · intro hn
    by_contra hndvd
    have hcop : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    have hbez := Nat.gcd_eq_gcd_ab n p
    rw [hcop.gcd_eq_one] at hbez
    have h1 : (1 : R) = 0 := by
      have hc := congrArg (Int.cast (R := R)) hbez
      push_cast at hc
      rw [hn, h0] at hc
      simp at hc
    exact one_ne_zero h1
  · rintro ⟨m, rfl⟩
    push_cast
    rw [h0, zero_mul]

lemma charP_residueField (v : FinPlace K) : CharP (𝓞 K ⧸ v.asIdeal) v.resPrime.val := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  refine charP_of_prime_cast_eq_zero v.resPrime.property ?_
  rw [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
  exact v.resPrime_mem

lemma natCard_residueField (v : FinPlace K) :
    Nat.card (𝓞 K ⧸ v.asIdeal) = v.resPrime.val ^ v.f := by
  have h1 : Ideal.absNorm v.asIdeal = Submodule.cardQuot v.asIdeal := Ideal.absNorm_apply _
  rw [← v.absNorm_eq, h1]
  rfl

lemma finite_residueField (v : FinPlace K) : Finite (𝓞 K ⧸ v.asIdeal) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [natCard_residueField]
  exact pow_ne_zero _ v.resPrime.property.ne_zero

lemma natCard_decompSubgroup [IsGalois ℚ K] (v : FinPlace K) :
    Nat.card (decompSubgroup v) = v.e * v.f := by
  set p := v.resPrime.val
  have : Fact p.Prime := ⟨v.resPrime.property⟩
  have hG_gal : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  have hact_mem : ∀ (σ : Gal(K/ℚ)) (w : FinPlace K), w ∈ pPlaces K p →
      w.comap σ.symm.toRingHom ∈ pPlaces K p := fun σ w hw => by
    rw [mem_pPlaces] at hw ⊢
    rw [FinPlace.resPrime_comap]
    exact hw
  have htrans : ∀ w ∈ pPlaces K p, ∃ σ : Gal(K/ℚ), v.comap σ.symm.toRingHom = w := by
    intro w hw
    have hw_p : w.resPrime.val = p := mem_pPlaces.mp hw
    have hv_under : v.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := v.under_int
    have hw_under : w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
      rw [w.under_int, hw_p]
    have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hv_under.symm⟩
    have : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hw_under.symm⟩
    obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)})
      v.asIdeal w.asIdeal Gal(K/ℚ)
    refine ⟨σ, ?_⟩
    apply IsDedekindDomain.HeightOneSpectrum.ext
    apply Ideal.ext
    intro x
    rw [FinPlace.mem_comap_asIdeal, ← hσ]
    have hsmul_eq : σ • v.asIdeal = Ideal.map (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) σ) v.asIdeal := rfl
    rw [hsmul_eq]
    constructor
    · intro hx
      have h1 := Ideal.mem_map_of_mem (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) σ) hx
      have hcancel : MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) σ
          (RingOfIntegers.mapRingHom σ.symm.toRingHom x) = x := by
        apply Subtype.ext
        exact σ.apply_symm_apply (x : K)
      rwa [hcancel] at h1
    · intro hx
      have hle : Ideal.map (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) σ) v.asIdeal ≤
          Ideal.comap (RingOfIntegers.mapRingHom σ.symm.toRingHom) v.asIdeal := by
        rw [Ideal.map_le_iff_le_comap]
        intro y hy
        change RingOfIntegers.mapRingHom σ.symm.toRingHom
          (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) σ y) ∈ v.asIdeal
        have hcancel : RingOfIntegers.mapRingHom σ.symm.toRingHom
            (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) σ y) = y := by
          apply Subtype.ext
          exact σ.symm_apply_apply (y : K)
        rwa [hcancel]
      exact hle hx
  let φ : Gal(K/ℚ) → FinPlace K := fun σ => v.comap σ.symm.toRingHom
  have hfiber_card : ∀ w ∈ pPlaces K p,
      ((Finset.univ : Finset Gal(K/ℚ)).filter (fun σ => φ σ = w)).card =
        Nat.card (decompSubgroup v) := by
    intro w hw
    obtain ⟨σ₀, hσ₀⟩ := htrans w hw
    have hbij : ((Finset.univ : Finset Gal(K/ℚ)).filter (fun σ => φ σ = w)).card =
        ((Finset.univ : Finset Gal(K/ℚ)).filter (fun τ => τ ∈ decompSubgroup v)).card := by
      refine Finset.card_bij (fun σ _ => σ⁻¹ * σ₀) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        change v.comap (σ⁻¹ * σ₀).toRingHom = v
        have hcomp : (σ⁻¹ * σ₀).toRingHom = σ.symm.toRingHom.comp σ₀.toRingHom := rfl
        rw [hcomp, FinPlace.comap_comp]
        change (φ σ).comap σ₀.toRingHom = v
        rw [hσ, ← hσ₀, ← FinPlace.comap_comp]
        have hid : σ₀.symm.toRingHom.comp σ₀.toRingHom = RingHom.id K := by ext x; simp
        rw [hid, FinPlace.comap_id]
      · intro σ₁ _ σ₂ _ h
        have h' := mul_right_cancel h
        exact inv_injective h'
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        refine ⟨σ₀ * τ⁻¹, ?_, by group⟩
        change v.comap (σ₀ * τ⁻¹).symm.toRingHom = w
        have hcomp : (σ₀ * τ⁻¹).symm.toRingHom = τ.toRingHom.comp σ₀.symm.toRingHom := by
          ext x
          change (σ₀ * τ⁻¹)⁻¹ x = (τ * σ₀⁻¹) x
          rw [mul_inv_rev, inv_inv]
        rw [hcomp, FinPlace.comap_comp, hτ]
        exact hσ₀
    rw [hbij, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  have hsum_gal : Fintype.card Gal(K/ℚ) = (pPlaces K p).card * Nat.card (decompSubgroup v) := by
    have hpart : (Finset.univ : Finset Gal(K/ℚ)).card =
        ∑ w ∈ pPlaces K p, ((Finset.univ : Finset Gal(K/ℚ)).filter (fun σ => φ σ = w)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext σ
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        exact ⟨φ σ, hact_mem σ v (mem_pPlaces.mpr rfl), rfl⟩
      · intro w₁ _ w₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    calc Fintype.card Gal(K/ℚ) = (Finset.univ : Finset Gal(K/ℚ)).card := rfl
      _ = ∑ w ∈ pPlaces K p, ((Finset.univ : Finset Gal(K/ℚ)).filter (fun σ => φ σ = w)).card := hpart
      _ = ∑ _w ∈ pPlaces K p, Nat.card (decompSubgroup v) := Finset.sum_congr rfl hfiber_card
      _ = (pPlaces K p).card * Nat.card (decompSubgroup v) := by simp
  have hdeg_eq : ∀ w ∈ pPlaces K p, w.deg = v.deg := by
    intro w hw
    obtain ⟨σ, rfl⟩ := htrans w hw
    have h1 := Place.deg_smul σ v.place
    have h2 : σ • v.place = (v.comap σ.symm.toRingHom).place := rfl
    rw [h2] at h1
    simpa [Place.deg_fin] using h1
  have hsum_deg : Module.finrank ℚ K = (pPlaces K p).card * v.deg := by
    have hsum1 : ∑ w ∈ pPlaces K p, w.place.weight = 1 := sum_weight_pPlaces p
    have hfin_pos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
    have hreal : ((pPlaces K p).card * v.deg : ℝ) = (Module.finrank ℚ K : ℝ) := by
      have h2 : ∑ w ∈ pPlaces K p, (w.deg : ℝ) / (Module.finrank ℚ K : ℝ) = 1 := by
        simpa [Place.weight, Place.deg_fin] using hsum1
      rw [← Finset.sum_div, div_eq_one_iff_eq hfin_pos.ne'] at h2
      calc ((pPlaces K p).card * v.deg : ℝ)
          = ∑ _w ∈ pPlaces K p, (v.deg : ℝ) := by simp
        _ = ∑ w ∈ pPlaces K p, (w.deg : ℝ) :=
            Finset.sum_congr rfl fun w hw => by rw [hdeg_eq w hw]
        _ = (Module.finrank ℚ K : ℝ) := h2
    exact_mod_cast hreal.symm
  have hgal_eq : Fintype.card Gal(K/ℚ) = Module.finrank ℚ K := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hpos : 0 < (pPlaces K p).card := Finset.Nonempty.card_pos (pPlaces_nonempty K p)
  have hmul : (pPlaces K p).card * Nat.card (decompSubgroup v) = (pPlaces K p).card * v.deg := by
    rw [← hsum_gal, hgal_eq, hsum_deg]
  exact Nat.eq_of_mul_eq_mul_left hpos hmul

lemma inertia_ramification_facts [IsGalois ℚ K] (v : FinPlace K) :
    let L₀ := IntermediateField.fixedField (inertiaSubgroup v)
    letI : NumberField L₀ := {}
    let v₀ := v.comap (algebraMap L₀ K)
    Nat.card (inertiaSubgroup v) = v.e ∧
      v.relF (algebraMap L₀ K) = 1 ∧
      v.relE (algebraMap L₀ K) = v.e ∧
      v₀.e = 1 ∧
      (∀ w : FinPlace K, w.comap (algebraMap L₀ K) = v₀ → w = v) ∧
      (∀ x : 𝓞 K, ∃ a : 𝓞 L₀, x - RingOfIntegers.mapRingHom (algebraMap L₀ K) a ∈ v.asIdeal) := by
  intro L₀ v₀
  set I := inertiaSubgroup v
  set p := v.resPrime.val
  have hp : p.Prime := v.resPrime.property
  have : Fact p.Prime := ⟨hp⟩
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : v₀.asIdeal.IsMaximal := v₀.isMaximal
  let : Algebra (𝓞 L₀) (𝓞 K) := (RingOfIntegers.mapRingHom (algebraMap L₀ K)).toAlgebra
  have : IsScalarTower ℤ (𝓞 L₀) (𝓞 K) := IsScalarTower.of_algebraMap_eq fun n => by
    apply Subtype.ext; simp
  have : IsScalarTower (𝓞 L₀) L₀ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (𝓞 L₀) (𝓞 K) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (𝓞 L₀) (𝓞 K) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Algebra.IsIntegral (𝓞 L₀) (𝓞 K) := Algebra.IsIntegral.of_finite (𝓞 L₀) (𝓞 K)
  have : SMulDistribClass Gal(K/L₀) (𝓞 K) K := ⟨fun σ a x => by
    change σ ((a : K) * x) = σ (a : K) * σ x
    exact map_mul σ _ _⟩
  have : IsGaloisGroup Gal(K/L₀) (𝓞 L₀) (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing Gal(K/L₀) (𝓞 L₀) (𝓞 K) L₀ K
  let toGalQ : Gal(K/L₀) →* Gal(K/ℚ) := {
    toFun := fun σ => {
      toRingEquiv := σ.toRingEquiv
      commutes' := fun q => σ.commutes (algebraMap ℚ L₀ q)
    }
    map_one' := by ext x; rfl
    map_mul' := fun σ τ => by ext x; rfl
  }
  have htoGalQ_mem : ∀ σ : Gal(K/L₀), toGalQ σ ∈ I := fun σ => by
    have hfix : toGalQ σ ∈ L₀.fixingSubgroup := fun x => σ.commutes x
    rwa [IntermediateField.fixingSubgroup_fixedField] at hfix
  have htoGalQ_abv : ∀ (σ : Gal(K/L₀)) (x : 𝓞 K), v.abv (σ x - x) < 1 := fun σ x =>
    htoGalQ_mem σ x
  have huniq : ∀ w : FinPlace K, w.comap (algebraMap L₀ K) = v₀ → w = v := by
    intro w hw
    have : v.asIdeal.LiesOver v₀.asIdeal := FinPlace.liesOver_iff.mpr rfl
    have : w.asIdeal.LiesOver v₀.asIdeal := FinPlace.liesOver_iff.mpr hw
    obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v₀.asIdeal v.asIdeal w.asIdeal Gal(K/L₀)
    apply IsDedekindDomain.HeightOneSpectrum.ext
    rw [← hσ]
    apply Ideal.ext
    intro x
    have hmem : ∀ y : 𝓞 K, σ • y ∈ v.asIdeal ↔ y ∈ v.asIdeal := fun y =>
      mem_asIdeal_smul_iff_of_mem_decompSubgroup
        (inertiaSubgroup_le_decompSubgroup v (htoGalQ_mem σ)) y
    have hsmul_eq : σ • v.asIdeal =
        Ideal.map (MulSemiringAction.toRingHom Gal(K/L₀) (𝓞 K) σ) v.asIdeal := rfl
    rw [hsmul_eq]
    constructor
    · intro hx
      have hle : Ideal.map (MulSemiringAction.toRingHom Gal(K/L₀) (𝓞 K) σ) v.asIdeal ≤ v.asIdeal := by
        rw [Ideal.map_le_iff_le_comap]
        intro y hy
        exact (hmem y).mpr hy
      exact hle hx
    · intro hx
      have h1 := Ideal.mem_map_of_mem (MulSemiringAction.toRingHom Gal(K/L₀) (𝓞 K) σ)
        ((hmem (σ⁻¹ • x)).mp (by rwa [smul_inv_smul]))
      simpa using h1
  have hrelF_and_surj : v.relF (algebraMap L₀ K) = 1 ∧
      ∀ x : 𝓞 K, ∃ a : 𝓞 L₀, x - RingOfIntegers.mapRingHom (algebraMap L₀ K) a ∈ v.asIdeal := by
    have : CharP (𝓞 K ⧸ v.asIdeal) p := charP_residueField v
    have : CharP (𝓞 L₀ ⧸ v₀.asIdeal) p := by
      have hp0 : v₀.resPrime.val = p :=
        congrArg Subtype.val (FinPlace.resPrime_comap (algebraMap L₀ K) v)
      rw [← hp0]
      exact charP_residueField v₀
    let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    let : Field (𝓞 L₀ ⧸ v₀.asIdeal) := Ideal.Quotient.field v₀.asIdeal
    have : Finite (𝓞 L₀ ⧸ v₀.asIdeal) := finite_residueField v₀
    have : v.asIdeal.LiesOver v₀.asIdeal := FinPlace.liesOver_iff.mpr rfl
    let ι : (𝓞 L₀ ⧸ v₀.asIdeal) →+* (𝓞 K ⧸ v.asIdeal) :=
      Ideal.quotientMap v.asIdeal (algebraMap (𝓞 L₀) (𝓞 K)) (le_of_eq rfl)
    have hι_surj : Function.Surjective ι := by
      intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      let P_OK : Polynomial (𝓞 K) :=
        ∏ σ : Gal(K/L₀), (Polynomial.X - Polynomial.C (σ • x))
      have hcoeff_mem : ∀ j : ℕ, (P_OK.coeff j : K) ∈ L₀ := by
        intro j
        have hfix : ∀ τ : Gal(K/L₀), τ (P_OK.coeff j : K) = (P_OK.coeff j : K) := by
          intro τ
          have hPmap : P_OK.map (RingOfIntegers.mapRingHom τ.toRingHom) = P_OK := by
            simp only [P_OK, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
              Polynomial.map_C]
            refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
            congr 2
          have hc := congrArg (fun f => f.coeff j) hPmap
          rw [Polynomial.coeff_map] at hc
          exact congrArg Subtype.val hc
        intro ⟨g, hg⟩
        have hg_fix : g ∈ L₀.fixingSubgroup := by
          rwa [IntermediateField.fixingSubgroup_fixedField]
        let τ : Gal(K/L₀) := IntermediateField.fixingSubgroupEquiv L₀ ⟨g, hg_fix⟩
        exact hfix τ
      let coeffOL0 : ℕ → 𝓞 L₀ := fun j =>
        ⟨⟨(P_OK.coeff j : K), hcoeff_mem j⟩,
          IsIntegral.tower_bot (algebraMap L₀ K).injective (by
            change IsIntegral ℤ ((P_OK.coeff j : 𝓞 K) : K)
            exact (P_OK.coeff j).2)⟩
      let P_OL0 : Polynomial (𝓞 L₀) :=
        ∑ j ∈ P_OK.support, Polynomial.monomial j (coeffOL0 j)
      have hP_map : P_OL0.map (algebraMap (𝓞 L₀) (𝓞 K)) = P_OK := by
        ext j
        rw [Polynomial.coeff_map]
        simp only [P_OL0, Polynomial.finsetSum_coeff]
        by_cases hj : j ∈ P_OK.support
        · rw [Finset.sum_eq_single j]
          · simp only [Polynomial.coeff_monomial, ↓reduceIte]; rfl
          · intro b _ hb; rw [Polynomial.coeff_monomial, ite_eq_right hb]
          · intro hnot; exact absurd hj hnot
        · rw [Finset.sum_eq_zero]
          · simp only [Polynomial.mem_support_iff, not_not] at hj; rw [hj, map_zero]
          · intro b hb
            have hne : b ≠ j := fun h => hj (h ▸ hb)
            rw [Polynomial.coeff_monomial, ite_eq_right hne]
      let mkV : 𝓞 K →+* (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.mk v.asIdeal
      let mkV0 : 𝓞 L₀ →+* (𝓞 L₀ ⧸ v₀.asIdeal) := Ideal.Quotient.mk v₀.asIdeal
      let xbar : 𝓞 K ⧸ v.asIdeal := mkV x
      let n : ℕ := Fintype.card Gal(K/L₀)
      have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨1⟩
      have hred_OK : P_OK.map mkV = (Polynomial.X - Polynomial.C xbar) ^ n := by
        simp only [P_OK, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        have hterm : ∀ σ : Gal(K/L₀), mkV (σ • x) = xbar := fun σ => by
          rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← v.abv_lt_one_iff]
          exact htoGalQ_abv σ x
        simp [hterm, n]
      have hred_comm : (P_OL0.map mkV0).map ι = (Polynomial.X - Polynomial.C xbar) ^ n := by
        rw [Polynomial.map_map]
        have hcomp : ι.comp mkV0 = mkV.comp (algebraMap (𝓞 L₀) (𝓞 K)) := by ext a; rfl
        rw [hcomp, ← Polynomial.map_map, hP_map, hred_OK]
      let a : ℕ := n.factorization p
      let m : ℕ := n / p ^ a
      have hfac : p ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn_pos.ne'
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => hndvd (hm0 ▸ dvd_zero p)
      have hpow_eq : (Polynomial.X - Polynomial.C xbar) ^ n =
          (Polynomial.X ^ p ^ a - Polynomial.C (xbar ^ p ^ a)) ^ m := by
        rw [← hfac, pow_mul]
        congr 1
        rw [sub_pow_char_pow (R := (𝓞 K ⧸ v.asIdeal)[X]) (p := p), map_pow]
      let idx : ℕ := p ^ a * (m - 1)
      have hcoeff_rhs : ((Polynomial.X ^ p ^ a - Polynomial.C (xbar ^ p ^ a)) ^ m).coeff idx =
          -(m : 𝓞 K ⧸ v.asIdeal) * xbar ^ p ^ a := by
        rw [sub_eq_add_neg, add_pow, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single (m - 1)]
        · have hsub : m - (m - 1) = 1 := by omega
          have hch : m.choose (m - 1) = m := by
            rw [← Nat.choose_symm (by omega : m - 1 ≤ m), hsub, Nat.choose_one_right]
          rw [hsub, pow_one, ← pow_mul, hch, ← map_neg, Polynomial.coeff_mul_natCast,
            Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_left rfl]
          ring
        · intro j hj hne
          rw [Finset.mem_range] at hj
          have hj_ne : idx ≠ p ^ a * j := fun h => hne (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) h.symm)
          rw [← pow_mul, ← map_neg, ← map_pow, Polynomial.coeff_mul_natCast, Polynomial.coeff_mul_C,
            Polynomial.coeff_X_pow, ite_eq_right hj_ne, zero_mul, zero_mul]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      have hm_ne0 : (m : 𝓞 L₀ ⧸ v₀.asIdeal) ≠ 0 := by
        intro h0; exact hndvd ((CharP.cast_eq_zero_iff (𝓞 L₀ ⧸ v₀.asIdeal) p m).mp h0)
      have hcoeff_eq : ι ((P_OL0.map mkV0).coeff idx) = -(m : 𝓞 K ⧸ v.asIdeal) * xbar ^ p ^ a := by
        rw [← Polynomial.coeff_map, hred_comm, hpow_eq, hcoeff_rhs]
      let c₀ : 𝓞 L₀ ⧸ v₀.asIdeal := -(m : 𝓞 L₀ ⧸ v₀.asIdeal)⁻¹ * (P_OL0.map mkV0).coeff idx
      have hc₀ : ι c₀ = xbar ^ p ^ a := by
        have hι_m : ι (m : 𝓞 L₀ ⧸ v₀.asIdeal) = (m : 𝓞 K ⧸ v.asIdeal) := map_natCast ι m
        have hι_m_ne : (m : 𝓞 K ⧸ v.asIdeal) ≠ 0 := by
          rw [← hι_m]; exact (map_ne_zero_iff ι ι.injective).mpr hm_ne0
        have h1 : ι c₀ = -(m : 𝓞 K ⧸ v.asIdeal)⁻¹ * (-(m : 𝓞 K ⧸ v.asIdeal) * xbar ^ p ^ a) := by
          simp only [c₀, map_mul, map_neg, map_inv₀, hι_m, hcoeff_eq]
        rw [h1]; field_simp [hι_m_ne]
      have hfrob_inj : Function.Injective (fun y : 𝓞 L₀ ⧸ v₀.asIdeal => y ^ p ^ a) := by
        intro y₁ y₂ h
        dsimp only at h
        have hsub : (y₁ - y₂) ^ p ^ a = 0 := by
          rw [sub_pow_char_pow (R := 𝓞 L₀ ⧸ v₀.asIdeal) (p := p), h, sub_self]
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
      obtain ⟨y, hy⟩ := Finite.surjective_of_injective hfrob_inj c₀
      dsimp only at hy
      refine ⟨y, ?_⟩
      have hpow_y : (ι y - xbar) ^ p ^ a = 0 := by
        rw [sub_pow_char_pow (R := 𝓞 K ⧸ v.asIdeal) (p := p), ← map_pow, hy, hc₀, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow_y)
    have hrelF1 : v.relF (algebraMap L₀ K) = 1 := by
      have hcard_eq : Nat.card (𝓞 L₀ ⧸ v₀.asIdeal) = Nat.card (𝓞 K ⧸ v.asIdeal) :=
        Nat.card_congr (Equiv.ofBijective ι ⟨ι.injective, hι_surj⟩)
      have habs_eq : v₀.asIdeal.absNorm = v.asIdeal.absNorm := by
        rw [Ideal.absNorm_apply, Ideal.absNorm_apply]; exact hcard_eq
      have hpow := FinPlace.absNorm_relF (i := algebraMap L₀ K) (w := v) rfl
      rw [← habs_eq] at hpow
      have hgt1 : 1 < v₀.asIdeal.absNorm := by
        rw [v₀.absNorm_eq]; exact one_lt_pow₀ v₀.resPrime.property.one_lt v₀.f_pos.ne'
      have hpow1 : v₀.asIdeal.absNorm ^ 1 = v₀.asIdeal.absNorm ^ v.relF (algebraMap L₀ K) := by
        simpa using hpow
      exact (Nat.pow_right_injective hgt1 hpow1).symm
    have hsurj : ∀ x : 𝓞 K, ∃ a : 𝓞 L₀, x - RingOfIntegers.mapRingHom (algebraMap L₀ K) a ∈ v.asIdeal := by
      intro x
      obtain ⟨z, hz⟩ := hι_surj (Ideal.Quotient.mk v.asIdeal x)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      refine ⟨a, ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact hz.symm
    exact ⟨hrelF1, hsurj⟩
  have hrelF : v.relF (algebraMap L₀ K) = 1 := hrelF_and_surj.1
  have hsurj_res : ∀ x : 𝓞 K, ∃ a : 𝓞 L₀,
      x - RingOfIntegers.mapRingHom (algebraMap L₀ K) a ∈ v.asIdeal := hrelF_and_surj.2
  have hrelE_eq_card : v.relE (algebraMap L₀ K) = Nat.card I := by
    have hsum := Place.sum_relDeg L₀ K v₀.place
    have hsub : ∀ w : Place.Above (algebraMap L₀ K) v₀.place, w.val = v.place := by
      rintro ⟨w, hw⟩
      cases w with
      | inf w' =>
        have hinf : Place.IsInf (v₀.place) := hw ▸ (Place.isInf_comap (algebraMap L₀ K) (Place.inf w')).mpr (by simp [Place.IsInf])
        exact absurd hinf (by simp [FinPlace.place, Place.IsInf])
      | fin w' =>
        have hcom : w'.comap (algebraMap L₀ K) = v₀ := Place.fin.inj hw
        exact congrArg Place.fin (huniq w' hcom)
    have hsum_single : ∑ w : Place.Above (algebraMap L₀ K) v₀.place,
        Place.relDeg (algebraMap L₀ K) w.val = Place.relDeg (algebraMap L₀ K) v.place := by
      rw [Finset.sum_eq_single (⟨v.place, rfl⟩ : Place.Above (algebraMap L₀ K) v₀.place)]
      · intro w _ hne; exact absurd (Subtype.ext (hsub w)) hne
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsum_single, FinPlace.relDeg_fin, hrelF, mul_one,
      IntermediateField.finrank_fixedField_eq_card I] at hsum
    exact hsum
  have hv_e_le : v.e ≤ Nat.card I := by
    let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have : CharP (𝓞 K ⧸ v.asIdeal) p := charP_residueField v
    have : Finite (𝓞 K ⧸ v.asIdeal) := finite_residueField v
    let : Algebra (ZMod p) (𝓞 K ⧸ v.asIdeal) := ZMod.algebra _ p
    let : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
    have hfin_kv : Module.finrank (ZMod p) (𝓞 K ⧸ v.asIdeal) = v.f := by
      have hcard1 : Fintype.card (𝓞 K ⧸ v.asIdeal) = p ^ v.f := by
        rw [← Nat.card_eq_fintype_card, natCard_residueField]
      have hcard2 := Module.card_eq_pow_finrank (K := ZMod p) (V := 𝓞 K ⧸ v.asIdeal)
      rw [ZMod.card p, hcard1] at hcard2
      exact (Nat.pow_right_injective hp.two_le hcard2).symm
    have hcard_aut_le : Nat.card ((𝓞 K ⧸ v.asIdeal) ≃ₐ[ZMod p] (𝓞 K ⧸ v.asIdeal)) ≤ v.f := by
      let kTop := IntermediateField.fixedField
        (⊤ : Subgroup ((𝓞 K ⧸ v.asIdeal) ≃ₐ[ZMod p] (𝓞 K ⧸ v.asIdeal)))
      have h1 : Module.finrank kTop (𝓞 K ⧸ v.asIdeal) =
          Nat.card (⊤ : Subgroup ((𝓞 K ⧸ v.asIdeal) ≃ₐ[ZMod p] (𝓞 K ⧸ v.asIdeal))) :=
        IntermediateField.finrank_fixedField_eq_card ⊤
      have h2 : Nat.card (⊤ : Subgroup ((𝓞 K ⧸ v.asIdeal) ≃ₐ[ZMod p] (𝓞 K ⧸ v.asIdeal))) =
          Nat.card ((𝓞 K ⧸ v.asIdeal) ≃ₐ[ZMod p] (𝓞 K ⧸ v.asIdeal)) :=
        Nat.card_congr Subgroup.topEquiv.toEquiv
      have h3 := Module.finrank_mul_finrank (ZMod p) kTop (𝓞 K ⧸ v.asIdeal)
      rw [h1, h2, hfin_kv] at h3
      have hpos : 0 < Module.finrank (ZMod p) kTop := Module.finrank_pos
      calc Nat.card ((𝓞 K ⧸ v.asIdeal) ≃ₐ[ZMod p] (𝓞 K ⧸ v.asIdeal))
          ≤ Module.finrank (ZMod p) kTop *
              Nat.card ((𝓞 K ⧸ v.asIdeal) ≃ₐ[ZMod p] (𝓞 K ⧸ v.asIdeal)) :=
            Nat.le_mul_of_pos_left _ hpos
        _ = v.f := h3
    let mkAut : decompSubgroup v → ((𝓞 K ⧸ v.asIdeal) ≃ₐ[ZMod p] (𝓞 K ⧸ v.asIdeal)) := fun σ =>
      let f : (𝓞 K ⧸ v.asIdeal) →+* (𝓞 K ⧸ v.asIdeal) :=
        Ideal.quotientMap v.asIdeal (RingOfIntegers.mapRingHom σ.1.toRingHom)
          (fun x hx => (mem_asIdeal_smul_iff_of_mem_decompSubgroup σ.2 x).mpr hx)
      let g : (𝓞 K ⧸ v.asIdeal) →+* (𝓞 K ⧸ v.asIdeal) :=
        Ideal.quotientMap v.asIdeal (RingOfIntegers.mapRingHom σ.1.symm.toRingHom)
          (fun x hx => (mem_asIdeal_smul_iff_of_mem_decompSubgroup (Subgroup.inv_mem _ σ.2) x).mpr hx)
      { toFun := f
        invFun := g
        left_inv := fun z => by
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Ideal.Quotient.mk v.asIdeal (RingOfIntegers.mapRingHom σ.1.symm.toRingHom
            (RingOfIntegers.mapRingHom σ.1.toRingHom x)) = Ideal.Quotient.mk v.asIdeal x
          congr 1; apply Subtype.ext; exact σ.1.symm_apply_apply (x : K)
        right_inv := fun z => by
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Ideal.Quotient.mk v.asIdeal (RingOfIntegers.mapRingHom σ.1.toRingHom
            (RingOfIntegers.mapRingHom σ.1.symm.toRingHom x)) = Ideal.Quotient.mk v.asIdeal x
          congr 1; apply Subtype.ext; exact σ.1.apply_symm_apply (x : K)
        map_mul' := map_mul f
        map_add' := map_add f
        commutes' := fun r => by
          obtain ⟨n, rfl⟩ := ZMod.intCast_surjective r
          simp only [map_intCast] }
    let ψ : decompSubgroup v →* ((𝓞 K ⧸ v.asIdeal) ≃ₐ[ZMod p] (𝓞 K ⧸ v.asIdeal)) := {
      toFun := mkAut
      map_one' := by ext z; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z; rfl
      map_mul' := fun σ τ => by ext z; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z; rfl
    }
    have hker_card : Nat.card ψ.ker = Nat.card I := by
      refine Nat.card_congr {
        toFun := fun x => ⟨x.1.1, fun y => by
          have h1 : ψ x.1 (Ideal.Quotient.mk v.asIdeal y) = Ideal.Quotient.mk v.asIdeal y := by
            have := x.2
            rw [MonoidHom.mem_ker] at this
            rw [this, AlgEquiv.one_apply]
          change Ideal.Quotient.mk v.asIdeal (x.1.1 • y) = Ideal.Quotient.mk v.asIdeal y at h1
          rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← v.abv_lt_one_iff] at h1
          exact h1⟩
        invFun := fun y => ⟨⟨y.1, inertiaSubgroup_le_decompSubgroup v y.2⟩, by
          rw [MonoidHom.mem_ker]
          ext z
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Ideal.Quotient.mk v.asIdeal (y.1 • x) = Ideal.Quotient.mk v.asIdeal x
          rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← v.abv_lt_one_iff]
          exact y.2 x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
    have hdecomp_eq : Nat.card (decompSubgroup v) = Nat.card ψ.ker * Nat.card ψ.range := by
      have hlag := Subgroup.card_mul_index ψ.ker
      have hidx : ψ.ker.index = Nat.card ψ.range := by
        rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv]
      rw [← hidx]
      exact hlag.symm
    have hrange_le : Nat.card ψ.range ≤ v.f :=
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hcard_aut_le
    have hmul_le : v.e * v.f ≤ Nat.card I * v.f := by
      calc v.e * v.f = Nat.card (decompSubgroup v) := (natCard_decompSubgroup v).symm
        _ = Nat.card I * Nat.card ψ.range := by rw [hdecomp_eq, hker_card]
        _ ≤ Nat.card I * v.f := Nat.mul_le_mul_left _ hrange_le
    exact Nat.le_of_mul_le_mul_right hmul_le v.f_pos
  have he_tower : v.e = v₀.e * Nat.card I := by
    rw [← hrelE_eq_card]
    exact FinPlace.e_eq (i := algebraMap L₀ K) rfl
  have hv0_e : v₀.e = 1 := by
    have hposI : 0 < Nat.card I := Nat.card_pos_iff.mpr ⟨⟨1, Subgroup.one_mem _⟩, inferInstance⟩
    have hle1 : v₀.e ≤ 1 := by
      have : v₀.e * Nat.card I ≤ 1 * Nat.card I := by simpa [he_tower] using hv_e_le
      exact Nat.le_of_mul_le_mul_right this hposI
    have hge1 : 1 ≤ v₀.e := v₀.e_pos
    omega
  have hcard_eq : Nat.card I = v.e := by
    rw [he_tower, hv0_e, one_mul]
  exact ⟨hcard_eq, hrelF, hrelE_eq_card.trans hcard_eq, hv0_e, huniq, hsurj_res⟩

lemma inertiaSubgroup_eq_bot_of_not_dvd_discr [IsGalois ℚ K] {v : FinPlace K}
    (hndvd : ¬ (v.resPrime.val : ℤ) ∣ NumberField.discr K) :
    inertiaSubgroup v = ⊥ := by
  have hcard := (inertia_ramification_facts v).1
  have hnot_dvd_diff : ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 K) := by
    intro hdvd
    have hnorm_dvd : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm (differentIdeal ℤ (𝓞 K)) :=
      map_dvd Ideal.absNorm hdvd
    rw [v.absNorm_eq, NumberField.absNorm_differentIdeal K (𝓞 K)] at hnorm_dvd
    have hp_dvd : v.resPrime.val ∣ (NumberField.discr K).natAbs :=
      (dvd_pow_self _ v.f_pos.ne').trans hnorm_dvd
    exact hndvd (Int.natCast_dvd.mpr hp_dvd)
  have : Algebra.IsUnramifiedAt ℤ v.asIdeal := not_dvd_differentIdeal_iff.mp hnot_dvd_diff
  have he1 : v.e = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  rw [he1] at hcard
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  have : Subsingleton (inertiaSubgroup v) := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact congrArg Subtype.val (Subsingleton.elim (⟨σ, hσ⟩ : inertiaSubgroup v) 1)

/-- Choice of an integral uniformizer `ϖ ∈ v.asIdeal \ v.asIdeal ^ 2`. -/
def uniformizer (v : FinPlace K) : 𝓞 K :=
  Classical.choose <| SetLike.exists_of_lt <|
    Ideal.pow_lt_self v.asIdeal v.ne_bot v.isMaximal.ne_top 2 le_rfl

lemma uniformizer_mem (v : FinPlace K) : uniformizer v ∈ v.asIdeal :=
  (Classical.choose_spec <| SetLike.exists_of_lt <|
    Ideal.pow_lt_self v.asIdeal v.ne_bot v.isMaximal.ne_top 2 le_rfl).1

lemma uniformizer_not_mem_sq (v : FinPlace K) : uniformizer v ∉ v.asIdeal ^ 2 :=
  (Classical.choose_spec <| SetLike.exists_of_lt <|
    Ideal.pow_lt_self v.asIdeal v.ne_bot v.isMaximal.ne_top 2 le_rfl).2

lemma uniformizer_ne_zero (v : FinPlace K) : uniformizer v ≠ 0 := fun h =>
  uniformizer_not_mem_sq v (h ▸ Ideal.zero_mem _)

lemma abv_uniformizer (v : FinPlace K) :
    v.abv (uniformizer v : K) = v.step ^ (-1 : ℤ) := by
  have hne : (uniformizer v : K) ≠ 0 := by exact_mod_cast uniformizer_ne_zero v
  rw [v.abv_eq_step hne]
  set n : ℤ := WithZero.log (v.valuation K (uniformizer v : K))
  have hle1 : v.step ^ n ≤ v.step ^ (-1 : ℤ) := by
    rw [← v.abv_eq_step hne]
    simpa using (v.mem_pow_iff (uniformizer v) 1).mp (by simpa using uniformizer_mem v)
  have hgt2 : ¬ v.step ^ n ≤ v.step ^ (-2 : ℤ) := by
    rw [← v.abv_eq_step hne]
    simpa using mt (v.mem_pow_iff (uniformizer v) 2).mpr (uniformizer_not_mem_sq v)
  have hn_le : n ≤ -1 := (zpow_le_zpow_iff_right₀ v.one_lt_step).mp hle1
  have hn_gt : -2 < n := lt_of_not_ge (mt (zpow_le_zpow_iff_right₀ v.one_lt_step).mpr hgt2)
  have hn : n = -1 := by omega
  rw [hn]

lemma multiplicity_span_uniformizer (v : FinPlace K) :
    multiplicity v.asIdeal (Ideal.span {uniformizer v}) = 1 := by
  have hval := v.intValuation_eq_exp_neg_multiplicity (uniformizer_ne_zero v)
  have habv := abv_uniformizer v
  rw [v.abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, hval] at habv
  have hinj := WithZero.exp_injective habv
  omega

/-- Equal-frequency ramification contact weight at place `v`:
`c_v(σ) = -log |ϖ - σ ϖ|_v` for `σ ∈ I_v \ {1}`, else `0`. -/
def placeContactWeight (v : FinPlace K) (σ : Gal(K/ℚ)) : ℝ :=
  if σ ∈ inertiaSubgroup v ∧ σ ≠ 1 then
    -Real.log (v.abv ((uniformizer v : K) - σ (uniformizer v : K)))
  else 0

lemma placeContactWeight_nonneg (v : FinPlace K) (σ : Gal(K/ℚ)) :
    0 ≤ placeContactWeight v σ := by
  unfold placeContactWeight
  split_ifs with h
  · have hle : v.abv ((uniformizer v : K) - σ (uniformizer v : K)) ≤ 1 := by
      have h1 := v.abv_le_one (uniformizer v)
      have h2 := v.abv_le_one (σ • uniformizer v)
      rw [sub_eq_add_neg]
      have hsub := v.isNonarchimedean (uniformizer v : K) (-(σ (uniformizer v : K)))
      rw [map_neg_eq_map] at hsub
      exact hsub.trans (max_le h1 h2)
    have hpos : 0 ≤ v.abv ((uniformizer v : K) - σ (uniformizer v : K)) := v.abv.nonneg _
    by_cases h0 : v.abv ((uniformizer v : K) - σ (uniformizer v : K)) = 0
    · rw [h0, Real.log_zero, neg_zero]
    · exact neg_nonneg.mpr (Real.log_nonpos hpos hle)
  · exact le_rfl

lemma placeContactWeight_symm (v : FinPlace K) (σ : Gal(K/ℚ)) :
    placeContactWeight v σ⁻¹ = placeContactWeight v σ := by
  unfold placeContactWeight
  have hiff : (σ⁻¹ ∈ inertiaSubgroup v ∧ σ⁻¹ ≠ 1) ↔ (σ ∈ inertiaSubgroup v ∧ σ ≠ 1) := by
    simp
  by_cases h : σ ∈ inertiaSubgroup v ∧ σ ≠ 1
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    congr 2
    calc v.abv ((uniformizer v : K) - σ⁻¹ (uniformizer v : K))
        = v.abv (σ ((uniformizer v : K) - σ⁻¹ (uniformizer v : K))) :=
          (abv_apply_of_mem_inertiaSubgroup h.1 _).symm
      _ = v.abv (σ (uniformizer v : K) - (uniformizer v : K)) := by
          rw [map_sub]
          have hc : σ (σ⁻¹ (uniformizer v : K)) = (uniformizer v : K) := σ.apply_symm_apply _
          rw [hc]
      _ = v.abv ((uniformizer v : K) - σ (uniformizer v : K)) := by
          rw [← neg_sub, map_neg_eq_map]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

lemma placeContactWeight_outside (v : FinPlace K) (σ : Gal(K/ℚ))
    (hσ : σ ∉ inertiaSubgroup v ∨ σ = 1) : placeContactWeight v σ = 0 := by
  unfold placeContactWeight
  refine ite_eq_right ?_
  rintro ⟨hm, hne⟩
  rcases hσ with hnot | rfl
  · exact hnot hm
  · exact hne rfl

/-- Exact local different identity (Neukirch Prop. III.2.4):
`∑_{σ : Gal(K/ℚ)} placeContactWeight v σ = m_v(𝒟_{K/ℚ}) * log (v.step)`. -/
theorem sum_placeContactWeight_eq_multiplicity_mul_log_step [IsGalois ℚ K] (v : FinPlace K) :
    ∑ σ : Gal(K/ℚ), placeContactWeight v σ =
      (multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K)) : ℝ) * Real.log v.step := by
  set I := inertiaSubgroup v
  let L₀ := IntermediateField.fixedField I
  have : NumberField L₀ := {}
  let v₀ := v.comap (algebraMap L₀ K)
  obtain ⟨hcard_I, hrelF, hrelE, hv0_e, huniq, hsurj_res⟩ := inertia_ramification_facts v
  let : Algebra (𝓞 L₀) (𝓞 K) := (RingOfIntegers.mapRingHom (algebraMap L₀ K)).toAlgebra
  have : IsScalarTower ℤ (𝓞 L₀) (𝓞 K) := IsScalarTower.of_algebraMap_eq fun n => by
    apply Subtype.ext; simp
  have : IsScalarTower (𝓞 L₀) L₀ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (𝓞 L₀) (𝓞 K) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (𝓞 L₀) (𝓞 K) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Algebra.IsIntegral (𝓞 L₀) (𝓞 K) := Algebra.IsIntegral.of_finite (𝓞 L₀) (𝓞 K)
  have : IsIntegralClosure (𝓞 K) (𝓞 L₀) K := {
    algebraMap_injective := RingOfIntegers.coe_injective
    isIntegral_iff := fun {x} =>
      ⟨fun hx => ⟨⟨x, isIntegral_trans (R := ℤ) (A := 𝓞 L₀) x hx⟩, rfl⟩,
       fun ⟨y, hy⟩ => hy ▸ y.2.tower_top⟩
  }
  have : v.asIdeal.LiesOver v₀.asIdeal := FinPlace.liesOver_iff.mpr rfl
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : v₀.asIdeal.IsMaximal := v₀.isMaximal
  have hv0_ndvd : ¬ v₀.asIdeal ∣ differentIdeal ℤ (𝓞 L₀) := by
    set Ip : Ideal (𝓞 L₀) := Ideal.map (algebraMap ℤ (𝓞 L₀)) (v₀.asIdeal.under ℤ)
    have hIp_ne : Ip ≠ ⊥ := by
      apply Ideal.map_ne_bot_of_ne_bot
      rw [v₀.under_int]
      simpa using v₀.resPrime.property.ne_zero
    have hcount1 : Multiset.count v₀.asIdeal (UniqueFactorizationMonoid.normalizedFactors Ip) = 1 := by
      rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (v₀.asIdeal.under ℤ)
        v₀.asIdeal hIp_ne]
      exact hv0_e
    have hv0_mem_fac : v₀.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors Ip := by
      rw [← Multiset.count_pos, hcount1]; exact Nat.one_pos
    let Q : Ideal (𝓞 L₀) := ((UniqueFactorizationMonoid.normalizedFactors Ip).erase v₀.asIdeal).prod
    have hmul : v₀.asIdeal * Q = Ip := by
      rw [← Multiset.prod_cons, Multiset.cons_erase hv0_mem_fac,
        Ideal.prod_normalizedFactors_eq_self hIp_ne]
    have hnot_dvd_Q : ¬ v₀.asIdeal ∣ Q := by
      intro hdvd
      have hQ_ne : Q ≠ ⊥ := fun h0 => hIp_ne (by rw [← hmul, h0, Ideal.mul_bot])
      have hnorm : normalize v₀.asIdeal = v₀.asIdeal := normalize_eq _
      have hprime : Prime v₀.asIdeal := Ideal.prime_of_isPrime v₀.ne_bot v₀.isPrime
      have hirr : Irreducible v₀.asIdeal := hprime.irreducible
      have hfm : FiniteMultiplicity v₀.asIdeal Q := FiniteMultiplicity.of_prime_left hprime hQ_ne
      have hpos : 0 < Multiset.count v₀.asIdeal (UniqueFactorizationMonoid.normalizedFactors Q) := by
        rw [← hnorm, ← UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hirr hQ_ne]
        exact multiplicity_pos_of_dvd hdvd hfm
      have hfac_Ip : UniqueFactorizationMonoid.normalizedFactors Ip =
          v₀.asIdeal ::ₘ UniqueFactorizationMonoid.normalizedFactors Q := by
        rw [← hmul, UniqueFactorizationMonoid.normalizedFactors_mul v₀.ne_bot hQ_ne,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hirr, hnorm,
          Multiset.singleton_add]
      rw [hfac_Ip, Multiset.count_cons_self] at hcount1
      omega
    have hcop : IsCoprime v₀.asIdeal Q := by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_cases htop : v₀.asIdeal ⊔ Q = ⊤
      · exact htop
      · exfalso
        have heq : v₀.asIdeal = v₀.asIdeal ⊔ Q := v₀.isMaximal.eq_of_le htop le_sup_left
        exact hnot_dvd_Q (Ideal.dvd_iff_le.mpr (le_sup_right.trans heq.symm.le))
    have : (v₀.asIdeal.under ℤ).IsMaximal := by
      rw [v₀.under_int]
      exact PrincipalIdealRing.isMaximal_of_irreducible
        (Int.prime_iff_natAbs_prime.mpr (by simpa using v₀.resPrime.property)).irreducible
    have : Finite (ℤ ⧸ v₀.asIdeal.under ℤ) := by
      rw [v₀.under_int]
      have hcard : Nat.card (ℤ ⧸ Ideal.span {(v₀.resPrime.val : ℤ)}) = v₀.resPrime.val := by
        rw [Nat.card_congr (Int.quotientSpanNatEquivZMod v₀.resPrime.val).toEquiv, Nat.card_zmod]
      exact Nat.finite_of_card_ne_zero (hcard.symm ▸ v₀.resPrime.property.ne_zero)
    exact not_dvd_differentIdeal_of_isCoprime ℤ v₀.asIdeal Q hcop hmul
  have hmult_tower : multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K)) =
      multiplicity v.asIdeal (differentIdeal (𝓞 L₀) (𝓞 K)) := by
    have hdiff_eq := differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 L₀) (𝓞 K)
    set D_rel := differentIdeal (𝓞 L₀) (𝓞 K)
    set D_bot := Ideal.map (algebraMap (𝓞 L₀) (𝓞 K)) (differentIdeal ℤ (𝓞 L₀))
    have hD_rel_ne : D_rel ≠ ⊥ := differentIdeal_ne_bot
    have hD_bot_ne : D_bot ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot differentIdeal_ne_bot
    have hndvd_bot : ¬ v.asIdeal ∣ D_bot := by
      intro hdvd
      apply hv0_ndvd
      rw [Ideal.dvd_iff_le] at hdvd ⊢
      intro x hx
      have hx' : algebraMap (𝓞 L₀) (𝓞 K) x ∈ v.asIdeal := hdvd (Ideal.mem_map_of_mem _ hx)
      exact hx'
    have hirr : Irreducible v.asIdeal :=
      (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
    rw [hdiff_eq,
      UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hirr (mul_ne_zero hD_rel_ne hD_bot_ne),
      UniqueFactorizationMonoid.normalizedFactors_mul hD_rel_ne hD_bot_ne,
      Multiset.count_add,
      ← UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hirr hD_rel_ne,
      ← UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hirr hD_bot_ne,
      multiplicity_eq_zero_of_not_dvd hndvd_bot, add_zero]
  set ϖ := uniformizer v
  have hϖ_top : IntermediateField.adjoin L₀ {(ϖ : K)} = ⊤ := by
    set F := IntermediateField.adjoin L₀ {(ϖ : K)}
    have : NumberField F := {}
    let vF := v.comap (algebraMap F K)
    have hvF_relE : v.relE (algebraMap F K) = 1 := by
      have hϖ_mem : (ϖ : K) ∈ F := IntermediateField.mem_adjoin_simple_self L₀ (ϖ : K)
      let ϖF : F := ⟨(ϖ : K), hϖ_mem⟩
      have hϖF_ne : ϖF ≠ 0 := fun h =>
        uniformizer_ne_zero v (Subtype.ext (show (ϖ : K) = 0 from congrArg Subtype.val h))
      have habv_eq : vF.abv ϖF = v.abv (ϖ : K) := FinPlace.abv_comap (algebraMap F K) v ϖF
      rw [abv_uniformizer v, vF.abv_eq_step hϖF_ne] at habv_eq
      set m : ℤ := WithZero.log (vF.valuation F ϖF)
      have hstep : vF.step = v.step ^ v.relE (algebraMap F K) :=
        (FinPlace.step_pow_relE (i := algebraMap F K) rfl).symm
      rw [hstep, ← zpow_natCast, ← zpow_mul] at habv_eq
      have heq_exp : (v.relE (algebraMap F K) : ℤ) * m = -1 :=
        (zpow_right_injective₀ v.step_pos v.one_lt_step.ne') habv_eq
      have hdvd1 : (v.relE (algebraMap F K) : ℤ) ∣ (-1 : ℤ) := ⟨m, heq_exp.symm⟩
      have hdvd1_nat : v.relE (algebraMap F K) ∣ 1 := by
        simpa using Int.natCast_dvd.mp (dvd_neg.mp hdvd1)
      exact Nat.eq_one_of_dvd_one hdvd1_nat
    have hvF_relF : v.relF (algebraMap F K) = 1 := by
      have hcomp := FinPlace.relF_comp (algebraMap L₀ F) (algebraMap F K) v
      have hcomp_eq : (algebraMap F K).comp (algebraMap L₀ F) = algebraMap L₀ K := rfl
      rw [hcomp_eq, hrelF] at hcomp
      exact Nat.eq_one_of_mul_eq_one_left hcomp.symm
    have huniqF : ∀ w : FinPlace K, w.comap (algebraMap F K) = vF → w = v := fun w hw => by
      apply huniq w
      have hcomp_eq : (algebraMap F K).comp (algebraMap L₀ F) = algebraMap L₀ K := rfl
      rw [← hcomp_eq, FinPlace.comap_comp, hw]
      exact (FinPlace.comap_comp (algebraMap L₀ F) (algebraMap F K) v).symm
    have hfin1 : Module.finrank F K = 1 := by
      have hsum := Place.sum_relDeg F K vF.place
      have hsub : ∀ w : Place.Above (algebraMap F K) vF.place, w.val = v.place := by
        rintro ⟨w, hw⟩
        cases w with
        | inf w' =>
          have hinf : Place.IsInf (vF.place) := hw ▸ (Place.isInf_comap (algebraMap F K) (Place.inf w')).mpr (by simp [Place.IsInf])
          exact absurd hinf (by simp [FinPlace.place, Place.IsInf])
        | fin w' =>
          exact congrArg Place.fin (huniqF w' (Place.fin.inj hw))
      have hsum_single : ∑ w : Place.Above (algebraMap F K) vF.place,
          Place.relDeg (algebraMap F K) w.val = Place.relDeg (algebraMap F K) v.place := by
        rw [Finset.sum_eq_single (⟨v.place, rfl⟩ : Place.Above (algebraMap F K) vF.place)]
        · intro w _ hne; exact absurd (Subtype.ext (hsub w)) hne
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hsum_single, FinPlace.relDeg_fin, hvF_relE, hvF_relF, mul_one] at hsum
      exact hsum.symm
    rw [eq_top_iff]
    intro x _
    have hle : Module.finrank L₀ F = Module.finrank L₀ K := by
      have hm := Module.finrank_mul_finrank L₀ F K
      rw [hfin1, mul_one] at hm
      exact hm
    have htop_sub : F.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq hle
    exact (SetLike.ext_iff.mp htop_sub x).mpr trivial
  have hndvd_cond : ¬ v.asIdeal ∣ conductor (𝓞 L₀) ϖ := by
    let N : Submodule (𝓞 L₀) (𝓞 K) := (Algebra.adjoin (𝓞 L₀) {ϖ}).toSubmodule
    have hcount_le_of_dvd : ∀ {A B : Ideal (𝓞 K)}, B ≠ ⊥ → A ∣ B → ∀ P,
        Multiset.count P (UniqueFactorizationMonoid.normalizedFactors A) ≤
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors B) := by
      rintro A B hB ⟨C, rfl⟩ P
      have hA : A ≠ ⊥ := left_ne_zero_of_mul hB
      have hC : C ≠ ⊥ := right_ne_zero_of_mul hB
      rw [UniqueFactorizationMonoid.normalizedFactors_mul hA hC, Multiset.count_add]
      exact Nat.le_add_right _ _
    have hspan_sup : ∀ j : ℕ, Ideal.span {ϖ ^ j} ⊔ v.asIdeal ^ (j + 1) = v.asIdeal ^ j := by
      intro j
      set J := Ideal.span {ϖ ^ j} ⊔ v.asIdeal ^ (j + 1)
      have hle : J ≤ v.asIdeal ^ j := by
        refine sup_le ?_ (Ideal.pow_le_pow_right (Nat.le_succ j))
        rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.pow_mem_pow (uniformizer_mem v) j
      have hJ_ne : J ≠ ⊥ := fun h0 =>
        pow_ne_zero (j + 1) v.ne_bot (le_bot_iff.mp (le_sup_right.trans h0.le))
      have hvj_ne : v.asIdeal ^ j ≠ ⊥ := pow_ne_zero j v.ne_bot
      have hv_irr : Irreducible v.asIdeal :=
        (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
      suffices hfac : UniqueFactorizationMonoid.normalizedFactors J =
          UniqueFactorizationMonoid.normalizedFactors (v.asIdeal ^ j) by
        rw [← Ideal.prod_normalizedFactors_eq_self hJ_ne,
          ← Ideal.prod_normalizedFactors_eq_self hvj_ne, hfac]
      ext P
      have hcount_ge : Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (v.asIdeal ^ j)) ≤
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) :=
        hcount_le_of_dvd hJ_ne (Ideal.dvd_iff_le.mpr hle) P
      have hcount_le : Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) ≤
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (v.asIdeal ^ j)) := by
        by_cases hPv : P = v.asIdeal
        · subst hPv
          have hspan_ne : Ideal.span {ϖ ^ j} ≠ ⊥ := by
            rw [ne_eq, Ideal.span_singleton_eq_bot]
            exact pow_ne_zero j (uniformizer_ne_zero v)
          have hle_span := hcount_le_of_dvd (A := J) hspan_ne (Ideal.dvd_iff_le.mpr le_sup_left) v.asIdeal
          have hspan_eq : Ideal.span {ϖ ^ j} = Ideal.span {ϖ} ^ j := by rw [Ideal.span_singleton_pow]
          have hvarpi_ne : Ideal.span {ϖ} ≠ ⊥ := by
            rw [ne_eq, Ideal.span_singleton_eq_bot]; exact uniformizer_ne_zero v
          have hc_span : Multiset.count v.asIdeal
              (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {ϖ ^ j})) = j := by
            rw [hspan_eq, UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
              ← normalize_eq v.asIdeal,
              ← UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hv_irr hvarpi_ne,
              multiplicity_span_uniformizer v, mul_one]
          have hc_vj : Multiset.count v.asIdeal
              (UniqueFactorizationMonoid.normalizedFactors (v.asIdeal ^ j)) = j := by
            rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
              UniqueFactorizationMonoid.normalizedFactors_irreducible hv_irr, normalize_eq,
              Multiset.count_singleton_self, mul_one]
          omega
        · have hle_pow := hcount_le_of_dvd (A := J) (pow_ne_zero (j + 1) v.ne_bot)
            (Ideal.dvd_iff_le.mpr le_sup_right) P
          have hc_pow : Multiset.count P
              (UniqueFactorizationMonoid.normalizedFactors (v.asIdeal ^ (j + 1))) = 0 := by
            rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
              UniqueFactorizationMonoid.normalizedFactors_irreducible hv_irr, normalize_eq,
              Multiset.count_singleton, ite_eq_right hPv, mul_zero]
          omega
      exact le_antisymm hcount_le hcount_ge
    have hN_sup : ∀ j : ℕ, N ⊔ (v.asIdeal ^ j).restrictScalars (𝓞 L₀) = ⊤ := by
      intro j
      induction j with
      | zero => rw [pow_zero, Ideal.one_eq_top]; exact sup_top_eq _
      | succ j ih =>
        rw [eq_top_iff]
        intro x _
        have hx : x ∈ N ⊔ (v.asIdeal ^ j).restrictScalars (𝓞 L₀) := ih ▸ trivial
        obtain ⟨n, hn, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
        have hy' : y ∈ Ideal.span {ϖ ^ j} ⊔ v.asIdeal ^ (j + 1) := by rw [hspan_sup j]; exact hy
        obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hy'
        rw [Ideal.mem_span_singleton] at hu
        obtain ⟨c, rfl⟩ := hu
        obtain ⟨a, ha⟩ := hsurj_res c
        have hrew : n + (ϖ ^ j * c + z) =
            (n + algebraMap (𝓞 L₀) (𝓞 K) a * ϖ ^ j) + ((c - algebraMap (𝓞 L₀) (𝓞 K) a) * ϖ ^ j + z) := by
          ring
        rw [hrew]
        refine Submodule.add_mem_sup ?_ ?_
        · refine N.add_mem hn ?_
          change algebraMap (𝓞 L₀) (𝓞 K) a * ϖ ^ j ∈ Algebra.adjoin (𝓞 L₀) {ϖ}
          exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a)
            (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton ϖ)) j)
        · change (c - algebraMap (𝓞 L₀) (𝓞 K) a) * ϖ ^ j + z ∈ v.asIdeal ^ (j + 1)
          refine Ideal.add_mem _ ?_ hz
          rw [pow_succ']
          exact Ideal.mul_mem_mul ha (Ideal.pow_mem_pow (uniformizer_mem v) j)
    have hmap_v0 : Ideal.map (algebraMap (𝓞 L₀) (𝓞 K)) v₀.asIdeal =
        v.asIdeal ^ v.relE (algebraMap L₀ K) := by
      set Iv0 := Ideal.map (algebraMap (𝓞 L₀) (𝓞 K)) v₀.asIdeal
      have hIv0_ne : Iv0 ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot v₀.ne_bot
      have hv_ne : v.asIdeal ^ v.relE (algebraMap L₀ K) ≠ ⊥ := pow_ne_zero _ v.ne_bot
      suffices hfac : UniqueFactorizationMonoid.normalizedFactors Iv0 =
          UniqueFactorizationMonoid.normalizedFactors (v.asIdeal ^ v.relE (algebraMap L₀ K)) by
        rw [← Ideal.prod_normalizedFactors_eq_self hIv0_ne,
          ← Ideal.prod_normalizedFactors_eq_self hv_ne, hfac]
      ext P
      by_cases hP_irr : Irreducible P
      · have hnormP : normalize P = P := normalize_eq P
        have hP_prime : P.IsPrime := Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irr)
        have hP_ne : P ≠ ⊥ := hP_irr.ne_zero
        let w : FinPlace K := ⟨P, hP_prime, hP_ne⟩
        by_cases hwv : w = v
        · have hPv : P = v.asIdeal := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hwv
          subst hPv
          rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count v₀.asIdeal v.asIdeal hIv0_ne,
            UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
            UniqueFactorizationMonoid.normalizedFactors_irreducible hP_irr, hnormP,
            Multiset.count_singleton_self, mul_one]
          rfl
        · have hPv : P ≠ v.asIdeal := fun h => hwv (IsDedekindDomain.HeightOneSpectrum.ext h)
          have hP_ndvd : ¬ P ∣ Iv0 := by
            intro hdvd
            have hle : Iv0 ≤ P := Ideal.dvd_iff_le.mp hdvd
            have hcom_le : v₀.asIdeal ≤ (w.comap (algebraMap L₀ K)).asIdeal := fun x hx =>
              hle (Ideal.mem_map_of_mem _ hx)
            have hcom_eq : w.comap (algebraMap L₀ K) = v₀ := by
              apply IsDedekindDomain.HeightOneSpectrum.ext
              exact (v₀.isMaximal.eq_of_le (w.comap (algebraMap L₀ K)).isMaximal.ne_top hcom_le).symm
            exact hwv (huniq w hcom_eq)
          rw [← hnormP,
            ← UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hP_irr hIv0_ne,
            multiplicity_eq_zero_of_not_dvd hP_ndvd,
            UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
            UniqueFactorizationMonoid.normalizedFactors_irreducible
              ((Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible),
            normalize_eq v.asIdeal, hnormP, Multiset.count_singleton, ite_eq_right hPv, mul_zero]
      · rw [Multiset.count_eq_zero.mpr (fun h => hP_irr (UniqueFactorizationMonoid.irreducible_of_normalized_factor P h)),
          Multiset.count_eq_zero.mpr (fun h => hP_irr (UniqueFactorizationMonoid.irreducible_of_normalized_factor P h))]
    let Q := 𝓞 K ⧸ N
    have hQ_fg : (⊤ : Submodule (𝓞 L₀) Q).FG := Module.Finite.fg_top
    have hmap_le_smul : ∀ z ∈ Ideal.map (algebraMap (𝓞 L₀) (𝓞 K)) v₀.asIdeal,
        z ∈ v₀.asIdeal • (⊤ : Submodule (𝓞 L₀) (𝓞 K)) := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨a, ha, rfl⟩
        have : algebraMap (𝓞 L₀) (𝓞 K) a = a • (1 : 𝓞 K) := by simp [Algebra.smul_def]
        rw [this]; exact Submodule.smul_mem_smul ha trivial
      · exact Submodule.zero_mem _
      · intro w₁ w₂ _ _ hw₁ hw₂; exact Submodule.add_mem _ hw₁ hw₂
      · intro d w _ hw
        refine Submodule.smul_induction_on hw ?_ ?_
        · intro a ha b _
          have : d • (a • b) = a • (d * b) := by
            change d * (algebraMap (𝓞 L₀) (𝓞 K) a * b) = algebraMap (𝓞 L₀) (𝓞 K) a * (d * b)
            ring
          rw [this]; exact Submodule.smul_mem_smul ha trivial
        · intro w₁ w₂ h1 h2; rw [smul_add]; exact Submodule.add_mem _ h1 h2
    have hQ_le : (⊤ : Submodule (𝓞 L₀) Q) ≤ v₀.asIdeal • (⊤ : Submodule (𝓞 L₀) Q) := by
      intro q _
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
      have hx : x ∈ N ⊔ (v.asIdeal ^ v.relE (algebraMap L₀ K)).restrictScalars (𝓞 L₀) :=
        (hN_sup _) ▸ trivial
      obtain ⟨n, hn, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
      have hmk : Submodule.Quotient.mk (p := N) (n + y) = Submodule.Quotient.mk (p := N) y := by
        rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero N).mpr hn, zero_add]
      rw [hmk]
      have hy_map : y ∈ Ideal.map (algebraMap (𝓞 L₀) (𝓞 K)) v₀.asIdeal := hmap_v0.symm ▸ hy
      refine Submodule.smul_induction_on (hmap_le_smul y hy_map) ?_ ?_
      · intro a ha b _; rw [Submodule.Quotient.mk_smul]; exact Submodule.smul_mem_smul ha trivial
      · intro w₁ w₂ h1 h2; rw [Submodule.Quotient.mk_add]; exact Submodule.add_mem _ h1 h2
    obtain ⟨s, hs1, hs_ann⟩ :=
      Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul v₀.asIdeal ⊤ hQ_fg hQ_le
    have hs_not_mem : s ∉ v₀.asIdeal := fun hs =>
      v₀.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr (by
        have := Ideal.sub_mem _ hs hs1; simpa using this))
    have hs_cond : algebraMap (𝓞 L₀) (𝓞 K) s ∈ conductor (𝓞 L₀) ϖ := by
      rw [mem_conductor_iff]
      intro b
      have h0 := hs_ann (Submodule.Quotient.mk (p := N) b) trivial
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
      simpa [Algebra.smul_def, N] using h0
    intro hdvd
    exact hs_not_mem (Ideal.dvd_iff_le.mp hdvd hs_cond)
  have hϖ_top_alg : Algebra.adjoin L₀ {(algebraMap (𝓞 K) K ϖ)} = ⊤ := by
    have h1 := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsIntegral.isIntegral (R := L₀) (ϖ : K)).isAlgebraic
    rw [hϖ_top] at h1
    exact h1.symm
  have hcond_diff := conductor_mul_differentIdeal (𝓞 L₀) L₀ K ϖ hϖ_top_alg
  set dϖ : 𝓞 K := Polynomial.aeval ϖ (Polynomial.derivative (minpoly (𝓞 L₀) ϖ))
  have hdϖ_ne : dϖ ≠ 0 := by
    intro h0
    have hbot : conductor (𝓞 L₀) ϖ * differentIdeal (𝓞 L₀) (𝓞 K) = ⊥ := by
      rw [hcond_diff, h0, Ideal.span_singleton_eq_bot]
    rcases mul_eq_zero.mp hbot with hc0 | hd0
    · exact hndvd_cond (hc0 ▸ dvd_zero _)
    · exact differentIdeal_ne_bot hd0
  have hmult_dϖ : multiplicity v.asIdeal (differentIdeal (𝓞 L₀) (𝓞 K)) =
      multiplicity v.asIdeal (Ideal.span {dϖ}) := by
    have hcond_ne : conductor (𝓞 L₀) ϖ ≠ ⊥ := fun h0 => hndvd_cond (h0 ▸ dvd_zero _)
    have hdiff_ne : differentIdeal (𝓞 L₀) (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
    have hirr : Irreducible v.asIdeal :=
      (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
    rw [← hcond_diff,
      UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hirr (mul_ne_zero hcond_ne hdiff_ne),
      UniqueFactorizationMonoid.normalizedFactors_mul hcond_ne hdiff_ne,
      Multiset.count_add,
      ← UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hirr hcond_ne,
      ← UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hirr hdiff_ne,
      multiplicity_eq_zero_of_not_dvd hndvd_cond, zero_add]
  have hminpoly_prod : (minpoly (𝓞 L₀) ϖ).map (algebraMap (𝓞 L₀) K) =
      ∏ σ : Gal(K/L₀), (Polynomial.X - Polynomial.C (σ (ϖ : K))) := by
    have hmin_eq_K : minpoly (𝓞 L₀) (ϖ : K) = minpoly (𝓞 L₀) ϖ :=
      minpoly.algHom_eq (IsScalarTower.toAlgHom (𝓞 L₀) (𝓞 K) K) RingOfIntegers.coe_injective ϖ
    have hmap_L0 : minpoly L₀ (ϖ : K) = (minpoly (𝓞 L₀) ϖ).map (algebraMap (𝓞 L₀) L₀) := by
      rw [← hmin_eq_K]
      exact minpoly.isIntegrallyClosed_eq_field_fractions' L₀
        ((IsIntegral.of_finite (𝓞 L₀) ϖ).map (IsScalarTower.toAlgHom (𝓞 L₀) (𝓞 K) K))
    have hcomp_map : (minpoly (𝓞 L₀) ϖ).map (algebraMap (𝓞 L₀) K) =
        (minpoly L₀ (ϖ : K)).map (algebraMap L₀ K) := by
      rw [hmap_L0, Polynomial.map_map]; rfl
    rw [hcomp_map]
    let P := ∏ σ : Gal(K/L₀), (Polynomial.X - Polynomial.C (σ (ϖ : K)))
    have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hmin_monic : ((minpoly L₀ (ϖ : K)).map (algebraMap L₀ K)).Monic :=
      (minpoly.monic (Algebra.IsIntegral.isIntegral (ϖ : K))).map _
    have hroots_inj : Function.Injective (fun σ : Gal(K/L₀) => σ (ϖ : K)) := by
      intro σ₁ σ₂ h
      ext x
      have hx : x ∈ Algebra.adjoin L₀ {(algebraMap (𝓞 K) K ϖ)} := hϖ_top_alg ▸ trivial
      have hsub : Algebra.adjoin L₀ {(algebraMap (𝓞 K) K ϖ)} ≤
          (AlgHom.equalizer σ₁.toAlgHom σ₂.toAlgHom) := by
        rw [Algebra.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact h
      exact hsub hx
    have hdvd_each : ∀ σ : Gal(K/L₀),
        (Polynomial.X - Polynomial.C (σ (ϖ : K))) ∣ (minpoly L₀ (ϖ : K)).map (algebraMap L₀ K) := by
      intro σ
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_map,
        ← Polynomial.aeval_def, ← AlgEquiv.coe_toAlgHom, Polynomial.aeval_algHom_apply]
      rw [minpoly.aeval, map_zero]
    have hP_dvd : P ∣ (minpoly L₀ (ϖ : K)).map (algebraMap L₀ K) := by
      refine Finset.prod_dvd_of_coprime ?_ (fun σ _ => hdvd_each σ)
      intro σ₁ _ σ₂ _ hne
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h => hne (hroots_inj h)))
    have hdeg_P : P.natDegree = Fintype.card Gal(K/L₀) := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp
    have hdeg_min : ((minpoly L₀ (ϖ : K)).map (algebraMap L₀ K)).natDegree = Fintype.card Gal(K/L₀) := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap L₀ K).injective,
        ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (ϖ : K)),
        show IntermediateField.adjoin L₀ {(ϖ : K)} = ⊤ from hϖ_top,
        IntermediateField.finrank_top', ← IsGalois.card_aut_eq_finrank L₀ K,
        Nat.card_eq_fintype_card]
    have hdeg_eq : P.natDegree = ((minpoly L₀ (ϖ : K)).map (algebraMap L₀ K)).natDegree :=
      hdeg_P.trans hdeg_min.symm
    obtain ⟨q, hq⟩ := hP_dvd
    have hq_monic : q.Monic := hP_monic.of_mul_monic_left (hq ▸ hmin_monic)
    have hq_deg : q.natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul hP_monic.ne_zero hq_monic.ne_zero] at hd
      omega
    have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
    rw [hq, hq_one, mul_one]
  have hdϖ_coe : (dϖ : K) = ∏ σ ∈ (Finset.univ : Finset Gal(K/L₀)).erase 1, ((ϖ : K) - σ (ϖ : K)) := by
    have h1 : (dϖ : K) = Polynomial.eval (ϖ : K)
        (Polynomial.derivative ((minpoly (𝓞 L₀) ϖ).map (algebraMap (𝓞 L₀) K))) := by
      rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
      change algebraMap (𝓞 K) K (Polynomial.aeval ϖ (Polynomial.derivative (minpoly (𝓞 L₀) ϖ))) = _
      rw [Polynomial.aeval_algebraMap_apply]
    rw [h1, hminpoly_prod]
    have hderiv := Polynomial.derivative_prod (s := (Finset.univ : Finset Gal(K/L₀)).val)
      (f := fun σ : Gal(K/L₀) => Polynomial.X - Polynomial.C (σ (ϖ : K)))
    change Polynomial.eval (ϖ : K)
      (Polynomial.derivative (Multiset.map (fun σ : Gal(K/L₀) => Polynomial.X - Polynomial.C (σ (ϖ : K)))
        (Finset.univ : Finset Gal(K/L₀)).val).prod) = _
    rw [hderiv]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      mul_one]
    change Polynomial.eval (ϖ : K)
      (∑ σ : Gal(K/L₀), ∏ τ ∈ (Finset.univ : Finset Gal(K/L₀)).erase σ,
        (Polynomial.X - Polynomial.C (τ (ϖ : K)))) = _
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single (1 : Gal(K/L₀))]
    · rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun τ _ => by simp
    · intro σ _ hσ1
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hσ1.symm, Finset.mem_univ _⟩) ?_
      simp
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hlog_dϖ : -Real.log (v.abv (dϖ : K)) =
      (multiplicity v.asIdeal (Ideal.span {dϖ}) : ℝ) * Real.log v.step := by
    have hval := v.intValuation_eq_exp_neg_multiplicity hdϖ_ne
    have habv : v.abv (dϖ : K) = v.step ^ (-(multiplicity v.asIdeal (Ideal.span {dϖ}) : ℤ)) := by
      rw [v.abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, hval]
    rw [habv, Real.log_zpow, Int.cast_neg, Int.cast_natCast]
    ring
  have hterm_ne : ∀ σ ∈ (Finset.univ : Finset Gal(K/L₀)).erase 1,
      v.abv ((ϖ : K) - σ (ϖ : K)) ≠ 0 := by
    intro σ hσ h0
    have hne0 : (dϖ : K) ≠ 0 := by exact_mod_cast hdϖ_ne
    rw [hdϖ_coe] at hne0
    have hsub0 : (ϖ : K) - σ (ϖ : K) = 0 := v.abv.eq_zero.mp h0
    exact hne0 (Finset.prod_eq_zero hσ hsub0)
  have hsum_gal_L0 : ∑ σ ∈ (Finset.univ : Finset Gal(K/L₀)).erase 1,
      (-Real.log (v.abv ((ϖ : K) - σ (ϖ : K)))) = -Real.log (v.abv (dϖ : K)) := by
    rw [hdϖ_coe, map_prod, Real.log_prod hterm_ne, Finset.sum_neg_distrib]
  let eI : I ≃* Gal(K/L₀) :=
    (MulEquiv.subgroupCongr (IntermediateField.fixingSubgroup_fixedField I).symm).trans
      (IntermediateField.fixingSubgroupEquiv L₀)
  rw [hmult_tower, hmult_dϖ, ← hlog_dϖ, ← hsum_gal_L0]
  have hfilter : ∑ σ : Gal(K/ℚ), placeContactWeight v σ =
      ∑ σ ∈ (Finset.univ : Finset Gal(K/ℚ)).filter (fun σ => σ ∈ I ∧ σ ≠ 1),
        (-Real.log (v.abv ((ϖ : K) - σ (ϖ : K)))) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => rfl
  rw [hfilter]
  refine Finset.sum_bij (fun σ hσ => eI ⟨σ, (Finset.mem_filter.mp hσ).2.1⟩) ?_ ?_ ?_ ?_
  · intro σ hσ
    have hσ' := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h1
    apply hσ'.2
    have h2 : (⟨σ, hσ'.1⟩ : I) = 1 := eI.injective (h1.trans (map_one eI).symm)
    exact congrArg Subtype.val h2
  · intro _ _ _ _ h
    exact congrArg Subtype.val (eI.injective h)
  · intro τ hτ
    have hτ1 : τ ≠ 1 := (Finset.mem_erase.mp hτ).1
    refine ⟨(eI.symm τ).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eI.symm τ).2, ?_⟩, ?_⟩
    · intro h1
      apply hτ1
      have : eI.symm τ = 1 := Subtype.ext h1
      simpa using congrArg eI this
    · exact eI.apply_symm_apply τ
  · intro _ _; rfl

/-- Summing `placeWeight * ∑ σ, placeContactWeight v σ` over `pPlaces K p` recovers `differentVal p K`. -/
theorem sum_pPlaces_placeContactWeight_eq_differentVal [IsGalois ℚ K] (p : Nat.Primes) :
    ∑ v ∈ pPlaces K p.val, v.place.weight * (∑ σ : Gal(K/ℚ), placeContactWeight v σ) =
      differentVal p K := by
  have : Fact p.val.Prime := ⟨p.property⟩
  set D_id := differentIdeal ℤ (𝓞 K)
  have hD_ne : D_id ≠ ⊥ := differentIdeal_ne_bot
  have hstep_log : ∀ v ∈ pPlaces K p.val,
      v.place.weight * ((multiplicity v.asIdeal D_id : ℝ) * Real.log v.step) =
        ((v.f * multiplicity v.asIdeal D_id : ℕ) : ℝ) * Real.log p.val / (Module.finrank ℚ K : ℝ) := by
    intro v hv
    have hpv : v.resPrime.val = p.val := mem_pPlaces.mp hv
    have hv_log : Real.log v.step = Real.log p.val / (v.e : ℝ) := by
      have hpow := congrArg Real.log v.step_pow_e
      rw [Real.log_pow, hpv] at hpow
      have he_ne : (v.e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr v.e_pos.ne'
      exact eq_div_of_mul_eq he_ne (by linarith)
    have hwt : v.place.weight = ((v.e : ℝ) * (v.f : ℝ)) / (Module.finrank ℚ K : ℝ) := by
      simp [Place.weight, Place.deg_fin, FinPlace.deg]
    have he_ne : (v.e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr v.e_pos.ne'
    rw [hwt, hv_log]
    push_cast
    field_simp [he_ne]
  have hsum_step : ∑ v ∈ pPlaces K p.val,
      v.place.weight * (∑ σ : Gal(K/ℚ), placeContactWeight v σ) =
      ((∑ v ∈ pPlaces K p.val, v.f * multiplicity v.asIdeal D_id : ℕ) : ℝ) *
        Real.log p.val / (Module.finrank ℚ K : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [sum_placeContactWeight_eq_multiplicity_mul_log_step v]
    exact hstep_log v hv
  rw [hsum_step, differentVal_eq_factorization p K]
  congr 2
  norm_cast
  rw [← NumberField.absNorm_differentIdeal K (𝓞 K)]
  set nf := UniqueFactorizationMonoid.normalizedFactors D_id
  have hprod : Ideal.absNorm D_id = (nf.map Ideal.absNorm).prod := by
    rw [← map_multiset_prod Ideal.absNorm, Ideal.prod_normalizedFactors_eq_self hD_ne]
  have hfac_prod : (Ideal.absNorm D_id).factorization p.val =
      (nf.map (fun I => (Ideal.absNorm I).factorization p.val)).sum := by
    rw [hprod]
    have hne_all : ∀ I ∈ nf, Ideal.absNorm I ≠ 0 := by
      intro I hI
      have hI_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI
      have hP_prime : I.IsPrime := Ideal.isPrime_of_prime
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hI_irr)
      let w : FinPlace K := ⟨I, hP_prime, hI_irr.ne_zero⟩
      have : Ideal.absNorm I = w.resPrime.val ^ w.f := w.absNorm_eq
      rw [this]
      exact pow_ne_zero _ w.resPrime.property.ne_zero
    clear hprod
    revert hne_all
    induction nf using Multiset.induction with
    | empty => intro _; simp
    | cons I s ih =>
      intro hne_all
      have hI_ne : Ideal.absNorm I ≠ 0 := hne_all I (Multiset.mem_cons_self I s)
      have hs_all : ∀ J ∈ s, Ideal.absNorm J ≠ 0 := fun J hJ =>
        hne_all J (Multiset.mem_cons_of_mem hJ)
      have hs_ne : (s.map Ideal.absNorm).prod ≠ 0 := by
        refine Multiset.prod_ne_zero ?_
        rw [Multiset.mem_map]
        rintro ⟨J, hJ, h0⟩
        exact hs_all J hJ h0
      rw [Multiset.map_cons, Multiset.prod_cons, Nat.factorization_mul hI_ne hs_ne,
        Finsupp.add_apply, ih hs_all, Multiset.map_cons, Multiset.sum_cons]
  rw [hfac_prod]
  have hterm_nf : ∀ I ∈ nf, (Ideal.absNorm I).factorization p.val =
      ∑ v ∈ pPlaces K p.val, if v.asIdeal = I then v.f else 0 := by
    intro I hI
    have hI_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI
    have hI_prime : I.IsPrime := Ideal.isPrime_of_prime
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hI_irr)
    let w : FinPlace K := ⟨I, hI_prime, hI_irr.ne_zero⟩
    have hw_norm : Ideal.absNorm I = w.resPrime.val ^ w.f := w.absNorm_eq
    rw [hw_norm, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      w.resPrime.property.factorization, Finsupp.single_apply]
    by_cases hp_eq : w.resPrime.val = p.val
    · rw [ite_eq_left hp_eq, mul_one]
      have hw_mem : w ∈ pPlaces K p.val := mem_pPlaces.mpr hp_eq
      rw [Finset.sum_eq_single w]
      · simp [w]
      · intro v _ hvw
        exact ite_eq_right fun h => hvw (IsDedekindDomain.HeightOneSpectrum.ext h)
      · intro hnot; exact absurd hw_mem hnot
    · rw [ite_eq_right hp_eq, mul_zero]
      symm
      refine Finset.sum_eq_zero fun v hv => ite_eq_right fun h => ?_
      have hvw : v = w := IsDedekindDomain.HeightOneSpectrum.ext h
      exact hp_eq (hvw ▸ mem_pPlaces.mp hv)
  symm
  calc (nf.map (fun I => (Ideal.absNorm I).factorization p.val)).sum
      = (nf.map (fun I => ∑ v ∈ pPlaces K p.val, if v.asIdeal = I then v.f else 0)).sum := by
        congr 1
        exact Multiset.map_congr rfl hterm_nf
    _ = ∑ v ∈ pPlaces K p.val, (nf.map (fun I => if v.asIdeal = I then v.f else 0)).sum := by
        clear hterm_nf
        induction nf using Multiset.induction with
        | empty => simp
        | cons I s ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, ih, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Multiset.map_cons, Multiset.sum_cons]
    _ = ∑ v ∈ pPlaces K p.val, v.f * multiplicity v.asIdeal D_id := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have hcount : (nf.map (fun I => if v.asIdeal = I then v.f else 0)).sum =
            Multiset.count v.asIdeal nf * v.f := by
          clear hD_ne
          induction nf using Multiset.induction with
          | empty => simp
          | cons I s ih =>
            rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
            by_cases h : v.asIdeal = I
            · rw [ite_eq_left h, ite_eq_left h, add_mul, one_mul, add_comm]
            · rw [ite_eq_right h, ite_eq_right h, zero_add, add_zero]
        have hirr : Irreducible v.asIdeal :=
          (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
        have hmult_eq : Multiset.count v.asIdeal nf = multiplicity v.asIdeal D_id := by
          rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hirr hD_ne,
            normalize_eq]
        rw [hcount, hmult_eq, mul_comm]

end RamificationAndBaseFieldData

/-- Genuine `BaseFieldData` for any `B : RationalBaseField`, carrying true Galois group
`Gal(B.K₀ / ℚ)`, all conjugates of `B.conjAut`, true finite places `pPlaces B.K₀ p`,
true inertia subgroups, true arithmetic Frobenii, and exact ramification contact weights. -/
def baseFieldData (B : RationalBaseField) : BaseFieldData where
  G := Gal(B.K₀ / ℚ)
  ConjIdx := Gal(B.K₀ / ℚ)
  conj := fun g => g⁻¹ * B.conjAut * g
  conjWeight := fun _ => (Fintype.card Gal(B.K₀ / ℚ) : ℝ)⁻¹
  conjWeight_nonneg := fun _ => by positivity
  conjWeight_sum := by
    have hpos : (0 : ℝ) < Fintype.card Gal(B.K₀ / ℚ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
    simp [Finset.sum_const, nsmul_eq_mul]
  conj_sq := fun g => by
    calc (g⁻¹ * B.conjAut * g) * (g⁻¹ * B.conjAut * g)
        = g⁻¹ * (B.conjAut * B.conjAut) * g := by group
      _ = g⁻¹ * 1 * g := by rw [B.conjAut_invol]
      _ = 1 := by group
  conj_ne_one := fun g h => by
    apply B.conjAut_ne_one
    have h2 := congrArg (fun x => g * x * g⁻¹) h
    simpa [mul_assoc] using h2
  PlaceIdx := fun p => ↥(pPlaces B.K₀ p)
  placeWeight := fun _ v => v.1.place.weight
  placeWeight_nonneg := fun _ v => by unfold Place.weight; positivity
  placeWeight_sum := fun p hp => by
    have : Fact p.Prime := ⟨hp⟩
    have h := sum_weight_pPlaces (K := B.K₀) p
    rw [Finset.sum_coe_sort (pPlaces B.K₀ p) (fun v => v.place.weight)]
    exact h
  place := fun p v => {
    inertia := inertiaSubgroup v.1
    frob := OAI.NumberTheory.Beal.frob v.1
    contactWeight := placeContactWeight v.1
    contactWeight_nonneg := placeContactWeight_nonneg v.1
    contactWeight_symm := placeContactWeight_symm v.1
    contactWeight_outside := placeContactWeight_outside v.1
  }
  ramifiedPrimes := (NumberField.discr B.K₀).natAbs.primeFactors
  unramified_outside := fun p hp v => by
    have hp_prime : p.Prime := by
      rw [← mem_pPlaces.mp v.2]
      exact v.1.resPrime.property
    have hndvd_nat : ¬ p ∣ (NumberField.discr B.K₀).natAbs := by
      intro hdvd
      exact hp (Nat.mem_primeFactors.mpr
        ⟨hp_prime, hdvd, Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero B.K₀)⟩)
    have hndvd : ¬ (v.1.resPrime.val : ℤ) ∣ NumberField.discr B.K₀ := by
      rw [mem_pPlaces.mp v.2]
      intro hdvd
      exact hndvd_nat (Int.natCast_dvd.mp hdvd)
    exact inertiaSubgroup_eq_bot_of_not_dvd_discr hndvd

lemma not_mem_ramifiedPrimes_iff (B : RationalBaseField) (M : ℕ) (hM : M.Prime) :
    M ∉ (baseFieldData B).ramifiedPrimes ↔ ¬ (M : ℤ) ∣ NumberField.discr B.K₀ := by
  simp only [baseFieldData, Nat.mem_primeFactors, not_and, Int.natCast_dvd]
  constructor
  · intro h hdvd
    exact h hM hdvd (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero B.K₀))
  · intro h _ hdvd _
    exact h hdvd

/-- Exact identity: the global discriminant `D_E` of `(baseFieldData B).adjoinCyclotomic M`
equals the true logarithmic root discriminant `log |discr (EM B M)| / [EM B M : ℚ]`. -/
theorem D_E_adjoinCyclotomic_eq_logRootDiscr (B : RationalBaseField) {M : ℕ}
    (hM : M.Prime) (hodd : M ≠ 2) (hu : M ∉ (baseFieldData B).ramifiedPrimes) :
    D_E ((baseFieldData B).adjoinCyclotomic M hM hodd hu) =
      Real.log |(NumberField.discr (EM B M) : ℝ)| / (Module.finrank ℚ (EM B M) : ℝ) := by
  have : NeZero M := ⟨hM.ne_zero⟩
  have : Fact M.Prime := ⟨hM⟩
  have h_unram : ¬ (M : ℤ) ∣ NumberField.discr B.K₀ :=
    (not_mem_ramifiedPrimes_iff B M hM).mp hu
  rw [logRootDiscr_EM B hM h_unram]
  set F₀ := baseFieldData B
  set F := F₀.adjoinCyclotomic M hM hodd hu
  unfold D_E
  have hram : F.ramifiedPrimes = insert M F₀.ramifiedPrimes := rfl
  rw [hram, Finset.sum_insert hu, ite_eq_left hM]
  have hM_term : (∑ v : F.PlaceIdx M, F.placeWeight M v *
      ∑ σ : F.G, (F.place M v).contactWeight σ) =
      ((M - 2 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ) * Real.log (M : ℝ) := by
    have hcontact_sum : ∀ v : F.PlaceIdx M,
        ∑ σ : F.G, (F.place M v).contactWeight σ =
          ((M - 2 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ) * Real.log (M : ℝ) := by
      intro v
      have hterm : ∀ σ : F₀.G × (ZMod M)ˣ,
          (F.place M v).contactWeight σ =
            if σ.1 = 1 ∧ σ.2 ≠ 1 then Real.log (M : ℝ) / ((M : ℝ) - 1) else 0 := fun σ => by
        dsimp only [F, BaseFieldData.adjoinCyclotomic]
        rw [dite_eq_left rfl]
        rfl
      change ∑ σ : F₀.G × (ZMod M)ˣ, (F.place M v).contactWeight σ = _
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (1 : F₀.G)]
      · simp only [true_and, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul]
        have hcard_ne1 : ((Finset.univ : Finset (ZMod M)ˣ).filter (fun u => u ≠ 1)).card = M - 2 := by
          have hcard_all : Fintype.card (ZMod M)ˣ = M - 1 := by
            rw [ZMod.card_units_eq_totient, Nat.totient_prime hM]
          have herase : (Finset.univ : Finset (ZMod M)ˣ).filter (fun u => u ≠ 1) =
              Finset.univ.erase 1 := by ext u; simp [and_comm]
          rw [herase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_all]
          omega
        rw [hcard_ne1]
        have hM2 : 2 ≤ M := hM.two_le
        have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
        rw [hM1]
        ring
      · intro g _ hg
        simp [hg]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp_rw [hcontact_sum, ← Finset.sum_mul]
    have hsum1 : ∑ v : F.PlaceIdx M, F.placeWeight M v = 1 := F.placeWeight_sum M hM
    rw [hsum1, one_mul]
  have hbase_sum : (∑ p ∈ F₀.ramifiedPrimes, if p.Prime then
      ∑ v : F.PlaceIdx p, F.placeWeight p v * ∑ σ : F.G, (F.place p v).contactWeight σ
      else 0) =
      Real.log |(NumberField.discr B.K₀ : ℝ)| / (Module.finrank ℚ B.K₀ : ℝ) := by
    rw [← sum_differentVal_eq_logRootDiscr B.K₀,
      ← Finset.sum_attach F₀.ramifiedPrimes]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp_prime : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hp_ne_M : p.1 ≠ M := fun h => hu (h ▸ p.2)
    rw [ite_eq_left hp_prime]
    have hinner : ∀ v : F₀.PlaceIdx p.1,
        ∑ σ : F.G, (F.place p.1 v).contactWeight σ =
          ∑ σ₁ : F₀.G, (F₀.place p.1 v).contactWeight σ₁ := by
      intro v
      have hterm : ∀ σ : F₀.G × (ZMod M)ˣ,
          (F.place p.1 v).contactWeight σ =
            if σ.2 = 1 then (F₀.place p.1 v).contactWeight σ.1 else 0 := fun σ => by
        dsimp only [F, BaseFieldData.adjoinCyclotomic]
        rw [dite_eq_right hp_ne_M]
      change ∑ σ : F₀.G × (ZMod M)ˣ, (F.place p.1 v).contactWeight σ = _
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ₁ _ => ?_
      rw [Finset.sum_ite_eq' Finset.univ (1 : (ZMod M)ˣ)]
      simp
    change ∑ v : F₀.PlaceIdx p.1, F₀.placeWeight p.1 v *
        (∑ σ : F.G, (F.place p.1 v).contactWeight σ) = _
    simp_rw [hinner]
    change ∑ v : ↥(pPlaces B.K₀ p.1), v.1.place.weight *
        (∑ σ : Gal(B.K₀ / ℚ), placeContactWeight v.1 σ) =
      differentVal (⟨p.1, hp_prime⟩ : Nat.Primes) B.K₀
    rw [Finset.sum_coe_sort (pPlaces B.K₀ p.1)
      (fun v => v.place.weight * ∑ σ : Gal(B.K₀ / ℚ), placeContactWeight v σ)]
    exact sum_pPlaces_placeContactWeight_eq_differentVal ⟨p.1, hp_prime⟩
  rw [hM_term, hbase_sum, add_comm]

/-- Canonical identification `Gal(EM B M / ℚ) ≃* ((baseFieldData B).adjoinCyclotomic M ...).G`. -/
def galEMEquivF (B : RationalBaseField) {M : ℕ} (hM : M.Prime) (hodd : M ≠ 2)
    (hu : M ∉ (baseFieldData B).ramifiedPrimes) :
    Gal(EM B M / ℚ) ≃* ((baseFieldData B).adjoinCyclotomic M hM hodd hu).G :=
  galEMEquiv B hM ((not_mem_ramifiedPrimes_iff B M hM).mp hu)

lemma card_F_G_eq_finrank_EM (B : RationalBaseField) {M : ℕ} (hM : M.Prime) (hodd : M ≠ 2)
    (hu : M ∉ (baseFieldData B).ramifiedPrimes) :
    Fintype.card ((baseFieldData B).adjoinCyclotomic M hM hodd hu).G =
      Module.finrank ℚ (EM B M) := by
  rw [← Fintype.card_congr (galEMEquivF B hM hodd hu).toEquiv,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

/-! ## Section 3 · Embedding-Average Invariance and Fiber Weight Sums -/

/-- Exact invariance of the archimedean average under `embK₀ToEM B M`. -/
lemma archAvg_embK₀ToEM (B : RationalBaseField) {M : ℕ} (hM : M.Prime)
    (h_unram : ¬ (M : ℤ) ∣ NumberField.discr B.K₀)
    (f : (Fin 2 → ℂ) → ℝ) (x : Fin 2 → B.K₀) :
    (∑ τ : EM B M →+* ℂ, f (fun j => τ (embK₀ToEM B M (x j)))) /
      (Fintype.card (EM B M →+* ℂ) : ℝ) =
    (∑ σ : B.K₀ →+* ℂ, f (fun j => σ (x j))) /
      (Fintype.card (B.K₀ →+* ℂ) : ℝ) := by
  have : NeZero M := ⟨hM.ne_zero⟩
  have hLHS : ∑ τ : EM B M →+* ℂ, f (fun j => τ (embK₀ToEM B M (x j))) =
      ∑ g : Gal(EM B M / ℚ), f (fun j => ((g (embK₀ToEM B M (x j)) : EM B M) : ℂ)) :=
    (Fintype.sum_equiv (galEquivComplexEmbeddings (K := EMSubfield B M)) _ _ fun _ => rfl).symm
  have hRHS : ∑ σ : B.K₀ →+* ℂ, f (fun j => σ (x j)) =
      ∑ g₀ : Gal(B.K₀ / ℚ), f (fun j => ((g₀ (x j) : B.K₀) : ℂ)) :=
    (Fintype.sum_equiv (galEquivComplexEmbeddings (K := B.K₀Subfield)) _ _ fun _ => rfl).symm
  rw [hLHS, hRHS]
  have hsplit : ∑ g : Gal(EM B M / ℚ), f (fun j => ((g (embK₀ToEM B M (x j)) : EM B M) : ℂ)) =
      (Fintype.card (ZMod M)ˣ : ℝ) * ∑ g₀ : Gal(B.K₀ / ℚ), f (fun j => ((g₀ (x j) : B.K₀) : ℂ)) := by
    rw [Fintype.sum_equiv (galEMEquiv B hM h_unram).toEquiv _
      (fun p : Gal(B.K₀ / ℚ) × (ZMod M)ˣ => f (fun j => ((p.1 (x j) : B.K₀) : ℂ))) fun g => by
      congr 1; funext j
      rw [← galEMEquiv_fst_apply B hM h_unram g (x j), coe_embK₀ToEM]; rfl]
    rw [Fintype.sum_prod_type_right]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hcard_EM : (Fintype.card (EM B M →+* ℂ) : ℝ) =
      (Fintype.card (ZMod M)ˣ : ℝ) * (Fintype.card (B.K₀ →+* ℂ) : ℝ) := by
    have h1 : Fintype.card (EM B M →+* ℂ) = Fintype.card Gal(EM B M / ℚ) :=
      (Fintype.card_congr (galEquivComplexEmbeddings (K := EMSubfield B M))).symm
    have h2 : Fintype.card (B.K₀ →+* ℂ) = Fintype.card Gal(B.K₀ / ℚ) :=
      (Fintype.card_congr (galEquivComplexEmbeddings (K := B.K₀Subfield))).symm
    have h3 : Fintype.card Gal(EM B M / ℚ) = Fintype.card Gal(B.K₀ / ℚ) * Fintype.card (ZMod M)ˣ := by
      rw [Fintype.card_congr (galEMEquiv B hM h_unram).toEquiv, Fintype.card_prod]
    rw [h1, h2, h3]; push_cast; ring
  have hpos : (Fintype.card (ZMod M)ˣ : ℝ) ≠ 0 := by
    have : Nonempty (ZMod M)ˣ := ⟨1⟩
    positivity
  rw [hsplit, hcard_EM, mul_div_mul_left _ _ hpos]

/-- Fiber weight sum over a finite set of rational primes `S_P`:
for `V_set = S_P.biUnion (pPlaces (EM B M))`, each prime `p ∈ S_P` has fiber weight sum `1`. -/
lemma sum_weight_V_fiber_prime (B : RationalBaseField) (M : ℕ) (S_P : Finset Nat.Primes)
    {p : Nat.Primes} (hp : p ∈ S_P) :
    ∑ v : ↥(S_P.biUnion fun q : Nat.Primes => pPlaces (EM B M) q.val),
      (if v.1.resPrime = p then v.1.place.weight else 0) = 1 := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let V_set := S_P.biUnion fun q : Nat.Primes => pPlaces (EM B M) q.val
  rw [Finset.sum_coe_sort V_set (fun v => if v.resPrime = p then v.place.weight else 0),
    ← Finset.sum_filter]
  have hfilt : V_set.filter (fun v => v.resPrime = p) = pPlaces (EM B M) p.val := by
    ext v
    simp only [Finset.mem_filter, V_set, Finset.mem_biUnion, mem_pPlaces]
    constructor
    · rintro ⟨_, hvp⟩; exact congrArg Subtype.val hvp
    · intro hvp
      exact ⟨⟨p, hp, hvp⟩, Subtype.ext hvp⟩
  rw [hfilt]
  exact sum_weight_pPlaces p.val

/-- Fiber weight sum over `embK₀ToEM B M`:
for any base place `w : FinPlace B.K₀` with `w.resPrime ∈ S_P`, the places of `V_set`
restricting to `w` have weight sum equal to `w.place.weight`. -/
lemma sum_weight_V_fiber_comap (B : RationalBaseField) (M : ℕ) (S_P : Finset Nat.Primes)
    {w : FinPlace B.K₀} (hw : w.resPrime ∈ S_P) :
    ∑ v : ↥(S_P.biUnion fun q : Nat.Primes => pPlaces (EM B M) q.val),
      (if v.1.comap (embK₀ToEM B M) = w then v.1.place.weight else 0) = w.place.weight := by
  let V_set := S_P.biUnion fun q : Nat.Primes => pPlaces (EM B M) q.val
  rw [Finset.sum_coe_sort V_set
      (fun v => if v.comap (embK₀ToEM B M) = w then v.place.weight else 0),
    ← Finset.sum_filter]
  have hfilt_eq : ∑ v ∈ V_set.filter (fun v => v.comap (embK₀ToEM B M) = w), v.place.weight =
      ∑ v : {v : FinPlace (EM B M) // v.comap (embK₀ToEM B M) = w}, v.1.place.weight := by
    rw [← Finset.sum_coe_sort (V_set.filter (fun v => v.comap (embK₀ToEM B M) = w))]
    refine Fintype.sum_equiv
      { toFun := fun v => ⟨v.1, (Finset.mem_filter.mp v.2).2⟩
        invFun := fun v => ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
          ⟨w.resPrime, hw, mem_pPlaces.mpr (by
            have hres := congrArg (fun u : FinPlace B.K₀ => u.resPrime.val) v.2
            simpa [FinPlace.resPrime_comap] using hres)⟩, v.2⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl } _ _ fun _ => rfl
  rw [hfilt_eq]
  have h1 := Place.sum_weight_above (embK₀ToEM B M) w.place
  rw [← (FinPlace.aboveEquiv (embK₀ToEM B M) w).sum_comp] at h1
  convert h1 using 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rfl

end TwoBand.Core
