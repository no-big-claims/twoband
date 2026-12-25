import TwoBand.Jets.LocalVolume
import TwoBand.Jets.ColumnCapacity
import OAI.NumberTheory.Beal.Jets.FontaineDual
import OAI.NumberTheory.Beal.Jets.PrismSeparation
import OAI.NumberTheory.Beal.Jets.Main
import OAI.NumberTheory.Beal.Jets.Place
import OAI.NumberTheory.Beal.Jets.WittGerm

/-!
# M1.4b' · Concrete Fontaine Prism, Frame & `ColumnFrame` on `Build.base`

Exposes the concrete `Prism p K` backed by `fontaineModel p` (so `P.R = SCoef p K`,
`P.of = (fontaineModel p).const K`, `P.ev (s, σ) = (fontaineModel p).ev s σ`,
`P.eta τ = etaSlot τ`), builds the compatible pair `(C_A, C_S)` acting on
`(Build.T Z b.n, Build.X Z b)`, assembles the realized `Frame Z.series (fontainePrism p K) b`,
and instantiates `ColumnFrame Z.series I v.resPrime` on `Build.base Z hκ b I (pieceStrip b D z)`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Jets

open scoped Classical BigOperators TensorProduct OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open OAI.NumberTheory.ABC.Witt
open NumberField Filter Profile MeasureTheory

local instance {p : Nat.Primes} : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun hu => by
    have h1 : ‖((p.val : OC p) : ℂ_[p])‖ = 1 :=
      OAI.NumberTheory.Transcendence.Arith.Local.isUnit_iff_norm.mp hu
    have h2 : ((p.val : OC p) : ℂ_[p]) = (p.val : ℂ_[p]) := map_natCast (OC p).subtype p.val
    rw [h2] at h1
    exact (OAI.NumberTheory.Transcendence.Arith.Local.norm_p_lt_one p.val ℂ_[p]).ne h1⟩

private lemma valDomainV0_val_of_ne_zero {p : Nat.Primes} {y : V0 p} (hy : y ≠ 0) :
    (valDomainV0 p).val y = -Real.log ‖(y.untilt : ℂ_[p])‖ := by
  simp [valDomainV0, hy]

private lemma v0_untilt_ne_zero {p : Nat.Primes} {y : V0 p} (hy : y ≠ 0) :
    (y.untilt : ℂ_[p]) ≠ 0 := by
  intro hu0
  have hv0 : (valDomainV0 p).val y = 0 := by
    rw [valDomainV0_val_of_ne_zero hy, hu0, norm_zero, Real.log_zero, neg_zero]
  obtain ⟨u₀, hu₀⟩ := isUnit_iff_exists_inv.mp ((valDomainV0 p).isUnit_of_val_eq_zero hy hv0)
  have h1 : ((y * u₀).untilt : ℂ_[p]) = 1 := by rw [hu₀, map_one]; rfl
  have h2 : ((y * u₀).untilt : ℂ_[p]) = (y.untilt : ℂ_[p]) * (u₀.untilt : ℂ_[p]) := by
    rw [map_mul]; rfl
  rw [h2, hu0, zero_mul] at h1
  exact zero_ne_one h1

/-! ## 1. Concrete `Prism p K` backed by `fontaineModel p` -/

section ConcretePrism

variable (p : Nat.Primes) (K : Type) [Field K] [NumberField K]

open DualNumber TrivSqZeroExt

private def fDualEv (s : ℕ) (σ : Fontaine.Branch p K) : SCoef p K →+* DualNumber ℂ_[p] :=
  (fontaineModel p).pair ((fontaineModel p).dual.comp ((fontaineModel p).frob s).toRingHom)
    ((algebraMap ℂ_[p] _).comp (Fontaine.restriction σ))

private lemma fDualEv_incl (s : ℕ) (σ : Fontaine.Branch p K) (x : (fontaineModel p).A) :
    fDualEv p K s σ ((fontaineModel p).incl K x) =
      (fontaineModel p).dual ((fontaineModel p).frob s x) :=
  (fontaineModel p).pair_incl ..

private lemma fDualEv_const (s : ℕ) (σ : Fontaine.Branch p K) (x : 𝓞 K) :
    fDualEv p K s σ ((fontaineModel p).const K x) = ⟨σ x, 0⟩ :=
  (fontaineModel p).pair_const ..

private lemma fst_fDualEv (s : ℕ) (σ : Fontaine.Branch p K) (x : SCoef p K) :
    fst (fDualEv p K s σ x) = (fontaineModel p).ev s σ x := by
  let r := (fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom
  have h : r.comp (fDualEv p K s σ) = (fontaineModel p).ev s σ := by
    apply (fontaineModel p).pair_ext <;> intro y
    · rw [RingHom.comp_apply, fDualEv_incl, Fontaine.ev_incl]
      exact (fontaineModel p).fst_dual _
    · rw [RingHom.comp_apply, fDualEv_const, Fontaine.ev_const]; rfl
  exact RingHom.congr_fun h x

private lemma fDualEv_xi (s : ℕ) (σ : Fontaine.Branch p K) :
    fDualEv p K s σ ((fontaineModel p).xi K s) = ⟨0, -1⟩ := by
  rw [Fontaine.xi, fDualEv_incl, Fontaine.frob_ξ]
  ext <;> simp

private def fTeich (s : ℕ) (x : ℂ_[p]) : SCoef p K :=
  (fontaineModel p).incl K ((fontaineModel p).br s x)

private lemma fDualEv_teich (s : ℕ) (σ : Fontaine.Branch p K) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    fDualEv p K s σ (fTeich p K s x) = ⟨x, (fontaineModel p).D x⟩ := by
  rw [fTeich, fDualEv_incl, Fontaine.frob_br]
  exact TrivSqZeroExt.ext (((fontaineModel p).fst_dual _).trans ((fontaineModel p).bracket_spec hx))
    ((fontaineModel p).D_of hx)

variable [IsGalois ℚ K]

private lemma fDualSq (s : ℕ) (σ : Fontaine.Branch p K) (x : SCoef p K)
    (h : fDualEv p K s σ x = 0) :
    etaSlot (p := p) (K := K) (s, σ) ^ 2 ∣ x := by
  obtain ⟨y, rfl⟩ := (evOC_eq_zero_iff_etaSlot_dvd (p := p) (K := K) (s, σ) x).mp (Subtype.ext (by
    change (fontaineModel p).ev s σ x = 0
    rw [← fst_fDualEv, h]; rfl))
  obtain ⟨z, hz⟩ := etaSlot_dvd_xi (p := p) (K := K) (s, σ)
  have h2 : snd (fDualEv p K s σ ((fontaineModel p).xi K s * y)) = 0 := by
    have hxi : (fontaineModel p).xi K s * y = (etaSlot (p := p) (K := K) (s, σ) * y) * z := by
      rw [hz]; ring
    rw [hxi, map_mul, h, zero_mul]
    rfl
  rw [map_mul, DualNumber.snd_mul, fDualEv_xi, fst_fDualEv] at h2
  rw [sq]
  have hy0 : (fontaineModel p).ev s σ y = 0 := by simpa using h2
  exact mul_dvd_mul_left _ ((evOC_eq_zero_iff_etaSlot_dvd (p := p) (K := K) (s, σ) y).mp (Subtype.ext hy0))

private lemma fContact_discr [LinearOrder (Fontaine.Branch p K)] (s : ℕ) :
    Real.log ‖(discr K : ℂ_[p])‖ ≥
      2 * ∑ σ : Fontaine.Branch p K, ∑ τ ∈ Finset.univ.filter (· < σ),
        Real.log ‖(fontaineModel p).ev s σ (etaSlot (p := p) (K := K) (s, τ))‖ := by
  let T (σ : Fontaine.Branch p K) := Finset.univ.filter (· < σ)
  let x (σ : Fontaine.Branch p K) := ∏ τ ∈ T σ, etaSlot (p := p) (K := K) (s, τ)
  let M : Matrix (Fontaine.Branch p K) (Fontaine.Branch p K) ℂ_[p] :=
    Matrix.of fun σ τ => (fontaineModel p).ev s σ (x τ)
  have ht : M.BlockTriangular OrderDual.toDual := by
    intro σ τ h
    change (fontaineModel p).ev s σ (∏ υ ∈ T τ, etaSlot (p := p) (K := K) (s, υ)) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, h⟩) (ev_etaSlot (s, σ))
  have hm σ : ‖M σ σ‖ = ∏ τ ∈ T σ, ‖(fontaineModel p).ev s σ (etaSlot (p := p) (K := K) (s, τ))‖ := by
    rw [← norm_prod, ← map_prod]; rfl
  have hp σ τ (h : τ ∈ T σ) : 0 < ‖(fontaineModel p).ev s σ (etaSlot (p := p) (K := K) (s, τ))‖ := by
    have hlt : τ < σ := (Finset.mem_filter.mp h).2
    have hne : evOC (p := p) (K := K) s σ (etaSlot (p := p) (K := K) (s, τ)) ≠ 0 :=
      evOC_etaSlot_ne_zero (τ₁ := (s, τ)) (τ₂ := (s, σ)) (fun e => hlt.ne (congrArg Prod.snd e))
    exact norm_pos_iff.mpr fun h0 => hne (Subtype.ext h0)
  have hdiag σ : 0 < ‖M σ σ‖ := (hm σ).symm ▸ Finset.prod_pos (hp σ)
  have h : ‖M.det‖ ^ 2 ≤ _ := (fontaineModel p).ev_det_bound s x
  rw [M.det_of_isLowerTriangular ht, norm_prod] at h
  refine le_trans (le_of_eq ?_) (Real.log_le_log
    (pow_pos (Finset.prod_pos (fun σ _ => hdiag σ)) _) h)
  rw [Real.log_pow, Real.log_prod (fun σ _ => (hdiag σ).ne'), Nat.cast_ofNat]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  rw [hm, Real.log_prod (fun τ h => (hp σ τ h).ne')]

private lemma fContact_unram (hd : ‖(discr K : ℂ_[p])‖ = 1)
    (s : ℕ) {σ τ : Fontaine.Branch p K} (hne : σ ≠ τ) :
    ‖(fontaineModel p).ev s σ (etaSlot (p := p) (K := K) (s, τ))‖ = 1 := by
  refine ((fontaineModel p).norm_ev_le ..).eq_or_lt.resolve_right fun h => ?_
  refine hne (Fontaine.unram_ext hd fun x => ?_)
  rw [← (fontaineModel p).ev_test s]
  have hdvd : etaSlot (p := p) (K := K) (s, τ) ∣ (fontaineModel p).test s τ x :=
    (evOC_eq_zero_iff_etaSlot_dvd (p := p) (K := K) (s, τ) _).mp
      (Subtype.ext ((fontaineModel p).ev_test_self s τ x))
  exact lt_of_le_of_lt ((fontaineModel p).norm_ev_le_of_dvd _ _ hdvd) h

private lemma fContact_frob (hd : ‖(discr K : ℂ_[p])‖ = 1)
    (s : ℕ) (σ τ : Fontaine.Branch p K) (hm : Fontaine.Match σ τ) :
    ‖(fontaineModel p).ev (s + 1) τ (etaSlot (p := p) (K := K) (s, σ))‖ = ‖(p.val : ℂ_[p])‖ := by
  refine le_antisymm ?_ ?_
  · have h := (fontaineModel p).kernel_prod_bound (ev_etaSlot (p := p) (K := K) (s, σ))
    rwa [Finset.prod_eq_single_of_mem τ (Finset.mem_univ _) ?_] at h
    intro υ _ hne
    refine ((fontaineModel p).norm_ev_le ..).eq_or_lt.resolve_right fun hlt => ?_
    have hu : Fontaine.Match σ υ := by
      intro x
      rw [← (fontaineModel p).ev_succ_test s]
      have hdvd : etaSlot (p := p) (K := K) (s, σ) ∣ (fontaineModel p).test s σ x :=
        (evOC_eq_zero_iff_etaSlot_dvd (p := p) (K := K) (s, σ) _).mp
          (Subtype.ext ((fontaineModel p).ev_test_self s σ x))
      exact lt_of_le_of_lt ((fontaineModel p).norm_ev_le_of_dvd _ _ hdvd) hlt
    exact hne (Fontaine.unram_ext hd (hu.overlap hm))
  · rw [← (fontaineModel p).norm_ev_xi_succ s τ]
    exact (fontaineModel p).norm_ev_le_of_dvd _ _ (etaSlot_dvd_xi (p := p) (K := K) (s, σ))

/-- Concrete `Prism p K` backed by `fontaineModel p`, so `R = SCoef p K`,
`of = (fontaineModel p).const K`, `ev (s, σ) = (fontaineModel p).ev s σ`,
and `eta τ = etaSlot τ`. -/
def fontainePrism : Prism p K where
  R := SCoef p K
  of := (fontaineModel p).const K
  ev i := (fontaineModel p).ev i.1 i.2
  ev_of i := (fontaineModel p).ev_const i.1 i.2
  norm_ev_le_one i := (fontaineModel p).norm_ev_le i.1 i.2
  isTeich x := ∃ y ∈ (fontaineModel p).T, (fontaineModel p).incl K y = x
  teich_zero := ⟨_, (fontaineModel p).T_zero, map_zero _⟩
  teich_one := ⟨_, (fontaineModel p).T.one_mem, map_one _⟩
  teich_mul := by
    rintro _ _ ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩
    exact ⟨_, (fontaineModel p).T.mul_mem hx hy, map_mul ..⟩
  teich_ne := by
    rintro _ ⟨y, hy, rfl⟩ hn i
    rw [Fontaine.ev_incl]
    exact (fontaineModel p).atShift_T_ne _ hy (fun h => hn (by rw [h, map_zero]))
  teich_consistent := by
    rintro _ ⟨y, hy, rfl⟩ s n σ τ
    rw [Fontaine.ev_incl, Fontaine.ev_incl]
    exact (fontaineModel p).atShift_add_T s n hy
  teich := fTeich p K
  isTeich_teich s x := ⟨_, (fontaineModel p).br_mem s x, rfl⟩
  ev_teich s σ x hx := (Fontaine.ev_incl ..).trans ((fontaineModel p).br_spec s hx)
  xi := (fontaineModel p).xi K
  xi_def s := by rw [Fontaine.xi, Fontaine.ξ, map_sub, map_natCast]; rfl
  eta i := etaSlot (p := p) (K := K) i
  xi_eq_prod s := ((fontaineModel p).factor K s).choose_spec.1
  xi_regular := (fontaineModel p).xi_regular K
  ker i x := by
    have h := evOC_eq_zero_iff_etaSlot_dvd (p := p) (K := K) i x
    exact ⟨fun hx => h.mp (Subtype.ext hx), fun hd => congrArg Subtype.val (h.mpr hd)⟩
  ev_eta_ne hne h0 := evOC_etaSlot_ne_zero (Ne.symm hne) (Subtype.ext h0)
  D := (fontaineModel p).D
  D_zero := (fontaineModel p).D_zero
  D_add := (fontaineModel p).D_add
  D_mul := (fontaineModel p).D_mul
  clear i a b x z hx hz h he := by
    apply fDualSq
    rw [map_sub, map_mul, map_mul, map_add, map_mul, map_mul]
    apply TrivSqZeroExt.ext <;>
      simp only [fst_sub, snd_sub, fst_add, snd_add, fst_mul, DualNumber.snd_mul] <;>
      simp [fDualEv_teich p K _ _ hz, fDualEv_teich p K _ _ hx, fDualEv_teich p K _ _ h,
        fDualEv_const, fDualEv_xi, he] <;> ring
  contact_discr := fContact_discr p K
  contact_unram := fContact_unram p K
  contact_frob := fContact_frob p K

lemma fontainePrism_lifts : (fontainePrism p K).Lifts where
  lift m A B _ _ hp c o f := by
    obtain ⟨g, hg⟩ := (fontaineModel p).lift m hp c
    refine ⟨(fontaineModel p).pair (f.comp g) o, (fontaineModel p).pair_const _ _, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hθ⟩ := hg y hy
    refine ⟨z, ((fontaineModel p).pair_incl ..).trans (congrArg f hz),
      fun σ => (Fontaine.ev_incl ..).trans ?_⟩
    rw [(fontaineModel p).atShift_T _ hy, hθ, pow_zero, pow_one]
  hom_ext hp f g ho ht := by
    have h := (fontaineModel p).hom_ext hp (f.comp ((fontaineModel p).incl K))
      (g.comp ((fontaineModel p).incl K)) (fun x hx => ht _ ⟨x, hx, rfl⟩)
    exact (fontaineModel p).pair_ext (RingHom.congr_fun h) ho

end ConcretePrism

/-! ## 2. Compatible `(C_A, C_S)` placement and realized `Frame` on `Build.X Z b` -/

section ConcreteFrame

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (b : Budget v.resPrime)

local notation "u" => Z.U.toFilter
local notation "G" => GermRing u
local notation "mk" => GermRing.mk u

private def secHom : OC v.resPrime →+* G Z.R where
  toFun x := mk (Z.sec x)
  map_one' := by
    rw [← map_one mk, GermRing.eq]
    exact Eventually.of_forall Z.sec_one
  map_zero' := by
    rw [GermRing.eq_zero]
    exact Eventually.of_forall Z.sec_zero
  map_add' x y := by
    rw [← map_add, GermRing.eq]
    exact Z.sec_add x.property y.property
  map_mul' x y := by
    rw [← map_mul, GermRing.eq]
    exact Z.sec_mul x.property y.property

private def secRed (k : ℕ) : OC v.resPrime →+* G (fun j => Red k (Z.R j)) :=
  (GermRing.map (fun _ => Red.mk k)).comp (secHom Z)

private lemma secRed_def (k : ℕ) (x : OC v.resPrime) :
    secRed Z k x = mk (fun j => Red.mk k (Z.sec x j)) :=
  GermRing.map_mk _ _

private def liftWittGerm :
    Ainf v.resPrime →+* WittVector v.resPrime.val (G (fun j => Red v.resPrime.val (Z.R j))) :=
  ((fontaineModel v.resPrime).lift (2 * b.n)
    (GermRing.cast_zero (fun _ => Red.cast_self)) (secRed Z v.resPrime.val)).choose

private lemma liftWittGerm_spec {x : Ainf v.resPrime} (hx : x ∈ (fontaineModel v.resPrime).T) :
    ∃ z : OC v.resPrime,
      liftWittGerm Z b x = WittVector.teichmuller v.resPrime.val (secRed Z v.resPrime.val z) ∧
      (fontaineModel v.resPrime).θ x = (z : ℂ_[v.resPrime]) ^ (v.resPrime.val ^ (2 * b.n)) :=
  ((fontaineModel v.resPrime).lift (2 * b.n)
    (GermRing.cast_zero (fun _ => Red.cast_self)) (secRed Z v.resPrime.val)).choose_spec x hx

private def germA : Ainf v.resPrime →+* G (Build.T Z b.n) :=
  GermRing.witt.comp (liftWittGerm Z b)

private def germS : SCoef v.resPrime K →+* G (Build.X Z b) :=
  (fontaineModel v.resPrime).pair
    ((GermRing.map (fun _ => Over.l)).comp (germA Z b))
    ((GermRing.mk u).comp (RingHom.pi fun _ => Over.r))

private def repA (a : Ainf v.resPrime) : ∀ j, Build.T Z b.n j :=
  (GermRing.surj u (germA Z b a)).choose

private lemma mk_repA (a : Ainf v.resPrime) : mk (repA Z b a) = germA Z b a :=
  (GermRing.surj u (germA Z b a)).choose_spec

private def repS (s : SCoef v.resPrime K) : ∀ j, Build.X Z b j :=
  (GermRing.surj u (germS Z b s)).choose

private lemma mk_repS (s : SCoef v.resPrime K) : mk (repS Z b s) = germS Z b s :=
  (GermRing.surj u (germS Z b s)).choose_spec

/-- Concrete `Ainf v.resPrime`-action on `Build.T Z b.n`. -/
def coeffA : Coeff Z.U (Ainf v.resPrime) (Build.T Z b.n) where
  rep := repA Z b
  one := (GermRing.eq (y := 1)).mp (by rw [mk_repA, map_one, map_one])
  add a₁ a₂ := (GermRing.eq (y := repA Z b a₁ + repA Z b a₂)).mp (by
    rw [mk_repA, map_add, map_add, mk_repA, mk_repA])
  mul a₁ a₂ := (GermRing.eq (y := repA Z b a₁ * repA Z b a₂)).mp (by
    rw [mk_repA, map_mul, map_mul, mk_repA, mk_repA])

/-- Concrete `SCoef v.resPrime K`-action on `Build.X Z b`, strictly compatible with `coeffA Z b` via `Over.l`. -/
def coeffS : Coeff Z.U (SCoef v.resPrime K) (Build.X Z b) where
  rep := repS Z b
  one := (GermRing.eq (y := 1)).mp (by rw [mk_repS, map_one, map_one])
  add s₁ s₂ := (GermRing.eq (y := repS Z b s₁ + repS Z b s₂)).mp (by
    rw [mk_repS, map_add, map_add, mk_repS, mk_repS])
  mul s₁ s₂ := (GermRing.eq (y := repS Z b s₁ * repS Z b s₂)).mp (by
    rw [mk_repS, map_mul, map_mul, mk_repS, mk_repS])

lemma coeffA_mk (a : Ainf v.resPrime) : mk ((coeffA Z b).rep a) = germA Z b a :=
  mk_repA Z b a

lemma coeffS_mk (s : SCoef v.resPrime K) : mk ((coeffS Z b).rep s) = germS Z b s :=
  mk_repS Z b s

lemma coeffS_incl (a : Ainf v.resPrime) :
    ∀ᶠ j in Z.U, (coeffS Z b).rep ((fontaineModel v.resPrime).incl K a) j =
      Over.l ((coeffA Z b).rep a j) := by
  rw [← GermRing.eq, coeffS_mk, germS]
  have h1 := (fontaineModel v.resPrime).pair_incl (K := K)
    ((GermRing.map (fun _ => Over.l)).comp (germA Z b))
    ((GermRing.mk u).comp (RingHom.pi fun _ => Over.r)) a
  rw [h1]
  change GermRing.map (fun _ => Over.l) (germA Z b a) = _
  rw [← coeffA_mk, GermRing.map_mk]

lemma coeffS_const (x : 𝓞 K) :
    ∀ᶠ j in Z.U, (coeffS Z b).rep ((fontaineModel v.resPrime).const K x) j = Over.r x := by
  rw [← GermRing.eq, coeffS_mk, germS, (fontaineModel v.resPrime).pair_const]; rfl

set_option maxHeartbeats 400000 in
lemma coeffA_teich (y : V0 v.resPrime) (hy : y ≠ 0) :
    ∃ z : OC v.resPrime, (z : ℂ_[v.resPrime]) ≠ 0 ∧
      (valDomainV0 v.resPrime).val y = (v.resPrime.val : ℝ) ^ (2 * b.n) * (-Real.log ‖(z : ℂ_[v.resPrime])‖) ∧
      ∀ᶠ j in Z.U, (coeffA Z b).rep (WittVector.teichmuller v.resPrime.val y) j =
        W.teich (Red.mk v.resPrime.val (Z.sec z j)) := by
  obtain ⟨z, hz, hθ⟩ := liftWittGerm_spec Z b (x := WittVector.teichmuller v.resPrime.val y) ⟨y, rfl⟩
  have h1 : (y.untilt : ℂ_[v.resPrime]) = (z : ℂ_[v.resPrime]) ^ (v.resPrime.val ^ (2 * b.n)) :=
    (ainfTheta_teich v.resPrime y).symm.trans hθ
  have hz_ne : (z : ℂ_[v.resPrime]) ≠ 0 := fun h0 =>
    v0_untilt_ne_zero hy (by rw [h1, h0, zero_pow (pow_ne_zero _ v.resPrime.prop.ne_zero)])
  have hval : (valDomainV0 v.resPrime).val y =
      (v.resPrime.val : ℝ) ^ (2 * b.n) * (-Real.log ‖(z : ℂ_[v.resPrime])‖) := by
    rw [valDomainV0_val_of_ne_zero hy, h1, norm_pow, Real.log_pow, Nat.cast_pow]
    ring
  have hrep : ∀ᶠ j in Z.U, (coeffA Z b).rep (WittVector.teichmuller v.resPrime.val y) j =
      W.teich (Red.mk v.resPrime.val (Z.sec z j)) := by
    rw [← GermRing.eq, coeffA_mk]
    change GermRing.witt (liftWittGerm Z b (WittVector.teichmuller v.resPrime.val y)) = _
    rw [hz, secRed_def, GermRing.witt_teich]
  exact ⟨z, hz_ne, hval, hrep⟩

lemma coeffA_natCast (n : ℕ) :
    ∀ᶠ j in Z.U, (coeffA Z b).rep (n : Ainf v.resPrime) j = (n : Build.T Z b.n j) := by
  rw [← GermRing.eq, coeffA_mk, map_natCast]
  exact (map_natCast mk n).symm

variable [IsGalois ℚ K]

lemma coeffS_placed : Build.Placed (P := fontainePrism v.resPrime K) Z b (coeffS Z b) where
  compatibility x := by
    filter_upwards [coeffS_const Z b x] with j hj
    exact hj.trans (Build.lit_modO Z b j x).symm
  teich := by
    rintro _ ⟨a, ⟨y, rfl⟩, rfl⟩ hne
    have hy : y ≠ 0 := fun h0 => hne (by
      subst h0; rw [WittVector.teichmuller_zero]; exact ((fontaineModel v.resPrime).incl K).map_zero)
    obtain ⟨z, hz_ne, hval, hrep⟩ := coeffA_teich Z b y hy
    refine ⟨(z : ℂ_[v.resPrime]), z.property, hz_ne, ?_, ?_⟩
    · intro i
      have hx : (fontainePrism v.resPrime K).isTeich
          ((fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime.val y)) :=
        ⟨_, ⟨y, rfl⟩, rfl⟩
      rw [(fontainePrism v.resPrime K).teich_w hx i (0, i.2)]
      unfold Prism.w
      change -Real.log ‖(fontaineModel v.resPrime).ev 0 i.2
          ((fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime.val y))‖ /
          (v.resPrime.val : ℝ) ^ 0 = _
      have hev0 : (fontaineModel v.resPrime).ev 0 i.2
          ((fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime.val y)) =
          (y.untilt : ℂ_[v.resPrime]) := by
        rw [(fontaineModel v.resPrime).ev_incl 0 i.2 (WittVector.teichmuller v.resPrime.val y),
          (fontaineModel v.resPrime).atShift_T 0 ⟨y, rfl⟩, pow_zero, pow_one]
        exact ainfTheta_teich v.resPrime y
      rw [pow_zero, div_one, hev0]
      have hvy : (valDomainV0 v.resPrime).val y = -Real.log ‖(y.untilt : ℂ_[v.resPrime])‖ := by
        change (if y = 0 then 0 else -Real.log ‖(y.untilt : ℂ_[v.resPrime])‖) = _
        exact ite_eq_right hy
      exact hvy.symm.trans hval
    · filter_upwards [coeffS_incl Z b (WittVector.teichmuller v.resPrime.val y), hrep] with j h1 h2
      rw [h1, h2]
  eta s τ := by
    let evH : SCoef v.resPrime K →+* G (Build.Q Z b) :=
      (secRed Z (v.resPrime.val ^ b.n)).comp
        (((fontaineModel v.resPrime).ev s (emb v τ)).codRestrict (OC v.resPrime)
          ((fontaineModel v.resPrime).norm_ev_le s (emb v τ)))
    have hcomp : (GermRing.map (Build.listen Z b s τ)).comp (germS Z b) = evH := by
      apply (fontainePrism_lifts v.resPrime K).hom_ext
      · refine ⟨b.n, ?_⟩
        rw [← Nat.cast_pow]
        exact GermRing.cast_zero (fun _ => Red.cast_self)
      · intro x
        change GermRing.map (Build.listen Z b s τ) (germS Z b ((fontaineModel v.resPrime).const K x)) =
          secRed Z (v.resPrime.val ^ b.n)
            ⟨(fontaineModel v.resPrime).ev s (emb v τ) ((fontaineModel v.resPrime).const K x), _⟩
        rw [germS, (fontaineModel v.resPrime).pair_const]
        change GermRing.map (Build.listen Z b s τ) (GermRing.mk u (fun _ => Over.r x)) = _
        rw [GermRing.map_mk, secRed_def, GermRing.eq]
        refine Eventually.of_forall fun j => ?_
        change Build.listen Z b s τ j (Over.r x) =
          Red.mk (v.resPrime.val ^ b.n)
            (Z.sec ((fontaineModel v.resPrime).ev s (emb v τ) ((fontaineModel v.resPrime).const K x)) j)
        rw [Build.listen_r, Build.branch_def, (fontaineModel v.resPrime).ev_const, emb_apply,
          ← Z.sec_embedding]
        rfl
      · rintro _ ⟨a, ⟨y, rfl⟩, rfl⟩
        obtain ⟨z, hz, hθ⟩ := liftWittGerm_spec Z b (x := WittVector.teichmuller v.resPrime.val y) ⟨y, rfl⟩
        have hpi := (fontaineModel v.resPrime).pair_incl (K := K)
          ((GermRing.map (fun _ => Over.l)).comp (germA Z b))
          ((GermRing.mk u).comp (RingHom.pi fun _ => Over.r))
          (WittVector.teichmuller v.resPrime.val y)
        change GermRing.map (Build.listen Z b s τ)
            (germS Z b ((fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime.val y))) =
          secRed Z (v.resPrime.val ^ b.n) ⟨(fontaineModel v.resPrime).ev s (emb v τ) _, _⟩
        rw [germS, hpi]
        change GermRing.map (Build.listen Z b s τ)
            (GermRing.map (fun _ => Over.l) (GermRing.witt (liftWittGerm Z b (WittVector.teichmuller v.resPrime.val y)))) = _
        rw [hz, secRed_def, GermRing.witt_teich, GermRing.map_mk, GermRing.map_mk, secRed_def, GermRing.eq]
        have hev : (fontaineModel v.resPrime).ev s (emb v τ)
            ((fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime.val y)) =
            (z : ℂ_[v.resPrime]) ^ (v.resPrime.val ^ (2 * b.n + s)) := by
          rw [(fontaineModel v.resPrime).ev_incl s (emb v τ) (WittVector.teichmuller v.resPrime.val y),
            (fontaineModel v.resPrime).atShift_T s ⟨y, rfl⟩, hθ, ← pow_mul, ← pow_add]
        filter_upwards [Z.sec_pow z.property (v.resPrime.val ^ (2 * b.n + s))] with j hj
        rw [Build.listen_l, Build.late, W.late_teich, hev, hj]
    have h0 := DFunLike.congr_fun hcomp (etaSlot (p := v.resPrime) (K := K) (s, emb v τ))
    rw [RingHom.comp_apply, ← coeffS_mk, GermRing.map_mk] at h0
    have hev0 : evH (etaSlot (p := v.resPrime) (K := K) (s, emb v τ)) = 0 := by
      have hsub : (((fontaineModel v.resPrime).ev s (emb v τ)).codRestrict (OC v.resPrime)
          ((fontaineModel v.resPrime).norm_ev_le s (emb v τ)))
          (etaSlot (p := v.resPrime) (K := K) (s, emb v τ)) = 0 :=
        Subtype.ext (ev_etaSlot (s, emb v τ))
      change secRed Z (v.resPrime.val ^ b.n) _ = 0
      rw [hsub, map_zero]
    rw [hev0, GermRing.eq_zero] at h0
    exact h0

variable [Z.WindowLaws] (hκ : 0 < κ)

private def reindexEmb (v : FinPlace K) : Gal(K/ℚ) ≃ (K →+* ℂ_[v.resPrime]) :=
  Equiv.ofBijective (emb v) (by
    classical
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun σ τ h => ?_, ?_⟩
    · apply inv_injective
      ext x
      apply v.embedding.injective
      exact (algebraMap _ ℂ_[v.resPrime]).injective (DFunLike.congr_fun h x)
    · rw [NumberField.Embeddings.card, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank])

private def buildGhost (s : Slot v.resPrime K) (I : Sector) (g : Strip b) :
    BProbe Z.series I (Build.X Z b) :=
  if hs : s.1 ≤ b.shifts then
    ((Build.high Z hκ b hs).heights I g).pull
      (fun j => (Build.listen Z b s.1 ((reindexEmb v).symm s.2) j).toAddMonoidHom)
  else ⊥

private lemma buildGhost_tracks {s : Slot v.resPrime K} (hs : s.1 ≤ b.shifts) (I : Sector) :
    Tracks (buildGhost Z b hκ s I) := by
  unfold buildGhost
  simp only [dite_eq_left_of_eq_true (eq_true hs)]
  exact ((Build.high Z hκ b hs).tracks I).pull _

private lemma buildGhost_le {s : Slot v.resPrime K} (hs : s.1 ≤ b.shifts) (I : Sector) (g : Strip b) :
    buildGhost Z b hκ s I g ≤ Build.mainProbe Z hκ b I g := by
  refine BProbe.le_iff.mpr fun W x hx => ?_
  obtain ⟨ht, hb⟩ := Build.has_main.mp hx
  rw [buildGhost, dite_eq_left_of_eq_true (eq_true hs), BProbe.has_pull]
  let τ := (reindexEmb v).symm s.2
  refine ⟨ht, (World.has_sum (d := Finset.univ) (fun i _ =>
    (Build.high Z hκ b hs).has_mul (fun j => Build.branch Z b τ j (Over.basis K i))
      (Build.has_late Z hκ b hs g (hb i)))).congr
    (Eventually.of_forall fun j => funext fun ω => ?_)⟩
  change _ = Build.listen Z b _ _ _ _
  rw [Finset.sum_apply, Finset.sum_apply, Build.listen_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

private lemma buildGhost_killed {s : Slot v.resPrime K} (hs : s.1 ≤ b.shifts) (I : Sector) (g : Strip b) :
    (buildGhost Z b hκ s I g).pull ((coeffS Z b).act ((fontainePrism v.resPrime K).eta s)) = ⊥ := by
  rw [buildGhost, dite_eq_left_of_eq_true (eq_true hs), BProbe.pull_pull]
  let τ := (reindexEmb v).symm s.2
  have he : emb v τ = s.2 := (reindexEmb v).apply_symm_apply _
  have h := (coeffS_placed Z b).eta s.1 τ
  rw [he, Prod.mk.eta] at h
  refine (BProbe.pull_congr _ (h.mono fun j hj x => ?_)).trans (BProbe.pull_zero _)
  change Build.listen Z b s.1 τ j ((coeffS Z b).rep _ j * x) = 0
  rw [map_mul, hj, zero_mul]

/-- Concrete realized `Frame Z.series (fontainePrism v.resPrime K) b` on `Build.X Z b`
with `F = Build.mainProbe Z hκ b` and `C = coeffS Z b`. -/
def buildFrame : Frame Z.series (fontainePrism v.resPrime K) b where
  X := Build.X Z b
  literal := Build.lit Z b
  C := coeffS Z b
  compatible := (coeffS_placed Z b).compatibility
  «F» := Build.mainProbe Z hκ b
  cap_F _ _ := Build.cap_main
  ceil_F _ _ := Build.tracks_main.ceil
  sup_F _ := Build.tracks_main.sup
  cool_F _ := Build.tracks_main.cool
  interp_F _ := Build.tracks_main.curved
  saturate _ _ _ _ hD hg _ := Build.saturate_main hD hg
  stable _ _ := Build.stable_main
  teich := Build.teich_main (coeffS_placed Z b)
  gate a := Build.gate_main a
  ghost := buildGhost Z b hκ
  ghost_le := buildGhost_le Z b hκ
  ghost_killed := buildGhost_killed Z b hκ
  sup_ghost hs I := (buildGhost_tracks Z b hκ hs I).sup
  interp_ghost hs I := (buildGhost_tracks Z b hκ hs I).curved
  cap_ghost_le hs I g := by
    rw [buildGhost, dite_eq_left_of_eq_true (eq_true hs)]
    apply (BProbe.cap_pull_le ..).trans
    simp [Project.cap]
  le_cap_ghost hs I _ _ _ hD hg _ := by
    rw [buildGhost, dite_eq_left_of_eq_true (eq_true hs)]
    exact Build.le_cap_high Z hκ b hs I hD hg _

lemma buildFrame_realized : Realized (buildFrame Z b hκ) := by
  intro n hn τ g W c x ht ha
  let l (j : Z.ι) (z : 𝓞 K) := Build.lit Z b j (modO _ z)
  let y := τ⁻¹ • x
  let z : W.Val Z.R := fun j ω => Z.glob j (y j ω)
  change W.Has ((buildGhost Z b hκ (n, emb v τ) c.J g).raw.focus c.I 0) (fun j ω => l j (x j ω)) ↔ _
  have ty : W.Typed c.I y := ht.map (fun _ => (τ⁻¹ • ·))
  have ay : W.At 0 y := ha.map (fun _ => (τ⁻¹ • ·))
  have em : (reindexEmb v).symm (emb v τ) = τ := (reindexEmb v).symm_apply_apply τ
  rw [buildGhost, dite_eq_left_of_eq_true (eq_true (show (n, emb v τ).1 ≤ b.shifts from hn)), em,
      BProbe.raw_pull, ← Probe.pull_focus _ _ _ c.le, World.has_pull,
      and_iff_right (World.has_tap.mpr ⟨ht.map l, ha.map l⟩)]
  have e : (fun j ω => (Build.listen Z b n τ j).toAddMonoidHom (l j (x j ω))) =
      fun j ω => (Red.mk _).toAddMonoidHom (z j ω) := by
    funext j ω
    change Build.listen _ _ _ _ _ (Build.lit _ _ _ (modO _ _)) = _
    rw [Build.lit_modO, Build.listen_r, Build.branch_def]
    rfl
  rw [e]
  have hp := (Build.high Z hκ b hn).has_focus c g z
  rw [and_iff_right (World.has_tap.mpr ⟨ty.map _, ay.map _⟩)] at hp
  rw [← hp]
  exact ⟨fun h => ⟨ty, ay, h⟩, fun h => h.has⟩

end ConcreteFrame

/-! ## 3. Concrete `ColumnFrame` on `Build.base Z hκ b I (pieceStrip b D z)` -/

section ConcreteColumnFrame

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)

/-- Constant-energy piece strip `r ↦ if r ∈ D then val z / r else 0` (for `val z ≤ b.energy`). -/
def pieceStrip (D : Band) (z : V0 v.resPrime) : Strip b :=
  Strip.clip b (D.lid 0 0 ((valDomainV0 v.resPrime).val z)) (D.window_lid 0 0 _)

omit [IsGalois ℚ K] in
lemma pieceStrip_apply {D : Band} {z : V0 v.resPrime} (hle : (valDomainV0 v.resPrime).val z ≤ b.energy)
    {r : ℝ} (hr : 0 < r) :
    pieceStrip b D z r = if r ∈ D then (valDomainV0 v.resPrime).val z / r else 0 := by
  have hv : 0 ≤ (valDomainV0 v.resPrime).val z := (valDomainV0 v.resPrime).val_nonneg z
  have hlow : r * D.lid 0 0 ((valDomainV0 v.resPrime).val z) r ≤ b.energy := by
    by_cases hD : r ∈ D
    · rw [D.lid_of_mem _ _ _ hD, zero_add, max_eq_right (div_nonneg hv hr.le),
        mul_div_cancel₀ _ hr.ne']
      exact hle
    · rw [D.lid_of_notMem _ _ _ hD, mul_zero]; exact b.pos.le
  rw [pieceStrip, Strip.clip_of_low hr hlow]
  by_cases hD : r ∈ D
  · rw [D.lid_of_mem _ _ _ hD, zero_add, max_eq_right (div_nonneg hv hr.le), ite_eq_left hD]
  · rw [D.lid_of_notMem _ _ _ hD, ite_eq_right hD]

omit [IsGalois ℚ K] in
lemma pieceStrip_area {D : Band} {z : V0 v.resPrime} (hle : (valDomainV0 v.resPrime).val z ≤ b.energy) :
    (pieceStrip b D z).area = (valDomainV0 v.resPrime).val z * D.width := by
  have hv : 0 ≤ (valDomainV0 v.resPrime).val z := (valDomainV0 v.resPrime).val_nonneg z
  have heq : (fun r => pieceStrip b D z r) =
      fun r => D.lid 0 0 ((valDomainV0 v.resPrime).val z) r - 0 := by
    funext r
    rcases lt_or_ge 0 r with hr | hr
    · rw [pieceStrip_apply b hle hr, sub_zero]
      by_cases hD : r ∈ D
      · rw [ite_eq_left hD, D.lid_of_mem _ _ _ hD, zero_add, max_eq_right (div_nonneg hv hr.le)]
      · rw [ite_eq_right hD, D.lid_of_notMem _ _ _ hD]
    · have hnot : r ∉ D := fun hD => not_lt.mpr hr (D.mem_pos hD)
      rw [(pieceStrip b D z).off hr, D.lid_of_notMem _ _ _ hnot, sub_zero]
  rw [Strip.area, heq, D.integral_lid 0 0 ((valDomainV0 v.resPrime).val z) (fun r hD => by
    rw [zero_add]; exact div_nonneg hv (D.mem_pos hD).le)]
  ring

omit [IsGalois ℚ K] in
private lemma base_stable (I : Sector) (g : Strip b) : (Build.base Z hκ b I g).Stable := by
  intro x
  refine BProbe.le_iff.mpr fun W y hy => BProbe.has_pull.mpr ⟨hy.mono (Build.base Z hκ b I g).floor, ?_⟩
  exact (Build.deep Z hκ b le_rfl).has_mul x hy

omit [IsGalois ℚ K] in
private lemma base_cap (I : Sector) (g : Strip b) :
    (Build.base Z hκ b I g).cap = (b.n : ℝ) * g.area := by
  rw [Build.base, Project.cap]
  simp

omit [IsGalois ℚ K] in
private lemma base_kill_p_pow (I : Sector) (g : Strip b) :
    (coeffA Z b).star ((v.resPrime.val : Ainf v.resPrime) ^ b.n) (Build.base Z hκ b I g) = ⊥ := by
  have h0 : ∀ᶠ j in Z.U, (coeffA Z b).rep ((v.resPrime.val : Ainf v.resPrime) ^ b.n) j = 0 := by
    have hnat := coeffA_natCast Z b (v.resPrime.val ^ b.n)
    filter_upwards [hnat] with j hj
    rw [← Nat.cast_pow, hj, Build.t_cast]
  refine (BProbe.pull_congr _ (h0.mono fun j hj x => ?_)).trans (BProbe.pull_zero _)
  change (coeffA Z b).rep ((v.resPrime.val : Ainf v.resPrime) ^ b.n) j * x = 0
  rw [hj, zero_mul]

private lemma base_loss_p_exact (I : Sector) (g : Strip b) :
    (Build.base Z hκ b I g).cap -
      ((coeffA Z b).star (v.resPrime.val : Ainf v.resPrime) (Build.base Z hκ b I g)).cap = g.area := by
  have h1 := loss_p_base Z hκ b (buildFrame Z b hκ) (fun _ => RingEquiv.refl _)
    (fun I' g' => by change (Build.mainProbe Z hκ b I' g').pull (fun _ => AddMonoidHom.id _) = _; exact BProbe.pull_id _) I g
  have hrep : ∀ᶠ j in Z.U, ∀ x : Build.T Z b.n j,
      (coeffA Z b).act (v.resPrime.val : Ainf v.resPrime) j x =
        AddMonoidHom.mulLeft (v.resPrime.val : Build.T Z b.n j) x := by
    filter_upwards [coeffA_natCast Z b v.resPrime.val] with j hj x
    change (coeffA Z b).rep (v.resPrime.val : Ainf v.resPrime) j * x = (v.resPrime.val : Build.T Z b.n j) * x
    rw [hj]
  rwa [Coeff.star, BProbe.pull_congr _ hrep]

set_option maxHeartbeats 400000 in
private lemma base_star_p_pow_sub_one_eq_ker (I : Sector) (g : Strip b) :
    (coeffA Z b).star ((v.resPrime.val : Ainf v.resPrime) ^ (b.n - 1)) (Build.base Z hκ b I g) =
      kerMap ((coeffA Z b).act (v.resPrime.val : Ainf v.resPrime)) (Build.base Z hκ b I g) := by
  have hbn : 1 ≤ b.n := le_trans (by decide) b.big
  let P := Build.base Z hκ b I g
  have hle : (coeffA Z b).star ((v.resPrime.val : Ainf v.resPrime) ^ (b.n - 1)) P ≤
      kerMap ((coeffA Z b).act (v.resPrime.val : Ainf v.resPrime)) P := by
    rw [le_kerMap]
    refine ⟨(coeffA Z b).star_le (base_stable Z hκ b I g) _, ?_⟩
    change (coeffA Z b).star (v.resPrime.val : Ainf v.resPrime)
      ((coeffA Z b).star ((v.resPrime.val : Ainf v.resPrime) ^ (b.n - 1)) P) = ⊥
    rw [← Coeff.star_mul, ← pow_succ, Nat.sub_add_cancel hbn]
    exact base_kill_p_pow Z hκ b I g
  have hker_cap : (kerMap ((coeffA Z b).act (v.resPrime.val : Ainf v.resPrime)) P).cap = g.area := by
    rw [cap_kerMap]
    exact base_loss_p_exact Z hκ b I g
  have hloss_pow : ∀ k : ℕ,
      P.cap - ((coeffA Z b).star ((v.resPrime.val : Ainf v.resPrime) ^ k) P).cap ≤ (k : ℝ) * g.area := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Coeff.star_one, sub_self, Nat.cast_zero, zero_mul]
    | succ k ih =>
      have hstep : ((coeffA Z b).star ((v.resPrime.val : Ainf v.resPrime) ^ k) P).cap -
          ((coeffA Z b).star ((v.resPrime.val : Ainf v.resPrime) ^ (k + 1)) P).cap ≤ g.area := by
        rw [pow_succ, Coeff.star_mul]
        exact (pull_loss_mono ((coeffA Z b).act (v.resPrime.val : Ainf v.resPrime))
          ((coeffA Z b).star_le (base_stable Z hκ b I g) _)).trans_eq
          (base_loss_p_exact Z hκ b I g)
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith
  refine eq_of_cap_le hle ?_
  have hbound := hloss_pow (b.n - 1)
  rw [base_cap Z hκ b I g, Nat.cast_sub hbn, Nat.cast_one] at hbound
  rw [hker_cap]
  linarith

omit [IsGalois ℚ K] in
private lemma base_star_teich (I : Sector) {y : V0 v.resPrime} (hy : y ≠ 0) (f : Strip b) :
    (coeffA Z b).star (WittVector.teichmuller v.resPrime.val y) (Build.base Z hκ b I f) =
      Build.base Z hκ b I (f.tilt ((valDomainV0 v.resPrime).val y)) := by
  obtain ⟨z, hz_ne, hval, hrep⟩ := coeffA_teich Z b y hy
  have hcongr : (coeffA Z b).star (WittVector.teichmuller v.resPrime.val y) (Build.base Z hκ b I f) =
      (Build.base Z hκ b I f).pull
        (fun j => AddMonoidHom.mulLeft (W.teich (Red.mk v.resPrime.val (Z.sec z j)))) := by
    rw [Coeff.star]
    exact BProbe.pull_congr _ (hrep.mono fun j hj x => by
      change (coeffA Z b).rep (WittVector.teichmuller v.resPrime.val y) j * x =
        W.teich (Red.mk v.resPrime.val (Z.sec z j)) * x
      rw [hj])
  rw [hcongr]
  refine Build.base_teich Z hκ b I z.property hz_ne fun r hr => ?_
  rw [← hval]
  have hv : 0 ≤ (valDomainV0 v.resPrime).val y := (valDomainV0 v.resPrime).val_nonneg y
  exact Strip.tilt_apply f hv hr

/-- Concrete `ColumnFrame` on `Build.base Z hκ b I (pieceStrip b D z)` (`spectral-main.tex` §6.3). -/
def baseColumnFrame (I : Sector) (D : Band) (z : V0 v.resPrime) (hz : z ≠ 0)
    (hle : (valDomainV0 v.resPrime).val z ≤ b.energy) :
    ColumnFrame Z.series I v.resPrime where
  X := Build.T Z b.n
  C := coeffA Z b
  F := Build.base Z hκ b I (pieceStrip b D z)
  Lw := b.n
  hL := le_trans (by decide) b.big
  z := z
  hz := hz
  R_I := D.width
  hR := by
    rw [Band.width, sub_nonneg]
    exact one_div_le_one_div_of_le D.pos D.lt.le
  stable := base_stable Z hκ b I _
  kill_pL := base_kill_p_pow Z hκ b I _
  kill_z := by
    rw [base_star_teich Z hκ b I hz]
    have hbot : (pieceStrip b D z).tilt ((valDomainV0 v.resPrime).val z) = ⊥ := by
      apply Strip.ext_pos; intro r hr
      have hv : 0 ≤ (valDomainV0 v.resPrime).val z := (valDomainV0 v.resPrime).val_nonneg z
      rw [Strip.tilt_apply _ hv hr, pieceStrip_apply b hle hr, Strip.bot_apply]
      split_ifs
      · simp
      · exact max_eq_left (by linarith [div_nonneg hv hr.le])
    rw [hbot, ← cap_eq_zero, base_cap Z hκ b I ⊥]
    simp [Strip.area]
  cap_F := by
    rw [base_cap Z hκ b I, pieceStrip_area b hle]
    ring
  one_col_bound := by
    intro y hy A hAF hAp hAy
    let P := Build.base Z hκ b I (pieceStrip b D z)
    let Kp := kerMap ((coeffA Z b).act (v.resPrime.val : Ainf v.resPrime)) P
    have hAKp : A ≤ Kp := le_kerMap.mpr ⟨hAF, hAp⟩
    have hA_ker : A ≤ kerMap ((coeffA Z b).act (WittVector.teichmuller v.resPrime.val y)) Kp :=
      le_kerMap.mpr ⟨hAKp, hAy⟩
    have hKp_eq : Kp = (coeffA Z b).star ((v.resPrime.val : Ainf v.resPrime) ^ (b.n - 1)) P :=
      (base_star_p_pow_sub_one_eq_ker Z hκ b I (pieceStrip b D z)).symm
    have hKp_cap : Kp.cap = (pieceStrip b D z).area := by
      rw [cap_kerMap]; exact base_loss_p_exact Z hκ b I _
    let gRem := (pieceStrip b D z).tilt ((valDomainV0 v.resPrime).val y)
    have hpull_y : Kp.pull ((coeffA Z b).act (WittVector.teichmuller v.resPrime.val y)) =
        kerMap ((coeffA Z b).act (v.resPrime.val : Ainf v.resPrime)) (Build.base Z hκ b I gRem) := by
      change (coeffA Z b).star (WittVector.teichmuller v.resPrime.val y) Kp = _
      rw [hKp_eq, Coeff.star_swap, base_star_teich Z hκ b I hy,
        base_star_p_pow_sub_one_eq_ker Z hκ b I gRem]
    have hpull_cap : (Kp.pull ((coeffA Z b).act (WittVector.teichmuller v.resPrime.val y))).cap = gRem.area := by
      rw [hpull_y, cap_kerMap]; exact base_loss_p_exact Z hκ b I gRem
    have hcap_le : A.cap ≤ (pieceStrip b D z).area - gRem.area := by
      have h1 := cap_mono hA_ker
      rwa [cap_kerMap, hKp_cap, hpull_cap] at h1
    refine hcap_le.trans ?_
    have hvy : 0 ≤ (valDomainV0 v.resPrime).val y := (valDomainV0 v.resPrime).val_nonneg y
    have hdiff_le : ∀ r : ℝ,
        pieceStrip b D z r - gRem r ≤
          (D : Set ℝ).indicator (fun r => (valDomainV0 v.resPrime).val y * r⁻¹) r := by
      intro r
      rcases lt_or_ge 0 r with hr | hr
      · by_cases hD : r ∈ D
        · rw [Set.indicator_of_mem hD, Strip.tilt_apply _ hvy hr, pieceStrip_apply b hle hr,
            ite_eq_left hD, div_eq_mul_inv, div_eq_mul_inv]
          linarith [le_max_right (0 : ℝ)
            ((valDomainV0 v.resPrime).val z * r⁻¹ - (valDomainV0 v.resPrime).val y * r⁻¹)]
        · rw [Set.indicator_of_notMem hD, Strip.tilt_apply _ hvy hr, pieceStrip_apply b hle hr,
            ite_eq_right hD, max_eq_left (by linarith [div_nonneg hvy hr.le]), sub_self]
      · have hnot : r ∉ D := fun hD => not_lt.mpr hr (D.mem_pos hD)
        rw [Set.indicator_of_notMem hnot, (pieceStrip b D z).off hr, gRem.off hr, sub_self]
    have hint_diff : Integrable (fun r => pieceStrip b D z r - gRem r) logHaar :=
      (pieceStrip b D z).integral.sub gRem.integral
    have hint_rhs : Integrable ((D : Set ℝ).indicator (fun r => (valDomainV0 v.resPrime).val y * r⁻¹)) logHaar :=
      MeasureTheory.IntegrableOn.integrable_indicator
        (D.integrable_inv.const_mul ((valDomainV0 v.resPrime).val y)) D.measurableSet
    calc (pieceStrip b D z).area - gRem.area
        = ∫ r, (pieceStrip b D z r - gRem r) ∂logHaar := by
            rw [Strip.area, Strip.area, ← integral_sub (pieceStrip b D z).integral gRem.integral]
      _ ≤ ∫ r, (D : Set ℝ).indicator (fun r => (valDomainV0 v.resPrime).val y * r⁻¹) r ∂logHaar :=
            integral_mono hint_diff hint_rhs hdiff_le
      _ = D.width * (valDomainV0 v.resPrime).val y := by
            rw [integral_indicator D.measurableSet, integral_const_mul, D.integral_inv, mul_comm]

end ConcreteColumnFrame

end TwoBand.Jets
