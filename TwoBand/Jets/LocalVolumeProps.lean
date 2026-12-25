import TwoBand.Jets.LocalVolume

/-!
# M1.4b · Local Volume Rules, Real-Shift Extension, Row Changes, Block Separation & Truncation

Completes `spectral-main.tex` §6.3–6.4 (`def:B6volume`, `lem:B3`, `eq:B6depth`, `eq:B6trunc`,
`eq:B6split`, `eq:B6finite`, `eq:B6threshold`, `eq:B6stable`):
* `HasWittLen.of_some`, `HasWittLen.of_sub_fg`, `HasWittLen.of_quot_fg`, `HasWittLen.pi_fintype`,
  `HasWittLen.of_jet_quot`, `HasWittLen.of_localTarget_quot_teich`.
* Common shift rule (`localColengthVal_mul_common`), monotonicity (`localColengthVal_mono`),
  Lipschitz bound (`localColengthVal_lipschitz`), and depth/truncation identities
  (`teich_smul_target_le_range`, `localColengthVal_eq_trunc_sub`).
* Unique continuous extension `localColength` to arbitrary signed real shift vectors `d : Fin r → ℝ`.
* Finite-depth truncated colength `truncColengthVal` and real extension `truncColength`
  for arbitrary (possibly dependent) request lists, with stabilization (`eq:B6threshold`).
* **`lem:B3 (a)`** scalar pair count `localColengthVal_scalar_eq_pairContactSum` & `slotContact_symm`.
* **`lem:B3 (b)`** filtration-preserving row change `localColengthVal_rowChange`, single-row scaling
  `localColengthVal_scaleRow`, and global multiplier scaling `localColengthVal_scaleNat`.
* **`lem:B3 (c)`** block separation `localColengthVal_blockSplit` and `localColength_blockSplit`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Jets

open scoped Classical BigOperators TensorProduct OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith NumberField

section LocalVolumeProps

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

local instance : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun hu => by
    have h1 : ‖((p.val : OC p) : ℂ_[p])‖ = 1 := Local.isUnit_iff_norm.mp hu
    have h2 : ((p.val : OC p) : ℂ_[p]) = (p.val : ℂ_[p]) := map_natCast (OC p).subtype p.val
    rw [h2] at h1
    exact (Local.norm_p_lt_one p.val ℂ_[p]).ne h1⟩

local instance (I : Ideal (SCoef p K)) : AddCommGroup (SCoef p K ⧸ I) :=
  Submodule.Quotient.addCommGroup I

local instance (I : Ideal (SCoef p K)) : Module (SCoef p K) (SCoef p K ⧸ I) :=
  Submodule.Quotient.module I

local instance {α : Type*} {r : ℕ} (req : LocalReq p K α r) :
    AddCommGroup (LocalTarget req) := Pi.addCommGroup

local instance {α : Type*} {r : ℕ} (req : LocalReq p K α r) :
    Module (SCoef p K) (LocalTarget req) := Pi.module _ _ _

omit [NumberField K] [IsGalois ℚ K] in
private def idealFactor {I J : Ideal (SCoef p K)} (h : I ≤ J) :
    (SCoef p K ⧸ I) →ₗ[SCoef p K] (SCoef p K ⧸ J) where
  toFun := Ideal.Quotient.factor h
  map_add' := map_add (Ideal.Quotient.factor h)
  map_smul' r q := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rfl

omit [NumberField K] [IsGalois ℚ K] in
private def idealEquivOfEq {I J : Ideal (SCoef p K)} (h : I = J) :
    (SCoef p K ⧸ I) ≃ₗ[SCoef p K] (SCoef p K ⧸ J) :=
  (Ideal.quotientEquivAlgOfEq (SCoef p K) h).toLinearEquiv

/-- Total jet order `∑ a, req.order a` of a request list. -/
def totalOrder {α : Type*} [Fintype α] {r : ℕ} (req : LocalReq p K α r) : ℕ :=
  ∑ a : α, req.order a

omit [NumberField K] [IsGalois ℚ K] in
private lemma incl_teich_mul' (z₁ z₂ : V0 p) :
    (fontaineModel p).incl K (WittVector.teichmuller p (z₁ * z₂)) =
    (fontaineModel p).incl K (WittVector.teichmuller p z₁) *
    (fontaineModel p).incl K (WittVector.teichmuller p z₂) := by
  rw [map_mul]
  exact ((fontaineModel p).incl K).map_mul (WittVector.teichmuller p z₁) (WittVector.teichmuller p z₂)

omit [IsGalois ℚ K] in
private lemma evOC_incl_teich_ne_zero (τ : AlignedSlot p K) {z : V0 p} (hz : z ≠ 0) :
    evOC (p := p) (K := K) τ.1 τ.2 ((fontaineModel p).incl K (WittVector.teichmuller p z)) ≠ 0 := by
  rw [evOC_incl]
  intro h0
  have h1 := congrArg (fun x : OC p => (x : ℂ_[p])) h0
  rw [atShiftOC_teich] at h1
  have hu0 : (z.untilt : ℂ_[p]) = 0 := eq_zero_of_pow_eq_zero h1
  have h0u : ((0 : V0 p).untilt : ℂ_[p]) = 0 := by
    have : (0 : V0 p).untilt = 0 := by
      rw [← WittVector.fontaineTheta_teichmuller, WittVector.teichmuller_zero, map_zero]
    simp [this]
  exact hz (zero_dvd_iff.mp (v0_dvd_of_untilt p (by rw [hu0, h0u])))

/-! ### Section 1: Ring-change invariance and FG submodule/quotient toolkit for `HasWittLen` -/

private structure RingChangeWrap (M : Type*) where
  val : M

@[instance_reducible]
private def ringChangeWrapAddCommGroup (M : Type*) [AddCommGroup M] :
    AddCommGroup (RingChangeWrap M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg RingChangeWrap.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg RingChangeWrap.mk (succ_nsmul x.val n)
  zsmul_zero' x := congrArg RingChangeWrap.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg RingChangeWrap.mk (add_one_zsmul x.val (n : ℤ))
  zsmul_neg' n x := congrArg RingChangeWrap.mk (by
    change (Int.negSucc n) • x.val = -((↑(n + 1) : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  add_assoc a b c := congrArg RingChangeWrap.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg RingChangeWrap.mk (zero_add a.val)
  add_zero a := congrArg RingChangeWrap.mk (add_zero a.val)
  neg_add_cancel a := congrArg RingChangeWrap.mk (neg_add_cancel a.val)
  add_comm a b := congrArg RingChangeWrap.mk (add_comm a.val b.val)
  sub_eq_add_neg a b := congrArg RingChangeWrap.mk (sub_eq_add_neg a.val b.val)

@[instance_reducible]
private def ringChangeWrapModule (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    (m : Module R M) :
    @Module R (RingChangeWrap M) _ (ringChangeWrapAddCommGroup M).toAddCommMonoid :=
  letI : AddCommGroup (RingChangeWrap M) := ringChangeWrapAddCommGroup M
  letI : Module R M := m
  { smul := fun r x => ⟨r • x.val⟩
    one_smul := fun x => congrArg RingChangeWrap.mk (one_smul R x.val)
    mul_smul := fun r s x => congrArg RingChangeWrap.mk (mul_smul r s x.val)
    smul_zero := fun r => congrArg RingChangeWrap.mk (smul_zero r)
    smul_add := fun r x y => congrArg RingChangeWrap.mk (smul_add r x.val y.val)
    add_smul := fun r s x => congrArg RingChangeWrap.mk (add_smul r s x.val)
    zero_smul := fun x => congrArg RingChangeWrap.mk (zero_smul R x.val) }

/-- Abstract congruence for `factorVLen` across two different `TruncWitt` rings via a `V0 p`-linear equiv
of the `p`-killed subquotients (avoids kernel unfolding of `truncWittModuleOfSMod` inside `factorVLen`). -/
private lemma factorVLen_eq_of_v0Equiv {L₁ L₂ : ℕ} {z₁ z₂ : V0 p}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module (TruncWitt p L₁ z₁) M₁]
    [AddCommGroup M₂] [Module (TruncWitt p L₂ z₂) M₂]
    (hM₁ : IsFP (TruncWitt p L₁ z₁) M₁) (hM₂ : IsFP (TruncWitt p L₂ z₂) M₂)
    {A₁ B₁ : Submodule (TruncWitt p L₁ z₁) M₁} {A₂ B₂ : Submodule (TruncWitt p L₂ z₂) M₂}
    (hBA₁ : B₁ ≤ A₁) (hBA₂ : B₂ ≤ A₂) (hA₁ : A₁.FG) (hB₁ : B₁.FG) (hA₂ : A₂.FG) (hB₂ : B₂.FG)
    (hp₁ : ∀ x ∈ A₁, (p.val : TruncWitt p L₁ z₁) • x ∈ B₁)
    (hp₂ : ∀ x ∈ A₂, (p.val : TruncWitt p L₂ z₂) • x ∈ B₂)
    (hQ₁pk : ∀ q : A₁ ⧸ B₁.comap A₁.subtype, (p.val : TruncWitt p L₁ z₁) • q = 0)
    (hQ₂pk : ∀ q : A₂ ⧸ B₂.comap A₂.subtype, (p.val : TruncWitt p L₂ z₂) • q = 0)
    (e : letI : Module (V0 p) (A₂ ⧸ B₂.comap A₂.subtype) := v0ModuleOfPKilled hQ₂pk hL₂
         letI : Module (V0 p) (A₁ ⧸ B₁.comap A₁.subtype) := v0ModuleOfPKilled hQ₁pk hL₁
         (A₂ ⧸ B₂.comap A₂.subtype) ≃ₗ[V0 p] (A₁ ⧸ B₁.comap A₁.subtype)) :
    factorVLen hz₂ hL₂ hM₂ hBA₂ hA₂ hB₂ hp₂ = factorVLen hz₁ hL₁ hM₁ hBA₁ hA₁ hB₁ hp₁ := by
  unfold factorVLen
  exact @ValDomain.vlen_congr (V0 p) _ _ (valDomainV0 p) _ _ _ (v0ModuleOfPKilled hQ₂pk hL₂)
    _ (v0ModuleOfPKilled hQ₁pk hL₁) _ _ e

/-- Abstract vanishing of `factorVLen` when `A = 0`. -/
private lemma factorVLen_eq_zero_of_eq_zero {L : ℕ} {z : V0 p}
    (hz : z ≠ 0) (hL : 1 ≤ L)
    {M : Type*} [AddCommGroup M] [Module (TruncWitt p L z) M]
    (hM : IsFP (TruncWitt p L z) M)
    {A B : Submodule (TruncWitt p L z) M}
    (hBA : B ≤ A) (hA : A.FG) (hB : B.FG)
    (hp : ∀ x ∈ A, (p.val : TruncWitt p L z) • x ∈ B)
    (hzero : ∀ a ∈ A, a = 0) :
    factorVLen hz hL hM hBA hA hB hp = 0 := by
  unfold factorVLen
  rw [ValDomain.vlen_eq_zero_iff_subsingleton]
  refine ⟨fun x y => ?_⟩
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.mkQ_surjective _ y
  have ha0 : a = 0 := hzero a ha
  have hb0 : b = 0 := hzero b hb
  congr 1
  exact Subtype.ext (ha0.trans hb0.symm)

set_option maxHeartbeats 800000 in
omit [IsGalois ℚ K] in
/-- Ring-change invariance of `IsFP` and `wlen` along `TruncWitt p L₂ z₂ ↠ TruncWitt p L₁ z₁`. -/
lemma isFP_and_wlen_change_ring {L₁ L₂ : ℕ} {z₁ z₂ : V0 p}
    (hL₁ : 1 ≤ L₁) (hL12 : L₁ ≤ L₂) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hzdvd : z₁ ∣ z₂)
    {M : Type*} [AddCommGroup M] [Module (SCoef p K) M]
    (hp₁ : ∀ m : M, ((p.val : SCoef p K) ^ L₁) • m = 0)
    (hz₁M : ∀ m : M, (fontaineModel p).incl K (WittVector.teichmuller p z₁) • m = 0)
    (hp₂ : ∀ m : M, ((p.val : SCoef p K) ^ L₂) • m = 0)
    (hz₂M : ∀ m : M, (fontaineModel p).incl K (WittVector.teichmuller p z₂) • m = 0) :
    letI m₁ := truncWittModuleOfSMod (p := p) (K := K) hp₁ hz₁M
    letI m₂ := truncWittModuleOfSMod (p := p) (K := K) hp₂ hz₂M
    (IsFP (TruncWitt p L₁ z₁) M ↔ IsFP (TruncWitt p L₂ z₂) M) ∧
    ∀ (h₁ : IsFP (TruncWitt p L₁ z₁) M) (h₂ : IsFP (TruncWitt p L₂ z₂) M),
      @wlen p L₁ z₁ hz₁ M _ m₁ hL₁ h₁ = @wlen p L₂ z₂ hz₂ M _ m₂ (hL₁.trans hL12) h₂ := by
  let m₁ : Module (TruncWitt p L₁ z₁) M := truncWittModuleOfSMod (p := p) (K := K) hp₁ hz₁M
  let m₂ : Module (TruncWitt p L₂ z₂) M := truncWittModuleOfSMod (p := p) (K := K) hp₂ hz₂M
  have hL₂ : 1 ≤ L₂ := hL₁.trans hL12
  obtain ⟨u, rfl⟩ := hzdvd
  have hle : truncIdeal p L₂ (z₁ * u) ≤ truncIdeal p L₁ z₁ := by
    rw [truncIdeal, Ideal.span_le]
    rintro a (rfl | rfl)
    · have hpow : (p.val : Ainf p) ^ L₂ = (p.val : Ainf p) ^ (L₂ - L₁) * (p.val : Ainf p) ^ L₁ := by
        rw [← pow_add, Nat.sub_add_cancel hL12]
      rw [SetLike.mem_coe, hpow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · rw [SetLike.mem_coe, map_mul, mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  let q : TruncWitt p L₂ (z₁ * u) →+* TruncWitt p L₁ z₁ :=
    Ideal.Quotient.factor hle
  have hq_surj : Function.Surjective q := fun y => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  have hq_ker : (RingHom.ker q).FG := by
    have hker_eq : RingHom.ker q =
        Ideal.span {Ideal.Quotient.mk (truncIdeal p L₂ (z₁ * u)) ((p.val : Ainf p) ^ L₁),
          Ideal.Quotient.mk (truncIdeal p L₂ (z₁ * u)) (WittVector.teichmuller p z₁)} := by
      ext r
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [RingHom.mem_ker]
      change Ideal.Quotient.mk (truncIdeal p L₁ z₁) a = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, truncIdeal, Ideal.mem_span_pair, Ideal.mem_span_pair]
      constructor
      · rintro ⟨c, d, hcd⟩
        refine ⟨Ideal.Quotient.mk _ c, Ideal.Quotient.mk _ d, ?_⟩
        rw [← map_mul, ← map_mul, ← map_add, hcd]
      · rintro ⟨c', d', hcd'⟩
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
        obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d'
        rw [← map_mul, ← map_mul, ← map_add] at hcd'
        have hdiff : (c * (p.val : Ainf p) ^ L₁ + d * WittVector.teichmuller p z₁) - a ∈
            truncIdeal p L₂ (z₁ * u) := Ideal.Quotient.eq.mp hcd'
        have hdiff' := hle hdiff
        rw [truncIdeal, Ideal.mem_span_pair] at hdiff'
        obtain ⟨c₂, d₂, h2⟩ := hdiff'
        exact ⟨c - c₂, d - d₂, by linear_combination -h2⟩
    rw [hker_eq]
    exact ⟨{Ideal.Quotient.mk (truncIdeal p L₂ (z₁ * u)) ((p.val : Ainf p) ^ L₁),
      Ideal.Quotient.mk (truncIdeal p L₂ (z₁ * u)) (WittVector.teichmuller p z₁)}, by simp⟩
  have hmod_eq : (letI : Module (TruncWitt p L₁ z₁) M := m₁; Module.compHom M q) = m₂ := by
    apply Module.ext
    funext r m
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact (truncWittModuleOfSMod_smul hp₁ hz₁M a m).trans
      (truncWittModuleOfSMod_smul hp₂ hz₂M a m).symm
  have hiff : @IsFP (TruncWitt p L₁ z₁) _ M _ m₁ ↔ @IsFP (TruncWitt p L₂ (z₁ * u)) _ M _ m₂ := by
    rw [← hmod_eq]
    exact (@isFP_compHom_iff _ _ M _ _ q hq_surj hq_ker _ m₁).symm
  refine ⟨hiff, fun h₁ h₂ => ?_⟩
  -- Put `m₂` on the distinct wrapper type `M2 := RingChangeWrap M` so `m₁` and `m₂` never collide!
  let M2 := RingChangeWrap M
  let _ : AddCommGroup M2 := ringChangeWrapAddCommGroup M
  let _ : Module (TruncWitt p L₂ (z₁ * u)) M2 := ringChangeWrapModule _ M m₂
  have h₂W : IsFP (TruncWitt p L₂ (z₁ * u)) M2 := by
    let _ : Module (TruncWitt p L₂ (z₁ * u)) M := m₂
    let eW : M ≃ₗ[TruncWitt p L₂ (z₁ * u)] M2 :=
      { toFun := RingChangeWrap.mk
        invFun := RingChangeWrap.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact isFP_of_equiv h₂ eW
  have hw2_eq : @wlen p L₂ (z₁ * u) hz₂ M _ m₂ hL₂ h₂ = wlen hz₂ hL₂ h₂W := by
    let _ : Module (TruncWitt p L₂ (z₁ * u)) M := m₂
    let eW : M ≃ₗ[TruncWitt p L₂ (z₁ * u)] M2 :=
      { toFun := RingChangeWrap.mk
        invFun := RingChangeWrap.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact wlen_congr hz₂ hL₂ h₂ h₂W eW
  let _ : Module (TruncWitt p L₁ z₁) M := m₁
  rw [hw2_eq]
  change ∑ k ∈ Finset.range L₁, _ = ∑ k ∈ Finset.range L₂, _
  symm
  rw [← Finset.sum_subset (Finset.range_mono hL12)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    let A₁ := pPowSub p L₁ z₁ M k
    let B₁ := pPowSub p L₁ z₁ M (k + 1)
    let A₂ := pPowSub p L₂ (z₁ * u) M2 k
    let B₂ := pPowSub p L₂ (z₁ * u) M2 (k + 1)
    have hsmul_p : ∀ (n : ℕ) (x : M),
        (((p.val : TruncWitt p L₂ (z₁ * u)) ^ n) • (⟨x⟩ : M2)).val =
        ((p.val : TruncWitt p L₁ z₁) ^ n) • x := fun n x => by
      have h2 : (p.val : TruncWitt p L₂ (z₁ * u)) ^ n =
          Ideal.Quotient.mk (truncIdeal p L₂ (z₁ * u)) ((p.val : Ainf p) ^ n) := by
        rw [map_pow, map_natCast]
      have h1 : (p.val : TruncWitt p L₁ z₁) ^ n =
          Ideal.Quotient.mk (truncIdeal p L₁ z₁) ((p.val : Ainf p) ^ n) := by
        rw [map_pow, map_natCast]
      change @SMul.smul (TruncWitt p L₂ (z₁ * u)) M m₂.toSMul ((p.val : TruncWitt p L₂ (z₁ * u)) ^ n) x =
        @SMul.smul (TruncWitt p L₁ z₁) M m₁.toSMul ((p.val : TruncWitt p L₁ z₁) ^ n) x
      rw [h2, h1]
      exact (truncWittModuleOfSMod_smul hp₂ hz₂M ((p.val : Ainf p) ^ n) x).trans
        (truncWittModuleOfSMod_smul hp₁ hz₁M ((p.val : Ainf p) ^ n) x).symm
    have hA_mem : ∀ x : M, (⟨x⟩ : M2) ∈ A₂ ↔ x ∈ A₁ := fun x => by
      constructor
      · rintro ⟨⟨m⟩, hm⟩
        exact ⟨m, (hsmul_p k m).symm.trans (congrArg RingChangeWrap.val hm)⟩
      · rintro ⟨m, rfl⟩
        exact ⟨⟨m⟩, congrArg RingChangeWrap.mk (hsmul_p k m)⟩
    have hB_mem : ∀ x : M, (⟨x⟩ : M2) ∈ B₂ ↔ x ∈ B₁ := fun x => by
      constructor
      · rintro ⟨⟨m⟩, hm⟩
        exact ⟨m, (hsmul_p (k + 1) m).symm.trans (congrArg RingChangeWrap.val hm)⟩
      · rintro ⟨m, rfl⟩
        exact ⟨⟨m⟩, congrArg RingChangeWrap.mk (hsmul_p (k + 1) m)⟩
    let B₁' : Submodule (TruncWitt p L₁ z₁) A₁ := B₁.comap A₁.subtype
    let B₂' : Submodule (TruncWitt p L₂ (z₁ * u)) A₂ := B₂.comap A₂.subtype
    have hQ₁pk : ∀ x : A₁ ⧸ B₁', (p.val : TruncWitt p L₁ z₁) • x = 0 := fun x => by
      obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.mkQ_surjective B₁' x
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      obtain ⟨m, rfl⟩ := ha
      refine ⟨m, ?_⟩
      change ((p.val : TruncWitt p L₁ z₁) ^ (k + 1)) • m = (p.val : TruncWitt p L₁ z₁) • (((p.val : TruncWitt p L₁ z₁) ^ k) • m)
      rw [pow_succ', mul_smul]
    have hQ₂pk : ∀ x : A₂ ⧸ B₂', (p.val : TruncWitt p L₂ (z₁ * u)) • x = 0 := fun x => by
      obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.mkQ_surjective B₂' x
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      obtain ⟨m, rfl⟩ := ha
      refine ⟨m, ?_⟩
      change ((p.val : TruncWitt p L₂ (z₁ * u)) ^ (k + 1)) • m = (p.val : TruncWitt p L₂ (z₁ * u)) • (((p.val : TruncWitt p L₂ (z₁ * u)) ^ k) • m)
      rw [pow_succ', mul_smul]
    let _ : Module (V0 p) (A₁ ⧸ B₁') := v0ModuleOfPKilled hQ₁pk hL₁
    let _ : Module (V0 p) (A₂ ⧸ B₂') := v0ModuleOfPKilled hQ₂pk hL₂
    let eAdd : A₂ ≃+ A₁ :=
      { toFun := fun x => ⟨x.1.val, (hA_mem x.1.val).mp x.2⟩
        invFun := fun x => ⟨⟨x.1⟩, (hA_mem x.1).mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    let toQ : (A₂ ⧸ B₂') →+ (A₁ ⧸ B₁') :=
      QuotientAddGroup.lift B₂'.toAddSubgroup
        ((Submodule.mkQ B₁').toAddMonoidHom.comp eAdd.toAddMonoidHom)
        (fun x hx => by
          change Submodule.Quotient.mk (eAdd x) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact (hB_mem x.1.val).mp hx)
    let invQ : (A₁ ⧸ B₁') →+ (A₂ ⧸ B₂') :=
      QuotientAddGroup.lift B₁'.toAddSubgroup
        ((Submodule.mkQ B₂').toAddMonoidHom.comp eAdd.symm.toAddMonoidHom)
        (fun x hx => by
          change Submodule.Quotient.mk (eAdd.symm x) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact (hB_mem x.1).mpr hx)
    let eQ : (A₂ ⧸ B₂') ≃ₗ[V0 p] (A₁ ⧸ B₁') :=
      { toFun := toQ
        invFun := invQ
        left_inv := fun x => by
          obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective B₂' x; rfl
        right_inv := fun x => by
          obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective B₁' x; rfl
        map_add' := toQ.map_add
        map_smul' := fun r x => by
          obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective B₂' x
          change toQ (r • Submodule.Quotient.mk a) = r • toQ (Submodule.Quotient.mk a)
          rw [v0ModuleOfPKilled_smul hQ₂pk hL₂ r, v0ModuleOfPKilled_smul hQ₁pk hL₁ r]
          have hsm : ((Ideal.Quotient.mk (truncIdeal p L₂ (z₁ * u)) (WittVector.teichmuller p r)) • a.1).val =
              (Ideal.Quotient.mk (truncIdeal p L₁ z₁) (WittVector.teichmuller p r)) • a.1.val :=
            (truncWittModuleOfSMod_smul hp₂ hz₂M (WittVector.teichmuller p r) a.1.val).trans
              (truncWittModuleOfSMod_smul hp₁ hz₁M (WittVector.teichmuller p r) a.1.val).symm
          exact congrArg (Submodule.Quotient.mk (p := B₁')) (Subtype.ext hsm) }
    exact factorVLen_eq_of_v0Equiv hz₁ hz₂ hL₁ hL₂ h₁ h₂W _ _ _ _ _ _ _ _ hQ₁pk hQ₂pk eQ
  · intro k hk2 hk1
    rw [Finset.mem_range] at hk2 hk1
    have hL1k : L₁ ≤ k := Nat.le_of_not_lt hk1
    refine factorVLen_eq_zero_of_eq_zero hz₂ hL₂ h₂W _ _ _ _ fun c hc => ?_
    obtain ⟨⟨m⟩, rfl⟩ := hc
    apply congrArg RingChangeWrap.mk
    have hpow : (p.val : TruncWitt p L₂ (z₁ * u)) ^ k =
        Ideal.Quotient.mk (truncIdeal p L₂ (z₁ * u)) ((p.val : Ainf p) ^ k) := by
      rw [map_pow, map_natCast]
    change (((p.val : TruncWitt p L₂ (z₁ * u)) ^ k) • (⟨m⟩ : M2)).val = 0
    rw [hpow]
    have hsm : ((Ideal.Quotient.mk (truncIdeal p L₂ (z₁ * u)) ((p.val : Ainf p) ^ k)) • (⟨m⟩ : M2)).val =
        (fontaineModel p).incl K ((p.val : Ainf p) ^ k) • m :=
      truncWittModuleOfSMod_smul hp₂ hz₂M ((p.val : Ainf p) ^ k) m
    have hpk : (fontaineModel p).incl K ((p.val : Ainf p) ^ k) = (p.val : SCoef p K) ^ k :=
      (((fontaineModel p).incl K).map_pow (p.val : Ainf p) k).trans
        (congrArg (· ^ k) (map_natCast ((fontaineModel p).incl K) p.val))
    rw [hsm, hpk]
    have hk_split : (p.val : SCoef p K) ^ k = (p.val : SCoef p K) ^ (k - L₁) * (p.val : SCoef p K) ^ L₁ := by
      rw [← pow_add, Nat.sub_add_cancel hL1k]
    rw [hk_split, mul_smul, hp₁ m, smul_zero]

omit [IsGalois ℚ K] in
/-- If an `S`-module `M` is `IsFP` over SOME annihilating `TruncWitt p L₀ z₀`, then it has
`HasWittLen` equal to its `wlen` over `TruncWitt p L₀ z₀` (independent of `(L, z)`). -/
lemma HasWittLen.of_some {L₀ : ℕ} {z₀ : V0 p} (hL₀ : 1 ≤ L₀) (hz₀ : z₀ ≠ 0)
    {M : Type*} [AddCommGroup M] [Module (SCoef p K) M]
    (hp₀ : ∀ m : M, ((p.val : SCoef p K) ^ L₀) • m = 0)
    (hz₀M : ∀ m : M, (fontaineModel p).incl K (WittVector.teichmuller p z₀) • m = 0)
    (hFP₀ : letI := truncWittModuleOfSMod (p := p) (K := K) hp₀ hz₀M
      IsFP (TruncWitt p L₀ z₀) M) :
    HasWittLen (p := p) (K := K) (M := M)
      (letI := truncWittModuleOfSMod (p := p) (K := K) hp₀ hz₀M
       wlen hz₀ hL₀ hFP₀) := by
  refine ⟨⟨L₀, z₀, hL₀, hz₀, hp₀, hz₀M⟩, fun {L} {z} hz hL hpL hzM => ?_⟩
  let L' := max L₀ L
  let z' := z₀ * z
  have hz' : z' ≠ 0 := mul_ne_zero hz₀ hz
  have hp' : ∀ m : M, ((p.val : SCoef p K) ^ L') • m = 0 := fun m => by
    have hpow : (p.val : SCoef p K) ^ L' = (p.val : SCoef p K) ^ (L' - L₀) * (p.val : SCoef p K) ^ L₀ := by
      rw [← pow_add, Nat.sub_add_cancel (le_max_left L₀ L)]
    rw [hpow, mul_smul, hp₀ m, smul_zero]
  have hz'M : ∀ m : M, (fontaineModel p).incl K (WittVector.teichmuller p z') • m = 0 := fun m => by
    dsimp only [z']
    rw [incl_teich_mul', mul_comm, mul_smul, hz₀M m, smul_zero]
  have h1 := isFP_and_wlen_change_ring (p := p) (K := K) hL₀ (le_max_left L₀ L) hz₀ hz'
    (dvd_mul_right z₀ z) hp₀ hz₀M hp' hz'M
  have h2 := isFP_and_wlen_change_ring (p := p) (K := K) hL (le_max_right L₀ L) hz hz'
    (dvd_mul_left z z₀) hpL hzM hp' hz'M
  have hFP' := h1.1.mp hFP₀
  have hFP := h2.1.mpr hFP'
  refine ⟨hFP, ?_⟩
  exact (h2.2 hFP hFP').trans (h1.2 hFP₀ hFP').symm

omit [IsGalois ℚ K] in
/-- Any finitely generated `S`-submodule of an annihilated `S`-module is finitely generated over
`TruncWitt p L z`, because `S` is finite free over `Ainf p`. -/
lemma fg_over_truncWitt_of_fg_S {L : ℕ} {z : V0 p}
    {M : Type*} [AddCommGroup M] [Module (SCoef p K) M]
    (hpL : ∀ m : M, ((p.val : SCoef p K) ^ L) • m = 0)
    (hzM : ∀ m : M, (fontaineModel p).incl K (WittVector.teichmuller p z) • m = 0)
    (U : Submodule (SCoef p K) M) (hU : U.FG) :
    letI := truncWittModuleOfSMod (p := p) (K := K) hpL hzM
    ∃ UT : Submodule (TruncWitt p L z) M, (UT : Set M) = (U : Set M) ∧ UT.FG := by
  let mT := truncWittModuleOfSMod (p := p) (K := K) hpL hzM
  let F := fontaineModel p
  let UT : Submodule (TruncWitt p L z) M :=
    { carrier := U
      add_mem' := fun hx hy => U.add_mem hx hy
      zero_mem' := U.zero_mem
      smul_mem' := fun r x hx => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        change F.incl K a • x ∈ U
        exact U.smul_mem _ hx }
  refine ⟨UT, rfl, ?_⟩
  obtain ⟨SU, hSU⟩ := hU
  let B := F.basis K
  let gen : Finset M := SU.biUnion fun u => Finset.univ.image fun τ : Fontaine.Branch p K => B τ • u
  refine ⟨gen, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    rw [Finset.mem_coe, Finset.mem_biUnion] at hx
    obtain ⟨u, hu, hx'⟩ := hx
    rw [Finset.mem_image] at hx'
    obtain ⟨τ, _, rfl⟩ := hx'
    exact U.smul_mem (B τ) (hSU ▸ Submodule.subset_span hu)
  · intro x hx
    have hxU : x ∈ Submodule.span (SCoef p K) (SU : Set M) := hSU ▸ hx
    rw [Finsupp.mem_span_iff_linearCombination] at hxU
    obtain ⟨l, rfl⟩ := hxU
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun u _ => ?_
    have hrepr : l u = ∑ τ : Fontaine.Branch p K, F.incl K (B.repr (l u) τ) * B τ := by
      conv_lhs => rw [← B.sum_repr (l u)]
      refine Finset.sum_congr rfl fun τ _ => ?_
      exact Algebra.smul_def (B.repr (l u) τ) (B τ)
    rw [hrepr, Finset.sum_smul]
    refine Submodule.sum_mem _ fun τ _ => ?_
    rw [mul_smul]
    have hsm : F.incl K (B.repr (l u) τ) • (B τ • u.1) =
        @HSMul.hSMul (TruncWitt p L z) M M (@instHSMul _ _ mT.toSMul)
          (Ideal.Quotient.mk (truncIdeal p L z) (B.repr (l u) τ)) (B τ • u.1) := rfl
    rw [hsm]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨u.1, u.2, Finset.mem_image.mpr ⟨τ, Finset.mem_univ τ, rfl⟩⟩

omit [IsGalois ℚ K] in
/-- For a `HasWittLen` `S`-module `M` and an FG `S`-submodule `U ≤ M`, both `U` and `M ⧸ U` have
`HasWittLen` summing to `W`. -/
lemma HasWittLen.of_sub_and_quot_fg {M : Type*} [AddCommGroup M] [Module (SCoef p K) M] {W : ℝ}
    (hM : HasWittLen (p := p) (K := K) (M := M) W)
    (U : Submodule (SCoef p K) M) (hU : U.FG) :
    ∃ (W₁ W₂ : ℝ), 0 ≤ W₁ ∧ 0 ≤ W₂ ∧ W₁ + W₂ = W ∧
      HasWittLen (p := p) (K := K) (M := U) W₁ ∧
      HasWittLen (p := p) (K := K) (M := M ⧸ U) W₂ := by
  have hM' := hM
  obtain ⟨⟨L₀, z₀, hL₀, hz₀, hp₀, hz₀M⟩, hw⟩ := hM
  obtain ⟨hFPM, hlenM⟩ := hw hz₀ hL₀ hp₀ hz₀M
  let mM := truncWittModuleOfSMod (p := p) (K := K) hp₀ hz₀M
  obtain ⟨UT, hUT_eq, hUT_fg⟩ := fg_over_truncWitt_of_fg_S hp₀ hz₀M U hU
  have hpU : ∀ u : ↥U, ((p.val : SCoef p K) ^ L₀) • u = 0 := fun u => Subtype.ext (hp₀ u.1)
  have hzU : ∀ u : ↥U, (fontaineModel p).incl K (WittVector.teichmuller p z₀) • u = 0 :=
    fun u => Subtype.ext (hz₀M u.1)
  have hpQ : ∀ q : M ⧸ U, ((p.val : SCoef p K) ^ L₀) • q = 0 := fun q => by
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective U q
    change Submodule.Quotient.mk (((p.val : SCoef p K) ^ L₀) • m) = 0
    rw [hp₀ m]; rfl
  have hzQ : ∀ q : M ⧸ U, (fontaineModel p).incl K (WittVector.teichmuller p z₀) • q = 0 := fun q => by
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective U q
    change Submodule.Quotient.mk ((fontaineModel p).incl K (WittVector.teichmuller p z₀) • m) = 0
    rw [hz₀M m]; rfl
  let mU := truncWittModuleOfSMod (p := p) (K := K) (M := ↥U) (fun u => Subtype.ext (hp₀ u.1)) (fun u => Subtype.ext (hz₀M u.1))
  let mQ := truncWittModuleOfSMod (p := p) (K := K) hpQ hzQ
  have hFPUT : IsFP (TruncWitt p L₀ z₀) UT :=
    (isCoherent_of_isFP (isCoherent_truncWitt p hz₀ L₀) hFPM).2 UT hUT_fg
  have hFPQT : IsFP (TruncWitt p L₀ z₀) (M ⧸ UT) := isFP_quot_of_fg hFPM hUT_fg
  let eU : UT ≃ₗ[TruncWitt p L₀ z₀] U :=
    { toFun := fun x => ⟨x.1, (Set.ext_iff.mp hUT_eq x.1).mp x.2⟩
      invFun := fun x => ⟨x.1, (Set.ext_iff.mp hUT_eq x.1).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        rfl }
  let toMQ : (M ⧸ UT) →+ (M ⧸ U) :=
    QuotientAddGroup.lift UT.toAddSubgroup (Submodule.mkQ U).toAddMonoidHom
      (fun x hx => (Submodule.Quotient.mk_eq_zero U).mpr ((Set.ext_iff.mp hUT_eq x).mp hx))
  let invMQ : (M ⧸ U) →+ (M ⧸ UT) :=
    QuotientAddGroup.lift U.toAddSubgroup (Submodule.mkQ UT).toAddMonoidHom
      (fun x hx => (Submodule.Quotient.mk_eq_zero UT).mpr ((Set.ext_iff.mp hUT_eq x).mpr hx))
  let eQ : (M ⧸ UT) ≃ₗ[TruncWitt p L₀ z₀] (M ⧸ U) :=
    { toFun := toMQ
      invFun := invMQ
      left_inv := fun q => by obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective UT q; rfl
      right_inv := fun q => by obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective U q; rfl
      map_add' := toMQ.map_add
      map_smul' := fun r q => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective UT q
        rfl }
  have hFPU : IsFP (TruncWitt p L₀ z₀) U := isFP_of_equiv hFPUT eU
  have hFPQ : IsFP (TruncWitt p L₀ z₀) (M ⧸ U) := isFP_of_equiv hFPQT eQ
  have hWU := HasWittLen.of_some (p := p) (K := K) hL₀ hz₀ hpU hzU hFPU
  have hWQ := HasWittLen.of_some (p := p) (K := K) hL₀ hz₀ hpQ hzQ hFPQ
  have hsum := HasWittLen.of_exact U.subtype U.mkQ Subtype.val_injective
    (Submodule.mkQ_surjective U) (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) hWU hWQ
  refine ⟨_, _, hWU.nonneg, hWQ.nonneg, hsum.unique hM', hWU, hWQ⟩

omit [IsGalois ℚ K] in
/-- Surjection with FG kernel decreases `HasWittLen` (`W₂ ≤ W₁`). -/
lemma HasWittLen.le_of_surj_fg_ker {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module (SCoef p K) M₁] [AddCommGroup M₂] [Module (SCoef p K) M₂]
    {W₁ W₂ : ℝ} (h₁ : HasWittLen (p := p) (K := K) (M := M₁) W₁)
    (h₂ : HasWittLen (p := p) (K := K) (M := M₂) W₂)
    (π : M₁ →ₗ[SCoef p K] M₂) (hsurj : Function.Surjective π) (hker : (LinearMap.ker π).FG) :
    W₂ ≤ W₁ := by
  obtain ⟨Wk, Wq, hWk_nn, _, hadd, _, hWq⟩ := h₁.of_sub_and_quot_fg (LinearMap.ker π) hker
  have hWq_eq : Wq = W₂ :=
    (hWq.congr (LinearMap.quotKerEquivOfSurjective π hsurj)).unique h₂
  linarith

omit [IsGalois ℚ K] in
/-- Finite product additivity for `HasWittLen` over any `Fintype`. -/
lemma HasWittLen.pi_fintype {α : Type*} [Fintype α]
    (M : α → Type*) [∀ a, AddCommGroup (M a)] [∀ a, Module (SCoef p K) (M a)]
    (W : α → ℝ) (hM : ∀ a, HasWittLen (p := p) (K := K) (M := M a) (W a)) :
    HasWittLen (p := p) (K := K) (M := ∀ a : α, M a) (∑ a : α, W a) := by
  have hind : ∀ s : Finset α,
      HasWittLen (p := p) (K := K) (M := ∀ a : s, M a.1) (∑ a ∈ s, W a) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact @HasWittLen.subsingleton p K _ _ _ _ _ ⟨fun x y => funext fun a => absurd a.2 (Finset.notMem_empty a.1)⟩
    | @insert a₀ s ha₀ ih =>
      rw [Finset.sum_insert ha₀]
      let ι : M a₀ →ₗ[SCoef p K] (∀ a : (insert a₀ s : Finset α), M a.1) :=
        { toFun := fun x a => if h : a.1 = a₀ then h.symm ▸ x else 0
          map_add' := fun x y => funext fun ⟨a, ha⟩ => by
            rw [Pi.add_apply]; split_ifs with h
            · dsimp only at h; subst h; rfl
            · simp
          map_smul' := fun r x => funext fun ⟨a, ha⟩ => by
            rw [Pi.smul_apply]; split_ifs with h
            · dsimp only at h; subst h; rfl
            · simp }
      let π : (∀ a : (insert a₀ s : Finset α), M a.1) →ₗ[SCoef p K] (∀ a : s, M a.1) :=
        { toFun := fun x a => x ⟨a.1, Finset.mem_insert_of_mem a.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective ι := fun x y h => by
        have h0 := congrFun h ⟨a₀, Finset.mem_insert_self a₀ s⟩
        simpa [ι] using h0
      have hsurj : Function.Surjective π := fun y =>
        ⟨fun a => if h : a.1 ∈ s then y ⟨a.1, h⟩ else 0, funext fun a => by simp [π, a.2]⟩
      have hex : LinearMap.range ι = LinearMap.ker π := by
        ext x
        rw [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨m, rfl⟩
          ext ⟨a, ha⟩
          have hne : a ≠ a₀ := fun h => ha₀ (h ▸ ha)
          simp [π, ι, hne]
        · intro hx
          refine ⟨x ⟨a₀, Finset.mem_insert_self a₀ s⟩, funext fun ⟨a, ha⟩ => ?_⟩
          dsimp only [ι, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with h
          · subst h; rfl
          · have haS : a ∈ s := (Finset.mem_insert.mp ha).resolve_left h
            exact (congrFun hx ⟨a, haS⟩).symm
      exact HasWittLen.of_exact ι π hinj hsurj hex (hM a₀) ih
  let eU : (∀ a : (Finset.univ : Finset α), M a.1) ≃ₗ[SCoef p K] (∀ a : α, M a) :=
    { toFun := fun x a => x ⟨a, Finset.mem_univ a⟩
      invFun := fun x a => x a.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (hind Finset.univ).congr eU

/-- **`lem:B2trunc` packaged as `HasWittLen`**: for `z ≠ 0` and any slot `τ` and order `j : ℕ`,
`S ⧸ ([z], ξ_τ^j)` has intrinsic Witt length `j * val_{V0}(z)`. -/
lemma HasWittLen.of_jet_quot (τ : AlignedSlot p K) (j : ℕ) {z : V0 p} (hz : z ≠ 0) :
    HasWittLen (p := p) (K := K)
      (M := SCoef p K ⧸ Ideal.span {(fontaineModel p).incl K (WittVector.teichmuller p z),
        etaSlot (p := p) (K := K) τ ^ j})
      ((j : ℝ) * (valDomainV0 p).val z) := by
  let F := fontaineModel p
  let Tz : SCoef p K := F.incl K (WittVector.teichmuller p z)
  let ξτ : SCoef p K := etaSlot (p := p) (K := K) τ
  have hbase : HasWittLen (p := p) (K := K)
      (M := SCoef p K ⧸ Ideal.span {Tz, ξτ}) ((valDomainV0 p).val z) := by
    let bz : OC p := atShiftOC p τ.1 (WittVector.teichmuller p z)
    have hbz_ne : bz ≠ 0 := by
      have := evOC_incl_teich_ne_zero (p := p) (K := K) τ hz
      rwa [evOC_incl] at this
    have hbz_val : ((p.val : ℝ) ^ τ.1)⁻¹ * (valDomainOC p).val bz = (valDomainV0 p).val z :=
      (val_v0_of_atShiftOC_teich p hbz_ne rfl).2.symm
    let I1 : Ideal (SCoef p K) := Ideal.span {Tz, ξτ}
    let Q1 := AtSlotMod (p := p) (K := K) τ (OC p ⧸ Ideal.span {bz})
    have hker : RingHom.ker ((Ideal.Quotient.mk (Ideal.span {bz})).comp (evOC (p := p) (K := K) τ.1 τ.2)) = I1 := by
      ext x
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨c, hc⟩
        obtain ⟨y, hy⟩ := evOC_surjective (p := p) (K := K) τ.1 τ.2 c
        have hdiff : evOC (p := p) (K := K) τ.1 τ.2 (x - Tz * y) = 0 := by
          rw [map_sub, map_mul, evOC_incl, hy, hc, sub_self]
        obtain ⟨w, hw⟩ := (evOC_eq_zero_iff_etaSlot_dvd τ _).mp hdiff
        rw [show x = y * Tz + w * ξτ by linear_combination hw]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      · intro hx
        rw [Ideal.mem_span_pair] at hx
        obtain ⟨u, v, huv⟩ := hx
        rw [← huv, map_add, map_mul, map_mul, evOC_incl, evOC_etaSlot, mul_zero, add_zero]
        exact dvd_mul_left bz _
    have hsurj : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {bz})).comp (evOC (p := p) (K := K) τ.1 τ.2)) :=
      Ideal.Quotient.mk_surjective.comp (evOC_surjective (p := p) (K := K) τ.1 τ.2)
    let eR : (SCoef p K ⧸ I1) ≃+* (OC p ⧸ Ideal.span {bz}) :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    let eL : (SCoef p K ⧸ I1) ≃ₗ[SCoef p K] Q1 :=
      { toFun := fun q => ⟨eR q⟩
        invFun := fun q => eR.symm q.val
        left_inv := fun q => eR.symm_apply_apply q
        right_inv := fun q => congrArg AtSlotMod.mk (eR.apply_symm_apply q.val)
        map_add' := fun a b => congrArg AtSlotMod.mk (eR.map_add a b)
        map_smul' := fun r q => by
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
          apply congrArg AtSlotMod.mk
          change Ideal.Quotient.mk (Ideal.span {bz}) (evOC (p := p) (K := K) τ.1 τ.2 (r * x)) =
            evOC (p := p) (K := K) τ.1 τ.2 r • Ideal.Quotient.mk (Ideal.span {bz}) (evOC (p := p) (K := K) τ.1 τ.2 x)
          rw [map_mul]; rfl }
    rw [← hbz_val]
    exact (HasWittLen.of_oc_cyclic (p := p) (K := K) τ hbz_ne).congr eL.symm
  -- Regularity of `ξ_τ` modulo `Tz` (using `lem_B2trunc_alg` + `p_regular_mod_teich`).
  have hcancel1 : ∀ y : SCoef p K, ξτ * y ∈ Ideal.span {Tz} → y ∈ Ideal.span {Tz} := by
    intro y hy
    have hlog_pos : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.prop.one_lt)
    let n : ℕ := max 1 (Nat.ceil ((p.val : ℝ) ^ τ.1 * (valDomainV0 p).val z / Real.log p.val))
    have hX : (p.val : ℝ) ^ τ.1 * (valDomainV0 p).val z ≤ (n : ℝ) * Real.log p.val := by
      have h1 : (p.val : ℝ) ^ τ.1 * (valDomainV0 p).val z / Real.log p.val ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by
          dsimp only [n]
          exact_mod_cast le_max_right 1
            (Nat.ceil ((p.val : ℝ) ^ τ.1 * (valDomainV0 p).val z / Real.log p.val)))
      exact (div_le_iff₀ hlog_pos).mp h1
    let L : ℕ := n + 1
    obtain ⟨η', hcong', _⟩ := lem_B2trunc_alg (p := p) (K := K) τ.1 τ.2 1 n L le_rfl (by omega) z hz hX
    rw [pow_one] at hcong'
    change (p.val : SCoef p K) ^ L - η' * ξτ ∈ Ideal.span {Tz} at hcong'
    have hpLy : (p.val : SCoef p K) ^ L * y ∈ Ideal.span {Tz} := by
      have h1 := Ideal.mul_mem_right y _ hcong'
      have h2 := Ideal.mul_mem_left _ η' hy
      simpa [sub_mul, mul_assoc] using (Ideal.span {Tz}).add_mem h1 h2
    obtain ⟨qS, hqS⟩ := Ideal.mem_span_singleton.mp hpLy
    let tZ : F.A := WittVector.teichmuller p z
    have hcoord : ∀ b : Fontaine.Branch p K, tZ ∣ (F.basis K).repr y b := by
      intro b
      have hrepr := congrArg (fun a => (F.basis K).repr a b) hqS
      let pL : F.A := (p.val : F.A) ^ L
      have h1 : (F.basis K).repr ((p.val : SCoef p K) ^ L * y) b = pL * (F.basis K).repr y b := by
        have hs : (p.val : SCoef p K) ^ L * y = pL • y := by
          have hincl : F.incl K pL * y = pL • y := (Algebra.smul_def pL y).symm
          rw [← hincl]
          have hpL_eq : F.incl K pL = (p.val : SCoef p K) ^ L := by simp only [pL, map_pow, map_natCast]
          rw [hpL_eq]
        rw [hs, map_smul, Finsupp.smul_apply, smul_eq_mul]
      have h2 : (F.basis K).repr (Tz * qS) b = tZ * (F.basis K).repr qS b := by
        have hs : Tz * qS = tZ • qS := (Algebra.smul_def tZ qS).symm
        rw [hs, map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [h1, h2] at hrepr
      have hmul : ∀ m : ℕ, ∀ a c : F.A, (p.val : F.A) ^ m * a = tZ * c → tZ ∣ a := by
        intro m; induction m with
        | zero => intro a c h; rw [pow_zero, one_mul] at h; exact ⟨c, h⟩
        | succ m ihm =>
          intro a c h
          have h1' : (p.val : F.A) * ((p.val : F.A) ^ m * a) = tZ * c := by
            rw [← mul_assoc, ← pow_succ']; exact h
          obtain ⟨c', hc'⟩ := p_regular_mod_teich p hz h1'
          exact ihm a c' hc'
      exact hmul L _ _ hrepr
    choose q' hq' using hcoord
    refine Ideal.mem_span_singleton.mpr ⟨∑ b, (q' b : F.A) • F.basis K b, ?_⟩
    rw [← (F.basis K).sum_repr y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hq' b, mul_smul]
    exact Algebra.smul_def tZ ((q' b : F.A) • F.basis K b)
  have hcancelk : ∀ k : ℕ, ∀ y : SCoef p K, ξτ ^ k * y ∈ Ideal.span {Tz} → y ∈ Ideal.span {Tz} := by
    intro k; induction k with
    | zero => intro y hy; simpa using hy
    | succ k ihk =>
      intro y hy
      rw [pow_succ', mul_assoc] at hy
      exact ihk y (hcancel1 _ hy)
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    have h1 : (1 : SCoef p K) ∈ Ideal.span {Tz, ξτ ^ 0} := by
      have := Ideal.subset_span (Set.mem_insert_of_mem Tz (Set.mem_singleton (ξτ ^ 0)))
      rwa [pow_zero] at this
    have htop : Ideal.span {Tz, ξτ ^ 0} = ⊤ := Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
    have : Subsingleton (SCoef p K ⧸ Ideal.span {Tz, ξτ ^ 0}) :=
      ⟨fun x y => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact Ideal.Quotient.eq.mpr (htop ▸ Submodule.mem_top)⟩
    exact HasWittLen.subsingleton
  | succ j ih =>
    let I1 : Ideal (SCoef p K) := Ideal.span {Tz, ξτ}
    let Ij : Ideal (SCoef p K) := Ideal.span {Tz, ξτ ^ j}
    let I : Ideal (SCoef p K) := Ideal.span {Tz, ξτ ^ (j + 1)}
    let ι : (SCoef p K ⧸ I1) →ₗ[SCoef p K] (SCoef p K ⧸ I) :=
      Submodule.mapQ I1 I (LinearMap.lsmul (SCoef p K) (SCoef p K) (ξτ ^ j)) (fun x hx => by
        rw [Ideal.mem_span_pair] at hx
        obtain ⟨u, v, rfl⟩ := hx
        rw [Submodule.mem_comap, LinearMap.lsmul_apply, smul_eq_mul, mul_add]
        refine Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))) ?_
        rw [show ξτ ^ j * (v * ξτ) = v * ξτ ^ (j + 1) by rw [pow_succ]; ring]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    let π : (SCoef p K ⧸ I) →ₗ[SCoef p K] (SCoef p K ⧸ Ij) :=
      Submodule.factor (by
        rw [Ideal.span_le]
        rintro x (rfl | rfl)
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · rw [pow_succ]
          exact Ideal.mul_mem_right ξτ Ij (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    have hinj : Function.Injective ι := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hmem : ξτ ^ j * (a - b) ∈ I := by
        have := Ideal.Quotient.eq.mp hxy; simpa [mul_sub] using this
      rw [Ideal.mem_span_pair] at hmem
      obtain ⟨u, v, huv⟩ := hmem
      have hdiv : ξτ ^ j * ((a - b) - v * ξτ) ∈ Ideal.span {Tz} :=
        Ideal.mem_span_singleton.mpr ⟨u, by rw [pow_succ'] at huv; linear_combination -huv⟩
      have hTz := hcancelk j _ hdiv
      have h1 : (a - b) - v * ξτ ∈ I1 :=
        Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hTz
      have h2 : v * ξτ ∈ I1 :=
        Ideal.mul_mem_left I1 v (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      exact Ideal.Quotient.eq.mpr (by simpa using I1.add_mem h1 h2)
    have hsurj : Function.Surjective π := fun y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk I x, rfl⟩
    have hex : LinearMap.range ι = LinearMap.ker π := by
      ext q
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [LinearMap.mem_range, LinearMap.mem_ker]
      change (∃ y, ι y = Ideal.Quotient.mk I x) ↔ Ideal.Quotient.mk Ij x = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair]
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hmem : ξτ ^ j * a - x ∈ I := Ideal.Quotient.eq.mp hy
        rw [Ideal.mem_span_pair] at hmem
        obtain ⟨u, v, huv⟩ := hmem
        exact ⟨-u, a - v * ξτ, by rw [pow_succ] at huv; linear_combination -huv⟩
      · rintro ⟨u, v, huv⟩
        refine ⟨Ideal.Quotient.mk I1 v, Ideal.Quotient.eq.mpr ?_⟩
        change ξτ ^ j * v - x ∈ I
        rw [show ξτ ^ j * v - x = -u * Tz by linear_combination huv]
        exact Ideal.mul_mem_left I _ (Ideal.subset_span (Set.mem_insert _ _))
    have hres := HasWittLen.of_exact ι π hinj hsurj hex hbase ih
    rwa [show (valDomainV0 p).val z + (j : ℝ) * (valDomainV0 p).val z =
      ((j + 1 : ℕ) : ℝ) * (valDomainV0 p).val z by push_cast; ring] at hres

/-- The `S`-submodule `[z] • N` inside `LocalTarget req`. -/
def teichTargetSub {α : Type*} {r : ℕ} (req : LocalReq p K α r) (z : V0 p) :
    Submodule (SCoef p K) (LocalTarget req) :=
  LinearMap.range (LinearMap.lsmul (SCoef p K) (LocalTarget req)
    ((fontaineModel p).incl K (WittVector.teichmuller p z)))

/-- Multiplication by `[z]` (`z ≠ 0`) is injective on `S ⧸ (ξ_τ^j)`. -/
lemma mul_teich_injective_on_quot_eta_pow (τ : AlignedSlot p K) (j : ℕ) {z : V0 p} (hz : z ≠ 0) :
    ∀ x : SCoef p K,
      (fontaineModel p).incl K (WittVector.teichmuller p z) * x ∈
        Ideal.span {etaSlot (p := p) (K := K) τ ^ j} →
      x ∈ Ideal.span {etaSlot (p := p) (K := K) τ ^ j} := by
  let Tz := (fontaineModel p).incl K (WittVector.teichmuller p z)
  let ξτ := etaSlot (p := p) (K := K) τ
  induction j with
  | zero =>
    intro x _
    rw [pow_zero]; exact Ideal.mem_span_singleton.mpr (one_dvd x)
  | succ j ih =>
    intro x hx
    rw [Ideal.mem_span_singleton] at hx ⊢
    have hxj : Tz * x ∈ Ideal.span {ξτ ^ j} :=
      Ideal.mem_span_singleton.mpr ((pow_succ ξτ j ▸ dvd_mul_right (ξτ ^ j) ξτ).trans hx)
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp (ih x hxj)
    obtain ⟨u, hu⟩ := hx
    have hy_mul : ξτ ^ j * (Tz * y) = ξτ ^ j * (ξτ * u) := by
      rw [pow_succ] at hu; linear_combination hu
    have hTzy : Tz * y = ξτ * u :=
      (mul_cancel_left_mem_nonZeroDivisors (etaSlot_pow_mem_nonZeroDivisors τ j)).mp hy_mul
    have hev : evOC (p := p) (K := K) τ.1 τ.2 (Tz * y) = 0 := by
      rw [hTzy, map_mul, evOC_etaSlot, zero_mul]
    rw [map_mul] at hev
    have hy0 : evOC (p := p) (K := K) τ.1 τ.2 y = 0 :=
      (mul_eq_zero.mp hev).resolve_left (evOC_incl_teich_ne_zero τ hz)
    obtain ⟨w, rfl⟩ := (evOC_eq_zero_iff_etaSlot_dvd τ y).mp hy0
    exact ⟨w, by rw [pow_succ]; ring⟩

/-- Multiplication by `[z]` (`z ≠ 0`) is injective on `LocalTarget req`. -/
lemma mul_teich_injective_on_localTarget {α : Type*} {r : ℕ}
    (req : LocalReq p K α r) {z : V0 p} (hz : z ≠ 0) :
    Function.Injective (LinearMap.lsmul (SCoef p K) (LocalTarget req)
      ((fontaineModel p).incl K (WittVector.teichmuller p z))) := by
  intro x y hxy
  ext a
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (x a)
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (y a)
  have ha := congrFun hxy a
  change (fontaineModel p).incl K (WittVector.teichmuller p z) • x a =
    (fontaineModel p).incl K (WittVector.teichmuller p z) • y a at ha
  rw [← hu, ← hv] at ha ⊢
  change Ideal.Quotient.mk _ ((fontaineModel p).incl K (WittVector.teichmuller p z) * u) =
    Ideal.Quotient.mk _ ((fontaineModel p).incl K (WittVector.teichmuller p z) * v) at ha
  rw [Ideal.Quotient.eq] at ha ⊢
  rw [← mul_sub] at ha
  exact mul_teich_injective_on_quot_eta_pow (req.slot a) (req.order a) hz (u - v) ha

/-- `LocalTarget req ⧸ ([z] • LocalTarget req)` has intrinsic Witt length `(totalOrder req) * val z`. -/
lemma HasWittLen.of_localTarget_quot_teich {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) {z : V0 p} (hz : z ≠ 0) :
    HasWittLen (p := p) (K := K)
      (M := LocalTarget req ⧸ teichTargetSub req z)
      ((totalOrder req : ℝ) * (valDomainV0 p).val z) := by
  let Tz := (fontaineModel p).incl K (WittVector.teichmuller p z)
  let Q : α → Type _ := fun a =>
    SCoef p K ⧸ Ideal.span {Tz, etaSlot (p := p) (K := K) (req.slot a) ^ req.order a}
  -- Construct `S`-linear equivalence `(LocalTarget req ⧸ teichTargetSub req z) ≃ₗ[S] (∀ a, Q a)`.
  let toPiCoord : ∀ a : α, (SCoef p K ⧸ Ideal.span {etaSlot (req.slot a) ^ req.order a}) →ₗ[SCoef p K] Q a :=
    fun a => Submodule.factor (Ideal.span_mono (Set.singleton_subset_iff.mpr
      (Set.mem_insert_of_mem Tz (Set.mem_singleton _))))
  let toPiN : LocalTarget req →ₗ[SCoef p K] (∀ a : α, Q a) :=
    LinearMap.pi fun a => (toPiCoord a).comp (LinearMap.proj a)
  have htoPiN_surj : Function.Surjective toPiN := fun y => by
    choose s hs using fun a => Ideal.Quotient.mk_surjective (y a)
    exact ⟨fun a => Ideal.Quotient.mk _ (s a), funext hs⟩
  have htoPiN_ker : LinearMap.ker toPiN = teichTargetSub req z := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro hx
      have hcoord : ∀ a : α, ∃ y : SCoef p K ⧸ Ideal.span {etaSlot (req.slot a) ^ req.order a},
          Tz • y = x a := fun a => by
        obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x a)
        have ha := congrFun hx a
        change toPiCoord a (x a) = 0 at ha
        rw [← hs] at ha
        change Ideal.Quotient.mk (Ideal.span {Tz, etaSlot (req.slot a) ^ req.order a}) s = 0 at ha
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair] at ha
        obtain ⟨u, v, huv⟩ := ha
        refine ⟨Ideal.Quotient.mk _ u, ?_⟩
        rw [← hs]
        change Ideal.Quotient.mk _ (Tz * u) = Ideal.Quotient.mk _ s
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact ⟨-v, by linear_combination huv⟩
      choose y hy using hcoord
      exact ⟨y, funext hy⟩
    · rintro ⟨y, rfl⟩
      ext a
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (y a)
      change toPiCoord a (Tz • y a) = 0
      rw [← hs]
      change Ideal.Quotient.mk _ (Tz * s) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right s _ (Ideal.subset_span (Set.mem_insert _ _))
  let e : (LocalTarget req ⧸ teichTargetSub req z) ≃ₗ[SCoef p K] (∀ a : α, Q a) :=
    (Submodule.quotEquivOfEq _ _ htoPiN_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective toPiN htoPiN_surj)
  have hpi := HasWittLen.pi_fintype (p := p) (K := K) Q
    (fun a => (req.order a : ℝ) * (valDomainV0 p).val z)
    (fun a => HasWittLen.of_jet_quot (req.slot a) (req.order a) hz)
  have hsum : ∑ a : α, (req.order a : ℝ) * (valDomainV0 p).val z =
      (totalOrder req : ℝ) * (valDomainV0 p).val z := by
    rw [← Finset.sum_mul]; unfold totalOrder; push_cast; rfl
  rw [hsum] at hpi
  exact hpi.congr e.symm

/-! ### Section 2: Common shift, monotonicity, Lipschitz bound, depth & truncation (`eq:B6depth`, `eq:B6trunc`) -/

/-- Common shift rule (`def:B6volume` / `lem:B3`): multiplying all shifts by `z₀ ≠ 0` adds
`val(z₀) * totalOrder req` to `localColengthVal`. -/
theorem localColengthVal_mul_common {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep)
    (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0) {z₀ : V0 p} (hz₀ : z₀ ≠ 0) :
    localColengthVal req hInd (fun j => z₀ * z j) (fun j => mul_ne_zero hz₀ (hz j)) =
      localColengthVal req hInd z hz + (totalOrder req : ℝ) * (valDomainV0 p).val z₀ := by
  let Tz₀ : SCoef p K := (fontaineModel p).incl K (WittVector.teichmuller p z₀)
  let N := LocalTarget req
  let f := localVolMap req z
  let f' := localVolMap req (fun j => z₀ * z j)
  have hf'_eq : ∀ c, f' c = Tz₀ • f c := fun c => by
    ext a
    change Ideal.Quotient.mk _ (shiftedRowMap (req.row a) (fun j => z₀ * z j) c) =
      Ideal.Quotient.mk _ (Tz₀ * shiftedRowMap (req.row a) z c)
    congr 1
    change ∑ j, req.row a j * ((fontaineModel p).incl K (WittVector.teichmuller p (z₀ * z j)) * c j) =
      Tz₀ * ∑ j, req.row a j * ((fontaineModel p).incl K (WittVector.teichmuller p (z j)) * c j)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [incl_teich_mul']; ring
  -- Exact sequence `0 → N / im f --(* Tz₀)--> N / im f' ---> N / (Tz₀ • N) → 0`.
  have hle_sub : LinearMap.range f' ≤ teichTargetSub req z₀ := by
    rintro _ ⟨c, rfl⟩
    exact ⟨f c, (hf'_eq c).symm⟩
  let ι : (N ⧸ LinearMap.range f) →ₗ[SCoef p K] (N ⧸ LinearMap.range f') :=
    Submodule.mapQ (LinearMap.range f) (LinearMap.range f')
      (LinearMap.lsmul (SCoef p K) N Tz₀)
      (by
        rintro _ ⟨c, rfl⟩
        rw [Submodule.mem_comap]
        exact ⟨c, hf'_eq c⟩)
  let π : (N ⧸ LinearMap.range f') →ₗ[SCoef p K] (N ⧸ teichTargetSub req z₀) :=
    Submodule.factor hle_sub
  have hinj : Function.Injective ι := by
    intro q₁ q₂ hq
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q₁
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q₂
    change Submodule.Quotient.mk (Tz₀ • x) = Submodule.Quotient.mk (Tz₀ • y) at hq
    change Submodule.Quotient.mk x = Submodule.Quotient.mk y
    rw [Submodule.Quotient.eq] at hq ⊢
    obtain ⟨c, hc⟩ := hq
    refine ⟨c, ?_⟩
    apply mul_teich_injective_on_localTarget req hz₀
    change Tz₀ • f c = Tz₀ • (x - y)
    rw [← hf'_eq c, smul_sub]
    exact hc
  have hsurj : Function.Surjective π := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hex : LinearMap.range ι = LinearMap.ker π := by
    ext q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    change (∃ y, ι y = Submodule.Quotient.mk x) ↔ Submodule.Quotient.mk x = (0 : N ⧸ teichTargetSub req z₀)
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ y
      have hdiff : Tz₀ • w - x ∈ LinearMap.range f' := (Submodule.Quotient.eq _).mp hy
      obtain ⟨c, hc⟩ := hdiff
      refine ⟨w - f c, ?_⟩
      change Tz₀ • (w - f c) = x
      rw [smul_sub, ← hf'_eq c, hc]; abel
    · rintro ⟨w, hw⟩
      exact ⟨Submodule.Quotient.mk w, congrArg Submodule.Quotient.mk hw⟩
  have hW := HasWittLen.of_exact ι π hinj hsurj hex
    (localColengthVal_hasWittLen req hInd z hz)
    (HasWittLen.of_localTarget_quot_teich req hz₀)
  exact localColengthVal_eq_of_hasWittLen req hInd _ _ hW

/-- Monotonicity of `localColengthVal` in value-group shifts (`lem:B3` proof). -/
theorem localColengthVal_mono {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep)
    {z₁ z₂ : Fin r → V0 p} (hz₁ : ∀ j, z₁ j ≠ 0) (hz₂ : ∀ j, z₂ j ≠ 0)
    (hle : ∀ j, (valDomainV0 p).val (z₁ j) ≤ (valDomainV0 p).val (z₂ j)) :
    localColengthVal req hInd z₁ hz₁ ≤ localColengthVal req hInd z₂ hz₂ := by
  have hdvd : ∀ j, z₁ j ∣ z₂ j := fun j =>
    (valDomainV0 p).dvd_of_val_le (hz₁ j) (Or.inr (hle j))
  choose u hu using hdvd
  have hsub : LinearMap.range (localVolMap req z₂) ≤ LinearMap.range (localVolMap req z₁) := by
    rintro _ ⟨c, rfl⟩
    refine ⟨fun j => (fontaineModel p).incl K (WittVector.teichmuller p (u j)) * c j, ?_⟩
    ext a
    change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
    congr 1
    change ∑ j, req.row a j * ((fontaineModel p).incl K (WittVector.teichmuller p (z₁ j)) *
        ((fontaineModel p).incl K (WittVector.teichmuller p (u j)) * c j)) =
      ∑ j, req.row a j * ((fontaineModel p).incl K (WittVector.teichmuller p (z₂ j)) * c j)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hu j, incl_teich_mul']; ring
  let π : (LocalTarget req ⧸ LinearMap.range (localVolMap req z₂)) →ₗ[SCoef p K]
      (LocalTarget req ⧸ LinearMap.range (localVolMap req z₁)) :=
    Submodule.factor hsub
  have hsurj : Function.Surjective π := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hker_fg : (LinearMap.ker π).FG := by
    -- `ker π = image of localVolMap req z₁` in `LocalTarget req ⧸ range f₂`, generated by `Fin r` standard basis!
    let gen : Finset (LocalTarget req ⧸ LinearMap.range (localVolMap req z₂)) :=
      Finset.univ.image fun j : Fin r =>
        Submodule.Quotient.mk (localVolMap req z₁ (Pi.single j 1))
    refine ⟨gen, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro q hq
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change Submodule.Quotient.mk (localVolMap req z₁ (Pi.single j 1)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨Pi.single j 1, rfl⟩
    · intro q hq
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      rw [LinearMap.mem_ker] at hq
      change Submodule.Quotient.mk x = (0 : LocalTarget req ⧸ LinearMap.range (localVolMap req z₁)) at hq
      rw [Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨c, rfl⟩ := hq
      have hc : c = ∑ j : Fin r, c j • Pi.single j (1 : SCoef p K) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hc, map_sum]
      change (Submodule.mkQ _) (∑ j : Fin r, localVolMap req z₁ (c j • Pi.single j 1)) ∈ _
      rw [map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
  exact HasWittLen.le_of_surj_fg_ker
    (localColengthVal_hasWittLen req hInd z₂ hz₂)
    (localColengthVal_hasWittLen req hInd z₁ hz₁)
    π hsurj hker_fg

/-- `localColengthVal` depends only on the valuations `(val (z j))_j`. -/
lemma localColengthVal_eq_of_val_eq {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep)
    {z₁ z₂ : Fin r → V0 p} (hz₁ : ∀ j, z₁ j ≠ 0) (hz₂ : ∀ j, z₂ j ≠ 0)
    (heq : ∀ j, (valDomainV0 p).val (z₁ j) = (valDomainV0 p).val (z₂ j)) :
    localColengthVal req hInd z₁ hz₁ = localColengthVal req hInd z₂ hz₂ :=
  le_antisymm
    (localColengthVal_mono req hInd hz₁ hz₂ fun j => (heq j).le)
    (localColengthVal_mono req hInd hz₂ hz₁ fun j => (heq j).ge)

/-- Lipschitz bound on value-group shifts (`lem:B3` proof):
`localColengthVal z₁ - localColengthVal z₂ ≤ totalOrder req * δ` whenever `val(z₁ j) ≤ val(z₂ j) + δ`. -/
theorem localColengthVal_sub_le {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep)
    {z₁ z₂ : Fin r → V0 p} (hz₁ : ∀ j, z₁ j ≠ 0) (hz₂ : ∀ j, z₂ j ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hbound : ∀ j, (valDomainV0 p).val (z₁ j) ≤ (valDomainV0 p).val (z₂ j) + δ) :
    localColengthVal req hInd z₁ hz₁ - localColengthVal req hInd z₂ hz₂ ≤
      (totalOrder req : ℝ) * δ := by
  by_contra hlt
  push Not at hlt
  have htot_pos : (0 : ℝ) < (totalOrder req : ℝ) := by
    by_contra hle0; push Not at hle0
    have htot0 : totalOrder req = 0 := by exact_mod_cast le_antisymm hle0 (Nat.cast_nonneg _)
    -- If `totalOrder req = 0`, every `req.order a = 0`, so `localColengthVal = 0`.
    have hord0 : ∀ a, req.order a = 0 := fun a =>
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun b _ => Nat.zero_le (req.order b))
        (Finset.mem_univ a)).trans_eq htot0)
    have : Subsingleton (LocalTarget req) := ⟨fun x y => funext fun a => by
      obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (x a)
      obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (y a)
      rw [← hu, ← hv, Ideal.Quotient.eq]
      change u - v ∈ Ideal.span {etaSlot (req.slot a) ^ req.order a}
      rw [hord0 a, pow_zero]
      exact Ideal.mem_span_singleton.mpr (one_dvd _)⟩
    have hsubQ1 : Subsingleton (LocalTarget req ⧸ LinearMap.range (localVolMap req z₁)) :=
      ⟨fun x y => by
        obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ x
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
        exact congrArg Submodule.Quotient.mk (Subsingleton.elim u v)⟩
    have hsubQ2 : Subsingleton (LocalTarget req ⧸ LinearMap.range (localVolMap req z₂)) :=
      ⟨fun x y => by
        obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ x
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
        exact congrArg Submodule.Quotient.mk (Subsingleton.elim u v)⟩
    have h1 := localColengthVal_eq_of_hasWittLen req hInd z₁ hz₁ HasWittLen.subsingleton
    have h2 := localColengthVal_eq_of_hasWittLen req hInd z₂ hz₂ HasWittLen.subsingleton
    rw [h1, h2, sub_self, htot0, Nat.cast_zero, zero_mul] at hlt
    exact lt_irrefl 0 hlt
  let ε : ℝ := ((localColengthVal req hInd z₁ hz₁ - localColengthVal req hInd z₂ hz₂) -
    (totalOrder req : ℝ) * δ) / (2 * (totalOrder req : ℝ))
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  obtain ⟨zε, hzε_ne, hδ_lt, hε_lt⟩ := exists_valGroupV0_between (p := p) hδ (lt_add_of_pos_right δ hε)
  have hle : ∀ j, (valDomainV0 p).val (z₁ j) ≤ (valDomainV0 p).val (zε * z₂ j) := fun j => by
    rw [(valDomainV0 p).val_mul hzε_ne (hz₂ j)]
    linarith [hbound j]
  have hmono := localColengthVal_mono req hInd hz₁ (fun j => mul_ne_zero hzε_ne (hz₂ j)) hle
  rw [localColengthVal_mul_common req hInd z₂ hz₂ hzε_ne] at hmono
  have h1 : (totalOrder req : ℝ) * (valDomainV0 p).val zε < (totalOrder req : ℝ) * (δ + ε) :=
    mul_lt_mul_of_pos_left hε_lt htot_pos
  have h2 : (totalOrder req : ℝ) * ε =
      ((localColengthVal req hInd z₁ hz₁ - localColengthVal req hInd z₂ hz₂) -
        (totalOrder req : ℝ) * δ) / 2 := by
    dsimp only [ε]; field_simp
  linarith

/-- Symmetric Lipschitz bound on value-group shifts. -/
theorem localColengthVal_lipschitz {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep)
    {z₁ z₂ : Fin r → V0 p} (hz₁ : ∀ j, z₁ j ≠ 0) (hz₂ : ∀ j, z₂ j ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ j, |(valDomainV0 p).val (z₁ j) - (valDomainV0 p).val (z₂ j)| ≤ δ) :
    |localColengthVal req hInd z₁ hz₁ - localColengthVal req hInd z₂ hz₂| ≤
      (totalOrder req : ℝ) * δ := by
  rw [abs_le]
  constructor
  · have h := localColengthVal_sub_le req hInd hz₂ hz₁ hδ fun j => by
      linarith [(abs_le.mp (hbound j)).1]
    linarith
  · exact localColengthVal_sub_le req hInd hz₁ hz₂ hδ fun j => by
      linarith [(abs_le.mp (hbound j)).2]

/-- **`eq:B6depth`**: If `val x ≥ localColengthVal req 1 + max_j val(z j)`, then
`[x] • N ⊆ range (localVolMap req z)`. -/
theorem teich_smul_target_le_range {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep)
    (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0) {x : V0 p} (hx : x ≠ 0)
    (hdepth : ∀ j : Fin r,
      localColengthVal req hInd (fun _ => 1) (fun _ => one_ne_zero) + (valDomainV0 p).val (z j) ≤
        (valDomainV0 p).val x)
    (hdepth0 : localColengthVal req hInd (fun _ => 1) (fun _ => one_ne_zero) ≤ (valDomainV0 p).val x) :
    teichTargetSub req x ≤ LinearMap.range (localVolMap req z) := by
  -- Step 1: Pick `z_max` realizing `max_j val(z j)` (or `1` if `r = 0`).
  have hmax : ∃ zmax : V0 p, zmax ≠ 0 ∧
      (∀ j : Fin r, (valDomainV0 p).val (z j) ≤ (valDomainV0 p).val zmax) ∧
      localColengthVal req hInd (fun _ => 1) (fun _ => one_ne_zero) + (valDomainV0 p).val zmax ≤
        (valDomainV0 p).val x := by
    by_cases hr : r = 0
    · subst hr
      exact ⟨1, one_ne_zero, fun j => j.elim0, by rw [(valDomainV0 p).val_one, add_zero]; exact hdepth0⟩
    · have : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩
      obtain ⟨j0, _, hj0⟩ := Finset.exists_max_image Finset.univ (fun j : Fin r => (valDomainV0 p).val (z j))
        Finset.univ_nonempty
      exact ⟨z j0, hz j0, fun j => hj0 j (Finset.mem_univ j), hdepth j0⟩
  obtain ⟨zmax, hzmax_ne, hzmax_ge, hdepth_max⟩ := hmax
  -- Step 2: `zmax ∣ x` so `x = zmax * y` with `val y ≥ localColengthVal req 1`.
  have hL0_nn := localColengthVal_nonneg req hInd (fun _ => 1) (fun _ => one_ne_zero)
  have hdvd_mx : zmax ∣ x := (valDomainV0 p).dvd_of_val_le hzmax_ne (Or.inr (by linarith))
  obtain ⟨y, hy⟩ := hdvd_mx
  have hy_ne : y ≠ 0 := by rintro rfl; rw [mul_zero] at hy; exact hx hy
  have hy_val : localColengthVal req hInd (fun _ => 1) (fun _ => one_ne_zero) ≤ (valDomainV0 p).val y := by
    have := (valDomainV0 p).val_mul hzmax_ne hy_ne
    rw [← hy] at this
    linarith
  -- Step 3: `[y]` kills `N / im f_1` by `HasWittLen.teich_annihilator` (`eq:B2annihilator`).
  have hy_kill := (localColengthVal_hasWittLen req hInd (fun _ => 1) (fun _ => one_ne_zero)).teich_annihilator
    hy_ne hy_val
  -- Step 4: `[zmax] • im f_1 ⊆ im f_z`, so `[x] • N = [zmax] • ([y] • N) ⊆ [zmax] • im f_1 ⊆ im f_z`!
  rintro _ ⟨n, rfl⟩
  have hn_mem : (fontaineModel p).incl K (WittVector.teichmuller p y) • n ∈
      LinearMap.range (localVolMap req (fun _ => 1)) := by
    have hq := hy_kill (Submodule.Quotient.mk n)
    change Submodule.Quotient.mk ((fontaineModel p).incl K (WittVector.teichmuller p y) • n) = 0 at hq
    exact (Submodule.Quotient.mk_eq_zero _).mp hq
  obtain ⟨c, hc⟩ := hn_mem
  have hdvd_z : ∀ j, z j ∣ zmax := fun j => (valDomainV0 p).dvd_of_val_le (hz j) (Or.inr (hzmax_ge j))
  choose u hu using hdvd_z
  refine ⟨fun j => (fontaineModel p).incl K (WittVector.teichmuller p (u j)) * c j, ?_⟩
  change localVolMap req z _ = (fontaineModel p).incl K (WittVector.teichmuller p x) • n
  have hx_mul : (fontaineModel p).incl K (WittVector.teichmuller p x) =
      (fontaineModel p).incl K (WittVector.teichmuller p zmax) *
      (fontaineModel p).incl K (WittVector.teichmuller p y) := hy ▸ incl_teich_mul' zmax y
  have hsm : (fontaineModel p).incl K (WittVector.teichmuller p x) • n =
      (fontaineModel p).incl K (WittVector.teichmuller p zmax) •
        ((fontaineModel p).incl K (WittVector.teichmuller p y) • n) := by
    let az : SCoef p K := (fontaineModel p).incl K (WittVector.teichmuller p zmax)
    let ay : SCoef p K := (fontaineModel p).incl K (WittVector.teichmuller p y)
    rw [hx_mul]
    exact mul_smul az ay n
  rw [hsm, ← hc]
  ext a
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
  congr 1
  change ∑ j, req.row a j * ((fontaineModel p).incl K (WittVector.teichmuller p (z j)) *
      ((fontaineModel p).incl K (WittVector.teichmuller p (u j)) * c j)) =
    (fontaineModel p).incl K (WittVector.teichmuller p zmax) *
      ∑ j, req.row a j * ((fontaineModel p).incl K (WittVector.teichmuller p 1) * c j)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hone : (fontaineModel p).incl K (WittVector.teichmuller p (1 : V0 p)) = 1 := by
    rw [map_one (WittVector.teichmuller p)]
    exact ((fontaineModel p).incl K).map_one
  rw [hone, one_mul, hu j, incl_teich_mul']; ring

/-- **`eq:B6trunc`**: whenever `[x] • N ≤ im (localVolMap req z)`,
`localColengthVal req z = totalOrder req * val x - W(im f_z / [x] • N)`. -/
theorem localColengthVal_eq_trunc_sub {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep)
    (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0) {x : V0 p} (hx : x ≠ 0)
    (hsub : teichTargetSub req x ≤ LinearMap.range (localVolMap req z)) :
    ∃ W_img : ℝ, 0 ≤ W_img ∧
      HasWittLen (p := p) (K := K)
        (M := (LinearMap.range (localVolMap req z)).map (Submodule.mkQ (teichTargetSub req x))) W_img ∧
      localColengthVal req hInd z hz =
        (totalOrder req : ℝ) * (valDomainV0 p).val x - W_img := by
  let N := LocalTarget req
  let I := LinearMap.range (localVolMap req z)
  let Tx := teichTargetSub req x
  let U : Submodule (SCoef p K) (N ⧸ Tx) := I.map (Submodule.mkQ Tx)
  have hU_fg : U.FG := by
    let gen : Finset (N ⧸ Tx) :=
      Finset.univ.image fun j : Fin r => Submodule.Quotient.mk (localVolMap req z (Pi.single j 1))
    refine ⟨gen, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro q hq
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨localVolMap req z (Pi.single j 1), ⟨Pi.single j 1, rfl⟩, rfl⟩
    · rintro q ⟨_, ⟨c, rfl⟩, rfl⟩
      have hc : c = ∑ j : Fin r, c j • Pi.single j (1 : SCoef p K) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hc, map_sum, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
  obtain ⟨W_img, W_q, hW_img_nn, _, hadd, hWU, hWQ⟩ :=
    (HasWittLen.of_localTarget_quot_teich req hx).of_sub_and_quot_fg U hU_fg
  let π : (N ⧸ Tx) →ₗ[SCoef p K] (N ⧸ I) := Submodule.factor hsub
  have hπ_surj : Function.Surjective π := fun q => by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective I q
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  have hπ_ker : LinearMap.ker π = U := by
    ext q
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective Tx q
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk v = (0 : N ⧸ I) ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hv; exact ⟨v, hv, rfl⟩
    · rintro ⟨w, hw, hvw⟩
      have hdiff : w - v ∈ Tx := (Submodule.Quotient.eq _).mp hvw
      have hdiffI : w - v ∈ I := hsub hdiff
      simpa using I.sub_mem hw hdiffI
  let eQ : ((N ⧸ Tx) ⧸ U) ≃ₗ[SCoef p K] (N ⧸ I) :=
    (Submodule.quotEquivOfEq _ _ hπ_ker.symm).trans (LinearMap.quotKerEquivOfSurjective π hπ_surj)
  have hW_q_eq : localColengthVal req hInd z hz = W_q :=
    localColengthVal_eq_of_hasWittLen req hInd z hz (hWQ.congr eQ)
  exact ⟨W_img, hW_img_nn, hWU, by linarith⟩

/-! ### Section 3: Unique continuous real-shift extension `localColength` (`def:B6volume`) -/

/-- Nonnegative real-shift local colength defined by right-continuous infimum over value-group
upper approximations. -/
def localColengthNonneg {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep) (d : Fin r → ℝ) : ℝ :=
  sInf {w : ℝ | ∃ (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0),
    (∀ j, d j ≤ (valDomainV0 p).val (z j)) ∧ w = localColengthVal req hInd z hz}

private lemma localColengthNonneg_set_nonempty {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep) (d : Fin r → ℝ) :
    {w : ℝ | ∃ (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0),
      (∀ j, d j ≤ (valDomainV0 p).val (z j)) ∧ w = localColengthVal req hInd z hz}.Nonempty := by
  let M : ℝ := max 0 (∑ j : Fin r, |d j|)
  have hM : 0 ≤ M := le_max_left _ _
  obtain ⟨zM, hzM_ne, hM_lt, _⟩ := exists_valGroupV0_between (p := p) hM (lt_add_one M)
  refine ⟨localColengthVal req hInd (fun _ => zM) (fun _ => hzM_ne),
    fun _ => zM, fun _ => hzM_ne, fun j => ?_, rfl⟩
  have hdj : d j ≤ M := by
    have h1 : d j ≤ |d j| := le_abs_self (d j)
    have h2 : |d j| ≤ ∑ i : Fin r, |d i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (d i)) (Finset.mem_univ j)
    exact h1.trans (h2.trans (le_max_right _ _))
  exact hdj.trans hM_lt

private lemma localColengthNonneg_set_bddBelow {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep) (d : Fin r → ℝ) :
    BddBelow {w : ℝ | ∃ (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0),
      (∀ j, d j ≤ (valDomainV0 p).val (z j)) ∧ w = localColengthVal req hInd z hz} :=
  ⟨0, by rintro w ⟨z, hz, _, rfl⟩; exact localColengthVal_nonneg req hInd z hz⟩

lemma localColengthNonneg_val {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep)
    (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0) :
    localColengthNonneg req hInd (fun j => (valDomainV0 p).val (z j)) =
      localColengthVal req hInd z hz := by
  apply le_antisymm
  · exact csInf_le (localColengthNonneg_set_bddBelow req hInd _) ⟨z, hz, fun _ => le_rfl, rfl⟩
  · refine le_csInf (localColengthNonneg_set_nonempty req hInd _) ?_
    rintro w ⟨z', hz', hle, rfl⟩
    exact localColengthVal_mono req hInd hz hz' hle

lemma localColengthNonneg_mono {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep)
    {d₁ d₂ : Fin r → ℝ} (hle : ∀ j, d₁ j ≤ d₂ j) :
    localColengthNonneg req hInd d₁ ≤ localColengthNonneg req hInd d₂ := by
  refine le_csInf (localColengthNonneg_set_nonempty req hInd d₂) ?_
  rintro w ⟨z, hz, hdz, rfl⟩
  exact csInf_le (localColengthNonneg_set_bddBelow req hInd d₁)
    ⟨z, hz, fun j => (hle j).trans (hdz j), rfl⟩

lemma localColengthNonneg_add_common {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep)
    {d : Fin r → ℝ} (hd : ∀ j, 0 ≤ d j) {t : ℝ} (ht : 0 ≤ t) :
    localColengthNonneg req hInd (fun j => d j + t) =
      localColengthNonneg req hInd d + (totalOrder req : ℝ) * t := by
  apply le_antisymm
  · -- Upper bound: for every `ε > 0`, pick `z_t` with `t < val z_t < t + ε`.
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ : ℝ := ε / ((totalOrder req : ℝ) + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨zt, hzt_ne, ht_lt, ht_ub⟩ := exists_valGroupV0_between (p := p) ht (lt_add_of_pos_right t hδ)
    have hle : localColengthNonneg req hInd (fun j => d j + t) ≤
        localColengthNonneg req hInd d + (totalOrder req : ℝ) * (valDomainV0 p).val zt := by
      have h1 : localColengthNonneg req hInd (fun j => d j + t) - (totalOrder req : ℝ) * (valDomainV0 p).val zt ≤
          localColengthNonneg req hInd d := by
        refine le_csInf (localColengthNonneg_set_nonempty req hInd d) ?_
        rintro w ⟨z, hz, hdz, rfl⟩
        have hmem : localColengthVal req hInd z hz + (totalOrder req : ℝ) * (valDomainV0 p).val zt ∈
            {w : ℝ | ∃ (z' : Fin r → V0 p) (hz' : ∀ j, z' j ≠ 0),
              (∀ j, d j + t ≤ (valDomainV0 p).val (z' j)) ∧ w = localColengthVal req hInd z' hz'} := by
          refine ⟨fun j => zt * z j, fun j => mul_ne_zero hzt_ne (hz j), fun j => ?_,
            (localColengthVal_mul_common req hInd z hz hzt_ne).symm⟩
          rw [(valDomainV0 p).val_mul hzt_ne (hz j)]
          linarith [hdz j]
        have hinf := csInf_le (localColengthNonneg_set_bddBelow req hInd (fun j => d j + t)) hmem
        change localColengthNonneg req hInd (fun j => d j + t) ≤ _ at hinf
        linarith
      linarith
    have hmul : (totalOrder req : ℝ) * (valDomainV0 p).val zt ≤ (totalOrder req : ℝ) * t + ε := by
      have h1 : (totalOrder req : ℝ) * ((valDomainV0 p).val zt - t) ≤ (totalOrder req : ℝ) * δ :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have h2 : (totalOrder req : ℝ) * δ ≤ ε := by
        dsimp only [δ]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) (totalOrder req)]
      linarith
    linarith
  · -- Lower bound: approximate `d j` from above by `z j` with `d j < val (z j) < d j + δ`.
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ : ℝ := ε / (2 * ((totalOrder req : ℝ) + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    have happrox : ∀ j : Fin r, ∃ z : V0 p, z ≠ 0 ∧ d j ≤ (valDomainV0 p).val z ∧
        (valDomainV0 p).val z ≤ d j + δ := fun j => by
      obtain ⟨z, hz, h1, h2⟩ := exists_valGroupV0_between (p := p) (hd j) (lt_add_of_pos_right (d j) hδ)
      exact ⟨z, hz, h1, h2.le⟩
    choose z₀ hz₀ hdz₀ hzub₀ using happrox
    have hbase : localColengthNonneg req hInd d ≤ localColengthVal req hInd z₀ hz₀ :=
      csInf_le (localColengthNonneg_set_bddBelow req hInd d) ⟨z₀, hz₀, hdz₀, rfl⟩
    -- For every `z'` with `d j + t ≤ val (z' j)`:
    have hinf_lb : localColengthVal req hInd z₀ hz₀ + (totalOrder req : ℝ) * t - ε ≤
        localColengthNonneg req hInd (fun j => d j + t) := by
      refine le_csInf (localColengthNonneg_set_nonempty req hInd (fun j => d j + t)) ?_
      rintro w ⟨z', hz', hdz', rfl⟩
      -- Pick `zt` with `t ≤ val zt ≤ t + δ`; then `val(zt * z₀ j) ≤ val(z' j) + 2*δ`!
      obtain ⟨zt, hzt_ne, ht1, ht2⟩ := exists_valGroupV0_between (p := p) ht (lt_add_of_pos_right t hδ)
      have hdiff := localColengthVal_sub_le req hInd (fun j => mul_ne_zero hzt_ne (hz₀ j)) hz'
        (by linarith : (0 : ℝ) ≤ 2 * δ) (fun j => by
          rw [(valDomainV0 p).val_mul hzt_ne (hz₀ j)]
          linarith [hzub₀ j, hdz' j])
      rw [localColengthVal_mul_common req hInd z₀ hz₀ hzt_ne] at hdiff
      have h1 : (totalOrder req : ℝ) * (2 * δ) ≤ ε := by
        dsimp only [δ]
        have hpos : (0 : ℝ) < (totalOrder req : ℝ) + 1 := by positivity
        rw [show (totalOrder req : ℝ) * (2 * (ε / (2 * ((totalOrder req : ℝ) + 1)))) =
          (totalOrder req : ℝ) * ε / ((totalOrder req : ℝ) + 1) by field_simp]
        rw [div_le_iff₀ hpos]
        nlinarith [Nat.cast_nonneg (α := ℝ) (totalOrder req)]
      have h2 : (totalOrder req : ℝ) * t ≤ (totalOrder req : ℝ) * (valDomainV0 p).val zt :=
        mul_le_mul_of_nonneg_left ht1 (Nat.cast_nonneg _)
      linarith
    linarith

/-- Full local colength `ℓ_u(d)` defined for ARBITRARY signed real shift vectors `d : Fin r → ℝ`
(`def:B6volume`). -/
def localColength {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep) (d : Fin r → ℝ) : ℝ :=
  let c : ℝ := ∑ j : Fin r, |d j|
  localColengthNonneg req hInd (fun j => d j + c) - (totalOrder req : ℝ) * c

lemma localColength_eq_of_shift {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep) (d : Fin r → ℝ)
    {c : ℝ} (hc : ∀ j, 0 ≤ d j + c) :
    localColength req hInd d =
      localColengthNonneg req hInd (fun j => d j + c) - (totalOrder req : ℝ) * c := by
  let c₀ : ℝ := ∑ j : Fin r, |d j|
  have hc₀ : ∀ j, 0 ≤ d j + c₀ := fun j => by
    have h1 : -d j ≤ |d j| := neg_le_abs (d j)
    have h2 : |d j| ≤ c₀ := Finset.single_le_sum (fun i _ => abs_nonneg (d i)) (Finset.mem_univ j)
    linarith
  let M : ℝ := max c c₀
  have h1 := localColengthNonneg_add_common req hInd hc₀ (sub_nonneg.mpr (le_max_right c c₀))
  have h2 := localColengthNonneg_add_common req hInd hc (sub_nonneg.mpr (le_max_left c c₀))
  have hfun1 : (fun j => d j + c₀ + (M - c₀)) = fun j => d j + M := by ext j; ring
  have hfun2 : (fun j => d j + c + (M - c)) = fun j => d j + M := by ext j; ring
  rw [hfun1] at h1
  rw [hfun2] at h2
  change localColengthNonneg req hInd (fun j => d j + c₀) - (totalOrder req : ℝ) * c₀ = _
  linarith

lemma localColength_eq_nonneg {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep) {d : Fin r → ℝ} (hd : ∀ j, 0 ≤ d j) :
    localColength req hInd d = localColengthNonneg req hInd d := by
  have h := localColength_eq_of_shift req hInd d (c := 0) (by simpa using hd)
  simpa using h

/-- `localColength` agrees with `localColengthVal` on all value-group shift vectors. -/
theorem localColength_val {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep) (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0) :
    localColength req hInd (fun j => (valDomainV0 p).val (z j)) =
      localColengthVal req hInd z hz := by
  rw [localColength_eq_nonneg req hInd (fun j => (valDomainV0 p).val_nonneg (z j)),
    localColengthNonneg_val]

/-- Common translation rule for arbitrary signed shifts `t : ℝ` (`def:B6volume`). -/
theorem localColength_add_common {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep) (d : Fin r → ℝ) (t : ℝ) :
    localColength req hInd (fun j => d j + t) =
      localColength req hInd d + (totalOrder req : ℝ) * t := by
  let c : ℝ := ∑ j : Fin r, |d j| + |t|
  have hc1 : ∀ j, 0 ≤ (d j + t) + (c - t) := fun j => by
    have h1 : -d j ≤ |d j| := neg_le_abs (d j)
    have h2 : |d j| ≤ ∑ i : Fin r, |d i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (d i)) (Finset.mem_univ j)
    have h3 : 0 ≤ |t| := abs_nonneg t
    linarith
  have hc2 : ∀ j, 0 ≤ d j + c := fun j => by
    have := hc1 j; linarith
  rw [localColength_eq_of_shift req hInd (fun j => d j + t) hc1,
    localColength_eq_of_shift req hInd d hc2]
  have hfun : (fun j => d j + t + (c - t)) = fun j => d j + c := by ext j; ring
  rw [hfun]; ring

/-- Monotonicity of `localColength` for arbitrary signed real shifts. -/
theorem localColength_mono {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep)
    {d₁ d₂ : Fin r → ℝ} (hle : ∀ j, d₁ j ≤ d₂ j) :
    localColength req hInd d₁ ≤ localColength req hInd d₂ := by
  let c : ℝ := ∑ j : Fin r, |d₁ j|
  have hc1 : ∀ j, 0 ≤ d₁ j + c := fun j => by
    have h1 : -d₁ j ≤ |d₁ j| := neg_le_abs (d₁ j)
    have h2 : |d₁ j| ≤ c := Finset.single_le_sum (fun i _ => abs_nonneg (d₁ i)) (Finset.mem_univ j)
    linarith
  have hc2 : ∀ j, 0 ≤ d₂ j + c := fun j => by linarith [hc1 j, hle j]
  rw [localColength_eq_of_shift req hInd d₁ hc1, localColength_eq_of_shift req hInd d₂ hc2]
  have hm := localColengthNonneg_mono req hInd (d₁ := fun j => d₁ j + c) (d₂ := fun j => d₂ j + c)
    (fun j => by linarith [hle j])
  linarith

/-- Global `(totalOrder req)`-Lipschitz continuity of `localColength` in `ℓ^∞` on `ℝ^r`. -/
theorem localColength_lipschitz {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep)
    (d₁ d₂ : Fin r → ℝ) {δ : ℝ} (hbound : ∀ j, |d₁ j - d₂ j| ≤ δ) :
    |localColength req hInd d₁ - localColength req hInd d₂| ≤
      (totalOrder req : ℝ) * δ := by
  rw [abs_le]
  have h1 : localColength req hInd d₁ ≤ localColength req hInd d₂ + (totalOrder req : ℝ) * δ := by
    rw [← localColength_add_common req hInd d₂ δ]
    exact localColength_mono req hInd fun j => by linarith [(abs_le.mp (hbound j)).2]
  have h2 : localColength req hInd d₂ ≤ localColength req hInd d₁ + (totalOrder req : ℝ) * δ := by
    rw [← localColength_add_common req hInd d₁ δ]
    exact localColength_mono req hInd fun j => by linarith [(abs_le.mp (hbound j)).1]
  constructor <;> linarith

/-! ### Section 4: Finite-depth truncated colength `truncColength` & stabilization (`eq:B6finite`, `eq:B6stable`) -/

/-- Existence of the intrinsic Witt length of `N / (P I(z) + [x] N)` for ANY (possibly dependent)
request list `req`, multiplier `P : ℕ`, `x ≠ 0`, and value-group shifts `z : Fin r → V0 p`
(`eq:B6finite`). -/
lemma truncColengthVal_exists {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (P : ℕ)
    {x : V0 p} (hx : x ≠ 0) (z : Fin r → V0 p) :
    ∃ W : ℝ, 0 ≤ W ∧
      HasWittLen (p := p) (K := K)
        (M := LocalTarget (req.scaleNat P) ⧸
          (LinearMap.range (localVolMap (req.scaleNat P) z) ⊔ teichTargetSub (req.scaleNat P) x)) W := by
  let reqP := req.scaleNat P
  let N := LocalTarget reqP
  let I := LinearMap.range (localVolMap reqP z)
  let Tx := teichTargetSub reqP x
  let U : Submodule (SCoef p K) (N ⧸ Tx) := I.map (Submodule.mkQ Tx)
  have hU_fg : U.FG := by
    let gen : Finset (N ⧸ Tx) :=
      Finset.univ.image fun j : Fin r =>
        Submodule.Quotient.mk (localVolMap reqP z (Pi.single j 1))
    refine ⟨gen, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro q hq
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨localVolMap reqP z (Pi.single j 1), ⟨Pi.single j 1, rfl⟩, rfl⟩
    · rintro q ⟨_, ⟨c, rfl⟩, rfl⟩
      have hc : c = ∑ j : Fin r, c j • Pi.single j (1 : SCoef p K) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hc, map_sum, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
  obtain ⟨_, W, _, hW_nn, _, _, hWQ⟩ :=
    (HasWittLen.of_localTarget_quot_teich reqP hx).of_sub_and_quot_fg U hU_fg
  -- `(N ⧸ Tx) ⧸ U ≃ₗ[S] N ⧸ (I ⊔ Tx)`.
  let π : (N ⧸ Tx) →ₗ[SCoef p K] (N ⧸ (I ⊔ Tx)) := Submodule.factor le_sup_right
  have hπ_surj : Function.Surjective π := fun q => by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (I ⊔ Tx) q
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  have hπ_ker : LinearMap.ker π = U := by
    ext q
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective Tx q
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk v = (0 : N ⧸ (I ⊔ Tx)) ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_sup]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      refine ⟨a, ha, ?_⟩
      change Submodule.Quotient.mk a = Submodule.Quotient.mk (a + b)
      rw [Submodule.Quotient.eq]
      simpa using Tx.neg_mem hb
    · rintro ⟨a, ha, hav⟩
      have hdiff : a - v ∈ Tx := (Submodule.Quotient.eq _).mp hav
      exact ⟨a, ha, v - a, by simpa using Tx.neg_mem hdiff, by abel⟩
  let e : ((N ⧸ Tx) ⧸ U) ≃ₗ[SCoef p K] (N ⧸ (I ⊔ Tx)) :=
    (Submodule.quotEquivOfEq _ _ hπ_ker.symm).trans (LinearMap.quotKerEquivOfSurjective π hπ_surj)
  exact ⟨W, hW_nn, hWQ.congr e⟩

/-- Finite-depth truncated colength `ℓ_{u, x}^P(z) = λ(N / (P I(z) + [x] N))` (`eq:B6finite`). -/
def truncColengthVal {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (P : ℕ) {x : V0 p} (hx : x ≠ 0) (z : Fin r → V0 p) : ℝ :=
  (truncColengthVal_exists req P hx z).choose

lemma truncColengthVal_nonneg {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (P : ℕ) {x : V0 p} (hx : x ≠ 0) (z : Fin r → V0 p) :
    0 ≤ truncColengthVal req P hx z :=
  (truncColengthVal_exists req P hx z).choose_spec.1

lemma truncColengthVal_hasWittLen {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (P : ℕ) {x : V0 p} (hx : x ≠ 0) (z : Fin r → V0 p) :
    HasWittLen (p := p) (K := K)
      (M := LocalTarget (req.scaleNat P) ⧸
        (LinearMap.range (localVolMap (req.scaleNat P) z) ⊔ teichTargetSub (req.scaleNat P) x))
      (truncColengthVal req P hx z) :=
  (truncColengthVal_exists req P hx z).choose_spec.2

lemma truncColengthVal_eq_of_hasWittLen {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (P : ℕ) {x : V0 p} (hx : x ≠ 0) (z : Fin r → V0 p)
    {W : ℝ} (hW : HasWittLen (p := p) (K := K)
      (M := LocalTarget (req.scaleNat P) ⧸
        (LinearMap.range (localVolMap (req.scaleNat P) z) ⊔ teichTargetSub (req.scaleNat P) x)) W) :
    truncColengthVal req P hx z = W :=
  (truncColengthVal_hasWittLen req P hx z).unique hW

/-- Joint monotonicity of `truncColengthVal` in `(x, z)` (`§6.4`). -/
theorem truncColengthVal_mono {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (P : ℕ)
    {x₁ x₂ : V0 p} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hxle : (valDomainV0 p).val x₁ ≤ (valDomainV0 p).val x₂)
    {z₁ z₂ : Fin r → V0 p} (hz₁ : ∀ j, z₁ j ≠ 0)
    (hzle : ∀ j, (valDomainV0 p).val (z₁ j) ≤ (valDomainV0 p).val (z₂ j)) :
    truncColengthVal req P hx₁ z₁ ≤ truncColengthVal req P hx₂ z₂ := by
  obtain ⟨ux, hux⟩ := (valDomainV0 p).dvd_of_val_le hx₁ (Or.inr hxle)
  have hdvd_z : ∀ j, z₁ j ∣ z₂ j := fun j => (valDomainV0 p).dvd_of_val_le (hz₁ j) (Or.inr (hzle j))
  choose uz huz using hdvd_z
  let reqP := req.scaleNat P
  let N := LocalTarget reqP
  let I₁ := LinearMap.range (localVolMap reqP z₁)
  let I₂ := LinearMap.range (localVolMap reqP z₂)
  let T₁ := teichTargetSub reqP x₁
  let T₂ := teichTargetSub reqP x₂
  have hI : I₂ ≤ I₁ := by
    rintro _ ⟨c, rfl⟩
    refine ⟨fun j => (fontaineModel p).incl K (WittVector.teichmuller p (uz j)) * c j, ?_⟩
    ext a
    change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
    congr 1
    change ∑ j, ((P : SCoef p K) * req.row a j) * ((fontaineModel p).incl K (WittVector.teichmuller p (z₁ j)) *
        ((fontaineModel p).incl K (WittVector.teichmuller p (uz j)) * c j)) =
      ∑ j, ((P : SCoef p K) * req.row a j) * ((fontaineModel p).incl K (WittVector.teichmuller p (z₂ j)) * c j)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [huz j, incl_teich_mul']; ring
  have hT : T₂ ≤ T₁ := by
    rintro _ ⟨n, rfl⟩
    refine ⟨(fontaineModel p).incl K (WittVector.teichmuller p ux) • n, ?_⟩
    change (fontaineModel p).incl K (WittVector.teichmuller p x₁) •
      ((fontaineModel p).incl K (WittVector.teichmuller p ux) • n) =
      (fontaineModel p).incl K (WittVector.teichmuller p x₂) • n
    have hmul : (fontaineModel p).incl K (WittVector.teichmuller p x₁) *
        (fontaineModel p).incl K (WittVector.teichmuller p ux) =
        (fontaineModel p).incl K (WittVector.teichmuller p x₂) := (hux ▸ incl_teich_mul' x₁ ux).symm
    let a₁ : SCoef p K := (fontaineModel p).incl K (WittVector.teichmuller p x₁)
    let au : SCoef p K := (fontaineModel p).incl K (WittVector.teichmuller p ux)
    exact (mul_smul a₁ au n).symm.trans (by rw [show a₁ * au = _ from hmul])
  let π : (N ⧸ (I₂ ⊔ T₂)) →ₗ[SCoef p K] (N ⧸ (I₁ ⊔ T₁)) :=
    Submodule.factor (sup_le_sup hI hT)
  have hsurj : Function.Surjective π := fun q => by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  have hker_fg : (LinearMap.ker π).FG := by
    -- `I₁ ⊔ T₁` is FG over `S`: `I₁` by `Fin r` basis, `T₁` by `[x₁] • e_a` (`a : α`)!
    let genI : Finset (N ⧸ (I₂ ⊔ T₂)) :=
      Finset.univ.image fun j : Fin r =>
        Submodule.Quotient.mk (localVolMap reqP z₁ (Pi.single j 1))
    let genT : Finset (N ⧸ (I₂ ⊔ T₂)) :=
      Finset.univ.image fun a : α =>
        Submodule.Quotient.mk
          ((fontaineModel p).incl K (WittVector.teichmuller p x₁) •
            (fun b : α => if h : b = a then h ▸ Ideal.Quotient.mk _ (1 : SCoef p K) else 0 : N))
    refine ⟨genI ∪ genT, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro q hq
      rcases Finset.mem_union.mp hq with h1 | h2
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        change Submodule.Quotient.mk _ = (0 : N ⧸ (I₁ ⊔ T₁))
        rw [Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_sup_left ⟨Pi.single j 1, rfl⟩
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h2
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        change Submodule.Quotient.mk _ = (0 : N ⧸ (I₁ ⊔ T₁))
        rw [Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_sup_right ⟨_, rfl⟩
    · intro q hq
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
      rw [LinearMap.mem_ker] at hq
      change Submodule.Quotient.mk v = (0 : N ⧸ (I₁ ⊔ T₁)) at hq
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at hq
      obtain ⟨v₁, ⟨c, rfl⟩, v₂, ⟨n, rfl⟩, rfl⟩ := hq
      change (Submodule.mkQ _) (localVolMap reqP z₁ c + _) ∈ _
      rw [map_add]
      refine Submodule.add_mem _ ?_ ?_
      · have hc : c = ∑ j : Fin r, c j • Pi.single j (1 : SCoef p K) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        rw [hc, map_sum, map_sum]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [map_smul, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
      · choose s hs using fun a : α => Ideal.Quotient.mk_surjective (n a)
        have hn : n = ∑ a : α, s a • (fun b : α => if h : b = a then h ▸ Ideal.Quotient.mk _ (1 : SCoef p K) else 0 : N) := by
          ext b
          rw [Finset.sum_apply]
          rw [Finset.sum_eq_single b]
          · simp only [Pi.smul_apply, ↓reduceDIte]
            rw [← hs b]
            change Ideal.Quotient.mk _ (s b) = Ideal.Quotient.mk _ (s b * 1)
            rw [mul_one]
          · intro a _ hab
            rw [Pi.smul_apply]; simp [hab.symm]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        change (Submodule.mkQ _) ((fontaineModel p).incl K (WittVector.teichmuller p x₁) • n) ∈ _
        rw [hn, Finset.smul_sum, map_sum]
        refine Submodule.sum_mem _ fun a _ => ?_
        rw [smul_comm, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)))
  exact HasWittLen.le_of_surj_fg_ker
    (truncColengthVal_hasWittLen req P hx₂ z₂)
    (truncColengthVal_hasWittLen req P hx₁ z₁)
    π hsurj hker_fg

/-- Common shift rule for `truncColengthVal`: multiplying `x` and all `z j` by `z₀ ≠ 0` adds
`totalOrder req * val z₀` (`§6.4`). -/
theorem truncColengthVal_mul_common {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (P : ℕ)
    {x : V0 p} (hx : x ≠ 0) (z : Fin r → V0 p) {z₀ : V0 p} (hz₀ : z₀ ≠ 0) :
    truncColengthVal req P (mul_ne_zero hz₀ hx) (fun j => z₀ * z j) =
      truncColengthVal req P hx z + (totalOrder req : ℝ) * (valDomainV0 p).val z₀ := by
  let reqP := req.scaleNat P
  let Tz₀ : SCoef p K := (fontaineModel p).incl K (WittVector.teichmuller p z₀)
  let N := LocalTarget reqP
  let S₁ := LinearMap.range (localVolMap reqP z) ⊔ teichTargetSub reqP x
  let S₂ := LinearMap.range (localVolMap reqP (fun j => z₀ * z j)) ⊔ teichTargetSub reqP (z₀ * x)
  have hS₂_eq : S₂ = S₁.map (LinearMap.lsmul (SCoef p K) N Tz₀) := by
    ext v
    rw [Submodule.mem_sup, Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
      refine ⟨localVolMap reqP z c + (fontaineModel p).incl K (WittVector.teichmuller p x) • n,
        Submodule.add_mem _ (Submodule.mem_sup_left ⟨c, rfl⟩) (Submodule.mem_sup_right ⟨n, rfl⟩), ?_⟩
      let Tx_s : SCoef p K := (fontaineModel p).incl K (WittVector.teichmuller p x)
      change Tz₀ • (localVolMap reqP z c + Tx_s • n) = _
      have hmul : Tz₀ * Tx_s =
          (fontaineModel p).incl K (WittVector.teichmuller p (z₀ * x)) := (incl_teich_mul' z₀ x).symm
      rw [smul_add, ← mul_smul Tz₀ Tx_s n, hmul]
      congr 1
      ext a
      change Ideal.Quotient.mk _ (Tz₀ * shiftedRowMap (reqP.row a) z c) =
        Ideal.Quotient.mk _ (shiftedRowMap (reqP.row a) (fun j => z₀ * z j) c)
      congr 1
      change Tz₀ * ∑ j, ((P : SCoef p K) * req.row a j) * ((fontaineModel p).incl K (WittVector.teichmuller p (z j)) * c j) =
        ∑ j, ((P : SCoef p K) * req.row a j) * ((fontaineModel p).incl K (WittVector.teichmuller p (z₀ * z j)) * c j)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [incl_teich_mul']; ring
    · rintro ⟨w, hw, rfl⟩
      rw [Submodule.mem_sup] at hw
      obtain ⟨_, ⟨c, rfl⟩, _, ⟨n, rfl⟩, rfl⟩ := hw
      refine ⟨localVolMap reqP (fun j => z₀ * z j) c, ⟨c, rfl⟩,
        (fontaineModel p).incl K (WittVector.teichmuller p (z₀ * x)) • n, ⟨n, rfl⟩, ?_⟩
      let Tx_s : SCoef p K := (fontaineModel p).incl K (WittVector.teichmuller p x)
      change _ = Tz₀ • (localVolMap reqP z c + Tx_s • n)
      have hmul : Tz₀ * Tx_s =
          (fontaineModel p).incl K (WittVector.teichmuller p (z₀ * x)) := (incl_teich_mul' z₀ x).symm
      rw [smul_add, ← mul_smul Tz₀ Tx_s n, hmul]
      congr 1
      ext a
      change Ideal.Quotient.mk _ (shiftedRowMap (reqP.row a) (fun j => z₀ * z j) c) =
        Ideal.Quotient.mk _ (Tz₀ * shiftedRowMap (reqP.row a) z c)
      congr 1
      change ∑ j, ((P : SCoef p K) * req.row a j) * ((fontaineModel p).incl K (WittVector.teichmuller p (z₀ * z j)) * c j) =
        Tz₀ * ∑ j, ((P : SCoef p K) * req.row a j) * ((fontaineModel p).incl K (WittVector.teichmuller p (z j)) * c j)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [incl_teich_mul']; ring
  have hS₂_le : S₂ ≤ teichTargetSub reqP z₀ := by
    rw [hS₂_eq]; rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
  let ι : (N ⧸ S₁) →ₗ[SCoef p K] (N ⧸ S₂) :=
    Submodule.mapQ S₁ S₂ (LinearMap.lsmul (SCoef p K) N Tz₀)
      (fun w hw => by rw [Submodule.mem_comap, hS₂_eq]; exact ⟨w, hw, rfl⟩)
  let π : (N ⧸ S₂) →ₗ[SCoef p K] (N ⧸ teichTargetSub reqP z₀) := Submodule.factor hS₂_le
  have hinj : Function.Injective ι := by
    intro q₁ q₂ hq
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective S₁ q₁
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective S₁ q₂
    have hmem : Tz₀ • (u - v) ∈ S₂ := by
      have hdiff : Tz₀ • u - Tz₀ • v ∈ S₂ := (Submodule.Quotient.eq _).mp hq
      rwa [smul_sub]
    rw [hS₂_eq, Submodule.mem_map] at hmem
    obtain ⟨w, hw, hwu⟩ := hmem
    have heq := mul_teich_injective_on_localTarget reqP hz₀ hwu
    exact (Submodule.Quotient.eq _).mpr (heq ▸ hw)
  have hsurj : Function.Surjective π := fun q => by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  have hex : LinearMap.range ι = LinearMap.ker π := by
    ext q
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective S₂ q
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    change (∃ y, ι y = Submodule.Quotient.mk v) ↔ Submodule.Quotient.mk v = (0 : N ⧸ teichTargetSub reqP z₀)
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective S₁ y
      have hdiff : Tz₀ • w - v ∈ S₂ := (Submodule.Quotient.eq _).mp hy
      rw [hS₂_eq, Submodule.mem_map] at hdiff
      obtain ⟨s, _, hs⟩ := hdiff
      change Tz₀ • s = Tz₀ • w - v at hs
      refine ⟨w - s, ?_⟩
      change Tz₀ • (w - s) = v
      rw [smul_sub, hs]; abel
    · rintro ⟨w, hw⟩
      exact ⟨Submodule.Quotient.mk w, congrArg Submodule.Quotient.mk hw⟩
  have hW := HasWittLen.of_exact ι π hinj hsurj hex
    (truncColengthVal_hasWittLen req P hx z)
    (HasWittLen.of_localTarget_quot_teich reqP hz₀)
  exact truncColengthVal_eq_of_hasWittLen req P (mul_ne_zero hz₀ hx) (fun j => z₀ * z j) hW

/-- Stabilization of `truncColengthVal` to `localColengthVal` (`eq:B6depth` / `eq:B6threshold`). -/
theorem truncColengthVal_eq_localColengthVal {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (P : ℕ) (hIndP : (req.scaleNat P).Indep)
    {x : V0 p} (hx : x ≠ 0) (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0)
    (hdepth : ∀ j : Fin r,
      localColengthVal (req.scaleNat P) hIndP (fun _ => 1) (fun _ => one_ne_zero) + (valDomainV0 p).val (z j) ≤
        (valDomainV0 p).val x)
    (hdepth0 : localColengthVal (req.scaleNat P) hIndP (fun _ => 1) (fun _ => one_ne_zero) ≤ (valDomainV0 p).val x) :
    truncColengthVal req P hx z = localColengthVal (req.scaleNat P) hIndP z hz := by
  have hle : teichTargetSub (req.scaleNat P) x ≤ LinearMap.range (localVolMap (req.scaleNat P) z) :=
    teich_smul_target_le_range (req.scaleNat P) hIndP z hz hx hdepth hdepth0
  have hsup : LinearMap.range (localVolMap (req.scaleNat P) z) ⊔ teichTargetSub (req.scaleNat P) x =
      LinearMap.range (localVolMap (req.scaleNat P) z) := sup_eq_left.mpr hle
  have hW : HasWittLen (p := p) (K := K)
      (M := LocalTarget (req.scaleNat P) ⧸ (LinearMap.range (localVolMap (req.scaleNat P) z) ⊔ teichTargetSub (req.scaleNat P) x))
      (localColengthVal (req.scaleNat P) hIndP z hz) := by
    exact (localColengthVal_hasWittLen (req.scaleNat P) hIndP z hz).congr
      (Submodule.quotEquivOfEq _ _ hsup.symm)
  exact truncColengthVal_eq_of_hasWittLen req P hx z hW

/-- Real-argument finite-depth truncated colength `ℓ_{u, x}^P(d)` for `x ≥ 0` and `d : Fin r → ℝ`
(`eq:B6finite`). -/
def truncColength {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (P : ℕ) (x : ℝ) (d : Fin r → ℝ) : ℝ :=
  sInf {w : ℝ | ∃ (xv : V0 p) (hx : xv ≠ 0) (z : Fin r → V0 p) (_hz : ∀ j, z j ≠ 0),
    x ≤ (valDomainV0 p).val xv ∧ (∀ j, d j ≤ (valDomainV0 p).val (z j)) ∧
      w = truncColengthVal req P hx z}

private lemma truncColength_set_nonempty {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (P : ℕ) (x : ℝ) (d : Fin r → ℝ) :
    {w : ℝ | ∃ (xv : V0 p) (hx : xv ≠ 0) (z : Fin r → V0 p) (_hz : ∀ j, z j ≠ 0),
      x ≤ (valDomainV0 p).val xv ∧ (∀ j, d j ≤ (valDomainV0 p).val (z j)) ∧
        w = truncColengthVal req P hx z}.Nonempty := by
  let M : ℝ := max (max 0 x) (∑ j : Fin r, |d j|)
  have hM : 0 ≤ M := (le_max_left 0 x).trans (le_max_left _ _)
  obtain ⟨zM, hzM_ne, hM_lt, _⟩ := exists_valGroupV0_between (p := p) hM (lt_add_one M)
  refine ⟨truncColengthVal req P hzM_ne (fun _ => zM), zM, hzM_ne, fun _ => zM, fun _ => hzM_ne,
    ((le_max_right 0 x).trans (le_max_left _ _)).trans hM_lt, fun j => ?_, rfl⟩
  have h1 : d j ≤ |d j| := le_abs_self (d j)
  have h2 : |d j| ≤ ∑ i : Fin r, |d i| := Finset.single_le_sum (fun i _ => abs_nonneg (d i)) (Finset.mem_univ j)
  exact (h1.trans (h2.trans (le_max_right _ _))).trans hM_lt

private lemma truncColength_set_bddBelow {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (P : ℕ) (x : ℝ) (d : Fin r → ℝ) :
    BddBelow {w : ℝ | ∃ (xv : V0 p) (hx : xv ≠ 0) (z : Fin r → V0 p) (_hz : ∀ j, z j ≠ 0),
      x ≤ (valDomainV0 p).val xv ∧ (∀ j, d j ≤ (valDomainV0 p).val (z j)) ∧
        w = truncColengthVal req P hx z} :=
  ⟨0, by rintro w ⟨xv, hx, z, _, _, _, rfl⟩; exact truncColengthVal_nonneg req P hx z⟩

lemma truncColength_val {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (P : ℕ) {x : V0 p} (hx : x ≠ 0)
    (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0) :
    truncColength req P ((valDomainV0 p).val x) (fun j => (valDomainV0 p).val (z j)) =
      truncColengthVal req P hx z := by
  apply le_antisymm
  · exact csInf_le (truncColength_set_bddBelow req P _ _) ⟨x, hx, z, hz, le_rfl, fun _ => le_rfl, rfl⟩
  · refine le_csInf (truncColength_set_nonempty req P _ _) ?_
    rintro w ⟨xv, hxv, z', _, hxle, hzle, rfl⟩
    exact truncColengthVal_mono req P hx hxv hxle hz hzle

lemma truncColength_mono {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (P : ℕ) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂)
    {d₁ d₂ : Fin r → ℝ} (hd : ∀ j, d₁ j ≤ d₂ j) :
    truncColength req P x₁ d₁ ≤ truncColength req P x₂ d₂ := by
  refine le_csInf (truncColength_set_nonempty req P x₂ d₂) ?_
  rintro w ⟨xv, hxv, z, hz, hxle, hzle, rfl⟩
  exact csInf_le (truncColength_set_bddBelow req P x₁ d₁)
    ⟨xv, hxv, z, hz, hx.trans hxle, fun j => (hd j).trans (hzle j), rfl⟩

lemma truncColength_le_totalOrder_mul {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (P : ℕ) {x : V0 p} (hx : x ≠ 0) (z : Fin r → V0 p) :
    truncColengthVal req P hx z ≤ (totalOrder req : ℝ) * (valDomainV0 p).val x := by
  let reqP := req.scaleNat P
  let N := LocalTarget reqP
  let I := LinearMap.range (localVolMap reqP z)
  let Tx := teichTargetSub reqP x
  let π : (N ⧸ Tx) →ₗ[SCoef p K] (N ⧸ (I ⊔ Tx)) := Submodule.factor le_sup_right
  have hsurj : Function.Surjective π := fun q => by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  have hker_fg : (LinearMap.ker π).FG := by
    let gen : Finset (N ⧸ Tx) :=
      Finset.univ.image fun j : Fin r =>
        Submodule.Quotient.mk (localVolMap reqP z (Pi.single j 1))
    refine ⟨gen, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro q hq
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change Submodule.Quotient.mk _ = (0 : N ⧸ (I ⊔ Tx))
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_sup_left ⟨Pi.single j 1, rfl⟩
    · intro q hq
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective Tx q
      rw [LinearMap.mem_ker] at hq
      change Submodule.Quotient.mk v = (0 : N ⧸ (I ⊔ Tx)) at hq
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at hq
      obtain ⟨_, ⟨c, rfl⟩, b, hb, rfl⟩ := hq
      have hmk : (Submodule.mkQ Tx) (localVolMap reqP z c + b) =
          (Submodule.mkQ Tx) (localVolMap reqP z c) := by
        rw [map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Tx).mpr hb, add_zero]
      change (Submodule.mkQ Tx) (localVolMap reqP z c + b) ∈ _
      rw [hmk]
      have hc : c = ∑ j : Fin r, c j • Pi.single j (1 : SCoef p K) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hc, map_sum, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
  exact HasWittLen.le_of_surj_fg_ker
    (HasWittLen.of_localTarget_quot_teich reqP hx)
    (truncColengthVal_hasWittLen req P hx z) π hsurj hker_fg

/-- Joint Lipschitz continuity of `truncColength` in `(x, d)` (`§6.4`). -/
theorem truncColength_lipschitz {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (P : ℕ)
    {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    {d₁ d₂ : Fin r → ℝ} (hd₁ : ∀ j, 0 ≤ d₁ j) (hd₂ : ∀ j, 0 ≤ d₂ j)
    {δ : ℝ} (hδ : 0 ≤ δ) (hx : |x₁ - x₂| ≤ δ) (hd : ∀ j, |d₁ j - d₂ j| ≤ δ) :
    |truncColength req P x₁ d₁ - truncColength req P x₂ d₂| ≤
      (totalOrder req : ℝ) * δ := by
  have hstep : ∀ {xa xb : ℝ} {da db : Fin r → ℝ},
      0 ≤ xb → (∀ j, 0 ≤ db j) → xa ≤ xb + δ → (∀ j, da j ≤ db j + δ) →
      truncColength req P xa da ≤ truncColength req P xb db + (totalOrder req : ℝ) * δ := by
    intro xa xb da db _ _ hxa hda
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let η : ℝ := ε / ((totalOrder req : ℝ) + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨zδ, hzδ_ne, hδ1, hδ2⟩ := exists_valGroupV0_between (p := p) hδ (lt_add_of_pos_right δ hη)
    have hle : truncColength req P xa da - (totalOrder req : ℝ) * (valDomainV0 p).val zδ ≤
        truncColength req P xb db := by
      refine le_csInf (truncColength_set_nonempty req P xb db) ?_
      rintro w ⟨xv, hxv, z, hz, hxle, hzle, rfl⟩
      have hmem : truncColengthVal req P hxv z + (totalOrder req : ℝ) * (valDomainV0 p).val zδ ∈
          {w : ℝ | ∃ (xv' : V0 p) (hxv' : xv' ≠ 0) (z' : Fin r → V0 p) (_hz' : ∀ j, z' j ≠ 0),
            xa ≤ (valDomainV0 p).val xv' ∧ (∀ j, da j ≤ (valDomainV0 p).val (z' j)) ∧
              w = truncColengthVal req P hxv' z'} := by
        refine ⟨zδ * xv, mul_ne_zero hzδ_ne hxv, fun j => zδ * z j, fun j => mul_ne_zero hzδ_ne (hz j),
          ?_, fun j => ?_, (truncColengthVal_mul_common req P hxv z hzδ_ne).symm⟩
        · rw [(valDomainV0 p).val_mul hzδ_ne hxv]; linarith
        · rw [(valDomainV0 p).val_mul hzδ_ne (hz j)]; linarith [hda j, hzle j]
      have hinf := csInf_le (truncColength_set_bddBelow req P xa da) hmem
      change truncColength req P xa da ≤ _ at hinf
      linarith
    have hmul : (totalOrder req : ℝ) * (valDomainV0 p).val zδ ≤ (totalOrder req : ℝ) * δ + ε := by
      have h1 : (totalOrder req : ℝ) * ((valDomainV0 p).val zδ - δ) ≤ (totalOrder req : ℝ) * η :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have h2 : (totalOrder req : ℝ) * η ≤ ε := by
        dsimp only [η]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) (totalOrder req)]
      linarith
    linarith
  rw [abs_le]
  have h1 := hstep (xa := x₁) (xb := x₂) (da := d₁) (db := d₂) hx₂ hd₂
    (by linarith [(abs_le.mp hx).2]) (fun j => by linarith [(abs_le.mp (hd j)).2])
  have h2 := hstep (xa := x₂) (xb := x₁) (da := d₂) (db := d₁) hx₁ hd₁
    (by linarith [(abs_le.mp hx).1]) (fun j => by linarith [(abs_le.mp (hd j)).1])
  constructor <;> linarith

/-- Real-argument stabilization (`eq:B6threshold`): when `(req.scaleNat P).Indep` and
`x > localColength (req.scaleNat P) 0 + max_j d j` (for `d j ≥ 0`),
`truncColength req P x d = localColength (req.scaleNat P) d`. -/
theorem truncColength_eq_localColength {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (P : ℕ) (hIndP : (req.scaleNat P).Indep)
    {x : ℝ} {d : Fin r → ℝ} (hd : ∀ j, 0 ≤ d j)
    (hdepth : ∀ j : Fin r, localColength (req.scaleNat P) hIndP (fun _ => 0) + d j < x)
    (hdepth0 : localColength (req.scaleNat P) hIndP (fun _ => 0) < x) :
    truncColength req P x d = localColength (req.scaleNat P) hIndP d := by
  have hL0 : localColength (req.scaleNat P) hIndP (fun _ => 0) =
      localColengthVal (req.scaleNat P) hIndP (fun _ => 1) (fun _ => one_ne_zero) := by
    have h0 : (fun _ : Fin r => (0 : ℝ)) = fun _ => (valDomainV0 p).val (1 : V0 p) := by
      ext _; exact (valDomainV0 p).val_one.symm
    rw [h0, localColength_val]
  -- Pick a positive margin `η > 0` below all gaps `x - (L0 + d j)`.
  have hmargin : ∃ η : ℝ, 0 < η ∧
      localColengthVal (req.scaleNat P) hIndP (fun _ => 1) (fun _ => one_ne_zero) + η ≤ x ∧
      ∀ j : Fin r, localColengthVal (req.scaleNat P) hIndP (fun _ => 1) (fun _ => one_ne_zero) + d j + η ≤ x := by
    by_cases hr : r = 0
    · subst hr
      exact ⟨(x - localColength (req.scaleNat P) hIndP (fun _ => 0)) / 2, by linarith,
        by rw [← hL0]; linarith, fun j => j.elim0⟩
    · have : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩
      obtain ⟨j0, _, hj0⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
      let gap := min (x - localColength (req.scaleNat P) hIndP (fun _ => 0))
        (x - (localColength (req.scaleNat P) hIndP (fun _ => 0) + d j0))
      have hgap : 0 < gap := lt_min (by linarith) (by linarith [hdepth j0])
      refine ⟨gap / 2, by linarith, by rw [← hL0]; linarith [min_le_left (x - localColength (req.scaleNat P) hIndP (fun _ => 0)) (x - (localColength (req.scaleNat P) hIndP (fun _ => 0) + d j0))], fun j => ?_⟩
      rw [← hL0]
      have hle_j : d j ≤ d j0 := hj0 j (Finset.mem_univ j)
      have hmin := min_le_right (x - localColength (req.scaleNat P) hIndP (fun _ => 0))
        (x - (localColength (req.scaleNat P) hIndP (fun _ => 0) + d j0))
      linarith
  obtain ⟨η, hη, hx0, hxj⟩ := hmargin
  rw [localColength_eq_nonneg (req.scaleNat P) hIndP hd]
  apply le_antisymm
  · -- `truncColength ≤ localColengthNonneg`
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ : ℝ := min (η / 2) (ε / ((totalOrder req : ℝ) + 1))
    have hδ : 0 < δ := lt_min (by linarith) (div_pos hε (by positivity))
    have happrox : ∀ j : Fin r, ∃ z : V0 p, z ≠ 0 ∧ d j ≤ (valDomainV0 p).val z ∧
        (valDomainV0 p).val z ≤ d j + δ := fun j => by
      obtain ⟨z, hz, h1, h2⟩ := exists_valGroupV0_between (p := p) (hd j) (lt_add_of_pos_right (d j) hδ)
      exact ⟨z, hz, h1, h2.le⟩
    choose z hz hdz hzub using happrox
    have hx_nn : 0 ≤ x := by
      have := localColengthVal_nonneg (req.scaleNat P) hIndP (fun _ => 1) (fun _ => one_ne_zero)
      linarith
    obtain ⟨xv, hxv, hxv1, _⟩ := exists_valGroupV0_between (p := p) hx_nn (lt_add_one x)
    have hst := truncColengthVal_eq_localColengthVal req P hIndP hxv z hz
      (fun j => by have := hxj j; have := hzub j; have := min_le_left (η / 2) (ε / ((totalOrder req : ℝ) + 1)); linarith)
      (by linarith)
    have hle1 : truncColength req P x d ≤ truncColengthVal req P hxv z :=
      csInf_le (truncColength_set_bddBelow req P x d) ⟨xv, hxv, z, hz, hxv1, hdz, rfl⟩
    rw [hst] at hle1
    have hle2 : localColengthVal (req.scaleNat P) hIndP z hz ≤
        localColengthNonneg (req.scaleNat P) hIndP d + ε := by
      rw [← localColength_val (req.scaleNat P) hIndP z hz, ← localColength_eq_nonneg (req.scaleNat P) hIndP hd]
      have hlip := localColength_lipschitz (req.scaleNat P) hIndP
        (fun j => (valDomainV0 p).val (z j)) d (δ := δ) (fun j => by
          rw [abs_le]; constructor <;> linarith [hdz j, hzub j])
      have htot : totalOrder (req.scaleNat P) = totalOrder req := rfl
      rw [htot] at hlip
      have hmul : (totalOrder req : ℝ) * δ ≤ ε := by
        have h1 : δ ≤ ε / ((totalOrder req : ℝ) + 1) := min_le_right _ _
        have h2 : (totalOrder req : ℝ) * (ε / ((totalOrder req : ℝ) + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) (totalOrder req)]
        exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans h2
      linarith [(abs_le.mp hlip).2]
    linarith
  · -- `localColengthNonneg ≤ truncColength`: for any `(xv, z)` with `x ≤ val xv`, `d ≤ val z`,
    -- we have `truncColengthVal req P hxv z ≤ localColengthVal`? Wait: we want `localColengthNonneg ≤ truncColengthVal`!
    -- For ANY `(xv, z)` with `x ≤ val xv` and `d j ≤ val (z j)`: replace `z j` by `z' j` with `d j ≤ val(z' j) ≤ min(val(z j), d j + η/2)`!
    refine le_csInf (truncColength_set_nonempty req P x d) ?_
    rintro w ⟨xv, hxv, z, hz, hxv_ge, hdz_ge, rfl⟩
    -- For each `j`, pick `z' j` with `d j ≤ val (z' j) ≤ min (val (z j)) (d j + η / 2)`!
    -- Wait: if `val (z j) = d j`, just pick `z' j = z j`!
    have hex_z' : ∀ j : Fin r, ∃ z' : V0 p, z' ≠ 0 ∧
        d j ≤ (valDomainV0 p).val z' ∧ (valDomainV0 p).val z' ≤ (valDomainV0 p).val (z j) ∧
        (valDomainV0 p).val z' ≤ d j + η / 2 := fun j => by
      by_cases hlt : d j < (valDomainV0 p).val (z j)
      · obtain ⟨z', hz', h1, h2⟩ := exists_valGroupV0_between (p := p) (hd j)
          (lt_min hlt (by linarith : d j < d j + η / 2))
        exact ⟨z', hz', h1, (lt_of_lt_of_le h2 (min_le_left _ _)).le, (lt_of_lt_of_le h2 (min_le_right _ _)).le⟩
      · have heq : (valDomainV0 p).val (z j) = d j := le_antisymm (le_of_not_gt hlt) (hdz_ge j)
        exact ⟨z j, hz j, heq.ge, le_rfl, by linarith⟩
    choose z' hz' hdz' hz'le hz'ub using hex_z'
    have hmono := truncColengthVal_mono req P hxv hxv le_rfl hz' hz'le
    have hst := truncColengthVal_eq_localColengthVal req P hIndP hxv z' hz'
      (fun j => by have := hxj j; have := hz'ub j; linarith)
      (by linarith)
    rw [hst] at hmono
    exact (csInf_le (localColengthNonneg_set_bddBelow (req.scaleNat P) hIndP d)
      ⟨z', hz', hdz', rfl⟩).trans hmono

/-! ### Section 5: The three rules of `lem:B3` (Scalar pair count, Row changes, Block separation) -/

set_option maxHeartbeats 800000 in
/-- **`lem:B3 (a)` (Scalar pair count)**: for `r = 1`, `row = 1`, zero shifts `z = 1`,
`localColengthVal req hInd (fun _ => 1) _ = pairContactSum req.slot (fun a => (req.order a : ℝ))`. -/
theorem localColengthVal_scalar_eq_pairContactSum {α : Type*} [Fintype α] [LinearOrder α]
    (req : LocalReq p K α 1) (hInd : req.Indep)
    (hrow : ∀ a, req.row a 0 = 1) :
    localColengthVal req hInd (fun _ => 1) (fun _ => one_ne_zero) =
      pairContactSum (p := p) (K := K) req.slot (fun a => (req.order a : ℝ)) := by
  -- Helper: distinct active indices have distinct slots because `r = 1` and `req.Indep`.
  have hslot_inj : ∀ a b : α, a ≠ b → 0 < req.order a → 0 < req.order b → req.slot a ≠ req.slot b := by
    intro a b hab ha hb hslot
    obtain ⟨w, hw_ne, hw_kill⟩ := hInd a ha
    have h0 := hw_kill b hab.symm hslot.symm hb
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hrow b, one_mul] at h0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hrow a, one_mul] at hw_ne
    exact hw_ne (by rw [h0, map_zero])
  -- Prove by induction on `n = card S` (`S : Finset α` downward closed) that on `ord_S(a) = if a ∈ S then req.order a else 0`,
  -- the kernel is generated by `P_S = ∏ b ∈ S, etaSlot (req.slot b) ^ req.order b` and the cokernel has
  -- `HasWittLen = ∑ a ∈ S, ∑ b ∈ S.filter (· < a), (req.order a : ℝ) * (req.order b : ℝ) * slotContact (req.slot b) (req.slot a)`.
  let z1 : Fin 1 → V0 p := fun _ => 1
  have hrow1 : ∀ (a : α) (v : Fin 1 → SCoef p K), shiftedRowMap (req.row a) z1 v = v 0 := fun a v => by
    change ∑ j : Fin 1, req.row a j * ((fontaineModel p).incl K (WittVector.teichmuller p 1) * v j) = v 0
    have hone : (fontaineModel p).incl K (WittVector.teichmuller p (1 : V0 p)) = 1 := by
      rw [map_one (WittVector.teichmuller p)]; exact ((fontaineModel p).incl K).map_one
    rw [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hrow a, hone, one_mul, one_mul]
  have hind : ∀ (S : Finset α),
      (∀ a ∈ S, ∀ b : α, b < a → b ∈ S) →
      let ordS : α → ℕ := fun a => if a ∈ S then req.order a else 0
      let PS : SCoef p K := ∏ b ∈ S, etaSlot (p := p) (K := K) (req.slot b) ^ req.order b
      (LinearMap.ker (localVolMap (req.withOrder ordS) z1) =
        Submodule.span (SCoef p K) (Set.range fun _ : Fin 1 => (fun _ : Fin 1 => PS))) ∧
      HasWittLen (p := p) (K := K)
        (M := LocalTarget (req.withOrder ordS) ⧸ LinearMap.range (localVolMap (req.withOrder ordS) z1))
        (∑ a ∈ S, ∑ b ∈ S.filter (fun b => b < a),
          (req.order a : ℝ) * (req.order b : ℝ) * slotContact (p := p) (K := K) (req.slot b) (req.slot a)) := by
    intro S
    induction S using Finset.induction_on_max with
    | empty =>
      intro _
      dsimp only
      have hsub : Subsingleton (LocalTarget (req.withOrder fun a => if a ∈ (∅ : Finset α) then req.order a else 0)) :=
        ⟨fun x y => funext fun a => by
          obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (x a)
          obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (y a)
          rw [← hu, ← hv, Ideal.Quotient.eq]
          change u - v ∈ Ideal.span {etaSlot (req.slot a) ^ (if a ∈ (∅ : Finset α) then req.order a else 0)}
          simp only [Finset.notMem_empty, ↓reduceIte, pow_zero]
          exact Ideal.mem_span_singleton.mpr (one_dvd _)⟩
      have hsubQ : Subsingleton (LocalTarget (req.withOrder fun a => if a ∈ (∅ : Finset α) then req.order a else 0) ⧸
          LinearMap.range (localVolMap (req.withOrder fun a => if a ∈ (∅ : Finset α) then req.order a else 0) z1)) :=
        ⟨fun x y => by
          obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ x
          obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
          exact congrArg Submodule.Quotient.mk (Subsingleton.elim u v)⟩
      refine ⟨?_, by simp only [Finset.sum_empty]; exact HasWittLen.subsingleton⟩
      ext v
      constructor
      · intro _
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨v, funext fun j => ?_⟩
        fin_cases j; simp
      · intro _; rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
    | insert a₀ S ha₀_max ih =>
      intro hdown
      have ha₀_not : a₀ ∉ S := fun h => lt_irrefl a₀ (ha₀_max a₀ h)
      have hS_down : ∀ a ∈ S, ∀ b : α, b < a → b ∈ S := fun a ha b hba => by
        have hb : b ∈ insert a₀ S := hdown a (Finset.mem_insert_of_mem ha) b hba
        rcases Finset.mem_insert.mp hb with rfl | hbS
        · exact absurd (lt_trans hba (ha₀_max a ha)) (lt_irrefl b)
        · exact hbS
      obtain ⟨hkerS, hWS⟩ := ih hS_down
      -- Inner induction on `k ≤ req.order a₀` for `ord_k = Function.update ordS a₀ k`.
      let ordS : α → ℕ := fun a => if a ∈ S then req.order a else 0
      let PS : SCoef p K := ∏ b ∈ S, etaSlot (p := p) (K := K) (req.slot b) ^ req.order b
      let τ₀ := req.slot a₀
      let ξ₀ := etaSlot (p := p) (K := K) τ₀
      have hinner : ∀ k : ℕ, k ≤ req.order a₀ →
          let ordk := Function.update ordS a₀ k
          (LinearMap.ker (localVolMap (req.withOrder ordk) z1) =
            Submodule.span (SCoef p K) (Set.range fun _ : Fin 1 => (fun _ : Fin 1 => ξ₀ ^ k * PS))) ∧
          HasWittLen (p := p) (K := K)
            (M := LocalTarget (req.withOrder ordk) ⧸ LinearMap.range (localVolMap (req.withOrder ordk) z1))
            ((∑ a ∈ S, ∑ b ∈ S.filter (fun b => b < a),
                (req.order a : ℝ) * (req.order b : ℝ) * slotContact (p := p) (K := K) (req.slot b) (req.slot a)) +
              (k : ℝ) * ∑ b ∈ S, (req.order b : ℝ) * slotContact (p := p) (K := K) (req.slot b) τ₀) := by
        intro k
        induction k with
        | zero =>
          intro _
          have hord0 : Function.update ordS a₀ 0 = ordS := by
            ext a; by_cases h : a = a₀
            · subst h; simp [ordS, ha₀_not]
            · simp [h]
          dsimp only
          rw [hord0, pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
          exact ⟨hkerS, hWS⟩
        | succ k ihk =>
          intro hk_le
          obtain ⟨hker_k, hW_k⟩ := ihk (Nat.le_of_succ_le hk_le)
          have ha₀_pos : 0 < req.order a₀ := Nat.lt_of_lt_of_le (Nat.succ_pos k) hk_le
          let ordk := Function.update ordS a₀ k
          let ordk' := Function.update ordS a₀ (k + 1)
          -- Compute `evOC τ₀ PS` and its valuation!
          have hPS_ne : evOC (p := p) (K := K) τ₀.1 τ₀.2 PS ≠ 0 := by
            dsimp only [PS]
            rw [map_prod]
            refine Finset.prod_ne_zero_iff.mpr fun b hb => ?_
            rw [map_pow]
            by_cases hord_b : req.order b = 0
            · rw [hord_b, pow_zero]; exact one_ne_zero
            · have hslot_ne : req.slot b ≠ τ₀ :=
                hslot_inj b a₀ (ne_of_lt (ha₀_max b hb)) (Nat.pos_of_ne_zero hord_b) ha₀_pos
              exact pow_ne_zero _ (evOC_etaSlot_ne_zero hslot_ne)
          have hPS_val : ((p.val : ℝ) ^ τ₀.1)⁻¹ * (valDomainOC p).val (evOC (p := p) (K := K) τ₀.1 τ₀.2 PS) =
              ∑ b ∈ S, (req.order b : ℝ) * slotContact (p := p) (K := K) (req.slot b) τ₀ := by
            dsimp only [PS]
            rw [map_prod, (valDomainOC p).val_prod S _ (fun b hb => by
              rw [map_pow]
              by_cases hord_b : req.order b = 0
              · rw [hord_b, pow_zero]; exact one_ne_zero
              · exact pow_ne_zero _ (evOC_etaSlot_ne_zero (hslot_inj b a₀ (ne_of_lt (ha₀_max b hb))
                  (Nat.pos_of_ne_zero hord_b) ha₀_pos)))]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b hb => ?_
            by_cases hord_b : req.order b = 0
            · rw [hord_b, pow_zero, map_one, (valDomainOC p).val_one, mul_zero, Nat.cast_zero, zero_mul]
            · have hslot_ne : req.slot b ≠ τ₀ :=
                hslot_inj b a₀ (ne_of_lt (ha₀_max b hb)) (Nat.pos_of_ne_zero hord_b) ha₀_pos
              have hev_ne := evOC_etaSlot_ne_zero hslot_ne
              have hval_pow : ∀ m : ℕ, (valDomainOC p).val ((evOC (p := p) (K := K) τ₀.1 τ₀.2 (etaSlot (req.slot b))) ^ m) =
                  (m : ℝ) * (valDomainOC p).val (evOC (p := p) (K := K) τ₀.1 τ₀.2 (etaSlot (req.slot b))) := by
                intro m; induction m with
                | zero => simp [(valDomainOC p).val_one]
                | succ m ihm =>
                  rw [pow_succ, (valDomainOC p).val_mul (pow_ne_zero m hev_ne) hev_ne, ihm,
                    Nat.cast_succ, add_mul, one_mul]
              rw [map_pow, hval_pow, slotContact, ite_eq_right_iff.mpr (fun h => absurd h hslot_ne)]
              ring
          -- Exact kernel at `k + 1`: `ξ₀^(k+1) * PS`!
          have hker_k' : LinearMap.ker (localVolMap (req.withOrder ordk') z1) =
              Submodule.span (SCoef p K) (Set.range fun _ : Fin 1 => (fun _ : Fin 1 => ξ₀ ^ (k + 1) * PS)) := by
            ext v
            constructor
            · intro hv
              have hvk : v ∈ LinearMap.ker (localVolMap (req.withOrder ordk) z1) := by
                rw [LinearMap.mem_ker] at hv ⊢
                ext a
                have ha := congrFun hv a
                change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot a) ^ ordk' a}) (shiftedRowMap (req.row a) z1 v) = 0 at ha
                change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot a) ^ ordk a}) (shiftedRowMap (req.row a) z1 v) = 0
                rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at ha ⊢
                by_cases h : a = a₀
                · subst h; simp only [ordk', ordk, Function.update_self, pow_succ] at ha ⊢
                  exact (dvd_mul_right _ _).trans ha
                · simpa only [ordk', ordk, Function.update_of_ne h] using ha
              rw [hker_k, Submodule.mem_span_range_iff_exists_fun] at hvk
              obtain ⟨c, hc⟩ := hvk
              have hv0 : v 0 = c 0 * (ξ₀ ^ k * PS) := by
                have := congrFun hc 0
                simpa [Finset.univ_unique] using this.symm
              have ha₀ := congrFun (LinearMap.mem_ker.mp hv) a₀
              change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ ordk' a₀}) (shiftedRowMap (req.row a₀) z1 v) = 0 at ha₀
              rw [hrow1 a₀ v, hv0, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at ha₀
              simp only [ordk', Function.update_self, pow_succ] at ha₀
              obtain ⟨u, hu⟩ := ha₀
              have hdiv : ξ₀ ∣ c 0 * PS := ⟨u, (mul_cancel_left_mem_nonZeroDivisors
                (etaSlot_pow_mem_nonZeroDivisors τ₀ k)).mp (by linear_combination hu)⟩
              have hev0 : evOC (p := p) (K := K) τ₀.1 τ₀.2 (c 0 * PS) = 0 :=
                (evOC_eq_zero_iff_etaSlot_dvd τ₀ _).mpr hdiv
              rw [map_mul] at hev0
              have hc0 : evOC (p := p) (K := K) τ₀.1 τ₀.2 (c 0) = 0 :=
                (mul_eq_zero.mp hev0).resolve_right hPS_ne
              obtain ⟨w, hw⟩ := (evOC_eq_zero_iff_etaSlot_dvd τ₀ (c 0)).mp hc0
              rw [Submodule.mem_span_range_iff_exists_fun]
              refine ⟨fun _ => w, funext fun j => ?_⟩
              fin_cases j
              simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul]
              change w * (ξ₀ ^ (k + 1) * PS) = v 0
              rw [hv0, hw, pow_succ]; ring
            · intro hv
              rw [Submodule.mem_span_range_iff_exists_fun] at hv
              obtain ⟨c, rfl⟩ := hv
              rw [LinearMap.mem_ker]
              ext a
              change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot a) ^ ordk' a}) (shiftedRowMap (req.row a) z1 _) = 0
              rw [hrow1 a, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
              simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul]
              by_cases h : a = a₀
              · subst h
                simp only [ordk', Function.update_self]
                exact ⟨c 0 * PS, by ring⟩
              · simp only [ordk', Function.update_of_ne h]
                by_cases haS : a ∈ S
                · simp only [ordS, haS, ↓reduceIte]
                  have hdvdP : etaSlot (req.slot a) ^ req.order a ∣ PS :=
                    Finset.dvd_prod_of_mem _ haS
                  obtain ⟨q, hq⟩ := hdvdP
                  exact ⟨c 0 * ξ₀ ^ (k + 1) * q, by rw [hq]; ring⟩
                · simp only [ordS, haS, ↓reduceIte, pow_zero]; exact one_dvd _
          -- Now use `add_layer_step`! Its `g` divides `evOC τ₀ PS` AND `evOC τ₀ PS` divides `g`, so `val g = val (evOC τ₀ PS)`!
          have hordk_le : ∀ a, ordk a ≤ req.order a := fun a => by
            by_cases h : a = a₀
            · subst h; simp only [ordk, Function.update_self]; omega
            · simp only [ordk, Function.update_of_ne h, ordS]; split_ifs <;> omega
          have hordk_lt : ordk a₀ < req.order a₀ := by simp only [ordk, Function.update_self]; omega
          have hord_upd : Function.update ordk a₀ (ordk a₀ + 1) = ordk' := by
            ext a; by_cases h : a = a₀
            · subst h; simp [ordk, ordk']
            · simp [ordk, ordk', h]
          -- Wait: instead of extracting `g` from `add_layer_step`, build the direct SES
          -- `0 → AtSlotMod τ₀ (OC p ⧸ (evOC τ₀ PS)) → coker' → coker → 0`?
          -- Even simpler: run `add_layer_step` on `B := fun _ _ => ξ₀ ^ k * PS`?
          -- Look! `B' j` generates `ker f_{ordk'} = span {ξ₀^{k+1} * PS}`, and in our explicit SES
          -- `g` IS `evOC τ₀ PS` directly! Let's check: the image of `c ↦ evOC τ₀ ((v 0) / ξ₀^k)` on `ker f_{ordk} = span {ξ₀^k * PS}`
          -- is LITERALLY the principal ideal `(evOC τ₀ PS)`!
          -- So we just check `evOC τ₀ PS` via `HasWittLen.of_exact` directly in 30 lines, OR
          -- note `add_layer_step` gives `W_k + p^{-τ₀.1} * val g` where `g` is a generator of the image ideal `(evOC τ₀ PS)`!
          -- Wait: let's prove directly that for `r = 1` with `B = ![![ξ₀^k * PS]]`, `ker` is free of rank 1,
          -- and check the exact sequence for `g := evOC τ₀ PS` directly!
          let N_old := LocalTarget (req.withOrder ordk)
          let N_new := LocalTarget (req.withOrder ordk')
          let f_old := localVolMap (req.withOrder ordk) z1
          let f_new := localVolMap (req.withOrder ordk') z1
          let g : OC p := evOC (p := p) (K := K) τ₀.1 τ₀.2 PS
          let projCoord : ∀ a : α,
              (SCoef p K ⧸ Ideal.span {etaSlot (req.slot a) ^ ordk' a}) →ₗ[SCoef p K]
              (SCoef p K ⧸ Ideal.span {etaSlot (req.slot a) ^ ordk a}) := fun a =>
            Submodule.factor (by
              rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
              by_cases ha : a = a₀
              · subst ha; simp only [ordk', ordk, Function.update_self, pow_succ]; exact dvd_mul_right _ _
              · simp only [ordk', ordk, Function.update_of_ne ha]; exact dvd_rfl)
          let projN : N_new →ₗ[SCoef p K] N_old :=
            LinearMap.pi fun a => (projCoord a).comp (LinearMap.proj a)
          have hproj_comp : projN.comp f_new = f_old := by ext c a; rfl
          have hproj_surj : Function.Surjective projN := fun y => by
            choose s hs using fun a => Ideal.Quotient.mk_surjective (y a)
            exact ⟨fun a => Ideal.Quotient.mk _ (s a), funext hs⟩
          let π : (N_new ⧸ LinearMap.range f_new) →ₗ[SCoef p K] (N_old ⧸ LinearMap.range f_old) :=
            Submodule.mapQ (LinearMap.range f_new) (LinearMap.range f_old) projN
              (by rintro _ ⟨c, rfl⟩; rw [Submodule.mem_comap]; exact ⟨c, congrArg (fun h => h c) hproj_comp.symm⟩)
          have hπ_surj : Function.Surjective π := fun y => by
            obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
            obtain ⟨x', rfl⟩ := hproj_surj x
            exact ⟨Submodule.Quotient.mk x', rfl⟩
          let layerLift (y : OC p) : N_new := fun a =>
            if h : a = a₀ then
              h ▸ Ideal.Quotient.mk _ (ξ₀ ^ k * (evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 y).choose)
            else 0
          have hlayerLift_indep : ∀ y : OC p, ∀ s : SCoef p K, evOC (p := p) (K := K) τ₀.1 τ₀.2 s = y →
              layerLift y = (fun a => if h : a = a₀ then h ▸ Ideal.Quotient.mk _ (ξ₀ ^ k * s) else 0) := by
            intro y s hs; ext a; dsimp only [layerLift]; split_ifs with h
            · subst h; change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
              rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
              have hdiff : evOC (p := p) (K := K) τ₀.1 τ₀.2 ((evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 y).choose - s) = 0 := by
                rw [map_sub, (evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 y).choose_spec, hs, sub_self]
              obtain ⟨u, hu⟩ := (evOC_eq_zero_iff_etaSlot_dvd τ₀ _).mp hdiff
              change etaSlot (req.slot a) ^ (ordk' a) ∣ _
              simp only [ordk', Function.update_self, pow_succ]
              exact ⟨u, by rw [← mul_sub, hu]; ring⟩
            · rfl
          let ιOC : (OC p ⧸ Ideal.span {g}) →+ (N_new ⧸ LinearMap.range f_new) :=
            QuotientAddGroup.lift (Ideal.span {g}).toAddSubgroup
              { toFun := fun y => Submodule.Quotient.mk (layerLift y)
                map_zero' := by
                  rw [hlayerLift_indep 0 0 (map_zero _)]
                  have h0 : (fun a : α => if h : a = a₀ then h ▸ Ideal.Quotient.mk _ (ξ₀ ^ k * (0 : SCoef p K)) else 0 : N_new) = 0 := by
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
                obtain ⟨c, rfl⟩ := hy
                obtain ⟨s, hs⟩ := evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 c
                change Submodule.Quotient.mk (layerLift (g * c)) = 0
                rw [Submodule.Quotient.mk_eq_zero, hlayerLift_indep (g * c) (PS * s) (by rw [map_mul, hs])]
                refine ⟨fun _ => s * (ξ₀ ^ k * PS), ?_⟩
                ext a; split_ifs with ha
                · subst ha
                  change Ideal.Quotient.mk _ (shiftedRowMap (req.row a) z1 _) = Ideal.Quotient.mk _ (ξ₀ ^ k * (PS * s))
                  rw [hrow1 a]; congr 1; ring
                · change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot a) ^ ordk' a}) (shiftedRowMap (req.row a) z1 _) = 0
                  rw [hrow1 a, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
                  simp only [ordk', Function.update_of_ne ha]
                  by_cases haS : a ∈ S
                  · simp only [ordS, haS, ↓reduceIte]
                    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun b => etaSlot (p := p) (K := K) (req.slot b) ^ req.order b) haS
                    exact ⟨s * ξ₀ ^ k * q, by dsimp only [PS]; rw [hq]; ring⟩
                  · simp only [ordS, haS, ↓reduceIte, pow_zero]; exact one_dvd _)
          let ι : AtSlotMod (p := p) (K := K) τ₀ (OC p ⧸ Ideal.span {g}) →ₗ[SCoef p K]
              (N_new ⧸ LinearMap.range f_new) :=
            { toFun := fun x => ιOC x.val
              map_add' := fun x₁ x₂ => ιOC.map_add x₁.val x₂.val
              map_smul' := fun r x => by
                obtain ⟨q⟩ := x; obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
                obtain ⟨s, hs⟩ := evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 y
                change Submodule.Quotient.mk (layerLift (evOC (p := p) (K := K) τ₀.1 τ₀.2 r * y)) =
                  r • Submodule.Quotient.mk (layerLift y)
                rw [hlayerLift_indep _ (r * s) (by rw [map_mul, hs]), hlayerLift_indep y s hs,
                  ← Submodule.Quotient.mk_smul]
                congr 1; ext a; rw [Pi.smul_apply]; split_ifs with h
                · subst h
                  change Ideal.Quotient.mk _ (ξ₀ ^ k * (r * s)) = Ideal.Quotient.mk _ (r * (ξ₀ ^ k * s))
                  congr 1; ring
                · simp }
          have hι_inj : Function.Injective ι := by
            intro x₁ x₂ h
            suffices h0 : ∀ x, ι x = 0 → x = 0 by exact sub_eq_zero.mp (h0 (x₁ - x₂) (by rw [map_sub, h, sub_self]))
            intro ⟨q⟩ hq
            obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
            obtain ⟨s, hs⟩ := evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 y
            change Submodule.Quotient.mk (layerLift y) = 0 at hq
            rw [Submodule.Quotient.mk_eq_zero] at hq
            obtain ⟨v, hv⟩ := hq
            rw [hlayerLift_indep y s hs] at hv
            have hv_old : v ∈ LinearMap.ker f_old := by
              rw [LinearMap.mem_ker, ← hproj_comp, LinearMap.comp_apply, hv]
              ext a
              change projCoord a (if h : a = a₀ then h ▸ Ideal.Quotient.mk _ (ξ₀ ^ k * s) else 0) = 0
              split_ifs with ha
              · subst ha
                change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ ordk a}) (ξ₀ ^ k * s) = 0
                rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
                simp only [ordk, Function.update_self]; exact dvd_mul_right _ _
              · exact map_zero _
            rw [hker_k, Submodule.mem_span_range_iff_exists_fun] at hv_old
            obtain ⟨c, rfl⟩ := hv_old
            have ha₀_eq := congrFun hv a₀
            simp only [↓reduceDIte] at ha₀_eq
            change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ ordk' a₀}) (shiftedRowMap (req.row a₀) z1 _) =
              Ideal.Quotient.mk (Ideal.span {ξ₀ ^ ordk' a₀}) (ξ₀ ^ k * s) at ha₀_eq
            rw [hrow1 a₀, Ideal.Quotient.eq, Ideal.mem_span_singleton] at ha₀_eq
            simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul,
              ordk', Function.update_self, pow_succ] at ha₀_eq
            obtain ⟨u, hu⟩ := ha₀_eq
            have hdiv : ξ₀ ∣ c 0 * PS - s := ⟨u, (mul_cancel_left_mem_nonZeroDivisors
              (etaSlot_pow_mem_nonZeroDivisors τ₀ k)).mp (by linear_combination hu)⟩
            have hev := (evOC_eq_zero_iff_etaSlot_dvd τ₀ _).mpr hdiv
            rw [map_sub, map_mul, hs] at hev
            have hy_eq : y = g * evOC (p := p) (K := K) τ₀.1 τ₀.2 (c 0) := by
              have := sub_eq_zero.mp hev; rw [mul_comm] at this; exact this.symm
            exact congrArg AtSlotMod.mk (Ideal.Quotient.eq_zero_iff_mem.mpr
              (Ideal.mem_span_singleton.mpr ⟨_, hy_eq⟩))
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
              have h0 : projN (fun a => if h : a = a₀ then h ▸ Ideal.Quotient.mk _ (ξ₀ ^ k * s) else 0) = 0 := by
                ext a
                change projCoord a (if h : a = a₀ then h ▸ Ideal.Quotient.mk _ (ξ₀ ^ k * s) else 0) = 0
                split_ifs with ha
                · subst ha
                  change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ ordk a}) (ξ₀ ^ k * s) = 0
                  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
                  simp only [ordk, Function.update_self]; exact dvd_mul_right _ _
                · exact map_zero _
              rw [h0]; rfl
            · intro hker
              change Submodule.Quotient.mk (projN x) = 0 at hker
              rw [Submodule.Quotient.mk_eq_zero] at hker
              obtain ⟨v, hv⟩ := hker
              let x' : N_new := x - f_new v
              have hx'_proj : projN x' = 0 := by
                rw [map_sub, show projN (f_new v) = f_old v from rfl, hv, sub_self]
              obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (x' a₀)
              have ht_dvd : ξ₀ ^ k ∣ t := by
                have h0 := congrFun hx'_proj a₀
                change projCoord a₀ (x' a₀) = 0 at h0
                rw [← ht] at h0
                change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ ordk a₀}) t = 0 at h0
                rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
                simpa only [ordk, Function.update_self] using h0
              obtain ⟨s, hs⟩ := ht_dvd
              refine ⟨⟨Ideal.Quotient.mk _ (evOC (p := p) (K := K) τ₀.1 τ₀.2 s)⟩, ?_⟩
              change Submodule.Quotient.mk (layerLift (evOC (p := p) (K := K) τ₀.1 τ₀.2 s)) = Submodule.Quotient.mk x
              rw [hlayerLift_indep _ s rfl, Submodule.Quotient.eq]
              refine ⟨-v, ?_⟩
              rw [map_neg]
              have hx'_eq : (fun a => if h : a = a₀ then h ▸ Ideal.Quotient.mk _ (ξ₀ ^ k * s) else 0) = x' := by
                ext a; split_ifs with ha
                · subst ha; rw [← hs, ht]
                · have h0 := congrFun hx'_proj a
                  change projCoord a (x' a) = 0 at h0
                  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (x' a)
                  rw [← hu] at h0 ⊢
                  change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot a) ^ ordk a}) u = 0 at h0
                  change (0 : _) = Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot a) ^ ordk' a}) u
                  symm
                  have hord_eq : ordk' a = ordk a := by simp [ordk', ordk, ha]
                  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0 ⊢
                  rwa [hord_eq]
              rw [hx'_eq]; dsimp only [x']; abel
          have hW_new := HasWittLen.of_exact ι π hι_inj hπ_surj hex
            (HasWittLen.of_oc_cyclic (p := p) (K := K) τ₀ hPS_ne) hW_k
          rw [hPS_val] at hW_new
          refine ⟨hker_k', ?_⟩
          have hsum_eq :
              (∑ b ∈ S, (req.order b : ℝ) * slotContact (p := p) (K := K) (req.slot b) τ₀) +
              ((∑ a ∈ S, ∑ b ∈ S.filter (fun b => b < a),
                  (req.order a : ℝ) * (req.order b : ℝ) * slotContact (p := p) (K := K) (req.slot b) (req.slot a)) +
                (k : ℝ) * ∑ b ∈ S, (req.order b : ℝ) * slotContact (p := p) (K := K) (req.slot b) τ₀) =
              (∑ a ∈ S, ∑ b ∈ S.filter (fun b => b < a),
                  (req.order a : ℝ) * (req.order b : ℝ) * slotContact (p := p) (K := K) (req.slot b) (req.slot a)) +
                ((k + 1 : ℕ) : ℝ) * ∑ b ∈ S, (req.order b : ℝ) * slotContact (p := p) (K := K) (req.slot b) τ₀ := by
            push_cast; ring
          rwa [hsum_eq] at hW_new
      obtain ⟨hker_end, hW_end⟩ := hinner (req.order a₀) le_rfl
      have hord_ins : Function.update ordS a₀ (req.order a₀) =
          fun a => if a ∈ insert a₀ S then req.order a else 0 := by
        ext a; by_cases h : a = a₀
        · subst h; simp
        · simp [ordS, h]
      have hP_ins : ξ₀ ^ req.order a₀ * PS =
          ∏ b ∈ insert a₀ S, etaSlot (p := p) (K := K) (req.slot b) ^ req.order b := by
        rw [Finset.prod_insert ha₀_not]
      have hsum_ins :
          (∑ a ∈ S, ∑ b ∈ S.filter (fun b => b < a),
              (req.order a : ℝ) * (req.order b : ℝ) * slotContact (p := p) (K := K) (req.slot b) (req.slot a)) +
            (req.order a₀ : ℝ) * ∑ b ∈ S, (req.order b : ℝ) * slotContact (p := p) (K := K) (req.slot b) τ₀ =
          ∑ a ∈ insert a₀ S, ∑ b ∈ (insert a₀ S).filter (fun b => b < a),
              (req.order a : ℝ) * (req.order b : ℝ) * slotContact (p := p) (K := K) (req.slot b) (req.slot a) := by
        rw [Finset.sum_insert ha₀_not]
        have hfilt_a₀ : (insert a₀ S).filter (fun b => b < a₀) = S := by
          ext b; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hbS, hlt⟩
            · exact absurd hlt (lt_irrefl _)
            · exact hbS
          · intro hbS; exact ⟨Or.inr hbS, ha₀_max b hbS⟩
        have hfilt_S : ∀ a ∈ S, (insert a₀ S).filter (fun b => b < a) = S.filter (fun b => b < a) := by
          intro a ha; ext b; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hbS, hlt⟩
            · exact absurd (lt_trans hlt (ha₀_max a ha)) (lt_irrefl _)
            · exact ⟨hbS, hlt⟩
          · rintro ⟨hbS, hlt⟩; exact ⟨Or.inr hbS, hlt⟩
        rw [hfilt_a₀, Finset.mul_sum, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun b _ => by ring
        · refine Finset.sum_congr rfl fun a ha => by rw [hfilt_S a ha]
      dsimp only
      rw [← hord_ins, ← hP_ins, ← hsum_ins]
      exact ⟨hker_end, hW_end⟩
  obtain ⟨_, hW_univ⟩ := hind Finset.univ (fun _ _ b _ => Finset.mem_univ b)
  have hord_univ : (fun a : α => if a ∈ (Finset.univ : Finset α) then req.order a else 0) = req.order := by
    ext a; simp
  have heq : req.withOrder (fun a : α => if a ∈ (Finset.univ : Finset α) then req.order a else 0) = req := by
    rw [hord_univ]; cases req; rfl
  rw [heq] at hW_univ
  exact localColengthVal_eq_of_hasWittLen req hInd z1 (fun _ => one_ne_zero) hW_univ

/-- Symmetry of the discounted contact between two aligned slots (`eq:B1contact`), deduced in 10
lines from `localColengthVal_scalar_eq_pairContactSum` on a 2-slot scalar request! -/
theorem slotContact_symm (τ₁ τ₂ : AlignedSlot p K) :
    slotContact (p := p) (K := K) τ₁ τ₂ = slotContact (p := p) (K := K) τ₂ τ₁ := by
  by_cases h : τ₁ = τ₂
  · subst h; rfl
  let req₁ : LocalReq p K (Fin 2) 1 :=
    { slot := ![τ₁, τ₂], row := fun _ _ => 1, order := ![1, 1] }
  let req₂ : LocalReq p K (Fin 2) 1 :=
    { slot := ![τ₂, τ₁], row := fun _ _ => 1, order := ![1, 1] }
  have hInd₁ : req₁.Indep := fun a _ => by
    refine ⟨fun _ => 1, ?_, fun b hba hslot _ => ?_⟩
    · simp [req₁]
    · fin_cases a <;> fin_cases b <;> simp [req₁, h, Ne.symm h] at hba hslot ⊢
  have hInd₂ : req₂.Indep := fun a _ => by
    refine ⟨fun _ => 1, ?_, fun b hba hslot _ => ?_⟩
    · simp [req₂]
    · fin_cases a <;> fin_cases b <;> simp [req₂, h, Ne.symm h] at hba hslot ⊢
  have h1 := localColengthVal_scalar_eq_pairContactSum req₁ hInd₁ (fun _ => rfl)
  have h2 := localColengthVal_scalar_eq_pairContactSum req₂ hInd₂ (fun _ => rfl)
  -- Swap coordinates `0 ↔ 1` via `Equiv.swap 0 1` to get `LocalTarget req₁ / im ≃ₗ[S] LocalTarget req₂ / im`!
  let swap : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hslot_swap : ∀ a : Fin 2, req₁.slot (swap a) = req₂.slot a := fun a => by
    fin_cases a <;> rfl
  have hord_swap : ∀ a : Fin 2, req₁.order (swap a) = req₂.order a := fun a => by
    fin_cases a <;> rfl
  let eN : LocalTarget req₁ ≃ₗ[SCoef p K] LocalTarget req₂ :=
    { toFun := fun x a => (hslot_swap a ▸ hord_swap a ▸ x (swap a))
      invFun := fun y a => (by
        have hs : req₂.slot (swap a) = req₁.slot a := by rw [← hslot_swap (swap a)]; simp [swap]
        have ho : req₂.order (swap a) = req₁.order a := by rw [← hord_swap (swap a)]; simp [swap]
        exact hs ▸ ho ▸ y (swap a))
      left_inv := fun x => funext fun a => by fin_cases a <;> rfl
      right_inv := fun y => funext fun a => by fin_cases a <;> rfl
      map_add' := fun x₁ x₂ => funext fun a => by fin_cases a <;> rfl
      map_smul' := fun r x => funext fun a => by fin_cases a <;> rfl }
  have heN_map : (LinearMap.range (localVolMap req₁ (fun _ => 1))).map eN.toLinearMap =
      LinearMap.range (localVolMap req₂ (fun _ => 1)) := by
    ext y
    rw [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      refine ⟨c, funext fun a => by fin_cases a <;> rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨localVolMap req₁ (fun _ => 1) c, ⟨c, rfl⟩, funext fun a => by fin_cases a <;> rfl⟩
  let eQ : (LocalTarget req₁ ⧸ LinearMap.range (localVolMap req₁ (fun _ => 1))) ≃ₗ[SCoef p K]
      (LocalTarget req₂ ⧸ LinearMap.range (localVolMap req₂ (fun _ => 1))) :=
    LinearEquiv.ofBijective
      (Submodule.mapQ (LinearMap.range (localVolMap req₁ (fun _ => 1)))
        (LinearMap.range (localVolMap req₂ (fun _ => 1))) eN.toLinearMap
        (fun x hx => by
          rw [Submodule.mem_comap, ← heN_map]
          exact ⟨x, hx, rfl⟩))
      ⟨fun q₁ q₂ hq => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q₁
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q₂
        have hmem : eN (x - y) ∈ LinearMap.range (localVolMap req₂ (fun _ => 1)) := by
          have := (Submodule.Quotient.eq _).mp hq; simpa [map_sub] using this
        rw [← heN_map, Submodule.mem_map] at hmem
        obtain ⟨w, hw, hwe⟩ := hmem
        exact (Submodule.Quotient.eq _).mpr (eN.injective hwe ▸ hw),
       fun q => by
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
        exact ⟨Submodule.Quotient.mk (eN.symm y), congrArg Submodule.Quotient.mk (eN.apply_symm_apply y)⟩⟩
  have hcol_eq : localColengthVal req₁ hInd₁ (fun _ => 1) (fun _ => one_ne_zero) =
      localColengthVal req₂ hInd₂ (fun _ => 1) (fun _ => one_ne_zero) :=
    ((localColengthVal_hasWittLen req₁ hInd₁ (fun _ => 1) (fun _ => one_ne_zero)).congr eQ).unique
      (localColengthVal_hasWittLen req₂ hInd₂ (fun _ => 1) (fun _ => one_ne_zero))
  rw [h1, h2] at hcol_eq
  unfold pairContactSum at hcol_eq
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hcol_eq
  have hfilt0 : Finset.univ.filter (fun b : Fin 2 => b < 0) = ∅ := by decide
  have hfilt1 : Finset.univ.filter (fun b : Fin 2 => b < 1) = {0} := by decide
  simp only [hfilt0, hfilt1, Finset.sum_empty, Finset.sum_singleton, zero_add, req₁, req₂,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, one_mul] at hcol_eq
  exact hcol_eq

set_option maxHeartbeats 800000 in
/-- **`lem:B3 (b)` (Filtration-preserving row change at a slot `τ₀`)**:
if `req₂` is obtained from `req₁` by a filtration-preserving integral matrix change `M` at slot `τ₀`
with nonzero level determinants `det (M_i) ≠ 0` (`1 ≤ i ≤ D`), then
`localColengthVal req₂ z = localColengthVal req₁ z + p^{-τ₀.1} * ∑_{i=1}^D val_{OC}(det M_i)`. -/
theorem localColengthVal_rowChange {α : Type*} [Fintype α] {r : ℕ}
    (req₁ req₂ : LocalReq p K α r) (hInd₁ : req₁.Indep) (hInd₂ : req₂.Indep)
    (hslot : req₂.slot = req₁.slot) (hord : req₂.order = req₁.order)
    (τ₀ : AlignedSlot p K)
    (hother : ∀ a : α, req₁.slot a ≠ τ₀ → req₂.row a = req₁.row a)
    (M : α → α → SCoef p K)
    (hM_filt : ∀ a b : α, req₁.slot a = τ₀ → M a b ≠ 0 →
      req₁.slot b = τ₀ ∧ req₁.order a ≤ req₁.order b)
    (hM_row : ∀ a : α, req₁.slot a = τ₀ → ∀ j : Fin r,
      req₂.row a j = ∑ b : α, M a b * req₁.row b j)
    (D : ℕ) (hD : ∀ a : α, req₁.slot a = τ₀ → req₁.order a ≤ D)
    (hdet : ∀ i : Fin D,
      let S_i := {a : α // req₁.slot a = τ₀ ∧ i.1 + 1 ≤ req₁.order a}
      let Mi : Matrix S_i S_i (OC p) := fun a b => evOC (p := p) (K := K) τ₀.1 τ₀.2 (M a.1 b.1)
      Mi.det ≠ 0)
    (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0) :
    localColengthVal req₂ hInd₂ z hz =
      localColengthVal req₁ hInd₁ z hz +
        ((p.val : ℝ) ^ τ₀.1)⁻¹ *
          ∑ i : Fin D,
            (valDomainOC p).val
              (Matrix.det (fun a b : {a : α // req₁.slot a = τ₀ ∧ i.1 + 1 ≤ req₁.order a} =>
                evOC (p := p) (K := K) τ₀.1 τ₀.2 (M a.1 b.1))) := by
  -- Transport `req₂` so `req₂.slot` and `req₂.order` are definitionally `req₁.slot` and `req₁.order`.
  cases req₁ with | mk slot₁ row₁ ord₁ =>
  cases req₂ with | mk slot₂ row₂ ord₂ =>
  dsimp only at hslot hord hother hM_filt hM_row hD hdet
  subst slot₂; subst ord₂
  let req₁ : LocalReq p K α r := ⟨slot₁, row₁, ord₁⟩
  let req₂ : LocalReq p K α r := ⟨slot₁, row₂, ord₁⟩
  let N := LocalTarget req₁
  let ξ₀ := etaSlot (p := p) (K := K) τ₀
  -- Define the `S`-linear transition map `Φ : N →ₗ[S] N`:
  -- at `slot₁ a ≠ τ₀`, identity; at `slot₁ a = τ₀`, `(Φ x) a = ∑ b, M a b • factor(x b)`.
  let projOrd (a b : α) (hs : slot₁ a = τ₀) (hab : slot₁ b = τ₀ ∧ ord₁ a ≤ ord₁ b) :
      (SCoef p K ⧸ Ideal.span {etaSlot (slot₁ b) ^ ord₁ b}) →ₗ[SCoef p K]
      (SCoef p K ⧸ Ideal.span {etaSlot (slot₁ a) ^ ord₁ a}) :=
    idealFactor (by
      rw [hs, hab.1, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact pow_dvd_pow _ hab.2)
  let ΦFun (x : N) (a : α) : SCoef p K ⧸ Ideal.span {etaSlot (slot₁ a) ^ ord₁ a} :=
    if hs : slot₁ a = τ₀ then
      ∑ b : α,
        if hab : M a b ≠ 0 then
          M a b • projOrd a b hs (hM_filt a b hs hab) (x b)
        else 0
    else x a
  let Φ : N →ₗ[SCoef p K] N :=
    { toFun := ΦFun
      map_add' := fun x y => funext fun a => by
        change ΦFun (x + y) a = ΦFun x a + ΦFun y a
        dsimp only [ΦFun]
        by_cases hs : slot₁ a = τ₀
        · simp only [hs, ↓reduceDIte, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs with hab
          · change M a b • projOrd a b hs (hM_filt a b hs hab) (x b + y b) = _
            rw [map_add, smul_add]
          · exact (add_zero _).symm
        · simp only [hs, ↓reduceDIte]; rfl
      map_smul' := fun r x => funext fun a => by
        change ΦFun (r • x) a = r • ΦFun x a
        dsimp only [ΦFun]
        by_cases hs : slot₁ a = τ₀
        · simp only [hs, ↓reduceDIte, Finset.smul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs with hab
          · change M a b • projOrd a b hs (hM_filt a b hs hab) (r • x b) = _
            rw [map_smul, smul_comm]
          · exact (smul_zero r).symm
        · simp only [hs, ↓reduceDIte]; rfl }
  have hΦ_comp : Φ.comp (localVolMap req₁ z) = localVolMap req₂ z := by
    apply LinearMap.ext; intro c; ext a
    change ΦFun (localVolMap req₁ z c) a = Ideal.Quotient.mk _ (shiftedRowMap (row₂ a) z c)
    dsimp only [ΦFun]
    split_ifs with hs
    · have hterm : ∀ b : α,
          (if hab : M a b ≠ 0 then
            M a b • projOrd a b hs (hM_filt a b hs hab) ((localVolMap req₁ z c) b)
          else (0 : SCoef p K ⧸ Ideal.span {etaSlot (slot₁ a) ^ ord₁ a})) =
          Ideal.Quotient.mk _ (M a b * shiftedRowMap (row₁ b) z c) := fun b => by
        split_ifs with hab
        · rfl
        · push Not at hab; simp [hab]
      rw [Finset.sum_congr rfl fun b _ => hterm b, ← map_sum (Ideal.Quotient.mk _)]
      congr 1
      change ∑ b : α, M a b * ∑ j : Fin r, row₁ b j * ((fontaineModel p).incl K (WittVector.teichmuller p (z j)) * c j) =
        ∑ j : Fin r, row₂ a j * ((fontaineModel p).incl K (WittVector.teichmuller p (z j)) * c j)
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hM_row a hs j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by ring
    · change Ideal.Quotient.mk _ (shiftedRowMap (row₁ a) z c) = Ideal.Quotient.mk _ (shiftedRowMap (row₂ a) z c)
      rw [hother a hs]
  -- Prove by induction on `k ≤ D` that on the truncated target `N_k` with orders `min (ord₁ a) k` at `τ₀`
  -- (and `ord₁ a` elsewhere), the truncated map `Φ_k` is INJECTIVE and `coker Φ_k` has
  -- `HasWittLen = p^{-τ₀.1} * ∑_{i < k} val_{OC}(det M_i)`!
  let ordTrunc (k : ℕ) (a : α) : ℕ := if slot₁ a = τ₀ then min (ord₁ a) k else ord₁ a
  let reqk (k : ℕ) : LocalReq p K α r := { slot := slot₁, row := row₁, order := ordTrunc k }
  let Nk (k : ℕ) := LocalTarget (reqk k)
  let ΦkFun (k : ℕ) (x : Nk k) (a : α) :
      SCoef p K ⧸ Ideal.span {etaSlot (slot₁ a) ^ ordTrunc k a} :=
    if hs : slot₁ a = τ₀ then
      ∑ b : α,
        if hab : M a b ≠ 0 then
          let hle : Ideal.span {etaSlot (slot₁ b) ^ ordTrunc k b} ≤
              Ideal.span {etaSlot (slot₁ a) ^ ordTrunc k a} := by
            rw [hs, (hM_filt a b hs hab).1, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
            exact pow_dvd_pow _ (by
              simp only [ordTrunc, hs, (hM_filt a b hs hab).1, ↓reduceIte]
              exact min_le_min_right k (hM_filt a b hs hab).2)
          M a b • idealFactor hle (x b)
        else 0
    else x a
  let Φk (k : ℕ) : Nk k →ₗ[SCoef p K] Nk k :=
    { toFun := ΦkFun k
      map_add' := fun x y => funext fun a => by
        change ΦkFun k (x + y) a = ΦkFun k x a + ΦkFun k y a
        dsimp only [ΦkFun]
        by_cases hs : slot₁ a = τ₀
        · simp only [hs, ↓reduceDIte, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs with hab
          · change M a b • idealFactor _ (x b + y b) = _
            rw [map_add, smul_add]
          · exact (add_zero _).symm
        · simp only [hs, ↓reduceDIte]; rfl
      map_smul' := fun r x => funext fun a => by
        change ΦkFun k (r • x) a = r • ΦkFun k x a
        dsimp only [ΦkFun]
        by_cases hs : slot₁ a = τ₀
        · simp only [hs, ↓reduceDIte, Finset.smul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs with hab
          · change M a b • idealFactor _ (r • x b) = _
            rw [map_smul, smul_comm]
          · exact (smul_zero r).symm
        · simp only [hs, ↓reduceDIte]; rfl }
  have hΦk_ind : ∀ k : ℕ, k ≤ D →
      Function.Injective (Φk k) ∧
      HasWittLen (p := p) (K := K) (M := Nk k ⧸ LinearMap.range (Φk k))
        (((p.val : ℝ) ^ τ₀.1)⁻¹ *
          ∑ i ∈ (Finset.univ : Finset (Fin D)).filter (fun i : Fin D => i.1 < k),
            (valDomainOC p).val
              (Matrix.det (fun a b : {a : α // slot₁ a = τ₀ ∧ i.1 + 1 ≤ ord₁ a} =>
                evOC (p := p) (K := K) τ₀.1 τ₀.2 (M a.1 b.1)))) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hΦ0_eq : Φk 0 = LinearMap.id := by
        apply LinearMap.ext; intro x; ext a
        change ΦkFun 0 x a = x a
        dsimp only [ΦkFun]
        by_cases hs : slot₁ a = τ₀
        · simp only [hs, ↓reduceDIte]
          have hsub : Subsingleton (SCoef p K ⧸ Ideal.span {etaSlot (slot₁ a) ^ ordTrunc 0 a}) :=
            ⟨fun p q => by
              obtain ⟨s₁, rfl⟩ := Ideal.Quotient.mk_surjective p
              obtain ⟨s₂, rfl⟩ := Ideal.Quotient.mk_surjective q
              rw [Ideal.Quotient.eq]; simp only [ordTrunc, hs, ↓reduceIte, Nat.min_zero, pow_zero]
              exact Ideal.mem_span_singleton.mpr (one_dvd _)⟩
          exact Subsingleton.elim _ _
        · simp only [hs, ↓reduceDIte]
      have hsubQ : Subsingleton (Nk 0 ⧸ LinearMap.range (Φk 0)) :=
        ⟨fun p q => by
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ p
          obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
          change Submodule.Quotient.mk x = Submodule.Quotient.mk y
          rw [Submodule.Quotient.eq, hΦ0_eq]
          exact ⟨x - y, rfl⟩⟩
      refine ⟨hΦ0_eq ▸ Function.injective_id, ?_⟩
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, mul_zero]
      exact HasWittLen.subsingleton
    | succ k ih =>
      intro hkD
      obtain ⟨hinj_k, hW_k⟩ := ih (Nat.le_of_succ_le hkD)
      let i0 : Fin D := ⟨k, hkD⟩
      let Si := {a : α // slot₁ a = τ₀ ∧ k + 1 ≤ ord₁ a}
      let Mi : Matrix Si Si (OC p) := fun a b => evOC (p := p) (K := K) τ₀.1 τ₀.2 (M a.1 b.1)
      have hMi_det : Mi.det ≠ 0 := hdet i0
      -- Projection `proj : Nk (k + 1) →ₗ[S] Nk k` commutes with `Φk`: `proj ∘ Φk (k + 1) = Φk k ∘ proj`.
      let projCoord : ∀ a : α,
          (SCoef p K ⧸ Ideal.span {etaSlot (slot₁ a) ^ ordTrunc (k + 1) a}) →ₗ[SCoef p K]
          (SCoef p K ⧸ Ideal.span {etaSlot (slot₁ a) ^ ordTrunc k a}) := fun a =>
        idealFactor (by
          rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
          apply pow_dvd_pow
          dsimp only [ordTrunc]; split_ifs
          · exact min_le_min_left _ (Nat.le_succ k)
          · exact le_rfl)
      let proj : Nk (k + 1) →ₗ[SCoef p K] Nk k :=
        { toFun := fun x a => projCoord a (x a)
          map_add' := fun x y => funext fun a => (projCoord a).map_add (x a) (y a)
          map_smul' := fun r x => funext fun a => (projCoord a).map_smul r (x a) }
      have hproj_surj : Function.Surjective proj := fun y => by
        choose s hs using fun a => Ideal.Quotient.mk_surjective (y a)
        exact ⟨fun a => Ideal.Quotient.mk _ (s a), funext hs⟩
      have hcomm : proj.comp (Φk (k + 1)) = (Φk k).comp proj := by
        apply LinearMap.ext; intro x; ext a
        change projCoord a (ΦkFun (k + 1) x a) = ΦkFun k (proj x) a
        dsimp only [ΦkFun]
        by_cases hs : slot₁ a = τ₀
        · simp only [hs, ↓reduceDIte, map_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs with hab
          · obtain ⟨s, hs_b⟩ := Ideal.Quotient.mk_surjective (x b)
            change projCoord a (M a b • idealFactor _ (x b)) =
              M a b • idealFactor _ (projCoord b (x b))
            rw [← hs_b]; rfl
          · exact map_zero _
        · simp only [hs, ↓reduceDIte]; rfl
      -- Identify `ker proj ≃ₗ[S] AtSlotMod τ₀ (Si → OC p)`, on which `Φk (k + 1)` acts as `Mi.mulVecLin`!
      let liftK (y : AtSlotMod (p := p) (K := K) τ₀ (Si → OC p)) : Nk (k + 1) := fun a =>
        if h : slot₁ a = τ₀ ∧ k + 1 ≤ ord₁ a then
          Ideal.Quotient.mk (Ideal.span {etaSlot (slot₁ a) ^ ordTrunc (k + 1) a})
            (etaSlot (slot₁ a) ^ k *
              (evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 (y.val ⟨a, h⟩)).choose)
        else 0
      have hliftK_indep : ∀ (y : AtSlotMod (p := p) (K := K) τ₀ (Si → OC p)) (s : Si → SCoef p K),
          (∀ a : Si, evOC (p := p) (K := K) τ₀.1 τ₀.2 (s a) = y.val a) →
          liftK y = fun a => if h : slot₁ a = τ₀ ∧ k + 1 ≤ ord₁ a then
            Ideal.Quotient.mk (Ideal.span {etaSlot (slot₁ a) ^ ordTrunc (k + 1) a})
              (etaSlot (slot₁ a) ^ k * s ⟨a, h⟩) else 0 := by
        intro y s hs; ext a; dsimp only [liftK]; split_ifs with h
        · rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
          change etaSlot (slot₁ a) ^ ordTrunc (k + 1) a ∣ _
          have hord_eq : ordTrunc (k + 1) a = k + 1 := by
            simp only [ordTrunc, h.1, ↓reduceIte, min_eq_right h.2]
          rw [hord_eq, pow_succ]
          have hdiff : evOC (p := p) (K := K) τ₀.1 τ₀.2
              ((evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 (y.val ⟨a, h⟩)).choose - s ⟨a, h⟩) = 0 := by
            rw [map_sub, (evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 _).choose_spec, hs ⟨a, h⟩, sub_self]
          obtain ⟨u, hu⟩ := (evOC_eq_zero_iff_etaSlot_dvd τ₀ _).mp hdiff
          rw [h.1]
          exact ⟨u, by rw [← mul_sub, hu]; ring⟩
        · rfl
      let ιK : AtSlotMod (p := p) (K := K) τ₀ (Si → OC p) →ₗ[SCoef p K] Nk (k + 1) :=
        { toFun := liftK
          map_add' := fun y₁ y₂ => by
            choose s₁ hs₁ using fun a : Si => evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 (y₁.val a)
            choose s₂ hs₂ using fun a : Si => evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 (y₂.val a)
            rw [hliftK_indep (y₁ + y₂) (fun a => s₁ a + s₂ a) (fun a => by rw [map_add, hs₁ a, hs₂ a]; rfl),
              hliftK_indep y₁ s₁ hs₁, hliftK_indep y₂ s₂ hs₂]
            ext a
            by_cases h : slot₁ a = τ₀ ∧ k + 1 ≤ ord₁ a
            · change (if h' : slot₁ a = τ₀ ∧ k + 1 ≤ ord₁ a then
                Ideal.Quotient.mk _ (etaSlot (slot₁ a) ^ k * (s₁ ⟨a, h'⟩ + s₂ ⟨a, h'⟩)) else 0) =
                (if h' : slot₁ a = τ₀ ∧ k + 1 ≤ ord₁ a then
                  Ideal.Quotient.mk _ (etaSlot (slot₁ a) ^ k * s₁ ⟨a, h'⟩) else 0) +
                (if h' : slot₁ a = τ₀ ∧ k + 1 ≤ ord₁ a then
                  Ideal.Quotient.mk _ (etaSlot (slot₁ a) ^ k * s₂ ⟨a, h'⟩) else 0)
              rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h),
                dite_eq_left_of_eq_true (eq_true h), ← map_add, mul_add]
            · change (if h' : slot₁ a = τ₀ ∧ k + 1 ≤ ord₁ a then
                Ideal.Quotient.mk _ (etaSlot (slot₁ a) ^ k * (s₁ ⟨a, h'⟩ + s₂ ⟨a, h'⟩)) else 0) =
                (if h' : slot₁ a = τ₀ ∧ k + 1 ≤ ord₁ a then
                  Ideal.Quotient.mk _ (etaSlot (slot₁ a) ^ k * s₁ ⟨a, h'⟩) else 0) +
                (if h' : slot₁ a = τ₀ ∧ k + 1 ≤ ord₁ a then
                  Ideal.Quotient.mk _ (etaSlot (slot₁ a) ^ k * s₂ ⟨a, h'⟩) else 0)
              rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h),
                dite_eq_right_of_eq_false (eq_false h), add_zero]
          map_smul' := fun r y => by
            choose s hs using fun a : Si => evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 (y.val a)
            rw [hliftK_indep (r • y) (fun a => r * s a) (fun a => by rw [map_mul, hs a]; rfl),
              hliftK_indep y s hs]
            ext a
            let Ia : Ideal (SCoef p K) := Ideal.span {etaSlot (slot₁ a) ^ ordTrunc (k + 1) a}
            by_cases h : slot₁ a = τ₀ ∧ k + 1 ≤ ord₁ a
            · change (if h' : slot₁ a = τ₀ ∧ k + 1 ≤ ord₁ a then
                Ideal.Quotient.mk Ia (etaSlot (slot₁ a) ^ k * (r * s ⟨a, h'⟩)) else 0) =
                r • (if h' : slot₁ a = τ₀ ∧ k + 1 ≤ ord₁ a then
                  Ideal.Quotient.mk Ia (etaSlot (slot₁ a) ^ k * s ⟨a, h'⟩) else 0)
              rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
              change Ideal.Quotient.mk Ia (etaSlot (slot₁ a) ^ k * (r * s ⟨a, h⟩)) =
                Ideal.Quotient.mk Ia (r * (etaSlot (slot₁ a) ^ k * s ⟨a, h⟩))
              congr 1; ring
            · change (if h' : slot₁ a = τ₀ ∧ k + 1 ≤ ord₁ a then
                Ideal.Quotient.mk Ia (etaSlot (slot₁ a) ^ k * (r * s ⟨a, h'⟩)) else 0) =
                r • (if h' : slot₁ a = τ₀ ∧ k + 1 ≤ ord₁ a then
                  Ideal.Quotient.mk Ia (etaSlot (slot₁ a) ^ k * s ⟨a, h'⟩) else 0)
              rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h), smul_zero] }
      have hιK_inj : Function.Injective ιK := by
        intro y₁ y₂ h
        apply congrArg AtSlotMod.mk; funext ⟨a, ha⟩
        choose s₁ hs₁ using fun c : Si => evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 (y₁.val c)
        choose s₂ hs₂ using fun c : Si => evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 (y₂.val c)
        change liftK y₁ = liftK y₂ at h
        rw [hliftK_indep y₁ s₁ hs₁, hliftK_indep y₂ s₂ hs₂] at h
        have ha_eq := congrFun h a
        rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true ha)] at ha_eq
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at ha_eq
        have hord_eq : ordTrunc (k + 1) a = k + 1 := by simp only [ordTrunc, ha.1, ↓reduceIte, min_eq_right ha.2]
        rw [hord_eq, pow_succ] at ha_eq
        obtain ⟨u, hu⟩ := ha_eq
        have hdiv : etaSlot (slot₁ a) ∣ s₁ ⟨a, ha⟩ - s₂ ⟨a, ha⟩ :=
          ⟨u, (mul_cancel_left_mem_nonZeroDivisors (etaSlot_pow_mem_nonZeroDivisors (slot₁ a) k)).mp
            (by rw [mul_sub, hu]; ring)⟩
        rw [ha.1] at hdiv
        have hev := (evOC_eq_zero_iff_etaSlot_dvd τ₀ _).mpr hdiv
        rw [map_sub, hs₁, hs₂] at hev
        exact sub_eq_zero.mp hev
      have hιK_range : LinearMap.range ιK = LinearMap.ker proj := by
        ext x
        rw [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨y, rfl⟩
          choose s hs using fun c : Si => evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 (y.val c)
          change proj (liftK y) = 0
          rw [hliftK_indep y s hs]
          ext a
          change projCoord a (if h : slot₁ a = τ₀ ∧ k + 1 ≤ ord₁ a then
            Ideal.Quotient.mk (Ideal.span {etaSlot (slot₁ a) ^ ordTrunc (k + 1) a})
              (etaSlot (slot₁ a) ^ k * s ⟨a, h⟩) else 0) = 0
          by_cases h : slot₁ a = τ₀ ∧ k + 1 ≤ ord₁ a
          · rw [dite_eq_left_of_eq_true (eq_true h)]
            change Ideal.Quotient.mk (Ideal.span {etaSlot (slot₁ a) ^ ordTrunc k a}) _ = 0
            rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
            have hord_eq : ordTrunc k a = k := by simp only [ordTrunc, h.1, ↓reduceIte, min_eq_right (Nat.le_of_succ_le h.2)]
            rw [hord_eq]; exact dvd_mul_right _ _
          · rw [dite_eq_right_of_eq_false (eq_false h)]
            exact map_zero _
        · intro hx
          -- For every `a`: if `slot₁ a = τ₀ ∧ k + 1 ≤ ord₁ a`, `x a = mk (ξ^k * s a)`; else `x a = 0`.
          have hcoord : ∀ a : Si, ∃ s : SCoef p K, x a.1 = Ideal.Quotient.mk _ (etaSlot (slot₁ a.1) ^ k * s) := fun a => by
            obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (x a.1)
            have h0 := congrFun hx a.1
            change projCoord a.1 (x a.1) = 0 at h0
            rw [← ht] at h0
            change Ideal.Quotient.mk (Ideal.span {etaSlot (slot₁ a.1) ^ ordTrunc k a.1}) t = 0 at h0
            rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
            have hord_eq : ordTrunc k a.1 = k := by
              simp only [ordTrunc, a.2.1, ↓reduceIte, min_eq_right (Nat.le_of_succ_le a.2.2)]
            rw [hord_eq] at h0
            obtain ⟨s, rfl⟩ := h0
            exact ⟨s, ht.symm⟩
          choose s hs using hcoord
          refine ⟨⟨fun a : Si => evOC (p := p) (K := K) τ₀.1 τ₀.2 (s a)⟩, ?_⟩
          change liftK _ = x
          rw [hliftK_indep _ s (fun _ => rfl)]
          ext a; split_ifs with h
          · exact (hs ⟨a, h⟩).symm
          · have h0 := congrFun hx a
            change projCoord a (x a) = 0 at h0
            obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (x a)
            rw [← hu] at h0 ⊢
            change Ideal.Quotient.mk (Ideal.span {etaSlot (slot₁ a) ^ ordTrunc k a}) u = 0 at h0
            change (0 : _) = Ideal.Quotient.mk (Ideal.span {etaSlot (slot₁ a) ^ ordTrunc (k + 1) a}) u
            symm
            have hord_eq : ordTrunc (k + 1) a = ordTrunc k a := by
              dsimp only [ordTrunc]; split_ifs with hsa
              · have hle : ord₁ a ≤ k := by
                  by_contra hgt; push Not at hgt; exact h ⟨hsa, hgt⟩
                rw [min_eq_left (hle.trans (Nat.le_succ k)), min_eq_left hle]
              · rfl
            rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0 ⊢
            rwa [hord_eq]
      -- Commutativity on the kernel: `Φk (k + 1) (ιK y) = ιK ⟨Mi.mulVec y.val⟩`!
      have hΦ_on_ker : ∀ y : AtSlotMod (p := p) (K := K) τ₀ (Si → OC p),
          Φk (k + 1) (ιK y) = ιK ⟨Mi.mulVec y.val⟩ := by
        intro y
        choose s hs using fun a : Si => evOC_surjective (p := p) (K := K) τ₀.1 τ₀.2 (y.val a)
        change Φk (k + 1) (liftK y) = liftK ⟨Mi.mulVec y.val⟩
        rw [hliftK_indep y s hs]
        have hs_mul : ∀ a : Si,
            evOC (p := p) (K := K) τ₀.1 τ₀.2 (∑ b : Si, M a.1 b.1 * s b) = Mi.mulVec y.val a := fun a => by
          rw [map_sum]; change _ = ∑ b : Si, Mi a b * y.val b
          refine Finset.sum_congr rfl fun b _ => by rw [map_mul, hs b]
        rw [hliftK_indep ⟨Mi.mulVec y.val⟩ (fun a => ∑ b : Si, M a.1 b.1 * s b) hs_mul]
        ext a
        dsimp only [Φk, ΦkFun, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases h1 : slot₁ a = τ₀
        · by_cases h2 : slot₁ a = τ₀ ∧ k + 1 ≤ ord₁ a
          · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
            have hterm : ∀ b : α,
                (if hab : M a b ≠ 0 then
                  let hle : Ideal.span {etaSlot (slot₁ b) ^ ordTrunc (k + 1) b} ≤
                      Ideal.span {etaSlot (slot₁ a) ^ ordTrunc (k + 1) a} := by
                    rw [h1, (hM_filt a b h1 hab).1, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
                    exact pow_dvd_pow _ (by
                      simp only [ordTrunc, h1, (hM_filt a b h1 hab).1, ↓reduceIte]
                      exact min_le_min_right (k + 1) (hM_filt a b h1 hab).2)
                  M a b • idealFactor hle
                    (if hb : slot₁ b = τ₀ ∧ k + 1 ≤ ord₁ b then
                      Ideal.Quotient.mk (Ideal.span {etaSlot (slot₁ b) ^ ordTrunc (k + 1) b})
                        (etaSlot (slot₁ b) ^ k * s ⟨b, hb⟩) else 0)
                else (0 : SCoef p K ⧸ Ideal.span {etaSlot (slot₁ a) ^ ordTrunc (k + 1) a})) =
                if hb : slot₁ b = τ₀ ∧ k + 1 ≤ ord₁ b then
                  Ideal.Quotient.mk (Ideal.span {etaSlot (slot₁ a) ^ ordTrunc (k + 1) a})
                    (etaSlot (slot₁ a) ^ k * (M a b * s ⟨b, hb⟩))
                else 0 := fun b => by
              by_cases hab : M a b ≠ 0
              · have hb_mem : slot₁ b = τ₀ ∧ k + 1 ≤ ord₁ b :=
                  ⟨(hM_filt a b h1 hab).1, h2.2.trans (hM_filt a b h1 hab).2⟩
                rw [dite_eq_left_of_eq_true (eq_true hab), dite_eq_left_of_eq_true (eq_true hb_mem),
                  dite_eq_left_of_eq_true (eq_true hb_mem)]
                change Ideal.Quotient.mk _ (M a b * (etaSlot (slot₁ b) ^ k * s ⟨b, hb_mem⟩)) =
                  Ideal.Quotient.mk _ (etaSlot (slot₁ a) ^ k * (M a b * s ⟨b, hb_mem⟩))
                rw [hb_mem.1, h1]; congr 1; ring
              · push Not at hab
                rw [dite_eq_right_of_eq_false (eq_false (not_not.mpr hab))]
                by_cases hb : slot₁ b = τ₀ ∧ k + 1 ≤ ord₁ b
                · rw [dite_eq_left_of_eq_true (eq_true hb), hab, zero_mul, mul_zero, map_zero]
                · rw [dite_eq_right_of_eq_false (eq_false hb)]
            simp_rw [hterm]
            rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
            rw [← map_sum (Ideal.Quotient.mk (Ideal.span {etaSlot (slot₁ a) ^ ordTrunc (k + 1) a})),
              ← Finset.mul_sum]
            congr 2
            refine Finset.sum_bij (fun x _ => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : Si => z.1) h))
              (fun b _ => ⟨⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩⟩,
                Finset.mem_attach _ _, rfl⟩)
              (fun _ _ => rfl)
          · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)]
            refine Finset.sum_eq_zero fun b _ => ?_
            by_cases hab : M a b ≠ 0
            · rw [dite_eq_left_of_eq_true (eq_true hab)]
              by_cases hb : slot₁ b = τ₀ ∧ k + 1 ≤ ord₁ b
              · rw [dite_eq_left_of_eq_true (eq_true hb)]
                change Ideal.Quotient.mk (Ideal.span {etaSlot (slot₁ a) ^ ordTrunc (k + 1) a})
                  (M a b * (etaSlot (slot₁ b) ^ k * s ⟨b, hb⟩)) = 0
                rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
                have hle : ordTrunc (k + 1) a ≤ k := by
                  simp only [ordTrunc, h1, ↓reduceIte]
                  have : ord₁ a ≤ k := by
                    by_contra hgt; push Not at hgt; exact h2 ⟨h1, hgt⟩
                  exact (min_le_left _ _).trans this
                rw [hb.1, h1]
                exact (pow_dvd_pow _ hle).trans ⟨M a b * s ⟨b, hb⟩, by ring⟩
              · rw [dite_eq_right_of_eq_false (eq_false hb), map_zero, smul_zero]
            · rw [dite_eq_right_of_eq_false (eq_false hab)]
        · have h2 : ¬ (slot₁ a = τ₀ ∧ k + 1 ≤ ord₁ a) := fun h => h1 h.1
          rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
            dite_eq_right_of_eq_false (eq_false h2)]
      -- Injectivity of `Mi.mulVec` since `Mi.det ≠ 0` and `OC p` is an integral domain!
      have hMi_inj : Function.Injective Mi.mulVec := by
        intro v₁ v₂ hv
        suffices h0 : ∀ v : Si → OC p, Mi.mulVec v = 0 → v = 0 by
          exact sub_eq_zero.mp (h0 (v₁ - v₂) (by rw [Matrix.mulVec_sub, hv, sub_self]))
        intro v hv
        have hadj := congrArg Mi.adjugate.mulVec hv
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hadj
        funext a
        have ha := congrFun hadj a
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha
        exact (mul_eq_zero.mp ha).resolve_left hMi_det
      -- Prove injectivity of `Φk (k + 1)` by diagram chase!
      have hinj_k1 : Function.Injective (Φk (k + 1)) := by
        intro x₁ x₂ h
        suffices h0 : ∀ x, Φk (k + 1) x = 0 → x = 0 by
          exact sub_eq_zero.mp (h0 (x₁ - x₂) (by rw [map_sub, h, sub_self]))
        intro x hx
        have hpx : proj x = 0 := hinj_k (by
          have := congrArg (fun f => f x) hcomm
          simpa [hx] using this.symm)
        have hx_ker : x ∈ LinearMap.range ιK := hιK_range ▸ LinearMap.mem_ker.mpr hpx
        obtain ⟨y, rfl⟩ := hx_ker
        rw [hΦ_on_ker y] at hx
        have hy0 : (⟨Mi.mulVec y.val⟩ : AtSlotMod (p := p) (K := K) τ₀ (Si → OC p)) = 0 :=
          hιK_inj (hx.trans (map_zero ιK).symm)
        have hval0 : y.val = 0 := hMi_inj ((congrArg AtSlotMod.val hy0).trans (Matrix.mulVec_zero Mi).symm)
        have hy : y = 0 := congrArg AtSlotMod.mk hval0
        rw [hy, map_zero]
      -- Build exact sequence `0 → AtSlotMod τ₀ ((Si → OC p) / im Mi) → coker Φk(k+1) → coker Φk(k) → 0`!
      let cokerMi := (Si → OC p) ⧸ LinearMap.range Mi.mulVecLin
      let πC : (Nk (k + 1) ⧸ LinearMap.range (Φk (k + 1))) →ₗ[SCoef p K]
          (Nk k ⧸ LinearMap.range (Φk k)) :=
        Submodule.mapQ (LinearMap.range (Φk (k + 1))) (LinearMap.range (Φk k)) proj
          (by rintro _ ⟨x, rfl⟩; rw [Submodule.mem_comap]; exact ⟨proj x, (congrArg (fun f => f x) hcomm).symm⟩)
      have hπC_surj : Function.Surjective πC := fun q => by
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
        obtain ⟨x, rfl⟩ := hproj_surj y
        exact ⟨Submodule.Quotient.mk x, rfl⟩
      let ιC_OC : cokerMi →+ (Nk (k + 1) ⧸ LinearMap.range (Φk (k + 1))) :=
        QuotientAddGroup.lift (LinearMap.range Mi.mulVecLin).toAddSubgroup
          { toFun := fun v => Submodule.Quotient.mk (ιK ⟨v⟩)
            map_zero' := by change Submodule.Quotient.mk (ιK 0) = 0; rw [map_zero]; rfl
            map_add' := fun v₁ v₂ => by
              change Submodule.Quotient.mk (ιK (⟨v₁⟩ + ⟨v₂⟩)) =
                Submodule.Quotient.mk (ιK ⟨v₁⟩) + Submodule.Quotient.mk (ιK ⟨v₂⟩)
              rw [map_add]; rfl }
          (fun w hw => by
            rw [Submodule.mem_toAddSubgroup] at hw
            obtain ⟨v, hv⟩ := hw
            change Submodule.Quotient.mk (ιK ⟨w⟩) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            refine ⟨ιK ⟨v⟩, ?_⟩
            rw [hΦ_on_ker ⟨v⟩]
            exact congrArg ιK (congrArg AtSlotMod.mk hv))
      let ιC : AtSlotMod (p := p) (K := K) τ₀ cokerMi →ₗ[SCoef p K]
          (Nk (k + 1) ⧸ LinearMap.range (Φk (k + 1))) :=
        { toFun := fun q => ιC_OC q.val
          map_add' := fun q₁ q₂ => ιC_OC.map_add q₁.val q₂.val
          map_smul' := fun r q => by
            obtain ⟨c⟩ := q; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ c
            change Submodule.Quotient.mk (ιK (r • ⟨v⟩)) = r • Submodule.Quotient.mk (ιK ⟨v⟩)
            rw [map_smul]; rfl }
      have hιC_inj : Function.Injective ιC := by
        rintro ⟨c₁⟩ ⟨c₂⟩ h
        obtain ⟨v₁, rfl⟩ := Submodule.mkQ_surjective _ c₁
        obtain ⟨v₂, rfl⟩ := Submodule.mkQ_surjective _ c₂
        apply congrArg AtSlotMod.mk
        change Submodule.Quotient.mk (ιK ⟨v₁⟩) = Submodule.Quotient.mk (ιK ⟨v₂⟩) at h
        change Submodule.Quotient.mk v₁ = Submodule.Quotient.mk v₂
        rw [Submodule.Quotient.eq] at h ⊢
        obtain ⟨x, hx⟩ := h
        have hpx : proj x = 0 := hinj_k (by
          have h1 := congrArg (fun f => f x) hcomm
          have h2 : proj (ιK (⟨v₁⟩ - ⟨v₂⟩)) = 0 :=
            LinearMap.mem_ker.mp (hιK_range ▸ ⟨⟨v₁⟩ - ⟨v₂⟩, rfl⟩)
          change proj (Φk (k + 1) x) = Φk k (proj x) at h1
          rw [hx, ← map_sub, h2] at h1
          exact h1.symm.trans (map_zero (Φk k)).symm)
        have hx_ker : x ∈ LinearMap.range ιK := hιK_range ▸ LinearMap.mem_ker.mpr hpx
        obtain ⟨v, rfl⟩ := hx_ker
        rw [hΦ_on_ker v, ← map_sub] at hx
        have hval := congrArg AtSlotMod.val (hιK_inj hx)
        refine ⟨v.val, hval.trans ?_⟩
        change v₁ + -v₂ = v₁ - v₂
        exact (sub_eq_add_neg v₁ v₂).symm
      have hexC : LinearMap.range ιC = LinearMap.ker πC := by
        ext q
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        rw [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨⟨c⟩, hc⟩
          obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ c
          rw [← hc]
          change Submodule.Quotient.mk (proj (ιK ⟨v⟩)) = 0
          have h0 : proj (ιK ⟨v⟩) = 0 := LinearMap.mem_ker.mp (hιK_range ▸ ⟨⟨v⟩, rfl⟩)
          rw [h0]; rfl
        · intro hker
          change Submodule.Quotient.mk (proj x) = 0 at hker
          rw [Submodule.Quotient.mk_eq_zero] at hker
          obtain ⟨y, hy⟩ := hker
          obtain ⟨x₀, rfl⟩ := hproj_surj y
          have hdiff : x - Φk (k + 1) x₀ ∈ LinearMap.ker proj := by
            rw [LinearMap.mem_ker, map_sub, show proj (Φk (k + 1) x₀) = Φk k (proj x₀) from
              congrArg (fun f => f x₀) hcomm, hy, sub_self]
          rw [← hιK_range] at hdiff
          obtain ⟨v, hv⟩ := hdiff
          refine ⟨⟨Submodule.Quotient.mk v.val⟩, ?_⟩
          change Submodule.Quotient.mk (ιK v) = Submodule.Quotient.mk x
          rw [hv, Submodule.Quotient.eq]
          exact ⟨-x₀, by rw [map_neg]; abel⟩
      -- Compute `HasWittLen` of `AtSlotMod τ₀ cokerMi` via `ValDomain.vlen_eq` + `HasWittLen.of_oc_fptorsion`!
      let eSi : Fin (Fintype.card Si) ≃ Si := (Fintype.equivFin Si).symm
      let MiFin : Matrix (Fin (Fintype.card Si)) (Fin (Fintype.card Si)) (OC p) :=
        Matrix.reindex eSi.symm eSi.symm Mi
      have hMiFin_det : MiFin.det = Mi.det := Matrix.det_reindex_self eSi.symm Mi
      have hMiFin_det_ne : MiFin.det ≠ 0 := hMiFin_det ▸ hMi_det
      let eFin : (Fin (Fintype.card Si) → OC p) ≃ₗ[OC p] (Si → OC p) :=
        LinearEquiv.funCongrLeft (OC p) (OC p) eSi.symm
      have heFin_range : (LinearMap.range MiFin.mulVecLin).map eFin.toLinearMap =
          LinearMap.range Mi.mulVecLin := by
        ext w
        rw [Submodule.mem_map, LinearMap.mem_range]
        constructor
        · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
          refine ⟨eFin v, funext fun a => ?_⟩
          change ∑ b : Si, Mi a b * v (eSi.symm b) = ∑ j : Fin (Fintype.card Si), Mi (eSi (eSi.symm a)) (eSi j) * v j
          simp only [Equiv.apply_symm_apply]
          exact (Equiv.sum_comp eSi (fun b => Mi a b * v (eSi.symm b))).symm.trans
            (Finset.sum_congr rfl fun j _ => by simp)
        · rintro ⟨u, rfl⟩
          refine ⟨MiFin.mulVecLin (eFin.symm u), ⟨eFin.symm u, rfl⟩, funext fun a => ?_⟩
          change ∑ j : Fin (Fintype.card Si), Mi (eSi (eSi.symm a)) (eSi j) * u (eSi j) = ∑ b : Si, Mi a b * u b
          simp only [Equiv.apply_symm_apply]
          exact Equiv.sum_comp eSi (fun b => Mi a b * u b)
      let eCoker : ((Fin (Fintype.card Si) → OC p) ⧸ LinearMap.range MiFin.mulVecLin) ≃ₗ[OC p] cokerMi :=
        LinearEquiv.ofBijective
          (Submodule.mapQ (LinearMap.range MiFin.mulVecLin) (LinearMap.range Mi.mulVecLin) eFin.toLinearMap
            (fun x hx => by rw [Submodule.mem_comap, ← heFin_range]; exact ⟨x, hx, rfl⟩))
          ⟨fun q₁ q₂ hq => by
            obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q₁
            obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q₂
            have hmem : eFin (x - y) ∈ LinearMap.range Mi.mulVecLin := by
              have := (Submodule.Quotient.eq _).mp hq; simpa [map_sub] using this
            rw [← heFin_range, Submodule.mem_map] at hmem
            obtain ⟨w, hw, hwe⟩ := hmem
            exact (Submodule.Quotient.eq _).mpr (eFin.injective hwe ▸ hw),
           fun q => by
            obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
            exact ⟨Submodule.Quotient.mk (eFin.symm y), congrArg Submodule.Quotient.mk (eFin.apply_symm_apply y)⟩⟩
      have hFP_cokerMi : ValDomain.IsFPTorsion (OC p) cokerMi := ⟨Fintype.card Si, MiFin, hMiFin_det_ne, ⟨eCoker⟩⟩
      have hvlen_cokerMi : (valDomainOC p).vlen hFP_cokerMi = (valDomainOC p).val Mi.det := by
        rw [(valDomainOC p).vlen_eq hMiFin_det_ne hFP_cokerMi eCoker, hMiFin_det]
      have hW_layer := HasWittLen.of_oc_fptorsion (p := p) (K := K) τ₀ hFP_cokerMi
      rw [hvlen_cokerMi] at hW_layer
      have hW_new := HasWittLen.of_exact ιC πC hιC_inj hπC_surj hexC hW_layer hW_k
      refine ⟨hinj_k1, ?_⟩
      have hfilt_eq : (Finset.univ : Finset (Fin D)).filter (fun i : Fin D => i.1 < k + 1) =
          insert i0 ((Finset.univ : Finset (Fin D)).filter (fun i : Fin D => i.1 < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i0]
        omega
      have hi0_not : i0 ∉ (Finset.univ : Finset (Fin D)).filter (fun i : Fin D => i.1 < k) := by
        simp [i0]
      have hsum_eq :
          ((p.val : ℝ) ^ τ₀.1)⁻¹ * (valDomainOC p).val Mi.det +
          ((p.val : ℝ) ^ τ₀.1)⁻¹ *
            ∑ i ∈ (Finset.univ : Finset (Fin D)).filter (fun i : Fin D => i.1 < k),
              (valDomainOC p).val
                (Matrix.det (fun a b : {a : α // slot₁ a = τ₀ ∧ i.1 + 1 ≤ ord₁ a} =>
                  evOC (p := p) (K := K) τ₀.1 τ₀.2 (M a.1 b.1))) =
          ((p.val : ℝ) ^ τ₀.1)⁻¹ *
            ∑ i ∈ (Finset.univ : Finset (Fin D)).filter (fun i : Fin D => i.1 < k + 1),
              (valDomainOC p).val
                (Matrix.det (fun a b : {a : α // slot₁ a = τ₀ ∧ i.1 + 1 ≤ ord₁ a} =>
                  evOC (p := p) (K := K) τ₀.1 τ₀.2 (M a.1 b.1))) := by
        rw [hfilt_eq, Finset.sum_insert hi0_not, mul_add]
      rwa [hsum_eq] at hW_new
  -- At `k = D`, `ordTrunc D = ord₁`, so `Nk D = N` and `Φk D = Φ`!
  obtain ⟨hΦD_inj, hΦD_W⟩ := hΦk_ind D le_rfl
  have hordD : ordTrunc D = ord₁ := by
    ext a; dsimp only [ordTrunc]; split_ifs with hs
    · exact min_eq_left (hD a hs)
    · rfl
  have hfiltD : (Finset.univ : Finset (Fin D)).filter (fun i : Fin D => i.1 < D) = Finset.univ := by
    ext i; simp
  rw [hfiltD] at hΦD_W
  -- Transport `Φk D` to `Φ` via the identity `Nk D ≃ₗ[S] N`.
  let eDCoord (a : α) :
      (SCoef p K ⧸ Ideal.span {etaSlot (slot₁ a) ^ ordTrunc D a}) ≃ₗ[SCoef p K]
      (SCoef p K ⧸ Ideal.span {etaSlot (slot₁ a) ^ ord₁ a}) :=
    idealEquivOfEq (by rw [congrFun hordD a])
  let eD : Nk D ≃ₗ[SCoef p K] N :=
    { toFun := fun x a => eDCoord a (x a)
      invFun := fun x a => (eDCoord a).symm (x a)
      left_inv := fun x => funext fun a => (eDCoord a).symm_apply_apply (x a)
      right_inv := fun x => funext fun a => (eDCoord a).apply_symm_apply (x a)
      map_add' := fun x y => funext fun a => (eDCoord a).map_add (x a) (y a)
      map_smul' := fun r x => funext fun a => (eDCoord a).map_smul r (x a) }
  have heD_comm : ∀ x : Nk D, eD (Φk D x) = Φ (eD x) := fun x => by
    ext a
    change eDCoord a (ΦkFun D x a) = ΦFun (eD x) a
    dsimp only [ΦkFun, ΦFun]
    by_cases hs : slot₁ a = τ₀
    · rw [dite_eq_left_of_eq_true (eq_true hs), dite_eq_left_of_eq_true (eq_true hs)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (x b)
      by_cases hab : M a b ≠ 0
      · rw [dite_eq_left_of_eq_true (eq_true hab), dite_eq_left_of_eq_true (eq_true hab)]
        change eDCoord a (M a b • idealFactor _ (x b)) =
          M a b • projOrd a b hs (hM_filt a b hs hab) (eD x b)
        have heDb : eD x b = Ideal.Quotient.mk (Ideal.span {etaSlot (slot₁ b) ^ ord₁ b}) u := by
          change eDCoord b (x b) = _
          rw [← hu]; rfl
        rw [← hu, heDb]; rfl
      · rw [dite_eq_right_of_eq_false (eq_false hab), dite_eq_right_of_eq_false (eq_false hab)]
        exact map_zero _
    · rw [dite_eq_right_of_eq_false (eq_false hs), dite_eq_right_of_eq_false (eq_false hs)]
      rfl
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    have h1 : eD (Φk D (eD.symm x)) = eD (Φk D (eD.symm y)) := by
      rw [heD_comm, heD_comm, eD.apply_symm_apply, eD.apply_symm_apply, hxy]
    have h2 := hΦD_inj (eD.injective h1)
    exact eD.symm.injective h2
  have hΦ_range : (LinearMap.range (Φk D)).map eD.toLinearMap = LinearMap.range Φ := by
    ext y; rw [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨eD x, (heD_comm x).symm⟩
    · rintro ⟨x, rfl⟩
      refine ⟨Φk D (eD.symm x), ⟨eD.symm x, rfl⟩, ?_⟩
      change eD (Φk D (eD.symm x)) = Φ x
      rw [heD_comm, eD.apply_symm_apply]
  let eCokerD : (Nk D ⧸ LinearMap.range (Φk D)) ≃ₗ[SCoef p K] (N ⧸ LinearMap.range Φ) :=
    LinearEquiv.ofBijective
      (Submodule.mapQ (LinearMap.range (Φk D)) (LinearMap.range Φ) eD.toLinearMap
        (fun x hx => by rw [Submodule.mem_comap, ← hΦ_range]; exact ⟨x, hx, rfl⟩))
      ⟨fun q₁ q₂ hq => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q₁
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q₂
        have hmem : eD (x - y) ∈ LinearMap.range Φ := by
          have := (Submodule.Quotient.eq _).mp hq; simpa [map_sub] using this
        rw [← hΦ_range, Submodule.mem_map] at hmem
        obtain ⟨w, hw, hwe⟩ := hmem
        exact (Submodule.Quotient.eq _).mpr (eD.injective hwe ▸ hw),
       fun q => by
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
        exact ⟨Submodule.Quotient.mk (eD.symm y), congrArg Submodule.Quotient.mk (eD.apply_symm_apply y)⟩⟩
  have hΦ_W := hΦD_W.congr eCokerD
  -- Exact sequence `0 → N / im f₁ --(Φ)--> N / im f₂ ---> N / range Φ → 0`!
  let I₁ := LinearMap.range (localVolMap req₁ z)
  let I₂ := LinearMap.range (localVolMap req₂ z)
  have hI₂_le : I₂ ≤ LinearMap.range Φ := by
    rintro _ ⟨c, rfl⟩; exact ⟨localVolMap req₁ z c, congrArg (fun f => f c) hΦ_comp⟩
  let ι : (N ⧸ I₁) →ₗ[SCoef p K] (N ⧸ I₂) :=
    Submodule.mapQ I₁ I₂ Φ (by rintro _ ⟨c, rfl⟩; rw [Submodule.mem_comap]; exact ⟨c, (congrArg (fun f => f c) hΦ_comp).symm⟩)
  let π : (N ⧸ I₂) →ₗ[SCoef p K] (N ⧸ LinearMap.range Φ) := Submodule.factor hI₂_le
  have hι_inj : Function.Injective ι := by
    intro q₁ q₂ hq
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q₁
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q₂
    have hmem : Φ (x - y) ∈ I₂ := by
      have := (Submodule.Quotient.eq _).mp hq; simpa [map_sub] using this
    obtain ⟨c, hc⟩ := hmem
    have h1 : Φ (localVolMap req₁ z c) = Φ (x - y) :=
      (congrArg (fun f => f c) hΦ_comp).trans hc
    exact (Submodule.Quotient.eq _).mpr ⟨c, hΦ_inj h1⟩
  have hπ_surj : Function.Surjective π := fun q => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  have hex : LinearMap.range ι = LinearMap.ker π := by
    ext q
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    change (∃ x, ι x = Submodule.Quotient.mk y) ↔ Submodule.Quotient.mk y = (0 : N ⧸ LinearMap.range Φ)
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨q', hq'⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q'
      have hdiff : Φ x - y ∈ I₂ := (Submodule.Quotient.eq _).mp hq'
      obtain ⟨c, hc⟩ := hdiff
      refine ⟨x - localVolMap req₁ z c, ?_⟩
      rw [map_sub, ← LinearMap.comp_apply, hΦ_comp, hc]; abel
    · rintro ⟨x, rfl⟩
      exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hW₂ := HasWittLen.of_exact ι π hι_inj hπ_surj hex
    (localColengthVal_hasWittLen req₁ hInd₁ z hz) hΦ_W
  exact localColengthVal_eq_of_hasWittLen req₂ hInd₂ z hz hW₂

/-- **`lem:B3 (b)` (Single-row scaling)**: scaling row `a₀` by `l : S` with `evOC (req.slot a₀) l ≠ 0`
adds `req.order a₀ * p^{-(req.slot a₀).1} * val_{OC}(evOC (req.slot a₀) l)` to `localColengthVal`. -/
theorem localColengthVal_scaleRow {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep)
    (a₀ : α) (l : SCoef p K) (hl : evOC (p := p) (K := K) (req.slot a₀).1 (req.slot a₀).2 l ≠ 0)
    (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0) :
    let req' : LocalReq p K α r :=
      { slot := req.slot
        row := fun a j => if a = a₀ then l * req.row a j else req.row a j
        order := req.order }
    have hInd' : req'.Indep := fun a ha => by
      obtain ⟨w, hw_ne, hw_kill⟩ := hInd a ha
      refine ⟨w, ?_, fun b hba hslot hb => ?_⟩
      · dsimp only [req']
        by_cases h : a = a₀
        · subst h; simp only [↓reduceIte, mul_assoc, ← Finset.mul_sum, map_mul]
          exact mul_ne_zero hl hw_ne
        · simpa [h] using hw_ne
      · dsimp only [req']
        by_cases h : b = a₀
        · subst h; simp only [↓reduceIte, mul_assoc, ← Finset.mul_sum, hw_kill b hba hslot hb, mul_zero]
        · simpa [h] using hw_kill b hba hslot hb
    localColengthVal req' hInd' z hz =
      localColengthVal req hInd z hz +
        (req.order a₀ : ℝ) * (((p.val : ℝ) ^ (req.slot a₀).1)⁻¹ *
          (valDomainOC p).val (evOC (p := p) (K := K) (req.slot a₀).1 (req.slot a₀).2 l)) := by
  intro req' hInd'
  let τ₀ := req.slot a₀
  let D : ℕ := ∑ a : α, req.order a
  have hD : ∀ a : α, req.slot a = τ₀ → req.order a ≤ D := fun a _ =>
    Finset.single_le_sum (fun b _ => Nat.zero_le (req.order b)) (Finset.mem_univ a)
  let M : α → α → SCoef p K := fun a b => if a = b then (if a = a₀ then l else 1) else 0
  have hM_filt : ∀ a b : α, req.slot a = τ₀ → M a b ≠ 0 → req.slot b = τ₀ ∧ req.order a ≤ req.order b := by
    intro a b hsa hne
    by_cases hab : a = b
    · subst hab; exact ⟨hsa, le_rfl⟩
    · simp [M, hab] at hne
  have hM_row : ∀ a : α, req.slot a = τ₀ → ∀ j : Fin r, req'.row a j = ∑ b : α, M a b * req.row b j := by
    intro a _ j
    rw [Finset.sum_eq_single a]
    · simp only [M, req', ↓reduceIte]; split_ifs <;> simp
    · intro b _ hba; simp [M, Ne.symm hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hother : ∀ a : α, req.slot a ≠ τ₀ → req'.row a = req.row a := fun a ha => by
    ext j; dsimp only [req']
    have hne : a ≠ a₀ := fun h => ha (h ▸ rfl)
    simp [hne]
  have hdet_eq : ∀ i : Fin D,
      Matrix.det (fun a b : {a : α // req.slot a = τ₀ ∧ i.1 + 1 ≤ req.order a} =>
        evOC (p := p) (K := K) τ₀.1 τ₀.2 (M a.1 b.1)) =
      if i.1 + 1 ≤ req.order a₀ then evOC (p := p) (K := K) τ₀.1 τ₀.2 l else 1 := fun i => by
    let Si := {a : α // req.slot a = τ₀ ∧ i.1 + 1 ≤ req.order a}
    have hdiag : ((fun a b : Si => evOC (p := p) (K := K) τ₀.1 τ₀.2 (M a.1 b.1)) : Matrix Si Si (OC p)) =
        Matrix.diagonal fun a : Si => if a.1 = a₀ then evOC (p := p) (K := K) τ₀.1 τ₀.2 l else 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [M, Matrix.diagonal_apply_eq]; split_ifs <;> simp
      · have hval : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
        simp [M, hval, Matrix.diagonal_apply_ne _ hab]
    rw [hdiag, Matrix.det_diagonal]
    by_cases hle : i.1 + 1 ≤ req.order a₀
    · simp only [hle, ↓reduceIte]
      let a₀' : Si := ⟨a₀, rfl, hle⟩
      rw [Finset.prod_eq_single a₀']
      · simp [a₀']
      · intro a _ ha
        have hne : a.1 ≠ a₀ := fun h => ha (Subtype.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ a₀') h
    · simp only [hle, ↓reduceIte]
      refine Finset.prod_eq_one fun a _ => ?_
      have hne : a.1 ≠ a₀ := fun h => hle (h ▸ a.2.2)
      simp [hne]
  have hdet : ∀ i : Fin D,
      Matrix.det (fun a b : {a : α // req.slot a = τ₀ ∧ i.1 + 1 ≤ req.order a} =>
        evOC (p := p) (K := K) τ₀.1 τ₀.2 (M a.1 b.1)) ≠ 0 := fun i => by
    rw [hdet_eq i]; split_ifs
    · exact hl
    · exact one_ne_zero
  rw [localColengthVal_rowChange req req' hInd hInd' rfl rfl τ₀ hother M hM_filt hM_row D hD hdet z hz]
  congr 1
  simp_rw [hdet_eq]
  have hsum : ∑ i : Fin D, (valDomainOC p).val (if i.1 + 1 ≤ req.order a₀ then
      evOC (p := p) (K := K) τ₀.1 τ₀.2 l else 1) =
      (req.order a₀ : ℝ) * (valDomainOC p).val (evOC (p := p) (K := K) τ₀.1 τ₀.2 l) := by
    have hterm : ∀ i : Fin D, (valDomainOC p).val (if i.1 + 1 ≤ req.order a₀ then
        evOC (p := p) (K := K) τ₀.1 τ₀.2 l else 1) =
        if i.1 < req.order a₀ then (valDomainOC p).val (evOC (p := p) (K := K) τ₀.1 τ₀.2 l) else 0 := fun i => by
      by_cases h : i.1 < req.order a₀
      · have h1 : i.1 + 1 ≤ req.order a₀ := h
        simp only [h1, h, ↓reduceIte]
      · have h1 : ¬ (i.1 + 1 ≤ req.order a₀) := by omega
        simp only [h1, h, ↓reduceIte, (valDomainOC p).val_one]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : ((Finset.univ : Finset (Fin D)).filter (fun i : Fin D => i.1 < req.order a₀)).card = req.order a₀ := by
      have hle : req.order a₀ ≤ D := hD a₀ rfl
      have hbij : ((Finset.univ : Finset (Fin D)).filter (fun i : Fin D => i.1 < req.order a₀)).card =
          (Finset.range (req.order a₀)).card :=
        Finset.card_bij (fun i _ => i.1)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun i₁ _ i₂ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hle⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    exact_mod_cast hcard
  rw [hsum]; ring

/-- **`lem:B3 (b)` (Global positive integer multiplier `P`)**: scaling all rows by `P ≥ 1` preserves
independence and adds `val_{OC}(P) * ∑ a, req.order a * p^{-(req.slot a).1}` to `localColengthVal`. -/
theorem localColengthVal_scaleNat {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep) {P : ℕ} (hP : P ≠ 0)
    (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0) :
    have hIndP : (req.scaleNat P).Indep := fun a ha => by
      obtain ⟨w, hw_ne, hw_kill⟩ := hInd a ha
      have hP_oc : (P : OC p) ≠ 0 := fun h0 =>
        hP (Nat.cast_eq_zero (R := ℂ_[p]).mp (by rw [← map_natCast (OC p).subtype P]; exact congrArg Subtype.val h0))
      refine ⟨w, ?_, fun b hba hslot hb => ?_⟩
      · change evOC (p := p) (K := K) (req.slot a).1 (req.slot a).2
          (∑ j, (P : SCoef p K) * req.row a j * w j) ≠ 0
        simp only [mul_assoc, ← Finset.mul_sum, map_mul, map_natCast]
        exact mul_ne_zero hP_oc hw_ne
      · change ∑ j, (P : SCoef p K) * req.row b j * w j = 0
        simp only [mul_assoc, ← Finset.mul_sum, hw_kill b hba hslot hb, mul_zero]
    localColengthVal (req.scaleNat P) hIndP z hz =
      localColengthVal req hInd z hz +
        (valDomainOC p).val (P : OC p) * ∑ a : α, (req.order a : ℝ) * ((p.val : ℝ) ^ (req.slot a).1)⁻¹ := by
  intro hIndP
  have hP_oc : (P : OC p) ≠ 0 := fun h0 =>
    hP (Nat.cast_eq_zero (R := ℂ_[p]).mp (by rw [← map_natCast (OC p).subtype P]; exact congrArg Subtype.val h0))
  -- Scale one index `a ∈ S` at a time by induction on `S : Finset α`!
  let reqS (S : Finset α) : LocalReq p K α r :=
    { slot := req.slot
      row := fun a j => if a ∈ S then (P : SCoef p K) * req.row a j else req.row a j
      order := req.order }
  have hIndS : ∀ S : Finset α, (reqS S).Indep := fun S a ha => by
    obtain ⟨w, hw_ne, hw_kill⟩ := hInd a ha
    refine ⟨w, ?_, fun b hba hslot hb => ?_⟩
    · dsimp only [reqS]; by_cases h : a ∈ S
      · simp only [h, ↓reduceIte, mul_assoc, ← Finset.mul_sum, map_mul, map_natCast]
        exact mul_ne_zero hP_oc hw_ne
      · simpa [h] using hw_ne
    · dsimp only [reqS]; by_cases h : b ∈ S
      · simp only [h, ↓reduceIte, mul_assoc, ← Finset.mul_sum, hw_kill b hba hslot hb, mul_zero]
      · simpa [h] using hw_kill b hba hslot hb
  have hind : ∀ S : Finset α,
      localColengthVal (reqS S) (hIndS S) z hz =
        localColengthVal req hInd z hz +
          (valDomainOC p).val (P : OC p) * ∑ a ∈ S, (req.order a : ℝ) * ((p.val : ℝ) ^ (req.slot a).1)⁻¹ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have heq : reqS ∅ = req := by cases req; simp [reqS]
      simp only [Finset.sum_empty, mul_zero, add_zero]
      exact localColengthVal_eq_of_hasWittLen _ _ z hz (by
        rw [heq]; exact localColengthVal_hasWittLen req hInd z hz)
    | insert a₀ S ha₀ ih =>
      have hstep := localColengthVal_scaleRow (reqS S) (hIndS S) a₀ (P : SCoef p K)
        (by rw [map_natCast]; exact hP_oc) z hz
      have heq : ({ slot := (reqS S).slot
                    row := fun a j => if a = a₀ then (P : SCoef p K) * (reqS S).row a j else (reqS S).row a j
                    order := (reqS S).order } : LocalReq p K α r) = reqS (insert a₀ S) := by
        cases req; simp only [reqS, LocalReq.mk.injEq, true_and, and_true]
        ext a j; by_cases h : a = a₀
        · subst h; simp [ha₀]
        · simp [h]
      have hcol : localColengthVal (reqS (insert a₀ S)) (hIndS (insert a₀ S)) z hz =
          localColengthVal (reqS S) (hIndS S) z hz +
            (req.order a₀ : ℝ) * (((p.val : ℝ) ^ (req.slot a₀).1)⁻¹ * (valDomainOC p).val (P : OC p)) := by
        rw [← map_natCast (evOC (p := p) (K := K) (req.slot a₀).1 (req.slot a₀).2) P]
        have hInd_tmp : ({ slot := (reqS S).slot
                           row := fun a j => if a = a₀ then (P : SCoef p K) * (reqS S).row a j else (reqS S).row a j
                           order := (reqS S).order } : LocalReq p K α r).Indep := heq ▸ hIndS (insert a₀ S)
        have h1 := localColengthVal_eq_of_hasWittLen (reqS (insert a₀ S)) (hIndS (insert a₀ S)) z hz
          (by rw [← heq]; exact localColengthVal_hasWittLen _ hInd_tmp z hz)
        exact h1.trans hstep
      rw [hcol, ih, Finset.sum_insert ha₀, mul_add]
      ring
  have heqU : reqS Finset.univ = req.scaleNat P := by
    cases req; simp [reqS, LocalReq.scaleNat]
  have hfinal := localColengthVal_eq_of_hasWittLen (req.scaleNat P) hIndP z hz
    (by rw [← heqU]; exact localColengthVal_hasWittLen (reqS Finset.univ) (hIndS Finset.univ) z hz)
  exact hfinal.trans (hind Finset.univ)

set_option maxHeartbeats 1600000 in
/-- **`lem:B3 (c)` (Block separation on value-group shifts, `eq:B6split`)**:
Split `Fin r` into `B` ordered blocks via `blockOf : Fin r → Fin B` (with block sizes `r_h` and
equivalences `eBlock h : Fin (r_h h) ≃ {j : Fin r // blockOf j = h}`), and assign every request `a : α`
to a block `reqBlock a : Fin B`. Suppose every row vanishes on strictly later blocks (`blockOf j > reqBlock a`)
and each block's leading restriction `reqBlockList h` is independent.
Whenever for all `k < h`, `min_{j ∈ block k} val(z j) ≥ L_h + max_{j ∈ block h} val(z j)` (where `L_h` is
the unshifted diagonal colength of block `h`), the full colength splits additively across blocks! -/
theorem localColengthVal_blockSplit {α : Type*} [Fintype α] {r B : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep)
    (blockOf : Fin r → Fin B) (reqBlock : α → Fin B)
    (hupper : ∀ (a : α) (j : Fin r), reqBlock a < blockOf j → req.row a j = 0)
    (rB : Fin B → ℕ) (eB : ∀ h : Fin B, Fin (rB h) ≃ {j : Fin r // blockOf j = h})
    (reqB : ∀ h : Fin B, LocalReq p K {a : α // reqBlock a = h} (rB h))
    (hreqB_def : ∀ (h : Fin B) (a : {a : α // reqBlock a = h}),
      (reqB h).slot a = req.slot a.1 ∧ (reqB h).order a = req.order a.1 ∧
      ∀ j : Fin (rB h), (reqB h).row a j = req.row a.1 (eB h j).1)
    (hIndB : ∀ h : Fin B, (reqB h).Indep)
    (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0)
    (hgap : ∀ (k h : Fin B), k < h →
      ∀ (jk : Fin (rB k)),
        localColengthVal (reqB h) (hIndB h) (fun _ => 1) (fun _ => one_ne_zero) ≤
          (valDomainV0 p).val (z (eB k jk).1) ∧
        ∀ (jh : Fin (rB h)),
          localColengthVal (reqB h) (hIndB h) (fun _ => 1) (fun _ => one_ne_zero) +
            (valDomainV0 p).val (z (eB h jh).1) ≤ (valDomainV0 p).val (z (eB k jk).1)) :
    localColengthVal req hInd z hz =
      ∑ h : Fin B, localColengthVal (reqB h) (hIndB h)
        (fun j => z (eB h j).1) (fun j => hz (eB h j).1) := by
  -- Canonical decomposition `eN : LocalTarget req ≃ₗ[S] (∀ h : Fin B, LocalTarget (reqB h))`.
  let eNCoord (h : Fin B) (a : {a : α // reqBlock a = h}) :
      (SCoef p K ⧸ Ideal.span {etaSlot (req.slot a.1) ^ req.order a.1}) ≃ₗ[SCoef p K]
      (SCoef p K ⧸ Ideal.span {etaSlot ((reqB h).slot a) ^ (reqB h).order a}) :=
    idealEquivOfEq (by rw [(hreqB_def h a).1, (hreqB_def h a).2.1])
  let eN : LocalTarget req ≃ₗ[SCoef p K] (∀ h : Fin B, LocalTarget (reqB h)) :=
    { toFun := fun x h a => eNCoord h a (x a.1)
      invFun := fun y a => (eNCoord (reqBlock a) ⟨a, rfl⟩).symm (y (reqBlock a) ⟨a, rfl⟩)
      left_inv := fun x => funext fun a => (eNCoord (reqBlock a) ⟨a, rfl⟩).symm_apply_apply (x a)
      right_inv := fun y => funext fun h => funext fun ⟨a, ha⟩ => by
        subst ha; exact (eNCoord (reqBlock a) ⟨a, rfl⟩).apply_symm_apply (y (reqBlock a) ⟨a, rfl⟩)
      map_add' := fun x₁ x₂ => funext fun h => funext fun a => (eNCoord h a).map_add (x₁ a.1) (x₂ a.1)
      map_smul' := fun s x => funext fun h => funext fun a => (eNCoord h a).map_smul s (x a.1) }
  let zB : ∀ h : Fin B, Fin (rB h) → V0 p := fun h j => z (eB h j).1
  let hzB : ∀ h : Fin B, ∀ j, zB h j ≠ 0 := fun h j => hz (eB h j).1
  -- Direct linear map `fBlock h c := eN (localVolMap req z c) h` so `add`/`sum` never unfold `Pi.module` over `SCoef p K`!
  let fBlock (h : Fin B) : (Fin r → SCoef p K) →ₗ[SCoef p K] LocalTarget (reqB h) :=
    { toFun := fun c => eN (localVolMap req z c) h
      map_add' := fun c₁ c₂ => funext fun a => by
        change eNCoord h a ((localVolMap req z (c₁ + c₂)) a.1) =
          eNCoord h a ((localVolMap req z c₁) a.1) + eNCoord h a ((localVolMap req z c₂) a.1)
        rw [map_add]
        exact (eNCoord h a).map_add _ _
      map_smul' := fun s c => funext fun a => by
        change eNCoord h a ((localVolMap req z (s • c)) a.1) =
          s • eNCoord h a ((localVolMap req z c) a.1)
        rw [map_smul]
        exact (eNCoord h a).map_smul s _ }
  -- Show `(LinearMap.range (localVolMap req z)).map eN = ∏_h range (localVolMap (reqB h) (zB h))`!
  -- Specifically, `y ∈ map eN (range f)` iff `∀ h, y h ∈ range (localVolMap (reqB h) (zB h))`.
  have hdiag_mem : ∀ (h : Fin B) (c : Fin r → SCoef p K),
      (∀ j : Fin r, blockOf j < h → c j = 0) →
      fBlock h c = localVolMap (reqB h) (zB h) (fun j => c (eB h j).1) := by
    intro h c hc_prev
    ext a
    obtain ⟨_, _, hrow⟩ := hreqB_def h a
    have hsum : shiftedRowMap (req.row a.1) z c =
        shiftedRowMap ((reqB h).row a) (zB h) (fun j => c (eB h j).1) := by
      change ∑ j : Fin r, req.row a.1 j * ((fontaineModel p).incl K (WittVector.teichmuller p (z j)) * c j) =
        ∑ j : Fin (rB h), (reqB h).row a j * ((fontaineModel p).incl K (WittVector.teichmuller p (z (eB h j).1)) * c (eB h j).1)
      have hzero_other : ∀ j : Fin r, blockOf j ≠ h →
          req.row a.1 j * ((fontaineModel p).incl K (WittVector.teichmuller p (z j)) * c j) = 0 := fun j hj => by
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · rw [hc_prev j hlt, mul_zero, mul_zero]
        · rw [hupper a.1 j (a.2.symm ▸ hgt), zero_mul]
      rw [← Finset.sum_filter_of_ne (p := fun j : Fin r => blockOf j = h) (fun j _ hne => by
        by_contra hj; exact hne (hzero_other j hj))]
      rw [Finset.sum_subtype (Finset.univ.filter fun j : Fin r => blockOf j = h)
        (p := fun j : Fin r => blockOf j = h) (fun _ => by simp)]
      exact (Equiv.sum_comp (eB h) (fun j : {j : Fin r // blockOf j = h} =>
        req.row a.1 j.1 * ((fontaineModel p).incl K (WittVector.teichmuller p (z j.1)) * c j.1))).symm.trans
        (Finset.sum_congr rfl fun j _ => by rw [hrow j])
    change Ideal.Quotient.mk _ (shiftedRowMap (req.row a.1) z c) =
      Ideal.Quotient.mk _ (shiftedRowMap ((reqB h).row a) (zB h) (fun j => c (eB h j).1))
    rw [hsum]
  -- Helper: any single-coordinate input at `j` with `blockOf j = k < h` contributes to block `h` inside `im (localVolMap (reqB h) (zB h))`!
  have hoff_in_diag : ∀ (k h : Fin B), k < h → ∀ (c : Fin r → SCoef p K),
      (∀ j : Fin r, blockOf j ≠ k → c j = 0) →
      fBlock h c ∈ LinearMap.range (localVolMap (reqB h) (zB h)) := by
    intro k h hkh c hc_only
    -- Decompose `c = ∑ jk : Fin (rB k), single (eB k jk) (c (eB k jk))`, each in `teichTargetSub (reqB h) (z (eB k jk))`!
    have hc_eq : c = ∑ jk : Fin (rB k), Pi.single (M := fun _ : Fin r => SCoef p K) (eB k jk).1 (c (eB k jk).1) := by
      ext j
      rw [Finset.sum_apply]
      by_cases hbj : blockOf j = k
      · let jk0 := (eB k).symm ⟨j, hbj⟩
        rw [Finset.sum_eq_single jk0]
        · have heq : (eB k jk0).1 = j := congrArg Subtype.val ((eB k).apply_symm_apply ⟨j, hbj⟩)
          rw [heq, Pi.single_eq_same]
        · intro jk _ hjk
          have hne : (eB k jk).1 ≠ j := fun h1 => hjk (by
            have : eB k jk = ⟨j, hbj⟩ := Subtype.ext h1
            exact (eB k).injective (this.trans ((eB k).apply_symm_apply ⟨j, hbj⟩).symm))
          exact Pi.single_eq_of_ne' (M := fun _ : Fin r => SCoef p K) hne (c (eB k jk).1)
        · intro hm; exact absurd (Finset.mem_univ jk0) hm
      · rw [hc_only j hbj]
        symm
        refine Finset.sum_eq_zero fun jk _ => ?_
        have hne : (eB k jk).1 ≠ j := fun h1 => hbj (h1 ▸ (eB k jk).2)
        exact Pi.single_eq_of_ne' (M := fun _ : Fin r => SCoef p K) hne (c (eB k jk).1)
    rw [hc_eq, map_sum (fBlock h)]
    refine Submodule.sum_mem _ fun jk _ => ?_
    have hmem_teich : fBlock h (Pi.single (M := fun _ : Fin r => SCoef p K) (eB k jk).1 (c (eB k jk).1)) ∈
        teichTargetSub (reqB h) (z (eB k jk).1) := by
      refine ⟨fun a => Ideal.Quotient.mk _ (req.row a.1 (eB k jk).1 * c (eB k jk).1), ?_⟩
      ext a
      change Ideal.Quotient.mk _ ((fontaineModel p).incl K (WittVector.teichmuller p (z (eB k jk).1)) *
        (req.row a.1 (eB k jk).1 * c (eB k jk).1)) =
        Ideal.Quotient.mk _ (shiftedRowMap (req.row a.1) z (Pi.single (M := fun _ : Fin r => SCoef p K) (eB k jk).1 (c (eB k jk).1)))
      have hsr : shiftedRowMap (req.row a.1) z (Pi.single (M := fun _ : Fin r => SCoef p K) (eB k jk).1 (c (eB k jk).1)) =
          (fontaineModel p).incl K (WittVector.teichmuller p (z (eB k jk).1)) *
            (req.row a.1 (eB k jk).1 * c (eB k jk).1) := by
        change ∑ j : Fin r, req.row a.1 j * ((fontaineModel p).incl K (WittVector.teichmuller p (z j)) *
          Pi.single (M := fun _ : Fin r => SCoef p K) (eB k jk).1 (c (eB k jk).1) j) = _
        rw [Finset.sum_eq_single (eB k jk).1]
        · rw [Pi.single_eq_same]; ring
        · intro j _ hj; rw [Pi.single_eq_of_ne (M := fun _ : Fin r => SCoef p K) hj, mul_zero, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsr]
    exact teich_smul_target_le_range (reqB h) (hIndB h) (zB h) (hzB h) (hz (eB k jk).1)
      (hgap k h hkh jk).2 (hgap k h hkh jk).1 hmem_teich
  -- Now prove the exact range characterization!
  have hrange_iff : ∀ y : (∀ h : Fin B, LocalTarget (reqB h)),
      (∃ c : Fin r → SCoef p K, eN (localVolMap req z c) = y) ↔
      ∀ h : Fin B, y h ∈ LinearMap.range (localVolMap (reqB h) (zB h)) := by
    intro y
    constructor
    · rintro ⟨c, rfl⟩ h
      change fBlock h c ∈ LinearMap.range (localVolMap (reqB h) (zB h))
      let c_rest : Fin r → SCoef p K := fun j => if blockOf j < h then 0 else c j
      let c_k (k : Fin B) : Fin r → SCoef p K := fun j => if blockOf j = k then c j else 0
      have hc_eq : c = c_rest + ∑ k ∈ Finset.univ.filter (fun k : Fin B => k < h), c_k k := by
        ext j
        rw [Pi.add_apply, Finset.sum_apply]
        by_cases hlt : blockOf j < h
        · rw [show c_rest j = 0 by simp [c_rest, hlt], zero_add]
          rw [Finset.sum_eq_single (blockOf j)]
          · simp [c_k]
          · intro k _ hk; simp [c_k, Ne.symm hk]
          · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (blockOf j), hlt⟩) hm
        · rw [show c_rest j = c j by simp [c_rest, hlt]]
          have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin B => k < h), c_k k j = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have hne : blockOf j ≠ k := fun heq => hlt (heq ▸ (Finset.mem_filter.mp hk).2)
              simp [c_k, hne]
          rw [h0, add_zero]
      rw [hc_eq, map_add (fBlock h), map_sum (fBlock h)]
      refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun k hk =>
        hoff_in_diag k h (Finset.mem_filter.mp hk).2 (c_k k) (fun j hj => by simp [c_k, hj]))
      rw [hdiag_mem h c_rest (fun j hj => by simp [c_rest, hj])]
      exact ⟨fun j => c_rest (eB h j).1, rfl⟩
    · intro hy
      -- Construct `c` block by block in increasing order `m = 0, ..., B`!
      have hind : ∀ m : ℕ, m ≤ B →
          ∃ c : Fin r → SCoef p K,
            (∀ j : Fin r, m ≤ (blockOf j).1 → c j = 0) ∧
            ∀ h : Fin B, h.1 < m → fBlock h c = y h := by
        intro m
        induction m with
        | zero =>
          intro _
          exact ⟨0, fun _ _ => rfl, fun h hh => absurd hh (Nat.not_lt_zero _)⟩
        | succ m ih =>
          intro hmB
          obtain ⟨c_prev, hc_supp, hc_match⟩ := ih (Nat.le_of_succ_le hmB)
          let h₀ : Fin B := ⟨m, hmB⟩
          have hprev_in : fBlock h₀ c_prev ∈ LinearMap.range (localVolMap (reqB h₀) (zB h₀)) := by
            let c_k (k : Fin B) : Fin r → SCoef p K := fun j => if blockOf j = k then c_prev j else 0
            have hc_split : c_prev = ∑ k ∈ Finset.univ.filter (fun k : Fin B => k < h₀), c_k k := by
              ext j; rw [Finset.sum_apply]
              by_cases hlt : blockOf j < h₀
              · rw [Finset.sum_eq_single (blockOf j)]
                · simp [c_k]
                · intro k _ hk; simp [c_k, Ne.symm hk]
                · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (blockOf j), hlt⟩) hm
              · have hge : m ≤ (blockOf j).1 := Nat.le_of_not_lt hlt
                rw [hc_supp j hge]
                symm; refine Finset.sum_eq_zero fun k hk => ?_
                have hne : blockOf j ≠ k := fun heq => hlt (heq ▸ (Finset.mem_filter.mp hk).2)
                simp [c_k, hne]
            rw [hc_split, map_sum (fBlock h₀)]
            exact Submodule.sum_mem _ fun k hk =>
              hoff_in_diag k h₀ (Finset.mem_filter.mp hk).2 (c_k k) (fun j hj => by simp [c_k, hj])
          have hrem : y h₀ - fBlock h₀ c_prev ∈ LinearMap.range (localVolMap (reqB h₀) (zB h₀)) :=
            Submodule.sub_mem _ (hy h₀) hprev_in
          obtain ⟨d₀, hd₀⟩ := hrem
          let c_step : Fin r → SCoef p K := fun j =>
            if hbj : blockOf j = h₀ then d₀ ((eB h₀).symm ⟨j, hbj⟩) else 0
          refine ⟨c_prev + c_step, ?_, ?_⟩
          · intro j hj
            rw [Pi.add_apply, hc_supp j (by omega), zero_add]
            have hne : blockOf j ≠ h₀ := fun heq => by
              have : (blockOf j).1 = m := congrArg Fin.val heq
              omega
            simp [c_step, hne]
          · intro h hh
            rw [map_add (fBlock h)]
            by_cases hlt : h.1 < m
            · have hstep0 : fBlock h c_step = 0 := by
                ext a
                have hsr0 : shiftedRowMap (req.row a.1) z c_step = 0 := by
                  change ∑ j : Fin r, req.row a.1 j * ((fontaineModel p).incl K (WittVector.teichmuller p (z j)) * c_step j) = 0
                  refine Finset.sum_eq_zero fun j _ => ?_
                  by_cases hbj : blockOf j = h₀
                  · have hgt : reqBlock a.1 < blockOf j := by
                      rw [a.2, hbj]; exact hlt
                    rw [hupper a.1 j hgt, zero_mul]
                  · simp [c_step, hbj]
                change Ideal.Quotient.mk _ (shiftedRowMap (req.row a.1) z c_step) = 0
                rw [hsr0, map_zero]
              rw [hstep0, add_zero, hc_match h hlt]
            · have hh_eq : h = h₀ := Fin.ext (by change h.1 = m; omega)
              rw [hh_eq]
              have hstep_diag : fBlock h₀ c_step = localVolMap (reqB h₀) (zB h₀) d₀ := by
                rw [hdiag_mem h₀ c_step (fun j hj => by simp [c_step, ne_of_lt hj])]
                congr 1; ext j
                have hbj : blockOf (eB h₀ j).1 = h₀ := (eB h₀ j).2
                simp [c_step, hbj]
              rw [hstep_diag, hd₀, add_sub_cancel]
      obtain ⟨c, _, hc⟩ := hind B le_rfl
      exact ⟨c, funext fun h => hc h h.2⟩
  -- Hence `LocalTarget req ⧸ im f ≃ₗ[S] ∀ h, LocalTarget (reqB h) ⧸ im f_h`!
  let Q (h : Fin B) := LocalTarget (reqB h) ⧸ LinearMap.range (localVolMap (reqB h) (zB h))
  let _ : ∀ h : Fin B, AddCommGroup (Q h) := fun h => Submodule.Quotient.addCommGroup _
  let _ : ∀ h : Fin B, Module (SCoef p K) (Q h) := fun h => Submodule.Quotient.module _
  let _ : AddCommGroup (∀ h : Fin B, Q h) := Pi.addCommGroup
  let _ : Module (SCoef p K) (∀ h : Fin B, Q h) := Pi.module _ _ _
  let πQ : LocalTarget req →ₗ[SCoef p K] (∀ h : Fin B, Q h) :=
    { toFun := fun x h => Submodule.mkQ (LinearMap.range (localVolMap (reqB h) (zB h))) (eN x h)
      map_add' := fun x₁ x₂ => funext fun h => by
        rw [eN.map_add]
        exact (Submodule.mkQ (LinearMap.range (localVolMap (reqB h) (zB h)))).map_add (eN x₁ h) (eN x₂ h)
      map_smul' := fun s x => funext fun h => by
        rw [eN.map_smul]
        exact (Submodule.mkQ (LinearMap.range (localVolMap (reqB h) (zB h)))).map_smul s (eN x h) }
  have hπQ_surj : Function.Surjective πQ := fun q => by
    choose y hy using fun h : Fin B => Submodule.mkQ_surjective (LinearMap.range (localVolMap (reqB h) (zB h))) (q h)
    exact ⟨eN.symm y, funext fun h => by
      change Submodule.Quotient.mk (eN (eN.symm y) h) = q h
      rw [eN.apply_symm_apply]; exact hy h⟩
  have hπQ_ker : LinearMap.ker πQ = LinearMap.range (localVolMap req z) := by
    ext x
    rw [LinearMap.mem_ker]
    have h1 : πQ x = 0 ↔ ∀ h : Fin B, eN x h ∈ LinearMap.range (localVolMap (reqB h) (zB h)) := by
      constructor
      · intro hx h
        have hh := congrFun hx h
        exact (Submodule.Quotient.mk_eq_zero _).mp hh
      · intro hx; ext h
        exact (Submodule.Quotient.mk_eq_zero _).mpr (hx h)
    rw [h1, ← hrange_iff (eN x)]
    constructor
    · rintro ⟨c, hc⟩; exact ⟨c, eN.injective hc⟩
    · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
  let fQ_add : (LocalTarget req ⧸ LinearMap.range (localVolMap req z)) →+ (∀ h : Fin B, Q h) :=
    QuotientAddGroup.lift (LinearMap.range (localVolMap req z)).toAddSubgroup πQ.toAddMonoidHom
      (fun x hx => by
        rw [Submodule.mem_toAddSubgroup, ← hπQ_ker] at hx
        exact hx)
  let fQ : (LocalTarget req ⧸ LinearMap.range (localVolMap req z)) →ₗ[SCoef p K] (∀ h : Fin B, Q h) :=
    { toFun := fQ_add
      map_add' := fQ_add.map_add
      map_smul' := fun r q => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        exact πQ.map_smul r x }
  let eQ : (LocalTarget req ⧸ LinearMap.range (localVolMap req z)) ≃ₗ[SCoef p K] (∀ h : Fin B, Q h) :=
    LinearEquiv.ofBijective fQ
      ⟨fun q₁ q₂ hq => by
        obtain ⟨x₁, rfl⟩ := Submodule.mkQ_surjective _ q₁
        obtain ⟨x₂, rfl⟩ := Submodule.mkQ_surjective _ q₂
        have hπ : πQ x₁ = πQ x₂ := hq
        have hker : x₁ - x₂ ∈ LinearMap.ker πQ := by
          rw [LinearMap.mem_ker, map_sub, hπ]
          exact funext fun h => sub_self (πQ x₂ h)
        rw [hπQ_ker] at hker
        exact (Submodule.Quotient.eq _).mpr hker,
       fun q => by
        obtain ⟨x, rfl⟩ := hπQ_surj q
        exact ⟨Submodule.Quotient.mk x, rfl⟩⟩
  have hpiW := HasWittLen.pi_fintype (p := p) (K := K) Q
    (fun h : Fin B => localColengthVal (reqB h) (hIndB h) (zB h) (hzB h))
    (fun h : Fin B => localColengthVal_hasWittLen (reqB h) (hIndB h) (zB h) (hzB h))
  exact localColengthVal_eq_of_hasWittLen req hInd z hz (hpiW.congr eQ.symm)

/-- **`lem:B3 (c)` (Real-shift block separation, `eq:B6split`)**:
for any signed real shifts `d : Fin r → ℝ` whose successive block gaps satisfy
`d_k ≥ L_h + d_h` (weak inequality suffices by strictly decreasing perturbations + Lipschitz continuity!),
`localColength req d = ∑ h, localColength (reqB h) (d ∘ eB h)`. -/
theorem localColength_blockSplit {α : Type*} [Fintype α] {r B : ℕ}
    (req : LocalReq p K α r) (hInd : req.Indep)
    (blockOf : Fin r → Fin B) (reqBlock : α → Fin B)
    (hupper : ∀ (a : α) (j : Fin r), reqBlock a < blockOf j → req.row a j = 0)
    (rB : Fin B → ℕ) (eB : ∀ h : Fin B, Fin (rB h) ≃ {j : Fin r // blockOf j = h})
    (reqB : ∀ h : Fin B, LocalReq p K {a : α // reqBlock a = h} (rB h))
    (hreqB_def : ∀ (h : Fin B) (a : {a : α // reqBlock a = h}),
      (reqB h).slot a = req.slot a.1 ∧ (reqB h).order a = req.order a.1 ∧
      ∀ j : Fin (rB h), (reqB h).row a j = req.row a.1 (eB h j).1)
    (hIndB : ∀ h : Fin B, (reqB h).Indep)
    (d : Fin r → ℝ)
    (hgap : ∀ (k h : Fin B), k < h →
      ∀ (jk : Fin (rB k)),
        localColengthVal (reqB h) (hIndB h) (fun _ => 1) (fun _ => one_ne_zero) ≤
          d (eB k jk).1 - 0 ∧
        ∀ (jh : Fin (rB h)),
          localColengthVal (reqB h) (hIndB h) (fun _ => 1) (fun _ => one_ne_zero) +
            d (eB h jh).1 ≤ d (eB k jk).1)
    (hd : ∀ j, 0 ≤ d j) :
    localColength req hInd d =
      ∑ h : Fin B, localColength (reqB h) (hIndB h) (fun j => d (eB h j).1) := by
  -- For every `ε > 0`, perturb block `k` by `(B - k) * ε` (strictly decreasing in `k`),
  -- approximate each coordinate in `ValGroupV0` within `ε / 4`, apply `localColengthVal_blockSplit`,
  -- and let `ε → 0` via `localColength_lipschitz`!
  have htot_sum : (totalOrder req : ℝ) = ∑ h : Fin B, (totalOrder (reqB h) : ℝ) := by
    unfold totalOrder
    push_cast
    rw [← Finset.sum_fiberwise_of_maps_to (g := reqBlock) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_subtype (Finset.univ.filter fun a : α => reqBlock a = h)
      (p := fun a : α => reqBlock a = h) (fun _ => by simp)]
    exact Finset.sum_congr rfl fun a _ => by rw [(hreqB_def h a).2.1]
  have hclose : ∀ ε : ℝ, 0 < ε →
      |localColength req hInd d - ∑ h : Fin B, localColength (reqB h) (hIndB h) (fun j => d (eB h j).1)| ≤
        (2 * (totalOrder req : ℝ) * ((B : ℝ) + 1)) * ε := by
    intro ε hε
    -- For each `j`, pick `z j ∈ V0 p` with `d j + (B - (blockOf j).1) * ε < val (z j) < d j + (B - (blockOf j).1) * ε + ε / 2`.
    have hex_z : ∀ j : Fin r, ∃ z : V0 p, z ≠ 0 ∧
        d j + ((B - (blockOf j).1 : ℕ) : ℝ) * ε < (valDomainV0 p).val z ∧
        (valDomainV0 p).val z < d j + ((B - (blockOf j).1 : ℕ) : ℝ) * ε + ε / 2 := fun j => by
      have hnn : 0 ≤ d j + ((B - (blockOf j).1 : ℕ) : ℝ) * ε + ε / 4 :=
        add_nonneg (add_nonneg (hd j) (mul_nonneg (Nat.cast_nonneg _) hε.le)) (by linarith)
      obtain ⟨z, hz, hlb, hub⟩ := exists_valGroupV0_between (p := p) hnn
        (by linarith : d j + ((B - (blockOf j).1 : ℕ) : ℝ) * ε + ε / 4 <
          d j + ((B - (blockOf j).1 : ℕ) : ℝ) * ε + ε / 2)
      exact ⟨z, hz, by linarith, hub⟩
    choose z hz hz_lb hz_ub using hex_z
    -- Check `hgap` for `z`!
    have hz_gap : ∀ (k h : Fin B), k < h →
        ∀ (jk : Fin (rB k)),
          localColengthVal (reqB h) (hIndB h) (fun _ => 1) (fun _ => one_ne_zero) ≤
            (valDomainV0 p).val (z (eB k jk).1) ∧
          ∀ (jh : Fin (rB h)),
            localColengthVal (reqB h) (hIndB h) (fun _ => 1) (fun _ => one_ne_zero) +
              (valDomainV0 p).val (z (eB h jh).1) ≤ (valDomainV0 p).val (z (eB k jk).1) := by
      intro k h hkh jk
      have hbk : blockOf (eB k jk).1 = k := (eB k jk).2
      have hlbk := hz_lb (eB k jk).1
      rw [hbk] at hlbk
      constructor
      · have h1 := (hgap k h hkh jk).1
        have hnn : (0 : ℝ) ≤ ((B - k.1 : ℕ) : ℝ) * ε := by positivity
        linarith
      · intro jh
        have hbh : blockOf (eB h jh).1 = h := (eB h jh).2
        have hubh := hz_ub (eB h jh).1
        rw [hbh] at hubh
        have hnat : B - h.1 + 1 ≤ B - k.1 := by
          have hklt : k.1 < h.1 := hkh
          have hltB : h.1 < B := h.2
          omega
        have hcast : ((B - h.1 : ℕ) : ℝ) + 1 ≤ ((B - k.1 : ℕ) : ℝ) := by exact_mod_cast hnat
        have hstep : ((B - h.1 : ℕ) : ℝ) * ε + ε / 2 ≤ ((B - k.1 : ℕ) : ℝ) * ε := by nlinarith
        have h2 := (hgap k h hkh jk).2 jh
        linarith
    have hsplit := localColengthVal_blockSplit req hInd blockOf reqBlock hupper rB eB reqB hreqB_def hIndB z hz hz_gap
    have hdiff_j : ∀ j : Fin r, |(valDomainV0 p).val (z j) - d j| ≤ ((B : ℝ) + 1) * ε := fun j => by
      have h1 := hz_lb j; have h2 := hz_ub j
      have hle : ((B - (blockOf j).1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.sub_le B (blockOf j).1
      rw [abs_le]; constructor
      · have : (0 : ℝ) ≤ ((B - (blockOf j).1 : ℕ) : ℝ) * ε := by positivity
        nlinarith
      · nlinarith
    have hlip_all := localColength_lipschitz req hInd (fun j => (valDomainV0 p).val (z j)) d
      (δ := ((B : ℝ) + 1) * ε) hdiff_j
    rw [localColength_val req hInd z hz] at hlip_all
    have hlip_B : ∀ h : Fin B,
        |localColengthVal (reqB h) (hIndB h) (fun j => z (eB h j).1) (fun j => hz (eB h j).1) -
          localColength (reqB h) (hIndB h) (fun j => d (eB h j).1)| ≤
        (totalOrder (reqB h) : ℝ) * (((B : ℝ) + 1) * ε) := fun h => by
      rw [← localColength_val (reqB h) (hIndB h) (fun j => z (eB h j).1) (fun j => hz (eB h j).1)]
      exact localColength_lipschitz (reqB h) (hIndB h) _ _ fun j => hdiff_j (eB h j).1
    have htri : |localColength req hInd d - ∑ h : Fin B, localColength (reqB h) (hIndB h) (fun j => d (eB h j).1)| ≤
        |localColengthVal req hInd z hz - localColength req hInd d| +
        |∑ h : Fin B, (localColengthVal (reqB h) (hIndB h) (fun j => z (eB h j).1) (fun j => hz (eB h j).1) -
          localColength (reqB h) (hIndB h) (fun j => d (eB h j).1))| := by
      rw [Finset.sum_sub_distrib, ← hsplit]
      have heq : localColength req hInd d - ∑ h : Fin B, localColength (reqB h) (hIndB h) (fun j => d (eB h j).1) =
          -(localColengthVal req hInd z hz - localColength req hInd d) +
          (localColengthVal req hInd z hz - ∑ h : Fin B, localColength (reqB h) (hIndB h) (fun j => d (eB h j).1)) := by
        ring
      rw [heq]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    have hsum_abs : |∑ h : Fin B, (localColengthVal (reqB h) (hIndB h) (fun j => z (eB h j).1) (fun j => hz (eB h j).1) -
          localColength (reqB h) (hIndB h) (fun j => d (eB h j).1))| ≤
        (totalOrder req : ℝ) * (((B : ℝ) + 1) * ε) := by
      calc
        |∑ h : Fin B, _| ≤ ∑ h : Fin B, |localColengthVal (reqB h) (hIndB h) (fun j => z (eB h j).1) (fun j => hz (eB h j).1) -
            localColength (reqB h) (hIndB h) (fun j => d (eB h j).1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ h : Fin B, (totalOrder (reqB h) : ℝ) * (((B : ℝ) + 1) * ε) :=
            Finset.sum_le_sum fun h _ => hlip_B h
        _ = (totalOrder req : ℝ) * (((B : ℝ) + 1) * ε) := by rw [← Finset.sum_mul, ← htot_sum]
    linarith
  have habs0 : |localColength req hInd d - ∑ h : Fin B, localColength (reqB h) (hIndB h) (fun j => d (eB h j).1)| ≤ 0 := by
    by_contra hpos
    push Not at hpos
    let C : ℝ := 2 * (totalOrder req : ℝ) * ((B : ℝ) + 1) + 1
    have hC : 0 < C := by positivity
    let ε := |localColength req hInd d - ∑ h : Fin B, localColength (reqB h) (hIndB h) (fun j => d (eB h j).1)| / (2 * C)
    have hε : 0 < ε := div_pos hpos (by positivity)
    have h1 := hclose ε hε
    have h2 : 2 * (totalOrder req : ℝ) * ((B : ℝ) + 1) * ε < C * ε :=
      mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) hε
    have h3 : C * ε = |localColength req hInd d - ∑ h : Fin B, localColength (reqB h) (hIndB h) (fun j => d (eB h j).1)| / 2 := by
      dsimp only [ε]; field_simp
    linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs0)

end LocalVolumeProps

end TwoBand.Jets
