import TwoBand.Jets.TruncWittProps

/-!
# Scaling Law (`eq:B1scale`) and Jet Colength (`lem:B2trunc`)

This module proves:
- `wlen_zero_of_subsingleton`, `wlen_prod`, `wlen_pi_fin`, `wlen_free_fin`, `wlen_quot_add_sub`:
  basic additivity formulas for `wlen` on products, finite free modules `D^r`, and quotients.
- `atShiftOC`, `atShiftOC_surjective`, `wlen_of_oc_scale` (`eq:B1scale`): for any finitely
  presented torsion `OC p`-module `M` with `TruncWitt p L z`-action through `θ ∘ φ^s`,
  `M` is finitely presented over `TruncWitt p L z` and `wlen M = p^{-s} * vlen_{OC} M`.
- `wlen_jet_quot` (`lem:B2trunc` colength): under `p^s * val z ≤ n * log p` and `j + n - 1 ≤ L`,
  `S ⧸ ([z], ξ_τ^j)` is killed by `p^L`, finitely presented over `TruncWitt p L z`, and has
  `wlen (S ⧸ ([z], ξ_τ^j)) = j * val z`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Jets

open scoped Classical BigOperators TensorProduct OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith NumberField

section BasicWLen

variable {p : Nat.Primes} {L : ℕ} {z : V0 p}

local instance : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun hu => (Local.norm_p_lt_one p.val ℂ_[p]).ne (Local.isUnit_iff_norm.mp hu)⟩

lemma wlen_zero_of_subsingleton (hz : z ≠ 0) (hL : 1 ≤ L) {M : Type*}
    [AddCommGroup M] [Module (TruncWitt p L z) M] [Subsingleton M]
    (hM : IsFP (TruncWitt p L z) M) :
    wlen hz hL hM = 0 := by
  unfold wlen
  refine Finset.sum_eq_zero fun k _ => ?_
  unfold factorVLen
  rw [@ValDomain.vlen_eq_zero_iff_subsingleton (V0 p) _ _ (valDomainV0 p) _ _ (v0ModuleOfPKilled _ hL)]
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
  exact congrArg _ (Subsingleton.elim a b)

lemma isFP_self (R : Type*) [CommRing R] : IsFP R R :=
  isFP_of_equiv (isFP_free R 1) (LinearEquiv.funUnique (Fin 1) R R)

lemma isFP_prod {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (h₁ : IsFP R M₁) (h₂ : IsFP R M₂) : IsFP R (M₁ × M₂) :=
  isFP_of_exact h₁ h₂ (LinearMap.inl R M₁ M₂) (LinearMap.snd R M₁ M₂)
    LinearMap.inl_injective LinearMap.snd_surjective
    (by ext ⟨a, b⟩; simp [LinearMap.mem_range, LinearMap.mem_ker, eq_comm])

lemma wlen_prod (hz : z ≠ 0) (hL : 1 ≤ L) {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module (TruncWitt p L z) M₁]
    [AddCommGroup M₂] [Module (TruncWitt p L z) M₂]
    (h₁ : IsFP (TruncWitt p L z) M₁) (h₂ : IsFP (TruncWitt p L z) M₂) :
    wlen hz hL (isFP_prod h₁ h₂) = wlen hz hL h₁ + wlen hz hL h₂ :=
  wlen_add_of_exact hz hL h₁ (isFP_prod h₁ h₂) h₂
    (LinearMap.inl (TruncWitt p L z) M₁ M₂) (LinearMap.snd (TruncWitt p L z) M₁ M₂)
    LinearMap.inl_injective LinearMap.snd_surjective
    (by ext ⟨a, b⟩; simp [LinearMap.mem_range, LinearMap.mem_ker, eq_comm])

lemma isFP_pi_fin {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (M : Fin m → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
      (∀ i, IsFP R (M i)) → IsFP R ((i : Fin m) → M i)
  | 0, M, _, _, _ => by
    let e : (Fin 0 → R) ≃ₗ[R] ((i : Fin 0) → M i) :=
      { toFun := fun _ i => i.elim0
        invFun := fun _ i => i.elim0
        left_inv := fun _ => funext fun i => i.elim0
        right_inv := fun _ => funext fun i => i.elim0
        map_add' := fun _ _ => funext fun i => i.elim0
        map_smul' := fun _ _ => funext fun i => i.elim0 }
    exact isFP_of_equiv (isFP_free R 0) e
  | m + 1, M, _, _, hM => by
    let e : (M 0 × ((i : Fin m) → M i.succ)) ≃ₗ[R] ((i : Fin (m + 1)) → M i) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun ⟨a, f⟩ => Prod.ext rfl (funext fun i => rfl)
        right_inv := fun f => funext fun i => Fin.cases rfl (fun _ => rfl) i
        map_add' := fun p q => funext fun i => Fin.cases rfl (fun _ => rfl) i
        map_smul' := fun r p => funext fun i => Fin.cases rfl (fun _ => rfl) i }
    exact isFP_of_equiv (isFP_prod (hM 0) (isFP_pi_fin (fun i => M i.succ) (fun i => hM i.succ))) e

lemma wlen_pi_fin (hz : z ≠ 0) (hL : 1 ≤ L) :
    ∀ {m : ℕ} (M : Fin m → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module (TruncWitt p L z) (M i)]
      (hM : ∀ i, IsFP (TruncWitt p L z) (M i)),
      wlen hz hL (isFP_pi_fin M hM) = ∑ i : Fin m, wlen hz hL (hM i)
  | 0, M, _, _, hM => by
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact wlen_zero_of_subsingleton hz hL (isFP_pi_fin M hM)
  | m + 1, M, _, _, hM => by
    let e : (M 0 × ((i : Fin m) → M i.succ)) ≃ₗ[TruncWitt p L z] ((i : Fin (m + 1)) → M i) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun ⟨a, f⟩ => Prod.ext rfl (funext fun i => rfl)
        right_inv := fun f => funext fun i => Fin.cases rfl (fun _ => rfl) i
        map_add' := fun p q => funext fun i => Fin.cases rfl (fun _ => rfl) i
        map_smul' := fun r p => funext fun i => Fin.cases rfl (fun _ => rfl) i }
    have hsub := isFP_pi_fin (fun i => M i.succ) (fun i => hM i.succ)
    have hprod := isFP_prod (hM 0) hsub
    rw [← wlen_congr hz hL hprod (isFP_pi_fin M hM) e, wlen_prod hz hL (hM 0) hsub,
      wlen_pi_fin hz hL (fun i => M i.succ) (fun i => hM i.succ), Fin.sum_univ_succ]

lemma wlen_free_fin (hz : z ≠ 0) (hL : 1 ≤ L) (r : ℕ) :
    wlen hz hL (isFP_free (TruncWitt p L z) r) = (r : ℝ) * (L : ℝ) * (valDomainV0 p).val z := by
  have h1 : wlen hz hL (isFP_free (TruncWitt p L z) r) =
      wlen hz hL (isFP_pi_fin (fun _ : Fin r => TruncWitt p L z) fun _ => isFP_self _) :=
    wlen_congr hz hL _ _ (LinearEquiv.refl _ _)
  rw [h1, wlen_pi_fin hz hL (fun _ : Fin r => TruncWitt p L z) (fun _ => isFP_self _)]
  simp only [wlen_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

lemma wlen_quot_add_sub (hz : z ≠ 0) (hL : 1 ≤ L) {M : Type*}
    [AddCommGroup M] [Module (TruncWitt p L z) M]
    (hM : IsFP (TruncWitt p L z) M) (U : Submodule (TruncWitt p L z) M) (hU : U.FG) :
    wlen hz hL hM =
      wlen hz hL ((isCoherent_of_isFP (isCoherent_truncWitt p hz L) hM).2 U hU) +
      wlen hz hL (isFP_quot_of_fg hM hU) :=
  wlen_add_of_exact hz hL _ hM _ U.subtype U.mkQ Subtype.val_injective (Submodule.mkQ_surjective U)
    (by rw [Submodule.range_subtype, Submodule.ker_mkQ])

end BasicWLen

/-! ## Scaling law `wlen M = p^{-s} * vlen_{OC} M` (`eq:B1scale`) -/

section OCScale

variable (p : Nat.Primes)

local instance : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun hu => (Local.norm_p_lt_one p.val ℂ_[p]).ne (Local.isUnit_iff_norm.mp hu)⟩

/-- `θ ∘ φ^s : Ainf p →+* OC p`, the `OC p`-valued shifted Fontaine evaluation. -/
def atShiftOC (s : ℕ) : Ainf p →+* OC p :=
  (WittVector.fontaineTheta (OC p) p).comp ((fontaineModel p).frob s).toRingHom

lemma coe_atShiftOC (s : ℕ) (a : Ainf p) :
    ((atShiftOC p s a : OC p) : ℂ_[p]) = (fontaineModel p).atShift s a := rfl

lemma atShiftOC_teich (s : ℕ) (u : V0 p) :
    ((atShiftOC p s (WittVector.teichmuller p u) : OC p) : ℂ_[p]) =
      ((u.untilt : ℂ_[p]) ^ (p.val ^ s)) := by
  rw [coe_atShiftOC, (fontaineModel p).atShift_T s ⟨u, rfl⟩]
  change (ainfTheta p (WittVector.teichmuller p u)) ^ (p.val ^ s) = _
  rw [ainfTheta_teich]

lemma atShiftOC_surjective_teich (s : ℕ) (y : OC p) :
    ∃ u : V0 p, atShiftOC p s (WittVector.teichmuller p u) = y := by
  have hmem : (fontaineModel p).br s (y : ℂ_[p]) ∈ (fontaineModel p).T :=
    (fontaineModel p).br_mem s _
  obtain ⟨u, hu⟩ := hmem
  refine ⟨u, Subtype.ext ?_⟩
  rw [coe_atShiftOC, hu]
  exact (fontaineModel p).br_spec s y.property

lemma val_v0_of_atShiftOC_teich {s : ℕ} {u : V0 p} {y : OC p} (hy : y ≠ 0)
    (h : atShiftOC p s (WittVector.teichmuller p u) = y) :
    u ≠ 0 ∧ (valDomainV0 p).val u = ((p.val : ℝ) ^ s)⁻¹ * (valDomainOC p).val y := by
  have hcoe : ((u.untilt : ℂ_[p]) ^ (p.val ^ s)) = (y : ℂ_[p]) := by
    rw [← atShiftOC_teich p s u, h]
  have hu : u ≠ 0 := by
    intro h0
    subst h0
    have h0u : ((0 : V0 p).untilt : ℂ_[p]) = 0 := by
      have : (0 : V0 p).untilt = 0 := by
        rw [← WittVector.fontaineTheta_teichmuller, WittVector.teichmuller_zero, map_zero]
      simp [this]
    rw [h0u, zero_pow (pow_ne_zero s p.prop.ne_zero)] at hcoe
    exact hy (Subtype.ext hcoe.symm)
  refine ⟨hu, ?_⟩
  have hnorm : ‖(u.untilt : ℂ_[p])‖ ^ (p.val ^ s) = ‖(y : ℂ_[p])‖ := by
    rw [← norm_pow, hcoe]
  have hlog := congrArg Real.log hnorm
  rw [Real.log_pow] at hlog
  simp only [valDomainV0, valDomainOC, hu, hy, ↓reduceIte]
  have hps : ((p.val : ℝ) ^ s) ≠ 0 := pow_ne_zero s (by exact_mod_cast p.prop.ne_zero)
  have hlog' : ((p.val : ℝ) ^ s) * Real.log ‖(u.untilt : ℂ_[p])‖ = Real.log ‖(y : ℂ_[p])‖ := by
    simpa [Nat.cast_pow] using hlog
  field_simp [hps]
  linarith

set_option warn.classDefReducibility false in
/-- Build a `TruncWitt p L z`-module structure on an `OC p`-module annihilated by `p^L` and
`atShiftOC p s [z]`. -/
def truncWittModuleOfOC {L : ℕ} {z : V0 p} (s : ℕ) {M : Type*}
    [AddCommGroup M] [Module (OC p) M]
    (hpL : ∀ m : M, (p.val : OC p) ^ L • m = 0)
    (hzM : ∀ m : M, atShiftOC p s (WittVector.teichmuller p z) • m = 0) :
    Module (TruncWitt p L z) M := by
  let f : Ainf p →+* Module.End ℤ M := (smulEndRingHom (OC p) M).comp (atShiftOC p s)
  have hker : truncIdeal p L z ≤ RingHom.ker f := by
    rw [truncIdeal, Ideal.span_le]
    intro a ha
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases ha with rfl | rfl
    · ext m; change (atShiftOC p s ((p.val : Ainf p) ^ L)) • m = 0
      rw [map_pow, map_natCast]; exact hpL m
    · ext m; change atShiftOC p s (WittVector.teichmuller p z) • m = 0
      exact hzM m
  exact Module.compHom M (Ideal.Quotient.lift (truncIdeal p L z) f hker)

lemma truncWittModuleOfOC_smul {L : ℕ} {z : V0 p} (s : ℕ) {M : Type*}
    [AddCommGroup M] [Module (OC p) M]
    (hpL : ∀ m : M, (p.val : OC p) ^ L • m = 0)
    (hzM : ∀ m : M, atShiftOC p s (WittVector.teichmuller p z) • m = 0)
    (a : Ainf p) (m : M) :
    let : Module (TruncWitt p L z) M := truncWittModuleOfOC p s hpL hzM
    Ideal.Quotient.mk (truncIdeal p L z) a • m = atShiftOC p s a • m := rfl

private def v0EquivOfTruncEquiv {L : ℕ} {z : V0 p} {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module (TruncWitt p L z) M₁]
    [AddCommGroup M₂] [Module (TruncWitt p L z) M₂]
    {hp₁ : ∀ m : M₁, (p.val : TruncWitt p L z) • m = 0}
    {hp₂ : ∀ m : M₂, (p.val : TruncWitt p L z) • m = 0}
    (hL : 1 ≤ L) (e : M₁ ≃ₗ[TruncWitt p L z] M₂) :
    @LinearEquiv (V0 p) (V0 p) _ _ (RingHom.id _) (RingHom.id _) _ _ M₁ M₂ _ _
      (v0ModuleOfPKilled hp₁ hL) (v0ModuleOfPKilled hp₂ hL) := by
  letI : Module (V0 p) M₁ := v0ModuleOfPKilled hp₁ hL
  letI : Module (V0 p) M₂ := v0ModuleOfPKilled hp₂ hL
  exact
    { toFun := e
      invFun := e.symm
      left_inv := e.symm_apply_apply
      right_inv := e.apply_symm_apply
      map_add' := e.map_add
      map_smul' := fun r x => by
        change e (r • x) = r • e x
        rw [v0ModuleOfPKilled_smul hp₁ hL r x, v0ModuleOfPKilled_smul hp₂ hL r (e x), e.map_smul] }

/-- Step 1 of `eq:B1scale`: a `p`-killed cyclic `OC p`-module `OC p ⧸ (b)` (`b ≠ 0`, `b ∣ p`,
`b ∣ atShiftOC p s [z]`) is finitely presented over `TruncWitt p L z` with
`wlen = p^{-s} * val_{OC}(b)`. -/
private lemma wlen_of_oc_cyclic_pKilled {L : ℕ} {z : V0 p} (hz : z ≠ 0) (hL : 1 ≤ L) (s : ℕ)
    {b : OC p} (hb : b ≠ 0) (hbp : b ∣ (p.val : OC p))
    (hbz : b ∣ atShiftOC p s (WittVector.teichmuller p z)) :
    let Q := OC p ⧸ Ideal.span {b}
    have hpQ : ∀ q : Q, (p.val : OC p) • q = 0 := fun q => by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      change Submodule.Quotient.mk ((p.val : OC p) * x) = 0
      rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      exact dvd_mul_of_dvd_left hbp x
    have hpLQ : ∀ q : Q, (p.val : OC p) ^ L • q = 0 := fun q => by
      rw [show L = 1 + (L - 1) by omega, pow_add, pow_one, mul_comm, mul_smul, hpQ, smul_zero]
    have hzQ : ∀ q : Q, atShiftOC p s (WittVector.teichmuller p z) • q = 0 := fun q => by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      change Submodule.Quotient.mk (atShiftOC p s (WittVector.teichmuller p z) * x) = 0
      rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      exact dvd_mul_of_dvd_left hbz x
    let : Module (TruncWitt p L z) Q := truncWittModuleOfOC p s hpLQ hzQ
    ∃ hFP : IsFP (TruncWitt p L z) Q,
      wlen hz hL hFP = ((p.val : ℝ) ^ s)⁻¹ * (valDomainOC p).val b := by
  intro Q hpQ hpLQ hzQ
  let : Module (TruncWitt p L z) Q := truncWittModuleOfOC p s hpLQ hzQ
  obtain ⟨u₀, hu₀⟩ := atShiftOC_surjective_teich p s b
  obtain ⟨hu₀_ne, hval_u₀⟩ := val_v0_of_atShiftOC_teich p hb hu₀
  have hpD : ∀ q : Q, (p.val : TruncWitt p L z) • q = 0 := fun q => by
    change Ideal.Quotient.mk (truncIdeal p L z) (p.val : Ainf p) • q = 0
    rw [truncWittModuleOfOC_smul, map_natCast]
    exact hpQ q
  -- Surjective `TruncWitt p L z`-linear map `ψ : TruncWitt p L z → Q`, `r ↦ r • mk 1`.
  let ψ : TruncWitt p L z →ₗ[TruncWitt p L z] Q :=
    LinearMap.toSpanSingleton (TruncWitt p L z) Q (Submodule.Quotient.mk (1 : OC p))
  have hψ_surj : Function.Surjective ψ := by
    intro q
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨u, hu⟩ := atShiftOC_surjective_teich p s y
    refine ⟨Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p u), ?_⟩
    change Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p u) •
      (Submodule.Quotient.mk (1 : OC p) : Q) = Submodule.Quotient.mk y
    rw [truncWittModuleOfOC_smul, hu]
    change Submodule.Quotient.mk (y * 1) = Submodule.Quotient.mk y
    rw [mul_one]
  -- Kernel of `ψ` is generated by the two elements `p` and `mk [u₀]`, hence FG!
  have hψ_ker : LinearMap.ker ψ =
      Ideal.span {(p.val : TruncWitt p L z),
        Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p u₀)} := by
    ext r
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk (truncIdeal p L z) a • (Submodule.Quotient.mk (1 : OC p) : Q) = 0 ↔ _
    rw [truncWittModuleOfOC_smul]
    change Submodule.Quotient.mk (atShiftOC p s a * 1) = (0 : Q) ↔ _
    rw [mul_one, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    -- Write `a = [constantCoeff a] + p * c`.
    let u := WittVector.constantCoeff a
    have hdiff_p : (p.val : Ainf p) ∣ a - WittVector.teichmuller p u :=
      (p_dvd_iff_constantCoeff_eq_zero p _).mpr (by rw [map_sub, constantCoeff_teichmuller, sub_self])
    obtain ⟨c, hc⟩ := hdiff_p
    have ha_eq : a = WittVector.teichmuller p u + (p.val : Ainf p) * c := by linear_combination hc
    have hb_iff : b ∣ atShiftOC p s a ↔ u₀ ∣ u := by
      have hat : atShiftOC p s a = atShiftOC p s (WittVector.teichmuller p u) + (p.val : OC p) * atShiftOC p s c := by
        rw [ha_eq, map_add, map_mul, map_natCast]
      have h1 : b ∣ atShiftOC p s a ↔ b ∣ atShiftOC p s (WittVector.teichmuller p u) := by
        rw [hat]
        exact dvd_add_left (dvd_mul_of_dvd_left hbp _)
      rw [h1, Local.dvd_iff_norm_le]
      change ‖((atShiftOC p s (WittVector.teichmuller p u) : OC p) : ℂ_[p])‖ ≤ ‖(b : ℂ_[p])‖ ↔ u₀ ∣ u
      rw [atShiftOC_teich, ← hu₀, atShiftOC_teich, norm_pow, norm_pow]
      constructor
      · intro hle
        exact v0_dvd_of_untilt p (le_of_pow_le_pow_left₀ (pow_ne_zero s p.prop.ne_zero)
          (norm_nonneg _) hle)
      · rintro ⟨w, hw⟩
        have hnorm_w : ‖(w.untilt : ℂ_[p])‖ ≤ 1 := w.untilt.property
        have hmul_u : (u.untilt : ℂ_[p]) = (u₀.untilt : ℂ_[p]) * (w.untilt : ℂ_[p]) := by
          rw [hw]; exact congrArg Subtype.val (map_mul PreTilt.untilt u₀ w)
        rw [hmul_u, norm_mul]
        exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_le_of_le_one_right (norm_nonneg _) hnorm_w) _
    rw [hb_iff]
    constructor
    · rintro ⟨w, hw⟩
      have hmk : Ideal.Quotient.mk (truncIdeal p L z) a =
          Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p w) *
            Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p u₀) +
          Ideal.Quotient.mk (truncIdeal p L z) c * (p.val : TruncWitt p L z) := by
        rw [ha_eq, hw, map_mul, map_add, map_mul, map_mul, map_natCast]; ring
      rw [hmk]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    · intro hmem
      rw [Ideal.mem_span_pair] at hmem
      obtain ⟨r₁, r₂, hr⟩ := hmem
      obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective r₁
      obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective r₂
      have hsub_mem : a₁ * (p.val : Ainf p) + a₂ * WittVector.teichmuller p u₀ - a ∈ truncIdeal p L z :=
        Ideal.Quotient.eq.mp (by
          simpa only [map_add, map_mul, map_natCast] using hr)
      rw [truncIdeal, Ideal.mem_span_pair] at hsub_mem
      obtain ⟨t₁, t₂, ht⟩ := hsub_mem
      -- Apply `atShiftOC p s` to `a = a₁*p + a₂*[u₀] - t₁*p^L - t₂*[z]`!
      have hdiv : b ∣ atShiftOC p s a := by
        have ha_from : a = a₁ * (p.val : Ainf p) + a₂ * WittVector.teichmuller p u₀ -
            (t₁ * (p.val : Ainf p) ^ L + t₂ * WittVector.teichmuller p z) := by linear_combination ht
        rw [ha_from, map_sub, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_pow,
          map_natCast, hu₀]
        refine dvd_sub (dvd_add (dvd_mul_of_dvd_right hbp _) (dvd_mul_left b _))
          (dvd_add (dvd_mul_of_dvd_right (hbp.trans (dvd_pow_self _ (by omega))) _)
            (dvd_mul_of_dvd_right hbz _))
      exact hb_iff.mp hdiv
  have hFP : IsFP (TruncWitt p L z) Q := by
    have hker_fg : (LinearMap.ker ψ).FG := by
      rw [hψ_ker]
      refine ⟨{(p.val : TruncWitt p L z),
        Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p u₀)}, ?_⟩
      simp [Finset.coe_insert, Finset.coe_singleton]
    have e := LinearMap.quotKerEquivOfSurjective ψ hψ_surj
    exact isFP_of_equiv (isFP_quot_of_fg (isFP_self _) hker_fg) e
  refine ⟨hFP, ?_⟩
  -- Compute `wlen`: since `p • Q = 0`, use the 1-step filtration `0 ≤ ⊤`!
  let N : Fin 2 → Submodule (TruncWitt p L z) Q := ![⊥, ⊤]
  have hNtop_fg : (⊤ : Submodule (TruncWitt p L z) Q).FG :=
    (isCoherent_of_isFP (isCoherent_truncWitt p hz L) hFP).1.fg_top
  have hsum := wlen_eq_sum_filtration hz hL hFP 1 N rfl rfl
    (fun i => by fin_cases i; exact bot_le)
    (fun i => by fin_cases i; exact Submodule.fg_bot; exact hNtop_fg)
    (fun i x _ => by fin_cases i; exact (Submodule.mem_bot _).mpr (hpD x))
  rw [hsum, Fin.sum_univ_one]
  -- Now `factorVLen ⊤ ⊥ = (valDomainV0 p).vlen (⊤ ⧸ ⊥) = (valDomainV0 p).val u₀`!
  unfold factorVLen
  let : Module (V0 p) Q := v0ModuleOfPKilled hpD hL
  -- Define `V0 p`-linear surjection `φ : V0 p →ₗ[V0 p] Q`, `u ↦ u • mk 1`.
  let φ : V0 p →ₗ[V0 p] Q :=
    LinearMap.toSpanSingleton (V0 p) Q (Submodule.Quotient.mk (1 : OC p))
  have hφ_surj : Function.Surjective φ := by
    intro q
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨u, hu⟩ := atShiftOC_surjective_teich p s y
    refine ⟨u, ?_⟩
    change u • (Submodule.Quotient.mk (1 : OC p) : Q) = Submodule.Quotient.mk y
    rw [v0ModuleOfPKilled_smul hpD hL, truncWittModuleOfOC_smul, hu]
    change Submodule.Quotient.mk (y * 1) = Submodule.Quotient.mk y
    rw [mul_one]
  have hφ_ker : LinearMap.ker φ = Ideal.span {u₀} := by
    ext u
    rw [LinearMap.mem_ker, Ideal.mem_span_singleton]
    change u • (Submodule.Quotient.mk (1 : OC p) : Q) = 0 ↔ u₀ ∣ u
    rw [v0ModuleOfPKilled_smul hpD hL, truncWittModuleOfOC_smul]
    change Submodule.Quotient.mk (atShiftOC p s (WittVector.teichmuller p u) * 1) = (0 : Q) ↔ _
    rw [mul_one, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, Local.dvd_iff_norm_le]
    change ‖((atShiftOC p s (WittVector.teichmuller p u) : OC p) : ℂ_[p])‖ ≤ ‖(b : ℂ_[p])‖ ↔ u₀ ∣ u
    rw [atShiftOC_teich, ← hu₀, atShiftOC_teich, norm_pow, norm_pow]
    constructor
    · intro hle
      exact v0_dvd_of_untilt p (le_of_pow_le_pow_left₀ (pow_ne_zero s p.prop.ne_zero)
        (norm_nonneg _) hle)
    · rintro ⟨w, rfl⟩
      have hnorm_w : ‖(w.untilt : ℂ_[p])‖ ≤ 1 := w.untilt.property
      have hmul_u : ((u₀ * w).untilt : ℂ_[p]) = (u₀.untilt : ℂ_[p]) * (w.untilt : ℂ_[p]) :=
        congrArg Subtype.val (map_mul PreTilt.untilt u₀ w)
      rw [hmul_u, norm_mul]
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_le_of_le_one_right (norm_nonneg _) hnorm_w) _
  let eV0 : (V0 p ⧸ Ideal.span {u₀}) ≃ₗ[V0 p] Q :=
    (Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans (LinearMap.quotKerEquivOfSurjective φ hφ_surj)
  -- Identify `N 1 ⧸ (N 0).comap (N 1).subtype` with `Q` over `V0 p`.
  have hcomap_bot : (N (0 : Fin 1).castSucc).comap (N (0 : Fin 1).succ).subtype = ⊥ := by
    ext ⟨x, hx⟩
    change x ∈ N 0 ↔ (⟨x, hx⟩ : N 1) = 0
    exact ⟨fun h => Subtype.ext ((Submodule.mem_bot _).mp h),
      fun h => (Submodule.mem_bot _).mpr (congrArg Subtype.val h)⟩
  let eTop : ((N (0 : Fin 1).succ) ⧸ (N (0 : Fin 1).castSucc).comap (N (0 : Fin 1).succ).subtype) ≃ₗ[TruncWitt p L z] Q :=
    (Submodule.quotEquivOfEq _ _ hcomap_bot).trans
      ((Submodule.quotEquivOfEqBot _ rfl).trans Submodule.topEquiv)
  have hQtop_pk : ∀ q : (N (0 : Fin 1).succ) ⧸ (N (0 : Fin 1).castSucc).comap (N (0 : Fin 1).succ).subtype,
      (p.val : TruncWitt p L z) • q = 0 := by
    intro q
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact (Submodule.mem_bot (TruncWitt p L z)).mpr (hpD a.1)
  let : Module (V0 p) ((N (0 : Fin 1).succ) ⧸ (N (0 : Fin 1).castSucc).comap (N (0 : Fin 1).succ).subtype) :=
    v0ModuleOfPKilled hQtop_pk hL
  let eTopV0 := v0EquivOfTruncEquiv p (L := L) (z := z) (hp₁ := hQtop_pk) (hp₂ := hpD) hL eTop
  have hcyc : ValDomain.IsFPTorsion (V0 p) (V0 p ⧸ Ideal.span {u₀}) :=
    ValDomain.isFPTorsion_cyclic hu₀_ne
  dsimp only
  refine Eq.trans (@ValDomain.vlen_congr (V0 p) _ _ (valDomainV0 p) _ _ _ (v0ModuleOfPKilled hQtop_pk hL)
    _ _ _ hcyc (eTopV0.trans eV0.symm)) ?_
  rw [(valDomainV0 p).vlen_cyclic hu₀_ne, hval_u₀]

/-- Step 2 of `eq:B1scale`: any cyclic `OC p`-module `OC p ⧸ (a)` with `a ∣ p^k` and
`a ∣ atShiftOC p s [z]` (`k ≤ L`) is `IsFP` over `TruncWitt p L z` with `wlen = p^{-s} * val_{OC} a`. -/
private lemma wlen_of_oc_cyclic {L : ℕ} {z : V0 p} (hz : z ≠ 0) (hL : 1 ≤ L) (s : ℕ) :
    ∀ (k : ℕ) (hkL : k ≤ L) {a : OC p}, a ≠ 0 → ∀ (hak : a ∣ (p.val : OC p) ^ k)
      (haz : a ∣ atShiftOC p s (WittVector.teichmuller p z)),
      let Q := OC p ⧸ Ideal.span {a}
      have hpLQ : ∀ q : Q, (p.val : OC p) ^ L • q = 0 := fun q => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        change Submodule.Quotient.mk ((p.val : OC p) ^ L * x) = 0
        rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
        exact dvd_mul_of_dvd_left (hak.trans (pow_dvd_pow _ hkL)) x
      have hzQ : ∀ q : Q, atShiftOC p s (WittVector.teichmuller p z) • q = 0 := fun q => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        change Submodule.Quotient.mk (atShiftOC p s (WittVector.teichmuller p z) * x) = 0
        rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
        exact dvd_mul_of_dvd_left haz x
      let : Module (TruncWitt p L z) Q := truncWittModuleOfOC p s hpLQ hzQ
      ∃ hFP : IsFP (TruncWitt p L z) Q,
        wlen hz hL hFP = ((p.val : ℝ) ^ s)⁻¹ * (valDomainOC p).val a
  | 0, _, a, ha, ha0, haz => by
    intro Q hpLQ hzQ
    let : Module (TruncWitt p L z) Q := truncWittModuleOfOC p s hpLQ hzQ
    have hau : IsUnit a := isUnit_of_dvd_one (by simpa using ha0)
    have : Subsingleton Q := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
      change Submodule.Quotient.mk u = Submodule.Quotient.mk v
      rw [Submodule.Quotient.eq, Ideal.mem_span_singleton]
      exact hau.dvd
    have hFP : IsFP (TruncWitt p L z) Q := by
      let e : (Fin 0 → TruncWitt p L z) ≃ₗ[TruncWitt p L z] Q :=
        { toFun := fun _ => 0, invFun := fun _ i => i.elim0
          left_inv := fun _ => funext fun i => i.elim0
          right_inv := fun q => Subsingleton.elim 0 q
          map_add' := fun _ _ => (add_zero 0).symm
          map_smul' := fun _ _ => (smul_zero _).symm }
      exact isFP_of_equiv (isFP_free _ 0) e
    refine ⟨hFP, ?_⟩
    rw [wlen_zero_of_subsingleton hz hL hFP]
    obtain ⟨b, hab⟩ := hau.exists_right_inv
    have hbne : b ≠ 0 := fun h0 => by rw [h0, mul_zero] at hab; exact zero_ne_one hab
    have hadd := (valDomainOC p).val_mul ha hbne
    rw [hab, (valDomainOC p).val_one] at hadd
    have hv0 : (valDomainOC p).val a = 0 := by
      linarith [(valDomainOC p).val_nonneg a, (valDomainOC p).val_nonneg b]
    rw [hv0, mul_zero]
  | k + 1, hkL, a, ha, hak, haz => by
    intro Q hpLQ hzQ
    let : Module (TruncWitt p L z) Q := truncWittModuleOfOC p s hpLQ hzQ
    -- In the valuation domain `OC p`, either `a ∣ p` (done by Step 1!) or `p ∣ a`!
    rcases (valDomainOC p).dvd_total a (p.val : OC p) with hap | hpa
    · exact wlen_of_oc_cyclic_pKilled p hz hL s ha hap haz
    · obtain ⟨a', ha'⟩ := hpa
      have hp_ne : (p.val : OC p) ≠ 0 := by
        intro h0
        have := congrArg (fun x : OC p => (x : ℂ_[p])) h0
        exact (norm_ne_zero_iff.mp (Fontaine.normP_pos p).ne') (by simpa using this)
      have ha'_ne : a' ≠ 0 := fun h0 => ha (by rw [ha', h0, mul_zero])
      have ha'_k : a' ∣ (p.val : OC p) ^ k := by
        obtain ⟨c, hc⟩ := hak
        rw [pow_succ', ha', mul_assoc] at hc
        exact ⟨c, mul_left_cancel₀ hp_ne hc⟩
      have ha'_z : a' ∣ atShiftOC p s (WittVector.teichmuller p z) := (dvd_mul_left a' _).trans (ha' ▸ haz)
      have hp_z : (p.val : OC p) ∣ atShiftOC p s (WittVector.teichmuller p z) := (dvd_mul_right _ a').trans (ha' ▸ haz)
      -- SES `0 → OC/(a') --(*p)--> OC/(a) → OC/(p) → 0` over `TruncWitt p L z`.
      let Q₁ := OC p ⧸ Ideal.span {a'}
      let Q₃ := OC p ⧸ Ideal.span {(p.val : OC p)}
      have hpLQ₁ : ∀ q : Q₁, (p.val : OC p) ^ L • q = 0 := fun q => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        change Submodule.Quotient.mk ((p.val : OC p) ^ L * x) = 0
        rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
        exact dvd_mul_of_dvd_left (ha'_k.trans (pow_dvd_pow _ (Nat.le_of_succ_le hkL))) x
      have hzQ₁ : ∀ q : Q₁, atShiftOC p s (WittVector.teichmuller p z) • q = 0 := fun q => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        change Submodule.Quotient.mk (atShiftOC p s (WittVector.teichmuller p z) * x) = 0
        rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
        exact dvd_mul_of_dvd_left ha'_z x
      have hpQ₃ : ∀ q : Q₃, (p.val : OC p) • q = 0 := fun q => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        change Submodule.Quotient.mk ((p.val : OC p) * x) = 0
        rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
        exact dvd_mul_right _ _
      have hpLQ₃ : ∀ q : Q₃, (p.val : OC p) ^ L • q = 0 := fun q => by
        rw [show L = 1 + (L - 1) by omega, pow_add, pow_one, mul_comm, mul_smul, hpQ₃, smul_zero]
      have hzQ₃ : ∀ q : Q₃, atShiftOC p s (WittVector.teichmuller p z) • q = 0 := fun q => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        change Submodule.Quotient.mk (atShiftOC p s (WittVector.teichmuller p z) * x) = 0
        rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
        exact dvd_mul_of_dvd_left hp_z x
      let : Module (TruncWitt p L z) Q₁ := truncWittModuleOfOC p s hpLQ₁ hzQ₁
      let : Module (TruncWitt p L z) Q₃ := truncWittModuleOfOC p s hpLQ₃ hzQ₃
      obtain ⟨hFP₁, hlen₁⟩ := wlen_of_oc_cyclic hz hL s k (Nat.le_of_succ_le hkL) ha'_ne ha'_k ha'_z
      obtain ⟨hFP₃, hlen₃⟩ := wlen_of_oc_cyclic_pKilled p hz hL s hp_ne dvd_rfl hp_z
      -- Maps `ι : Q₁ →ₗ Q` (mult by `p`) and `π : Q →ₗ Q₃` (canonical factor).
      let ιOC : Q₁ →ₗ[OC p] Q :=
        Submodule.mapQ (Ideal.span {a'}) (Ideal.span {a}) (LinearMap.lsmul (OC p) (OC p) (p.val : OC p))
          (fun x hx => by
            rw [Ideal.mem_span_singleton] at hx
            rw [Submodule.mem_comap, LinearMap.lsmul_apply, smul_eq_mul, Ideal.mem_span_singleton]
            obtain ⟨c, rfl⟩ := hx
            exact ⟨c, by rw [ha']; ring⟩)
      let πOC : Q →ₗ[OC p] Q₃ :=
        Submodule.factor (Ideal.span_singleton_le_span_singleton.mpr (by rw [ha']; exact dvd_mul_right _ _))
      let liftMap : ∀ {N₁ N₂ : Type} [AddCommGroup N₁] [Module (OC p) N₁]
          [AddCommGroup N₂] [Module (OC p) N₂]
          (h1p : ∀ x : N₁, (p.val : OC p) ^ L • x = 0) (h1z : ∀ x : N₁, atShiftOC p s (WittVector.teichmuller p z) • x = 0)
          (h2p : ∀ x : N₂, (p.val : OC p) ^ L • x = 0) (h2z : ∀ x : N₂, atShiftOC p s (WittVector.teichmuller p z) • x = 0)
          (f : N₁ →ₗ[OC p] N₂),
          @LinearMap (TruncWitt p L z) (TruncWitt p L z) _ _ (RingHom.id _) N₁ N₂ _ _
            (truncWittModuleOfOC p s h1p h1z) (truncWittModuleOfOC p s h2p h2z) :=
        fun h1p h1z h2p h2z f => by
          letI : Module (TruncWitt p L z) _ := truncWittModuleOfOC p s h1p h1z
          letI : Module (TruncWitt p L z) _ := truncWittModuleOfOC p s h2p h2z
          refine { toFun := f, map_add' := f.map_add, map_smul' := fun r x => ?_ }
          obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective r
          change f (Ideal.Quotient.mk (truncIdeal p L z) u • x) =
            Ideal.Quotient.mk (truncIdeal p L z) u • f x
          rw [truncWittModuleOfOC_smul, truncWittModuleOfOC_smul, f.map_smul]
      let ι : Q₁ →ₗ[TruncWitt p L z] Q := liftMap hpLQ₁ hzQ₁ hpLQ hzQ ιOC
      let π : Q →ₗ[TruncWitt p L z] Q₃ := liftMap hpLQ hzQ hpLQ₃ hzQ₃ πOC
      have hinj : Function.Injective ι := by
        intro x y hxy
        obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ x
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
        change Submodule.Quotient.mk ((p.val : OC p) * u) =
          Submodule.Quotient.mk ((p.val : OC p) * v) at hxy
        rw [Submodule.Quotient.eq, Ideal.mem_span_singleton] at hxy
        change Submodule.Quotient.mk u = Submodule.Quotient.mk v
        rw [Submodule.Quotient.eq, Ideal.mem_span_singleton]
        obtain ⟨c, hc⟩ := hxy
        refine ⟨c, mul_left_cancel₀ hp_ne ?_⟩
        linear_combination hc + c * ha'
      have hsurj : Function.Surjective π := fun y => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
        exact ⟨Submodule.Quotient.mk x, rfl⟩
      have hex : LinearMap.range ι = LinearMap.ker π := by
        ext q
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        rw [LinearMap.mem_range, LinearMap.mem_ker]
        change (∃ y, ιOC y = Submodule.Quotient.mk x) ↔ Submodule.Quotient.mk x = (0 : Q₃)
        rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
        constructor
        · rintro ⟨y, hy⟩
          obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ y
          change Submodule.Quotient.mk ((p.val : OC p) * u) = Submodule.Quotient.mk x at hy
          rw [Submodule.Quotient.eq, Ideal.mem_span_singleton] at hy
          obtain ⟨c, hc⟩ := hy
          exact ⟨u - a' * c, by linear_combination -hc - c * ha'⟩
        · rintro ⟨u, rfl⟩
          exact ⟨Submodule.Quotient.mk u, rfl⟩
      have hFP : IsFP (TruncWitt p L z) Q := isFP_of_exact hFP₁ hFP₃ ι π hinj hsurj hex
      refine ⟨hFP, ?_⟩
      rw [wlen_add_of_exact hz hL hFP₁ hFP hFP₃ ι π hinj hsurj hex, hlen₁, hlen₃, ← mul_add,
        ← (valDomainOC p).val_mul ha'_ne hp_ne, mul_comm a', ← ha']

/-- **`eq:B1scale`**: Any finitely presented torsion `OC p`-module `M` annihilated by `p^L` and
`atShiftOC p s [z]` is finitely presented over `TruncWitt p L z` (under the action via
`atShiftOC p s`) and satisfies `wlen M = p^{-s} * vlen_{OC} M`. -/
theorem wlen_of_oc_scale {L : ℕ} {z : V0 p} (hz : z ≠ 0) (hL : 1 ≤ L) (s : ℕ)
    {M : Type*} [AddCommGroup M] [Module (OC p) M] [Module (TruncWitt p L z) M]
    (hcompat : ∀ (a : Ainf p) (m : M),
      Ideal.Quotient.mk (truncIdeal p L z) a • m = atShiftOC p s a • m)
    (hT : ValDomain.IsFPTorsion (OC p) M) :
    ∃ hFP : IsFP (TruncWitt p L z) M,
      wlen hz hL hFP = ((p.val : ℝ) ^ s)⁻¹ * (valDomainOC p).vlen hT := by
  obtain ⟨m, d, hdne, ⟨e⟩, hvlen⟩ := (valDomainOC p).cyclic_decomp hT
  -- Extract annihilation of each factor `OC p ⧸ (d i)` by `p^L` and `atShiftOC p s [z]`.
  have hpL_M : ∀ x : M, (p.val : OC p) ^ L • x = 0 := fun x => by
    have h0 : Ideal.Quotient.mk (truncIdeal p L z) ((p.val : Ainf p) ^ L) • x = 0 := by
      have : Ideal.Quotient.mk (truncIdeal p L z) ((p.val : Ainf p) ^ L) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
      rw [this, zero_smul]
    rw [hcompat, map_pow, map_natCast] at h0
    exact h0
  have hz_M : ∀ x : M, atShiftOC p s (WittVector.teichmuller p z) • x = 0 := fun x => by
    have h0 : Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p z) • x = 0 := by
      have : Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p z) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rw [this, zero_smul]
    rwa [hcompat] at h0
  have hd_pL : ∀ i : Fin m, d i ∣ (p.val : OC p) ^ L := fun i => by
    let x := e (Pi.single i (Submodule.Quotient.mk (1 : OC p)))
    have h0 := congrArg (fun q => (e.symm q) i) (hpL_M x)
    rw [map_smul, e.symm_apply_apply, map_zero, Pi.smul_apply, Pi.zero_apply, Pi.single_eq_same] at h0
    change Submodule.Quotient.mk ((p.val : OC p) ^ L * 1) = (0 : OC p ⧸ Ideal.span {d i}) at h0
    rwa [mul_one, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at h0
  have hd_z : ∀ i : Fin m, d i ∣ atShiftOC p s (WittVector.teichmuller p z) := fun i => by
    let x := e (Pi.single i (Submodule.Quotient.mk (1 : OC p)))
    have h0 := congrArg (fun q => (e.symm q) i) (hz_M x)
    rw [map_smul, e.symm_apply_apply, map_zero, Pi.smul_apply, Pi.zero_apply, Pi.single_eq_same] at h0
    change Submodule.Quotient.mk (atShiftOC p s (WittVector.teichmuller p z) * 1) =
      (0 : OC p ⧸ Ideal.span {d i}) at h0
    rwa [mul_one, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at h0
  let Q (i : Fin m) := OC p ⧸ Ideal.span {d i}
  have hpLQ : ∀ (i : Fin m) (q : Q i), (p.val : OC p) ^ L • q = 0 := fun i q => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    change Submodule.Quotient.mk ((p.val : OC p) ^ L * x) = 0
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_left (hd_pL i) x
  have hzQ : ∀ (i : Fin m) (q : Q i), atShiftOC p s (WittVector.teichmuller p z) • q = 0 := fun i q => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    change Submodule.Quotient.mk (atShiftOC p s (WittVector.teichmuller p z) * x) = 0
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_left (hd_z i) x
  let : ∀ i : Fin m, Module (TruncWitt p L z) (Q i) :=
    fun i => truncWittModuleOfOC p s (hpLQ i) (hzQ i)
  have hfac : ∀ i : Fin m, ∃ hFP : IsFP (TruncWitt p L z) (Q i),
      wlen hz hL hFP = ((p.val : ℝ) ^ s)⁻¹ * (valDomainOC p).val (d i) :=
    fun i => wlen_of_oc_cyclic p hz hL s L le_rfl (hdne i) (hd_pL i) (hd_z i)
  choose hFPi hleni using hfac
  let eD : ((i : Fin m) → Q i) ≃ₗ[TruncWitt p L z] M :=
    { toFun := e
      invFun := e.symm
      left_inv := e.symm_apply_apply
      right_inv := e.apply_symm_apply
      map_add' := e.map_add
      map_smul' := fun r f => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        change e (Ideal.Quotient.mk (truncIdeal p L z) a • f) =
          Ideal.Quotient.mk (truncIdeal p L z) a • e f
        rw [hcompat a (e f), ← e.map_smul]
        congr 1 }
  have hFP_pi := isFP_pi_fin Q hFPi
  have hFP_M := isFP_of_equiv hFP_pi eD
  refine ⟨hFP_M, ?_⟩
  rw [← wlen_congr hz hL hFP_pi hFP_M eD, wlen_pi_fin hz hL Q hFPi, hvlen, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hleni i

end OCScale

/-! ## Jet quotient colength (`lem:B2trunc`) -/

section JetColength

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

local instance : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun hu => (Local.norm_p_lt_one p.val ℂ_[p]).ne (Local.isUnit_iff_norm.mp hu)⟩

/-- Kernel of `F.ev s σ` in `F.R K` is the principal ideal generated by `(F.factor K s).choose σ`. -/
lemma fontaine_ev_eq_zero_iff (F : Fontaine p) (s : ℕ) (σ : Fontaine.Branch p K) (x : F.R K) :
    F.ev s σ x = 0 ↔ (F.factor K s).choose σ ∣ x := by
  let e := (F.factor K s).choose
  have hxi : F.xi K s = ∏ τ, e τ := (F.factor K s).choose_spec.1
  have hev : ∀ τ, F.ev s τ (e τ) = 0 := (F.factor K s).choose_spec.2
  constructor
  · intro hx
    let c := ∏ τ ∈ Finset.univ.erase σ, e τ
    have hc : F.xi K s = e σ * c := by
      rw [hxi]; exact (Finset.mul_prod_erase _ _ (Finset.mem_univ σ)).symm
    have reg := F.xi_regular K s
    rw [hc, mul_mem_nonZeroDivisors] at reg
    have h (τ) : F.ev s τ (x * c) = 0 := by
      rw [map_mul, mul_eq_zero]
      by_cases hτ : τ = σ
      · exact Or.inl (by rwa [hτ])
      · right; unfold c; rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hτ, Finset.mem_univ _⟩) (hev τ)
    obtain ⟨y, hy⟩ := F.xi_dvd s _ h
    exact ⟨y, (mul_cancel_right_mem_nonZeroDivisors reg.2).mp
      (by calc x * c = F.xi K s * y := hy
            _ = (e σ * c) * y := by rw [hc]
            _ = e σ * y * c := by ring)⟩
  · rintro ⟨_, rfl⟩
    rw [map_mul, hev σ, zero_mul]

omit [IsGalois ℚ K] in
/-- The `OC p`-valued evaluation `evOC s σ : S →+* OC p` at slot `(s, σ)`. -/
def evOC (s : ℕ) (σ : Fontaine.Branch p K) : (fontaineModel p).R K →+* OC p :=
  (fontaineModel p).ev s σ |>.codRestrict (OC p) fun x => (fontaineModel p).norm_ev_le s σ x

omit [IsGalois ℚ K] in
lemma evOC_incl (s : ℕ) (σ : Fontaine.Branch p K) (a : Ainf p) :
    evOC (K := K) s σ ((fontaineModel p).incl K a) = atShiftOC p s a := by
  apply Subtype.ext
  change (fontaineModel p).ev s σ ((fontaineModel p).incl K a) = (fontaineModel p).atShift s a
  exact (fontaineModel p).ev_incl s σ a

omit [IsGalois ℚ K] in
lemma evOC_surjective (s : ℕ) (σ : Fontaine.Branch p K) :
    Function.Surjective (evOC (K := K) s σ) := by
  intro y
  obtain ⟨u, hu⟩ := atShiftOC_surjective_teich p s y
  exact ⟨(fontaineModel p).incl K (WittVector.teichmuller p u), by rw [evOC_incl, hu]⟩

omit [IsGalois ℚ K] in
set_option warn.classDefReducibility false in
/-- Build a `TruncWitt p L z`-module structure on `S ⧸ I` when `p^L ∈ I` and `[z] ∈ I`. -/
def truncWittModuleOfSQuot {L : ℕ} {z : V0 p} (I : Ideal ((fontaineModel p).R K))
    (hpL : ((p.val : (fontaineModel p).R K) ^ L) ∈ I)
    (hzI : (fontaineModel p).incl K (WittVector.teichmuller p z) ∈ I) :
    Module (TruncWitt p L z) ((fontaineModel p).R K ⧸ I) := by
  let F := fontaineModel p
  let f : Ainf p →+* (F.R K ⧸ I) := (Ideal.Quotient.mk I).comp (F.incl K)
  have hker : truncIdeal p L z ≤ RingHom.ker f := by
    rw [truncIdeal, Ideal.span_le]
    intro a ha
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases ha with rfl | rfl
    · change Ideal.Quotient.mk I (F.incl K ((p.val : F.A) ^ L)) = 0
      rw [(F.incl K).map_pow, map_natCast, Ideal.Quotient.eq_zero_iff_mem]
      exact hpL
    · change Ideal.Quotient.mk I (F.incl K (WittVector.teichmuller p z)) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hzI
  exact Module.compHom (F.R K ⧸ I) (Ideal.Quotient.lift (truncIdeal p L z) f hker)

lemma p_pow_mem_jet_ideal (s : ℕ) (σ : Fontaine.Branch p K) (j n L : ℕ)
    (hL : j + n - 1 ≤ L) (z : V0 p) (hz : z ≠ 0)
    (hX : (p.val : ℝ) ^ s * (valDomainV0 p).val z ≤ (n : ℝ) * Real.log p.val) :
    let F := fontaineModel p
    let S := F.R K
    let ξτ := (F.factor K s).choose σ
    let Tz := F.incl K (WittVector.teichmuller p z)
    (p.val : S) ^ L ∈ Ideal.span {Tz, ξτ ^ j} := by
  intro F S ξτ Tz
  let I : Ideal S := Ideal.span {Tz, ξτ ^ j}
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h1 : (1 : S) ∈ I := by
      have h := Ideal.subset_span (Set.mem_insert_of_mem Tz (Set.mem_singleton (ξτ ^ 0)))
      rwa [pow_zero] at h
    change (p.val : S) ^ L ∈ I
    rw [Ideal.eq_top_of_isUnit_mem I h1 isUnit_one]
    trivial
  · obtain ⟨η, hcong, _⟩ := lem_B2trunc_alg (K := K) s σ j n L hj hL z hz hX
    have h1 : (p.val : S) ^ L - η * ξτ ^ j ∈ I :=
      Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hcong
    have h2 : η * ξτ ^ j ∈ I :=
      Ideal.mul_mem_left I η (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    simpa using I.add_mem h1 h2

/-- **`lem:B2trunc` (colength)**: under `j + n - 1 ≤ L` and `p^s * val z ≤ n * log p`,
the quotient `S ⧸ ([z], ξ_τ^j)` is annihilated by `p^L`, finitely presented over `TruncWitt p L z`,
and has Witt length `j * val z`. -/
theorem wlen_jet_quot (s : ℕ) (σ : Fontaine.Branch p K) (j n L : ℕ)
    (hL : j + n - 1 ≤ L) (hL1 : 1 ≤ L)
    (z : V0 p) (hz : z ≠ 0)
    (hX : (p.val : ℝ) ^ s * (valDomainV0 p).val z ≤ (n : ℝ) * Real.log p.val) :
    let F := fontaineModel p
    let S := F.R K
    let ξτ := (F.factor K s).choose σ
    let Tz := F.incl K (WittVector.teichmuller p z)
    let I := Ideal.span {Tz, ξτ ^ j}
    let : Module (TruncWitt p L z) (S ⧸ I) :=
      truncWittModuleOfSQuot I (p_pow_mem_jet_ideal (K := K) s σ j n L hL z hz hX)
        (Ideal.subset_span (Set.mem_insert _ _))
    ∃ hFP : IsFP (TruncWitt p L z) (S ⧸ I),
      wlen hz hL1 hFP = (j : ℝ) * (valDomainV0 p).val z := by
  induction j with
  | zero =>
    intro F S ξτ Tz I
    let : Module (TruncWitt p L z) (S ⧸ I) :=
      truncWittModuleOfSQuot I (p_pow_mem_jet_ideal (K := K) s σ 0 n L hL z hz hX)
        (Ideal.subset_span (Set.mem_insert _ _))
    have h1 : (1 : S) ∈ I := by
      have h := Ideal.subset_span (Set.mem_insert_of_mem Tz (Set.mem_singleton (ξτ ^ 0)))
      rwa [pow_zero] at h
    have htop : I = ⊤ := Ideal.eq_top_of_isUnit_mem I h1 isUnit_one
    have : Subsingleton (S ⧸ I) := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq.mpr (htop ▸ Submodule.mem_top)
    have hFP : IsFP (TruncWitt p L z) (S ⧸ I) := by
      let e : (Fin 0 → TruncWitt p L z) ≃ₗ[TruncWitt p L z] (S ⧸ I) :=
        { toFun := fun _ => 0, invFun := fun _ i => i.elim0
          left_inv := fun _ => funext fun i => i.elim0
          right_inv := fun q => Subsingleton.elim 0 q
          map_add' := fun _ _ => (add_zero 0).symm
          map_smul' := fun _ _ => (smul_zero _).symm }
      exact isFP_of_equiv (isFP_free _ 0) e
    refine ⟨hFP, ?_⟩
    rw [wlen_zero_of_subsingleton hz hL1 hFP, Nat.cast_zero, zero_mul]
  | succ j ih =>
    intro F S ξτ Tz I
    let : Module (TruncWitt p L z) (S ⧸ I) :=
      truncWittModuleOfSQuot I (p_pow_mem_jet_ideal (K := K) s σ (j + 1) n L hL z hz hX)
        (Ideal.subset_span (Set.mem_insert _ _))
    -- Obtain `ih` for `j` and the base layer `j = 1` (`S ⧸ (Tz, ξτ) ≃ OC p ⧸ (atShiftOC p s [z])`).
    let Ij : Ideal S := Ideal.span {Tz, ξτ ^ j}
    let I1 : Ideal S := Ideal.span {Tz, ξτ}
    have hpLj : (p.val : S) ^ L ∈ Ij := p_pow_mem_jet_ideal (K := K) s σ j n L (by omega) z hz hX
    have hzIj : Tz ∈ Ij := Ideal.subset_span (Set.mem_insert _ _)
    have hpL1 : (p.val : S) ^ L ∈ I1 := by
      simpa only [pow_one] using p_pow_mem_jet_ideal (K := K) s σ 1 n L (by omega) z hz hX
    have hzI1 : Tz ∈ I1 := Ideal.subset_span (Set.mem_insert _ _)
    let : Module (TruncWitt p L z) (S ⧸ Ij) := truncWittModuleOfSQuot Ij hpLj hzIj
    let : Module (TruncWitt p L z) (S ⧸ I1) := truncWittModuleOfSQuot I1 hpL1 hzI1
    obtain ⟨hFPj, hlenj⟩ := ih (by omega)
    -- Compute `wlen (S ⧸ I1) = val z` via `evOC s σ : S →+* OC p` and `wlen_of_oc_scale`!
    let bz : OC p := atShiftOC p s (WittVector.teichmuller p z)
    have hbz_ne : bz ≠ 0 := by
      intro h0
      have hcoe := congrArg (fun x : OC p => (x : ℂ_[p])) h0
      rw [atShiftOC_teich] at hcoe
      have hu0 : (z.untilt : ℂ_[p]) = 0 := eq_zero_of_pow_eq_zero hcoe
      have h0u : ((0 : V0 p).untilt : ℂ_[p]) = 0 := by
        have : (0 : V0 p).untilt = 0 := by
          rw [← WittVector.fontaineTheta_teichmuller, WittVector.teichmuller_zero, map_zero]
        simp [this]
      have hle : ‖(z.untilt : ℂ_[p])‖ ≤ ‖((0 : V0 p).untilt : ℂ_[p])‖ := by rw [hu0, h0u]
      exact hz (zero_dvd_iff.mp (v0_dvd_of_untilt p hle))
    have hbz_val : (valDomainV0 p).val z = ((p.val : ℝ) ^ s)⁻¹ * (valDomainOC p).val bz :=
      (val_v0_of_atShiftOC_teich p hbz_ne rfl).2
    let Q1 := OC p ⧸ Ideal.span {bz}
    have hI1_ker : RingHom.ker ((Ideal.Quotient.mk (Ideal.span {bz})).comp (evOC (K := K) s σ)) = I1 := by
      ext x
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨c, hc⟩
        obtain ⟨y, hy⟩ := evOC_surjective (K := K) s σ c
        have hker : F.ev s σ (x - Tz * y) = 0 := by
          have : evOC (K := K) s σ (x - Tz * y) = 0 := by
            rw [map_sub, map_mul, evOC_incl, hy, hc, sub_self]
          exact congrArg Subtype.val this
        obtain ⟨w, hw⟩ := (fontaine_ev_eq_zero_iff F s σ _).mp hker
        rw [show x = y * Tz + w * ξτ by linear_combination hw]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      · intro hx
        rw [Ideal.mem_span_pair] at hx
        obtain ⟨u, v, huv⟩ := hx
        have hξ0 : evOC (K := K) s σ ξτ = 0 := Subtype.ext ((F.factor K s).choose_spec.2 σ)
        rw [← huv, map_add, map_mul, map_mul, evOC_incl, hξ0, mul_zero, add_zero]
        exact dvd_mul_left bz _
    have hpLQ1 : ∀ q : Q1, (p.val : OC p) ^ L • q = 0 := fun q => by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨a, ha⟩ := evOC_surjective (K := K) s σ x
      have hmem : (p.val : S) ^ L * a ∈ I1 := Ideal.mul_mem_right a I1 hpL1
      rw [← hI1_ker, RingHom.mem_ker, RingHom.comp_apply, map_mul, map_pow, map_natCast, ha] at hmem
      exact hmem
    have hzQ1 : ∀ q : Q1, bz • q = 0 := fun q => by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      change Submodule.Quotient.mk (bz * x) = 0
      rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      exact dvd_mul_right bz x
    let : Module (TruncWitt p L z) Q1 := truncWittModuleOfOC p s hpLQ1 hzQ1
    have hsurj1 : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {bz})).comp (evOC (K := K) s σ)) :=
      (Ideal.Quotient.mk_surjective).comp (evOC_surjective (K := K) s σ)
    let eRing1 : (S ⧸ I1) ≃+* Q1 :=
      (Ideal.quotEquivOfEq hI1_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj1)
    let eLin1 : (S ⧸ I1) ≃ₗ[TruncWitt p L z] Q1 :=
      { toFun := eRing1
        invFun := eRing1.symm
        left_inv := eRing1.symm_apply_apply
        right_inv := eRing1.apply_symm_apply
        map_add' := eRing1.map_add
        map_smul' := fun r q => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
          change eRing1 (Ideal.Quotient.mk I1 (F.incl K a * x)) =
            Ideal.Quotient.mk (truncIdeal p L z) a • eRing1 (Ideal.Quotient.mk I1 x)
          rw [truncWittModuleOfOC_smul]
          change Ideal.Quotient.mk (Ideal.span {bz}) (evOC (K := K) s σ (F.incl K a * x)) =
            atShiftOC p s a • Ideal.Quotient.mk (Ideal.span {bz}) (evOC (K := K) s σ x)
          rw [map_mul, evOC_incl]; rfl }
    have hT1 : ValDomain.IsFPTorsion (OC p) Q1 := ValDomain.isFPTorsion_cyclic hbz_ne
    obtain ⟨hFPQ1, hlenQ1⟩ := wlen_of_oc_scale p hz hL1 s (fun a m => truncWittModuleOfOC_smul p s hpLQ1 hzQ1 a m) hT1
    have hFP1 : IsFP (TruncWitt p L z) (S ⧸ I1) := isFP_of_equiv hFPQ1 eLin1.symm
    have hlen1 : wlen hz hL1 hFP1 = (valDomainV0 p).val z := by
      rw [wlen_congr hz hL1 hFP1 hFPQ1 eLin1, hlenQ1, (valDomainOC p).vlen_cyclic hbz_ne, ← hbz_val]
    -- Now build the exact sequence `0 → S/I1 --(* ξτ^j)--> S/I → S/Ij → 0`!
    have hξ_reg : ∀ x : S, ξτ ^ j * x ∈ I → x ∈ I1 := by
      intro x hx
      rw [Ideal.mem_span_pair] at hx
      obtain ⟨u, v, huv⟩ := hx
      have hdiv : ξτ ^ j * (x - v * ξτ) ∈ Ideal.span {Tz} :=
        Ideal.mem_span_singleton.mpr ⟨u, by rw [pow_succ'] at huv; linear_combination -huv⟩
      have hcancel1 : ∀ y : S, ξτ * y ∈ Ideal.span {Tz} → y ∈ Ideal.span {Tz} := by
        intro y hy
        obtain ⟨η', hcong', _⟩ := lem_B2trunc_alg (K := K) s σ 1 n L le_rfl (by omega) z hz hX
        rw [pow_one] at hcong'
        change (p.val : S) ^ L - η' * ξτ ∈ Ideal.span {Tz} at hcong'
        have hpLy : (p.val : S) ^ L * y ∈ Ideal.span {Tz} := by
          have h1 := Ideal.mul_mem_right y _ hcong'
          have h2 := Ideal.mul_mem_left _ η' hy
          simpa [sub_mul, mul_assoc] using (Ideal.span {Tz}).add_mem h1 h2
        obtain ⟨qS, hqS⟩ := Ideal.mem_span_singleton.mp hpLy
        let tZ : F.A := WittVector.teichmuller p z
        have hcoord : ∀ τ : Fontaine.Branch p K, tZ ∣ (F.basis K).repr y τ := by
          intro τ
          have hrepr := congrArg (fun a => (F.basis K).repr a τ) hqS
          let pL : F.A := (p.val : F.A) ^ L
          have h1 : (F.basis K).repr ((p.val : S) ^ L * y) τ = pL * (F.basis K).repr y τ := by
            have hs : (p.val : S) ^ L * y = pL • y := by
              have hincl : F.incl K pL * y = pL • y := (Algebra.smul_def pL y).symm
              rw [← hincl]
              have hpL_eq : F.incl K pL = (p.val : S) ^ L := by
                simp only [pL, map_pow, map_natCast]
              rw [hpL_eq]
            rw [hs, map_smul, Finsupp.smul_apply, smul_eq_mul]
          have h2 : (F.basis K).repr (Tz * qS) τ = tZ * (F.basis K).repr qS τ := by
            have hs : Tz * qS = tZ • qS := (Algebra.smul_def tZ qS).symm
            rw [hs, map_smul, Finsupp.smul_apply, smul_eq_mul]
          rw [h1, h2] at hrepr
          have hmul : ∀ m : ℕ, ∀ a b : F.A, (p.val : F.A) ^ m * a = tZ * b → tZ ∣ a := by
            intro m; induction m with
            | zero => intro a b h; rw [pow_zero, one_mul] at h; exact ⟨b, h⟩
            | succ m ihm =>
              intro a b h
              have h1' : (p.val : F.A) * ((p.val : F.A) ^ m * a) = tZ * b := by
                rw [← mul_assoc, ← pow_succ']; exact h
              obtain ⟨b', hb'⟩ := p_regular_mod_teich p hz h1'
              exact ihm a b' hb'
          exact hmul L _ _ hrepr
        choose q' hq' using hcoord
        refine Ideal.mem_span_singleton.mpr ⟨∑ τ, (q' τ : F.A) • F.basis K τ, ?_⟩
        rw [← (F.basis K).sum_repr y, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [hq' τ, mul_smul]
        exact Algebra.smul_def tZ ((q' τ : F.A) • F.basis K τ)
      have hcancelk : ∀ k : ℕ, ∀ y : S, ξτ ^ k * y ∈ Ideal.span {Tz} → y ∈ Ideal.span {Tz} := by
        intro k; induction k with
        | zero => intro y hy; simpa using hy
        | succ k ihk =>
          intro y hy
          rw [pow_succ', mul_assoc] at hy
          exact ihk y (hcancel1 _ hy)
      have hmemTz : x - v * ξτ ∈ Ideal.span {Tz} := hcancelk j _ hdiv
      have h1 : x - v * ξτ ∈ I1 := Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hmemTz
      have h2 : v * ξτ ∈ I1 := Ideal.mul_mem_left I1 v (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      simpa using I1.add_mem h1 h2
    -- Build `ι : S/I1 →ₗ S/I` (mult by `ξτ^j`) and `π : S/I →ₗ S/Ij` (canonical quotient).
    let ιS : (S ⧸ I1) →ₗ[S] (S ⧸ I) :=
      Submodule.mapQ I1 I (LinearMap.lsmul S S (ξτ ^ j)) (fun x hx => by
        rw [Ideal.mem_span_pair] at hx
        obtain ⟨u, v, rfl⟩ := hx
        rw [Submodule.mem_comap, LinearMap.lsmul_apply, smul_eq_mul, mul_add]
        refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))) ?_
        rw [show ξτ ^ j * (v * ξτ) = v * ξτ ^ (j + 1) by rw [pow_succ]; ring]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    let πS : (S ⧸ I) →ₗ[S] (S ⧸ Ij) :=
      Submodule.factor (by
        rw [Ideal.span_le]
        rintro x (rfl | rfl)
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · rw [pow_succ]
          exact Ideal.mul_mem_right ξτ Ij (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    let ι : (S ⧸ I1) →ₗ[TruncWitt p L z] (S ⧸ I) :=
      { toFun := ιS, map_add' := ιS.map_add, map_smul' := fun r q => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
          change Ideal.Quotient.mk I (ξτ ^ j * (F.incl K a * x)) =
            Ideal.Quotient.mk I (F.incl K a * (ξτ ^ j * x))
          congr 1; ring }
    let π : (S ⧸ I) →ₗ[TruncWitt p L z] (S ⧸ Ij) :=
      { toFun := πS, map_add' := πS.map_add, map_smul' := fun r q => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
          rfl }
    have hinj : Function.Injective ι := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hmem : ξτ ^ j * (a - b) ∈ I := by
        have := Ideal.Quotient.eq.mp hxy
        simpa [mul_sub] using this
      exact Ideal.Quotient.eq.mpr (hξ_reg _ hmem)
    have hsurj : Function.Surjective π := fun y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk I x, rfl⟩
    have hex : LinearMap.range ι = LinearMap.ker π := by
      ext q
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [LinearMap.mem_range, LinearMap.mem_ker]
      change (∃ y, ιS y = Ideal.Quotient.mk I x) ↔ Ideal.Quotient.mk Ij x = 0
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
    have hFP : IsFP (TruncWitt p L z) (S ⧸ I) := isFP_of_exact hFP1 hFPj ι π hinj hsurj hex
    refine ⟨hFP, ?_⟩
    rw [wlen_add_of_exact hz hL1 hFP1 hFP hFPj ι π hinj hsurj hex, hlen1, hlenj, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm]

end JetColength

end TwoBand.Jets
