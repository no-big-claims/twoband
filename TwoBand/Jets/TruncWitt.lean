import TwoBand.Jets.ValuationLength
import OAI.NumberTheory.Beal.Jets.PrismSeparation
import OAI.NumberTheory.Beal.Jets.FontaineDual

/-!
# Truncated Witt Ring Coherence, Length, and Precision (`§6.2`)

This module exposes the concrete Fontaine prism `fontaineModel p` over `Ainf p = WittVector p (V0 p)`,
proves coherence and additive length `wlen` on finitely presented modules over the truncated Witt ring
`D = Ainf p / (p^L, [z])` (`lem:B2length`, `eq:B2annihilator`), proves the `θ_τ`-scaling identity
(`eq:B1scale`), and proves the jet precision lemma (`lem:B2trunc`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Jets

open scoped Classical BigOperators TensorProduct
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith NumberField

/-! ## Public `Fontaine p` and `Prism p K` over `Ainf p = WittVector p (V0 p)` -/

section ConcreteFontaine

open scoped OAI.NumberTheory.Beal.Jets

variable (p : Nat.Primes)

local instance : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun hu => (Local.norm_p_lt_one p.val ℂ_[p]).ne (Local.isUnit_iff_norm.mp hu)⟩

/-- The ring `A_inf = W(V_0)` with `V_0 = PreTilt (OC p) p`. -/
abbrev Ainf := WittVector p (V0 p)

/-- Fontaine's `θ : A_inf →+* ℂ_[p]`. -/
def ainfTheta : Ainf p →+* ℂ_[p] :=
  (algebraMap (OC p) ℂ_[p]).comp (WittVector.fontaineTheta (OC p) p)

lemma ainfTheta_norm_le (x : Ainf p) : ‖ainfTheta p x‖ ≤ 1 :=
  (WittVector.fontaineTheta (OC p) p x).property

lemma ainfTheta_teich (x : V0 p) :
    ainfTheta p (WittVector.teichmuller p x) = (x.untilt : ℂ_[p]) :=
  congrArg Subtype.val (WittVector.fontaineTheta_teichmuller x)

lemma ainfTheta_diff (x : Ainf p) :
    ‖ainfTheta p x - ((WittVector.constantCoeff x).untilt : ℂ_[p])‖ ≤ ‖(p.val : ℂ_[p])‖ := by
  have h : (p.val : OC p) ∣
      WittVector.fontaineTheta (OC p) p x - (WittVector.constantCoeff x).untilt := by
    rw [← Ideal.Quotient.eq_zero_iff_dvd, map_sub, WittVector.mk_fontaineTheta,
      PreTilt.mk_untilt_eq_coeff_zero, WittVector.constantCoeff_apply, sub_self]
  exact Local.dvd_iff_norm_le.mp h

private lemma surj_untilt_v0 (z : OC p) : ∃ x : V0 p, x.untilt = z := by
  have H (x : OC p) : ∃ y, y ^ p.val = x := by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ_[p]) p.prop.pos
    exact ⟨⟨a, show ‖a‖ ≤ 1 from le_of_pow_le_pow_left₀ p.prop.ne_zero zero_le_one
      (by rw [one_pow, ← norm_pow, ha]; exact x.property)⟩, Subtype.ext ha⟩
  choose f hf using H
  let y : Perfection (OC p) p := ⟨fun i => f^[i] z, fun i => by
    dsimp only
    rw [Function.iterate_succ_apply', hf]⟩
  let seq : V0 p ≃* Perfection (OC p) p :=
    (Perfection.quotientMulEquiv p (Ideal.span {(p.val : OC p)})).symm
  obtain ⟨x, hx⟩ := seq.surjective y
  have h0 : Perfection.coeffMonoidHom (OC p) p 0 (seq x) = x.untilt :=
    Perfection.coeff_zero_symm_quotientMulEquiv _
  exact ⟨x, by rw [← h0, hx]; rfl⟩

/-- Choice of `V_0` element with prescribed untilt in `OC p`. -/
def v0Flat (x : ℂ_[p]) : V0 p :=
  if h : ‖x‖ ≤ 1 then (surj_untilt_v0 p ⟨x, h⟩).choose else 0

lemma untilt_v0Flat {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) : ((v0Flat p x).untilt : ℂ_[p]) = x := by
  rw [v0Flat, dite_eq_left hx]
  exact congrArg Subtype.val (surj_untilt_v0 p ⟨x, hx⟩).choose_spec

lemma ainf_unit {x : Ainf p} (hx : ‖ainfTheta p x‖ = 1) : IsUnit x := by
  have h : ‖((WittVector.constantCoeff x).untilt : ℂ_[p])‖ = 1 := by
    have hd := (ainfTheta_diff p x).trans_lt ((Local.norm_p_lt_one p _).trans_eq hx.symm)
    have hsub := Fontaine.norm_sub_of_lt hd
    rwa [sub_sub_cancel, hx] at hsub
  have h₀ : IsUnit (WittVector.constantCoeff x) :=
    isUnit_iff_dvd_one.mpr (v0_dvd_of_untilt p (by rw [h, map_one]; exact (1 : OC p).property))
  exact (WittVector.mkUnit (A := x) (a := h₀.unit) rfl).isUnit

private lemma adic_dvd_local {R : Type*} [CommRing R] (c : R)
    [IsAdicComplete (Ideal.span {c}) R] (N : Ideal R) {x : R} (hx : x ∈ N)
    (h : ∀ y ∈ N, ∃ a, ∃ z ∈ N, y - a * x = c * z) (y) (hy : y ∈ N) : x ∣ y := by
  let f : R →ₗ[R] N := LinearMap.toSpanSingleton R N ⟨x, hx⟩
  have : IsHausdorff (Ideal.span {c}) N := by
    refine AdicCompletion.of_injective_iff.mp (fun a b hab => N.injective_subtype ?_)
    apply AdicCompletion.of_injective (Ideal.span {c})
    rw [← AdicCompletion.map_of, ← AdicCompletion.map_of, hab]
  have hs : Function.Surjective f := by
    apply surjective_of_mkQ_comp_surjective (I := Ideal.span {c})
    intro q
    obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨a, z, hz, he⟩ := h t t.property
    refine ⟨a, Eq.symm ((Submodule.Quotient.eq _ (y := f a)).mpr ?_)⟩
    rw [show t - f a = c • (⟨z, hz⟩ : N) from Subtype.ext he]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
  obtain ⟨a, ha⟩ := hs ⟨y, hy⟩
  exact ⟨a, (show y = a * x from congrArg Subtype.val ha.symm).trans (mul_comm ..)⟩

lemma ainf_ker {u : V0 p} (hu : (u.untilt : ℂ_[p]) = p.val)
    (x : Ainf p) (hx : ainfTheta p x = 0) :
    (p.val : Ainf p) - WittVector.teichmuller p u ∣ x := by
  let ξ : Ainf p := p.val - WittVector.teichmuller p u
  have hξ : ainfTheta p ξ = 0 := by simp [ξ, ainfTheta_teich, hu]
  refine adic_dvd_local (p.val : Ainf p) (RingHom.ker (ainfTheta p)) hξ ?_ x hx
  intro y hy
  change ainfTheta p y = 0 at hy
  obtain ⟨a, ha⟩ : u ∣ WittVector.constantCoeff y := by
    apply v0_dvd_of_untilt p
    have := ainfTheta_diff p y
    rw [hy, zero_sub, norm_neg, ← hu] at this
    exact this
  obtain ⟨z, hz⟩ : (p.val : Ainf p) ∣ y - -(WittVector.teichmuller p a) * ξ := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker]
    unfold ξ
    rw [map_sub, map_mul, map_sub, map_neg, map_natCast, CharP.cast_eq_zero, ha]
    simp [mul_comm]
  refine ⟨_, z, ?_, hz⟩
  have := congrArg (ainfTheta p) hz.symm
  rw [map_mul, map_natCast, map_sub, hy, map_mul, hξ, mul_zero, sub_zero] at this
  exact (mul_eq_zero.mp this).resolve_left (norm_ne_zero_iff.mp (Fontaine.normP_pos p).ne')

/-- Frobenius equivalence on `Ainf p`. -/
def ainfFrob (s : ℕ) : Ainf p ≃+* Ainf p :=
  let φ := iterateFrobeniusEquiv (V0 p) p s
  RingEquiv.ofBijective (WittVector.map φ.toRingHom)
    ⟨WittVector.map_injective _ φ.injective, WittVector.map_surjective _ φ.surjective⟩

/-- Public concrete `Fontaine p` model with `A = Ainf p = WittVector p (V0 p)`. -/
def fontaineModel : Fontaine p where
  A := Ainf p
  θ := ainfTheta p
  norm_le := ainfTheta_norm_le p
  unit := ainf_unit p
  T := MonoidHom.mrange (WittVector.teichmuller p)
  T_zero := ⟨0, by simp⟩
  T_dvd := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ h
    rw [ainfTheta_teich, ainfTheta_teich] at h
    exact map_dvd (WittVector.teichmuller p) (v0_dvd_of_untilt p h)
  bracket x := WittVector.teichmuller p (v0Flat p x)
  bracket_mem _ := ⟨_, rfl⟩
  bracket_spec hx := (ainfTheta_teich p _).trans (untilt_v0Flat p hx)
  ker := ainf_ker p (untilt_v0Flat p (Local.norm_p_lt_one p _).le)
  frob := ainfFrob p
  frob_mem := by
    rintro s _ ⟨x, rfl⟩
    let φ := iterateFrobeniusEquiv (V0 p) p s
    refine ⟨φ.symm x, (ainfFrob p s).injective ?_⟩
    change WittVector.map φ.toRingHom (WittVector.teichmuller p (φ.symm x)) =
      WittVector.map φ.toRingHom ((ainfFrob p s).symm (WittVector.teichmuller p x))
    rw [WittVector.map_teichmuller]
    exact (congrArg (WittVector.teichmuller p) (φ.apply_symm_apply x)).trans
      ((ainfFrob p s).apply_symm_apply _).symm
  frob_teich := by
    rintro s _ ⟨x, rfl⟩
    change WittVector.map (iterateFrobeniusEquiv (V0 p) p s).toRingHom (WittVector.teichmuller p x) = _
    rw [WittVector.map_teichmuller, ← map_pow]
    rfl
  lift m {S} _ hp c := by
    have hc : Ideal.span {(p.val : OC p)} ≤ RingHom.ker c := by
      rwa [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
    let g := Ideal.Quotient.lift _ c hc
    let φ := iterateFrobeniusEquiv (V0 p) p m
    let j := (g.comp (PreTilt.coeff 0)).comp φ.symm.toRingHom
    refine ⟨WittVector.map j, ?_⟩
    rintro _ ⟨x, rfl⟩
    let y := φ.symm x
    refine ⟨y.untilt, (WittVector.map_teichmuller p j x).trans (congrArg _ ?_),
      (ainfTheta_teich p x).trans ?_⟩
    · exact congrArg g (PreTilt.mk_untilt_eq_coeff_zero y).symm
    · have hroot : y ^ (p.val ^ m) = x := φ.apply_symm_apply x
      exact congrArg Subtype.val (show x.untilt = y.untilt ^ (p.val ^ m) from
        (congrArg PreTilt.untilt hroot.symm).trans (map_pow _ y _))
  hom_ext hp f g h := WittVector.eq_of_apply_teichmuller_eq f g hp (fun x => h _ ⟨x, rfl⟩)

lemma constantCoeff_teichmuller (x : V0 p) :
    WittVector.constantCoeff (WittVector.teichmuller p x) = x :=
  WittVector.teichmuller_coeff_zero p x

lemma p_dvd_iff_constantCoeff_eq_zero (x : Ainf p) :
    (p.val : Ainf p) ∣ x ↔ WittVector.constantCoeff x = 0 := by
  rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker]

/-- `p` is regular modulo any nonzero Teichmüller bracket `[z]` in `A_inf`. -/
lemma p_regular_mod_teich {z : V0 p} (hz : z ≠ 0) {b c : Ainf p}
    (h : (p.val : Ainf p) * b = WittVector.teichmuller p z * c) :
    WittVector.teichmuller p z ∣ b := by
  have hc0 : WittVector.constantCoeff c = 0 := by
    have h0 := congrArg WittVector.constantCoeff h
    simp only [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul,
      constantCoeff_teichmuller] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hz
  obtain ⟨c', rfl⟩ := (p_dvd_iff_constantCoeff_eq_zero p c).mpr hc0
  have hpne : (p.val : Ainf p) ≠ 0 := by
    intro h0
    have := congrArg (ainfTheta p) h0
    rw [map_natCast, map_zero] at this
    exact (norm_ne_zero_iff.mp (Fontaine.normP_pos p).ne') this
  refine ⟨c', mul_left_cancel₀ hpne ?_⟩
  rw [h]; ring

/-- `[z]` is regular modulo `p^L` in `A_inf`. -/
lemma teich_regular_mod_p_pow {z : V0 p} (hz : z ≠ 0) :
    ∀ (L : ℕ) {b c : Ainf p},
      WittVector.teichmuller p z * b = (p.val : Ainf p) ^ L * c → (p.val : Ainf p) ^ L ∣ b
  | 0, _, _, _ => by simp
  | L + 1, b, c, h => by
    have hb0 : WittVector.constantCoeff b = 0 := by
      have h0 := congrArg WittVector.constantCoeff h
      simp only [map_mul, map_pow, map_natCast, constantCoeff_teichmuller,
        CharP.cast_eq_zero, zero_pow (Nat.succ_ne_zero L), zero_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hz
    obtain ⟨b', rfl⟩ := (p_dvd_iff_constantCoeff_eq_zero p b).mpr hb0
    have hpne : (p.val : Ainf p) ≠ 0 := by
      intro h0
      have := congrArg (ainfTheta p) h0
      rw [map_natCast, map_zero] at this
      exact (norm_ne_zero_iff.mp (Fontaine.normP_pos p).ne') this
    have h' : WittVector.teichmuller p z * b' = (p.val : Ainf p) ^ L * c := by
      apply mul_left_cancel₀ hpne
      calc (p.val : Ainf p) * (WittVector.teichmuller p z * b')
          = WittVector.teichmuller p z * ((p.val : Ainf p) * b') := by ring
        _ = (p.val : Ainf p) ^ (L + 1) * c := h
        _ = (p.val : Ainf p) * ((p.val : Ainf p) ^ L * c) := by rw [pow_succ']; ring
    obtain ⟨d, rfl⟩ := teich_regular_mod_p_pow hz L h'
    exact ⟨d, by rw [pow_succ']; ring⟩

/-- `Ainf p / (p, [z]) ≃+* V0 p / (z)`. -/
def truncWittModPEquiv (z : V0 p) :
    (Ainf p ⧸ Ideal.span {(p.val : Ainf p), WittVector.teichmuller p z}) ≃+*
      (V0 p ⧸ Ideal.span {z}) := by
  let f : Ainf p →+* (V0 p ⧸ Ideal.span {z}) :=
    (Ideal.Quotient.mk (Ideal.span {z})).comp WittVector.constantCoeff
  have hf_surj : Function.Surjective f :=
    (Ideal.Quotient.mk_surjective).comp (WittVector.constantCoeff_surjective p.val)
  have hf_ker : RingHom.ker f = Ideal.span {(p.val : Ainf p), WittVector.teichmuller p z} := by
    ext x
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk (Ideal.span {z}) (WittVector.constantCoeff x) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      have hsub : (p.val : Ainf p) ∣ x - WittVector.teichmuller p z * WittVector.teichmuller p a := by
        rw [p_dvd_iff_constantCoeff_eq_zero, map_sub, map_mul,
          constantCoeff_teichmuller, constantCoeff_teichmuller, ha, sub_self]
      obtain ⟨c, hc⟩ := hsub
      have hx : x = (p.val : Ainf p) * c + WittVector.teichmuller p z * WittVector.teichmuller p a := by
        linear_combination hc
      rw [hx]
      exact Ideal.add_mem _
        (Ideal.mul_mem_right c _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · intro hx
      rw [Ideal.mem_span_pair] at hx
      obtain ⟨a, b, rfl⟩ := hx
      refine ⟨WittVector.constantCoeff b, ?_⟩
      simp only [map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, zero_add,
        constantCoeff_teichmuller, mul_comm]
  exact (Ideal.quotEquivOfEq hf_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hf_surj)

end ConcreteFontaine

/-! ## General coherence and finite presentation predicates -/

section Coherence

/-- Elementary finite presentation predicate avoiding universe issues. -/
def IsFP (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∃ (m n : ℕ) (f : (Fin m → R) →ₗ[R] (Fin n → R)),
    Nonempty (((Fin n → R) ⧸ LinearMap.range f) ≃ₗ[R] M)

/-- A module `M` is coherent if it is finitely generated and every finitely generated submodule
is finitely presented. -/
def IsCoherentMod (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  Module.Finite R M ∧ ∀ N : Submodule R M, N.FG → IsFP R N

lemma isFP_of_equiv {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (h : IsFP R M₁) (e : M₁ ≃ₗ[R] M₂) : IsFP R M₂ := by
  obtain ⟨m, n, f, ⟨e₁⟩⟩ := h
  exact ⟨m, n, f, ⟨e₁.trans e⟩⟩

lemma isFP_free (R : Type*) [CommRing R] (n : ℕ) : IsFP R (Fin n → R) := by
  refine ⟨0, n, 0, ⟨?_⟩⟩
  refine (Submodule.quotEquivOfEq _ ⊥ (by simp)).trans (Submodule.quotEquivOfEqBot ⊥ rfl)

lemma isFP_iff_fg_ker {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    IsFP R M ↔ ∃ (n : ℕ) (φ : (Fin n → R) →ₗ[R] M),
      Function.Surjective φ ∧ (LinearMap.ker φ).FG := by
  constructor
  · rintro ⟨m, n, f, ⟨e⟩⟩
    let φ : (Fin n → R) →ₗ[R] M := e.toLinearMap.comp (Submodule.mkQ (LinearMap.range f))
    refine ⟨n, φ, e.surjective.comp (Submodule.mkQ_surjective _), ?_⟩
    have hker : LinearMap.ker φ = LinearMap.range f := by
      ext x
      simp [φ]
    rw [hker]
    refine ⟨Finset.univ.image fun j : Fin m => f (Pi.basisFun R (Fin m) j), ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ,
      show Set.range (fun j : Fin m => f (Pi.basisFun R (Fin m) j)) =
        f '' Set.range (Pi.basisFun R (Fin m)) from Set.range_comp f _,
      ← Submodule.map_span, (Pi.basisFun R (Fin m)).span_eq, Submodule.map_top]
  · rintro ⟨n, φ, hsurj, ⟨S, hS⟩⟩
    let m := Fintype.card S
    let equiv : Fin m ≃ S := (Fintype.equivFin S).symm
    let f : (Fin m → R) →ₗ[R] (Fin n → R) := (Pi.basisFun R (Fin m)).constr R (fun i => (equiv i).1)
    have hrange : LinearMap.range f = LinearMap.ker φ := by
      rw [← hS]
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        rw [← (Pi.basisFun R (Fin m)).sum_repr v, map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (by simpa [f] using Submodule.subset_span (equiv i).2)
      · rw [Submodule.span_le]
        intro x hx
        refine ⟨Pi.single (equiv.symm ⟨x, hx⟩) 1, ?_⟩
        simp [f]
    exact ⟨m, n, f, ⟨(Submodule.quotEquivOfEq _ _ hrange).trans
      (LinearMap.quotKerEquivOfSurjective φ hsurj)⟩⟩

lemma isFP_ker_fg_of_surj {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (hM : IsFP R M) {n : ℕ} (φ : (Fin n → R) →ₗ[R] M) (hsurj : Function.Surjective φ) :
    (LinearMap.ker φ).FG := by
  -- Schanuel's lemma for finite presentations.
  obtain ⟨n', ψ, hψ_surj, hψ_ker⟩ := isFP_iff_fg_ker.mp hM
  choose lV hlV using fun i : Fin n => hψ_surj (φ (Pi.single i 1))
  let L : (Fin n → R) →ₗ[R] (Fin n' → R) := (Pi.basisFun R (Fin n)).constr R lV
  have hL : ∀ x, ψ (L x) = φ x := by
    intro x
    rw [← (Pi.basisFun R (Fin n)).sum_repr x, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [L, Pi.basisFun_apply, hlV]
  choose rV hrV using fun j : Fin n' => hsurj (ψ (Pi.single j 1))
  let G : (Fin n' → R) →ₗ[R] (Fin n → R) := (Pi.basisFun R (Fin n')).constr R rV
  have hG : ∀ y, φ (G y) = ψ y := by
    intro y
    rw [← (Pi.basisFun R (Fin n')).sum_repr y, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [G, Pi.basisFun_apply, hrV]
  -- `ker φ` is spanned by `G (ker ψ)` and `{e_i - G (L e_i)}`.
  obtain ⟨S, hS⟩ := hψ_ker
  let T : Finset (Fin n → R) :=
    S.image G ∪ Finset.univ.image fun i : Fin n => Pi.single i 1 - G (L (Pi.single i 1))
  refine ⟨T, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h1
      have hyker : y ∈ LinearMap.ker ψ := hS ▸ Submodule.subset_span hy
      rw [SetLike.mem_coe, LinearMap.mem_ker, hG]
      exact hyker
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hG, hL, sub_self]
  · intro x hx
    have hLx : L x ∈ LinearMap.ker ψ := by
      rw [LinearMap.mem_ker, hL]
      exact hx
    have hx_split : x = G (L x) + ∑ i : Fin n, x i • (Pi.single i 1 - G (L (Pi.single i 1))) := by
      have hsum : ∑ i : Fin n, x i • (Pi.single i 1 - G (L (Pi.single i 1))) = x - G (L x) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum]
        have hxrepr : ∑ i : Fin n, x i • (Pi.single i 1 : Fin n → R) = x := by
          simpa [Pi.basisFun_apply] using (Pi.basisFun R (Fin n)).sum_repr x
        rw [hxrepr]
      rw [hsum, add_sub_cancel]
    rw [hx_split]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    · have : G (L x) ∈ (LinearMap.ker ψ).map G := ⟨L x, hLx, rfl⟩
      rw [← hS, Submodule.map_span] at this
      exact Submodule.span_mono (by
        intro y hy
        obtain ⟨s, hs, rfl⟩ := hy
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem G hs))) this
    · exact Submodule.subset_span
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

lemma isFP_of_exact {R M₁ M₂ M₃ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (h₁ : IsFP R M₁) (h₃ : IsFP R M₃)
    (ι : M₁ →ₗ[R] M₂) (π : M₂ →ₗ[R] M₃)
    (hinj : Function.Injective ι) (hsurj : Function.Surjective π)
    (hex : LinearMap.range ι = LinearMap.ker π) : IsFP R M₂ := by
  obtain ⟨n₁, φ₁, hφ₁, hker₁⟩ := isFP_iff_fg_ker.mp h₁
  obtain ⟨n₃, φ₃, hφ₃, hker₃⟩ := isFP_iff_fg_ker.mp h₃
  choose sV hsV using fun j : Fin n₃ => hsurj (φ₃ (Pi.single j 1))
  let s : (Fin n₃ → R) →ₗ[R] M₂ := (Pi.basisFun R (Fin n₃)).constr R sV
  have hsπ : ∀ y, π (s y) = φ₃ y := by
    intro y
    rw [← (Pi.basisFun R (Fin n₃)).sum_repr y, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [s, Pi.basisFun_apply, hsV]
  let Φ : (Fin n₁ ⊕ Fin n₃ → R) →ₗ[R] M₂ :=
    { toFun := fun w => ι (φ₁ (w ∘ Sum.inl)) + s (w ∘ Sum.inr)
      map_add' := fun a b => by
        show ι (φ₁ ((a ∘ Sum.inl) + (b ∘ Sum.inl))) + s ((a ∘ Sum.inr) + (b ∘ Sum.inr)) = _
        simp only [map_add]; abel
      map_smul' := fun r a => by
        show ι (φ₁ (r • (a ∘ Sum.inl))) + s (r • (a ∘ Sum.inr)) = _
        simp only [map_smul, smul_add]; rfl }
  have hΦ_surj : Function.Surjective Φ := by
    intro m
    obtain ⟨y, hy⟩ := hφ₃ (π m)
    have hdiff : m - s y ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub, hsπ, hy, sub_self]
    rw [← hex] at hdiff
    obtain ⟨m₁, hm₁⟩ := hdiff
    obtain ⟨x, hx⟩ := hφ₁ m₁
    exact ⟨Sum.elim x y, by change ι (φ₁ x) + s y = m; rw [hx, hm₁, sub_add_cancel]⟩
  -- Generators of `ker Φ`: `(k₁, 0)` for `k₁ ∈ S₁`, plus `(-u_k₃, k₃)` for `k₃ ∈ S₃`.
  obtain ⟨S₁, hS₁⟩ := hker₁
  obtain ⟨S₃, hS₃⟩ := hker₃
  have hlift3 : ∀ k : S₃, ∃ u : Fin n₁ → R, ι (φ₁ u) = s k.1 := by
    intro k
    have hk : s k.1 ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, hsπ]
      exact LinearMap.mem_ker.mp (hS₃ ▸ Submodule.subset_span k.2)
    rw [← hex] at hk
    obtain ⟨m₁, hm₁⟩ := hk
    obtain ⟨u, hu⟩ := hφ₁ m₁
    exact ⟨u, by rw [hu, hm₁]⟩
  choose u₃ hu₃ using hlift3
  let T : Finset (Fin n₁ ⊕ Fin n₃ → R) :=
    S₁.image (fun x => Sum.elim x 0) ∪ S₃.attach.image (fun k => Sum.elim (-u₃ k) k.1)
  have hkerΦ : LinearMap.ker Φ = Submodule.span R (T : Set _) := by
    apply le_antisymm
    · intro w hw
      let x := w ∘ Sum.inl
      let y := w ∘ Sum.inr
      have hy : y ∈ LinearMap.ker φ₃ := by
        have hπw := congrArg π hw
        change π (ι (φ₁ x) + s y) = π 0 at hπw
        rw [map_add, map_zero, hsπ] at hπw
        have h0 : π (ι (φ₁ x)) = 0 := by rw [← LinearMap.mem_ker, ← hex]; exact ⟨_, rfl⟩
        rwa [h0, zero_add] at hπw
      rw [← hS₃, Finsupp.mem_span_iff_linearCombination] at hy
      obtain ⟨l, hl⟩ := hy
      let x' : Fin n₁ → R := x + ∑ k ∈ l.support, l k • u₃ k
      have hx' : x' ∈ LinearMap.ker φ₁ := by
        rw [LinearMap.mem_ker]
        apply hinj
        rw [map_zero, map_add, map_add, map_sum, map_sum]
        have hsum : ∑ k ∈ l.support, ι (φ₁ (l k • u₃ k)) = s y := by
          rw [← hl]
          change ∑ k ∈ l.support, ι (φ₁ (l k • u₃ k)) = s (∑ k ∈ l.support, l k • k.1)
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul, map_smul, hu₃ k]
        rw [hsum]
        exact hw
      have hw_eq : w = Sum.elim x' 0 + ∑ k ∈ l.support, l k • Sum.elim (-u₃ k) k.1 := by
        ext t
        cases t with
        | inl i =>
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Sum.elim_inl, Pi.neg_apply,
            smul_neg, Finset.sum_neg_distrib, Function.comp_apply, x', x]
          ring
        | inr j =>
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Sum.elim_inr, Pi.zero_apply,
            zero_add, smul_eq_mul]
          have := congrFun hl.symm j
          simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, y, Function.comp_apply] at this
          exact this
      rw [hw_eq]
      refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)
      · let inlMap : (Fin n₁ → R) →ₗ[R] (Fin n₁ ⊕ Fin n₃ → R) :=
          { toFun := fun z => Sum.elim z 0
            map_add' := fun a b => by ext t; cases t <;> simp
            map_smul' := fun r a => by ext t; cases t <;> simp }
        have : Sum.elim x' 0 ∈ (LinearMap.ker φ₁).map inlMap := ⟨x', hx', rfl⟩
        rw [← hS₁, Submodule.map_span] at this
        exact Submodule.span_mono (by
          rintro _ ⟨a, ha, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))) this
      · exact Submodule.subset_span (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨k, Finset.mem_attach _ k, rfl⟩))
    · rw [Submodule.span_le]
      intro w hw
      rcases Finset.mem_union.mp hw with h1 | h2
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
        have hxker : x ∈ LinearMap.ker φ₁ := hS₁ ▸ Submodule.subset_span hx
        change ι (φ₁ x) + s 0 = 0
        rw [LinearMap.mem_ker.mp hxker, map_zero, map_zero, add_zero]
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
        change ι (φ₁ (-u₃ k)) + s k.1 = 0
        rw [map_neg, map_neg, hu₃ k, neg_add_cancel]
  let eσ : (Fin (n₁ + n₃) → R) ≃ₗ[R] (Fin n₁ ⊕ Fin n₃ → R) :=
    LinearEquiv.funCongrLeft R R finSumFinEquiv
  refine isFP_iff_fg_ker.mpr ⟨n₁ + n₃, Φ.comp eσ.toLinearMap, hΦ_surj.comp eσ.surjective, ?_⟩
  have hker' : LinearMap.ker (Φ.comp eσ.toLinearMap) = (LinearMap.ker Φ).map eσ.symm.toLinearMap := by
    ext v
    simp [LinearMap.mem_ker]
  rw [hker']
  exact Submodule.FG.map _ ⟨T, hkerΦ.symm⟩

lemma isCoherent_of_equiv {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (h : IsCoherentMod R M₁) (e : M₁ ≃ₗ[R] M₂) : IsCoherentMod R M₂ := by
  have := h.1
  refine ⟨Module.Finite.equiv e, fun N hN => ?_⟩
  have hN1 : (N.map e.symm.toLinearMap).FG := hN.map _
  have hfp := h.2 _ hN1
  refine isFP_of_equiv hfp
    { toFun := fun x => ⟨e x.1, by
        obtain ⟨y, hy, hyx⟩ := x.2
        have h1 : e x.1 = y := by
          rw [← hyx]
          exact e.apply_symm_apply y
        rwa [h1]⟩
      invFun := fun x => ⟨e.symm x.1, ⟨x.1, x.2, rfl⟩⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
      map_add' := fun x y => Subtype.ext (map_add e x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul e r x.1) }

/-- Coherent modules are closed under extensions (`spectral-main.tex` L6279–6283). -/
lemma isCoherent_of_exact {R M₁ M₂ M₃ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (h₁ : IsCoherentMod R M₁) (h₃ : IsCoherentMod R M₃)
    (ι : M₁ →ₗ[R] M₂) (π : M₂ →ₗ[R] M₃)
    (hinj : Function.Injective ι) (hsurj : Function.Surjective π)
    (hex : LinearMap.range ι = LinearMap.ker π) : IsCoherentMod R M₂ := by
  have hfin₂ : Module.Finite R M₂ := by
    have := h₁.1
    have := h₃.1
    exact Module.Finite.of_exact (LinearMap.exact_iff.mpr hex.symm) hsurj
  refine ⟨hfin₂, fun N hN => ?_⟩
  let N₃ : Submodule R M₃ := N.map π
  have hN₃_fg : N₃.FG := hN.map π
  have hN₃_fp : IsFP R N₃ := h₃.2 N₃ hN₃_fg
  let πN : N →ₗ[R] N₃ :=
    { toFun := fun x => ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add π x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul π r x.1) }
  have hπN_surj : Function.Surjective πN := by
    rintro ⟨y, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
  -- `ker πN` is finitely generated since `N` is FG and `N₃` is FP.
  obtain ⟨S, hS⟩ := hN
  let n := Fintype.card S
  let equiv : Fin n ≃ S := (Fintype.equivFin S).symm
  let φN : (Fin n → R) →ₗ[R] N :=
    (Pi.basisFun R (Fin n)).constr R fun i => ⟨(equiv i).1, hS ▸ Submodule.subset_span (equiv i).2⟩
  have hφN_surj : Function.Surjective φN := by
    intro ⟨x, hx⟩
    rw [← hS, Finsupp.mem_span_iff_linearCombination] at hx
    obtain ⟨l, hl⟩ := hx
    refine ⟨fun i => l (equiv i), Subtype.ext ?_⟩
    rw [← (Pi.basisFun R (Fin n)).sum_repr (fun i => l (equiv i)), map_sum]
    simp only [Pi.basisFun_repr, map_smul, φN, Module.Basis.constr_basis, Submodule.coe_sum,
      Submodule.coe_smul_of_tower]
    rw [← hl]
    change ∑ i : Fin n, l (equiv i) • (equiv i).1 = ∑ s ∈ l.support, l s • s.1
    rw [Equiv.sum_comp equiv (fun s : S => l s • s.1)]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun s _ hs => by
      simp [Finsupp.notMem_support_iff.mp hs]
  have hker_fg : (LinearMap.ker (πN.comp φN)).FG :=
    isFP_ker_fg_of_surj hN₃_fp (πN.comp φN) (hπN_surj.comp hφN_surj)
  have hkerπN_fg : (LinearMap.ker πN).FG := by
    have heq : LinearMap.ker πN = (LinearMap.ker (πN.comp φN)).map φN := by
      ext x
      simp only [LinearMap.mem_ker, Submodule.mem_map, LinearMap.comp_apply]
      constructor
      · intro hx; obtain ⟨v, rfl⟩ := hφN_surj x; exact ⟨v, hx, rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact hv
    rw [heq]; exact hker_fg.map φN
  -- Identify `ker πN` with a submodule `N₁ ≤ M₁` via `ι`.
  let N₁ : Submodule R M₁ := N.comap ι
  let e₁ : N₁ ≃ₗ[R] LinearMap.ker πN :=
    { toFun := fun x => ⟨⟨ι x.1, x.2⟩, Subtype.ext (by
        change π (ι x.1) = 0; rw [← LinearMap.mem_ker, ← hex]; exact ⟨x.1, rfl⟩)⟩
      invFun := fun y =>
        let hy : y.1.1 ∈ LinearMap.range ι := hex.symm ▸ (congrArg Subtype.val y.2)
        ⟨hy.choose, by change ι hy.choose ∈ N; rw [hy.choose_spec]; exact y.1.2⟩
      left_inv := fun x => Subtype.ext (hinj (by
        have hy : ι x.1 ∈ LinearMap.range ι := ⟨x.1, rfl⟩
        exact hy.choose_spec))
      right_inv := fun y => Subtype.ext (Subtype.ext (by
        have hy : y.1.1 ∈ LinearMap.range ι := hex.symm ▸ (congrArg Subtype.val y.2)
        exact hy.choose_spec))
      map_add' := fun x y => Subtype.ext (Subtype.ext (map_add ι x.1 y.1))
      map_smul' := fun r x => Subtype.ext (Subtype.ext (map_smul ι r x.1)) }
  have hN₁_fg : N₁.FG := by
    have h1 : (⊤ : Submodule R (LinearMap.ker πN)).FG :=
      (Submodule.fg_top _).mpr hkerπN_fg
    have h2 : (⊤ : Submodule R N₁).FG := by
      have : (⊤ : Submodule R N₁) = (⊤ : Submodule R (LinearMap.ker πN)).map e₁.symm.toLinearMap := by
        rw [Submodule.map_top, LinearEquiv.range]
      rw [this]; exact h1.map _
    exact (Submodule.fg_top _).mp h2
  have hN₁_fp : IsFP R N₁ := h₁.2 N₁ hN₁_fg
  have hkerπN_fp : IsFP R (LinearMap.ker πN) := isFP_of_equiv hN₁_fp e₁
  exact isFP_of_exact hkerπN_fp hN₃_fp (LinearMap.ker πN).subtype πN
    Subtype.val_injective hπN_surj (by simp)

/-- Every valuation domain is coherent as a module over itself. -/
lemma ValDomain.isCoherent_self {V : Type*} [CommRing V] [IsDomain V] (D : ValDomain V) :
    IsCoherentMod V V := by
  refine ⟨Module.Finite.self V, fun I hI => ?_⟩
  obtain ⟨c, hc⟩ := (D.fg_ideal_principal I hI).principal
  by_cases hc0 : c = 0
  · refine ⟨1, 0, 0, ⟨?_⟩⟩
    have hbot : I = ⊥ := by rw [hc, hc0, Submodule.span_singleton_eq_bot]
    refine
      { toFun := fun _ => 0
        invFun := fun _ => 0
        left_inv := fun x => by
          obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
          have : v = 0 := funext fun i => i.elim0
          rw [this, map_zero]
        right_inv := fun ⟨x, hx⟩ => by rw [hbot] at hx; exact Subtype.ext hx.symm
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp }
  · refine ⟨0, 1, 0, ⟨?_⟩⟩
    let e0 : ((Fin 1 → V) ⧸ LinearMap.range (0 : (Fin 0 → V) →ₗ[V] (Fin 1 → V))) ≃ₗ[V] V :=
      (Submodule.quotEquivOfEq _ ⊥ (by simp)).trans
        ((Submodule.quotEquivOfEqBot ⊥ rfl).trans (LinearEquiv.funUnique (Fin 1) V V))
    have hmem : ∀ a : V, a * c ∈ I := fun a => by
      rw [hc]; exact Ideal.mem_span_singleton.mpr ⟨a, mul_comm a c⟩
    have hdiv : ∀ x : I, c ∣ x.1 := fun ⟨x, hx⟩ => by
      rw [hc] at hx; exact Ideal.mem_span_singleton.mp hx
    refine e0.trans
      { toFun := fun a => ⟨a * c, hmem a⟩
        invFun := fun x => (hdiv x).choose
        left_inv := fun a =>
          mul_left_cancel₀ hc0 ((hdiv ⟨a * c, hmem a⟩).choose_spec.symm.trans (mul_comm a c))
        right_inv := fun x => Subtype.ext (by
          change (hdiv x).choose * c = x.1
          rw [mul_comm]; exact (hdiv x).choose_spec.symm)
        map_add' := fun a b => Subtype.ext (add_mul a b c)
        map_smul' := fun r a => Subtype.ext (by simp [mul_assoc]) }

/-- Quotient of a coherent ring by a finitely generated ideal is coherent as a module over the
original ring (`spectral-main.tex` L6270–6276). -/
lemma isCoherent_quot_of_fg {R : Type*} [CommRing R] (hR : IsCoherentMod R R)
    (I : Ideal R) (hI : I.FG) : IsCoherentMod R (R ⧸ I) := by
  have hfin : Module.Finite R (R ⧸ I) := Module.Finite.of_surjective (Ideal.Quotient.mkₐ R I).toLinearMap
    Ideal.Quotient.mk_surjective
  refine ⟨hfin, fun N hN => ?_⟩
  -- Pull `N` back to an ideal `J ≤ R` containing `I`.
  let J : Ideal R := N.comap (Ideal.Quotient.mkₐ R I).toLinearMap
  obtain ⟨S, hS⟩ := hN
  choose lift hlift using fun x : S => Ideal.Quotient.mk_surjective x.1
  obtain ⟨SI, hSI⟩ := hI
  have hJ_fg : J.FG := by
    refine ⟨S.attach.image lift ∪ SI, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h1
        change Ideal.Quotient.mk I (lift s) ∈ N
        rw [hlift s]; exact hS ▸ Submodule.subset_span s.2
      · change Ideal.Quotient.mk I x ∈ N
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hSI ▸ Submodule.subset_span h2)]
        exact N.zero_mem
    · intro x hx
      have hxN : Ideal.Quotient.mk I x ∈ Submodule.span R (S : Set (R ⧸ I)) := hS ▸ hx
      rw [Finsupp.mem_span_iff_linearCombination] at hxN
      obtain ⟨l, hl⟩ := hxN
      let y : R := ∑ s ∈ l.support, l s * lift s
      have hdiff : x - y ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, ← hl]
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        simp only [y, map_sum, map_mul, hlift]
        refine Finset.sum_congr rfl fun s _ => ?_
        exact (Algebra.smul_def (l s) s.1).symm
      have hx_eq : x = y + (x - y) := (add_sub_cancel y x).symm
      rw [hx_eq]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun s _ => ?_) ?_
      · rw [← smul_eq_mul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨s, Finset.mem_attach _ s, rfl⟩)))
      · rw [← hSI] at hdiff
        exact Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right) hdiff
  -- `J` is FP over `R`, and `N ≃ J / I` where `I` is FG, so `N` is FP over `R`.
  obtain ⟨n, φ, hφ_surj, hφ_ker⟩ := isFP_iff_fg_ker.mp (hR.2 J hJ_fg)
  let π : J →ₗ[R] N :=
    { toFun := fun x => ⟨Ideal.Quotient.mk I x.1, x.2⟩
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul (Ideal.Quotient.mkₐ R I) r x.1) }
  have hπ_surj : Function.Surjective π := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨⟨x, hy⟩, rfl⟩
  refine isFP_iff_fg_ker.mpr ⟨n, π.comp φ, hπ_surj.comp hφ_surj, ?_⟩
  -- `ker (π ∘ φ) = φ⁻¹(ker π)` is generated by `ker φ` and lifts of `SI` to `Fin n → R`.
  have hSI_in_J : ∀ a : SI, a.1 ∈ J := fun a => by
    change Ideal.Quotient.mk I a.1 ∈ N
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hSI ▸ Submodule.subset_span a.2)]
    exact N.zero_mem
  choose preI hpreI using fun a : SI => hφ_surj ⟨a.1, hSI_in_J a⟩
  obtain ⟨SK, hSK⟩ := hφ_ker
  refine ⟨SK ∪ SI.attach.image preI, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · have : v ∈ LinearMap.ker φ := hSK ▸ Submodule.subset_span h1
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
        LinearMap.mem_ker.mp this, map_zero]
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h2
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, hpreI a]
      exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr (hSI ▸ Submodule.subset_span a.2))
  · intro v hv
    have hmemI : (φ v).1 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hv)
    rw [← hSI, Finsupp.mem_span_iff_linearCombination] at hmemI
    obtain ⟨l, hl⟩ := hmemI
    let w : Fin n → R := ∑ a ∈ l.support, l a • preI a
    have hvw : v - w ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      apply Subtype.ext
      rw [map_sum]
      simp only [map_smul, hpreI, Submodule.coe_sum, Submodule.coe_smul_of_tower]
      exact hl.symm
    have hv_eq : v = (v - w) + w := (sub_add_cancel v w).symm
    rw [hv_eq]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_)
    · rw [← hSK] at hvw
      exact Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_left) hvw
    · exact Submodule.subset_span (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨a, Finset.mem_attach _ a, rfl⟩))

/-- `IsCoherentMod` is preserved under finite products (`M₁ × M₂`). -/
lemma isCoherent_prod {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (h₁ : IsCoherentMod R M₁) (h₂ : IsCoherentMod R M₂) : IsCoherentMod R (M₁ × M₂) :=
  isCoherent_of_exact h₁ h₂ (LinearMap.inl R M₁ M₂) (LinearMap.snd R M₁ M₂)
    LinearMap.inl_injective Prod.snd_surjective (by ext ⟨x, y⟩; simp [eq_comm])

lemma isCoherent_fin_fun {R : Type*} [CommRing R] (hR : IsCoherentMod R R) :
    ∀ n : ℕ, IsCoherentMod R (Fin n → R)
  | 0 => by
    refine ⟨Module.finite_def.mpr ⟨∅, by ext x; simp [Subsingleton.elim x 0]⟩, fun N _ => ?_⟩
    exact isFP_of_equiv (isFP_free R 0)
      { toFun := fun _ => 0, invFun := fun _ => 0,
        left_inv := fun x => funext fun i => i.elim0,
        right_inv := fun ⟨x, _⟩ => Subtype.ext (funext fun i => i.elim0),
        map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
  | n + 1 => by
    let e : (R × (Fin n → R)) ≃ₗ[R] (Fin (n + 1) → R) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun v => (v 0, Fin.tail v)
        left_inv := fun ⟨a, v⟩ => by ext <;> simp
        right_inv := fun v => Fin.cons_self_tail v
        map_add' := fun p q => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        map_smul' := fun r p => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    exact isCoherent_of_equiv (isCoherent_prod hR (isCoherent_fin_fun hR n)) e

/-- Over a coherent ring `R`, every finitely presented module is coherent. -/
lemma isCoherent_of_isFP {R M : Type*} [CommRing R] (hR : IsCoherentMod R R)
    [AddCommGroup M] [Module R M] (hM : IsFP R M) : IsCoherentMod R M := by
  obtain ⟨n, φ, hsurj, hker⟩ := isFP_iff_fg_ker.mp hM
  have hfin : Module.Finite R M := Module.Finite.of_surjective φ hsurj
  refine ⟨hfin, fun N hN => ?_⟩
  -- Pull `N` back to `Fin n → R`; its preimage is generated by `ker φ` and lifts of generators of `N`.
  let K := N.comap φ
  obtain ⟨SN, hSN⟩ := hN
  choose lift hlift using fun x : SN => hsurj x.1
  obtain ⟨SK, hSK⟩ := hker
  have hK_fg : K.FG := by
    refine ⟨SN.attach.image lift ∪ SK, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h1
        change φ (lift s) ∈ N; rw [hlift s]; exact hSN ▸ Submodule.subset_span s.2
      · have : v ∈ LinearMap.ker φ := hSK ▸ Submodule.subset_span h2
        change φ v ∈ N; rw [LinearMap.mem_ker.mp this]; exact N.zero_mem
    · intro v hv
      have hvN : φ v ∈ Submodule.span R (SN : Set M) := hSN ▸ hv
      rw [Finsupp.mem_span_iff_linearCombination] at hvN
      obtain ⟨l, hl⟩ := hvN
      let w : Fin n → R := ∑ s ∈ l.support, l s • lift s
      have hvw : v - w ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero, ← hl]
        simp only [w, map_sum, map_smul, hlift]
        rfl
      rw [show v = w + (v - w) by abel]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_) ?_
      · exact Submodule.subset_span (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨s, Finset.mem_attach _ s, rfl⟩))
      · rw [← hSK] at hvw
        exact Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right) hvw
  have hK_fp : IsFP R K := (isCoherent_fin_fun hR n).2 K hK_fg
  obtain ⟨k, ψ, hψ_surj, hψ_ker⟩ := isFP_iff_fg_ker.mp hK_fp
  let π : K →ₗ[R] N :=
    { toFun := fun v => ⟨φ v.1, v.2⟩
      map_add' := fun a b => Subtype.ext (map_add φ a.1 b.1)
      map_smul' := fun r a => Subtype.ext (map_smul φ r a.1) }
  have hπ_surj : Function.Surjective π := by
    rintro ⟨y, hy⟩; obtain ⟨v, rfl⟩ := hsurj y; exact ⟨⟨v, hy⟩, rfl⟩
  refine isFP_iff_fg_ker.mpr ⟨k, π.comp ψ, hπ_surj.comp hψ_surj, ?_⟩
  have hSK_in_K : ∀ a : SK, a.1 ∈ K := fun a => by
    change φ a.1 ∈ N
    rw [LinearMap.mem_ker.mp (hSK ▸ Submodule.subset_span a.2)]
    exact N.zero_mem
  choose preK hpreK using fun a : SK => hψ_surj ⟨a.1, hSK_in_K a⟩
  obtain ⟨Sψ, hSψ⟩ := hψ_ker
  refine ⟨Sψ ∪ SK.attach.image preK, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · have huψ : u ∈ LinearMap.ker ψ := hSψ ▸ Submodule.subset_span h1
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
        LinearMap.mem_ker.mp huψ, map_zero]
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h2
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, hpreK a]
      exact Subtype.ext (LinearMap.mem_ker.mp (hSK ▸ Submodule.subset_span a.2))
  · intro u hu
    have hmem : (ψ u).1 ∈ LinearMap.ker φ := congrArg Subtype.val hu
    rw [← hSK, Finsupp.mem_span_iff_linearCombination] at hmem
    obtain ⟨l, hl⟩ := hmem
    let w : Fin k → R := ∑ a ∈ l.support, l a • preK a
    have huw : u - w ∈ LinearMap.ker ψ := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      apply Subtype.ext
      rw [map_sum]
      simp only [map_smul, hpreK, Submodule.coe_sum, Submodule.coe_smul_of_tower]
      exact hl.symm
    rw [show u = (u - w) + w by abel]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_)
    · rw [← hSψ] at huw
      exact Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_left) huw
    · exact Submodule.subset_span (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨a, Finset.mem_attach _ a, rfl⟩))

/-- Over a coherent ring `R`, the intersection of two FG submodules of an FP module is FG. -/
lemma fg_inf_of_coherent {R M : Type*} [CommRing R] (hR : IsCoherentMod R R)
    [AddCommGroup M] [Module R M] (hM : IsFP R M)
    {N₁ N₂ : Submodule R M} (h₁ : N₁.FG) (h₂ : N₂.FG) : (N₁ ⊓ N₂).FG := by
  have hMcoh := isCoherent_of_isFP hR hM
  -- `N₁ + N₂` is FG, hence FP. Look at `N₁ × N₂ → N₁ + N₂`, `(a, b) ↦ a - b`, whose kernel is `≃ N₁ ⊓ N₂`.
  have hsum_fp : IsFP R ↥(N₁ ⊔ N₂) := hMcoh.2 (N₁ ⊔ N₂) (h₁.sup h₂)
  obtain ⟨S₁, hS₁⟩ := h₁
  obtain ⟨S₂, hS₂⟩ := h₂
  let n₁ := Fintype.card S₁; let n₂ := Fintype.card S₂
  let e₁ : Fin n₁ ≃ S₁ := (Fintype.equivFin S₁).symm
  let e₂ : Fin n₂ ≃ S₂ := (Fintype.equivFin S₂).symm
  let φ₁ : (Fin n₁ → R) →ₗ[R] N₁ :=
    (Pi.basisFun R (Fin n₁)).constr R fun i => ⟨(e₁ i).1, hS₁ ▸ Submodule.subset_span (e₁ i).2⟩
  let φ₂ : (Fin n₂ → R) →ₗ[R] N₂ :=
    (Pi.basisFun R (Fin n₂)).constr R fun j => ⟨(e₂ j).1, hS₂ ▸ Submodule.subset_span (e₂ j).2⟩
  have hφ₁_surj : Function.Surjective φ₁ := by
    intro ⟨x, hx⟩
    rw [← hS₁, Finsupp.mem_span_iff_linearCombination] at hx
    obtain ⟨l, hl⟩ := hx
    refine ⟨fun i => l (e₁ i), Subtype.ext ?_⟩
    rw [← (Pi.basisFun R (Fin n₁)).sum_repr (fun i => l (e₁ i)), map_sum]
    simp only [Pi.basisFun_repr, map_smul, φ₁, Module.Basis.constr_basis, Submodule.coe_sum,
      Submodule.coe_smul_of_tower]
    rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum,
      Equiv.sum_comp e₁ (fun s : S₁ => l s • s.1)]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun s _ hs => by
      simp [Finsupp.notMem_support_iff.mp hs]
  have hφ₂_surj : Function.Surjective φ₂ := by
    intro ⟨x, hx⟩
    rw [← hS₂, Finsupp.mem_span_iff_linearCombination] at hx
    obtain ⟨l, hl⟩ := hx
    refine ⟨fun j => l (e₂ j), Subtype.ext ?_⟩
    rw [← (Pi.basisFun R (Fin n₂)).sum_repr (fun j => l (e₂ j)), map_sum]
    simp only [Pi.basisFun_repr, map_smul, φ₂, Module.Basis.constr_basis, Submodule.coe_sum,
      Submodule.coe_smul_of_tower]
    rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum,
      Equiv.sum_comp e₂ (fun s : S₂ => l s • s.1)]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun s _ hs => by
      simp [Finsupp.notMem_support_iff.mp hs]
  let eσ : (Fin (n₁ + n₂) → R) ≃ₗ[R] (Fin n₁ ⊕ Fin n₂ → R) :=
    LinearEquiv.funCongrLeft R R finSumFinEquiv
  let Ψ : (Fin (n₁ + n₂) → R) →ₗ[R] ↥(N₁ ⊔ N₂) :=
    { toFun := fun v =>
        ⟨(φ₁ (eσ v ∘ Sum.inl)).1 - (φ₂ (eσ v ∘ Sum.inr)).1,
          Submodule.sub_mem _ (Submodule.mem_sup_left (φ₁ _).2) (Submodule.mem_sup_right (φ₂ _).2)⟩
      map_add' := fun a b => Subtype.ext (by
        show (φ₁ ((eσ a ∘ Sum.inl) + (eσ b ∘ Sum.inl))).1 -
             (φ₂ ((eσ a ∘ Sum.inr) + (eσ b ∘ Sum.inr))).1 = _
        simp only [map_add, Submodule.coe_add]; abel)
      map_smul' := fun r a => Subtype.ext (by
        show (φ₁ (r • (eσ a ∘ Sum.inl))).1 - (φ₂ (r • (eσ a ∘ Sum.inr))).1 = _
        simp only [map_smul, Submodule.coe_smul_of_tower, smul_sub]; rfl) }
  have hΨ_surj : Function.Surjective Ψ := by
    rintro ⟨z, hz⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨u, hu⟩ := hφ₁_surj ⟨x, hx⟩
    obtain ⟨v, hv⟩ := hφ₂_surj ⟨-y, N₂.neg_mem hy⟩
    refine ⟨eσ.symm (Sum.elim u v), Subtype.ext ?_⟩
    change (φ₁ ((eσ (eσ.symm (Sum.elim u v))) ∘ Sum.inl)).1 -
           (φ₂ ((eσ (eσ.symm (Sum.elim u v))) ∘ Sum.inr)).1 = x + y
    rw [eσ.apply_symm_apply]
    have h1 : (Sum.elim u v) ∘ Sum.inl = u := rfl
    have h2 : (Sum.elim u v) ∘ Sum.inr = v := rfl
    rw [h1, h2, hu, hv]; simp
  have hkerΨ : (LinearMap.ker Ψ).FG := isFP_ker_fg_of_surj hsum_fp Ψ hΨ_surj
  -- Map `ker Ψ` to `M` via `v ↦ (φ₁ (eσ v ∘ Sum.inl)).1`; its image is precisely `N₁ ⊓ N₂`!
  let π₁ : (Fin (n₁ + n₂) → R) →ₗ[R] M :=
    { toFun := fun v => (φ₁ (eσ v ∘ Sum.inl)).1
      map_add' := fun a b => by
        show (φ₁ ((eσ a ∘ Sum.inl) + (eσ b ∘ Sum.inl))).1 = _; simp [map_add]
      map_smul' := fun r a => by
        show (φ₁ (r • (eσ a ∘ Sum.inl))).1 = _; simp [map_smul] }
  have himg : (LinearMap.ker Ψ).map π₁ = N₁ ⊓ N₂ := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_inf]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have heq : (φ₁ (eσ v ∘ Sum.inl)).1 = (φ₂ (eσ v ∘ Sum.inr)).1 :=
        sub_eq_zero.mp (congrArg Subtype.val hv)
      exact ⟨(φ₁ _).2, by change (φ₁ (eσ v ∘ Sum.inl)).1 ∈ N₂; rw [heq]; exact (φ₂ _).2⟩
    · rintro ⟨hx₁, hx₂⟩
      obtain ⟨u, hu⟩ := hφ₁_surj ⟨x, hx₁⟩
      obtain ⟨v, hv⟩ := hφ₂_surj ⟨x, hx₂⟩
      refine ⟨eσ.symm (Sum.elim u v), ?_, ?_⟩
      · apply Subtype.ext
        change (φ₁ (eσ (eσ.symm (Sum.elim u v)) ∘ Sum.inl)).1 -
               (φ₂ (eσ (eσ.symm (Sum.elim u v)) ∘ Sum.inr)).1 = 0
        rw [eσ.apply_symm_apply]
        have h1 : (Sum.elim u v) ∘ Sum.inl = u := rfl
        have h2 : (Sum.elim u v) ∘ Sum.inr = v := rfl
        rw [h1, h2, hu, hv, sub_self]
      · change (φ₁ (eσ (eσ.symm (Sum.elim u v)) ∘ Sum.inl)).1 = x
        rw [eσ.apply_symm_apply]
        have h1 : (Sum.elim u v) ∘ Sum.inl = u := rfl
        rw [h1, hu]
  rw [← himg]
  exact hkerΨ.map π₁

end Coherence

/-! ## Transfer of finite presentation & coherence along surjective ring homs -/

section SurjTransfer

/-- Transfer of `IsFP` along a surjective ring hom with finitely generated kernel. -/
lemma isFP_compHom_iff {R S M : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hsurj : Function.Surjective f) (hker : (RingHom.ker f).FG)
    [AddCommGroup M] [Module S M] :
    @IsFP R _ M _ (Module.compHom M f) ↔ IsFP S M := by
  let : Module R M := Module.compHom M f
  have hsmul : ∀ (r : R) (m : M), r • m = f r • m := fun _ _ => rfl
  constructor
  · intro hR
    obtain ⟨n, φ, hφ_surj, ⟨SK, hSK⟩⟩ := isFP_iff_fg_ker.mp hR
    -- `φ : (Fin n → R) →ₗ[R] M` factors through `f^n : (Fin n → R) → (Fin n → S)`.
    choose lift hlift using fun s : S => hsurj s
    let ψ : (Fin n → S) →ₗ[S] M :=
      (Pi.basisFun S (Fin n)).constr S fun i => φ (Pi.single i 1)
    have hψ_comp : ∀ v : Fin n → R, ψ (fun i => f (v i)) = φ v := by
      intro v
      have hv : v = ∑ i : Fin n, v i • Pi.single i 1 := by
        simpa [Pi.basisFun_apply] using ((Pi.basisFun R (Fin n)).sum_repr v).symm
      conv_rhs => rw [hv, map_sum]
      have hfv : (fun i => f (v i)) = ∑ i : Fin n, f (v i) • (Pi.single i 1 : Fin n → S) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hfv, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, hsmul]
      simp [ψ]
    have hψ_surj : Function.Surjective ψ := by
      intro m
      obtain ⟨v, rfl⟩ := hφ_surj m
      exact ⟨fun i => f (v i), hψ_comp v⟩
    refine isFP_iff_fg_ker.mpr ⟨n, ψ, hψ_surj, ?_⟩
    refine ⟨SK.image (fun v i => f (v i)), le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      rw [SetLike.mem_coe, LinearMap.mem_ker, hψ_comp]
      exact LinearMap.mem_ker.mp (hSK ▸ Submodule.subset_span hv)
    · intro w hw
      let v : Fin n → R := fun i => lift (w i)
      have hfv : (fun i => f (v i)) = w := funext fun i => hlift (w i)
      have hvker : v ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker, ← hψ_comp, hfv]; exact hw
      rw [← hSK, Finsupp.mem_span_iff_linearCombination] at hvker
      obtain ⟨l, hl⟩ := hvker
      have hw_eq : w = ∑ s ∈ l.support, f (l s) • (fun i => f (s.1 i)) := by
        rw [← hfv, ← hl]
        ext i
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        simp [Finset.sum_apply]
      rw [hw_eq]
      refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (Finset.mem_image_of_mem _ s.2)
  · intro hS
    obtain ⟨n, ψ, hψ_surj, ⟨SK, hSK⟩⟩ := isFP_iff_fg_ker.mp hS
    let fn : (Fin n → R) → (Fin n → S) := fun v i => f (v i)
    let φ : (Fin n → R) →ₗ[R] M :=
      { toFun := fun v => ψ (fn v)
        map_add' := fun a b => by
          have : fn (a + b) = fn a + fn b := funext fun i => map_add f (a i) (b i)
          rw [this, map_add]
        map_smul' := fun r a => by
          have : fn (r • a) = f r • fn a := funext fun i => map_mul f r (a i)
          change ψ (fn (r • a)) = f r • ψ (fn a)
          rw [this, map_smul] }
    have hφ_surj : Function.Surjective φ := by
      intro m
      obtain ⟨w, rfl⟩ := hψ_surj m
      choose lift hlift using fun i : Fin n => hsurj (w i)
      exact ⟨lift, by change ψ (fn lift) = ψ w; congr 1; exact funext hlift⟩
    refine isFP_iff_fg_ker.mpr ⟨n, φ, hφ_surj, ?_⟩
    obtain ⟨SI, hSI⟩ := hker
    choose liftK hliftK using fun s : SK => fun i : Fin n => hsurj (s.1 i)
    let T : Finset (Fin n → R) :=
      SK.attach.image liftK ∪
        (Finset.univ ×ˢ SI).image fun p : Fin n × R => Pi.single p.1 p.2
    refine ⟨T, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h1
        have hfs : fn (liftK s) = s.1 := funext fun i => hliftK s i
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        change ψ (fn (liftK s)) = 0
        rw [hfs]
        exact LinearMap.mem_ker.mp (hSK ▸ Submodule.subset_span s.2)
      · obtain ⟨⟨i, r⟩, hr, rfl⟩ := Finset.mem_image.mp h2
        have hfr : f r = 0 := RingHom.mem_ker.mp (hSI ▸ Submodule.subset_span (Finset.mem_product.mp hr).2)
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        change ψ (fn (Pi.single i r)) = 0
        have h0 : fn (Pi.single i r) = 0 := by
          ext j; by_cases hij : j = i
          · subst hij; simp [fn, hfr]
          · simp [fn, hij]
        rw [h0, map_zero]
    · intro v hv
      have hfv : fn v ∈ LinearMap.ker ψ := hv
      rw [← hSK, Finsupp.mem_span_iff_linearCombination] at hfv
      obtain ⟨l, hl⟩ := hfv
      choose liftL hliftL using fun s : SK => hsurj (l s)
      let w : Fin n → R := ∑ s ∈ l.support, liftL s • liftK s
      have hdiff : ∀ i : Fin n, v i - w i ∈ RingHom.ker f := by
        intro i
        rw [RingHom.mem_ker, map_sub, sub_eq_zero]
        have h1 : f (v i) = (∑ s ∈ l.support, l s • s.1) i := by
          have := congrFun hl.symm i
          simpa [Finsupp.linearCombination_apply, Finsupp.sum] using this
        rw [h1]
        simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
          hliftL, hliftK]
      rw [show v = w + ∑ i : Fin n, Pi.single i (v i - w i) by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_)
        (Submodule.sum_mem _ fun i _ => ?_)
      · exact Submodule.subset_span (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨s, Finset.mem_attach _ s, rfl⟩))
      · have hi := hdiff i
        rw [← hSI, Finsupp.mem_span_iff_linearCombination] at hi
        obtain ⟨c, hc⟩ := hi
        rw [← hc, Finsupp.linearCombination_apply, Finsupp.sum]
        have hsingle : (Pi.single i (∑ a ∈ c.support, c a * a.1) : Fin n → R) =
            ∑ a ∈ c.support, c a • Pi.single i a.1 := by
          ext j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        simp only [smul_eq_mul]
        rw [hsingle]
        refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(i, a.1), Finset.mem_product.mpr ⟨Finset.mem_univ i, a.2⟩, rfl⟩))

/-- Transfer of `IsCoherentMod` along a surjective ring hom with finitely generated kernel. -/
lemma isCoherent_compHom_iff {R S M : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hsurj : Function.Surjective f) (hker : (RingHom.ker f).FG)
    [AddCommGroup M] [Module S M] :
    @IsCoherentMod R _ M _ (Module.compHom M f) ↔ IsCoherentMod S M := by
  let : Module R M := Module.compHom M f
  have hsub_eq : ∀ N : Submodule R M, ∃ N' : Submodule S M, (N : Set M) = (N' : Set M) := by
    intro N
    let N' : Submodule S M :=
      { carrier := (N : Set M)
        add_mem' := fun ha hb => N.add_mem ha hb
        zero_mem' := N.zero_mem
        smul_mem' := fun s x hx => by
          obtain ⟨r, rfl⟩ := hsurj s
          exact N.smul_mem r hx }
    exact ⟨N', rfl⟩
  let restr (N' : Submodule S M) : Submodule R M :=
    { carrier := (N' : Set M)
      add_mem' := fun ha hb => N'.add_mem ha hb
      zero_mem' := N'.zero_mem
      smul_mem' := fun r x hx => N'.smul_mem (f r) hx }
  have hfg_iff : ∀ (N' : Submodule S M), (restr N').FG ↔ N'.FG := by
    intro N'
    constructor
    · rintro ⟨T, hT⟩
      refine ⟨T, le_antisymm ?_ ?_⟩
      · rw [Submodule.span_le]; intro x hx; change x ∈ restr N'; exact hT ▸ Submodule.subset_span hx
      · intro x hx
        have : x ∈ Submodule.span R (T : Set M) := hT ▸ hx
        rw [Finsupp.mem_span_iff_linearCombination] at this
        obtain ⟨l, hl⟩ := this
        rw [← hl]
        refine Submodule.sum_mem _ fun t _ => ?_
        change f (l t) • t.1 ∈ _
        exact Submodule.smul_mem _ _ (Submodule.subset_span t.2)
    · rintro ⟨T, hT⟩
      refine ⟨T, le_antisymm ?_ ?_⟩
      · rw [Submodule.span_le]; intro x hx; change x ∈ N'; exact hT ▸ Submodule.subset_span hx
      · intro x hx
        have : x ∈ Submodule.span S (T : Set M) := hT ▸ hx
        rw [Finsupp.mem_span_iff_linearCombination] at this
        obtain ⟨l, hl⟩ := this
        rw [← hl]
        refine Submodule.sum_mem _ fun t _ => ?_
        obtain ⟨r, hr⟩ := hsurj (l t)
        rw [← hr]
        exact Submodule.smul_mem _ r (Submodule.subset_span t.2)
  constructor
  · intro ⟨hfin, hcoh⟩
    refine ⟨?_, fun N' hN' => ?_⟩
    · rw [Module.finite_def] at hfin ⊢
      exact (hfg_iff ⊤).mp hfin
    · have hNfg : (restr N').FG := (hfg_iff N').mpr hN'
      have hfpR := hcoh (restr N') hNfg
      exact (isFP_compHom_iff f hsurj hker).mp hfpR
  · intro ⟨hfin, hcoh⟩
    refine ⟨?_, fun N hN => ?_⟩
    · rw [Module.finite_def] at hfin ⊢
      exact (hfg_iff ⊤).mpr hfin
    · obtain ⟨N', hNN'⟩ := hsub_eq N
      have hNeq : N = restr N' := SetLike.coe_injective hNN'
      subst hNeq
      have hN'fg : N'.FG := (hfg_iff N').mp hN
      exact (isFP_compHom_iff f hsurj hker).mpr (hcoh N' hN'fg)

end SurjTransfer

/-! ## Truncated Witt ring `D = A_inf / (p^L, [z])` and `lem:B2length` -/

section TruncWittLength

open scoped OAI.NumberTheory.Beal.Jets

variable (p : Nat.Primes)

local instance : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun hu => (Local.norm_p_lt_one p.val ℂ_[p]).ne (Local.isUnit_iff_norm.mp hu)⟩

/-- The truncated Witt ring `D_L = A_inf / (p^L, [z])`. -/
abbrev TruncWitt (L : ℕ) (z : V0 p) :=
  Ainf p ⧸ Ideal.span {(p.val : Ainf p) ^ L, WittVector.teichmuller p z}

/-- Ideal `(p^k, [z]) ≤ Ainf p`. -/
abbrev truncIdeal (k : ℕ) (z : V0 p) : Ideal (Ainf p) :=
  Ideal.span {(p.val : Ainf p) ^ k, WittVector.teichmuller p z}

lemma truncIdeal_le_of_le {k L : ℕ} (hk : k ≤ L) (z : V0 p) :
    truncIdeal p L z ≤ truncIdeal p k z := by
  rw [truncIdeal, Ideal.span_le]
  intro x hx
  rcases hx with rfl | hx
  · exact Ideal.mem_span_pair.mpr ⟨(p.val : Ainf p) ^ (L - k), 0, by
      rw [zero_mul, add_zero, mul_comm, ← pow_add, Nat.add_sub_of_le hk]⟩
  · rw [Set.mem_singleton_iff] at hx; subst hx
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Canonical quotient ring hom `TruncWitt p L z →+* TruncWitt p k z` for `k ≤ L`. -/
def truncQuot {k L : ℕ} (hk : k ≤ L) (z : V0 p) :
    TruncWitt p L z →+* TruncWitt p k z :=
  Ideal.Quotient.factor (truncIdeal_le_of_le p hk z)

lemma truncQuot_surjective {k L : ℕ} (hk : k ≤ L) (z : V0 p) :
    Function.Surjective (truncQuot p hk z) :=
  Ideal.Quotient.factor_surjective _

lemma ker_truncQuot {k L : ℕ} (hk : k ≤ L) (z : V0 p) :
    RingHom.ker (truncQuot p hk z) =
      Ideal.span {(Ideal.Quotient.mk (truncIdeal p L z) ((p.val : Ainf p) ^ k))} := by
  ext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change Ideal.Quotient.mk (truncIdeal p k z) a = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, truncIdeal, Ideal.mem_span_pair]
  constructor
  · rintro ⟨u, v, huv⟩
    refine ⟨Ideal.Quotient.mk (truncIdeal p L z) u, ?_⟩
    rw [← map_mul, Ideal.Quotient.eq]
    have hdiff : a - (p.val : Ainf p) ^ k * u = WittVector.teichmuller p z * v := by
      linear_combination -huv
    rw [hdiff]
    exact Ideal.mul_mem_right v _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rintro ⟨q, hq⟩
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_pair] at hq
    obtain ⟨c, d, hcd⟩ := hq
    refine ⟨u + c * (p.val : Ainf p) ^ (L - k), d, ?_⟩
    have hpow : (p.val : Ainf p) ^ L = (p.val : Ainf p) ^ k * (p.val : Ainf p) ^ (L - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    linear_combination hcd - c * hpow

lemma ker_truncQuot_fg {k L : ℕ} (hk : k ≤ L) (z : V0 p) :
    (RingHom.ker (truncQuot p hk z)).FG := by
  rw [ker_truncQuot p hk z]
  exact ⟨{Ideal.Quotient.mk (truncIdeal p L z) ((p.val : Ainf p) ^ k)}, by simp⟩

/-- For any `L` and nonzero `z : V0 p`, `TruncWitt p L z` is a coherent ring (`lem:B2length`). -/
lemma isCoherent_truncWitt {z : V0 p} (hz : z ≠ 0) (L : ℕ) :
    IsCoherentMod (TruncWitt p L z) (TruncWitt p L z) := by
  -- Prove `IsCoherentMod (TruncWitt p L z) (TruncWitt p k z)` by induction on `k ≤ L`.
  have hcoh1 : IsCoherentMod (TruncWitt p 1 z) (TruncWitt p 1 z) := by
    have hV : IsCoherentMod (V0 p) (V0 p ⧸ Ideal.span {z}) :=
      isCoherent_quot_of_fg (valDomainV0 p).isCoherent_self (Ideal.span {z}) ⟨{z}, by simp⟩
    have hVz : IsCoherentMod (V0 p ⧸ Ideal.span {z}) (V0 p ⧸ Ideal.span {z}) := by
      refine (isCoherent_compHom_iff (Ideal.Quotient.mk (Ideal.span {z}))
        Ideal.Quotient.mk_surjective ?_).mp hV
      rw [Ideal.mk_ker]; exact ⟨{z}, by simp⟩
    let e : TruncWitt p 1 z ≃+* (V0 p ⧸ Ideal.span {z}) :=
      (Ideal.quotEquivOfEq (by simp)).trans (truncWittModPEquiv p z)
    let : Module (TruncWitt p 1 z) (V0 p ⧸ Ideal.span {z}) := Module.compHom _ e.toRingHom
    have h : IsCoherentMod (TruncWitt p 1 z) (V0 p ⧸ Ideal.span {z}) :=
      (isCoherent_compHom_iff e.toRingHom e.surjective (by
        rw [(RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective]
        exact Submodule.fg_bot)).mpr hVz
    exact isCoherent_of_equiv h
      { toFun := e.symm, invFun := e, left_inv := e.apply_symm_apply, right_inv := e.symm_apply_apply,
        map_add' := map_add e.symm,
        map_smul' := fun r x => by
          show e.symm (e r * x) = r * e.symm x
          rw [map_mul, e.symm_apply_apply] }
  have hstep : ∀ k (hk : k ≤ L),
      @IsCoherentMod (TruncWitt p L z) _ (TruncWitt p k z) _
        (Module.compHom _ (truncQuot p hk z)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      let : Module (TruncWitt p L z) (TruncWitt p 0 z) := Module.compHom _ (truncQuot p hk z)
      have : Subsingleton (TruncWitt p 0 z) := by
        have htop : truncIdeal p 0 z = ⊤ := by
          rw [truncIdeal, pow_zero]
          exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) isUnit_one
        exact Ideal.Quotient.subsingleton_iff.mpr htop
      refine ⟨Module.finite_def.mpr ⟨∅, eq_top_iff.mpr fun x _ => by
        rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩, fun N _ => ?_⟩
      exact isFP_of_equiv (isFP_free _ 0)
        { toFun := fun _ => 0, invFun := fun _ => 0,
          left_inv := fun x => funext fun i => i.elim0,
          right_inv := fun x => Subtype.ext (Subsingleton.elim _ _),
          map_add' := fun _ _ => (add_zero (0 : N)).symm,
          map_smul' := fun r _ => (smul_zero r).symm }
    | succ k ih =>
      intro hk
      let mK : Module (TruncWitt p L z) (TruncWitt p k z) :=
        Module.compHom _ (truncQuot p (Nat.le_of_succ_le hk) z)
      let mK1 : Module (TruncWitt p L z) (TruncWitt p (k + 1) z) :=
        Module.compHom _ (truncQuot p hk z)
      let m1 : Module (TruncWitt p L z) (TruncWitt p 1 z) :=
        Module.compHom _ (truncQuot p (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hk)) z)
      have h1L : @IsCoherentMod (TruncWitt p L z) _ (TruncWitt p 1 z) _ m1 :=
        (isCoherent_compHom_iff (truncQuot p _ z) (truncQuot_surjective p _ z)
          (ker_truncQuot_fg p _ z)).mpr hcoh1
      -- Short exact sequence `0 → TruncWitt p k z --(×p)--> TruncWitt p (k+1) z --(quot)--> TruncWitt p 1 z → 0`.
      let ι : TruncWitt p k z →ₗ[TruncWitt p L z] TruncWitt p (k + 1) z :=
        { toFun := Quotient.lift (fun a => Ideal.Quotient.mk (truncIdeal p (k + 1) z) ((p.val : Ainf p) * a))
            (fun a b hab => by
              have hab' : a - b ∈ truncIdeal p k z := Ideal.Quotient.eq.mp (Quotient.sound hab)
              change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
              rw [Ideal.Quotient.eq, ← mul_sub]
              rw [Ideal.mem_span_pair] at hab' ⊢
              obtain ⟨u, v, huv⟩ := hab'
              refine ⟨u, (p.val : Ainf p) * v, ?_⟩
              rw [pow_succ']; linear_combination (p.val : Ainf p) * huv)
          map_add' := fun x y => by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
            show Ideal.Quotient.mk _ ((p.val : Ainf p) * (a + b)) = _
            rw [mul_add, map_add]; rfl
          map_smul' := fun r x => by
            obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            show Ideal.Quotient.mk _ ((p.val : Ainf p) * (c * a)) =
              Ideal.Quotient.mk _ c * Ideal.Quotient.mk _ ((p.val : Ainf p) * a)
            rw [← map_mul, mul_left_comm] }
      let π : TruncWitt p (k + 1) z →ₗ[TruncWitt p L z] TruncWitt p 1 z :=
        { toFun := truncQuot p (Nat.succ_le_succ (Nat.zero_le k)) z
          map_add' := map_add _
          map_smul' := fun r x => by
            obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            show Ideal.Quotient.mk _ (c * a) = Ideal.Quotient.mk _ c * Ideal.Quotient.mk _ a
            rw [map_mul] }
      have hinj : Function.Injective ι := by
        intro x y hxy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        change Ideal.Quotient.mk _ ((p.val : Ainf p) * a) =
          Ideal.Quotient.mk _ ((p.val : Ainf p) * b) at hxy
        rw [Ideal.Quotient.eq, ← mul_sub, Ideal.mem_span_pair] at hxy
        obtain ⟨u, v, huv⟩ := hxy
        have hreg : (p.val : Ainf p) * ((a - b) - u * (p.val : Ainf p) ^ k) =
            WittVector.teichmuller p z * v := by
          rw [pow_succ'] at huv; linear_combination -huv
        obtain ⟨w, hw⟩ := p_regular_mod_teich p hz hreg
        rw [Ideal.Quotient.eq, Ideal.mem_span_pair]
        exact ⟨u, w, by linear_combination -hw⟩
      have hsurj : Function.Surjective π :=
        truncQuot_surjective p (Nat.succ_le_succ (Nat.zero_le k)) z
      have hex : LinearMap.range ι = LinearMap.ker π := SetLike.ext fun x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [LinearMap.mem_range, LinearMap.mem_ker]
        change (∃ y, ι y = _) ↔ Ideal.Quotient.mk (truncIdeal p 1 z) a = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        change (∃ y, ι y = _) ↔ a ∈ Ideal.span {(p.val : Ainf p) ^ 1, WittVector.teichmuller p z}
        rw [pow_one, Ideal.mem_span_pair]
        constructor
        · rintro ⟨y, hy⟩
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Ideal.Quotient.mk _ ((p.val : Ainf p) * b) = Ideal.Quotient.mk _ a at hy
          rw [Ideal.Quotient.eq, Ideal.mem_span_pair] at hy
          obtain ⟨u, v, huv⟩ := hy
          refine ⟨b - u * (p.val : Ainf p) ^ k, -v, ?_⟩
          rw [pow_succ'] at huv; linear_combination -huv
        · rintro ⟨u, v, huv⟩
          refine ⟨Ideal.Quotient.mk (truncIdeal p k z) u, ?_⟩
          change Ideal.Quotient.mk _ ((p.val : Ainf p) * u) = Ideal.Quotient.mk _ a
          rw [Ideal.Quotient.eq, Ideal.mem_span_pair]
          exact ⟨0, -v, by linear_combination -huv⟩
      exact @isCoherent_of_exact (TruncWitt p L z) (TruncWitt p k z) (TruncWitt p (k + 1) z)
        (TruncWitt p 1 z) _ _ mK _ mK1 _ m1 (ih (Nat.le_of_succ_le hk)) h1L ι π hinj hsurj hex
  have hself := hstep L le_rfl
  -- `truncQuot p le_rfl z = RingHom.id _`, so `Module.compHom` agrees with the standard module.
  have hid : truncQuot p le_rfl z = RingHom.id (TruncWitt p L z) := by
    ext a; rfl
  convert hself using 1
  ext r x
  change r * x = truncQuot p le_rfl z r * x
  rw [hid]; rfl

/-! ## Length `wlen` on finitely presented `TruncWitt p L z`-modules (`lem:B2length`) -/

section WLen

variable {p} {L : ℕ} {z : V0 p}

/-- Canonical ring homomorphism `R →+* Module.End ℤ M` from any `R`-module structure. -/
def smulEndRingHom (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    R →+* Module.End ℤ M where
  toFun r :=
    { toFun := fun m => r • m
      map_add' := fun a b => smul_add r a b
      map_smul' := fun k a => (smul_comm k r a).symm }
  map_one' := by ext m; exact one_smul R m
  map_mul' r s := by ext m; exact mul_smul r s m
  map_zero' := by ext m; exact zero_smul R m
  map_add' r s := by ext m; exact add_smul r s m

/-- For a `TruncWitt p L z`-module killed by `p`, the action factors through `TruncWitt p 1 z`. -/
def liftModPEnd {M : Type*} [AddCommGroup M] [Module (TruncWitt p L z) M]
    (hp : ∀ m : M, (p.val : TruncWitt p L z) • m = 0) :
    TruncWitt p 1 z →+* Module.End ℤ M :=
  Ideal.Quotient.lift (truncIdeal p 1 z)
    ((smulEndRingHom (TruncWitt p L z) M).comp (Ideal.Quotient.mk (truncIdeal p L z)))
    (fun a ha => by
      change a ∈ Ideal.span {(p.val : Ainf p) ^ 1, WittVector.teichmuller p z} at ha
      rw [pow_one, Ideal.mem_span_pair] at ha
      obtain ⟨u, v, rfl⟩ := ha
      ext m
      have h1 : (Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p z)) • m = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))), zero_smul]
      change (Ideal.Quotient.mk (truncIdeal p L z) u * (p.val : TruncWitt p L z) +
        Ideal.Quotient.mk (truncIdeal p L z) v *
          Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p z)) • m = 0
      rw [add_smul, mul_smul, hp m, smul_zero, mul_smul, h1, smul_zero, add_zero])

/-- A `TruncWitt p L z`-module killed by `p` inherits a canonical `V0 p`-module structure
(via `V0 p ↠ V0 p / (z) ≃ TruncWitt p 1 z`). -/
@[instance_reducible]
def v0ModuleOfPKilled {M : Type*} [AddCommGroup M] [Module (TruncWitt p L z) M]
    (hp : ∀ m : M, (p.val : TruncWitt p L z) • m = 0) (_hL : 1 ≤ L) :
    Module (V0 p) M :=
  let e : (V0 p ⧸ Ideal.span {z}) ≃+* TruncWitt p 1 z :=
    (truncWittModPEquiv p z).symm.trans (Ideal.quotEquivOfEq (by simp))
  Module.compHom M (((liftModPEnd hp).comp e.toRingHom).comp (Ideal.Quotient.mk (Ideal.span {z})))

/-- Explicit formula for scalar multiplication under `v0ModuleOfPKilled`. -/
lemma v0ModuleOfPKilled_smul {M : Type*} [AddCommGroup M] [Module (TruncWitt p L z) M]
    (hp : ∀ m : M, (p.val : TruncWitt p L z) • m = 0) (hL : 1 ≤ L) (r : V0 p) (m : M) :
    @HSMul.hSMul (V0 p) M M (@instHSMul _ _ (v0ModuleOfPKilled hp hL).toSMul) r m =
      Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p r) • m := by
  have hcr : truncWittModPEquiv p z (Ideal.Quotient.mk _ (WittVector.teichmuller p r)) =
      Ideal.Quotient.mk (Ideal.span {z}) r := by
    change Ideal.Quotient.mk (Ideal.span {z})
      (WittVector.constantCoeff (WittVector.teichmuller p r)) = _
    rw [constantCoeff_teichmuller]
  have hinv : (truncWittModPEquiv p z).symm (Ideal.Quotient.mk (Ideal.span {z}) r) =
      Ideal.Quotient.mk _ (WittVector.teichmuller p r) := by
    rw [← hcr, RingEquiv.symm_apply_apply]
  change liftModPEnd hp ((Ideal.quotEquivOfEq (by simp))
    ((truncWittModPEquiv p z).symm (Ideal.Quotient.mk (Ideal.span {z}) r))) m = _
  rw [hinv]; rfl

/-- If `M` is `IsFP` over `TruncWitt p L z` (`1 ≤ L`) and killed by `p`, then under
`v0ModuleOfPKilled` it is `ValDomain.IsFPTorsion (V0 p)`. -/
lemma isFPTorsion_of_isFP_pKilled (hz : z ≠ 0) {M : Type*} [AddCommGroup M]
    [mL : Module (TruncWitt p L z) M]
    (hL : 1 ≤ L) (hp : ∀ m : M, (p.val : TruncWitt p L z) • m = 0)
    (hM : IsFP (TruncWitt p L z) M) :
    @ValDomain.IsFPTorsion (V0 p) _ M _ (v0ModuleOfPKilled hp hL) := by
  let e : (V0 p ⧸ Ideal.span {z}) ≃+* TruncWitt p 1 z :=
    (truncWittModPEquiv p z).symm.trans (Ideal.quotEquivOfEq (by simp))
  let : Module (TruncWitt p 1 z) M := Module.compHom M (liftModPEnd hp)
  have hm_eq : Module.compHom M (truncQuot p hL z) = mL := by
    ext r m
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    rfl
  have hM1 : IsFP (TruncWitt p 1 z) M := by
    refine (isFP_compHom_iff (truncQuot p hL z) (truncQuot_surjective p hL z)
      (ker_truncQuot_fg p hL z)).mp ?_
    rwa [hm_eq]
  let : Module (V0 p ⧸ Ideal.span {z}) M := Module.compHom M e.toRingHom
  have hMVz : IsFP (V0 p ⧸ Ideal.span {z}) M := by
    refine (isFP_compHom_iff e.toRingHom e.surjective ?_).mpr hM1
    rw [(RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective]
    exact Submodule.fg_bot
  have hMV0 : @IsFP (V0 p) _ M _ (v0ModuleOfPKilled hp hL) := by
    refine (isFP_compHom_iff (Ideal.Quotient.mk (Ideal.span {z})) Ideal.Quotient.mk_surjective ?_).mpr hMVz
    rw [Ideal.mk_ker]; exact ⟨{z}, by simp⟩
  let : Module (V0 p) M := v0ModuleOfPKilled hp hL
  obtain ⟨m, n, R, ⟨eR⟩⟩ := hMV0
  refine (valDomainV0 p).isFPTorsion_of_annihilator R eR hz fun x => ?_
  show (liftModPEnd hp (e (Ideal.Quotient.mk (Ideal.span {z}) z))) x = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self z), map_zero, map_zero]
  rfl

/-- For an `IsFP` module `M` over `TruncWitt p L z` and an FG submodule `N ≤ M`, `M ⧸ N` is `IsFP`. -/
lemma isFP_quot_of_fg {M : Type*} [AddCommGroup M] [Module (TruncWitt p L z) M]
    (hM : IsFP (TruncWitt p L z) M) {N : Submodule (TruncWitt p L z) M} (hN : N.FG) :
    IsFP (TruncWitt p L z) (M ⧸ N) := by
  obtain ⟨n, φ, hφ_surj, ⟨SK, hSK⟩⟩ := isFP_iff_fg_ker.mp hM
  obtain ⟨SN, hSN⟩ := hN
  choose lift hlift using fun s : SN => hφ_surj s.1
  let ψ := (Submodule.mkQ N).comp φ
  refine isFP_iff_fg_ker.mpr ⟨n, ψ, (Submodule.mkQ_surjective N).comp hφ_surj, ?_⟩
  refine ⟨SK ∪ SN.attach.image lift, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · have hvφ : v ∈ LinearMap.ker φ := hSK ▸ Submodule.subset_span h1
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
        LinearMap.mem_ker.mp hvφ, map_zero]
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h2
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, hlift s, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hSN ▸ Submodule.subset_span s.2
  · intro v hv
    have hφv : φ v ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hv
    rw [← hSN, Finsupp.mem_span_iff_linearCombination] at hφv
    obtain ⟨l, hl⟩ := hφv
    let w := ∑ s ∈ l.support, l s • lift s
    have hvw : v - w ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero, ← hl]
      simp only [w, map_sum, map_smul, hlift]; rfl
    rw [show v = (v - w) + w by abel]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_)
    · rw [← hSK] at hvw
      exact Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_left) hvw
    · exact Submodule.subset_span (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨s, Finset.mem_attach _ s, rfl⟩))

/-- The `k`-th `p`-power submodule `p^k M` of a `TruncWitt p L z`-module `M`. -/
def pPowSub (p : Nat.Primes) (L : ℕ) (z : V0 p) (M : Type*)
    [AddCommGroup M] [Module (TruncWitt p L z) M] (k : ℕ) :
    Submodule (TruncWitt p L z) M :=
  LinearMap.range (LinearMap.lsmul (TruncWitt p L z) M ((p.val : TruncWitt p L z) ^ k))

lemma pPowSub_fg {M : Type*} [AddCommGroup M] [Module (TruncWitt p L z) M]
    (hM : IsFP (TruncWitt p L z) M) (k : ℕ) : (pPowSub p L z M k).FG := by
  obtain ⟨n, φ, hφ_surj, _⟩ := isFP_iff_fg_ker.mp hM
  have htop : (⊤ : Submodule (TruncWitt p L z) M).FG := by
    refine ⟨Finset.univ.image fun i : Fin n => φ (Pi.basisFun _ (Fin n) i), ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ,
      show Set.range (fun i : Fin n => φ (Pi.basisFun _ (Fin n) i)) =
        φ '' Set.range (Pi.basisFun _ (Fin n)) from Set.range_comp φ _,
      ← Submodule.map_span, (Pi.basisFun _ (Fin n)).span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr hφ_surj]
  have hrange : pPowSub p L z M k = (⊤ : Submodule (TruncWitt p L z) M).map
      (LinearMap.lsmul (TruncWitt p L z) M ((p.val : TruncWitt p L z) ^ k)) := by
    rw [pPowSub, Submodule.map_top]
  rw [hrange]
  exact htop.map _

lemma pPowSub_succ_le {M : Type*} [AddCommGroup M] [Module (TruncWitt p L z) M] (k : ℕ) :
    pPowSub p L z M (k + 1) ≤ pPowSub p L z M k := by
  rintro _ ⟨m, rfl⟩
  refine ⟨(p.val : TruncWitt p L z) • m, ?_⟩
  simp [LinearMap.lsmul_apply, pow_succ', mul_smul]

lemma pPowSub_zero (M : Type*) [AddCommGroup M] [Module (TruncWitt p L z) M] :
    pPowSub p L z M 0 = ⊤ := by
  ext m; simp [pPowSub]

lemma pPowSub_L (M : Type*) [AddCommGroup M] [Module (TruncWitt p L z) M] :
    pPowSub p L z M L = ⊥ := by
  ext m
  simp only [pPowSub, LinearMap.mem_range, LinearMap.lsmul_apply, Submodule.mem_bot]
  constructor
  · rintro ⟨x, rfl⟩
    have hpL : ((p.val : TruncWitt p L z) ^ L) = 0 := by
      change Ideal.Quotient.mk (truncIdeal p L z) ((p.val : Ainf p) ^ L) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
    rw [hpL, zero_smul]
  · rintro rfl; exact ⟨0, smul_zero _⟩

/-- Valuation length of a `p`-killed subquotient `A / B` (`B ≤ A`, both FG in an `IsFP` module). -/
def factorVLen (hz : z ≠ 0) {M : Type*} [AddCommGroup M] [Module (TruncWitt p L z) M]
    (hL : 1 ≤ L) (hM : IsFP (TruncWitt p L z) M)
    {A B : Submodule (TruncWitt p L z) M} (hBA : B ≤ A) (hA : A.FG) (hB : B.FG)
    (hp : ∀ x ∈ A, (p.val : TruncWitt p L z) • x ∈ B) : ℝ :=
  let B' : Submodule (TruncWitt p L z) A := B.comap A.subtype
  have hAfp : IsFP (TruncWitt p L z) A := (isCoherent_of_isFP (isCoherent_truncWitt p hz L) hM).2 A hA
  have hB'fg : B'.FG := by
    obtain ⟨S, hS⟩ := hB
    refine ⟨S.attach.image fun s => ⟨s.1, hBA (hS ▸ Submodule.subset_span s.2)⟩, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro x hx
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
      change s.1 ∈ B
      exact hS ▸ Submodule.subset_span s.2
    · intro x hx
      have hxS : x.1 ∈ Submodule.span (TruncWitt p L z) (S : Set M) := by rw [hS]; exact hx
      rw [Finsupp.mem_span_iff_linearCombination] at hxS
      obtain ⟨l, hl⟩ := hxS
      have hxeq : x = ∑ s ∈ l.support, l s • (⟨s.1, hBA (hS ▸ Submodule.subset_span s.2)⟩ : A) := by
        apply Subtype.ext
        simpa [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
          Submodule.coe_smul_of_tower] using hl.symm
      rw [hxeq]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_image.mpr ⟨s, Finset.mem_attach _ s, rfl⟩))
  have hQfp : IsFP (TruncWitt p L z) (A ⧸ B') := isFP_quot_of_fg hAfp hB'fg
  have hQpk : ∀ q : A ⧸ B', (p.val : TruncWitt p L z) • q = 0 := by
    intro q
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective B' q
    change Submodule.Quotient.mk ((p.val : TruncWitt p L z) • a) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact hp a.1 a.2
  @ValDomain.vlen (V0 p) _ _ (valDomainV0 p) (A ⧸ B') _ (v0ModuleOfPKilled hQpk hL)
    (isFPTorsion_of_isFP_pKilled hz hL hQpk hQfp)

/-- Length `λ(M)` of a finitely presented `TruncWitt p L z`-module (`lem:B2length`). -/
def wlen (hz : z ≠ 0) {M : Type*} [AddCommGroup M] [Module (TruncWitt p L z) M]
    (hL : 1 ≤ L) (hM : IsFP (TruncWitt p L z) M) : ℝ :=
  ∑ k ∈ Finset.range L,
    factorVLen hz hL hM (pPowSub_succ_le k) (pPowSub_fg hM k) (pPowSub_fg hM (k + 1))
      (fun x hx => by
        obtain ⟨y, rfl⟩ := hx
        exact ⟨y, by simp [LinearMap.lsmul_apply, pow_succ', mul_smul]⟩)

lemma wlen_nonneg (hz : z ≠ 0) {M : Type*} [AddCommGroup M] [Module (TruncWitt p L z) M]
    (hL : 1 ≤ L) (hM : IsFP (TruncWitt p L z) M) : 0 ≤ wlen hz hL hM :=
  Finset.sum_nonneg fun _ _ => by
    unfold factorVLen
    exact @ValDomain.vlen_nonneg (V0 p) _ _ (valDomainV0 p) _ _ (v0ModuleOfPKilled _ hL) _

/-- `wlen` of `TruncWitt p L z` itself equals `L * val z`. -/
lemma wlen_self (hz : z ≠ 0) (hL : 1 ≤ L) :
    wlen hz hL (isFP_free (TruncWitt p L z) 1 |> fun h =>
      isFP_of_equiv h (LinearEquiv.funUnique (Fin 1) _ _)) =
      (L : ℝ) * (valDomainV0 p).val z := by
  have hself : IsFP (TruncWitt p L z) (TruncWitt p L z) :=
    isFP_of_equiv (isFP_free (TruncWitt p L z) 1) (LinearEquiv.funUnique (Fin 1) _ _)
  unfold wlen
  trans ∑ _k ∈ Finset.range L, (valDomainV0 p).val z
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkL : k < L := Finset.mem_range.mp hk
    -- Each graded piece `p^k D / p^{k+1} D` is isomorphic as a `V0 p`-module to `V0 p / (z)`.
    let A := pPowSub p L z (TruncWitt p L z) k
    let B := pPowSub p L z (TruncWitt p L z) (k + 1)
    let B' : Submodule (TruncWitt p L z) A := B.comap A.subtype
    have hQpk : ∀ q : A ⧸ B', (p.val : TruncWitt p L z) • q = 0 := by
      intro q; obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective B' q
      change Submodule.Quotient.mk ((p.val : TruncWitt p L z) • a) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      obtain ⟨y, hy⟩ := a.2
      exact ⟨y, by simp only [LinearMap.lsmul_apply, pow_succ', mul_smul]; exact congrArg _ hy⟩
    let : Module (V0 p) (A ⧸ B') := v0ModuleOfPKilled hQpk hL
    let φ : V0 p →ₗ[V0 p] (A ⧸ B') :=
      { toFun := fun v => Submodule.Quotient.mk
          ⟨(p.val : TruncWitt p L z) ^ k * Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p v),
           ⟨Ideal.Quotient.mk _ (WittVector.teichmuller p v), rfl⟩⟩
        map_add' := fun u v => by
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
          rw [Submodule.Quotient.eq]
          have hdvd : (p.val : Ainf p) ∣ WittVector.teichmuller p (u + v) -
              (WittVector.teichmuller p u + WittVector.teichmuller p v) := by
            rw [p_dvd_iff_constantCoeff_eq_zero, RingHom.map_sub, RingHom.map_add,
              constantCoeff_teichmuller, constantCoeff_teichmuller, constantCoeff_teichmuller,
              sub_self]
          obtain ⟨c, hc⟩ := hdvd
          refine ⟨Ideal.Quotient.mk (truncIdeal p L z) c, ?_⟩
          change (p.val : TruncWitt p L z) ^ (k + 1) * Ideal.Quotient.mk (truncIdeal p L z) c = _
          have h1 : (p.val : TruncWitt p L z) ^ k *
              (Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p (u + v)) -
                (Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p u) +
                 Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p v))) =
              (p.val : TruncWitt p L z) ^ (k + 1) * Ideal.Quotient.mk (truncIdeal p L z) c := by
            rw [← map_add, ← map_sub, hc, map_mul, map_natCast, pow_succ]
            ring
          have h2 : (p.val : TruncWitt p L z) ^ k *
                Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p (u + v)) -
              ((p.val : TruncWitt p L z) ^ k *
                Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p u) +
               (p.val : TruncWitt p L z) ^ k *
                Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p v)) =
              (p.val : TruncWitt p L z) ^ (k + 1) * Ideal.Quotient.mk (truncIdeal p L z) c := by
            rw [← h1]; ring
          exact h2.symm
        map_smul' := fun r v => by
          show Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
          rw [v0ModuleOfPKilled_smul hQpk hL]
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
          congr 1; apply Subtype.ext
          change (p.val : TruncWitt p L z) ^ k *
              Ideal.Quotient.mk _ (WittVector.teichmuller p (r * v)) =
            Ideal.Quotient.mk _ (WittVector.teichmuller p r) *
              ((p.val : TruncWitt p L z) ^ k *
                Ideal.Quotient.mk _ (WittVector.teichmuller p v))
          rw [map_mul, map_mul]; ring }
    have hφ_surj : Function.Surjective φ := by
      intro q
      obtain ⟨⟨x, ⟨y, hy⟩⟩, rfl⟩ := Submodule.mkQ_surjective B' q
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨WittVector.constantCoeff a, ?_⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [Submodule.Quotient.eq]
      have hdvd : (p.val : Ainf p) ∣ WittVector.teichmuller p (WittVector.constantCoeff a) - a := by
        rw [p_dvd_iff_constantCoeff_eq_zero, map_sub, constantCoeff_teichmuller, sub_self]
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨Ideal.Quotient.mk (truncIdeal p L z) c, ?_⟩
      change (p.val : TruncWitt p L z) ^ (k + 1) * Ideal.Quotient.mk (truncIdeal p L z) c =
        (p.val : TruncWitt p L z) ^ k *
          Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p (WittVector.constantCoeff a)) - x
      have hx : x = (p.val : TruncWitt p L z) ^ k * Ideal.Quotient.mk (truncIdeal p L z) a :=
        hy.symm
      rw [hx, ← mul_sub, ← map_sub, hc, map_mul, map_natCast, pow_succ]
      ring
    have hφ_ker : LinearMap.ker φ = Ideal.span {z} := by
      ext v
      rw [LinearMap.mem_ker, Ideal.mem_span_singleton]
      change Submodule.Quotient.mk _ = 0 ↔ _
      rw [Submodule.Quotient.mk_eq_zero]
      change (∃ y : TruncWitt p L z, (p.val : TruncWitt p L z) ^ (k + 1) * y =
        (p.val : TruncWitt p L z) ^ k *
          Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p v)) ↔ _
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hmem : (p.val : Ainf p) ^ k * (WittVector.teichmuller p v - (p.val : Ainf p) * b) ∈
            truncIdeal p L z := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          simp only [map_mul, map_pow, map_sub, map_natCast]
          linear_combination -hy
        rw [Ideal.mem_span_pair] at hmem
        obtain ⟨u, w, huw⟩ := hmem
        have hmul : ∀ m : ℕ, ∀ x c : Ainf p,
            (p.val : Ainf p) ^ m * x = WittVector.teichmuller p z * c →
            WittVector.teichmuller p z ∣ x := by
          intro m
          induction m with
          | zero => intro x c h; rw [pow_zero, one_mul] at h; exact ⟨c, h⟩
          | succ m ih =>
            intro x c h
            have h1 : (p.val : Ainf p) * ((p.val : Ainf p) ^ m * x) =
                WittVector.teichmuller p z * c := by rw [← mul_assoc, ← pow_succ']; exact h
            obtain ⟨c', hc'⟩ := p_regular_mod_teich p hz h1
            exact ih x c' hc'
        have hLmk : (p.val : Ainf p) ^ L = (p.val : Ainf p) ^ k * (p.val : Ainf p) ^ (L - k) := by
          rw [← pow_add, Nat.add_sub_of_le hkL.le]
        have hreg : (p.val : Ainf p) ^ k *
            (WittVector.teichmuller p v - (p.val : Ainf p) * b - u * (p.val : Ainf p) ^ (L - k)) =
            WittVector.teichmuller p z * w := by
          linear_combination -huw + u * hLmk
        obtain ⟨d, hd⟩ := hmul k _ _ hreg
        have hc0 := congrArg WittVector.constantCoeff hd
        simp only [map_sub, map_mul, map_pow, map_natCast, constantCoeff_teichmuller,
          CharP.cast_eq_zero, zero_mul, sub_zero, zero_pow (Nat.sub_ne_zero_of_lt hkL),
          mul_zero] at hc0
        exact ⟨WittVector.constantCoeff d, hc0⟩
      · rintro ⟨c, rfl⟩
        refine ⟨0, ?_⟩
        rw [mul_zero, map_mul, map_mul,
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))),
          zero_mul, mul_zero]
    let e0 : (V0 p ⧸ Ideal.span {z}) ≃ₗ[V0 p] (A ⧸ B') :=
      (Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans
        (LinearMap.quotKerEquivOfSurjective φ hφ_surj)
    unfold factorVLen
    rw [← (valDomainV0 p).vlen_cyclic hz (ValDomain.isFPTorsion_cyclic hz)]
    exact (valDomainV0 p).vlen_congr _ _ e0.symm
  · simp [Finset.sum_const, nsmul_eq_mul]

end WLen

end TruncWittLength

end TwoBand.Jets

