import TwoBand.Jets.TruncWitt

/-!
# Truncated Witt Length Properties, Scaling, and Jet Precision (`§6.2`)

This module completes `§6.2` of `spectral-main.tex`:
- `wlen_eq_sum_filtration`: Schreier refinement independence of `p`-killed filtrations.
- `wlen_add_of_exact` and `wlen_congr`: additivity of `wlen` in short exact sequences.
- `wlen_cyclic_filtration` and `exists_teich_annihilator`: cyclic refinement (`lem:B2length`) and
  annihilation by a Teichmüller bracket of valuation `wlen M` (`eq:B2annihilator`).
- `wlen_of_oc_scale`: scaling law `wlen M = p^{-s} * vlen_{OC} M` through `θ_s` (`eq:B1scale`).
- `lem_B2trunc`: precision bound `p^L ≡ η ξ_τ^j (mod T_X S)`, kernel identification, and exact
  colength `j * val z` (`lem:B2trunc`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Jets

open scoped Classical BigOperators TensorProduct OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith NumberField

section WLenProperties

variable {p : Nat.Primes} {L : ℕ} {z : V0 p}

local instance : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun hu => (Local.norm_p_lt_one p.val ℂ_[p]).ne (Local.isUnit_iff_norm.mp hu)⟩

private lemma fg_comap_subtype {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {A B : Submodule R M} (hBA : B ≤ A) (hB : B.FG) : (B.comap A.subtype).FG := by
  obtain ⟨S, hS⟩ := hB
  have hmemA : ∀ s : S, s.1 ∈ A := fun s => hBA (by rw [← hS]; exact Submodule.subset_span s.2)
  refine ⟨S.attach.image fun s => ⟨s.1, hmemA s⟩, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
    change s.1 ∈ B
    rw [← hS]; exact Submodule.subset_span s.2
  · intro x hx
    have hxS : x.1 ∈ Submodule.span R (S : Set M) := by rw [hS]; exact hx
    rw [Finsupp.mem_span_iff_linearCombination] at hxS
    obtain ⟨l, hl⟩ := hxS
    rw [Finsupp.linearCombination_apply] at hl
    have hxeq : x = ∑ s ∈ l.support, l s • (⟨s.1, hmemA s⟩ : A) := by
      apply Subtype.ext
      simpa [Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hl.symm
    rw [hxeq]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_image.mpr ⟨s, Finset.mem_attach _ s, rfl⟩))

/-- `TruncWitt p L z`-linear maps between `p`-killed modules are `V0 p`-linear under
`v0ModuleOfPKilled`. -/
private abbrev v0LinearMapOfPKilled {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module (TruncWitt p L z) M₁]
    [AddCommGroup M₂] [Module (TruncWitt p L z) M₂]
    {hp₁ : ∀ m : M₁, (p.val : TruncWitt p L z) • m = 0}
    {hp₂ : ∀ m : M₂, (p.val : TruncWitt p L z) • m = 0}
    (hL : 1 ≤ L) (f : M₁ →ₗ[TruncWitt p L z] M₂) :
    @LinearMap (V0 p) (V0 p) _ _ (RingHom.id _) M₁ M₂ _ _
      (v0ModuleOfPKilled hp₁ hL) (v0ModuleOfPKilled hp₂ hL) := by
  letI : Module (V0 p) M₁ := v0ModuleOfPKilled hp₁ hL
  letI : Module (V0 p) M₂ := v0ModuleOfPKilled hp₂ hL
  refine { toFun := f, map_add' := f.map_add, map_smul' := fun r x => ?_ }
  change f (r • x) = r • f x
  rw [v0ModuleOfPKilled_smul hp₁ hL r x, v0ModuleOfPKilled_smul hp₂ hL r (f x), f.map_smul]

private abbrev v0LinearEquivOfPKilled {M₁ M₂ : Type*}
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
      map_add' := e.map_add
      map_smul' := (v0LinearMapOfPKilled hL e.toLinearMap).map_smul'
      invFun := e.symm
      left_inv := e.symm_apply_apply
      right_inv := e.apply_symm_apply }

/-- `factorVLen` is invariant under `TruncWitt p L z`-linear isomorphisms of the subquotients. -/
private lemma factorVLen_congr (hz : z ≠ 0) (hL : 1 ≤ L)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module (TruncWitt p L z) M₁]
    [AddCommGroup M₂] [Module (TruncWitt p L z) M₂]
    (hM₁ : IsFP (TruncWitt p L z) M₁) (hM₂ : IsFP (TruncWitt p L z) M₂)
    {A₁ B₁ : Submodule (TruncWitt p L z) M₁} {A₂ B₂ : Submodule (TruncWitt p L z) M₂}
    (hBA₁ : B₁ ≤ A₁) (hBA₂ : B₂ ≤ A₂) (hA₁ : A₁.FG) (hB₁ : B₁.FG) (hA₂ : A₂.FG) (hB₂ : B₂.FG)
    (hp₁ : ∀ x ∈ A₁, (p.val : TruncWitt p L z) • x ∈ B₁)
    (hp₂ : ∀ x ∈ A₂, (p.val : TruncWitt p L z) • x ∈ B₂)
    (e : (A₁ ⧸ B₁.comap A₁.subtype) ≃ₗ[TruncWitt p L z] (A₂ ⧸ B₂.comap A₂.subtype)) :
    factorVLen hz hL hM₁ hBA₁ hA₁ hB₁ hp₁ = factorVLen hz hL hM₂ hBA₂ hA₂ hB₂ hp₂ := by
  unfold factorVLen
  exact @ValDomain.vlen_congr (V0 p) _ _ (valDomainV0 p) _ _ _ (v0ModuleOfPKilled _ hL)
    _ (v0ModuleOfPKilled _ hL) _ _ (v0LinearEquivOfPKilled hL e)

/-- Additivity of `factorVLen` on a three-term chain `C ≤ B ≤ A` with `p • A ≤ C`. -/
lemma factorVLen_add (hz : z ≠ 0) (hL : 1 ≤ L) {M : Type*}
    [AddCommGroup M] [Module (TruncWitt p L z) M] (hM : IsFP (TruncWitt p L z) M)
    {A B C : Submodule (TruncWitt p L z) M} (hCB : C ≤ B) (hBA : B ≤ A)
    (hA : A.FG) (hB : B.FG) (hC : C.FG)
    (hp : ∀ x ∈ A, (p.val : TruncWitt p L z) • x ∈ C) :
    factorVLen hz hL hM (hCB.trans hBA) hA hC hp =
      factorVLen hz hL hM hBA hA hB (fun x hx => hCB (hp x hx)) +
      factorVLen hz hL hM hCB hB hC (fun x hx => hp x (hBA hx)) := by
  let CA := C.comap A.subtype
  let BA := B.comap A.subtype
  let CB := C.comap B.subtype
  have hQAC : ∀ q : A ⧸ CA, (p.val : TruncWitt p L z) • q = 0 := by
    intro q; obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective CA q
    change Submodule.Quotient.mk ((p.val : TruncWitt p L z) • a) = 0
    rw [Submodule.Quotient.mk_eq_zero]; exact hp a.1 a.2
  have hQAB : ∀ q : A ⧸ BA, (p.val : TruncWitt p L z) • q = 0 := by
    intro q; obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective BA q
    change Submodule.Quotient.mk ((p.val : TruncWitt p L z) • a) = 0
    rw [Submodule.Quotient.mk_eq_zero]; exact hCB (hp a.1 a.2)
  have hQBC : ∀ q : B ⧸ CB, (p.val : TruncWitt p L z) • q = 0 := by
    intro q; obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective CB q
    change Submodule.Quotient.mk ((p.val : TruncWitt p L z) • b) = 0
    rw [Submodule.Quotient.mk_eq_zero]; exact hp b.1 (hBA b.2)
  -- Canonical SES `0 → B/C --ι--> A/C --π--> A/B → 0`.
  let ι : (B ⧸ CB) →ₗ[TruncWitt p L z] (A ⧸ CA) :=
    Submodule.mapQ CB CA (Submodule.inclusion hBA) (fun b hb => hb)
  let π : (A ⧸ CA) →ₗ[TruncWitt p L z] (A ⧸ BA) :=
    Submodule.factor (show CA ≤ BA from fun a ha => hCB ha)
  have hinj : Function.Injective ι := by
    intro x y hxy
    obtain ⟨b₁, rfl⟩ := Submodule.mkQ_surjective CB x
    obtain ⟨b₂, rfl⟩ := Submodule.mkQ_surjective CB y
    change Submodule.Quotient.mk (Submodule.inclusion hBA b₁) =
      Submodule.Quotient.mk (Submodule.inclusion hBA b₂) at hxy
    rw [Submodule.Quotient.eq] at hxy
    change Submodule.Quotient.mk b₁ = Submodule.Quotient.mk b₂
    rw [Submodule.Quotient.eq]
    exact hxy
  have hsurj : Function.Surjective π := Submodule.factor_surjective _
  have hex : LinearMap.range ι = LinearMap.ker π := by
    ext q
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective CA q
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    change (∃ y, ι y = Submodule.Quotient.mk a) ↔ Submodule.Quotient.mk a = (0 : A ⧸ BA)
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective CB y
      change Submodule.Quotient.mk (Submodule.inclusion hBA b) = Submodule.Quotient.mk a at hy
      rw [Submodule.Quotient.eq] at hy
      have hsub : b.1 - a.1 ∈ C := hy
      have haB : a.1 ∈ B := by
        have := B.sub_mem b.2 (hCB hsub)
        simpa using this
      exact haB
    · intro haB
      exact ⟨Submodule.Quotient.mk ⟨a.1, haB⟩, rfl⟩
  let : Module (V0 p) (B ⧸ CB) := v0ModuleOfPKilled hQBC hL
  let : Module (V0 p) (A ⧸ CA) := v0ModuleOfPKilled hQAC hL
  let : Module (V0 p) (A ⧸ BA) := v0ModuleOfPKilled hQAB hL
  have hcoh := isCoherent_of_isFP (isCoherent_truncWitt p hz L) hM
  have h1 : ValDomain.IsFPTorsion (V0 p) (B ⧸ CB) :=
    isFPTorsion_of_isFP_pKilled hz hL hQBC (isFP_quot_of_fg (hcoh.2 B hB) (fg_comap_subtype hCB hC))
  have h2 : ValDomain.IsFPTorsion (V0 p) (A ⧸ CA) :=
    isFPTorsion_of_isFP_pKilled hz hL hQAC (isFP_quot_of_fg (hcoh.2 A hA) (fg_comap_subtype (hCB.trans hBA) hC))
  have h3 : ValDomain.IsFPTorsion (V0 p) (A ⧸ BA) :=
    isFPTorsion_of_isFP_pKilled hz hL hQAB (isFP_quot_of_fg (hcoh.2 A hA) (fg_comap_subtype hBA hB))
  have hadd := (valDomainV0 p).vlen_add_of_exact h1 h2 h3
    (v0LinearMapOfPKilled hL ι) (v0LinearMapOfPKilled hL π) hinj hsurj (by
      ext q; exact SetLike.ext_iff.mp hex q)
  rw [add_comm]
  exact hadd

/-- Butterfly / Second Isomorphism comparison for `factorVLen`:
`((X ⊓ Y) ⊔ Z) / ((X' ⊓ Y) ⊔ Z) ≃ (X ⊓ Y) / ((X' ⊓ Y) ⊔ (X ⊓ Z))` whenever `X' ≤ X` and `Z ≤ Y`. -/
lemma factorVLen_butterfly (hz : z ≠ 0) (hL : 1 ≤ L) {M : Type*}
    [AddCommGroup M] [Module (TruncWitt p L z) M] (hM : IsFP (TruncWitt p L z) M)
    {X X' Y Z : Submodule (TruncWitt p L z) M}
    (hX'X : X' ≤ X) (hZY : Z ≤ Y)
    (hX : X.FG) (hX' : X'.FG) (hY : Y.FG) (hZ : Z.FG)
    (hp₁ : ∀ m ∈ (X ⊓ Y) ⊔ Z, (p.val : TruncWitt p L z) • m ∈ (X' ⊓ Y) ⊔ Z)
    (hp₂ : ∀ m ∈ X ⊓ Y, (p.val : TruncWitt p L z) • m ∈ (X' ⊓ Y) ⊔ (X ⊓ Z)) :
    factorVLen hz hL hM
        (sup_le_sup_right (inf_le_inf_right Y hX'X) Z)
        ((fg_inf_of_coherent (isCoherent_truncWitt p hz L) hM hX hY).sup hZ)
        ((fg_inf_of_coherent (isCoherent_truncWitt p hz L) hM hX' hY).sup hZ)
        hp₁ =
      factorVLen hz hL hM
        (sup_le (inf_le_inf_right Y hX'X) (inf_le_inf_left X hZY))
        (fg_inf_of_coherent (isCoherent_truncWitt p hz L) hM hX hY)
        ((fg_inf_of_coherent (isCoherent_truncWitt p hz L) hM hX' hY).sup
          (fg_inf_of_coherent (isCoherent_truncWitt p hz L) hM hX hZ))
        hp₂ := by
  let A₁ := (X ⊓ Y) ⊔ Z
  let B₁ := (X' ⊓ Y) ⊔ Z
  let A₂ := X ⊓ Y
  let B₂ := (X' ⊓ Y) ⊔ (X ⊓ Z)
  have hle₁ : B₁ ≤ A₁ := sup_le_sup_right (inf_le_inf_right Y hX'X) Z
  have hle₂ : B₂ ≤ A₂ := sup_le (inf_le_inf_right Y hX'X) (inf_le_inf_left X hZY)
  -- Natural map `A₂ → A₁ / B₁` is surjective with kernel `B₂`.
  let φ : A₂ →ₗ[TruncWitt p L z] (A₁ ⧸ B₁.comap A₁.subtype) :=
    (Submodule.mkQ (B₁.comap A₁.subtype)).comp (Submodule.inclusion le_sup_left)
  have hφ_surj : Function.Surjective φ := by
    intro q
    obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hm
    refine ⟨⟨a, ha⟩, ?_⟩
    change Submodule.Quotient.mk (⟨a, Submodule.mem_sup_left ha⟩ : A₁) =
      Submodule.Quotient.mk (⟨a + b, hm⟩ : A₁)
    rw [Submodule.Quotient.eq]
    have hdiff : a - (a + b) = -b := by abel
    change a - (a + b) ∈ B₁
    rw [hdiff]
    exact Submodule.mem_sup_right (Z.neg_mem hb)
  have hφ_ker : LinearMap.ker φ = B₂.comap A₂.subtype := by
    ext ⟨a, ha⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap]
    change Submodule.Quotient.mk (⟨a, Submodule.mem_sup_left ha⟩ : A₁) =
      (0 : A₁ ⧸ B₁.comap A₁.subtype) ↔ a ∈ B₂
    rw [Submodule.Quotient.mk_eq_zero]
    change a ∈ B₁ ↔ a ∈ B₂
    constructor
    · intro haB₁
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp haB₁
      have hwX : w ∈ X := by
        have h1 : u + w ∈ X := ha.1
        have h2 : u ∈ X := hX'X hu.1
        have := X.sub_mem h1 h2
        simpa using this
      exact Submodule.add_mem _ (Submodule.mem_sup_left hu) (Submodule.mem_sup_right ⟨hwX, hw⟩)
    · intro haB₂
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp haB₂
      exact Submodule.add_mem _ (Submodule.mem_sup_left hu) (Submodule.mem_sup_right hw.2)
  let e : (A₂ ⧸ B₂.comap A₂.subtype) ≃ₗ[TruncWitt p L z] (A₁ ⧸ B₁.comap A₁.subtype) :=
    (Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans (LinearMap.quotKerEquivOfSurjective φ hφ_surj)
  exact factorVLen_congr hz hL hM hM _ _ _ _ _ _ _ _ e.symm

/-- **Schreier refinement (`lem:B2length`):** `wlen M` equals the sum of valuation lengths of any
finite filtration `0 = N 0 ≤ N 1 ≤ ... ≤ N r = ⊤` by FG submodules whose factors are killed by `p`. -/
theorem wlen_eq_sum_filtration (hz : z ≠ 0) (hL : 1 ≤ L) {M : Type*}
    [AddCommGroup M] [Module (TruncWitt p L z) M] (hM : IsFP (TruncWitt p L z) M)
    (r : ℕ) (N : Fin (r + 1) → Submodule (TruncWitt p L z) M)
    (h0 : N 0 = ⊥) (hr : N (Fin.last r) = ⊤)
    (hmono : ∀ i : Fin r, N i.castSucc ≤ N i.succ)
    (hfg : ∀ i : Fin (r + 1), (N i).FG)
    (hp : ∀ i : Fin r, ∀ x ∈ N i.succ, (p.val : TruncWitt p L z) • x ∈ N i.castSucc) :
    wlen hz hL hM =
      ∑ i : Fin r, factorVLen hz hL hM (hmono i) (hfg i.succ) (hfg i.castSucc) (hp i) := by
  let hR := isCoherent_truncWitt p hz L
  -- Helper: telescoping sum for `factorVLen` over a chain `B = K 0 ≤ K 1 ≤ ... ≤ K m = A`.
  have htelescope : ∀ (m : ℕ) (K : Fin (m + 1) → Submodule (TruncWitt p L z) M)
      (hKm : ∀ j : Fin m, K j.castSucc ≤ K j.succ)
      (hKfg : ∀ j : Fin (m + 1), (K j).FG)
      (hKp : ∀ x ∈ K (Fin.last m), (p.val : TruncWitt p L z) • x ∈ K 0),
      factorVLen hz hL hM (Fin.monotone_iff_le_succ.mpr hKm (Fin.zero_le _))
          (hKfg (Fin.last m)) (hKfg 0) hKp =
        ∑ j : Fin m, factorVLen hz hL hM (hKm j) (hKfg j.succ) (hKfg j.castSucc) (fun x hx =>
          (Fin.monotone_iff_le_succ.mpr hKm (Fin.zero_le _))
            (hKp x (Fin.monotone_iff_le_succ.mpr hKm (Fin.le_last _) hx))) := by
    intro m
    induction m with
    | zero =>
      intro K _ hKfg _
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      unfold factorVLen
      rw [@ValDomain.vlen_eq_zero_iff_subsingleton (V0 p) _ _ (valDomainV0 p) _ _ (v0ModuleOfPKilled _ hL)]
      refine ⟨fun x y => ?_⟩
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
      change Submodule.Quotient.mk a = Submodule.Quotient.mk b
      rw [Submodule.Quotient.eq]
      exact (a - b).2
    | succ m ih =>
      intro K hKm hKfg hKp
      rw [Fin.sum_univ_castSucc]
      have hK0m : K 0 ≤ K (Fin.last m).castSucc :=
        Fin.monotone_iff_le_succ.mpr hKm (Fin.zero_le _)
      have hKm1 : K (Fin.last m).castSucc ≤ K (Fin.last (m + 1)) := hKm (Fin.last m)
      have hstep := factorVLen_add hz hL hM hK0m hKm1 (hKfg (Fin.last (m + 1)))
        (hKfg (Fin.last m).castSucc) (hKfg 0) hKp
      rw [hstep, add_comm]
      congr 1
      exact ih (fun j => K j.castSucc) (fun j => hKm j.castSucc) (fun j => hKfg j.castSucc)
        (fun x hx => hKp x (hKm1 hx))
  -- Define the common grid term `G k i = factorVLen (M k ⊓ N (i+1)) ((M (k+1) ⊓ N (i+1)) ⊔ (M k ⊓ N i))`.
  have hG_fg : ∀ (k : ℕ) (i : Fin (r + 1)), (pPowSub p L z M k ⊓ N i).FG :=
    fun k i => fg_inf_of_coherent hR hM (pPowSub_fg hM k) (hfg i)
  let G (k : Fin L) (i : Fin r) : ℝ :=
    factorVLen hz hL hM
      (sup_le (inf_le_inf_right (N i.succ) (pPowSub_succ_le k.1))
        (inf_le_inf_left (pPowSub p L z M k.1) (hmono i)))
      (hG_fg k.1 i.succ)
      ((hG_fg (k.1 + 1) i.succ).sup (hG_fg k.1 i.castSucc))
      (fun x hx => Submodule.mem_sup_left ⟨by
        obtain ⟨y, hy⟩ := hx.1
        exact ⟨y, by simp only [LinearMap.lsmul_apply, pow_succ', mul_smul]; exact congrArg _ hy⟩,
        (N i.succ).smul_mem _ hx.2⟩)
  -- Step 1: `wlen M = ∑ k : Fin L, ∑ i : Fin r, G k i`.
  have hlhs : wlen hz hL hM = ∑ k : Fin L, ∑ i : Fin r, G k i := by
    unfold wlen
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    let K (i : Fin (r + 1)) : Submodule (TruncWitt p L z) M :=
      (pPowSub p L z M k.1 ⊓ N i) ⊔ pPowSub p L z M (k.1 + 1)
    have hK0 : K 0 = pPowSub p L z M (k.1 + 1) := by simp [K, h0]
    have hKr : K (Fin.last r) = pPowSub p L z M k.1 := by
      simp only [K, hr, inf_top_eq]
      exact sup_eq_left.mpr (pPowSub_succ_le k.1)
    have hKm : ∀ i : Fin r, K i.castSucc ≤ K i.succ := fun i =>
      sup_le_sup_right (inf_le_inf_left _ (hmono i)) _
    have hKfg : ∀ i : Fin (r + 1), (K i).FG := fun i =>
      (hG_fg k.1 i).sup (pPowSub_fg hM (k.1 + 1))
    have hKp : ∀ x ∈ K (Fin.last r), (p.val : TruncWitt p L z) • x ∈ K 0 := by
      rw [hK0, hKr]
      rintro x ⟨y, rfl⟩
      exact ⟨y, by simp [LinearMap.lsmul_apply, pow_succ', mul_smul]⟩
    have htel := htelescope r K hKm hKfg hKp
    have heq0 : factorVLen hz hL hM (pPowSub_succ_le k.1) (pPowSub_fg hM k.1)
        (pPowSub_fg hM (k.1 + 1)) (fun x hx => by
          obtain ⟨y, rfl⟩ := hx; exact ⟨y, by simp [LinearMap.lsmul_apply, pow_succ', mul_smul]⟩) =
        factorVLen hz hL hM (Fin.monotone_iff_le_succ.mpr hKm (Fin.zero_le _))
          (hKfg (Fin.last r)) (hKfg 0) hKp := by
      let e1 : (pPowSub p L z M k.1 ⧸ (pPowSub p L z M (k.1 + 1)).comap (pPowSub p L z M k.1).subtype) ≃ₗ[TruncWitt p L z]
          (K (Fin.last r) ⧸ (K 0).comap (K (Fin.last r)).subtype) :=
        Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hKr.symm) (by
          ext ⟨x, hx⟩; simp [hK0])
      exact factorVLen_congr hz hL hM hM _ _ _ _ _ _ _ _ e1
    rw [heq0, htel]
    refine Finset.sum_congr rfl fun i _ => ?_
    -- Commute `⊓` and `⊔` to match `K` and `G`!
    have hp_bf1 : ∀ x ∈ (N i.succ ⊓ pPowSub p L z M k.1) ⊔ pPowSub p L z M (k.1 + 1),
        (p.val : TruncWitt p L z) • x ∈ (N i.castSucc ⊓ pPowSub p L z M k.1) ⊔ pPowSub p L z M (k.1 + 1) := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      rw [smul_add]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left ⟨hp i a ha.1, (pPowSub p L z M k.1).smul_mem _ ha.2⟩)
        (Submodule.mem_sup_right ((pPowSub p L z M (k.1 + 1)).smul_mem _ hb))
    have hp_bf2 : ∀ x ∈ N i.succ ⊓ pPowSub p L z M k.1,
        (p.val : TruncWitt p L z) • x ∈
          (N i.castSucc ⊓ pPowSub p L z M k.1) ⊔ (N i.succ ⊓ pPowSub p L z M (k.1 + 1)) :=
      fun x hx => Submodule.mem_sup_left ⟨hp i x hx.1, (pPowSub p L z M k.1).smul_mem _ hx.2⟩
    have hbf := factorVLen_butterfly hz hL hM (hmono i) (pPowSub_succ_le k.1)
      (hfg i.succ) (hfg i.castSucc) (pPowSub_fg hM k.1) (pPowSub_fg hM (k.1 + 1)) hp_bf1 hp_bf2
    have hcomm1 : factorVLen hz hL hM (hKm i) (hKfg i.succ) (hKfg i.castSucc)
          (fun x hx => (Fin.monotone_iff_le_succ.mpr hKm (Fin.zero_le _))
            (hKp x (Fin.monotone_iff_le_succ.mpr hKm (Fin.le_last _) hx))) =
        factorVLen hz hL hM
          (sup_le_sup_right (inf_le_inf_right (pPowSub p L z M k.1) (hmono i))
            (pPowSub p L z M (k.1 + 1)))
          ((fg_inf_of_coherent hR hM (hfg i.succ) (pPowSub_fg hM k.1)).sup (pPowSub_fg hM (k.1 + 1)))
          ((fg_inf_of_coherent hR hM (hfg i.castSucc) (pPowSub_fg hM k.1)).sup (pPowSub_fg hM (k.1 + 1)))
          hp_bf1 := by
      let e1 := Submodule.Quotient.equiv
        ((K i.castSucc).comap (K i.succ).subtype)
        (((N i.castSucc ⊓ pPowSub p L z M k.1) ⊔ pPowSub p L z M (k.1 + 1)).comap
          ((N i.succ ⊓ pPowSub p L z M k.1) ⊔ pPowSub p L z M (k.1 + 1)).subtype)
        (LinearEquiv.ofEq _ _ (show K i.succ = (N i.succ ⊓ pPowSub p L z M k.1) ⊔ pPowSub p L z M (k.1 + 1) by
          simp only [K, inf_comm]))
        (by ext ⟨x, hx⟩; simp [K, inf_comm])
      exact factorVLen_congr hz hL hM hM _ _ _ _ _ _ _ _ e1
    have hcomm2 : factorVLen hz hL hM
        (sup_le (inf_le_inf_right (pPowSub p L z M k.1) (hmono i))
          (inf_le_inf_left (N i.succ) (pPowSub_succ_le k.1)))
        (fg_inf_of_coherent hR hM (hfg i.succ) (pPowSub_fg hM k.1))
        ((fg_inf_of_coherent hR hM (hfg i.castSucc) (pPowSub_fg hM k.1)).sup
          (fg_inf_of_coherent hR hM (hfg i.succ) (pPowSub_fg hM (k.1 + 1))))
        hp_bf2 = G k i := by
      let e2 := Submodule.Quotient.equiv
        (((N i.castSucc ⊓ pPowSub p L z M k.1) ⊔ (N i.succ ⊓ pPowSub p L z M (k.1 + 1))).comap
          (N i.succ ⊓ pPowSub p L z M k.1).subtype)
        (((pPowSub p L z M (k.1 + 1) ⊓ N i.succ) ⊔ (pPowSub p L z M k.1 ⊓ N i.castSucc)).comap
          (pPowSub p L z M k.1 ⊓ N i.succ).subtype)
        (LinearEquiv.ofEq _ _ (show N i.succ ⊓ pPowSub p L z M k.1 = pPowSub p L z M k.1 ⊓ N i.succ from inf_comm _ _))
        (by
          ext ⟨x, hx⟩
          simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
          constructor
          · rintro ⟨⟨y, hy⟩, hmem, heq⟩
            have hyx : y = x := congrArg Subtype.val heq
            subst hyx
            simpa [inf_comm, sup_comm] using hmem
          · intro hmem
            exact ⟨⟨x, by rwa [inf_comm]⟩, by simpa [inf_comm, sup_comm] using hmem, rfl⟩)
      exact factorVLen_congr hz hL hM hM _ _ _ _ _ _ _ _ e2
    exact (hcomm1.trans hbf).trans hcomm2
  -- Step 2: `∑ i : Fin r, factorVLen (N i.succ) (N i.castSucc) = ∑ i : Fin r, ∑ k : Fin L, G k i`.
  have hrhs : ∑ i : Fin r, factorVLen hz hL hM (hmono i) (hfg i.succ) (hfg i.castSucc) (hp i) =
      ∑ i : Fin r, ∑ k : Fin L, G k i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    -- Reverse `pPowSub` index: `K j = (pPowSub p L z M (L - j) ⊓ N i.succ) ⊔ N i.castSucc`.
    let K (j : Fin (L + 1)) : Submodule (TruncWitt p L z) M :=
      (pPowSub p L z M (L - j.1) ⊓ N i.succ) ⊔ N i.castSucc
    have hK0 : K 0 = N i.castSucc := by simp [K, pPowSub_L]
    have hKL : K (Fin.last L) = N i.succ := by
      simp [K, pPowSub_zero, sup_eq_left.mpr (hmono i)]
    have hKm : ∀ j : Fin L, K j.castSucc ≤ K j.succ := fun j => by
      have hsub : L - j.1 = (L - (j.1 + 1)) + 1 := by omega
      refine sup_le_sup_right (inf_le_inf_right _ ?_) _
      simp only [Fin.val_castSucc, Fin.val_succ]
      rw [hsub]; exact pPowSub_succ_le _
    have hKfg : ∀ j : Fin (L + 1), (K j).FG := fun j =>
      (hG_fg (L - j.1) i.succ).sup (hfg i.castSucc)
    have hKp : ∀ x ∈ K (Fin.last L), (p.val : TruncWitt p L z) • x ∈ K 0 := by
      rw [hK0, hKL]; exact hp i
    have htel := htelescope L K hKm hKfg hKp
    have heq0 : factorVLen hz hL hM (hmono i) (hfg i.succ) (hfg i.castSucc) (hp i) =
        factorVLen hz hL hM (Fin.monotone_iff_le_succ.mpr hKm (Fin.zero_le _))
          (hKfg (Fin.last L)) (hKfg 0) hKp := by
      let e1 : (N i.succ ⧸ (N i.castSucc).comap (N i.succ).subtype) ≃ₗ[TruncWitt p L z]
          (K (Fin.last L) ⧸ (K 0).comap (K (Fin.last L)).subtype) :=
        Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hKL.symm) (by
          ext ⟨x, hx⟩; simp [hK0])
      exact factorVLen_congr hz hL hM hM _ _ _ _ _ _ _ _ e1
    rw [heq0, htel]
    -- Reindex `k : Fin L` on the RHS by `Fin.rev j` (`L - (j + 1) = (Fin.rev j).1`).
    conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    let k : Fin L := Fin.rev j
    have hk1 : L - (j.1 + 1) = k.1 := by simp [k, Fin.val_rev]
    have hk0 : L - j.1 = k.1 + 1 := by simp [k, Fin.val_rev]; omega
    have hbf := factorVLen_butterfly hz hL hM (pPowSub_succ_le k.1) (hmono i)
      (pPowSub_fg hM k.1) (pPowSub_fg hM (k.1 + 1)) (hfg i.succ) (hfg i.castSucc)
      (fun x hx => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
        rw [smul_add]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left ⟨by
            obtain ⟨y, hy⟩ := ha.1
            exact ⟨y, by simp only [LinearMap.lsmul_apply, pow_succ', mul_smul]; exact congrArg _ hy⟩,
            (N i.succ).smul_mem _ ha.2⟩)
          (Submodule.mem_sup_right ((N i.castSucc).smul_mem _ hb)))
      (fun x hx => Submodule.mem_sup_left ⟨by
        obtain ⟨y, hy⟩ := hx.1
        exact ⟨y, by simp only [LinearMap.lsmul_apply, pow_succ', mul_smul]; exact congrArg _ hy⟩,
        (N i.succ).smul_mem _ hx.2⟩)
    refine Eq.trans ?_ hbf
    let e1 := Submodule.Quotient.equiv
      ((K j.castSucc).comap (K j.succ).subtype)
      (((pPowSub p L z M (k.1 + 1) ⊓ N i.succ) ⊔ N i.castSucc).comap
        ((pPowSub p L z M k.1 ⊓ N i.succ) ⊔ N i.castSucc).subtype)
      (LinearEquiv.ofEq _ _ (show K j.succ = (pPowSub p L z M k.1 ⊓ N i.succ) ⊔ N i.castSucc by
        simp only [K, Fin.val_succ, hk1]))
      (by ext ⟨x, hx⟩; simp [K, Fin.val_castSucc, hk0])
    exact factorVLen_congr hz hL hM hM _ _ _ _ _ _ _ _ e1
  rw [hlhs, hrhs, Finset.sum_comm]

/-- `wlen` is invariant under `TruncWitt p L z`-linear isomorphisms. -/
lemma wlen_congr (hz : z ≠ 0) (hL : 1 ≤ L) {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module (TruncWitt p L z) M₁]
    [AddCommGroup M₂] [Module (TruncWitt p L z) M₂]
    (h₁ : IsFP (TruncWitt p L z) M₁) (h₂ : IsFP (TruncWitt p L z) M₂)
    (e : M₁ ≃ₗ[TruncWitt p L z] M₂) :
    wlen hz hL h₁ = wlen hz hL h₂ := by
  unfold wlen
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmap : ∀ j, (pPowSub p L z M₁ j).map e.toLinearMap = pPowSub p L z M₂ j := by
    intro j; ext y
    simp only [Submodule.mem_map, pPowSub, LinearMap.mem_range, LinearMap.lsmul_apply,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨e x, by rw [map_smul]⟩
    · rintro ⟨x, rfl⟩; exact ⟨(p.val : TruncWitt p L z) ^ j • e.symm x, ⟨e.symm x, rfl⟩, by
        rw [map_smul, e.apply_symm_apply]⟩
  let eSub : pPowSub p L z M₁ k ≃ₗ[TruncWitt p L z] pPowSub p L z M₂ k :=
    { toFun := fun x => ⟨e x.1, by rw [← hmap k]; exact ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨e.symm y.1, by
        have hy : y.1 ∈ (pPowSub p L z M₁ k).map e.toLinearMap := by rw [hmap k]; exact y.2
        obtain ⟨x, hx, hxy⟩ := hy
        have : e.symm y.1 = x := e.injective (by rw [e.apply_symm_apply, ← hxy]; rfl)
        rwa [this]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (map_add e x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul e r x.1) }
  let eQuot := Submodule.Quotient.equiv
    ((pPowSub p L z M₁ (k + 1)).comap (pPowSub p L z M₁ k).subtype)
    ((pPowSub p L z M₂ (k + 1)).comap (pPowSub p L z M₂ k).subtype)
    eSub (by
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨x, hx⟩, hxk1, hxy⟩
      have h1 : y = e x := congrArg Subtype.val hxy.symm
      rw [h1, ← hmap (k + 1)]
      exact ⟨x, hxk1, rfl⟩
    · intro hyk1
      have hy' : y ∈ (pPowSub p L z M₁ (k + 1)).map e.toLinearMap := by rw [hmap (k + 1)]; exact hyk1
      obtain ⟨x, hxk1, hxy⟩ := hy'
      refine ⟨⟨x, pPowSub_succ_le k hxk1⟩, hxk1, Subtype.ext hxy⟩)
  exact factorVLen_congr hz hL h₁ h₂ _ _ _ _ _ _ _ _ eQuot

/-- **Additivity of `wlen` in short exact sequences (`lem:B2length`).** -/
theorem wlen_add_of_exact (hz : z ≠ 0) (hL : 1 ≤ L) {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module (TruncWitt p L z) M₁]
    [AddCommGroup M₂] [Module (TruncWitt p L z) M₂]
    [AddCommGroup M₃] [Module (TruncWitt p L z) M₃]
    (h₁ : IsFP (TruncWitt p L z) M₁)
    (h₂ : IsFP (TruncWitt p L z) M₂)
    (h₃ : IsFP (TruncWitt p L z) M₃)
    (ι : M₁ →ₗ[TruncWitt p L z] M₂) (π : M₂ →ₗ[TruncWitt p L z] M₃)
    (hinj : Function.Injective ι) (hsurj : Function.Surjective π)
    (hex : LinearMap.range ι = LinearMap.ker π) :
    wlen hz hL h₂ = wlen hz hL h₁ + wlen hz hL h₃ := by
  -- Build a `2L`-step filtration of `M₂`:
  -- `0 = ι(p^L M₁) ≤ ... ≤ ι(p^0 M₁) = π⁻¹(p^L M₃) ≤ ... ≤ π⁻¹(p^0 M₃) = M₂`.
  let N (j : Fin (L + L + 1)) : Submodule (TruncWitt p L z) M₂ :=
    if j.1 ≤ L then (pPowSub p L z M₁ (L - j.1)).map ι
    else (pPowSub p L z M₃ (L + L - j.1)).comap π
  have hN0 : N 0 = ⊥ := by simp [N, pPowSub_L]
  have hNtop : N (Fin.last (L + L)) = ⊤ := by
    have hgt : ¬ (L + L ≤ L) := by omega
    simp [N, hgt, pPowSub_zero]
  have hNL : N ⟨L, by omega⟩ = LinearMap.range ι := by
    simp [N, pPowSub_zero, Submodule.map_top]
  have hNmono : ∀ j : Fin (L + L), N j.castSucc ≤ N j.succ := by
    intro j
    by_cases h1 : j.1 + 1 ≤ L
    · have h0 : j.1 ≤ L := by omega
      simp only [N, Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceIte]
      have hsub : L - j.1 = (L - (j.1 + 1)) + 1 := by omega
      rw [hsub]
      exact Submodule.map_mono (pPowSub_succ_le _)
    · by_cases h0 : j.1 ≤ L
      · have hjL : j.1 = L := by omega
        have hgt : ¬ (L + 1 ≤ L) := by omega
        simp only [N, Fin.val_castSucc, Fin.val_succ, hjL, le_refl, hgt, ↓reduceIte, Nat.sub_self,
          pPowSub_zero, Submodule.map_top]
        intro x hx
        rw [Submodule.mem_comap, LinearMap.mem_ker.mp (hex ▸ hx)]
        exact Submodule.zero_mem _
      · simp only [N, Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceIte]
        have hsub : L + L - j.1 = (L + L - (j.1 + 1)) + 1 := by omega
        rw [hsub]
        exact Submodule.comap_mono (pPowSub_succ_le _)
  -- Each `N j` is FG (for `j ≤ L` map of FG; for `j > L` preimage of FG along surjective `π` with FG `ker π = range ι`).
  have hkerπ_fg : (LinearMap.ker π).FG := by
    rw [← hex]
    obtain ⟨n, φ, hφ, _⟩ := isFP_iff_fg_ker.mp h₁
    have htop : (⊤ : Submodule (TruncWitt p L z) M₁).FG := by
      refine ⟨Finset.univ.image fun i : Fin n => φ (Pi.single i 1), ?_⟩
      have himg : ((Finset.univ.image fun i : Fin n => φ (Pi.single i 1) : Finset M₁) : Set M₁) =
          φ '' Set.range (Pi.basisFun _ (Fin n)) := by
        ext x; simp [Pi.basisFun_apply]
      rw [himg, ← Submodule.map_span, (Pi.basisFun _ (Fin n)).span_eq, Submodule.map_top,
        LinearMap.range_eq_top.mpr hφ]
    rw [← Submodule.map_top]
    exact htop.map ι
  have hNfg : ∀ j : Fin (L + L + 1), (N j).FG := by
    intro j
    by_cases hj : j.1 ≤ L
    · simp only [N, hj, ↓reduceIte]
      exact (pPowSub_fg h₁ _).map ι
    · simp only [N, hj, ↓reduceIte]
      obtain ⟨S, hS⟩ := pPowSub_fg h₃ (L + L - j.1)
      choose lift hlift using fun s : S => hsurj s.1
      obtain ⟨SK, hSK⟩ := hkerπ_fg
      refine ⟨S.attach.image lift ∪ SK, le_antisymm ?_ ?_⟩
      · rw [Submodule.span_le]
        intro x hx
        rcases Finset.mem_union.mp hx with hA | hB
        · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hA
          rw [SetLike.mem_coe, Submodule.mem_comap, hlift s, ← hS]
          exact Submodule.subset_span s.2
        · rw [SetLike.mem_coe, Submodule.mem_comap]
          rw [LinearMap.mem_ker.mp (by rw [← hSK]; exact Submodule.subset_span hB)]
          exact Submodule.zero_mem _
      · intro x hx
        have hxS : π x ∈ Submodule.span _ (S : Set M₃) := hS ▸ hx
        rw [Finsupp.mem_span_iff_linearCombination] at hxS
        obtain ⟨l, hl⟩ := hxS
        let w := ∑ s ∈ l.support, l s • lift s
        have hxw : x - w ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub, sub_eq_zero, ← hl]
          simp only [w, map_sum, map_smul, hlift]; rfl
        rw [show x = w + (x - w) by abel]
        refine Submodule.add_mem _ (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_) ?_
        · exact Submodule.subset_span (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨s, Finset.mem_attach _ s, rfl⟩))
        · rw [← hSK] at hxw
          exact Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right) hxw
  have hNp : ∀ j : Fin (L + L), ∀ x ∈ N j.succ, (p.val : TruncWitt p L z) • x ∈ N j.castSucc := by
    intro j x hx
    by_cases h1 : j.1 + 1 ≤ L
    · have h0 : j.1 ≤ L := by omega
      simp only [N, Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceIte] at hx ⊢
      obtain ⟨y, hy, rfl⟩ := hx
      rw [← map_smul]
      refine ⟨(p.val : TruncWitt p L z) • y, ?_, rfl⟩
      have hsub : L - j.1 = (L - (j.1 + 1)) + 1 := by omega
      rw [hsub]
      obtain ⟨u, rfl⟩ := hy
      exact ⟨u, by simp [LinearMap.lsmul_apply, pow_succ', mul_smul]⟩
    · by_cases h0 : j.1 ≤ L
      · have hjL : j.1 = L := by omega
        have hgt : ¬ (L + 1 ≤ L) := by omega
        simp only [N, Fin.val_castSucc, Fin.val_succ, hjL, le_refl, hgt, ↓reduceIte] at hx ⊢
        have hsub : L + L - (L + 1) = L - 1 := by omega
        rw [hsub] at hx
        have hπ0 : π ((p.val : TruncWitt p L z) • x) = 0 := by
          rw [map_smul]
          obtain ⟨u, hu⟩ := Submodule.mem_comap.mp hx
          have hpow : (p.val : TruncWitt p L z) • ((p.val : TruncWitt p L z) ^ (L - 1) • u) = 0 := by
            rw [← mul_smul, ← pow_succ', Nat.sub_add_cancel hL]
            have : (p.val : TruncWitt p L z) ^ L = 0 := by
              change Ideal.Quotient.mk (truncIdeal p L z) ((p.val : Ainf p) ^ L) = 0
              exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
            rw [this, zero_smul]
          simpa [LinearMap.lsmul_apply, ← hu] using hpow
        have hmem : (p.val : TruncWitt p L z) • x ∈ LinearMap.range ι := hex.symm ▸ hπ0
        simpa [Nat.sub_self, pPowSub_zero] using hmem
      · simp only [N, Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceIte] at hx ⊢
        have hsub : L + L - j.1 = (L + L - (j.1 + 1)) + 1 := by omega
        rw [hsub, Submodule.mem_comap, map_smul]
        obtain ⟨u, hu⟩ := hx
        exact ⟨u, by simp only [LinearMap.lsmul_apply, pow_succ', mul_smul]; exact congrArg _ hu⟩
  rw [wlen_eq_sum_filtration hz hL h₂ (L + L) N hN0 hNtop hNmono hNfg hNp]
  -- Split the `Fin (L + L)` sum into the first `L` terms (`= wlen M₁`) and last `L` terms (`= wlen M₃`).
  rw [Fin.sum_univ_add]
  congr 1
  · -- First `L` terms: reverse order `j ↦ L - 1 - j`.
    unfold wlen
    conv_rhs => rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    let k : Fin L := Fin.rev j
    have hk1 : L - (j.1 + 1) = k.1 := by simp [k, Fin.val_rev]
    have hk0 : L - j.1 = k.1 + 1 := by simp [k, Fin.val_rev]; omega
    have h1le : j.1 + 1 ≤ L := j.2
    have h0le : j.1 ≤ L := j.2.le
    let eSub : (pPowSub p L z M₁ k.1) ≃ₗ[TruncWitt p L z] (N (Fin.castAdd L j).succ) :=
      { toFun := fun x => ⟨ι x.1, by
          simp only [N, Fin.val_succ, Fin.val_castAdd, h1le, ↓reduceIte, hk1]
          exact ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y =>
          let hy : y.1 ∈ (pPowSub p L z M₁ k.1).map ι := by
            have := y.2
            simpa only [N, Fin.val_succ, Fin.val_castAdd, h1le, ↓reduceIte, hk1] using this
          ⟨hy.choose, hy.choose_spec.1⟩
        left_inv := fun x => Subtype.ext (hinj (by
          have hy : ι x.1 ∈ (pPowSub p L z M₁ k.1).map ι := ⟨x.1, x.2, rfl⟩
          exact hy.choose_spec.2))
        right_inv := fun y => Subtype.ext (by
          have hy : y.1 ∈ (pPowSub p L z M₁ k.1).map ι := by
            have := y.2
            simpa only [N, Fin.val_succ, Fin.val_castAdd, h1le, ↓reduceIte, hk1] using this
          exact hy.choose_spec.2)
        map_add' := fun a b => Subtype.ext (map_add ι a.1 b.1)
        map_smul' := fun r a => Subtype.ext (map_smul ι r a.1) }
    let eQ := Submodule.Quotient.equiv
      ((pPowSub p L z M₁ (k.1 + 1)).comap (pPowSub p L z M₁ k.1).subtype)
      ((N (Fin.castAdd L j).castSucc).comap (N (Fin.castAdd L j).succ).subtype)
      eSub (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
      constructor
      · rintro ⟨⟨x, hx⟩, hxk1, hxy⟩
        have h1 : y = ι x := congrArg Subtype.val hxy.symm
        rw [h1]
        simp only [N, Fin.val_castSucc, Fin.val_castAdd, h0le, ↓reduceIte, hk0]
        exact ⟨x, hxk1, rfl⟩
      · intro hy0
        simp only [N, Fin.val_castSucc, Fin.val_castAdd, h0le, ↓reduceIte, hk0] at hy0
        obtain ⟨x, hxk1, hxy⟩ := hy0
        refine ⟨⟨x, pPowSub_succ_le k.1 hxk1⟩, hxk1, Subtype.ext hxy⟩)
    exact factorVLen_congr hz hL h₂ h₁ _ _ _ _ _ _ _ _ eQ.symm
  · -- Last `L` terms: reverse order `j ↦ L - 1 - j` matching `p^k M₃ / p^{k+1} M₃`.
    unfold wlen
    conv_rhs => rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    let k : Fin L := Fin.rev j
    have hk1 : L + L - (L + j.1 + 1) = k.1 := by simp [k, Fin.val_rev]; omega
    have hk0 : L + L - (L + j.1) = k.1 + 1 := by simp [k, Fin.val_rev]; omega
    have h1gt : ¬ (L + j.1 + 1 ≤ L) := by omega
    -- Map `N (natAdd L j).succ → pPowSub p L z M₃ k.1 / pPowSub p L z M₃ (k.1+1)` via `π`.
    let φ : N (Fin.natAdd L j).succ →ₗ[TruncWitt p L z]
        (pPowSub p L z M₃ k.1 ⧸ (pPowSub p L z M₃ (k.1 + 1)).comap (pPowSub p L z M₃ k.1).subtype) :=
      { toFun := fun x => Submodule.Quotient.mk ⟨π x.1, by
          have hx := x.2
          simpa only [N, Fin.val_succ, Fin.val_natAdd, h1gt, ↓reduceIte, hk1,
            Submodule.mem_comap] using hx⟩
        map_add' := fun a b => by
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
          congr 1; exact Subtype.ext (map_add π a.1 b.1)
        map_smul' := fun r a => by
          change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_smul]
          congr 1; exact Subtype.ext (map_smul π r a.1) }
    have hφ_surj : Function.Surjective φ := by
      intro q
      obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨x, rfl⟩ := hsurj y
      refine ⟨⟨x, ?_⟩, rfl⟩
      simpa only [N, Fin.val_succ, Fin.val_natAdd, h1gt, ↓reduceIte, hk1, Submodule.mem_comap] using hy
    have hφ_ker : LinearMap.ker φ = (N (Fin.natAdd L j).castSucc).comap (N (Fin.natAdd L j).succ).subtype := by
      ext ⟨x, hx⟩
      rw [LinearMap.mem_ker, Submodule.mem_comap]
      change Submodule.Quotient.mk _ = (0 : _ ⧸ _) ↔ x ∈ N (Fin.natAdd L j).castSucc
      rw [Submodule.Quotient.mk_eq_zero]
      change π x ∈ pPowSub p L z M₃ (k.1 + 1) ↔ _
      by_cases hj0 : j.1 = 0
      · have hkL : k.1 + 1 = L := by simp [k, Fin.val_rev, hj0]; omega
        simp only [N, Fin.val_castSucc, Fin.val_natAdd, hj0, add_zero, le_refl, ↓reduceIte,
          Nat.sub_self, pPowSub_zero, Submodule.map_top, hkL, pPowSub_L, Submodule.mem_bot]
        rw [← LinearMap.mem_ker, ← hex]
      · have hgt : ¬ (L + j.1 ≤ L) := by omega
        simp only [N, Fin.val_castSucc, Fin.val_natAdd, hgt, ↓reduceIte, hk0, Submodule.mem_comap]
    let eQ := (Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective φ hφ_surj)
    exact factorVLen_congr hz hL h₂ h₃ _ _ _ _ _ _ _ _ eQ

/-- **Cyclic refinement (`lem:B2length`)**: every finitely presented `TruncWitt p L z`-module `M`
has a finite cyclic filtration `0 = U 0 ≤ ... ≤ U N = ⊤` with `U (i+1) = U i + D w_i`,
`p • w_i ∈ U i`, `[d_i] • w_i ∈ U i`, `d_i ≠ 0`, and `wlen M = ∑ val (d_i)`. -/
theorem wlen_cyclic_filtration (hz : z ≠ 0) (hL : 1 ≤ L) {M : Type*}
    [AddCommGroup M] [Module (TruncWitt p L z) M] (hM : IsFP (TruncWitt p L z) M) :
    ∃ (N : ℕ) (U : Fin (N + 1) → Submodule (TruncWitt p L z) M)
      (w : Fin N → M) (d : Fin N → V0 p),
      U 0 = ⊥ ∧ U (Fin.last N) = ⊤ ∧
      (∀ i : Fin N, U i.succ = U i.castSucc ⊔ Submodule.span (TruncWitt p L z) {w i}) ∧
      (∀ i : Fin N, (p.val : TruncWitt p L z) • w i ∈ U i.castSucc) ∧
      (∀ i : Fin N, d i ≠ 0) ∧
      (∀ i : Fin N, Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p (d i)) • w i ∈ U i.castSucc) ∧
      wlen hz hL hM = ∑ i : Fin N, (valDomainV0 p).val (d i) := by
  -- Helper: refine a single `p`-killed step `B ≤ A` into cyclic steps via `ValDomain.cyclic_decomp`.
  have hstep : ∀ {A B : Submodule (TruncWitt p L z) M} (hBA : B ≤ A) (hA : A.FG) (hB : B.FG)
      (hp : ∀ x ∈ A, (p.val : TruncWitt p L z) • x ∈ B),
      ∃ (m : ℕ) (U : Fin (m + 1) → Submodule (TruncWitt p L z) M)
        (w : Fin m → M) (d : Fin m → V0 p),
        U 0 = B ∧ U (Fin.last m) = A ∧
        (∀ i : Fin m, U i.succ = U i.castSucc ⊔ Submodule.span (TruncWitt p L z) {w i}) ∧
        (∀ i : Fin m, (p.val : TruncWitt p L z) • w i ∈ U i.castSucc) ∧
        (∀ i : Fin m, d i ≠ 0) ∧
        (∀ i : Fin m, Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p (d i)) • w i ∈ U i.castSucc) ∧
        factorVLen hz hL hM hBA hA hB hp = ∑ i : Fin m, (valDomainV0 p).val (d i) := by
    intro A B hBA hA hB hp
    let B' := B.comap A.subtype
    have hQpk : ∀ q : A ⧸ B', (p.val : TruncWitt p L z) • q = 0 := by
      intro q; obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective B' q
      change Submodule.Quotient.mk ((p.val : TruncWitt p L z) • a) = 0
      rw [Submodule.Quotient.mk_eq_zero]; exact hp a.1 a.2
    let : Module (V0 p) (A ⧸ B') := v0ModuleOfPKilled hQpk hL
    have hcoh := isCoherent_of_isFP (isCoherent_truncWitt p hz L) hM
    have hT : ValDomain.IsFPTorsion (V0 p) (A ⧸ B') :=
      isFPTorsion_of_isFP_pKilled hz hL hQpk (isFP_quot_of_fg (hcoh.2 A hA) (fg_comap_subtype hBA hB))
    obtain ⟨m, d, hdne, ⟨e⟩, hvlen⟩ := (valDomainV0 p).cyclic_decomp hT
    -- Lift the `m` cyclic generators `e (Pi.single i 1)` to elements `w i ∈ A`.
    choose a ha using fun i : Fin m =>
      Submodule.mkQ_surjective B' (e (Pi.single i (Submodule.Quotient.mk 1)))
    let w : Fin m → M := fun i => (a i).1
    let U (j : Fin (m + 1)) : Submodule (TruncWitt p L z) M :=
      B ⊔ Submodule.span (TruncWitt p L z) {w i | (i : Fin m) (_ : i.1 < j.1)}
    refine ⟨m, U, w, d, ?_, ?_, ?_, ?_, hdne, ?_, ?_⟩
    · simp [U]
    · apply le_antisymm
      · refine sup_le hBA ?_
        rw [Submodule.span_le]
        rintro _ ⟨i, _, rfl⟩
        exact (a i).2
      · intro x hx
        -- Write `q = mk ⟨x, hx⟩` in `∏ V0 / (d i)`, lift coefficients to `Ainf p`.
        let y := e.symm (Submodule.Quotient.mk ⟨x, hx⟩)
        choose c hc using fun i : Fin m => Submodule.mkQ_surjective (Ideal.span {d i}) (y i)
        have hq : (Submodule.Quotient.mk ⟨x, hx⟩ : A ⧸ B') =
            ∑ i : Fin m, (c i) • Submodule.Quotient.mk (a i) := by
          let Ptype := (j : Fin m) → V0 p ⧸ Ideal.span {d j}
          have hy : y = ∑ i : Fin m, (c i • (Pi.single i (Submodule.Quotient.mk (1 : V0 p)) : Ptype)) := by
            ext i
            rw [Finset.sum_apply, Finset.sum_eq_single i]
            · rw [Pi.smul_apply, Pi.single_eq_same, ← hc i]
              change Submodule.Quotient.mk (c i) = c i • Submodule.Quotient.mk (1 : V0 p)
              rw [show c i • (Submodule.Quotient.mk (1 : V0 p) : V0 p ⧸ Ideal.span {d i}) =
                Submodule.Quotient.mk (c i * 1) from rfl, mul_one]
            · intro j _ hji; simp [hji.symm]
            · intro h; exact absurd (Finset.mem_univ i) h
          have h1 := congrArg e hy
          rw [e.apply_symm_apply, map_sum] at h1
          rw [h1]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, ← ha i, Submodule.mkQ_apply]
        have hdiff : x - ∑ i : Fin m,
            Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p (c i)) • w i ∈ B := by
          have hq' : (Submodule.Quotient.mk ⟨x, hx⟩ : A ⧸ B') =
              Submodule.Quotient.mk (∑ i : Fin m,
                Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p (c i)) • a i) := by
            rw [hq, ← Submodule.mkQ_apply, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [v0ModuleOfPKilled_smul hQpk hL, Submodule.mkQ_apply, Submodule.Quotient.mk_smul]
          have hmem : (⟨x, hx⟩ - ∑ i : Fin m,
              Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p (c i)) • a i : A).1 ∈ B :=
            Submodule.mem_comap.mp ((Submodule.Quotient.eq B').mp hq')
          simpa [w, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hmem
        rw [show x = (x - ∑ i : Fin m,
            Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p (c i)) • w i) +
            ∑ i : Fin m, Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p (c i)) • w i by abel]
        refine Submodule.add_mem _ (Submodule.mem_sup_left hdiff)
          (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, i.2, rfl⟩)))
    · intro i
      simp only [U, Fin.val_succ, Fin.val_castSucc, sup_assoc]
      congr 1
      rw [← Submodule.span_union]
      congr 1
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact Or.inl ⟨j, hlt, rfl⟩
        · exact Or.inr (congrArg w (Fin.ext heq))
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
        · exact ⟨i, Nat.lt_succ_self i.1, rfl⟩
    · intro i
      exact Submodule.mem_sup_left (hp (w i) (a i).2)
    · intro i
      refine Submodule.mem_sup_left ?_
      change Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p (d i)) • (a i) ∈ B'
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul,
        ← v0ModuleOfPKilled_smul hQpk hL, ← Submodule.mkQ_apply, ha i, ← map_smul]
      convert map_zero e
      ext j
      rw [Pi.smul_apply, Pi.zero_apply]
      by_cases hji : j = i
      · subst hji
        rw [Pi.single_eq_same]
        change Submodule.Quotient.mk (d j * 1) = (0 : V0 p ⧸ Ideal.span {d j})
        rw [mul_one, Submodule.Quotient.mk_eq_zero]
        exact Ideal.mem_span_singleton_self _
      · rw [Pi.single_eq_of_ne hji, smul_zero]
    · exact hvlen
  -- Concatenate the cyclic refinements of `p^k M / p^{k+1} M` from `k = L - 1` down to `k = 0`.
  have hconcat : ∀ (k : ℕ), k ≤ L →
      ∃ (N : ℕ) (U : Fin (N + 1) → Submodule (TruncWitt p L z) M)
        (w : Fin N → M) (d : Fin N → V0 p),
        U 0 = ⊥ ∧ U (Fin.last N) = pPowSub p L z M (L - k) ∧
        (∀ i : Fin N, U i.succ = U i.castSucc ⊔ Submodule.span (TruncWitt p L z) {w i}) ∧
        (∀ i : Fin N, (p.val : TruncWitt p L z) • w i ∈ U i.castSucc) ∧
        (∀ i : Fin N, d i ≠ 0) ∧
        (∀ i : Fin N, Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p (d i)) • w i ∈ U i.castSucc) ∧
        (∑ j ∈ Finset.Ico (L - k) L,
          factorVLen hz hL hM (pPowSub_succ_le j) (pPowSub_fg hM j) (pPowSub_fg hM (j + 1))
            (fun x hx => by obtain ⟨y, rfl⟩ := hx; exact ⟨y, by simp [LinearMap.lsmul_apply, pow_succ', mul_smul]⟩)) =
          ∑ i : Fin N, (valDomainV0 p).val (d i) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, fun _ => ⊥, Fin.elim0, Fin.elim0, rfl, by simp [pPowSub_L],
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨N₁, U₁, w₁, d₁, hU₁0, hU₁top, hU₁step, hU₁p, hd₁ne, hU₁d, hsum₁⟩ := ih (Nat.le_of_succ_le hk)
      have hsub : L - k = (L - (k + 1)) + 1 := by omega
      obtain ⟨N₂, U₂, w₂, d₂, hU₂0, hU₂top, hU₂step, hU₂p, hd₂ne, hU₂d, hsum₂⟩ :=
        hstep (pPowSub_succ_le (L - (k + 1))) (pPowSub_fg hM (L - (k + 1)))
          (pPowSub_fg hM ((L - (k + 1)) + 1))
          (fun x hx => by obtain ⟨y, rfl⟩ := hx; exact ⟨y, by simp [LinearMap.lsmul_apply, pow_succ', mul_smul]⟩)
      -- Concatenate `U₁` (length `N₁`, `⊥ → p^{L-k} M`) and `U₂` (length `N₂`, `p^{L-k} M → p^{L-k-1} M`).
      let U (i : Fin (N₁ + N₂ + 1)) : Submodule (TruncWitt p L z) M :=
        if h : i.1 ≤ N₁ then U₁ ⟨i.1, Nat.lt_succ_of_le h⟩
        else U₂ ⟨i.1 - N₁, by omega⟩
      let w (i : Fin (N₁ + N₂)) : M :=
        if h : i.1 < N₁ then w₁ ⟨i.1, h⟩ else w₂ ⟨i.1 - N₁, by omega⟩
      let d (i : Fin (N₁ + N₂)) : V0 p :=
        if h : i.1 < N₁ then d₁ ⟨i.1, h⟩ else d₂ ⟨i.1 - N₁, by omega⟩
      have hglue : U₁ (Fin.last N₁) = U₂ 0 := by rw [hU₁top, hU₂0, hsub]
      refine ⟨N₁ + N₂, U, w, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [U, hU₁0]
      · by_cases hN2 : N₂ = 0
        · subst hN2
          simp only [U, Fin.val_last, add_zero, le_refl, ↓reduceDIte]
          have : U₁ (Fin.last N₁) = U₂ (Fin.last 0) := hglue
          rw [← hU₂top, ← this]; rfl
        · have hgt : ¬ (N₁ + N₂ ≤ N₁) := by omega
          simp only [U, Fin.val_last, hgt, ↓reduceDIte]
          convert hU₂top using 2; ext; simp
      · intro i
        by_cases h1 : i.1 + 1 ≤ N₁
        · have h0 : i.1 ≤ N₁ := by omega
          have hlt : i.1 < N₁ := by omega
          simp only [U, w, Fin.val_succ, Fin.val_castSucc, h1, h0, hlt, ↓reduceDIte]
          exact hU₁step ⟨i.1, hlt⟩
        · by_cases h0 : i.1 ≤ N₁
          · have hi : i.1 = N₁ := by omega
            have hlt : ¬ (i.1 < N₁) := by omega
            simp only [U, w, Fin.val_succ, Fin.val_castSucc, h1, h0, hlt, ↓reduceDIte]
            have h0eq : U₁ ⟨i.1, Nat.lt_succ_of_le h0⟩ = U₂ 0 := by
              rw [← hglue]; congr 1; ext; exact hi
            rw [h0eq]
            have hstep0 := hU₂step ⟨0, by omega⟩
            convert hstep0 using 2 <;> (ext; simp [hi])
          · have hlt : ¬ (i.1 < N₁) := by omega
            simp only [U, w, Fin.val_succ, Fin.val_castSucc, h1, h0, hlt, ↓reduceDIte]
            have hstep2 := hU₂step ⟨i.1 - N₁, by omega⟩
            convert hstep2 using 2
            · ext; simp; omega
            · rfl
      · intro i
        by_cases hlt : i.1 < N₁
        · have h0 : i.1 ≤ N₁ := hlt.le
          simp only [U, w, Fin.val_castSucc, h0, hlt, ↓reduceDIte]
          exact hU₁p ⟨i.1, hlt⟩
        · by_cases h0 : i.1 ≤ N₁
          · have hi : i.1 = N₁ := by omega
            simp only [U, w, Fin.val_castSucc, h0, hlt, ↓reduceDIte]
            have h0eq : U₁ ⟨i.1, Nat.lt_succ_of_le h0⟩ = U₂ 0 := by
              rw [← hglue]; congr 1; ext; exact hi
            rw [h0eq]
            convert hU₂p ⟨0, by omega⟩ using 2 <;> simp [hi]
          · simp only [U, w, Fin.val_castSucc, h0, hlt, ↓reduceDIte]
            exact hU₂p ⟨i.1 - N₁, by omega⟩
      · intro i
        by_cases hlt : i.1 < N₁
        · simp only [d, hlt, ↓reduceDIte]; exact hd₁ne ⟨i.1, hlt⟩
        · simp only [d, hlt, ↓reduceDIte]; exact hd₂ne ⟨i.1 - N₁, by omega⟩
      · intro i
        by_cases hlt : i.1 < N₁
        · have h0 : i.1 ≤ N₁ := hlt.le
          simp only [U, w, d, Fin.val_castSucc, h0, hlt, ↓reduceDIte]
          exact hU₁d ⟨i.1, hlt⟩
        · by_cases h0 : i.1 ≤ N₁
          · have hi : i.1 = N₁ := by omega
            simp only [U, w, d, Fin.val_castSucc, h0, hlt, ↓reduceDIte]
            have h0eq : U₁ ⟨i.1, Nat.lt_succ_of_le h0⟩ = U₂ 0 := by
              rw [← hglue]; congr 1; ext; exact hi
            rw [h0eq]
            convert hU₂d ⟨0, by omega⟩ using 2 <;> simp [hi]
          · simp only [U, w, d, Fin.val_castSucc, h0, hlt, ↓reduceDIte]
            exact hU₂d ⟨i.1 - N₁, by omega⟩
      · have hIco : Finset.Ico (L - (k + 1)) L = insert (L - (k + 1)) (Finset.Ico (L - k) L) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp; omega), hsum₁, hsum₂, Fin.sum_univ_add, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => by simp [d, i.2]
        · refine Finset.sum_congr rfl fun i _ => by
            have hlt : ¬ (N₁ + i.1 < N₁) := by omega
            simp [d, hlt]
  obtain ⟨N, U, w, d, h0, htop, hstepU, hpU, hdne, hdU, hsum⟩ := hconcat L le_rfl
  refine ⟨N, U, w, d, h0, by simpa [Nat.sub_self, pPowSub_zero] using htop,
    hstepU, hpU, hdne, hdU, ?_⟩
  unfold wlen
  rw [Nat.sub_self] at hsum
  rw [Finset.range_eq_Ico]
  exact hsum

/-- **`eq:B2annihilator`**: a Teichmüller bracket of valuation `wlen M` annihilates `M`. -/
theorem exists_teich_annihilator (hz : z ≠ 0) (hL : 1 ≤ L) {M : Type*}
    [AddCommGroup M] [Module (TruncWitt p L z) M] (hM : IsFP (TruncWitt p L z) M) :
    ∃ d : V0 p, d ≠ 0 ∧ (valDomainV0 p).val d = wlen hz hL hM ∧
      ∀ m : M, Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p d) • m = 0 := by
  obtain ⟨N, U, w, d, h0, htop, hstepU, _, hdne, hdU, hsum⟩ := wlen_cyclic_filtration hz hL hM
  refine ⟨∏ i : Fin N, d i, Finset.prod_ne_zero_iff.mpr fun i _ => hdne i, ?_, ?_⟩
  · rw [hsum, (valDomainV0 p).val_prod Finset.univ d (fun i _ => hdne i)]
  · -- Prove by induction on `k ≤ N` that `∏_{i < k} [d i]` kills `U k`.
    have hkill : ∀ k : Fin (N + 1), ∀ m ∈ U k,
        Ideal.Quotient.mk (truncIdeal p L z)
          (WittVector.teichmuller p (∏ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k.1), d i)) • m = 0 := by
      intro ⟨k, hk⟩
      induction k with
      | zero =>
        intro m hm
        have hm0 : m = 0 := by
          have : U 0 = ⊥ := h0
          exact (Submodule.mem_bot _).mp (this ▸ hm)
        rw [hm0, smul_zero]
      | succ k ih =>
        intro m hm
        have hstep := hstepU ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        have hm' : m ∈ U (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin N).succ := hm
        rw [hstep] at hm'
        obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hm'
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
        have hfilt : Finset.univ.filter (fun i : Fin N => i.1 < k + 1) =
            insert ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (Finset.univ.filter (fun i : Fin N => i.1 < k)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        rw [hfilt, Finset.prod_insert (by simp), map_mul, map_mul, smul_add]
        have h1 : (Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p (d ⟨k, Nat.lt_of_succ_lt_succ hk⟩)) *
            Ideal.Quotient.mk (truncIdeal p L z)
              (WittVector.teichmuller p (∏ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k), d i))) • u = 0 := by
          rw [mul_smul, ih (Nat.lt_of_succ_lt hk) u hu, smul_zero]
        have h2 : (Ideal.Quotient.mk (truncIdeal p L z) (WittVector.teichmuller p (d ⟨k, Nat.lt_of_succ_lt_succ hk⟩)) *
            Ideal.Quotient.mk (truncIdeal p L z)
              (WittVector.teichmuller p (∏ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k), d i))) •
            (r • w ⟨k, Nat.lt_of_succ_lt_succ hk⟩) = 0 := by
          rw [mul_comm, mul_smul, smul_comm _ r]
          have hmem : r • (Ideal.Quotient.mk (truncIdeal p L z)
              (WittVector.teichmuller p (d ⟨k, Nat.lt_of_succ_lt_succ hk⟩)) • w ⟨k, Nat.lt_of_succ_lt_succ hk⟩) ∈
                U ⟨k, Nat.lt_of_succ_lt hk⟩ :=
            Submodule.smul_mem _ r (hdU ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
          exact ih (Nat.lt_of_succ_lt hk) _ hmem
        rw [h1, h2, add_zero]
    intro m
    have hfilt : Finset.univ.filter (fun i : Fin N => i.1 < (Fin.last N).1) = Finset.univ := by
      ext i; simp
    have := hkill (Fin.last N) m (by rw [htop]; trivial)
    rwa [hfilt] at this

end WLenProperties

/-! ## Precision for a jet (`lem:B2trunc`) -/

section JetPrecision

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

local instance : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun hu => (Local.norm_p_lt_one p.val ℂ_[p]).ne (Local.isUnit_iff_norm.mp hu)⟩

private lemma fontaine_incl_mul_eq_smul {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
    (F : Fontaine p) (a : F.A) (x : F.R K) : F.incl K a * x = a • x :=
  (Algebra.smul_def a x).symm

/-- **`lem:B2trunc` (algebraic congruence & kernel):**
For any slot `τ = (s, σ)`, `j ≥ 1`, `n ≥ 1`, nonzero `z : V0 p` with
`p^s * val z ≤ n * log p`, and `L ≥ j + n - 1`, there exists `η ∈ S = (fontaineModel p).R K`
such that `p^L ≡ η * ξ_τ^j (mod [z] S)`, and modulo `(p^L, [z]) S`, multiplication by `η` has
kernel equal to the ideal `(ξ_τ^j)`. -/
theorem lem_B2trunc_alg (s : ℕ) (σ : Fontaine.Branch p K) (j n L : ℕ)
    (hj : 1 ≤ j) (hL : j + n - 1 ≤ L)
    (z : V0 p) (hz : z ≠ 0)
    (hX : (p.val : ℝ) ^ s * (valDomainV0 p).val z ≤ (n : ℝ) * Real.log p.val) :
    let F := fontaineModel p
    let S := F.R K
    let ξτ := (F.factor K s).choose σ
    let Tz := F.incl K (WittVector.teichmuller p z)
    ∃ η : S,
      ((p.val : S) ^ L - η * ξτ ^ j ∈ Ideal.span {Tz}) ∧
      (∀ b : S, η * b ∈ Ideal.span {(p.val : S) ^ L, Tz} ↔
        b ∈ Ideal.span {ξτ ^ j, Tz}) := by
  intro F S ξτ Tz
  -- Let `P = F.br s p.val ∈ F.T`; then `F.atShift s P = p`, so `val_V0(P) = p^{-s} log p`.
  let tZ : F.A := WittVector.teichmuller p z
  let P : F.A := F.br s (p.val : ℂ_[p])
  have hPmem : P ∈ F.T := F.br_mem s _
  have hPval : F.atShift s P = (p.val : ℂ_[p]) :=
    F.br_spec s (Local.norm_p_lt_one p.val ℂ_[p]).le
  -- Show `[z] ∣ P^n` in `F.A` (= `Ainf p`) using `F.T_dvd` and `hX`.
  have hzdvd : tZ ∣ P ^ n := by
    apply F.T_dvd ⟨z, rfl⟩ (F.T.pow_mem hPmem n)
    -- Compare norms at `θ = F.atShift 0`: `‖θ(P^n)‖ = ‖p‖^{n / p^s} ≤ ‖z.untilt‖ = ‖θ([z])‖`.
    have hPnorm : ‖F.θ P‖ ^ (p.val ^ s) = (p.val : ℝ)⁻¹ := by
      rw [← norm_pow, ← F.atShift_T s hPmem, hPval, Local.norm_p]
    have hPpos : 0 < ‖F.θ P‖ := by
      by_contra h0
      have hle : ‖F.θ P‖ ≤ 0 := le_of_not_gt h0
      have heq : ‖F.θ P‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [heq, zero_pow (pow_ne_zero s p.prop.ne_zero)] at hPnorm
      exact (inv_pos.mpr (by exact_mod_cast p.prop.pos : (0 : ℝ) < p.val)).ne hPnorm
    have hlogP : Real.log ‖F.θ P‖ = -Real.log p.val / (p.val : ℝ) ^ s := by
      have h1 := congrArg Real.log hPnorm
      rw [Real.log_pow, Real.log_inv] at h1
      have hps : ((p.val : ℝ) ^ s) ≠ 0 := pow_ne_zero s (by exact_mod_cast p.prop.ne_zero)
      rw [eq_div_iff hps]
      simpa [mul_comm] using h1
    have hθz : F.θ tZ = (z.untilt : ℂ_[p]) := ainfTheta_teich p z
    have hzpos : 0 < ‖F.θ tZ‖ := by
      rw [hθz]
      have : (z.untilt : ℂ_[p]) ≠ 0 := by
        intro h0
        have h0u : ((0 : V0 p).untilt : ℂ_[p]) = 0 := by
          have : (0 : V0 p).untilt = 0 := by
            rw [← WittVector.fontaineTheta_teichmuller, WittVector.teichmuller_zero, map_zero]
          simp [this]
        have hle : ‖(z.untilt : ℂ_[p])‖ ≤ ‖((0 : V0 p).untilt : ℂ_[p])‖ := by rw [h0, h0u]
        exact hz (zero_dvd_iff.mp (v0_dvd_of_untilt p hle))
      exact norm_pos_iff.mpr this
    have hlogz : -Real.log ‖F.θ tZ‖ = (valDomainV0 p).val z := by
      rw [hθz]
      simp [valDomainV0, hz]
    rw [map_pow, norm_pow]
    rw [← Real.log_le_log_iff (pow_pos hPpos n) hzpos, Real.log_pow, hlogP]
    have hps_pos : (0 : ℝ) < (p.val : ℝ) ^ s := pow_pos (by exact_mod_cast p.prop.pos) s
    rw [← mul_div_assoc, div_le_iff₀ hps_pos]
    rw [← hlogz] at hX
    linarith
  -- Write `(p : S) = F.incl K P + F.xi K s = F.incl K P + ξτ * c`!
  have hξ_dvd : ξτ ∣ F.xi K s := by
    rw [(F.factor K s).choose_spec.1]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ σ)
  obtain ⟨c, hc⟩ := hξ_dvd
  have hp_eq : (p.val : S) = F.incl K P + ξτ * c := by
    have h1 : (p.val : F.A) = P + F.ξ s := by
      change (p.val : F.A) = P + ((p.val : F.A) - P); ring
    have h2 := congrArg (F.incl K) h1
    rw [map_natCast, map_add] at h2
    exact h2.trans (by rw [← hc]; rfl)
  -- Expand `(p : S)^L = (F.incl K P + ξτ * c)^L` via `add_pow`.
  let η : S := ∑ i ∈ (Finset.range (L + 1)).filter (j ≤ ·),
    (F.incl K P) ^ (L - i) * ξτ ^ (i - j) * c ^ i * (L.choose i : S)
  -- Prove the congruence `(p : S)^L - η * ξτ^j ∈ Ideal.span {Tz}` once.
  have hcong : (p.val : S) ^ L - η * ξτ ^ j ∈ Ideal.span {Tz} := by
    have hexp : (p.val : S) ^ L =
        ∑ i ∈ Finset.range (L + 1), (F.incl K P) ^ (L - i) * (ξτ * c) ^ i * (L.choose i : S) := by
      rw [hp_eq, add_comm, add_pow]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsplit : (p.val : S) ^ L - η * ξτ ^ j =
        ∑ i ∈ (Finset.range (L + 1)).filter (fun i => ¬ j ≤ i),
          (F.incl K P) ^ (L - i) * (ξτ * c) ^ i * (L.choose i : S) := by
      rw [hexp, ← Finset.sum_filter_add_sum_filter_not (Finset.range (L + 1)) (j ≤ ·)]
      have hηmul : η * ξτ ^ j =
          ∑ i ∈ (Finset.range (L + 1)).filter (j ≤ ·),
            (F.incl K P) ^ (L - i) * (ξτ * c) ^ i * (L.choose i : S) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hij : j ≤ i := (Finset.mem_filter.mp hi).2
        rw [mul_pow]
        have hpow : ξτ ^ (i - j) * ξτ ^ j = ξτ ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hij]
        linear_combination (F.incl K P) ^ (L - i) * c ^ i * (L.choose i : S) * hpow
      rw [hηmul, add_sub_cancel_left]
    rw [hsplit]
    refine Ideal.sum_mem _ fun i hi => ?_
    have hi_lt : i < j := Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2
    have hnge : n ≤ L - i := by omega
    obtain ⟨q, hq⟩ := hzdvd
    have hPn_dvd : Tz ∣ (F.incl K P) ^ (L - i) := by
      refine ⟨F.incl K q * (F.incl K P) ^ (L - i - n), ?_⟩
      calc (F.incl K P) ^ (L - i)
          = (F.incl K P) ^ n * (F.incl K P) ^ (L - i - n) := by
              rw [← pow_add, Nat.add_sub_of_le hnge]
        _ = F.incl K (P ^ n) * (F.incl K P) ^ (L - i - n) := by rw [(F.incl K).map_pow]
        _ = F.incl K (tZ * q) * (F.incl K P) ^ (L - i - n) := by rw [hq]
        _ = Tz * (F.incl K q * (F.incl K P) ^ (L - i - n)) := by
              rw [(F.incl K).map_mul]; change (Tz * F.incl K q) * _ = _; ring
    exact Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hPn_dvd _) _)
  refine ⟨η, hcong, ?_⟩
  obtain ⟨r₀, hr₀⟩ := Ideal.mem_span_singleton.mp hcong
  -- `p^L` is regular modulo `Tz S` because `S` is free over `F.A` (`F.basis K`) and `p` is regular mod `[z]`.
  have hp_reg_S : ∀ x : S, (p.val : S) ^ L * x ∈ Ideal.span {Tz} → x ∈ Ideal.span {Tz} := by
    intro x hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
    have hcoord : ∀ τ : Fontaine.Branch p K, tZ ∣ (F.basis K).repr x τ := by
      intro τ
      have hrepr := congrArg (fun a => (F.basis K).repr a τ) hy
      let pL : F.A := (p.val : F.A) ^ L
      have h1 : (F.basis K).repr ((p.val : S) ^ L * x) τ = pL * (F.basis K).repr x τ := by
        have hsmul : (p.val : S) ^ L * x = pL • x := by
          rw [← fontaine_incl_mul_eq_smul F pL x]
          have hpL : F.incl K pL = (p.val : S) ^ L := by
            simp only [pL, map_pow, map_natCast]
          rw [hpL]
        rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      have h2 : (F.basis K).repr (Tz * y) τ = tZ * (F.basis K).repr y τ := by
        have hsmul : Tz * y = tZ • y := fontaine_incl_mul_eq_smul F tZ y
        rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [h1, h2] at hrepr
      have hmul : ∀ m : ℕ, ∀ a b : F.A, (p.val : F.A) ^ m * a = tZ * b → tZ ∣ a := by
        intro m
        induction m with
        | zero => intro a b h; rw [pow_zero, one_mul] at h; exact ⟨b, h⟩
        | succ m ih =>
          intro a b h
          have h1' : (p.val : F.A) * ((p.val : F.A) ^ m * a) = tZ * b := by
            rw [← mul_assoc, ← pow_succ']; exact h
          obtain ⟨b', hb'⟩ := p_regular_mod_teich p hz h1'
          exact ih a b' hb'
      exact hmul L _ _ hrepr
    choose q hq using hcoord
    refine Ideal.mem_span_singleton.mpr ⟨∑ τ, (q τ : F.A) • F.basis K τ, ?_⟩
    rw [← (F.basis K).sum_repr x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hq τ, mul_smul]
    exact (fontaine_incl_mul_eq_smul F tZ ((q τ : F.A) • F.basis K τ)).symm
  intro b
  rw [Ideal.mem_span_pair, Ideal.mem_span_pair]
  constructor
  · rintro ⟨u, v, huv⟩
    -- `p^L * (b - ξτ^j * u) = b * (p^L - η * ξτ^j) - ξτ^j * (u * p^L - η * b) = Tz * (b * r₀ + ξτ^j * v)`!
    have hmul : (p.val : S) ^ L * (b - ξτ ^ j * u) ∈ Ideal.span {Tz} := by
      refine Ideal.mem_span_singleton.mpr ⟨b * r₀ + ξτ ^ j * v, ?_⟩
      linear_combination b * hr₀ - ξτ ^ j * huv
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hp_reg_S _ hmul)
    exact ⟨u, w, by linear_combination -hw⟩
  · rintro ⟨u, v, huv⟩
    exact ⟨u, η * v - u * r₀, by linear_combination u * hr₀ + η * huv⟩

end JetPrecision

end TwoBand.Jets
