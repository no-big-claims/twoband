import TwoBand.Jets.LocalVolumeProps
import TwoBand.Height.LocalLayers
import TwoBand.Height.SymPower
import TwoBand.Volume.ShortRows
import OAI.NumberTheory.Beal.Frobenius
import OAI.NumberTheory.Beal.JetBounds.Bridge
import OAI.NumberTheory.Beal.Jets.PrismSeparation
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Nakayama

/-!
# Pure Local Fontaine-Algebra Theorems for Symmetric Power Local Volumes (`spectral-main.tex` §§6.6 & 9.1)

Formalizes the three pure local Fontaine-algebra theorems connecting
`TwoBand.Jets.localColength`, `TwoBand.Height.realWeightedPivotSum`, and
`TwoBand.Height.SymPower`:

1. **Exact Galois / Inertia / Frobenius formula for `TwoBand.Jets.slotContact`**
   (`slotContact_eq_inertia_frob`, `slotContact_same_shift`, `slotContact_lt_shift`,
   `slotContact_gt_shift`).
2. **Base change from `SCoef p K` to `(fontaineModel p).A`**
   (`lem_E2base_localColength`, `spectral-main.tex` Lemma `lem:E2base` / eq. `E2:base`).
3. **Symmetric power volume formula in even degree `n = 2 * m`**
   (`lem_E2sym_pivotSum`, `lem_E2sym_pivotSum_rev`, `rank2Sys_primitive_repCorr`,
   `spectral-main.tex` Lemma `lem:E2sym` / eq. `E2:sym`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Volume

open scoped Classical BigOperators TensorProduct OAI.NumberTheory.Beal.Jets Polynomial Pointwise Matrix
open NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open OAI.NumberTheory.Beal.Jets
open TwoBand.Jets TwoBand.Height

/-! ## Section 1 · Exact Galois / Inertia / Frobenius Formula for `slotContact` -/

section SlotContactFormula

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

private lemma finset_prod_le_prod_nonneg {α : Type*} (S : Finset α) {f g : α → ℝ}
    (hf : ∀ a ∈ S, 0 ≤ f a) (hle : ∀ a ∈ S, f a ≤ g a) :
    ∏ a ∈ S, f a ≤ ∏ a ∈ S, g a := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hle_a : f a ≤ g a := hle a (Finset.mem_insert_self a s)
    have hprod_nn : 0 ≤ ∏ b ∈ s, f b :=
      Finset.prod_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb)
    exact mul_le_mul hle_a
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
        (fun b hb => hle b (Finset.mem_insert_of_mem hb)))
      hprod_nn (hfa.trans hle_a)

private lemma prod_eq_of_le_of_prod_eq {α : Type*} (S : Finset α) {f g : α → ℝ}
    (hf_pos : ∀ a ∈ S, 0 < f a) (hle : ∀ a ∈ S, f a ≤ g a)
    (hprod : ∏ a ∈ S, f a = ∏ a ∈ S, g a) :
    ∀ a ∈ S, f a = g a := by
  intro a ha
  by_contra hne
  have hlt : f a < g a := lt_of_le_of_ne (hle a ha) hne
  have hrest_pos : 0 < ∏ b ∈ S.erase a, f b :=
    Finset.prod_pos fun b hb => hf_pos b (Finset.mem_of_mem_erase hb)
  have hrest_le : ∏ b ∈ S.erase a, f b ≤ ∏ b ∈ S.erase a, g b :=
    finset_prod_le_prod_nonneg (S.erase a)
      (fun b hb => (hf_pos b (Finset.mem_of_mem_erase hb)).le)
      (fun b hb => hle b (Finset.mem_of_mem_erase hb))
  have h1 : ∏ b ∈ S, f b < ∏ b ∈ S, g b := by
    rw [← Finset.mul_prod_erase S f ha, ← Finset.mul_prod_erase S g ha]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt hrest_pos)
      (mul_le_mul_of_nonneg_left hrest_le ((hf_pos a ha).le.trans hlt.le))
  exact h1.ne hprod

omit [IsGalois ℚ K] in
private lemma valDomainOC_evOC_eq {p : Nat.Primes} (s : ℕ) (σ : Fontaine.Branch p K)
    {x : SCoef p K} (hx : (fontaineModel p).ev s σ x ≠ 0) :
    (valDomainOC p).val (evOC (p := p) (K := K) s σ x) = -Real.log ‖(fontaineModel p).ev s σ x‖ := by
  have hne : evOC (p := p) (K := K) s σ x ≠ 0 := fun h0 => hx (congrArg Subtype.val h0)
  change (if evOC (p := p) (K := K) s σ x = 0 then 0
    else -Real.log ‖((evOC (p := p) (K := K) s σ x : OC p) : ℂ_[p])‖) = _
  rw [ite_eq_right hne]
  rfl

omit [IsGalois ℚ K] in
private lemma coe_gal_smul (σ : Gal(K/ℚ)) (x : 𝓞 K) :
    ((σ • x : 𝓞 K) : K) = σ (x : K) := rfl

private lemma gal_smul_ideal_eq_map (g : Gal(K/ℚ)) (I : Ideal (𝓞 K)) :
    g • I = Ideal.map (galRestrict ℤ ℚ K (𝓞 K) g).toRingHom I := by
  have hact : ∀ x : 𝓞 K, galRestrict ℤ ℚ K (𝓞 K) g x = g • x := fun x => by
    apply Subtype.ext
    change ((galRestrict ℤ ℚ K (𝓞 K) g x : 𝓞 K) : K) = ((g • x : 𝓞 K) : K)
    rw [RingOfIntegers.coe_eq_algebraMap, algebraMap_galRestrict_apply ℤ g x]
    rfl
  ext y
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    Ideal.mem_map_iff_of_surjective ((galRestrict ℤ ℚ K (𝓞 K) g).toRingHom)
      (galRestrict ℤ ℚ K (𝓞 K) g).surjective]
  constructor
  · intro hy
    refine ⟨g⁻¹ • y, hy, ?_⟩
    change galRestrict ℤ ℚ K (𝓞 K) g (g⁻¹ • y) = y
    rw [hact, smul_inv_smul]
  · rintro ⟨x, hx, rfl⟩
    change g⁻¹ • (galRestrict ℤ ℚ K (𝓞 K) g x) ∈ I
    rwa [hact, inv_smul_smul]

omit [IsGalois ℚ K] in
private lemma mem_inertia_iff_abv_lt_one (v : FinPlace K) (σ : Gal(K/ℚ)) :
    σ ∈ v.asIdeal.inertia Gal(K/ℚ) ↔ ∀ x : 𝓞 K, v.abv (σ (x : K) - (x : K)) < 1 := by
  constructor
  · intro h x
    have hm : σ • x - x ∈ v.asIdeal := h x
    have hlt := (v.abv_lt_one_iff (σ • x - x)).mpr hm
    simpa [coe_gal_smul] using hlt
  · intro h x
    change σ • x - x ∈ v.asIdeal
    rw [← v.abv_lt_one_iff]
    simpa [coe_gal_smul] using h x

private lemma card_inertia_eq_e (v : FinPlace K) :
    Nat.card (v.asIdeal.inertia Gal(K/ℚ)) = v.e := by
  rw [Ideal.card_inertia_eq_ramificationIdxIn (v.asIdeal.under ℤ),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ v.asIdeal Gal(K/ℚ)]
  rfl

private lemma frob_mem_stabilizer (v : FinPlace K) :
    frob v ∈ MulAction.stabilizer Gal(K/ℚ) v.asIdeal := by
  rw [MulAction.mem_stabilizer_iff]
  have hmax : (frob v • v.asIdeal).IsMaximal := by
    rw [gal_smul_ideal_eq_map]
    exact Ideal.map_isMaximal_of_equiv (galRestrict ℤ ℚ K (𝓞 K) (frob v)).toRingEquiv
  apply hmax.eq_of_le v.isPrime.ne_top
  intro y hy
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ v.asIdeal, frob v • x = y := by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hy
    exact ⟨(frob v)⁻¹ • y, hy, smul_inv_smul _ _⟩
  rw [← v.abv_lt_one_iff]
  have hxlt : v.abv (x : K) < 1 := (v.abv_lt_one_iff x).mpr hx
  have hpow : v.abv ((x : K) ^ v.resPrime.val) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ (v.abv.nonneg _) hxlt v.resPrime.prop.ne_zero
  have hf := frob_spec v x
  have hsub : ((frob v • x : 𝓞 K) : K) = (frob v (x : K) - (x : K) ^ v.resPrime.val) +
      (x : K) ^ v.resPrime.val := by
    rw [coe_gal_smul]; ring
  rw [hsub]
  exact (v.isNonarchimedean _ _).trans_lt (max_lt hf hpow)

private lemma abv_of_mem_stabilizer (v : FinPlace K) {g : Gal(K/ℚ)}
    (hg : g ∈ MulAction.stabilizer Gal(K/ℚ) v.asIdeal) (x : K) :
    v.abv (g x) = v.abv x := by
  have hstab : g • v.asIdeal = v.asIdeal := hg
  have hmem_pow : ∀ (a : 𝓞 K) (n : ℕ), g • a ∈ v.asIdeal ^ n ↔ a ∈ v.asIdeal ^ n := by
    intro a n
    have hpow_stab : g • (v.asIdeal ^ n) = v.asIdeal ^ n := by
      rw [gal_smul_ideal_eq_map, Ideal.map_pow, ← gal_smul_ideal_eq_map, hstab]
    rw [← hpow_stab, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul, hpow_stab]
  have hO : ∀ a : 𝓞 K, v.abv (g (a : K)) = v.abv (a : K) := by
    intro a
    by_cases ha0 : a = 0
    · subst ha0; simp
    have haK : (a : K) ≠ 0 := by exact_mod_cast ha0
    have hgaK : g (a : K) ≠ 0 := fun h => haK (g.injective (by simpa using h))
    have hle1 : v.abv (g (a : K)) ≤ v.abv (a : K) := by
      have ha_step := v.abv_eq_step haK
      have hlog_le : WithZero.log (v.valuation K (a : K)) ≤ 0 := by
        have h1 : v.abv (a : K) ≤ 1 := v.abv_le_one a
        rw [ha_step, ← zpow_zero v.step] at h1
        exact (zpow_le_zpow_iff_right₀ v.one_lt_step).mp h1
      set n : ℕ := (-WithZero.log (v.valuation K (a : K))).toNat
      have hn : -(n : ℤ) = WithZero.log (v.valuation K (a : K)) := by omega
      have hmem : a ∈ v.asIdeal ^ n := (v.mem_pow_iff a n).mpr (by rw [ha_step, hn])
      have hgmem : g • a ∈ v.asIdeal ^ n := (hmem_pow a n).mpr hmem
      have hgle := (v.mem_pow_iff (g • a) n).mp hgmem
      rw [coe_gal_smul, hn] at hgle
      simpa [ha_step] using hgle
    have hle2 : v.abv (a : K) ≤ v.abv (g (a : K)) := by
      have hga_step := v.abv_eq_step hgaK
      have hlog_le : WithZero.log (v.valuation K (g (a : K))) ≤ 0 := by
        have h1 : v.abv (g (a : K)) ≤ 1 := by rw [← coe_gal_smul]; exact v.abv_le_one (g • a)
        rw [hga_step, ← zpow_zero v.step] at h1
        exact (zpow_le_zpow_iff_right₀ v.one_lt_step).mp h1
      set n : ℕ := (-WithZero.log (v.valuation K (g (a : K)))).toNat
      have hn : -(n : ℤ) = WithZero.log (v.valuation K (g (a : K))) := by omega
      have hgmem : g • a ∈ v.asIdeal ^ n := (v.mem_pow_iff (g • a) n).mpr (by
        rw [coe_gal_smul, hga_step, hn])
      have hmem : a ∈ v.asIdeal ^ n := (hmem_pow a n).mp hgmem
      have hale := (v.mem_pow_iff a n).mp hmem
      simpa [hga_step, hn] using hale
    exact le_antisymm hle1 hle2
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) x
  have hb0 : ((b : 𝓞 K) : K) ≠ 0 := by
    exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp b.property
  have hab' : x * ((b : 𝓞 K) : K) = (a : K) := hab
  have h1 : v.abv (g (x * ((b : 𝓞 K) : K))) = v.abv (g (a : K)) :=
    congrArg (fun z => v.abv (g z)) hab'
  rw [map_mul, map_mul, hO a, hO (b : 𝓞 K), ← hab', map_mul] at h1
  exact mul_right_cancel₀ ((v.abv.pos hb0).ne') h1

private lemma frob_pow_spec (v : FinPlace K) (k : ℕ) (x : 𝓞 K) :
    v.abv (((frob v) ^ k) (x : K) - (x : K) ^ (v.resPrime.val ^ k)) < 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    set y : 𝓞 K := (frob v) ^ k • x
    have h1 : v.abv (frob v (y : K) - (y : K) ^ v.resPrime.val) < 1 := frob_spec v y
    have hdiff : v.abv ((y : K) - (x : K) ^ (v.resPrime.val ^ k)) < 1 := by
      simpa [y, coe_gal_smul] using ih
    have hpow_diff : v.abv ((y : K) ^ v.resPrime.val - ((x : K) ^ (v.resPrime.val ^ k)) ^ v.resPrime.val) < 1 := by
      have hm : y - x ^ (v.resPrime.val ^ k) ∈ v.asIdeal := by
        rw [← v.abv_lt_one_iff]
        simpa using hdiff
      have hq : Ideal.Quotient.mk v.asIdeal y = Ideal.Quotient.mk v.asIdeal (x ^ (v.resPrime.val ^ k)) :=
        Ideal.Quotient.eq.mpr hm
      have hqp : Ideal.Quotient.mk v.asIdeal (y ^ v.resPrime.val) =
          Ideal.Quotient.mk v.asIdeal ((x ^ (v.resPrime.val ^ k)) ^ v.resPrime.val) := by
        rw [map_pow, map_pow, hq]
      have hmp : y ^ v.resPrime.val - (x ^ (v.resPrime.val ^ k)) ^ v.resPrime.val ∈ v.asIdeal :=
        Ideal.Quotient.eq.mp hqp
      have hlt := (v.abv_lt_one_iff _).mpr hmp
      simpa using hlt
    have hsplit : (((frob v) ^ (k + 1)) (x : K) - (x : K) ^ (v.resPrime.val ^ (k + 1))) =
        (frob v (y : K) - (y : K) ^ v.resPrime.val) +
        ((y : K) ^ v.resPrime.val - ((x : K) ^ (v.resPrime.val ^ k)) ^ v.resPrime.val) := by
      have hfy : ((frob v) ^ (k + 1)) (x : K) = frob v (y : K) := by
        rw [pow_succ', coe_gal_smul]
        rfl
      rw [hfy, pow_succ, pow_mul]
      ring
    rw [hsplit]
    exact (v.isNonarchimedean _ _).trans_lt (max_lt h1 hpow_diff)

omit [IsGalois ℚ K] in
private lemma emb_inv_apply (v : FinPlace K) (g : Gal(K/ℚ)) (x : K) :
    Jets.emb v g⁻¹ x = (v.embedding (g x) : ℂ_[v.resPrime]) := by
  simp [Jets.emb_apply]

omit [IsGalois ℚ K] in
private lemma norm_emb_inv_sub (v : FinPlace K) (g₁ g₂ : Gal(K/ℚ)) (x : K) :
    ‖Jets.emb v g₂⁻¹ x - Jets.emb v g₁⁻¹ x‖ = v.abv (g₂ x - g₁ x) := by
  have h1 : Jets.emb v g₂⁻¹ x - Jets.emb v g₁⁻¹ x = Jets.emb v 1 (g₂ x - g₁ x) := by
    simp [Jets.emb_apply, map_sub]
  rw [h1, Jets.emb_norm, inv_one, AlgEquiv.one_apply]

/-- For same shift `s`, if `g₂ * g₁⁻¹ ∉ I_v`, then `‖ev s (emb v g₂⁻¹) (etaSlot (s, emb v g₁⁻¹))‖ = 1`. -/
theorem norm_ev_etaSlot_same_shift_of_notMem_inertia (v : FinPlace K) (s : ℕ)
    {g₁ g₂ : Gal(K/ℚ)} (hnot : g₂ * g₁⁻¹ ∉ v.asIdeal.inertia Gal(K/ℚ)) :
    ‖(fontaineModel v.resPrime).ev s (Jets.emb v g₂⁻¹)
      (etaSlot (p := v.resPrime) (K := K) (s, Jets.emb v g₁⁻¹))‖ = 1 := by
  let F := fontaineModel v.resPrime
  rw [mem_inertia_iff_abv_lt_one] at hnot
  push Not at hnot
  obtain ⟨y, hy⟩ := hnot
  let x : 𝓞 K := g₁⁻¹ • y
  have hdvd : etaSlot (p := v.resPrime) (K := K) (s, Jets.emb v g₁⁻¹) ∣
      F.test s (Jets.emb v g₁⁻¹) x :=
    (evOC_eq_zero_iff_etaSlot_dvd (p := v.resPrime) (K := K) (s, Jets.emb v g₁⁻¹) _).mp
      (Subtype.ext (F.ev_test_self s (Jets.emb v g₁⁻¹) x))
  have hle : ‖F.ev s (Jets.emb v g₂⁻¹) (F.test s (Jets.emb v g₁⁻¹) x)‖ ≤
      ‖F.ev s (Jets.emb v g₂⁻¹) (etaSlot (p := v.resPrime) (K := K) (s, Jets.emb v g₁⁻¹))‖ :=
    F.norm_ev_le_of_dvd s (Jets.emb v g₂⁻¹) hdvd
  have hev : ‖F.ev s (Jets.emb v g₂⁻¹) (F.test s (Jets.emb v g₁⁻¹) x)‖ =
      v.abv ((g₂ * g₁⁻¹) (y : K) - (y : K)) := by
    rw [F.ev_test, norm_emb_inv_sub]
    have hx1 : g₁ (x : K) = (y : K) := by
      rw [coe_gal_smul]; exact g₁.apply_symm_apply _
    have hx2 : g₂ (x : K) = (g₂ * g₁⁻¹) (y : K) := by
      rw [coe_gal_smul]; rfl
    rw [hx1, hx2]
  rw [hev] at hle
  exact le_antisymm (F.norm_ev_le s (Jets.emb v g₂⁻¹) _) (hy.trans hle)

/-- `‖ev s τ (etaSlot (s, σ))‖ = ‖ev s σ (etaSlot (s, τ))‖` (same-shift symmetry). -/
private lemma norm_ev_etaSlot_same_shift_symm {p : Nat.Primes} (s : ℕ)
    (σ τ : Fontaine.Branch p K) :
    ‖(fontaineModel p).ev s τ (etaSlot (p := p) (K := K) (s, σ))‖ =
      ‖(fontaineModel p).ev s σ (etaSlot (p := p) (K := K) (s, τ))‖ := by
  by_cases h : σ = τ
  · subst h; rfl
  have hne1 : (s, σ) ≠ (s, τ) := fun e => h (congrArg Prod.snd e)
  have hne2 : (s, τ) ≠ (s, σ) := hne1.symm
  have hsymm := slotContact_symm (p := p) (K := K) (s, σ) (s, τ)
  unfold slotContact at hsymm
  rw [ite_eq_right hne1, ite_eq_right hne2] at hsymm
  have hpow : (((p.val : ℝ) ^ s)⁻¹) ≠ 0 := inv_ne_zero (pow_ne_zero s (by exact_mod_cast p.prop.ne_zero))
  have hval := mul_left_cancel₀ hpow hsymm
  have he1 : (fontaineModel p).ev s τ (etaSlot (p := p) (K := K) (s, σ)) ≠ 0 :=
    fun h0 => evOC_etaSlot_ne_zero hne1 (Subtype.ext h0)
  have he2 : (fontaineModel p).ev s σ (etaSlot (p := p) (K := K) (s, τ)) ≠ 0 :=
    fun h0 => evOC_etaSlot_ne_zero hne2 (Subtype.ext h0)
  rw [valDomainOC_evOC_eq s τ he1, valDomainOC_evOC_eq s σ he2, neg_inj] at hval
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr (norm_pos_iff.mpr he1))
    (Set.mem_Ioi.mpr (norm_pos_iff.mpr he2)) hval

private lemma eval_derivative_prod_X_sub_C {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → R) (x : R) :
    Polynomial.eval x (Polynomial.derivative (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i)))) =
      ∑ i ∈ s, ∏ j ∈ s.erase i, (x - f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C,
      one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, ih, Polynomial.eval_prod, Finset.sum_insert ha,
      Finset.erase_insert ha]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => by simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]

private lemma differentIdeal_gal_inv (g : Gal(K/ℚ)) :
    g • differentIdeal ℤ (𝓞 K) = differentIdeal ℤ (𝓞 K) := by
  have hmem_diff : ∀ (g : Gal(K/ℚ)) (x : 𝓞 K),
      x ∈ differentIdeal ℤ (𝓞 K) → g • x ∈ differentIdeal ℤ (𝓞 K) := by
    intro g x hx
    have hcoe : (x : K) ∈ IsLocalization.coeSubmodule K (differentIdeal ℤ (𝓞 K)) := ⟨x, hx, rfl⟩
    rw [coeSubmodule_differentIdeal ℤ ℚ, Submodule.mem_div_iff_forall_mul_mem] at hcoe
    suffices hg : ((g • x : 𝓞 K) : K) ∈ IsLocalization.coeSubmodule K (differentIdeal ℤ (𝓞 K)) by
      obtain ⟨y, hy, hyx⟩ := hg
      have : y = g • x := Subtype.ext hyx
      rwa [← this]
    rw [coeSubmodule_differentIdeal ℤ ℚ, Submodule.mem_div_iff_forall_mul_mem]
    intro y hy
    have hy' : g⁻¹ y ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 K) K) := by
      rw [Submodule.mem_traceDual] at hy ⊢
      intro z hz
      obtain ⟨a, rfl⟩ : ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = z := by
        simpa [Submodule.one_eq_range] using hz
      have htr := hy (algebraMap (𝓞 K) K (g • a)) (by
        rw [Submodule.one_eq_range]; exact ⟨g • a, rfl⟩)
      simp only [Algebra.traceForm_apply] at htr ⊢
      have heq : Algebra.trace ℚ K (y * algebraMap (𝓞 K) K (g • a)) =
          Algebra.trace ℚ K (g⁻¹ y * algebraMap (𝓞 K) K a) := by
        have hgi : g (g⁻¹ y) = y := g.apply_symm_apply y
        have hmul : g (g⁻¹ y * algebraMap (𝓞 K) K a) = y * algebraMap (𝓞 K) K (g • a) := by
          rw [map_mul, hgi]
          rfl
        rw [← hmul]
        have hconj : g.toLinearEquiv.conj (Algebra.lmul ℚ K (g⁻¹ y * algebraMap (𝓞 K) K a)) =
            Algebra.lmul ℚ K (g (g⁻¹ y * algebraMap (𝓞 K) K a)) := by
          ext t
          simp [LinearEquiv.conj_apply, map_mul]
        change LinearMap.trace ℚ K (Algebra.lmul ℚ K (g (g⁻¹ y * algebraMap (𝓞 K) K a))) =
          LinearMap.trace ℚ K (Algebra.lmul ℚ K (g⁻¹ y * algebraMap (𝓞 K) K a))
        rw [← hconj, LinearMap.trace_conj']
      rwa [← heq]
    have hmul := hcoe (g⁻¹ y) hy'
    rw [Submodule.one_eq_range] at hmul ⊢
    obtain ⟨c, hc⟩ := hmul
    refine ⟨g • c, ?_⟩
    have hgi : g (g⁻¹ y) = y := g.apply_symm_apply y
    change ((g • c : 𝓞 K) : K) = ((g • x : 𝓞 K) : K) * y
    have hc' : (c : K) = (x : K) * g⁻¹ y := hc
    rw [coe_gal_smul, coe_gal_smul, hc', map_mul, hgi]
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ differentIdeal ℤ (𝓞 K), g • x = y := by
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hy
      exact ⟨g⁻¹ • y, hy, smul_inv_smul _ _⟩
    exact hmem_diff g x hx
  · intro hy
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    exact hmem_diff g⁻¹ y hy

private lemma discr_norm_eq_step_pow_different_count (v : FinPlace K) :
    (v.step ^ (-(Multiset.count v.asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 K))) : ℤ))) ^
        Module.finrank ℚ K =
      ‖(NumberField.discr K : ℂ_[v.resPrime])‖ := by
  have hdiff_ZK_ne : differentIdeal ℤ (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
  set m : ℕ := Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 K)))
  let pZ : Ideal ℤ := v.asIdeal.under ℤ
  have hcount_over : ∀ P : Ideal (𝓞 K), P.IsPrime → P.LiesOver pZ →
      Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 K))) = m := by
    intro P hPp hPo
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup pZ v.asIdeal P Gal(K/ℚ)
    obtain ⟨Q, hQ_cop, hQ_eq⟩ := Ideal.eq_prime_pow_mul_coprime hdiff_ZK_ne v.asIdeal
    have hQ_smul : g • differentIdeal ℤ (𝓞 K) = (g • v.asIdeal) ^ m * (g • Q) := by
      rw [gal_smul_ideal_eq_map, hQ_eq, Ideal.map_mul, Ideal.map_pow,
        ← gal_smul_ideal_eq_map, ← gal_smul_ideal_eq_map]
    rw [differentIdeal_gal_inv g, hg] at hQ_smul
    have hcop_smul : P ⊔ (g • Q) = ⊤ := by
      rw [← hg, gal_smul_ideal_eq_map, gal_smul_ideal_eq_map, ← Ideal.map_sup, hQ_cop, Ideal.map_top]
    have hQ_ndvd : ¬ P ∣ (g • Q) := by
      intro hdvd
      have htop : (⊤ : Ideal (𝓞 K)) ≤ P := by
        rw [← hcop_smul]
        exact sup_le le_rfl (Ideal.dvd_iff_le.mp hdvd)
      exact hPp.ne_top (top_le_iff.mp htop)
    have hQ_ne : g • Q ≠ ⊥ := fun h0 => hQ_ndvd (by rw [h0]; exact dvd_zero _)
    have hP_ne : P ≠ ⊥ := by
      rw [← hg]
      intro h0
      exact v.ne_bot (by simpa using congrArg (g⁻¹ • ·) h0)
    have hP_prime : Prime P := Ideal.prime_of_isPrime hP_ne hPp
    rw [hQ_smul, UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero m hP_ne) hQ_ne,
      Multiset.count_add, UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible,
      normalize_eq, Multiset.count_singleton_self, mul_one]
    have h0 : Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (g • Q)) = 0 := by
      rw [Multiset.count_eq_zero]
      intro hmem
      exact hQ_ndvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem)
    rw [h0, add_zero]
  have hfac_discr :
      (NumberField.discr K).natAbs.factorization v.resPrime.val =
        (pZ.primesOver (𝓞 K)).ncard * v.f * m := by
    rw [← NumberField.absNorm_differentIdeal (K := K) (𝒪 := 𝓞 K)]
    have hprod_eq : (UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 K))).prod =
        differentIdeal ℤ (𝓞 K) :=
      associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hdiff_ZK_ne)
    set S := UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 K))
    have hS_ne : ∀ P ∈ S, P.absNorm ≠ 0 := fun P hP => by
      have hPne : P ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor P hP).ne_zero
      exact Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero hPne)
    have hnorm_prod : (differentIdeal ℤ (𝓞 K)).absNorm = (S.map Ideal.absNorm).prod := by
      rw [← hprod_eq, map_multiset_prod]
    rw [hnorm_prod]
    have hfac_multiset : ∀ M : Multiset ℕ, (∀ a ∈ M, a ≠ 0) →
        M.prod.factorization v.resPrime.val = (M.map fun a => a.factorization v.resPrime.val).sum := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | cons a M ih =>
        intro hne
        have ha : a ≠ 0 := hne a (Multiset.mem_cons_self a M)
        have hM : M.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => hne 0 (Multiset.mem_cons_of_mem h0) rfl)
        rw [Multiset.prod_cons, Nat.factorization_mul ha hM, Finsupp.add_apply,
          Multiset.map_cons, Multiset.sum_cons, ih (fun b hb => hne b (Multiset.mem_cons_of_mem hb))]
    rw [hfac_multiset (S.map Ideal.absNorm) (fun a ha => by
      obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp ha; exact hS_ne P hP)]
    rw [Multiset.map_map]
    have hP_fac : ∀ P ∈ S,
        P.absNorm.factorization v.resPrime.val = if P ∈ pZ.primesOver (𝓞 K) then v.f else 0 := by
      intro P hP
      have hP_prime_elem : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
      have hP_ne : P ≠ ⊥ := hP_prime_elem.ne_zero
      have hP_isPrime : P.IsPrime := Ideal.isPrime_of_prime hP_prime_elem
      let wP : FinPlace K := ⟨P, hP_isPrime, hP_ne⟩
      have hwP_norm : P.absNorm = wP.resPrime.val ^ wP.f := wP.absNorm_eq
      rw [hwP_norm, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hmem : P ∈ pZ.primesOver (𝓞 K)
      · rw [ite_eq_left hmem]
        have hpo : P.LiesOver pZ := hmem.2
        have hprime_eq : wP.resPrime.val = v.resPrime.val := by
          have h1 : wP.asIdeal.under ℤ = v.asIdeal.under ℤ := hpo.over.symm
          rw [wP.under_int, v.under_int] at h1
          have h2 := congrArg Ideal.absNorm h1
          simpa using h2
        rw [hprime_eq, Nat.Prime.factorization_self v.resPrime.prop, mul_one]
        change P.inertiaDeg ℤ = v.asIdeal.inertiaDeg ℤ
        exact Ideal.inertiaDeg_eq_of_isGaloisGroup pZ P v.asIdeal Gal(K/ℚ)
      · rw [ite_eq_right hmem]
        have hprime_ne : wP.resPrime.val ≠ v.resPrime.val := by
          intro heq
          apply hmem
          refine ⟨hP_isPrime, ⟨?_⟩⟩
          change v.asIdeal.under ℤ = wP.asIdeal.under ℤ
          rw [v.under_int, wP.under_int, heq]
        have h0 : wP.resPrime.val.factorization v.resPrime.val = 0 := by
          simp [Nat.Prime.factorization wP.resPrime.prop, hprime_ne]
        rw [h0, mul_zero]
    have hfin_over : (pZ.primesOver (𝓞 K)).Finite := Algebra.QuasiFinite.finite_primesOver pZ
    have hmap_eq : (S.map (fun P => P.absNorm.factorization v.resPrime.val)).sum =
        ∑ P ∈ hfin_over.toFinset, Multiset.count P S * v.f := by
      have h1 : (S.map (fun P => P.absNorm.factorization v.resPrime.val)).sum =
          (S.map (fun P => if P ∈ pZ.primesOver (𝓞 K) then v.f else 0)).sum := by
        congr 1
        exact Multiset.map_congr rfl hP_fac
      rw [h1]
      have hgen : ∀ M : Multiset (Ideal (𝓞 K)),
          (M.map (fun P => if P ∈ hfin_over.toFinset then v.f else 0)).sum =
            ∑ P ∈ hfin_over.toFinset, Multiset.count P M * v.f := by
        intro M
        induction M using Multiset.induction_on with
        | empty => simp
        | cons P M ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, ih]
          by_cases hP : P ∈ hfin_over.toFinset
          · rw [ite_eq_left hP, ← Finset.add_sum_erase _ _ hP, ← Finset.add_sum_erase _ _ hP]
            have hrest : ∑ Q ∈ hfin_over.toFinset.erase P, Multiset.count Q (P ::ₘ M) * v.f =
                ∑ Q ∈ hfin_over.toFinset.erase P, Multiset.count Q M * v.f :=
              Finset.sum_congr rfl fun Q hQ => by
                rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hQ)]
            rw [hrest, Multiset.count_cons_self]
            ring
          · rw [ite_eq_right hP, zero_add]
            exact Finset.sum_congr rfl fun Q hQ => by
              have hQP : Q ≠ P := fun h => hP (h ▸ hQ)
              rw [Multiset.count_cons_of_ne hQP]
      have hcongr : (S.map (fun P => if P ∈ pZ.primesOver (𝓞 K) then v.f else 0)) =
          S.map (fun P => if P ∈ hfin_over.toFinset then v.f else 0) :=
        Multiset.map_congr rfl fun P _ => by simp
      rw [hcongr, hgen S]
    change (S.map (fun P => P.absNorm.factorization v.resPrime.val)).sum = _
    rw [hmap_eq]
    have hsum_const : ∑ P ∈ hfin_over.toFinset, Multiset.count P S * v.f =
        ∑ _P ∈ hfin_over.toFinset, m * v.f := by
      refine Finset.sum_congr rfl fun P hP => ?_
      rw [Set.Finite.mem_toFinset] at hP
      rw [hcount_over P hP.1 hP.2]
    rw [hsum_const, Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card _ hfin_over]
    ring
  have hfund : (pZ.primesOver (𝓞 K)).ncard * (v.e * v.f) = Module.finrank ℚ K := by
    have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn pZ (𝓞 K) Gal(K/ℚ)
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx pZ v.asIdeal Gal(K/ℚ),
      Ideal.inertiaDegIn_eq_inertiaDeg pZ v.asIdeal Gal(K/ℚ),
      IsGalois.card_aut_eq_finrank] at h
    exact h
  have hnorm_discr : ‖(NumberField.discr K : ℂ_[v.resPrime])‖ =
      (v.resPrime.val : ℝ) ^ (-((NumberField.discr K).natAbs.factorization v.resPrime.val : ℤ)) := by
    have hdiff_eq := differentVal_eq_factorization v.resPrime K
    unfold differentVal at hdiff_eq
    have hfin : (Module.finrank ℚ K : ℝ) ≠ 0 := by
      exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
    have hlog_eq : -Real.log ‖(NumberField.discr K : ℂ_[v.resPrime])‖ =
        ((NumberField.discr K).natAbs.factorization v.resPrime.val : ℝ) * Real.log v.resPrime.val :=
      (div_left_inj' hfin).mp hdiff_eq
    have hpos_lhs : 0 < ‖(NumberField.discr K : ℂ_[v.resPrime])‖ :=
      norm_pos_iff.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
    have hpos_rhs : 0 < (v.resPrime.val : ℝ) ^ (-((NumberField.discr K).natAbs.factorization v.resPrime.val : ℤ)) :=
      zpow_pos (by exact_mod_cast v.resPrime.prop.pos) _
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr hpos_lhs) (Set.mem_Ioi.mpr hpos_rhs)
    rw [Real.log_zpow, Int.cast_neg, Int.cast_natCast]
    linarith
  rw [hnorm_discr, hfac_discr, ← hfund]
  rw [← zpow_natCast, ← zpow_mul,
    show -(m : ℤ) * (((pZ.primesOver (𝓞 K)).ncard * (v.e * v.f) : ℕ) : ℤ) =
      (v.e : ℤ) * (-(((pZ.primesOver (𝓞 K)).ncard * v.f * m : ℕ) : ℤ)) by push_cast; ring,
    zpow_mul, zpow_natCast, v.step_pow_e]

private lemma inertiaFixedField_props (v : FinPlace K) :
    let H : Subgroup Gal(K/ℚ) := v.asIdeal.inertia Gal(K/ℚ)
    let L : IntermediateField ℚ K := IntermediateField.fixedField H
    let _ : NumberField L :=
      { to_charZero := inferInstance
        to_finiteDimensional := Module.Finite.left ℚ L K }
    let w : Ideal (𝓞 L) := v.asIdeal.under (𝓞 L)
    v.asIdeal.inertiaDeg (𝓞 L) = 1 ∧
      v.asIdeal.ramificationIdx (𝓞 L) = v.e ∧
      ¬ v.asIdeal ∣ (differentIdeal ℤ (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 K)) ∧
      w.map (algebraMap (𝓞 L) (𝓞 K)) = v.asIdeal ^ v.e ∧
      Nat.card Gal(K/L) = v.e := by
  let H : Subgroup Gal(K/ℚ) := v.asIdeal.inertia Gal(K/ℚ)
  let L : IntermediateField ℚ K := IntermediateField.fixedField H
  let _ : NumberField L :=
    { to_charZero := inferInstance
      to_finiteDimensional := Module.Finite.left ℚ L K }
  let _ : IsGalois L K := inferInstance
  let eH : H ≃* Gal(K/L) :=
    (MulEquiv.subgroupCongr (IntermediateField.fixingSubgroup_fixedField H).symm).trans
      (IntermediateField.fixingSubgroupEquiv L)
  have heH_apply : ∀ (σ : H) (x : K), eH σ x = σ.1 x := fun _ _ => rfl
  let w : Ideal (𝓞 L) := v.asIdeal.under (𝓞 L)
  have hw_prime : w.IsPrime := inferInstance
  have hw_ne_bot : w ≠ ⊥ := Ideal.under_ne_bot _ v.ne_bot
  have hw_max : w.IsMaximal := hw_prime.isMaximal hw_ne_bot
  have _ : v.asIdeal.LiesOver w := ⟨rfl⟩
  have _ : w.LiesOver (v.asIdeal.under ℤ) := by
    constructor
    change (v.asIdeal.under ℤ) = (v.asIdeal.under (𝓞 L)).under ℤ
    rw [Ideal.under_under]
  have hinertia_top : v.asIdeal.inertia Gal(K/L) = ⊤ := by
    rw [eq_top_iff]
    intro g _ x
    change g • x - x ∈ v.asIdeal
    have hgH : (eH.symm g).1 ∈ H := (eH.symm g).2
    have hsmul : g • x = (eH.symm g).1 • x := by
      apply Subtype.ext
      change g (x : K) = (eH.symm g).1 (x : K)
      rw [← heH_apply (eH.symm g), eH.apply_symm_apply]
    rw [hsmul]
    exact hgH x
  have hstab_top : MulAction.stabilizer Gal(K/L) v.asIdeal = ⊤ := by
    rw [eq_top_iff]
    exact fun g _ => Ideal.inertia_le_stabilizer v.asIdeal (hinertia_top ▸ Subgroup.mem_top g)
  have hcard_gal : Nat.card Gal(K/L) = v.e := by
    rw [← Nat.card_congr eH.toEquiv, card_inertia_eq_e v]
  have _ : Finite (𝓞 L ⧸ w) :=
    (Ideal.absNorm_ne_zero_iff w).mp
      (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero hw_ne_bot))
  have hf_vw : v.asIdeal.inertiaDeg (𝓞 L) = 1 := by
    have h := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(K/L)) w v.asIdeal
    rw [hstab_top, hinertia_top] at h
    have hpos : 0 < Nat.card (⊤ : Subgroup Gal(K/L)) := by
      rw [Nat.card_congr (Subgroup.topEquiv (G := Gal(K/L))).toEquiv, hcard_gal]
      exact v.e_pos
    nlinarith
  have he_vw : v.asIdeal.ramificationIdx (𝓞 L) = v.e := by
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx w v.asIdeal Gal(K/L),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(K/L)) w v.asIdeal,
      hinertia_top, Nat.card_congr (Subgroup.topEquiv (G := Gal(K/L))).toEquiv, hcard_gal]
  have he_wp : w.ramificationIdx ℤ = 1 := by
    have ht := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 L) (T := 𝓞 K) w v.asIdeal
    change v.e = w.ramificationIdx ℤ * v.asIdeal.ramificationIdx (𝓞 L) at ht
    rw [he_vw] at ht
    have hpos := v.e_pos
    nlinarith
  have hw_ndvd_diff : ¬ w ∣ differentIdeal ℤ (𝓞 L) := by
    have hp_ne_bot : (v.asIdeal.under ℤ) ≠ ⊥ := Ideal.under_ne_bot _ v.ne_bot
    have hp_map_ne : (v.asIdeal.under ℤ).map (algebraMap ℤ (𝓞 L)) ≠ ⊥ :=
      (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective ℤ (𝓞 L))).not.mpr hp_ne_bot
    obtain ⟨Q, hQ_cop, hQ_eq⟩ := Ideal.eq_prime_pow_mul_coprime hp_map_ne w
    rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (v.asIdeal.under ℤ) w hp_map_ne,
      he_wp, pow_one] at hQ_eq
    have _ : (v.asIdeal.under ℤ).IsMaximal :=
      (inferInstance : (v.asIdeal.under ℤ).IsPrime).isMaximal hp_ne_bot
    have _ : Finite (ℤ ⧸ v.asIdeal.under ℤ) := by
      rw [v.under_int]
      have _ : NeZero v.resPrime.val := ⟨v.resPrime.prop.ne_zero⟩
      exact Finite.of_equiv (ZMod v.resPrime.val)
        (Int.quotientSpanNatEquivZMod v.resPrime.val).symm.toEquiv
    exact not_dvd_differentIdeal_of_isCoprime ℤ w Q (Ideal.isCoprime_iff_sup_eq.mpr hQ_cop) hQ_eq.symm
  have hv_ndvd_diffL : ¬ v.asIdeal ∣ (differentIdeal ℤ (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 K)) := by
    intro hdvd
    apply hw_ndvd_diff
    rw [Ideal.dvd_iff_le] at hdvd ⊢
    intro x hx
    change algebraMap (𝓞 L) (𝓞 K) x ∈ v.asIdeal
    exact hdvd (Ideal.mem_map_of_mem _ hx)
  have hw_map_eq : w.map (algebraMap (𝓞 L) (𝓞 K)) = v.asIdeal ^ v.e := by
    have hw_map_ne : w.map (algebraMap (𝓞 L) (𝓞 K)) ≠ ⊥ :=
      (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 K))).not.mpr hw_ne_bot
    obtain ⟨Q, hQ_cop, hQ_eq⟩ := Ideal.eq_prime_pow_mul_coprime hw_map_ne v.asIdeal
    rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count w v.asIdeal hw_map_ne, he_vw] at hQ_eq
    have hQ_top : Q = ⊤ := by
      by_contra hQt
      obtain ⟨P, hPmax, hQP⟩ := Ideal.exists_le_maximal Q hQt
      have _ : P.IsPrime := hPmax.isPrime
      have _ : P.LiesOver w := by
        constructor
        refine hw_max.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_
        rw [← Ideal.map_le_iff_le_comap, hQ_eq]
        exact Ideal.mul_le_right.trans hQP
      obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup w v.asIdeal P Gal(K/L)
      have hPv : P = v.asIdeal := by
        rw [← hg, show g • v.asIdeal = v.asIdeal from (hstab_top ▸ Subgroup.mem_top g : g ∈ _)]
      subst hPv
      have hle_top : (⊤ : Ideal (𝓞 K)) ≤ v.asIdeal := by
        rw [← hQ_cop]
        exact sup_le le_rfl hQP
      exact v.isPrime.ne_top (top_le_iff.mp hle_top)
    rw [hQ_eq, hQ_top, Ideal.mul_top]
  exact ⟨hf_vw, he_vw, hv_ndvd_diffL, hw_map_eq, hcard_gal⟩

private lemma inertiaFixedField_adjoin_uniformizer (v : FinPlace K) (ϖ : 𝓞 K)
    (hϖ : v.abv (ϖ : K) = v.step⁻¹)
    (he_vw : v.asIdeal.ramificationIdx (𝓞 (IntermediateField.fixedField (v.asIdeal.inertia Gal(K/ℚ)))) = v.e)
    (hcard_gal : Nat.card Gal(K/(IntermediateField.fixedField (v.asIdeal.inertia Gal(K/ℚ)))) = v.e) :
    Algebra.adjoin (IntermediateField.fixedField (v.asIdeal.inertia Gal(K/ℚ))) {(ϖ : K)} = ⊤ := by
  let H : Subgroup Gal(K/ℚ) := v.asIdeal.inertia Gal(K/ℚ)
  let L : IntermediateField ℚ K := IntermediateField.fixedField H
  let _ : NumberField L :=
    { to_charZero := inferInstance
      to_finiteDimensional := Module.Finite.left ℚ L K }
  let w : Ideal (𝓞 L) := v.asIdeal.under (𝓞 L)
  have _ : v.asIdeal.LiesOver w := ⟨rfl⟩
  have hϖ_mem : ϖ ∈ v.asIdeal := by
    rw [← v.abv_lt_one_iff, hϖ]
    exact inv_lt_one_of_one_lt₀ v.one_lt_step
  have hϖ_not_sq : ϖ ∉ v.asIdeal ^ 2 := by
    rw [v.mem_pow_iff, hϖ, show (-(2 : ℕ) : ℤ) = -2 by rfl, zpow_neg, zpow_two,
      mul_inv, not_le]
    exact mul_lt_of_lt_one_right (inv_pos.mpr v.step_pos) (inv_lt_one_of_one_lt₀ v.one_lt_step)
  let M : IntermediateField L K := IntermediateField.adjoin L {(ϖ : K)}
  suffices hM : M = ⊤ by
    have hEq : M.toSubalgebra = Algebra.adjoin L {(ϖ : K)} :=
      IntermediateField.adjoin_toSubalgebra {(ϖ : K)}
    rw [← hEq, hM]
    rfl
  have _ : NumberField M :=
    { to_charZero := inferInstance
      to_finiteDimensional := Module.Finite.left ℚ M K }
  let vM : Ideal (𝓞 M) := v.asIdeal.under (𝓞 M)
  have _ : vM.LiesOver w := by
    constructor
    change (v.asIdeal.under (𝓞 L)) = (v.asIdeal.under (𝓞 M)).under (𝓞 L)
    rw [Ideal.under_under]
  have _ : v.asIdeal.LiesOver vM := ⟨rfl⟩
  have he_vM : v.asIdeal.ramificationIdx (𝓞 M) = 1 := by
    have hpos : 0 < v.asIdeal.ramificationIdx (𝓞 M) := by
      have _ : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
      exact Ideal.ramificationIdx_pos ..
    by_contra hne1
    have hge2 : 2 ≤ v.asIdeal.ramificationIdx (𝓞 M) := by omega
    let ϖM_val : M := ⟨(ϖ : K), IntermediateField.mem_adjoin_simple_self L (ϖ : K)⟩
    have hϖM_int : IsIntegral ℤ ϖM_val := by
      obtain ⟨P, hPm, hP0⟩ := ϖ.property
      refine ⟨P, hPm, ?_⟩
      have hP0' : Polynomial.aeval (algebraMap M K ϖM_val) P = 0 := hP0
      rw [Polynomial.aeval_algebraMap_apply] at hP0'
      exact (FaithfulSMul.algebraMap_injective M K) (hP0'.trans (map_zero _).symm)
    let ϖM : 𝓞 M := ⟨ϖM_val, hϖM_int⟩
    have hϖM_mem : ϖM ∈ vM := hϖ_mem
    have hle_pow : vM.map (algebraMap (𝓞 M) (𝓞 K)) ≤ v.asIdeal ^ (v.asIdeal.ramificationIdx (𝓞 M)) := by
      have hvM_ne : vM.map (algebraMap (𝓞 M) (𝓞 K)) ≠ ⊥ :=
        (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 M) (𝓞 K))).not.mpr
          (Ideal.under_ne_bot _ v.ne_bot)
      rw [← Ideal.dvd_iff_le]
      obtain ⟨Q, _, hQ⟩ := Ideal.eq_prime_pow_mul_coprime hvM_ne v.asIdeal
      rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count vM v.asIdeal hvM_ne] at hQ
      exact ⟨Q, hQ⟩
    have hϖ_in : ϖ ∈ v.asIdeal ^ 2 :=
      (Ideal.pow_le_pow_right hge2) (hle_pow (Ideal.mem_map_of_mem _ hϖM_mem))
    exact hϖ_not_sq hϖ_in
  have he_Mw : vM.ramificationIdx (𝓞 L) = v.e := by
    have ht := Ideal.ramificationIdx_tower (R := 𝓞 L) (S := 𝓞 M) (T := 𝓞 K) vM v.asIdeal
    rw [he_vM, mul_one, he_vw] at ht
    exact ht.symm
  have hle_dim : v.e ≤ Module.finrank L M := by
    rw [← he_Mw]
    let _ : Fintype (w.primesOver (𝓞 M)) := (Algebra.QuasiFinite.finite_primesOver w).fintype
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := 𝓞 L) (S := 𝓞 M) (p := w)
    have h1 : vM.ramificationIdx (𝓞 L) * vM.inertiaDeg (𝓞 L) ≤ Module.finrank (𝓞 L) (𝓞 M) := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun q : w.primesOver (𝓞 M) =>
          q.1.ramificationIdx (𝓞 L) * q.1.inertiaDeg (𝓞 L))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨vM, inferInstance, inferInstance⟩)
    rw [← IsFractionRing.finrank_eq (𝓞 L) L (𝓞 M) M] at h1
    have hfpos : 0 < vM.inertiaDeg (𝓞 L) := by
      have _ : AddMonoid.FG (𝓞 M) := AddMonoid.fg_of_addGroup_fg
      exact Ideal.inertiaDeg_pos ..
    nlinarith
  have hdim_KL : Module.finrank L K = v.e := by
    rw [← IsGalois.card_aut_eq_finrank L K, hcard_gal]
  have hmul := Module.finrank_mul_finrank L M K
  have hM_eq : Module.finrank L M = Module.finrank L K := by
    have hpos : 0 < Module.finrank M K := Module.finrank_pos
    nlinarith
  have hsub_eq : M.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq hM_eq
  rw [eq_top_iff]
  intro x _
  exact (SetLike.ext_iff.mp hsub_eq x).mpr trivial

private lemma inertiaFixedField_deriv_eq_prod (v : FinPlace K) (ϖ : 𝓞 K)
    (hϖ_gen : Algebra.adjoin (IntermediateField.fixedField (v.asIdeal.inertia Gal(K/ℚ))) {(ϖ : K)} = ⊤) :
    let H : Subgroup Gal(K/ℚ) := v.asIdeal.inertia Gal(K/ℚ)
    let L : IntermediateField ℚ K := IntermediateField.fixedField H
    ((Polynomial.aeval ϖ (Polynomial.derivative (minpoly (𝓞 L) ϖ)) : 𝓞 K) : K) =
      ∏ σ ∈ Finset.univ.filter (fun σ : Gal(K/ℚ) => σ ∈ H ∧ σ ≠ 1), ((ϖ : K) - σ (ϖ : K)) := by
  let H : Subgroup Gal(K/ℚ) := v.asIdeal.inertia Gal(K/ℚ)
  let L : IntermediateField ℚ K := IntermediateField.fixedField H
  let _ : NumberField L :=
    { to_charZero := inferInstance
      to_finiteDimensional := Module.Finite.left ℚ L K }
  let _ : IsGalois L K := inferInstance
  let eH : H ≃* Gal(K/L) :=
    (MulEquiv.subgroupCongr (IntermediateField.fixingSubgroup_fixedField H).symm).trans
      (IntermediateField.fixingSubgroupEquiv L)
  have heH_apply : ∀ (σ : H) (x : K), eH σ x = σ.1 x := fun _ _ => rfl
  have hInt : IsIntegral (𝓞 L) ϖ := IsIntegralClosure.isIntegral (𝓞 L) K ϖ
  have hmin_coe : (minpoly (𝓞 L) ϖ).map (algebraMap (𝓞 L) L) = minpoly L (ϖ : K) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions L K hInt).symm
  have hmin_K : (minpoly L (ϖ : K)).map (algebraMap L K) =
      ∏ g : Gal(K/L), (Polynomial.X - Polynomial.C (g (ϖ : K))) := by
    have hdeg : (minpoly L (ϖ : K)).natDegree = Fintype.card Gal(K/L) := by
      have h1 : (minpoly L (ϖ : K)).natDegree = Module.finrank L K := by
        rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (ϖ : K))]
        have htop : IntermediateField.adjoin L {(ϖ : K)} = ⊤ := by
          apply IntermediateField.toSubalgebra_injective
          rw [IntermediateField.adjoin_toSubalgebra {(ϖ : K)}, hϖ_gen]
          rfl
        rw [htop]
        exact LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
      rw [h1, ← IsGalois.card_aut_eq_finrank L K, Nat.card_eq_fintype_card]
    have hmon_L : ((minpoly L (ϖ : K)).map (algebraMap L K)).Monic :=
      (minpoly.monic (Algebra.IsIntegral.isIntegral (ϖ : K))).map _
    have hmon_R : (∏ g : Gal(K/L), (Polynomial.X - Polynomial.C (g (ϖ : K)))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun g _ => Polynomial.monic_X_sub_C _
    have hinj : Function.Injective (fun g : Gal(K/L) => g (ϖ : K)) := by
      intro g₁ g₂ h12
      apply AlgEquiv.ext
      intro x
      have hx : x ∈ Algebra.adjoin L {(ϖ : K)} := hϖ_gen ▸ trivial
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
      · rintro y hy; rw [Set.mem_singleton_iff.mp hy]; exact h12
      · intro r; rw [AlgEquiv.commutes, AlgEquiv.commutes]
      · intro a b _ _ ha hb; rw [map_add, map_add, ha, hb]
      · intro a b _ _ ha hb; rw [map_mul, map_mul, ha, hb]
    have hdvd : (∏ g : Gal(K/L), (Polynomial.X - Polynomial.C (g (ϖ : K)))) ∣
        (minpoly L (ϖ : K)).map (algebraMap L K) := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro g₁ _ g₂ _ hne
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hne (hinj h))))
      · intro g _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_map,
          ← Polynomial.aeval_def, ← AlgEquiv.coe_toAlgHom, Polynomial.aeval_algHom_apply,
          minpoly.aeval, map_zero]
    have hdeg_eq : ((minpoly L (ϖ : K)).map (algebraMap L K)).natDegree =
        (∏ g : Gal(K/L), (Polynomial.X - Polynomial.C (g (ϖ : K)))).natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap L K).injective, hdeg,
        Polynomial.natDegree_prod_of_monic _ _ (fun g _ => Polynomial.monic_X_sub_C _)]
      simp
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon_R hmon_L hdvd hdeg_eq.le
  have heval_deriv : Polynomial.aeval (ϖ : K) (Polynomial.derivative (minpoly L (ϖ : K))) =
      ∏ g ∈ Finset.univ.erase (1 : Gal(K/L)), ((ϖ : K) - g (ϖ : K)) := by
    have h1 : (Polynomial.derivative ((minpoly L (ϖ : K)).map (algebraMap L K))).eval (ϖ : K) =
        Polynomial.aeval (ϖ : K) (Polynomial.derivative (minpoly L (ϖ : K))) := by
      rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.aeval_def]
    rw [← h1, hmin_K, eval_derivative_prod_X_sub_C]
    rw [Finset.sum_eq_single (1 : Gal(K/L))]
    · intro g _ hg1
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hg1.symm, Finset.mem_univ _⟩) (by simp)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcoe_eq : ((Polynomial.aeval ϖ (Polynomial.derivative (minpoly (𝓞 L) ϖ)) : 𝓞 K) : K) =
      Polynomial.aeval (ϖ : K) (Polynomial.derivative (minpoly L (ϖ : K))) := by
    rw [← hmin_coe, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
    change algebraMap (𝓞 K) K (Polynomial.aeval ϖ (Polynomial.derivative (minpoly (𝓞 L) ϖ))) = _
    rw [← Polynomial.aeval_algebraMap_apply]
  dsimp only
  rw [hcoe_eq, heval_deriv]
  refine Finset.prod_bij (fun g _ => (eH.symm g).1) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and] at hg ⊢
    refine ⟨(eH.symm g).2, fun h1 => hg ?_⟩
    apply eH.symm.injective
    apply Subtype.ext
    simpa using h1
  · intro g₁ _ g₂ _ h
    exact eH.symm.injective (Subtype.ext h)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨eH ⟨σ, hσ.1⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by simp⟩
    intro h1
    exact hσ.2 (by simpa using congrArg (fun x : Gal(K/L) => (eH.symm x).1) h1)
  · intro g _
    have hg : g (ϖ : K) = (eH.symm g).1 (ϖ : K) := by
      rw [← heH_apply (eH.symm g), eH.apply_symm_apply]
    rw [hg]

omit [IsGalois ℚ K] in
private lemma inertiaFixedField_not_dvd_conductor (v : FinPlace K) (ϖ : 𝓞 K)
    (hϖ : v.abv (ϖ : K) = v.step⁻¹)
    (hf_vw : v.asIdeal.inertiaDeg (𝓞 (IntermediateField.fixedField (v.asIdeal.inertia Gal(K/ℚ)))) = 1)
    (hw_map_eq : (v.asIdeal.under (𝓞 (IntermediateField.fixedField (v.asIdeal.inertia Gal(K/ℚ))))).map
      (algebraMap (𝓞 (IntermediateField.fixedField (v.asIdeal.inertia Gal(K/ℚ)))) (𝓞 K)) =
      v.asIdeal ^ v.e) :
    ¬ v.asIdeal ∣ conductor (𝓞 (IntermediateField.fixedField (v.asIdeal.inertia Gal(K/ℚ)))) ϖ := by
  let H : Subgroup Gal(K/ℚ) := v.asIdeal.inertia Gal(K/ℚ)
  let L : IntermediateField ℚ K := IntermediateField.fixedField H
  let _ : NumberField L :=
    { to_charZero := inferInstance
      to_finiteDimensional := Module.Finite.left ℚ L K }
  let w : Ideal (𝓞 L) := v.asIdeal.under (𝓞 L)
  have hw_prime : w.IsPrime := inferInstance
  have hw_ne_bot : w ≠ ⊥ := Ideal.under_ne_bot _ v.ne_bot
  have hw_max : w.IsMaximal := hw_prime.isMaximal hw_ne_bot
  have _ : v.asIdeal.LiesOver w := ⟨rfl⟩
  have hϖ_mem : ϖ ∈ v.asIdeal := by
    rw [← v.abv_lt_one_iff, hϖ]
    exact inv_lt_one_of_one_lt₀ v.one_lt_step
  let Ssub : Submodule (𝓞 L) (𝓞 K) := Subalgebra.toSubmodule (Algebra.adjoin (𝓞 L) {ϖ})
  have hres_surj : Function.Surjective (algebraMap (𝓞 L ⧸ w) (𝓞 K ⧸ v.asIdeal)) := by
    have _ : w.IsMaximal := hw_max
    have _ : v.asIdeal.IsMaximal := v.isMaximal
    let _ : Field (𝓞 L ⧸ w) := Ideal.Quotient.field w
    let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have _ : Module.Finite (𝓞 L ⧸ w) (𝓞 K ⧸ v.asIdeal) :=
      Module.Finite.of_restrictScalars_finite (𝓞 L) (𝓞 L ⧸ w) (𝓞 K ⧸ v.asIdeal)
    have hdim : Module.finrank (𝓞 L ⧸ w) (𝓞 K ⧸ v.asIdeal) = 1 := by
      rw [← Ideal.inertiaDeg_eq_of_isFractionRing w v.asIdeal (𝓞 L ⧸ w) (𝓞 K ⧸ v.asIdeal)]
      exact hf_vw
    have hlin : LinearMap.range (Algebra.linearMap (𝓞 L ⧸ w) (𝓞 K ⧸ v.asIdeal)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hdim, LinearMap.finrank_range_of_inj (RingHom.injective _)]
      exact Module.finrank_self (𝓞 L ⧸ w)
    intro z
    exact (SetLike.ext_iff.mp hlin z).mpr trivial
  have happrox : ∀ k : ℕ, ∀ y : 𝓞 K, ∃ a ∈ Ssub, y - a ∈ v.asIdeal ^ k := by
    intro k
    induction k with
    | zero =>
      intro y
      exact ⟨0, Ssub.zero_mem, by simp⟩
    | succ k ih =>
      intro y
      obtain ⟨a, ha, hya⟩ := ih y
      have hsup : Ideal.span {ϖ ^ k} ⊔ v.asIdeal ^ (k + 1) = v.asIdeal ^ k := by
        apply le_antisymm
        · refine sup_le ?_ (Ideal.pow_le_pow_right (Nat.le_succ k))
          rw [Ideal.span_singleton_le_iff_mem]
          exact Ideal.pow_mem_pow hϖ_mem k
        · have hle_v : v.asIdeal ^ (k + 1) ≤ Ideal.span {ϖ ^ k} ⊔ v.asIdeal ^ (k + 1) := le_sup_right
          obtain ⟨m, _, hmeq⟩ :=
            (dvd_prime_pow (Ideal.prime_of_isPrime v.ne_bot v.isPrime) (k + 1)).mp
              (Ideal.dvd_iff_le.mpr hle_v)
          rw [associated_iff_eq] at hmeq
          rw [hmeq]
          have hmk : m ≤ k := by
            by_contra hgt
            have hge : k + 1 ≤ m := by omega
            have hmem_span : ϖ ^ k ∈ Ideal.span {ϖ ^ k} ⊔ v.asIdeal ^ (k + 1) :=
              Ideal.mem_sup_left (Ideal.mem_span_singleton_self (ϖ ^ k))
            have hmem_sq : ϖ ^ k ∈ v.asIdeal ^ (k + 1) :=
              (Ideal.pow_le_pow_right hge) (hmeq ▸ hmem_span)
            have hle_abv := (v.mem_pow_iff (ϖ ^ k) (k + 1)).mp hmem_sq
            have hcoe_pow : ((ϖ ^ k : 𝓞 K) : K) = (ϖ : K) ^ k := by push_cast; rfl
            rw [hcoe_pow, map_pow, hϖ, zpow_neg, zpow_natCast, ← inv_pow] at hle_abv
            have hlt_abv : (v.step⁻¹) ^ (k + 1) < (v.step⁻¹) ^ k := by
              rw [pow_succ]
              exact mul_lt_of_lt_one_right (pow_pos (inv_pos.mpr v.step_pos) k)
                (inv_lt_one_of_one_lt₀ v.one_lt_step)
            exact not_lt.mpr hle_abv hlt_abv
          exact Ideal.pow_le_pow_right hmk
      rw [← hsup, Submodule.mem_sup] at hya
      obtain ⟨_, hmem1, z, hz, hyaz⟩ := hya
      rw [Ideal.mem_span_singleton] at hmem1
      obtain ⟨b, rfl⟩ := hmem1
      obtain ⟨cbar, hcbar⟩ := hres_surj (Ideal.Quotient.mk v.asIdeal b)
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective cbar
      have hbc : b - algebraMap (𝓞 L) (𝓞 K) c ∈ v.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
        have h1 : Ideal.Quotient.mk v.asIdeal (algebraMap (𝓞 L) (𝓞 K) c) =
            algebraMap (𝓞 L ⧸ w) (𝓞 K ⧸ v.asIdeal) (Ideal.Quotient.mk w c) := rfl
        rw [h1, hcbar, sub_self]
      refine ⟨a + algebraMap (𝓞 L) (𝓞 K) c * ϖ ^ k, ?_, ?_⟩
      · refine Ssub.add_mem ha ?_
        change algebraMap (𝓞 L) (𝓞 K) c * ϖ ^ k ∈ Algebra.adjoin (𝓞 L) {ϖ}
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton ϖ)) k)
      · have hrew : y - (a + algebraMap (𝓞 L) (𝓞 K) c * ϖ ^ k) =
            (b - algebraMap (𝓞 L) (𝓞 K) c) * ϖ ^ k + z := by
          have h1 : y - a = ϖ ^ k * b + z := hyaz.symm
          linear_combination h1
        rw [hrew]
        refine (v.asIdeal ^ (k + 1)).add_mem ?_ hz
        rw [pow_succ']
        exact Ideal.mul_mem_mul hbc (Ideal.pow_mem_pow hϖ_mem k)
  let Qmod := 𝓞 K ⧸ Ssub
  have hfg : (⊤ : Submodule (𝓞 L) Qmod).FG := by
    have _ : Module.Finite (𝓞 L) (𝓞 K) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 K)
    have _ : Module.Finite (𝓞 L) Qmod := inferInstance
    exact Module.Finite.fg_top
  have hle_smul : (⊤ : Submodule (𝓞 L) Qmod) ≤ w • (⊤ : Submodule (𝓞 L) Qmod) := by
    have hmap_le : ∀ x ∈ w.map (algebraMap (𝓞 L) (𝓞 K)), ∀ s : 𝓞 K,
        Submodule.Quotient.mk (p := Ssub) (s * x) ∈ w • (⊤ : Submodule (𝓞 L) Qmod) := by
      intro x hx
      refine Submodule.span_induction (p := fun x _ => ∀ s : 𝓞 K,
          Submodule.Quotient.mk (p := Ssub) (s * x) ∈ w • (⊤ : Submodule (𝓞 L) Qmod))
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨r, hr, rfl⟩ s
        have h1 : Submodule.Quotient.mk (p := Ssub) (s * algebraMap (𝓞 L) (𝓞 K) r) =
            r • Submodule.Quotient.mk (p := Ssub) s := by
          rw [← Submodule.Quotient.mk_smul, Algebra.smul_def, mul_comm]
        rw [h1]
        exact Submodule.smul_mem_smul hr trivial
      · intro s; simp
      · intro x₁ x₂ _ _ hx₁ hx₂ s
        rw [mul_add, Submodule.Quotient.mk_add]
        exact (w • (⊤ : Submodule (𝓞 L) Qmod)).add_mem (hx₁ s) (hx₂ s)
      · intro t x _ hx s
        rw [smul_eq_mul, ← mul_assoc]
        exact hx (s * t)
    intro q _
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective Ssub q
    obtain ⟨a, ha, hya⟩ := happrox v.e y
    rw [← hw_map_eq] at hya
    have hqeq : Ssub.mkQ y = Submodule.Quotient.mk (p := Ssub) (1 * (y - a)) := by
      change Submodule.Quotient.mk (p := Ssub) y = _
      rw [one_mul]
      symm
      rw [Submodule.Quotient.eq]
      simpa using Ssub.neg_mem ha
    rw [hqeq]
    exact hmap_le (y - a) hya 1
  obtain ⟨r, hr_sub, hr_kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul w
      (⊤ : Submodule (𝓞 L) Qmod) hfg hle_smul
  have hr_not_w : r ∉ w := by
    intro hrw
    have h1 : (1 : 𝓞 L) ∈ w := by
      have := w.sub_mem hrw hr_sub
      simpa using this
    exact hw_max.ne_top (Ideal.eq_top_of_isUnit_mem w h1 isUnit_one)
  have hr_mem_cond : algebraMap (𝓞 L) (𝓞 K) r ∈ conductor (𝓞 L) ϖ := by
    rw [mem_conductor_iff]
    intro y
    have h0 : r • Submodule.Quotient.mk (p := Ssub) y = 0 := hr_kill _ trivial
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
    simpa [Ssub, Algebra.smul_def, mul_comm] using h0
  intro hdvd
  apply hr_not_w
  change algebraMap (𝓞 L) (𝓞 K) r ∈ v.asIdeal
  exact (Ideal.dvd_iff_le.mp hdvd) hr_mem_cond

/-- Different-ideal multiplicity equals `v.step`-exponent of the uniformizer difference product
over `I_v \ {1}` (`spectral-main.tex` eq. `E2:generator` / Hilbert different formula). -/
private lemma abv_prod_uniformizer_inertia_pow (v : FinPlace K) (ϖ : 𝓞 K)
    (hϖ : v.abv (ϖ : K) = v.step⁻¹) :
    (∏ σ ∈ Finset.univ.filter (fun σ : Gal(K/ℚ) => σ ∈ v.asIdeal.inertia Gal(K/ℚ) ∧ σ ≠ 1),
      v.abv ((ϖ : K) - σ (ϖ : K))) ^ Module.finrank ℚ K =
      ‖(NumberField.discr K : ℂ_[v.resPrime])‖ := by
  let H : Subgroup Gal(K/ℚ) := v.asIdeal.inertia Gal(K/ℚ)
  let L : IntermediateField ℚ K := IntermediateField.fixedField H
  let _ : NumberField L :=
    { to_charZero := inferInstance
      to_finiteDimensional := Module.Finite.left ℚ L K }
  obtain ⟨hf_vw, he_vw, hv_ndvd_diffL, hw_map_eq, hcard_gal⟩ := inertiaFixedField_props v
  have hϖ_gen := inertiaFixedField_adjoin_uniformizer v ϖ hϖ he_vw hcard_gal
  have hderiv_eq := inertiaFixedField_deriv_eq_prod v ϖ hϖ_gen
  have hv_ndvd_cond := inertiaFixedField_not_dvd_conductor v ϖ hϖ hf_vw hw_map_eq
  -- Compare `v.asIdeal`-multiplicities of `Ideal.span {d_elem}` and `differentIdeal ℤ (𝓞 K)`.
  set d_elem : 𝓞 K := Polynomial.aeval ϖ (Polynomial.derivative (minpoly (𝓞 L) ϖ))
  have hd_span : conductor (𝓞 L) ϖ * differentIdeal (𝓞 L) (𝓞 K) = Ideal.span {d_elem} :=
    conductor_mul_differentIdeal (𝓞 L) L K ϖ hϖ_gen
  have hdiff_trans : differentIdeal ℤ (𝓞 K) =
      differentIdeal (𝓞 L) (𝓞 K) * (differentIdeal ℤ (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 K)) :=
    differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 L) (𝓞 K)
  have hdiff_LK_ne : differentIdeal (𝓞 L) (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
  have hdiff_ZL_ne : (differentIdeal ℤ (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 K)) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 K))).not.mpr
      differentIdeal_ne_bot
  have hcond_ne : conductor (𝓞 L) ϖ ≠ ⊥ := fun h0 => hv_ndvd_cond (by rw [h0]; exact dvd_zero _)
  have hd_elem_ne : d_elem ≠ 0 := by
    intro h0
    have hbot : Ideal.span {d_elem} = ⊥ := by simp [h0]
    rw [← hd_span, Ideal.mul_eq_bot] at hbot
    exact hbot.elim hcond_ne hdiff_LK_ne
  have hcount_zero_of_ndvd : ∀ {I : Ideal (𝓞 K)}, I ≠ ⊥ → ¬ v.asIdeal ∣ I →
      Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors I) = 0 := by
    intro I _ hndvd
    rw [Multiset.count_eq_zero]
    intro hmem
    exact hndvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem)
  have hcount_d :
      Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {d_elem})) =
      Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 K))) := by
    have h1 : Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {d_elem})) =
        Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors (conductor (𝓞 L) ϖ)) +
        Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors (differentIdeal (𝓞 L) (𝓞 K))) := by
      rw [← hd_span, UniqueFactorizationMonoid.normalizedFactors_mul hcond_ne hdiff_LK_ne,
        Multiset.count_add]
    have h2 : Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 K))) =
        Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors (differentIdeal (𝓞 L) (𝓞 K))) +
        Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors
          ((differentIdeal ℤ (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 K)))) := by
      rw [hdiff_trans, UniqueFactorizationMonoid.normalizedFactors_mul hdiff_LK_ne hdiff_ZL_ne,
        Multiset.count_add]
    rw [h1, h2, hcount_zero_of_ndvd hcond_ne hv_ndvd_cond,
      hcount_zero_of_ndvd hdiff_ZL_ne hv_ndvd_diffL, zero_add, add_zero]
  set m : ℕ := Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 K)))
  -- Step 7: `v.abv (d_elem : K) = v.step ^ (-(m : ℤ))`.
  have hd_abv : v.abv (d_elem : K) = v.step ^ (-(m : ℤ)) := by
    have hspan_ne : Ideal.span {d_elem} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hd_elem_ne
    obtain ⟨Q, hQ_cop, hQ_eq⟩ := Ideal.eq_prime_pow_mul_coprime hspan_ne v.asIdeal
    rw [hcount_d] at hQ_eq
    have hd_mem : d_elem ∈ v.asIdeal ^ m := by
      have : Ideal.span {d_elem} ≤ v.asIdeal ^ m := by
        rw [hQ_eq]; exact Ideal.mul_le_left
      exact this (Ideal.mem_span_singleton_self d_elem)
    have hd_not_mem : d_elem ∉ v.asIdeal ^ (m + 1) := by
      intro hmem
      have hle : Ideal.span {d_elem} ≤ v.asIdeal ^ (m + 1) :=
        (Ideal.span_singleton_le_iff_mem _).mpr hmem
      rw [hQ_eq, pow_succ] at hle
      have hdvdQ : v.asIdeal ∣ Q := by
        have h1 : v.asIdeal ^ m * v.asIdeal ∣ v.asIdeal ^ m * Q := Ideal.dvd_iff_le.mpr hle
        exact (mul_dvd_mul_iff_left (pow_ne_zero m v.ne_bot)).mp h1
      have htop : (⊤ : Ideal (𝓞 K)) ≤ v.asIdeal := by
        rw [← hQ_cop]
        exact sup_le le_rfl (Ideal.dvd_iff_le.mp hdvdQ)
      exact v.isPrime.ne_top (top_le_iff.mp htop)
    have hle1 : v.abv (d_elem : K) ≤ v.step ^ (-(m : ℤ)) := (v.mem_pow_iff d_elem m).mp hd_mem
    have hnotle2 : ¬ v.abv (d_elem : K) ≤ v.step ^ (-((m + 1 : ℕ) : ℤ)) := fun h =>
      hd_not_mem ((v.mem_pow_iff d_elem (m + 1)).mpr h)
    have hdK_ne : (d_elem : K) ≠ 0 := by exact_mod_cast hd_elem_ne
    have hstep := v.abv_eq_step hdK_ne
    rw [hstep] at hle1 hnotle2 ⊢
    have hl1 : WithZero.log (v.valuation K (d_elem : K)) ≤ -(m : ℤ) :=
      (zpow_le_zpow_iff_right₀ v.one_lt_step).mp hle1
    have hl2 : ¬ WithZero.log (v.valuation K (d_elem : K)) ≤ -((m + 1 : ℕ) : ℤ) := fun h =>
      hnotle2 ((zpow_le_zpow_iff_right₀ v.one_lt_step).mpr h)
    have heq_log : WithZero.log (v.valuation K (d_elem : K)) = -(m : ℤ) := by omega
    rw [heq_log]
  have hprod_abv : ∏ σ ∈ Finset.univ.filter (fun σ : Gal(K/ℚ) => σ ∈ H ∧ σ ≠ 1),
      v.abv ((ϖ : K) - σ (ϖ : K)) = v.abv (d_elem : K) := by
    rw [hderiv_eq, map_prod]
  rw [hprod_abv, hd_abv]
  exact discr_norm_eq_step_pow_different_count v

/-- Exact uniformizer-difference product equals `‖ev s (emb v g₁⁻¹) (symParamRatio s (emb v g₁⁻¹))‖`. -/
theorem prod_abv_uniformizer_inertia (v : FinPlace K) (s : ℕ) (g₁ : Gal(K/ℚ))
    (ϖ : 𝓞 K) (hϖ : v.abv (ϖ : K) = v.step⁻¹) :
    ∏ σ ∈ Finset.univ.filter (fun σ : Gal(K/ℚ) => σ ∈ v.asIdeal.inertia Gal(K/ℚ) ∧ σ ≠ 1),
      v.abv ((ϖ : K) - σ (ϖ : K)) =
      ‖(fontaineModel v.resPrime).ev s (Jets.emb v g₁⁻¹)
        (symParamRatio (fontaineModel v.resPrime) K s (Jets.emb v g₁⁻¹))‖ := by
  have hpos : Module.finrank ℚ K ≠ 0 := (Module.finrank_pos (R := ℚ) (M := K)).ne'
  apply (pow_left_inj₀ (Finset.prod_nonneg fun _ _ => v.abv.nonneg _) (norm_nonneg _) hpos).mp
  rw [abv_prod_uniformizer_inertia_pow v ϖ hϖ, norm_ev_symParamRatio_pow]

/-- Exact same-shift formula for `TwoBand.Jets.slotContact`. -/
theorem slotContact_same_shift (v : FinPlace K) (s : ℕ) (g₁ g₂ : Gal(K/ℚ))
    (ϖ : 𝓞 K) (hϖ : v.abv (ϖ : K) = v.step⁻¹) :
    slotContact (p := v.resPrime) (K := K) (s, Jets.emb v g₁⁻¹) (s, Jets.emb v g₂⁻¹) =
      if g₂ = g₁ then 0
      else if g₂ * g₁⁻¹ ∈ v.asIdeal.inertia Gal(K/ℚ) then
        ((v.resPrime.val : ℝ) ^ s)⁻¹ * (-Real.log (v.abv ((ϖ : K) - (g₂ * g₁⁻¹) (ϖ : K))))
      else 0 := by
  let F := fontaineModel v.resPrime
  let σ₁ : Fontaine.Branch v.resPrime K := Jets.emb v g₁⁻¹
  let σ₂ : Fontaine.Branch v.resPrime K := Jets.emb v g₂⁻¹
  by_cases hg : g₂ = g₁
  · subst hg
    simp [slotContact]
  rw [ite_eq_right hg]
  have hne_slot : (s, σ₁) ≠ (s, σ₂) := fun h =>
    hg (inv_injective (Jets.emb_inj v (congrArg Prod.snd h)).symm)
  unfold slotContact
  rw [ite_eq_right hne_slot]
  have hev_ne : F.ev s σ₂ (etaSlot (p := v.resPrime) (K := K) (s, σ₁)) ≠ 0 :=
    fun h0 => evOC_etaSlot_ne_zero hne_slot (Subtype.ext h0)
  rw [valDomainOC_evOC_eq s σ₂ hev_ne]
  by_cases hin : g₂ * g₁⁻¹ ∈ v.asIdeal.inertia Gal(K/ℚ)
  · rw [ite_eq_left hin]
    congr 2
    let S := Finset.univ.filter (fun σ : Gal(K/ℚ) => σ ∈ v.asIdeal.inertia Gal(K/ℚ) ∧ σ ≠ 1)
    let f : Gal(K/ℚ) → ℝ := fun σ => v.abv ((ϖ : K) - σ (ϖ : K))
    let gfun : Gal(K/ℚ) → ℝ := fun σ =>
      ‖F.ev s (Jets.emb v (σ * g₁)⁻¹) (etaSlot (p := v.resPrime) (K := K) (s, σ₁))‖
    have hprod_eq : ∏ σ ∈ S, f σ = ∏ σ ∈ S, gfun σ := by
      rw [prod_abv_uniformizer_inertia v s g₁ ϖ hϖ]
      have hrhs1 : ‖F.ev s σ₁ (symParamRatio F K s σ₁)‖ =
          ∏ τ ∈ Finset.univ.erase σ₁, ‖F.ev s τ (etaSlot (p := v.resPrime) (K := K) (s, σ₁))‖ := by
        unfold symParamRatio
        rw [map_prod, norm_prod]
        refine Finset.prod_congr rfl fun τ _ => ?_
        exact (norm_ev_etaSlot_same_shift_symm s σ₁ τ).symm
      rw [hrhs1]
      let eG : Gal(K/ℚ) ≃ Fontaine.Branch v.resPrime K :=
        Equiv.ofBijective (fun σ => Jets.emb v (σ * g₁)⁻¹)
          ⟨fun a b hab => mul_right_cancel (inv_injective (Jets.emb_inj v hab)),
           fun τ => by
            obtain ⟨h, rfl⟩ := Jets.emb_surj v τ
            exact ⟨h⁻¹ * g₁⁻¹, by simp [mul_assoc]⟩⟩
      have hrhs2 : ∏ τ ∈ Finset.univ.erase σ₁, ‖F.ev s τ (etaSlot (p := v.resPrime) (K := K) (s, σ₁))‖ =
          ∏ σ ∈ Finset.univ.erase (1 : Gal(K/ℚ)), gfun σ := by
        symm
        refine Finset.prod_bij (fun σ _ => eG σ) ?_ ?_ ?_ ?_
        · intro σ hσ
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hσ ⊢
          intro heq
          apply hσ
          exact eG.injective (heq.trans (by simp [eG, σ₁]))
        · intro a _ b _ h; exact eG.injective h
        · intro τ hτ
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hτ
          refine ⟨eG.symm τ, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, eG.apply_symm_apply τ⟩
          intro h1
          apply hτ
          have := congrArg eG h1
          simpa [eG, σ₁] using this
        · intro σ _; rfl
      rw [hrhs2]
      symm
      refine Finset.prod_subset (fun σ hσ => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        exact Finset.mem_erase.mpr ⟨hσ.2, Finset.mem_univ _⟩) ?_
      intro σ hσ hnotS
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hσ
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnotS
      have hnot_in : (σ * g₁) * g₁⁻¹ ∉ v.asIdeal.inertia Gal(K/ℚ) := by
        simpa [mul_assoc] using fun h => hnotS h hσ
      exact norm_ev_etaSlot_same_shift_of_notMem_inertia v s hnot_in
    have hle : ∀ σ ∈ S, f σ ≤ gfun σ := by
      intro σ _
      let x : 𝓞 K := g₁⁻¹ • ϖ
      have hdvd : etaSlot (p := v.resPrime) (K := K) (s, σ₁) ∣ F.test s σ₁ x :=
        (evOC_eq_zero_iff_etaSlot_dvd (p := v.resPrime) (K := K) (s, σ₁) _).mp
          (Subtype.ext (F.ev_test_self s σ₁ x))
      have h1 := F.norm_ev_le_of_dvd s (Jets.emb v (σ * g₁)⁻¹) hdvd
      rw [F.ev_test, norm_emb_inv_sub] at h1
      have hx1 : g₁ (x : K) = (ϖ : K) := by
        rw [coe_gal_smul]; exact g₁.apply_symm_apply _
      have hx2 : (σ * g₁) (x : K) = σ (ϖ : K) := by
        change σ (g₁ (x : K)) = σ (ϖ : K); rw [hx1]
      rw [hx1, hx2, ← neg_sub (ϖ : K), map_neg_eq_map] at h1
      exact h1
    have hpos : ∀ σ ∈ S, 0 < f σ := by
      intro σ hσ
      have hprod_pos : 0 < ∏ τ ∈ S, f τ := by
        rw [prod_abv_uniformizer_inertia v s g₁ ϖ hϖ]
        exact norm_pos_iff.mpr (ev_symParamRatio_ne_zero F K s σ₁)
      by_contra hle0
      have h0 : f σ = 0 := le_antisymm (not_lt.mp hle0) (v.abv.nonneg _)
      exact hprod_pos.ne' (Finset.prod_eq_zero hσ h0)
    have hmem : g₂ * g₁⁻¹ ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin, fun h => hg (mul_inv_eq_one.mp h)⟩
    have heq := prod_eq_of_le_of_prod_eq S hpos hle hprod_eq (g₂ * g₁⁻¹) hmem
    congr 1
    simpa [f, gfun, σ₂, mul_assoc] using heq.symm
  · rw [ite_eq_right hin, norm_ev_etaSlot_same_shift_of_notMem_inertia v s hin,
      Real.log_one, neg_zero, mul_zero]

/-- Helper: `F.atShift s₂ (F.ξ s₁)` has norm `‖p‖` whenever `s₁ < s₂`. -/
private lemma norm_atShift_xi_of_lt {p : Nat.Primes} {s₁ s₂ : ℕ} (hlt : s₁ < s₂) :
    ‖(fontaineModel p).atShift s₂ ((fontaineModel p).ξ s₁)‖ = ‖(p.val : ℂ_[p])‖ := by
  let F := fontaineModel p
  obtain ⟨k, hk⟩ : ∃ k : ℕ, s₂ = s₁ + (k + 1) := ⟨s₂ - s₁ - 1, by omega⟩
  subst hk
  rw [Fontaine.ξ, map_sub, map_natCast, F.atShift_add_T s₁ (k + 1) (F.br_mem s₁ _),
    F.br_spec s₁ (OAI.NumberTheory.Transcendence.Arith.Local.norm_p_lt_one p.val ℂ_[p]).le]
  exact Fontaine.norm_sub_of_lt
    (Fontaine.normP_pow_lt (one_lt_pow₀ p.prop.one_lt (Nat.succ_ne_zero k)))

omit [IsGalois ℚ K] in
/-- Helper: `∏ τ, ‖F.ev s₂ τ x‖ ≤ ‖p‖` whenever `F.ev s₁ σ x = 0` and `s₁ < s₂`. -/
private lemma kernel_prod_bound_of_lt {p : Nat.Primes} {s₁ s₂ : ℕ} (hlt : s₁ < s₂)
    {σ : Fontaine.Branch p K} {x : SCoef p K}
    (h : (fontaineModel p).ev s₁ σ x = 0) :
    ∏ τ : Fontaine.Branch p K, ‖(fontaineModel p).ev s₂ τ x‖ ≤ ‖(p.val : ℂ_[p])‖ := by
  let F := fontaineModel p
  obtain ⟨z, hz⟩ : F.ξ s₁ ∣ Algebra.norm F.A x := by
    apply F.dvd_of_atShift
    rw [(F.split K s₁).norm]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) h
  rw [F.norm_prod_ev s₂ x, hz, map_mul, norm_mul, norm_atShift_xi_of_lt hlt]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_atShift_le s₂ z)

/-- Exact strictly-increasing shift formula (`s₁ < s₂`) for `TwoBand.Jets.slotContact`. -/
theorem slotContact_lt_shift (v : FinPlace K) {s₁ s₂ : ℕ} (hlt : s₁ < s₂) (g₁ g₂ : Gal(K/ℚ)) :
    slotContact (p := v.resPrime) (K := K) (s₁, Jets.emb v g₁⁻¹) (s₂, Jets.emb v g₂⁻¹) =
      if ∃ σ ∈ v.asIdeal.inertia Gal(K/ℚ), g₂ = (frob v) ^ (s₂ - s₁) * σ * g₁ then
        ((v.resPrime.val : ℝ) ^ s₂)⁻¹ * (Real.log v.resPrime.val / (v.e : ℝ))
      else 0 := by
  let F := fontaineModel v.resPrime
  let k : ℕ := s₂ - s₁
  have hk_pos : 0 < k := Nat.sub_pos_of_lt hlt
  have hs₂ : s₂ = s₁ + k := by omega
  let σ₁ : Fontaine.Branch v.resPrime K := Jets.emb v g₁⁻¹
  let σ₂ : Fontaine.Branch v.resPrime K := Jets.emb v g₂⁻¹
  have hne_slot : (s₁, σ₁) ≠ (s₂, σ₂) := fun h => hlt.ne (congrArg Prod.fst h)
  let P (h : Gal(K/ℚ)) : Prop := ∃ σ ∈ v.asIdeal.inertia Gal(K/ℚ), h = (frob v) ^ k * σ * g₁
  have hstab_frob_pow : (frob v) ^ k ∈ MulAction.stabilizer Gal(K/ℚ) v.asIdeal :=
    Subgroup.pow_mem _ (frob_mem_stabilizer v) k
  have hmatch_iff : ∀ h : Gal(K/ℚ),
      P h ↔ ∀ x : 𝓞 K, ‖Jets.emb v h⁻¹ x - σ₁ x ^ (v.resPrime.val ^ k)‖ < 1 := by
    intro h
    have hnorm_eq : ∀ x : 𝓞 K,
        ‖Jets.emb v h⁻¹ x - σ₁ x ^ (v.resPrime.val ^ k)‖ =
          v.abv (h (x : K) - (g₁ (x : K)) ^ (v.resPrime.val ^ k)) := by
      intro x
      have h1 : Jets.emb v h⁻¹ x - σ₁ x ^ (v.resPrime.val ^ k) =
          Jets.emb v 1 (h (x : K) - (g₁ (x : K)) ^ (v.resPrime.val ^ k)) := by
        rw [map_sub, map_pow, emb_inv_apply, emb_inv_apply, Jets.emb_apply, Jets.emb_apply,
          inv_one, AlgEquiv.one_apply, AlgEquiv.one_apply]
      rw [h1, Jets.emb_norm, inv_one, AlgEquiv.one_apply]
    simp_rw [hnorm_eq]
    constructor
    · rintro ⟨σ, hσ, rfl⟩ x
      set y : 𝓞 K := g₁ • x
      have h1 : v.abv (((frob v) ^ k) ((σ • y : 𝓞 K) : K) - ((σ • y : 𝓞 K) : K) ^ (v.resPrime.val ^ k)) < 1 :=
        frob_pow_spec v k (σ • y)
      have h2 : v.abv (((σ • y : 𝓞 K) : K) ^ (v.resPrime.val ^ k) - (y : K) ^ (v.resPrime.val ^ k)) < 1 := by
        have hm : σ • y - y ∈ v.asIdeal := hσ y
        have hq : Ideal.Quotient.mk v.asIdeal (σ • y) = Ideal.Quotient.mk v.asIdeal y :=
          Ideal.Quotient.eq.mpr hm
        have hqp : Ideal.Quotient.mk v.asIdeal ((σ • y) ^ (v.resPrime.val ^ k)) =
            Ideal.Quotient.mk v.asIdeal (y ^ (v.resPrime.val ^ k)) := by rw [map_pow, map_pow, hq]
        have hmp : (σ • y) ^ (v.resPrime.val ^ k) - y ^ (v.resPrime.val ^ k) ∈ v.asIdeal := Ideal.Quotient.eq.mp hqp
        simpa using (v.abv_lt_one_iff _).mpr hmp
      have hsplit : (((frob v) ^ k * σ * g₁) (x : K) - (g₁ (x : K)) ^ (v.resPrime.val ^ k)) =
          (((frob v) ^ k) ((σ • y : 𝓞 K) : K) - ((σ • y : 𝓞 K) : K) ^ (v.resPrime.val ^ k)) +
          (((σ • y : 𝓞 K) : K) ^ (v.resPrime.val ^ k) - (y : K) ^ (v.resPrime.val ^ k)) := by
        have hcoe1 : ((frob v) ^ k * σ * g₁) (x : K) = ((frob v) ^ k) ((σ • y : 𝓞 K) : K) := by
          simp only [y, coe_gal_smul]; rfl
        have hcoe2 : (y : K) = g₁ (x : K) := coe_gal_smul g₁ x
        rw [hcoe1, hcoe2]; ring
      rw [hsplit]
      exact (v.isNonarchimedean _ _).trans_lt (max_lt h1 h2)
    · intro hall
      have hmul_cancel : (frob v) ^ k * (((frob v) ^ k)⁻¹ * h * g₁⁻¹) * g₁ = h := by
        rw [← mul_assoc ((frob v) ^ k), ← mul_assoc ((frob v) ^ k), mul_inv_cancel, one_mul,
          mul_assoc, inv_mul_cancel, mul_one]
      refine ⟨((frob v) ^ k)⁻¹ * h * g₁⁻¹, ?_, hmul_cancel.symm⟩
      rw [mem_inertia_iff_abv_lt_one]
      intro y
      rw [← abv_of_mem_stabilizer v hstab_frob_pow]
      have h1 := hall (g₁⁻¹ • y)
      have hg1y : g₁ ((g₁⁻¹ • y : 𝓞 K) : K) = (y : K) := by
        rw [coe_gal_smul]; exact g₁.apply_symm_apply _
      rw [hg1y] at h1
      have h2 : v.abv (-(((frob v) ^ k) (y : K) - (y : K) ^ (v.resPrime.val ^ k))) < 1 := by
        rw [map_neg_eq_map]; exact frob_pow_spec v k y
      have hsplit : ((frob v) ^ k) ((((frob v) ^ k)⁻¹ * h * g₁⁻¹) (y : K) - (y : K)) =
          (h ((g₁⁻¹ • y : 𝓞 K) : K) - (y : K) ^ (v.resPrime.val ^ k)) +
          -(((frob v) ^ k) (y : K) - (y : K) ^ (v.resPrime.val ^ k)) := by
        rw [map_sub]
        have hl : ((frob v) ^ k) ((((frob v) ^ k)⁻¹ * h * g₁⁻¹) (y : K)) =
            h ((g₁⁻¹ • y : 𝓞 K) : K) := by
          rw [coe_gal_smul]
          have hge : ((frob v) ^ k) * (((frob v) ^ k)⁻¹ * h * g₁⁻¹) = h * g₁⁻¹ := by
            rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
          exact AlgEquiv.congr_fun hge (y : K)
        rw [hl]; ring
      rw [hsplit]
      exact (v.isNonarchimedean _ _).trans_lt (max_lt h1 h2)
  have hev_test_s2 : ∀ (h : Gal(K/ℚ)) (x : 𝓞 K),
      F.ev s₂ (Jets.emb v h⁻¹) (F.test s₁ σ₁ x) = Jets.emb v h⁻¹ x - σ₁ x ^ (v.resPrime.val ^ k) := by
    intro h x
    rw [Fontaine.test, map_sub, F.ev_const, F.ev_incl, hs₂,
      F.atShift_add_T s₁ k (F.br_mem s₁ _), F.br_spec s₁ (Fontaine.branch_norm σ₁ x)]
  have hnotP_norm : ∀ h : Gal(K/ℚ), ¬ P h →
      ‖F.ev s₂ (Jets.emb v h⁻¹) (etaSlot (p := v.resPrime) (K := K) (s₁, σ₁))‖ = 1 := by
    intro h hnot
    rw [hmatch_iff h] at hnot
    push Not at hnot
    obtain ⟨x, hx⟩ := hnot
    have hdvd : etaSlot (p := v.resPrime) (K := K) (s₁, σ₁) ∣ F.test s₁ σ₁ x :=
      (evOC_eq_zero_iff_etaSlot_dvd (p := v.resPrime) (K := K) (s₁, σ₁) _).mp
        (Subtype.ext (F.ev_test_self s₁ σ₁ x))
    have hle := F.norm_ev_le_of_dvd s₂ (Jets.emb v h⁻¹) hdvd
    rw [hev_test_s2 h x] at hle
    exact le_antisymm (F.norm_ev_le s₂ (Jets.emb v h⁻¹) _) (hx.trans hle)
  obtain ⟨ϖ, hϖ_val⟩ := v.valuation_exists_uniformizer' K
  have hϖ : v.abv (ϖ : K) = v.step⁻¹ := by
    rw [← zpow_neg_one, v.abv_eq_step_zpow_iff]
    exact hϖ_val
  have hP_ge : ∀ h : Gal(K/ℚ), P h →
      v.step⁻¹ ≤ ‖F.ev s₂ (Jets.emb v h⁻¹) (etaSlot (p := v.resPrime) (K := K) (s₁, σ₁))‖ := by
    rintro h ⟨σ, hσ, rfl⟩
    let x : 𝓞 K := g₁⁻¹ • ϖ
    have hdvd : etaSlot (p := v.resPrime) (K := K) (s₁, σ₁) ∣ F.test s₁ σ₁ x :=
      (evOC_eq_zero_iff_etaSlot_dvd (p := v.resPrime) (K := K) (s₁, σ₁) _).mp
        (Subtype.ext (F.ev_test_self s₁ σ₁ x))
    have hle := F.norm_ev_le_of_dvd s₂ (Jets.emb v ((frob v) ^ k * σ * g₁)⁻¹) hdvd
    rw [hev_test_s2] at hle
    have hgx : g₁ (x : K) = (ϖ : K) := by
      rw [coe_gal_smul]; exact g₁.apply_symm_apply _
    have hnorm1 : ‖σ₁ x‖ = v.step⁻¹ := by
      rw [Jets.emb_norm, inv_inv, hgx, hϖ]
    have hnorm2 : ‖Jets.emb v ((frob v) ^ k * σ * g₁)⁻¹ x‖ = v.step⁻¹ := by
      rw [Jets.emb_norm, inv_inv]
      have hstab : (frob v) ^ k * σ ∈ MulAction.stabilizer Gal(K/ℚ) v.asIdeal :=
        Subgroup.mul_mem _ hstab_frob_pow (Ideal.inertia_le_stabilizer v.asIdeal hσ)
      have hx_apply : ((frob v) ^ k * σ * g₁) (x : K) = ((frob v) ^ k * σ) (ϖ : K) := by
        change ((frob v) ^ k * σ) (g₁ (x : K)) = _
        rw [hgx]
      rw [hx_apply, abv_of_mem_stabilizer v hstab, hϖ]
    have hlt_pow : ‖σ₁ x ^ (v.resPrime.val ^ k)‖ < ‖Jets.emb v ((frob v) ^ k * σ * g₁)⁻¹ x‖ := by
      rw [norm_pow, hnorm1, hnorm2]
      have hgt1 : 1 < v.resPrime.val ^ k := one_lt_pow₀ v.resPrime.prop.one_lt hk_pos.ne'
      simpa using pow_lt_pow_right_of_lt_one₀ (inv_pos.mpr v.step_pos)
        (inv_lt_one_of_one_lt₀ v.one_lt_step) hgt1
    rw [Fontaine.norm_sub_of_lt hlt_pow, hnorm2] at hle
    exact hle
  let S := Finset.univ.filter P
  have hS_card : S.card = v.e := by
    rw [← card_inertia_eq_e v, Nat.card_eq_fintype_card]
    symm
    refine Finset.card_bij (fun (σ : v.asIdeal.inertia Gal(K/ℚ)) _ => (frob v) ^ k * σ.1 * g₁)
      ?_ ?_ ?_
    · intro σ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨σ.1, σ.2, rfl⟩⟩
    · intro σ₁ _ σ₂ _ h
      exact Subtype.ext (mul_left_cancel (mul_right_cancel h))
    · intro h hh
      obtain ⟨σ, hσ, rfl⟩ := (Finset.mem_filter.mp hh).2
      exact ⟨⟨σ, hσ⟩, Finset.mem_univ _, rfl⟩
  have hprod_le : ∏ h : Gal(K/ℚ), ‖F.ev s₂ (Jets.emb v h⁻¹) (etaSlot (p := v.resPrime) (K := K) (s₁, σ₁))‖ ≤
      ‖(v.resPrime.val : ℂ_[v.resPrime])‖ := by
    let eG : Gal(K/ℚ) ≃ Fontaine.Branch v.resPrime K :=
      Equiv.ofBijective (fun h => Jets.emb v h⁻¹)
        ⟨fun a b hab => inv_injective (Jets.emb_inj v hab),
         fun τ => by obtain ⟨h, rfl⟩ := Jets.emb_surj v τ; exact ⟨h⁻¹, by simp⟩⟩
    have hrew : ∏ h : Gal(K/ℚ), ‖F.ev s₂ (Jets.emb v h⁻¹) (etaSlot (p := v.resPrime) (K := K) (s₁, σ₁))‖ =
        ∏ τ : Fontaine.Branch v.resPrime K, ‖F.ev s₂ τ (etaSlot (p := v.resPrime) (K := K) (s₁, σ₁))‖ :=
      Fintype.prod_equiv eG _ _ fun _ => rfl
    rw [hrew]
    exact kernel_prod_bound_of_lt hlt (ev_etaSlot (s₁, σ₁))
  have hprod_S_eq_all :
      ∏ h ∈ S, ‖F.ev s₂ (Jets.emb v h⁻¹) (etaSlot (p := v.resPrime) (K := K) (s₁, σ₁))‖ =
      ∏ h : Gal(K/ℚ), ‖F.ev s₂ (Jets.emb v h⁻¹) (etaSlot (p := v.resPrime) (K := K) (s₁, σ₁))‖ := by
    refine Finset.prod_subset (Finset.subset_univ S) ?_
    intro h _ hnotS
    exact hnotP_norm h (fun hP => hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩))
  have hpow_step : ∏ _h ∈ S, v.step⁻¹ = ‖(v.resPrime.val : ℂ_[v.resPrime])‖ := by
    rw [Finset.prod_const, hS_card, inv_pow, v.step_pow_e, OAI.NumberTheory.Transcendence.Arith.Local.norm_p]
  have hprod_ge : ‖(v.resPrime.val : ℂ_[v.resPrime])‖ ≤
      ∏ h ∈ S, ‖F.ev s₂ (Jets.emb v h⁻¹) (etaSlot (p := v.resPrime) (K := K) (s₁, σ₁))‖ := by
    rw [← hpow_step]
    exact finset_prod_le_prod_nonneg S
      (fun _ _ => (inv_pos.mpr v.step_pos).le)
      (fun h hh => hP_ge h (Finset.mem_filter.mp hh).2)
  have hprod_eq : ∏ _h ∈ S, v.step⁻¹ =
      ∏ h ∈ S, ‖F.ev s₂ (Jets.emb v h⁻¹) (etaSlot (p := v.resPrime) (K := K) (s₁, σ₁))‖ := by
    rw [hpow_step]
    exact le_antisymm hprod_ge (hprod_S_eq_all.le.trans hprod_le)
  unfold slotContact
  rw [ite_eq_right hne_slot]
  have hev_ne : F.ev s₂ σ₂ (etaSlot (p := v.resPrime) (K := K) (s₁, σ₁)) ≠ 0 :=
    fun h0 => evOC_etaSlot_ne_zero hne_slot (Subtype.ext h0)
  rw [valDomainOC_evOC_eq s₂ σ₂ hev_ne]
  by_cases hP2 : P g₂
  · rw [ite_eq_left hP2]
    have hnorm2 := prod_eq_of_le_of_prod_eq S (fun _ _ => inv_pos.mpr v.step_pos)
      (fun h hh => hP_ge h (Finset.mem_filter.mp hh).2) hprod_eq g₂
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP2⟩)
    rw [← hnorm2, Real.log_inv, neg_neg]
    congr 1
    have hlog_step : (v.e : ℝ) * Real.log v.step = Real.log (v.resPrime.val : ℝ) := by
      rw [← Real.log_pow, v.step_pow_e]
    have he_ne : (v.e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr v.e_pos.ne'
    exact (eq_div_iff he_ne).mpr (by linarith)
  · rw [ite_eq_right hP2, hnotP_norm g₂ hP2, Real.log_one, neg_zero, mul_zero]

/-- Exact strictly-decreasing shift formula (`s₂ < s₁`) for `TwoBand.Jets.slotContact`. -/
theorem slotContact_gt_shift (v : FinPlace K) {s₁ s₂ : ℕ} (hgt : s₂ < s₁) (g₁ g₂ : Gal(K/ℚ)) :
    slotContact (p := v.resPrime) (K := K) (s₁, Jets.emb v g₁⁻¹) (s₂, Jets.emb v g₂⁻¹) =
      if ∃ σ ∈ v.asIdeal.inertia Gal(K/ℚ), g₁ = (frob v) ^ (s₁ - s₂) * σ * g₂ then
        ((v.resPrime.val : ℝ) ^ s₁)⁻¹ * (Real.log v.resPrime.val / (v.e : ℝ))
      else 0 := by
  rw [slotContact_symm]
  exact slotContact_lt_shift v hgt g₂ g₁

/-- **Theorem 1 (`slotContact_eq_inertia_frob`)**: Exact Galois / Inertia / Frobenius formula
for `TwoBand.Jets.slotContact` across all shifts `s₁, s₂ : ℕ` and `g₁, g₂ : Gal(K/ℚ)`. -/
theorem slotContact_eq_inertia_frob (v : FinPlace K) (s₁ s₂ : ℕ) (g₁ g₂ : Gal(K/ℚ))
    (ϖ : 𝓞 K) (hϖ : v.abv (ϖ : K) = v.step⁻¹) :
    slotContact (p := v.resPrime) (K := K) (s₁, Jets.emb v g₁⁻¹) (s₂, Jets.emb v g₂⁻¹) =
      if s₁ = s₂ then
        if g₂ = g₁ then 0
        else if g₂ * g₁⁻¹ ∈ v.asIdeal.inertia Gal(K/ℚ) then
          ((v.resPrime.val : ℝ) ^ s₁)⁻¹ * (-Real.log (v.abv ((ϖ : K) - (g₂ * g₁⁻¹) (ϖ : K))))
        else 0
      else if s₁ < s₂ then
        if ∃ σ ∈ v.asIdeal.inertia Gal(K/ℚ), g₂ = (frob v) ^ (s₂ - s₁) * σ * g₁ then
          ((v.resPrime.val : ℝ) ^ s₂)⁻¹ * (Real.log v.resPrime.val / (v.e : ℝ))
        else 0
      else
        if ∃ σ ∈ v.asIdeal.inertia Gal(K/ℚ), g₁ = (frob v) ^ (s₁ - s₂) * σ * g₂ then
          ((v.resPrime.val : ℝ) ^ s₁)⁻¹ * (Real.log v.resPrime.val / (v.e : ℝ))
        else 0 := by
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne, ite_eq_left hlt]
    exact slotContact_lt_shift v hlt g₁ g₂
  · rw [ite_eq_left rfl]
    exact slotContact_same_shift v s₁ g₁ g₂ ϖ hϖ
  · rw [ite_eq_right hgt.ne', ite_eq_right (not_lt.mpr hgt.le)]
    exact slotContact_gt_shift v hgt g₁ g₂

end SlotContactFormula

/-! ## Section 2 · Base Change from `SCoef p K` to `(fontaineModel p).A` (`lem_E2base_localColength`) -/

section BaseChangeLocalColength

local instance {p : Nat.Primes} : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun hu => by
    have h1 : ‖((p.val : OC p) : ℂ_[p])‖ = 1 :=
      OAI.NumberTheory.Transcendence.Arith.Local.isUnit_iff_norm.mp hu
    have h2 : ((p.val : OC p) : ℂ_[p]) = (p.val : ℂ_[p]) := map_natCast (OC p).subtype p.val
    rw [h2] at h1
    exact (OAI.NumberTheory.Transcendence.Arith.Local.norm_p_lt_one p.val ℂ_[p]).ne h1⟩

/-! ### 2.1. Bridges between `fontaineModel p` and `LocalLayers` primitives -/

private lemma fontaineModel_frobNat (p : Nat.Primes) (s : ℕ) (x : (fontaineModel p).A) :
    frobNat (fontaineModel p) s x = (fontaineModel p).frob s x := by
  induction s with
  | zero =>
    change x = WittVector.map (iterateFrobeniusEquiv (V0 p) p 0).toRingHom x
    apply WittVector.ext
    intro n
    change x.coeff n = (iterateFrobeniusEquiv (V0 p) p 0) (x.coeff n)
    exact (pow_one _).symm
  | succ s ih =>
    rw [frobNat_succ, ih]
    change WittVector.map (iterateFrobeniusEquiv (V0 p) p 1).toRingHom
        (WittVector.map (iterateFrobeniusEquiv (V0 p) p s).toRingHom x) =
      WittVector.map (iterateFrobeniusEquiv (V0 p) p (s + 1)).toRingHom x
    apply WittVector.ext
    intro n
    change ((x.coeff n) ^ (p.val ^ s)) ^ (p.val ^ 1) = (x.coeff n) ^ (p.val ^ (s + 1))
    rw [← pow_mul, pow_one, ← pow_succ]

private lemma fontaineModel_θZ_nat (p : Nat.Primes) (s : ℕ) (x : (fontaineModel p).A) :
    θZ (fontaineModel p) (s : ℤ) x = (fontaineModel p).atShift s x := by
  change (fontaineModel p).θ (frobNat (fontaineModel p) s x) =
    (fontaineModel p).θ ((fontaineModel p).frob s x)
  rw [fontaineModel_frobNat]

private lemma fontaineModel_ξZ_nat (p : Nat.Primes) (s : ℕ) :
    ξZ (fontaineModel p) (s : ℤ) = (fontaineModel p).ξ s := by
  apply ((fontaineModel p).frob s).injective
  rw [Fontaine.frob_ξ, ← fontaineModel_frobNat]
  exact frobZ_ξZ (fontaineModel p) (s : ℤ)

private lemma exists_unit_of_T_valGroup {p : Nat.Primes} (F : Fontaine p) {d : ℝ} (hd : d ∈ ValGroup p)
    {t : F.A} (htT : t ∈ F.T) (ht_ne : t ≠ 0) (ht_val : νR (F.θ t) = d) :
    ∃ u : F.Aˣ, ∀ (s : ℤ) {b : ℕ} (hb : 1 ≤ b),
      (shiftUnit F hd s hb : H F s b) = ofAH F s b (u : F.A) * ofAH F s b t := by
  let a := (valGroupPair F hd).1
  let b0 := (valGroupPair F hd).2
  have ha : a ∈ F.T := valGroupPair_fst_mem F hd
  have hb0 : b0 ∈ F.T := valGroupPair_snd_mem F hd
  have ha_ne : F.θ a ≠ 0 := mt (F.T_zero_of ha) (valGroupPair_fst_ne F hd)
  have hb0_ne : F.θ b0 ≠ 0 := mt (F.T_zero_of hb0) (valGroupPair_snd_ne F hd)
  have ht_θne : F.θ t ≠ 0 := mt (F.T_zero_of htT) ht_ne
  have hbt_ne : F.θ (b0 * t) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hb0_ne ht_θne
  have hval_eq : νR (F.θ a) = νR (F.θ (b0 * t)) := by
    rw [map_mul, νR_mul hb0_ne ht_θne, ht_val]
    have hv := valGroupPair_val F hd
    linarith
  have hnorm_eq : ‖F.θ a‖ = ‖F.θ (b0 * t)‖ :=
    le_antisymm ((νR_le_iff_norm_le hbt_ne ha_ne).mp hval_eq.ge)
      ((νR_le_iff_norm_le ha_ne hbt_ne).mp hval_eq.le)
  obtain ⟨uA, huA⟩ := F.T_dvd (F.T.mul_mem hb0 htT) ha hnorm_eq.le
  have huA_unit : IsUnit uA := by
    apply F.unit
    have h1 : ‖F.θ (b0 * t)‖ = ‖F.θ (b0 * t)‖ * ‖F.θ uA‖ := by
      rw [← norm_mul, ← map_mul, ← huA, hnorm_eq]
    have hpos : 0 < ‖F.θ (b0 * t)‖ := norm_pos_iff.mpr hbt_ne
    nlinarith
  obtain ⟨u, hu⟩ := huA_unit
  refine ⟨u, fun s {b} hb => ?_⟩
  apply (isUnit_ofAH_T F s hb hb0 (valGroupPair_snd_ne F hd)).mul_right_cancel
  rw [shiftUnit_mul_snd F hd s hb]
  calc ofAH F s b a
      = ofAH F s b (b0 * t * uA) := by rw [huA]
    _ = ofAH F s b (u : F.A) * ofAH F s b t * ofAH F s b b0 := by
        rw [← hu, map_mul, map_mul]; ring

private lemma fontaineModel_T_val {p : Nat.Primes} {t : (fontaineModel p).A}
    (htT : t ∈ (fontaineModel p).T) (ht_ne : t ≠ 0) :
    ∃ z : V0 p, t = WittVector.teichmuller p z ∧ z ≠ 0 ∧
      (valDomainV0 p).val z = νR ((fontaineModel p).θ t) := by
  obtain ⟨z, rfl⟩ := htT
  have hz_ne : z ≠ 0 := by
    rintro rfl
    have h0 : (fontaineModel p).θ (WittVector.teichmuller p (0 : V0 p)) = 0 := by
      have hθ0 : (fontaineModel p).θ (WittVector.teichmuller p (0 : V0 p)) =
          ((0 : V0 p).untilt : ℂ_[p]) := ainfTheta_teich p 0
      rw [hθ0]
      have hu0 : (0 : V0 p).untilt = 0 := by
        rw [← WittVector.fontaineTheta_teichmuller, WittVector.teichmuller_zero, map_zero]
      rw [hu0]; rfl
    exact ht_ne ((fontaineModel p).T_zero_of ⟨0, rfl⟩ h0)
  refine ⟨z, rfl, hz_ne, ?_⟩
  have hθz : (fontaineModel p).θ (WittVector.teichmuller p z) = (z.untilt : ℂ_[p]) :=
    ainfTheta_teich p z
  rw [hθz]
  simp [valDomainV0, hz_ne, νR]

private lemma exists_v0_and_unit_of_valGroup_nonneg (p : Nat.Primes) {d : ℝ}
    (hd : d ∈ ValGroup p) (h0 : 0 ≤ d) :
    ∃ (z : V0 p) (u : (fontaineModel p).Aˣ),
      z ≠ 0 ∧ (valDomainV0 p).val z = d ∧
      ∀ (s : ℤ) {b : ℕ} (hb : 1 ≤ b),
        (shiftUnit (fontaineModel p) hd s hb : H (fontaineModel p) s b) =
          ofAH (fontaineModel p) s b (u : (fontaineModel p).A) *
            ofAH (fontaineModel p) s b (WittVector.teichmuller p z) := by
  obtain ⟨t, htT, ht_ne, ht_val⟩ := exists_T_of_valGroup_nonneg (fontaineModel p) hd h0
  obtain ⟨u, hu⟩ := exists_unit_of_T_valGroup (fontaineModel p) hd htT ht_ne ht_val
  obtain ⟨z, htz, hz_ne, hz_val⟩ := fontaineModel_T_val htT ht_ne
  refine ⟨z, u, hz_ne, hz_val.trans ht_val, fun s {b} hb => ?_⟩
  rw [← htz]
  exact hu s hb

/-! ### 2.2. Compatibility of `algebraicLiftH` with `F.const K` in `SCoef p K` -/

section AlgebraicLiftCompat

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

private abbrev Sinvp (p : Nat.Primes) (K : Type) [Field K] [NumberField K] :=
  Localization.Away (p.val : SCoef p K)

private abbrev toSinvp (p : Nat.Primes) (K : Type) [Field K] [NumberField K] :
    SCoef p K →+* Sinvp p K :=
  algebraMap (SCoef p K) (Sinvp p K)

private abbrev HS (p : Nat.Primes) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (τ : AlignedSlot p K) (b : ℕ) :=
  Sinvp p K ⧸ Ideal.span {(toSinvp p K (etaSlot (p := p) (K := K) τ)) ^ b}

private def mkHS (τ : AlignedSlot p K) (b : ℕ) : Sinvp p K →+* HS p K τ b :=
  Ideal.Quotient.mk _

private def ofSHS (τ : AlignedSlot p K) (b : ℕ) : SCoef p K →+* HS p K τ b :=
  (mkHS τ b).comp (toSinvp p K)

private def redHS (τ : AlignedSlot p K) {b b' : ℕ} (h : b' ≤ b) :
    HS p K τ b →+* HS p K τ b' :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ h))

private def evSinvp (τ : AlignedSlot p K) : Sinvp p K →+* ℂ_[p] :=
  IsLocalization.Away.lift (p.val : SCoef p K) (g := (fontaineModel p).ev τ.1 τ.2)
    (isUnit_iff_ne_zero.mpr (by rw [map_natCast]; exact norm_pos_iff.mp (Fontaine.normP_pos p)))

omit [IsGalois ℚ K] in
private lemma evSinvp_toSinvp (τ : AlignedSlot p K) (x : SCoef p K) :
    evSinvp τ (toSinvp p K x) = (fontaineModel p).ev τ.1 τ.2 x :=
  IsLocalization.Away.lift_eq (p.val : SCoef p K) _ x

private lemma evSinvp_eq_zero_iff (τ : AlignedSlot p K) (x : Sinvp p K) :
    evSinvp τ x = 0 ↔ toSinvp p K (etaSlot (p := p) (K := K) τ) ∣ x := by
  constructor
  · intro hx
    obtain ⟨⟨y, s_sub⟩, hxy⟩ := IsLocalization.surj (Submonoid.powers (p.val : SCoef p K)) x
    have hy0 : (fontaineModel p).ev τ.1 τ.2 y = 0 := by
      have h1 := congrArg (evSinvp τ) hxy
      rw [map_mul, hx, zero_mul, evSinvp_toSinvp] at h1
      exact h1.symm
    obtain ⟨c, rfl⟩ := (evOC_eq_zero_iff_etaSlot_dvd (p := p) (K := K) τ y).mp (Subtype.ext hy0)
    refine ⟨IsLocalization.mk' (Sinvp p K) c s_sub, ?_⟩
    have hpn : IsUnit (toSinvp p K (s_sub : SCoef p K)) :=
      IsLocalization.map_units (Sinvp p K) s_sub
    apply hpn.mul_right_cancel
    calc x * toSinvp p K (s_sub : SCoef p K)
        = toSinvp p K (etaSlot (p := p) (K := K) τ * c) := hxy
      _ = toSinvp p K (etaSlot (p := p) (K := K) τ) * toSinvp p K c := map_mul _ _ _
      _ = toSinvp p K (etaSlot (p := p) (K := K) τ) *
            (IsLocalization.mk' (Sinvp p K) c s_sub * toSinvp p K (s_sub : SCoef p K)) := by
            rw [IsLocalization.mk'_spec]
      _ = toSinvp p K (etaSlot (p := p) (K := K) τ) *
            IsLocalization.mk' (Sinvp p K) c s_sub * toSinvp p K (s_sub : SCoef p K) := by ring
  · rintro ⟨w, rfl⟩
    rw [map_mul, evSinvp_toSinvp, ev_etaSlot, zero_mul]

private def evHS (τ : AlignedSlot p K) {b : ℕ} (hb : 1 ≤ b) : HS p K τ b →+* ℂ_[p] :=
  Ideal.Quotient.lift _ (evSinvp τ) fun x hx => by
    rw [Ideal.mem_span_singleton] at hx
    exact (evSinvp_eq_zero_iff τ x).mpr ((dvd_pow_self _ (by omega)).trans hx)

private lemma evHS_mkHS (τ : AlignedSlot p K) {b : ℕ} (hb : 1 ≤ b) (x : Sinvp p K) :
    evHS τ hb (mkHS τ b x) = evSinvp τ x := rfl

private def inclSinvp (p : Nat.Primes) (K : Type) [Field K] [NumberField K] :
    Ainvp (fontaineModel p) →+* Sinvp p K :=
  IsLocalization.Away.lift (p.val : (fontaineModel p).A)
    (g := (toSinvp p K).comp ((fontaineModel p).incl K))
    (by
      rw [RingHom.comp_apply, map_natCast, map_natCast]
      simpa [map_natCast] using
        IsLocalization.Away.algebraMap_isUnit (S := Sinvp p K) (p.val : SCoef p K))

omit [IsGalois ℚ K] in
private lemma inclSinvp_toAinvp (x : (fontaineModel p).A) :
    inclSinvp p K (toAinvp (fontaineModel p) x) = toSinvp p K ((fontaineModel p).incl K x) :=
  IsLocalization.Away.lift_eq (p.val : (fontaineModel p).A) _ x

private def inclH (s : ℕ) (σ : Fontaine.Branch p K) (b : ℕ) :
    H (fontaineModel p) (s : ℤ) b →+* HS p K (s, σ) b :=
  Ideal.Quotient.lift _ ((mkHS (s, σ) b).comp (inclSinvp p K)) fun x hx => by
    rw [Ideal.mem_span_singleton] at hx
    rcases hx with ⟨w, rfl⟩
    rw [RingHom.comp_apply, map_mul, map_pow, inclSinvp_toAinvp, fontaineModel_ξZ_nat]
    have hdvd : etaSlot (p := p) (K := K) (s, σ) ∣ (fontaineModel p).incl K ((fontaineModel p).ξ s) :=
      etaSlot_dvd_xi (p := p) (K := K) (s, σ)
    rcases hdvd with ⟨u, hu⟩
    have h1 : (toSinvp p K ((fontaineModel p).incl K ((fontaineModel p).ξ s))) ^ b =
        (toSinvp p K (etaSlot (p := p) (K := K) (s, σ))) ^ b * (toSinvp p K u) ^ b := by
      rw [hu, map_mul, mul_pow]
    have h0 : mkHS (s, σ) b ((toSinvp p K (etaSlot (p := p) (K := K) (s, σ))) ^ b) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have h2 : mkHS (s, σ) b
        ((toSinvp p K (etaSlot (p := p) (K := K) (s, σ))) ^ b * (toSinvp p K u) ^ b) = 0 := by
      rw [map_mul, h0, zero_mul]
    rw [h1, map_mul, h2, zero_mul]

private lemma evHS_inclH (s : ℕ) (σ : Fontaine.Branch p K) {b : ℕ} (hb : 1 ≤ b)
    (z : H (fontaineModel p) (s : ℤ) b) :
    evHS (s, σ) hb (inclH s σ b z) = evH (fontaineModel p) (s : ℤ) hb z := by
  obtain ⟨x, rfl⟩ := mkH_surjective (fontaineModel p) (s : ℤ) b z
  obtain ⟨⟨a, s_sub⟩, hxa⟩ := IsLocalization.surj (Submonoid.powers (p.val : (fontaineModel p).A)) x
  obtain ⟨n, hn⟩ := s_sub.2
  change (p.val : (fontaineModel p).A) ^ n = (s_sub : (fontaineModel p).A) at hn
  have h1 : x * toAinvp (fontaineModel p) ((p.val : (fontaineModel p).A) ^ n) =
      toAinvp (fontaineModel p) a := by rwa [hn]
  have h2 := congrArg (evSinvp (s, σ) ∘ inclSinvp p K) h1
  simp only [Function.comp_apply, map_mul, inclSinvp_toAinvp, evSinvp_toSinvp, Fontaine.ev_incl,
    map_pow, map_natCast] at h2
  have h3 := congrArg (θZInvp (fontaineModel p) (s : ℤ)) h1
  simp only [map_mul, θZInvp_toAinvp, fontaineModel_θZ_nat, map_pow, map_natCast] at h3
  exact mul_right_cancel₀ (pow_ne_zero n (norm_pos_iff.mp (Fontaine.normP_pos p)))
    (h2.trans h3.symm)

private lemma isUnit_HS_iff (τ : AlignedSlot p K) {b : ℕ} (hb : 1 ≤ b) (z : HS p K τ b) :
    IsUnit z ↔ evHS τ hb z ≠ 0 := by
  constructor
  · intro hz; exact (hz.map (evHS τ hb)).ne_zero
  · intro hne
    obtain ⟨wH, hwH⟩ := evH_surjective (fontaineModel p) (τ.1 : ℤ) hb (evHS τ hb z)⁻¹
    let w : HS p K τ b := inclH τ.1 τ.2 b wH
    have hw : evHS τ hb w = (evHS τ hb z)⁻¹ := by
      rw [evHS_inclH, hwH]
    have h1 : evHS τ hb (1 - z * w) = 0 := by
      rw [map_sub, map_one, map_mul, hw, mul_inv_cancel₀ hne, sub_self]
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (1 - z * w)
    have hx' : mkHS τ b x = 1 - z * w := hx
    have hx0 : evSinvp τ x = 0 := by
      rw [← evHS_mkHS τ hb, hx']; exact h1
    obtain ⟨c, hc⟩ := (evSinvp_eq_zero_iff τ x).mp hx0
    have hnil : (1 - z * w) ^ b = 0 := by
      rw [← hx', ← map_pow, hc, mul_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
    have hsum : (1 - (1 - z * w)) * (∑ k ∈ Finset.range b, (1 - z * w) ^ k) =
        1 - (1 - z * w) ^ b := by
      rw [mul_comm, geom_sum_mul_neg]
    rw [sub_sub_cancel, hnil, sub_zero] at hsum
    exact isUnit_iff_exists_inv.mpr ⟨w * ∑ k ∈ Finset.range b, (1 - z * w) ^ k, by
      rw [← mul_assoc]; exact hsum⟩

private lemma HS_ringHom_unique (τ : AlignedSlot p K) {b : ℕ} (hb : 1 ≤ b)
    (f₁ f₂ : K →+* HS p K τ b)
    (hev : ∀ x : K, evHS τ hb (f₁ x) = evHS τ hb (f₂ x)) :
    f₁ = f₂ := by
  have hrat : f₁.comp (algebraMap ℚ K) = f₂.comp (algebraMap ℚ K) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ)
    ext z; simp
  have hind : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkb : k ≤ b),
      (redHS τ hkb).comp f₁ = (redHS τ hkb).comp f₂ := by
    intro k
    induction k with
    | zero => intro hk1; omega
    | succ m ih =>
      intro _ hmb
      cases m with
      | zero =>
        ext x
        dsimp only [RingHom.comp_apply]
        have hev_eq : evHS τ le_rfl (redHS τ hmb (f₁ x)) = evHS τ le_rfl (redHS τ hmb (f₂ x)) := by
          obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective (f₁ x)
          obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective (f₂ x)
          have h := hev x
          rw [← ha₁, ← ha₂] at h ⊢
          exact h
        obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective (redHS τ hmb (f₁ x))
        obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective (redHS τ hmb (f₂ x))
        rw [← ha₁, ← ha₂] at hev_eq ⊢
        rw [← sub_eq_zero, ← map_sub]
        have h0 : evSinvp τ (a₁ - a₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hev_eq
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr (by rw [pow_one]; exact (evSinvp_eq_zero_iff τ _).mp h0))
      | succ n =>
        have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
        have hnb : n + 1 ≤ b := le_trans (Nat.le_succ _) hmb
        have hprev := ih hn1 hnb
        ext x
        set g₁ : K →+* HS p K τ (n + 2) := (redHS τ hmb).comp f₁
        set g₂ : K →+* HS p K τ (n + 2) := (redHS τ hmb).comp f₂
        set d : HS p K τ (n + 2) := g₁ x
        set a : HS p K τ (n + 2) := g₂ x
        set δ : HS p K τ (n + 2) := a - d
        have hred_δ : redHS τ (Nat.le_succ (n + 1)) δ = 0 := by
          change redHS τ (Nat.le_succ (n + 1)) (redHS τ hmb (f₂ x) - redHS τ hmb (f₁ x)) = 0
          rw [map_sub, sub_eq_zero]
          have hcomp : ∀ (z : HS p K τ b), redHS τ (Nat.le_succ (n + 1)) (redHS τ hmb z) = redHS τ hnb z := by
            intro z; obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective z; rfl
          rw [hcomp, hcomp]
          exact (RingHom.congr_fun hprev x).symm
        have hδ_sq : δ ^ 2 = 0 := by
          obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective δ
          rw [← hu] at hred_δ ⊢
          have hdvd : (toSinvp p K (etaSlot (p := p) (K := K) τ)) ^ (n + 1) ∣ u :=
            (Ideal.Quotient.eq_zero_iff_dvd _ _).mp hred_δ
          rw [sq, ← map_mul]
          refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ?_)
          have hmul : (toSinvp p K (etaSlot (p := p) (K := K) τ)) ^ (n + 1) *
              (toSinvp p K (etaSlot (p := p) (K := K) τ)) ^ (n + 1) ∣ u * u := mul_dvd_mul hdvd hdvd
          rw [← pow_add] at hmul
          exact (pow_dvd_pow _ (by omega : n + 2 ≤ (n + 1) + (n + 1))).trans hmul
        let P : ℚ[X] := minpoly ℚ x
        let ιQ : ℚ →+* HS p K τ (n + 2) := g₁.comp (algebraMap ℚ K)
        have hιQ2 : g₂.comp (algebraMap ℚ K) = ιQ := by
          change ((redHS τ hmb).comp f₂).comp (algebraMap ℚ K) = _
          rw [RingHom.comp_assoc, ← hrat]
          rfl
        have hPd : (P.map ιQ).eval d = 0 := by
          rw [Polynomial.eval_map]
          have h1 : Polynomial.eval₂ ιQ (g₁ x) P = g₁ (Polynomial.eval₂ (algebraMap ℚ K) x P) :=
            (Polynomial.hom_eval₂ P (algebraMap ℚ K) g₁ x).symm
          rw [h1, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
        have hPa : (P.map ιQ).eval a = 0 := by
          rw [Polynomial.eval_map, ← hιQ2]
          have h1 : Polynomial.eval₂ (g₂.comp (algebraMap ℚ K)) (g₂ x) P =
              g₂ (Polynomial.eval₂ (algebraMap ℚ K) x P) :=
            (Polynomial.hom_eval₂ P (algebraMap ℚ K) g₂ x).symm
          rw [h1, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
        have hev_deriv : evHS τ (by omega : 1 ≤ n + 2) ((P.map ιQ).derivative.eval d) ≠ 0 := by
          rw [Polynomial.derivative_map, Polynomial.eval_map]
          have h1 : Polynomial.eval₂ ιQ (g₁ x) P.derivative =
              g₁ (Polynomial.eval₂ (algebraMap ℚ K) x P.derivative) :=
            (Polynomial.hom_eval₂ P.derivative (algebraMap ℚ K) g₁ x).symm
          rw [h1, ← Polynomial.aeval_def]
          have hsep : P.Separable := Algebra.IsSeparable.isSeparable ℚ x
          obtain ⟨u, v, huv⟩ := hsep
          have hderivK : Polynomial.aeval x P.derivative ≠ 0 := by
            intro h0
            have h2 := congrArg (Polynomial.aeval x) huv
            rw [map_add, map_mul, map_mul, map_one, minpoly.aeval, h0, mul_zero, mul_zero,
              add_zero] at h2
            exact zero_ne_one h2
          let σ' : K →+* ℂ_[p] := (evHS τ (by omega : 1 ≤ n + 2)).comp g₁
          change σ' (Polynomial.aeval x P.derivative) ≠ 0
          exact map_ne_zero_of_mem_nonZeroDivisors σ' σ'.injective
            (mem_nonZeroDivisors_of_ne_zero hderivK)
        have hunit_deriv : IsUnit ((P.map ιQ).derivative.eval d) :=
          (isUnit_HS_iff τ (by omega : 1 ≤ n + 2) _).mpr hev_deriv
        have htaylor := eval_add_of_sq_zero (P.map ιQ) d δ hδ_sq
        rw [show d + δ = a by simp only [δ]; abel, hPa, hPd, zero_add] at htaylor
        have hδ0 : δ = 0 := hunit_deriv.mul_right_eq_zero.mp htaylor.symm
        exact (sub_eq_zero.mp hδ0).symm
  have h := hind b hb le_rfl
  ext x
  have hx := RingHom.congr_fun h x
  dsimp only [RingHom.comp_apply] at hx
  obtain ⟨u₁, hu₁⟩ := Ideal.Quotient.mk_surjective (f₁ x)
  obtain ⟨u₂, hu₂⟩ := Ideal.Quotient.mk_surjective (f₂ x)
  rw [← hu₁, ← hu₂] at hx ⊢
  exact hx

/-- Compatibility between `algebraicLiftH` on `H (fontaineModel p) s b` and `F.const K` on
`SCoef p K`: for any finite tuple of integral algebraic elements `rowK : Fin d → 𝓞 K`, after
clearing a single common power `p^M`, the lifted base elements in `F.A` agree with
`p^M * F.const K (g⁻¹ • rowK k)` modulo `etaSlot (s, σ₀ ∘ g) ^ b` for every `g : Gal(K/ℚ)`. -/
private lemma algebraicLiftH_compat_SCoef {d : ℕ} (s : ℕ) {b : ℕ} (hb : 1 ≤ b)
    (σ₀ : Fontaine.Branch p K) (rowK : Fin d → 𝓞 K) :
    ∃ (M : ℕ) (a : Fin d → (fontaineModel p).A),
      (∀ k : Fin d,
        ofAH (fontaineModel p) (s : ℤ) b (a k) =
          ofAH (fontaineModel p) (s : ℤ) b ((p.val : (fontaineModel p).A) ^ M) *
            algebraicLiftH (fontaineModel p) (s : ℤ) hb σ₀ (rowK k : K)) ∧
      (∀ (g : Gal(K/ℚ)) (k : Fin d),
        etaSlot (p := p) (K := K) (s, σ₀.comp g.toRingHom) ^ b ∣
          (fontaineModel p).incl K (a k) -
            (p.val : SCoef p K) ^ M * (fontaineModel p).const K (g⁻¹ • rowK k)) := by
  let F := fontaineModel p
  -- Step 1: lift `algebraicLiftH F s hb σ₀ (rowK k : K)` to `Ainvp F` and clear `p^{M₁}`.
  choose v hv using fun k : Fin d =>
    mkH_surjective F (s : ℤ) b (algebraicLiftH F (s : ℤ) hb σ₀ (rowK k : K))
  obtain ⟨M₁, a₁, ha₁⟩ := exists_clear_p_vec F v
  have ha₁_H : ∀ k : Fin d,
      ofAH F (s : ℤ) b (a₁ k) =
        ofAH F (s : ℤ) b ((p.val : F.A) ^ M₁) * algebraicLiftH F (s : ℤ) hb σ₀ (rowK k : K) := by
    intro k
    have h1 := congrArg (mkH F (s : ℤ) b) (ha₁ k)
    rw [map_mul, hv k] at h1
    exact h1.symm
  -- Step 2: for each `g : Gal(K/ℚ)`, show `inclH ∘ algebraicLiftH = constHS ∘ g⁻¹` in `HS`.
  have hcompat_HS : ∀ (g : Gal(K/ℚ)) (k : Fin d),
      ofSHS (p := p) (K := K) (s, σ₀.comp g.toRingHom) b
        (F.incl K (a₁ k) - (p.val : SCoef p K) ^ M₁ * F.const K (g⁻¹ • rowK k)) = 0 := by
    intro g k
    let σ : Fontaine.Branch p K := σ₀.comp g.toRingHom
    let τ : AlignedSlot p K := (s, σ)
    let constO : 𝓞 K →+* HS p K τ b := (ofSHS τ b).comp (F.const K)
    let constHS : K →+* HS p K τ b :=
      IsLocalization.lift (M := nonZeroDivisors (𝓞 K)) (g := constO) fun y => by
        rw [isUnit_HS_iff τ hb]
        have hy0 : (y : 𝓞 K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.property
        change evSinvp τ (toSinvp p K (F.const K (y : 𝓞 K))) ≠ 0
        rw [evSinvp_toSinvp, Fontaine.ev_const]
        exact map_ne_zero_of_mem_nonZeroDivisors σ σ.injective
          (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hy0))
    have hconstHS_ev : ∀ x : K, evHS τ hb (constHS x) = σ x := by
      have hcomp : (evHS τ hb).comp constHS = σ := by
        apply IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 K))
        ext y
        simp only [RingHom.comp_apply, constHS, IsLocalization.lift_eq, constO, ofSHS,
          evHS_mkHS, evSinvp_toSinvp]
        exact (fontaineModel p).ev_const τ.1 τ.2 y
      intro x
      exact RingHom.congr_fun hcomp x
    let f₁ : K →+* HS p K τ b := (inclH s σ b).comp (algebraicLiftH F (s : ℤ) hb σ₀)
    let f₂ : K →+* HS p K τ b := constHS.comp g⁻¹.toRingHom
    have hf_eq : f₁ = f₂ := by
      apply HS_ringHom_unique τ hb f₁ f₂
      intro x
      change evHS τ hb (inclH s σ b (algebraicLiftH F (s : ℤ) hb σ₀ x)) =
        evHS τ hb (constHS (g⁻¹ x))
      rw [evHS_inclH, algebraicLiftH_ev, hconstHS_ev]
      change σ₀ x = σ₀ (g (g.symm x))
      rw [g.apply_symm_apply]
    have hxk : inclH s σ b (algebraicLiftH F (s : ℤ) hb σ₀ (rowK k : K)) =
        ofSHS τ b (F.const K (g⁻¹ • rowK k)) := by
      have h1 := RingHom.congr_fun hf_eq (rowK k : K)
      change inclH s σ b (algebraicLiftH F (s : ℤ) hb σ₀ (rowK k : K)) =
        constHS (g⁻¹ (rowK k : K)) at h1
      rw [h1]
      have h2 : g⁻¹ (rowK k : K) = algebraMap (𝓞 K) K (g⁻¹ • rowK k) := rfl
      rw [h2]
      exact IsLocalization.lift_eq (M := nonZeroDivisors (𝓞 K)) _ (g⁻¹ • rowK k)
    have ha_HS : ofSHS τ b (F.incl K (a₁ k)) = inclH s σ b (ofAH F (s : ℤ) b (a₁ k)) := by
      change mkHS τ b (toSinvp p K (F.incl K (a₁ k))) =
        mkHS τ b (inclSinvp p K (toAinvp F (a₁ k)))
      rw [inclSinvp_toAinvp]
    have hp_HS : ofSHS τ b ((p.val : SCoef p K) ^ M₁) =
        inclH s σ b (ofAH F (s : ℤ) b ((p.val : F.A) ^ M₁)) := by
      simp only [map_pow, map_natCast]
    rw [map_sub, map_mul, ha_HS, ha₁_H k, map_mul, hxk, hp_HS, sub_self]
  -- Step 3: clear denominators in `Sinvp` for each `(g, k)` and take a uniform `N`.
  have hdvd_clear : ∀ gk : Gal(K/ℚ) × Fin d, ∃ N : ℕ,
      etaSlot (p := p) (K := K) (s, σ₀.comp gk.1.toRingHom) ^ b ∣
        (p.val : SCoef p K) ^ N *
          (F.incl K (a₁ gk.2) - (p.val : SCoef p K) ^ M₁ * F.const K (gk.1⁻¹ • rowK gk.2)) := by
    rintro ⟨g, k⟩
    set diff : SCoef p K :=
      F.incl K (a₁ k) - (p.val : SCoef p K) ^ M₁ * F.const K (g⁻¹ • rowK k)
    set η : SCoef p K := etaSlot (p := p) (K := K) (s, σ₀.comp g.toRingHom)
    have h0 := hcompat_HS g k
    change Ideal.Quotient.mk (Ideal.span {(toSinvp p K η) ^ b}) (toSinvp p K diff) = 0 at h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    obtain ⟨q, hq⟩ := h0
    obtain ⟨⟨w, s_sub⟩, hqw⟩ := IsLocalization.surj (Submonoid.powers (p.val : SCoef p K)) q
    obtain ⟨n₁, hn₁⟩ := s_sub.2
    change (p.val : SCoef p K) ^ n₁ = (s_sub : SCoef p K) at hn₁
    have hqw' : q * toSinvp p K ((p.val : SCoef p K) ^ n₁) = toSinvp p K w := by
      rw [hn₁]; exact hqw
    have hSinvp_eq : toSinvp p K ((p.val : SCoef p K) ^ n₁ * diff) =
        toSinvp p K (η ^ b * w) := by
      rw [map_mul, hq, map_mul, (toSinvp p K).map_pow η b, ← hqw']
      ring
    obtain ⟨s₂, hs₂⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (p.val : SCoef p K))
      (Sinvp p K)).mp hSinvp_eq
    obtain ⟨n₂, hn₂⟩ := s₂.2
    change (p.val : SCoef p K) ^ n₂ = (s₂ : SCoef p K) at hn₂
    refine ⟨n₂ + n₁, (p.val : SCoef p K) ^ n₂ * w, ?_⟩
    rw [pow_add, mul_assoc, hn₂]
    calc (s₂ : SCoef p K) * ((p.val : SCoef p K) ^ n₁ * diff)
        = (s₂ : SCoef p K) * (η ^ b * w) := hs₂
      _ = η ^ b * ((s₂ : SCoef p K) * w) := by ring
  choose Nf hNf using hdvd_clear
  let N : ℕ := Finset.univ.sup Nf
  refine ⟨N + M₁, fun k => (p.val : F.A) ^ N * a₁ k, fun k => ?_, fun g k => ?_⟩
  · rw [map_mul, ha₁_H k, ← mul_assoc, ← map_mul, ← pow_add]
  · have hle : Nf (g, k) ≤ N := Finset.le_sup (Finset.mem_univ (g, k))
    have hmul : F.incl K ((p.val : F.A) ^ N * a₁ k) -
        (p.val : SCoef p K) ^ (N + M₁) * F.const K (g⁻¹ • rowK k) =
        (p.val : SCoef p K) ^ (N - Nf (g, k)) *
          ((p.val : SCoef p K) ^ Nf (g, k) *
            (F.incl K (a₁ k) - (p.val : SCoef p K) ^ M₁ * F.const K (g⁻¹ • rowK k))) := by
      rw [map_mul, map_pow, map_natCast, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle,
        mul_sub, ← mul_assoc, ← pow_add]
    rw [hmul]
    exact dvd_mul_of_dvd_right (hNf (g, k)) _

end AlgebraicLiftCompat

/-! ### 2.3. Adding one layer by explicit `OC p`-image -/

section AddLayerByImage

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

local instance (I : Ideal (SCoef p K)) : AddCommGroup (SCoef p K ⧸ I) :=
  Submodule.Quotient.addCommGroup I

local instance (I : Ideal (SCoef p K)) : Module (SCoef p K) (SCoef p K ⧸ I) :=
  Submodule.Quotient.module I

local instance {α : Type*} {r : ℕ} (req : LocalReq p K α r) :
    AddCommGroup (LocalTarget req) := Pi.addCommGroup

local instance {α : Type*} {r : ℕ} (req : LocalReq p K α r) :
    Module (SCoef p K) (LocalTarget req) := Pi.module _ _ _

set_option maxHeartbeats 600000 in
/-- Incrementing `ord a₀` by `1` adds `p^{-s₀} val_{OC}(g)` to the intrinsic Witt length of the
cokernel whenever the layer-`ord a₀` evaluation image on `ker (localVolMap (req.withOrder ord) z)`
equals `Ideal.span {g}` (`g ≠ 0`). -/
private lemma hasWittLen_add_layer_of_image {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq p K α r) (z : Fin r → V0 p)
    (ord : α → ℕ) (a₀ : α)
    {g : OC p} (hg_ne : g ≠ 0)
    (hIm : ∀ y : OC p,
      (∃ v ∈ LinearMap.ker (localVolMap (req.withOrder ord) z),
        ∃ q : SCoef p K,
          shiftedRowMap (req.row a₀) z v = etaSlot (p := p) (K := K) (req.slot a₀) ^ ord a₀ * q ∧
          evOC (p := p) (K := K) (req.slot a₀).1 (req.slot a₀).2 q = y) ↔ g ∣ y)
    {W : ℝ}
    (hW : HasWittLen (p := p) (K := K)
      (M := LocalTarget (req.withOrder ord) ⧸ LinearMap.range (localVolMap (req.withOrder ord) z)) W) :
    let ord' := Function.update ord a₀ (ord a₀ + 1)
    HasWittLen (p := p) (K := K)
      (M := LocalTarget (req.withOrder ord') ⧸ LinearMap.range (localVolMap (req.withOrder ord') z))
      (W + ((p.val : ℝ) ^ (req.slot a₀).1)⁻¹ * (valDomainOC p).val g) := by
  intro ord'
  let τ₀ := req.slot a₀
  let ξ₀ := etaSlot (p := p) (K := K) τ₀
  let k₀ := ord a₀
  let N_old := LocalTarget (req.withOrder ord)
  let N_new := LocalTarget (req.withOrder ord')
  let f_old := localVolMap (req.withOrder ord) z
  let f_new := localVolMap (req.withOrder ord') z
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
  have hproj_comp : projN.comp f_new = f_old := by ext c a; rfl
  have hproj_surj : Function.Surjective projN := fun y => by
    choose x hx using fun a => Ideal.Quotient.mk_surjective (y a)
    refine ⟨fun a => Ideal.Quotient.mk _ (x a), funext fun a => hx a⟩
  let π : (N_new ⧸ LinearMap.range f_new) →ₗ[SCoef p K] (N_old ⧸ LinearMap.range f_old) :=
    Submodule.mapQ (LinearMap.range f_new) (LinearMap.range f_old) projN (by
      rintro _ ⟨c, rfl⟩
      rw [Submodule.mem_comap]
      exact ⟨c, congrArg (fun h => h c) hproj_comp.symm⟩)
  have hπ_surj : Function.Surjective π := fun y => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨x', rfl⟩ := hproj_surj x
    exact ⟨Submodule.Quotient.mk x', rfl⟩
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
        obtain ⟨v, hv_old, q, hvq, hqy⟩ := (hIm y).mpr hy
        change Submodule.Quotient.mk (layerLift y) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨v, ?_⟩
        rw [hlayerLift_indep y q hqy]
        ext a
        split_ifs with ha
        · subst ha
          change Ideal.Quotient.mk _ (shiftedRowMap (req.row a) z v) = Ideal.Quotient.mk _ (ξ₀ ^ k₀ * q)
          rw [hvq]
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
          change Ideal.Quotient.mk _ (ξ₀ ^ k₀ * (r * s)) = Ideal.Quotient.mk _ (r * (ξ₀ ^ k₀ * s))
          congr 1; ring
        · simp }
  have hι_inj : Function.Injective ι := by
    intro x₁ x₂ h
    suffices h0 : ∀ x, ι x = 0 → x = 0 from sub_eq_zero.mp (h0 (x₁ - x₂) (by rw [map_sub, h, sub_self]))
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
      change projCoord a (if h : a = a₀ then h ▸ Ideal.Quotient.mk _ (ξ₀ ^ k₀ * s) else 0) = 0
      split_ifs with ha
      · subst ha
        change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k₀}) (ξ₀ ^ k₀ * s) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact dvd_mul_right _ _
      · exact map_zero _
    have ha₀_eq := congrFun hv a₀
    simp only [↓reduceDIte] at ha₀_eq
    change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ ord' a₀}) (shiftedRowMap (req.row a₀) z v) =
      Ideal.Quotient.mk (Ideal.span {ξ₀ ^ ord' a₀}) (ξ₀ ^ k₀ * s) at ha₀_eq
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at ha₀_eq
    simp only [ord', Function.update_self, pow_succ] at ha₀_eq
    obtain ⟨u, hu⟩ := ha₀_eq
    have hv_mul : shiftedRowMap (req.row a₀) z v = ξ₀ ^ k₀ * (s + ξ₀ * u) := by
      linear_combination hu
    have hev_eq : evOC (p := p) (K := K) τ₀.1 τ₀.2 (s + ξ₀ * u) = y := by
      rw [map_add, map_mul, evOC_etaSlot, zero_mul, add_zero, hs]
    have hgdvd : g ∣ y := (hIm y).mp ⟨v, hv_old, s + ξ₀ * u, hv_mul, hev_eq⟩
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
      let x' : N_new := x - f_new v
      have hx'_proj : projN x' = 0 := by
        rw [map_sub, show projN (f_new v) = f_old v from rfl, hv, sub_self]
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
  exact hW'

end AddLayerByImage

/-! ### 2.4. Galois-equivariant systems and `lem_E2base_localColength` -/

section GaloisBaseChange

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

local instance (I : Ideal (SCoef p K)) : AddCommGroup (SCoef p K ⧸ I) :=
  Submodule.Quotient.addCommGroup I

local instance (I : Ideal (SCoef p K)) : Module (SCoef p K) (SCoef p K ⧸ I) :=
  Submodule.Quotient.module I

local instance {α : Type*} {r : ℕ} (req : LocalReq p K α r) :
    AddCommGroup (LocalTarget req) := Pi.addCommGroup

local instance {α : Type*} {r : ℕ} (req : LocalReq p K α r) :
    Module (SCoef p K) (LocalTarget req) := Pi.module _ _ _

/-- Galois-equivariant local jet request list over `SCoef p K` built from base slots `s`,
orders `q`, integral algebraic rows `rowK`, and reference branch `σ₀`. -/
def galoisEquivReq {ι : Type} {d : ℕ} (σ₀ : Fontaine.Branch p K)
    (s q : ι → ℕ) (rowK : ι → Fin d → 𝓞 K) :
    LocalReq p K (ι × Gal(K/ℚ)) d where
  slot ig := (s ig.1, σ₀.comp ig.2.toRingHom)
  row ig j := (fontaineModel p).const K (ig.2⁻¹ • rowK ig.1 j)
  order ig := q ig.1

/-- Corresponding base `PivotSystem (fontaineModel p) d` over `(fontaineModel p).A`. -/
abbrev galoisEquivBaseSys {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (σ₀ : Fontaine.Branch p K) (s q : ι → ℕ) (rowK : ι → Fin d → 𝓞 K)
    (hIndK : ∀ s₀ : ℕ, LinearIndependent ℂ_[p]
      (fun (i : {i : ι // s i = s₀}) (j : Fin d) => σ₀ (rowK i.1 j : K))) :
    PivotSystem (fontaineModel p) d where
  ι := ι
  rows i :=
    { slot := (s i : ℤ)
      order := q i
      thick := max 1 (q i)
      thick_pos := le_max_left 1 (q i)
      order_le := le_max_right 1 (q i)
      row := fun j => algebraicLiftH (fontaineModel p) (s i : ℤ) (le_max_left 1 (q i)) σ₀ (rowK i j : K) }
  slot_indep s₀ := by
    cases s₀ with
    | ofNat n =>
      let e : {i : ι // (s i : ℤ) = (n : ℤ)} ≃ {i : ι // s i = n} :=
        Equiv.subtypeEquivRight fun i => Int.ofNat_inj
      convert (hIndK n).comp e e.injective using 1
      ext i j
      exact algebraicLiftH_ev (fontaineModel p) (s i.1 : ℤ) (le_max_left 1 (q i.1)) σ₀ (rowK i.1 j : K)
    | negSucc n =>
      have hempty : IsEmpty {i : ι // (s i : ℤ) = Int.negSucc n} := ⟨fun ⟨i, hi⟩ => by omega⟩
      exact linearIndependent_empty_type

omit [IsGalois ℚ K] in
/-- Independence of `galoisEquivReq` follows automatically from `hIndK`. -/
lemma galoisEquivReq_indep {ι : Type} [Fintype ι] {d : ℕ}
    (σ₀ : Fontaine.Branch p K) (s q : ι → ℕ) (rowK : ι → Fin d → 𝓞 K)
    (hIndK : ∀ s₀ : ℕ, LinearIndependent ℂ_[p]
      (fun (i : {i : ι // s i = s₀}) (j : Fin d) => σ₀ (rowK i.1 j : K))) :
    (galoisEquivReq (p := p) (K := K) σ₀ s q rowK).Indep := by
  intro ⟨i₀, g₀⟩ _
  let s₀ : ℕ := s i₀
  let α := {i : ι // s i = s₀}
  have hli_K : LinearIndependent K (fun (i : α) (j : Fin d) => (rowK i.1 j : K)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hC : ∑ i : α, σ₀ (c i) • (fun j : Fin d => σ₀ (rowK i.1 j : K)) = 0 := by
      ext j
      have hj := congrArg σ₀ (congrFun hc j)
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] using hj
    have h0 := Fintype.linearIndependent_iff.mp (hIndK s₀) (fun i => σ₀ (c i)) hC
    exact fun i => σ₀.injective ((h0 i).trans (map_zero σ₀).symm)
  let M : Matrix α (Fin d) K := Matrix.of fun i j => (rowK i.1 j : K)
  have hker : LinearMap.ker (Matrix.mulVecLin Mᵀ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hsum : ∑ i : α, c i • (fun j : Fin d => (rowK i.1 j : K)) = 0 := by
      ext j
      have hj : (Mᵀ *ᵥ c) j = 0 := congrFun hc j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply] at hj
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simpa [mul_comm] using hj
    exact funext (Fintype.linearIndependent_iff.mp hli_K c hsum)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin Mᵀ) hker
  let i₀' : α := ⟨i₀, rfl⟩
  let wK : Fin d → K := fun j => L (Pi.single j 1) i₀'
  have hMw : ∀ i : α, ∑ j : Fin d, (rowK i.1 j : K) * wK j = if i = i₀' then 1 else 0 := by
    intro i
    have h1 := congrFun (LinearMap.congr_fun hL (Pi.single i 1)) i₀'
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    have hmul : Matrix.mulVecLin Mᵀ (Pi.single i 1) = ∑ j : Fin d, M i j • Pi.single j 1 := by
      ext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hmul, map_sum] at h1
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h1
    simpa [M, wK, eq_comm] using h1
  -- Clear denominators in `𝓞 K` for `g₀⁻¹ (wK j)`.
  have hclr : ∀ j : Fin d, ∃ (n : 𝓞 K) (c : 𝓞 K), c ≠ 0 ∧
      algebraMap (𝓞 K) K n = algebraMap (𝓞 K) K c * g₀⁻¹ (wK j) := by
    intro j
    obtain ⟨⟨n, d'⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) (g₀⁻¹ (wK j))
    refine ⟨n, d'.1, mem_nonZeroDivisors_iff_ne_zero.mp d'.2, ?_⟩
    simpa [mul_comm] using hnd.symm
  choose nO cO hcO_ne hnc using hclr
  let C : 𝓞 K := ∏ j : Fin d, cO j
  have hC_ne : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hcO_ne j
  let wO : Fin d → 𝓞 K := fun j => (∏ j' ∈ Finset.univ.erase j, cO j') * nO j
  have hwO_coe : ∀ j : Fin d, algebraMap (𝓞 K) K (wO j) = algebraMap (𝓞 K) K C * g₀⁻¹ (wK j) := by
    intro j
    dsimp only [wO, C]
    rw [map_mul, map_prod, map_prod, hnc j, ← mul_assoc,
      Finset.prod_erase_mul Finset.univ (fun j' => algebraMap (𝓞 K) K (cO j')) (Finset.mem_univ j)]
  refine ⟨fun j => (fontaineModel p).const K (wO j), ?_, ?_⟩
  · have hsum_O : ∑ j : Fin d, (g₀⁻¹ • rowK i₀ j) * wO j = C := by
      apply IsFractionRing.injective (𝓞 K) K
      rw [map_sum]
      have h1 : ∑ j : Fin d, algebraMap (𝓞 K) K ((g₀⁻¹ • rowK i₀ j) * wO j) =
          algebraMap (𝓞 K) K C * g₀⁻¹ (∑ j : Fin d, (rowK i₀ j : K) * wK j) := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, hwO_coe j, map_mul]
        change ((g₀⁻¹ • rowK i₀ j : 𝓞 K) : K) * (algebraMap (𝓞 K) K C * g₀⁻¹ (wK j)) = _
        rw [coe_gal_smul]; ring
      rw [h1, hMw i₀', ite_eq_left rfl, map_one, mul_one]
    have hsum_S : ∑ j : Fin d, (galoisEquivReq σ₀ s q rowK).row (i₀, g₀) j *
        (fontaineModel p).const K (wO j) = (fontaineModel p).const K C := by
      dsimp only [galoisEquivReq]
      rw [← hsum_O, map_sum]
      refine Finset.sum_congr rfl fun j _ => (map_mul _ _ _).symm
    rw [hsum_S]
    intro h0
    have h0' : (fontaineModel p).ev (s i₀) (σ₀.comp g₀.toRingHom) ((fontaineModel p).const K C) = 0 :=
      congrArg Subtype.val h0
    rw [Fontaine.ev_const] at h0'
    exact hC_ne (Subtype.ext ((σ₀.comp g₀.toRingHom).injective (h0'.trans (map_zero _).symm)))
  · rintro ⟨i, g⟩ hne hslot _
    have hs_eq : s i = s i₀ := congrArg Prod.fst hslot
    have hσ_eq : σ₀.comp g.toRingHom = σ₀.comp g₀.toRingHom := congrArg Prod.snd hslot
    have hg_eq : g = g₀ := by
      apply AlgEquiv.ext; intro x
      exact σ₀.injective (RingHom.congr_fun hσ_eq x)
    subst hg_eq
    have hi_ne : i ≠ i₀ := fun h => hne (Prod.ext h rfl)
    have hsum_O : ∑ j : Fin d, (g⁻¹ • rowK i j) * wO j = 0 := by
      apply IsFractionRing.injective (𝓞 K) K
      rw [map_sum, map_zero]
      have h1 : ∑ j : Fin d, algebraMap (𝓞 K) K ((g⁻¹ • rowK i j) * wO j) =
          algebraMap (𝓞 K) K C * g⁻¹ (∑ j : Fin d, (rowK i j : K) * wK j) := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, hwO_coe j, map_mul]
        change ((g⁻¹ • rowK i j : 𝓞 K) : K) * (algebraMap (𝓞 K) K C * g⁻¹ (wK j)) = _
        rw [coe_gal_smul]; ring
      have hne' : (⟨i, hs_eq⟩ : α) ≠ i₀' := fun h => hi_ne (congrArg Subtype.val h)
      rw [h1, hMw ⟨i, hs_eq⟩, ite_eq_right hne', map_zero, mul_zero]
    dsimp only [galoisEquivReq]
    rw [← map_zero ((fontaineModel p).const K), ← hsum_O, map_sum]
    refine Finset.sum_congr rfl fun j _ => (map_mul _ _ _).symm

/-- Bijection `g ↦ σ₀ ∘ g` from `Gal(K/ℚ)` to `Fontaine.Branch p K`. -/
private lemma gal_comp_branch_bijective (σ₀ : Fontaine.Branch p K) :
    Function.Bijective (fun g : Gal(K/ℚ) => σ₀.comp g.toRingHom) := by
  have hinj : Function.Injective (fun g : Gal(K/ℚ) => σ₀.comp g.toRingHom) := by
    intro g₁ g₂ h
    apply AlgEquiv.ext; intro x
    exact σ₀.injective (RingHom.congr_fun h x)
  have hcard : Fintype.card Gal(K/ℚ) = Fintype.card (Fontaine.Branch p K) := by
    rw [branch_card_eq_finrank, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- Single base-state increment (`st → update st i₀ (st i₀ + 1)`) for Theorem 2 at nonnegative
value-group shifts: advances both the kernel invariant and the exact Witt length formula. -/
private lemma lem_E2base_step {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (σ₀ : Fontaine.Branch p K) (s q : ι → ℕ) (rowK : ι → Fin d → 𝓞 K)
    (hIndK : ∀ s₀ : ℕ, LinearIndependent ℂ_[p]
      (fun (i : {i : ι // s i = s₀}) (j : Fin d) => σ₀ (rowK i.1 j : K)))
    {shifts : Fin d → ℝ} (hd : ∀ k, shifts k ∈ ValGroup p)
    (z : Fin d → V0 p) (u : Fin d → (fontaineModel p).Aˣ)
    (hu : ∀ (k : Fin d) (t : ℤ) {b : ℕ} (hb : 1 ≤ b),
      (shiftUnit (fontaineModel p) (hd k) t hb : H (fontaineModel p) t b) =
        ofAH (fontaineModel p) t b (u k : (fontaineModel p).A) *
          ofAH (fontaineModel p) t b (WittVector.teichmuller p (z k)))
    (st : ι → ℕ) (hst : ∀ i, st i ≤ q i) (i₀ : ι) (hi₀ : st i₀ < q i₀)
    {W : ℝ}
    (hker_st : ∀ y : Fontaine.Branch p K → Fin d → (fontaineModel p).A,
      (fun k => ∑ ℓ : Fontaine.Branch p K,
        (fontaineModel p).incl K ((u k : (fontaineModel p).A) * y ℓ k) * (fontaineModel p).basis K ℓ) ∈
        LinearMap.ker (localVolMap ((galoisEquivReq σ₀ s q rowK).withOrder (fun ig => st ig.1)) z) ↔
      ∀ ℓ : Fontaine.Branch p K, y ℓ ∈ kerState (fontaineModel p) (galoisEquivBaseSys σ₀ s q rowK hIndK) hd st)
    (hW_st : HasWittLen (p := p) (K := K)
      (M := LocalTarget ((galoisEquivReq σ₀ s q rowK).withOrder (fun ig => st ig.1)) ⧸
        LinearMap.range (localVolMap ((galoisEquivReq σ₀ s q rowK).withOrder (fun ig => st ig.1)) z)) W) :
    let st' := Function.update st i₀ (st i₀ + 1)
    let req := galoisEquivReq (p := p) (K := K) σ₀ s q rowK
    let baseSys := galoisEquivBaseSys (p := p) (K := K) σ₀ s q rowK hIndK
    (∀ y : Fontaine.Branch p K → Fin d → (fontaineModel p).A,
      (fun k => ∑ ℓ : Fontaine.Branch p K,
        (fontaineModel p).incl K ((u k : (fontaineModel p).A) * y ℓ k) * (fontaineModel p).basis K ℓ) ∈
        LinearMap.ker (localVolMap (req.withOrder (fun ig => st' ig.1)) z) ↔
      ∀ ℓ : Fontaine.Branch p K, y ℓ ∈ kerState (fontaineModel p) baseSys hd st') ∧
    HasWittLen (p := p) (K := K)
      (M := LocalTarget (req.withOrder (fun ig => st' ig.1)) ⧸
        LinearMap.range (localVolMap (req.withOrder (fun ig => st' ig.1)) z))
      (W + (Module.finrank ℚ K : ℝ) * stepPivotVal (fontaineModel p) baseSys hd st i₀ hi₀ +
        ((p.val : ℝ) ^ s i₀)⁻¹ *
          ((Module.finrank ℚ K : ℝ) * ((st i₀ : ℝ) + 1 / 2) * differentVal p K)) := by
  intro st' req baseSys
  let F := fontaineModel p
  let s₀ : ℕ := s i₀
  let j : ℕ := st i₀
  let b : ℕ := max 1 (q i₀)
  have hb1 : 1 ≤ b := le_max_left 1 (q i₀)
  have hjb : j < b := lt_of_lt_of_le hi₀ (le_max_right 1 (q i₀))
  let ϕ : (Fontaine.Branch p K → Fin d → F.A) → (Fin d → SCoef p K) := fun y k =>
    ∑ ℓ : Fontaine.Branch p K, F.incl K ((u k : F.A) * y ℓ k) * F.basis K ℓ
  have hϕ_surj : Function.Surjective ϕ := by
    intro c
    refine ⟨fun ℓ k => (F.basis K).repr (F.incl K (((u k)⁻¹ : F.Aˣ) : F.A) * c k) ℓ, funext fun k => ?_⟩
    have hsum : ∑ ℓ : Fontaine.Branch p K,
        F.incl K ((F.basis K).repr (F.incl K (((u k)⁻¹ : F.Aˣ) : F.A) * c k) ℓ) * F.basis K ℓ =
        F.incl K (((u k)⁻¹ : F.Aˣ) : F.A) * c k := by
      calc ∑ ℓ : Fontaine.Branch p K,
              F.incl K ((F.basis K).repr (F.incl K (((u k)⁻¹ : F.Aˣ) : F.A) * c k) ℓ) * F.basis K ℓ
          = ∑ ℓ : Fontaine.Branch p K,
              ((F.basis K).repr (F.incl K (((u k)⁻¹ : F.Aˣ) : F.A) * c k) ℓ) • F.basis K ℓ :=
            Finset.sum_congr rfl fun ℓ _ => (Algebra.smul_def _ _).symm
        _ = F.incl K (((u k)⁻¹ : F.Aˣ) : F.A) * c k :=
            (F.basis K).sum_repr (F.incl K (((u k)⁻¹ : F.Aˣ) : F.A) * c k)
    calc ∑ ℓ : Fontaine.Branch p K,
            F.incl K ((u k : F.A) * (F.basis K).repr (F.incl K (((u k)⁻¹ : F.Aˣ) : F.A) * c k) ℓ) *
              F.basis K ℓ
        = F.incl K (u k : F.A) * ∑ ℓ : Fontaine.Branch p K,
            F.incl K ((F.basis K).repr (F.incl K (((u k)⁻¹ : F.Aˣ) : F.A) * c k) ℓ) * F.basis K ℓ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ℓ _ => by rw [map_mul, mul_assoc]
      _ = F.incl K (u k : F.A) * (F.incl K (((u k)⁻¹ : F.Aˣ) : F.A) * c k) := by rw [hsum]
      _ = c k := by rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  -- Extract compatible integral lift `a : Fin d → F.A` and power `p^M`.
  obtain ⟨M, a, ha_H, ha_S⟩ := algebraicLiftH_compat_SCoef (p := p) (K := K) s₀ hb1 σ₀ (rowK i₀)
  let φ := layerMap F baseSys hd st i₀ hi₀
  -- Core bridge: for any `y` in `kerState st` and any `g`, dividing `shiftedRowMap` at `(i₀, g)`
  -- by `η_{s₀, σ₀ ∘ g}^j` evaluates to `(jointLayerMatrix F K s₀ j *ᵥ (φ ∘ y)) (σ₀ ∘ g)`.
  have hlayer_bridge : ∀ (y : Fontaine.Branch p K → Fin d → F.A),
      (∀ ℓ, y ℓ ∈ kerState F baseSys hd st) →
      ∀ (g : Gal(K/ℚ)), ∃ Q : SCoef p K,
        shiftedRowMap (req.row (i₀, g)) z (ϕ y) =
          etaSlot (p := p) (K := K) (s₀, σ₀.comp g.toRingHom) ^ j * Q ∧
        F.ev s₀ (σ₀.comp g.toRingHom) Q =
          (jointLayerMatrix F K s₀ j).mulVec (fun ℓ => φ.toFun (y ℓ)) (σ₀.comp g.toRingHom) := by
    intro y hy g
    let σ : Fontaine.Branch p K := σ₀.comp g.toRingHom
    let η : SCoef p K := etaSlot (p := p) (K := K) (s₀, σ)
    -- `ϕ y ∈ ker (ord_S st)` so `η^j ∣ shiftedRowMap (req.row (i₀, g)) z (ϕ y)`.
    have hϕ_ker := (hker_st y).mpr hy
    rw [LinearMap.mem_ker] at hϕ_ker
    have h0 := congrFun hϕ_ker (i₀, g)
    change Ideal.Quotient.mk (Ideal.span {η ^ j}) (shiftedRowMap (req.row (i₀, g)) z (ϕ y)) = 0 at h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    obtain ⟨Q, hQ⟩ := h0
    refine ⟨Q, hQ, ?_⟩
    -- Compute `A_sum ℓ = ∑ k, a k * ([z k] * (u k * y ℓ k))` and divide by `F.ξ s₀ ^ j`.
    let tz : Fin d → F.A := fun k => WittVector.teichmuller p (z k)
    let A_sum : Fontaine.Branch p K → F.A := fun ℓ =>
      ∑ k : Fin d, a k * (tz k * ((u k : F.A) * y ℓ k))
    have hA_ofAH : ∀ ℓ, ofAH F (s₀ : ℤ) b (A_sum ℓ) =
        ofAH F (s₀ : ℤ) b ((p.val : F.A) ^ M) * evalRow F (baseSys.rows i₀) hd (y ℓ) := by
      intro ℓ
      simp only [A_sum, evalRow, map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ha_H k, hu k (s₀ : ℤ) hb1]
      change ofAH F (s₀ : ℤ) b ((p.val : F.A) ^ M) *
          algebraicLiftH F (s₀ : ℤ) hb1 σ₀ (rowK i₀ k : K) *
          (ofAH F (s₀ : ℤ) b (tz k) *
            (ofAH F (s₀ : ℤ) b (u k : F.A) * ofAH F (s₀ : ℤ) b (y ℓ k))) =
        ofAH F (s₀ : ℤ) b ((p.val : F.A) ^ M) *
          (algebraicLiftH F (s₀ : ℤ) hb1 σ₀ (rowK i₀ k : K) *
            (ofAH F (s₀ : ℤ) b (u k : F.A) * ofAH F (s₀ : ℤ) b (tz k)) *
            ofAH F (s₀ : ℤ) b (y ℓ k))
      ring
    have hA_dvd : ∀ ℓ, F.ξ s₀ ^ j ∣ A_sum ℓ := by
      intro ℓ
      rw [← fontaineModel_ξZ_nat]
      apply xiZ_pow_dvd_of_ofAH_dvd F (s₀ : ℤ) hjb.le
      rw [hA_ofAH ℓ]
      exact dvd_mul_of_dvd_right (hy ℓ i₀) _
    choose w hw using hA_dvd
    have hw_atShift : ∀ ℓ, F.atShift s₀ (w ℓ) = (p.val : ℂ_[p]) ^ M * φ.toFun (y ℓ) := by
      intro ℓ
      have hle_L : layerEval F (s₀ : ℤ) hjb (ofAH F (s₀ : ℤ) b (A_sum ℓ)) = F.atShift s₀ (w ℓ) := by
        rw [hw ℓ, ← fontaineModel_ξZ_nat]
        change layerEval F (s₀ : ℤ) hjb
          (mkH F (s₀ : ℤ) b (toAinvp F (ξZ F (s₀ : ℤ) ^ j * w ℓ))) = _
        rw [map_mul, map_pow, layerEval_mk_xi_pow, θZInvp_toAinvp, fontaineModel_θZ_nat]
      have hle_R : layerEval F (s₀ : ℤ) hjb (ofAH F (s₀ : ℤ) b (A_sum ℓ)) =
          (p.val : ℂ_[p]) ^ M * φ.toFun (y ℓ) := by
        rw [hA_ofAH ℓ, layerEval_mul_ofA F (s₀ : ℤ) hjb _
          ((redH_eq_zero_iff_dvd F (s₀ : ℤ) hjb.le _).mpr (hy ℓ i₀))]
        rw [map_pow, map_natCast]
        rfl
      exact hle_L.symm.trans hle_R
    -- Compare `∑ ℓ, F.incl K (A_sum ℓ) * F.basis K ℓ` with `p^M * shiftedRowMap` mod `η^b`.
    have hdiff_dvd : η ^ b ∣
        (∑ ℓ : Fontaine.Branch p K, F.incl K (A_sum ℓ) * F.basis K ℓ) -
        (p.val : SCoef p K) ^ M * shiftedRowMap (req.row (i₀, g)) z (ϕ y) := by
      have hrew : (∑ ℓ : Fontaine.Branch p K, F.incl K (A_sum ℓ) * F.basis K ℓ) -
          (p.val : SCoef p K) ^ M * shiftedRowMap (req.row (i₀, g)) z (ϕ y) =
          ∑ k : Fin d, (F.incl K (a k) - (p.val : SCoef p K) ^ M * F.const K (g⁻¹ • rowK i₀ k)) *
            (F.incl K (WittVector.teichmuller p (z k)) * ϕ y k) := by
        have hL : ∑ ℓ : Fontaine.Branch p K, F.incl K (A_sum ℓ) * F.basis K ℓ =
            ∑ k : Fin d, F.incl K (a k) * (F.incl K (tz k) * ϕ y k) := by
          simp only [A_sum, ϕ, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ _ => by ring
        have hR : (p.val : SCoef p K) ^ M * shiftedRowMap (req.row (i₀, g)) z (ϕ y) =
            ∑ k : Fin d, ((p.val : SCoef p K) ^ M * F.const K (g⁻¹ • rowK i₀ k)) *
              (F.incl K (WittVector.teichmuller p (z k)) * ϕ y k) := by
          change (p.val : SCoef p K) ^ M *
            (∑ k : Fin d, F.const K (g⁻¹ • rowK i₀ k) *
              (F.incl K (WittVector.teichmuller p (z k)) * ϕ y k)) = _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hL, hR, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hrew]
      exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (ha_S g k) _
    have hact := jointLayerMatrix_action F K s₀ j σ w
    have hsum_A : ∑ ℓ : Fontaine.Branch p K, F.incl K (A_sum ℓ) * F.basis K ℓ =
        η ^ j * (symParamRatio F K s₀ σ ^ j *
          ∑ ℓ : Fontaine.Branch p K, F.incl K (w ℓ) * F.basis K ℓ) := by
      have h1 : ∑ ℓ : Fontaine.Branch p K, F.incl K (A_sum ℓ) * F.basis K ℓ =
          ∑ ℓ : Fontaine.Branch p K, F.incl K (F.ξ s₀ ^ j * w ℓ) * F.basis K ℓ :=
        Finset.sum_congr rfl fun ℓ _ => by rw [hw ℓ]
      rw [h1]
      exact hact.1
    have hη_succ : η ^ (j + 1) ∣
        η ^ j * (symParamRatio F K s₀ σ ^ j *
          (∑ ℓ : Fontaine.Branch p K, F.incl K (w ℓ) * F.basis K ℓ) -
          (p.val : SCoef p K) ^ M * Q) := by
      have hd1 : η ^ (j + 1) ∣ η ^ b := pow_dvd_pow η hjb
      have hd2 := hd1.trans hdiff_dvd
      rw [hsum_A, hQ] at hd2
      convert hd2 using 1; ring
    obtain ⟨u', hu'⟩ := hη_succ
    have hη_dvd : η ∣ symParamRatio F K s₀ σ ^ j *
        (∑ ℓ : Fontaine.Branch p K, F.incl K (w ℓ) * F.basis K ℓ) -
        (p.val : SCoef p K) ^ M * Q := by
      refine ⟨u', (mul_cancel_left_mem_nonZeroDivisors
        (etaSlot_pow_mem_nonZeroDivisors (p := p) (K := K) (s₀, σ) j)).mp ?_⟩
      calc η ^ j * (symParamRatio F K s₀ σ ^ j *
              (∑ ℓ : Fontaine.Branch p K, F.incl K (w ℓ) * F.basis K ℓ) -
              (p.val : SCoef p K) ^ M * Q)
          = η ^ (j + 1) * u' := hu'
        _ = η ^ j * (η * u') := by rw [pow_succ]; ring
    have hev_diff : F.ev s₀ σ (symParamRatio F K s₀ σ ^ j *
        (∑ ℓ : Fontaine.Branch p K, F.incl K (w ℓ) * F.basis K ℓ) -
        (p.val : SCoef p K) ^ M * Q) = 0 := by
      rcases hη_dvd with ⟨r', hr'⟩
      rw [hr', map_mul]
      exact mul_eq_zero_of_left (ev_etaSlot (p := p) (K := K) (s₀, σ)) _
    rw [map_sub, hact.2, map_mul, map_pow, map_natCast, sub_eq_zero] at hev_diff
    have hmv : (jointLayerMatrix F K s₀ j).mulVec (fun ℓ => F.atShift s₀ (w ℓ)) σ =
        (p.val : ℂ_[p]) ^ M *
          (jointLayerMatrix F K s₀ j).mulVec (fun ℓ => φ.toFun (y ℓ)) σ := by
      simp only [Matrix.mulVec, dotProduct, hw_atShift, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => by ring
    rw [hmv] at hev_diff
    exact mul_left_cancel₀ (pow_ne_zero M (norm_pos_iff.mp (Fontaine.normP_pos p))) hev_diff.symm
  -- Part 1: Kernel induction for `st'`.
  have hker_st' : ∀ y : Fontaine.Branch p K → Fin d → F.A,
      ϕ y ∈ LinearMap.ker (localVolMap (req.withOrder (fun ig => st' ig.1)) z) ↔
        ∀ ℓ : Fontaine.Branch p K, y ℓ ∈ kerState F baseSys hd st' := by
    intro y
    constructor
    · intro hy_new
      have hy_old : ϕ y ∈ LinearMap.ker (localVolMap (req.withOrder (fun ig => st ig.1)) z) := by
        rw [LinearMap.mem_ker] at hy_new ⊢
        ext ig
        have h0 := congrFun hy_new ig
        change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot ig) ^ st' ig.1})
          (shiftedRowMap (req.row ig) z (ϕ y)) = 0 at h0
        change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot ig) ^ st ig.1})
          (shiftedRowMap (req.row ig) z (ϕ y)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0 ⊢
        by_cases h1 : ig.1 = i₀
        · subst h1; simp only [st', Function.update_self, pow_succ] at h0
          exact (dvd_mul_right _ _).trans h0
        · simpa only [st', Function.update_of_ne h1] using h0
      have hy_st : ∀ ℓ, y ℓ ∈ kerState F baseSys hd st := (hker_st y).mp hy_old
      have hmv0 : (jointLayerMatrix F K s₀ j).mulVec (fun ℓ => φ.toFun (y ℓ)) = 0 := by
        ext σ
        obtain ⟨g, rfl⟩ := (gal_comp_branch_bijective σ₀).2 σ
        obtain ⟨Q, hQ, hQev⟩ := hlayer_bridge y hy_st g
        rw [LinearMap.mem_ker] at hy_new
        have h0 := congrFun hy_new (i₀, g)
        change Ideal.Quotient.mk (Ideal.span {etaSlot (s₀, σ₀.comp g.toRingHom) ^ st' i₀})
          (shiftedRowMap (req.row (i₀, g)) z (ϕ y)) = 0 at h0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hQ] at h0
        simp only [st', Function.update_self, pow_succ] at h0
        obtain ⟨u', hu'⟩ := h0
        have hηQ : etaSlot (p := p) (K := K) (s₀, σ₀.comp g.toRingHom) ∣ Q :=
          ⟨u', (mul_cancel_left_mem_nonZeroDivisors
            (etaSlot_pow_mem_nonZeroDivisors (p := p) (K := K) (s₀, σ₀.comp g.toRingHom) j)).mp
            (by rw [hu']; ring)⟩
        have hQ0 : F.ev s₀ (σ₀.comp g.toRingHom) Q = 0 := by
          rcases hηQ with ⟨r', rfl⟩
          rw [map_mul]
          exact mul_eq_zero_of_left (ev_etaSlot (p := p) (K := K) (s₀, σ₀.comp g.toRingHom)) _
        rw [← hQev, hQ0]; rfl
      have hφ0 := jointLayerMatrix_ker_eq_zero F K s₀ j _ hmv0
      intro ℓ
      rw [show st' = Function.update st i₀ (st i₀ + 1) from rfl, ← layerMap_kerSubmod F baseSys hd st i₀ hi₀]
      exact ⟨hy_st ℓ, congrFun hφ0 ℓ⟩
    · intro hy_st'
      have hy_st : ∀ ℓ, y ℓ ∈ kerState F baseSys hd st := fun ℓ => by
        rw [show st' = Function.update st i₀ (st i₀ + 1) from rfl,
          ← layerMap_kerSubmod F baseSys hd st i₀ hi₀] at hy_st'
        exact (hy_st' ℓ).1
      have hφ0 : ∀ ℓ, φ.toFun (y ℓ) = 0 := fun ℓ => by
        rw [show st' = Function.update st i₀ (st i₀ + 1) from rfl,
          ← layerMap_kerSubmod F baseSys hd st i₀ hi₀] at hy_st'
        exact (hy_st' ℓ).2
      have hy_old := (hker_st y).mpr hy_st
      rw [LinearMap.mem_ker] at hy_old ⊢
      ext ⟨i, g⟩
      by_cases hi : i = i₀
      · subst hi
        obtain ⟨Q, hQ, hQev⟩ := hlayer_bridge y hy_st g
        have hQ0 : F.ev s₀ (σ₀.comp g.toRingHom) Q = 0 := by
          rw [hQev]
          have : (fun ℓ => φ.toFun (y ℓ)) = 0 := funext hφ0
          rw [this, Matrix.mulVec_zero]; rfl
        obtain ⟨r', hr'⟩ := (evOC_eq_zero_iff_etaSlot_dvd (p := p) (K := K)
          (s₀, σ₀.comp g.toRingHom) Q).mp (Subtype.ext hQ0)
        change Ideal.Quotient.mk (Ideal.span {etaSlot (s₀, σ₀.comp g.toRingHom) ^ st' i})
          (shiftedRowMap (req.row (i, g)) z (ϕ y)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hQ, hr']
        simp only [st', Function.update_self, pow_succ]
        exact ⟨r', by ring⟩
      · have h0 := congrFun hy_old (i, g)
        change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot (i, g)) ^ st i}) _ = 0 at h0
        change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot (i, g)) ^ st' i}) _ = 0
        rw [show st' i = st i from Function.update_of_ne hi _ _]
        exact h0
  -- Part 2: Witt length increment via `lem_E2layers` + `hasWittLen_add_layer_of_image`.
  obtain ⟨bA⟩ := kerState_free F baseSys hd st hst
  obtain ⟨⟨k₀, hk₀_ne, hk₀_max, _, hk₀_piv⟩, _⟩ :=
    φ.step_elimination bA (layerMap_ne_zero F baseSys hd st hst i₀ hi₀)
  set lam₀ : ℂ_[p] := φ.toFun (bA k₀)
  let e : ℕ := Module.finrank ℚ K
  have he_gal : Fintype.card Gal(K/ℚ) = e := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  let eGal : Fin e ≃ Gal(K/ℚ) := (Fintype.equivFinOfCardEq he_gal).symm
  let eBr : Fin e ≃ Fontaine.Branch p K :=
    eGal.trans (Equiv.ofBijective _ (gal_comp_branch_bijective σ₀))
  let JMat : Matrix (Fin e) (Fin e) ℂ_[p] :=
    Matrix.of fun t r => jointLayerMatrix F K s₀ j (eBr t) (eBr r)
  let MMat : Matrix (Fin e) (Fin e) ℂ_[p] := lam₀ • JMat
  have hJMat_det : JMat.det = (jointLayerMatrix F K s₀ j).det := by
    change ((jointLayerMatrix F K s₀ j).reindex eBr.symm eBr.symm).det = _
    exact Matrix.det_reindex_self eBr.symm (jointLayerMatrix F K s₀ j)
  have hMMat_det : MMat.det = lam₀ ^ e * (jointLayerMatrix F K s₀ j).det := by
    rw [Matrix.det_smul, Fintype.card_fin, hJMat_det]
  have hMMat_det_ne : MMat.det ≠ 0 := by
    rw [hMMat_det]
    exact mul_ne_zero (pow_ne_zero e hk₀_ne) (jointLayerMatrix_det_ne_zero F K s₀ j)
  obtain ⟨U, L, hU_unit, hL_tri, hMU, hL_ne, hL_sum⟩ :=
    lem_E2layers p (s₀ : ℤ) MMat hMMat_det_ne
  obtain ⟨Uinv, hUUinv, hUinvU⟩ : ∃ Uinv : Matrix (Fin e) (Fin e) (OC p),
      U * Uinv = 1 ∧ Uinv * U = 1 := by
    obtain ⟨uM, huM⟩ := (Matrix.isUnit_iff_isUnit_det U).mpr hU_unit
    exact ⟨(uM⁻¹ : (Matrix (Fin e) (Fin e) (OC p))ˣ), by rw [← huM, Units.mul_inv],
      by rw [← huM, Units.inv_mul]⟩
  -- For any `vOC : Fin e → OC p`, build `y` realizing `φ (y (eBr r)) = vOC r * lam₀`.
  let mkY : (Fin e → OC p) → (Fontaine.Branch p K → Fin d → F.A) := fun vOC ℓ =>
    brZ F (s₀ : ℤ) (vOC (eBr.symm ℓ) : ℂ_[p]) • (bA k₀ : Fin d → F.A)
  have hmkY_mem : ∀ vOC ℓ, mkY vOC ℓ ∈ kerState F baseSys hd st := fun vOC ℓ =>
    (kerState F baseSys hd st).smul_mem _ (bA k₀).2
  have hmkY_φ : ∀ vOC r, φ.toFun (mkY vOC (eBr r)) = (vOC r : ℂ_[p]) * lam₀ := fun vOC r => by
    dsimp only [mkY]
    rw [φ.map_smul' _ _ (bA k₀).2, Equiv.symm_apply_apply, θZ_brZ F (s₀ : ℤ) (vOC r).2]
  have hmkY_mv : ∀ vOC t,
      (jointLayerMatrix F K s₀ j).mulVec (fun ℓ => φ.toFun (mkY vOC ℓ)) (eBr t) =
        (MMat.mulVec (fun r => (vOC r : ℂ_[p]))) t := by
    intro vOC t
    simp only [Matrix.mulVec, dotProduct, MMat, JMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [← eBr.sum_comp]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hmkY_φ vOC r]; ring
  -- Helper: casting `OC p` matrix-vector products to `ℂ_[p]`.
  have hmat_coe : ∀ (A : Matrix (Fin e) (Fin e) (OC p)) (v : Fin e → OC p),
      (fun r => ((A.mulVec v) r : ℂ_[p])) =
        (A.map (algebraMap (OC p) ℂ_[p])).mulVec (fun r => (v r : ℂ_[p])) := by
    intro A v; ext r
    change (algebraMap (OC p) ℂ_[p]) (∑ c : Fin e, A r c * v c) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => map_mul (algebraMap (OC p) ℂ_[p]) (A r c) (v c)
  -- Diagonal entries `L t t` lie in `OC p` (since they arise as `F.ev s₀ (eBr t) Q`).
  have hL_norm : ∀ t : Fin e, ‖L t t‖ ≤ 1 := by
    intro t
    let vOC : Fin e → OC p := U.mulVec (Pi.single t 1)
    obtain ⟨Q, _, hQev⟩ := hlayer_bridge (mkY vOC) (hmkY_mem vOC) (eGal t)
    have hEq : F.ev s₀ (eBr t) Q = L t t := by
      change F.ev s₀ (σ₀.comp (eGal t).toRingHom) Q = L t t
      rw [hQev]
      change (jointLayerMatrix F K s₀ j).mulVec (fun ℓ => φ.toFun (mkY vOC ℓ)) (eBr t) = L t t
      rw [hmkY_mv vOC t]
      have hvec : (fun r => (vOC r : ℂ_[p])) =
          (U.map (algebraMap (OC p) ℂ_[p])).mulVec (Pi.single t 1) := by
        rw [hmat_coe U (Pi.single t 1)]
        congr 1; ext c
        by_cases hct : c = t
        · subst hct; simp
        · simp [Pi.single_eq_of_ne hct]
      rw [hvec, Matrix.mulVec_mulVec, hMU]
      simp [Matrix.mulVec_single]
    rw [← hEq]
    exact F.norm_ev_le s₀ (eBr t) Q
  let gDiag : Fin e → OC p := fun t => ⟨L t t, hL_norm t⟩
  have hgDiag_ne : ∀ t : Fin e, gDiag t ≠ 0 := fun t h0 => hL_ne t (congrArg Subtype.val h0)
  -- Step through `k = 0, 1, ..., e` one Galois element `eGal ⟨k, _⟩` at a time.
  let ordK : ℕ → (ι × Gal(K/ℚ) → ℕ) := fun k ig =>
    if ig.1 = i₀ ∧ (eGal.symm ig.2).val < k then j + 1 else st ig.1
  have hstepK : ∀ k : ℕ, k ≤ e →
      HasWittLen (p := p) (K := K)
        (M := LocalTarget (req.withOrder (ordK k)) ⧸
          LinearMap.range (localVolMap (req.withOrder (ordK k)) z))
        (W + ∑ t ∈ Finset.univ.filter (fun t : Fin e => t.val < k),
          ((p.val : ℝ) ^ s₀)⁻¹ * (valDomainOC p).val (gDiag t)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hfilt0 : Finset.univ.filter (fun t : Fin e => t.val < 0) = ∅ := by ext t; simp
      have hord0 : ordK 0 = fun ig => st ig.1 := by ext ig; simp [ordK]
      rw [hfilt0, Finset.sum_empty, add_zero, hord0]
      exact hW_st
    | succ k ih =>
      intro hk_le
      have hk_lt : k < e := Nat.lt_of_succ_le hk_le
      let t₀ : Fin e := ⟨k, hk_lt⟩
      let a₀ : ι × Gal(K/ℚ) := (i₀, eGal t₀)
      have hord_upd : ordK (k + 1) = Function.update (ordK k) a₀ (ordK k a₀ + 1) := by
        ext ⟨i, g⟩
        by_cases h1 : (i, g) = a₀
        · rw [h1, Function.update_self]
          dsimp only [ordK, a₀]
          rw [Equiv.symm_apply_apply]
          dsimp only [t₀]
          simp [j]
        · rw [Function.update_of_ne h1]
          dsimp only [ordK]
          by_cases hi : i = i₀
          · subst hi
            have hg_ne : eGal.symm g ≠ t₀ := fun h => h1 (Prod.ext rfl (by
              have := congrArg eGal h; simpa using this))
            have hval_ne : (eGal.symm g).val ≠ k := fun h => hg_ne (Fin.ext h)
            have hiff : (eGal.symm g).val < k + 1 ↔ (eGal.symm g).val < k := by omega
            simp [hiff]
          · simp [hi]
      have hord_a₀ : ordK k a₀ = j := by
        dsimp only [ordK, a₀]
        rw [Equiv.symm_apply_apply]
        dsimp only [t₀]
        simp [j]
      have hIm : ∀ yOC : OC p,
          (∃ v ∈ LinearMap.ker (localVolMap (req.withOrder (ordK k)) z),
            ∃ q : SCoef p K,
              shiftedRowMap (req.row a₀) z v = etaSlot (p := p) (K := K) (req.slot a₀) ^ ordK k a₀ * q ∧
              evOC (p := p) (K := K) (req.slot a₀).1 (req.slot a₀).2 q = yOC) ↔
            gDiag t₀ ∣ yOC := by
        intro yOC
        constructor
        · rintro ⟨v, hv_ker, q, hvq, hqy⟩
          -- `v ∈ ker (ordK k) ≤ ker (ord_S st)`, write `v = ϕ y` with `∀ ℓ, y ℓ ∈ kerState st`.
          obtain ⟨y, rfl⟩ := hϕ_surj v
          have hy_old : ϕ y ∈ LinearMap.ker (localVolMap (req.withOrder (fun ig => st ig.1)) z) := by
            rw [LinearMap.mem_ker] at hv_ker ⊢
            ext ig
            have h0 := congrFun hv_ker ig
            change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot ig) ^ ordK k ig}) _ = 0 at h0
            change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot ig) ^ st ig.1}) _ = 0
            rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0 ⊢
            have hle : st ig.1 ≤ ordK k ig := by
              dsimp only [ordK]
              split_ifs with h
              · rw [h.1]; exact Nat.le_succ (st i₀)
              · exact le_rfl
            exact (pow_dvd_pow _ hle).trans h0
          have hy_st : ∀ ℓ, y ℓ ∈ kerState F baseSys hd st := (hker_st y).mp hy_old
          let vOC : Fin e → OC p := fun r =>
            ⟨φ.toFun (y (eBr r)) / lam₀, by
              change ‖φ.toFun (y (eBr r)) / lam₀‖ ≤ 1
              rw [norm_div]
              exact (div_le_one (norm_pos_iff.mpr hk₀_ne)).mpr (hk₀_max _ (hy_st (eBr r)))⟩
          let wOC : Fin e → OC p := Uinv.mulVec vOC
          have hLw : ∀ t : Fin e,
              (jointLayerMatrix F K s₀ j).mulVec (fun ℓ => φ.toFun (y ℓ)) (eBr t) =
                (L.mulVec (fun r => (wOC r : ℂ_[p]))) t := by
            intro t
            have h1 : (jointLayerMatrix F K s₀ j).mulVec (fun ℓ => φ.toFun (y ℓ)) (eBr t) =
                (MMat.mulVec (fun r => (vOC r : ℂ_[p]))) t := by
              simp only [Matrix.mulVec, dotProduct, MMat, JMat, Matrix.smul_apply, Matrix.of_apply,
                smul_eq_mul]
              rw [← eBr.sum_comp]
              refine Finset.sum_congr rfl fun r _ => ?_
              change jointLayerMatrix F K s₀ j (eBr t) (eBr r) * φ.toFun (y (eBr r)) =
                lam₀ * jointLayerMatrix F K s₀ j (eBr t) (eBr r) * (φ.toFun (y (eBr r)) / lam₀)
              rw [mul_comm lam₀, mul_assoc, mul_div_cancel₀ _ hk₀_ne]
            rw [h1]
            have hUw : U.mulVec wOC = vOC := by
              dsimp only [wOC]; rw [Matrix.mulVec_mulVec, hUUinv, Matrix.one_mulVec]
            have hUwC : (fun r => (vOC r : ℂ_[p])) =
                (U.map (algebraMap (OC p) ℂ_[p])).mulVec (fun r => (wOC r : ℂ_[p])) := by
              rw [← hUw]
              exact hmat_coe U wOC
            rw [hUwC, Matrix.mulVec_mulVec, hMU]
          -- Show `wOC t = 0` for all `t.val < k` by induction on `t.val`.
          have hw0 : ∀ m : ℕ, ∀ (t : Fin e), t.val = m → t.val < k → (wOC t : ℂ_[p]) = 0 := by
            intro m
            induction m using Nat.strong_induction_on with
            | _ m ih_m =>
              intro t htm htk
              obtain ⟨Q, hQ, hQev⟩ := hlayer_bridge y hy_st (eGal t)
              rw [LinearMap.mem_ker] at hv_ker
              have h0 := congrFun hv_ker (i₀, eGal t)
              have hord_t : ordK k (i₀, eGal t) = j + 1 := by
                simp [ordK, htk]
              change Ideal.Quotient.mk (Ideal.span {etaSlot (s₀, eBr t) ^ ordK k (i₀, eGal t)})
                (shiftedRowMap (req.row (i₀, eGal t)) z (ϕ y)) = 0 at h0
              rw [hord_t, hQ, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_succ] at h0
              obtain ⟨r', hr'⟩ := h0
              have hηQ : etaSlot (p := p) (K := K) (s₀, eBr t) ∣ Q :=
                ⟨r', (mul_cancel_left_mem_nonZeroDivisors
                  (etaSlot_pow_mem_nonZeroDivisors (p := p) (K := K) (s₀, eBr t) j)).mp
                  (by change etaSlot (p := p) (K := K) (s₀, eBr t) ^ j * Q = _ at hr'; rw [hr']; ring)⟩
              have hLw0 : (L.mulVec (fun r => (wOC r : ℂ_[p]))) t = 0 := by
                rw [← hLw t]
                change (jointLayerMatrix F K s₀ j).mulVec (fun ℓ => φ.toFun (y ℓ))
                  (σ₀.comp (eGal t).toRingHom) = 0
                rw [← hQev]
                rcases hηQ with ⟨r'', rfl⟩
                rw [map_mul]
                exact mul_eq_zero_of_left (ev_etaSlot (p := p) (K := K) (s₀, eBr t)) _
              have hdiag : (L.mulVec (fun r => (wOC r : ℂ_[p]))) t = L t t * (wOC t : ℂ_[p]) := by
                simp only [Matrix.mulVec, dotProduct]
                rw [Finset.sum_eq_single t]
                · intro r _ hrt
                  rcases lt_or_gt_of_ne hrt with hlt | hgt
                  · rw [ih_m r.val (by omega) r rfl (by omega), mul_zero]
                  · have hL0 : L t r = 0 := hL_tri hgt
                    rw [hL0, zero_mul]
                · intro h; exact absurd (Finset.mem_univ t) h
              rw [hdiag] at hLw0
              exact (mul_eq_zero.mp hLw0).resolve_left (hL_ne t)
          -- Now evaluate at `t₀`.
          obtain ⟨Q₀, hQ₀, hQ₀ev⟩ := hlayer_bridge y hy_st (eGal t₀)
          rw [hord_a₀] at hvq
          have hq_eq : q = Q₀ :=
            (mul_cancel_left_mem_nonZeroDivisors
              (etaSlot_pow_mem_nonZeroDivisors (p := p) (K := K) (req.slot a₀) j)).mp
              (hvq.symm.trans hQ₀)
          have hyOC_coe : (yOC : ℂ_[p]) = L t₀ t₀ * (wOC t₀ : ℂ_[p]) := by
            rw [← hqy, hq_eq]
            change F.ev s₀ (σ₀.comp (eGal t₀).toRingHom) Q₀ = _
            rw [hQ₀ev]
            change (jointLayerMatrix F K s₀ j).mulVec (fun ℓ => φ.toFun (y ℓ)) (eBr t₀) = _
            rw [hLw t₀]
            simp only [Matrix.mulVec, dotProduct]
            rw [Finset.sum_eq_single t₀]
            · intro r _ hrt
              rcases lt_or_gt_of_ne hrt with hlt | hgt
              · rw [hw0 r.val r rfl hlt, mul_zero]
              · have hL0 : L t₀ r = 0 := hL_tri hgt
                rw [hL0, zero_mul]
            · intro h; exact absurd (Finset.mem_univ t₀) h
          exact ⟨wOC t₀, Subtype.ext hyOC_coe⟩
        · rintro ⟨c₀, rfl⟩
          let wOC : Fin e → OC p := Pi.single t₀ c₀
          let vOC : Fin e → OC p := U.mulVec wOC
          let y := mkY vOC
          have hy_st := hmkY_mem vOC
          have hLw : ∀ t : Fin e,
              (jointLayerMatrix F K s₀ j).mulVec (fun ℓ => φ.toFun (y ℓ)) (eBr t) =
                L t t₀ * (c₀ : ℂ_[p]) := by
            intro t
            rw [hmkY_mv vOC t]
            have hvec : (fun r => (vOC r : ℂ_[p])) =
                (U.map (algebraMap (OC p) ℂ_[p])).mulVec (fun r => (wOC r : ℂ_[p])) :=
              hmat_coe U wOC
            rw [hvec, Matrix.mulVec_mulVec, hMU]
            simp only [Matrix.mulVec, dotProduct]
            rw [Finset.sum_eq_single t₀]
            · simp [wOC]
            · intro r _ hrt; simp [wOC, Pi.single_eq_of_ne hrt]
            · intro h; exact absurd (Finset.mem_univ t₀) h
          have hv_ker : ϕ y ∈ LinearMap.ker (localVolMap (req.withOrder (ordK k)) z) := by
            have hy_old := (hker_st y).mpr hy_st
            rw [LinearMap.mem_ker] at hy_old ⊢
            ext ⟨i, g⟩
            by_cases hcond : i = i₀ ∧ (eGal.symm g).val < k
            · obtain ⟨rfl, htk⟩ := hcond
              have hord_ig : ordK k (i, g) = j + 1 := by simp [ordK, htk]
              obtain ⟨Q, hQ, hQev⟩ := hlayer_bridge y hy_st g
              have hQ0 : F.ev s₀ (σ₀.comp g.toRingHom) Q = 0 := by
                rw [hQev]
                have hg_eq : g = eGal (eGal.symm g) := (eGal.apply_symm_apply g).symm
                have hbr_eq : σ₀.comp g.toRingHom = eBr (eGal.symm g) := by
                  change σ₀.comp g.toRingHom = σ₀.comp (eGal (eGal.symm g)).toRingHom
                  rw [← hg_eq]
                rw [hbr_eq, hLw (eGal.symm g)]
                have hlt : eGal.symm g < t₀ := htk
                have hL0 : L (eGal.symm g) t₀ = 0 := hL_tri hlt
                rw [hL0, zero_mul]
              obtain ⟨r', hr'⟩ := (evOC_eq_zero_iff_etaSlot_dvd (p := p) (K := K)
                (s₀, σ₀.comp g.toRingHom) Q).mp (Subtype.ext hQ0)
              change Ideal.Quotient.mk (Ideal.span {etaSlot (s₀, σ₀.comp g.toRingHom) ^ ordK k (i, g)})
                (shiftedRowMap (req.row (i, g)) z (ϕ y)) = 0
              rw [hord_ig, hQ, hr', Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_succ]
              exact ⟨r', by ring⟩
            · have hord_ig : ordK k (i, g) = st i := by simp [ordK, hcond]
              have h0 := congrFun hy_old (i, g)
              change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot (i, g)) ^ st i}) _ = 0 at h0
              change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot (i, g)) ^ ordK k (i, g)}) _ = 0
              rwa [hord_ig]
          obtain ⟨Q₀, hQ₀, hQ₀ev⟩ := hlayer_bridge y hy_st (eGal t₀)
          refine ⟨ϕ y, hv_ker, Q₀, ?_, ?_⟩
          · rw [hord_a₀]; exact hQ₀
          · apply Subtype.ext
            change F.ev s₀ (σ₀.comp (eGal t₀).toRingHom) Q₀ = (gDiag t₀ : ℂ_[p]) * (c₀ : ℂ_[p])
            rw [hQ₀ev]
            exact hLw t₀
      have hadd := hasWittLen_add_layer_of_image req z (ordK k) a₀ (hgDiag_ne t₀) hIm (ih (Nat.le_of_succ_le hk_le))
      dsimp only at hadd
      have hfilt_succ : Finset.univ.filter (fun t : Fin e => t.val < k + 1) =
          insert t₀ (Finset.univ.filter (fun t : Fin e => t.val < k)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h
          by_cases htk : t.val = k
          · exact Or.inl (Fin.ext htk)
          · exact Or.inr (by omega)
        · rintro (rfl | h)
          · simp [t₀]
          · omega
      have ht0_notMem : t₀ ∉ Finset.univ.filter (fun t : Fin e => t.val < k) := by
        simp [t₀]
      have hval_eq :
          W + ∑ t ∈ Finset.univ.filter (fun t : Fin e => t.val < k),
              ((p.val : ℝ) ^ s₀)⁻¹ * (valDomainOC p).val (gDiag t) +
            ((p.val : ℝ) ^ (req.slot a₀).1)⁻¹ * (valDomainOC p).val (gDiag t₀) =
          W + ∑ t ∈ Finset.univ.filter (fun t : Fin e => t.val < k + 1),
              ((p.val : ℝ) ^ s₀)⁻¹ * (valDomainOC p).val (gDiag t) := by
        rw [hfilt_succ, Finset.sum_insert ht0_notMem]
        change W + (∑ t ∈ Finset.univ.filter (fun t : Fin e => t.val < k),
            ((p.val : ℝ) ^ s₀)⁻¹ * (valDomainOC p).val (gDiag t)) +
          ((p.val : ℝ) ^ s₀)⁻¹ * (valDomainOC p).val (gDiag t₀) = _
        ring
      have htransport : ∀ (f : ι × Gal(K/ℚ) → ℕ) (x : ℝ),
          f = ordK (k + 1) →
          x = W + ∑ t ∈ Finset.univ.filter (fun t : Fin e => t.val < k + 1),
              ((p.val : ℝ) ^ s₀)⁻¹ * (valDomainOC p).val (gDiag t) →
          HasWittLen (p := p) (K := K)
            (M := LocalTarget (req.withOrder f) ⧸
              LinearMap.range (localVolMap (req.withOrder f) z)) x →
          HasWittLen (p := p) (K := K)
            (M := LocalTarget (req.withOrder (ordK (k + 1))) ⧸
              LinearMap.range (localVolMap (req.withOrder (ordK (k + 1))) z))
            (W + ∑ t ∈ Finset.univ.filter (fun t : Fin e => t.val < k + 1),
              ((p.val : ℝ) ^ s₀)⁻¹ * (valDomainOC p).val (gDiag t)) := by
        rintro _ _ rfl rfl h; exact h
      exact htransport _ _
        (by ext ⟨i, g⟩; rw [hord_upd]; by_cases h : (i, g) = a₀ <;> simp [Function.update, h])
        hval_eq hadd
  have hfinal := hstepK e le_rfl
  have hord_e : ordK e = fun ig => st' ig.1 := by
    ext ⟨i, g⟩
    have hlt : (eGal.symm g).val < e := (eGal.symm g).isLt
    by_cases hi : i = i₀
    · subst hi; simp [ordK, st', hlt, j]
    · simp [ordK, st', hi]
  have hfilt_e : Finset.univ.filter (fun t : Fin e => t.val < e) = Finset.univ := by
    ext t; simp
  rw [hord_e, hfilt_e] at hfinal
  have hsum_val :
      ∑ t : Fin e, ((p.val : ℝ) ^ s₀)⁻¹ * (valDomainOC p).val (gDiag t) =
      (e : ℝ) * stepPivotVal F baseSys hd st i₀ hi₀ +
        ((p.val : ℝ) ^ s₀)⁻¹ * ((e : ℝ) * ((j : ℝ) + 1 / 2) * differentVal p K) := by
    have h1 : ∀ t : Fin e,
        ((p.val : ℝ) ^ s₀)⁻¹ * (valDomainOC p).val (gDiag t) =
          (p.val : ℝ) ^ (-(s₀ : ℤ)) * (-Real.log ‖L t t‖) := by
      intro t
      rw [zpow_neg, zpow_natCast]
      congr 1
      change (if gDiag t = 0 then 0 else -Real.log ‖(gDiag t : ℂ_[p])‖) = -Real.log ‖L t t‖
      rw [ite_eq_right (hgDiag_ne t)]
    simp_rw [h1]
    rw [hL_sum, hMMat_det, norm_mul, norm_pow,
      Real.log_mul (pow_ne_zero e (norm_ne_zero_iff.mpr hk₀_ne))
        (norm_ne_zero_iff.mpr (jointLayerMatrix_det_ne_zero F K s₀ j)),
      Real.log_pow, neg_add, mul_add]
    rw [jointLayerMatrix_det_val F K s₀ j]
    have hpiv : stepPivotVal F baseSys hd st i₀ hi₀ =
        (p.val : ℝ) ^ (-(s₀ : ℤ)) * (-Real.log ‖lam₀‖) := by
      unfold stepPivotVal
      rw [hk₀_piv]; rfl
    rw [hpiv, zpow_neg, zpow_natCast]
    dsimp only [e]
    ring
  rw [hsum_val, ← add_assoc] at hfinal
  exact ⟨hker_st', hfinal⟩

/-- Theorem 2 for nonnegative value-group shifts (`∀ k, shifts k ∈ ValGroup p ∧ 0 ≤ shifts k`). -/
private lemma lem_E2base_localColength_valGroup_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (σ₀ : Fontaine.Branch p K) (s q : ι → ℕ) (rowK : ι → Fin d → 𝓞 K)
    (hIndK : ∀ s₀ : ℕ, LinearIndependent ℂ_[p]
      (fun (i : {i : ι // s i = s₀}) (j : Fin d) => σ₀ (rowK i.1 j : K)))
    (hInd : (galoisEquivReq (p := p) (K := K) σ₀ s q rowK).Indep)
    {shifts : Fin d → ℝ} (hd : ∀ k, shifts k ∈ ValGroup p) (h0 : ∀ k, 0 ≤ shifts k) :
    localColength (galoisEquivReq (p := p) (K := K) σ₀ s q rowK) hInd shifts =
      (Module.finrank ℚ K : ℝ) *
        realWeightedPivotSum (fontaineModel p)
          (galoisEquivBaseSys (p := p) (K := K) σ₀ s q rowK hIndK) shifts +
      ((Module.finrank ℚ K : ℝ) * differentVal p K / 2) *
        ∑ i : ι, ((q i : ℝ) ^ 2) * ((p.val : ℝ) ^ s i)⁻¹ := by
  let F := fontaineModel p
  let req := galoisEquivReq (p := p) (K := K) σ₀ s q rowK
  let baseSys := galoisEquivBaseSys (p := p) (K := K) σ₀ s q rowK hIndK
  choose z u hz_ne hz_val hu using fun k : Fin d =>
    exists_v0_and_unit_of_valGroup_nonneg p (hd k) (h0 k)
  have hshifts_eq : shifts = fun k => (valDomainV0 p).val (z k) := funext fun k => (hz_val k).symm
  -- Induct on `N = ∑ i, st i`.
  have hind : ∀ (N : ℕ) (st : ι → ℕ), (∀ i, st i ≤ q i) → (∑ i : ι, st i) = N →
      (∀ y : Fontaine.Branch p K → Fin d → F.A,
        (fun k => ∑ ℓ : Fontaine.Branch p K,
          F.incl K ((u k : F.A) * y ℓ k) * F.basis K ℓ) ∈
          LinearMap.ker (localVolMap (req.withOrder (fun ig => st ig.1)) z) ↔
        ∀ ℓ : Fontaine.Branch p K, y ℓ ∈ kerState F baseSys hd st) ∧
      ∃ L : List ι, (∀ i, L.count i = st i) ∧
        HasWittLen (p := p) (K := K)
          (M := LocalTarget (req.withOrder (fun ig => st ig.1)) ⧸
            LinearMap.range (localVolMap (req.withOrder (fun ig => st ig.1)) z))
          ((Module.finrank ℚ K : ℝ) * weightedPivotSumFrom F baseSys hd (fun _ => 0) L +
            ((Module.finrank ℚ K : ℝ) * differentVal p K / 2) *
              ∑ i : ι, ((st i : ℝ) ^ 2) * ((p.val : ℝ) ^ s i)⁻¹) := by
    intro N
    induction N with
    | zero =>
      intro st _ hsum
      have hst0 : ∀ i, st i = 0 := fun i =>
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun j _ => Nat.zero_le (st j))
          (Finset.mem_univ i)).trans_eq hsum)
      have hst_fun : st = fun _ => 0 := funext hst0
      subst hst_fun
      refine ⟨fun y => ?_, [], fun _ => rfl, ?_⟩
      · have hsub : Subsingleton (LocalTarget (req.withOrder (fun _ => 0))) := by
          refine ⟨fun a b => funext fun ig => ?_⟩
          obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (a ig)
          obtain ⟨y', hy'⟩ := Ideal.Quotient.mk_surjective (b ig)
          rw [← hx, ← hy', Ideal.Quotient.eq, Ideal.mem_span_singleton]
          change etaSlot (req.slot ig) ^ 0 ∣ x - y'
          rw [pow_zero]
          exact one_dvd _
        constructor
        · intro _ ℓ
          rw [kerState_zero]
          trivial
        · intro _
          rw [LinearMap.mem_ker]
          exact Subsingleton.elim _ _
      · have hsub : Subsingleton (LocalTarget (req.withOrder (fun _ => 0)) ⧸
            LinearMap.range (localVolMap (req.withOrder (fun _ => 0)) z)) := by
          refine ⟨fun a b => ?_⟩
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
          obtain ⟨y', rfl⟩ := Submodule.mkQ_surjective _ b
          congr 1
          ext ig
          obtain ⟨u₁, hu₁⟩ := Ideal.Quotient.mk_surjective (x ig)
          obtain ⟨u₂, hu₂⟩ := Ideal.Quotient.mk_surjective (y' ig)
          rw [← hu₁, ← hu₂, Ideal.Quotient.eq, Ideal.mem_span_singleton]
          change etaSlot (req.slot ig) ^ 0 ∣ u₁ - u₂
          rw [pow_zero]
          exact one_dvd _
        have hzero : (Module.finrank ℚ K : ℝ) * weightedPivotSumFrom F baseSys hd (fun _ => 0) [] +
            ((Module.finrank ℚ K : ℝ) * differentVal p K / 2) *
              ∑ i : ι, (((0 : ℕ) : ℝ) ^ 2) * ((p.val : ℝ) ^ s i)⁻¹ = 0 := by
          simp [weightedPivotSumFrom]
        dsimp only
        rw [hzero]
        exact HasWittLen.subsingleton
    | succ N ih =>
      intro st hst hsum
      have hex : ∃ i₀ : ι, 0 < st i₀ := by
        by_contra hall
        push Not at hall
        have h0 : ∑ i : ι, st i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
        omega
      obtain ⟨i₀, hi₀_pos⟩ := hex
      let st_prev : ι → ℕ := Function.update st i₀ (st i₀ - 1)
      have hst_prev_le : ∀ i, st_prev i ≤ q i := fun i => by
        by_cases hi : i = i₀
        · subst hi; simp only [st_prev, Function.update_self]; have := hst i; omega
        · simp only [st_prev, Function.update_of_ne hi]; exact hst i
      have hst_prev_lt : st_prev i₀ < q i₀ := by
        simp only [st_prev, Function.update_self]; have := hst i₀; omega
      have hsum_prev : ∑ i : ι, st_prev i = N := by
        have h1 := (Finset.add_sum_erase Finset.univ st (Finset.mem_univ i₀)).symm
        have h2 := (Finset.add_sum_erase Finset.univ st_prev (Finset.mem_univ i₀)).symm
        have hrest : ∑ i ∈ Finset.univ.erase i₀, st_prev i = ∑ i ∈ Finset.univ.erase i₀, st i :=
          Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
        rw [hrest] at h2
        have hp : st_prev i₀ = st i₀ - 1 := Function.update_self i₀ _ st
        omega
      have hupd : Function.update st_prev i₀ (st_prev i₀ + 1) = st := by
        ext i
        by_cases hi : i = i₀
        · subst hi; simp only [st_prev, Function.update_self]; omega
        · simp only [st_prev, Function.update_of_ne hi]
      obtain ⟨hker_prev, L_prev, hL_prev_cnt, hW_prev⟩ := ih st_prev hst_prev_le hsum_prev
      obtain ⟨hker_next, hW_next⟩ :=
        lem_E2base_step σ₀ s q rowK hIndK hd z u hu st_prev hst_prev_le i₀ hst_prev_lt hker_prev hW_prev
      rw [hupd] at hker_next hW_next
      refine ⟨hker_next, L_prev ++ [i₀], fun i => ?_, ?_⟩
      · rw [List.count_append, hL_prev_cnt i]
        by_cases hi : i = i₀
        · subst hi; simp only [st_prev, Function.update_self, List.count_cons_self, List.count_nil]; omega
        · simp only [st_prev, Function.update_of_ne hi, List.count_cons_of_ne (Ne.symm hi),
            List.count_nil, add_zero]
      · have hL_valid : ∀ i, 0 + (L_prev ++ [i₀]).count i ≤ (baseSys.rows i).order := fun i => by
          rw [zero_add, List.count_append, hL_prev_cnt i]
          by_cases hi : i = i₀
          · subst hi; simp only [st_prev, Function.update_self, List.count_cons_self, List.count_nil]
            change st i - 1 + 1 ≤ q i; have := hst i; omega
          · simp only [st_prev, Function.update_of_ne hi, List.count_cons_of_ne (Ne.symm hi),
              List.count_nil, add_zero]
            exact hst i
        have hwp_app :
            weightedPivotSumFrom F baseSys hd (fun _ => 0) (L_prev ++ [i₀]) =
              weightedPivotSumFrom F baseSys hd (fun _ => 0) L_prev +
              stepPivotVal F baseSys hd st_prev i₀ hst_prev_lt := by
          rw [← realWeightedPivotSumFrom_valGroup F baseSys (fun _ => 0) (L_prev ++ [i₀]) hL_valid hd,
            realWeightedPivotSum_append F baseSys (fun _ => 0) L_prev [i₀] hL_valid shifts,
            realWeightedPivotSumFrom_valGroup F baseSys (fun _ => 0) L_prev (fun i => by
              have := hL_valid i; rw [List.count_append] at this; omega) hd,
            realWeightedPivotSumFrom_valGroup F baseSys (fun i => 0 + L_prev.count i) [i₀] (fun i => by
              have := hL_valid i; rw [List.count_append] at this; omega) hd]
          congr 1
          have hst_eq : (fun i => 0 + L_prev.count i) = st_prev := funext fun i => by
            rw [zero_add, hL_prev_cnt i]
          rw [hst_eq]
          have hlt_ord : st_prev i₀ < (baseSys.rows i₀).order := hst_prev_lt
          simp only [weightedPivotSumFrom, dite_eq_left hlt_ord, add_zero, stepPivotVal]
        have hsum_sq :
            ∑ i : ι, ((st i : ℝ) ^ 2) * ((p.val : ℝ) ^ s i)⁻¹ =
            (∑ i : ι, ((st_prev i : ℝ) ^ 2) * ((p.val : ℝ) ^ s i)⁻¹) +
              (2 * (st_prev i₀ : ℝ) + 1) * ((p.val : ℝ) ^ s i₀)⁻¹ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase Finset.univ (fun i => ((st_prev i : ℝ) ^ 2) * ((p.val : ℝ) ^ s i)⁻¹)
              (Finset.mem_univ i₀)]
          have hrest : ∑ i ∈ Finset.univ.erase i₀, ((st i : ℝ) ^ 2) * ((p.val : ℝ) ^ s i)⁻¹ =
              ∑ i ∈ Finset.univ.erase i₀, ((st_prev i : ℝ) ^ 2) * ((p.val : ℝ) ^ s i)⁻¹ :=
            Finset.sum_congr rfl fun i hi => by
              rw [show st_prev i = st i from Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _]
          rw [hrest]
          have hst_i₀ : (st i₀ : ℝ) = (st_prev i₀ : ℝ) + 1 := by
            have h1 : st i₀ = st_prev i₀ + 1 := by simp only [st_prev, Function.update_self]; omega
            exact_mod_cast h1
          rw [hst_i₀]; ring
        convert hW_next using 1
        rw [hwp_app, hsum_sq]
        ring
  obtain ⟨_, Lq, hLq_cnt, hW_q⟩ := hind (∑ i : ι, q i) q (fun _ => le_rfl) rfl
  have hreq_eq : req.withOrder (fun ig => q ig.1) = req := rfl
  rw [hreq_eq] at hW_q
  have hwp_total : weightedPivotSumFrom F baseSys hd (fun _ => 0) Lq =
      realWeightedPivotSum F baseSys shifts := by
    rw [← realWeightedPivotSum_eq_of_count F baseSys Lq hLq_cnt shifts,
      realWeightedPivotSumFrom_valGroup F baseSys (fun _ => 0) Lq
        (fun i => by rw [zero_add, hLq_cnt i]) hd]
  rw [hshifts_eq, localColength_val req hInd z hz_ne,
    localColengthVal_eq_of_hasWittLen req hInd z hz_ne hW_q, hwp_total, ← hshifts_eq]

/-- **Theorem 2a (`lem_E2base_localColength_branch`)**: Base change from `SCoef p K` to
`(fontaineModel p).A` for any reference branch `σ₀ : Fontaine.Branch p K` and ALL signed real
shifts `shifts : Fin d → ℝ` (`spectral-main.tex` Lemma `lem:E2base` / eq. `E2:base`). -/
theorem lem_E2base_localColength_branch {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (σ₀ : Fontaine.Branch p K) (s q : ι → ℕ) (rowK : ι → Fin d → 𝓞 K)
    (hIndK : ∀ s₀ : ℕ, LinearIndependent ℂ_[p]
      (fun (i : {i : ι // s i = s₀}) (j : Fin d) => σ₀ (rowK i.1 j : K)))
    (hInd : (galoisEquivReq (p := p) (K := K) σ₀ s q rowK).Indep)
    (shifts : Fin d → ℝ) :
    localColength (galoisEquivReq (p := p) (K := K) σ₀ s q rowK) hInd shifts =
      (Module.finrank ℚ K : ℝ) *
        realWeightedPivotSum (fontaineModel p)
          (galoisEquivBaseSys (p := p) (K := K) σ₀ s q rowK hIndK) shifts +
      ((Module.finrank ℚ K : ℝ) * differentVal p K / 2) *
        ∑ i : ι, ((q i : ℝ) ^ 2) * ((p.val : ℝ) ^ s i)⁻¹ := by
  let F := fontaineModel p
  let req := galoisEquivReq (p := p) (K := K) σ₀ s q rowK
  let baseSys := galoisEquivBaseSys (p := p) (K := K) σ₀ s q rowK hIndK
  let Cdiff : ℝ := ((Module.finrank ℚ K : ℝ) * differentVal p K / 2) *
    ∑ i : ι, ((q i : ℝ) ^ 2) * ((p.val : ℝ) ^ s i)⁻¹
  let LHS : (Fin d → ℝ) → ℝ := fun x => localColength req hInd x
  let RHS : (Fin d → ℝ) → ℝ := fun x => (Module.finrank ℚ K : ℝ) * realWeightedPivotSum F baseSys x + Cdiff
  change LHS shifts = RHS shifts
  -- Step 1: Continuity of `LHS` and `RHS`, proving equality on all strictly positive shifts.
  have hLHS_cont : Continuous LHS := by
    rw [Metric.continuous_iff]
    intro x ε hε
    let K_lip : ℝ := (totalOrder req : ℝ) + 1
    have hK_pos : 0 < K_lip := by positivity
    refine ⟨ε / K_lip, div_pos hε hK_pos, fun y hy => ?_⟩
    rw [Real.dist_eq]
    have hbound : ∀ k : Fin d, |y k - x k| ≤ dist y x := fun k => by
      rw [← Real.dist_eq]; exact dist_le_pi_dist y x k
    have hlip := localColength_lipschitz req hInd y x hbound
    have hmul : (totalOrder req : ℝ) * dist y x < (totalOrder req : ℝ) * (ε / K_lip) ∨
        (totalOrder req : ℝ) = 0 := by
      rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) (totalOrder req)) with h0 | hpos
      · exact Or.inr h0.symm
      · exact Or.inl (mul_lt_mul_of_pos_left hy hpos)
    rcases hmul with hlt | h0
    · refine hlip.trans_lt (hlt.trans_le ?_)
      rw [mul_div_assoc', div_le_iff₀ hK_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) (totalOrder req)]
    · rw [h0, zero_mul] at hlip
      linarith
  have hRHS_cont : Continuous RHS :=
    (continuous_const.mul (realWeightedPivotSum_continuous F baseSys)).add continuous_const
  have hpos_eq : ∀ x : Fin d → ℝ, (∀ k, 0 < x k) → LHS x = RHS x := by
    intro x hx
    apply eq_of_forall_dist_le
    intro ε hε
    have hdiff_cont : Continuous (fun y => LHS y - RHS y) := hLHS_cont.sub hRHS_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuous_iff.mp hdiff_cont x ε hε)
    have happrox : ∀ k : Fin d, ∃ qk ∈ ValGroup p, max 0 (x k - δ / 2) < qk ∧ qk < x k :=
      fun k => exists_valGroup_between p (max_lt (hx k) (by linarith))
    choose qv hqv hq_lo hq_hi using happrox
    have hq_nn : ∀ k, 0 ≤ qv k := fun k => (le_max_left 0 _).trans (hq_lo k).le
    have hdist_q : dist qv x < δ := by
      rw [dist_pi_lt_iff hδ_pos]
      intro k
      rw [Real.dist_eq, abs_lt]
      have h1 : x k - δ / 2 < qv k := (le_max_right 0 _).trans_lt (hq_lo k)
      constructor <;> linarith [hq_hi k]
    have hval_eq : LHS qv - RHS qv = 0 :=
      sub_eq_zero.mpr (lem_E2base_localColength_valGroup_nonneg σ₀ s q rowK hIndK hInd hqv hq_nn)
    have hclose := hδ qv hdist_q
    rw [hval_eq, Real.dist_eq, zero_sub, abs_neg] at hclose
    rw [Real.dist_eq]
    exact hclose.le
  -- Step 2: Reduce arbitrary `shifts` to `shifts + c > 0` via the common-shift rule.
  let c : ℝ := (∑ k : Fin d, |shifts k|) + 1
  have hc_pos : ∀ k : Fin d, 0 < shifts k + c := fun k => by
    have h1 : -shifts k ≤ |shifts k| := neg_le_abs (shifts k)
    have h2 : |shifts k| ≤ ∑ j : Fin d, |shifts j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (shifts j)) (Finset.mem_univ k)
    linarith
  have hord_eq : (totalOrder req : ℝ) = (Module.finrank ℚ K : ℝ) * (baseSys.canonOrder.length : ℝ) := by
    have hlen : baseSys.canonOrder.length = ∑ i : ι, q i := by
      have h1 : ∑ i : ι, baseSys.canonOrder.count i = baseSys.canonOrder.length := by
        have := List.sum_toFinset_count_eq_length baseSys.canonOrder
        rw [← this]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        rw [List.mem_toFinset] at hi
        exact List.count_eq_zero.mpr hi
      rw [← h1]
      exact Finset.sum_congr rfl fun i _ => PivotSystem.canonOrder_count F baseSys i
    have htot : totalOrder req = Module.finrank ℚ K * ∑ i : ι, q i := by
      unfold totalOrder
      change ∑ ig : ι × Gal(K/ℚ), q ig.1 = _
      rw [Fintype.sum_prod_type_right]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    rw [htot, hlen]; push_cast; rfl
  have hshift_eq := hpos_eq (fun k => shifts k + c) hc_pos
  have hLHS_sh : LHS (fun k => shifts k + c) = LHS shifts + (totalOrder req : ℝ) * c :=
    localColength_add_common req hInd shifts c
  have hRHS_sh : RHS (fun k => shifts k + c) =
      RHS shifts + (Module.finrank ℚ K : ℝ) * ((baseSys.canonOrder.length : ℝ) * c) := by
    dsimp only [RHS]
    conv_lhs => rw [realWeightedPivotSum]
    rw [realWeightedPivotSumFrom_add_const F baseSys (fun _ => 0)
      baseSys.canonOrder (fun i => by rw [zero_add, PivotSystem.canonOrder_count F baseSys i]) shifts c]
    change (Module.finrank ℚ K : ℝ) *
        (realWeightedPivotSum F baseSys shifts + (baseSys.canonOrder.length : ℝ) * c) + Cdiff = _
    ring
  rw [hLHS_sh, hRHS_sh, hord_eq] at hshift_eq
  linarith

/-- **Theorem 2 (`lem_E2base_localColength`)**: Base change from `SCoef v.resPrime K` to
`(fontaineModel v.resPrime).A` at any finite place `v : FinPlace K` with Galois slots
`(s i, Jets.emb v g⁻¹)` (`spectral-main.tex` Lemma `lem:E2base` / eq. `E2:base`). -/
theorem lem_E2base_localColength {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (v : FinPlace K) (s q : ι → ℕ) (rowK : ι → Fin d → 𝓞 K)
    (hIndK : ∀ s₀ : ℕ, LinearIndependent ℂ_[v.resPrime]
      (fun (i : {i : ι // s i = s₀}) (j : Fin d) =>
        ((algebraMap _ _).comp v.embedding : K →+* ℂ_[v.resPrime]) (rowK i.1 j : K)))
    (req : LocalReq v.resPrime K (ι × Gal(K/ℚ)) d)
    (hslot : ∀ ig, req.slot ig = (s ig.1, Jets.emb v ig.2⁻¹))
    (hrow : ∀ ig j, req.row ig j = (fontaineModel v.resPrime).const K (ig.2⁻¹ • rowK ig.1 j))
    (horder : ∀ ig, req.order ig = q ig.1)
    (hInd : req.Indep)
    (shifts : Fin d → ℝ) :
    localColength req hInd shifts =
      (Module.finrank ℚ K : ℝ) *
        realWeightedPivotSum (fontaineModel v.resPrime)
          (galoisEquivBaseSys (p := v.resPrime) (K := K)
            ((algebraMap _ _).comp v.embedding) s q rowK hIndK) shifts +
      ((Module.finrank ℚ K : ℝ) * differentVal v.resPrime K / 2) *
        ∑ i : ι, ((q i : ℝ) ^ 2) * ((v.resPrime.val : ℝ) ^ s i)⁻¹ := by
  let emb_v : Fontaine.Branch v.resPrime K := (algebraMap _ _).comp v.embedding
  have hreq_eq : req = galoisEquivReq (p := v.resPrime) (K := K) emb_v s q rowK := by
    cases req with | mk sl ro or =>
    dsimp only at hslot hrow horder
    congr 1
    · funext ⟨i, g⟩
      rw [hslot (i, g)]
      refine Prod.ext rfl ?_
      ext x
      change (algebraMap _ _) (v.embedding ((g⁻¹)⁻¹ x)) = (algebraMap _ _) (v.embedding (g x))
      rw [inv_inv]
    · funext ig j; exact hrow ig j
    · funext ig; exact horder ig
  subst hreq_eq
  exact lem_E2base_localColength_branch emb_v s q rowK hIndK hInd shifts

end GaloisBaseChange

end BaseChangeLocalColength

/-! ## Section 3 · Symmetric Power Volume Formula in Even Degree (`lem_E2sym_pivotSum`) -/

section SymPowerVolume

/-! ### 3.1. Pairwise base-slot contact sums & `ShortRows.symMatrix` / `SymPower.symPowMat` bridge -/

/-- Pairwise base-slot contact sum over `s : ι → ℤ`:
`∑_i ∑_{s j < s i} f(i) f(j) contactR p (s j) (s i)`. -/
def slotPairContactAZ (p : Nat.Primes) {ι : Type*} [Fintype ι] (s : ι → ℤ) (f : ι → ℕ) : ℝ :=
  ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j => s j < s i),
    (f i : ℝ) * (f j : ℝ) * contactR p (s j) (s i)

/-- Pairwise base-slot contact sum over `s : ι → ℕ`:
`∑_i ∑_{s j < s i} f(i) f(j) contactR p (s j) (s i)`. -/
def slotPairContactA (p : Nat.Primes) {ι : Type*} [Fintype ι] (s : ι → ℕ) (f : ι → ℕ) : ℝ :=
  ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j => s j < s i),
    (f i : ℝ) * (f j : ℝ) * contactR p (s j : ℤ) (s i : ℤ)

lemma slotPairContactA_eq_AZ (p : Nat.Primes) {ι : Type*} [Fintype ι] (s : ι → ℕ) (f : ι → ℕ) :
    slotPairContactA p s f = slotPairContactAZ p (fun i => (s i : ℤ)) f := by
  unfold slotPairContactA slotPairContactAZ
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfilt : Finset.univ.filter (fun j : ι => s j < s i) =
      Finset.univ.filter (fun j : ι => (s j : ℤ) < (s i : ℤ)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Int.ofNat_lt]
  rw [hfilt]

lemma slotPairContactAZ_zero (p : Nat.Primes) {ι : Type*} [Fintype ι] (s : ι → ℤ) :
    slotPairContactAZ p s (fun _ => 0) = 0 := by
  simp [slotPairContactAZ]

lemma slotPairContactAZ_scale (p : Nat.Primes) {ι : Type*} [Fintype ι] (s : ι → ℤ)
    (c : ℕ) (f : ι → ℕ) :
    slotPairContactAZ p s (fun i => c * f i) = (c : ℝ) ^ 2 * slotPairContactAZ p s f := by
  unfold slotPairContactAZ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

lemma two_mul_slotPairContactAZ (p : Nat.Primes) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℤ) (hs : Function.Injective s) (f : ι → ℕ) :
    2 * slotPairContactAZ p s f =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (f i : ℝ) * (f j : ℝ) * contactR p (s i) (s j) := by
  let g : ι → ι → ℝ := fun i j => (f i : ℝ) * (f j : ℝ) * contactR p (s i) (s j)
  have hg_symm : ∀ i j, g i j = g j i := fun i j => by
    dsimp only [g]; rw [contactR_symm]; ring
  have hL : slotPairContactAZ p s f =
      ∑ i : ι, ∑ j : ι, if s j < s i then g i j else 0 := by
    unfold slotPairContactAZ
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · dsimp only [g]; rw [contactR_symm]
    · rfl
  have hU : slotPairContactAZ p s f =
      ∑ i : ι, ∑ j : ι, if s i < s j then g i j else 0 := by
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact hg_symm j i
    · rfl
  have hsum : 2 * slotPairContactAZ p s f =
      ∑ i : ι, ∑ j : ι, ((if s j < s i then g i j else 0) + (if s i < s j then g i j else 0)) := by
    rw [two_mul]
    conv_lhs => arg 1; rw [hL]
    conv_lhs => arg 2; rw [hU]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfilt : ∑ j ∈ Finset.univ.erase i, g i j = ∑ j : ι, if j ≠ i then g i j else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp [Finset.mem_erase]
  rw [hfilt]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · subst hji; simp
  · have hsne : s j ≠ s i := fun h => hji (hs h)
    rcases lt_or_gt_of_ne hsne with hlt | hgt
    · simp [hji, hlt, not_lt.mpr hlt.le]
    · simp [hji, hgt, not_lt.mpr hgt.le]

lemma slotPairContactAZ_update_succ (p : Nat.Primes) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℤ) (hs : Function.Injective s) (f : ι → ℕ) (i₀ : ι) :
    slotPairContactAZ p s (Function.update f i₀ (f i₀ + 1)) =
      slotPairContactAZ p s f +
        ∑ j ∈ Finset.univ.erase i₀, (f j : ℝ) * contactR p (s i₀) (s j) := by
  let f' := Function.update f i₀ (f i₀ + 1)
  have hdiff : 2 * slotPairContactAZ p s f' - 2 * slotPairContactAZ p s f =
      2 * ∑ j ∈ Finset.univ.erase i₀, (f j : ℝ) * contactR p (s i₀) (s j) := by
    rw [two_mul_slotPairContactAZ p s hs f', two_mul_slotPairContactAZ p s hs f]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ (fun i => ∑ j ∈ Finset.univ.erase i,
        (f i : ℝ) * (f j : ℝ) * contactR p (s i) (s j)) (Finset.mem_univ i₀)]
    have hfirst :
        (∑ j ∈ Finset.univ.erase i₀, (f' i₀ : ℝ) * (f' j : ℝ) * contactR p (s i₀) (s j)) -
        (∑ j ∈ Finset.univ.erase i₀, (f i₀ : ℝ) * (f j : ℝ) * contactR p (s i₀) (s j)) =
        ∑ j ∈ Finset.univ.erase i₀, (f j : ℝ) * contactR p (s i₀) (s j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      simp only [f', Function.update_self, Function.update_of_ne hne]
      push_cast; ring
    have hrest :
        (∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.univ.erase i,
          (f' i : ℝ) * (f' j : ℝ) * contactR p (s i) (s j)) -
        (∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.univ.erase i,
          (f i : ℝ) * (f j : ℝ) * contactR p (s i) (s j)) =
        ∑ i ∈ Finset.univ.erase i₀, (f i : ℝ) * contactR p (s i₀) (s i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hi0_mem : i₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₀⟩
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
      · simp only [f', Function.update_self, Function.update_of_ne hne, contactR_symm p (s i) (s i₀)]
        push_cast; ring
      · intro j _ hji0
        simp only [f', Function.update_of_ne hne, Function.update_of_ne hji0, sub_self]
      · intro h; exact (h hi0_mem).elim
    linarith
  linarith

/-- Exact `Fin.rev` correspondence between `ShortRows.symMatrix` and `SymPower.symPowMat`:
`symMatrix n M k j = symPowMat n M (Fin.rev k) (Fin.rev j)`. -/
lemma symMatrix_eq_symPowMat_rev {E : Type} [Field E] (n : ℕ)
    (M : Matrix (Fin 2) (Fin 2) E) (k j : Fin (n + 1)) :
    symMatrix n M k j = symPowMat n M (Fin.rev k) (Fin.rev j) := by
  rw [symPowMat_eq_sum]
  unfold symMatrix
  have hk_le : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  have hj_le : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
  have hrev_k : (Fin.rev k).val = n - k.val := by rw [Fin.val_rev]; omega
  have hrev_k' : n - (n - k.val) = k.val := by omega
  have hrev_j : (Fin.rev j).val = n - j.val := by rw [Fin.val_rev]; omega
  rw [hrev_k, hrev_k', hrev_j]
  symm
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr_le : r ≤ n - k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_le : s ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hsub1 : n - k.val + 1 - 1 - r = n - k.val - r := by omega
  have hsub2 : k.val + 1 - 1 - s = k.val - s := by omega
  rw [hsub1, hsub2]
  have hiff : (n - k.val - r) + (k.val - s) = n - j.val ↔ r + s = j.val := by omega
  refine if_congr hiff ?_ rfl
  have he1 : n - k.val - (n - k.val - r) = r := by omega
  have he2 : k.val - (k.val - s) = s := by omega
  rw [he1, he2, Nat.choose_symm hr_le, Nat.choose_symm hs_le]

/-! ### 3.2. General `PivotSystem` invariance: reduction/reindexing, row unit scaling, order-0 filtering -/

private lemma redH_shiftUnit {p : Nat.Primes} (F : Fontaine p) {d : ℝ} (hd : d ∈ ValGroup p)
    (s : ℤ) {b₁ b₂ : ℕ} (hb₁ : 1 ≤ b₁) (hle : b₁ ≤ b₂) :
    redH F s hle (shiftUnit F hd s (hb₁.trans hle) : H F s b₂) =
      (shiftUnit F hd s hb₁ : H F s b₁) := by
  have hu : IsUnit (ofAH F s b₁ (valGroupPair F hd).2) :=
    isUnit_ofAH_T F s hb₁ (valGroupPair_snd_mem F hd) (valGroupPair_snd_ne F hd)
  apply hu.mul_right_cancel
  have h1 := congrArg (redH F s hle) (shiftUnit_mul_snd F hd s (hb₁.trans hle))
  rw [map_mul] at h1
  change redH F s hle (shiftUnit F hd s (hb₁.trans hle) : H F s b₂) *
      ofAH F s b₁ (valGroupPair F hd).2 = ofAH F s b₁ (valGroupPair F hd).1 at h1
  rw [h1, shiftUnit_mul_snd F hd s hb₁]

private lemma layerEval_redH {p : Nat.Primes} (F : Fontaine p) (s : ℤ) {b₁ b₂ j : ℕ}
    (hjb₁ : j < b₁) (hle : b₁ ≤ b₂) (z : H F s b₂) :
    layerEval F s hjb₁ (redH F s hle z) = layerEval F s (lt_of_lt_of_le hjb₁ hle) z := by
  by_cases h0 : redH F s (lt_of_lt_of_le hjb₁ hle).le z = 0
  · obtain ⟨w, rfl⟩ := (redH_eq_zero_iff_exists_xi_pow F s (lt_of_lt_of_le hjb₁ hle).le z).mp h0
    rw [redH_mkH, layerEval_mk_xi_pow, layerEval_mk_xi_pow]
  · have h0' : redH F s hjb₁.le (redH F s hle z) ≠ 0 := by
      rwa [redH_redH]
    have hnot1 : ¬ ∃ w : Ainvp F, redH F s hle z = mkH F s b₁ (toAinvp F (ξZ F s) ^ j * w) :=
      fun hex => h0' ((redH_eq_zero_iff_exists_xi_pow F s hjb₁.le _).mpr hex)
    have hnot2 : ¬ ∃ w : Ainvp F, z = mkH F s b₂ (toAinvp F (ξZ F s) ^ j * w) :=
      fun hex => h0 ((redH_eq_zero_iff_exists_xi_pow F s (lt_of_lt_of_le hjb₁ hle).le _).mpr hex)
    rw [layerEval, dite_eq_right hnot1, layerEval, dite_eq_right hnot2]

/-- Invariance of `realWeightedPivotSum` under simultaneous row-index equivalence `eι`,
column permutation `ec`, and thickness reduction `redH` (`(sys₁.rows i).thick ≤ (sys₂.rows (eι i)).thick`). -/
lemma realWeightedPivotSum_of_redH {p : Nat.Primes} (F : Fontaine p) {r : ℕ}
    (sys₁ sys₂ : PivotSystem F r)
    (eι : sys₁.ι ≃ sys₂.ι) (ec : Fin r ≃ Fin r)
    (hslot : ∀ i : sys₁.ι, (sys₂.rows (eι i)).slot = (sys₁.rows i).slot)
    (hord : ∀ i : sys₁.ι, (sys₂.rows (eι i)).order = (sys₁.rows i).order)
    (hthick : ∀ i : sys₁.ι, (sys₁.rows i).thick ≤ (sys₂.rows (eι i)).thick)
    (hrow : ∀ (i : sys₁.ι) (k : Fin r),
      redH F (sys₁.rows i).slot (hthick i)
        ((hslot i ▸ (sys₂.rows (eι i)).row (ec k) : H F (sys₁.rows i).slot (sys₂.rows (eι i)).thick)) =
        (sys₁.rows i).row k)
    (d₂ : Fin r → ℝ) :
    realWeightedPivotSum F sys₂ d₂ = realWeightedPivotSum F sys₁ (d₂ ∘ ec) := by
  have hval : ∀ (q₂ : Fin r → ℝ) (hq₂ : ∀ k, q₂ k ∈ ValGroup p),
      realWeightedPivotSum F sys₂ q₂ = realWeightedPivotSum F sys₁ (q₂ ∘ ec) := by
    intro q₂ hq₂
    let q₁ : Fin r → ℝ := q₂ ∘ ec
    have hq₁ : ∀ k, q₁ k ∈ ValGroup p := fun k => hq₂ (ec k)
    let Ψ : (Fin r → F.A) → (Fin r → F.A) := fun c k => c (ec.symm k)
    have heval : ∀ (i : sys₁.ι) (c : Fin r → F.A),
        redH F (sys₁.rows i).slot (hthick i)
          (hslot i ▸ evalRow F (sys₂.rows (eι i)) hq₂ (Ψ c)) =
          evalRow F (sys₁.rows i) hq₁ c := by
      intro i c
      -- Transport across `hslot i`.
      have htrans : ∀ (R₂ : RowSpec F r) (hs : R₂.slot = (sys₁.rows i).slot)
          (ht : (sys₁.rows i).thick ≤ R₂.thick)
          (hr : ∀ k, redH F (sys₁.rows i).slot ht (hs ▸ R₂.row (ec k)) = (sys₁.rows i).row k),
          redH F (sys₁.rows i).slot ht (hs ▸ evalRow F R₂ hq₂ (Ψ c)) =
            evalRow F (sys₁.rows i) hq₁ c := by
        rintro ⟨s₂, b₂, hb₂, row₂, ord₂, hord₂⟩ hs ht hr
        dsimp only at hs ht hr
        subst hs
        dsimp only at hr
        let s₁ := (sys₁.rows i).slot
        change redH F s₁ ht (evalRow F ⟨s₁, b₂, hb₂, row₂, ord₂, hord₂⟩ hq₂ (Ψ c)) =
          evalRow F (sys₁.rows i) hq₁ c
        simp only [evalRow, map_sum, map_mul]
        rw [← ec.sum_comp]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 := hr k
        have h2 := redH_shiftUnit F (hq₁ k) s₁ (sys₁.rows i).thick_pos ht
        change redH F s₁ ht (row₂ (ec k)) *
            redH F s₁ ht (shiftUnit F (hq₂ (ec k)) s₁ hb₂ : H F s₁ b₂) *
            ofAH F s₁ (sys₁.rows i).thick (Ψ c (ec k)) =
          (sys₁.rows i).row k * (shiftUnit F (hq₁ k) s₁ (sys₁.rows i).thick_pos : H F s₁ _) *
            ofAH F s₁ (sys₁.rows i).thick (c k)
        rw [h1, h2]
        simp only [Ψ, Equiv.symm_apply_apply]
      exact htrans (sys₂.rows (eι i)) (hslot i) (hthick i) (hrow i)
    have hker : ∀ (st₁ : sys₁.ι → ℕ) (hst₁ : ∀ i, st₁ i ≤ (sys₁.rows i).order) (c : Fin r → F.A),
        c ∈ kerState F sys₁ hq₁ st₁ ↔ Ψ c ∈ kerState F sys₂ hq₂ (st₁ ∘ eι.symm) := by
      intro st₁ hst₁ c
      constructor
      · intro hc j
        obtain ⟨i, rfl⟩ := eι.surjective j
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
        have htr : ∀ (R₂ : RowSpec F r) (hs : R₂.slot = (sys₁.rows i).slot)
            (ht : (sys₁.rows i).thick ≤ R₂.thick)
            (he : redH F (sys₁.rows i).slot ht (hs ▸ evalRow F R₂ hq₂ (Ψ c)) =
              evalRow F (sys₁.rows i) hq₁ c),
            ofAH F R₂.slot R₂.thick (ξZ F R₂.slot) ^ st₁ i ∣ evalRow F R₂ hq₂ (Ψ c) := by
          rintro ⟨s₂, b₂, hb₂, row₂, ord₂, hord₂⟩ hs ht he
          dsimp only at hs ht he
          subst hs
          dsimp only at he
          let s₁ := (sys₁.rows i).slot
          have hle1 : st₁ i ≤ (sys₁.rows i).thick := (hst₁ i).trans (sys₁.rows i).order_le
          have hle2 : st₁ i ≤ b₂ := hle1.trans ht
          rw [← redH_eq_zero_iff_dvd F s₁ hle2, ← redH_redH F s₁ hle1 ht, he,
            redH_eq_zero_iff_dvd F s₁ hle1]
          exact hc i
        exact htr (sys₂.rows (eι i)) (hslot i) (hthick i) (heval i c)
      · intro hc i
        have hci := hc (eι i)
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at hci
        have htr : ∀ (R₂ : RowSpec F r) (hs : R₂.slot = (sys₁.rows i).slot)
            (ht : (sys₁.rows i).thick ≤ R₂.thick)
            (he : redH F (sys₁.rows i).slot ht (hs ▸ evalRow F R₂ hq₂ (Ψ c)) =
              evalRow F (sys₁.rows i) hq₁ c)
            (hdvd : ofAH F R₂.slot R₂.thick (ξZ F R₂.slot) ^ st₁ i ∣ evalRow F R₂ hq₂ (Ψ c)),
            ofAH F (sys₁.rows i).slot (sys₁.rows i).thick (ξZ F (sys₁.rows i).slot) ^ st₁ i ∣
              evalRow F (sys₁.rows i) hq₁ c := by
          rintro ⟨s₂, b₂, hb₂, row₂, ord₂, hord₂⟩ hs ht he hdvd
          dsimp only at hs ht he hdvd
          subst hs
          dsimp only at he hdvd
          let s₁ := (sys₁.rows i).slot
          have hle1 : st₁ i ≤ (sys₁.rows i).thick := (hst₁ i).trans (sys₁.rows i).order_le
          have hle2 : st₁ i ≤ b₂ := hle1.trans ht
          rw [← redH_eq_zero_iff_dvd F s₁ hle1, ← he, redH_redH F s₁ hle1 ht,
            redH_eq_zero_iff_dvd F s₁ hle2]
          exact hdvd
        exact htr (sys₂.rows (eι i)) (hslot i) (hthick i) (heval i c) hci
    have hlayer : ∀ (st₁ : sys₁.ι → ℕ) (i : sys₁.ι)
        (hi₁ : st₁ i < (sys₁.rows i).order)
        (hi₂ : (st₁ ∘ eι.symm) (eι i) < (sys₂.rows (eι i)).order) (c : Fin r → F.A),
        (layerMap F sys₂ hq₂ (st₁ ∘ eι.symm) (eι i) hi₂).toFun (Ψ c) =
          (layerMap F sys₁ hq₁ st₁ i hi₁).toFun c := by
      intro st₁ i hi₁ hi₂ c
      have htr : ∀ (R₂ : RowSpec F r) (hs : R₂.slot = (sys₁.rows i).slot)
          (ht : (sys₁.rows i).thick ≤ R₂.thick)
          (he : redH F (sys₁.rows i).slot ht (hs ▸ evalRow F R₂ hq₂ (Ψ c)) =
            evalRow F (sys₁.rows i) hq₁ c)
          (j₂ : ℕ) (hj₂ : j₂ = st₁ i) (hlt₂ : j₂ < R₂.thick),
          layerEval F R₂.slot hlt₂ (evalRow F R₂ hq₂ (Ψ c)) =
            layerEval F (sys₁.rows i).slot (lt_of_lt_of_le hi₁ (sys₁.rows i).order_le)
              (evalRow F (sys₁.rows i) hq₁ c) := by
        rintro ⟨s₂, b₂, hb₂, row₂, ord₂, hord₂⟩ hs ht he j₂ hj₂ hlt₂
        dsimp only at hs ht he
        subst hs; subst hj₂
        dsimp only at he
        rw [← he, layerEval_redH F (sys₁.rows i).slot (lt_of_lt_of_le hi₁ (sys₁.rows i).order_le) ht]
      exact htr (sys₂.rows (eι i)) (hslot i) (hthick i) (heval i c)
        ((st₁ ∘ eι.symm) (eι i)) (by simp) (lt_of_lt_of_le hi₂ (sys₂.rows (eι i)).order_le)
    have hstep_eq : ∀ (st₁ : sys₁.ι → ℕ) (hst₁ : ∀ j, st₁ j ≤ (sys₁.rows j).order)
        (i : sys₁.ι) (hi₁ : st₁ i < (sys₁.rows i).order)
        (hi₂ : (st₁ ∘ eι.symm) (eι i) < (sys₂.rows (eι i)).order),
        (layerMap F sys₂ hq₂ (st₁ ∘ eι.symm) (eι i) hi₂).pivotVal =
          (layerMap F sys₁ hq₁ st₁ i hi₁).pivotVal := by
      intro st₁ hst₁ i hi₁ hi₂
      have hset :
          (fun c => ‖(layerMap F sys₂ hq₂ (st₁ ∘ eι.symm) (eι i) hi₂).toFun c‖) ''
            (kerState F sys₂ hq₂ (st₁ ∘ eι.symm) : Set (Fin r → F.A)) =
          (fun c => ‖(layerMap F sys₁ hq₁ st₁ i hi₁).toFun c‖) ''
            (kerState F sys₁ hq₁ st₁ : Set (Fin r → F.A)) := by
        ext x
        constructor
        · rintro ⟨c₂, hc₂, rfl⟩
          have hΨ : Ψ (fun k => c₂ (ec k)) = c₂ := funext fun k => by simp [Ψ]
          refine ⟨fun k => c₂ (ec k), ?_, ?_⟩
          · change (fun k => c₂ (ec k)) ∈ kerState F sys₁ hq₁ st₁
            rw [hker st₁ hst₁, hΨ]; exact hc₂
          · dsimp only
            rw [← hlayer st₁ i hi₁ hi₂, hΨ]
        · rintro ⟨c₁, hc₁, rfl⟩
          exact ⟨Ψ c₁, (hker st₁ hst₁ c₁).mp hc₁, congrArg norm (hlayer st₁ i hi₁ hi₂ c₁)⟩
      unfold SemilinOn.pivotVal SemilinOn.maxNorm
      rw [hset]
    have hlist : ∀ (L : List sys₁.ι) (st₁ : sys₁.ι → ℕ),
        (∀ j, st₁ j + L.count j ≤ (sys₁.rows j).order) →
        weightedPivotSumFrom F sys₂ hq₂ (st₁ ∘ eι.symm) (L.map eι) =
          weightedPivotSumFrom F sys₁ hq₁ st₁ L := by
      intro L
      induction L with
      | nil => intro _ _; rfl
      | cons i rest ih =>
        intro st₁ hL
        have hst₁ : ∀ j, st₁ j ≤ (sys₁.rows j).order := fun j =>
          (Nat.le_add_right _ _).trans (hL j)
        have hi₁ : st₁ i < (sys₁.rows i).order := by
          have := hL i; simp only [List.count_cons_self] at this; omega
        have hi₂ : (st₁ ∘ eι.symm) (eι i) < (sys₂.rows (eι i)).order := by
          simpa [hord i] using hi₁
        have hupd : Function.update (st₁ ∘ eι.symm) (eι i) ((st₁ ∘ eι.symm) (eι i) + 1) =
            Function.update st₁ i (st₁ i + 1) ∘ eι.symm := by
          ext j
          obtain ⟨k, rfl⟩ := eι.surjective j
          by_cases hki : k = i
          · subst hki; simp
          · have hne : eι k ≠ eι i := fun h => hki (eι.injective h)
            simp [Function.update_of_ne hne, Function.update_of_ne hki]
        have hL' : ∀ j, Function.update st₁ i (st₁ i + 1) j + rest.count j ≤ (sys₁.rows j).order := by
          intro j
          have hj := hL j
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self, List.count_cons_self] at hj ⊢; omega
          · simp only [Function.update_of_ne hji, List.count_cons_of_ne (Ne.symm hji)] at hj ⊢; exact hj
        simp only [List.map_cons, weightedPivotSumFrom, dite_eq_left hi₁, dite_eq_left hi₂]
        rw [hstep_eq st₁ hst₁ i hi₁ hi₂, hslot i, hupd, ih _ hL']
    let L₁ := sys₁.canonOrder
    have hL₁_cnt : ∀ i, L₁.count i = (sys₁.rows i).order := PivotSystem.canonOrder_count F sys₁
    have hL₂_cnt : ∀ j, (L₁.map eι).count j = (sys₂.rows j).order := fun j => by
      obtain ⟨i, rfl⟩ := eι.surjective j
      rw [List.count_map_of_injective L₁ eι eι.injective i, hL₁_cnt i, hord i]
    rw [realWeightedPivotSum_valGroup F sys₁ hq₁,
      ← realWeightedPivotSum_eq_of_count F sys₂ (L₁.map eι) hL₂_cnt q₂,
      realWeightedPivotSumFrom_valGroup F sys₂ (fun _ => 0) (L₁.map eι)
        (fun j => by rw [zero_add, hL₂_cnt j]) hq₂]
    exact hlist L₁ (fun _ => 0) (fun i => by rw [zero_add, hL₁_cnt i])
  have hdense : Dense (Set.univ.pi fun _ : Fin r => ValGroup p) :=
    dense_pi Set.univ fun _ _ => valGroup_dense p
  have hcont1 : Continuous (fun q : Fin r → ℝ => realWeightedPivotSum F sys₂ q) :=
    realWeightedPivotSum_continuous F sys₂
  have hcont2 : Continuous (fun q : Fin r → ℝ => realWeightedPivotSum F sys₁ (q ∘ ec)) :=
    (realWeightedPivotSum_continuous F sys₁).comp (continuous_pi fun k => continuous_apply (ec k))
  exact congrFun (Continuous.ext_on hdense hcont1 hcont2 fun q hq => hval q fun k => hq k (Set.mem_univ k)) d₂

/-- Scaling each row `i` of a `PivotSystem` by a unit `u i ∈ (H F s b)ˣ` shifts
`realWeightedPivotSum` by `∑ i, (order i) * p^{-slot i} * νR (evH (u i))`. -/
lemma realWeightedPivotSum_row_scale {p : Nat.Primes} (F : Fontaine p) {r : ℕ}
    (sys₁ sys₂ : PivotSystem F r) (eι : sys₁.ι ≃ sys₂.ι)
    (hslot : ∀ i, (sys₂.rows (eι i)).slot = (sys₁.rows i).slot)
    (hord : ∀ i, (sys₂.rows (eι i)).order = (sys₁.rows i).order)
    (hthick : ∀ i, (sys₂.rows (eι i)).thick = (sys₁.rows i).thick)
    (u : ∀ i : sys₁.ι, (H F (sys₁.rows i).slot (sys₁.rows i).thick)ˣ)
    (hrow : ∀ (i : sys₁.ι) (k : Fin r),
      (hslot i ▸ hthick i ▸ (sys₂.rows (eι i)).row k : H F (sys₁.rows i).slot (sys₁.rows i).thick) =
        (u i : H F (sys₁.rows i).slot (sys₁.rows i).thick) * (sys₁.rows i).row k)
    (d : Fin r → ℝ) :
    realWeightedPivotSum F sys₂ d =
      realWeightedPivotSum F sys₁ d +
        ∑ i : sys₁.ι, ((sys₁.rows i).order : ℝ) * (p.val : ℝ) ^ (-(sys₁.rows i).slot) *
          νR (evH F (sys₁.rows i).slot (sys₁.rows i).thick_pos (u i : H _ _ _)) := by
  have hval : ∀ (q : Fin r → ℝ) (hq : ∀ k, q k ∈ ValGroup p),
      realWeightedPivotSum F sys₂ q =
        realWeightedPivotSum F sys₁ q +
          ∑ i : sys₁.ι, ((sys₁.rows i).order : ℝ) * (p.val : ℝ) ^ (-(sys₁.rows i).slot) *
            νR (evH F (sys₁.rows i).slot (sys₁.rows i).thick_pos (u i : H _ _ _)) := by
    intro q hq
    have heval : ∀ (i : sys₁.ι) (c : Fin r → F.A),
        (hslot i ▸ hthick i ▸ evalRow F (sys₂.rows (eι i)) hq c :
            H F (sys₁.rows i).slot (sys₁.rows i).thick) =
          (u i : H F (sys₁.rows i).slot (sys₁.rows i).thick) * evalRow F (sys₁.rows i) hq c := by
      intro i c
      have htr : ∀ (R₂ : RowSpec F r) (hs : R₂.slot = (sys₁.rows i).slot)
          (ht : R₂.thick = (sys₁.rows i).thick)
          (hr : ∀ k, (hs ▸ ht ▸ R₂.row k : H F (sys₁.rows i).slot (sys₁.rows i).thick) =
            (u i : H _ _ _) * (sys₁.rows i).row k),
          (hs ▸ ht ▸ evalRow F R₂ hq c : H F (sys₁.rows i).slot (sys₁.rows i).thick) =
            (u i : H _ _ _) * evalRow F (sys₁.rows i) hq c := by
        rintro ⟨s₂, b₂, hb₂, row₂, ord₂, hord₂⟩ hs ht hr
        dsimp only at hs ht hr
        subst hs; subst ht
        dsimp only at hr ⊢
        simp only [evalRow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hr k]; ring
      exact htr (sys₂.rows (eι i)) (hslot i) (hthick i) (hrow i)
    have hker : ∀ (st₁ : sys₁.ι → ℕ),
        kerState F sys₂ hq (st₁ ∘ eι.symm) = kerState F sys₁ hq st₁ := by
      intro st₁
      ext c
      constructor
      · intro hc i
        have hci := hc (eι i)
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at hci
        have htr : ∀ (R₂ : RowSpec F r) (hs : R₂.slot = (sys₁.rows i).slot)
            (ht : R₂.thick = (sys₁.rows i).thick)
            (he : (hs ▸ ht ▸ evalRow F R₂ hq c : H F (sys₁.rows i).slot (sys₁.rows i).thick) =
              (u i : H _ _ _) * evalRow F (sys₁.rows i) hq c)
            (hdvd : ofAH F R₂.slot R₂.thick (ξZ F R₂.slot) ^ st₁ i ∣ evalRow F R₂ hq c),
            ofAH F (sys₁.rows i).slot (sys₁.rows i).thick (ξZ F (sys₁.rows i).slot) ^ st₁ i ∣
              evalRow F (sys₁.rows i) hq c := by
          rintro ⟨s₂, b₂, hb₂, row₂, ord₂, hord₂⟩ hs ht he hdvd
          dsimp only at hs ht he hdvd
          subst hs; subst ht
          dsimp only at he hdvd
          rw [he] at hdvd
          exact (u i).isUnit.dvd_mul_left.mp hdvd
        exact htr (sys₂.rows (eι i)) (hslot i) (hthick i) (heval i c) hci
      · intro hc j
        obtain ⟨i, rfl⟩ := eι.surjective j
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
        have htr : ∀ (R₂ : RowSpec F r) (hs : R₂.slot = (sys₁.rows i).slot)
            (ht : R₂.thick = (sys₁.rows i).thick)
            (he : (hs ▸ ht ▸ evalRow F R₂ hq c : H F (sys₁.rows i).slot (sys₁.rows i).thick) =
              (u i : H _ _ _) * evalRow F (sys₁.rows i) hq c),
            ofAH F R₂.slot R₂.thick (ξZ F R₂.slot) ^ st₁ i ∣ evalRow F R₂ hq c := by
          rintro ⟨s₂, b₂, hb₂, row₂, ord₂, hord₂⟩ hs ht he
          dsimp only at hs ht he
          subst hs; subst ht
          dsimp only at he ⊢
          rw [he]
          exact dvd_mul_of_dvd_right (hc i) _
        exact htr (sys₂.rows (eι i)) (hslot i) (hthick i) (heval i c)
    have hlayer : ∀ (st₁ : sys₁.ι → ℕ) (i : sys₁.ι)
        (hi₁ : st₁ i < (sys₁.rows i).order)
        (hi₂ : (st₁ ∘ eι.symm) (eι i) < (sys₂.rows (eι i)).order)
        (c : Fin r → F.A) (hc : c ∈ kerState F sys₁ hq st₁),
        (layerMap F sys₂ hq (st₁ ∘ eι.symm) (eι i) hi₂).toFun c =
          evH F (sys₁.rows i).slot (sys₁.rows i).thick_pos (u i : H _ _ _) *
            (layerMap F sys₁ hq st₁ i hi₁).toFun c := by
      intro st₁ i hi₁ hi₂ c hc
      have htr : ∀ (R₂ : RowSpec F r) (hs : R₂.slot = (sys₁.rows i).slot)
          (ht : R₂.thick = (sys₁.rows i).thick)
          (he : (hs ▸ ht ▸ evalRow F R₂ hq c : H F (sys₁.rows i).slot (sys₁.rows i).thick) =
            (u i : H _ _ _) * evalRow F (sys₁.rows i) hq c)
          (j₂ : ℕ) (hj₂ : j₂ = st₁ i) (hlt₂ : j₂ < R₂.thick),
          layerEval F R₂.slot hlt₂ (evalRow F R₂ hq c) =
            evH F (sys₁.rows i).slot (sys₁.rows i).thick_pos (u i : H _ _ _) *
              layerEval F (sys₁.rows i).slot (lt_of_lt_of_le hi₁ (sys₁.rows i).order_le)
                (evalRow F (sys₁.rows i) hq c) := by
        rintro ⟨s₂, b₂, hb₂, row₂, ord₂, hord₂⟩ hs ht he j₂ hj₂ hlt₂
        dsimp only at hs ht he
        subst hs; subst ht; subst hj₂
        dsimp only at he ⊢
        rw [he, layerEval_mul_H F (sys₁.rows i).slot hlt₂ (u i : H _ _ _)
          ((redH_eq_zero_iff_dvd F (sys₁.rows i).slot hlt₂.le _).mpr (hc i))]
      exact htr (sys₂.rows (eι i)) (hslot i) (hthick i) (heval i c)
        ((st₁ ∘ eι.symm) (eι i)) (by simp) (lt_of_lt_of_le hi₂ (sys₂.rows (eι i)).order_le)
    have hpiv : ∀ (st₁ : sys₁.ι → ℕ) (hst₁ : ∀ j, st₁ j ≤ (sys₁.rows j).order)
        (i : sys₁.ι) (hi₁ : st₁ i < (sys₁.rows i).order)
        (hi₂ : (st₁ ∘ eι.symm) (eι i) < (sys₂.rows (eι i)).order),
        (layerMap F sys₂ hq (st₁ ∘ eι.symm) (eι i) hi₂).pivotVal =
          (layerMap F sys₁ hq st₁ i hi₁).pivotVal +
            νR (evH F (sys₁.rows i).slot (sys₁.rows i).thick_pos (u i : H _ _ _)) := by
      intro st₁ hst₁ i hi₁ hi₂
      obtain ⟨b₁⟩ := kerState_free F sys₁ hq st₁ hst₁
      obtain ⟨⟨k₀, hk₀_ne, hk₀_max, _, hk₀_piv⟩, _⟩ :=
        (layerMap F sys₁ hq st₁ i hi₁).step_elimination b₁ (layerMap_ne_zero F sys₁ hq st₁ hst₁ i hi₁)
      have hu_ne : evH F (sys₁.rows i).slot (sys₁.rows i).thick_pos (u i : H _ _ _) ≠ 0 :=
        ((u i).isUnit.map (evH F _ _)).ne_zero
      let φ₂ := layerMap F sys₂ hq (st₁ ∘ eι.symm) (eι i) hi₂
      have hmax₂ : φ₂.maxNorm =
          ‖evH F (sys₁.rows i).slot (sys₁.rows i).thick_pos (u i : H _ _ _) *
            (layerMap F sys₁ hq st₁ i hi₁).toFun (b₁ k₀)‖ := by
        apply le_antisymm
        · refine csSup_le ⟨_, ⟨(b₁ k₀ : Fin r → F.A), (hker st₁).symm ▸ (b₁ k₀).2, rfl⟩⟩ ?_
          rintro _ ⟨c, hc, rfl⟩
          have hc₁ : c ∈ kerState F sys₁ hq st₁ := (hker st₁) ▸ hc
          change ‖(layerMap F sys₂ hq (st₁ ∘ eι.symm) (eι i) hi₂).toFun c‖ ≤ _
          rw [hlayer st₁ i hi₁ hi₂ c hc₁, norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left (hk₀_max c hc₁) (norm_nonneg _)
        · refine le_csSup ⟨‖evH F (sys₁.rows i).slot (sys₁.rows i).thick_pos
              (u i : H F (sys₁.rows i).slot (sys₁.rows i).thick) *
              (layerMap F sys₁ hq st₁ i hi₁).toFun (b₁ k₀)‖, ?_⟩
            ⟨(b₁ k₀ : Fin r → F.A), (hker st₁).symm ▸ (b₁ k₀).2,
              congrArg norm (hlayer st₁ i hi₁ hi₂ (b₁ k₀) (b₁ k₀).2)⟩
          rintro _ ⟨c, hc, rfl⟩
          have hc₁ : c ∈ kerState F sys₁ hq st₁ := (hker st₁) ▸ hc
          change ‖(layerMap F sys₂ hq (st₁ ∘ eι.symm) (eι i) hi₂).toFun c‖ ≤ _
          rw [hlayer st₁ i hi₁ hi₂ c hc₁, norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left (hk₀_max c hc₁) (norm_nonneg _)
      have hpiv₂ : φ₂.pivotVal = νR (evH F (sys₁.rows i).slot (sys₁.rows i).thick_pos (u i : H _ _ _) *
          (layerMap F sys₁ hq st₁ i hi₁).toFun (b₁ k₀)) := by
        unfold SemilinOn.pivotVal; rw [hmax₂]; rfl
      change φ₂.pivotVal = _
      rw [hpiv₂, νR_mul hu_ne hk₀_ne, hk₀_piv]; ring
    have hlist : ∀ (L : List sys₁.ι) (st₁ : sys₁.ι → ℕ),
        (∀ j, st₁ j + L.count j ≤ (sys₁.rows j).order) →
        weightedPivotSumFrom F sys₂ hq (st₁ ∘ eι.symm) (L.map eι) =
          weightedPivotSumFrom F sys₁ hq st₁ L +
            ∑ i : sys₁.ι, (L.count i : ℝ) * (p.val : ℝ) ^ (-(sys₁.rows i).slot) *
              νR (evH F (sys₁.rows i).slot (sys₁.rows i).thick_pos (u i : H _ _ _)) := by
      intro L
      induction L with
      | nil => intro _ _; simp [weightedPivotSumFrom]
      | cons i rest ih =>
        intro st₁ hL
        have hst₁ : ∀ j, st₁ j ≤ (sys₁.rows j).order := fun j =>
          (Nat.le_add_right _ _).trans (hL j)
        have hi₁ : st₁ i < (sys₁.rows i).order := by
          have := hL i; simp only [List.count_cons_self] at this; omega
        have hi₂ : (st₁ ∘ eι.symm) (eι i) < (sys₂.rows (eι i)).order := by
          simpa [hord i] using hi₁
        have hupd : Function.update (st₁ ∘ eι.symm) (eι i) ((st₁ ∘ eι.symm) (eι i) + 1) =
            Function.update st₁ i (st₁ i + 1) ∘ eι.symm := by
          ext j; obtain ⟨k, rfl⟩ := eι.surjective j
          by_cases hki : k = i
          · subst hki; simp
          · simp [Function.update_of_ne (fun h => hki (eι.injective h)), Function.update_of_ne hki]
        have hL' : ∀ j, Function.update st₁ i (st₁ i + 1) j + rest.count j ≤ (sys₁.rows j).order := by
          intro j; have hj := hL j
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self, List.count_cons_self] at hj ⊢; omega
          · simp only [Function.update_of_ne hji, List.count_cons_of_ne (Ne.symm hji)] at hj ⊢; exact hj
        simp only [List.map_cons, weightedPivotSumFrom, dite_eq_left hi₁, dite_eq_left hi₂]
        rw [hpiv st₁ hst₁ i hi₁ hi₂, hslot i, hupd, ih _ hL']
        have hsum_cons :
            ∑ j : sys₁.ι, ((i :: rest).count j : ℝ) * (p.val : ℝ) ^ (-(sys₁.rows j).slot) *
              νR (evH F (sys₁.rows j).slot (sys₁.rows j).thick_pos (u j : H _ _ _)) =
            (p.val : ℝ) ^ (-(sys₁.rows i).slot) *
              νR (evH F (sys₁.rows i).slot (sys₁.rows i).thick_pos (u i : H _ _ _)) +
            ∑ j : sys₁.ι, (rest.count j : ℝ) * (p.val : ℝ) ^ (-(sys₁.rows j).slot) *
              νR (evH F (sys₁.rows j).slot (sys₁.rows j).thick_pos (u j : H _ _ _)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ (fun j => (rest.count j : ℝ) *
              (p.val : ℝ) ^ (-(sys₁.rows j).slot) *
              νR (evH F (sys₁.rows j).slot (sys₁.rows j).thick_pos (u j : H _ _ _)))
              (Finset.mem_univ i)]
          have hrest : ∑ j ∈ Finset.univ.erase i, ((i :: rest).count j : ℝ) *
              (p.val : ℝ) ^ (-(sys₁.rows j).slot) *
              νR (evH F (sys₁.rows j).slot (sys₁.rows j).thick_pos (u j : H _ _ _)) =
              ∑ j ∈ Finset.univ.erase i, (rest.count j : ℝ) *
              (p.val : ℝ) ^ (-(sys₁.rows j).slot) *
              νR (evH F (sys₁.rows j).slot (sys₁.rows j).thick_pos (u j : H _ _ _)) :=
            Finset.sum_congr rfl fun j hj => by
              rw [List.count_cons_of_ne (Ne.symm (Finset.mem_erase.mp hj).1)]
          rw [hrest, List.count_cons_self]; push_cast; ring
        rw [hsum_cons]; ring
    let L₁ := sys₁.canonOrder
    have hL₁_cnt : ∀ i, L₁.count i = (sys₁.rows i).order := PivotSystem.canonOrder_count F sys₁
    have hL₂_cnt : ∀ j, (L₁.map eι).count j = (sys₂.rows j).order := fun j => by
      obtain ⟨i, rfl⟩ := eι.surjective j
      rw [List.count_map_of_injective L₁ eι eι.injective i, hL₁_cnt i, hord i]
    have h0 : (fun _ : sys₂.ι => (0 : ℕ)) = (fun _ : sys₁.ι => 0) ∘ eι.symm := rfl
    rw [realWeightedPivotSum_valGroup F sys₁ hq,
      ← realWeightedPivotSum_eq_of_count F sys₂ (L₁.map eι) hL₂_cnt q,
      realWeightedPivotSumFrom_valGroup F sys₂ (fun _ => 0) (L₁.map eι)
        (fun j => by rw [zero_add, hL₂_cnt j]) hq,
      h0, hlist L₁ (fun _ => 0) (fun i => by rw [zero_add, hL₁_cnt i])]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hL₁_cnt i]
  have hdense : Dense (Set.univ.pi fun _ : Fin r => ValGroup p) :=
    dense_pi Set.univ fun _ _ => valGroup_dense p
  have hcont1 : Continuous (realWeightedPivotSum F sys₂) := realWeightedPivotSum_continuous F sys₂
  have hcont2 : Continuous (fun q : Fin r → ℝ => realWeightedPivotSum F sys₁ q +
      ∑ i : sys₁.ι, ((sys₁.rows i).order : ℝ) * (p.val : ℝ) ^ (-(sys₁.rows i).slot) *
        νR (evH F (sys₁.rows i).slot (sys₁.rows i).thick_pos (u i : H _ _ _))) :=
    (realWeightedPivotSum_continuous F sys₁).add continuous_const
  exact congrFun (Continuous.ext_on hdense hcont1 hcont2 fun q hq => hval q fun k => hq k (Set.mem_univ k)) d

private lemma list_count_beq_eq {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    (a : α) (L : List α) :
    @List.count α instBEqOfDecidableEq a L = List.count a L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.count_cons, ih]
    congr 1; by_cases h : x = a <;> simp [h]

/-- Filtering out zero-order rows of a `PivotSystem` leaves `realWeightedPivotSum` unchanged. -/
lemma realWeightedPivotSum_filter_pos {p : Nat.Primes} (F : Fontaine p) {r : ℕ}
    (sys : PivotSystem F r) (d : Fin r → ℝ) :
    realWeightedPivotSum F (sys.restrictGroup F (fun i => decide (0 < (sys.rows i).order)) true) d =
      realWeightedPivotSum F sys d := by
  let grp : sys.ι → Bool := fun i => decide (0 < (sys.rows i).order)
  let sysPos := sys.restrictGroup F grp true
  have hval : ∀ (q : Fin r → ℝ) (hq : ∀ k, q k ∈ ValGroup p),
      realWeightedPivotSum F sysPos q = realWeightedPivotSum F sys q := by
    intro q hq
    let extSt : ({i : sys.ι // grp i = true} → ℕ) → (sys.ι → ℕ) := fun st i =>
      if h : grp i = true then st ⟨i, h⟩ else 0
    have hker : ∀ st : {i : sys.ι // grp i = true} → ℕ,
        kerState F sys hq (extSt st) = kerState F sysPos hq st := by
      intro st; ext c
      constructor
      · intro hc ⟨i, hi⟩
        have hci := hc i
        change ofAH F (sys.rows i).slot (sys.rows i).thick (ξZ F (sys.rows i).slot) ^ (extSt st i) ∣
          evalRow F (sys.rows i) hq c at hci
        simp only [extSt, dite_eq_left hi] at hci
        exact hci
      · intro hc i
        by_cases hi : grp i = true
        · have hci := hc ⟨i, hi⟩
          change ofAH F (sys.rows i).slot (sys.rows i).thick (ξZ F (sys.rows i).slot) ^ st ⟨i, hi⟩ ∣
            evalRow F (sys.rows i) hq c at hci
          simpa [extSt, dite_eq_left hi] using hci
        · simp [extSt, dite_eq_right hi, pow_zero]
    have hlist : ∀ (L : List {i : sys.ι // grp i = true}) (st : {i : sys.ι // grp i = true} → ℕ),
        (∀ i, st i + L.count i ≤ (sys.rows i.1).order) →
        weightedPivotSumFrom F sys hq (extSt st) (L.map Subtype.val) =
          weightedPivotSumFrom F sysPos hq st L := by
      intro L
      induction L with
      | nil => intro _ _; rfl
      | cons i rest ih =>
        intro st hL
        have hi : st i < (sys.rows i.1).order := by
          have := hL i; simp only [List.count_cons_self] at this; omega
        have hi_pos : st i < (sysPos.rows i).order := hi
        have hi' : extSt st i.1 < (sys.rows i.1).order := by
          change (if h : grp i.1 = true then st ⟨i.1, h⟩ else 0) < (sys.rows i.1).order
          rw [dite_eq_left i.2]; exact hi
        have hupd : Function.update (extSt st) i.1 (extSt st i.1 + 1) =
            extSt (Function.update st i (st i + 1)) := by
          ext j
          by_cases hji : j = i.1
          · subst hji
            simp only [Function.update_self, extSt, dite_eq_left i.2]
          · by_cases hj : grp j = true
            · have hne : (⟨j, hj⟩ : {k : sys.ι // grp k = true}) ≠ i := fun h => hji (congrArg Subtype.val h)
              simp only [Function.update_of_ne hji, extSt, dite_eq_left hj, Function.update_of_ne hne]
            · simp only [Function.update_of_ne hji, extSt, dite_eq_right hj]
        have hL' : ∀ j, Function.update st i (st i + 1) j + rest.count j ≤ (sys.rows j.1).order := by
          intro j; have hj := hL j
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self, List.count_cons_self] at hj ⊢; omega
          · simp only [Function.update_of_ne hji, List.count_cons_of_ne (Ne.symm hji)] at hj ⊢; exact hj
        have hpiv : (layerMap F sys hq (extSt st) i.1 hi').pivotVal =
            (layerMap F sysPos hq st i hi_pos).pivotVal := by
          have hset :
              (fun c => ‖(layerMap F sys hq (extSt st) i.1 hi').toFun c‖) ''
                (kerState F sys hq (extSt st) : Set (Fin r → F.A)) =
              (fun c => ‖(layerMap F sysPos hq st i hi_pos).toFun c‖) ''
                (kerState F sysPos hq st : Set (Fin r → F.A)) := by
            have heq : extSt st i.1 = st i := by
              change (if h : grp i.1 = true then st ⟨i.1, h⟩ else 0) = st i
              rw [dite_eq_left i.2]
            have hle_eq : ∀ {j₁ j₂ : ℕ} (_ : j₁ = j₂) (h₁ : j₁ < (sys.rows i.1).thick)
                (h₂ : j₂ < (sys.rows i.1).thick) (z : H F (sys.rows i.1).slot (sys.rows i.1).thick),
                layerEval F (sys.rows i.1).slot h₁ z = layerEval F (sys.rows i.1).slot h₂ z := by
              rintro _ _ rfl _ _ _; rfl
            ext y; constructor
            · rintro ⟨c, hc, rfl⟩
              exact ⟨c, (hker st) ▸ hc,
                congrArg norm (hle_eq heq (lt_of_lt_of_le hi' (sys.rows i.1).order_le)
                  (lt_of_lt_of_le hi_pos (sysPos.rows i).order_le) _).symm⟩
            · rintro ⟨c, hc, rfl⟩
              exact ⟨c, (hker st).symm ▸ hc,
                congrArg norm (hle_eq heq (lt_of_lt_of_le hi' (sys.rows i.1).order_le)
                  (lt_of_lt_of_le hi_pos (sysPos.rows i).order_le) _)⟩
          unfold SemilinOn.pivotVal SemilinOn.maxNorm
          rw [hset]
        change weightedPivotSumFrom F sys hq (extSt st) (i.1 :: rest.map Subtype.val) =
          weightedPivotSumFrom F sysPos hq st (i :: rest)
        simp only [weightedPivotSumFrom, dite_eq_left hi_pos, dite_eq_left hi']
        rw [hpiv, hupd, ih _ hL']
        rfl
    let Lp : List {i : sys.ι // grp i = true} := sysPos.canonOrder
    have hLp_cnt : ∀ i, Lp.count i = (sysPos.rows i).order := fun i => by
      rw [← list_count_beq_eq]; exact PivotSystem.canonOrder_count F sysPos i
    have hL_cnt : ∀ j : sys.ι, (Lp.map Subtype.val).count j = (sys.rows j).order := fun j => by
      by_cases hj : grp j = true
      · let j' : {i : sys.ι // grp i = true} := ⟨j, hj⟩
        have h1 := List.count_map_of_injective Lp Subtype.val Subtype.val_injective j'
        have h2 : Lp.count j' = (sys.rows j).order := hLp_cnt j'
        exact h1.trans h2
      · have hnot : ¬ (0 < (sys.rows j).order) := by
          intro hpos; exact hj (by simp [grp, hpos])
        have h0 : (sys.rows j).order = 0 := Nat.eq_zero_of_not_pos hnot
        rw [h0, List.count_eq_zero]
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨⟨k, hk⟩, _, rfl⟩ := hmem
        exact hj hk
    rw [realWeightedPivotSum_valGroup F sysPos hq,
      ← realWeightedPivotSum_eq_of_count F sys (Lp.map Subtype.val) hL_cnt q,
      realWeightedPivotSumFrom_valGroup F sys (fun _ => 0) (Lp.map Subtype.val)
        (fun j => by rw [zero_add, hL_cnt j]) hq]
    have h0 : extSt (fun _ => 0) = fun _ => 0 := by ext j; simp [extSt]
    rw [← h0, hlist Lp (fun _ => 0) (fun i => by rw [zero_add]; exact (hLp_cnt i).le)]
    rfl
  have hdense : Dense (Set.univ.pi fun _ : Fin r => ValGroup p) :=
    dense_pi Set.univ fun _ _ => valGroup_dense p
  exact congrFun (Continuous.ext_on hdense (realWeightedPivotSum_continuous F sysPos)
    (realWeightedPivotSum_continuous F sys) fun q hq => hval q fun k => hq k (Set.mem_univ k)) d

/-! ### 3.3. Local algebra & `SemilinOn` single-column elimination helpers -/

private lemma wContact_θZ_ξZ {p : Nat.Primes} (F : Fontaine p) {s t : ℤ} (h : s ≠ t) :
    (p.val : ℝ) ^ (-s) * νR (θZ F s (ξZ F t)) = contactR p s t := by
  have hp_ne : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  rw [νR_θZ_ξZ F h, contactR, ← mul_assoc, ← zpow_add₀ hp_ne]
  congr 2; ring

private lemma isUnit_of_norm_θZ_eq_one {p : Nat.Primes} (F : Fontaine p) (s : ℤ) (x : F.A)
    (h : ‖θZ F s x‖ = 1) : IsUnit x := by
  have hu : IsUnit (frobZ F s x) := F.unit h
  have hinv := hu.map (frobZ F s).symm.toRingHom
  simpa using hinv

private lemma norm_θZ_unit {p : Nat.Primes} (F : Fontaine p) (s : ℤ) (u : F.Aˣ) :
    ‖θZ F s (u : F.A)‖ = 1 := by
  apply le_antisymm (norm_θZ_le F s (u : F.A))
  have h1 : ‖θZ F s (u : F.A)‖ * ‖θZ F s ((u⁻¹ : F.Aˣ) : F.A)‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  have hle := norm_θZ_le F s ((u⁻¹ : F.Aˣ) : F.A)
  nlinarith [norm_nonneg (θZ F s (u : F.A))]

private lemma νR_θZ_unit {p : Nat.Primes} (F : Fontaine p) (s : ℤ) (u : F.Aˣ) :
    νR (θZ F s (u : F.A)) = 0 := by
  rw [νR, norm_θZ_unit F s u, Real.log_one, neg_zero]

private lemma lift_GL_OC_to_A {p : Nat.Primes} (F : Fontaine p) (s : ℤ) {r : ℕ}
    (U : Matrix (Fin r) (Fin r) (OC p)) (hU : IsUnit U.det) :
    ∃ U_A : Matrix (Fin r) (Fin r) F.A,
      IsUnit U_A.det ∧ U_A.map (θZ F s) = U.map (algebraMap (OC p) ℂ_[p]) := by
  let U_A : Matrix (Fin r) (Fin r) F.A := Matrix.of fun i j => brZ F s (U i j : ℂ_[p])
  have hmap : U_A.map (θZ F s) = U.map (algebraMap (OC p) ℂ_[p]) := by
    ext i j
    exact θZ_brZ F s (U i j).property
  have hdet_θ : θZ F s U_A.det = (U.det : ℂ_[p]) := by
    have h1 := RingHom.map_det (θZ F s) U_A
    change θZ F s U_A.det = (U_A.map (θZ F s)).det at h1
    rw [h1, hmap]
    exact (RingHom.map_det (algebraMap (OC p) ℂ_[p]) U).symm
  have hnorm : ‖θZ F s U_A.det‖ = 1 := by
    rw [hdet_θ]
    exact OAI.NumberTheory.Transcendence.Arith.Local.isUnit_iff_norm.mp hU
  exact ⟨U_A, isUnit_of_norm_θZ_eq_one F s U_A.det hnorm, hmap⟩

private lemma layerEval_ofAH_xi_pow_mul {p : Nat.Primes} (F : Fontaine p) (s : ℤ) {b j : ℕ}
    (hjb : j < b) (z : H F s b) :
    layerEval F s hjb (ofAH F s b (ξZ F s) ^ j * z) = evH F s (by omega) z := by
  obtain ⟨w, rfl⟩ := mkH_surjective F s b z
  have hmk : ofAH F s b (ξZ F s) ^ j * mkH F s b w =
      mkH F s b (toAinvp F (ξZ F s) ^ j * w) := by
    rw [map_mul, map_pow]; rfl
  rw [hmk, layerEval_mk_xi_pow, evH_mkH]

private lemma layerEval_of_dvd_succ {p : Nat.Primes} (F : Fontaine p) (s : ℤ) {b j : ℕ}
    (hjb : j < b) {z : H F s b} (hdvd : ofAH F s b (ξZ F s) ^ (j + 1) ∣ z) :
    layerEval F s hjb z = 0 := by
  rcases hdvd with ⟨q, rfl⟩
  rw [pow_succ, mul_assoc, layerEval_ofAH_xi_pow_mul, map_mul, evH_ofAH, θZ_ξZ_self, zero_mul]

/-- Single-column elimination on a matrix-generated submodule `K = range (B *ᵥ ·)`:
if `φ` vanishes on all columns `l ≠ j₀` of `B` and is nonzero on column `j₀`, then
`φ.pivotVal = νR (φ (B.col j₀))` and `φ.kerSubmod = range ((B * diag(ξ on j₀)) *ᵥ ·)`. -/
private lemma semilin_pivotVal_and_ker_of_single_col {p : Nat.Primes} (F : Fontaine p) {r : ℕ}
    {s : ℤ} {K : Submodule F.A (Fin r → F.A)} (φ : SemilinOn F r s K)
    (B : Matrix (Fin r) (Fin r) F.A) (hK : K = LinearMap.range (Matrix.mulVecLin B))
    (j₀ : Fin r) (hj₀_ne : φ.toFun (B.col j₀) ≠ 0)
    (hother : ∀ l : Fin r, l ≠ j₀ → φ.toFun (B.col l) = 0) :
    φ.pivotVal = νR (φ.toFun (B.col j₀)) ∧
    φ.kerSubmod = LinearMap.range (Matrix.mulVecLin
      (B * Matrix.diagonal (fun l : Fin r => if l = j₀ then ξZ F s else 1))) := by
  have hcol_mem : ∀ l : Fin r, B.col l ∈ K := fun l => by
    rw [hK]; refine ⟨Pi.single l 1, ?_⟩
    ext i; simp [Matrix.mulVec_single]
  have hmulVec_eval : ∀ v : Fin r → F.A, φ.toFun (B.mulVec v) = θZ F s (v j₀) * φ.toFun (B.col j₀) := by
    intro v
    have hsum : B.mulVec v = ∑ l : Fin r, v l • B.col l := by
      ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hsum, φ.apply_sum Finset.univ _ (fun l _ => K.smul_mem (v l) (hcol_mem l))]
    rw [Finset.sum_eq_single j₀]
    · rw [φ.map_smul' _ _ (hcol_mem j₀)]
    · intro l _ hlj
      rw [φ.map_smul' _ _ (hcol_mem l), hother l hlj, mul_zero]
    · intro h; exact (h (Finset.mem_univ j₀)).elim
  constructor
  · have hmax : φ.maxNorm = ‖φ.toFun (B.col j₀)‖ := by
      apply le_antisymm
      · refine csSup_le ⟨‖φ.toFun (B.col j₀)‖, ⟨B.col j₀, hcol_mem j₀, rfl⟩⟩ ?_
        rintro _ ⟨c, hc, rfl⟩
        rw [hK] at hc
        obtain ⟨v, rfl⟩ := hc
        change ‖φ.toFun (B.mulVec v)‖ ≤ _
        rw [hmulVec_eval v, norm_mul]
        calc ‖θZ F s (v j₀)‖ * ‖φ.toFun (B.col j₀)‖
            ≤ 1 * ‖φ.toFun (B.col j₀)‖ :=
              mul_le_mul_of_nonneg_right (norm_θZ_le F s (v j₀)) (norm_nonneg _)
          _ = ‖φ.toFun (B.col j₀)‖ := one_mul _
      · refine le_csSup ⟨‖φ.toFun (B.col j₀)‖, ?_⟩ ⟨B.col j₀, hcol_mem j₀, rfl⟩
        rintro _ ⟨c, hc, rfl⟩
        rw [hK] at hc
        obtain ⟨v, rfl⟩ := hc
        change ‖φ.toFun (B.mulVec v)‖ ≤ _
        rw [hmulVec_eval v, norm_mul]
        calc ‖θZ F s (v j₀)‖ * ‖φ.toFun (B.col j₀)‖
            ≤ 1 * ‖φ.toFun (B.col j₀)‖ :=
              mul_le_mul_of_nonneg_right (norm_θZ_le F s (v j₀)) (norm_nonneg _)
          _ = ‖φ.toFun (B.col j₀)‖ := one_mul _
    unfold SemilinOn.pivotVal
    rw [hmax]; rfl
  · let D : Matrix (Fin r) (Fin r) F.A :=
      Matrix.diagonal (fun l : Fin r => if l = j₀ then ξZ F s else 1)
    ext c
    simp only [SemilinOn.mem_kerSubmod, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨hcK, hc0⟩
      rw [hK] at hcK
      obtain ⟨v, rfl⟩ := hcK
      change φ.toFun (B.mulVec v) = 0 at hc0
      rw [hmulVec_eval v] at hc0
      have hθ0 : θZ F s (v j₀) = 0 := (mul_eq_zero.mp hc0).resolve_right hj₀_ne
      obtain ⟨w₀, hw₀⟩ := (θZ_eq_zero_iff F s (v j₀)).mp hθ0
      refine ⟨fun l => if l = j₀ then w₀ else v l, ?_⟩
      rw [← Matrix.mulVec_mulVec]
      congr 1
      ext l
      simp only [Matrix.mulVec_diagonal]
      by_cases hlj : l = j₀
      · subst hlj; simp [hw₀, mul_comm]
      · simp [hlj]
    · rintro ⟨w, rfl⟩
      rw [← Matrix.mulVec_mulVec]
      refine ⟨?_, ?_⟩
      · rw [hK]; exact ⟨D.mulVec w, rfl⟩
      · rw [hmulVec_eval (D.mulVec w)]
        simp only [D, Matrix.mulVec_diagonal, ↓reduceIte, map_mul, θZ_ξZ_self, zero_mul]

private lemma shiftUnit_zero_unit {p : Nat.Primes} (F : Fontaine p) :
    ∃ u : F.Aˣ, ∀ (s : ℤ) {b : ℕ} (hb : 1 ≤ b),
      (shiftUnit F (valGroup_zero p) s hb : H F s b) = ofAH F s b (u : F.A) := by
  obtain ⟨u, hu⟩ := shiftUnit_add F (valGroup_zero p) (valGroup_zero p)
  refine ⟨u⁻¹, fun s {b} hb => ?_⟩
  have h1 := hu s hb
  have h00 : valGroup_add (valGroup_zero p) (valGroup_zero p) =
      (show (0 : ℝ) + 0 ∈ ValGroup p by rw [add_zero]; exact valGroup_zero p) := rfl
  have hsh : (shiftUnit F (valGroup_add (valGroup_zero p) (valGroup_zero p)) s hb : H F s b) =
      (shiftUnit F (valGroup_zero p) s hb : H F s b) := by
    have hadd0 : (0 : ℝ) + 0 = 0 := add_zero 0
    have htr : ∀ (x : ℝ) (hx : x ∈ ValGroup p), x = 0 →
        (shiftUnit F hx s hb : H F s b) = (shiftUnit F (valGroup_zero p) s hb : H F s b) := by
      rintro _ hx rfl; rfl
    exact htr _ _ hadd0
  rw [hsh] at h1
  have huH : IsUnit (shiftUnit F (valGroup_zero p) s hb : H F s b) := Units.isUnit _
  have h2 : (1 : H F s b) = ofAH F s b (u : F.A) * (shiftUnit F (valGroup_zero p) s hb : H F s b) :=
    huH.mul_right_cancel (by rw [one_mul]; exact h1)
  calc (shiftUnit F (valGroup_zero p) s hb : H F s b)
      = ofAH F s b ((u⁻¹ : F.Aˣ) : F.A) *
          (ofAH F s b (u : F.A) * (shiftUnit F (valGroup_zero p) s hb : H F s b)) := by
            rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    _ = ofAH F s b ((u⁻¹ : F.Aˣ) : F.A) := by rw [← h2, mul_one]

private lemma shiftUnit_nsmul {p : Nat.Primes} (F : Fontaine p) {x : ℝ} (hx : x ∈ ValGroup p)
    (k : ℕ) :
    ∃ (hkx : (k : ℝ) * x ∈ ValGroup p) (u : F.Aˣ),
      ∀ (s : ℤ) {b : ℕ} (hb : 1 ≤ b),
        (shiftUnit F hkx s hb : H F s b) =
          ofAH F s b (u : F.A) * (shiftUnit F hx s hb : H F s b) ^ k := by
  induction k with
  | zero =>
    obtain ⟨u, hu⟩ := shiftUnit_zero_unit F
    have h0 : ((0 : ℕ) : ℝ) * x ∈ ValGroup p := by simp [valGroup_zero]
    refine ⟨h0, u, fun s {b} hb => ?_⟩
    rw [pow_zero, mul_one]
    have htr : ∀ (y : ℝ) (hy : y ∈ ValGroup p), y = 0 →
        (shiftUnit F hy s hb : H F s b) = (shiftUnit F (valGroup_zero p) s hb : H F s b) := by
      rintro _ _ rfl; rfl
    rw [htr _ h0 (by simp)]
    exact hu s hb
  | succ k ih =>
    obtain ⟨hkx, u₁, hu₁⟩ := ih
    obtain ⟨u₂, hu₂⟩ := shiftUnit_add F hkx hx
    have hsucc_eq : ((k + 1 : ℕ) : ℝ) * x = (k : ℝ) * x + x := by push_cast; ring
    have hkx' : ((k + 1 : ℕ) : ℝ) * x ∈ ValGroup p := by
      rw [hsucc_eq]; exact valGroup_add hkx hx
    refine ⟨hkx', u₂ * u₁, fun s {b} hb => ?_⟩
    have htr : ∀ (y : ℝ) (hy : y ∈ ValGroup p), y = (k : ℝ) * x + x →
        (shiftUnit F hy s hb : H F s b) =
          (shiftUnit F (valGroup_add hkx hx) s hb : H F s b) := by
      rintro _ _ rfl; rfl
    rw [htr _ hkx' hsucc_eq, hu₂ s hb, hu₁ s hb, Units.val_mul, map_mul, pow_succ]
    ring

private lemma shiftUnit_symPow {p : Nat.Primes} (F : Fontaine p) (m : ℕ) {y : ℝ}
    (hy : y ∈ ValGroup p) :
    ∃ (hdSym : ∀ k : Fin (2 * m + 1), ((k.val : ℝ) - (m : ℝ)) * (2 * y) ∈ ValGroup p)
      (u : Fin (2 * m + 1) → F.Aˣ),
      ∀ (k : Fin (2 * m + 1)) (s : ℤ) {b : ℕ} (hb : 1 ≤ b),
        (shiftUnit F (hdSym k) s hb : H F s b) =
          ofAH F s b (u k : F.A) *
            ((shiftUnit F hy s hb : H F s b) ^ k.val *
              (shiftUnit F (valGroup_neg hy) s hb : H F s b) ^ (2 * m - k.val)) := by
  have hsingle : ∀ k : Fin (2 * m + 1),
      ∃ (hk : ((k.val : ℝ) - (m : ℝ)) * (2 * y) ∈ ValGroup p) (uk : F.Aˣ),
        ∀ (s : ℤ) {b : ℕ} (hb : 1 ≤ b),
          (shiftUnit F hk s hb : H F s b) =
            ofAH F s b (uk : F.A) *
              ((shiftUnit F hy s hb : H F s b) ^ k.val *
                (shiftUnit F (valGroup_neg hy) s hb : H F s b) ^ (2 * m - k.val)) := by
    intro k
    obtain ⟨h1, u₁, hu₁⟩ := shiftUnit_nsmul F hy k.val
    obtain ⟨h2, u₂, hu₂⟩ := shiftUnit_nsmul F (valGroup_neg hy) (2 * m - k.val)
    obtain ⟨u₃, hu₃⟩ := shiftUnit_add F h1 h2
    have hle : k.val ≤ 2 * m := Nat.lt_succ_iff.mp k.isLt
    have heq : ((k.val : ℝ) - (m : ℝ)) * (2 * y) =
        (k.val : ℝ) * y + ((2 * m - k.val : ℕ) : ℝ) * (-y) := by
      rw [Nat.cast_sub hle]; push_cast; ring
    have hk : ((k.val : ℝ) - (m : ℝ)) * (2 * y) ∈ ValGroup p := by
      rw [heq]; exact valGroup_add h1 h2
    refine ⟨hk, u₃ * u₂ * u₁, fun s {b} hb => ?_⟩
    have htr : ∀ (z : ℝ) (hz : z ∈ ValGroup p),
        z = (k.val : ℝ) * y + ((2 * m - k.val : ℕ) : ℝ) * (-y) →
        (shiftUnit F hz s hb : H F s b) = (shiftUnit F (valGroup_add h1 h2) s hb : H F s b) := by
      rintro _ _ rfl; rfl
    rw [htr _ hk heq, hu₃ s hb, hu₁ s hb, hu₂ s hb, Units.val_mul, Units.val_mul, map_mul, map_mul]
    ring
  choose hdSym u hu using hsingle
  exact ⟨hdSym, u, hu⟩

/-! ### 3.4. Rank-2 and `Sym^{2m}` `PivotSystem`s, Step A, Step B, and `lem_E2sym_pivotSum` -/

private lemma B_big_bound (m a t : ℕ) (hat : a ≤ 2 * t) (k : Fin (2 * m + 1)) :
    m * (2 * t - a) + k.val * a ≤ (2 * m + 3) * (2 * m * t) + 2 * a + 2 := by
  have hk : k.val ≤ 2 * m := Nat.lt_succ_iff.mp k.isLt
  have h1 : m * (2 * t - a) ≤ 2 * m * t := by
    calc m * (2 * t - a) ≤ m * (2 * t) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = 2 * m * t := by ring
  have h2 : k.val * a ≤ 2 * (2 * m * t) := by
    calc k.val * a ≤ (2 * m) * a := Nat.mul_le_mul_right _ hk
      _ ≤ (2 * m) * (2 * t) := Nat.mul_le_mul_left _ hat
      _ = 2 * (2 * m * t) := by ring
  have h3 : 3 * (2 * m * t) ≤ (2 * m + 3) * (2 * m * t) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Determinant preservation for `P * F_flag⁻¹` with `det F_flag = 1`, `det P = 1`. -/
lemma det_mul_inv_int_eq_one {K : Type*} [Field K]
    (F_flag : Matrix (Fin 2) (Fin 2) ℤ) (hF : F_flag.det = 1)
    (P : Matrix (Fin 2) (Fin 2) K) (hP : P.det = 1) :
    (P * (F_flag.map (Int.castRingHom K))⁻¹).det = 1 := by
  have hFd : (F_flag.map (Int.castRingHom K)).det = 1 := by
    have h1 := (RingHom.map_det (Int.castRingHom K) F_flag).symm
    change (F_flag.map (Int.castRingHom K)).det = (Int.castRingHom K) F_flag.det at h1
    rw [h1, hF, map_one]
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, hP, hFd, Ring.inverse_one, mul_one]

private lemma linearIndependent_row0_of_det_one {p : Nat.Primes} {K : Type*} [Field K]
    (σ : K →+* ℂ_[p]) {ι : Type} [Fintype ι] (s : ι → ℤ) (hs : Function.Injective s)
    (M : ι → Matrix (Fin 2) (Fin 2) K) (hM : ∀ i, (M i).det = 1) (s₀ : ℤ) :
    LinearIndependent ℂ_[p] (fun (i : {i : ι // s i = s₀}) (k : Fin 2) => σ (M i.1 0 k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc ⟨i, hi⟩
  have hsub : ∀ j : {j : ι // s j = s₀}, j = ⟨i, hi⟩ := fun ⟨j, hj⟩ =>
    Subtype.ext (hs (hj.trans hi.symm))
  have hrow_ne : σ (M i 0 0) ≠ 0 ∨ σ (M i 0 1) ≠ 0 := by
    by_contra h
    push Not at h
    have hdet : σ (M i).det = 0 := by
      rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, h.1, h.2, zero_mul, zero_mul, sub_self]
    rw [hM i, map_one] at hdet
    exact one_ne_zero hdet
  rcases hrow_ne with h0 | h1
  · have hck := congrFun hc 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hck
    rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => (hj (hsub j)).elim)
      (fun h => (h (Finset.mem_univ _)).elim)] at hck
    exact (mul_eq_zero.mp hck).resolve_right h0
  · have hck := congrFun hc 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hck
    rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => (hj (hsub j)).elim)
      (fun h => (h (Finset.mem_univ _)).elim)] at hck
    exact (mul_eq_zero.mp hck).resolve_right h1

private lemma linearIndependent_symPowMat_of_det_one {p : Nat.Primes} {K : Type*} [Field K]
    (σ : K →+* ℂ_[p]) (n : ℕ) {ι : Type} [Fintype ι] (s : ι → ℤ) (hs : Function.Injective s)
    (M : ι → Matrix (Fin 2) (Fin 2) K) (hM : ∀ i, (M i).det = 1) (s₀ : ℤ) :
    LinearIndependent ℂ_[p]
      (fun (ik : {ik : ι × Fin (n + 1) // s ik.1 = s₀}) (j : Fin (n + 1)) =>
        σ (symPowMat n (M ik.1.1) ik.1.2 j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc ⟨⟨i₀, k₀⟩, hi₀⟩
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ_[p] := (symPowMat n (M i₀)).map σ
  have hAdet : A.det = 1 := by
    have h1 := (RingHom.map_det σ (symPowMat n (M i₀))).symm
    change A.det = σ (symPowMat n (M i₀)).det at h1
    rw [h1, symPowMat_det, hM i₀, one_pow, map_one]
  let v : Fin (n + 1) → ℂ_[p] := fun k => c ⟨(i₀, k), hi₀⟩
  have hvA : Matrix.vecMul v A = 0 := by
    ext j
    have hj := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    have hsum : ∑ ik : {ik : ι × Fin (n + 1) // s ik.1 = s₀},
        c ik * σ (symPowMat n (M ik.1.1) ik.1.2 j) =
        ∑ k : Fin (n + 1), v k * A k j := by
      let e : Fin (n + 1) ≃ {ik : ι × Fin (n + 1) // s ik.1 = s₀} :=
        { toFun := fun k => ⟨(i₀, k), hi₀⟩
          invFun := fun ik => ik.1.2
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨i, k⟩, hi⟩ => Subtype.ext (Prod.ext (hs (hi.trans hi₀.symm)).symm rfl) }
      rw [← e.sum_comp]
      rfl
    rw [hsum] at hj
    exact hj
  have hAunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by rw [hAdet]; exact isUnit_one)
  obtain ⟨uA, huA⟩ := hAunit
  have hv0 : v = 0 := by
    calc v = Matrix.vecMul v (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ_[p]) := by
              rw [Matrix.vecMul_one]
      _ = Matrix.vecMul v (A * (uA⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ_[p])ˣ).val) := by
              rw [← huA, Units.mul_inv]
      _ = Matrix.vecMul (Matrix.vecMul v A) (uA⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ_[p])ˣ).val := by
              rw [Matrix.vecMul_vecMul]
      _ = 0 := by rw [hvA, Matrix.zero_vecMul]
  exact congrFun hv0 k₀

/-- Rank-2 base `PivotSystem F 2` built from matrices `M : ι → Matrix (Fin 2) (Fin 2) K`
(row `0` of `M i` at base slot `s i : ℤ`, order `a i`, thickness `thick i`). -/
abbrev rank2MarkSysZ {p : Nat.Primes} (F : Fontaine p) {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] {ι : Type} [Fintype ι] [DecidableEq ι] (σ : K →+* ℂ_[p])
    (s : ι → ℤ) (hs : Function.Injective s)
    (M : ι → Matrix (Fin 2) (Fin 2) K) (hM : ∀ i, (M i).det = 1)
    (a thick : ι → ℕ) (hthick_pos : ∀ i, 1 ≤ thick i) (ha_le : ∀ i, a i ≤ thick i) :
    PivotSystem F 2 where
  ι := ι
  rows i :=
    { slot := s i
      thick := thick i
      thick_pos := hthick_pos i
      order := a i
      order_le := ha_le i
      row := fun k => algebraicLiftH F (s i) (hthick_pos i) σ (M i 0 k) }
  slot_indep s₀ := by
    convert linearIndependent_row0_of_det_one σ s hs M hM s₀ using 1
    ext i k
    exact algebraicLiftH_ev F (s i.1) (hthick_pos i.1) σ (M i.1 0 k)

/-- Standard `symPowMat` degree-`2 * m` `PivotSystem F (2 * m + 1)` built from `M : ι → SL₂(K)`
at base slots `s : ι → ℤ`, orders `qSym i k`, and thickness `thick i`. -/
abbrev symPowPivotSysZ {p : Nat.Primes} (F : Fontaine p) {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] {ι : Type} [Fintype ι] [DecidableEq ι] (σ : K →+* ℂ_[p]) (m : ℕ)
    (s : ι → ℤ) (hs : Function.Injective s)
    (M : ι → Matrix (Fin 2) (Fin 2) K) (hM : ∀ i, (M i).det = 1)
    (qSym : ι → Fin (2 * m + 1) → ℕ) (thick : ι → ℕ)
    (hthick_pos : ∀ i, 1 ≤ thick i) (hq_le : ∀ i k, qSym i k ≤ thick i) :
    PivotSystem F (2 * m + 1) where
  ι := ι × Fin (2 * m + 1)
  rows ik :=
    { slot := s ik.1
      thick := thick ik.1
      thick_pos := hthick_pos ik.1
      order := qSym ik.1 ik.2
      order_le := hq_le ik.1 ik.2
      row := fun j => algebraicLiftH F (s ik.1) (hthick_pos ik.1) σ (symPowMat (2 * m) (M ik.1) ik.2 j) }
  slot_indep s₀ := by
    convert linearIndependent_symPowMat_of_det_one σ (2 * m) s hs M hM s₀ using 1
    ext ik j
    exact algebraicLiftH_ev F (s ik.1.1) (hthick_pos ik.1.1) σ (symPowMat (2 * m) (M ik.1.1) ik.1.2 j)

/-- Rank-2 base `PivotSystem F 2` for `P_mark i * F_flag⁻¹` at base slots `s : ι → ℕ` with orders `a i`. -/
abbrev rank2MarkSys {p : Nat.Primes} (F : Fontaine p) {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] {ι : Type} [Fintype ι] [DecidableEq ι] (σ : K →+* ℂ_[p])
    (s : ι → ℕ) (hs : Function.Injective s)
    (F_flag : Matrix (Fin 2) (Fin 2) ℤ) (hF : F_flag.det = 1)
    (P_mark : ι → Matrix (Fin 2) (Fin 2) K) (hP : ∀ i, (P_mark i).det = 1)
    (a : ι → ℕ) : PivotSystem F 2 :=
  rank2MarkSysZ F σ (fun i => (s i : ℤ)) (fun _ _ h => hs (Int.ofNat.inj h))
    (fun i => P_mark i * (F_flag.map (Int.castRingHom K))⁻¹)
    (fun i => det_mul_inv_int_eq_one F_flag hF (P_mark i) (hP i))
    a (fun i => max 1 (a i)) (fun i => le_max_left 1 (a i)) (fun i => le_max_right 1 (a i))

/-- Degree-`2 * m` `PivotSystem F (2 * m + 1)` in standard `symPowMat` indexing:
row `(i, k)` has order `m * (2 * t i - a i) + k.val * a i`. -/
abbrev symPowPivotSys {p : Nat.Primes} (F : Fontaine p) {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] {ι : Type} [Fintype ι] [DecidableEq ι] (σ : K →+* ℂ_[p]) (m : ℕ)
    (s : ι → ℕ) (hs : Function.Injective s)
    (F_flag : Matrix (Fin 2) (Fin 2) ℤ) (hF : F_flag.det = 1)
    (P_mark : ι → Matrix (Fin 2) (Fin 2) K) (hP : ∀ i, (P_mark i).det = 1)
    (a t : ι → ℕ) : PivotSystem F (2 * m + 1) :=
  symPowPivotSysZ F σ m (fun i => (s i : ℤ)) (fun _ _ h => hs (Int.ofNat.inj h))
    (fun i => P_mark i * (F_flag.map (Int.castRingHom K))⁻¹)
    (fun i => det_mul_inv_int_eq_one F_flag hF (P_mark i) (hP i))
    (fun i k => m * (2 * t i - a i) + k.val * a i)
    (fun i => max 1 (m * (2 * t i - a i) + (2 * m) * a i))
    (fun _ => le_max_left 1 _)
    (fun i k => (Nat.add_le_add_left (Nat.mul_le_mul_right (a i) (Nat.lt_succ_iff.mp k.isLt)) _).trans
      (le_max_right 1 _))

/-- Degree-`2 * m` `PivotSystem F (2 * m + 1)` in `Fin.rev` / `ShortRows.symMatrix` / `ShortRows.symMonomial`
indexing: row `(i, k)` uses `symMatrix (2 * m) (P_mark i * F_flag⁻¹) k` and order
`m * (2 * t i - a i) + (2 * m - k.val) * a i`. -/
abbrev symPowPivotSysRev {p : Nat.Primes} (F : Fontaine p) {K : Type} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] {ι : Type} [Fintype ι] [DecidableEq ι] (σ : K →+* ℂ_[p]) (m : ℕ)
    (s : ι → ℕ) (hs : Function.Injective s)
    (F_flag : Matrix (Fin 2) (Fin 2) ℤ) (hF : F_flag.det = 1)
    (P_mark : ι → Matrix (Fin 2) (Fin 2) K) (hP : ∀ i, (P_mark i).det = 1)
    (a t : ι → ℕ) : PivotSystem F (2 * m + 1) where
  ι := ι × Fin (2 * m + 1)
  rows ik :=
    let M_i := P_mark ik.1 * (F_flag.map (Int.castRingHom K))⁻¹
    let ord := m * (2 * t ik.1 - a ik.1) + (2 * m - ik.2.val) * a ik.1
    { slot := (s ik.1 : ℤ)
      thick := max 1 (m * (2 * t ik.1 - a ik.1) + (2 * m) * a ik.1)
      thick_pos := le_max_left 1 _
      order := ord
      order_le := (Nat.add_le_add_left (Nat.mul_le_mul_right (a ik.1) (Nat.sub_le _ _)) _).trans
        (le_max_right 1 _)
      row := fun j => algebraicLiftH F (s ik.1 : ℤ) (le_max_left 1 _) σ
        (symMatrix (2 * m) M_i ik.2 j) }
  slot_indep s₀ := by
    let M : ι → Matrix (Fin 2) (Fin 2) K := fun i => P_mark i * (F_flag.map (Int.castRingHom K))⁻¹
    have hM : ∀ i, (M i).det = 1 := fun i => det_mul_inv_int_eq_one F_flag hF (P_mark i) (hP i)
    have hbase := linearIndependent_symPowMat_of_det_one σ (2 * m) (fun i => (s i : ℤ))
      (fun _ _ h => hs (Int.ofNat.inj h)) M hM s₀
    let eIdx : {ik : ι × Fin (2 * m + 1) // (s ik.1 : ℤ) = s₀} ≃
        {ik : ι × Fin (2 * m + 1) // (s ik.1 : ℤ) = s₀} :=
      { toFun := fun ⟨⟨i, k⟩, hi⟩ => ⟨(i, Fin.rev k), hi⟩
        invFun := fun ⟨⟨i, k⟩, hi⟩ => ⟨(i, Fin.rev k), hi⟩
        left_inv := fun ⟨⟨i, k⟩, hi⟩ => by simp
        right_inv := fun ⟨⟨i, k⟩, hi⟩ => by simp }
    have hli1 := hbase.comp eIdx eIdx.injective
    rw [Fintype.linearIndependent_iff] at hli1 ⊢
    intro c hc
    apply hli1 c
    ext j
    have hj := congrFun hc (Fin.rev j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
    rw [← hj]
    refine Finset.sum_congr rfl fun ik _ => ?_
    congr 1
    change σ (symPowMat (2 * m) (M ik.1.1) (Fin.rev ik.1.2) j) =
      evH F (s ik.1.1 : ℤ) (le_max_left 1 _)
        (algebraicLiftH F (s ik.1.1 : ℤ) (le_max_left 1 _) σ
          (symMatrix (2 * m) (M ik.1.1) ik.1.2 (Fin.rev j)))
    rw [algebraicLiftH_ev, symMatrix_eq_symPowMat_rev, Fin.rev_rev]

set_option maxHeartbeats 800000 in
/-- **Step A (single rank-2 step)** of `lem:E2sym` (`spectral-main.tex` L14095–14186):
advancing `st → update st i₀ (st i₀ + 1)` advances the rank-2 kernel basis `B → B'` and
simultaneously advances `Sym^{2m}` from orders `k * st` to `k * st'` via a sequence of
`(2m)(2m+1)/2` diagonal single-column steps whose weighted pivot sum equals
`J(2m) * (stepPivotVal₂ - z / 2) + (2m + 1) * m^2 * z`. -/
private lemma lem_E2sym_stepA_one {p : Nat.Primes} (F : Fontaine p) {K : Type*} [Field K]
    [CharZero K] [Algebra.IsAlgebraic ℚ K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : K →+* ℂ_[p]) (m : ℕ) (s : ι → ℤ) (hs : Function.Injective s)
    (M : ι → Matrix (Fin 2) (Fin 2) K) (hM : ∀ i, (M i).det = 1)
    (a t : ι → ℕ) (hat : ∀ i, a i ≤ 2 * t i)
    {y : ℝ} (hy : y ∈ ValGroup p)
    (hd₂ : ∀ k : Fin 2, (![y, -y] : Fin 2 → ℝ) k ∈ ValGroup p)
    (hdSym : ∀ k : Fin (2 * m + 1), ((k.val : ℝ) - (m : ℝ)) * (2 * y) ∈ ValGroup p)
    (uSym : Fin (2 * m + 1) → F.Aˣ)
    (huSym : ∀ (k : Fin (2 * m + 1)) (s' : ℤ) {b : ℕ} (hb : 1 ≤ b),
      (shiftUnit F (hdSym k) s' hb : H F s' b) =
        ofAH F s' b (uSym k : F.A) *
          ((shiftUnit F hy s' hb : H F s' b) ^ k.val *
            (shiftUnit F (valGroup_neg hy) s' hb : H F s' b) ^ (2 * m - k.val)))
    (st : ι → ℕ) (hst : ∀ i, st i ≤ a i) (i₀ : ι) (hi₀ : st i₀ < a i₀)
    (B : Matrix (Fin 2) (Fin 2) F.A)
    (hker₂ : kerState F
      (rank2MarkSysZ F σ s hs M hM a (fun i => (2 * m + 3) * (2 * m * t i) + 2 * a i + 2)
        (fun _ => by omega) (fun i => by omega)) hd₂ st =
      LinearMap.range (Matrix.mulVecLin B))
    (hdetB : ∃ uB : F.Aˣ, B.det = (uB : F.A) * ∏ i : ι, ξZ F (s i) ^ st i)
    (hkerSym : kerState F
      (symPowPivotSysZ F σ m s hs M hM (fun i k => m * (2 * t i - a i) + k.val * a i)
        (fun i => (2 * m + 3) * (2 * m * t i) + 2 * a i + 2)
        (fun _ => by omega) (fun i k => B_big_bound m (a i) (t i) (hat i) k))
      hdSym (fun ik => ik.2.val * st ik.1) =
      LinearMap.range (Matrix.mulVecLin
        (Matrix.diagonal (fun k => ((uSym k)⁻¹ : F.Aˣ).val) * symPowMat (2 * m) B))) :
    let B_big : ι → ℕ := fun i => (2 * m + 3) * (2 * m * t i) + 2 * a i + 2
    let hB_pos : ∀ i, 1 ≤ B_big i := fun _ => by dsimp only [B_big]; omega
    let hB_a : ∀ i, a i ≤ B_big i := fun i => by dsimp only [B_big]; omega
    let hB_q : ∀ i (k : Fin (2 * m + 1)), m * (2 * t i - a i) + k.val * a i ≤ B_big i :=
      fun i k => B_big_bound m (a i) (t i) (hat i) k
    let sys₂ := rank2MarkSysZ F σ s hs M hM a B_big hB_pos hB_a
    let sysSym := symPowPivotSysZ F σ m s hs M hM
      (fun i k => m * (2 * t i - a i) + k.val * a i) B_big hB_pos hB_q
    let st' := Function.update st i₀ (st i₀ + 1)
    let z : ℝ := ∑ i ∈ Finset.univ.erase i₀, (st i : ℝ) * contactR p (s i₀) (s i)
    ∃ (B' : Matrix (Fin 2) (Fin 2) F.A) (Lstep : List (ι × Fin (2 * m + 1))),
      kerState F sys₂ hd₂ st' = LinearMap.range (Matrix.mulVecLin B') ∧
      (∃ uB' : F.Aˣ, B'.det = (uB' : F.A) * ∏ i : ι, ξZ F (s i) ^ st' i) ∧
      kerState F sysSym hdSym (fun ik => ik.2.val * st' ik.1) =
        LinearMap.range (Matrix.mulVecLin
          (Matrix.diagonal (fun k => ((uSym k)⁻¹ : F.Aˣ).val) * symPowMat (2 * m) B')) ∧
      (∀ ik : ι × Fin (2 * m + 1), Lstep.count ik = if ik.1 = i₀ then ik.2.val else 0) ∧
      weightedPivotSumFrom F sysSym hdSym (fun ik => ik.2.val * st ik.1) Lstep =
        (dynkinIndex (2 * m) : ℝ) * (stepPivotVal F sys₂ hd₂ st i₀ hi₀ - z / 2) +
          (symRank (2 * m) : ℝ) * ((m : ℝ) ^ 2) * z := by
  intro B_big hB_pos hB_a hB_q sys₂ sysSym st' z
  let n : ℕ := 2 * m
  let s₀ : ℕ → ℤ := fun _ => s i₀
  let s0 : ℤ := s i₀
  let j : ℕ := st i₀
  let B₀ : ℕ := B_big i₀
  have hB₀_pos : 1 ≤ B₀ := hB_pos i₀
  have hj_lt : j < B₀ := lt_of_lt_of_le hi₀ (hB_a i₀)
  -- Step 1: Rank-2 elimination on `B` at `(st, i₀)` to make column 0 the pivot and column 1 vanish.
  let φ₂ := layerMap F sys₂ hd₂ st i₀ hi₀
  have hφ₂_ne := layerMap_ne_zero F sys₂ hd₂ st hst i₀ hi₀
  have hcol₂_mem : ∀ c : Fin 2, B.col c ∈ kerState F sys₂ hd₂ st := fun c => by
    rw [hker₂]; refine ⟨Pi.single c 1, ?_⟩; ext k; simp [Matrix.mulVec_single]
  have hcol₂_ne : φ₂.toFun (B.col 0) ≠ 0 ∨ φ₂.toFun (B.col 1) ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨v, hvK, hv_ne⟩ := hφ₂_ne
    rw [hker₂] at hvK; obtain ⟨w, rfl⟩ := hvK
    have hsum : B.mulVec w = w 0 • B.col 0 + w 1 • B.col 1 := by
      ext k; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    apply hv_ne
    change φ₂.toFun (B.mulVec w) = 0
    rw [hsum, φ₂.map_add' _ _ ((kerState F sys₂ hd₂ st).smul_mem _ (hcol₂_mem 0))
      ((kerState F sys₂ hd₂ st).smul_mem _ (hcol₂_mem 1)),
      φ₂.map_smul' _ _ (hcol₂_mem 0), φ₂.map_smul' _ _ (hcol₂_mem 1), hall.1, hall.2]
    simp
  have hU₂_ex : ∃ U₂ : Matrix (Fin 2) (Fin 2) F.A, IsUnit U₂.det ∧
      φ₂.toFun ((B * U₂).col 0) ≠ 0 ∧ φ₂.toFun ((B * U₂).col 1) = 0 := by
    by_cases hle : ‖φ₂.toFun (B.col 1)‖ ≤ ‖φ₂.toFun (B.col 0)‖
    · have h0_ne : φ₂.toFun (B.col 0) ≠ 0 := by
        rcases hcol₂_ne with h0 | h1
        · exact h0
        · intro h0; rw [h0, norm_zero] at hle; exact h1 (norm_le_zero_iff.mp hle)
      let q : F.A := brZ F s0 (φ₂.toFun (B.col 1) / φ₂.toFun (B.col 0))
      have hq : θZ F s0 q = φ₂.toFun (B.col 1) / φ₂.toFun (B.col 0) :=
        θZ_brZ F s0 (by rw [norm_div]; exact div_le_one_of_le₀ hle (norm_nonneg _))
      let U₂ : Matrix (Fin 2) (Fin 2) F.A := !![1, -q; 0, 1]
      refine ⟨U₂, by simp [U₂, Matrix.det_fin_two], ?_, ?_⟩
      · have hcol0 : (B * U₂).col 0 = B.col 0 := by
          ext k; simp [U₂, Matrix.col, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hcol0]; exact h0_ne
      · have hcol1 : (B * U₂).col 1 = B.col 1 - q • B.col 0 := by
          ext k; simp [U₂, Matrix.col, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, add_comm, mul_comm]
        rw [hcol1, φ₂.apply_sub (hcol₂_mem 1) ((kerState F sys₂ hd₂ st).smul_mem _ (hcol₂_mem 0)),
          φ₂.map_smul' _ _ (hcol₂_mem 0), hq, div_mul_cancel₀ _ h0_ne, sub_self]
    · have h1_ne : φ₂.toFun (B.col 1) ≠ 0 := by
        intro h1; rw [h1, norm_zero] at hle; exact hle (norm_nonneg _)
      have hle' : ‖φ₂.toFun (B.col 0)‖ ≤ ‖φ₂.toFun (B.col 1)‖ := le_of_not_ge hle
      let q : F.A := brZ F s0 (φ₂.toFun (B.col 0) / φ₂.toFun (B.col 1))
      have hq : θZ F s0 q = φ₂.toFun (B.col 0) / φ₂.toFun (B.col 1) :=
        θZ_brZ F s0 (by rw [norm_div]; exact div_le_one_of_le₀ hle' (norm_nonneg _))
      let U₂ : Matrix (Fin 2) (Fin 2) F.A := !![0, 1; 1, -q]
      refine ⟨U₂, by simp [U₂, Matrix.det_fin_two], ?_, ?_⟩
      · have hcol0 : (B * U₂).col 0 = B.col 1 := by
          ext k; simp [U₂, Matrix.col, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hcol0]; exact h1_ne
      · have hcol1 : (B * U₂).col 1 = B.col 0 - q • B.col 1 := by
          ext k; simp [U₂, Matrix.col, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, mul_comm]
        rw [hcol1, φ₂.apply_sub (hcol₂_mem 0) ((kerState F sys₂ hd₂ st).smul_mem _ (hcol₂_mem 1)),
          φ₂.map_smul' _ _ (hcol₂_mem 1), hq, div_mul_cancel₀ _ h1_ne, sub_self]
  obtain ⟨U₂, hU₂_det, hX_ne, h1_zero⟩ := hU₂_ex
  let B₁ : Matrix (Fin 2) (Fin 2) F.A := B * U₂
  have hU₂_unit : IsUnit U₂ := (Matrix.isUnit_iff_isUnit_det U₂).mpr hU₂_det
  have hker₂_B₁ : kerState F sys₂ hd₂ st = LinearMap.range (Matrix.mulVecLin B₁) := by
    rw [hker₂]
    obtain ⟨uM, huM⟩ := hU₂_unit
    ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, B₁]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨(uM⁻¹ : (Matrix (Fin 2) (Fin 2) F.A)ˣ).val.mulVec w, ?_⟩
      rw [Matrix.mulVec_mulVec, ← huM, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    · rintro ⟨w, rfl⟩
      exact ⟨U₂.mulVec w, by rw [Matrix.mulVec_mulVec]⟩
  have hφ₂_elim := semilin_pivotVal_and_ker_of_single_col F φ₂ B₁ hker₂_B₁ 0 hX_ne
    (fun l hl => by
      fin_cases l
      · exact absurd rfl hl
      · exact h1_zero)
  set X : ℂ_[p] := φ₂.toFun (B₁.col 0)
  have hstep₂_val : stepPivotVal F sys₂ hd₂ st i₀ hi₀ = (p.val : ℝ) ^ (-s0) * νR X := by
    unfold stepPivotVal; rw [hφ₂_elim.1]
  let Dstep₂ : Matrix (Fin 2) (Fin 2) F.A := !![ξZ F s0, 0; 0, 1]
  have hDstep₂_eq : Matrix.diagonal (fun l : Fin 2 => if l = 0 then ξZ F s0 else 1) = Dstep₂ := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [Dstep₂]
  let B' : Matrix (Fin 2) (Fin 2) F.A := B₁ * Dstep₂
  have hker₂' : kerState F sys₂ hd₂ st' = LinearMap.range (Matrix.mulVecLin B') := by
    rw [show st' = Function.update st i₀ (st i₀ + 1) from rfl, ← layerMap_kerSubmod F sys₂ hd₂ st i₀ hi₀,
      hφ₂_elim.2, hDstep₂_eq]
  have hdetB' : ∃ uB' : F.Aˣ, B'.det = (uB' : F.A) * ∏ i : ι, ξZ F (s i) ^ st' i := by
    obtain ⟨uB, huB⟩ := hdetB
    obtain ⟨uU, huU⟩ := hU₂_det
    refine ⟨uB * uU, ?_⟩
    have hDdet : Dstep₂.det = ξZ F s0 := by simp [Dstep₂, Matrix.det_fin_two]
    have hprod_upd : ∏ i : ι, ξZ F (s i) ^ st' i =
        ξZ F s0 * ∏ i : ι, ξZ F (s i) ^ st i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun i => ξZ F (s i) ^ st i) (Finset.mem_univ i₀)]
      have hrest : ∏ i ∈ Finset.univ.erase i₀, ξZ F (s i) ^ st' i =
          ∏ i ∈ Finset.univ.erase i₀, ξZ F (s i) ^ st i :=
        Finset.prod_congr rfl fun i hi => by
          rw [show st' i = st i from Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _]
      rw [hrest, show st' i₀ = st i₀ + 1 from Function.update_self _ _ _, pow_succ]; ring
    rw [Matrix.det_mul, Matrix.det_mul, huB, ← huU, hDdet, hprod_upd, Units.val_mul]
    ring
  -- Step 2: Factor `C₁ = M_H * D₂ * B₁ = !![ξ^j, 0; 0, 1] * T` in `Matrix (Fin 2) (Fin 2) (H F s0 B₀)`
  -- and compute `νR X + νR Y = p^{s0} * z`.
  let M_H : Matrix (Fin 2) (Fin 2) (H F s0 B₀) := (M i₀).map (algebraicLiftH F s0 hB₀_pos σ)
  have hM_H_det : M_H.det = 1 := by
    have h1 := (RingHom.map_det (algebraicLiftH F s0 hB₀_pos σ) (M i₀)).symm
    change M_H.det = algebraicLiftH F s0 hB₀_pos σ (M i₀).det at h1
    rw [h1, hM i₀, map_one]
  let D₂ : Matrix (Fin 2) (Fin 2) (H F s0 B₀) :=
    !![(shiftUnit F hy s0 hB₀_pos : H F s0 B₀), 0;
       0, (shiftUnit F (valGroup_neg hy) s0 hB₀_pos : H F s0 B₀)]
  let C₁ : Matrix (Fin 2) (Fin 2) (H F s0 B₀) := M_H * D₂ * B₁.map (ofAH F s0 B₀)
  have hC₁_row0 : ∀ c : Fin 2, C₁ 0 c = evalRow F (sys₂.rows i₀) hd₂ (B₁.col c) := by
    intro c
    simp only [C₁, M_H, D₂, evalRow, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add]
    rfl
  have hT0_ex : ∀ c : Fin 2, ∃ t₀ : H F s0 B₀,
      C₁ 0 c = ofAH F s0 B₀ (ξZ F s0) ^ j * t₀ ∧
      evH F s0 hB₀_pos t₀ = φ₂.toFun (B₁.col c) := by
    intro c
    have hmem : B₁.col c ∈ kerState F sys₂ hd₂ st := by
      rw [hker₂_B₁]; refine ⟨Pi.single c 1, ?_⟩; ext k; simp [Matrix.mulVec_single]
    have hdvd : ofAH F s0 B₀ (ξZ F s0) ^ j ∣ C₁ 0 c := by rw [hC₁_row0 c]; exact hmem i₀
    obtain ⟨w, hw⟩ := (redH_eq_zero_iff_exists_xi_pow F s0 hj_lt.le _).mp
      ((redH_eq_zero_iff_dvd F s0 hj_lt.le _).mpr hdvd)
    refine ⟨mkH F s0 B₀ w, ?_, ?_⟩
    · rw [hw]; change mkH F s0 B₀ (toAinvp F (ξZ F s0) ^ j * w) =
        mkH F s0 B₀ (toAinvp F (ξZ F s0)) ^ j * mkH F s0 B₀ w
      rw [map_mul, map_pow]
    · change evH F s0 hB₀_pos (mkH F s0 B₀ w) = layerEval F s0 hj_lt (evalRow F (sys₂.rows i₀) hd₂ (B₁.col c))
      rw [← hC₁_row0 c, hw, layerEval_mk_xi_pow, evH_mkH]
  choose T0 hT0_mul hT0_ev using hT0_ex
  let T : Matrix (Fin 2) (Fin 2) (H F s0 B₀) := !![T0 0, T0 1; C₁ 1 0, C₁ 1 1]
  have hC₁_fac : C₁ = !![ofAH F s0 B₀ (ξZ F s0) ^ j, 0; 0, 1] * T := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [T, Matrix.mul_apply, Fin.sum_univ_two, hT0_mul 0, hT0_mul 1]
  have hT01_ev : evH F s0 hB₀_pos (T 0 1) = 0 := by
    change evH F s0 hB₀_pos (T0 1) = 0
    rw [hT0_ev 1, h1_zero]
  have hT01_dvd : ofAH F s0 B₀ (ξZ F s0) ∣ T 0 1 := by
    have h1 := (redH_one_eq_zero_iff_evH F s0 hB₀_pos (T 0 1)).mpr hT01_ev
    have h2 := (redH_eq_zero_iff_dvd F s0 hB₀_pos (T 0 1)).mp h1
    simpa [pow_one] using h2
  set Y : ℂ_[p] := evH F s0 hB₀_pos (T 1 1)
  have hT_det_ev : evH F s0 hB₀_pos T.det = X * Y := by
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, hT01_ev, zero_mul, sub_zero]
    change evH F s0 hB₀_pos (T0 0) * Y = X * Y
    rw [hT0_ev 0]
  -- Compute `X * Y` from `det C₁` using `layerEval_ofAH_xi_pow_mul`.
  have hXY_eq : ∃ u₁ : F.Aˣ, X * Y =
      evH F s0 hB₀_pos D₂.det * θZ F s0 (u₁ : F.A) *
        ∏ i ∈ Finset.univ.erase i₀, θZ F s0 (ξZ F (s i)) ^ st i := by
    obtain ⟨uB, huB⟩ := hdetB
    obtain ⟨uU, huU⟩ := hU₂_det
    refine ⟨uB * uU, ?_⟩
    have hdet1 : C₁.det = ofAH F s0 B₀ (ξZ F s0) ^ j * T.det := by
      rw [hC₁_fac, Matrix.det_mul]; simp [Matrix.det_fin_two]
    have hdet2 : C₁.det = ofAH F s0 B₀ (ξZ F s0) ^ j *
        (D₂.det * ofAH F s0 B₀ ((uB * uU : F.Aˣ) : F.A) *
          ∏ i ∈ Finset.univ.erase i₀, ofAH F s0 B₀ (ξZ F (s i)) ^ st i) := by
      have hB1_det : B₁.det = ((uB * uU : F.Aˣ) : F.A) * ∏ i : ι, ξZ F (s i) ^ st i := by
        rw [Matrix.det_mul, huB, ← huU, Units.val_mul]; ring
      have hmapB1 : (B₁.map (ofAH F s0 B₀)).det = ofAH F s0 B₀ B₁.det :=
        (RingHom.map_det (ofAH F s0 B₀) B₁).symm
      rw [show C₁.det = M_H.det * D₂.det * (B₁.map (ofAH F s0 B₀)).det from by
            simp only [C₁, Matrix.det_mul],
        hM_H_det, one_mul, hmapB1, hB1_det, map_mul, map_prod,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      simp only [map_pow]
      ring
    have hle1 := congrArg (layerEval F s0 hj_lt) (hdet1.symm.trans hdet2)
    rw [layerEval_ofAH_xi_pow_mul, layerEval_ofAH_xi_pow_mul, hT_det_ev] at hle1
    rw [hle1, map_mul, map_mul, evH_ofAH, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => by rw [map_pow, evH_ofAH]
  obtain ⟨u₁, hXY_prod⟩ := hXY_eq
  have hD₂_det_ne : evH F s0 hB₀_pos D₂.det ≠ 0 := by
    rw [show D₂.det = (shiftUnit F hy s0 hB₀_pos : H F s0 B₀) *
          (shiftUnit F (valGroup_neg hy) s0 hB₀_pos : H F s0 B₀) from by
          simp [D₂, Matrix.det_fin_two], map_mul]
    exact mul_ne_zero (evH_shiftUnit_ne F hy s0 hB₀_pos)
      (evH_shiftUnit_ne F (valGroup_neg hy) s0 hB₀_pos)
  have hD₂_det_νR : νR (evH F s0 hB₀_pos D₂.det) = 0 := by
    rw [show D₂.det = (shiftUnit F hy s0 hB₀_pos : H F s0 B₀) *
          (shiftUnit F (valGroup_neg hy) s0 hB₀_pos : H F s0 B₀) from by
          simp [D₂, Matrix.det_fin_two],
      map_mul, νR_mul (evH_shiftUnit_ne F hy s0 hB₀_pos)
        (evH_shiftUnit_ne F (valGroup_neg hy) s0 hB₀_pos),
      νR_evH_shiftUnit F hy s0 hB₀_pos, νR_evH_shiftUnit F (valGroup_neg hy) s0 hB₀_pos]
    ring
  have hu₁_ne : θZ F s0 (u₁ : F.A) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_θZ_unit]; exact one_ne_zero)
  have hprod_ne : ∏ i ∈ Finset.univ.erase i₀, θZ F s0 (ξZ F (s i)) ^ st i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi =>
      pow_ne_zero _ (θZ_ξZ_ne_zero F (fun h => (Finset.mem_erase.mp hi).1 (hs h.symm)))
  have hXY_ne : X * Y ≠ 0 := by
    rw [hXY_prod]; exact mul_ne_zero (mul_ne_zero hD₂_det_ne hu₁_ne) hprod_ne
  have hY_ne : Y ≠ 0 := (mul_ne_zero_iff.mp hXY_ne).2
  have hXY_val : (p.val : ℝ) ^ (-s0) * νR Y = z - stepPivotVal F sys₂ hd₂ st i₀ hi₀ := by
    have hν : νR (X * Y) = ∑ i ∈ Finset.univ.erase i₀, (st i : ℝ) * νR (θZ F s0 (ξZ F (s i))) := by
      rw [hXY_prod, νR_mul (mul_ne_zero hD₂_det_ne hu₁_ne) hprod_ne,
        νR_mul hD₂_det_ne hu₁_ne, hD₂_det_νR, νR_θZ_unit, zero_add, zero_add]
      -- `νR (∏_i x_i ^ e_i) = ∑_i e_i * νR x_i`
      have hν_prod : ∀ (S : Finset ι), (∀ i ∈ S, i ≠ i₀) →
          νR (∏ i ∈ S, θZ F s0 (ξZ F (s i)) ^ st i) =
            ∑ i ∈ S, (st i : ℝ) * νR (θZ F s0 (ξZ F (s i))) := by
        intro S
        induction S using Finset.induction with
        | empty => intro _; simp [νR]
        | insert a S ha ih =>
          intro hne
          have ha_ne : θZ F s0 (ξZ F (s a)) ≠ 0 :=
            θZ_ξZ_ne_zero F (fun h => hne a (Finset.mem_insert_self a S) (hs h.symm))
          have hS_ne : ∏ i ∈ S, θZ F s0 (ξZ F (s i)) ^ st i ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun i hi =>
              pow_ne_zero _ (θZ_ξZ_ne_zero F (fun h => hne i (Finset.mem_insert_of_mem hi) (hs h.symm)))
          rw [Finset.prod_insert ha, Finset.sum_insert ha,
            νR_mul (pow_ne_zero _ ha_ne) hS_ne,
            ih (fun i hi => hne i (Finset.mem_insert_of_mem hi))]
          congr 1
          unfold νR; rw [norm_pow, Real.log_pow]; ring
      exact hν_prod (Finset.univ.erase i₀) (fun i hi => (Finset.mem_erase.mp hi).1)
    rw [νR_mul hX_ne hY_ne] at hν
    have hz_eq : (p.val : ℝ) ^ (-s0) * νR X + (p.val : ℝ) ^ (-s0) * νR Y = z := by
      calc (p.val : ℝ) ^ (-s0) * νR X + (p.val : ℝ) ^ (-s0) * νR Y
          = (p.val : ℝ) ^ (-s0) * (νR X + νR Y) := by ring
        _ = (p.val : ℝ) ^ (-s0) * ∑ i ∈ Finset.univ.erase i₀,
              (st i : ℝ) * νR (θZ F s0 (ξZ F (s i))) := by rw [hν]
        _ = ∑ i ∈ Finset.univ.erase i₀, (st i : ℝ) * ((p.val : ℝ) ^ (-s0) * νR (θZ F s0 (ξZ F (s i)))) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = z := Finset.sum_congr rfl fun i hi => by
              rw [wContact_θZ_ξZ F (fun h => (Finset.mem_erase.mp hi).1 (hs h.symm))]
    rw [hstep₂_val]; linarith
  -- Step 3: Set up `Sym^n` matrix identity at `i₀`.
  let D_uInv : Matrix (Fin (n + 1)) (Fin (n + 1)) F.A :=
    Matrix.diagonal (fun k => ((uSym k)⁻¹ : F.Aˣ).val)
  let Bsym₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) F.A := D_uInv * symPowMat n B₁
  have hkerSym_B₁ : kerState F sysSym hdSym (fun ik => ik.2.val * st ik.1) =
      LinearMap.range (Matrix.mulVecLin Bsym₁) := by
    rw [hkerSym]
    have hU_sym : IsUnit (symPowMat n U₂) := symPowMat_isUnit n hU₂_unit
    obtain ⟨uS, huS⟩ := hU_sym
    ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Bsym₁, B₁, symPowMat_mul, ← Matrix.mul_assoc]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨(uS⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) F.A)ˣ).val.mulVec w, ?_⟩
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc _ (symPowMat n U₂), ← huS, Units.mul_inv, Matrix.mul_one]
    · rintro ⟨w, rfl⟩
      exact ⟨(symPowMat n U₂).mulVec w, by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
  -- `evalRow` of row `(i₀, k)` on column `l` of `Bsym₁` equals `(ofAH ξ)^(k * j) * symPowMat n T k l`.
  have heval_Bsym₁ : ∀ (k l : Fin (n + 1)),
      evalRow F (sysSym.rows (i₀, k)) hdSym (Bsym₁.col l) =
        ofAH F s0 B₀ (ξZ F s0) ^ (k.val * j) * symPowMat n T k l := by
    intro k l
    let D_sym : Matrix (Fin (n + 1)) (Fin (n + 1)) (H F s0 B₀) :=
      Matrix.diagonal (fun c => (shiftUnit F (hdSym c) s0 hB₀_pos : H F s0 B₀))
    have hD_fac : D_sym * D_uInv.map (ofAH F s0 B₀) = symPowMat n D₂ := by
      ext r c
      simp only [D_sym, D_uInv, D₂, symPowMat_diagonal, Matrix.diagonal_mul, Matrix.map_apply,
        Matrix.diagonal_apply]
      by_cases hrc : r = c
      · subst hrc
        simp only [↓reduceIte, huSym r s0 hB₀_pos]
        calc ofAH F s0 B₀ (uSym r : F.A) *
              ((shiftUnit F hy s0 hB₀_pos : H F s0 B₀) ^ r.val *
                (shiftUnit F (valGroup_neg hy) s0 hB₀_pos : H F s0 B₀) ^ (n - r.val)) *
              ofAH F s0 B₀ ((uSym r)⁻¹ : F.Aˣ).val
            = (ofAH F s0 B₀ (uSym r : F.A) * ofAH F s0 B₀ ((uSym r)⁻¹ : F.Aˣ).val) *
              ((shiftUnit F hy s0 hB₀_pos : H F s0 B₀) ^ r.val *
                (shiftUnit F (valGroup_neg hy) s0 hB₀_pos : H F s0 B₀) ^ (n - r.val)) := by ring
          _ = (shiftUnit F hy s0 hB₀_pos : H F s0 B₀) ^ r.val *
                (shiftUnit F (valGroup_neg hy) s0 hB₀_pos : H F s0 B₀) ^ (n - r.val) := by
              rw [← map_mul, Units.mul_inv, map_one, one_mul]
      · simp [hrc]
    have hmat_prod : symPowMat n M_H * D_sym * Bsym₁.map (ofAH F s0 B₀) =
        Matrix.diagonal (fun r : Fin (n + 1) => ofAH F s0 B₀ (ξZ F s0) ^ (r.val * j)) *
          symPowMat n T := by
      have hmap_Bsym₁ : Bsym₁.map (ofAH F s0 B₀) =
          D_uInv.map (ofAH F s0 B₀) * (symPowMat n B₁).map (ofAH F s0 B₀) := by
        change (ofAH F s0 B₀).mapMatrix (D_uInv * symPowMat n B₁) = _
        rw [map_mul]; rfl
      rw [hmap_Bsym₁, ← Matrix.mul_assoc, Matrix.mul_assoc (symPowMat n M_H) D_sym, hD_fac,
        symPowMat_map, ← symPowMat_mul, ← symPowMat_mul]
      change symPowMat n C₁ = _
      rw [hC₁_fac, symPowMat_mul, symPowMat_diagonal]
      congr 1
      ext r c
      by_cases hrc : r = c
      · subst hrc; simp [one_pow, ← pow_mul, mul_comm]
      · simp [hrc]
    have hlhs : evalRow F (sysSym.rows (i₀, k)) hdSym (Bsym₁.col l) =
        (symPowMat n M_H * D_sym * Bsym₁.map (ofAH F s0 B₀)) k l := by
      simp only [evalRow, Matrix.mul_apply, D_sym, Matrix.diagonal_apply, Matrix.map_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.col_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hM_entry : (sysSym.rows (i₀, k)).row c = symPowMat n M_H k c := by
        change algebraicLiftH F s0 hB₀_pos σ (symPowMat n (M i₀) k c) =
          symPowMat n ((M i₀).map (algebraicLiftH F s0 hB₀_pos σ)) k c
        rw [← symPowMat_map]
        rfl
      rw [hM_entry]
    rw [hlhs, hmat_prod, Matrix.diagonal_mul]
  -- Step 4: Offset loop `b = 0, ..., n` with inner decreasing-`k₀` loop `cnt = 0, ..., n - b`.
  let expAt (b cnt : ℕ) (l : Fin (n + 1)) : ℕ :=
    if n - cnt < l.val then b + 1 else min b l.val
  let stAt (b cnt : ℕ) : ι × Fin (n + 1) → ℕ := fun ik =>
    if ik.1 = i₀ then ik.2.val * st i₀ + expAt b cnt ik.2 else ik.2.val * st ik.1
  let BAt (b cnt : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) F.A :=
    Bsym₁ * Matrix.diagonal (fun l : Fin (n + 1) => ξZ F s0 ^ expAt b cnt l)
  -- Inner loop at fixed offset `b < n`:
  have hinner : ∀ (b : ℕ), b < n →
      ∀ (cnt : ℕ), cnt ≤ n - b →
        kerState F sysSym hdSym (stAt b 0) = LinearMap.range (Matrix.mulVecLin (BAt b 0)) →
        ∃ L : List (ι × Fin (n + 1)),
          kerState F sysSym hdSym (stAt b cnt) = LinearMap.range (Matrix.mulVecLin (BAt b cnt)) ∧
          (∀ ik : ι × Fin (n + 1), L.count ik =
            if ik.1 = i₀ ∧ n - cnt < ik.2.val then 1 else 0) ∧
          weightedPivotSumFrom F sysSym hdSym (stAt b 0) L =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => n - cnt < k.val),
              ((k.val : ℝ) * stepPivotVal F sys₂ hd₂ st i₀ hi₀ +
                ((n : ℝ) - (k.val : ℝ)) * (z - stepPivotVal F sys₂ hd₂ st i₀ hi₀)) := by
    intro b hb cnt
    induction cnt with
    | zero =>
      intro _ hker0
      refine ⟨[], hker0, fun ik => ?_, ?_⟩
      · have hnot : ¬ (n < ik.2.val) := Nat.not_lt.mpr (Nat.lt_succ_iff.mp ik.2.isLt)
        simp [hnot]
      · have hemp : Finset.univ.filter (fun k : Fin (n + 1) => n - 0 < k.val) = ∅ := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          have := k.isLt; omega
        rw [hemp, Finset.sum_empty]; rfl
    | succ cnt ih =>
      intro hcnt_le hker0
      have hcnt_lt : cnt < n - b := Nat.lt_of_succ_le hcnt_le
      obtain ⟨L_prev, hker_prev, hcnt_prev, hsum_prev⟩ := ih (Nat.le_of_succ_le hcnt_le) hker0
      let k₀ : Fin (n + 1) := ⟨n - cnt, by omega⟩
      have hb_lt_k₀ : b < k₀.val := by dsimp only [k₀]; omega
      have hst_k₀ : stAt b cnt (i₀, k₀) = k₀.val * j + b := by
        simp only [stAt, expAt, ↓reduceIte, k₀, Nat.lt_irrefl]
        rw [min_eq_left (by omega)]
      have hk₀_lt_ord : stAt b cnt (i₀, k₀) < (sysSym.rows (i₀, k₀)).order := by
        rw [hst_k₀]
        change k₀.val * j + b < m * (2 * t i₀ - a i₀) + k₀.val * a i₀
        have h1 : k₀.val * j + k₀.val = k₀.val * (j + 1) := by ring
        have h2 : k₀.val * (j + 1) ≤ k₀.val * a i₀ := Nat.mul_le_mul_left _ hi₀
        omega
      let φk := layerMap F sysSym hdSym (stAt b cnt) (i₀, k₀) hk₀_lt_ord
      have hle_tr : ∀ {j₁ j₂ : ℕ} (_ : j₁ = j₂) (h₁ : j₁ < B₀) (h₂ : j₂ < B₀) (zH : H F s0 B₀),
          layerEval F s0 h₁ zH = layerEval F s0 h₂ zH := by
        rintro _ _ rfl _ _ _; rfl
      have heval_col : ∀ l : Fin (n + 1),
          evalRow F (sysSym.rows (i₀, k₀)) hdSym ((BAt b cnt).col l) =
            ofAH F s0 B₀ (ξZ F s0) ^ (k₀.val * j) *
              (ofAH F s0 B₀ (ξZ F s0) ^ expAt b cnt l * symPowMat n T k₀ l) := by
        intro l
        have hcol_eq : (BAt b cnt).col l = ξZ F s0 ^ expAt b cnt l • Bsym₁.col l := by
          ext r; simp [BAt, Matrix.col, Matrix.mul_diagonal, mul_comm]
        rw [hcol_eq, evalRow_smul, heval_Bsym₁ k₀ l, map_pow]; ring
      have hφk_k₀ : φk.toFun ((BAt b cnt).col k₀) = X ^ k₀.val * Y ^ (n - k₀.val) := by
        have hexp_k₀ : expAt b cnt k₀ = b := by
          simp only [expAt, k₀, Nat.lt_irrefl, ↓reduceIte]
          exact min_eq_left (by omega)
        have hlt_B₀ : k₀.val * j + b < B₀ := by
          rw [← hst_k₀]; exact lt_of_lt_of_le hk₀_lt_ord (sysSym.rows (i₀, k₀)).order_le
        have hrew : evalRow F (sysSym.rows (i₀, k₀)) hdSym ((BAt b cnt).col k₀) =
            ofAH F s0 B₀ (ξZ F s0) ^ (k₀.val * j + b) * symPowMat n T k₀ k₀ := by
          rw [heval_col k₀, hexp_k₀, ← mul_assoc]
          congr 1; exact (pow_add _ _ _).symm
        have hle_eq : φk.toFun ((BAt b cnt).col k₀) =
            layerEval F s0 hlt_B₀ (evalRow F (sysSym.rows (i₀, k₀)) hdSym ((BAt b cnt).col k₀)) :=
          hle_tr hst_k₀ (lt_of_lt_of_le hk₀_lt_ord (sysSym.rows (i₀, k₀)).order_le) hlt_B₀ _
        rw [hle_eq, hrew, layerEval_ofAH_xi_pow_mul]
        have hmapT : evH F s0 hB₀_pos (symPowMat n T k₀ k₀) =
            symPowMat n (T.map (evH F s0 hB₀_pos)) k₀ k₀ := by
          have := congrFun (congrFun (symPowMat_map (evH F s0 hB₀_pos) n T) k₀) k₀
          exact this
        rw [hmapT, symPowMat_diag_of_01_eq_zero n (M := T.map (evH F s0 hB₀_pos)) (by
          simpa using hT01_ev) k₀]
        change (evH F s0 hB₀_pos (T0 0)) ^ k₀.val * Y ^ (n - k₀.val) = _
        rw [hT0_ev 0]
      have hφk_k₀_ne : φk.toFun ((BAt b cnt).col k₀) ≠ 0 := by
        rw [hφk_k₀]; exact mul_ne_zero (pow_ne_zero _ hX_ne) (pow_ne_zero _ hY_ne)
      have hφk_other : ∀ l : Fin (n + 1), l ≠ k₀ → φk.toFun ((BAt b cnt).col l) = 0 := by
        intro l hl
        have hlt_B₀ : k₀.val * j + b < B₀ := by
          rw [← hst_k₀]; exact lt_of_lt_of_le hk₀_lt_ord (sysSym.rows (i₀, k₀)).order_le
        have hle_eq : φk.toFun ((BAt b cnt).col l) =
            layerEval F s0 hlt_B₀ (evalRow F (sysSym.rows (i₀, k₀)) hdSym ((BAt b cnt).col l)) :=
          hle_tr hst_k₀ (lt_of_lt_of_le hk₀_lt_ord (sysSym.rows (i₀, k₀)).order_le) hlt_B₀ _
        rw [hle_eq]
        apply layerEval_of_dvd_succ F s0 hlt_B₀
        have hpow : ofAH F s0 B₀ (ξZ F s0) ^ (k₀.val * j + b + 1) =
            ofAH F s0 B₀ (ξZ F s0) ^ (k₀.val * j) * ofAH F s0 B₀ (ξZ F s0) ^ (b + 1) :=
          (congrArg (ofAH F s0 B₀ (ξZ F s0) ^ ·) (by omega)).trans (pow_add _ _ _)
        rw [heval_col l, hpow]
        refine mul_dvd_mul_left _ ?_
        by_cases hgt : n - cnt < l.val
        · -- Case `l > k₀`: `expAt b cnt l = b + 1`.
          have hexp : expAt b cnt l = b + 1 := by simp [expAt, hgt]
          rw [hexp]; exact dvd_mul_right _ _
        · have hl_lt : l.val < k₀.val := by
            have hne : l.val ≠ k₀.val := fun h => hl (Fin.ext h)
            dsimp only [k₀] at hne ⊢; omega
          have hexp : expAt b cnt l = min b l.val := by simp [expAt, hgt]
          rw [hexp]
          by_cases hlb : l.val ≤ b
          · -- Case `l ≤ b < k₀`: `symPowMat_offset_column_dvd`.
            exact (symPowMat_offset_column_dvd n T hT01_dvd b k₀ l).1 hlb hb_lt_k₀
          · -- Case `b < l < k₀`: `expAt = b` and `ξ ∣ symPowMat n T k₀ l`.
            have hbl : b < l.val := Nat.lt_of_not_ge hlb
            have hps : ofAH F s0 B₀ (ξZ F s0) ^ (b + 1) =
                ofAH F s0 B₀ (ξZ F s0) ^ b * ofAH F s0 B₀ (ξZ F s0) := pow_succ _ _
            rw [min_eq_left hbl.le, hps]
            refine mul_dvd_mul_left _ ?_
            have hd1 := symPowMat_dvd_of_dvd_01 n T hT01_dvd k₀ l
            have hd2 : ofAH F s0 B₀ (ξZ F s0) ∣ ofAH F s0 B₀ (ξZ F s0) ^ (k₀.val - l.val) :=
              dvd_pow_self _ (by omega)
            exact hd2.trans hd1
      have helim := semilin_pivotVal_and_ker_of_single_col F φk (BAt b cnt) hker_prev k₀ hφk_k₀_ne hφk_other
      have hst_upd : Function.update (stAt b cnt) (i₀, k₀) (stAt b cnt (i₀, k₀) + 1) =
          stAt b (cnt + 1) := by
        ext ⟨i, k⟩
        by_cases hik : (i, k) = (i₀, k₀)
        · rw [hik, Function.update_self, hst_k₀]
          simp only [stAt, expAt, ↓reduceIte]
          have hgt : n - (cnt + 1) < k₀.val := by dsimp only [k₀]; omega
          rw [ite_eq_left hgt]; dsimp only [j]; ring
        · rw [Function.update_of_ne hik]
          by_cases hi : i = i₀
          · subst hi
            have hk_ne : k.val ≠ n - cnt := fun h => hik (Prod.ext rfl (Fin.ext h))
            have hiff : n - cnt < k.val ↔ n - (cnt + 1) < k.val := by omega
            simp only [stAt, expAt, ↓reduceIte, hiff]
          · simp [stAt, hi]
      have hB_upd : BAt b cnt * Matrix.diagonal (fun l : Fin (n + 1) => if l = k₀ then ξZ F s0 else 1) =
          BAt b (cnt + 1) := by
        simp only [BAt, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
        congr 2; ext l
        by_cases hlk : l = k₀
        · subst hlk
          have h1 : expAt b cnt k₀ = b := by
            simp only [expAt, k₀, Nat.lt_irrefl, ↓reduceIte]
            exact min_eq_left (by omega)
          have h2 : expAt b (cnt + 1) k₀ = b + 1 := by
            have hgt : n - (cnt + 1) < k₀.val := by dsimp only [k₀]; omega
            simp [expAt, hgt]
          simp [h1, h2, pow_succ]
        · have hl_ne : l.val ≠ n - cnt := fun h => hlk (Fin.ext h)
          have hiff : n - cnt < l.val ↔ n - (cnt + 1) < l.val := by omega
          simp [hlk, expAt, hiff]
      have hker_next : kerState F sysSym hdSym (stAt b (cnt + 1)) =
          LinearMap.range (Matrix.mulVecLin (BAt b (cnt + 1))) := by
        rw [← hst_upd, ← layerMap_kerSubmod F sysSym hdSym (stAt b cnt) (i₀, k₀) hk₀_lt_ord,
          helim.2, hB_upd]
      refine ⟨L_prev ++ [(i₀, k₀)], hker_next, fun ik => ?_, ?_⟩
      · rw [List.count_append, hcnt_prev ik]
        by_cases hik : ik = (i₀, k₀)
        · subst hik
          have h1 : ¬ (n - cnt < k₀.val) := by dsimp only [k₀]; omega
          have h2 : n - (cnt + 1) < k₀.val := by dsimp only [k₀]; omega
          simp [h1, h2]
        · rw [List.count_cons_of_ne (Ne.symm hik), List.count_nil, add_zero]
          by_cases hi : ik.1 = i₀
          · have hk_ne : ik.2.val ≠ n - cnt := fun h => hik (Prod.ext hi (Fin.ext h))
            have hiff : n - cnt < ik.2.val ↔ n - (cnt + 1) < ik.2.val := by omega
            simp [hi, hiff]
          · simp [hi]
      · -- Weighted pivot sum for `L_prev ++ [(i₀, k₀)]`.
        have hst_from : (fun ik : sysSym.ι => stAt b 0 ik + @List.count sysSym.ι instBEqOfDecidableEq ik L_prev) =
            stAt b cnt := by
          ext ⟨i, k⟩
          rw [list_count_beq_eq, hcnt_prev (i, k)]
          have hnot0 : ¬ (n < k.val) := Nat.not_lt.mpr (Nat.lt_succ_iff.mp k.isLt)
          by_cases hi : i = i₀
          · subst hi
            by_cases hgt : n - cnt < k.val
            · have hb_le : b ≤ k.val := by omega
              simp [stAt, expAt, hgt, hnot0, min_eq_left hb_le]; omega
            · simp [stAt, expAt, hgt, hnot0]
          · simp [stAt, hi]
        have hvalid : ∀ ik : sysSym.ι,
            stAt b 0 ik + @List.count sysSym.ι instBEqOfDecidableEq ik (L_prev ++ [(i₀, k₀)]) ≤
              (sysSym.rows ik).order := by
          rintro ⟨i, k⟩
          rw [list_count_beq_eq, List.count_append, ← list_count_beq_eq, ← add_assoc]
          have h1 := congrFun hst_from (i, k)
          rw [h1]
          by_cases hik : (i, k) = (i₀, k₀)
          · rcases Prod.mk.inj hik with ⟨rfl, rfl⟩
            simp only [List.count_cons_self, List.count_nil]; omega
          · rw [List.count_cons_of_ne (Ne.symm hik), List.count_nil, add_zero]
            by_cases hi : i = i₀
            · subst hi
              simp only [stAt, ↓reduceIte]
              change k.val * st i + expAt b cnt k ≤ m * (2 * t i - a i) + k.val * a i
              have hexp_le : expAt b cnt k ≤ k.val := by
                dsimp only [expAt]; split_ifs with hgt
                · omega
                · exact min_le_right b k.val
              have h2 : k.val * st i + k.val = k.val * (st i + 1) := by ring
              have h3 : k.val * (st i + 1) ≤ k.val * a i := Nat.mul_le_mul_left _ hi₀
              omega
            · simp only [stAt, hi, ↓reduceIte]
              change k.val * st i ≤ m * (2 * t i - a i) + k.val * a i
              have h2 : k.val * st i ≤ k.val * a i := Nat.mul_le_mul_left _ (hst i)
              omega
        have happ :
            weightedPivotSumFrom F sysSym hdSym (stAt b 0) (L_prev ++ [(i₀, k₀)]) =
              weightedPivotSumFrom F sysSym hdSym (stAt b 0) L_prev +
              (p.val : ℝ) ^ (-s0) * φk.pivotVal := by
          rw [← realWeightedPivotSumFrom_valGroup F sysSym (stAt b 0) (L_prev ++ [(i₀, k₀)]) hvalid hdSym,
            realWeightedPivotSum_append F sysSym (stAt b 0) L_prev [(i₀, k₀)] hvalid,
            realWeightedPivotSumFrom_valGroup F sysSym (stAt b 0) L_prev
              (fun ik => by have := hvalid ik; simp only [list_count_beq_eq, List.count_append] at this ⊢; omega) hdSym,
            realWeightedPivotSumFrom_valGroup F sysSym
              (fun ik => stAt b 0 ik + @List.count sysSym.ι instBEqOfDecidableEq ik L_prev)
              [(i₀, k₀)]
              (fun ik => by have := hvalid ik; simp only [list_count_beq_eq, List.count_append] at this ⊢; omega) hdSym]
          congr 1
          rw [hst_from]
          simp only [weightedPivotSumFrom, dite_eq_left hk₀_lt_ord, add_zero]; rfl
        have hstep_piv : (p.val : ℝ) ^ (-s0) * φk.pivotVal =
            (k₀.val : ℝ) * stepPivotVal F sys₂ hd₂ st i₀ hi₀ +
              ((n : ℝ) - (k₀.val : ℝ)) * (z - stepPivotVal F sys₂ hd₂ st i₀ hi₀) := by
          rw [helim.1, hφk_k₀, νR_mul (pow_ne_zero _ hX_ne) (pow_ne_zero _ hY_ne)]
          have hνX : νR (X ^ k₀.val) = (k₀.val : ℝ) * νR X := by
            unfold νR; rw [norm_pow, Real.log_pow]; ring
          have hνY : νR (Y ^ (n - k₀.val)) = ((n : ℝ) - (k₀.val : ℝ)) * νR Y := by
            unfold νR; rw [norm_pow, Real.log_pow, Nat.cast_sub (Nat.lt_succ_iff.mp k₀.isLt)]; ring
          rw [hνX, hνY, mul_add]
          have h1 : (p.val : ℝ) ^ (-s0) * ((k₀.val : ℝ) * νR X) =
              (k₀.val : ℝ) * stepPivotVal F sys₂ hd₂ st i₀ hi₀ := by
            rw [hstep₂_val]; ring
          have h2 : (p.val : ℝ) ^ (-s0) * (((n : ℝ) - (k₀.val : ℝ)) * νR Y) =
              ((n : ℝ) - (k₀.val : ℝ)) * (z - stepPivotVal F sys₂ hd₂ st i₀ hi₀) := by
            rw [← hXY_val]; ring
          rw [h1, h2]
        have hfilt_succ :
            Finset.univ.filter (fun k : Fin (n + 1) => n - (cnt + 1) < k.val) =
              insert k₀ (Finset.univ.filter (fun k : Fin (n + 1) => n - cnt < k.val)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h
            by_cases hk : k.val = n - cnt
            · exact Or.inl (Fin.ext hk)
            · exact Or.inr (by omega)
          · rintro (rfl | h)
            · dsimp only [k₀]; omega
            · omega
        have hk₀_notMem : k₀ ∉ Finset.univ.filter (fun k : Fin (n + 1) => n - cnt < k.val) := by
          simp [k₀]
        rw [happ, hsum_prev, hstep_piv, hfilt_succ, Finset.sum_insert hk₀_notMem, add_comm]
  -- Outer loop over offsets `b = 0, 1, ..., n`:
  have houter : ∀ b : ℕ, b ≤ n →
      ∃ L : List (ι × Fin (n + 1)),
        kerState F sysSym hdSym (stAt b 0) = LinearMap.range (Matrix.mulVecLin (BAt b 0)) ∧
        (∀ ik : ι × Fin (n + 1), L.count ik = if ik.1 = i₀ then min b ik.2.val else 0) ∧
        weightedPivotSumFrom F sysSym hdSym (fun ik => ik.2.val * st ik.1) L =
          ∑ b' ∈ Finset.range b, ∑ k : Fin (n + 1),
            if b' < k.val then
              (k.val : ℝ) * stepPivotVal F sys₂ hd₂ st i₀ hi₀ +
                ((n : ℝ) - (k.val : ℝ)) * (z - stepPivotVal F sys₂ hd₂ st i₀ hi₀)
            else 0 := by
    intro b
    induction b with
    | zero =>
      intro _
      have hst0 : stAt 0 0 = fun ik => ik.2.val * st ik.1 := by
        ext ⟨i, k⟩
        have hnot : ¬ (n < k.val) := Nat.not_lt.mpr (Nat.lt_succ_iff.mp k.isLt)
        by_cases hi : i = i₀
        · subst hi; simp [stAt, expAt, hnot]
        · simp [stAt, hi]
      have hB0 : BAt 0 0 = Bsym₁ := by
        have hdiag : Matrix.diagonal (fun l : Fin (n + 1) => ξZ F s0 ^ expAt 0 0 l) = 1 := by
          ext r c
          have hnot : ¬ (n < r.val) := Nat.not_lt.mpr (Nat.lt_succ_iff.mp r.isLt)
          by_cases hrc : r = c
          · subst hrc; simp [expAt, hnot]
          · simp [hrc]
        simp [BAt, hdiag]
      refine ⟨[], by rw [hst0, hB0]; exact hkerSym_B₁, fun ik => by simp, by simp [weightedPivotSumFrom]⟩
    | succ b ih =>
      intro hb_le
      have hb_lt : b < n := Nat.lt_of_succ_le hb_le
      obtain ⟨L_prev, hker_b, hcnt_b, hsum_b⟩ := ih (Nat.le_of_succ_le hb_le)
      obtain ⟨L_b, hker_end, hcnt_end, hsum_end⟩ := hinner b hb_lt (n - b) le_rfl hker_b
      have hexp_trans : ∀ l : Fin (n + 1), expAt b (n - b) l = expAt (b + 1) 0 l := fun l => by
        have hnot : ¬ (n < l.val) := Nat.not_lt.mpr (Nat.lt_succ_iff.mp l.isLt)
        simp only [expAt, Nat.sub_zero, hnot, ↓reduceIte]
        have hsub : n - (n - b) = b := by omega
        rw [hsub]
        split_ifs with hbl
        · exact (min_eq_left (by omega)).symm
        · have hle : l.val ≤ b := Nat.le_of_not_lt hbl
          rw [min_eq_right hle, min_eq_right (by omega)]
      have hst_trans : stAt b (n - b) = stAt (b + 1) 0 := by
        ext ⟨i, k⟩; simp only [stAt, hexp_trans]
      have hB_trans : BAt b (n - b) = BAt (b + 1) 0 := by
        simp only [BAt]; congr 2; ext l; rw [hexp_trans l]
      rw [hst_trans, hB_trans] at hker_end
      refine ⟨L_prev ++ L_b, hker_end, fun ik => ?_, ?_⟩
      · rw [List.count_append, hcnt_b ik, hcnt_end ik]
        by_cases hi : ik.1 = i₀
        · have hsub : n - (n - b) = b := by omega
          simp only [hi, true_and, ↓reduceIte, hsub]
          split_ifs with hbl <;> omega
        · simp [hi]
      · have hst_from :
            (fun ik : sysSym.ι => ik.2.val * st ik.1 + @List.count sysSym.ι instBEqOfDecidableEq ik L_prev) =
              stAt b 0 := by
          ext ⟨i, k⟩
          rw [list_count_beq_eq, hcnt_b (i, k)]
          have hnot : ¬ (n < k.val) := Nat.not_lt.mpr (Nat.lt_succ_iff.mp k.isLt)
          by_cases hi : i = i₀
          · subst hi; simp [stAt, expAt, hnot]
          · simp [stAt, hi]
        have hvalid : ∀ ik : sysSym.ι,
            ik.2.val * st ik.1 + @List.count sysSym.ι instBEqOfDecidableEq ik (L_prev ++ L_b) ≤
              (sysSym.rows ik).order := by
          rintro ⟨i, k⟩
          rw [list_count_beq_eq, List.count_append, hcnt_b (i, k), hcnt_end (i, k)]
          by_cases hi : i = i₀
          · subst hi
            have hsub : n - (n - b) = b := by omega
            simp only [true_and, ↓reduceIte, hsub]
            change k.val * st i + (min b k.val + if b < k.val then 1 else 0) ≤
              m * (2 * t i - a i) + k.val * a i
            have hadd_le : min b k.val + (if b < k.val then 1 else 0) ≤ k.val := by
              split_ifs <;> omega
            have h2 : k.val * st i + k.val = k.val * (st i + 1) := by ring
            have h3 : k.val * (st i + 1) ≤ k.val * a i := Nat.mul_le_mul_left _ hi₀
            omega
          · simp only [hi, false_and, ↓reduceIte, add_zero]
            change k.val * st i ≤ m * (2 * t i - a i) + k.val * a i
            have h2 : k.val * st i ≤ k.val * a i := Nat.mul_le_mul_left _ (hst i)
            omega
        rw [← realWeightedPivotSumFrom_valGroup F sysSym (fun ik => ik.2.val * st ik.1)
              (L_prev ++ L_b) hvalid hdSym,
          realWeightedPivotSum_append F sysSym (fun ik => ik.2.val * st ik.1) L_prev L_b hvalid,
          realWeightedPivotSumFrom_valGroup F sysSym (fun ik => ik.2.val * st ik.1) L_prev
            (fun ik => by have := hvalid ik; simp only [list_count_beq_eq, List.count_append] at this ⊢; omega) hdSym,
          realWeightedPivotSumFrom_valGroup F sysSym
            (fun ik => ik.2.val * st ik.1 + @List.count sysSym.ι instBEqOfDecidableEq ik L_prev) L_b
            (fun ik => by have := hvalid ik; simp only [list_count_beq_eq, List.count_append] at this ⊢; omega) hdSym,
          hst_from, hsum_b, hsum_end, Finset.sum_range_succ]
        congr 1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  obtain ⟨Lstep, hker_n, hcnt_n, hsum_n⟩ := houter n le_rfl
  have hst_n : stAt n 0 = fun ik => ik.2.val * st' ik.1 := by
    ext ⟨i, k⟩
    have hnot : ¬ (n < k.val) := Nat.not_lt.mpr (Nat.lt_succ_iff.mp k.isLt)
    have hmin : min n k.val = k.val := min_eq_right (Nat.lt_succ_iff.mp k.isLt)
    by_cases hi : i = i₀
    · subst hi; simp only [stAt, expAt, st', Function.update_self, Nat.sub_zero, hnot, hmin, ↓reduceIte]; ring
    · simp only [stAt, st', Function.update_of_ne hi, hi, ↓reduceIte]
  have hB_n : BAt n 0 = D_uInv * symPowMat n B' := by
    have hdiag : Matrix.diagonal (fun l : Fin (n + 1) => ξZ F s0 ^ expAt n 0 l) =
        symPowMat n Dstep₂ := by
      rw [show Dstep₂ = !![ξZ F s0, 0; 0, 1] from rfl, symPowMat_diagonal]
      ext r c
      have hnot : ¬ (n < r.val) := Nat.not_lt.mpr (Nat.lt_succ_iff.mp r.isLt)
      have hmin : min n r.val = r.val := min_eq_right (Nat.lt_succ_iff.mp r.isLt)
      by_cases hrc : r = c
      · subst hrc; simp [expAt, hnot, hmin, one_pow]
      · simp [hrc]
    simp only [BAt, Bsym₁, B', symPowMat_mul, hdiag, Matrix.mul_assoc]
  rw [hst_n, hB_n] at hker_n
  refine ⟨B', Lstep, hker₂', hdetB', hker_n, fun ik => ?_, ?_⟩
  · rw [hcnt_n ik, min_eq_right (Nat.lt_succ_iff.mp ik.2.isLt)]
  · rw [hsum_n, lem_E2sym_step_valuation_sum n (stepPivotVal F sys₂ hd₂ st i₀ hi₀) z]
    have hnR : ((n : ℝ) / 2) ^ 2 = (m : ℝ) ^ 2 := by
      have : (n : ℝ) = 2 * (m : ℝ) := by dsimp only [n]; push_cast; ring
      rw [this]; ring
    rw [hnR]

set_option maxHeartbeats 800000 in
/-- **Step B (single full round)** of `lem:E2sym` (`spectral-main.tex` L14187–14213):
incrementing the common shift `c → update c i₀ (c i₀ + 1)` on all `r = 2m + 1` rows at slot `i₀`
via `lem_E2layers` + `lift_GL_OC_to_A` multiplies the kernel basis by `U_A * (ξ_{s i₀} • 1)`
and adds `r * ∑_{i ≠ i₀} mean_c(i) * contactR p (s i₀) (s i)`. -/
private lemma lem_E2sym_stepB_one {p : Nat.Primes} (F : Fontaine p) {K : Type*} [Field K]
    [CharZero K] [Algebra.IsAlgebraic ℚ K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : K →+* ℂ_[p]) (m : ℕ) (s : ι → ℤ) (hs : Function.Injective s)
    (M : ι → Matrix (Fin 2) (Fin 2) K) (hM : ∀ i, (M i).det = 1)
    (a t : ι → ℕ) (hat : ∀ i, a i ≤ 2 * t i)
    {y : ℝ}
    (hdSym : ∀ k : Fin (2 * m + 1), ((k.val : ℝ) - (m : ℝ)) * (2 * y) ∈ ValGroup p)
    (c : ι → ℕ) (hc : ∀ i, c i ≤ m * (2 * t i - a i)) (i₀ : ι) (hi₀ : c i₀ < m * (2 * t i₀ - a i₀))
    (B : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) F.A)
    (hkerB : kerState F
      (symPowPivotSysZ F σ m s hs M hM (fun i k => m * (2 * t i - a i) + k.val * a i)
        (fun i => (2 * m + 3) * (2 * m * t i) + 2 * a i + 2)
        (fun _ => by omega) (fun i k => B_big_bound m (a i) (t i) (hat i) k))
      hdSym (fun ik => c ik.1 + ik.2.val * a ik.1) = LinearMap.range (Matrix.mulVecLin B))
    (hdetB : ∃ uB : F.Aˣ, B.det = (uB : F.A) *
      ∏ i : ι, ξZ F (s i) ^ ((2 * m + 1) * (c i + m * a i))) :
    let B_big : ι → ℕ := fun i => (2 * m + 3) * (2 * m * t i) + 2 * a i + 2
    let hB_pos : ∀ i, 1 ≤ B_big i := fun _ => by dsimp only [B_big]; omega
    let hB_q : ∀ i (k : Fin (2 * m + 1)), m * (2 * t i - a i) + k.val * a i ≤ B_big i :=
      fun i k => B_big_bound m (a i) (t i) (hat i) k
    let sysSym := symPowPivotSysZ F σ m s hs M hM
      (fun i k => m * (2 * t i - a i) + k.val * a i) B_big hB_pos hB_q
    let c' := Function.update c i₀ (c i₀ + 1)
    let Lround : List (ι × Fin (2 * m + 1)) := (List.finRange (2 * m + 1)).map fun k => (i₀, k)
    ∃ B' : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) F.A,
      kerState F sysSym hdSym (fun ik => c' ik.1 + ik.2.val * a ik.1) =
        LinearMap.range (Matrix.mulVecLin B') ∧
      (∃ uB' : F.Aˣ, B'.det = (uB' : F.A) *
        ∏ i : ι, ξZ F (s i) ^ ((2 * m + 1) * (c' i + m * a i))) ∧
      weightedPivotSumFrom F sysSym hdSym (fun ik => c ik.1 + ik.2.val * a ik.1) Lround =
        (symRank (2 * m) : ℝ) *
          ∑ i ∈ Finset.univ.erase i₀, ((c i + m * a i : ℕ) : ℝ) * contactR p (s i₀) (s i) := by
  intro B_big hB_pos hB_q sysSym c' Lround
  let n : ℕ := 2 * m
  let r : ℕ := n + 1
  let s0 : ℤ := s i₀
  let B₀ : ℕ := B_big i₀
  have hB₀_pos : 1 ≤ B₀ := hB_pos i₀
  let st : ι × Fin r → ℕ := fun ik => c ik.1 + ik.2.val * a ik.1
  have hst_lt : ∀ k : Fin r, st (i₀, k) < (sysSym.rows (i₀, k)).order := fun k => by
    change c i₀ + k.val * a i₀ < m * (2 * t i₀ - a i₀) + k.val * a i₀
    omega
  -- Sum of current orders at `i₀` equals `r * (c i₀ + m * a i₀) < B₀`.
  have hsum_ord : ∑ k : Fin r, st (i₀, k) = r * (c i₀ + m * a i₀) := by
    have hsum_fin : ∑ k : Fin r, k.val = r * m := by
      have h2 : 2 * ∑ k : Fin (n + 1), k.val = n * (n + 1) := by
        have h1 := sum_fin_val_real n
        have hcast : (∑ k : Fin (n + 1), (k.val : ℝ)) = ((∑ k : Fin (n + 1), k.val : ℕ) : ℝ) := by
          push_cast; rfl
        rw [hcast] at h1
        have h2R : (2 : ℝ) * ((∑ k : Fin (n + 1), k.val : ℕ) : ℝ) = ((n * (n + 1) : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast h2R
      have h2' : 2 * ∑ k : Fin r, k.val = 2 * (r * m) := by
        calc 2 * ∑ k : Fin r, k.val = n * (n + 1) := h2
          _ = 2 * (r * m) := by dsimp only [r, n]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h2'
    calc ∑ k : Fin r, (c i₀ + k.val * a i₀)
        = (∑ _k : Fin r, c i₀) + (∑ k : Fin r, k.val) * a i₀ := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = r * c i₀ + (r * m) * a i₀ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum_fin]
      _ = r * (c i₀ + m * a i₀) := by ring
  have hmean_lt : c i₀ + m * a i₀ < 2 * m * t i₀ := by
    have h1 : m * (2 * t i₀ - a i₀) + m * a i₀ = 2 * m * t i₀ := by
      rw [← mul_add, Nat.sub_add_cancel (hat i₀)]; ring
    omega
  have htot_lt : r * (c i₀ + m * a i₀) < B₀ := by
    have h1 : r * (c i₀ + m * a i₀) ≤ r * (2 * m * t i₀) := Nat.mul_le_mul_left _ hmean_lt.le
    have h2 : r * (2 * m * t i₀) ≤ (2 * m + 3) * (2 * m * t i₀) :=
      Nat.mul_le_mul_right _ (by dsimp only [r, n]; omega)
    dsimp only [B₀, B_big]; omega
  -- Matrix `W = symPowMat n M_H * D_sym * B.map ofAH = diag(ξ^{st (i₀, k)}) * Q`.
  let M_H : Matrix (Fin 2) (Fin 2) (H F s0 B₀) := (M i₀).map (algebraicLiftH F s0 hB₀_pos σ)
  let D_sym : Matrix (Fin r) (Fin r) (H F s0 B₀) :=
    Matrix.diagonal (fun k => (shiftUnit F (hdSym k) s0 hB₀_pos : H F s0 B₀))
  let W : Matrix (Fin r) (Fin r) (H F s0 B₀) := symPowMat n M_H * D_sym * B.map (ofAH F s0 B₀)
  have hW_entry : ∀ k l : Fin r, W k l = evalRow F (sysSym.rows (i₀, k)) hdSym (B.col l) := by
    intro k l
    simp only [W, evalRow, Matrix.mul_apply, D_sym, Matrix.diagonal_apply, Matrix.map_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.col_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hM_entry : (sysSym.rows (i₀, k)).row j = symPowMat n M_H k j := by
      change algebraicLiftH F s0 hB₀_pos σ (symPowMat n (M i₀) k j) =
        symPowMat n ((M i₀).map (algebraicLiftH F s0 hB₀_pos σ)) k j
      rw [← symPowMat_map]; rfl
    rw [hM_entry]
  have hQ_ex : ∀ k l : Fin r, ∃ q : H F s0 B₀,
      W k l = ofAH F s0 B₀ (ξZ F s0) ^ st (i₀, k) * q ∧
      evH F s0 hB₀_pos q = (layerMap F sysSym hdSym st (i₀, k) (hst_lt k)).toFun (B.col l) := by
    intro k l
    have hcol_mem : B.col l ∈ kerState F sysSym hdSym st := by
      rw [hkerB]; refine ⟨Pi.single l 1, ?_⟩; ext j; simp [Matrix.mulVec_single]
    have hlt_k : st (i₀, k) < B₀ := lt_of_lt_of_le (hst_lt k) (sysSym.rows (i₀, k)).order_le
    have hdvd : ofAH F s0 B₀ (ξZ F s0) ^ st (i₀, k) ∣ W k l := by
      rw [hW_entry k l]; exact hcol_mem (i₀, k)
    obtain ⟨w, hw⟩ := (redH_eq_zero_iff_exists_xi_pow F s0 hlt_k.le _).mp
      ((redH_eq_zero_iff_dvd F s0 hlt_k.le _).mpr hdvd)
    refine ⟨mkH F s0 B₀ w, ?_, ?_⟩
    · rw [hw]; change mkH F s0 B₀ (toAinvp F (ξZ F s0) ^ st (i₀, k) * w) =
        mkH F s0 B₀ (toAinvp F (ξZ F s0)) ^ st (i₀, k) * mkH F s0 B₀ w
      rw [map_mul, map_pow]
    · change evH F s0 hB₀_pos (mkH F s0 B₀ w) =
        layerEval F s0 hlt_k (evalRow F (sysSym.rows (i₀, k)) hdSym (B.col l))
      rw [← hW_entry k l, hw, layerEval_mk_xi_pow, evH_mkH]
  choose Q hQ_mul hQ_ev using hQ_ex
  let Qmat : Matrix (Fin r) (Fin r) (H F s0 B₀) := Matrix.of Q
  have hW_fac : W = Matrix.diagonal (fun k : Fin r => ofAH F s0 B₀ (ξZ F s0) ^ st (i₀, k)) * Qmat := by
    ext k l; simp only [Matrix.diagonal_mul, Qmat, Matrix.of_apply]; exact hQ_mul k l
  -- Compute `det (Qmat.map evH)` and its valuation.
  let Q_C : Matrix (Fin r) (Fin r) ℂ_[p] := Qmat.map (evH F s0 hB₀_pos)
  have hD_sym_det_val : evH F s0 hB₀_pos D_sym.det ≠ 0 ∧ νR (evH F s0 hB₀_pos D_sym.det) = 0 := by
    have hdet : D_sym.det = ∏ k : Fin r, (shiftUnit F (hdSym k) s0 hB₀_pos : H F s0 B₀) :=
      Matrix.det_diagonal
    have hne : evH F s0 hB₀_pos D_sym.det ≠ 0 := by
      rw [hdet, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => evH_shiftUnit_ne F (hdSym k) s0 hB₀_pos
    have hν : νR (evH F s0 hB₀_pos D_sym.det) = 0 := by
      rw [hdet, map_prod]
      have hprod_ν : ∀ (S : Finset (Fin r)),
          νR (∏ k ∈ S, evH F s0 hB₀_pos (shiftUnit F (hdSym k) s0 hB₀_pos : H F s0 B₀)) =
            ∑ k ∈ S, (p.val : ℝ) ^ s0 * (((k.val : ℝ) - (m : ℝ)) * (2 * y)) := by
        intro S
        induction S using Finset.induction with
        | empty => simp [νR]
        | insert k S hk ih =>
          rw [Finset.prod_insert hk, Finset.sum_insert hk,
            νR_mul (evH_shiftUnit_ne F (hdSym k) s0 hB₀_pos)
              (Finset.prod_ne_zero_iff.mpr fun j _ => evH_shiftUnit_ne F (hdSym j) s0 hB₀_pos),
            νR_evH_shiftUnit F (hdSym k) s0 hB₀_pos, ih]
      rw [hprod_ν Finset.univ, ← Finset.mul_sum]
      have hzero : ∑ k : Fin r, ((k.val : ℝ) - (m : ℝ)) * (2 * y) = 0 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_fin_val_real n,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [r, n]; push_cast; ring
      rw [hzero, mul_zero]
    exact ⟨hne, hν⟩
  obtain ⟨uB, huB⟩ := hdetB
  have hQ_det_eq : Q_C.det =
      evH F s0 hB₀_pos D_sym.det * θZ F s0 (uB : F.A) *
        ∏ i ∈ Finset.univ.erase i₀, θZ F s0 (ξZ F (s i)) ^ (r * (c i + m * a i)) := by
    have hM_det : (symPowMat n M_H).det = 1 := by
      have h1 := (RingHom.map_det (algebraicLiftH F s0 hB₀_pos σ) (M i₀)).symm
      change M_H.det = algebraicLiftH F s0 hB₀_pos σ (M i₀).det at h1
      rw [symPowMat_det, h1, hM i₀, map_one, one_pow]
    have hW1 : W.det = ofAH F s0 B₀ (ξZ F s0) ^ (r * (c i₀ + m * a i₀)) * Qmat.det := by
      rw [hW_fac, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, hsum_ord]
    have hW2 : W.det = ofAH F s0 B₀ (ξZ F s0) ^ (r * (c i₀ + m * a i₀)) *
        (D_sym.det * ofAH F s0 B₀ (uB : F.A) *
          ∏ i ∈ Finset.univ.erase i₀, ofAH F s0 B₀ (ξZ F (s i)) ^ (r * (c i + m * a i))) := by
      have hmapB : (B.map (ofAH F s0 B₀)).det = ofAH F s0 B₀ B.det :=
        (RingHom.map_det (ofAH F s0 B₀) B).symm
      rw [show W.det = (symPowMat n M_H).det * D_sym.det * (B.map (ofAH F s0 B₀)).det from by
            simp only [W, Matrix.det_mul],
        hM_det, one_mul, hmapB, huB, map_mul, map_prod,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      simp only [map_pow]; ring
    have hle := congrArg (layerEval F s0 htot_lt) (hW1.symm.trans hW2)
    rw [layerEval_ofAH_xi_pow_mul, layerEval_ofAH_xi_pow_mul] at hle
    have hQmap : Q_C.det = evH F s0 hB₀_pos Qmat.det := (RingHom.map_det (evH F s0 hB₀_pos) Qmat).symm
    rw [hQmap, hle, map_mul, map_mul, evH_ofAH, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => by rw [map_pow, evH_ofAH]
  have huB_ne : θZ F s0 (uB : F.A) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_θZ_unit]; exact one_ne_zero)
  have hprod_ne : ∏ i ∈ Finset.univ.erase i₀, θZ F s0 (ξZ F (s i)) ^ (r * (c i + m * a i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi =>
      pow_ne_zero _ (θZ_ξZ_ne_zero F (fun h => (Finset.mem_erase.mp hi).1 (hs h.symm)))
  have hQ_det_ne : Q_C.det ≠ 0 := by
    rw [hQ_det_eq]; exact mul_ne_zero (mul_ne_zero hD_sym_det_val.1 huB_ne) hprod_ne
  have hQ_det_val : (p.val : ℝ) ^ (-s0) * (-Real.log ‖Q_C.det‖) =
      (r : ℝ) * ∑ i ∈ Finset.univ.erase i₀, ((c i + m * a i : ℕ) : ℝ) * contactR p s0 (s i) := by
    change (p.val : ℝ) ^ (-s0) * νR Q_C.det = _
    rw [hQ_det_eq, νR_mul (mul_ne_zero hD_sym_det_val.1 huB_ne) hprod_ne,
      νR_mul hD_sym_det_val.1 huB_ne, hD_sym_det_val.2, νR_θZ_unit, zero_add, zero_add]
    have hν_prod : ∀ (S : Finset ι), (∀ i ∈ S, i ≠ i₀) →
        νR (∏ i ∈ S, θZ F s0 (ξZ F (s i)) ^ (r * (c i + m * a i))) =
          ∑ i ∈ S, ((r * (c i + m * a i) : ℕ) : ℝ) * νR (θZ F s0 (ξZ F (s i))) := by
      intro S
      induction S using Finset.induction with
      | empty => intro _; simp [νR]
      | insert a' S ha' ih =>
        intro hne
        have ha'_ne : θZ F s0 (ξZ F (s a')) ≠ 0 :=
          θZ_ξZ_ne_zero F (fun h => hne a' (Finset.mem_insert_self a' S) (hs h.symm))
        have hS_ne : ∏ i ∈ S, θZ F s0 (ξZ F (s i)) ^ (r * (c i + m * a i)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i hi =>
            pow_ne_zero _ (θZ_ξZ_ne_zero F (fun h => hne i (Finset.mem_insert_of_mem hi) (hs h.symm)))
        rw [Finset.prod_insert ha', Finset.sum_insert ha',
          νR_mul (pow_ne_zero _ ha'_ne) hS_ne,
          ih (fun i hi => hne i (Finset.mem_insert_of_mem hi))]
        congr 1; unfold νR; rw [norm_pow, Real.log_pow]; ring
    rw [hν_prod (Finset.univ.erase i₀) (fun i hi => (Finset.mem_erase.mp hi).1),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← wContact_θZ_ξZ F (fun h => (Finset.mem_erase.mp hi).1 (hs h.symm))]
    push_cast; ring
  -- Apply `lem_E2layers` and lift `U_OC` to `U_A ∈ GL_r(F.A)`.
  obtain ⟨U_OC, L_C, hU_OC, hL_tri, hQL, hL_ne, hL_sum⟩ := lem_E2layers p s0 Q_C hQ_det_ne
  obtain ⟨U_A, hU_A_det, hU_A_map⟩ := lift_GL_OC_to_A F s0 U_OC hU_OC
  let B₁ : Matrix (Fin r) (Fin r) F.A := B * U_A
  have hker_B₁ : kerState F sysSym hdSym st = LinearMap.range (Matrix.mulVecLin B₁) := by
    rw [hkerB]
    obtain ⟨uM, huM⟩ := (Matrix.isUnit_iff_isUnit_det U_A).mpr hU_A_det
    ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, B₁]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨(uM⁻¹ : (Matrix (Fin r) (Fin r) F.A)ˣ).val.mulVec w, ?_⟩
      rw [Matrix.mulVec_mulVec, ← huM, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    · rintro ⟨w, rfl⟩
      exact ⟨U_A.mulVec w, by rw [Matrix.mulVec_mulVec]⟩
  have hB₁_eval : ∀ k l : Fin r,
      (layerMap F sysSym hdSym st (i₀, k) (hst_lt k)).toFun (B₁.col l) = L_C k l := by
    intro k l
    have hcol_mem : ∀ j : Fin r, B.col j ∈ kerState F sysSym hdSym st := fun j => by
      rw [hkerB]; refine ⟨Pi.single j 1, ?_⟩; ext idx; simp [Matrix.mulVec_single]
    have hcol_sum : B₁.col l = ∑ j : Fin r, U_A j l • B.col j := by
      ext idx
      simp only [B₁, Matrix.col_apply, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcol_sum, (layerMap F sysSym hdSym st (i₀, k) (hst_lt k)).apply_sum Finset.univ _
      (fun j _ => (kerState F sysSym hdSym st).smul_mem _ (hcol_mem j))]
    rw [← hQL, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(layerMap F sysSym hdSym st (i₀, k) (hst_lt k)).map_smul' _ _ (hcol_mem j), ← hQ_ev k j]
    have hU : θZ F s0 (U_A j l) = (U_OC.map (algebraMap (OC p) ℂ_[p])) j l :=
      congrFun (congrFun hU_A_map j) l
    rw [hU]; exact mul_comm _ _
  -- Step `k = 0, 1, ..., r` increasingly!
  let stK (k : ℕ) : ι × Fin r → ℕ := fun ik =>
    if ik.1 = i₀ ∧ ik.2.val < k then st ik + 1 else st ik
  let BK (k : ℕ) : Matrix (Fin r) (Fin r) F.A :=
    B₁ * Matrix.diagonal (fun l : Fin r => if l.val < k then ξZ F s0 else 1)
  have hloop : ∀ k : ℕ, k ≤ r →
      kerState F sysSym hdSym (stK k) = LinearMap.range (Matrix.mulVecLin (BK k)) ∧
      weightedPivotSumFrom F sysSym hdSym st ((List.finRange r).take k |>.map fun l => (i₀, l)) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin r => l.val < k),
          (p.val : ℝ) ^ (-s0) * (-Real.log ‖L_C l l‖) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hst0 : stK 0 = st := by ext ik; simp [stK]
      have hB0 : BK 0 = B₁ := by simp [BK]
      have hf0 : Finset.univ.filter (fun l : Fin r => l.val < 0) = ∅ := by ext l; simp
      rw [hst0, hB0, hf0, Finset.sum_empty]
      exact ⟨hker_B₁, rfl⟩
    | succ k ih =>
      intro hk_le
      have hk_lt : k < r := Nat.lt_of_succ_le hk_le
      obtain ⟨hker_k, hsum_k⟩ := ih (Nat.le_of_succ_le hk_le)
      let k₀ : Fin r := ⟨k, hk_lt⟩
      have hst_k₀ : stK k (i₀, k₀) = st (i₀, k₀) := by simp [stK, k₀]
      have hk₀_lt : stK k (i₀, k₀) < (sysSym.rows (i₀, k₀)).order := by
        rw [hst_k₀]; exact hst_lt k₀
      let φk := layerMap F sysSym hdSym (stK k) (i₀, k₀) hk₀_lt
      have hφ_eq : ∀ v : Fin r → F.A,
          φk.toFun v = (layerMap F sysSym hdSym st (i₀, k₀) (hst_lt k₀)).toFun v := fun v => by
        have hle_tr : ∀ {j₁ j₂ : ℕ} (_ : j₁ = j₂) (h₁ : j₁ < B₀) (h₂ : j₂ < B₀) (zH : H F s0 B₀),
            layerEval F s0 h₁ zH = layerEval F s0 h₂ zH := by
          rintro _ _ rfl _ _ _; rfl
        exact hle_tr hst_k₀ (lt_of_lt_of_le hk₀_lt (sysSym.rows (i₀, k₀)).order_le)
          (lt_of_lt_of_le (hst_lt k₀) (sysSym.rows (i₀, k₀)).order_le) _
      have hφk_k₀ : φk.toFun ((BK k).col k₀) = L_C k₀ k₀ := by
        have hcol : (BK k).col k₀ = B₁.col k₀ := by
          ext j; simp [BK, k₀, Matrix.col, Matrix.mul_diagonal]
        rw [hcol, hφ_eq, hB₁_eval k₀ k₀]
      have hφk_other : ∀ l : Fin r, l ≠ k₀ → φk.toFun ((BK k).col l) = 0 := by
        intro l hl
        rcases lt_or_gt_of_ne hl with hlt | hgt
        · have hcol : (BK k).col l = ξZ F s0 • B₁.col l := by
            have hlt' : l.val < k := hlt
            ext j; simp [BK, hlt', Matrix.col, Matrix.mul_diagonal, mul_comm]
          have hmem : B₁.col l ∈ kerState F sysSym hdSym st := by
            rw [hker_B₁]; refine ⟨Pi.single l 1, ?_⟩; ext j; simp [Matrix.mulVec_single]
          rw [hcol, hφ_eq, (layerMap F sysSym hdSym st (i₀, k₀) (hst_lt k₀)).map_smul' _ _ hmem,
            θZ_ξZ_self, zero_mul]
        · have hnot : ¬ (l.val < k) := by have : k < l.val := hgt; omega
          have hcol : (BK k).col l = B₁.col l := by
            ext j; simp [BK, hnot, Matrix.col, Matrix.mul_diagonal]
          rw [hcol, hφ_eq, hB₁_eval k₀ l]
          exact hL_tri hgt
      have helim := semilin_pivotVal_and_ker_of_single_col F φk (BK k) hker_k k₀
        (by rw [hφk_k₀]; exact hL_ne k₀) hφk_other
      have hst_upd : Function.update (stK k) (i₀, k₀) (stK k (i₀, k₀) + 1) = stK (k + 1) := by
        ext ⟨i, l⟩
        by_cases hil : (i, l) = (i₀, k₀)
        · rw [hil, Function.update_self, hst_k₀]; simp [stK, k₀]
        · rw [Function.update_of_ne hil]
          by_cases hi : i = i₀
          · subst hi
            have hl_ne : l.val ≠ k := fun h => hil (Prod.ext rfl (Fin.ext h))
            have hiff : l.val < k ↔ l.val < k + 1 := by omega
            simp [stK, hiff]
          · simp [stK, hi]
      have hB_upd : BK k * Matrix.diagonal (fun l : Fin r => if l = k₀ then ξZ F s0 else 1) =
          BK (k + 1) := by
        simp only [BK, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
        congr 2; ext l
        by_cases hlk : l = k₀
        · subst hlk; simp [k₀]
        · have hl_ne : l.val ≠ k := fun h => hlk (Fin.ext h)
          have hiff : l.val < k ↔ l.val < k + 1 := by omega
          simp [hlk, hiff]
      have hker_next : kerState F sysSym hdSym (stK (k + 1)) =
          LinearMap.range (Matrix.mulVecLin (BK (k + 1))) := by
        rw [← hst_upd, ← layerMap_kerSubmod F sysSym hdSym (stK k) (i₀, k₀) hk₀_lt,
          helim.2, hB_upd]
      refine ⟨hker_next, ?_⟩
      -- Expand `(List.finRange r).take (k + 1) = take k ++ [k₀]`.
      have htake : ((List.finRange r).take (k + 1)).map (fun l => (i₀, l)) =
          ((List.finRange r).take k).map (fun l => (i₀, l)) ++ [(i₀, k₀)] := by
        have h1 : (List.finRange r).take (k + 1) = (List.finRange r).take k ++ [k₀] := by
          rw [List.take_add_one]
          have hget : (List.finRange r)[k]? = some k₀ := by
            rw [List.getElem?_eq_getElem (by simp [hk_lt]), List.getElem_finRange]
            rfl
          rw [hget]; rfl
        rw [h1, List.map_append]; rfl
      have hcnt_take : ∀ ik : ι × Fin r,
          (((List.finRange r).take k).map (fun l => (i₀, l))).count ik =
            if ik.1 = i₀ ∧ ik.2.val < k then 1 else 0 := by
        intro ⟨i, l⟩
        by_cases hi : i = i₀
        · subst hi
          have hinj : Function.Injective (fun l : Fin r => (i, l)) := fun _ _ h => (Prod.mk.inj h).2
          rw [List.count_map_of_injective _ _ hinj l]
          have hnodup : ((List.finRange r).take k).Nodup := (List.nodup_finRange r).take
          rw [List.Nodup.count hnodup]
          have hmem : l ∈ (List.finRange r).take k ↔ l.val < k := by
            rw [List.mem_iff_getElem]
            constructor
            · rintro ⟨idx, hidx, hget⟩
              rw [List.length_take, List.length_finRange, min_eq_left hk_lt.le] at hidx
              rw [List.getElem_take, List.getElem_finRange] at hget
              rw [← hget]; exact hidx
            · intro hlk
              refine ⟨l.val, by rw [List.length_take, List.length_finRange, min_eq_left hk_lt.le]; exact hlk, ?_⟩
              rw [List.getElem_take, List.getElem_finRange]; rfl
          simp [hmem]
        · simp only [hi, false_and, ↓reduceIte, List.count_eq_zero]
          rw [List.mem_map]; rintro ⟨_, _, h⟩; exact hi (Prod.mk.inj h).1.symm
      have hst_from :
          (fun ik : sysSym.ι => st ik +
              @List.count sysSym.ι instBEqOfDecidableEq ik (((List.finRange r).take k).map fun l => (i₀, l))) =
          stK k := by
        ext ik; rw [list_count_beq_eq, hcnt_take ik]; simp only [stK]; split_ifs <;> omega
      have hvalid : ∀ ik : sysSym.ι,
          st ik + @List.count sysSym.ι instBEqOfDecidableEq ik
            ((((List.finRange r).take k).map fun l => (i₀, l)) ++ [(i₀, k₀)]) ≤
          (sysSym.rows ik).order := by
        rintro ⟨i, l⟩
        rw [list_count_beq_eq, List.count_append, ← list_count_beq_eq, ← add_assoc]
        have h1 := congrFun hst_from (i, l); rw [h1]
        by_cases hik : (i, l) = (i₀, k₀)
        · rcases Prod.mk.inj hik with ⟨rfl, rfl⟩
          simp only [List.count_cons_self, List.count_nil]; omega
        · rw [List.count_cons_of_ne (Ne.symm hik), List.count_nil, add_zero]
          by_cases hcond : i = i₀ ∧ l.val < k
          · rcases hcond with ⟨rfl, hlk⟩
            simp only [stK, hlk, and_self, ↓reduceIte]
            have := hst_lt l; omega
          · simp only [stK, hcond, ↓reduceIte]
            change c i + l.val * a i ≤ m * (2 * t i - a i) + l.val * a i
            have := hc i; omega
      rw [htake, ← realWeightedPivotSumFrom_valGroup F sysSym st _ hvalid hdSym,
        realWeightedPivotSum_append F sysSym st _ [(i₀, k₀)] hvalid,
        realWeightedPivotSumFrom_valGroup F sysSym st _
          (fun ik => by have := hvalid ik; simp only [list_count_beq_eq, List.count_append] at this ⊢; omega) hdSym,
        realWeightedPivotSumFrom_valGroup F sysSym _ [(i₀, k₀)]
          (fun ik => by have := hvalid ik; simp only [list_count_beq_eq, List.count_append] at this ⊢; omega) hdSym,
        hst_from, hsum_k]
      have hstep : weightedPivotSumFrom F sysSym hdSym (stK k) [(i₀, k₀)] =
          (p.val : ℝ) ^ (-s0) * (-Real.log ‖L_C k₀ k₀‖) := by
        simp only [weightedPivotSumFrom, dite_eq_left hk₀_lt, add_zero]
        change (p.val : ℝ) ^ (-s0) * φk.pivotVal = _
        rw [helim.1, hφk_k₀]; rfl
      have hfilt_succ : Finset.univ.filter (fun l : Fin r => l.val < k + 1) =
          insert k₀ (Finset.univ.filter (fun l : Fin r => l.val < k)) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h
          by_cases hlk : l.val = k
          · exact Or.inl (Fin.ext hlk)
          · exact Or.inr (by omega)
        · rintro (rfl | h)
          · simp [k₀]
          · omega
      have hk₀_notMem : k₀ ∉ Finset.univ.filter (fun l : Fin r => l.val < k) := by simp [k₀]
      rw [hstep, hfilt_succ, Finset.sum_insert hk₀_notMem, add_comm]
  obtain ⟨hker_r, hsum_r⟩ := hloop r le_rfl
  have hst_r : stK r = fun ik => c' ik.1 + ik.2.val * a ik.1 := by
    ext ⟨i, l⟩
    by_cases hi : i = i₀
    · subst hi; simp [stK, st, c', l.isLt]; omega
    · simp [stK, st, c', hi]
  have htake_r : ((List.finRange r).take r).map (fun l => (i₀, l)) = Lround := by
    have : (List.finRange r).take r = List.finRange r := by
      rw [List.take_of_length_le]; simp
    rw [this]
  have hfilt_r : Finset.univ.filter (fun l : Fin r => l.val < r) = Finset.univ := by
    ext l; simp
  rw [hst_r] at hker_r
  rw [htake_r, hfilt_r, hL_sum, hQ_det_val] at hsum_r
  refine ⟨BK r, hker_r, ?_, hsum_r⟩
  obtain ⟨uU, huU⟩ := hU_A_det
  refine ⟨uB * uU, ?_⟩
  have hdiag_det : (Matrix.diagonal (fun l : Fin r => if l.val < r then ξZ F s0 else 1)).det =
      ξZ F s0 ^ r := by
    rw [Matrix.det_diagonal]
    have h1 : ∀ l : Fin r, (if l.val < r then ξZ F s0 else 1) = ξZ F s0 := fun l => ite_eq_left l.isLt
    simp_rw [h1]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod_upd : ∏ i : ι, ξZ F (s i) ^ (r * (c' i + m * a i)) =
      ξZ F s0 ^ r * ∏ i : ι, ξZ F (s i) ^ (r * (c i + m * a i)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i => ξZ F (s i) ^ (r * (c i + m * a i))) (Finset.mem_univ i₀)]
    have hrest : ∏ i ∈ Finset.univ.erase i₀, ξZ F (s i) ^ (r * (c' i + m * a i)) =
        ∏ i ∈ Finset.univ.erase i₀, ξZ F (s i) ^ (r * (c i + m * a i)) :=
      Finset.prod_congr rfl fun i hi => by
        rw [show c' i = c i from Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _]
    rw [hrest, show c' i₀ = c i₀ + 1 from Function.update_self _ _ _,
      show r * (c i₀ + 1 + m * a i₀) = r + r * (c i₀ + m * a i₀) by ring, pow_add]
    ring
  change (B * U_A * Matrix.diagonal (fun l : Fin r => if l.val < r then ξZ F s0 else 1)).det = _
  rw [Matrix.det_mul, Matrix.det_mul, huB, ← huU, hdiag_det, hprod_upd, Units.val_mul]
  ring

/-- **Theorem 3 (general matrix form, `lem_E2sym_pivotSum_mat`)**:
Exact symmetric-power volume formula in even degree `n = 2 * m` (`spectral-main.tex` Lemma `lem:E2sym`
/ eq. `E2:sym`) for arbitrary base slots `s : ι → ℤ` (injective), `M : ι → SL₂(K)`, and profiles
`a t : ι → ℕ` with `∀ i, a i ≤ 2 * t i`. -/
theorem lem_E2sym_pivotSum_mat {p : Nat.Primes} (F : Fontaine p) {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] {ι : Type} [Fintype ι] [DecidableEq ι] (σ : K →+* ℂ_[p]) (m : ℕ)
    (s : ι → ℤ) (hs : Function.Injective s)
    (M : ι → Matrix (Fin 2) (Fin 2) K) (hM : ∀ i, (M i).det = 1)
    (a t : ι → ℕ) (hat : ∀ i, a i ≤ 2 * t i)
    (thick₂ thickSym : ι → ℕ)
    (hthick₂_pos : ∀ i, 1 ≤ thick₂ i) (ha_le : ∀ i, a i ≤ thick₂ i)
    (hthickSym_pos : ∀ i, 1 ≤ thickSym i)
    (hq_le : ∀ i (k : Fin (2 * m + 1)), m * (2 * t i - a i) + k.val * a i ≤ thickSym i)
    (w : ℝ) :
    realWeightedPivotSum F
        (symPowPivotSysZ F σ m s hs M hM (fun i k => m * (2 * t i - a i) + k.val * a i)
          thickSym hthickSym_pos hq_le)
        (fun k => ((k.val : ℝ) - (m : ℝ)) * w) =
      (dynkinIndex (2 * m) : ℝ) *
        (realWeightedPivotSum F (rank2MarkSysZ F σ s hs M hM a thick₂ hthick₂_pos ha_le)
            ![w / 2, -(w / 2)] -
          (1 / 2 : ℝ) * slotPairContactAZ p s a) +
      (symRank (2 * m) : ℝ) * slotPairContactAZ p s (fun i => 2 * m * t i) := by
  -- First raise both thicknesses to a uniform large `B_big` via `realWeightedPivotSum_of_redH`.
  let B_big : ι → ℕ := fun i => (2 * m + 3) * (2 * m * t i) + 2 * a i + 2
  have hB_pos : ∀ i, 1 ≤ B_big i := fun _ => by dsimp only [B_big]; omega
  have hB_a : ∀ i, a i ≤ B_big i := fun i => by dsimp only [B_big]; omega
  have hB_q : ∀ i (k : Fin (2 * m + 1)), m * (2 * t i - a i) + k.val * a i ≤ B_big i :=
    fun i k => B_big_bound m (a i) (t i) (hat i) k
  let B_top2 : ι → ℕ := fun i => max (thick₂ i) (B_big i)
  let B_topS : ι → ℕ := fun i => max (thickSym i) (B_big i)
  let sys₂ := rank2MarkSysZ F σ s hs M hM a B_big hB_pos hB_a
  let sysSym := symPowPivotSysZ F σ m s hs M hM
    (fun i k => m * (2 * t i - a i) + k.val * a i) B_big hB_pos hB_q
  have hred₂ : ∀ d : Fin 2 → ℝ,
      realWeightedPivotSum F (rank2MarkSysZ F σ s hs M hM a thick₂ hthick₂_pos ha_le) d =
      realWeightedPivotSum F sys₂ d := fun d => by
    let sysTop := rank2MarkSysZ F σ s hs M hM a B_top2
      (fun i => (hB_pos i).trans (le_max_right _ _)) (fun i => (hB_a i).trans (le_max_right _ _))
    have h1 := realWeightedPivotSum_of_redH F
      (rank2MarkSysZ F σ s hs M hM a thick₂ hthick₂_pos ha_le) sysTop
      (Equiv.refl ι) (Equiv.refl (Fin 2)) (fun _ => rfl) (fun _ => rfl)
      (fun i => le_max_left _ _)
      (fun i k => algebraicLiftH_redH F (s i) (hthick₂_pos i) (le_max_left _ _) σ (M i 0 k)) d
    have h2 := realWeightedPivotSum_of_redH F sys₂ sysTop
      (Equiv.refl ι) (Equiv.refl (Fin 2)) (fun _ => rfl) (fun _ => rfl)
      (fun i => le_max_right _ _)
      (fun i k => algebraicLiftH_redH F (s i) (hB_pos i) (le_max_right _ _) σ (M i 0 k)) d
    exact h1.symm.trans h2
  have hredSym : ∀ d : Fin (2 * m + 1) → ℝ,
      realWeightedPivotSum F
        (symPowPivotSysZ F σ m s hs M hM (fun i k => m * (2 * t i - a i) + k.val * a i)
          thickSym hthickSym_pos hq_le) d =
      realWeightedPivotSum F sysSym d := fun d => by
    let sysTop := symPowPivotSysZ F σ m s hs M hM
      (fun i k => m * (2 * t i - a i) + k.val * a i) B_topS
      (fun i => (hB_pos i).trans (le_max_right _ _)) (fun i k => (hB_q i k).trans (le_max_right _ _))
    have h1 := realWeightedPivotSum_of_redH F
      (symPowPivotSysZ F σ m s hs M hM (fun i k => m * (2 * t i - a i) + k.val * a i)
        thickSym hthickSym_pos hq_le) sysTop
      (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
      (fun ik => le_max_left _ _)
      (fun ik j => algebraicLiftH_redH F (s ik.1) (hthickSym_pos ik.1) (le_max_left _ _) σ
        (symPowMat (2 * m) (M ik.1) ik.2 j)) d
    have h2 := realWeightedPivotSum_of_redH F sysSym sysTop
      (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
      (fun ik => le_max_right _ _)
      (fun ik j => algebraicLiftH_redH F (s ik.1) (hB_pos ik.1) (le_max_right _ _) σ
        (symPowMat (2 * m) (M ik.1) ik.2 j)) d
    exact h1.symm.trans h2
  rw [hredSym, hred₂]
  -- Prove for `w = 2 * y` with `y ∈ ValGroup p`, then extend by continuity on `ValGroup p`.
  have hval : ∀ y : ℝ, y ∈ ValGroup p →
      realWeightedPivotSum F sysSym (fun k => ((k.val : ℝ) - (m : ℝ)) * (2 * y)) =
        (dynkinIndex (2 * m) : ℝ) *
          (realWeightedPivotSum F sys₂ ![y, -y] - (1 / 2 : ℝ) * slotPairContactAZ p s a) +
        (symRank (2 * m) : ℝ) * slotPairContactAZ p s (fun i => 2 * m * t i) := by
    intro y hy
    have hd₂ : ∀ k : Fin 2, (![y, -y] : Fin 2 → ℝ) k ∈ ValGroup p := fun k => by
      fin_cases k
      · exact hy
      · exact valGroup_neg hy
    obtain ⟨hdSym, uSym, huSym⟩ := shiftUnit_symPow F m hy
    -- Step A induction on `N = ∑ i, st i`.
    have hStepA : ∀ (N : ℕ) (st : ι → ℕ), (∀ i, st i ≤ a i) → (∑ i : ι, st i) = N →
        ∃ (B : Matrix (Fin 2) (Fin 2) F.A) (L₂ : List ι) (LA : List (ι × Fin (2 * m + 1))),
          kerState F sys₂ hd₂ st = LinearMap.range (Matrix.mulVecLin B) ∧
          (∃ uB : F.Aˣ, B.det = (uB : F.A) * ∏ i : ι, ξZ F (s i) ^ st i) ∧
          kerState F sysSym hdSym (fun ik => ik.2.val * st ik.1) =
            LinearMap.range (Matrix.mulVecLin
              (Matrix.diagonal (fun k => ((uSym k)⁻¹ : F.Aˣ).val) * symPowMat (2 * m) B)) ∧
          (∀ i, L₂.count i = st i) ∧
          (∀ ik, LA.count ik = ik.2.val * st ik.1) ∧
          weightedPivotSumFrom F sysSym hdSym (fun _ => 0) LA =
            (dynkinIndex (2 * m) : ℝ) *
              (weightedPivotSumFrom F sys₂ hd₂ (fun _ => 0) L₂ -
                (1 / 2 : ℝ) * slotPairContactAZ p s st) +
            (symRank (2 * m) : ℝ) * ((m : ℝ) ^ 2 * slotPairContactAZ p s st) := by
      intro N
      induction N with
      | zero =>
        intro st _ hsum
        have hst0 : st = fun _ => 0 := funext fun i =>
          Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun j _ => Nat.zero_le (st j))
            (Finset.mem_univ i)).trans_eq hsum)
        subst hst0
        refine ⟨1, [], [], ?_, ⟨1, by simp⟩, ?_, fun _ => rfl, fun _ => by simp, ?_⟩
        · rw [kerState_zero]; ext v; simp only [Submodule.mem_top, LinearMap.mem_range,
            Matrix.mulVecLin_apply, Matrix.one_mulVec, exists_eq]
        · have h0 : (fun ik : ι × Fin (2 * m + 1) => ik.2.val * (0 : ℕ)) = fun _ => 0 := by ext; simp
          rw [h0, kerState_zero, symPowMat_one, Matrix.mul_one]
          ext v; simp only [Submodule.mem_top, LinearMap.mem_range, Matrix.mulVecLin_apply, true_iff]
          refine ⟨fun k => (uSym k : F.A) * v k, ?_⟩
          ext k; simp [Matrix.mulVec_diagonal, ← mul_assoc]
        · simp [weightedPivotSumFrom, slotPairContactAZ_zero]
      | succ N ih =>
        intro st hst hsum
        have hex : ∃ i₀ : ι, 0 < st i₀ := by
          by_contra hall; push Not at hall
          have h0 : ∑ i : ι, st i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
          omega
        obtain ⟨i₀, hi₀_pos⟩ := hex
        let st_prev : ι → ℕ := Function.update st i₀ (st i₀ - 1)
        have hst_prev_le : ∀ i, st_prev i ≤ a i := fun i => by
          by_cases hi : i = i₀
          · subst hi; simp only [st_prev, Function.update_self]; have := hst i; omega
          · simp only [st_prev, Function.update_of_ne hi]; exact hst i
        have hst_prev_lt : st_prev i₀ < a i₀ := by
          simp only [st_prev, Function.update_self]; have := hst i₀; omega
        have hsum_prev : ∑ i : ι, st_prev i = N := by
          have h1 := (Finset.add_sum_erase Finset.univ st (Finset.mem_univ i₀)).symm
          have h2 := (Finset.add_sum_erase Finset.univ st_prev (Finset.mem_univ i₀)).symm
          have hrest : ∑ i ∈ Finset.univ.erase i₀, st_prev i = ∑ i ∈ Finset.univ.erase i₀, st i :=
            Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
          rw [hrest] at h2
          have hp : st_prev i₀ = st i₀ - 1 := Function.update_self i₀ _ st
          omega
        have hupd : Function.update st_prev i₀ (st_prev i₀ + 1) = st := by
          ext i
          by_cases hi : i = i₀
          · subst hi; simp only [st_prev, Function.update_self]; omega
          · simp only [st_prev, Function.update_of_ne hi]
        obtain ⟨B_prev, L₂_prev, LA_prev, hker₂_p, hdet_p, hkerS_p, hcnt₂_p, hcntA_p, hsumA_p⟩ :=
          ih st_prev hst_prev_le hsum_prev
        obtain ⟨B', Lstep, hker₂', hdet', hkerS', hcnt_step, hsum_step⟩ :=
          lem_E2sym_stepA_one F σ m s hs M hM a t hat hy hd₂ hdSym uSym huSym
            st_prev hst_prev_le i₀ hst_prev_lt B_prev hker₂_p hdet_p hkerS_p
        rw [hupd] at hker₂' hdet' hkerS'
        refine ⟨B', L₂_prev ++ [i₀], LA_prev ++ Lstep, hker₂', hdet', hkerS', fun i => ?_, fun ik => ?_, ?_⟩
        · rw [List.count_append, hcnt₂_p i]
          by_cases hi : i = i₀
          · subst hi; simp only [st_prev, Function.update_self, List.count_cons_self, List.count_nil]; omega
          · simp only [st_prev, Function.update_of_ne hi, List.count_cons_of_ne (Ne.symm hi),
              List.count_nil, add_zero]
        · rw [List.count_append, hcntA_p ik, hcnt_step ik]
          by_cases hi : ik.1 = i₀
          · rw [hi]; simp only [st_prev, Function.update_self, ↓reduceIte]
            have h1 : st i₀ - 1 + 1 = st i₀ := by omega
            calc ik.2.val * (st i₀ - 1) + ik.2.val = ik.2.val * (st i₀ - 1 + 1) := by ring
              _ = ik.2.val * st i₀ := by rw [h1]
          · simp only [st_prev, Function.update_of_ne hi, hi, ↓reduceIte, add_zero]
        · have hL₂_valid : ∀ i, 0 + (L₂_prev ++ [i₀]).count i ≤ (sys₂.rows i).order := fun i => by
            rw [zero_add, List.count_append, hcnt₂_p i]
            by_cases hi : i = i₀
            · subst hi; simp only [st_prev, Function.update_self, List.count_cons_self, List.count_nil]
              change st i - 1 + 1 ≤ a i; have := hst i; omega
            · simp only [st_prev, Function.update_of_ne hi, List.count_cons_of_ne (Ne.symm hi),
                List.count_nil, add_zero]; exact hst i
          have hLA_valid : ∀ ik : sysSym.ι,
              0 + @List.count sysSym.ι instBEqOfDecidableEq ik (LA_prev ++ Lstep) ≤ (sysSym.rows ik).order := fun ik => by
            rw [zero_add, list_count_beq_eq, List.count_append, hcntA_p ik, hcnt_step ik]
            have hcnt_eq : ik.2.val * st_prev ik.1 + (if ik.1 = i₀ then ik.2.val else 0) =
                ik.2.val * st ik.1 := by
              by_cases hi : ik.1 = i₀
              · rw [hi]; simp only [st_prev, Function.update_self, ↓reduceIte]
                have h1 : st i₀ - 1 + 1 = st i₀ := by omega
                calc ik.2.val * (st i₀ - 1) + ik.2.val = ik.2.val * (st i₀ - 1 + 1) := by ring
                  _ = ik.2.val * st i₀ := by rw [h1]
              · simp only [st_prev, Function.update_of_ne hi, hi, ↓reduceIte, add_zero]
            rw [hcnt_eq]
            change ik.2.val * st ik.1 ≤ m * (2 * t ik.1 - a ik.1) + ik.2.val * a ik.1
            have := Nat.mul_le_mul_left ik.2.val (hst ik.1); omega
          have hwp₂ : weightedPivotSumFrom F sys₂ hd₂ (fun _ => 0) (L₂_prev ++ [i₀]) =
              weightedPivotSumFrom F sys₂ hd₂ (fun _ => 0) L₂_prev +
                stepPivotVal F sys₂ hd₂ st_prev i₀ hst_prev_lt := by
            rw [← realWeightedPivotSumFrom_valGroup F sys₂ (fun _ => 0) (L₂_prev ++ [i₀]) hL₂_valid hd₂,
              realWeightedPivotSum_append F sys₂ (fun _ => 0) L₂_prev [i₀] hL₂_valid,
              realWeightedPivotSumFrom_valGroup F sys₂ (fun _ => 0) L₂_prev
                (fun i => by have := hL₂_valid i; rw [List.count_append] at this; omega) hd₂,
              realWeightedPivotSumFrom_valGroup F sys₂ (fun i => 0 + L₂_prev.count i) [i₀]
                (fun i => by have := hL₂_valid i; rw [List.count_append] at this; omega) hd₂]
            congr 1
            have heq : (fun i => 0 + L₂_prev.count i) = st_prev := funext fun i => by rw [zero_add, hcnt₂_p i]
            rw [heq]
            have hlt : st_prev i₀ < (sys₂.rows i₀).order := hst_prev_lt
            simp only [weightedPivotSumFrom, dite_eq_left hlt, add_zero, stepPivotVal]
          have hwpA : weightedPivotSumFrom F sysSym hdSym (fun _ => 0) (LA_prev ++ Lstep) =
              weightedPivotSumFrom F sysSym hdSym (fun _ => 0) LA_prev +
                weightedPivotSumFrom F sysSym hdSym (fun ik => ik.2.val * st_prev ik.1) Lstep := by
            rw [← realWeightedPivotSumFrom_valGroup F sysSym (fun _ => 0) (LA_prev ++ Lstep) hLA_valid hdSym,
              realWeightedPivotSum_append F sysSym (fun _ => 0) LA_prev Lstep hLA_valid,
              realWeightedPivotSumFrom_valGroup F sysSym (fun _ => 0) LA_prev
                (fun ik => by have := hLA_valid ik; simp only [list_count_beq_eq, List.count_append] at this ⊢; omega) hdSym,
              realWeightedPivotSumFrom_valGroup F sysSym
                (fun ik => 0 + @List.count sysSym.ι instBEqOfDecidableEq ik LA_prev) Lstep
                (fun ik => by have := hLA_valid ik; simp only [list_count_beq_eq, List.count_append] at this ⊢; omega) hdSym]
            congr 1
            have heq : (fun ik : sysSym.ι => 0 + @List.count sysSym.ι instBEqOfDecidableEq ik LA_prev) =
                fun ik => ik.2.val * st_prev ik.1 :=
              funext fun ik => by rw [zero_add, list_count_beq_eq, hcntA_p ik]
            rw [heq]
          have hcontact : slotPairContactAZ p s st =
              slotPairContactAZ p s st_prev +
                ∑ j ∈ Finset.univ.erase i₀, (st_prev j : ℝ) * contactR p (s i₀) (s j) := by
            rw [← hupd]; exact slotPairContactAZ_update_succ p s hs st_prev i₀
          rw [hwpA, hsumA_p, hsum_step, hwp₂, hcontact]
          ring
    obtain ⟨B_A, L₂, LA, _, hdet_A, hker_A, hcnt₂, hcntA, hsumA⟩ :=
      hStepA (∑ i : ι, a i) a (fun _ => le_rfl) rfl
    -- Convert `B_A` determinant to `B_sym0 = D_uInv * symPowMat (2*m) B_A` determinant!
    let B_sym0 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) F.A :=
      Matrix.diagonal (fun k => ((uSym k)⁻¹ : F.Aˣ).val) * symPowMat (2 * m) B_A
    have hdet_sym0 : ∃ u0 : F.Aˣ, B_sym0.det = (u0 : F.A) *
        ∏ i : ι, ξZ F (s i) ^ ((2 * m + 1) * (0 + m * a i)) := by
      obtain ⟨uB, huB⟩ := hdet_A
      let uDiag : F.Aˣ := ∏ k : Fin (2 * m + 1), (uSym k)⁻¹
      have hpow_idx : (2 * m) * (2 * m + 1) / 2 = (2 * m + 1) * m := by
        have h1 : (2 * m) * (2 * m + 1) = 2 * ((2 * m + 1) * m) := by ring
        rw [h1, Nat.mul_div_right _ (by omega)]
      refine ⟨uDiag * uB ^ ((2 * m + 1) * m), ?_⟩
      rw [Matrix.det_mul, Matrix.det_diagonal, symPowMat_det, hpow_idx, huB, mul_pow,
        ← Finset.prod_pow, Units.val_mul, Units.val_pow_eq_pow_val]
      have huD : ∏ k : Fin (2 * m + 1), ((uSym k)⁻¹ : F.Aˣ).val = (uDiag : F.A) := by
        dsimp only [uDiag]
        exact (map_prod (Units.coeHom F.A) (fun k : Fin (2 * m + 1) => (uSym k)⁻¹) Finset.univ).symm
      rw [huD, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, zero_add]; congr 1; ring
    -- Step B induction on `N = ∑ i, c i`.
    have hStepB : ∀ (N : ℕ) (c : ι → ℕ), (∀ i, c i ≤ m * (2 * t i - a i)) → (∑ i : ι, c i) = N →
        ∃ (B : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) F.A) (LB : List (ι × Fin (2 * m + 1))),
          kerState F sysSym hdSym (fun ik => c ik.1 + ik.2.val * a ik.1) =
            LinearMap.range (Matrix.mulVecLin B) ∧
          (∃ uB : F.Aˣ, B.det = (uB : F.A) *
            ∏ i : ι, ξZ F (s i) ^ ((2 * m + 1) * (c i + m * a i))) ∧
          (∀ ik, LB.count ik = c ik.1) ∧
          weightedPivotSumFrom F sysSym hdSym (fun ik => ik.2.val * a ik.1) LB =
            (symRank (2 * m) : ℝ) *
              (slotPairContactAZ p s (fun i => c i + m * a i) -
                slotPairContactAZ p s (fun i => m * a i)) := by
      intro N
      induction N with
      | zero =>
        intro c _ hsum
        have hc0 : c = fun _ => 0 := funext fun i =>
          Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun j _ => Nat.zero_le (c j))
            (Finset.mem_univ i)).trans_eq hsum)
        subst hc0
        refine ⟨B_sym0, [], ?_, hdet_sym0, fun _ => rfl, ?_⟩
        · simpa only [zero_add] using hker_A
        · simp [weightedPivotSumFrom]
      | succ N ih =>
        intro c hc hsum
        have hex : ∃ i₀ : ι, 0 < c i₀ := by
          by_contra hall; push Not at hall
          have h0 : ∑ i : ι, c i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
          omega
        obtain ⟨i₀, hi₀_pos⟩ := hex
        let c_prev : ι → ℕ := Function.update c i₀ (c i₀ - 1)
        have hc_prev_le : ∀ i, c_prev i ≤ m * (2 * t i - a i) := fun i => by
          by_cases hi : i = i₀
          · subst hi; simp only [c_prev, Function.update_self]; have := hc i; omega
          · simp only [c_prev, Function.update_of_ne hi]; exact hc i
        have hc_prev_lt : c_prev i₀ < m * (2 * t i₀ - a i₀) := by
          simp only [c_prev, Function.update_self]; have := hc i₀; omega
        have hsum_prev : ∑ i : ι, c_prev i = N := by
          have h1 := (Finset.add_sum_erase Finset.univ c (Finset.mem_univ i₀)).symm
          have h2 := (Finset.add_sum_erase Finset.univ c_prev (Finset.mem_univ i₀)).symm
          have hrest : ∑ i ∈ Finset.univ.erase i₀, c_prev i = ∑ i ∈ Finset.univ.erase i₀, c i :=
            Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
          rw [hrest] at h2
          have hp : c_prev i₀ = c i₀ - 1 := Function.update_self i₀ _ c
          omega
        have hupd : Function.update c_prev i₀ (c_prev i₀ + 1) = c := by
          ext i
          by_cases hi : i = i₀
          · subst hi; simp only [c_prev, Function.update_self]; omega
          · simp only [c_prev, Function.update_of_ne hi]
        obtain ⟨B_prev, LB_prev, hker_p, hdet_p, hcnt_p, hsum_p⟩ := ih c_prev hc_prev_le hsum_prev
        obtain ⟨B', hker', hdet', hsum_round⟩ :=
          lem_E2sym_stepB_one F σ m s hs M hM a t hat hdSym
            c_prev hc_prev_le i₀ hc_prev_lt B_prev hker_p hdet_p
        rw [hupd] at hker' hdet'
        let Lround : List (ι × Fin (2 * m + 1)) := (List.finRange (2 * m + 1)).map fun k => (i₀, k)
        have hcnt_round : ∀ ik : ι × Fin (2 * m + 1), Lround.count ik = if ik.1 = i₀ then 1 else 0 := by
          intro ⟨i, k⟩
          by_cases hi : i = i₀
          · subst hi
            have hinj : Function.Injective (fun l : Fin (2 * m + 1) => (i, l)) :=
              fun _ _ h => (Prod.mk.inj h).2
            rw [List.count_map_of_injective _ _ hinj k, List.Nodup.count (List.nodup_finRange _)]
            simp [List.mem_finRange]
          · simp only [hi, ↓reduceIte, List.count_eq_zero]
            rw [List.mem_map]; rintro ⟨_, _, h⟩; exact hi (Prod.mk.inj h).1.symm
        refine ⟨B', LB_prev ++ Lround, hker', hdet', fun ik => ?_, ?_⟩
        · rw [List.count_append, hcnt_p ik, hcnt_round ik]
          by_cases hi : ik.1 = i₀
          · rw [hi]; simp only [c_prev, Function.update_self, ↓reduceIte]; omega
          · simp only [c_prev, Function.update_of_ne hi, hi, ↓reduceIte, add_zero]
        · have hLB_valid : ∀ ik : sysSym.ι,
              ik.2.val * a ik.1 + @List.count sysSym.ι instBEqOfDecidableEq ik (LB_prev ++ Lround) ≤
                (sysSym.rows ik).order := by
            intro ik
            rw [list_count_beq_eq, List.count_append, hcnt_p ik, hcnt_round ik]
            have heq : c_prev ik.1 + (if ik.1 = i₀ then 1 else 0) = c ik.1 := by
              by_cases hi : ik.1 = i₀
              · rw [hi]; simp only [c_prev, Function.update_self, ↓reduceIte]; omega
              · simp only [c_prev, Function.update_of_ne hi, hi, ↓reduceIte, add_zero]
            rw [heq]
            change ik.2.val * a ik.1 + c ik.1 ≤ m * (2 * t ik.1 - a ik.1) + ik.2.val * a ik.1
            have := hc ik.1; omega
          have hwpB : weightedPivotSumFrom F sysSym hdSym (fun ik => ik.2.val * a ik.1) (LB_prev ++ Lround) =
              weightedPivotSumFrom F sysSym hdSym (fun ik => ik.2.val * a ik.1) LB_prev +
                weightedPivotSumFrom F sysSym hdSym (fun ik => c_prev ik.1 + ik.2.val * a ik.1) Lround := by
            rw [← realWeightedPivotSumFrom_valGroup F sysSym (fun ik => ik.2.val * a ik.1)
                  (LB_prev ++ Lround) hLB_valid hdSym,
              realWeightedPivotSum_append F sysSym (fun ik => ik.2.val * a ik.1) LB_prev Lround hLB_valid,
              realWeightedPivotSumFrom_valGroup F sysSym (fun ik => ik.2.val * a ik.1) LB_prev
                (fun ik => by have := hLB_valid ik; simp only [list_count_beq_eq, List.count_append] at this ⊢; omega) hdSym,
              realWeightedPivotSumFrom_valGroup F sysSym
                (fun ik => ik.2.val * a ik.1 + @List.count sysSym.ι instBEqOfDecidableEq ik LB_prev) Lround
                (fun ik => by have := hLB_valid ik; simp only [list_count_beq_eq, List.count_append] at this ⊢; omega) hdSym]
            congr 1
            have heq : (fun ik : sysSym.ι => ik.2.val * a ik.1 + @List.count sysSym.ι instBEqOfDecidableEq ik LB_prev) =
                fun ik => c_prev ik.1 + ik.2.val * a ik.1 :=
              funext fun ik => by rw [list_count_beq_eq, hcnt_p ik, add_comm]
            rw [heq]
          have hmean_upd : Function.update (fun i => c_prev i + m * a i) i₀
              ((c_prev i₀ + m * a i₀) + 1) = fun i => c i + m * a i := by
            ext i
            by_cases hi : i = i₀
            · subst hi; simp only [Function.update_self, c_prev]; omega
            · simp only [Function.update_of_ne hi, c_prev]
          have hcontact : slotPairContactAZ p s (fun i => c i + m * a i) =
              slotPairContactAZ p s (fun i => c_prev i + m * a i) +
                ∑ j ∈ Finset.univ.erase i₀, ((c_prev j + m * a j : ℕ) : ℝ) * contactR p (s i₀) (s j) := by
            rw [← hmean_upd]
            exact slotPairContactAZ_update_succ p s hs (fun i => c_prev i + m * a i) i₀
          rw [hwpB, hsum_p, hsum_round, hcontact]; ring
    let cMax : ι → ℕ := fun i => m * (2 * t i - a i)
    obtain ⟨_, LB, _, _, hcntB, hsumB⟩ := hStepB (∑ i : ι, cMax i) cMax (fun _ => le_rfl) rfl
    -- Combine `LA ++ LB` to get the full `realWeightedPivotSum F sysSym`.
    have hcnt_all : ∀ ik : sysSym.ι,
        @List.count sysSym.ι instBEqOfDecidableEq ik (LA ++ LB) = (sysSym.rows ik).order := fun ik => by
      rw [list_count_beq_eq, List.count_append, hcntA ik, hcntB ik]
      change ik.2.val * a ik.1 + m * (2 * t ik.1 - a ik.1) = m * (2 * t ik.1 - a ik.1) + ik.2.val * a ik.1
      ring
    have hvalid_all : ∀ ik : sysSym.ι,
        0 + @List.count sysSym.ι instBEqOfDecidableEq ik (LA ++ LB) ≤ (sysSym.rows ik).order := fun ik => by
      rw [zero_add, hcnt_all ik]
    have hsym_total :
        realWeightedPivotSum F sysSym (fun k => ((k.val : ℝ) - (m : ℝ)) * (2 * y)) =
          weightedPivotSumFrom F sysSym hdSym (fun _ => 0) LA +
            weightedPivotSumFrom F sysSym hdSym (fun ik => ik.2.val * a ik.1) LB := by
      rw [← realWeightedPivotSum_eq_of_count F sysSym (LA ++ LB) hcnt_all,
        realWeightedPivotSum_append F sysSym (fun _ => 0) LA LB hvalid_all,
        realWeightedPivotSumFrom_valGroup F sysSym (fun _ => 0) LA
          (fun ik => by have := hvalid_all ik; simp only [list_count_beq_eq, List.count_append] at this ⊢; omega) hdSym,
        realWeightedPivotSumFrom_valGroup F sysSym
          (fun ik => 0 + @List.count sysSym.ι instBEqOfDecidableEq ik LA) LB
          (fun ik => by have := hvalid_all ik; simp only [list_count_beq_eq, List.count_append] at this ⊢; omega) hdSym]
      congr 1
      have heq : (fun ik : sysSym.ι => 0 + @List.count sysSym.ι instBEqOfDecidableEq ik LA) =
          fun ik => ik.2.val * a ik.1 :=
        funext fun ik => by rw [zero_add, list_count_beq_eq, hcntA ik]
      rw [heq]
    have hr2_total : weightedPivotSumFrom F sys₂ hd₂ (fun _ => 0) L₂ =
        realWeightedPivotSum F sys₂ ![y, -y] := by
      rw [← realWeightedPivotSum_eq_of_count F sys₂ L₂ hcnt₂,
        realWeightedPivotSumFrom_valGroup F sys₂ (fun _ => 0) L₂
          (fun i => by rw [zero_add, hcnt₂ i]) hd₂]
    have hmean_final : (fun i => cMax i + m * a i) = fun i => 2 * m * t i := funext fun i => by
      dsimp only [cMax]
      rw [← mul_add, Nat.sub_add_cancel (hat i)]; ring
    rw [hsym_total, hsumA, hsumB, hr2_total, hmean_final, slotPairContactAZ_scale p s m a]
    ring
  -- Extend from `y ∈ ValGroup p` to all `y ∈ ℝ`, and specialize at `y = w / 2`.
  have hcontL : Continuous (fun y : ℝ =>
      realWeightedPivotSum F sysSym (fun k => ((k.val : ℝ) - (m : ℝ)) * (2 * y))) :=
    (realWeightedPivotSum_continuous F sysSym).comp
      (continuous_pi fun k => continuous_const.mul (continuous_const.mul continuous_id))
  have hcontR : Continuous (fun y : ℝ =>
      (dynkinIndex (2 * m) : ℝ) *
        (realWeightedPivotSum F sys₂ ![y, -y] - (1 / 2 : ℝ) * slotPairContactAZ p s a) +
      (symRank (2 * m) : ℝ) * slotPairContactAZ p s (fun i => 2 * m * t i)) := by
    refine Continuous.add (continuous_const.mul (Continuous.sub ?_ continuous_const)) continuous_const
    refine (realWeightedPivotSum_continuous F sys₂).comp (continuous_pi fun k => ?_)
    fin_cases k
    · exact continuous_id
    · exact continuous_neg
  have hall := congrFun (Continuous.ext_on (valGroup_dense p) hcontL hcontR hval) (w / 2)
  have hw2 : 2 * (w / 2) = w := by ring
  simpa only [hw2] using hall

/-- **Theorem 3 (`lem_E2sym_pivotSum`)**: Exact symmetric-power volume formula in even degree
`n = 2 * m` (`spectral-main.tex` Lemma `lem:E2sym` / eq. `E2:sym`) in standard `symPowMat` indexing,
for `F_flag ∈ SL₂(ℤ)`, `P_mark : ι → SL₂(K)`, injective base slots `s : ι → ℕ`, and `∀ i, a i ≤ 2 * t i`. -/
theorem lem_E2sym_pivotSum {p : Nat.Primes} (F : Fontaine p) {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] {ι : Type} [Fintype ι] [DecidableEq ι] (σ : K →+* ℂ_[p]) (m : ℕ)
    (s : ι → ℕ) (hs : Function.Injective s)
    (F_flag : Matrix (Fin 2) (Fin 2) ℤ) (hF : F_flag.det = 1)
    (P_mark : ι → Matrix (Fin 2) (Fin 2) K) (hP : ∀ i, (P_mark i).det = 1)
    (a t : ι → ℕ) (hat : ∀ i, a i ≤ 2 * t i) (w : ℝ) :
    realWeightedPivotSum F (symPowPivotSys F σ m s hs F_flag hF P_mark hP a t)
        (fun k => ((k.val : ℝ) - (m : ℝ)) * w) =
      (dynkinIndex (2 * m) : ℝ) *
        (realWeightedPivotSum F (rank2MarkSys F σ s hs F_flag hF P_mark hP a) ![w / 2, -(w / 2)] -
          (1 / 2 : ℝ) * slotPairContactA p s a) +
      (symRank (2 * m) : ℝ) * slotPairContactA p s (fun i => 2 * m * t i) := by
  rw [slotPairContactA_eq_AZ, slotPairContactA_eq_AZ]
  exact lem_E2sym_pivotSum_mat F σ m (fun i => (s i : ℤ)) (fun _ _ h => hs (Int.ofNat.inj h))
    (fun i => P_mark i * (F_flag.map (Int.castRingHom K))⁻¹)
    (fun i => det_mul_inv_int_eq_one F_flag hF (P_mark i) (hP i))
    a t hat (fun i => max 1 (a i)) (fun i => max 1 (m * (2 * t i - a i) + (2 * m) * a i))
    (fun _ => le_max_left 1 _) (fun i => le_max_right 1 _) (fun i => le_max_left 1 _)
    (fun i k => (Nat.add_le_add_left (Nat.mul_le_mul_right (a i) (Nat.lt_succ_iff.mp k.isLt)) _).trans
      (le_max_right 1 _)) w

/-- **Theorem 3b (`lem_E2sym_pivotSum_rev`)**: Exact `Fin.rev`-reindexed symmetric-power volume
formula matching `ShortRows.symMatrix` / `ShortRows.symMonomial` / `AdmissibleBlock.sym`, where
row `(i, k)` has order `m * (2 * t i - a i) + (2 * m - k.val) * a i` and shifts `k ↦ (m - k) * w`. -/
theorem lem_E2sym_pivotSum_rev {p : Nat.Primes} (F : Fontaine p) {K : Type} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] {ι : Type} [Fintype ι] [DecidableEq ι] (σ : K →+* ℂ_[p]) (m : ℕ)
    (s : ι → ℕ) (hs : Function.Injective s)
    (F_flag : Matrix (Fin 2) (Fin 2) ℤ) (hF : F_flag.det = 1)
    (P_mark : ι → Matrix (Fin 2) (Fin 2) K) (hP : ∀ i, (P_mark i).det = 1)
    (a t : ι → ℕ) (hat : ∀ i, a i ≤ 2 * t i) (w : ℝ) :
    realWeightedPivotSum F (symPowPivotSysRev F σ m s hs F_flag hF P_mark hP a t)
        (fun k => ((m : ℝ) - (k.val : ℝ)) * w) =
      (dynkinIndex (2 * m) : ℝ) *
        (realWeightedPivotSum F (rank2MarkSys F σ s hs F_flag hF P_mark hP a) ![w / 2, -(w / 2)] -
          (1 / 2 : ℝ) * slotPairContactA p s a) +
      (symRank (2 * m) : ℝ) * slotPairContactA p s (fun i => 2 * m * t i) := by
  let eι : (ι × Fin (2 * m + 1)) ≃ (ι × Fin (2 * m + 1)) :=
    Equiv.prodCongr (Equiv.refl ι) Fin.revPerm
  have hrev := realWeightedPivotSum_of_redH F
    (symPowPivotSys F σ m s hs F_flag hF P_mark hP a t)
    (symPowPivotSysRev F σ m s hs F_flag hF P_mark hP a t)
    eι Fin.revPerm
    (fun _ => rfl)
    (fun ⟨i, k⟩ => by
      change m * (2 * t i - a i) + (2 * m - (Fin.rev k).val) * a i =
        m * (2 * t i - a i) + k.val * a i
      have hk := k.isLt
      rw [Fin.val_rev]; congr 2; omega)
    (fun _ => le_rfl)
    (fun ⟨i, k⟩ j => by
      change redH F (s i : ℤ) le_rfl
        (algebraicLiftH F (s i : ℤ) (le_max_left 1 _) σ
          (symMatrix (2 * m) (P_mark i * (F_flag.map (Int.castRingHom K))⁻¹)
            (Fin.rev k) (Fin.rev j))) =
        algebraicLiftH F (s i : ℤ) (le_max_left 1 _) σ
          (symPowMat (2 * m) (P_mark i * (F_flag.map (Int.castRingHom K))⁻¹) k j)
      rw [algebraicLiftH_redH, symMatrix_eq_symPowMat_rev, Fin.rev_rev, Fin.rev_rev])
    (fun k => ((m : ℝ) - (k.val : ℝ)) * w)
  have hshift : (fun k : Fin (2 * m + 1) => ((m : ℝ) - (k.val : ℝ)) * w) ∘ Fin.revPerm =
      fun k => ((k.val : ℝ) - (m : ℝ)) * w := funext fun k => by
    simp only [Function.comp_apply, Fin.revPerm_apply]
    have hk : k.val ≤ 2 * m := Nat.lt_succ_iff.mp k.isLt
    have hrv : (Fin.rev k).val = 2 * m - k.val := by rw [Fin.val_rev]; omega
    rw [hrv, Nat.cast_sub hk]; push_cast; ring
  rw [hrev, hshift]
  exact lem_E2sym_pivotSum F σ m s hs F_flag hF P_mark hP a t hat w

/-! ### 3.5. Representative-scaling correction (`repCorr`) and connection to `isolatedMarkSystem` + `separate_slots_pointwise` -/

/-- Scaling row `i` of a rank-2 algebraic `PivotSystem` by a nonzero scalar `c i ∈ Kˣ`
shifts `realWeightedPivotSum` by `-∑ i, (a i) * p^{-s i} * Real.log ‖σ (c i)‖`. -/
theorem rank2Sys_primitive_repCorr {p : Nat.Primes} (F : Fontaine p) {K : Type*} [Field K]
    [CharZero K] [Algebra.IsAlgebraic ℚ K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : K →+* ℂ_[p]) (s : ι → ℤ) (hs : Function.Injective s)
    (M₁ M₂ : ι → Matrix (Fin 2) (Fin 2) K)
    (hM₁ : ∀ i, (M₁ i).det = 1) (hM₂ : ∀ i, (M₂ i).det = 1)
    (c : ι → K) (hc : ∀ i, c i ≠ 0)
    (hscale : ∀ (i : ι) (k : Fin 2), M₂ i 0 k = c i * M₁ i 0 k)
    (a thick : ι → ℕ) (hthick_pos : ∀ i, 1 ≤ thick i) (ha_le : ∀ i, a i ≤ thick i)
    (d : Fin 2 → ℝ) :
    realWeightedPivotSum F (rank2MarkSysZ F σ s hs M₂ hM₂ a thick hthick_pos ha_le) d =
      realWeightedPivotSum F (rank2MarkSysZ F σ s hs M₁ hM₁ a thick hthick_pos ha_le) d -
        ∑ i : ι, (a i : ℝ) * (p.val : ℝ) ^ (-s i) * Real.log ‖σ (c i)‖ := by
  let uH : ∀ i : ι, (H F (s i) (thick i))ˣ := fun i =>
    { val := algebraicLiftH F (s i) (hthick_pos i) σ (c i)
      inv := algebraicLiftH F (s i) (hthick_pos i) σ (c i)⁻¹
      val_inv := by rw [← map_mul, mul_inv_cancel₀ (hc i), map_one]
      inv_val := by rw [← map_mul, inv_mul_cancel₀ (hc i), map_one] }
  have hsc := realWeightedPivotSum_row_scale F
    (rank2MarkSysZ F σ s hs M₁ hM₁ a thick hthick_pos ha_le)
    (rank2MarkSysZ F σ s hs M₂ hM₂ a thick hthick_pos ha_le)
    (Equiv.refl ι) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) uH
    (fun i k => by
      change algebraicLiftH F (s i) (hthick_pos i) σ (M₂ i 0 k) =
        algebraicLiftH F (s i) (hthick_pos i) σ (c i) *
          algebraicLiftH F (s i) (hthick_pos i) σ (M₁ i 0 k)
      rw [hscale i k, map_mul]) d
  rw [hsc, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change (a i : ℝ) * (p.val : ℝ) ^ (-s i) *
      (-Real.log ‖evH F (s i) (hthick_pos i) (algebraicLiftH F (s i) (hthick_pos i) σ (c i))‖) = _
  rw [algebraicLiftH_ev]; ring

/-- Direct bridge from `rank2MarkSysZ` (with `∀ i, a i ≤ 2`) to the separated sum of
`isolatedMarkSystem` terms plus the representative-norm correction
`-∑ i, a i * p^{-s i} * Real.log (max ‖σ (M i 0 0)‖ ‖σ (M i 0 1)‖)`,
via `separate_slots_pointwise` (with error bounded in `[0, slotPairContactAZ p s a]`). -/
theorem rank2Sys_separate_isolatedMark {p : Nat.Primes} (F : Fontaine p) {K : Type*} [Field K]
    [CharZero K] [Algebra.IsAlgebraic ℚ K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : K →+* ℂ_[p]) (s : ι → ℤ) (hs : Function.Injective s)
    (M : ι → Matrix (Fin 2) (Fin 2) K) (hM : ∀ i, (M i).det = 1)
    (a thick : ι → ℕ) (hthick_pos : ∀ i, 1 ≤ thick i) (ha_le : ∀ i, a i ≤ thick i)
    (ha2 : ∀ i, a i ≤ 2) (y : ℝ) :
    let sys₂ := rank2MarkSysZ F σ s hs M hM a thick hthick_pos ha_le
    let isoSum : ℝ := ∑ i : ι,
      if ‖σ (M i 0 1)‖ ≤ ‖σ (M i 0 0)‖ then
        realWeightedPivotSum F (isolatedMarkSystem F σ (s i) (a i) (ha2 i) (M i 0 1 / M i 0 0)) ![y, -y]
      else
        realWeightedPivotSum F (isolatedMarkSystem F σ (s i) (a i) (ha2 i) (M i 0 0 / M i 0 1)) ![-y, y]
    let repCorr : ℝ := -∑ i : ι, (a i : ℝ) * (p.val : ℝ) ^ (-s i) *
      Real.log (max ‖σ (M i 0 0)‖ ‖σ (M i 0 1)‖)
    0 ≤ realWeightedPivotSum F sys₂ ![y, -y] - (isoSum + repCorr) ∧
    realWeightedPivotSum F sys₂ ![y, -y] - (isoSum + repCorr) ≤ slotPairContactAZ p s a := by
  intro sys₂ isoSum repCorr
  have hsep := separate_slots_pointwise F sys₂ (id : ι → ι) (fun i j hne => fun h => hne (hs h)) ![y, -y]
  -- Evaluate each single-slot restricted system `sys₂.restrictGroup id i` in terms of `isolatedMarkSystem`.
  have hsingle : ∀ i : ι,
      realWeightedPivotSum F (sys₂.restrictGroup F id i) ![y, -y] =
        (if ‖σ (M i 0 1)‖ ≤ ‖σ (M i 0 0)‖ then
          realWeightedPivotSum F (isolatedMarkSystem F σ (s i) (a i) (ha2 i) (M i 0 1 / M i 0 0)) ![y, -y]
        else
          realWeightedPivotSum F (isolatedMarkSystem F σ (s i) (a i) (ha2 i) (M i 0 0 / M i 0 1)) ![-y, y]) -
        (a i : ℝ) * (p.val : ℝ) ^ (-s i) * Real.log (max ‖σ (M i 0 0)‖ ‖σ (M i 0 1)‖) := by
    intro i
    have hrow_ne : M i 0 0 ≠ 0 ∨ M i 0 1 ≠ 0 := by
      by_contra h; push Not at h
      have hdet : (M i).det = 0 := by simp [Matrix.det_fin_two, h.1, h.2]
      rw [hM i] at hdet; exact one_ne_zero hdet
    let eUnit : Unit ≃ {j : ι // id j = i} :=
      { toFun := fun _ => ⟨i, rfl⟩
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun ⟨j, hj⟩ => Subtype.ext hj.symm }
    let bTop : ℕ := max 2 (thick i)
    have hbTop_pos : 1 ≤ bTop := by omega
    by_cases hle : ‖σ (M i 0 1)‖ ≤ ‖σ (M i 0 0)‖
    · rw [ite_eq_left hle, max_eq_left hle]
      have h0_ne : M i 0 0 ≠ 0 := by
        intro h0
        have h1_le : ‖σ (M i 0 1)‖ ≤ 0 := by rwa [h0, map_zero, norm_zero] at hle
        have h1_0 : M i 0 1 = 0 := σ.injective ((norm_le_zero_iff.mp h1_le).trans (map_zero σ).symm)
        exact hrow_ne.elim (fun h => h h0) (fun h => h h1_0)
      -- Raise both `isolatedMarkSystem` and `sys₂.restrictGroup id i` to `bTop = max 2 (thick i)`, then scale by `M i 0 0`.
      let sysTopIso : PivotSystem F 2 :=
        rank2MarkSysZ F σ (fun _ : Unit => s i) (fun _ _ _ => rfl)
          (fun _ => !![1, M i 0 1 / M i 0 0; 0, 1]) (fun _ => by simp [Matrix.det_fin_two])
          (fun _ => a i) (fun _ => bTop) (fun _ => hbTop_pos) (fun _ => (ha2 i).trans (le_max_left _ _))
      let sysTopM : PivotSystem F 2 :=
        rank2MarkSysZ F σ (fun _ : Unit => s i) (fun _ _ _ => rfl)
          (fun _ => M i) (fun _ => hM i)
          (fun _ => a i) (fun _ => bTop) (fun _ => hbTop_pos) (fun _ => (ha_le i).trans (le_max_right _ _))
      have h1 := realWeightedPivotSum_of_redH F (isolatedMarkSystem F σ (s i) (a i) (ha2 i) (M i 0 1 / M i 0 0))
        sysTopIso (Equiv.refl Unit) (Equiv.refl (Fin 2)) (fun _ => rfl) (fun _ => rfl)
        (fun _ => le_max_left 2 (thick i))
        (fun _ k => by
          fin_cases k
          · change redH F (s i) _ (algebraicLiftH F (s i) hbTop_pos σ 1) = (1 : H F (s i) 2)
            rw [map_one, map_one]
          · change redH F (s i) (le_max_left 2 (thick i))
              (algebraicLiftH F (s i) hbTop_pos σ (M i 0 1 / M i 0 0)) =
              algebraicLiftH F (s i) (by decide : 1 ≤ 2) σ (M i 0 1 / M i 0 0)
            exact algebraicLiftH_redH F (s i) (by decide : 1 ≤ 2) (le_max_left 2 (thick i)) σ _) ![y, -y]
      have h2 := realWeightedPivotSum_of_redH F (sys₂.restrictGroup F id i) sysTopM
        eUnit.symm (Equiv.refl (Fin 2))
        (fun ⟨j, hj⟩ => by have hj' : j = i := hj; subst hj'; rfl)
        (fun ⟨j, hj⟩ => by have hj' : j = i := hj; subst hj'; rfl)
        (fun ⟨j, hj⟩ => by have hj' : j = i := hj; subst hj'; exact le_max_right 2 (thick j))
        (fun ⟨j, hj⟩ k => by
          have hj' : j = i := hj; subst hj'
          exact algebraicLiftH_redH F (s j) (hthick_pos j) (le_max_right 2 (thick j)) σ (M j 0 k)) ![y, -y]
      have h3 := rank2Sys_primitive_repCorr F σ (fun _ : Unit => s i) (fun _ _ _ => rfl)
        (fun _ => !![1, M i 0 1 / M i 0 0; 0, 1]) (fun _ => M i)
        (fun _ => by simp [Matrix.det_fin_two]) (fun _ => hM i)
        (fun _ => M i 0 0) (fun _ => h0_ne)
        (fun _ k => by
          fin_cases k
          · simp
          · simp [mul_div_cancel₀ _ h0_ne])
        (fun _ => a i) (fun _ => bTop) (fun _ => hbTop_pos)
        (fun _ => (ha_le i).trans (le_max_right _ _)) ![y, -y]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at h3
      simp only [Equiv.coe_refl, Function.comp_id] at h1 h2
      rw [← h2, h3, h1]
    · rw [ite_eq_right hle, max_eq_right (le_of_not_ge hle)]
      have h1_ne : M i 0 1 ≠ 0 := by
        intro h1; rw [h1, map_zero, norm_zero] at hle; exact hle (norm_nonneg _)
      let sw : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
      let sysTopIso : PivotSystem F 2 :=
        rank2MarkSysZ F σ (fun _ : Unit => s i) (fun _ _ _ => rfl)
          (fun _ => !![M i 0 0 / M i 0 1, 1; -1, 0]) (fun _ => by simp [Matrix.det_fin_two])
          (fun _ => a i) (fun _ => bTop) (fun _ => hbTop_pos) (fun _ => (ha2 i).trans (le_max_left _ _))
      let sysTopM : PivotSystem F 2 :=
        rank2MarkSysZ F σ (fun _ : Unit => s i) (fun _ _ _ => rfl)
          (fun _ => M i) (fun _ => hM i)
          (fun _ => a i) (fun _ => bTop) (fun _ => hbTop_pos) (fun _ => (ha_le i).trans (le_max_right _ _))
      have h1 := realWeightedPivotSum_of_redH F (isolatedMarkSystem F σ (s i) (a i) (ha2 i) (M i 0 0 / M i 0 1))
        sysTopIso (Equiv.refl Unit) sw (fun _ => rfl) (fun _ => rfl)
        (fun _ => le_max_left 2 (thick i))
        (fun _ k => by
          fin_cases k
          · change redH F (s i) _ (algebraicLiftH F (s i) hbTop_pos σ 1) = (1 : H F (s i) 2)
            rw [map_one, map_one]
          · change redH F (s i) (le_max_left 2 (thick i))
              (algebraicLiftH F (s i) hbTop_pos σ (M i 0 0 / M i 0 1)) =
              algebraicLiftH F (s i) (by decide : 1 ≤ 2) σ (M i 0 0 / M i 0 1)
            exact algebraicLiftH_redH F (s i) (by decide : 1 ≤ 2) (le_max_left 2 (thick i)) σ _) ![y, -y]
      have hsw_d : (![y, -y] : Fin 2 → ℝ) ∘ sw = ![-y, y] := by
        ext k; fin_cases k <;> simp [sw]
      rw [hsw_d] at h1
      have h2 := realWeightedPivotSum_of_redH F (sys₂.restrictGroup F id i) sysTopM
        eUnit.symm (Equiv.refl (Fin 2))
        (fun ⟨j, hj⟩ => by have hj' : j = i := hj; subst hj'; rfl)
        (fun ⟨j, hj⟩ => by have hj' : j = i := hj; subst hj'; rfl)
        (fun ⟨j, hj⟩ => by have hj' : j = i := hj; subst hj'; exact le_max_right 2 (thick j))
        (fun ⟨j, hj⟩ k => by
          have hj' : j = i := hj; subst hj'
          exact algebraicLiftH_redH F (s j) (hthick_pos j) (le_max_right 2 (thick j)) σ (M j 0 k)) ![y, -y]
      have h3 := rank2Sys_primitive_repCorr F σ (fun _ : Unit => s i) (fun _ _ _ => rfl)
        (fun _ => !![M i 0 0 / M i 0 1, 1; -1, 0]) (fun _ => M i)
        (fun _ => by simp [Matrix.det_fin_two]) (fun _ => hM i)
        (fun _ => M i 0 1) (fun _ => h1_ne)
        (fun _ k => by
          fin_cases k
          · simp [mul_div_cancel₀ _ h1_ne]
          · simp)
        (fun _ => a i) (fun _ => bTop) (fun _ => hbTop_pos)
        (fun _ => (ha_le i).trans (le_max_right _ _)) ![y, -y]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at h3
      simp only [Equiv.coe_refl, Function.comp_id] at h2
      rw [← h2, h3, h1]
  have hsum_eq : ∑ i : ι, realWeightedPivotSum F (sys₂.restrictGroup F id i) ![y, -y] =
      isoSum + repCorr := by
    simp_rw [hsingle]
    rw [Finset.sum_sub_distrib, sub_eq_add_neg]
  have hcross_eq : crossContact F sys₂ id = slotPairContactAZ p s a := by
    unfold crossContact
    change (1 / 2 : ℝ) * ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j : ι => j ≠ i),
      (a i : ℝ) * (a j : ℝ) * contactR p (s i) (s j) = _
    have h2 := two_mul_slotPairContactAZ p s hs a
    have hfilt : ∀ i : ι, Finset.univ.filter (fun j : ι => j ≠ i) = Finset.univ.erase i := by
      intro i; ext j; simp [Finset.mem_erase]
    simp_rw [hfilt]
    linarith
  rw [hsum_eq, hcross_eq] at hsep
  exact hsep

end SymPowerVolume

end TwoBand.Volume
