import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.Localization.FractionRing
import OAI.NumberTheory.Beal.Jets.PrismLift
import OAI.NumberTheory.Transcendence.Arith.Local.Adic

/-!
# Valuation-Domain Length and Cyclic Decomposition

This module develops valuation length for finitely presented torsion modules over an
arbitrary rank-1 valuation domain `ValDomain V`, and instantiates it for:
1. `V0 p = PreTilt (OC p) p` (the tilt valuation ring `A_inf / p A_inf`), and
2. `OC p = Local.integers ℂ_[p]` (the valuation ring `𝒪_{ℂ_p}`).

Key results:
- `ValDomain.fg_ideal_principal`: every finitely generated ideal is principal.
- `ValDomain.fg_submodule_free`: every finitely generated submodule of `Fin n → V` is free of
  rank `k ≤ n`.
- `ValDomain.smith_diagonal`: every nonsingular square matrix over `V` is equivalent over `GL_n(V)`
  to a diagonal matrix.
- `ValDomain.vlen`: well-defined, nonnegative, positive on nonzero modules, additive in short
  exact sequences, equals `v z` on `V / (z)`, and satisfies cyclic refinement (`vlen_cyclic`) and
  annihilation (`annihilator_of_vlen`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Jets

open scoped Classical BigOperators Matrix
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith

/-! ## Abstract rank-1 valuation domain -/

/-- A commutative domain equipped with an additive real valuation controlling divisibility. -/
structure ValDomain (V : Type*) [CommRing V] [IsDomain V] where
  val : V → ℝ
  val_nonneg : ∀ x, 0 ≤ val x
  val_one : val 1 = 0
  val_mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → val (x * y) = val x + val y
  dvd_of_val_le : ∀ {x y}, x ≠ 0 → (y = 0 ∨ val x ≤ val y) → x ∣ y
  val_le_of_dvd : ∀ {x y}, y ≠ 0 → x ∣ y → val x ≤ val y
  isUnit_of_val_eq_zero : ∀ {x}, x ≠ 0 → val x = 0 → IsUnit x

namespace ValDomain

variable {V : Type*} [CommRing V] [IsDomain V] (D : ValDomain V)
include D

lemma val_zero_of_isUnit {x : V} (hx : IsUnit x) : D.val x = 0 := by
  obtain ⟨u, rfl⟩ := hx
  have h1 : (u : V) ≠ 0 := u.ne_zero
  have h2 : (↑u⁻¹ : V) ≠ 0 := u⁻¹.ne_zero
  have hmul : D.val (u : V) + D.val (↑u⁻¹ : V) = 0 := by
    rw [← D.val_mul h1 h2, Units.mul_inv, D.val_one]
  linarith [D.val_nonneg (u : V), D.val_nonneg (↑u⁻¹ : V)]

lemma isUnit_iff {x : V} (hx : x ≠ 0) : IsUnit x ↔ D.val x = 0 :=
  ⟨D.val_zero_of_isUnit, D.isUnit_of_val_eq_zero hx⟩

lemma val_neg {x : V} (hx : x ≠ 0) : D.val (-x) = D.val x := by
  have h1 : (-1 : V) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [show -x = (-1) * x by ring, D.val_mul h1 hx,
    D.val_zero_of_isUnit isUnit_one.neg, zero_add]

lemma val_prod {ι : Type*} (s : Finset ι) (f : ι → V) (hf : ∀ i ∈ s, f i ≠ 0) :
    D.val (∏ i ∈ s, f i) = ∑ i ∈ s, D.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [D.val_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : (∏ i ∈ s, f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [D.val_mul ha0 hs0, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma dvd_total (x y : V) : x ∣ y ∨ y ∣ x := by
  by_cases hx : x = 0
  · exact Or.inr (hx ▸ dvd_zero y)
  by_cases hy : y = 0
  · exact Or.inl (hy ▸ dvd_zero x)
  rcases le_total (D.val x) (D.val y) with h | h
  · exact Or.inl (D.dvd_of_val_le hx (Or.inr h))
  · exact Or.inr (D.dvd_of_val_le hy (Or.inr h))

lemma exists_dvd_finset {ι : Type*} (s : Finset ι) (f : ι → V) :
    ∃ d : V, (∀ i ∈ s, d ∣ f i) ∧ (d = 0 ∨ ∃ i ∈ s, d = f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, Or.inl rfl⟩
  | @insert a s ha ih =>
    obtain ⟨d, hd, hdmem⟩ := ih
    rcases D.dvd_total d (f a) with h | h
    · refine ⟨d, fun i hi => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact h
        · exact hd i hi'
      · rcases hdmem with rfl | ⟨j, hj, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j, Finset.mem_insert_of_mem hj, rfl⟩
    · refine ⟨f a, fun i hi => ?_, Or.inr ⟨a, Finset.mem_insert_self a s, rfl⟩⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact dvd_rfl
      · exact h.trans (hd i hi')

/-- Every finitely generated ideal of a valuation domain is principal. -/
lemma fg_ideal_principal (I : Ideal V) (hI : I.FG) : I.IsPrincipal := by
  obtain ⟨s, rfl⟩ := hI
  obtain ⟨d, hd, hmem⟩ := D.exists_dvd_finset s id
  refine ⟨⟨d, le_antisymm ?_ ?_⟩⟩
  · rw [Submodule.span_le]
    intro x hx
    exact Ideal.mem_span_singleton.mpr (hd x hx)
  · rw [Ideal.span_singleton_le_iff_mem]
    rcases hmem with rfl | ⟨a, ha, rfl⟩
    · exact Ideal.zero_mem _
    · exact Ideal.subset_span ha

/-! ## Freeness of finitely generated submodules of `V^n` -/

/-- Every finitely generated submodule of `Fin n → V` is free of rank `k ≤ n`. -/
lemma fg_submodule_free : ∀ {n : ℕ} (N : Submodule V (Fin n → V)), N.FG →
    ∃ (k : ℕ) (_ : k ≤ n), Nonempty (Module.Basis (Fin k) V N)
  | 0, N, _ => by
    refine ⟨0, le_rfl, ⟨Module.Basis.mk (v := Fin.elim0) ?_ ?_⟩⟩
    · exact linearIndependent_empty_type
    · intro x _
      have hx : x = 0 := Subtype.ext (funext fun i => i.elim0)
      rw [hx]
      exact zero_mem _
  | n + 1, N, hN => by
    let proj : (Fin (n + 1) → V) →ₗ[V] V := LinearMap.proj (Fin.last n)
    let I : Ideal V := N.map proj
    have hI : I.FG := hN.map proj
    obtain ⟨c, hc⟩ := (D.fg_ideal_principal I hI).principal
    -- Embed `Fin n → V` into `Fin (n + 1) → V` with 0 at `Fin.last n`.
    let emb : (Fin n → V) →ₗ[V] (Fin (n + 1) → V) :=
      { toFun := fun v => Fin.snoc v 0
        map_add' := fun x y => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
        map_smul' := fun r x => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp }
    let init : (Fin (n + 1) → V) →ₗ[V] (Fin n → V) :=
      { toFun := Fin.init
        map_add' := fun x y => rfl
        map_smul' := fun r x => rfl }
    have hemb_init (v : Fin (n + 1) → V) (hv : v (Fin.last n) = 0) :
        emb (init v) = v := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [emb, hv]
      · intro j; change Fin.snoc (Fin.init v) 0 j.castSucc = v j.castSucc
        rw [Fin.snoc_castSucc]; rfl
    have hinit_emb (v : Fin n → V) : init (emb v) = v := by
      ext j
      change Fin.snoc (α := fun _ => V) v (0 : V) j.castSucc = v j
      rw [Fin.snoc_castSucc]
    by_cases hc0 : c = 0
    · have hzero : ∀ x ∈ N, x (Fin.last n) = 0 := by
        intro x hx
        have hmem : proj x ∈ I := ⟨x, hx, rfl⟩
        rw [hc, hc0] at hmem
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
        simpa [proj] using ha.symm
      let N' : Submodule V (Fin n → V) := N.map init
      have hN' : N'.FG := hN.map init
      obtain ⟨k, hk, ⟨b'⟩⟩ := fg_submodule_free N' hN'
      let e : N' ≃ₗ[V] N :=
        { toFun := fun x => ⟨emb x.1, by
            obtain ⟨y, hy, hyx⟩ := x.2
            have : emb (init y) = y := hemb_init y (hzero y hy)
            rw [← hyx, this]; exact hy⟩
          invFun := fun x => ⟨init x.1, ⟨x.1, x.2, rfl⟩⟩
          left_inv := fun x => Subtype.ext (hinit_emb x.1)
          right_inv := fun x => Subtype.ext (hemb_init x.1 (hzero x.1 x.2))
          map_add' := fun x y => Subtype.ext (emb.map_add x.1 y.1)
          map_smul' := fun r x => Subtype.ext (emb.map_smul r x.1) }
      exact ⟨k, hk.trans (Nat.le_succ n), ⟨b'.map e⟩⟩
    · -- `c ≠ 0`: pick `u ∈ N` with `u (Fin.last n) = c`, split `N = V • u ⊕ (N ∩ ker proj)`.
      have hcI : c ∈ I := by rw [hc]; exact Ideal.subset_span (Set.mem_singleton c)
      obtain ⟨u, huN, huc⟩ := hcI
      let K : Submodule V (Fin (n + 1) → V) := N ⊓ LinearMap.ker proj
      -- Show `K` is finitely generated using generators of `N`.
      obtain ⟨S, hS⟩ := hN
      have hdiv : ∀ s ∈ S, ∃ a : V, s (Fin.last n) = a * c := by
        intro s hs
        have : proj s ∈ I := ⟨s, hS ▸ Submodule.subset_span hs, rfl⟩
        rw [hc, Ideal.mem_span_singleton] at this
        obtain ⟨a, ha⟩ := this
        exact ⟨a, ha.trans (mul_comm c a)⟩
      choose a ha using fun s : S => hdiv s.1 s.2
      let T : Finset (Fin (n + 1) → V) := S.attach.image fun s => s.1 - a s • u
      have hK_fg : K.FG := by
        refine ⟨T, le_antisymm ?_ ?_⟩
        · rw [Submodule.span_le]
          rintro x hx
          obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
          refine ⟨N.sub_mem (hS ▸ Submodule.subset_span s.2) (N.smul_mem _ huN), ?_⟩
          show (s.1 - a s • u) (Fin.last n) = 0
          simp [proj] at huc
          simp [ha s, huc]
        · intro x ⟨hxN, hx0⟩
          have hxS : x ∈ Submodule.span V (S : Set (Fin (n + 1) → V)) := hS ▸ hxN
          rw [Finsupp.mem_span_iff_linearCombination] at hxS
          obtain ⟨l, hl⟩ := hxS
          let sumA : V := ∑ s ∈ l.support, l s * a s
          have hsumA_c : sumA * c = 0 := by
            have := congrArg (fun f : Fin (n + 1) → V => f (Fin.last n)) hl
            change (∑ s ∈ l.support, l s • s.1) (Fin.last n) = x (Fin.last n) at this
            rw [show x (Fin.last n) = 0 from hx0] at this
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
            rw [← this, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [ha s, mul_assoc]
          have hsumA0 : sumA = 0 := (mul_eq_zero.mp hsumA_c).resolve_right hc0
          have hx_eq : x = ∑ s ∈ l.support, l s • (s.1 - a s • u) := by
            have h1 : ∑ s ∈ l.support, l s • (s.1 - a s • u) =
                (∑ s ∈ l.support, l s • s.1) - sumA • u := by
              simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, sumA, Finset.sum_smul]
            rw [h1, hsumA0, zero_smul, sub_zero]
            exact hl.symm
          rw [hx_eq]
          refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
          exact Submodule.subset_span (Finset.mem_image.mpr ⟨s, Finset.mem_attach _ s, rfl⟩)
      -- Transfer `K` to `Fin n → V`.
      let N' : Submodule V (Fin n → V) := K.map init
      have hN' : N'.FG := hK_fg.map init
      obtain ⟨k, hk, ⟨b'⟩⟩ := fg_submodule_free N' hN'
      let eK : N' ≃ₗ[V] K :=
        { toFun := fun x => ⟨emb x.1, by
            obtain ⟨y, hy, hyx⟩ := x.2
            have : emb (init y) = y := hemb_init y hy.2
            rw [← hyx, this]; exact hy⟩
          invFun := fun x => ⟨init x.1, ⟨x.1, x.2, rfl⟩⟩
          left_inv := fun x => Subtype.ext (hinit_emb x.1)
          right_inv := fun x => Subtype.ext (hemb_init x.1 x.2.2)
          map_add' := fun x y => Subtype.ext (emb.map_add x.1 y.1)
          map_smul' := fun r x => Subtype.ext (emb.map_smul r x.1) }
      -- Combine `b'` on `K` with `⟨u, huN⟩` to form a basis of `N` of size `k + 1`.
      let v : Fin (k + 1) → N :=
        Fin.snoc (fun i => ⟨(eK (b' i)).1, (eK (b' i)).2.1⟩) ⟨u, huN⟩
      have hv_li : LinearIndependent V v := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hlast : g (Fin.last k) = 0 := by
          have := congrArg (fun x : N => x.1 (Fin.last n)) hg
          rw [Fin.sum_univ_castSucc] at this
          simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower,
            Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_zero,
            Pi.zero_apply] at this
          have h0 : ∀ i : Fin k, (v i.castSucc).1 (Fin.last n) = 0 := by
            intro i
            simp only [v, Fin.snoc_castSucc]
            exact (eK (b' i)).2.2
          simp only [h0, mul_zero, Finset.sum_const_zero, zero_add, v, Fin.snoc_last] at this
          exact (mul_eq_zero.mp (by rwa [show u (Fin.last n) = c from huc] at this)).resolve_right hc0
        have hrest : ∑ i : Fin k, g i.castSucc • b' i = 0 := by
          apply eK.injective
          apply Subtype.ext
          rw [map_sum, map_zero, Submodule.coe_zero]
          have h1 := congrArg Subtype.val hg
          rw [Fin.sum_univ_castSucc, hlast, zero_smul, add_zero] at h1
          simpa [v] using h1
        have hgi : ∀ i : Fin k, g i.castSucc = 0 :=
          Fintype.linearIndependent_iff.mp b'.linearIndependent _ hrest
        intro i
        refine Fin.lastCases hlast hgi i
      have hv_span : ⊤ ≤ Submodule.span V (Set.range v) := by
        intro x _
        have hmemI : proj x.1 ∈ I := ⟨x.1, x.2, rfl⟩
        rw [hc, Ideal.mem_span_singleton] at hmemI
        obtain ⟨q, hq⟩ := hmemI
        have hxK : x.1 - q • u ∈ K := by
          refine ⟨N.sub_mem x.2 (N.smul_mem q huN), ?_⟩
          show (x.1 - q • u) (Fin.last n) = 0
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, show u (Fin.last n) = c from huc]
          have : x.1 (Fin.last n) = c * q := hq
          rw [this, mul_comm, sub_self]
        let yK : K := ⟨x.1 - q • u, hxK⟩
        let y' : N' := eK.symm yK
        have hy_eq : x = (∑ i : Fin k, (b'.repr y' i) • v i.castSucc) + q • v (Fin.last k) := by
          apply Subtype.ext
          have hb : ∑ i : Fin k, (b'.repr y' i) • (eK (b' i)).1 = yK.1 := by
            have h1 := congrArg (fun z => (eK z).1) (b'.sum_repr y')
            rw [map_sum, Submodule.coe_sum] at h1
            simpa only [map_smul, Submodule.coe_smul_of_tower, y', LinearEquiv.apply_symm_apply] using h1
          simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower, v,
            Fin.snoc_castSucc, Fin.snoc_last, hb, yK, sub_add_cancel]
        rw [hy_eq]
        refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
          (Submodule.smul_mem _ _ ?_)
        · exact Submodule.subset_span ⟨i.castSucc, rfl⟩
        · exact Submodule.subset_span ⟨Fin.last k, rfl⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, ⟨Module.Basis.mk hv_li hv_span⟩⟩

/-! ## Smith Normal Form over `V` -/

/-- Any nonsingular `n × n` matrix over a valuation domain is `GL_n(V)`-equivalent to a
diagonal matrix with nonzero diagonal entries. -/
lemma smith_diagonal : ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) V), B.det ≠ 0 →
    ∃ (P Q : Matrix (Fin n) (Fin n) V) (d : Fin n → V),
      IsUnit P.det ∧ IsUnit Q.det ∧ (∀ i, d i ≠ 0) ∧
      P * B * Q = Matrix.diagonal d
  | 0, B, _ => ⟨1, 1, Fin.elim0, by simp, by simp, fun i => i.elim0, by ext i; exact i.elim0⟩
  | n + 1, B, hB => by
    -- Find a nonzero entry of `B` minimizing `D.val`.
    let nz : Finset (Fin (n + 1) × Fin (n + 1)) :=
      Finset.univ.filter fun p => B p.1 p.2 ≠ 0
    have hnz : nz.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hB0 : B = 0 := by
        ext i j
        by_contra hne
        have : (i, j) ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hempty] at this
        exact Finset.notMem_empty _ this
      rw [hB0, Matrix.det_zero] at hB
      exact hB rfl
    obtain ⟨⟨i₀, j₀⟩, hp₀, hmin⟩ := nz.exists_min_image (fun p => D.val (B p.1 p.2)) hnz
    have hB0ne : B i₀ j₀ ≠ 0 := (Finset.mem_filter.mp hp₀).2
    -- Swap row `0` with `i₀` and col `0` with `j₀`.
    let σr : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
    let σc : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
    let Pr : Matrix (Fin (n + 1)) (Fin (n + 1)) V := σr.permMatrix V
    let Qc : Matrix (Fin (n + 1)) (Fin (n + 1)) V := σc.permMatrix V
    let B₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) V := Pr * B * Qc
    have hPr_unit : IsUnit Pr.det := by
      rw [Matrix.det_permutation]
      exact (Units.map (Int.castRingHom V).toMonoidHom (Equiv.Perm.sign σr)).isUnit
    have hQc_unit : IsUnit Qc.det := by
      rw [Matrix.det_permutation]
      exact (Units.map (Int.castRingHom V).toMonoidHom (Equiv.Perm.sign σc)).isUnit
    have hB₁_apply : ∀ i j, B₁ i j = B (σr i) (σc⁻¹ j) := by
      intro i j
      change ((σr.permMatrix V * B) * σc.permMatrix V) i j = _
      rw [Matrix.mul_apply, Finset.sum_eq_single (σc⁻¹ j)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (σr i)]
        · simp [Equiv.Perm.permMatrix]
        · intro k _ hk; simp [Equiv.Perm.permMatrix, hk.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        have hne : σc k ≠ j := fun h => hk (by
          change k = σc.symm j
          rw [← h, Equiv.symm_apply_apply])
        simp [Equiv.Perm.permMatrix, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h00 : B₁ 0 0 = B i₀ j₀ := by
      rw [hB₁_apply]
      simp [σr, σc]
    have h00ne : B₁ 0 0 ≠ 0 := h00 ▸ hB0ne
    have hdiv_all : ∀ i j, B₁ 0 0 ∣ B₁ i j := by
      intro i j
      by_cases h0 : B₁ i j = 0
      · exact h0 ▸ dvd_zero _
      · apply D.dvd_of_val_le h00ne
        right
        rw [h00, hB₁_apply]
        exact hmin (σr i, σc⁻¹ j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hB₁_apply]⟩)
    -- Clear first column and first row using lower/upper triangular unit matrices.
    choose r hr using fun i : Fin (n + 1) => hdiv_all i 0
    choose c hc using fun j : Fin (n + 1) => hdiv_all 0 j
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) V :=
      Matrix.of fun i j => if i = j then 1 else if j = 0 then -r i else 0
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) V :=
      Matrix.of fun i j => if i = j then 1 else if i = 0 then -c j else 0
    have hL_tri : L.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hlt : i < j := hij
      have hne : i ≠ j := hlt.ne
      have hj0 : j ≠ 0 := by
        intro h0; subst h0; exact (Fin.zero_le i).not_gt hlt
      simp [L, hne, hj0]
    have hL_det : L.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular L hL_tri]
      simp [L]
    have hU_tri : U.BlockTriangular id := by
      intro i j hij
      have hlt : j < i := hij
      have hne : i ≠ j := hlt.ne'
      have hi0 : i ≠ 0 := by
        intro h0; subst h0; exact (Fin.zero_le j).not_gt hlt
      simp [U, hne, hi0]
    have hU_det : U.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hU_tri]
      simp [U]
    let B₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) V := L * B₁ * U
    have hLB₁ : ∀ i j, (L * B₁) i j = if i = 0 then B₁ 0 j else B₁ i j - r i * B₁ 0 j := by
      intro i j
      rw [Matrix.mul_apply]
      by_cases hi : i = 0
      · subst hi
        rw [ite_eq_left rfl, Finset.sum_eq_single 0]
        · simp [L]
        · intro k _ hk; simp [L, hk, hk.symm]
        · intro h; exact absurd (Finset.mem_univ 0) h
      · rw [ite_eq_right (fun h => absurd h hi)]
        have hsum : ∑ k : Fin (n + 1), L i k * B₁ k j =
            L i 0 * B₁ 0 j + L i i * B₁ i j := by
          rw [← Finset.sum_subset (s₁ := {0, i}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair (Ne.symm hi)]
          · intro k _ hk
            have hk0 : k ≠ 0 := fun h => hk (by simp [h])
            have hki : k ≠ i := fun h => hk (by simp [h])
            simp [L, Ne.symm hki, hk0]
        rw [hsum]
        simp [L, hi, sub_eq_add_neg, add_comm]
    have hB₂_00 : B₂ 0 0 = B₁ 0 0 := by
      change ((L * B₁) * U) 0 0 = B₁ 0 0
      rw [Matrix.mul_apply, Finset.sum_eq_single 0]
      · simp [hLB₁, U]
      · intro k _ hk; simp [U, hk]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hB₂_0j : ∀ j : Fin n, B₂ 0 j.succ = 0 := by
      intro j
      change ((L * B₁) * U) 0 j.succ = 0
      rw [Matrix.mul_apply]
      have hsum : ∑ k : Fin (n + 1), (L * B₁) 0 k * U k j.succ =
          (L * B₁) 0 0 * U 0 j.succ + (L * B₁) 0 j.succ * U j.succ j.succ := by
        rw [← Finset.sum_subset (s₁ := {0, j.succ}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair (Fin.succ_ne_zero j).symm]
        · intro k _ hk
          have hk0 : k ≠ 0 := fun h => hk (by simp [h])
          have hkj : k ≠ j.succ := fun h => hk (by simp [h])
          simp [U, hk0, hkj]
      rw [hsum]
      simp only [hLB₁, U, ↓reduceIte, Matrix.of_apply, (Fin.succ_ne_zero j).symm,
        hc j.succ]
      ring
    have hB₂_i0 : ∀ i : Fin n, B₂ i.succ 0 = 0 := by
      intro i
      change ((L * B₁) * U) i.succ 0 = 0
      rw [Matrix.mul_apply, Finset.sum_eq_single 0]
      · simp [hLB₁, U, Fin.succ_ne_zero, hr i.succ, mul_comm]
      · intro k _ hk; simp [U, hk]
      · intro h; exact absurd (Finset.mem_univ 0) h
    let C : Matrix (Fin n) (Fin n) V := Matrix.of fun i j => B₂ i.succ j.succ
    -- Show `B₂.det = B₁ 0 0 * C.det`.
    have hB₂_det : B₂.det = B₁ 0 0 * C.det := by
      rw [Matrix.det_succ_row_zero B₂, Finset.sum_eq_single 0]
      · simp only [Fin.val_zero, pow_zero, one_mul, hB₂_00]
        congr 1
      · intro j _ hj
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
        simp [hB₂_0j j']
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hB₂_ne : B₂.det ≠ 0 := by
      simp only [B₂, B₁, Matrix.det_mul, hL_det, hU_det, one_mul, mul_one]
      exact mul_ne_zero (mul_ne_zero hPr_unit.ne_zero hB) hQc_unit.ne_zero
    have hC_ne : C.det ≠ 0 := by
      rw [hB₂_det] at hB₂_ne
      exact right_ne_zero_of_mul hB₂_ne
    obtain ⟨P', Q', d', hP'u, hQ'u, hd'ne, hPQ'⟩ := smith_diagonal C hC_ne
    -- Lift `P', Q'` to `(n+1) × (n+1)` block matrices `diag(1, P')` and `diag(1, Q')`.
    let liftM : Matrix (Fin n) (Fin n) V → Matrix (Fin (n + 1)) (Fin (n + 1)) V := fun M =>
      Matrix.of fun i j =>
        Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => M i' j') j) i
    have hlift_det : ∀ M : Matrix (Fin n) (Fin n) V, (liftM M).det = M.det := by
      intro M
      rw [Matrix.det_succ_row_zero (liftM M), Finset.sum_eq_single 0]
      · simp only [liftM, Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, Fin.cases_zero]
        congr 1
      · intro j _ hj
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
        simp [liftM]
      · intro h; exact absurd (Finset.mem_univ 0) h
    let Pfinal := liftM P' * L * Pr
    let Qfinal := Qc * U * liftM Q'
    let dfinal : Fin (n + 1) → V := Fin.cons (B₁ 0 0) d'
    refine ⟨Pfinal, Qfinal, dfinal, ?_, ?_, ?_, ?_⟩
    · simp only [Pfinal, Matrix.det_mul, hlift_det, hL_det, mul_one]
      exact hP'u.mul hPr_unit
    · simp only [Qfinal, Matrix.det_mul, hlift_det, hU_det, mul_one]
      exact hQc_unit.mul hQ'u
    · intro i
      refine Fin.cases h00ne hd'ne i
    · have hassoc : Pfinal * B * Qfinal = liftM P' * B₂ * liftM Q' := by
        simp only [Pfinal, Qfinal, B₂, B₁, Matrix.mul_assoc]
      rw [hassoc]
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · -- (0, 0) entry
        rw [Matrix.mul_apply, Finset.sum_eq_single 0]
        · rw [Matrix.mul_apply, Finset.sum_eq_single 0]
          · simp [liftM, dfinal, hB₂_00]
          · intro k _ hk; obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk; simp [liftM]
          · intro h; exact absurd (Finset.mem_univ 0) h
        · intro k _ hk; obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk; simp [liftM]
        · intro h; exact absurd (Finset.mem_univ 0) h
      · -- (0, j'.succ) entry
        rw [Matrix.mul_apply]
        have h0k : ∀ k : Fin (n + 1), (liftM P' * B₂) 0 k * liftM Q' k j'.succ = 0 := by
          intro k
          refine Fin.cases ?_ (fun k' => ?_) k
          · simp [liftM]
          · have : (liftM P' * B₂) 0 k'.succ = 0 := by
              rw [Matrix.mul_apply, Finset.sum_eq_single 0]
              · simp [liftM, hB₂_0j k']
              · intro l _ hl; obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.mpr hl; simp [liftM]
              · intro h; exact absurd (Finset.mem_univ 0) h
            rw [this, zero_mul]
        simp [h0k, dfinal, (Fin.succ_ne_zero j').symm]
      · -- (i'.succ, 0) entry
        rw [Matrix.mul_apply, Finset.sum_eq_single 0]
        · have : (liftM P' * B₂) i'.succ 0 = 0 := by
            rw [Matrix.mul_apply, Fin.sum_univ_succ]
            simp [liftM, hB₂_i0]
          rw [this, zero_mul]
          simp [dfinal]
        · intro k _ hk; obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk; simp [liftM]
        · intro h; exact absurd (Finset.mem_univ 0) h
      · -- (i'.succ, j'.succ) entry
        have h1 : (liftM P' * B₂ * liftM Q') i'.succ j'.succ = (P' * C * Q') i' j' := by
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp only [liftM, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, mul_zero, zero_add]
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k' _ => ?_
          congr 1
          rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]
          simp [C]
        rw [h1, hPQ']
        simp [Matrix.diagonal_apply, dfinal]

/-! ## Finitely presented torsion modules and valuation length -/

/-- A `V`-module is finitely presented torsion if it is isomorphic to `V^n / B(V^n)` for a
nonsingular square matrix `B`. -/
def IsFPTorsion (V : Type*) [CommRing V] (M : Type*) [AddCommGroup M] [Module V M] : Prop :=
  ∃ (n : ℕ) (B : Matrix (Fin n) (Fin n) V),
    B.det ≠ 0 ∧ Nonempty (((Fin n → V) ⧸ LinearMap.range B.mulVecLin) ≃ₗ[V] M)

/-- Two nonsingular presentations of the same module have the same determinant valuation. -/
lemma det_val_eq_of_equiv {n m : ℕ}
    {B : Matrix (Fin n) (Fin n) V} {C : Matrix (Fin m) (Fin m) V}
    (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (e : ((Fin n → V) ⧸ LinearMap.range B.mulVecLin) ≃ₗ[V]
         ((Fin m → V) ⧸ LinearMap.range C.mulVecLin)) :
    D.val B.det = D.val C.det := by
  let qB := Submodule.mkQ (LinearMap.range B.mulVecLin)
  let qC := Submodule.mkQ (LinearMap.range C.mulVecLin)
  -- Lift `e ∘ qB` to `L : (Fin n → V) →ₗ[V] (Fin m → V)` and `e.symm ∘ qC` to `R`.
  have hL : ∀ i : Fin n, ∃ w : Fin m → V, qC w = e (qB (Pi.single i 1)) :=
    fun i => Submodule.mkQ_surjective _ _
  choose lV hlV using hL
  let L : (Fin n → V) →ₗ[V] (Fin m → V) := (Pi.basisFun V (Fin n)).constr V lV
  have hLq : ∀ x, qC (L x) = e (qB x) := by
    intro x
    rw [← (Pi.basisFun V (Fin n)).sum_repr x, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [L, Pi.basisFun_apply, hlV]
  have hR : ∀ j : Fin m, ∃ v : Fin n → V, qB v = e.symm (qC (Pi.single j 1)) :=
    fun j => Submodule.mkQ_surjective _ _
  choose rV hrV using hR
  let R : (Fin m → V) →ₗ[V] (Fin n → V) := (Pi.basisFun V (Fin m)).constr V rV
  have hRq : ∀ y, qB (R y) = e.symm (qC y) := by
    intro y
    rw [← (Pi.basisFun V (Fin m)).sum_repr y, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [R, Pi.basisFun_apply, hrV]
  -- Consider the surjection `Φ : (Fin n ⊕ Fin m → V) →ₗ[V] M_C`, `(x, y) ↦ e (qB x) + qC y`.
  -- Two shears `U₁, U₂` (det = 1) convert `ker Φ` into `ker (0 ⊕ qC)` and `ker (e ∘ qB ⊕ 0)`.
  let LM : Matrix (Fin m) (Fin n) V := LinearMap.toMatrix' L
  let RM : Matrix (Fin n) (Fin m) V := LinearMap.toMatrix' R
  let U₁ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) V := Matrix.fromBlocks 1 0 (-LM) 1
  let U₂ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) V := Matrix.fromBlocks 1 (-RM) 0 1
  have hU₁_det : U₁.det = 1 := by simp [U₁]
  have hU₂_det : U₂.det = 1 := by simp [U₂]
  let U₁inv : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) V := Matrix.fromBlocks 1 0 LM 1
  let U₂inv : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) V := Matrix.fromBlocks 1 RM 0 1
  have hU₁_mul : U₁inv * U₁ = 1 := by
    simp [U₁inv, U₁, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hU₂_mul : U₂ * U₂inv = 1 := by
    simp [U₂inv, U₂, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  let S : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) V := U₁inv * U₂
  let Sinv : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) V := U₂inv * U₁
  have hS_det : S.det = 1 := by
    have : U₁inv.det = 1 := by simp [U₁inv]
    rw [Matrix.det_mul, this, hU₂_det, mul_one]
  have hS_mul : S * Sinv = 1 := by
    calc U₁inv * U₂ * (U₂inv * U₁)
        = U₁inv * (U₂ * U₂inv) * U₁ := by simp [Matrix.mul_assoc]
      _ = U₁inv * U₁ := by rw [hU₂_mul, Matrix.mul_one]
      _ = 1 := hU₁_mul
  have hSinv_mul : Sinv * S = 1 := by
    have hU₁_mul' : U₁ * U₁inv = 1 := by
      simp [U₁inv, U₁, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
    have hU₂_mul' : U₂inv * U₂ = 1 := by
      simp [U₂inv, U₂, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
    calc U₂inv * U₁ * (U₁inv * U₂)
        = U₂inv * (U₁ * U₁inv) * U₂ := by simp [Matrix.mul_assoc]
      _ = U₂inv * U₂ := by rw [hU₁_mul', Matrix.mul_one]
      _ = 1 := hU₂_mul'
  -- Block matrices `MB = diag(B, 1)` and `MC = diag(1, C)`.
  let MB : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) V := Matrix.fromBlocks B 0 0 1
  let MC : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) V := Matrix.fromBlocks 1 0 0 C
  have hMB_det : MB.det = B.det := by simp [MB]
  have hMC_det : MC.det = C.det := by simp [MC]
  have hLM : ∀ v, LM.mulVec v = L v := fun v => by
    change Matrix.toLin' (LinearMap.toMatrix' L) v = L v
    rw [Matrix.toLin'_toMatrix']
  have hRM : ∀ v, RM.mulVec v = R v := fun v => by
    change Matrix.toLin' (LinearMap.toMatrix' R) v = R v
    rw [Matrix.toLin'_toMatrix']
  -- Helper: `S` maps `range MB` into `range MC`, and `Sinv` maps `range MC` into `range MB`.
  have hS_maps : ∀ w, ∃ z, MC.mulVec z = (S * MB).mulVec w := by
    intro w
    let x : Fin n → V := w ∘ Sum.inl
    let y : Fin m → V := w ∘ Sum.inr
    have hw : w = Sum.elim x y := by ext k; cases k <;> rfl
    have h1 : (S * MB).mulVec w = Sum.elim (B.mulVec x - R y) (L (B.mulVec x - R y) + y) := by
      have hm1 : MB.mulVec (Sum.elim x y) = Sum.elim (B.mulVec x) y := by
        simp only [MB, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
          add_zero, zero_add]; rfl
      have hm2 : U₂.mulVec (Sum.elim (B.mulVec x) y) = Sum.elim (B.mulVec x - R y) y := by
        simp only [U₂, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
          Matrix.neg_mulVec, zero_add, hRM, ← sub_eq_add_neg]; rfl
      have hm3 : U₁inv.mulVec (Sum.elim (B.mulVec x - R y) y) =
          Sum.elim (B.mulVec x - R y) (L (B.mulVec x - R y) + y) := by
        simp only [U₁inv, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
          add_zero, hLM]; rfl
      dsimp only [S]
      rw [hw, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hm1, hm2, hm3]
    have hqC0 : qC (L (B.mulVec x - R y) + y) = 0 := by
      rw [map_add, hLq, map_sub, hRq, map_sub, e.apply_symm_apply]
      have hBx : qB (B.mulVec x) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
      rw [hBx, map_zero, zero_sub, neg_add_cancel]
    obtain ⟨vC, hvC⟩ := (Submodule.Quotient.mk_eq_zero _).mp hqC0
    refine ⟨Sum.elim (B.mulVec x - R y) vC, ?_⟩
    rw [h1]
    simp only [MC, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero,
      zero_add]
    exact congrArg (Sum.elim _) hvC
  have hSinv_maps : ∀ w, ∃ z, MB.mulVec z = (Sinv * MC).mulVec w := by
    intro w
    let x : Fin n → V := w ∘ Sum.inl
    let y : Fin m → V := w ∘ Sum.inr
    have hw : w = Sum.elim x y := by ext k; cases k <;> rfl
    have h1 : (Sinv * MC).mulVec w = Sum.elim (x + R (C.mulVec y - L x)) (C.mulVec y - L x) := by
      have hm1 : MC.mulVec (Sum.elim x y) = Sum.elim x (C.mulVec y) := by
        simp only [MC, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
          add_zero, zero_add]; rfl
      have hm2 : U₁.mulVec (Sum.elim x (C.mulVec y)) = Sum.elim x (C.mulVec y - L x) := by
        simp only [U₁, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
          Matrix.neg_mulVec, add_zero, hLM]
        change Sum.elim x (-L x + C.mulVec y) = Sum.elim x (C.mulVec y - L x)
        congr 1; abel
      have hm3 : U₂inv.mulVec (Sum.elim x (C.mulVec y - L x)) =
          Sum.elim (x + R (C.mulVec y - L x)) (C.mulVec y - L x) := by
        simp only [U₂inv, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
          zero_add, hRM]; rfl
      dsimp only [Sinv]
      rw [hw, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hm1, hm2, hm3]
    have hqB0 : qB (x + R (C.mulVec y - L x)) = 0 := by
      rw [map_add, hRq, map_sub, hLq, map_sub, e.symm_apply_apply]
      have hCy : qC (C.mulVec y) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩
      rw [hCy, map_zero, zero_sub, add_neg_cancel]
    obtain ⟨vB, hvB⟩ := (Submodule.Quotient.mk_eq_zero _).mp hqB0
    refine ⟨Sum.elim vB (C.mulVec y - L x), ?_⟩
    rw [h1]
    simp only [MB, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero,
      zero_add]
    exact congrArg (fun u => Sum.elim u _) hvB
  -- Assemble matrices `W₁, W₂` with `MC * W₁ = S * MB` and `MB * W₂ = Sinv * MC`.
  choose z₁ hz₁ using fun k => hS_maps (Pi.single k 1)
  choose z₂ hz₂ using fun k => hSinv_maps (Pi.single k 1)
  let W₁ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) V := Matrix.of fun i k => z₁ k i
  let W₂ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) V := Matrix.of fun i k => z₂ k i
  have hMW₁ : MC * W₁ = S * MB := by
    ext i k
    have h := congrFun (hz₁ k) i
    rw [Matrix.mulVec_single_one] at h
    exact h
  have hMW₂ : MB * W₂ = Sinv * MC := by
    ext i k
    have h := congrFun (hz₂ k) i
    rw [Matrix.mulVec_single_one] at h
    exact h
  have hdet1 : C.det ∣ B.det := by
    refine ⟨W₁.det, ?_⟩
    have := congrArg Matrix.det hMW₁
    rw [Matrix.det_mul, Matrix.det_mul, hMC_det, hS_det, one_mul, hMB_det] at this
    exact this.symm
  have hdet2 : B.det ∣ C.det := by
    refine ⟨W₂.det, ?_⟩
    have := congrArg Matrix.det hMW₂
    rw [Matrix.det_mul, Matrix.det_mul, hMB_det, hMC_det] at this
    have hSinv_det : Sinv.det = 1 := by
      have h := congrArg Matrix.det hS_mul
      rw [Matrix.det_mul, hS_det, one_mul, Matrix.det_one] at h
      exact h
    rw [hSinv_det, one_mul] at this
    exact this.symm
  exact le_antisymm (D.val_le_of_dvd hC hdet2) (D.val_le_of_dvd hB hdet1)

/-- Valuation length of a finitely presented torsion `V`-module. -/
def vlen {M : Type*} [AddCommGroup M] [Module V M] (hM : IsFPTorsion V M) : ℝ :=
  D.val hM.choose_spec.choose.det

lemma vlen_eq {n : ℕ} {B : Matrix (Fin n) (Fin n) V} (hB : B.det ≠ 0)
    {M : Type*} [AddCommGroup M] [Module V M] (hM : IsFPTorsion V M)
    (e : ((Fin n → V) ⧸ LinearMap.range B.mulVecLin) ≃ₗ[V] M) :
    D.vlen hM = D.val B.det := by
  unfold vlen
  obtain ⟨hdet, ⟨e₀⟩⟩ := hM.choose_spec.choose_spec
  exact D.det_val_eq_of_equiv hdet hB (e₀.trans e.symm)

lemma vlen_nonneg {M : Type*} [AddCommGroup M] [Module V M] (hM : IsFPTorsion V M) :
    0 ≤ D.vlen hM :=
  D.val_nonneg _

lemma vlen_congr {M₁ M₂ : Type*} [AddCommGroup M₁] [Module V M₁]
    [AddCommGroup M₂] [Module V M₂]
    (h₁ : IsFPTorsion V M₁) (h₂ : IsFPTorsion V M₂) (e : M₁ ≃ₗ[V] M₂) :
    D.vlen h₁ = D.vlen h₂ := by
  have ⟨n, B, hB, ⟨e₁⟩⟩ := h₁
  rw [D.vlen_eq hB h₁ e₁, D.vlen_eq hB h₂ (e₁.trans e)]

omit [IsDomain V] D in
/-- Cyclic quotient `V / (z)` is finitely presented torsion when `z ≠ 0`. -/
lemma isFPTorsion_cyclic {z : V} (hz : z ≠ 0) :
    IsFPTorsion V (V ⧸ Ideal.span {z}) := by
  let B : Matrix (Fin 1) (Fin 1) V := Matrix.diagonal (fun _ => z)
  have hB : B.det ≠ 0 := by simpa [B] using hz
  refine ⟨1, B, hB, ⟨?_⟩⟩
  let e1 : (Fin 1 → V) ≃ₗ[V] V := LinearEquiv.funUnique (Fin 1) V V
  have hr : (LinearMap.range B.mulVecLin).map e1.toLinearMap = Ideal.span {z} := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_range, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨v 0, by simp [e1, B]⟩
    · rintro ⟨a, rfl⟩
      refine ⟨B.mulVec (fun _ => a), ⟨fun _ => a, rfl⟩, ?_⟩
      simp [e1, B]
  exact Submodule.Quotient.equiv _ _ e1 hr

lemma vlen_cyclic {z : V} (hz : z ≠ 0) (h : IsFPTorsion V (V ⧸ Ideal.span {z})) :
    D.vlen h = D.val z := by
  let B : Matrix (Fin 1) (Fin 1) V := Matrix.diagonal (fun _ => z)
  have hB : B.det ≠ 0 := by simpa [B] using hz
  let e1 : (Fin 1 → V) ≃ₗ[V] V := LinearEquiv.funUnique (Fin 1) V V
  have hr : (LinearMap.range B.mulVecLin).map e1.toLinearMap = Ideal.span {z} := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_range, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨v 0, by simp [e1, B]⟩
    · rintro ⟨a, rfl⟩
      refine ⟨B.mulVec (fun _ => a), ⟨fun _ => a, rfl⟩, ?_⟩
      simp [e1, B]
  rw [D.vlen_eq hB h (Submodule.Quotient.equiv _ _ e1 hr)]
  simp [B]

/-- Cyclic decomposition of any finitely presented torsion `V`-module, with sum of valuations
equal to `vlen`. -/
lemma cyclic_decomp {M : Type*} [AddCommGroup M] [Module V M] (hM : IsFPTorsion V M) :
    ∃ (n : ℕ) (d : Fin n → V), (∀ i, d i ≠ 0) ∧
      Nonempty (((i : Fin n) → (V ⧸ Ideal.span {d i})) ≃ₗ[V] M) ∧
      D.vlen hM = ∑ i : Fin n, D.val (d i) := by
  have ⟨n, B, hB, ⟨e⟩⟩ := hM
  obtain ⟨P, Q, d, hPu, hQu, hdne, hPQ⟩ := D.smith_diagonal B hB
  -- `P` and `Q` are invertible matrices, giving `V^n / B(V^n) ≃ V^n / (diagonal d)(V^n)`.
  have hPu' : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr hPu
  have hQu' : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr hQu
  obtain ⟨uP, huP⟩ := hPu'
  have hPinvL : (↑uP⁻¹ : Matrix (Fin n) (Fin n) V) * P = 1 := by
    rw [← huP]; exact Units.inv_mul uP
  have hPinvR : P * (↑uP⁻¹ : Matrix (Fin n) (Fin n) V) = 1 := by
    rw [← huP]; exact Units.mul_inv uP
  let eP : (Fin n → V) ≃ₗ[V] (Fin n → V) :=
    { toLinearMap := P.mulVecLin
      invFun := (↑uP⁻¹ : Matrix (Fin n) (Fin n) V).mulVec
      left_inv := fun x => by
        show (↑uP⁻¹ : Matrix _ _ V).mulVec (P.mulVec x) = x
        rw [Matrix.mulVec_mulVec, hPinvL, Matrix.one_mulVec]
      right_inv := fun x => by
        show P.mulVec ((↑uP⁻¹ : Matrix _ _ V).mulVec x) = x
        rw [Matrix.mulVec_mulVec, hPinvR, Matrix.one_mulVec] }
  have hmap : (LinearMap.range B.mulVecLin).map eP.toLinearMap =
      LinearMap.range (Matrix.diagonal d).mulVecLin := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨uQ, huQ⟩ := hQu'
      have hQinvR : Q * (↑uQ⁻¹ : Matrix (Fin n) (Fin n) V) = 1 := by
        rw [← huQ]; exact Units.mul_inv uQ
      refine ⟨(↑uQ⁻¹ : Matrix _ _ V).mulVec x, ?_⟩
      change (Matrix.diagonal d).mulVec ((↑uQ⁻¹ : Matrix _ _ V).mulVec x) = P.mulVec (B.mulVec x)
      rw [← hPQ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        hQinvR, Matrix.mul_one]
    · rintro ⟨x, rfl⟩
      refine ⟨B.mulVec (Q.mulVec x), ⟨Q.mulVec x, rfl⟩, ?_⟩
      change P.mulVec (B.mulVec (Q.mulVec x)) = (Matrix.diagonal d).mulVec x
      rw [← hPQ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  let eDiag : ((Fin n → V) ⧸ LinearMap.range B.mulVecLin) ≃ₗ[V]
      ((Fin n → V) ⧸ LinearMap.range (Matrix.diagonal d).mulVecLin) :=
    Submodule.Quotient.equiv _ _ eP hmap
  -- Identify `(Fin n → V) / range (diagonal d)` with `Π i, V / (d i)`.
  let φ : (Fin n → V) →ₗ[V] ((i : Fin n) → (V ⧸ Ideal.span {d i})) :=
    LinearMap.pi fun i => (Submodule.mkQ (Ideal.span {d i})).comp (LinearMap.proj i)
  have hφ_surj : Function.Surjective φ := by
    intro y
    choose x hx using fun i => Submodule.mkQ_surjective (Ideal.span {d i}) (y i)
    exact ⟨x, funext hx⟩
  have hφ_ker : LinearMap.ker φ = LinearMap.range (Matrix.diagonal d).mulVecLin := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hx
      have hdiv : ∀ i : Fin n, ∃ c : V, x i = d i * c := fun i => by
        have hi := congrFun hx i
        change Submodule.Quotient.mk (x i) = (0 : V ⧸ Ideal.span {d i}) at hi
        rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hi
        exact hi
      choose c hc using hdiv
      refine ⟨c, funext fun i => ?_⟩
      change (Matrix.diagonal d).mulVec c i = x i
      rw [Matrix.mulVec_diagonal, ← hc i]
    · rintro ⟨c, hc⟩
      ext i
      rw [← hc]
      change Submodule.Quotient.mk ((Matrix.diagonal d).mulVec c i) = (0 : V ⧸ Ideal.span {d i})
      rw [Matrix.mulVec_diagonal, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      exact ⟨c i, rfl⟩
  let ePi : ((Fin n → V) ⧸ LinearMap.range (Matrix.diagonal d).mulVecLin) ≃ₗ[V]
      ((i : Fin n) → (V ⧸ Ideal.span {d i})) :=
    (Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans (LinearMap.quotKerEquivOfSurjective φ hφ_surj)
  have hval : D.val B.det = ∑ i : Fin n, D.val (d i) := by
    have hdet : P.det * B.det * Q.det = ∏ i : Fin n, d i := by
      have := congrArg Matrix.det hPQ
      rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at this
    have hprod_ne : (∏ i : Fin n, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hdne i
    have h1 := congrArg D.val hdet
    rw [D.val_mul (mul_ne_zero hPu.ne_zero hB) hQu.ne_zero, D.val_mul hPu.ne_zero hB,
      D.val_zero_of_isUnit hPu, D.val_zero_of_isUnit hQu, zero_add, add_zero,
      D.val_prod Finset.univ d (fun i _ => hdne i)] at h1
    exact h1
  refine ⟨n, d, hdne, ⟨(eDiag.trans ePi).symm.trans e⟩, ?_⟩
  rw [D.vlen_eq hB hM e, hval]

/-- Valuation length is additive in short exact sequences of finitely presented torsion modules. -/
lemma vlen_add_of_exact {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module V M₁]
    [AddCommGroup M₂] [Module V M₂]
    [AddCommGroup M₃] [Module V M₃]
    (h₁ : IsFPTorsion V M₁) (h₂ : IsFPTorsion V M₂) (h₃ : IsFPTorsion V M₃)
    (ι : M₁ →ₗ[V] M₂) (π : M₂ →ₗ[V] M₃)
    (hinj : Function.Injective ι) (hsurj : Function.Surjective π)
    (hex : LinearMap.range ι = LinearMap.ker π) :
    D.vlen h₂ = D.vlen h₁ + D.vlen h₃ := by
  have ⟨n₁, B₁, hB₁, ⟨e₁⟩⟩ := h₁
  have ⟨n₃, B₃, hB₃, ⟨e₃⟩⟩ := h₃
  let q₁ := Submodule.mkQ (LinearMap.range B₁.mulVecLin)
  let q₃ := Submodule.mkQ (LinearMap.range B₃.mulVecLin)
  -- Lift the basis of `V^{n₃}` along `π` into `M₂`.
  have hlift : ∀ j : Fin n₃, ∃ m : M₂, π m = e₃ (q₃ (Pi.single j 1)) :=
    fun j => hsurj _
  choose sV hsV using hlift
  let s : (Fin n₃ → V) →ₗ[V] M₂ := (Pi.basisFun V (Fin n₃)).constr V sV
  have hsπ : ∀ y, π (s y) = e₃ (q₃ y) := by
    intro y
    rw [← (Pi.basisFun V (Fin n₃)).sum_repr y, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [s, Pi.basisFun_apply, hsV]
  -- For each `j : Fin n₃`, `s (B₃ * e_j)` lies in `ker π = range ι`, lift to `V^{n₁}`.
  have hcol : ∀ j : Fin n₃, ∃ v : Fin n₁ → V, ι (e₁ (q₁ v)) = s (B₃.mulVec (Pi.single j 1)) := by
    intro j
    have hker : s (B₃.mulVec (Pi.single j 1)) ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, hsπ]
      have : q₃ (B₃.mulVec (Pi.single j 1)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨Pi.single j 1, rfl⟩
      rw [this, map_zero]
    rw [← hex] at hker
    obtain ⟨m₁, hm₁⟩ := hker
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ (e₁.symm m₁)
    exact ⟨v, by rw [hv, e₁.apply_symm_apply, hm₁]⟩
  choose cV hcV using hcol
  let C : Matrix (Fin n₁) (Fin n₃) V := Matrix.of fun i j => cV j i
  have hC : ∀ y : Fin n₃ → V, ι (e₁ (q₁ (C.mulVec y))) = s (B₃.mulVec y) := by
    intro y
    have hy : y = ∑ j : Fin n₃, y j • Pi.single j 1 := by
      simpa [Pi.basisFun_apply] using ((Pi.basisFun V (Fin n₃)).sum_repr y).symm
    conv_lhs => rw [hy]
    conv_rhs => rw [hy]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hCe : C.mulVec (Pi.single j 1) = cV j := by
      ext i; rw [Matrix.mulVec_single_one]; rfl
    rw [hCe, hcV j]
  -- Define the surjection `Φ : (Fin n₁ ⊕ Fin n₃ → V) →ₗ[V] M₂`.
  let Φ : (Fin n₁ ⊕ Fin n₃ → V) →ₗ[V] M₂ :=
    { toFun := fun w => ι (e₁ (q₁ (w ∘ Sum.inl))) + s (w ∘ Sum.inr)
      map_add' := fun w₁ w₂ => by
        show ι (e₁ (q₁ ((w₁ + w₂) ∘ Sum.inl))) + s ((w₁ + w₂) ∘ Sum.inr) = _
        have h1 : (w₁ + w₂) ∘ Sum.inl = (w₁ ∘ Sum.inl) + (w₂ ∘ Sum.inl) := rfl
        have h2 : (w₁ + w₂) ∘ Sum.inr = (w₁ ∘ Sum.inr) + (w₂ ∘ Sum.inr) := rfl
        rw [h1, h2, map_add, map_add, map_add, map_add]
        abel
      map_smul' := fun r w => by
        show ι (e₁ (q₁ ((r • w) ∘ Sum.inl))) + s ((r • w) ∘ Sum.inr) = _
        have h1 : (r • w) ∘ Sum.inl = r • (w ∘ Sum.inl) := rfl
        have h2 : (r • w) ∘ Sum.inr = r • (w ∘ Sum.inr) := rfl
        rw [h1, h2, map_smul, map_smul, map_smul, map_smul, smul_add]
        rfl }
  have hΦ_surj : Function.Surjective Φ := by
    intro m
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ (e₃.symm (π m))
    have hdiff : m - s y ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub, hsπ, hy, e₃.apply_symm_apply, sub_self]
    rw [← hex] at hdiff
    obtain ⟨m₁, hm₁⟩ := hdiff
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e₁.symm m₁)
    refine ⟨Sum.elim x y, ?_⟩
    change ι (e₁ (q₁ x)) + s y = m
    rw [hx, e₁.apply_symm_apply, hm₁, sub_add_cancel]
  let B₂ : Matrix (Fin n₁ ⊕ Fin n₃) (Fin n₁ ⊕ Fin n₃) V := Matrix.fromBlocks B₁ (-C) 0 B₃
  have hΦ_ker : LinearMap.ker Φ = LinearMap.range B₂.mulVecLin := by
    ext w
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    let x := w ∘ Sum.inl
    let y := w ∘ Sum.inr
    constructor
    · intro hw
      change ι (e₁ (q₁ x)) + s y = 0 at hw
      have hπ : e₃ (q₃ y) = 0 := by
        have := congrArg π hw
        rw [map_add, map_zero, hsπ] at this
        have hι0 : π (ι (e₁ (q₁ x))) = 0 := by
          rw [← LinearMap.mem_ker, ← hex]; exact ⟨_, rfl⟩
        rwa [hι0, zero_add] at this
      have hq30 : q₃ y = 0 := e₃.injective (by rwa [map_zero])
      obtain ⟨u₃, hu₃⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq30
      change B₃.mulVec u₃ = y at hu₃
      have hιeq : ι (e₁ (q₁ (x + C.mulVec u₃))) = 0 := by
        rw [map_add, map_add, map_add, hC u₃, hu₃, hw]
      have hq10 : q₁ (x + C.mulVec u₃) = 0 := e₁.injective (hinj (by simpa using hιeq))
      obtain ⟨u₁, hu₁⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq10
      change B₁.mulVec u₁ = x + C.mulVec u₃ at hu₁
      refine ⟨Sum.elim u₁ u₃, ?_⟩
      ext k
      cases k with
      | inl i =>
        have h := congrFun hu₁ i
        simp only [B₂, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec, Sum.elim_inl,
          Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply]
        change B₁.mulVec u₁ i + -C.mulVec u₃ i = x i
        rw [h]
        simp [x]
      | inr j =>
        simp only [B₂, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec, Sum.elim_inr,
          Matrix.zero_mulVec, zero_add]
        exact congrFun hu₃ j
    · rintro ⟨u, rfl⟩
      let u₁ := u ∘ Sum.inl
      let u₃ := u ∘ Sum.inr
      have hu : u = Sum.elim u₁ u₃ := by ext k; cases k <;> rfl
      have hB2u : B₂.mulVec u = Sum.elim (B₁.mulVec u₁ - C.mulVec u₃) (B₃.mulVec u₃) := by
        rw [hu]
        simp only [B₂, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.zero_mulVec,
          zero_add, ← sub_eq_add_neg]; rfl
      have h1 : (B₂.mulVecLin u) ∘ Sum.inl = B₁.mulVec u₁ - C.mulVec u₃ := by
        change B₂.mulVec u ∘ Sum.inl = _; rw [hB2u]; rfl
      have h2 : (B₂.mulVecLin u) ∘ Sum.inr = B₃.mulVec u₃ := by
        change B₂.mulVec u ∘ Sum.inr = _; rw [hB2u]; rfl
      change ι (e₁ (q₁ ((B₂.mulVecLin u) ∘ Sum.inl))) + s ((B₂.mulVecLin u) ∘ Sum.inr) = 0
      rw [h1, h2, map_sub, map_sub, map_sub, hC u₃]
      have hB1u : q₁ (B₁.mulVec u₁) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨u₁, rfl⟩
      rw [hB1u, map_zero, map_zero, zero_sub, neg_add_cancel]
  -- Reindex `Fin n₁ ⊕ Fin n₃ ≃ Fin (n₁ + n₃)`.
  let σ : Fin n₁ ⊕ Fin n₃ ≃ Fin (n₁ + n₃) := finSumFinEquiv
  let B₂' : Matrix (Fin (n₁ + n₃)) (Fin (n₁ + n₃)) V := B₂.reindex σ σ
  have hB₂'_det : B₂'.det = B₁.det * B₃.det := by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
  have hB₂'_ne : B₂'.det ≠ 0 := hB₂'_det ▸ mul_ne_zero hB₁ hB₃
  let eσ : (Fin (n₁ + n₃) → V) ≃ₗ[V] (Fin n₁ ⊕ Fin n₃ → V) :=
    LinearEquiv.funCongrLeft V V σ
  have hker' : LinearMap.ker (Φ.comp eσ.toLinearMap) = LinearMap.range B₂'.mulVecLin := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker, hΦ_ker,
      LinearMap.mem_range, LinearMap.mem_range]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u ∘ σ.symm, ?_⟩
      ext k
      have h := congrFun hu (σ.symm k)
      change B₂.mulVec u (σ.symm k) = v (σ (σ.symm k)) at h
      rw [Equiv.apply_symm_apply] at h
      rw [← h]
      change (∑ l : Fin (n₁ + n₃), B₂ (σ.symm k) (σ.symm l) * u (σ.symm l)) =
        ∑ l : Fin n₁ ⊕ Fin n₃, B₂ (σ.symm k) l * u l
      exact Equiv.sum_comp σ.symm (fun l => B₂ (σ.symm k) l * u l)
    · rintro ⟨u, hu⟩
      refine ⟨u ∘ σ, ?_⟩
      ext k
      have h := congrFun hu (σ k)
      change (∑ l : Fin (n₁ + n₃), B₂ (σ.symm (σ k)) (σ.symm l) * u l) = v (σ k) at h
      change (∑ l : Fin n₁ ⊕ Fin n₃, B₂ k l * u (σ l)) = v (σ k)
      rw [← h, ← Equiv.sum_comp σ (fun l => B₂ (σ.symm (σ k)) (σ.symm l) * u l)]
      simp only [Equiv.symm_apply_apply]
  let e₂ : ((Fin (n₁ + n₃) → V) ⧸ LinearMap.range B₂'.mulVecLin) ≃ₗ[V] M₂ :=
    (Submodule.quotEquivOfEq _ _ hker'.symm).trans
      (LinearMap.quotKerEquivOfSurjective (Φ.comp eσ.toLinearMap) (hΦ_surj.comp eσ.surjective))
  rw [D.vlen_eq hB₂'_ne h₂ e₂, D.vlen_eq hB₁ h₁ e₁, D.vlen_eq hB₃ h₃ e₃,
    hB₂'_det, D.val_mul hB₁ hB₃]

/-- Any finitely presented `V`-module killed by a nonzero element `z : V` is `IsFPTorsion`. -/
lemma isFPTorsion_of_annihilator {M : Type*} [AddCommGroup M] [Module V M]
    {m n : ℕ} (R : (Fin m → V) →ₗ[V] (Fin n → V))
    (e : ((Fin n → V) ⧸ LinearMap.range R) ≃ₗ[V] M)
    {z : V} (hz : z ≠ 0) (hann : ∀ x : M, z • x = 0) :
    IsFPTorsion V M := by
  let N : Submodule V (Fin n → V) := LinearMap.range R
  have hN_fg : N.FG := by
    refine ⟨Finset.univ.image (fun j : Fin m => R (Pi.single j 1)), ?_⟩
    have himg : ((Finset.univ.image fun j : Fin m => R (Pi.single j 1) : Finset (Fin n → V)) : Set _) =
        R '' (Set.range fun j : Fin m => (Pi.single j 1 : Fin m → V)) := by
      ext x; simp
    rw [himg, ← Submodule.map_span]
    have htop : Submodule.span V (Set.range fun j : Fin m => (Pi.single j 1 : Fin m → V)) = ⊤ := by
      have hb := (Pi.basisFun V (Fin m)).span_eq
      rwa [show (Pi.basisFun V (Fin m) : Fin m → Fin m → V) = fun j => Pi.single j 1 from
        funext (Pi.basisFun_apply V (Fin m))] at hb
    rw [htop, Submodule.map_top]
  obtain ⟨k, hk_le, ⟨b⟩⟩ := D.fg_submodule_free N hN_fg
  -- Since `z • (Fin n → V) ⊆ N` with `z ≠ 0`, `k = n` by linear independence over `FractionRing V`.
  have hzN : ∀ x : Fin n → V, z • x ∈ N := by
    intro x
    rw [← Submodule.Quotient.mk_eq_zero]
    apply e.injective
    rw [map_zero, show (Submodule.Quotient.mk (z • x) : (Fin n → V) ⧸ N) =
        z • Submodule.Quotient.mk x from rfl, map_smul, hann]
  -- Express each `z • e_i` in the basis `b` of `N`.
  let K := FractionRing V
  let ιK : V →+* K := algebraMap V K
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective V K
  have hzK : ιK z ≠ 0 := by intro h; exact hz (hιK_inj (h.trans (map_zero ιK).symm))
  let Bmat : Matrix (Fin n) (Fin k) V := Matrix.of fun i j => (b j).1 i
  -- Map standard vectors `z • e_i` into `N`, giving a `k × n` matrix `A` with `Bmat * A = z • 1`.
  let Amat : Matrix (Fin k) (Fin n) V :=
    Matrix.of fun j i => b.repr ⟨z • Pi.single i 1, hzN _⟩ j
  have hBA : Bmat * Amat = z • (1 : Matrix (Fin n) (Fin n) V) := by
    ext i l
    have hsum := congrArg (fun x : N => x.1 i) (b.sum_repr ⟨z • Pi.single l 1, hzN _⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hsum
    rw [Matrix.mul_apply]
    trans ∑ j : Fin k, Amat j l * Bmat i j
    · refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    · simp only [Amat, Bmat, Matrix.of_apply]
      rw [hsum]
      by_cases hil : i = l
      · subst hil; simp
      · simp [hil]
  -- Over `K`, `(Bmat.map ιK) * (Amat.map ιK) = (ιK z) • 1` is surjective, so `n ≤ k`.
  have hk_ge : n ≤ k := by
    have hBAK : Bmat.map ιK * Amat.map ιK = ιK z • (1 : Matrix (Fin n) (Fin n) K) := by
      rw [← Matrix.map_mul, hBA]
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    let fK : (Fin k → K) →ₗ[K] (Fin n → K) := (Bmat.map ιK).mulVecLin
    have hfK_surj : Function.Surjective fK := by
      intro y
      refine ⟨(ιK z)⁻¹ • (Amat.map ιK).mulVec y, ?_⟩
      change (Bmat.map ιK).mulVec ((ιK z)⁻¹ • (Amat.map ιK).mulVec y) = y
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBAK,
        Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hzK, one_smul]
    have := LinearMap.finrank_le_finrank_of_surjective hfK_surj
    simpa [Module.finrank_fin_fun] using this
  have hkn : k = n := le_antisymm hk_le hk_ge
  cases hkn
  have hBdet : Bmat.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hBA
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
      mul_one] at h1
    exact pow_ne_zero n hz h1.symm
  have hrange : LinearMap.range Bmat.mulVecLin = N := by
    ext x
    rw [LinearMap.mem_range]
    constructor
    · rintro ⟨c, hc⟩
      have hce : Bmat.mulVec c = (∑ j : Fin n, c j • b j).1 := by
        ext i
        simp [Bmat, Matrix.mulVec, dotProduct, mul_comm]
      rw [← hc]
      change Bmat.mulVec c ∈ N
      rw [hce]
      exact (∑ j : Fin n, c j • b j).2
    · intro hx
      refine ⟨fun j => b.repr ⟨x, hx⟩ j, ?_⟩
      ext i
      have hsum := congrArg (fun y : N => y.1 i) (b.sum_repr ⟨x, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hsum
      simpa [Bmat, Matrix.mulVec, dotProduct, mul_comm] using hsum
  exact ⟨n, Bmat, hBdet, ⟨(Submodule.quotEquivOfEq _ _ hrange).trans e⟩⟩

/-- Valuation length is zero iff the module is subsingleton (zero). -/
lemma vlen_eq_zero_iff_subsingleton {M : Type*} [AddCommGroup M] [Module V M]
    (hM : IsFPTorsion V M) : D.vlen hM = 0 ↔ Subsingleton M := by
  obtain ⟨n, d, hdne, ⟨e⟩, hvlen⟩ := D.cyclic_decomp hM
  rw [hvlen, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => D.val_nonneg (d i))]
  constructor
  · intro h0
    have hu : ∀ i, IsUnit (d i) := fun i => (D.isUnit_iff (hdne i)).mpr (h0 i (Finset.mem_univ i))
    have hsub : Subsingleton ((i : Fin n) → (V ⧸ Ideal.span {d i})) := by
      refine ⟨fun x y => funext fun i => ?_⟩
      have htop : Ideal.span {d i} = ⊤ := Ideal.span_singleton_eq_top.mpr (hu i)
      obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (x i)
      obtain ⟨b, hb⟩ := Submodule.mkQ_surjective _ (y i)
      rw [← ha, ← hb]
      exact (Submodule.Quotient.eq _).mpr (htop ▸ trivial)
    exact e.symm.toEquiv.subsingleton
  · intro hsub i _
    have h0 : (Submodule.Quotient.mk (1 : V) : V ⧸ Ideal.span {d i}) = 0 := by
      have h := congrFun (e.injective (@Subsingleton.elim M hsub (e (Pi.single i (Submodule.Quotient.mk 1))) (e 0))) i
      simpa using h
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at h0
    exact D.val_zero_of_isUnit (isUnit_of_dvd_one h0)

lemma vlen_pos_of_nontrivial {M : Type*} [AddCommGroup M] [Module V M]
    (hM : IsFPTorsion V M) [Nontrivial M] : 0 < D.vlen hM :=
  (D.vlen_nonneg hM).lt_of_ne' fun h => not_subsingleton M ((D.vlen_eq_zero_iff_subsingleton hM).mp h)

/-- An element `z` with `v z ≥ vlen M` annihilates `M` (existence of a product of cyclic
annihilators whose valuation equals `vlen M`). -/
lemma exists_annihilator_vlen {M : Type*} [AddCommGroup M] [Module V M] (hM : IsFPTorsion V M) :
    ∃ z : V, z ≠ 0 ∧ D.val z = D.vlen hM ∧ ∀ x : M, z • x = 0 := by
  obtain ⟨n, d, hdne, ⟨e⟩, hvlen⟩ := D.cyclic_decomp hM
  refine ⟨∏ i : Fin n, d i, Finset.prod_ne_zero_iff.mpr fun i _ => hdne i, ?_, ?_⟩
  · rw [hvlen, D.val_prod Finset.univ d (fun i _ => hdne i)]
  · intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [← map_smul]
    convert map_zero e
    ext i
    rw [Pi.smul_apply, Pi.zero_apply]
    obtain ⟨a, ha⟩ := Submodule.mkQ_surjective (Ideal.span {d i}) (y i)
    change (∏ j : Fin n, d j) • y i = 0
    rw [← ha]
    change Submodule.Quotient.mk ((∏ j : Fin n, d j) * a) = (0 : V ⧸ Ideal.span {d i})
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) a

end ValDomain

/-! ## Concrete instances: `OC p` and `V0 p = PreTilt (OC p) p` -/

section Instances

open scoped OAI.NumberTheory.Beal.Jets

variable (p : Nat.Primes)

local instance : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun hu => (Local.norm_p_lt_one p.val ℂ_[p]).ne (Local.isUnit_iff_norm.mp hu)⟩

/-- The tilt valuation ring `V_0 = 𝒪_{ℂ_p}^♭`. -/
abbrev V0 := PreTilt (OC p) p

instance : IsDomain (V0 p) :=
  PreTilt.isDomain _ _ _ Local.valuation_integers _

/-- Valuation domain instance on `OC p = 𝒪_{ℂ_p}`. -/
def valDomainOC : ValDomain (OC p) where
  val x := if x = 0 then 0 else -Real.log ‖(x : ℂ_[p])‖
  val_nonneg x := by
    split_ifs with h
    · exact le_rfl
    · exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) x.property)
  val_one := by simp
  val_mul {x y} hx hy := by
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    simp only [hxy, hx, hy, ↓reduceIte]
    have hcoe : ((x * y : OC p) : ℂ_[p]) = (x : ℂ_[p]) * (y : ℂ_[p]) := rfl
    rw [hcoe, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (by exact_mod_cast hx))
      (norm_ne_zero_iff.mpr (by exact_mod_cast hy))]
    ring
  dvd_of_val_le {x y} hx h := by
    rcases h with rfl | hle
    · exact dvd_zero x
    · by_cases hy : y = 0
      · exact hy ▸ dvd_zero x
      · simp only [hx, hy, ↓reduceIte] at hle
        rw [Local.dvd_iff_norm_le]
        have hxpos : 0 < ‖(x : ℂ_[p])‖ := norm_pos_iff.mpr (by exact_mod_cast hx)
        have hypos : 0 < ‖(y : ℂ_[p])‖ := norm_pos_iff.mpr (by exact_mod_cast hy)
        exact (Real.log_le_log_iff hypos hxpos).mp (by linarith)
  val_le_of_dvd {x y} hy hdvd := by
    have hx : x ≠ 0 := by rintro rfl; exact hy (zero_dvd_iff.mp hdvd)
    simp only [hx, hy, ↓reduceIte]
    have hnorm := Local.dvd_iff_norm_le.mp hdvd
    have hypos : 0 < ‖(y : ℂ_[p])‖ := norm_pos_iff.mpr (by exact_mod_cast hy)
    exact neg_le_neg (Real.log_le_log hypos hnorm)
  isUnit_of_val_eq_zero {x} hx h0 := by
    simp only [hx, ↓reduceIte] at h0
    rw [Local.isUnit_iff_norm]
    have hxpos : 0 < ‖(x : ℂ_[p])‖ := norm_pos_iff.mpr (by exact_mod_cast hx)
    have hlog : Real.log ‖(x : ℂ_[p])‖ = 0 := by linarith
    rcases (Real.log_eq_zero.mp hlog) with h | h | h
    · linarith
    · exact h
    · linarith

private def v0Seq : V0 p ≃* Perfection (OC p) p :=
  (Perfection.quotientMulEquiv p (Ideal.span {(p.val : OC p)})).symm

private lemma v0Seq_zero (x : V0 p) :
    Perfection.coeffMonoidHom (OC p) p 0 (v0Seq p x) = x.untilt :=
  Perfection.coeff_zero_symm_quotientMulEquiv _

lemma v0_dvd_of_untilt {x y : V0 p} (h : ‖(y.untilt : ℂ_[p])‖ ≤ ‖(x.untilt : ℂ_[p])‖) : x ∣ y := by
  have hseq : v0Seq p x ∣ v0Seq p y := by
    let a i : ℂ_[p] := Perfection.coeffMonoidHom (OC p) p i (v0Seq p x)
    let b i : ℂ_[p] := Perfection.coeffMonoidHom (OC p) p i (v0Seq p y)
    have hi i : ‖b i‖ ≤ ‖a i‖ := by
      apply le_of_pow_le_pow_left₀ (pow_ne_zero i p.prop.ne_zero) (norm_nonneg _)
      change ‖(Perfection.coeffMonoidHom (OC p) p i (v0Seq p y) : ℂ_[p])‖ ^ p.val ^ i ≤
        ‖(Perfection.coeffMonoidHom (OC p) p i (v0Seq p x) : ℂ_[p])‖ ^ p.val ^ i
      rw [← norm_pow, ← norm_pow]
      have hy : (Perfection.coeffMonoidHom (OC p) p i (v0Seq p y) : ℂ_[p]) ^ p.val ^ i =
          (y.untilt : ℂ_[p]) := by
        exact_mod_cast (Perfection.coeffMonoidHom_pow_p_pow_self (v0Seq p y) i).trans (v0Seq_zero p y)
      have hx : (Perfection.coeffMonoidHom (OC p) p i (v0Seq p x) : ℂ_[p]) ^ p.val ^ i =
          (x.untilt : ℂ_[p]) := by
        exact_mod_cast (Perfection.coeffMonoidHom_pow_p_pow_self (v0Seq p x) i).trans (v0Seq_zero p x)
      rwa [hy, hx]
    let z i : OC p := ⟨b i / a i, by
      change ‖_‖ ≤ 1
      rw [norm_div]
      exact div_le_one_of_le₀ (hi i) (norm_nonneg _)⟩
    have hz i : z (i + 1) ^ p.val = z i := by
      apply Subtype.ext
      change (b (i + 1) / a (i + 1)) ^ p.val = b i / a i
      rw [div_pow]
      exact congrArg₂ (· / ·)
        (congrArg Subtype.val (Perfection.coeffMonoidHom_pow_p' (v0Seq p y) i))
        (congrArg Subtype.val (Perfection.coeffMonoidHom_pow_p' (v0Seq p x) i))
    refine ⟨⟨z, hz⟩, Perfection.extMonoid fun i => Subtype.ext ?_⟩
    change b i = a i * (b i / a i)
    by_cases ha : a i = 0
    · have : b i = 0 := by simpa [ha] using hi i
      rw [this, ha, zero_mul]
    · rw [mul_div_cancel₀ _ ha]
  simpa using map_dvd (v0Seq p).symm hseq

private lemma v0_untilt_zero : (0 : V0 p).untilt = 0 := by
  rw [← WittVector.fontaineTheta_teichmuller, WittVector.teichmuller_zero, map_zero]

private lemma v0_untilt_eq_zero_iff {x : V0 p} : (x.untilt : ℂ_[p]) = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact zero_dvd_iff.mp (v0_dvd_of_untilt p (by simp [h, v0_untilt_zero p]))
  · rintro rfl; simp [v0_untilt_zero p]

/-- Valuation domain instance on `V0 p = PreTilt (OC p) p`. -/
def valDomainV0 : ValDomain (V0 p) where
  val x := if x = 0 then 0 else -Real.log ‖(x.untilt : ℂ_[p])‖
  val_nonneg x := by
    split_ifs with h
    · exact le_rfl
    · exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) x.untilt.property)
  val_one := by simp
  val_mul {x y} hx hy := by
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    have hxu : (x.untilt : ℂ_[p]) ≠ 0 := mt (v0_untilt_eq_zero_iff p).mp hx
    have hyu : (y.untilt : ℂ_[p]) ≠ 0 := mt (v0_untilt_eq_zero_iff p).mp hy
    simp only [hxy, hx, hy, ↓reduceIte, map_mul]
    have hcoe : ((x.untilt * y.untilt : OC p) : ℂ_[p]) = (x.untilt : ℂ_[p]) * (y.untilt : ℂ_[p]) := rfl
    rw [hcoe, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hxu) (norm_ne_zero_iff.mpr hyu)]
    ring
  dvd_of_val_le {x y} hx h := by
    rcases h with rfl | hle
    · exact dvd_zero x
    · by_cases hy : y = 0
      · exact hy ▸ dvd_zero x
      · simp only [hx, hy, ↓reduceIte] at hle
        apply v0_dvd_of_untilt p
        have hxpos : 0 < ‖(x.untilt : ℂ_[p])‖ :=
          norm_pos_iff.mpr (mt (v0_untilt_eq_zero_iff p).mp hx)
        have hypos : 0 < ‖(y.untilt : ℂ_[p])‖ :=
          norm_pos_iff.mpr (mt (v0_untilt_eq_zero_iff p).mp hy)
        exact (Real.log_le_log_iff hypos hxpos).mp (by linarith)
  val_le_of_dvd {x y} hy hdvd := by
    have hx : x ≠ 0 := by rintro rfl; exact hy (zero_dvd_iff.mp hdvd)
    simp only [hx, hy, ↓reduceIte]
    obtain ⟨c, rfl⟩ := hdvd
    have hnorm : ‖((x * c).untilt : ℂ_[p])‖ ≤ ‖(x.untilt : ℂ_[p])‖ := by
      have hcoe : (((x * c).untilt : OC p) : ℂ_[p]) = (x.untilt : ℂ_[p]) * (c.untilt : ℂ_[p]) := by
        rw [map_mul]; rfl
      rw [hcoe, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) c.untilt.property
    have hypos : 0 < ‖((x * c).untilt : ℂ_[p])‖ :=
      norm_pos_iff.mpr (mt (v0_untilt_eq_zero_iff p).mp hy)
    exact neg_le_neg (Real.log_le_log hypos hnorm)
  isUnit_of_val_eq_zero {x} hx h0 := by
    simp only [hx, ↓reduceIte] at h0
    have hxpos : 0 < ‖(x.untilt : ℂ_[p])‖ :=
      norm_pos_iff.mpr (mt (v0_untilt_eq_zero_iff p).mp hx)
    have hnorm1 : ‖(x.untilt : ℂ_[p])‖ = 1 := by
      have hlog : Real.log ‖(x.untilt : ℂ_[p])‖ = 0 := by linarith
      rcases Real.log_eq_zero.mp hlog with h | h | h <;> linarith
    exact isUnit_iff_dvd_one.mpr (v0_dvd_of_untilt p (by simp [hnorm1]))

end Instances

end TwoBand.Jets
