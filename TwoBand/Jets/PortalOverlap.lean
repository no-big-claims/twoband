import TwoBand.Jets.FontainePrism
import TwoBand.Jets.LocalVolumeProps
import TwoBand.Jets.ArbitraryOrder
import OAI.NumberTheory.Beal.JetBounds.Lowering
import OAI.NumberTheory.Beal.JetBounds.Extraction

/-!
# M1.4c · Conditional Cost, Self-Overlap, and Portal Overlap (`spectral-main.tex` §6.7–6.8)

Establishes the complete local overlap calculus for arbitrary-order multi-slot jets:
1. `SColumnFrame` bridge (`KS`): lifts `ColumnCapacity.ColumnFrame` from `TruncWitt p b.n z`
   on `Build.T Z b.n` to `TruncS p K b.n z = SCoef p K ⧸ (p^{b.n}, [z])` on `Build.X Z b`
   via `Over.basis K`, giving `cap_KS`, `KS_sup`, `KS_inf`, `KS_pull_matrix`, `KS_diag_teich`,
   `KS_jet`, and `piece_condCost_frame`.
2. **Lemma `lem:B6cost`**: exact finite-depth conditional cost `eq:B6cost` and uniform
   stabilization `eq:B6stable`.
3. **Proposition `prop:B2`**: prefix removal, modulus extension, exact self-overlap capacity
   with prefix, and `P^* J(q, a + H) ≥ J(q, a + U)`.
4. **Theorem `thm:B4`** & **Remark `rem:B6truncated`**: fixed-digit containment `Q = Q_2`
   (`eq:B6digits`), arbitrary-depth overlap (`rem:B6truncated`), stabilized portal capacity
   (`eq:B6portal`), and triangularized leading-restriction capacity (`eq:B6triportal`).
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

local instance {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (I : Ideal (SCoef p K)) :
    AddCommGroup (SCoef p K ⧸ I) :=
  Submodule.Quotient.addCommGroup I

local instance {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (I : Ideal (SCoef p K)) :
    Module (SCoef p K) (SCoef p K ⧸ I) :=
  Submodule.Quotient.module I

local instance {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {α : Type*} {r : ℕ} (req : LocalReq p K α r) :
    AddCommGroup (LocalTarget (p := p) (K := K) req) :=
  Pi.addCommGroup

local instance {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {α : Type*} {r : ℕ} (req : LocalReq p K α r) :
    Module (SCoef p K) (LocalTarget (p := p) (K := K) req) :=
  Pi.module _ _ _

/-! ## Section 1 · `SColumnFrame` Bridge on `Fin r → Build.X Z b` -/

section TruncSBridge

variable (p : Nat.Primes) (K : Type) [Field K] [NumberField K]

/-- Truncated Fontaine ideal `(p^L, [z])` in `SCoef p K`. -/
def truncSIdeal (L : ℕ) (z : V0 p) : Ideal (SCoef p K) :=
  Ideal.span {(p.val : SCoef p K) ^ L, (fontaineModel p).incl K (WittVector.teichmuller p z)}

/-- Truncated coefficient ring `D_S = SCoef p K ⧸ (p^L, [z])`. -/
abbrev TruncS (L : ℕ) (z : V0 p) := SCoef p K ⧸ truncSIdeal p K L z

variable {p K}

/-- Coordinate projection `SCoef p K →+ Ainf p` in the integral basis `Over.basis K`. -/
def scoefProj (k : Over.Ix K) : SCoef p K →+ Ainf p :=
  Over.proj (K := K) (A := Ainf p) k

private lemma scoefProj_incl_mul (k : Over.Ix K) (a : Ainf p) (s : SCoef p K) :
    scoefProj (p := p) (K := K) k ((fontaineModel p).incl K a * s) =
      a * scoefProj (p := p) (K := K) k s :=
  Over.proj_l_mul (K := K) (A := Ainf p) k a s

private lemma scoef_sum (s : SCoef p K) :
    ∑ j : Over.Ix K,
      (fontaineModel p).incl K (scoefProj (p := p) (K := K) j s) *
        (fontaineModel p).const K (Over.basis K j) = s :=
  Over.sum (K := K) (A := Ainf p) s

private lemma scoefProj_mul_left (k : Over.Ix K) (x y : SCoef p K) :
    scoefProj (p := p) (K := K) k (x * y) =
      ∑ j : Over.Ix K,
        scoefProj (p := p) (K := K) j y *
          scoefProj (p := p) (K := K) k (x * (fontaineModel p).const K (Over.basis K j)) :=
  Over.proj_mul_left (K := K) (A := Ainf p) k x y

private lemma over_proj_sum_basis {A : Type} [CommRing A] (f : Over.Ix K → A) (k : Over.Ix K) :
    Over.proj k (∑ j : Over.Ix K, Over.l (f j) * Over.r (Over.basis K j)) = f k := by
  rw [map_sum, Finset.sum_eq_single k]
  · rw [Over.proj_l_mul]
    have h1 : Over.proj k (Over.r (Over.basis K k) : Over K A) = 1 := by
      rw [Over.proj_r]
      change (((Over.basis K).repr (Over.basis K k) k : ℤ) : A) = 1
      rw [Module.Basis.repr_self, Finsupp.single_eq_same, Int.cast_one]
    rw [h1, mul_one]
  · intro j _ hjk
    rw [Over.proj_l_mul]
    have h0 : Over.proj k (Over.r (Over.basis K j) : Over K A) = 0 := by
      rw [Over.proj_r]
      change (((Over.basis K).repr (Over.basis K j) k : ℤ) : A) = 0
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hjk), Int.cast_zero]
    rw [h0, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma scoefProj_sum_basis (f : Over.Ix K → Ainf p) (k : Over.Ix K) :
    scoefProj (p := p) (K := K) k
      (∑ j : Over.Ix K, (fontaineModel p).incl K (f j) * (fontaineModel p).const K (Over.basis K j)) =
      f k :=
  over_proj_sum_basis (A := Ainf p) f k

omit [NumberField K] in
private lemma incl_add (a b : Ainf p) :
    (fontaineModel p).incl K (a + b) = (fontaineModel p).incl K a + (fontaineModel p).incl K b :=
  ((fontaineModel p).incl K).map_add a b

omit [NumberField K] in
private lemma incl_mul (a b : Ainf p) :
    (fontaineModel p).incl K (a * b) = (fontaineModel p).incl K a * (fontaineModel p).incl K b :=
  ((fontaineModel p).incl K).map_mul a b

private lemma mk_mul_eq_smul (I : Ideal (SCoef p K)) (s a : SCoef p K) :
    Ideal.Quotient.mk I (s * a) = s • Ideal.Quotient.mk I a :=
  (Submodule.Quotient.mk_smul (S := SCoef p K) I s a).symm

private lemma incl_pow_nat (n m : ℕ) :
    (fontaineModel p).incl K ((n : Ainf p) ^ m) = (n : SCoef p K) ^ m := by
  have h1 : (fontaineModel p).incl K ((n : (fontaineModel p).A) ^ m) =
      ((fontaineModel p).incl K (n : (fontaineModel p).A)) ^ m :=
    ((fontaineModel p).incl K).map_pow (n : (fontaineModel p).A) m
  have h2 : (fontaineModel p).incl K (n : (fontaineModel p).A) = (n : SCoef p K) :=
    map_natCast ((fontaineModel p).incl K) n
  exact h1.trans (by rw [h2])

private lemma mem_truncSIdeal_iff {L : ℕ} {z : V0 p} (s : SCoef p K) :
    s ∈ truncSIdeal p K L z ↔ ∀ k : Over.Ix K, scoefProj (p := p) (K := K) k s ∈ truncIdeal p L z := by
  constructor
  · intro hs k
    rw [truncSIdeal, Ideal.mem_span_pair] at hs
    obtain ⟨a, b, hab⟩ := hs
    rw [← hab]
    have h1 : a * (p.val : SCoef p K) ^ L = (fontaineModel p).incl K ((p.val : Ainf p) ^ L) * a := by
      rw [incl_pow_nat, mul_comm]
    have h2 : b * (fontaineModel p).incl K (WittVector.teichmuller p z) =
        (fontaineModel p).incl K (WittVector.teichmuller p z) * b := mul_comm _ _
    rw [h1, h2, map_add, scoefProj_incl_mul, scoefProj_incl_mul, truncIdeal, Ideal.mem_span_pair]
    exact ⟨scoefProj (p := p) (K := K) k a, scoefProj (p := p) (K := K) k b, by ring⟩
  · intro h
    have hmem : ∀ k : Over.Ix K, ∃ a b : Ainf p,
        a * (p.val : Ainf p) ^ L + b * WittVector.teichmuller p z = scoefProj (p := p) (K := K) k s :=
      fun k => Ideal.mem_span_pair.mp (h k)
    choose a b hab using hmem
    rw [← scoef_sum (p := p) (K := K) s, truncSIdeal, Ideal.mem_span_pair]
    refine ⟨∑ k : Over.Ix K, (fontaineModel p).incl K (a k) * (fontaineModel p).const K (Over.basis K k),
            ∑ k : Over.Ix K, (fontaineModel p).incl K (b k) * (fontaineModel p).const K (Over.basis K k), ?_⟩
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hab k, incl_add, incl_mul, incl_mul, incl_pow_nat]
    ring

lemma truncS_kill_p {L : ℕ} {z : V0 p} (x : TruncS p K L z) :
    ((p.val : SCoef p K) ^ L) • x = 0 := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (truncSIdeal p K L z) ((p.val : SCoef p K) ^ L * s) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right s _ (Ideal.subset_span (Set.mem_insert _ _))

lemma truncS_kill_teich {L : ℕ} {z : V0 p} (x : TruncS p K L z) :
    (fontaineModel p).incl K (WittVector.teichmuller p z) • x = 0 := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (truncSIdeal p K L z)
    ((fontaineModel p).incl K (WittVector.teichmuller p z) * s) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right s _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

lemma prodTruncS_kill_p {r L : ℕ} {z : V0 p} (x : Fin r → TruncS p K L z) :
    ((p.val : SCoef p K) ^ L) • x = 0 :=
  funext fun j => truncS_kill_p (x j)

lemma prodTruncS_kill_teich {r L : ℕ} {z : V0 p} (x : Fin r → TruncS p K L z) :
    (fontaineModel p).incl K (WittVector.teichmuller p z) • x = 0 :=
  funext fun j => truncS_kill_teich (x j)

/-- `TruncWitt p L z`-linear isomorphism `TruncS p K L z ≃ₗ[TruncWitt p L z] (Over.Ix K → TruncWitt p L z)`. -/
def truncSEquiv (L : ℕ) (z : V0 p) :
    letI := truncWittModuleOfSMod (p := p) (K := K) (M := TruncS p K L z) truncS_kill_p truncS_kill_teich
    TruncS p K L z ≃ₗ[TruncWitt p L z] (Over.Ix K → TruncWitt p L z) := by
  letI := truncWittModuleOfSMod (p := p) (K := K) (M := TruncS p K L z) truncS_kill_p truncS_kill_teich
  let fAdd : SCoef p K →+ (Over.Ix K → TruncWitt p L z) :=
    { toFun := fun s k => Ideal.Quotient.mk (truncIdeal p L z) (scoefProj (p := p) (K := K) k s)
      map_zero' := funext fun k => by rw [map_zero, map_zero]; rfl
      map_add' := fun s₁ s₂ => funext fun k => by
        change Ideal.Quotient.mk (truncIdeal p L z) (scoefProj (p := p) (K := K) k (s₁ + s₂)) =
          Ideal.Quotient.mk (truncIdeal p L z) (scoefProj (p := p) (K := K) k s₁) +
          Ideal.Quotient.mk (truncIdeal p L z) (scoefProj (p := p) (K := K) k s₂)
        rw [map_add, map_add] }
  let gAdd : TruncS p K L z →+ (Over.Ix K → TruncWitt p L z) :=
    QuotientAddGroup.lift (truncSIdeal p K L z).toAddSubgroup fAdd (fun s hs => funext fun k =>
      Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_truncSIdeal_iff s).mp hs k))
  let gLin : TruncS p K L z →ₗ[TruncWitt p L z] (Over.Ix K → TruncWitt p L z) :=
    { toFun := gAdd
      map_add' := gAdd.map_add
      map_smul' := fun c x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
        ext k
        change Ideal.Quotient.mk (truncIdeal p L z)
            (scoefProj (p := p) (K := K) k ((fontaineModel p).incl K a * s)) =
          Ideal.Quotient.mk (truncIdeal p L z) a *
            Ideal.Quotient.mk (truncIdeal p L z) (scoefProj (p := p) (K := K) k s)
        rw [scoefProj_incl_mul, map_mul] }
  refine LinearEquiv.ofBijective gLin ⟨fun x₁ x₂ hx => ?_, fun y => ?_⟩
  · obtain ⟨s₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
    obtain ⟨s₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
    rw [Ideal.Quotient.eq, mem_truncSIdeal_iff]
    intro k
    have hk := congrFun hx k
    change Ideal.Quotient.mk (truncIdeal p L z) (scoefProj (p := p) (K := K) k s₁) =
      Ideal.Quotient.mk (truncIdeal p L z) (scoefProj (p := p) (K := K) k s₂) at hk
    rw [map_sub]
    exact Ideal.Quotient.eq.mp hk
  · choose a ha using fun k : Over.Ix K => Ideal.Quotient.mk_surjective (y k)
    refine ⟨Ideal.Quotient.mk (truncSIdeal p K L z)
      (∑ k : Over.Ix K, (fontaineModel p).incl K (a k) * (fontaineModel p).const K (Over.basis K k)), ?_⟩
    ext k
    change Ideal.Quotient.mk (truncIdeal p L z) (scoefProj (p := p) (K := K) k _) = y k
    rw [scoefProj_sum_basis, ha k]

lemma truncSEquiv_mk {L : ℕ} {z : V0 p} (s : SCoef p K) (k : Over.Ix K) :
    truncSEquiv (p := p) (K := K) L z (Ideal.Quotient.mk (truncSIdeal p K L z) s) k =
      Ideal.Quotient.mk (truncIdeal p L z) (scoefProj (p := p) (K := K) k s) := rfl

/-- `TruncWitt p L z`-linear isomorphism `(Fin r → TruncS p K L z) ≃ₗ[TruncWitt p L z] (Fin (r * finrank ℚ K) → TruncWitt p L z)`. -/
def prodSEquiv (r L : ℕ) (z : V0 p) :
    letI := truncWittModuleOfSMod (p := p) (K := K) (M := Fin r → TruncS p K L z)
      prodTruncS_kill_p prodTruncS_kill_teich
    (Fin r → TruncS p K L z) ≃ₗ[TruncWitt p L z] (Fin (r * Module.finrank ℚ K) → TruncWitt p L z) := by
  letI := truncWittModuleOfSMod (p := p) (K := K) (M := Fin r → TruncS p K L z)
    prodTruncS_kill_p prodTruncS_kill_teich
  letI := truncWittModuleOfSMod (p := p) (K := K) (M := TruncS p K L z)
    truncS_kill_p truncS_kill_teich
  let e1 := truncSEquiv (p := p) (K := K) L z
  let eIdx : Fin r × Over.Ix K ≃ Fin (r * Module.finrank ℚ K) := finProdFinEquiv
  exact
    { toFun := fun w idx => e1 (w (eIdx.symm idx).1) (eIdx.symm idx).2
      invFun := fun v a => e1.symm fun k => v (eIdx (a, k))
      left_inv := fun w => funext fun a => by
        have h : (fun k : Over.Ix K => e1 (w (eIdx.symm (eIdx (a, k))).1) (eIdx.symm (eIdx (a, k))).2) =
            e1 (w a) := by
          ext k; simp [eIdx.symm_apply_apply]
        change e1.symm _ = w a
        rw [h, e1.symm_apply_apply]
      right_inv := fun v => funext fun idx => by
        have h1 : eIdx ((eIdx.symm idx).1, (eIdx.symm idx).2) = idx := eIdx.apply_symm_apply idx
        have h2 : e1 (e1.symm fun k' => v (eIdx ((eIdx.symm idx).1, k'))) (eIdx.symm idx).2 =
            v (eIdx ((eIdx.symm idx).1, (eIdx.symm idx).2)) := by
          rw [e1.apply_symm_apply]
        exact h2.trans (congrArg v h1)
      map_add' := fun w₁ w₂ => funext fun idx => by
        change e1 (w₁ _ + w₂ _) _ = e1 (w₁ _) _ + e1 (w₂ _) _
        rw [e1.map_add]; rfl
      map_smul' := fun c w => funext fun idx => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        change e1 (Ideal.Quotient.mk (truncIdeal p L z) a • w _) _ =
          Ideal.Quotient.mk (truncIdeal p L z) a • e1 (w _) _
        rw [e1.map_smul]; rfl }

lemma prodSEquiv_apply {r L : ℕ} {z : V0 p} (w : Fin r → TruncS p K L z) (idx : Fin (r * Module.finrank ℚ K)) :
    prodSEquiv (p := p) (K := K) r L z w idx =
      truncSEquiv (p := p) (K := K) L z (w (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 := rfl

lemma prodSEquiv_apply_mk {r L : ℕ} {z : V0 p} (v : Fin r → SCoef p K) (a : Fin r) (k : Over.Ix K) :
    prodSEquiv (p := p) (K := K) r L z (fun j => Ideal.Quotient.mk (truncSIdeal p K L z) (v j))
        (finProdFinEquiv (a, k)) =
      Ideal.Quotient.mk (truncIdeal p L z) (scoefProj (p := p) (K := K) k (v a)) := by
  rw [prodSEquiv_apply, finProdFinEquiv.symm_apply_apply, truncSEquiv_mk]

/-- Map an `S`-submodule `U ≤ (Fin r → TruncS p K L z)` into `Fin (r * finrank ℚ K) → TruncWitt p L z`. -/
def toTruncWittSub {r L : ℕ} {z : V0 p} (U : Submodule (SCoef p K) (Fin r → TruncS p K L z)) :
    Submodule (TruncWitt p L z) (Fin (r * Module.finrank ℚ K) → TruncWitt p L z) :=
  letI := truncWittModuleOfSMod (p := p) (K := K) (M := Fin r → TruncS p K L z)
    prodTruncS_kill_p prodTruncS_kill_teich
  let UT : Submodule (TruncWitt p L z) (Fin r → TruncS p K L z) :=
    { carrier := U
      add_mem' := U.add_mem
      zero_mem' := U.zero_mem
      smul_mem' := fun c x hx => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact U.smul_mem ((fontaineModel p).incl K a) hx }
  UT.map (prodSEquiv (p := p) (K := K) r L z).toLinearMap

lemma mem_toTruncWittSub {r L : ℕ} {z : V0 p} (U : Submodule (SCoef p K) (Fin r → TruncS p K L z))
    (y : Fin (r * Module.finrank ℚ K) → TruncWitt p L z) :
    y ∈ toTruncWittSub U ↔ (prodSEquiv (p := p) (K := K) r L z).symm y ∈ U := by
  let _ := truncWittModuleOfSMod (p := p) (K := K) (M := Fin r → TruncS p K L z)
    prodTruncS_kill_p prodTruncS_kill_teich
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (prodSEquiv (p := p) (K := K) r L z).symm (prodSEquiv (p := p) (K := K) r L z x) ∈ U
    rw [(prodSEquiv (p := p) (K := K) r L z).symm_apply_apply]
    exact hx
  · intro hy
    exact ⟨(prodSEquiv (p := p) (K := K) r L z).symm y, hy,
      (prodSEquiv (p := p) (K := K) r L z).apply_symm_apply y⟩

lemma toTruncWittSub_fg {r L : ℕ} {z : V0 p}
    {U : Submodule (SCoef p K) (Fin r → TruncS p K L z)} (hU : U.FG) :
    (toTruncWittSub U).FG := by
  let _ := truncWittModuleOfSMod (p := p) (K := K) (M := Fin r → TruncS p K L z)
    prodTruncS_kill_p prodTruncS_kill_teich
  obtain ⟨UT, hUT_eq, hUT_fg⟩ :=
    fg_over_truncWitt_of_fg_S (p := p) (K := K) prodTruncS_kill_p prodTruncS_kill_teich U hU
  have heq : toTruncWittSub U = UT.map (prodSEquiv (p := p) (K := K) r L z).toLinearMap := by
    ext y
    simp only [toTruncWittSub, Submodule.mem_map, Submodule.mem_mk]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (Set.ext_iff.mp hUT_eq x).mpr hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (Set.ext_iff.mp hUT_eq x).mp hx, rfl⟩
  rw [heq]
  exact hUT_fg.map _

lemma toTruncWittSub_sup {r L : ℕ} {z : V0 p}
    (U V : Submodule (SCoef p K) (Fin r → TruncS p K L z)) :
    toTruncWittSub (U ⊔ V) = toTruncWittSub U ⊔ toTruncWittSub V := by
  ext y
  rw [mem_toTruncWittSub, Submodule.mem_sup, Submodule.mem_sup]
  let e := prodSEquiv (p := p) (K := K) r L z
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    refine ⟨e u, (mem_toTruncWittSub U _).mpr (by rwa [e.symm_apply_apply]),
            e v, (mem_toTruncWittSub V _).mpr (by rwa [e.symm_apply_apply]), ?_⟩
    rw [← e.map_add, h, e.apply_symm_apply]
  · rintro ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    refine ⟨e.symm y₁, (mem_toTruncWittSub U _).mp hy₁, e.symm y₂, (mem_toTruncWittSub V _).mp hy₂,
      (e.symm.map_add y₁ y₂).symm⟩

lemma toTruncWittSub_inf {r L : ℕ} {z : V0 p}
    (U V : Submodule (SCoef p K) (Fin r → TruncS p K L z)) :
    toTruncWittSub (U ⊓ V) = toTruncWittSub U ⊓ toTruncWittSub V := by
  ext y
  simp only [Submodule.mem_inf, mem_toTruncWittSub]

lemma fg_of_toTruncWittSub_fg {r L : ℕ} {z : V0 p}
    {U : Submodule (SCoef p K) (Fin r → TruncS p K L z)} (hA : (toTruncWittSub U).FG) :
    U.FG := by
  let _ := truncWittModuleOfSMod (p := p) (K := K) (M := Fin r → TruncS p K L z)
    prodTruncS_kill_p prodTruncS_kill_teich
  obtain ⟨S, hS⟩ := hA
  let e := prodSEquiv (p := p) (K := K) r L z
  refine ⟨S.image e.symm, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (mem_toTruncWittSub U y).mp (hS ▸ Submodule.subset_span hy)
  · intro x hx
    have hex : e x ∈ Submodule.span (TruncWitt p L z) (S : Set _) := by
      rw [hS, mem_toTruncWittSub, e.symm_apply_apply]; exact hx
    rw [Finsupp.mem_span_iff_linearCombination] at hex
    obtain ⟨l, hl⟩ := hex
    rw [Finsupp.linearCombination_apply] at hl
    have hxeq : x = ∑ y ∈ l.support,
        (fontaineModel p).incl K (Ideal.Quotient.mk_surjective (l y)).choose • e.symm y := by
      apply e.injective
      rw [← hl, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      let a := (Ideal.Quotient.mk_surjective (l y)).choose
      have hmk : Ideal.Quotient.mk (truncIdeal p L z) a = l y :=
        (Ideal.Quotient.mk_surjective (l y)).choose_spec
      have hsm : e ((fontaineModel p).incl K a • e.symm y) = l y • e (e.symm y) := by
        rw [← hmk]
        exact e.map_smul (Ideal.Quotient.mk (truncIdeal p L z) a) (e.symm y)
      rw [hsm, e.apply_symm_apply]
    rw [hxeq]
    exact Submodule.sum_mem _ fun y _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨y, y.2, rfl⟩))

lemma fg_inf_truncS {r L : ℕ} {z : V0 p} (hz : z ≠ 0)
    {U V : Submodule (SCoef p K) (Fin r → TruncS p K L z)} (hU : U.FG) (hV : V.FG) :
    (U ⊓ V).FG :=
  fg_of_toTruncWittSub_fg (by
    rw [toTruncWittSub_inf]
    exact fg_inf_of_coherent (isCoherent_truncWitt p hz L)
      (isFP_free (TruncWitt p L z) (r * Module.finrank ℚ K)) (toTruncWittSub_fg hU) (toTruncWittSub_fg hV))

/-- `TruncWitt p L z`-linear isomorphism `((Fin r → TruncS p K L z) ⧸ U) ≃ₗ[TruncWitt p L z] ((Fin (r * d) → TruncWitt p L z) ⧸ toTruncWittSub U)`. -/
def prodSQuotEquiv {r L : ℕ} {z : V0 p} (U : Submodule (SCoef p K) (Fin r → TruncS p K L z)) :
    letI := truncWittModuleOfSMod (p := p) (K := K) (M := (Fin r → TruncS p K L z) ⧸ U)
      (fun q => by obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q; rw [← map_smul, prodTruncS_kill_p, map_zero])
      (fun q => by obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q; rw [← map_smul, prodTruncS_kill_teich, map_zero])
    ((Fin r → TruncS p K L z) ⧸ U) ≃ₗ[TruncWitt p L z]
      ((Fin (r * Module.finrank ℚ K) → TruncWitt p L z) ⧸ toTruncWittSub U) := by
  let hpQ : ∀ q : (Fin r → TruncS p K L z) ⧸ U, ((p.val : SCoef p K) ^ L) • q = 0 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q; rw [← map_smul, prodTruncS_kill_p, map_zero]
  let hzQ : ∀ q : (Fin r → TruncS p K L z) ⧸ U,
      (fontaineModel p).incl K (WittVector.teichmuller p z) • q = 0 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q; rw [← map_smul, prodTruncS_kill_teich, map_zero]
  letI := truncWittModuleOfSMod (p := p) (K := K) (M := (Fin r → TruncS p K L z) ⧸ U) hpQ hzQ
  letI := truncWittModuleOfSMod (p := p) (K := K) (M := Fin r → TruncS p K L z)
    prodTruncS_kill_p prodTruncS_kill_teich
  let e := prodSEquiv (p := p) (K := K) r L z
  let fAdd : ((Fin r → TruncS p K L z) ⧸ U) →+
      ((Fin (r * Module.finrank ℚ K) → TruncWitt p L z) ⧸ toTruncWittSub U) :=
    QuotientAddGroup.lift U.toAddSubgroup
      ((Submodule.mkQ (toTruncWittSub U)).toAddMonoidHom.comp e.toAddMonoidHom)
      (fun x hx => by
        change Submodule.Quotient.mk (e x) = 0
        rw [Submodule.Quotient.mk_eq_zero, mem_toTruncWittSub, e.symm_apply_apply]
        exact hx)
  let fLin : ((Fin r → TruncS p K L z) ⧸ U) →ₗ[TruncWitt p L z]
      ((Fin (r * Module.finrank ℚ K) → TruncWitt p L z) ⧸ toTruncWittSub U) :=
    { toFun := fAdd
      map_add' := fAdd.map_add
      map_smul' := fun c q => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q
        have h1 : e ((fontaineModel p).incl K a • x) =
            (Ideal.Quotient.mk (truncIdeal p L z) a : TruncWitt p L z) • e x :=
          e.map_smul (Ideal.Quotient.mk (truncIdeal p L z) a : TruncWitt p L z) x
        change Submodule.Quotient.mk (e ((fontaineModel p).incl K a • x)) =
          (Ideal.Quotient.mk (truncIdeal p L z) a : TruncWitt p L z) • Submodule.Quotient.mk (e x)
        rw [h1]; rfl }
  refine LinearEquiv.ofBijective fLin ⟨fun q₁ q₂ hq => ?_, fun q => ?_⟩
  · obtain ⟨x₁, rfl⟩ := Submodule.mkQ_surjective U q₁
    obtain ⟨x₂, rfl⟩ := Submodule.mkQ_surjective U q₂
    have hdiff : e x₁ - e x₂ ∈ toTruncWittSub U := (Submodule.Quotient.eq _).mp hq
    have hsub : e (x₁ - x₂) = e x₁ - e x₂ := e.map_sub x₁ x₂
    rw [← hsub, mem_toTruncWittSub, e.symm_apply_apply] at hdiff
    exact (Submodule.Quotient.eq U).mpr hdiff
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (toTruncWittSub U) q
    exact ⟨Submodule.Quotient.mk (e.symm y), congrArg Submodule.Quotient.mk (e.apply_symm_apply y)⟩

end TruncSBridge

section SColumnFrame

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)

/-- Coordinate flattening `(Fin r → Build.X Z b j) ≃+ (Fin (r * finrank ℚ K) → Build.T Z b.n j)`. -/
def prodXEquiv (r : ℕ) (j : Z.ι) :
    (Fin r → Build.X Z b j) ≃+ (Fin (r * Module.finrank ℚ K) → Build.T Z b.n j) :=
  let eIdx : Fin r × Over.Ix K ≃ Fin (r * Module.finrank ℚ K) := finProdFinEquiv
  { toFun := fun x idx => Over.proj (eIdx.symm idx).2 (x (eIdx.symm idx).1)
    invFun := fun y a => Over.equiv.symm fun k => y (eIdx (a, k))
    left_inv := fun x => funext fun a => by
      have h : (fun k : Over.Ix K => Over.proj (eIdx.symm (eIdx (a, k))).2 (x (eIdx.symm (eIdx (a, k))).1)) =
          Over.equiv (x a) := by
        ext k; simp [eIdx.symm_apply_apply, Over.proj]
      change Over.equiv.symm _ = x a
      rw [h, Over.equiv.symm_apply_apply]
    right_inv := fun y => funext fun idx => by
      have h1 : eIdx ((eIdx.symm idx).1, (eIdx.symm idx).2) = idx := eIdx.apply_symm_apply idx
      have h2 : Over.proj (eIdx.symm idx).2 (Over.equiv.symm fun k' => y (eIdx ((eIdx.symm idx).1, k'))) =
          y (eIdx ((eIdx.symm idx).1, (eIdx.symm idx).2)) := by
        change (Over.equiv (Over.equiv.symm fun k' => y (eIdx ((eIdx.symm idx).1, k')))) (eIdx.symm idx).2 = _
        rw [Over.equiv.apply_symm_apply]
      exact h2.trans (congrArg y h1)
    map_add' := fun x₁ x₂ => funext fun idx => by
      change Over.proj _ (x₁ _ + x₂ _) = Over.proj _ (x₁ _) + Over.proj _ (x₂ _)
      rw [map_add] }

/-! ### Explicit-type wrappers around `baseColumnFrame` (keeping `Build.T Z b.n` and `TruncWitt v.resPrime b.n z` concrete) -/

private def baseK (I : Sector) (D : Band) (z : V0 v.resPrime) (hz : z ≠ 0)
    (hle : (valDomainV0 v.resPrime).val z ≤ b.energy) {m : ℕ}
    (U : Submodule (TruncWitt v.resPrime b.n z) (Fin m → TruncWitt v.resPrime b.n z)) (hU : U.FG) :
    BProbe Z.series I (fun j => Fin m → Build.T Z b.n j) :=
  (baseColumnFrame Z hκ b I D z hz hle).K_submod U hU

private def baseProdMaster (I : Sector) (D : Band) (z : V0 v.resPrime) (hz : z ≠ 0)
    (hle : (valDomainV0 v.resPrime).val z ≤ b.energy) (m : ℕ) :
    BProbe Z.series I (fun j => Fin m → Build.T Z b.n j) :=
  (baseColumnFrame Z hκ b I D z hz hle).prodMaster m

private def baseColAct {m : ℕ} (v_col : Fin m → Ainf v.resPrime) (j : Z.ι) :
    Build.T Z b.n j →+ (Fin m → Build.T Z b.n j) :=
  AddMonoidHom.pi fun idx => (coeffA Z b).act (v_col idx) j

private def baseMatAct {r m : ℕ} (M : Fin r → Fin m → Ainf v.resPrime) (j : Z.ι) :
    (Fin m → Build.T Z b.n j) →+ (Fin r → Build.T Z b.n j) :=
  AddMonoidHom.pi fun idx => ∑ idx' : Fin m, ((coeffA Z b).act (M idx idx') j).comp (Pi.evalAddMonoidHom _ idx')

omit [IsGalois ℚ K] in
private def baseMatBar {r m : ℕ} {z : V0 v.resPrime} (M : Fin r → Fin m → Ainf v.resPrime) :
    (Fin m → TruncWitt v.resPrime b.n z) →ₗ[TruncWitt v.resPrime b.n z] (Fin r → TruncWitt v.resPrime b.n z) where
  toFun y idx := ∑ idx' : Fin m, Ideal.Quotient.mk (truncIdeal v.resPrime b.n z) (M idx idx') * y idx'
  map_add' y₁ y₂ := funext fun idx => by
    change ∑ idx', _ * (y₁ idx' + y₂ idx') = (∑ idx', _) + (∑ idx', _)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
  map_smul' c y := funext fun idx => by
    change ∑ idx', _ * (c * y idx') = c * ∑ idx', _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private lemma le_baseK (I : Sector) (D : Band) (z : V0 v.resPrime) (hz : z ≠ 0)
    (hle : (valDomainV0 v.resPrime).val z ≤ b.energy) {m : ℕ}
    {U : Submodule (TruncWitt v.resPrime b.n z) (Fin m → TruncWitt v.resPrime b.n z)} (hU : U.FG)
    {A : BProbe Z.series I (fun j => Fin m → Build.T Z b.n j)} :
    A ≤ baseK Z hκ b I D z hz hle U hU ↔
      A ≤ baseProdMaster Z hκ b I D z hz hle m ∧
      ∀ w ∈ U, ∀ v_col : Fin m → Ainf v.resPrime,
        (∀ idx, Ideal.Quotient.mk (truncIdeal v.resPrime b.n z) (v_col idx) = w idx) →
        A.pull (baseColAct Z b v_col) = ⊥ :=
  (baseColumnFrame Z hκ b I D z hz hle).le_K_submod hU

private lemma baseK_pull_colAct_congr (I : Sector) (D : Band) (z : V0 v.resPrime) (hz : z ≠ 0)
    (hle : (valDomainV0 v.resPrime).val z ≤ b.energy) {m : ℕ}
    {A : BProbe Z.series I (fun j => Fin m → Build.T Z b.n j)}
    (hA : A ≤ baseProdMaster Z hκ b I D z hz hle m)
    {v₁ v₂ : Fin m → Ainf v.resPrime}
    (h : ∀ idx, Ideal.Quotient.mk (truncIdeal v.resPrime b.n z) (v₁ idx) =
      Ideal.Quotient.mk (truncIdeal v.resPrime b.n z) (v₂ idx)) :
    A.pull (baseColAct Z b v₁) = A.pull (baseColAct Z b v₂) :=
  (baseColumnFrame Z hκ b I D z hz hle).pull_colAct_congr hA h

private lemma cap_baseK (I : Sector) (D : Band) (z : V0 v.resPrime) (hz : z ≠ 0)
    (hle : (valDomainV0 v.resPrime).val z ≤ b.energy) {m : ℕ}
    (U : Submodule (TruncWitt v.resPrime b.n z) (Fin m → TruncWitt v.resPrime b.n z)) (hU : U.FG) :
    (baseK Z hκ b I D z hz hle U hU).cap =
      D.width * wlen hz (le_trans (by decide) b.big)
        (isFP_quot_of_fg (isFP_free (TruncWitt v.resPrime b.n z) m) hU) :=
  (baseColumnFrame Z hκ b I D z hz hle).cap_K_submod U hU

private lemma baseK_pull_mat (I : Sector) (D : Band) (z : V0 v.resPrime) (hz : z ≠ 0)
    (hle : (valDomainV0 v.resPrime).val z ≤ b.energy) {r m : ℕ}
    (U : Submodule (TruncWitt v.resPrime b.n z) (Fin r → TruncWitt v.resPrime b.n z)) (hU : U.FG)
    (M : Fin r → Fin m → Ainf v.resPrime)
    (hpre : (U.comap (baseMatBar b M)).FG) :
    (baseK Z hκ b I D z hz hle U hU).pull (baseMatAct Z b M) =
      baseK Z hκ b I D z hz hle (U.comap (baseMatBar b M)) hpre := by
  have h1 := (baseColumnFrame Z hκ b I D z hz hle).K_submod_pull U hU M
  exact h1.trans (le_antisymm
    ((baseColumnFrame Z hκ b I D z hz hle).K_submod_antitone _ _ le_rfl)
    ((baseColumnFrame Z hκ b I D z hz hle).K_submod_antitone _ _ le_rfl))

/-- Product master probe on `Fin r → Build.X Z b` for strip `g`. -/
def prodMasterS (I : Sector) (g : Strip b) (r : ℕ) :
    BProbe Z.series I (fun j => Fin r → Build.X Z b j) :=
  Finset.univ.sup fun a : Fin r =>
    (Build.mainProbe Z hκ b I g).pull (fun _ => Pi.evalAddMonoidHom _ a)

lemma prodMasterS_eq_pull_baseProdMaster (I : Sector) (D : Band) (z : V0 v.resPrime)
    (hz : z ≠ 0) (hle : (valDomainV0 v.resPrime).val z ≤ b.energy) (r : ℕ) :
    prodMasterS Z hκ b I (pieceStrip b D z) r =
      (baseProdMaster Z hκ b I D z hz hle (r * Module.finrank ℚ K)).pull
        (fun j => (prodXEquiv Z b r j).toAddMonoidHom) := by
  refine eq_semantic fun W x hx => ?_
  rw [prodMasterS, has_finset_sup_pull, has_pull, and_iff_right hx, and_iff_right hx]
  have hbp : W.Has (baseProdMaster Z hκ b I D z hz hle (r * Module.finrank ℚ K)).raw
      (fun j ω => (prodXEquiv Z b r j).toAddMonoidHom (x j ω)) ↔
      W.Has (Probe.tap 0 : Probe Z.series I (fun j => Fin (r * Module.finrank ℚ K) → Build.T Z b.n j))
        (fun j ω => (prodXEquiv Z b r j).toAddMonoidHom (x j ω)) ∧
      ∀ idx : Fin (r * Module.finrank ℚ K),
        W.Has (Build.base Z hκ b I (pieceStrip b D z)).raw
          (fun j ω => (prodXEquiv Z b r j).toAddMonoidHom (x j ω) idx) :=
    (baseColumnFrame Z hκ b I D z hz hle).has_prodMaster
  rw [hbp, and_iff_right (tap_map hx (fun j => (prodXEquiv Z b r j).toAddMonoidHom))]
  constructor
  · intro hall idx
    have ha := (Build.has_main.mp (hall (finProdFinEquiv.symm idx).1 (Finset.mem_univ _))).2
      (finProdFinEquiv.symm idx).2
    exact ha
  · intro hall a _
    refine Build.has_main.mpr ⟨tap_map hx (fun _ y => y a), fun k => ?_⟩
    have hidx := hall (finProdFinEquiv (a, k))
    refine hidx.congr (Eventually.of_forall fun j => funext fun ω => ?_)
    change Over.proj (finProdFinEquiv.symm (finProdFinEquiv (a, k))).2
        (x j ω (finProdFinEquiv.symm (finProdFinEquiv (a, k))).1) = Over.proj k (x j ω a)
    simp [finProdFinEquiv.symm_apply_apply]

omit [IsGalois ℚ K] in
lemma cap_prodMasterS (I : Sector) (g : Strip b) (r : ℕ) :
    (prodMasterS Z hκ b I g r).cap =
      (r : ℝ) * (b.n : ℝ) * (Module.finrank ℚ K : ℝ) * g.area := by
  let P : Probe Z.series I (fun j => Fin r → Build.X Z b j) :=
    Probe.pi (fun _ : Fin r => (Build.mainProbe Z hκ b I g).raw)
  have hraw : (prodMasterS Z hκ b I g r).raw = P := by
    apply le_antisymm <;> refine Probe.le_iff.mpr fun W x hx => ?_
    · rw [prodMasterS, has_finset_sup_pull]
      have hpi := World.has_pi.mp hx
      refine ⟨World.has_tap.mpr ⟨hx.typed, World.at_pi.mpr fun j =>
        (World.has_tap.mp ((hpi j).mono (Build.mainProbe Z hκ b I g).floor)).2⟩,
        fun j _ => hpi j⟩
    · rw [World.has_pi]
      intro j
      exact ((has_finset_sup_pull _ _ _).mp hx).2 j (Finset.mem_univ j)
  have hcap : (prodMasterS Z hκ b I g r).cap = ∑ _a : Fin r, (Build.mainProbe Z hκ b I g).cap := by
    apply scale_inj Z.U I
    rw [scale_cap, hraw, Probe.len_pi, map_sum]
    simp only [scale_cap]
  rw [hcap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Build.cap_main]
  ring

omit [IsGalois ℚ K] in
lemma prodMasterS_sup (I : Sector) (f g : Strip b) (r : ℕ) :
    prodMasterS Z hκ b I (f ⊔ g) r = prodMasterS Z hκ b I f r ⊔ prodMasterS Z hκ b I g r := by
  have hfg : Build.mainProbe Z hκ b I (f ⊔ g) =
      Build.mainProbe Z hκ b I f ⊔ Build.mainProbe Z hκ b I g :=
    Build.tracks_main.sup (fun _ _ => rfl)
  unfold prodMasterS
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · refine Finset.sup_le fun a _ => ?_
    rw [hfg, pull_sup]
    exact sup_le_sup
      (Finset.le_sup (f := fun a' : Fin r => (Build.mainProbe Z hκ b I f).pull (fun _ => Pi.evalAddMonoidHom _ a')) (Finset.mem_univ a))
      (Finset.le_sup (f := fun a' : Fin r => (Build.mainProbe Z hκ b I g).pull (fun _ => Pi.evalAddMonoidHom _ a')) (Finset.mem_univ a))
  · refine Finset.sup_le fun a _ => le_trans ?_ (Finset.le_sup (f := fun a' : Fin r =>
        (Build.mainProbe Z hκ b I (f ⊔ g)).pull (fun _ => Pi.evalAddMonoidHom _ a')) (Finset.mem_univ a))
    rw [hfg, pull_sup]; exact le_sup_left
  · refine Finset.sup_le fun a _ => le_trans ?_ (Finset.le_sup (f := fun a' : Fin r =>
        (Build.mainProbe Z hκ b I (f ⊔ g)).pull (fun _ => Pi.evalAddMonoidHom _ a')) (Finset.mem_univ a))
    rw [hfg, pull_sup]; exact le_sup_right

omit [IsGalois ℚ K] in
lemma prodMasterS_cap_split (I : Sector) {f g : Strip b} (hd : Disjoint f g)
    {r : ℕ} {A B : BProbe Z.series I (fun j => Fin r → Build.X Z b j)}
    (ha : A ≤ prodMasterS Z hκ b I f r) (hb : B ≤ prodMasterS Z hκ b I g r) :
    (A ⊔ B).cap = A.cap + B.cap := by
  have hf := cap_modular (prodMasterS Z hκ b I f r) (prodMasterS Z hκ b I g r)
  rw [← prodMasterS_sup, cap_prodMasterS, cap_prodMasterS, cap_prodMasterS,
    Strip.area_sup hd, mul_add, add_eq_left] at hf
  have hinf := (cap_mono (inf_le_inf ha hb)).trans_eq hf
  rw [← cap_modular, hinf.antisymm (cap_nonneg _), add_zero]

/-- Correction probe `KS U` on `Fin r → Build.X Z b` associated to a finitely generated
`S`-submodule `U ≤ (Fin r → TruncS p K b.n z)`. -/
def KS (I : Sector) (D : Band) (z : V0 v.resPrime) (hz : z ≠ 0)
    (hle : (valDomainV0 v.resPrime).val z ≤ b.energy)
    {r : ℕ} (U : Submodule (SCoef v.resPrime K) (Fin r → TruncS v.resPrime K b.n z))
    (hU : U.FG) : BProbe Z.series I (fun j => Fin r → Build.X Z b j) :=
  (baseK Z hκ b I D z hz hle (toTruncWittSub U) (toTruncWittSub_fg hU)).pull
    (fun j => (prodXEquiv Z b r j).toAddMonoidHom)

lemma KS_le (I : Sector) (D : Band) (z : V0 v.resPrime) (hz : z ≠ 0)
    (hle : (valDomainV0 v.resPrime).val z ≤ b.energy)
    {r : ℕ} (U : Submodule (SCoef v.resPrime K) (Fin r → TruncS v.resPrime K b.n z)) (hU : U.FG) :
    KS Z hκ b I D z hz hle U hU ≤ prodMasterS Z hκ b I (pieceStrip b D z) r := by
  rw [KS, prodMasterS_eq_pull_baseProdMaster Z hκ b I D z hz hle r]
  exact pull_mono _ ((baseColumnFrame Z hκ b I D z hz hle).K_submod_le _ _)

lemma KS_antitone (I : Sector) (D : Band) (z : V0 v.resPrime) (hz : z ≠ 0)
    (hle : (valDomainV0 v.resPrime).val z ≤ b.energy)
    {r : ℕ} {U V : Submodule (SCoef v.resPrime K) (Fin r → TruncS v.resPrime K b.n z)}
    (hU : U.FG) (hV : V.FG) (hUV : U ≤ V) :
    KS Z hκ b I D z hz hle V hV ≤ KS Z hκ b I D z hz hle U hU := by
  refine pull_mono _ ((baseColumnFrame Z hκ b I D z hz hle).K_submod_antitone
    (toTruncWittSub_fg hU) (toTruncWittSub_fg hV) fun y hy => ?_)
  exact (mem_toTruncWittSub V y).mpr (hUV ((mem_toTruncWittSub U y).mp hy))

lemma KS_congr (I : Sector) (D : Band) (z : V0 v.resPrime) (hz : z ≠ 0)
    (hle : (valDomainV0 v.resPrime).val z ≤ b.energy)
    {r : ℕ} {U V : Submodule (SCoef v.resPrime K) (Fin r → TruncS v.resPrime K b.n z)}
    (hU : U.FG) (hV : V.FG) (hUV : U = V) :
    KS Z hκ b I D z hz hle U hU = KS Z hκ b I D z hz hle V hV :=
  le_antisymm (KS_antitone Z hκ b I D z hz hle hV hU hUV.ge)
    (KS_antitone Z hκ b I D z hz hle hU hV hUV.le)

lemma KS_bot (I : Sector) (D : Band) (z : V0 v.resPrime) (hz : z ≠ 0)
    (hle : (valDomainV0 v.resPrime).val z ≤ b.energy) (r : ℕ) :
    KS Z hκ b I D z hz hle (⊥ : Submodule (SCoef v.resPrime K) (Fin r → TruncS v.resPrime K b.n z))
      Submodule.fg_bot = prodMasterS Z hκ b I (pieceStrip b D z) r := by
  rw [KS, prodMasterS_eq_pull_baseProdMaster Z hκ b I D z hz hle r]
  congr 1
  have hbot : toTruncWittSub (⊥ : Submodule (SCoef v.resPrime K) (Fin r → TruncS v.resPrime K b.n z)) = ⊥ := by
    ext y; simp [mem_toTruncWittSub]
  have heq : baseK Z hκ b I D z hz hle
      (toTruncWittSub (⊥ : Submodule (SCoef v.resPrime K) (Fin r → TruncS v.resPrime K b.n z)))
      (toTruncWittSub_fg Submodule.fg_bot) =
      baseK Z hκ b I D z hz hle ⊥ Submodule.fg_bot :=
    le_antisymm ((baseColumnFrame Z hκ b I D z hz hle).K_submod_antitone _ _ hbot.ge)
      ((baseColumnFrame Z hκ b I D z hz hle).K_submod_antitone _ _ hbot.le)
  exact heq.trans (baseColumnFrame Z hκ b I D z hz hle).K_submod_bot

lemma KS_sup (I : Sector) (D : Band) (z : V0 v.resPrime) (hz : z ≠ 0)
    (hle : (valDomainV0 v.resPrime).val z ≤ b.energy)
    {r : ℕ} {U V : Submodule (SCoef v.resPrime K) (Fin r → TruncS v.resPrime K b.n z)}
    (hU : U.FG) (hV : V.FG) :
    KS Z hκ b I D z hz hle (U ⊔ V) (hU.sup hV) =
      KS Z hκ b I D z hz hle U hU ⊓ KS Z hκ b I D z hz hle V hV := by
  have hle' : KS Z hκ b I D z hz hle (U ⊔ V) (hU.sup hV) ≤
      KS Z hκ b I D z hz hle U hU ⊓ KS Z hκ b I D z hz hle V hV :=
    le_inf (KS_antitone Z hκ b I D z hz hle hU (hU.sup hV) le_sup_left)
      (KS_antitone Z hκ b I D z hz hle hV (hU.sup hV) le_sup_right)
  refine eq_of_cap_le hle' ?_
  have hsurj : ∀ᶠ j in Z.U, Function.Surjective (prodXEquiv Z b r j).toAddMonoidHom :=
    Eventually.of_forall fun j => (prodXEquiv Z b r j).surjective
  have hU_cap : (KS Z hκ b I D z hz hle U hU).cap =
      (baseK Z hκ b I D z hz hle (toTruncWittSub U) (toTruncWittSub_fg hU)).cap :=
    cap_pull _ _ hsurj
  have hV_cap : (KS Z hκ b I D z hz hle V hV).cap =
      (baseK Z hκ b I D z hz hle (toTruncWittSub V) (toTruncWittSub_fg hV)).cap :=
    cap_pull _ _ hsurj
  have hUV_sup_eq : baseK Z hκ b I D z hz hle
      (toTruncWittSub (U ⊔ V)) (toTruncWittSub_fg (hU.sup hV)) =
      baseK Z hκ b I D z hz hle (toTruncWittSub U) (toTruncWittSub_fg hU) ⊓
      baseK Z hκ b I D z hz hle (toTruncWittSub V) (toTruncWittSub_fg hV) := by
    have h1 := (baseColumnFrame Z hκ b I D z hz hle).K_submod_sup (toTruncWittSub_fg hU) (toTruncWittSub_fg hV)
    exact (le_antisymm
      ((baseColumnFrame Z hκ b I D z hz hle).K_submod_antitone _ _ (toTruncWittSub_sup U V).ge)
      ((baseColumnFrame Z hκ b I D z hz hle).K_submod_antitone _ _ (toTruncWittSub_sup U V).le)).trans h1
  have hUV_cap : (KS Z hκ b I D z hz hle (U ⊔ V) (hU.sup hV)).cap =
      (baseK Z hκ b I D z hz hle (toTruncWittSub U) (toTruncWittSub_fg hU) ⊓
       baseK Z hκ b I D z hz hle (toTruncWittSub V) (toTruncWittSub_fg hV)).cap := by
    rw [KS, cap_pull _ _ hsurj, hUV_sup_eq]
  have hmod1 := cap_modular (KS Z hκ b I D z hz hle U hU) (KS Z hκ b I D z hz hle V hV)
  have hmod2 := cap_modular
    (baseK Z hκ b I D z hz hle (toTruncWittSub U) (toTruncWittSub_fg hU))
    (baseK Z hκ b I D z hz hle (toTruncWittSub V) (toTruncWittSub_fg hV))
  have hjoin_cap : (KS Z hκ b I D z hz hle U hU ⊔ KS Z hκ b I D z hz hle V hV).cap =
      (baseK Z hκ b I D z hz hle (toTruncWittSub U) (toTruncWittSub_fg hU) ⊔
       baseK Z hκ b I D z hz hle (toTruncWittSub V) (toTruncWittSub_fg hV)).cap := by
    rw [KS, KS, ← pull_sup, cap_pull _ _ hsurj]
  linarith

lemma KS_inf (I : Sector) (D : Band) (z : V0 v.resPrime) (hz : z ≠ 0)
    (hle : (valDomainV0 v.resPrime).val z ≤ b.energy)
    {r : ℕ} {U V : Submodule (SCoef v.resPrime K) (Fin r → TruncS v.resPrime K b.n z)}
    (hU : U.FG) (hV : V.FG) :
    KS Z hκ b I D z hz hle (U ⊓ V) (fg_inf_truncS hz hU hV) =
      KS Z hκ b I D z hz hle U hU ⊔ KS Z hκ b I D z hz hle V hV := by
  rw [KS, KS, KS, ← pull_sup]
  congr 1
  have h1 := (baseColumnFrame Z hκ b I D z hz hle).K_submod_inf (toTruncWittSub_fg hU) (toTruncWittSub_fg hV)
  exact (le_antisymm
    ((baseColumnFrame Z hκ b I D z hz hle).K_submod_antitone _ _ (toTruncWittSub_inf U V).ge)
    ((baseColumnFrame Z hκ b I D z hz hle).K_submod_antitone _ _ (toTruncWittSub_inf U V).le)).trans h1

/-- Capacity formula for `KS U`: equals `D.width * W` whenever `(Fin r → TruncS) ⧸ U` has `HasWittLen W`. -/
theorem cap_KS (I : Sector) (D : Band) (z : V0 v.resPrime) (hz : z ≠ 0)
    (hle : (valDomainV0 v.resPrime).val z ≤ b.energy)
    {r : ℕ} (U : Submodule (SCoef v.resPrime K) (Fin r → TruncS v.resPrime K b.n z)) (hU : U.FG)
    {W : ℝ} (hW : HasWittLen (p := v.resPrime) (K := K)
      (M := (Fin r → TruncS v.resPrime K b.n z) ⧸ U) W) :
    (KS Z hκ b I D z hz hle U hU).cap = D.width * W := by
  have hsurj : ∀ᶠ j in Z.U, Function.Surjective (prodXEquiv Z b r j).toAddMonoidHom :=
    Eventually.of_forall fun j => (prodXEquiv Z b r j).surjective
  rw [KS, cap_pull _ _ hsurj, cap_baseK Z hκ b I D z hz hle (toTruncWittSub U) (toTruncWittSub_fg hU)]
  congr 1
  have hpQ : ∀ q : (Fin r → TruncS v.resPrime K b.n z) ⧸ U,
      ((v.resPrime.val : SCoef v.resPrime K) ^ b.n) • q = 0 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q; rw [← map_smul, prodTruncS_kill_p, map_zero]
  have hzQ : ∀ q : (Fin r → TruncS v.resPrime K b.n z) ⧸ U,
      (fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime z) • q = 0 := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q; rw [← map_smul, prodTruncS_kill_teich, map_zero]
  let _ := truncWittModuleOfSMod (p := v.resPrime) (K := K) (M := (Fin r → TruncS v.resPrime K b.n z) ⧸ U) hpQ hzQ
  obtain ⟨hFP, hlen⟩ := hW.2 hz (le_trans (by decide) b.big) hpQ hzQ
  have he := wlen_congr hz (le_trans (by decide) b.big) hFP
    (isFP_quot_of_fg (isFP_free (TruncWitt v.resPrime b.n z) (r * Module.finrank ℚ K))
      (toTruncWittSub_fg hU))
    (prodSQuotEquiv U)
  exact he.symm.trans hlen

/-- Action of an `r × m` matrix `M` over `SCoef v.resPrime K` on `Build.X Z b`. -/
def matActS {r m : ℕ} (M : Fin r → Fin m → SCoef v.resPrime K) (j : Z.ι) :
    (Fin m → Build.X Z b j) →+ (Fin r → Build.X Z b j) :=
  AddMonoidHom.pi fun a => ∑ c : Fin m, ((coeffS Z b).act (M a c) j).comp (Pi.evalAddMonoidHom _ c)

/-- Reduction of an `r × m` matrix `M` over `SCoef v.resPrime K` to a linear map on `TruncS`. -/
def matBarS {r m L : ℕ} {z : V0 v.resPrime} (M : Fin r → Fin m → SCoef v.resPrime K) :
    (Fin m → TruncS v.resPrime K L z) →ₗ[SCoef v.resPrime K] (Fin r → TruncS v.resPrime K L z) where
  toFun w a := ∑ c : Fin m, M a c • w c
  map_add' w₁ w₂ := funext fun a => by
    change ∑ c, M a c • (w₁ c + w₂ c) = (∑ c, M a c • w₁ c) + (∑ c, M a c • w₂ c)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => smul_add _ _ _
  map_smul' s w := funext fun a => by
    change ∑ c, M a c • (s • w c) = s • ∑ c, M a c • w c
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => smul_comm _ _ _

/-- `Ainf`-matrix flattening an `r × m` `SCoef`-matrix `M` in the basis `Over.basis K`. -/
private def matFlatA {r m : ℕ} (M : Fin r → Fin m → SCoef v.resPrime K) :
    Fin (r * Module.finrank ℚ K) → Fin (m * Module.finrank ℚ K) → Ainf v.resPrime :=
  fun i j =>
    let ak := finProdFinEquiv.symm i
    let cn := finProdFinEquiv.symm j
    scoefProj (p := v.resPrime) (K := K) ak.2
      (M ak.1 cn.1 * (fontaineModel v.resPrime).const K (Over.basis K cn.2))

omit [IsGalois ℚ K] [Z.WindowLaws] in
private lemma coeffS_rep_sum {α : Type*} (s : Finset α) (f : α → SCoef v.resPrime K) :
    ∀ᶠ j in Z.U, (coeffS Z b).rep (∑ a ∈ s, f a) j = ∑ a ∈ s, (coeffS Z b).rep (f a) j := by
  induction s using Finset.induction_on with
  | empty => simpa using (coeffS Z b).zero
  | @insert a s ha ih =>
    filter_upwards [(coeffS Z b).add (f a) (∑ c ∈ s, f c), ih] with j h1 h2
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h1, h2]

omit [IsGalois ℚ K] [Z.WindowLaws] in
private lemma proj_coeffS_mul_over_r (s : SCoef v.resPrime K) (n k : Over.Ix K) :
    ∀ᶠ j in Z.U,
      Over.proj k ((coeffS Z b).rep s j * Over.r (Over.basis K n)) =
        (coeffA Z b).rep (scoefProj (p := v.resPrime) (K := K) k (s * (fontaineModel v.resPrime).const K (Over.basis K n))) j := by
  let t : SCoef v.resPrime K := s * (fontaineModel v.resPrime).const K (Over.basis K n)
  let term (l : Over.Ix K) : SCoef v.resPrime K :=
    (fontaineModel v.resPrime).incl K (scoefProj (p := v.resPrime) (K := K) l t) *
      (fontaineModel v.resPrime).const K (Over.basis K l)
  have ht_sum : t = ∑ l : Over.Ix K, term l := (scoef_sum t).symm
  have hterms : ∀ l : Over.Ix K, ∀ᶠ j in Z.U,
      (coeffS Z b).rep (term l) j =
        Over.l ((coeffA Z b).rep (scoefProj (p := v.resPrime) (K := K) l t) j) * Over.r (Over.basis K l) := fun l => by
    filter_upwards [(coeffS Z b).mul _ _, coeffS_incl Z b _, coeffS_const Z b _] with j h1 h2 h3
    rw [h1, h2, h3]
  filter_upwards [(coeffS Z b).mul s ((fontaineModel v.resPrime).const K (Over.basis K n)),
    coeffS_const Z b (Over.basis K n),
    coeffS_rep_sum Z b Finset.univ term,
    Filter.eventually_all.mpr hterms] with j hm hc hsum hterm
  have h1 : (coeffS Z b).rep s j * Over.r (Over.basis K n) =
      ∑ l : Over.Ix K, Over.l ((coeffA Z b).rep (scoefProj (p := v.resPrime) (K := K) l t) j) * Over.r (Over.basis K l) := by
    rw [← hc, ← hm]
    change (coeffS Z b).rep t j = _
    conv_lhs => rw [ht_sum, hsum]
    exact Finset.sum_congr rfl fun l _ => hterm l
  rw [h1, over_proj_sum_basis]

omit [IsGalois ℚ K] [Z.WindowLaws] in
private lemma prodXEquiv_matActS {r m : ℕ} (M : Fin r → Fin m → SCoef v.resPrime K) :
    ∀ᶠ j in Z.U, ∀ y : Fin m → Build.X Z b j,
      prodXEquiv Z b r j (matActS Z b M j y) =
        baseMatAct Z b (matFlatA (v := v) M) j (prodXEquiv Z b m j y) := by
  have hall : ∀ᶠ j in Z.U, ∀ (a : Fin r) (c : Fin m) (n k : Over.Ix K),
      Over.proj k ((coeffS Z b).rep (M a c) j * Over.r (Over.basis K n)) =
        (coeffA Z b).rep (scoefProj (p := v.resPrime) (K := K) k (M a c * (fontaineModel v.resPrime).const K (Over.basis K n))) j := by
    rw [Filter.eventually_all]; intro a
    rw [Filter.eventually_all]; intro c
    rw [Filter.eventually_all]; intro n
    rw [Filter.eventually_all]; intro k
    exact proj_coeffS_mul_over_r Z b (M a c) n k
  filter_upwards [hall] with j hj y
  funext idx
  let a := (finProdFinEquiv.symm idx).1
  let k := (finProdFinEquiv.symm idx).2
  simp only [prodXEquiv, baseMatAct, matActS, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    AddMonoidHom.pi_apply, AddMonoidHom.coe_finsetSum, Finset.sum_apply, AddMonoidHom.coe_comp,
    Function.comp_apply, Pi.evalAddMonoidHom_apply, Coeff.act_apply]
  rw [map_sum, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Over.proj_mul_left]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hj a c n k]
  have h1 : matFlatA (v := v) M idx (finProdFinEquiv (c, n)) =
      scoefProj (p := v.resPrime) (K := K) k (M a c * (fontaineModel v.resPrime).const K (Over.basis K n)) := by
    simp only [matFlatA, finProdFinEquiv.symm_apply_apply, a, k]
  simp only [finProdFinEquiv.symm_apply_apply]
  rw [h1, mul_comm]

omit [IsGalois ℚ K] in
private lemma prodSEquiv_matBarS_aux {r m : ℕ} (M : Fin r → Fin m → SCoef v.resPrime K)
    {z : V0 v.resPrime} (w : Fin m → TruncS v.resPrime K b.n z) :
    prodSEquiv (p := v.resPrime) (K := K) r b.n z (matBarS M w) =
      baseMatBar b (matFlatA (v := v) M) (prodSEquiv (p := v.resPrime) (K := K) m b.n z w) := by
  choose v_w hv_w using fun c : Fin m => Ideal.Quotient.mk_surjective (w c)
  have hw_eq : w = fun c => Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z) (v_w c) :=
    funext fun c => (hv_w c).symm
  rw [hw_eq]
  funext idx
  rw [prodSEquiv_apply]
  let a := (finProdFinEquiv.symm idx).1
  let k := (finProdFinEquiv.symm idx).2
  have hmat : matBarS M (fun c => Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z) (v_w c)) a =
      Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z) (∑ c : Fin m, M a c * v_w c) := by
    change ∑ c : Fin m, M a c • Ideal.Quotient.mk _ (v_w c) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun c _ => rfl
  change truncSEquiv b.n z (matBarS M _ a) k =
    ∑ idx' : Fin (m * Module.finrank ℚ K),
      Ideal.Quotient.mk (truncIdeal v.resPrime b.n z) (matFlatA (v := v) M idx idx') *
        prodSEquiv m b.n z (fun c => Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z) (v_w c)) idx'
  rw [hmat, truncSEquiv_mk, map_sum, map_sum, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [scoefProj_mul_left, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, prodSEquiv_apply_mk]
  have h1 : matFlatA (v := v) M idx (finProdFinEquiv (c, n)) =
      scoefProj (p := v.resPrime) (K := K) k (M a c * (fontaineModel v.resPrime).const K (Over.basis K n)) := by
    simp only [matFlatA, finProdFinEquiv.symm_apply_apply, a, k]
  rw [h1, mul_comm]

omit [IsGalois ℚ K] in
lemma fg_comap_matBarS {r m : ℕ} {z : V0 v.resPrime} (hz : z ≠ 0)
    (U : Submodule (SCoef v.resPrime K) (Fin r → TruncS v.resPrime K b.n z)) (hU : U.FG)
    (M : Fin r → Fin m → SCoef v.resPrime K) :
    (U.comap (matBarS (z := z) M)).FG := by
  let M_A := baseMatBar b (z := z) (matFlatA (v := v) M)
  have hcoh := isCoherent_truncWitt v.resPrime hz b.n
  have hQ := isFP_quot_of_fg (isFP_free (TruncWitt v.resPrime b.n z) (r * Module.finrank ℚ K))
    (toTruncWittSub_fg hU)
  have hker_eq : (toTruncWittSub U).comap M_A = LinearMap.ker ((toTruncWittSub U).mkQ.comp M_A) := by
    ext y; simp [Submodule.mem_comap, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]
  have him_fg : (LinearMap.range ((toTruncWittSub U).mkQ.comp M_A)).FG := by
    have htop := (isCoherent_of_isFP hcoh (isFP_free (TruncWitt v.resPrime b.n z) (m * Module.finrank ℚ K))).1.fg_top
    rw [← Submodule.map_top]; exact htop.map _
  have him_fp := (isCoherent_of_isFP hcoh hQ).2 _ him_fg
  have hpreA : ((toTruncWittSub U).comap M_A).FG := by
    rw [hker_eq]
    let φ := ((toTruncWittSub U).mkQ.comp M_A).rangeRestrict
    have hk : LinearMap.ker ((toTruncWittSub U).mkQ.comp M_A) = LinearMap.ker φ := by
      ext y; simp [φ, LinearMap.mem_ker]
    rw [hk]
    exact isFP_ker_fg_of_surj him_fp φ fun ⟨_, y, hy⟩ => ⟨y, Subtype.ext hy⟩
  have hsub_eq : toTruncWittSub (U.comap (matBarS (z := z) M)) = (toTruncWittSub U).comap M_A := by
    ext y
    rw [mem_toTruncWittSub, Submodule.mem_comap, Submodule.mem_comap, mem_toTruncWittSub]
    have hc := prodSEquiv_matBarS_aux b M ((prodSEquiv (p := v.resPrime) (K := K) m b.n z).symm y)
    rw [(prodSEquiv (p := v.resPrime) (K := K) m b.n z).apply_symm_apply] at hc
    rw [← hc, (prodSEquiv (p := v.resPrime) (K := K) r b.n z).symm_apply_apply]
  exact fg_of_toTruncWittSub_fg (hsub_eq.symm ▸ hpreA)

/-- Matrix pull formula for `KS`: `(KS U).pull (matActS M) = KS (U.comap (matBarS M))`. -/
theorem KS_pull_matrix (I : Sector) (D : Band) (z : V0 v.resPrime) (hz : z ≠ 0)
    (hle : (valDomainV0 v.resPrime).val z ≤ b.energy)
    {r m : ℕ} (U : Submodule (SCoef v.resPrime K) (Fin r → TruncS v.resPrime K b.n z)) (hU : U.FG)
    (M : Fin r → Fin m → SCoef v.resPrime K) :
    (KS Z hκ b I D z hz hle U hU).pull (matActS Z b M) =
      KS Z hκ b I D z hz hle (U.comap (matBarS (z := z) M)) (fg_comap_matBarS b hz U hU M) := by
  have hsub : (toTruncWittSub U).comap (baseMatBar b (matFlatA (v := v) M)) =
      toTruncWittSub (U.comap (matBarS (z := z) M)) := by
    ext y
    rw [Submodule.mem_comap, mem_toTruncWittSub, mem_toTruncWittSub, Submodule.mem_comap]
    have hc := prodSEquiv_matBarS_aux b M ((prodSEquiv (p := v.resPrime) (K := K) m b.n z).symm y)
    rw [(prodSEquiv (p := v.resPrime) (K := K) m b.n z).apply_symm_apply] at hc
    rw [← hc, (prodSEquiv (p := v.resPrime) (K := K) r b.n z).symm_apply_apply]
  have hpreA : ((toTruncWittSub U).comap (baseMatBar b (matFlatA (v := v) M))).FG :=
    hsub ▸ toTruncWittSub_fg (fg_comap_matBarS b hz U hU M)
  rw [KS, pull_pull]
  have hpull_eq :
      (baseK Z hκ b I D z hz hle (toTruncWittSub U) (toTruncWittSub_fg hU)).pull
          (fun j => (prodXEquiv Z b r j).toAddMonoidHom.comp (matActS Z b M j)) =
      ((baseK Z hκ b I D z hz hle (toTruncWittSub U) (toTruncWittSub_fg hU)).pull
          (baseMatAct Z b (matFlatA (v := v) M))).pull (fun j => (prodXEquiv Z b m j).toAddMonoidHom) := by
    rw [pull_pull]
    exact pull_congr _ (prodXEquiv_matActS Z b M)
  rw [hpull_eq, baseK_pull_mat Z hκ b I D z hz hle (toTruncWittSub U) (toTruncWittSub_fg hU)
    (matFlatA (v := v) M) hpreA, KS]
  congr 1
  exact le_antisymm
    ((baseColumnFrame Z hκ b I D z hz hle).K_submod_antitone _ _ hsub.ge)
    ((baseColumnFrame Z hκ b I D z hz hle).K_submod_antitone _ _ hsub.le)

/-- Diagonal Teichmüller submodule `diag([z_w j]) • D_S^r`. -/
def diagTeichSub {r L : ℕ} {z : V0 v.resPrime} (z_w : Fin r → V0 v.resPrime) :
    Submodule (SCoef v.resPrime K) (Fin r → TruncS v.resPrime K L z) :=
  Submodule.span (SCoef v.resPrime K)
    (Set.range fun j : Fin r =>
      Pi.single j (Ideal.Quotient.mk (truncSIdeal v.resPrime K L z)
        ((fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime (z_w j)))))

omit [IsGalois ℚ K] in
lemma diagTeichSub_fg {r L : ℕ} {z : V0 v.resPrime} (z_w : Fin r → V0 v.resPrime) :
    (diagTeichSub (v := v) (K := K) (L := L) (z := z) z_w).FG :=
  ⟨Finset.univ.image fun j : Fin r =>
    Pi.single j (Ideal.Quotient.mk (truncSIdeal v.resPrime K L z)
      ((fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime (z_w j)))),
    by simp [diagTeichSub]⟩

omit [IsGalois ℚ K] in
lemma mem_diagTeichSub_iff {r L : ℕ} {z : V0 v.resPrime} (z_w : Fin r → V0 v.resPrime)
    (w : Fin r → TruncS v.resPrime K L z) :
    w ∈ diagTeichSub (v := v) (K := K) (L := L) (z := z) z_w ↔
      ∀ j : Fin r, ∃ c : SCoef v.resPrime K,
        w j = Ideal.Quotient.mk (truncSIdeal v.resPrime K L z)
          ((fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime (z_w j)) * c) := by
  rw [diagTeichSub, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩ j
    refine ⟨c j, ?_⟩
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp only [Pi.smul_apply, Pi.single_eq_same]
      change Ideal.Quotient.mk _ (c j * _) = Ideal.Quotient.mk _ (_ * c j)
      rw [mul_comm]
    · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro h
    choose c hc using h
    refine ⟨c, funext fun j => ?_⟩
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp only [Pi.smul_apply, Pi.single_eq_same, hc j]
      change Ideal.Quotient.mk _ (c j * _) = Ideal.Quotient.mk _ (_ * c j)
      rw [mul_comm]
    · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
    · intro hj; exact absurd (Finset.mem_univ j) hj

omit [IsGalois ℚ K] in
lemma hasWittLen_truncS {L : ℕ} (hL : 1 ≤ L) {z : V0 v.resPrime} (hz : z ≠ 0) :
    HasWittLen (p := v.resPrime) (K := K) (M := TruncS v.resPrime K L z)
      ((L : ℝ) * (Module.finrank ℚ K : ℝ) * (valDomainV0 v.resPrime).val z) := by
  let _ := truncWittModuleOfSMod (p := v.resPrime) (K := K) (M := TruncS v.resPrime K L z)
    truncS_kill_p truncS_kill_teich
  have hFP : IsFP (TruncWitt v.resPrime L z) (TruncS v.resPrime K L z) :=
    isFP_of_equiv (isFP_free (TruncWitt v.resPrime L z) (Module.finrank ℚ K))
      (truncSEquiv L z).symm
  have hlen : wlen hz hL hFP = (L : ℝ) * (Module.finrank ℚ K : ℝ) * (valDomainV0 v.resPrime).val z := by
    rw [wlen_congr hz hL hFP (isFP_free (TruncWitt v.resPrime L z) (Module.finrank ℚ K)) (truncSEquiv L z),
      wlen_free_fin hz hL (Module.finrank ℚ K)]
    ring
  rw [← hlen]
  exact HasWittLen.of_some (p := v.resPrime) (K := K) hL hz truncS_kill_p truncS_kill_teich hFP

omit [IsGalois ℚ K] in
lemma hasWittLen_quot_diagTeichSub {r L : ℕ} (hL : 1 ≤ L) {z : V0 v.resPrime}
    (z_w : Fin r → V0 v.resPrime) (hzw : ∀ j, z_w j ≠ 0)
    (hzw_le : ∀ j, (valDomainV0 v.resPrime).val (z_w j) ≤ (valDomainV0 v.resPrime).val z) :
    HasWittLen (p := v.resPrime) (K := K)
      (M := (Fin r → TruncS v.resPrime K L z) ⧸ diagTeichSub (v := v) (K := K) (L := L) (z := z) z_w)
      (∑ j : Fin r, (L : ℝ) * (Module.finrank ℚ K : ℝ) * (valDomainV0 v.resPrime).val (z_w j)) := by
  have hdvd : ∀ j : Fin r, z_w j ∣ z := fun j =>
    (valDomainV0 v.resPrime).dvd_of_val_le (hzw j) (Or.inr (hzw_le j))
  have hle_id : ∀ j : Fin r, truncSIdeal v.resPrime K L z ≤ truncSIdeal v.resPrime K L (z_w j) := fun j => by
    rw [truncSIdeal, Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · obtain ⟨u, hu⟩ := hdvd j
      rw [hu, map_mul (WittVector.teichmuller v.resPrime), incl_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  let Qj (j : Fin r) := TruncS v.resPrime K L (z_w j)
  let fac (j : Fin r) : TruncS v.resPrime K L z →ₗ[SCoef v.resPrime K] Qj j :=
    Submodule.factor (hle_id j)
  let π : (Fin r → TruncS v.resPrime K L z) →ₗ[SCoef v.resPrime K] (∀ j : Fin r, Qj j) :=
    LinearMap.pi fun j => (fac j).comp (LinearMap.proj j)
  have hπ_surj : Function.Surjective π := fun y => by
    choose s hs using fun j : Fin r => Ideal.Quotient.mk_surjective (y j)
    exact ⟨fun j => Ideal.Quotient.mk _ (s j), funext fun j => hs j⟩
  have hπ_ker : LinearMap.ker π = diagTeichSub z_w := by
    ext w
    rw [LinearMap.mem_ker, mem_diagTeichSub_iff]
    constructor
    · intro hw j
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (w j)
      have h0 : fac j (w j) = 0 := congrFun hw j
      rw [← hs] at h0 ⊢
      change Ideal.Quotient.mk (truncSIdeal v.resPrime K L (z_w j)) s = 0 at h0
      rw [Ideal.Quotient.eq_zero_iff_mem, truncSIdeal, Ideal.mem_span_pair] at h0
      obtain ⟨u, c, huc⟩ := h0
      refine ⟨c, ?_⟩
      rw [Ideal.Quotient.eq, ← huc]
      have hdiff : u * (v.resPrime.val : SCoef v.resPrime K) ^ L +
          c * (fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime (z_w j)) -
          (fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime (z_w j)) * c =
          u * (v.resPrime.val : SCoef v.resPrime K) ^ L := by
        rw [mul_comm c, add_sub_cancel_right]
      rw [hdiff]
      exact Ideal.mul_mem_left _ u (Ideal.subset_span (Set.mem_insert _ _))
    · intro hw
      ext j
      obtain ⟨c, hc⟩ := hw j
      change fac j (w j) = 0
      rw [hc]
      change Ideal.Quotient.mk (truncSIdeal v.resPrime K L (z_w j))
        ((fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime (z_w j)) * c) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right c _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  let eQ : ((Fin r → TruncS v.resPrime K L z) ⧸ diagTeichSub z_w) ≃ₗ[SCoef v.resPrime K]
      (∀ j : Fin r, Qj j) :=
    (Submodule.quotEquivOfEq _ _ hπ_ker.symm).trans (LinearMap.quotKerEquivOfSurjective π hπ_surj)
  have hpi := HasWittLen.pi_fintype (p := v.resPrime) (K := K) Qj
    (fun j => (L : ℝ) * (Module.finrank ℚ K : ℝ) * (valDomainV0 v.resPrime).val (z_w j))
    (fun j => hasWittLen_truncS hL (hzw j))
  exact hpi.congr eQ.symm

set_option maxHeartbeats 600000 in
/-- Identification of coordinate-wise `pieceStrip` masters with `KS (diagTeichSub z_w)`. -/
theorem KS_diag_teich (I : Sector) (D : Band) (z : V0 v.resPrime) (hz : z ≠ 0)
    (hle : (valDomainV0 v.resPrime).val z ≤ b.energy)
    {r : ℕ} (z_w : Fin r → V0 v.resPrime) (hzw : ∀ j, z_w j ≠ 0)
    (hzw_le : ∀ j, (valDomainV0 v.resPrime).val (z_w j) ≤ (valDomainV0 v.resPrime).val z) :
    (Finset.univ.sup fun j : Fin r =>
        (Build.mainProbe Z hκ b I (pieceStrip b D (z_w j))).pull (fun _ => Pi.evalAddMonoidHom _ j)) =
      KS Z hκ b I D z hz hle (diagTeichSub (v := v) (K := K) (L := b.n) (z := z) z_w)
        (diagTeichSub_fg z_w) := by
  let G := Finset.univ.sup fun j : Fin r =>
    (Build.mainProbe Z hκ b I (pieceStrip b D (z_w j))).pull (fun _ => Pi.evalAddMonoidHom _ j)
  have hle_master : G ≤ prodMasterS Z hκ b I (pieceStrip b D z) r := by
    refine Finset.sup_le fun j _ => ?_
    refine le_trans (pull_mono _ ((buildFrame Z b hκ).F_mono I ?_))
      (Finset.le_sup (f := fun a : Fin r =>
        (Build.mainProbe Z hκ b I (pieceStrip b D z)).pull (fun _ => Pi.evalAddMonoidHom _ a)) (Finset.mem_univ j))
    refine Strip.le_of_pos fun u hu => ?_
    rw [pieceStrip_apply b ((hzw_le j).trans hle) hu, pieceStrip_apply b hle hu]
    split_ifs
    · exact div_le_div_of_nonneg_right (hzw_le j) hu.le
    · exact le_rfl
  let eX : ∀ j, (Fin r → Build.X Z b j) →+ (Fin (r * Module.finrank ℚ K) → Build.T Z b.n j) :=
    fun j => (prodXEquiv Z b r j).toAddMonoidHom
  let eXInv : ∀ j, (Fin (r * Module.finrank ℚ K) → Build.T Z b.n j) →+ (Fin r → Build.X Z b j) :=
    fun j => (prodXEquiv Z b r j).symm.toAddMonoidHom
  have hG_eq : G = (G.pull eXInv).pull eX := by
    rw [pull_pull]
    exact (pull_id G).symm.trans (pull_congr G (Eventually.of_forall fun j x =>
      ((prodXEquiv Z b r j).symm_apply_apply x).symm))
  have hGT_pm : G.pull eXInv ≤ baseProdMaster Z hκ b I D z hz hle (r * Module.finrank ℚ K) := by
    have h1 := pull_mono eXInv hle_master
    rw [prodMasterS_eq_pull_baseProdMaster Z hκ b I D z hz hle r, pull_pull] at h1
    exact h1.trans ((pull_congr _ (Eventually.of_forall fun j y =>
      (prodXEquiv Z b r j).apply_symm_apply y)).trans (pull_id _)).le
  have hGT_le : G.pull eXInv ≤ baseK Z hκ b I D z hz hle
      (toTruncWittSub (diagTeichSub z_w)) (toTruncWittSub_fg (diagTeichSub_fg z_w)) := by
    rw [le_baseK]
    refine ⟨hGT_pm, fun w hw v_col hv_col => ?_⟩
    have hw_mem := (mem_toTruncWittSub (diagTeichSub z_w) w).mp hw
    rw [mem_diagTeichSub_iff] at hw_mem
    choose c hc using hw_mem
    let v' : Fin (r * Module.finrank ℚ K) → Ainf v.resPrime := fun idx =>
      let ak := finProdFinEquiv.symm idx
      WittVector.teichmuller v.resPrime (z_w ak.1) * scoefProj (p := v.resPrime) (K := K) ak.2 (c ak.1)
    have hv_eq : ∀ idx, Ideal.Quotient.mk (truncIdeal v.resPrime b.n z) (v_col idx) =
        Ideal.Quotient.mk (truncIdeal v.resPrime b.n z) (v' idx) := fun idx => by
      rw [hv_col idx]
      let ak := finProdFinEquiv.symm idx
      have h1 : w idx = prodSEquiv r b.n z ((prodSEquiv r b.n z).symm w) idx := by
        rw [(prodSEquiv r b.n z).apply_symm_apply]
      rw [h1, prodSEquiv_apply, hc ak.1, truncSEquiv_mk, scoefProj_incl_mul]
    rw [baseK_pull_colAct_congr Z hκ b I D z hz hle hGT_pm hv_eq, pull_pull]
    dsimp only [G]
    rw [pull_finset_sup]
    refine le_bot_iff.mp (Finset.sup_le fun a _ => ?_)
    rw [Build.mainProbe, pull_finset_sup, pull_finset_sup]
    refine Finset.sup_le fun k _ => ?_
    rw [pull_pull, pull_pull]
    let g_comp : ∀ j, Build.T Z b.n j →+ Build.T Z b.n j := fun j =>
      ((coeffA Z b).act (WittVector.teichmuller v.resPrime (z_w a)) j).comp
        ((coeffA Z b).act (scoefProj (p := v.resPrime) (K := K) k (c a)) j)
    have hcomp : ∀ᶠ j in Z.U, ∀ x : Build.T Z b.n j,
        ((Over.proj k).comp ((Pi.evalAddMonoidHom (fun _ : Fin r => Build.X Z b j) a).comp
          ((eXInv j).comp (baseColAct Z b v' j)))) x = g_comp j x := by
      filter_upwards [(coeffA Z b).mul (WittVector.teichmuller v.resPrime (z_w a))
          (scoefProj (p := v.resPrime) (K := K) k (c a))] with j hj x
      have hp : Over.proj k ((eXInv j (baseColAct Z b v' j x)) a) =
          baseColAct Z b v' j x (finProdFinEquiv (a, k)) := by
        dsimp only [eXInv, prodXEquiv, Equiv.coe_fn_symm_mk, AddEquiv.toAddMonoidHom_eq_coe,
          AddMonoidHom.coe_coe, AddEquiv.coe_mk]
        change (Over.equiv (Over.equiv.symm _)) k = _
        rw [Over.equiv.apply_symm_apply]
      change Over.proj k ((eXInv j (baseColAct Z b v' j x)) a) = _
      rw [hp]
      change (coeffA Z b).rep (v' (finProdFinEquiv (a, k))) j * x =
        (coeffA Z b).rep (WittVector.teichmuller v.resPrime (z_w a)) j * ((coeffA Z b).rep (scoefProj k (c a)) j * x)
      simp only [v', finProdFinEquiv.symm_apply_apply]
      rw [hj]; ring
    rw [pull_congr (Build.base Z hκ b I (pieceStrip b D (z_w a))) hcomp]
    dsimp only [g_comp]
    rw [← pull_pull]
    have hkill_a : (Build.base Z hκ b I (pieceStrip b D (z_w a))).pull
        ((coeffA Z b).act (WittVector.teichmuller v.resPrime (z_w a))) = ⊥ :=
      (baseColumnFrame Z hκ b I D (z_w a) (hzw a) ((hzw_le a).trans hle)).kill_z
    rw [hkill_a, pull_bot]
  have hle_KS : G ≤ KS Z hκ b I D z hz hle (diagTeichSub z_w) (diagTeichSub_fg z_w) := by
    rw [hG_eq, KS]; exact pull_mono eX hGT_le
  refine eq_of_cap_le hle_KS ?_
  have hG_cap : G.cap = D.width * ∑ j : Fin r, (b.n : ℝ) * (Module.finrank ℚ K : ℝ) * (valDomainV0 v.resPrime).val (z_w j) := by
    let P : Probe Z.series I (fun i => Fin r → Build.X Z b i) :=
      Probe.pi (fun j : Fin r => (Build.mainProbe Z hκ b I (pieceStrip b D (z_w j))).raw)
    have hhas_G : ∀ (W : World Z.series) (x : W.Val (fun i => Fin r → Build.X Z b i)),
        W.Has G.raw x ↔
          W.Has (Probe.tap 0 : Probe Z.series I (fun i => Fin r → Build.X Z b i)) x ∧
          ∀ j : Fin r, W.Has (Build.mainProbe Z hκ b I (pieceStrip b D (z_w j))).raw (fun i ω => x i ω j) := by
      intro W x
      have hgen : ∀ S : Finset (Fin r),
          W.Has (S.sup fun j : Fin r =>
            (Build.mainProbe Z hκ b I (pieceStrip b D (z_w j))).pull
              (fun _ => Pi.evalAddMonoidHom _ j)).raw x ↔
          W.Has (Probe.tap 0 : Probe Z.series I (fun i => Fin r → Build.X Z b i)) x ∧
          ∀ j ∈ S, W.Has (Build.mainProbe Z hκ b I (pieceStrip b D (z_w j))).raw (fun i ω => x i ω j) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [raw_bot]
        | insert j S _ ih =>
          rw [Finset.sup_insert, raw_sup, World.has_sup, ih, has_pull,
            Finset.forall_mem_insert]
          tauto
      simpa using hgen Finset.univ
    have hraw : G.raw = P := by
      apply le_antisymm <;> refine Probe.le_iff.mpr fun W x hx => ?_
      · rw [hhas_G]
        have hpi := World.has_pi.mp hx
        exact ⟨World.has_tap.mpr ⟨hx.typed, World.at_pi.mpr fun j =>
          (World.has_tap.mp ((hpi j).mono (Build.mainProbe Z hκ b I _).floor)).2⟩, fun j => hpi j⟩
      · rw [World.has_pi]; intro j; exact ((hhas_G W x).mp hx).2 j
    have hcap : G.cap = ∑ j : Fin r, (Build.mainProbe Z hκ b I (pieceStrip b D (z_w j))).cap := by
      apply scale_inj Z.U I
      rw [scale_cap, hraw, Probe.len_pi, map_sum]
      simp only [scale_cap]
    rw [hcap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Build.cap_main, pieceStrip_area b ((hzw_le j).trans hle)]
    ring
  rw [cap_KS Z hκ b I D z hz hle _ _ (hasWittLen_quot_diagTeichSub (le_trans (by decide) b.big) z_w hzw hzw_le), hG_cap]

set_option maxHeartbeats 600000 in
/-- Single-slot jet identification: `jet I τ q (pieceStrip b D z) = KS (span {η_τ^q})`. -/
theorem KS_jet (I : Sector) (D : Band) (z : V0 v.resPrime) (hz : z ≠ 0)
    (hle : (valDomainV0 v.resPrime).val z ≤ b.energy)
    (τ : AlignedSlot v.resPrime K) (q : ℕ)
    (hτ : τ.1 ≤ b.shifts) (hq : 2 * q ≤ b.n)
    (hprec : q = 0 ∨ ∃ n : ℕ, q + n - 1 ≤ b.n ∧
      (v.resPrime.val : ℝ) ^ τ.1 * (valDomainV0 v.resPrime).val z ≤ (n : ℝ) * Real.log v.resPrime.val) :
    let U_jet : Submodule (SCoef v.resPrime K) (Fin 1 → TruncS v.resPrime K b.n z) :=
      Submodule.span (SCoef v.resPrime K)
        {fun _ : Fin 1 => Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z) (etaSlot (p := v.resPrime) (K := K) τ ^ q)}
    ((buildFrame Z b hκ).jet I τ q (pieceStrip b D z)).pull
        (fun j => Pi.evalAddMonoidHom (fun _ : Fin 1 => Build.X Z b j) 0) =
      KS Z hκ b I D z hz hle U_jet (Submodule.fg_span_singleton _) := by
  intro U_jet
  let J : BProbe Z.series I (fun j => Fin 1 → Build.X Z b j) :=
    ((buildFrame Z b hκ).jet I τ q (pieceStrip b D z)).pull
      (fun j => Pi.evalAddMonoidHom (fun _ : Fin 1 => Build.X Z b j) 0)
  let eX : ∀ j, (Fin 1 → Build.X Z b j) →+ (Fin (1 * Module.finrank ℚ K) → Build.T Z b.n j) :=
    fun j => (prodXEquiv Z b 1 j).toAddMonoidHom
  let eXInv : ∀ j, (Fin (1 * Module.finrank ℚ K) → Build.T Z b.n j) →+ (Fin 1 → Build.X Z b j) :=
    fun j => (prodXEquiv Z b 1 j).symm.toAddMonoidHom
  have hJ_le_pm : J ≤ prodMasterS Z hκ b I (pieceStrip b D z) 1 :=
    (pull_mono _ ((buildFrame Z b hκ).jet_le I τ q (pieceStrip b D z))).trans
      (Finset.le_sup (f := fun a : Fin 1 =>
        (Build.mainProbe Z hκ b I (pieceStrip b D z)).pull (fun _ => Pi.evalAddMonoidHom _ a)) (Finset.mem_univ 0))
  have hJ_eq : J = (J.pull eXInv).pull eX := by
    rw [pull_pull]
    exact (pull_id J).symm.trans (pull_congr J (Eventually.of_forall fun j x =>
      ((prodXEquiv Z b 1 j).symm_apply_apply x).symm))
  have hJT_pm : J.pull eXInv ≤ baseProdMaster Z hκ b I D z hz hle (1 * Module.finrank ℚ K) := by
    have h1 := pull_mono eXInv hJ_le_pm
    rw [prodMasterS_eq_pull_baseProdMaster Z hκ b I D z hz hle 1, pull_pull] at h1
    exact h1.trans ((pull_congr _ (Eventually.of_forall fun j y =>
      (prodXEquiv Z b 1 j).apply_symm_apply y)).trans (pull_id _)).le
  have hJT_le : J.pull eXInv ≤ baseK Z hκ b I D z hz hle
      (toTruncWittSub U_jet) (toTruncWittSub_fg (Submodule.fg_span_singleton _)) := by
    rw [le_baseK]
    refine ⟨hJT_pm, fun w hw v_col hv_col => ?_⟩
    have hw_mem := (mem_toTruncWittSub U_jet w).mp hw
    rw [Submodule.mem_span_singleton] at hw_mem
    obtain ⟨c, hc⟩ := hw_mem
    let s : SCoef v.resPrime K := c * etaSlot (p := v.resPrime) (K := K) τ ^ q
    let v' : Fin (1 * Module.finrank ℚ K) → Ainf v.resPrime := fun idx =>
      scoefProj (p := v.resPrime) (K := K) (finProdFinEquiv.symm idx).2 s
    have hv_eq : ∀ idx, Ideal.Quotient.mk (truncIdeal v.resPrime b.n z) (v_col idx) =
        Ideal.Quotient.mk (truncIdeal v.resPrime b.n z) (v' idx) := fun idx => by
      rw [hv_col idx]
      let ak := finProdFinEquiv.symm idx
      have h1 : w idx = prodSEquiv 1 b.n z ((prodSEquiv 1 b.n z).symm w) idx := by
        rw [(prodSEquiv 1 b.n z).apply_symm_apply]
      rw [h1, prodSEquiv_apply, ← hc]
      change truncSEquiv b.n z (Ideal.Quotient.mk _ s) ak.2 = _
      rw [truncSEquiv_mk]
    rw [baseK_pull_colAct_congr Z hκ b I D z hz hle hJT_pm hv_eq, pull_pull]
    dsimp only [J]
    have hpp : (((buildFrame Z b hκ).jet I τ q (pieceStrip b D z)).pull
        (fun j => Pi.evalAddMonoidHom (fun _ : Fin 1 => (buildFrame Z b hκ).X j) 0)).pull
        (fun i => (eXInv i).comp (baseColAct Z b v' i)) =
      ((buildFrame Z b hκ).jet I τ q (pieceStrip b D z)).pull
        (fun i => (Pi.evalAddMonoidHom (fun _ : Fin 1 => (buildFrame Z b hκ).X i) 0).comp
          ((eXInv i).comp (baseColAct Z b v' i))) :=
      pull_pull ((buildFrame Z b hκ).jet I τ q (pieceStrip b D z))
        (fun j => Pi.evalAddMonoidHom (fun _ : Fin 1 => (buildFrame Z b hκ).X j) 0)
        (fun i => (eXInv i).comp (baseColAct Z b v' i))
    change (((buildFrame Z b hκ).jet I τ q (pieceStrip b D z)).pull
        (fun j => Pi.evalAddMonoidHom (fun _ : Fin 1 => (buildFrame Z b hκ).X j) 0)).pull
        (fun i => (eXInv i).comp (baseColAct Z b v' i)) = ⊥
    rw [hpp]
    let term (l : Over.Ix K) : SCoef v.resPrime K :=
      (fontaineModel v.resPrime).incl K (scoefProj (p := v.resPrime) (K := K) l s) *
        (fontaineModel v.resPrime).const K (Over.basis K l)
    have hs_sum : s = ∑ l : Over.Ix K, term l := (scoef_sum s).symm
    have hterms : ∀ l : Over.Ix K, ∀ᶠ j in Z.U,
        (coeffS Z b).rep (term l) j =
          Over.l ((coeffA Z b).rep (scoefProj (p := v.resPrime) (K := K) l s) j) * Over.r (Over.basis K l) := fun l => by
      filter_upwards [(coeffS Z b).mul _ _, coeffS_incl Z b _, coeffS_const Z b _] with j h1 h2 h3
      rw [h1, h2, h3]
    let ol : ∀ j, Build.T Z b.n j →+ (buildFrame Z b hκ).X j := fun _ => Over.l.toAddMonoidHom
    let g_comp : ∀ j, Build.T Z b.n j →+ (buildFrame Z b hκ).X j := fun j =>
      ((buildFrame Z b hκ).C.act s j).comp (ol j)
    have hcomp : ∀ᶠ j in Z.U, ∀ x : Build.T Z b.n j,
        ((Pi.evalAddMonoidHom (fun _ : Fin 1 => (buildFrame Z b hκ).X j) 0).comp
          ((eXInv j).comp (baseColAct Z b v' j))) x = g_comp j x := by
      filter_upwards [coeffS_rep_sum Z b Finset.univ term, Filter.eventually_all.mpr hterms] with j hsum hterm x
      apply Over.equiv.injective
      funext k
      have hp1 : Over.proj k ((eXInv j (baseColAct Z b v' j x)) 0) =
          (coeffA Z b).rep (scoefProj (p := v.resPrime) (K := K) k s) j * x := by
        dsimp only [eXInv, prodXEquiv, Equiv.coe_fn_symm_mk, AddEquiv.toAddMonoidHom_eq_coe,
          AddMonoidHom.coe_coe, AddEquiv.coe_mk]
        change (Over.equiv (Over.equiv.symm _)) k = _
        rw [Over.equiv.apply_symm_apply]
        change (coeffA Z b).rep (v' (finProdFinEquiv (0, k))) j * x = _
        simp only [v', finProdFinEquiv.symm_apply_apply]
      have hlhs : ((Pi.evalAddMonoidHom (fun _ : Fin 1 => (buildFrame Z b hκ).X j) 0).comp
          ((eXInv j).comp (baseColAct Z b v' j))) x = (eXInv j (baseColAct Z b v' j x)) 0 := rfl
      have hrhs : g_comp j x = (coeffS Z b).rep s j * Over.l x := rfl
      rw [hlhs, hrhs]
      change Over.proj k ((eXInv j (baseColAct Z b v' j x)) 0) = Over.proj k ((coeffS Z b).rep s j * Over.l x)
      rw [hp1, mul_comm ((coeffS Z b).rep s j), Over.proj_l_mul, mul_comm x]
      congr 1
      have hrep_s : (coeffS Z b).rep s j = ∑ l : Over.Ix K,
          Over.l ((coeffA Z b).rep (scoefProj (p := v.resPrime) (K := K) l s) j) * Over.r (Over.basis K l) := by
        conv_lhs => rw [hs_sum, hsum]
        exact Finset.sum_congr rfl fun l _ => hterm l
      rw [hrep_s, over_proj_sum_basis]
    have hcongr : ((buildFrame Z b hκ).jet I τ q (pieceStrip b D z)).pull
        (fun i => (Pi.evalAddMonoidHom (fun _ : Fin 1 => (buildFrame Z b hκ).X i) 0).comp
          ((eXInv i).comp (baseColAct Z b v' i))) =
      ((buildFrame Z b hκ).jet I τ q (pieceStrip b D z)).pull g_comp :=
      pull_congr ((buildFrame Z b hκ).jet I τ q (pieceStrip b D z)) hcomp
    rw [hcongr]
    have hpp2 : ((buildFrame Z b hκ).jet I τ q (pieceStrip b D z)).pull g_comp =
        (((buildFrame Z b hκ).jet I τ q (pieceStrip b D z)).pull ((buildFrame Z b hκ).C.act s)).pull ol :=
      (pull_pull ((buildFrame Z b hκ).jet I τ q (pieceStrip b D z)) ((buildFrame Z b hκ).C.act s) ol).symm
    rw [hpp2]
    have hkill : ((buildFrame Z b hκ).jet I τ q (pieceStrip b D z)).pull ((buildFrame Z b hκ).C.act s) = ⊥ :=
      (buildFrame Z b hκ).C.kill_dvd (kill_jet' (buildFrame Z b hκ) I hτ hq (pieceStrip b D z)) (dvd_mul_left _ c)
    exact (congrArg (fun P => P.pull ol) hkill).trans (pull_bot ol)
  have hle_KS : J ≤ KS Z hκ b I D z hz hle U_jet (Submodule.fg_span_singleton _) := by
    rw [hJ_eq, KS]; exact pull_mono eX hJT_le
  refine eq_of_cap_le hle_KS ?_
  have hJ_cap : J.cap = D.width * ((q : ℝ) * (valDomainV0 v.resPrime).val z) := by
    have hsurj : ∀ᶠ j in Z.U, Function.Surjective
        (Pi.evalAddMonoidHom (fun _ : Fin 1 => (buildFrame Z b hκ).X j) 0) :=
      Eventually.of_forall fun _ x => ⟨fun _ => x, rfl⟩
    have h1 := cap_pull (fun j => Pi.evalAddMonoidHom (fun _ : Fin 1 => (buildFrame Z b hκ).X j) 0)
      ((buildFrame Z b hκ).jet I τ q (pieceStrip b D z)) hsurj
    change (((buildFrame Z b hκ).jet I τ q (pieceStrip b D z)).pull
      (fun j => Pi.evalAddMonoidHom (fun _ : Fin 1 => (buildFrame Z b hκ).X j) 0)).cap = _
    rw [h1, cap_jet' (buildFrame Z b hκ) I hτ hq, pieceStrip_area b hle]
    ring
  have hquot_wlen : HasWittLen (p := v.resPrime) (K := K)
      (M := (Fin 1 → TruncS v.resPrime K b.n z) ⧸ U_jet)
      ((q : ℝ) * (valDomainV0 v.resPrime).val z) := by
    let Tz : SCoef v.resPrime K := (fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime z)
    let Ijet : Ideal (SCoef v.resPrime K) := Ideal.span {Tz, etaSlot (p := v.resPrime) (K := K) τ ^ q}
    have hp_in : (v.resPrime.val : SCoef v.resPrime K) ^ b.n ∈ Ijet := by
      by_cases hq0 : q = 0
      · have h1 : (1 : SCoef v.resPrime K) ∈ Ijet := by
          have : (1 : SCoef v.resPrime K) = etaSlot (p := v.resPrime) (K := K) τ ^ q := by rw [hq0, pow_zero]
          rw [this]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
        simpa only [mul_one] using Ideal.mul_mem_left _ ((v.resPrime.val : SCoef v.resPrime K) ^ b.n) h1
      · rcases hprec with h0 | ⟨n, hnL, hX⟩
        · exact absurd h0 hq0
        · obtain ⟨η, hcong, _⟩ := lem_B2trunc_alg (p := v.resPrime) (K := K) τ.1 τ.2 q n b.n
            (Nat.pos_of_ne_zero hq0) hnL z hz hX
          obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hcong
          rw [Ideal.mem_span_pair]
          refine ⟨u, η, ?_⟩
          change u * Tz + η * ((fontaineModel v.resPrime).factor K τ.1).choose τ.2 ^ q = _
          linear_combination -hu
    have hle_id : truncSIdeal v.resPrime K b.n z ≤ Ijet := by
      rw [truncSIdeal, Ideal.span_le]
      rintro x (rfl | rfl)
      · exact hp_in
      · exact Ideal.subset_span (Set.mem_insert _ _)
    let π : (Fin 1 → TruncS v.resPrime K b.n z) →ₗ[SCoef v.resPrime K] (SCoef v.resPrime K ⧸ Ijet) :=
      (Submodule.factor hle_id).comp (LinearMap.proj 0)
    have hπ_surj : Function.Surjective π := fun y => by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨fun _ => Ideal.Quotient.mk _ s, rfl⟩
    have hπ_ker : LinearMap.ker π = U_jet := by
      ext w
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (w 0)
      have hw0 : w = fun _ : Fin 1 => Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z) s :=
        funext fun a => by rw [Fin.eq_zero a, hs]
      rw [hw0]
      constructor
      · intro h
        change Ideal.Quotient.mk Ijet s = 0 at h
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair] at h
        obtain ⟨d, c, hcd⟩ := h
        refine ⟨c, funext fun _ => ?_⟩
        change Ideal.Quotient.mk _ (c * etaSlot τ ^ q) = Ideal.Quotient.mk _ s
        rw [Ideal.Quotient.eq, ← hcd]
        have hdiff : c * etaSlot τ ^ q - (d * Tz + c * etaSlot τ ^ q) = (-d) * Tz := by ring
        rw [hdiff]
        exact Ideal.mul_mem_left _ (-d) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      · rintro ⟨c, hc⟩
        have h0 := congrFun hc 0
        change Ideal.Quotient.mk _ (c * etaSlot τ ^ q) = Ideal.Quotient.mk _ s at h0
        have hmem := Ideal.Quotient.eq.mp h0
        change Ideal.Quotient.mk Ijet s = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        have hs_eq : s = c * etaSlot τ ^ q - (c * etaSlot τ ^ q - s) := by ring
        rw [hs_eq]
        exact Ijet.sub_mem (Ideal.mul_mem_left _ c (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))) (hle_id hmem)
    let eQ : ((Fin 1 → TruncS v.resPrime K b.n z) ⧸ U_jet) ≃ₗ[SCoef v.resPrime K] (SCoef v.resPrime K ⧸ Ijet) :=
      (Submodule.quotEquivOfEq _ _ hπ_ker.symm).trans (LinearMap.quotKerEquivOfSurjective π hπ_surj)
    exact (HasWittLen.of_jet_quot (p := v.resPrime) (K := K) τ q hz).congr eQ.symm
  rw [cap_KS Z hκ b I D z hz hle U_jet _ hquot_wlen, hJ_cap]

/-- Action of a single `S`-row `row : Fin r → SCoef v.resPrime K` from `Fin r → Build.X` to `Build.X`. -/
def rowActS {r : ℕ} (row : Fin r → SCoef v.resPrime K) (j : Z.ι) :
    (Fin r → Build.X Z b j) →+ Build.X Z b j :=
  ∑ c : Fin r, ((coeffS Z b).act (row c) j).comp (Pi.evalAddMonoidHom _ c)

set_option maxHeartbeats 600000 in
/-- Constant-energy piece-level conditional cost identity (`lem:B6cost`, first step on `pieceStrip`). -/
theorem piece_condCost_frame (I : Sector) (D : Band)
    {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq v.resPrime K α r) (P : ℕ)
    (z_H : V0 v.resPrime) (hz_H : z_H ≠ 0) (hle_H : (valDomainV0 v.resPrime).val z_H ≤ b.energy)
    (z_w : Fin r → V0 v.resPrime) (hzw : ∀ j, z_w j ≠ 0)
    (hzw_le : ∀ j, (valDomainV0 v.resPrime).val (z_w j) ≤ (valDomainV0 v.resPrime).val z_H)
    (hprec : ∀ a : α, 0 < req.order a →
      (req.slot a).1 ≤ b.shifts ∧ 2 * req.order a ≤ b.n ∧
      ∃ n : ℕ, req.order a + n - 1 ≤ b.n ∧
        (v.resPrime.val : ℝ) ^ (req.slot a).1 * (valDomainV0 v.resPrime).val z_H ≤
          (n : ℝ) * Real.log v.resPrime.val) :
    let G := Finset.univ.sup fun j : Fin r =>
      (Build.mainProbe Z hκ b I (pieceStrip b D (z_w j))).pull (fun _ => Pi.evalAddMonoidHom _ j)
    let J := (Finset.univ.filter fun a : α => 0 < req.order a).sup fun a : α =>
      ((buildFrame Z b hκ).jet I (req.slot a) (req.order a) (pieceStrip b D z_H)).pull
        (rowActS Z b ((req.scaleNat P).row a))
    (G ⊔ J).cap - G.cap =
      D.width * ((totalOrder req : ℝ) * (valDomainV0 v.resPrime).val z_H -
        truncColengthVal req P hz_H z_w) := by
  intro G J
  let reqP := req.scaleNat P
  let TzH : SCoef v.resPrime K := (fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime z_H)
  let Tx := teichTargetSub reqP z_H
  have hone : (fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime (1 : V0 v.resPrime)) = 1 := by
    rw [map_one (WittVector.teichmuller v.resPrime)]; exact ((fontaineModel v.resPrime).incl K).map_one
  have hsr1 : ∀ (row : Fin r → SCoef v.resPrime K) (x : Fin r → SCoef v.resPrime K),
      shiftedRowMap row (fun _ => 1) x = ∑ j : Fin r, row j * x j := fun row x => by
    change ∑ j : Fin r, row j * ((fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime (1 : V0 v.resPrime)) * x j) = _
    simp only [hone, one_mul]
  -- For each `a : α`, `p^{b.n}` lies in `(η_{slot a}^{order a}, [z_H])`.
  have hp_in_a : ∀ a : α, (v.resPrime.val : SCoef v.resPrime K) ^ b.n ∈
      Ideal.span {etaSlot (p := v.resPrime) (K := K) (req.slot a) ^ req.order a, TzH} := fun a => by
    by_cases hq0 : req.order a = 0
    · rw [hq0, pow_zero]
      have h1 : (1 : SCoef v.resPrime K) ∈ Ideal.span {(1 : SCoef v.resPrime K), TzH} :=
        Ideal.subset_span (Set.mem_insert _ _)
      simpa only [mul_one] using Ideal.mul_mem_left _ ((v.resPrime.val : SCoef v.resPrime K) ^ b.n) h1
    · obtain ⟨_, _, n, hnL, hX⟩ := hprec a (Nat.pos_of_ne_zero hq0)
      obtain ⟨η, hcong, _⟩ := lem_B2trunc_alg (p := v.resPrime) (K := K) (req.slot a).1 (req.slot a).2
        (req.order a) n b.n (Nat.pos_of_ne_zero hq0) hnL z_H hz_H hX
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hcong
      rw [Ideal.mem_span_pair]
      refine ⟨η, u, ?_⟩
      change η * ((fontaineModel v.resPrime).factor K (req.slot a).1).choose (req.slot a).2 ^ req.order a + u * TzH = _
      linear_combination -hu
  -- Kernel property: `localVolMap reqP 1` sends `truncSIdeal^r` into `Tx`.
  have hkill_N : ∀ (x : Fin r → SCoef v.resPrime K),
      (∀ j, x j ∈ truncSIdeal v.resPrime K b.n z_H) →
      localVolMap reqP (fun _ => 1) x ∈ Tx := by
    intro x hx
    have ha_mem : ∀ a : α, ∃ u : SCoef v.resPrime K,
        (Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot a) ^ req.order a})
          (shiftedRowMap (reqP.row a) (fun _ => 1) x)) =
        TzH • Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot a) ^ req.order a}) u := fun a => by
      have hsum_mem : shiftedRowMap (reqP.row a) (fun _ => 1) x ∈
          Ideal.span {etaSlot (p := v.resPrime) (K := K) (req.slot a) ^ req.order a, TzH} := by
        rw [hsr1]
        refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ (reqP.row a j) ?_
        have hle_id : truncSIdeal v.resPrime K b.n z_H ≤
            Ideal.span {etaSlot (p := v.resPrime) (K := K) (req.slot a) ^ req.order a, TzH} := by
          rw [truncSIdeal, Ideal.span_le]
          rintro y (rfl | rfl)
          · exact hp_in_a a
          · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
        exact hle_id (hx j)
      rw [Ideal.mem_span_pair] at hsum_mem
      obtain ⟨c, d, hcd⟩ := hsum_mem
      refine ⟨d, ?_⟩
      change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ (TzH * d)
      rw [Ideal.Quotient.eq, ← hcd]
      have hdiff : c * etaSlot (req.slot a) ^ req.order a + d * TzH - TzH * d =
          c * etaSlot (req.slot a) ^ req.order a := by ring
      rw [hdiff]
      exact Ideal.mul_mem_left _ c (Ideal.mem_span_singleton_self _)
    choose u hu using ha_mem
    refine ⟨fun a => Ideal.Quotient.mk _ (u a), funext fun a => (hu a).symm⟩
  -- Lift `localVolMap reqP 1` to `Ψ : (Fin r → TruncS v.resPrime K b.n z_H) →ₗ[S] (LocalTarget reqP ⧸ Tx)`.
  let toTrunc : (Fin r → SCoef v.resPrime K) →ₗ[SCoef v.resPrime K] (Fin r → TruncS v.resPrime K b.n z_H) :=
    LinearMap.pi fun j => (Ideal.Quotient.mkₐ (SCoef v.resPrime K) (truncSIdeal v.resPrime K b.n z_H)).toLinearMap.comp (LinearMap.proj j)
  have htoTrunc_surj : Function.Surjective toTrunc := fun w => by
    choose x hx using fun j : Fin r => Ideal.Quotient.mk_surjective (w j)
    exact ⟨x, funext fun j => hx j⟩
  let Ψ : (Fin r → TruncS v.resPrime K b.n z_H) →ₗ[SCoef v.resPrime K] (LocalTarget reqP ⧸ Tx) :=
    { toFun := fun w => Submodule.mkQ Tx (localVolMap reqP (fun _ => 1) (htoTrunc_surj w).choose)
      map_add' := fun w₁ w₂ => by
        rw [← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← map_add, ← map_sub]
        refine hkill_N _ fun j => ?_
        rw [Pi.sub_apply, Pi.add_apply, ← Ideal.Quotient.eq]
        have h1 : Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z_H) ((htoTrunc_surj (w₁ + w₂)).choose j) = w₁ j + w₂ j :=
          congrFun (htoTrunc_surj (w₁ + w₂)).choose_spec j
        have h2 : Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z_H) ((htoTrunc_surj w₁).choose j) = w₁ j :=
          congrFun (htoTrunc_surj w₁).choose_spec j
        have h3 : Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z_H) ((htoTrunc_surj w₂).choose j) = w₂ j :=
          congrFun (htoTrunc_surj w₂).choose_spec j
        rw [h1, ← h2, ← h3, map_add]
      map_smul' := fun s w => by
        rw [RingHom.id_apply, ← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply,
          Submodule.Quotient.eq, ← map_smul, ← map_sub]
        refine hkill_N _ fun j => ?_
        rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← Ideal.Quotient.eq]
        have h1 : Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z_H) ((htoTrunc_surj (s • w)).choose j) = s • w j :=
          congrFun (htoTrunc_surj (s • w)).choose_spec j
        have h2 : Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z_H) ((htoTrunc_surj w).choose j) = w j :=
          congrFun (htoTrunc_surj w).choose_spec j
        rw [h1, ← h2]; rfl }
  have hΨ_mk : ∀ x : Fin r → SCoef v.resPrime K,
      Ψ (fun j => Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z_H) (x j)) =
        Submodule.mkQ Tx (localVolMap reqP (fun _ => 1) x) := fun x => by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq, ← map_sub]
    refine hkill_N _ fun j => ?_
    rw [Pi.sub_apply, ← Ideal.Quotient.eq]
    exact congrFun (htoTrunc_surj (toTrunc x)).choose_spec j
  -- Express each jet term in `J` as `KS (Ua a)`!
  let Ua (a : α) : Submodule (SCoef v.resPrime K) (Fin r → TruncS v.resPrime K b.n z_H) :=
    (Submodule.span (SCoef v.resPrime K)
      {fun _ : Fin 1 => Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z_H) (etaSlot (req.slot a) ^ req.order a)}).comap
      (matBarS (z := z_H) (fun (_ : Fin 1) j => reqP.row a j))
  have hUa_fg : ∀ a : α, (Ua a).FG := fun a =>
    fg_comap_matBarS b hz_H _ (Submodule.fg_span_singleton _) _
  have hJ_term : ∀ a : α, 0 < req.order a →
      ((buildFrame Z b hκ).jet I (req.slot a) (req.order a) (pieceStrip b D z_H)).pull
        (rowActS Z b (reqP.row a)) = KS Z hκ b I D z_H hz_H hle_H (Ua a) (hUa_fg a) := fun a ha => by
    obtain ⟨hτ, hq, hpr⟩ := hprec a ha
    have h1 := KS_jet Z hκ b I D z_H hz_H hle_H (req.slot a) (req.order a) hτ hq (Or.inr hpr)
    have h2 := congrArg (fun Q => Q.pull (matActS Z b (fun (_ : Fin 1) j => reqP.row a j))) h1
    have hpull_lhs :
        (((buildFrame Z b hκ).jet I (req.slot a) (req.order a) (pieceStrip b D z_H)).pull
            (fun j => Pi.evalAddMonoidHom (fun _ : Fin 1 => Build.X Z b j) 0)).pull
          (matActS Z b (fun (_ : Fin 1) j => reqP.row a j)) =
        ((buildFrame Z b hκ).jet I (req.slot a) (req.order a) (pieceStrip b D z_H)).pull
          (rowActS Z b (reqP.row a)) :=
      (pull_pull ((buildFrame Z b hκ).jet I (req.slot a) (req.order a) (pieceStrip b D z_H))
        (fun j => Pi.evalAddMonoidHom (fun _ : Fin 1 => (buildFrame Z b hκ).X j) 0)
        (matActS Z b (fun (_ : Fin 1) j => reqP.row a j))).trans
        (pull_congr _ (Eventually.of_forall fun _ _ => rfl))
    rw [hpull_lhs, KS_pull_matrix] at h2
    exact h2
  have hUa_zero : ∀ a : α, req.order a = 0 → Ua a = ⊤ := fun a hq0 => by
    rw [eq_top_iff]; intro w _
    obtain ⟨x, hx⟩ := htoTrunc_surj w
    have hw_eq : w = fun j => Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z_H) (x j) := hx.symm
    rw [hw_eq, Submodule.mem_comap, Submodule.mem_span_singleton]
    refine ⟨∑ j : Fin r, reqP.row a j * x j, funext fun _ => ?_⟩
    dsimp only [Pi.smul_apply, matBarS, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [hq0, pow_zero]
    rw [← mk_mul_eq_smul (truncSIdeal v.resPrime K b.n z_H), mul_one, map_sum]
    exact Finset.sum_congr rfl fun j _ => mk_mul_eq_smul (truncSIdeal v.resPrime K b.n z_H) (reqP.row a j) (x j)
  -- Show `ker Ψ = (Finset.univ.filter (0 < req.order ·)).inf Ua`!
  have hmem_inf : ∀ (S : Finset α) (w : Fin r → TruncS v.resPrime K b.n z_H),
      w ∈ S.inf Ua ↔ ∀ a ∈ S, w ∈ Ua a := by
    intro S w
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S _ ih => simp [Finset.inf_insert, ih]
  have hker_Ψ : LinearMap.ker Ψ = (Finset.univ.filter fun a : α => 0 < req.order a).inf Ua := by
    have hfilt : (Finset.univ.filter fun a : α => 0 < req.order a).inf Ua = Finset.univ.inf Ua := by
      ext w
      rw [hmem_inf, hmem_inf]
      constructor
      · intro h a _
        by_cases ha : 0 < req.order a
        · exact h a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
        · rw [hUa_zero a (by omega)]; trivial
      · intro h a ha; exact h a (Finset.mem_univ a)
    rw [hfilt]
    ext w
    rw [LinearMap.mem_ker, hmem_inf]
    obtain ⟨x, hx⟩ := htoTrunc_surj w
    have hw_eq : w = fun j => Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z_H) (x j) := hx.symm
    rw [hw_eq, hΨ_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨n, hn⟩ a _
      rw [Submodule.mem_comap, Submodule.mem_span_singleton]
      obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (n a)
      have ha_eq : TzH • n a = localVolMap reqP (fun _ => 1) x a := congrFun hn a
      rw [← hu, ← mk_mul_eq_smul] at ha_eq
      change Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot a) ^ req.order a}) (TzH * u) =
        Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot a) ^ req.order a})
          (shiftedRowMap (reqP.row a) (fun _ => 1) x) at ha_eq
      rw [hsr1, Ideal.Quotient.eq, Ideal.mem_span_singleton] at ha_eq
      obtain ⟨c, hc⟩ := ha_eq
      refine ⟨-c, funext fun _ => ?_⟩
      dsimp only [Pi.smul_apply, matBarS, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← mk_mul_eq_smul (truncSIdeal v.resPrime K b.n z_H)]
      have hsum : (∑ j : Fin r, reqP.row a j • Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z_H) (x j)) =
          Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z_H) (∑ j : Fin r, reqP.row a j * x j) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => (mk_mul_eq_smul (truncSIdeal v.resPrime K b.n z_H) _ _).symm
      rw [hsum, Ideal.Quotient.eq]
      have hdiff : (-c) * etaSlot (req.slot a) ^ req.order a - ∑ j : Fin r, reqP.row a j * x j =
          (-u) * TzH := by linear_combination hc
      rw [hdiff]
      exact Ideal.mul_mem_left _ (-u) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    · intro h
      have hex : ∀ a : α, ∃ u : SCoef v.resPrime K,
          TzH • Ideal.Quotient.mk (Ideal.span {etaSlot (req.slot a) ^ req.order a}) u =
            localVolMap reqP (fun _ => 1) x a := fun a => by
        have ha := h a (Finset.mem_univ a)
        rw [Submodule.mem_comap, Submodule.mem_span_singleton] at ha
        obtain ⟨c, hc⟩ := ha
        have h0 := congrFun hc 0
        have hsum : (∑ j : Fin r, reqP.row a j • Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z_H) (x j)) =
            Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z_H) (∑ j : Fin r, reqP.row a j * x j) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ => (mk_mul_eq_smul (truncSIdeal v.resPrime K b.n z_H) _ _).symm
        dsimp only [Pi.smul_apply, matBarS, LinearMap.coe_mk, AddHom.coe_mk] at h0
        rw [← mk_mul_eq_smul (truncSIdeal v.resPrime K b.n z_H), hsum, Ideal.Quotient.eq] at h0
        have hle_id : truncSIdeal v.resPrime K b.n z_H ≤
            Ideal.span {etaSlot (p := v.resPrime) (K := K) (req.slot a) ^ req.order a, TzH} := by
          rw [truncSIdeal, Ideal.span_le]
          rintro y (rfl | rfl)
          · exact hp_in_a a
          · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
        have hmem := hle_id h0
        rw [Ideal.mem_span_pair] at hmem
        obtain ⟨d, u, hdu⟩ := hmem
        refine ⟨-u, ?_⟩
        rw [← mk_mul_eq_smul]
        change Ideal.Quotient.mk _ (TzH * (-u)) = Ideal.Quotient.mk _ (shiftedRowMap (reqP.row a) (fun _ => 1) x)
        rw [hsr1, Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact ⟨d - c, by linear_combination -hdu⟩
      choose u hu using hex
      exact ⟨fun a => Ideal.Quotient.mk _ (u a), funext hu⟩
  -- Induct on `S : Finset α` to show `S.sup (fun a => KS (Ua a)) = KS (S.inf Ua)`!
  have hsup_KS : ∀ S : Finset α,
      ∃ hfg : (S.inf Ua).FG,
        (S.sup fun a => KS Z hκ b I D z_H hz_H hle_H (Ua a) (hUa_fg a)) =
          KS Z hκ b I D z_H hz_H hle_H (S.inf Ua) hfg := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have htop_fg : (⊤ : Submodule (SCoef v.resPrime K) (Fin r → TruncS v.resPrime K b.n z_H)).FG := by
        refine ⟨Finset.univ.image fun j : Fin r => Pi.single j (1 : TruncS v.resPrime K b.n z_H), le_antisymm le_top ?_⟩
        intro w _
        choose x hx using fun j : Fin r => Ideal.Quotient.mk_surjective (w j)
        have hw : w = ∑ j : Fin r, x j • Pi.single j (1 : TruncS v.resPrime K b.n z_H) := by
          ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
          · simp only [Pi.smul_apply, Pi.single_eq_same, ← hx j]
            change Ideal.Quotient.mk _ (x j) = Ideal.Quotient.mk _ (x j * 1)
            rw [mul_one]
          · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hw]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
          (Submodule.subset_span (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
      refine ⟨by simpa using htop_fg, ?_⟩
      simp only [Finset.sup_empty, Finset.inf_empty]
      symm
      rw [← cap_eq_zero, cap_KS Z hκ b I D z_H hz_H hle_H ⊤ htop_fg HasWittLen.subsingleton, mul_zero]
    | insert a S ha ih =>
      obtain ⟨hfgS, hKS_S⟩ := ih
      refine ⟨by rw [Finset.inf_insert]; exact fg_inf_truncS hz_H (hUa_fg a) hfgS, ?_⟩
      rw [Finset.sup_insert, hKS_S, ← KS_inf Z hκ b I D z_H hz_H hle_H (hUa_fg a) hfgS]
      exact KS_congr Z hκ b I D z_H hz_H hle_H _ _ (Finset.inf_insert ..).symm
  obtain ⟨hker_fg', hJ_KS'⟩ := hsup_KS (Finset.univ.filter fun a : α => 0 < req.order a)
  have hker_fg : (LinearMap.ker Ψ).FG := hker_Ψ.symm ▸ hker_fg'
  have hJ_KS : J = KS Z hκ b I D z_H hz_H hle_H (LinearMap.ker Ψ) hker_fg := by
    have heq : J = (Finset.univ.filter fun a : α => 0 < req.order a).sup
        fun a => KS Z hκ b I D z_H hz_H hle_H (Ua a) (hUa_fg a) :=
      Finset.sup_congr rfl fun a ha => hJ_term a (Finset.mem_filter.mp ha).2
    exact heq.trans (hJ_KS'.trans (KS_congr Z hκ b I D z_H hz_H hle_H _ _ hker_Ψ.symm))
  -- Combine `G = KS V` and `J = KS (ker Ψ)` via `KS_inf`!
  let V := diagTeichSub (v := v) (K := K) (L := b.n) (z := z_H) z_w
  have hV_fg : V.FG := diagTeichSub_fg z_w
  have hG_KS : G = KS Z hκ b I D z_H hz_H hle_H V hV_fg :=
    KS_diag_teich Z hκ b I D z_H hz_H hle_H z_w hzw hzw_le
  have hGJ_KS : G ⊔ J = KS Z hκ b I D z_H hz_H hle_H (V ⊓ LinearMap.ker Ψ)
      (fg_inf_truncS hz_H hV_fg hker_fg) := by
    rw [hG_KS, hJ_KS, ← KS_inf]
  -- Relate `V.map Ψ` to `(I_z ⊔ Tx) ⧸ Tx`!
  let I_z := LinearMap.range (localVolMap reqP z_w)
  have hΨV_eq : V.map Ψ = (I_z ⊔ Tx).map (Submodule.mkQ Tx) := by
    ext q
    obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective Tx q
    rw [Submodule.mem_map, Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, hqw⟩
      rw [mem_diagTeichSub_iff] at hw
      choose c hc using hw
      have hw_eq : w = fun j => Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z_H)
          ((fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime (z_w j)) * c j) := funext hc
      rw [hw_eq, hΨ_mk] at hqw
      have hdiff : localVolMap reqP (fun _ => 1)
          (fun j => (fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime (z_w j)) * c j) - n ∈ Tx :=
        (Submodule.Quotient.eq Tx).mp hqw
      have hlv : localVolMap reqP (fun _ => 1)
          (fun j => (fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime (z_w j)) * c j) =
          localVolMap reqP z_w c := by
        ext a; change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _; congr 1
        rw [hsr1]; rfl
      rw [hlv] at hdiff
      exact ⟨localVolMap reqP z_w c, Submodule.mem_sup_left ⟨c, rfl⟩, (Submodule.Quotient.eq Tx).mpr hdiff⟩
    · rintro ⟨m, hm, hqm⟩
      rw [Submodule.mem_sup] at hm
      obtain ⟨_, ⟨c, rfl⟩, t, ht, rfl⟩ := hm
      let w : Fin r → TruncS v.resPrime K b.n z_H := fun j =>
        Ideal.Quotient.mk (truncSIdeal v.resPrime K b.n z_H)
          ((fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime (z_w j)) * c j)
      refine ⟨w, (mem_diagTeichSub_iff z_w w).mpr fun j => ⟨c j, rfl⟩, ?_⟩
      rw [hΨ_mk]
      have hlv : localVolMap reqP (fun _ => 1)
          (fun j => (fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime (z_w j)) * c j) =
          localVolMap reqP z_w c := by
        ext a; change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _; congr 1
        rw [hsr1]; rfl
      rw [hlv]
      have hqt : Submodule.mkQ Tx (localVolMap reqP z_w c + t) = Submodule.mkQ Tx (localVolMap reqP z_w c) := by
        rw [map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Tx).mpr ht, add_zero]
      exact hqt.symm.trans hqm
  -- Short exact sequence 1: `0 → V.map Ψ → LocalTarget reqP ⧸ Tx → LocalTarget reqP ⧸ (I_z ⊔ Tx) → 0`
  have hΨV_wlen : HasWittLen (p := v.resPrime) (K := K) (M := V.map Ψ)
      ((totalOrder req : ℝ) * (valDomainV0 v.resPrime).val z_H - truncColengthVal req P hz_H z_w) := by
    let W_N := (totalOrder req : ℝ) * (valDomainV0 v.resPrime).val z_H
    let W_Q := truncColengthVal req P hz_H z_w
    have hN : HasWittLen (p := v.resPrime) (K := K) (M := LocalTarget reqP ⧸ Tx) W_N := by
      have h1 := HasWittLen.of_localTarget_quot_teich (p := v.resPrime) (K := K) reqP hz_H
      have htot : totalOrder reqP = totalOrder req := rfl
      rwa [htot] at h1
    have hQ : HasWittLen (p := v.resPrime) (K := K) (M := LocalTarget reqP ⧸ (I_z ⊔ Tx)) W_Q :=
      truncColengthVal_hasWittLen req P hz_H z_w
    have hΨV_fg : (V.map Ψ).FG := hV_fg.map Ψ
    obtain ⟨W_im, W_q, _, _, hsum, hW_im, hW_q⟩ := HasWittLen.of_sub_and_quot_fg hN (V.map Ψ) hΨV_fg
    let πQ : (LocalTarget reqP ⧸ Tx) →ₗ[SCoef v.resPrime K] (LocalTarget reqP ⧸ (I_z ⊔ Tx)) :=
      Submodule.factor le_sup_right
    have hπQ_surj : Function.Surjective πQ := Submodule.factor_surjective le_sup_right
    have hπQ_ker : LinearMap.ker πQ = V.map Ψ := by
      rw [hΨV_eq]; ext q
      obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective Tx q
      rw [LinearMap.mem_ker, Submodule.mem_map]
      change Submodule.Quotient.mk n = (0 : LocalTarget reqP ⧸ (I_z ⊔ Tx)) ↔ _
      rw [Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hn; exact ⟨n, hn, rfl⟩
      · rintro ⟨m, hm, hmn⟩
        have hdiff := (Submodule.Quotient.eq Tx).mp hmn
        rw [show n = m - (m - n) by abel]
        exact Submodule.sub_mem _ hm (Submodule.mem_sup_right hdiff)
    let eQ : ((LocalTarget reqP ⧸ Tx) ⧸ V.map Ψ) ≃ₗ[SCoef v.resPrime K] (LocalTarget reqP ⧸ (I_z ⊔ Tx)) :=
      (Submodule.quotEquivOfEq _ _ hπQ_ker.symm).trans (LinearMap.quotKerEquivOfSurjective πQ hπQ_surj)
    have hW_eq : W_q = W_Q := (hW_q.congr eQ).unique hQ
    have hW_im_eq : W_im = W_N - W_Q := by linarith
    rwa [hW_im_eq] at hW_im
  -- Short exact sequence 2: `0 → V.map Ψ → D_S^r ⧸ (V ⊓ ker Ψ) → D_S^r ⧸ V → 0`
  have hV_wlen := hasWittLen_quot_diagTeichSub (v := v) (K := K) (le_trans (by decide) b.big) z_w hzw hzw_le
  let π₂ : ((Fin r → TruncS v.resPrime K b.n z_H) ⧸ (V ⊓ LinearMap.ker Ψ)) →ₗ[SCoef v.resPrime K]
      ((Fin r → TruncS v.resPrime K b.n z_H) ⧸ V) := Submodule.factor inf_le_left
  have hπ₂_surj : Function.Surjective π₂ := Submodule.factor_surjective inf_le_left
  have hι₂_wd : ∀ {x₁ x₂ : Fin r → TruncS v.resPrime K b.n z_H},
      x₁ ∈ V → x₂ ∈ V → Ψ x₁ = Ψ x₂ →
      (Submodule.Quotient.mk x₁ : (Fin r → TruncS v.resPrime K b.n z_H) ⧸ (V ⊓ LinearMap.ker Ψ)) =
        Submodule.Quotient.mk x₂ := fun hx₁ hx₂ hΨ =>
    (Submodule.Quotient.eq _).mpr ⟨V.sub_mem hx₁ hx₂, LinearMap.mem_ker.mpr (by rw [map_sub, hΨ, sub_self])⟩
  let ι₂ : (V.map Ψ) →ₗ[SCoef v.resPrime K] ((Fin r → TruncS v.resPrime K b.n z_H) ⧸ (V ⊓ LinearMap.ker Ψ)) :=
    { toFun := fun y => Submodule.Quotient.mk (Submodule.mem_map.mp y.2).choose
      map_add' := fun y₁ y₂ => by
        have h₁ := (Submodule.mem_map.mp y₁.2).choose_spec
        have h₂ := (Submodule.mem_map.mp y₂.2).choose_spec
        have h₁₂ := (Submodule.mem_map.mp (y₁ + y₂).2).choose_spec
        exact (hι₂_wd h₁₂.1 (V.add_mem h₁.1 h₂.1) (by rw [h₁₂.2, map_add, h₁.2, h₂.2]; rfl)).trans rfl
      map_smul' := fun s y => by
        have h₁ := (Submodule.mem_map.mp y.2).choose_spec
        have h₂ := (Submodule.mem_map.mp (s • y).2).choose_spec
        exact (hι₂_wd h₂.1 (V.smul_mem s h₁.1) (by rw [h₂.2, map_smul, h₁.2]; rfl)).trans rfl }
  have hι₂_apply : ∀ (x : Fin r → TruncS v.resPrime K b.n z_H) (hx : x ∈ V),
      ι₂ ⟨Ψ x, x, hx, rfl⟩ = Submodule.Quotient.mk x := fun x hx =>
    hι₂_wd (Submodule.mem_map.mp ⟨x, hx, rfl⟩).choose_spec.1 hx
      (Submodule.mem_map.mp ⟨x, hx, rfl⟩).choose_spec.2
  have hι₂_inj : Function.Injective ι₂ := fun y₁ y₂ hq => by
    have h₁ := (Submodule.mem_map.mp y₁.2).choose_spec
    have h₂ := (Submodule.mem_map.mp y₂.2).choose_spec
    have hdiff : (Submodule.mem_map.mp y₁.2).choose - (Submodule.mem_map.mp y₂.2).choose ∈ V ⊓ LinearMap.ker Ψ :=
      (Submodule.Quotient.eq _).mp hq
    have hker : Ψ ((Submodule.mem_map.mp y₁.2).choose - (Submodule.mem_map.mp y₂.2).choose) = 0 := hdiff.2
    rw [map_sub, sub_eq_zero, h₁.2, h₂.2] at hker
    exact Subtype.ext hker
  have hex₂ : LinearMap.range ι₂ = LinearMap.ker π₂ := by
    ext q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    change (∃ y, ι₂ y = Submodule.Quotient.mk x) ↔ Submodule.Quotient.mk x = (0 : _ ⧸ V)
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y, hy⟩
      have hy' := (Submodule.mem_map.mp y.2).choose_spec
      have hdiff : (Submodule.mem_map.mp y.2).choose - x ∈ V ⊓ LinearMap.ker Ψ :=
        (Submodule.Quotient.eq _).mp hy
      rw [show x = (Submodule.mem_map.mp y.2).choose - ((Submodule.mem_map.mp y.2).choose - x) by abel]
      exact V.sub_mem hy'.1 hdiff.1
    · intro hxV
      exact ⟨⟨Ψ x, x, hxV, rfl⟩, hι₂_apply x hxV⟩
  have hGJ_wlen := HasWittLen.of_exact ι₂ π₂ hι₂_inj hπ₂_surj hex₂ hΨV_wlen hV_wlen
  rw [hGJ_KS, hG_KS, cap_KS Z hκ b I D z_H hz_H hle_H _ _ hGJ_wlen,
    cap_KS Z hκ b I D z_H hz_H hle_H _ _ hV_wlen]
  ring

end SColumnFrame

/-! ## Section 2 · Conditional Cost (`lem:B6cost`, `eq:B6cost`, `eq:B6stable`) -/

section ConditionalCost

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)

/-! ### 2.1 Disjoint Band Partitions and Frame-Side Real-Depth Identity -/

omit [IsGalois ℚ K] in
private lemma strip_finset_sup_disjoint {ι : Type*} (S : Finset ι) (g : ι → Strip b)
    (f : Strip b) (hf : ∀ m ∈ S, Disjoint f (g m)) :
    Disjoint f (S.sup g) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert m S _ ih =>
    rw [Finset.sup_insert]
    rw [Strip.disjoint_iff]
    intro r
    have hm := (Strip.disjoint_iff.mp (hf m (Finset.mem_insert_self m S))) r
    have hS := (Strip.disjoint_iff.mp (ih fun a ha => hf a (Finset.mem_insert_of_mem ha))) r
    rcases hm with h0 | hm0
    · exact Or.inl h0
    · rcases hS with h0 | hS0
      · exact Or.inl h0
      · exact Or.inr (by rw [Strip.sup_apply, hm0, hS0, max_self])

omit [IsGalois ℚ K] in
private lemma strip_finset_sup_apply_of_disjoint {ι : Type*} (S : Finset ι) (g : ι → Strip b)
    (hdisj : (S : Set ι).Pairwise fun m₁ m₂ => Disjoint (g m₁) (g m₂)) (r : ℝ) :
    (S.sup g) r = ∑ m ∈ S, g m r := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert m S hm ih =>
    rw [Finset.sup_insert, Strip.sup_apply, Finset.sum_insert hm]
    have hdisjS : (S : Set ι).Pairwise fun m₁ m₂ => Disjoint (g m₁) (g m₂) :=
      hdisj.mono (by simp)
    rw [ih hdisjS]
    have hmS : Disjoint (g m) (S.sup g) :=
      strip_finset_sup_disjoint b S g (g m) fun a ha =>
        hdisj (Finset.mem_insert_self m S) (Finset.mem_insert_of_mem ha) (fun h => hm (h ▸ ha))
    rcases (Strip.disjoint_iff.mp hmS) r with h0 | hS0
    · rw [h0, zero_add]
      exact max_eq_right (Finset.sum_nonneg fun a _ => (g a).nonneg r)
    · rw [← ih hdisjS, hS0, add_zero, max_eq_left ((g m).nonneg r)]

omit [IsGalois ℚ K] in
private lemma strip_finset_sup_area_of_disjoint {ι : Type*} (S : Finset ι) (g : ι → Strip b)
    (hdisj : (S : Set ι).Pairwise fun m₁ m₂ => Disjoint (g m₁) (g m₂)) :
    (S.sup g).area = ∑ m ∈ S, (g m).area := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert m S hm ih =>
    rw [Finset.sup_insert, Finset.sum_insert hm]
    have hdisjS : (S : Set ι).Pairwise fun m₁ m₂ => Disjoint (g m₁) (g m₂) :=
      hdisj.mono (by simp)
    have hmS : Disjoint (g m) (S.sup g) :=
      strip_finset_sup_disjoint b S g (g m) fun a ha =>
        hdisj (Finset.mem_insert_self m S) (Finset.mem_insert_of_mem ha) (fun h => hm (h ▸ ha))
    rw [Strip.area_sup hmS, ih hdisjS]

private lemma mainProbe_finset_sup {ι : Type*} (I : Sector) (S : Finset ι) (g : ι → Strip b) :
    Build.mainProbe Z hκ b I (S.sup g) = S.sup fun m => Build.mainProbe Z hκ b I (g m) := by
  induction S using Finset.induction_on with
  | empty =>
    change (buildFrame Z b hκ).F I ⊥ = ⊥
    exact (buildFrame Z b hκ).F_bot I
  | insert m S _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    change (buildFrame Z b hκ).F I (g m ⊔ S.sup g) = _
    rw [(buildFrame Z b hκ).F_sup I, ← ih]
    rfl

private lemma jet_finset_sup {ι : Type*} (I : Sector) (τ : AlignedSlot v.resPrime K) (q : ℕ)
    (S : Finset ι) (g : ι → Strip b) :
    (buildFrame Z b hκ).jet I τ q (S.sup g) = S.sup fun m => (buildFrame Z b hκ).jet I τ q (g m) := by
  induction S using Finset.induction_on with
  | empty => exact (buildFrame Z b hκ).jet_bot I τ q
  | insert m S _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, (buildFrame Z b hκ).jet_sup I τ q, ih]

private lemma prodMasterS_finset_sup {ι : Type*} (I : Sector) (r : ℕ) (S : Finset ι) (g : ι → Strip b) :
    prodMasterS Z hκ b I (S.sup g) r = S.sup fun m => prodMasterS Z hκ b I (g m) r := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.sup_empty]
    unfold prodMasterS
    have hbot : Build.mainProbe Z hκ b I ⊥ = ⊥ := (buildFrame Z b hκ).F_bot I
    simp [hbot]
  | insert m S _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, prodMasterS_sup, ih]

private lemma prodMasterS_finset_cap_split {ι : Type*} (I : Sector) (r : ℕ) (S : Finset ι)
    (g : ι → Strip b) (A : ι → BProbe Z.series I (fun j => Fin r → Build.X Z b j))
    (hdisj : (S : Set ι).Pairwise fun m₁ m₂ => Disjoint (g m₁) (g m₂))
    (hA : ∀ m ∈ S, A m ≤ prodMasterS Z hκ b I (g m) r) :
    (S.sup A).cap = ∑ m ∈ S, (A m).cap := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert m S hm ih =>
    rw [Finset.sup_insert, Finset.sum_insert hm]
    have hdisjS : (S : Set ι).Pairwise fun m₁ m₂ => Disjoint (g m₁) (g m₂) :=
      hdisj.mono (by simp)
    have hmS : Disjoint (g m) (S.sup g) :=
      strip_finset_sup_disjoint b S g (g m) fun a ha =>
        hdisj (Finset.mem_insert_self m S) (Finset.mem_insert_of_mem ha) (fun h => hm (h ▸ ha))
    have hAS : S.sup A ≤ prodMasterS Z hκ b I (S.sup g) r := by
      rw [prodMasterS_finset_sup]
      exact Finset.sup_mono_fun fun a ha => hA a (Finset.mem_insert_of_mem ha)
    rw [prodMasterS_cap_split Z hκ b I hmS (hA m (Finset.mem_insert_self m S)) hAS,
      ih hdisjS (fun a ha => hA a (Finset.mem_insert_of_mem ha))]

private lemma setIntegral_finset_union_disjoint {ι : Type*} (S : Finset ι)
    (D_k : ι → Band) (f : ℝ → ℝ)
    (hdisj : (S : Set ι).Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ))
    (hint : ∀ k ∈ S, IntegrableOn f (D_k k : Set ℝ) logHaar) :
    ∫ u in (⋃ k ∈ S, (D_k k : Set ℝ)), f u ∂logHaar =
      ∑ k ∈ S, ∫ u in (D_k k : Set ℝ), f u ∂logHaar := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    rw [Finset.sum_insert hk]
    have hunion : (⋃ a ∈ insert k S, (D_k a : Set ℝ)) =
        (D_k k : Set ℝ) ∪ (⋃ a ∈ S, (D_k a : Set ℝ)) := by
      ext u; simp
    rw [hunion]
    have hdisjS : (S : Set ι).Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ) :=
      hdisj.mono (by simp)
    have hdisj_k : Disjoint (D_k k : Set ℝ) (⋃ a ∈ S, (D_k a : Set ℝ)) :=
      Set.disjoint_iUnion₂_right.mpr fun a ha =>
        hdisj (Finset.mem_insert_self k S) (Finset.mem_insert_of_mem ha) (fun h => hk (h ▸ ha))
    have hmeasS : MeasurableSet (⋃ a ∈ S, (D_k a : Set ℝ)) :=
      MeasurableSet.biUnion S.countable_toSet fun a _ => (D_k a).measurableSet
    have hintS : IntegrableOn f (⋃ a ∈ S, (D_k a : Set ℝ)) logHaar :=
      integrableOn_finset_iUnion.mpr fun a ha => hint a (Finset.mem_insert_of_mem ha)
    rw [MeasureTheory.setIntegral_union hdisj_k hmeasS
      (hint k (Finset.mem_insert_self k S)) hintS,
      ih hdisjS (fun a ha => hint a (Finset.mem_insert_of_mem ha))]

private lemma truncColength_nonneg {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq v.resPrime K α r) (P : ℕ) (x : ℝ) (d : Fin r → ℝ) :
    0 ≤ truncColength req P x d := by
  unfold truncColength
  refine Real.sInf_nonneg ?_
  rintro w ⟨xv, hxv, z, _, _, _, rfl⟩
  exact truncColengthVal_nonneg req P hxv z

private lemma truncColength_le_totalOrder_mul_real {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq v.resPrime K α r) (P : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (d : Fin r → ℝ) :
    truncColength req P x d ≤ (totalOrder req : ℝ) * x := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let η : ℝ := ε / ((totalOrder req : ℝ) + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨zx, hzx, hx1, hx2⟩ := exists_valGroupV0_between (p := v.resPrime) hx (lt_add_of_pos_right x hη)
  let M : ℝ := max (max 0 x) (∑ j : Fin r, |d j|)
  have hM : 0 ≤ M := (le_max_left 0 x).trans (le_max_left _ _)
  obtain ⟨zM, hzM, hM1, _⟩ := exists_valGroupV0_between (p := v.resPrime) hM (lt_add_one M)
  have hmem : truncColengthVal req P hzx (fun _ => zM) ∈
      {w : ℝ | ∃ (xv : V0 v.resPrime) (hxv : xv ≠ 0) (z : Fin r → V0 v.resPrime) (_hz : ∀ j, z j ≠ 0),
        x ≤ (valDomainV0 v.resPrime).val xv ∧ (∀ j, d j ≤ (valDomainV0 v.resPrime).val (z j)) ∧
          w = truncColengthVal req P hxv z} := by
    refine ⟨zx, hzx, fun _ => zM, fun _ => hzM, hx1, fun j => ?_, rfl⟩
    have h1 : d j ≤ |d j| := le_abs_self (d j)
    have h2 : |d j| ≤ ∑ i : Fin r, |d i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (d i)) (Finset.mem_univ j)
    exact (h1.trans (h2.trans (le_max_right _ _))).trans hM1
  have hbdd : BddBelow {w : ℝ | ∃ (xv : V0 v.resPrime) (hxv : xv ≠ 0) (z : Fin r → V0 v.resPrime)
      (_hz : ∀ j, z j ≠ 0), x ≤ (valDomainV0 v.resPrime).val xv ∧
      (∀ j, d j ≤ (valDomainV0 v.resPrime).val (z j)) ∧ w = truncColengthVal req P hxv z} :=
    ⟨0, by rintro w ⟨xv, hxv, z, _, _, _, rfl⟩; exact truncColengthVal_nonneg req P hxv z⟩
  have h1 : truncColength req P x d ≤ truncColengthVal req P hzx (fun _ => zM) :=
    csInf_le hbdd hmem
  have h2 := truncColength_le_totalOrder_mul req P hzx (fun _ => zM)
  have h3 : (totalOrder req : ℝ) * (valDomainV0 v.resPrime).val zx ≤ (totalOrder req : ℝ) * x + ε := by
    have ha : (totalOrder req : ℝ) * ((valDomainV0 v.resPrime).val zx - x) ≤ (totalOrder req : ℝ) * η :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hb : (totalOrder req : ℝ) * η ≤ ε := by
      dsimp only [η]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (totalOrder req)]
    linarith
  linarith

lemma truncColength_integrableOn_band {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq v.resPrime K α r) (P : ℕ) (D : Band)
    {H : ℝ} (hH : 0 ≤ H) {w : Fin r → ℝ} (hw0 : ∀ j, 0 ≤ w j) (hwH : ∀ j, w j ≤ H) :
    IntegrableOn (fun u => truncColength req P (u * H) (fun j => u * w j) * u⁻¹) (D : Set ℝ) logHaar := by
  have hcont : ContinuousOn (fun u : ℝ => truncColength req P (u * H) (fun j => u * w j)) (D : Set ℝ) := by
    rw [Metric.continuousOn_iff]
    intro u hu ε hε
    refine ⟨ε / ((totalOrder req : ℝ) * H + 1), div_pos hε (by positivity), fun u' hu' hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hu_pos : 0 < u := D.mem_pos hu
    have hu'_pos : 0 < u' := D.mem_pos hu'
    have hlip := truncColength_lipschitz req P (mul_nonneg hu'_pos.le hH) (mul_nonneg hu_pos.le hH)
      (fun j => mul_nonneg hu'_pos.le (hw0 j)) (fun j => mul_nonneg hu_pos.le (hw0 j))
      (mul_nonneg (abs_nonneg (u' - u)) hH)
      (by rw [← sub_mul, abs_mul, abs_of_nonneg hH])
      (fun j => by
        rw [← sub_mul, abs_mul, abs_of_nonneg (hw0 j)]
        exact mul_le_mul_of_nonneg_left (hwH j) (abs_nonneg _))
    have hbound : (totalOrder req : ℝ) * (|u' - u| * H) < ε := by
      have h1 : |u' - u| * ((totalOrder req : ℝ) * H + 1) < ε :=
        (lt_div_iff₀ (by positivity)).mp hdist
      have h2 : 0 ≤ |u' - u| := abs_nonneg _
      nlinarith
    exact hlip.trans_lt hbound
  have hcont_mul : ContinuousOn (fun u : ℝ => truncColength req P (u * H) (fun j => u * w j) * u⁻¹)
      (D : Set ℝ) :=
    hcont.mul (continuousOn_inv₀.mono fun u hu => (D.mem_pos hu).ne')
  have hmeas : AEStronglyMeasurable (fun u : ℝ => truncColength req P (u * H) (fun j => u * w j) * u⁻¹)
      (logHaar.restrict (D : Set ℝ)) :=
    hcont_mul.aestronglyMeasurable D.measurableSet
  have hdom : IntegrableOn (fun u : ℝ => ((totalOrder req : ℝ) * D.hi * H) * u⁻¹) (D : Set ℝ) logHaar :=
    D.integrable_inv.const_mul ((totalOrder req : ℝ) * D.hi * H)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem D.measurableSet] with u hu
  have hu_pos : 0 < u := D.mem_pos hu
  rw [Real.norm_of_nonneg (mul_nonneg (truncColength_nonneg req P _ _) (inv_nonneg.mpr hu_pos.le))]
  have hle1 : truncColength req P (u * H) (fun j => u * w j) ≤ (totalOrder req : ℝ) * (u * H) :=
    truncColength_le_totalOrder_mul_real req P (mul_nonneg hu_pos.le hH) _
  have hle2 : (totalOrder req : ℝ) * (u * H) ≤ (totalOrder req : ℝ) * D.hi * H := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu.2.le hH) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (hle1.trans hle2) (inv_nonneg.mpr hu_pos.le)

set_option maxHeartbeats 600000 in
/-- **Rectangular piece conditional cost on the frame (`lem:B6cost` on one piece `D`)**:
exact real-depth capacity increment on `Fin r → Build.X Z b` for any band `D`, depth `H > 0`,
weights `0 ≤ w j ≤ H`, and `D.hi * H ≤ b.energy`. -/
theorem rect_condCost_frame (I : Sector) (D : Band)
    {α : Type*} [Fintype α] {r : ℕ} (req : LocalReq v.resPrime K α r) (P : ℕ)
    {H : ℝ} (hH : 0 < H) (w : Fin r → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hwH : ∀ j, w j ≤ H)
    (hle_H : D.hi * H ≤ b.energy)
    (hprec : ∀ a : α, 0 < req.order a →
      (req.slot a).1 ≤ b.shifts ∧ 2 * req.order a ≤ b.n ∧
      ∃ n : ℕ, req.order a + n - 1 ≤ b.n ∧
        (v.resPrime.val : ℝ) ^ (req.slot a).1 * (D.hi * H) ≤ (n : ℝ) * Real.log v.resPrime.val) :
    let G : BProbe Z.series I (fun j => Fin r → Build.X Z b j) :=
      Finset.univ.sup fun j : Fin r =>
        (Build.mainProbe Z hκ b I (Strip.rect b D (w j))).pull (fun _ => Pi.evalAddMonoidHom _ j)
    let J : BProbe Z.series I (fun j => Fin r → Build.X Z b j) :=
      (Finset.univ.filter fun a : α => 0 < req.order a).sup fun a =>
        ((buildFrame Z b hκ).jet I (req.slot a) (req.order a) (Strip.rect b D H)).pull
          (rowActS Z b ((req.scaleNat P).row a))
    (G ⊔ J).cap - G.cap =
      H * (totalOrder req : ℝ) * D.len -
        ∫ u in (D : Set ℝ), truncColength req P (u * H) (fun j => u * w j) * u⁻¹ ∂logHaar := by
  intro G J
  let LHS := (G ⊔ J).cap - G.cap
  let RHS := H * (totalOrder req : ℝ) * D.len -
    ∫ u in (D : Set ℝ), truncColength req P (u * H) (fun j => u * w j) * u⁻¹ ∂logHaar
  have hint_D : IntegrableOn (fun u => truncColength req P (u * H) (fun j => u * w j) * u⁻¹)
      (D : Set ℝ) logHaar :=
    truncColength_integrableOn_band req P D hH.le hw0 hwH
  -- For any `N ≥ 1` and `η > 0`, show `|LHS - RHS| ≤ C * ((D.hi - D.lo) / N * H + η)`.
  have happrox : ∀ (N : ℕ), 0 < N → ∀ (η : ℝ), 0 < η →
      |LHS - RHS| ≤
        (2 * (r : ℝ) * (b.n : ℝ) * (Module.finrank ℚ K : ℝ) + 3 * (totalOrder req : ℝ)) *
          D.width * (((D.hi - D.lo) / (N : ℝ)) * H + η) := by
    intro N hN η hη
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let Δ : ℝ := (D.hi - D.lo) / (N : ℝ)
    have hΔ_pos : 0 < Δ := div_pos (sub_pos.mpr D.lt) hN_pos
    let pt (m : ℕ) : ℝ := D.lo + (m : ℝ) * Δ
    have hpt_mono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → pt m₁ ≤ pt m₂ := fun m₁ m₂ h => by
      dsimp only [pt]; gcongr
    have hpt_lt : ∀ m : ℕ, pt m < pt (m + 1) := fun m => by
      dsimp only [pt]; push_cast; linarith
    have hpt_pos : ∀ m : ℕ, 0 < pt m := fun m =>
      lt_of_lt_of_le D.pos (by dsimp only [pt]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hΔ_pos.le])
    have hpt_0 : pt 0 = D.lo := by simp [pt]
    have hpt_N : pt N = D.hi := by
      dsimp only [pt, Δ]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring
    let Dm (m : Fin N) : Band := ⟨pt m.1, pt (m.1 + 1), hpt_pos m.1, hpt_lt m.1⟩
    have hDm_le : ∀ m : Fin N, Dm m ≤ D := fun m => by
      rw [Band.le_iff]
      exact ⟨by simpa [Dm, hpt_0] using hpt_mono 0 m.1 (Nat.zero_le _),
        by simpa [Dm, hpt_N] using hpt_mono (m.1 + 1) N m.2⟩
    have hDm_disj : Pairwise fun m₁ m₂ : Fin N => Disjoint (Dm m₁ : Set ℝ) (Dm m₂ : Set ℝ) := by
      intro m₁ m₂ hne
      rw [Set.disjoint_left]
      intro u hu₁ hu₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : pt (m₁.1 + 1) ≤ pt m₂.1 := hpt_mono (m₁.1 + 1) m₂.1 hlt
        exact not_lt.mpr (hle.trans hu₂.1) hu₁.2
      · have hle : pt (m₂.1 + 1) ≤ pt m₁.1 := hpt_mono (m₂.1 + 1) m₁.1 hgt
        exact not_lt.mpr (hle.trans hu₁.1) hu₂.2
    have hDm_union : (⋃ m ∈ (Finset.univ : Finset (Fin N)), (Dm m : Set ℝ)) = (D : Set ℝ) := by
      ext u
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
      constructor
      · rintro ⟨m, hm⟩; exact hDm_le m hm
      · intro hu
        have hnonneg : 0 ≤ (u - D.lo) / Δ := div_nonneg (sub_nonneg.mpr hu.1) hΔ_pos.le
        let k : ℕ := Nat.floor ((u - D.lo) / Δ)
        have hk_lt : k < N := by
          rw [Nat.floor_lt hnonneg, div_lt_iff₀ hΔ_pos]
          dsimp only [Δ]; rw [mul_div_cancel₀ _ hN_pos.ne']
          linarith [hu.2]
        refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
        · change pt k ≤ u
          have h1 : (k : ℝ) ≤ (u - D.lo) / Δ := Nat.floor_le hnonneg
          rw [le_div_iff₀ hΔ_pos] at h1
          dsimp only [pt]; linarith
        · change u < pt (k + 1)
          have h2 : (u - D.lo) / Δ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
          rw [div_lt_iff₀ hΔ_pos] at h2
          dsimp only [pt]; push_cast; linarith
    have hDm_sum_width : ∑ m : Fin N, (Dm m).width = D.width := by
      have htel : ∀ n : ℕ, ∑ m : Fin n, (1 / pt m.1 - 1 / pt (m.1 + 1)) = 1 / pt 0 - 1 / pt n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih]; ring
      simpa [Dm, Band.width, hpt_0, hpt_N] using htel N
    have hDm_sum_len : ∑ m : Fin N, (Dm m).len = D.len := by
      have htel : ∀ n : ℕ, ∑ m : Fin n, (Real.log (pt (m.1 + 1)) - Real.log (pt m.1)) =
          Real.log (pt n) - Real.log (pt 0) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih]; ring
      have h1 : ∑ m : Fin N, (Dm m).len = ∑ m : Fin N, (Real.log (pt (m.1 + 1)) - Real.log (pt m.1)) :=
        Finset.sum_congr rfl fun m _ => (Dm m).len_eq
      rw [h1, htel N, hpt_N, hpt_0, D.len_eq]
    -- Choose value-group approximations `z_w m j` and `z_H m` from below on each `Dm m`.
    have hex_zw : ∀ (m : Fin N) (j : Fin r), ∃ z : V0 v.resPrime, z ≠ 0 ∧
        (valDomainV0 v.resPrime).val z < (Dm m).lo * H ∧
        (valDomainV0 v.resPrime).val z ≤ (Dm m).lo * w j ∧
        (Dm m).lo * w j - η ≤ (valDomainV0 v.resPrime).val z := fun m j => by
      by_cases hsmall : (Dm m).lo * w j ≤ η
      · refine ⟨1, one_ne_zero, ?_, ?_, ?_⟩
        · rw [(valDomainV0 v.resPrime).val_one]; exact mul_pos (Dm m).pos hH
        · rw [(valDomainV0 v.resPrime).val_one]; exact mul_nonneg (Dm m).pos.le (hw0 j)
        · rw [(valDomainV0 v.resPrime).val_one]; linarith
      · push Not at hsmall
        obtain ⟨z, hz, h1, h2⟩ := exists_valGroupV0_between (p := v.resPrime)
          (sub_nonneg.mpr hsmall.le) (sub_lt_self ((Dm m).lo * w j) hη)
        refine ⟨z, hz, ?_, h2.le, h1⟩
        exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left (hwH j) (Dm m).pos.le)
    choose z_w hzw_ne hzw_ltH hzw_le hzw_ge using hex_zw
    have hex_zH : ∀ (m : Fin N), ∃ z : V0 v.resPrime, z ≠ 0 ∧
        (∀ j : Fin r, (valDomainV0 v.resPrime).val (z_w m j) ≤ (valDomainV0 v.resPrime).val z) ∧
        (valDomainV0 v.resPrime).val z ≤ (Dm m).lo * H ∧
        (Dm m).lo * H - η ≤ (valDomainV0 v.resPrime).val z := fun m => by
      let lo_H : ℝ := max (max 0 ((Dm m).lo * H - η))
        (if h : (Finset.univ : Finset (Fin r)).Nonempty then
          (Finset.univ : Finset (Fin r)).sup' h (fun j => (valDomainV0 v.resPrime).val (z_w m j))
        else 0)
      have hlo_nonneg : 0 ≤ lo_H := (le_max_left 0 _).trans (le_max_left _ _)
      have hlo_lt : lo_H < (Dm m).lo * H := by
        apply max_lt
        · exact max_lt (mul_pos (Dm m).pos hH) (sub_lt_self _ hη)
        · split_ifs with hne
          · rw [Finset.sup'_lt_iff]; exact fun j _ => hzw_ltH m j
          · exact mul_pos (Dm m).pos hH
      obtain ⟨z, hz, h1, h2⟩ := exists_valGroupV0_between (p := v.resPrime) hlo_nonneg hlo_lt
      refine ⟨z, hz, fun j => ?_, h2.le, ?_⟩
      · have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨j, Finset.mem_univ j⟩
        have hle_sup : (valDomainV0 v.resPrime).val (z_w m j) ≤
            (Finset.univ : Finset (Fin r)).sup' hne (fun i => (valDomainV0 v.resPrime).val (z_w m i)) :=
          Finset.le_sup' (f := fun i => (valDomainV0 v.resPrime).val (z_w m i)) (Finset.mem_univ j)
        have hle_lo : (valDomainV0 v.resPrime).val (z_w m j) ≤ lo_H := by
          dsimp only [lo_H]; rw [dite_eq_left_of_eq_true (eq_true hne)]; exact le_trans hle_sup (le_max_right _ _)
        exact hle_lo.trans h1
      · exact ((le_max_right 0 _).trans (le_max_left _ _)).trans h1
    choose z_H hzH_ne hzH_ge_w hzH_le hzH_ge using hex_zH
    have hzH_energy : ∀ m : Fin N, (valDomainV0 v.resPrime).val (z_H m) ≤ b.energy := fun m =>
      (hzH_le m).trans ((mul_le_mul_of_nonneg_right
        ((Dm m).lt.le.trans (Band.le_iff.mp (hDm_le m)).2) hH.le).trans hle_H)
    have hzw_energy : ∀ m j, (valDomainV0 v.resPrime).val (z_w m j) ≤ b.energy := fun m j =>
      (hzH_ge_w m j).trans (hzH_energy m)
    -- Strip monotonicity and disjointness on `Dm m`.
    have hrect_split : ∀ {t : ℝ}, 0 ≤ t → D.hi * t ≤ b.energy →
        Strip.rect b D t = Finset.univ.sup fun m : Fin N => Strip.rect b (Dm m) t := fun {t} ht hte => by
      have hdisj_rect : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).Pairwise fun m₁ m₂ =>
          Disjoint (Strip.rect b (Dm m₁) t) (Strip.rect b (Dm m₂) t) := fun m₁ _ m₂ _ hne =>
        ((Strip.le_rect ht).mp le_rfl).1.disjoint ((Strip.le_rect ht).mp le_rfl).1 (hDm_disj hne)
      refine Strip.ext_pos fun u hu => ?_
      rw [strip_finset_sup_apply_of_disjoint b Finset.univ _ hdisj_rect u]
      have hflatD : (Strip.rect b D t).Flat D t := Strip.rect_flat ht hte
      have hflatm : ∀ m : Fin N, (Strip.rect b (Dm m) t).Flat (Dm m) t := fun m =>
        Strip.rect_flat ht ((mul_le_mul_of_nonneg_right (Band.le_iff.mp (hDm_le m)).2 ht).trans hte)
      by_cases huD : u ∈ D
      · have huU : u ∈ ⋃ m ∈ (Finset.univ : Finset (Fin N)), (Dm m : Set ℝ) := hDm_union.symm ▸ huD
        obtain ⟨m₀, _, hm₀⟩ := Set.mem_iUnion₂.mp huU
        rw [hflatD.of_mem huD, Finset.sum_eq_single m₀]
        · exact ((hflatm m₀).of_mem hm₀).symm
        · intro m _ hmm₀
          have hnot : u ∉ Dm m := Set.disjoint_left.mp (hDm_disj hmm₀.symm) hm₀
          exact (hflatm m).onBand hnot
        · intro h; exact absurd (Finset.mem_univ m₀) h
      · rw [hflatD.onBand huD]
        symm
        refine Finset.sum_eq_zero fun m _ => (hflatm m).onBand fun hm => huD (hDm_le m hm)
    have hpiece_le_rect : ∀ (m : Fin N) {t : ℝ} (ht : 0 ≤ t) (hte : D.hi * t ≤ b.energy)
        {z : V0 v.resPrime} (hz_le : (valDomainV0 v.resPrime).val z ≤ (Dm m).lo * t)
        (hz_e : (valDomainV0 v.resPrime).val z ≤ b.energy),
        pieceStrip b (Dm m) z ≤ Strip.rect b (Dm m) t := fun m {t} ht hte {z} hz_le hz_e => by
      have hflatm : (Strip.rect b (Dm m) t).Flat (Dm m) t :=
        Strip.rect_flat ht ((mul_le_mul_of_nonneg_right (Band.le_iff.mp (hDm_le m)).2 ht).trans hte)
      refine Strip.le_of_pos fun u hu => ?_
      rw [pieceStrip_apply b hz_e hu]
      split_ifs with hmem
      · rw [hflatm.of_mem hmem, div_le_iff₀ hu, mul_comm t u]
        exact hz_le.trans (mul_le_mul_of_nonneg_right hmem.1 ht)
      · rw [hflatm.onBand hmem]
    have harea_gap : ∀ (m : Fin N) {t : ℝ} (ht : 0 ≤ t) (htH : t ≤ H) (hte : D.hi * t ≤ b.energy)
        {z : V0 v.resPrime} (hz_ge : (Dm m).lo * t - η ≤ (valDomainV0 v.resPrime).val z)
        (hz_e : (valDomainV0 v.resPrime).val z ≤ b.energy),
        (Strip.rect b (Dm m) t).area - (pieceStrip b (Dm m) z).area ≤
          (Δ * H + η) * (Dm m).width := fun m {t} ht htH hte {z} hz_ge hz_e => by
      have hflatm : (Strip.rect b (Dm m) t).Flat (Dm m) t :=
        Strip.rect_flat ht ((mul_le_mul_of_nonneg_right (Band.le_iff.mp (hDm_le m)).2 ht).trans hte)
      rw [hflatm.area, pieceStrip_area b hz_e]
      have hconst_int : IntegrableOn (fun _ : ℝ => t) (Dm m : Set ℝ) logHaar := by
        refine ((Dm m).integrable_inv.const_mul (|t| * (Dm m).hi)).mono' aestronglyMeasurable_const ?_
        filter_upwards [ae_restrict_mem (Dm m).measurableSet] with u hu
        have hu_pos : 0 < u := (Dm m).mem_pos hu
        rw [Real.norm_eq_abs, mul_assoc, ← div_eq_mul_inv]
        exact le_mul_of_one_le_right (abs_nonneg t) ((one_le_div hu_pos).mpr hu.2.le)
      have hlen_le : (Dm m).len * t - (Dm m).width * (valDomainV0 v.resPrime).val z =
          ∫ u in (Dm m : Set ℝ), (u * t - (valDomainV0 v.resPrime).val z) * u⁻¹ ∂logHaar := by
        have h2 : IntegrableOn (fun u : ℝ => (valDomainV0 v.resPrime).val z * u⁻¹) (Dm m : Set ℝ) logHaar :=
          (Dm m).integrable_inv.const_mul _
        have heq : Set.EqOn (fun u : ℝ => (u * t - (valDomainV0 v.resPrime).val z) * u⁻¹)
            (fun u : ℝ => t - (valDomainV0 v.resPrime).val z * u⁻¹) (Dm m : Set ℝ) := fun u hu => by
          dsimp only
          have hu_ne : u ≠ 0 := ((Dm m).mem_pos hu).ne'
          rw [sub_mul, mul_right_comm, mul_inv_cancel₀ hu_ne, one_mul]
        rw [setIntegral_congr_fun (Dm m).measurableSet heq,
          integral_sub hconst_int h2,
          setIntegral_const, (Dm m).logHaar_real, smul_eq_mul, integral_const_mul, (Dm m).integral_inv,
          mul_comm (Dm m).width]
      rw [mul_comm ((valDomainV0 v.resPrime).val z) (Dm m).width, hlen_le]
      have hdom : IntegrableOn (fun u : ℝ => (Δ * H + η) * u⁻¹) (Dm m : Set ℝ) logHaar :=
        (Dm m).integrable_inv.const_mul (Δ * H + η)
      have hsub_int : IntegrableOn (fun u : ℝ => (u * t - (valDomainV0 v.resPrime).val z) * u⁻¹)
          (Dm m : Set ℝ) logHaar := by
        have heq : Set.EqOn (fun u : ℝ => t - (valDomainV0 v.resPrime).val z * u⁻¹)
            (fun u : ℝ => (u * t - (valDomainV0 v.resPrime).val z) * u⁻¹) (Dm m : Set ℝ) := fun u hu => by
          dsimp only
          have hu_ne : u ≠ 0 := ((Dm m).mem_pos hu).ne'
          rw [sub_mul, mul_right_comm, mul_inv_cancel₀ hu_ne, one_mul]
        exact (hconst_int.sub ((Dm m).integrable_inv.const_mul _)).congr_fun heq (Dm m).measurableSet
      calc ∫ u in (Dm m : Set ℝ), (u * t - (valDomainV0 v.resPrime).val z) * u⁻¹ ∂logHaar
          ≤ ∫ u in (Dm m : Set ℝ), (Δ * H + η) * u⁻¹ ∂logHaar := by
            refine setIntegral_mono_on hsub_int hdom (Dm m).measurableSet fun u hu => ?_
            have hu_pos : 0 < u := (Dm m).mem_pos hu
            have hu_diff : u - (Dm m).lo ≤ Δ := by
              have hhi : (Dm m).hi - (Dm m).lo = Δ := by
                change pt (m.1 + 1) - pt m.1 = Δ; dsimp only [pt]; push_cast; ring
              linarith [hu.2]
            have hnum : u * t - (valDomainV0 v.resPrime).val z ≤ Δ * H + η := by
              have h1 : (u - (Dm m).lo) * t ≤ Δ * H :=
                mul_le_mul hu_diff htH ht hΔ_pos.le
              linarith
            exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hu_pos.le)
        _ = (Δ * H + η) * (Dm m).width := by rw [integral_const_mul, (Dm m).integral_inv]
    -- Build lower approximation probes `G_low` and `J_low`.
    let Gm (m : Fin N) : BProbe Z.series I (fun j => Fin r → Build.X Z b j) :=
      Finset.univ.sup fun j : Fin r =>
        (Build.mainProbe Z hκ b I (pieceStrip b (Dm m) (z_w m j))).pull (fun _ => Pi.evalAddMonoidHom _ j)
    let Jm (m : Fin N) : BProbe Z.series I (fun j => Fin r → Build.X Z b j) :=
      (Finset.univ.filter fun a : α => 0 < req.order a).sup fun a =>
        ((buildFrame Z b hκ).jet I (req.slot a) (req.order a) (pieceStrip b (Dm m) (z_H m))).pull
          (rowActS Z b ((req.scaleNat P).row a))
    let G_low := Finset.univ.sup Gm
    let J_low := Finset.univ.sup Jm
    have hGm_le_pm : ∀ m : Fin N, Gm m ≤ prodMasterS Z hκ b I (pieceStrip b (Dm m) (z_H m)) r := fun m => by
      refine Finset.sup_le fun j _ => ?_
      refine le_trans (pull_mono _ ((buildFrame Z b hκ).F_mono I ?_))
        (Finset.le_sup (f := fun a : Fin r =>
          (Build.mainProbe Z hκ b I (pieceStrip b (Dm m) (z_H m))).pull (fun _ => Pi.evalAddMonoidHom _ a))
          (Finset.mem_univ j))
      refine Strip.le_of_pos fun u hu => ?_
      rw [pieceStrip_apply b (hzw_energy m j) hu, pieceStrip_apply b (hzH_energy m) hu]
      split_ifs
      · exact div_le_div_of_nonneg_right (hzH_ge_w m j) hu.le
      · exact le_rfl
    have hJm_le_pm : ∀ m : Fin N, Jm m ≤ prodMasterS Z hκ b I (pieceStrip b (Dm m) (z_H m)) r := fun m => by
      refine Finset.sup_le fun a ha => ?_
      have hpos : 0 < req.order a := (Finset.mem_filter.mp ha).2
      have h1 : ((buildFrame Z b hκ).jet I (req.slot a) (req.order a) (pieceStrip b (Dm m) (z_H m))).pull
          (rowActS Z b ((req.scaleNat P).row a)) ≤
          ((buildFrame Z b hκ).F I (pieceStrip b (Dm m) (z_H m))).pull (rowActS Z b ((req.scaleNat P).row a)) :=
        pull_mono _ ((buildFrame Z b hκ).jet_le I _ _ _)
      refine h1.trans ?_
      -- `rowActS` is a sum of scalar multiplications of coordinate projections, bounded by `prodMasterS`.
      have hrow_le : ((buildFrame Z b hκ).F I (pieceStrip b (Dm m) (z_H m))).pull
          (rowActS Z b ((req.scaleNat P).row a)) ≤ prodMasterS Z hκ b I (pieceStrip b (Dm m) (z_H m)) r := by
        let M_row : Fin 1 → Fin r → SCoef v.resPrime K := fun _ j => (req.scaleNat P).row a j
        have hpm_le := pull_mono (matActS Z b M_row)
          (le_rfl : prodMasterS Z hκ b I (pieceStrip b (Dm m) (z_H m)) 1 ≤ _)
        have hst : (prodMasterS Z hκ b I (pieceStrip b (Dm m) (z_H m)) 1).pull (matActS Z b M_row) ≤
            prodMasterS Z hκ b I (pieceStrip b (Dm m) (z_H m)) r := by
          -- Directly from `Build.has_main_mul` and `World.has_sum` via `prodMasterS`.
          refine le_iff.mpr fun W x hx => ?_
          rw [has_pull]
          have h0 : W.Has (Probe.tap 0 : Probe Z.series I (fun i => Fin r → Build.X Z b i)) x :=
            hx.mono (prodMasterS Z hκ b I (pieceStrip b (Dm m) (z_H m)) r).floor
          refine ⟨h0, ?_⟩
          rw [prodMasterS, has_finset_sup_pull]
          refine ⟨tap_map h0 _, fun u _ => ?_⟩
          have hx_coord : ∀ j : Fin r,
              W.Has (Build.mainProbe Z hκ b I (pieceStrip b (Dm m) (z_H m))).raw (fun i ω => x i ω j) := fun j =>
            ((has_finset_sup_pull _ _ _).mp hx).2 j (Finset.mem_univ j)
          refine (World.has_sum (d := Finset.univ) fun j _ =>
            Build.has_main_mul (hx_coord j) (fun i => (coeffS Z b).rep (M_row 0 j) i)).congr
            (Eventually.of_forall fun i => funext fun ω => ?_)
          rw [Finset.sum_apply, Finset.sum_apply]
          change (∑ j : Fin r, (coeffS Z b).rep (M_row 0 j) i * x i ω j) =
            (matActS Z b M_row i (x i ω)) u
          rw [Fin.eq_zero u]
          simp only [matActS, AddMonoidHom.pi_apply, AddMonoidHom.finsetSum_apply,
            AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply]
          rfl
        have heq_row : ((buildFrame Z b hκ).F I (pieceStrip b (Dm m) (z_H m))).pull
            (rowActS Z b ((req.scaleNat P).row a)) =
            (prodMasterS Z hκ b I (pieceStrip b (Dm m) (z_H m)) 1).pull (matActS Z b M_row) := by
          unfold prodMasterS
          rw [Finset.univ_unique, Finset.sup_singleton, pull_pull]
          exact pull_congr _ (Eventually.of_forall fun _ _ => rfl)
        rw [heq_row]; exact hst
      exact hrow_le
    have hpiece_disj : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).Pairwise fun m₁ m₂ =>
        Disjoint (pieceStrip b (Dm m₁) (z_H m₁)) (pieceStrip b (Dm m₂) (z_H m₂)) := fun m₁ _ m₂ _ hne => by
      have hon : ∀ m : Fin N, (pieceStrip b (Dm m) (z_H m)).On (Dm m) := fun m =>
        Strip.on_of_pos fun u hu hnot => by rw [pieceStrip_apply b (hzH_energy m) hu, ite_eq_right hnot]
      exact (hon m₁).disjoint (hon m₂) (hDm_disj hne)
    -- Exact formula for `(G_low ⊔ J_low).cap - G_low.cap` via `prodMasterS_finset_cap_split` + `piece_condCost_frame`!
    have hlow_exact : (G_low ⊔ J_low).cap - G_low.cap =
        ∑ m : Fin N, (Dm m).width *
          ((totalOrder req : ℝ) * (valDomainV0 v.resPrime).val (z_H m) -
            truncColengthVal req P (hzH_ne m) (z_w m)) := by
      have hsup_eq : G_low ⊔ J_low = Finset.univ.sup fun m : Fin N => Gm m ⊔ Jm m := by
        apply le_antisymm
        · exact sup_le (Finset.sup_le fun m _ => le_sup_left.trans (Finset.le_sup (f := fun m => Gm m ⊔ Jm m) (Finset.mem_univ m)))
            (Finset.sup_le fun m _ => le_sup_right.trans (Finset.le_sup (f := fun m => Gm m ⊔ Jm m) (Finset.mem_univ m)))
        · exact Finset.sup_le fun m _ => sup_le
            ((Finset.le_sup (f := Gm) (Finset.mem_univ m)).trans le_sup_left)
            ((Finset.le_sup (f := Jm) (Finset.mem_univ m)).trans le_sup_right)
      rw [hsup_eq,
        prodMasterS_finset_cap_split Z hκ b I r Finset.univ (fun m => pieceStrip b (Dm m) (z_H m))
          (fun m => Gm m ⊔ Jm m) hpiece_disj (fun m _ => sup_le (hGm_le_pm m) (hJm_le_pm m)),
        prodMasterS_finset_cap_split Z hκ b I r Finset.univ (fun m => pieceStrip b (Dm m) (z_H m))
          Gm hpiece_disj (fun m _ => hGm_le_pm m),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      refine piece_condCost_frame Z hκ b I (Dm m) req P (z_H m) (hzH_ne m) (hzH_energy m)
        (z_w m) (hzw_ne m) (hzH_ge_w m) fun a ha => ?_
      obtain ⟨hs, hq, n, hn1, hn2⟩ := hprec a ha
      refine ⟨hs, hq, n, hn1, ?_⟩
      have hle_m : (valDomainV0 v.resPrime).val (z_H m) ≤ D.hi * H :=
        (hzH_le m).trans (mul_le_mul_of_nonneg_right
          ((Dm m).lt.le.trans (Band.le_iff.mp (hDm_le m)).2) hH.le)
      exact (mul_le_mul_of_nonneg_left hle_m (pow_nonneg (Nat.cast_nonneg _) _)).trans hn2
    -- Bound probe defects `G.defect G_low` and `J.defect J_low`!
    have hG_le : G_low ≤ G := by
      refine Finset.sup_le fun m _ => Finset.sup_le fun j _ => ?_
      refine le_trans (pull_mono _ ((buildFrame Z b hκ).F_mono I
        ((hpiece_le_rect m (hw0 j) ((mul_le_mul_of_nonneg_left (hwH j) D.hi_pos.le).trans hle_H)
          (hzw_le m j) (hzw_energy m j)).trans ?_)))
        (Finset.le_sup (f := fun a : Fin r =>
          (Build.mainProbe Z hκ b I (Strip.rect b D (w a))).pull (fun _ => Pi.evalAddMonoidHom _ a))
          (Finset.mem_univ j))
      rw [hrect_split (hw0 j) ((mul_le_mul_of_nonneg_left (hwH j) D.hi_pos.le).trans hle_H)]
      exact Finset.le_sup (f := fun m : Fin N => Strip.rect b (Dm m) (w j)) (Finset.mem_univ m)
    have hJ_le : J_low ≤ J := by
      refine Finset.sup_le fun m _ => Finset.sup_le fun a ha => ?_
      refine le_trans (pull_mono _ ((buildFrame Z b hκ).jet_mono I _ _
        ((hpiece_le_rect m hH.le hle_H (hzH_le m) (hzH_energy m)).trans ?_)))
        (Finset.le_sup (f := fun a =>
          ((buildFrame Z b hκ).jet I (req.slot a) (req.order a) (Strip.rect b D H)).pull
            (rowActS Z b ((req.scaleNat P).row a))) ha)
      rw [hrect_split hH.le hle_H]
      exact Finset.le_sup (f := fun m : Fin N => Strip.rect b (Dm m) H) (Finset.mem_univ m)
    have hG_def : G.defect G_low ≤ (r : ℝ) * (b.n : ℝ) * (Module.finrank ℚ K : ℝ) *
        D.width * (Δ * H + η) := by
      let evj (j : Fin r) : ∀ i, (Fin r → Build.X Z b i) →+ Build.X Z b i :=
        fun i => Pi.evalAddMonoidHom (fun _ : Fin r => Build.X Z b i) j
      have hG_low_swap : G_low = Finset.univ.sup fun j : Fin r =>
          (Build.mainProbe Z hκ b I (Finset.univ.sup fun m : Fin N => pieceStrip b (Dm m) (z_w m j))).pull
            (evj j) := by
        dsimp only [G_low, Gm, evj]
        simp_rw [mainProbe_finset_sup, pull_finset_sup]
        exact Finset.sup_comm _ _ _
      rw [hG_low_swap]
      refine (defect_finset_sup Finset.univ _ _).trans ?_
      have hterm : ∀ j : Fin r,
          ((Build.mainProbe Z hκ b I (Strip.rect b D (w j))).pull (evj j)).defect
            ((Build.mainProbe Z hκ b I (Finset.univ.sup fun m : Fin N => pieceStrip b (Dm m) (z_w m j))).pull
              (evj j)) ≤
          (b.n : ℝ) * (Module.finrank ℚ K : ℝ) * D.width * (Δ * H + η) := fun j => by
        refine (defect_pull_le (evj j) _ _).trans ?_
        have hsub_le : (Finset.univ.sup fun m : Fin N => pieceStrip b (Dm m) (z_w m j)) ≤ Strip.rect b D (w j) := by
          rw [hrect_split (hw0 j) ((mul_le_mul_of_nonneg_left (hwH j) D.hi_pos.le).trans hle_H)]
          exact Finset.sup_mono_fun fun m _ =>
            hpiece_le_rect m (hw0 j) ((mul_le_mul_of_nonneg_left (hwH j) D.hi_pos.le).trans hle_H)
              (hzw_le m j) (hzw_energy m j)
        have hmono : Build.mainProbe Z hκ b I (Finset.univ.sup fun m : Fin N => pieceStrip b (Dm m) (z_w m j)) ≤
            Build.mainProbe Z hκ b I (Strip.rect b D (w j)) := (buildFrame Z b hκ).F_mono I hsub_le
        rw [defect_of_ge hmono, Build.cap_main, Build.cap_main]
        have hdisj_w : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).Pairwise fun m₁ m₂ =>
            Disjoint (pieceStrip b (Dm m₁) (z_w m₁ j)) (pieceStrip b (Dm m₂) (z_w m₂ j)) :=
          fun m₁ _ m₂ _ hne =>
            (Strip.on_of_pos fun u hu hn => by rw [pieceStrip_apply b (hzw_energy m₁ j) hu, ite_eq_right hn]).disjoint
              (Strip.on_of_pos fun u hu hn => by rw [pieceStrip_apply b (hzw_energy m₂ j) hu, ite_eq_right hn])
              (hDm_disj hne)
        have hdisj_rw : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).Pairwise fun m₁ m₂ =>
            Disjoint (Strip.rect b (Dm m₁) (w j)) (Strip.rect b (Dm m₂) (w j)) :=
          fun m₁ _ m₂ _ hne =>
            ((Strip.le_rect (hw0 j)).mp le_rfl).1.disjoint ((Strip.le_rect (hw0 j)).mp le_rfl).1 (hDm_disj hne)
        rw [hrect_split (hw0 j) ((mul_le_mul_of_nonneg_left (hwH j) D.hi_pos.le).trans hle_H),
          strip_finset_sup_area_of_disjoint b Finset.univ _ hdisj_rw,
          strip_finset_sup_area_of_disjoint b Finset.univ _ hdisj_w]
        have hsum_gap : ∑ m : Fin N, (Strip.rect b (Dm m) (w j)).area -
            ∑ m : Fin N, (pieceStrip b (Dm m) (z_w m j)).area ≤ (Δ * H + η) * D.width := by
          rw [← Finset.sum_sub_distrib, ← hDm_sum_width, Finset.mul_sum]
          exact Finset.sum_le_sum fun m _ =>
            harea_gap m (hw0 j) (hwH j) ((mul_le_mul_of_nonneg_left (hwH j) D.hi_pos.le).trans hle_H)
              (hzw_ge m j) (hzw_energy m j)
        have hbn : (0 : ℝ) ≤ (b.n : ℝ) * (Module.finrank ℚ K : ℝ) := by positivity
        nlinarith
      calc ∑ j : Fin r, _ ≤ ∑ _j : Fin r, (b.n : ℝ) * (Module.finrank ℚ K : ℝ) * D.width * (Δ * H + η) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = (r : ℝ) * (b.n : ℝ) * (Module.finrank ℚ K : ℝ) * D.width * (Δ * H + η) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hJ_def : J.defect J_low ≤ (totalOrder req : ℝ) * D.width * (Δ * H + η) := by
      have hJ_low_swap : J_low = (Finset.univ.filter fun a : α => 0 < req.order a).sup fun a =>
          ((buildFrame Z b hκ).jet I (req.slot a) (req.order a)
            (Finset.univ.sup fun m : Fin N => pieceStrip b (Dm m) (z_H m))).pull
            (rowActS Z b ((req.scaleNat P).row a)) := by
        have hswap_a : ∀ a : α,
            ((buildFrame Z b hκ).jet I (req.slot a) (req.order a)
              (Finset.univ.sup fun m : Fin N => pieceStrip b (Dm m) (z_H m))).pull
              (rowActS Z b ((req.scaleNat P).row a)) =
            Finset.univ.sup fun m : Fin N =>
              ((buildFrame Z b hκ).jet I (req.slot a) (req.order a) (pieceStrip b (Dm m) (z_H m))).pull
                (rowActS Z b ((req.scaleNat P).row a)) := fun a =>
          (congrArg (fun Q : BProbe Z.series I (Build.X Z b) =>
              Q.pull (rowActS Z b ((req.scaleNat P).row a)))
            (jet_finset_sup Z hκ b I (req.slot a) (req.order a) Finset.univ
              (fun m : Fin N => pieceStrip b (Dm m) (z_H m)))).trans
            (pull_finset_sup (rowActS Z b ((req.scaleNat P).row a)) Finset.univ
              (fun m : Fin N => (buildFrame Z b hκ).jet I (req.slot a) (req.order a) (pieceStrip b (Dm m) (z_H m))))
        simp_rw [hswap_a]
        exact Finset.sup_comm _ _ _
      rw [hJ_low_swap]
      refine (defect_finset_sup (Finset.univ.filter fun a : α => 0 < req.order a) _ _).trans ?_
      have hterm : ∀ a ∈ Finset.univ.filter (fun a : α => 0 < req.order a),
          (((buildFrame Z b hκ).jet I (req.slot a) (req.order a) (Strip.rect b D H)).pull
              (rowActS Z b ((req.scaleNat P).row a))).defect
            (((buildFrame Z b hκ).jet I (req.slot a) (req.order a)
                (Finset.univ.sup fun m : Fin N => pieceStrip b (Dm m) (z_H m))).pull
              (rowActS Z b ((req.scaleNat P).row a))) ≤
          (req.order a : ℝ) * D.width * (Δ * H + η) := fun a ha => by
        have hpos : 0 < req.order a := (Finset.mem_filter.mp ha).2
        obtain ⟨hs, hq, _⟩ := hprec a hpos
        refine (defect_pull_le (rowActS Z b ((req.scaleNat P).row a)) _ _).trans ?_
        have hsub_le : (Finset.univ.sup fun m : Fin N => pieceStrip b (Dm m) (z_H m)) ≤ Strip.rect b D H := by
          rw [hrect_split hH.le hle_H]
          exact Finset.sup_mono_fun fun m _ => hpiece_le_rect m hH.le hle_H (hzH_le m) (hzH_energy m)
        have hmono : (buildFrame Z b hκ).jet I (req.slot a) (req.order a)
            (Finset.univ.sup fun m : Fin N => pieceStrip b (Dm m) (z_H m)) ≤
            (buildFrame Z b hκ).jet I (req.slot a) (req.order a) (Strip.rect b D H) :=
          (buildFrame Z b hκ).jet_mono I _ _ hsub_le
        have hdef_eq :
            ((buildFrame Z b hκ).jet I (req.slot a) (req.order a) (Strip.rect b D H)).defect
              ((buildFrame Z b hκ).jet I (req.slot a) (req.order a)
                (Finset.univ.sup fun m : Fin N => pieceStrip b (Dm m) (z_H m))) =
            ((req.order a : ℝ) * (Strip.rect b D H).area) -
              ((req.order a : ℝ) * (Finset.univ.sup fun m : Fin N => pieceStrip b (Dm m) (z_H m)).area) := by
          rw [defect_of_ge hmono,
            cap_jet' (buildFrame Z b hκ) I hs hq, cap_jet' (buildFrame Z b hκ) I hs hq]
        refine hdef_eq.trans_le ?_
        have hdisj_rH : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).Pairwise fun m₁ m₂ =>
            Disjoint (Strip.rect b (Dm m₁) H) (Strip.rect b (Dm m₂) H) :=
          fun m₁ _ m₂ _ hne =>
            ((Strip.le_rect hH.le).mp le_rfl).1.disjoint ((Strip.le_rect hH.le).mp le_rfl).1 (hDm_disj hne)
        rw [hrect_split hH.le hle_H,
          strip_finset_sup_area_of_disjoint b Finset.univ _ hdisj_rH,
          strip_finset_sup_area_of_disjoint b Finset.univ _ hpiece_disj]
        have hsum_gap : ∑ m : Fin N, (Strip.rect b (Dm m) H).area -
            ∑ m : Fin N, (pieceStrip b (Dm m) (z_H m)).area ≤ (Δ * H + η) * D.width := by
          rw [← Finset.sum_sub_distrib, ← hDm_sum_width, Finset.mul_sum]
          exact Finset.sum_le_sum fun m _ => harea_gap m hH.le le_rfl hle_H (hzH_ge m) (hzH_energy m)
        nlinarith [Nat.cast_nonneg (α := ℝ) (req.order a)]
      have hsum_ord : ∑ a ∈ Finset.univ.filter (fun a : α => 0 < req.order a), (req.order a : ℝ) =
          (totalOrder req : ℝ) := by
        unfold totalOrder; push_cast
        refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ hna => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hna
        simp [hna]
      calc ∑ a ∈ Finset.univ.filter (fun a : α => 0 < req.order a), _
          ≤ ∑ a ∈ Finset.univ.filter (fun a : α => 0 < req.order a),
              (req.order a : ℝ) * D.width * (Δ * H + η) := Finset.sum_le_sum hterm
        _ = (∑ a ∈ Finset.univ.filter (fun a : α => 0 < req.order a), (req.order a : ℝ)) *
              (D.width * (Δ * H + η)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = (totalOrder req : ℝ) * D.width * (Δ * H + η) := by rw [hsum_ord]; ring
    -- Probe side error: `|LHS - ((G_low ⊔ J_low).cap - G_low.cap)| ≤ 2 * G.defect G_low + J.defect J_low`.
    have hprobe_err : |LHS - ((G_low ⊔ J_low).cap - G_low.cap)| ≤
        2 * G.defect G_low + J.defect J_low := by
      have h1 : 0 ≤ (G ⊔ J).cap - (G_low ⊔ J_low).cap :=
        sub_nonneg.mpr (cap_mono (sup_le_sup hG_le hJ_le))
      have h2 : (G ⊔ J).cap - (G_low ⊔ J_low).cap ≤ G.defect G_low + J.defect J_low := by
        rw [← defect_of_ge (sup_le_sup hG_le hJ_le)]
        exact defect_sup
      have h3 : 0 ≤ G.cap - G_low.cap := sub_nonneg.mpr (cap_mono hG_le)
      have h4 : G.cap - G_low.cap = G.defect G_low := (defect_of_ge hG_le).symm
      rw [abs_le]
      dsimp only [LHS]
      constructor <;> linarith
    -- Algebraic Riemann sum error: `|((G_low ⊔ J_low).cap - G_low.cap) - RHS| ≤ 2 * totalOrder req * D.width * (Δ * H + η)`.
    have halg_err : |((G_low ⊔ J_low).cap - G_low.cap) - RHS| ≤
        2 * (totalOrder req : ℝ) * D.width * (Δ * H + η) := by
      rw [hlow_exact]
      have hint_split : ∫ u in (D : Set ℝ), truncColength req P (u * H) (fun j => u * w j) * u⁻¹ ∂logHaar =
          ∑ m : Fin N, ∫ u in (Dm m : Set ℝ), truncColength req P (u * H) (fun j => u * w j) * u⁻¹ ∂logHaar := by
        rw [← hDm_union]
        exact setIntegral_finset_union_disjoint Finset.univ Dm _
          (fun m₁ _ m₂ _ hne => hDm_disj hne) (fun m _ => hint_D.mono_set (hDm_le m))
      have hRHS_split : RHS = ∑ m : Fin N, (H * (totalOrder req : ℝ) * (Dm m).len -
          ∫ u in (Dm m : Set ℝ), truncColength req P (u * H) (fun j => u * w j) * u⁻¹ ∂logHaar) := by
        dsimp only [RHS]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hDm_sum_len, hint_split]
      rw [hRHS_split, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← hDm_sum_width]
      have hrhs_sum : 2 * (totalOrder req : ℝ) * (∑ m : Fin N, (Dm m).width) * (Δ * H + η) =
          ∑ m : Fin N, 2 * (totalOrder req : ℝ) * (Dm m).width * (Δ * H + η) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hrhs_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      have hterm1 : |((Dm m).width * ((totalOrder req : ℝ) * (valDomainV0 v.resPrime).val (z_H m))) -
          H * (totalOrder req : ℝ) * (Dm m).len| ≤ (totalOrder req : ℝ) * (Dm m).width * (Δ * H + η) := by
        have hgap := harea_gap m hH.le le_rfl hle_H (hzH_ge m) (hzH_energy m)
        have hle0 : (pieceStrip b (Dm m) (z_H m)).area ≤ (Strip.rect b (Dm m) H).area := by
          have hs := hpiece_le_rect m hH.le hle_H (hzH_le m) (hzH_energy m)
          exact integral_mono (pieceStrip b (Dm m) (z_H m)).integral (Strip.rect b (Dm m) H).integral hs
        have hflatm : (Strip.rect b (Dm m) H).Flat (Dm m) H :=
          Strip.rect_flat hH.le ((mul_le_mul_of_nonneg_right (Band.le_iff.mp (hDm_le m)).2 hH.le).trans hle_H)
        rw [hflatm.area, pieceStrip_area b (hzH_energy m)] at hgap hle0
        rw [abs_le]
        have htot : (0 : ℝ) ≤ (totalOrder req : ℝ) := Nat.cast_nonneg _
        constructor <;> nlinarith
      have hterm2 : |∫ u in (Dm m : Set ℝ), truncColength req P (u * H) (fun j => u * w j) * u⁻¹ ∂logHaar -
          (Dm m).width * truncColengthVal req P (hzH_ne m) (z_w m)| ≤
          (totalOrder req : ℝ) * (Dm m).width * (Δ * H + η) := by
        have hconst : (Dm m).width * truncColengthVal req P (hzH_ne m) (z_w m) =
            ∫ u in (Dm m : Set ℝ), truncColengthVal req P (hzH_ne m) (z_w m) * u⁻¹ ∂logHaar := by
          rw [integral_const_mul, (Dm m).integral_inv, mul_comm]
        rw [hconst, ← integral_sub (hint_D.mono_set (hDm_le m)) ((Dm m).integrable_inv.const_mul _),
          ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hdom : IntegrableOn (fun u : ℝ => ((totalOrder req : ℝ) * (Δ * H + η)) * u⁻¹) (Dm m : Set ℝ) logHaar :=
          (Dm m).integrable_inv.const_mul _
        have hnorm_int : IntegrableOn (fun u : ℝ => ‖truncColength req P (u * H) (fun j => u * w j) * u⁻¹ -
            truncColengthVal req P (hzH_ne m) (z_w m) * u⁻¹‖) (Dm m : Set ℝ) logHaar :=
          ((hint_D.mono_set (hDm_le m)).sub ((Dm m).integrable_inv.const_mul _)).norm
        calc ∫ u in (Dm m : Set ℝ), ‖truncColength req P (u * H) (fun j => u * w j) * u⁻¹ -
              truncColengthVal req P (hzH_ne m) (z_w m) * u⁻¹‖ ∂logHaar
            ≤ ∫ u in (Dm m : Set ℝ), ((totalOrder req : ℝ) * (Δ * H + η)) * u⁻¹ ∂logHaar := by
              refine setIntegral_mono_on hnorm_int hdom (Dm m).measurableSet fun u hu => ?_
              have hu_pos : 0 < u := (Dm m).mem_pos hu
              rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hu_pos)]
              refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hu_pos.le)
              rw [← truncColength_val req P (hzH_ne m) (z_w m) (hzw_ne m)]
              have hu_diff : u - (Dm m).lo ≤ Δ := by
                have hhi : (Dm m).hi - (Dm m).lo = Δ := by
                  change pt (m.1 + 1) - pt m.1 = Δ; dsimp only [pt]; push_cast; ring
                linarith [hu.2]
              refine truncColength_lipschitz req P (mul_nonneg hu_pos.le hH.le)
                ((valDomainV0 v.resPrime).val_nonneg _)
                (fun j => mul_nonneg hu_pos.le (hw0 j)) (fun j => (valDomainV0 v.resPrime).val_nonneg _)
                (by positivity) ?_ fun j => ?_
              · rw [abs_le]
                have h1 : (Dm m).lo * H ≤ u * H := mul_le_mul_of_nonneg_right hu.1 hH.le
                have h2 : u * H - (Dm m).lo * H ≤ Δ * H := by
                  rw [← sub_mul]; exact mul_le_mul_of_nonneg_right hu_diff hH.le
                constructor <;> linarith [hzH_le m, hzH_ge m]
              · rw [abs_le]
                have h1 : (Dm m).lo * w j ≤ u * w j := mul_le_mul_of_nonneg_right hu.1 (hw0 j)
                have h2 : u * w j - (Dm m).lo * w j ≤ Δ * H := by
                  rw [← sub_mul]; exact mul_le_mul hu_diff (hwH j) (hw0 j) hΔ_pos.le
                constructor <;> linarith [hzw_le m j, hzw_ge m j]
          _ = (totalOrder req : ℝ) * (Dm m).width * (Δ * H + η) := by
              rw [integral_const_mul, (Dm m).integral_inv]; ring
      have hrearr : (Dm m).width * ((totalOrder req : ℝ) * (valDomainV0 v.resPrime).val (z_H m) -
            truncColengthVal req P (hzH_ne m) (z_w m)) -
          (H * (totalOrder req : ℝ) * (Dm m).len -
            ∫ u in (Dm m : Set ℝ), truncColength req P (u * H) (fun j => u * w j) * u⁻¹ ∂logHaar) =
          ((Dm m).width * ((totalOrder req : ℝ) * (valDomainV0 v.resPrime).val (z_H m)) -
            H * (totalOrder req : ℝ) * (Dm m).len) +
          (∫ u in (Dm m : Set ℝ), truncColength req P (u * H) (fun j => u * w j) * u⁻¹ ∂logHaar -
            (Dm m).width * truncColengthVal req P (hzH_ne m) (z_w m)) := by ring
      rw [hrearr]
      exact (abs_add_le _ _).trans (by linarith)
    calc |LHS - RHS|
        = |(LHS - ((G_low ⊔ J_low).cap - G_low.cap)) + (((G_low ⊔ J_low).cap - G_low.cap) - RHS)| := by ring_nf
      _ ≤ |LHS - ((G_low ⊔ J_low).cap - G_low.cap)| + |((G_low ⊔ J_low).cap - G_low.cap) - RHS| := abs_add_le _ _
      _ ≤ (2 * G.defect G_low + J.defect J_low) +
          2 * (totalOrder req : ℝ) * D.width * (Δ * H + η) := add_le_add hprobe_err halg_err
      _ ≤ (2 * (r : ℝ) * (b.n : ℝ) * (Module.finrank ℚ K : ℝ) + 3 * (totalOrder req : ℝ)) *
          D.width * (Δ * H + η) := by linarith
  -- Conclude `LHS = RHS` by letting `N → ∞` and `η → 0`.
  by_contra hne
  have hpos : 0 < |LHS - RHS| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let C : ℝ := (2 * (r : ℝ) * (b.n : ℝ) * (Module.finrank ℚ K : ℝ) + 3 * (totalOrder req : ℝ)) * D.width + 1
  have hC : 0 < C := by
    have : 0 ≤ (2 * (r : ℝ) * (b.n : ℝ) * (Module.finrank ℚ K : ℝ) + 3 * (totalOrder req : ℝ)) * D.width := by
      have hw := D.width_pos.le; positivity
    linarith
  let η : ℝ := |LHS - RHS| / (3 * C)
  have hη : 0 < η := div_pos hpos (by positivity)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((D.hi - D.lo) * H / η)
  have hN_pos : 0 < N := by
    have h1 : 0 < (D.hi - D.lo) * H / η := div_pos (mul_pos (sub_pos.mpr D.lt) hH) hη
    exact Nat.cast_pos (α := ℝ).mp (h1.trans hN_gt)
  have hterm : ((D.hi - D.lo) / (N : ℝ)) * H < η := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have := (div_lt_iff₀ hη).mp hN_gt
    linarith
  have hbd := happrox N hN_pos η hη
  have hleC : (2 * (r : ℝ) * (b.n : ℝ) * (Module.finrank ℚ K : ℝ) + 3 * (totalOrder req : ℝ)) * D.width ≤ C := by
    dsimp only [C]; linarith
  have hsum_lt : ((D.hi - D.lo) / (N : ℝ)) * H + η < 2 * η := by linarith
  have hfinal : |LHS - RHS| < C * (2 * η) :=
    hbd.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hleC (by have := sub_pos.mpr D.lt; positivity))
      (mul_lt_mul_of_pos_left hsum_lt hC))
  have h2C : C * (2 * η) = 2 / 3 * |LHS - RHS| := by
    dsimp only [η]; field_simp [hC.ne']
  linarith

/-! ### 2.2 Product Capacity & Literal Interval Isomorphism -/

/-- Exact capacity of a coordinate-wise product probe `Finset.univ.sup (fun a => (P a).pull (eval a))`. -/
lemma cap_pi_sup {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {α : Type} [Fintype α] {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    (P : α → BProbe L I Y) :
    (Finset.univ.sup fun a : α => (P a).pull (fun i => Pi.evalAddMonoidHom (fun _ : α => Y i) a)).cap =
      ∑ a : α, (P a).cap := by
  let Q : BProbe L I (fun i => α → Y i) :=
    Finset.univ.sup fun a : α => (P a).pull (fun i => Pi.evalAddMonoidHom (fun _ : α => Y i) a)
  let R : Probe L I (fun i => α → Y i) := Probe.pi (fun a : α => (P a).raw)
  have hhas : ∀ (W : World L) (x : W.Val (fun i => α → Y i)),
      W.Has Q.raw x ↔
        W.Has (Probe.tap 0 : Probe L I (fun i => α → Y i)) x ∧
        ∀ a : α, W.Has (P a).raw (fun i ω => x i ω a) := by
    intro W x
    have hgen : ∀ S : Finset α,
        W.Has (S.sup fun a : α => (P a).pull (fun i => Pi.evalAddMonoidHom (fun _ : α => Y i) a)).raw x ↔
        W.Has (Probe.tap 0 : Probe L I (fun i => α → Y i)) x ∧
        ∀ a ∈ S, W.Has (P a).raw (fun i ω => x i ω a) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [raw_bot]
      | insert a S _ ih =>
        rw [Finset.sup_insert, raw_sup, World.has_sup, ih, has_pull, Finset.forall_mem_insert]
        tauto
    simpa [Q] using hgen Finset.univ
  have hraw : Q.raw = R := by
    apply le_antisymm <;> refine Probe.le_iff.mpr fun W x hx => ?_
    · rw [hhas]
      have hpi := World.has_pi.mp hx
      exact ⟨World.has_tap.mpr ⟨hx.typed, World.at_pi.mpr fun a =>
        (World.has_tap.mp ((hpi a).mono (P a).floor)).2⟩, fun a => hpi a⟩
    · rw [World.has_pi]; intro a; exact ((hhas W x).mp hx).2 a
  apply scale_inj u I
  rw [scale_cap, hraw, Probe.len_pi, map_sum]
  simp only [scale_cap]

/-- Coordinate-wise literal inclusion `(Fin r → ModO K (p^{b.n})) →+ (Fin r → Build.X Z b j)`. -/
def litTuple (r : ℕ) (j : Z.ι) :
    (Fin r → ModO K (v.resPrime.val ^ b.n)) →+ (Fin r → Build.X Z b j) :=
  AddMonoidHom.pi fun a => (Build.lit Z b j).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ a)

lemma cap_litTuple_prodMasterS (I : Sector) {g : Strip b} (hg : g.Simple) (r : ℕ) :
    ((prodMasterS Z hκ b I g r).pull (litTuple Z b r)).cap = (prodMasterS Z hκ b I g r).cap := by
  have hpull : (prodMasterS Z hκ b I g r).pull (litTuple Z b r) =
      Finset.univ.sup fun a : Fin r =>
        ((Build.mainProbe Z hκ b I g).pull (fun j => (Build.lit Z b j).toAddMonoidHom)).pull
          (fun _ => Pi.evalAddMonoidHom _ a) := by
    unfold prodMasterS
    rw [pull_finset_sup]
    refine Finset.sup_congr rfl fun a _ => ?_
    rw [pull_pull, pull_pull]
    exact pull_congr _ (Eventually.of_forall fun _ _ => rfl)
  rw [hpull, cap_pi_sup, prodMasterS, cap_pi_sup]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact (buildFrame Z b hκ).cap_lit_F I hg

/-- Literal pull preserves exact capacities on `[⊥, prodMasterS Z hκ b I g r]` for `g.Simple`. -/
theorem litTuple_preserves_cap (I : Sector) {g : Strip b} (hg : g.Simple) {r : ℕ}
    {A : BProbe Z.series I (fun j => Fin r → Build.X Z b j)}
    (hA : A ≤ prodMasterS Z hκ b I g r) :
    (A.pull (litTuple Z b r)).cap = A.cap :=
  cap_pull_sub (litTuple Z b r) hA (cap_litTuple_prodMasterS Z hκ b I hg r)

/-- Literal pull preserves meets on `[⊥, prodMasterS Z hκ b I g r]` for `g.Simple`. -/
theorem litTuple_preserves_inf (I : Sector) {g : Strip b} (hg : g.Simple) {r : ℕ}
    {A B : BProbe Z.series I (fun j => Fin r → Build.X Z b j)}
    (hA : A ≤ prodMasterS Z hκ b I g r) (hB : B ≤ prodMasterS Z hκ b I g r) :
    (A ⊓ B).pull (litTuple Z b r) = A.pull (litTuple Z b r) ⊓ B.pull (litTuple Z b r) := by
  refine eq_of_cap_le (le_inf (pull_mono _ inf_le_left) (pull_mono _ inf_le_right)) ?_
  have h1 := cap_modular A B
  have h2 := cap_modular (A.pull (litTuple Z b r)) (B.pull (litTuple Z b r))
  rw [litTuple_preserves_cap Z hκ b I hg (inf_le_left.trans hA)]
  rw [← pull_sup, litTuple_preserves_cap Z hκ b I hg (sup_le hA hB),
    litTuple_preserves_cap Z hκ b I hg hA,
    litTuple_preserves_cap Z hκ b I hg hB] at h2
  linarith

/-- Literal pull reflects order on `[⊥, prodMasterS Z hκ b I g r]` for `g.Simple`. -/
theorem litTuple_le_iff (I : Sector) {g : Strip b} (hg : g.Simple) {r : ℕ}
    {A B : BProbe Z.series I (fun j => Fin r → Build.X Z b j)}
    (hA : A ≤ prodMasterS Z hκ b I g r) (hB : B ≤ prodMasterS Z hκ b I g r) :
    A.pull (litTuple Z b r) ≤ B.pull (litTuple Z b r) ↔ A ≤ B := by
  constructor
  · intro hle
    have hcap : (A ⊔ B).cap = B.cap := by
      rw [← litTuple_preserves_cap Z hκ b I hg (sup_le hA hB), pull_sup,
        sup_eq_right.mpr hle, litTuple_preserves_cap Z hκ b I hg hB]
    have hsup : B = A ⊔ B := eq_of_cap_le le_sup_right hcap.le
    exact sup_eq_right.mp hsup.symm
  · exact pull_mono _

/-! ### 2.3 Integral Linear Forms on `ModO K m` and `lem:B6cost` -/

/-- Integral linear form `x ↦ ∑ j, modO m (row j) * x j` on `Fin r → ModO K m`. -/
def rowModO {r m : ℕ} (row : Fin r → 𝓞 K) : (Fin r → ModO K m) →+ ModO K m where
  toFun x := ∑ j : Fin r, modO m (row j) * x j
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Integral matrix action `x ↦ fun i => ∑ j, modO m (M i j) * x j` on `Fin r → ModO K m`. -/
def matModO {r₁ r₂ m : ℕ} (M : Matrix (Fin r₁) (Fin r₂) (𝓞 K)) :
    (Fin r₂ → ModO K m) →+ (Fin r₁ → ModO K m) :=
  AddMonoidHom.pi fun i => rowModO (M i)

/-- Coordinate-wise multiplication by `P : ℕ` on `α → ModO K m`. -/
def mulTuple {α : Type*} {m : ℕ} (P : ℕ) (_ : Z.ι) : (α → ModO K m) →+ (α → ModO K m) :=
  AddMonoidHom.pi fun a => (mulBy (P : 𝓞 K) ()).comp (Pi.evalAddMonoidHom _ a)

omit [NumberField K] [IsGalois ℚ K] in
lemma matModO_mul {r₁ r₂ r₃ m : ℕ} (A : Matrix (Fin r₁) (Fin r₂) (𝓞 K))
    (B : Matrix (Fin r₂) (Fin r₃) (𝓞 K)) (x : Fin r₃ → ModO K m) :
    matModO A (matModO B x) = matModO (A * B) x := by
  ext i
  change ∑ k : Fin r₂, modO m (A i k) * (∑ j : Fin r₃, modO m (B k j) * x j) =
    ∑ j : Fin r₃, modO m (∑ k : Fin r₂, A i k * B k j) * x j
  simp only [Finset.mul_sum, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

omit [NumberField K] [IsGalois ℚ K] in
lemma matModO_one {r m : ℕ} (x : Fin r → ModO K m) :
    matModO (1 : Matrix (Fin r) (Fin r) (𝓞 K)) x = x := by
  ext i
  change ∑ j : Fin r, modO m ((1 : Matrix (Fin r) (Fin r) (𝓞 K)) i j) * x j = x i
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply_eq]
  · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

omit [NumberField K] [IsGalois ℚ K] in
lemma matModO_bijective {r m : ℕ} (F Finv : Matrix (Fin r) (Fin r) (𝓞 K))
    (h1 : F * Finv = 1) (h2 : Finv * F = 1) :
    Function.Bijective (matModO (K := K) (m := m) F) :=
  Function.bijective_iff_has_inverse.mpr ⟨matModO Finv,
    fun x => by rw [matModO_mul, h2, matModO_one],
    fun x => by rw [matModO_mul, h1, matModO_one]⟩

lemma litTuple_rowActS_eq (I : Sector) {r : ℕ} (τ : AlignedSlot v.resPrime K) (q : ℕ)
    (g : Strip b) (rowInt : Fin r → 𝓞 K) (P : ℕ) :
    (((buildFrame Z b hκ).jet I τ q g).pull
        (rowActS Z b (fun j => (P : SCoef v.resPrime K) * (fontaineModel v.resPrime).const K (rowInt j)))).pull
        (litTuple Z b r) =
      ((((buildFrame Z b hκ).jet I τ q g).pull (fun j => (Build.lit Z b j).toAddMonoidHom)).pull
        (fun _ => rowModO rowInt)).pull (mulTuple Z P) := by
  let J0 := (buildFrame Z b hκ).jet I τ q g
  have h1 : (J0.pull (rowActS Z b (fun j => (P : SCoef v.resPrime K) * (fontaineModel v.resPrime).const K (rowInt j)))).pull
      (litTuple Z b r) =
      J0.pull (fun i => (rowActS Z b (fun j => (P : SCoef v.resPrime K) * (fontaineModel v.resPrime).const K (rowInt j)) i).comp
        (litTuple Z b r i)) :=
    pull_pull J0 _ _
  have h2 : ((J0.pull (fun j => (Build.lit Z b j).toAddMonoidHom)).pull (fun _ => rowModO rowInt)).pull (mulTuple Z P) =
      J0.pull (fun i => ((Build.lit Z b i).toAddMonoidHom.comp (rowModO rowInt)).comp (mulTuple Z P i)) :=
    (congrArg (fun Q => Q.pull (mulTuple Z P))
      (pull_pull J0 (fun j => (Build.lit Z b j).toAddMonoidHom) (fun _ => rowModO rowInt))).trans
      (pull_pull J0 _ (mulTuple Z P))
  change (J0.pull _).pull _ = ((J0.pull _).pull _).pull _
  rw [h1, h2]
  refine pull_congr J0 ?_
  have hcompat : ∀ j : Fin r, ∀ᶠ i in Z.U,
      (coeffS Z b).rep ((P : SCoef v.resPrime K) * (fontaineModel v.resPrime).const K (rowInt j)) i =
        Build.lit Z b i (modO _ ((P : 𝓞 K) * rowInt j)) := fun j => by
    have heq : (P : SCoef v.resPrime K) * (fontaineModel v.resPrime).const K (rowInt j) =
        (fontaineModel v.resPrime).const K ((P : 𝓞 K) * rowInt j) := by
      rw [map_mul, map_natCast]
    rw [heq]
    exact (buildFrame Z b hκ).compatible ((P : 𝓞 K) * rowInt j)
  filter_upwards [Filter.eventually_all.mpr hcompat] with i hi x
  have hlhs : ((rowActS Z b (fun j => (P : SCoef v.resPrime K) * (fontaineModel v.resPrime).const K (rowInt j)) i).comp
      (litTuple Z b r i)) x =
      ∑ j : Fin r, (coeffS Z b).rep ((P : SCoef v.resPrime K) * (fontaineModel v.resPrime).const K (rowInt j)) i *
        Build.lit Z b i (x j) := by
    simp only [AddMonoidHom.comp_apply, rowActS, AddMonoidHom.finsetSum_apply,
      Pi.evalAddMonoidHom_apply, litTuple, AddMonoidHom.pi_apply]
    rfl
  have hrhs : (((Build.lit Z b i).toAddMonoidHom.comp (rowModO rowInt)).comp (mulTuple Z P i)) x =
      Build.lit Z b i (∑ j : Fin r, modO _ (rowInt j) * (modO _ (P : 𝓞 K) * x j)) := rfl
  refine hlhs.trans (Eq.trans ?_ hrhs.symm)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hi j, ← map_mul (Build.lit Z b i), map_mul (modO (v.resPrime.val ^ b.n)) (P : 𝓞 K) (rowInt j)]
  congr 1; ring

/-- **Lemma `lem:B6cost` (standard coordinates `F_v = 1`, `eq:B6cost`)**:
exact finite-depth conditional cost on `Fin r → ModO K (p^{b.n})` for any partition `D_k` of a
fundamental period `D₀`, arbitrary integral request lists `req_k`, `H > 0`, and `0 ≤ w j ≤ H`. -/
theorem lem_B6cost_std (I : Sector)
    {D₀ : Band} (hD₀ : Period v.resPrime D₀)
    {ι_p : Type*} [Fintype ι_p] (D_k : ι_p → Band)
    (hD_disj : Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ))
    (hD_union : (⋃ k ∈ (Finset.univ : Finset ι_p), (D_k k : Set ℝ)) = (D₀ : Set ℝ))
    {α_k : ι_p → Type*} [∀ k, Fintype (α_k k)] {r : ℕ}
    (rowInt_k : ∀ k : ι_p, α_k k → Fin r → 𝓞 K)
    (req_k : ∀ k : ι_p, LocalReq v.resPrime K (α_k k) r)
    (hrow_k : ∀ k a j, (req_k k).row a j = (fontaineModel v.resPrime).const K (rowInt_k k a j))
    (P : ℕ) {H : ℝ} (hH : 0 < H) (w : Fin r → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hwH : ∀ j, w j ≤ H)
    (hle_H : D₀.hi * H ≤ b.energy)
    (hprec : ∀ k : ι_p, ∀ a : α_k k, 0 < (req_k k).order a →
      ((req_k k).slot a).1 ≤ b.shifts ∧ 2 * (req_k k).order a ≤ b.n ∧
      ∃ n : ℕ, (req_k k).order a + n - 1 ≤ b.n ∧
        (v.resPrime.val : ℝ) ^ ((req_k k).slot a).1 * ((D_k k).hi * H) ≤ (n : ℝ) * Real.log v.resPrime.val) :
    let G : BProbe Z.series I (fun _ => Fin r → ModO K (v.resPrime.val ^ b.n)) :=
      Finset.univ.sup fun j : Fin r =>
        (BProbe.tap (w j)).pull (fun _ => Pi.evalAddMonoidHom _ j)
    let J : BProbe Z.series I (fun _ => Fin r → ModO K (v.resPrime.val ^ b.n)) :=
      Finset.univ.sup fun k : ι_p =>
        (Finset.univ.filter fun a : α_k k => 0 < (req_k k).order a).sup fun a =>
          (((buildFrame Z b hκ).jet I ((req_k k).slot a) ((req_k k).order a) (Strip.rect b (D_k k) H)).pull
            (fun j => (Build.lit Z b j).toAddMonoidHom)).pull (fun _ => rowModO (rowInt_k k a))
    (G ⊔ J.pull (mulTuple Z P)).cap - G.cap =
      ∑ k : ι_p,
        (H * (totalOrder (req_k k) : ℝ) * (D_k k).len -
          ∫ u in (D_k k : Set ℝ), truncColength (req_k k) P (u * H) (fun j => u * w j) * u⁻¹ ∂logHaar) := by
  intro G J
  have hDk_le : ∀ k : ι_p, D_k k ≤ D₀ := fun k => by
    intro u hu
    rw [← hD_union]
    exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_univ k, hu⟩
  have hrect_D0_simple : (Strip.rect b D₀ H).Simple :=
    ⟨D₀, hD₀, ((Strip.le_rect hH.le).mp le_rfl).1⟩
  -- Build frame-side probes `G_f` and `J_f` on `Fin r → Build.X Z b`.
  let G_fk (k : ι_p) : BProbe Z.series I (fun j => Fin r → Build.X Z b j) :=
    Finset.univ.sup fun j : Fin r =>
      (Build.mainProbe Z hκ b I (Strip.rect b (D_k k) (w j))).pull (fun _ => Pi.evalAddMonoidHom _ j)
  let J_fk (k : ι_p) : BProbe Z.series I (fun j => Fin r → Build.X Z b j) :=
    (Finset.univ.filter fun a : α_k k => 0 < (req_k k).order a).sup fun a =>
      ((buildFrame Z b hκ).jet I ((req_k k).slot a) ((req_k k).order a) (Strip.rect b (D_k k) H)).pull
        (rowActS Z b (((req_k k).scaleNat P).row a))
  let G_f := Finset.univ.sup G_fk
  let J_f := Finset.univ.sup J_fk
  -- Show `Strip.rect b D₀ t = Finset.univ.sup (fun k => Strip.rect b (D_k k) t)`.
  have hrect_split : ∀ {t : ℝ}, 0 ≤ t → D₀.hi * t ≤ b.energy →
      Strip.rect b D₀ t = Finset.univ.sup fun k : ι_p => Strip.rect b (D_k k) t := fun {t} ht hte => by
    have hdisj_r : ((Finset.univ : Finset ι_p) : Set ι_p).Pairwise fun k₁ k₂ =>
        Disjoint (Strip.rect b (D_k k₁) t) (Strip.rect b (D_k k₂) t) := fun k₁ _ k₂ _ hne =>
      ((Strip.le_rect ht).mp le_rfl).1.disjoint ((Strip.le_rect ht).mp le_rfl).1 (hD_disj hne)
    refine Strip.ext_pos fun u hu => ?_
    rw [strip_finset_sup_apply_of_disjoint b Finset.univ _ hdisj_r u]
    have hflat0 := Strip.rect_flat (b := b) (D := D₀) ht hte
    have hflatk : ∀ k : ι_p, (Strip.rect b (D_k k) t).Flat (D_k k) t := fun k =>
      Strip.rect_flat ht ((mul_le_mul_of_nonneg_right (Band.le_iff.mp (hDk_le k)).2 ht).trans hte)
    by_cases hu0 : u ∈ D₀
    · have huU : u ∈ ⋃ k ∈ (Finset.univ : Finset ι_p), (D_k k : Set ℝ) := by
        rw [hD_union]; exact hu0
      obtain ⟨k₀, _, hk₀⟩ := Set.mem_iUnion₂.mp huU
      rw [hflat0.of_mem hu0, Finset.sum_eq_single k₀]
      · exact ((hflatk k₀).of_mem hk₀).symm
      · intro k _ hkk₀; exact (hflatk k).onBand (Set.disjoint_left.mp (hD_disj hkk₀.symm) hk₀)
      · intro h; exact absurd (Finset.mem_univ k₀) h
    · rw [hflat0.onBand hu0]
      symm; refine Finset.sum_eq_zero fun k _ => (hflatk k).onBand fun hk => hu0 (hDk_le k hk)
  -- Identify `G_f.pull litTuple = G` via `Build.saturate_main`!
  have hGf_pull : G_f.pull (litTuple Z b r) = G := by
    have hGf_eq : G_f = Finset.univ.sup fun j : Fin r =>
        (Build.mainProbe Z hκ b I (Strip.rect b D₀ (w j))).pull (fun _ => Pi.evalAddMonoidHom _ j) := by
      dsimp only [G_f, G_fk]
      rw [Finset.sup_comm]
      refine Finset.sup_congr rfl fun j _ => ?_
      rw [hrect_split (hw0 j) ((mul_le_mul_of_nonneg_left (hwH j) D₀.hi_pos.le).trans hle_H),
        mainProbe_finset_sup, pull_finset_sup]
    rw [hGf_eq]
    dsimp only [G]
    rw [pull_finset_sup]
    refine Finset.sup_congr rfl fun j _ => ?_
    rw [pull_pull]
    have hcomp : (Build.mainProbe Z hκ b I (Strip.rect b D₀ (w j))).pull
        (fun i => (Pi.evalAddMonoidHom (fun _ : Fin r => Build.X Z b i) j).comp (litTuple Z b r i)) =
        ((Build.mainProbe Z hκ b I (Strip.rect b D₀ (w j))).pull
          (fun i => (Build.lit Z b i).toAddMonoidHom)).pull (fun _ => Pi.evalAddMonoidHom _ j) := by
      rw [pull_pull]; exact pull_congr _ (Eventually.of_forall fun _ _ => rfl)
    rw [hcomp, Build.saturate_main hD₀
      (Strip.rect_flat (hw0 j) ((mul_le_mul_of_nonneg_left (hwH j) D₀.hi_pos.le).trans hle_H))]
  -- Identify `J_f.pull litTuple = J.pull (mulTuple Z P)`!
  have hJf_pull : J_f.pull (litTuple Z b r) = J.pull (mulTuple Z P) := by
    dsimp only [J_f, J_fk, J]
    rw [pull_finset_sup, pull_finset_sup]
    refine Finset.sup_congr rfl fun k _ => ?_
    rw [pull_finset_sup, pull_finset_sup]
    refine Finset.sup_congr rfl fun a _ => ?_
    have hrow_eq : ((req_k k).scaleNat P).row a =
        fun j => (P : SCoef v.resPrime K) * (fontaineModel v.resPrime).const K (rowInt_k k a j) := by
      ext j; exact congrArg ((P : SCoef v.resPrime K) * ·) (hrow_k k a j)
    rw [hrow_eq]
    exact litTuple_rowActS_eq Z hκ b I ((req_k k).slot a) ((req_k k).order a)
      (Strip.rect b (D_k k) H) (rowInt_k k a) P
  -- Bound `G_fk k` and `J_fk k` by `prodMasterS Z hκ b I (Strip.rect b (D_k k) H) r`.
  have hGfk_le : ∀ k : ι_p, G_fk k ≤ prodMasterS Z hκ b I (Strip.rect b (D_k k) H) r := fun k => by
    refine Finset.sup_le fun j _ => ?_
    refine le_trans (pull_mono _ ((buildFrame Z b hκ).F_mono I ?_))
      (Finset.le_sup (f := fun a : Fin r =>
        (Build.mainProbe Z hκ b I (Strip.rect b (D_k k) H)).pull (fun _ => Pi.evalAddMonoidHom _ a))
        (Finset.mem_univ j))
    exact (Strip.le_rect hH.le).mpr ⟨((Strip.le_rect (hw0 j)).mp le_rfl).1,
      (((Strip.le_rect (hw0 j)).mp le_rfl).2).mono (hwH j)⟩
  have hJfk_le : ∀ k : ι_p, J_fk k ≤ prodMasterS Z hκ b I (Strip.rect b (D_k k) H) r := fun k => by
    refine Finset.sup_le fun a _ => ?_
    refine (pull_mono _ ((buildFrame Z b hκ).jet_le I _ _ _)).trans ?_
    refine le_iff.mpr fun W x hx => ?_
    have h0 : W.Has (Probe.tap 0 : Probe Z.series I (fun i => Fin r → Build.X Z b i)) x :=
      hx.mono (prodMasterS Z hκ b I (Strip.rect b (D_k k) H) r).floor
    change W.Has ((Build.mainProbe Z hκ b I (Strip.rect b (D_k k) H)).pull
      (rowActS Z b (((req_k k).scaleNat P).row a))).raw x
    rw [has_pull]
    refine ⟨h0, ?_⟩
    have hx_coord : ∀ j : Fin r,
        W.Has (Build.mainProbe Z hκ b I (Strip.rect b (D_k k) H)).raw (fun i ω => x i ω j) := fun j =>
      ((has_finset_sup_pull _ _ _).mp hx).2 j (Finset.mem_univ j)
    refine (World.has_sum (d := Finset.univ) fun j _ =>
      Build.has_main_mul (hx_coord j) (fun i => (coeffS Z b).rep (((req_k k).scaleNat P).row a j) i)).congr
      (Eventually.of_forall fun i => funext fun ω => ?_)
    rw [Finset.sum_apply, Finset.sum_apply]
    simp only [rowActS, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply,
      Pi.evalAddMonoidHom_apply]
    rfl
  have hpm_k_le : ∀ k : ι_p,
      prodMasterS Z hκ b I (Strip.rect b (D_k k) H) r ≤ prodMasterS Z hκ b I (Strip.rect b D₀ H) r := fun k => by
    rw [hrect_split hH.le hle_H, prodMasterS_finset_sup]
    exact Finset.le_sup (f := fun k => prodMasterS Z hκ b I (Strip.rect b (D_k k) H) r) (Finset.mem_univ k)
  have hGf_le : G_f ≤ prodMasterS Z hκ b I (Strip.rect b D₀ H) r :=
    Finset.sup_le fun k _ => (hGfk_le k).trans (hpm_k_le k)
  have hJf_le : J_f ≤ prodMasterS Z hκ b I (Strip.rect b D₀ H) r :=
    Finset.sup_le fun k _ => (hJfk_le k).trans (hpm_k_le k)
  -- Transport capacity from `Fin r → ModO K (p^{b.n})` to the frame via `litTuple_preserves_cap`!
  rw [← hGf_pull, ← hJf_pull, ← pull_sup,
    litTuple_preserves_cap Z hκ b I hrect_D0_simple (sup_le hGf_le hJf_le),
    litTuple_preserves_cap Z hκ b I hrect_D0_simple hGf_le]
  -- Split across disjoint pieces `D_k` and apply `rect_condCost_frame` on each piece!
  have hdisj_k : ((Finset.univ : Finset ι_p) : Set ι_p).Pairwise fun k₁ k₂ =>
      Disjoint (Strip.rect b (D_k k₁) H) (Strip.rect b (D_k k₂) H) := fun k₁ _ k₂ _ hne =>
    ((Strip.le_rect hH.le).mp le_rfl).1.disjoint ((Strip.le_rect hH.le).mp le_rfl).1 (hD_disj hne)
  have hsup_eq : G_f ⊔ J_f = Finset.univ.sup fun k : ι_p => G_fk k ⊔ J_fk k := by
    apply le_antisymm
    · exact sup_le (Finset.sup_le fun k _ => le_sup_left.trans (Finset.le_sup (f := fun k => G_fk k ⊔ J_fk k) (Finset.mem_univ k)))
        (Finset.sup_le fun k _ => le_sup_right.trans (Finset.le_sup (f := fun k => G_fk k ⊔ J_fk k) (Finset.mem_univ k)))
    · exact Finset.sup_le fun k _ => sup_le
        ((Finset.le_sup (f := G_fk) (Finset.mem_univ k)).trans le_sup_left)
        ((Finset.le_sup (f := J_fk) (Finset.mem_univ k)).trans le_sup_right)
  rw [hsup_eq,
    prodMasterS_finset_cap_split Z hκ b I r Finset.univ (fun k => Strip.rect b (D_k k) H)
      (fun k => G_fk k ⊔ J_fk k) hdisj_k (fun k _ => sup_le (hGfk_le k) (hJfk_le k)),
    prodMasterS_finset_cap_split Z hκ b I r Finset.univ (fun k => Strip.rect b (D_k k) H)
      G_fk hdisj_k (fun k _ => hGfk_le k),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact rect_condCost_frame Z hκ b I (D_k k) (req_k k) P hH w hw0 hwH
    ((mul_le_mul_of_nonneg_right (Band.le_iff.mp (hDk_le k)).2 hH.le).trans hle_H) (hprec k)

/-- **Lemma `lem:B6cost` (general unimodular integral flag basis `F_v`, `eq:B6cost`)**:
for any unimodular `F_v : Matrix (Fin r) (Fin r) (𝓞 K)` with inverse `F_v_inv`, tapping
`(F_v y)_j` to depths `w j` and reading jets on `b_a y` equals the conditional cost of the
transformed rows `b_a F_v⁻¹` in standard coordinates! -/
theorem lem_B6cost (I : Sector)
    {D₀ : Band} (hD₀ : Period v.resPrime D₀)
    {ι_p : Type*} [Fintype ι_p] (D_k : ι_p → Band)
    (hD_disj : Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ))
    (hD_union : (⋃ k ∈ (Finset.univ : Finset ι_p), (D_k k : Set ℝ)) = (D₀ : Set ℝ))
    {α_k : ι_p → Type*} [∀ k, Fintype (α_k k)] {r : ℕ}
    (F_v F_v_inv : Matrix (Fin r) (Fin r) (𝓞 K))
    (hF1 : F_v * F_v_inv = 1) (hF2 : F_v_inv * F_v = 1)
    (rowInt_k : ∀ k : ι_p, α_k k → Fin r → 𝓞 K)
    (req_k : ∀ k : ι_p, LocalReq v.resPrime K (α_k k) r)
    (hrow_k : ∀ k a j, (req_k k).row a j =
      (fontaineModel v.resPrime).const K (∑ l : Fin r, rowInt_k k a l * F_v_inv l j))
    (P : ℕ) {H : ℝ} (hH : 0 < H) (w : Fin r → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hwH : ∀ j, w j ≤ H)
    (hle_H : D₀.hi * H ≤ b.energy)
    (hprec : ∀ k : ι_p, ∀ a : α_k k, 0 < (req_k k).order a →
      ((req_k k).slot a).1 ≤ b.shifts ∧ 2 * (req_k k).order a ≤ b.n ∧
      ∃ n : ℕ, (req_k k).order a + n - 1 ≤ b.n ∧
        (v.resPrime.val : ℝ) ^ ((req_k k).slot a).1 * ((D_k k).hi * H) ≤ (n : ℝ) * Real.log v.resPrime.val) :
    let G : BProbe Z.series I (fun _ => Fin r → ModO K (v.resPrime.val ^ b.n)) :=
      Finset.univ.sup fun j : Fin r =>
        (BProbe.tap (w j)).pull (fun _ => rowModO (F_v j))
    let J : BProbe Z.series I (fun _ => Fin r → ModO K (v.resPrime.val ^ b.n)) :=
      Finset.univ.sup fun k : ι_p =>
        (Finset.univ.filter fun a : α_k k => 0 < (req_k k).order a).sup fun a =>
          (((buildFrame Z b hκ).jet I ((req_k k).slot a) ((req_k k).order a) (Strip.rect b (D_k k) H)).pull
            (fun j => (Build.lit Z b j).toAddMonoidHom)).pull (fun _ => rowModO (rowInt_k k a))
    (G ⊔ J.pull (mulTuple Z P)).cap - G.cap =
      ∑ k : ι_p,
        (H * (totalOrder (req_k k) : ℝ) * (D_k k).len -
          ∫ u in (D_k k : Set ℝ), truncColength (req_k k) P (u * H) (fun j => u * w j) * u⁻¹ ∂logHaar) := by
  intro G J
  let rowTrans (k : ι_p) (a : α_k k) (j : Fin r) : 𝓞 K := ∑ l : Fin r, rowInt_k k a l * F_v_inv l j
  have hsurj : ∀ᶠ _ : Z.ι in Z.U, Function.Surjective (matModO (K := K) (m := v.resPrime.val ^ b.n) F_v_inv) :=
    Eventually.of_forall fun _ => (matModO_bijective F_v_inv F_v hF2 hF1).2
  have hG_pull : G.pull (fun _ => matModO F_v_inv) =
      Finset.univ.sup fun j : Fin r => (BProbe.tap (w j)).pull (fun _ => Pi.evalAddMonoidHom _ j) := by
    dsimp only [G]; rw [pull_finset_sup]
    refine Finset.sup_congr rfl fun j _ => ?_
    rw [pull_pull]
    refine pull_congr _ (Eventually.of_forall fun _ x => ?_)
    have h1 := congrFun (matModO_mul F_v F_v_inv x) j
    rw [hF1, matModO_one] at h1
    exact h1
  have hJ_pull : (J.pull (mulTuple Z P)).pull (fun _ => matModO F_v_inv) =
      (Finset.univ.sup fun k : ι_p =>
        (Finset.univ.filter fun a : α_k k => 0 < (req_k k).order a).sup fun a =>
          (((buildFrame Z b hκ).jet I ((req_k k).slot a) ((req_k k).order a) (Strip.rect b (D_k k) H)).pull
            (fun j => (Build.lit Z b j).toAddMonoidHom)).pull (fun _ => rowModO (rowTrans k a))).pull
        (mulTuple Z P) := by
    dsimp only [J]
    rw [pull_finset_sup, pull_finset_sup, pull_finset_sup]
    refine Finset.sup_congr rfl fun k _ => ?_
    rw [pull_finset_sup, pull_finset_sup, pull_finset_sup]
    refine Finset.sup_congr rfl fun a _ => ?_
    let J0 := ((buildFrame Z b hκ).jet I ((req_k k).slot a) ((req_k k).order a) (Strip.rect b (D_k k) H)).pull
      (fun j => (Build.lit Z b j).toAddMonoidHom)
    change ((J0.pull (fun _ => rowModO (rowInt_k k a))).pull (mulTuple Z P)).pull (fun _ => matModO F_v_inv) =
      (J0.pull (fun _ => rowModO (rowTrans k a))).pull (mulTuple Z P)
    rw [pull_pull J0, pull_pull J0, pull_pull J0]
    refine pull_congr J0 (Eventually.of_forall fun _ x => ?_)
    change ∑ l : Fin r, modO _ (rowInt_k k a l) *
        (modO _ (P : 𝓞 K) * ∑ j : Fin r, modO _ (F_v_inv l j) * x j) =
      ∑ j : Fin r, modO _ (∑ l : Fin r, rowInt_k k a l * F_v_inv l j) * (modO _ (P : 𝓞 K) * x j)
    simp only [Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [← cap_pull (fun _ => matModO F_v_inv) (G ⊔ J.pull (mulTuple Z P)) hsurj,
    ← cap_pull (fun _ => matModO F_v_inv) G hsurj,
    pull_sup, hG_pull, hJ_pull]
  exact lem_B6cost_std Z hκ b I hD₀ D_k hD_disj hD_union rowTrans req_k hrow_k P hH w hw0 hwH hle_H hprec

/-! ### 2.4 Real-Shift Scaling & Stabilization (`eq:B6threshold`, `eq:B6stable`) -/

/-- Real-shift extension of `localColengthVal_scaleNat` (`lem:B3 (b)`):
scaling all rows by `P ≠ 0` adds `val_{OC}(P) * ∑ a, req.order a * p^{-(req.slot a).1}`
to `localColength` at any real shift vector `d : Fin r → ℝ`. -/
theorem localColength_scaleNat {α : Type*} [Fintype α] {r : ℕ}
    (req : LocalReq v.resPrime K α r) (hInd : req.Indep) {P : ℕ} (hP : P ≠ 0)
    (hIndP : (req.scaleNat P).Indep) (d : Fin r → ℝ) :
    localColength (req.scaleNat P) hIndP d =
      localColength req hInd d +
        (valDomainOC v.resPrime).val (P : OC v.resPrime) *
          ∑ a : α, (req.order a : ℝ) * ((v.resPrime.val : ℝ) ^ (req.slot a).1)⁻¹ := by
  let c : ℝ := max 0 (∑ j : Fin r, |d j|)
  have hc_ge : ∀ j : Fin r, 0 ≤ d j + c := fun j => by
    have h1 : -d j ≤ |d j| := neg_le_abs (d j)
    have h2 : |d j| ≤ ∑ i : Fin r, |d i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (d i)) (Finset.mem_univ j)
    have h3 : ∑ i : Fin r, |d i| ≤ c := le_max_right _ _
    linarith
  have hshift1 := localColength_add_common (req.scaleNat P) hIndP d c
  have hshift2 := localColength_add_common req hInd d c
  have htot : (totalOrder (req.scaleNat P) : ℝ) = (totalOrder req : ℝ) := rfl
  have hnonneg : localColength (req.scaleNat P) hIndP (fun j => d j + c) =
      localColength req hInd (fun j => d j + c) +
        (valDomainOC v.resPrime).val (P : OC v.resPrime) *
          ∑ a : α, (req.order a : ℝ) * ((v.resPrime.val : ℝ) ^ (req.slot a).1)⁻¹ := by
    rw [localColength_eq_nonneg (req.scaleNat P) hIndP hc_ge,
      localColength_eq_nonneg req hInd hc_ge]
    unfold localColengthNonneg
    let C_add : ℝ := (valDomainOC v.resPrime).val (P : OC v.resPrime) *
      ∑ a : α, (req.order a : ℝ) * ((v.resPrime.val : ℝ) ^ (req.slot a).1)⁻¹
    let S₁ := {w : ℝ | ∃ (z : Fin r → V0 v.resPrime) (hz : ∀ j, z j ≠ 0),
      (∀ j, d j + c ≤ (valDomainV0 v.resPrime).val (z j)) ∧
        w = localColengthVal (req.scaleNat P) hIndP z hz}
    let S₂ := {w : ℝ | ∃ (z : Fin r → V0 v.resPrime) (hz : ∀ j, z j ≠ 0),
      (∀ j, d j + c ≤ (valDomainV0 v.resPrime).val (z j)) ∧
        w = localColengthVal req hInd z hz}
    have hS_eq : S₁ = (fun w => w + C_add) '' S₂ := by
      ext w
      constructor
      · rintro ⟨z, hz, hle, rfl⟩
        exact ⟨localColengthVal req hInd z hz, ⟨z, hz, hle, rfl⟩,
          (localColengthVal_scaleNat req hInd hP z hz).symm⟩
      · rintro ⟨_, ⟨z, hz, hle, rfl⟩, rfl⟩
        exact ⟨z, hz, hle, (localColengthVal_scaleNat req hInd hP z hz).symm⟩
    have hne : S₂.Nonempty := by
      let M : ℝ := ∑ j : Fin r, (d j + c)
      have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => hc_ge j
      obtain ⟨zM, hzM, h1, _⟩ := exists_valGroupV0_between (p := v.resPrime) hM (lt_add_one M)
      refine ⟨localColengthVal req hInd (fun _ => zM) (fun _ => hzM),
        fun _ => zM, fun _ => hzM, fun j => ?_, rfl⟩
      exact (Finset.single_le_sum (fun i _ => hc_ge i) (Finset.mem_univ j)).trans h1
    have hbdd : BddBelow S₂ :=
      ⟨0, by rintro w ⟨z, hz, _, rfl⟩; exact localColengthVal_nonneg req hInd z hz⟩
    have hbdd_im : BddBelow ((fun w => w + C_add) '' S₂) :=
      ⟨0 + C_add, by rintro _ ⟨w, ⟨z, hz, _, rfl⟩, rfl⟩; linarith [localColengthVal_nonneg req hInd z hz]⟩
    change sInf S₁ = sInf S₂ + C_add
    rw [hS_eq]
    apply le_antisymm
    · rw [← sub_le_iff_le_add]
      refine le_csInf hne fun w hw => ?_
      rw [sub_le_iff_le_add]
      exact csInf_le hbdd_im ⟨w, hw, rfl⟩
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      dsimp only
      linarith [csInf_le hbdd hw]
  rw [htot] at hshift1
  linarith

/-- **Stabilization (`eq:B6stable`)**: when every piece `req_k k` is `Indep`, `P ≠ 0`, and
`(D_k k).lo * (H - w j) > localColength (req_k k) 0 + val_{OC}(P) * ∑_a q_a p^{-s_a}`
(and `(D_k k).lo * H` exceeds the same threshold when `r = 0`), the truncated integral equals
`∑ k, ∫_{D_k} localColength (req_k k) (u * w) * u⁻¹ ∂logHaar + val_{OC}(P) * R(q_tot)`! -/
theorem lem_B6cost_stable
    {ι_p : Type*} [Fintype ι_p] (D_k : ι_p → Band)
    {α_k : ι_p → Type*} [∀ k, Fintype (α_k k)] {r : ℕ}
    (req_k : ∀ k : ι_p, LocalReq v.resPrime K (α_k k) r)
    (hInd_k : ∀ k : ι_p, (req_k k).Indep)
    {P : ℕ} (hP : P ≠ 0)
    (hIndP_k : ∀ k : ι_p, ((req_k k).scaleNat P).Indep)
    {H : ℝ} (hH : 0 < H) (w : Fin r → ℝ) (hw0 : ∀ j, 0 ≤ w j)
    (hstab : ∀ k : ι_p,
      localColength (req_k k) (hInd_k k) (fun _ => 0) +
        (valDomainOC v.resPrime).val (P : OC v.resPrime) *
          ∑ a : α_k k, ((req_k k).order a : ℝ) * ((v.resPrime.val : ℝ) ^ ((req_k k).slot a).1)⁻¹ <
        (D_k k).lo * H ∧
      ∀ j : Fin r,
        localColength (req_k k) (hInd_k k) (fun _ => 0) +
          (valDomainOC v.resPrime).val (P : OC v.resPrime) *
            ∑ a : α_k k, ((req_k k).order a : ℝ) * ((v.resPrime.val : ℝ) ^ ((req_k k).slot a).1)⁻¹ <
          (D_k k).lo * (H - w j)) :
    ∑ k : ι_p, ∫ u in (D_k k : Set ℝ), truncColength (req_k k) P (u * H) (fun j => u * w j) * u⁻¹ ∂logHaar =
      (∑ k : ι_p, ∫ u in (D_k k : Set ℝ),
          localColength (req_k k) (hInd_k k) (fun j => u * w j) * u⁻¹ ∂logHaar) +
      (valDomainOC v.resPrime).val (P : OC v.resPrime) *
        ∑ k : ι_p, (D_k k).width *
          ∑ a : α_k k, ((req_k k).order a : ℝ) * ((v.resPrime.val : ℝ) ^ ((req_k k).slot a).1)⁻¹ := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  let Rk : ℝ := ∑ a : α_k k, ((req_k k).order a : ℝ) * ((v.resPrime.val : ℝ) ^ ((req_k k).slot a).1)⁻¹
  let Ck : ℝ := (valDomainOC v.resPrime).val (P : OC v.resPrime) * Rk
  have heq_on : Set.EqOn
      (fun u => truncColength (req_k k) P (u * H) (fun j => u * w j) * u⁻¹)
      (fun u => localColength (req_k k) (hInd_k k) (fun j => u * w j) * u⁻¹ + Ck * u⁻¹)
      (D_k k : Set ℝ) := fun u hu => by
    have hu_pos : 0 < u := (D_k k).mem_pos hu
    have hL0 : localColength ((req_k k).scaleNat P) (hIndP_k k) (fun _ => 0) =
        localColength (req_k k) (hInd_k k) (fun _ => 0) + Ck :=
      localColength_scaleNat (req_k k) (hInd_k k) hP (hIndP_k k) (fun _ => 0)
    have htr : truncColength (req_k k) P (u * H) (fun j => u * w j) =
        localColength ((req_k k).scaleNat P) (hIndP_k k) (fun j => u * w j) := by
      refine truncColength_eq_localColength (req_k k) P (hIndP_k k)
        (fun j => mul_nonneg hu_pos.le (hw0 j)) (fun j => ?_) ?_
      · rw [hL0]
        have h1 := (hstab k).2 j
        have hHw : 0 < H - w j := by
          have hnonneg : 0 ≤ localColength (req_k k) (hInd_k k) (fun _ => 0) + Ck := by
            have h0 : localColength (req_k k) (hInd_k k) (fun _ => 0) =
                localColengthVal (req_k k) (hInd_k k) (fun _ => 1) (fun _ => one_ne_zero) := by
              have hz : (fun _ : Fin r => (0 : ℝ)) = fun _ => (valDomainV0 v.resPrime).val (1 : V0 v.resPrime) := by
                ext _; exact (valDomainV0 v.resPrime).val_one.symm
              rw [hz, localColength_val]
            have hnn1 : 0 ≤ localColengthVal (req_k k) (hInd_k k) (fun _ => 1) (fun _ => one_ne_zero) :=
              localColengthVal_nonneg _ _ _ _
            have hnn2 : 0 ≤ Ck := mul_nonneg ((valDomainOC v.resPrime).val_nonneg _)
              (Finset.sum_nonneg fun _ _ => by positivity)
            linarith
          have hprod : 0 < (D_k k).lo * (H - w j) := lt_of_le_of_lt hnonneg h1
          exact (mul_pos_iff_of_pos_left (D_k k).pos).mp hprod
        have h2 : (D_k k).lo * (H - w j) ≤ u * (H - w j) := mul_le_mul_of_nonneg_right hu.1 hHw.le
        linarith
      · rw [hL0]
        exact lt_of_lt_of_le (hstab k).1 (mul_le_mul_of_nonneg_right hu.1 hH.le)
    dsimp only
    rw [htr, localColength_scaleNat (req_k k) (hInd_k k) hP (hIndP_k k), add_mul]
  have hwH : ∀ j, w j ≤ H := fun j => by
    have h1 := (hstab k).2 j
    have hnonneg : 0 ≤ localColength (req_k k) (hInd_k k) (fun _ => 0) + Ck := by
      have h0 : localColength (req_k k) (hInd_k k) (fun _ => 0) =
          localColengthVal (req_k k) (hInd_k k) (fun _ => 1) (fun _ => one_ne_zero) := by
        have hz : (fun _ : Fin r => (0 : ℝ)) = fun _ => (valDomainV0 v.resPrime).val (1 : V0 v.resPrime) := by
          ext _; exact (valDomainV0 v.resPrime).val_one.symm
        rw [hz, localColength_val]
      have hnn1 := localColengthVal_nonneg (req_k k) (hInd_k k) (fun _ => 1) (fun _ => one_ne_zero)
      have hnn2 : 0 ≤ Ck := mul_nonneg ((valDomainOC v.resPrime).val_nonneg _)
        (Finset.sum_nonneg fun _ _ => by positivity)
      linarith
    have hprod : 0 < (D_k k).lo * (H - w j) := lt_of_le_of_lt hnonneg h1
    have := (mul_pos_iff_of_pos_left (D_k k).pos).mp hprod
    linarith
  have hint1 : IntegrableOn (fun u => truncColength (req_k k) P (u * H) (fun j => u * w j) * u⁻¹)
      (D_k k : Set ℝ) logHaar :=
    truncColength_integrableOn_band (req_k k) P (D_k k) hH.le hw0 hwH
  have hint_c : IntegrableOn (fun u => Ck * u⁻¹) (D_k k : Set ℝ) logHaar :=
    (D_k k).integrable_inv.const_mul Ck
  have hint_loc : IntegrableOn (fun u => localColength (req_k k) (hInd_k k) (fun j => u * w j) * u⁻¹)
      (D_k k : Set ℝ) logHaar := by
    have heq2 : Set.EqOn
        (fun u => truncColength (req_k k) P (u * H) (fun j => u * w j) * u⁻¹ - Ck * u⁻¹)
        (fun u => localColength (req_k k) (hInd_k k) (fun j => u * w j) * u⁻¹)
        (D_k k : Set ℝ) := fun u hu => by dsimp only; rw [show (truncColength (req_k k) P (u * H) fun j => u * w j) * u⁻¹ = _ from heq_on hu]; ring
    exact (hint1.sub hint_c).congr_fun heq2 (D_k k).measurableSet
  rw [setIntegral_congr_fun (D_k k).measurableSet heq_on,
    integral_add hint_loc hint_c, integral_const_mul, (D_k k).integral_inv]
  dsimp only [Ck, Rk]; ring

end ConditionalCost

/-! ## Section 3 · Prefix Removal, Modulus Extension & Self-Overlap (`prop:B2`) -/

section PrefixAndSelfOverlap

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}

/-! ### 3.1 Interval Defect Preservation & Prefix Removal (`J:subgroup`) -/

/-- Interval defect preservation for `BProbe` lifted from `Probe.defect_pull_interval`. -/
theorem defect_pull_interval_bprobe {X Y : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    (f : ∀ i, X i →+ Y i) {F G : BProbe L I Y}
    (h : (G.pull f).cap - (F.pull f).cap = G.cap - F.cap)
    {U V : BProbe L I Y} (hu₀ : F ≤ U) (hu₁ : U ≤ G) (hv₀ : F ≤ V) (hv₁ : V ≤ G) :
    (U.pull f).defect (V.pull f) = U.defect V := by
  let d (T : BProbe L I Y) : ℝ := (T.pull f).cap - T.cap
  have hd_anti : Antitone d := fun S R hSR => by
    dsimp only [d]
    have h1 := defect_pull_le f R S
    rw [defect_of_ge hSR, defect_of_ge (pull_mono f hSR)] at h1
    linarith
  have hd_eq : ∀ {T : BProbe L I Y}, F ≤ T → T ≤ G → d T = d F := fun hFT hTG =>
    le_antisymm (hd_anti hFT) (by
      have hGF : d G = d F := by dsimp only [d]; linarith
      exact hGF.symm.le.trans (hd_anti hTG))
  have h1 := hd_eq (hu₀.trans le_sup_left) (sup_le hu₁ hv₁)
  have h2 := hd_eq hv₀ hv₁
  dsimp only [d] at h1 h2
  rw [pull_sup] at h1
  rw [defect, defect]
  linarith

/-- Interval capacity-difference preservation for `BProbe`. -/
theorem cap_sub_pull_interval_bprobe {X Y : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    (f : ∀ i, X i →+ Y i) {F G : BProbe L I Y}
    (h : (G.pull f).cap - (F.pull f).cap = G.cap - F.cap)
    {U V : BProbe L I Y} (hu₀ : F ≤ U) (hu₁ : U ≤ G) (hv₀ : F ≤ V) (hv₁ : V ≤ G) :
    (U.pull f).cap - (V.pull f).cap = U.cap - V.cap := by
  have hU := defect_pull_interval_bprobe f h hu₀ hu₁ le_rfl (hu₀.trans hu₁)
  have hV := defect_pull_interval_bprobe f h hv₀ hv₁ le_rfl (hv₀.trans hv₁)
  rw [defect_of_ge (pull_mono f hu₀), defect_of_ge hu₀] at hU
  rw [defect_of_ge (pull_mono f hv₀), defect_of_ge hv₀] at hV
  linarith

/-- Interval meet preservation for `BProbe`. -/
theorem pull_inf_interval_bprobe {X Y : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    (f : ∀ i, X i →+ Y i) {F G : BProbe L I Y}
    (h : (G.pull f).cap - (F.pull f).cap = G.cap - F.cap)
    {U V : BProbe L I Y} (hu₀ : F ≤ U) (hu₁ : U ≤ G) (hv₀ : F ≤ V) (hv₁ : V ≤ G) :
    (U ⊓ V).pull f = U.pull f ⊓ V.pull f := by
  refine eq_of_cap_le (le_inf (pull_mono f inf_le_left) (pull_mono f inf_le_right)) ?_
  have h1 := cap_modular U V
  have h2 := cap_modular (U.pull f) (V.pull f)
  have hsup := cap_sub_pull_interval_bprobe f h (hu₀.trans le_sup_left) (sup_le hu₁ hv₁) hu₀ hu₁
  have hinf := cap_sub_pull_interval_bprobe f h hv₀ hv₁ (le_inf hu₀ hv₀) (inf_le_left.trans hu₁)
  rw [pull_sup] at hsup
  linarith

/-- Interval order reflection for `BProbe`. -/
theorem pull_le_iff_interval_bprobe {X Y : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    (f : ∀ i, X i →+ Y i) {F G : BProbe L I Y}
    (h : (G.pull f).cap - (F.pull f).cap = G.cap - F.cap)
    {U V : BProbe L I Y} (hu₀ : F ≤ U) (hu₁ : U ≤ G) (hv₀ : F ≤ V) (hv₁ : V ≤ G) :
    U.pull f ≤ V.pull f ↔ U ≤ V := by
  constructor
  · intro hle
    have hd := defect_pull_interval_bprobe f h hu₀ hu₁ hv₀ hv₁
    rw [defect, sup_eq_right.mpr hle, sub_self] at hd
    rw [defect, eq_comm, sub_eq_zero] at hd
    have heq : V = U ⊔ V := eq_of_cap_le le_sup_right hd.le
    exact sup_eq_right.mp heq.symm
  · exact pull_mono f

/-- Prefix removal (`J:subgroup`) on any interval `[F, G]` with `F.pull f = ⊥` and
`(G.pull f).cap = G.cap - F.cap`: for every `A ≤ G`, `(A ⊓ F).cap = A.cap - (A.pull f).cap`. -/
theorem prefix_removal_cap_inf {X Y : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    (f : ∀ i, X i →+ Y i) {F G : BProbe L I Y}
    (hFG : F ≤ G) (hF0 : F.pull f = ⊥) (hcap : (G.pull f).cap = G.cap - F.cap)
    {A : BProbe L I Y} (hAG : A ≤ G) :
    (A ⊓ F).cap = A.cap - (A.pull f).cap ∧ (A ⊔ F).cap - F.cap = (A.pull f).cap := by
  have hdiff : (G.pull f).cap - (F.pull f).cap = G.cap - F.cap := by
    rw [hF0, cap_bot, sub_zero, hcap]
  have hsub := cap_sub_pull_interval_bprobe f hdiff le_sup_right (sup_le hAG hFG) le_rfl hFG
  rw [pull_sup, hF0, sup_bot_eq, cap_bot, sub_zero] at hsub
  have hmod := cap_modular A F
  exact ⟨by linarith, hsub.symm⟩

/-! ### 3.2 Abstract 4-Line Modulus Extension Lemma -/

/-- **Modulus Extension Lemma**: if `A ≤ B`, `A ≤ K`, `M ≤ K`, and
`(B ⊔ K).cap - K.cap = B.cap - A.cap`, then replacing `B` by `A` preserves both
the join increment with `M` and the exact meet with `M`! -/
theorem modulus_extension {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {A B K M : BProbe L I X}
    (hAB : A ≤ B) (hAK : A ≤ K) (hMK : M ≤ K)
    (hBK : (B ⊔ K).cap - K.cap = B.cap - A.cap) :
    ((B ⊔ M).cap - B.cap = (A ⊔ M).cap - A.cap) ∧ (B ⊓ M = A ⊓ M) := by
  have h1 : B.defect K ≤ B.defect (A ⊔ M) := defect_mono le_rfl (sup_le hAK hMK)
  have h2 : B.defect (A ⊔ M) ≤ B.defect A := defect_mono le_rfl le_sup_left
  have hdK : B.defect K = B.cap - A.cap := hBK
  have hdA : B.defect A = B.cap - A.cap := defect_of_ge hAB
  have hdef : B.defect (A ⊔ M) = B.cap - A.cap := le_antisymm (h2.trans_eq hdA) (hdK ▸ h1)
  have hsup_eq : B ⊔ (A ⊔ M) = B ⊔ M := by
    rw [← sup_assoc, sup_eq_left.mpr hAB]
  rw [defect, hsup_eq] at hdef
  have hinc : (B ⊔ M).cap - B.cap = (A ⊔ M).cap - A.cap := by linarith
  have hinf_cap : (B ⊓ M).cap = (A ⊓ M).cap := by
    have hm1 := cap_modular B M
    have hm2 := cap_modular A M
    linarith
  exact ⟨hinc, (eq_of_cap_le (inf_le_inf hAB le_rfl) hinf_cap.le).symm⟩

/-! ### 3.3 Prefix Inclusion `mulInc` on `ModO K (P * m')` and Coordinate Modulus Extension -/

section ModOPrefix

variable {K : Type} [Field K]

/-- Inclusion of the kernel of reduction modulo `P`: `x mod m' ↦ P * x mod (P * m')`. -/
def mulInc (P m' : ℕ) : ModO K m' →+ ModO K (P * m') :=
  (modO m').toAddMonoidHom.liftOfSurjective modO_surjective
    ⟨(AddMonoidHom.mulLeft (modO (P * m') (P : 𝓞 K))).comp (modO (P * m')).toAddMonoidHom, by
      intro x hx
      obtain ⟨y, rfl⟩ := modO_eq_zero.mp hx
      change modO (P * m') (P : 𝓞 K) * modO (P * m') ((m' : 𝓞 K) * y) = 0
      rw [← map_mul, ← mul_assoc, ← Nat.cast_mul, modO_eq_zero]
      exact dvd_mul_right _ _⟩

@[simp] lemma mulInc_modO (P m' : ℕ) (x : 𝓞 K) :
    mulInc (K := K) P m' (modO m' x) = modO (P * m') ((P : 𝓞 K) * x) := by
  change ((modO m').toAddMonoidHom.liftOfRightInverse _ (Function.rightInverse_surjInv modO_surjective) _
    ((modO m').toAddMonoidHom x)) = _
  rw [AddMonoidHom.liftOfRightInverse_comp_apply]
  exact (map_mul (modO (P * m')) (P : 𝓞 K) x).symm

lemma mulInc_injective [NumberField K] (P m' : ℕ) [NeZero P] :
    Function.Injective (mulInc (K := K) P m') := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, rfl⟩ := modO_surjective y
  rw [mulInc_modO, modO_eq_zero, Nat.cast_mul] at hy
  have hP0 : (P : 𝓞 K) ≠ 0 := by exact_mod_cast NeZero.ne P
  rw [mul_dvd_mul_iff_left hP0] at hy
  exact modO_eq_zero.mpr hy

lemma reduce_mulInc_zero (P m' : ℕ) (x : ModO K m') :
    reduce (dvd_mul_right P m') (mulInc (K := K) P m' x) = 0 := by
  obtain ⟨y, rfl⟩ := modO_surjective x
  rw [mulInc_modO, reduce_modO, modO_eq_zero]
  exact dvd_mul_right _ _

lemma reduce_mulInc_of_dvd {q P m' : ℕ} (hq : q ∣ m') (x : ModO K m') :
    reduce (hq.trans (dvd_mul_left m' P)) (mulInc (K := K) P m' x) =
      modO q (P : 𝓞 K) * reduce hq x := by
  obtain ⟨y, rfl⟩ := modO_surjective x
  rw [mulInc_modO, reduce_modO, reduce_modO, map_mul]

lemma reduce_mulInc_mul {l P m' : ℕ} (hl : l ∣ m') (x : ModO K m') :
    reduce (mul_dvd_mul_left P hl) (mulInc (K := K) P m' x) =
      mulInc P l (reduce hl x) := by
  obtain ⟨y, rfl⟩ := modO_surjective x
  rw [mulInc_modO, reduce_modO, reduce_modO, mulInc_modO]

lemma mulInc_reduce_eq_mul (P m' : ℕ) (x : ModO K (P * m')) :
    mulInc (K := K) P m' (reduce (dvd_mul_left m' P) x) = modO (P * m') (P : 𝓞 K) * x := by
  obtain ⟨y, rfl⟩ := modO_surjective x
  rw [reduce_modO, mulInc_modO, map_mul]

lemma mulInc_comm_mul (P m' : ℕ) (a : 𝓞 K) (x : ModO K m') :
    mulInc (K := K) P m' (modO m' a * x) = modO (P * m') a * mulInc P m' x := by
  obtain ⟨y, rfl⟩ := modO_surjective x
  rw [← map_mul, mulInc_modO, mulInc_modO, ← map_mul]
  congr 1; ring

/-- Tuple-level prefix inclusion `(α → ModO K m') →+ (α → ModO K (P * m'))`. -/
def mulIncTupleHom {α : Type} (P m' : ℕ) :
    (α → ModO K m') →+ (α → ModO K (P * m')) :=
  AddMonoidHom.pi fun a => (mulInc P m').comp (Pi.evalAddMonoidHom _ a)

/-- Indexed family wrapper for `mulIncTupleHom`. -/
def mulIncTuple {α : Type} (P m' : ℕ) (_ : ι) :
    (α → ModO K m') →+ (α → ModO K (P * m')) :=
  mulIncTupleHom P m'

lemma mulIncTupleHom_injective [NumberField K] {α : Type} (P m' : ℕ) [NeZero P] :
    Function.Injective (mulIncTupleHom (K := K) (α := α) P m') := by
  intro x y h
  funext a
  exact mulInc_injective P m' (congrFun h a)

lemma mulIncTuple_injective [NumberField K] {α : Type} (P m' : ℕ) [NeZero P] (i : ι) :
    Function.Injective (mulIncTuple (K := K) (α := α) P m' i) :=
  mulIncTupleHom_injective P m'

variable [NumberField K]

lemma tap_pull_mulIncTuple {α : Type} [Fintype α] (P m' : ℕ) [NeZero P] [NeZero m']
    {H : ℝ} (hH : 0 ≤ H) :
    (BProbe.tap H : BProbe L I (fun _ => α → ModO K (P * m'))).pull (mulIncTuple P m') =
      BProbe.tap H := by
  refine le_antisymm ((le_tap hH).mpr ((ceil_tap hH).pull hH _)) ?_
  have h1 := tap_pull_le (L := L) (I := I) hH (AddMonoidHom.id (α → ModO K m'))
    (mulIncTupleHom P m') fun x hx =>
      mulIncTupleHom_injective P m' (hx.trans (map_zero _).symm)
  rwa [pull_id] at h1

lemma tap_pull_mulInc (P m' : ℕ) [NeZero P] [NeZero m'] {H : ℝ} (hH : 0 ≤ H) :
    (BProbe.tap H : BProbe L I (fun _ => ModO K (P * m'))).pull (fun _ => mulInc P m') =
      BProbe.tap H := by
  refine le_antisymm ((le_tap hH).mpr ((ceil_tap hH).pull hH _)) ?_
  have h1 := tap_pull_le (L := L) (I := I) hH (AddMonoidHom.id (ModO K m'))
    (mulInc P m') fun x hx => mulInc_injective P m' (hx.trans (map_zero _).symm)
  rwa [pull_id] at h1

lemma cap_tap_modO_tuple {α : Type} [Fintype α] (m : ℕ) [NeZero m] {H : ℝ} (hH : 0 ≤ H) :
    (BProbe.tap H : BProbe L I (fun _ => α → ModO K m)).cap =
      H * (Fintype.card α : ℝ) * (Module.finrank ℚ K : ℝ) * Real.log (m : ℝ) := by
  rw [cap_tap hH, Nat.card_fun, ModO.card, Nat.card_eq_fintype_card,
    Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
  ring

lemma cap_tap_modO (m : ℕ) [NeZero m] {H : ℝ} (hH : 0 ≤ H) :
    (BProbe.tap H : BProbe L I (fun _ => ModO K m)).cap =
      H * (Module.finrank ℚ K : ℝ) * Real.log (m : ℝ) := by
  rw [cap_tap hH, ModO.card, Nat.cast_pow, Real.log_pow]
  ring

/-- Prefix capacity splitting on `α → ModO K (P * m')`:
`(tap H).pull (mulIncTuple P m')` has capacity `(tap H).cap - (prefix_P).cap` and
`(prefix_P).pull (mulIncTuple P m') = ⊥`. -/
theorem prefix_split_modO_tuple {α : Type} [Fintype α] (P m' : ℕ) [NeZero P] [NeZero m']
    {H : ℝ} (hH : 0 ≤ H) :
    let F : BProbe L I (fun _ => α → ModO K (P * m')) :=
      (BProbe.tap H).pull (FlagOverlap.lower (dvd_mul_right P m'))
    let G : BProbe L I (fun _ => α → ModO K (P * m')) := BProbe.tap H
    F ≤ G ∧
    F.pull (mulIncTuple P m') = ⊥ ∧
    (G.pull (mulIncTuple P m')).cap = G.cap - F.cap := by
  intro F G
  refine ⟨(le_tap hH).mpr ((ceil_tap hH).pull hH _), ?_, ?_⟩
  · dsimp only [F]
    rw [pull_pull]
    have h0 : (BProbe.tap H : BProbe L I (fun _ => α → ModO K P)).pull
        (fun i => (FlagOverlap.lower (dvd_mul_right P m') i).comp (mulIncTuple P m' i)) =
        (BProbe.tap H).pull (0 : ∀ _ : ι, (α → ModO K m') →+ (α → ModO K P)) :=
      pull_congr _ (Eventually.of_forall fun _ x => funext fun a => reduce_mulInc_zero P m' (x a))
    rw [h0, pull_zero]
  · dsimp only [F, G]
    rw [tap_pull_mulIncTuple P m' hH,
      cap_pull _ _ (FlagOverlap.surj_lower α (dvd_mul_right P m')),
      cap_tap_modO_tuple m' hH, cap_tap_modO_tuple (P * m') hH, cap_tap_modO_tuple P hH,
      Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne P))
        (Nat.cast_ne_zero.mpr (NeZero.ne m'))]
    ring

/-- **Coordinate-wise Modulus Extension on `α → ModO K m'`**:
for ANY `q ∣ m'` (no coprimality needed!), any coordinate tap depths `0 ≤ w a ≤ H`, and
any probe `M ≤ (tap H).pull (lower hd)`, replacing the full `ModO K m'` taps `B` by their
modulo-`q` reductions `A` preserves both `(B ⊔ M).cap - B.cap` and `B ⊓ M`! -/
theorem modulus_extension_coord {α : Type} [Fintype α] {q m' : ℕ} [NeZero q] [NeZero m']
    (hd : q ∣ m') {H : ℝ} (hH : 0 ≤ H) (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hwH : ∀ a, w a ≤ H)
    {M : BProbe L I (fun _ => α → ModO K m')}
    (hM : M ≤ (BProbe.tap H).pull (FlagOverlap.lower hd)) :
    let B : BProbe L I (fun _ => α → ModO K m') :=
      Finset.univ.sup fun a : α => (BProbe.tap (w a)).pull (fun _ => Pi.evalAddMonoidHom _ a)
    let A : BProbe L I (fun _ => α → ModO K m') :=
      (Finset.univ.sup fun a : α =>
        (BProbe.tap (w a) : BProbe L I (fun _ => ModO K q)).pull (fun _ => Pi.evalAddMonoidHom _ a)).pull
        (FlagOverlap.lower hd)
    ((B ⊔ M).cap - B.cap = (A ⊔ M).cap - A.cap) ∧ (B ⊓ M = A ⊓ M) := by
  intro B A
  let K_top : BProbe L I (fun _ => α → ModO K m') := (BProbe.tap H).pull (FlagOverlap.lower hd)
  have hA_eq : A = Finset.univ.sup fun a : α =>
      ((BProbe.tap (w a) : BProbe L I (fun _ => ModO K q)).pull (down hd)).pull
        (fun _ => Pi.evalAddMonoidHom _ a) := by
    dsimp only [A]
    rw [pull_finset_sup]
    refine Finset.sup_congr rfl fun a _ => ?_
    rw [pull_pull, pull_pull]
    exact pull_congr _ (Eventually.of_forall fun _ _ => rfl)
  have hK_eq : K_top = Finset.univ.sup fun a : α =>
      ((BProbe.tap H : BProbe L I (fun _ => ModO K q)).pull (down hd)).pull
        (fun _ => Pi.evalAddMonoidHom _ a) := by
    have htap_pi : (BProbe.tap H : BProbe L I (fun _ => α → ModO K q)) =
        Finset.univ.sup fun a : α =>
          (BProbe.tap H : BProbe L I (fun _ => ModO K q)).pull (fun _ => Pi.evalAddMonoidHom _ a) := by
      refine (eq_of_cap_le (Finset.sup_le fun a _ => (le_tap hH).mpr ((ceil_tap hH).pull hH _)) ?_).symm
      rw [cap_pi_sup, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        cap_tap_modO q hH, cap_tap_modO_tuple q hH]
      ring_nf; exact le_rfl
    dsimp only [K_top]
    rw [htap_pi, pull_finset_sup]
    refine Finset.sup_congr rfl fun a _ => ?_
    rw [pull_pull, pull_pull]
    exact pull_congr _ (Eventually.of_forall fun _ _ => rfl)
  -- Check `A ≤ B`, `A ≤ K_top`, and `(B ⊔ K_top).cap - K_top.cap = B.cap - A.cap`!
  have hAB : A ≤ B := by
    rw [hA_eq]
    refine Finset.sup_mono_fun fun a _ => pull_mono _ ((le_tap (hw0 a)).mpr ((ceil_tap (hw0 a)).pull (hw0 a) _))
  have hAK : A ≤ K_top := by
    rw [hA_eq, hK_eq]
    refine Finset.sup_mono_fun fun a _ => pull_mono _ (pull_mono _ (tap_mono (hwH a)))
  have hsingle : ∀ a : α,
      ((BProbe.tap (w a) : BProbe L I (fun _ => ModO K m')) ⊔
          ((BProbe.tap H : BProbe L I (fun _ => ModO K q)).pull (down hd))).cap -
        ((BProbe.tap H : BProbe L I (fun _ => ModO K q)).pull (down hd)).cap =
      (BProbe.tap (w a) : BProbe L I (fun _ => ModO K m')).cap -
        ((BProbe.tap (w a) : BProbe L I (fun _ => ModO K q)).pull (down hd)).cap := fun a => by
    obtain ⟨m'', hm''⟩ := hd
    have hm''_ne : m'' ≠ 0 := right_ne_zero_of_mul (hm'' ▸ NeZero.ne m')
    have : NeZero m'' := ⟨hm''_ne⟩
    have hH0 : 0 ≤ H := (hw0 a).trans (hwH a)
    have hsingle_mul :
        ((BProbe.tap (w a) : BProbe L I (fun _ => ModO K (q * m''))) ⊔
            ((BProbe.tap H : BProbe L I (fun _ => ModO K q)).pull (down (dvd_mul_right q m'')))).cap -
          ((BProbe.tap H : BProbe L I (fun _ => ModO K q)).pull (down (dvd_mul_right q m''))).cap =
        (BProbe.tap (w a) : BProbe L I (fun _ => ModO K (q * m''))).cap -
          ((BProbe.tap (w a) : BProbe L I (fun _ => ModO K q)).pull (down (dvd_mul_right q m''))).cap := by
      let F1 : BProbe L I (fun _ => ModO K (q * m'')) :=
        (BProbe.tap H).pull (down (dvd_mul_right q m''))
      let G1 : BProbe L I (fun _ => ModO K (q * m'')) := BProbe.tap H
      have hF1_le : F1 ≤ G1 := (le_tap hH0).mpr ((ceil_tap hH0).pull hH0 _)
      have hF1_0 : F1.pull (fun _ => mulInc q m'') = ⊥ := by
        dsimp only [F1]; rw [pull_pull]
        have h0 : (BProbe.tap H : BProbe L I (fun _ => ModO K q)).pull
            (fun i => (down (dvd_mul_right q m'') i).comp (mulInc q m'')) =
            (BProbe.tap H).pull (0 : ∀ _ : ι, ModO K m'' →+ ModO K q) :=
          pull_congr _ (Eventually.of_forall fun _ x => reduce_mulInc_zero q m'' x)
        rw [h0, pull_zero]
      have hG1_cap : (G1.pull (fun _ => mulInc q m'')).cap = G1.cap - F1.cap := by
        dsimp only [F1, G1]
        rw [tap_pull_mulInc q m'' hH0, cap_pull _ _ (surj_down (dvd_mul_right q m'')),
          cap_tap_modO m'' hH0, cap_tap_modO (q * m'') hH0, cap_tap_modO q hH0,
          Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne q))
            (Nat.cast_ne_zero.mpr (NeZero.ne m''))]
        ring
      have hprem := (prefix_removal_cap_inf (fun _ => mulInc q m'') hF1_le hF1_0 hG1_cap
        (tap_mono (hwH a) : BProbe.tap (w a) ≤ G1)).2
      have hpull_w : ((BProbe.tap (w a) : BProbe L I (fun _ => ModO K (q * m''))).pull
          (fun _ => mulInc q m'')).cap =
          (BProbe.tap (w a) : BProbe L I (fun _ => ModO K m'')).cap := by
        rw [tap_pull_mulInc q m'' (hw0 a)]
      rw [hprem, hpull_w, cap_pull _ _ (surj_down (dvd_mul_right q m'')),
        cap_tap_modO m'' (hw0 a), cap_tap_modO (q * m'') (hw0 a), cap_tap_modO q (hw0 a),
        Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne q))
          (Nat.cast_ne_zero.mpr (NeZero.ne m''))]
      ring
    subst hm''
    exact hsingle_mul
  have hBK : (B ⊔ K_top).cap - K_top.cap = B.cap - A.cap := by
    let f_sup (a : α) : BProbe L I (fun _ => α → ModO K m') :=
      ((BProbe.tap (w a) : BProbe L I (fun _ => ModO K m')) ⊔
        ((BProbe.tap H : BProbe L I (fun _ => ModO K q)).pull (down hd))).pull
        (fun _ => Pi.evalAddMonoidHom _ a)
    let f_B (a : α) : BProbe L I (fun _ => α → ModO K m') :=
      (BProbe.tap (w a) : BProbe L I (fun _ => ModO K m')).pull (fun _ => Pi.evalAddMonoidHom _ a)
    let f_K (a : α) : BProbe L I (fun _ => α → ModO K m') :=
      ((BProbe.tap H : BProbe L I (fun _ => ModO K q)).pull (down hd)).pull
        (fun _ => Pi.evalAddMonoidHom _ a)
    have hBK_eq : B ⊔ K_top = Finset.univ.sup f_sup := by
      change (Finset.univ.sup f_B) ⊔ K_top = Finset.univ.sup f_sup
      rw [hK_eq]
      change (Finset.univ.sup f_B) ⊔ (Finset.univ.sup f_K) = Finset.univ.sup f_sup
      apply le_antisymm
      · exact sup_le
          (Finset.sup_le fun a _ => (pull_mono _ le_sup_left).trans (Finset.le_sup (f := f_sup) (Finset.mem_univ a)))
          (Finset.sup_le fun a _ => (pull_mono _ le_sup_right).trans (Finset.le_sup (f := f_sup) (Finset.mem_univ a)))
      · exact Finset.sup_le fun a _ => by
          have hp : f_sup a = f_B a ⊔ f_K a := pull_sup _ _ _
          rw [hp]
          exact sup_le ((Finset.le_sup (f := f_B) (Finset.mem_univ a)).trans le_sup_left)
            ((Finset.le_sup (f := f_K) (Finset.mem_univ a)).trans le_sup_right)
    rw [hBK_eq]
    have hcap_BK : (Finset.univ.sup f_sup).cap =
        ∑ a : α, ((BProbe.tap (w a) : BProbe L I (fun _ => ModO K m')) ⊔
          ((BProbe.tap H : BProbe L I (fun _ => ModO K q)).pull (down hd))).cap :=
      cap_pi_sup _
    have hcap_K : K_top.cap =
        ∑ a : α, ((BProbe.tap H : BProbe L I (fun _ => ModO K q)).pull (down hd)).cap := by
      rw [hK_eq]; exact cap_pi_sup _
    have hcap_A : A.cap =
        ∑ a : α, ((BProbe.tap (w a) : BProbe L I (fun _ => ModO K q)).pull (down hd)).cap := by
      rw [hA_eq]; exact cap_pi_sup _
    have hcap_B : B.cap =
        ∑ a : α, (BProbe.tap (w a) : BProbe L I (fun _ => ModO K m')).cap :=
      cap_pi_sup _
    rw [hcap_BK, hcap_K, hcap_A, hcap_B, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => hsingle a
  exact modulus_extension hAB hAK hM hBK

end ModOPrefix

/-! ### 3.4 Proposition `prop:B2` (Self-Overlap & `rem:B6truncated` Part 1) -/

section PropB2

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)

/-- **`rem:B6truncated` (Part 1, single input at arbitrary depth `H > 0`)**:
on `ModO K (P * m')` with `p^{b.n} ∣ m'`, for any partition `D_k` of a fundamental period `D₀`
and any scalar jet profile `req_k`, the self-overlap with the prefix `b_pre` modulo `P` at depth `H`
equals `D_{v,H}(P) - D_{v,H}(1)` and `(J.pull (mulBy P)).cap = H B(q) - D_{v,H}(P)`. -/
theorem rem_B6truncated_self (I : Sector)
    {D₀ : Band} (hD₀ : Period v.resPrime D₀)
    {ι_p : Type*} [Fintype ι_p] (D_k : ι_p → Band)
    (hD_disj : Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ))
    (hD_union : (⋃ k ∈ (Finset.univ : Finset ι_p), (D_k k : Set ℝ)) = (D₀ : Set ℝ))
    {α_k : ι_p → Type*} [∀ k, Fintype (α_k k)]
    (req_k : ∀ k : ι_p, LocalReq v.resPrime K (α_k k) 1)
    (hrow_k : ∀ k a, (req_k k).row a 0 = 1)
    (P m' : ℕ) [NeZero P] [NeZero m'] (hd : v.resPrime.val ^ b.n ∣ m')
    {H : ℝ} (hH : 0 < H) (hle_H : D₀.hi * H ≤ b.energy)
    (hprec : ∀ k : ι_p, ∀ a : α_k k, 0 < (req_k k).order a →
      ((req_k k).slot a).1 ≤ b.shifts ∧ 2 * (req_k k).order a ≤ b.n ∧
      ∃ n : ℕ, (req_k k).order a + n - 1 ≤ b.n ∧
        (v.resPrime.val : ℝ) ^ ((req_k k).slot a).1 * ((D_k k).hi * H) ≤ (n : ℝ) * Real.log v.resPrime.val) :
    let J_p : BProbe Z.series I (fun _ => ModO K (v.resPrime.val ^ b.n)) :=
      Finset.univ.sup fun k : ι_p =>
        (Finset.univ.filter fun a : α_k k => 0 < (req_k k).order a).sup fun a =>
          ((buildFrame Z b hκ).jet I ((req_k k).slot a) ((req_k k).order a) (Strip.rect b (D_k k) H)).pull
            (fun j => (Build.lit Z b j).toAddMonoidHom)
    let J : BProbe Z.series I (fun _ => ModO K (P * m')) :=
      J_p.pull (down (hd.trans (dvd_mul_left m' P)))
    let b_pre : BProbe Z.series I (fun _ => ModO K (P * m')) :=
      (BProbe.tap H).pull (down (dvd_mul_right P m'))
    (J.pull (mulBy (P : 𝓞 K))).cap =
      ∑ k : ι_p,
        (H * (totalOrder (req_k k) : ℝ) * (D_k k).len -
          ∫ u in (D_k k : Set ℝ), truncColength (req_k k) P (u * H) (fun _ => 0) * u⁻¹ ∂logHaar) ∧
    (J ⊓ b_pre).cap =
      (∑ k : ι_p, ∫ u in (D_k k : Set ℝ), truncColength (req_k k) P (u * H) (fun _ => 0) * u⁻¹ ∂logHaar) -
      (∑ k : ι_p, ∫ u in (D_k k : Set ℝ), truncColength (req_k k) 1 (u * H) (fun _ => 0) * u⁻¹ ∂logHaar) := by
  intro J_p J b_pre
  -- Evaluate `(J_p.pull (mulBy Q)).cap` for any `Q : ℕ` via `lem_B6cost_std` with `r = 1, w = 0`.
  have hcap_Jp : ∀ Q : ℕ,
      (J_p.pull (mulBy (Q : 𝓞 K))).cap =
        ∑ k : ι_p,
          (H * (totalOrder (req_k k) : ℝ) * (D_k k).len -
            ∫ u in (D_k k : Set ℝ), truncColength (req_k k) Q (u * H) (fun _ => 0) * u⁻¹ ∂logHaar) := fun Q => by
    let rowInt (k : ι_p) (_ : α_k k) (_ : Fin 1) : 𝓞 K := 1
    have hrow : ∀ k a j, (req_k k).row a j = (fontaineModel v.resPrime).const K (rowInt k a j) := fun k a j => by
      rw [Fin.eq_zero j, hrow_k k a, map_one]
    have hcost := lem_B6cost_std Z hκ b I hD₀ D_k hD_disj hD_union rowInt req_k hrow Q hH
      (fun _ => 0) (fun _ => le_rfl) (fun _ => hH.le) hle_H hprec
    have hG_bot : (Finset.univ.sup fun j : Fin 1 =>
        (BProbe.tap (0 : ℝ) : BProbe Z.series I (fun _ => ModO K (v.resPrime.val ^ b.n))).pull
          (fun _ => Pi.evalAddMonoidHom _ j)) = ⊥ := by
      simp [tap_zero]
    dsimp only at hcost
    rw [hG_bot, bot_sup_eq, cap_bot, sub_zero] at hcost
    simp only [mul_zero] at hcost
    let ev0 : ∀ _ : Z.ι, (Fin 1 → ModO K (v.resPrime.val ^ b.n)) →+ ModO K (v.resPrime.val ^ b.n) :=
      fun _ => Pi.evalAddMonoidHom _ 0
    have hsurj : ∀ᶠ i : Z.ι in Z.U, Function.Surjective (ev0 i) :=
      Eventually.of_forall fun _ x => ⟨fun _ => x, rfl⟩
    have hpull_eq : (J_p.pull (mulBy (Q : 𝓞 K))).pull ev0 =
        (Finset.univ.sup fun k : ι_p =>
          (Finset.univ.filter fun a : α_k k => 0 < (req_k k).order a).sup fun a =>
            (((buildFrame Z b hκ).jet I ((req_k k).slot a) ((req_k k).order a) (Strip.rect b (D_k k) H)).pull
              (fun j => (Build.lit Z b j).toAddMonoidHom)).pull (fun _ => rowModO (rowInt k a))).pull
          (mulTuple Z Q) := by
      dsimp only [J_p]
      rw [pull_finset_sup, pull_finset_sup, pull_finset_sup]
      refine Finset.sup_congr rfl fun k _ => ?_
      rw [pull_finset_sup, pull_finset_sup, pull_finset_sup]
      refine Finset.sup_congr rfl fun a _ => ?_
      let J0 := ((buildFrame Z b hκ).jet I ((req_k k).slot a) ((req_k k).order a) (Strip.rect b (D_k k) H)).pull
        (fun j => (Build.lit Z b j).toAddMonoidHom)
      change (J0.pull (mulBy (Q : 𝓞 K))).pull ev0 = (J0.pull (fun _ => rowModO (rowInt k a))).pull (mulTuple Z Q)
      rw [pull_pull J0, pull_pull J0]
      refine pull_congr J0 (Eventually.of_forall fun _ x => ?_)
      change modO _ (Q : 𝓞 K) * x 0 = ∑ j : Fin 1, modO _ (1 : 𝓞 K) * (modO _ (Q : 𝓞 K) * x j)
      simp [Finset.univ_unique, Fin.default_eq_zero]
    rw [← cap_pull ev0 (J_p.pull (mulBy (Q : 𝓞 K))) hsurj, hpull_eq]
    exact hcost
  -- Pullback by `down` preserves capacity and commutes with `mulBy P`.
  have hJ_cap : J.cap = (J_p.pull (mulBy ((1 : ℕ) : 𝓞 K))).cap := by
    dsimp only [J]
    rw [cap_pull _ _ (surj_down _), Nat.cast_one]
    have h1 : J_p.pull (mulBy (1 : 𝓞 K)) = J_p :=
      (pull_congr J_p (Eventually.of_forall fun _ x => by
        change modO _ (1 : 𝓞 K) * x = x; rw [map_one, one_mul])).trans (pull_id J_p)
    rw [h1]
  have hJP_cap : (J.pull (mulBy (P : 𝓞 K))).cap = (J_p.pull (mulBy (P : 𝓞 K))).cap := by
    dsimp only [J]
    rw [down_mulBy, cap_pull _ _ (surj_down _)]
  -- Prefix removal at `P` on `ModO K (P * m')`: `(J ⊓ b_pre).cap = J.cap - (J.pull mulInc).cap`.
  have hJp_le : J_p ≤ BProbe.tap H := by
    refine Finset.sup_le fun k _ => Finset.sup_le fun a _ => ?_
    refine (le_tap hH.le).mpr (((buildFrame Z b hκ).ceil_jet I _ _ ((Strip.le_rect hH.le).mp le_rfl).2).pull hH.le _)
  have hJ_le : J ≤ BProbe.tap H := by
    dsimp only [J]
    exact (pull_mono _ hJp_le).trans ((le_tap hH.le).mpr ((ceil_tap hH.le).pull hH.le _))
  have hb_le : b_pre ≤ BProbe.tap H := (le_tap hH.le).mpr ((ceil_tap hH.le).pull hH.le _)
  have hb_0 : b_pre.pull (fun _ => mulInc P m') = ⊥ := by
    dsimp only [b_pre]; rw [pull_pull]
    have h0 : (BProbe.tap H : BProbe Z.series I (fun _ => ModO K P)).pull
        (fun i => (down (dvd_mul_right P m') i).comp (mulInc P m')) =
        (BProbe.tap H).pull (0 : ∀ _ : Z.ι, ModO K m' →+ ModO K P) :=
      pull_congr _ (Eventually.of_forall fun _ x => reduce_mulInc_zero P m' x)
    rw [h0, pull_zero]
  have hG_cap : ((BProbe.tap H : BProbe Z.series I (fun _ => ModO K (P * m'))).pull
      (fun _ => mulInc P m')).cap =
      (BProbe.tap H : BProbe Z.series I (fun _ => ModO K (P * m'))).cap - b_pre.cap := by
    dsimp only [b_pre]
    rw [tap_pull_mulInc P m' hH.le, cap_pull _ _ (surj_down (dvd_mul_right P m')),
      cap_tap_modO m' hH.le, cap_tap_modO (P * m') hH.le, cap_tap_modO P hH.le,
      Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne P))
        (Nat.cast_ne_zero.mpr (NeZero.ne m'))]
    ring
  have hprem := (prefix_removal_cap_inf (fun _ => mulInc P m') hb_le hb_0 hG_cap hJ_le).1
  have hJ_inc : J.pull (fun _ => mulInc P m') = (J_p.pull (mulBy (P : 𝓞 K))).pull (down hd) := by
    dsimp only [J]
    rw [pull_pull, pull_pull]
    refine pull_congr J_p (Eventually.of_forall fun _ x => ?_)
    exact reduce_mulInc_of_dvd hd x
  refine ⟨hJP_cap.trans (hcap_Jp P), ?_⟩
  rw [hprem, hJ_inc, cap_pull _ _ (surj_down hd), hJ_cap, hcap_Jp 1, hcap_Jp P]
  simp only [Finset.sum_sub_distrib]
  ring

/-- **`prop:B2 (i)` (Stabilized self-overlap with prefix)**:
under distinct-slot independence (`req_k k` `Indep`), when `H` exceeds the uniform linear
threshold `C (1 + val_{OC}(P))`,
- `J.cap = ∑ k, (H * totalOrder (req_k k) * (D_k k).len - (D_k k).width * pairContactSum ...)`,
- `(J.pull (mulBy P)).cap = J.cap - val_{OC}(P) * R(q)`,
- `(J ⊓ b_pre).cap = val_{OC}(P) * R(q)`. -/
theorem prop_B2_part1 (I : Sector)
    {D₀ : Band} (hD₀ : Period v.resPrime D₀)
    {ι_p : Type*} [Fintype ι_p] (D_k : ι_p → Band)
    (hD_disj : Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ))
    (hD_union : (⋃ k ∈ (Finset.univ : Finset ι_p), (D_k k : Set ℝ)) = (D₀ : Set ℝ))
    {α_k : ι_p → Type*} [∀ k, Fintype (α_k k)] [∀ k, LinearOrder (α_k k)]
    (req_k : ∀ k : ι_p, LocalReq v.resPrime K (α_k k) 1)
    (hInd_k : ∀ k : ι_p, (req_k k).Indep)
    (hrow_k : ∀ k a, (req_k k).row a 0 = 1)
    (P m' : ℕ) [NeZero P] [NeZero m'] (hd : v.resPrime.val ^ b.n ∣ m')
    {H : ℝ} (hH : 0 < H) (hle_H : D₀.hi * H ≤ b.energy)
    (hprec : ∀ k : ι_p, ∀ a : α_k k, 0 < (req_k k).order a →
      ((req_k k).slot a).1 ≤ b.shifts ∧ 2 * (req_k k).order a ≤ b.n ∧
      ∃ n : ℕ, (req_k k).order a + n - 1 ≤ b.n ∧
        (v.resPrime.val : ℝ) ^ ((req_k k).slot a).1 * ((D_k k).hi * H) ≤ (n : ℝ) * Real.log v.resPrime.val)
    (hstab : ∀ k : ι_p,
      pairContactSum (p := v.resPrime) (K := K) (req_k k).slot (fun a => ((req_k k).order a : ℝ)) +
        (valDomainOC v.resPrime).val (P : OC v.resPrime) *
          ∑ a : α_k k, ((req_k k).order a : ℝ) * ((v.resPrime.val : ℝ) ^ ((req_k k).slot a).1)⁻¹ <
        (D_k k).lo * H) :
    let J_p : BProbe Z.series I (fun _ => ModO K (v.resPrime.val ^ b.n)) :=
      Finset.univ.sup fun k : ι_p =>
        (Finset.univ.filter fun a : α_k k => 0 < (req_k k).order a).sup fun a =>
          ((buildFrame Z b hκ).jet I ((req_k k).slot a) ((req_k k).order a) (Strip.rect b (D_k k) H)).pull
            (fun j => (Build.lit Z b j).toAddMonoidHom)
    let J : BProbe Z.series I (fun _ => ModO K (P * m')) :=
      J_p.pull (down (hd.trans (dvd_mul_left m' P)))
    let b_pre : BProbe Z.series I (fun _ => ModO K (P * m')) :=
      (BProbe.tap H).pull (down (dvd_mul_right P m'))
    let B_q : ℝ := ∑ k : ι_p, (totalOrder (req_k k) : ℝ) * (D_k k).len
    let C_q : ℝ := ∑ k : ι_p, (D_k k).width *
      pairContactSum (p := v.resPrime) (K := K) (req_k k).slot (fun a => ((req_k k).order a : ℝ))
    let R_q : ℝ := ∑ k : ι_p, (D_k k).width *
      ∑ a : α_k k, ((req_k k).order a : ℝ) * ((v.resPrime.val : ℝ) ^ ((req_k k).slot a).1)⁻¹
    (J.pull (mulBy (P : 𝓞 K))).cap = H * B_q - C_q - (valDomainOC v.resPrime).val (P : OC v.resPrime) * R_q ∧
    (J ⊓ b_pre).cap = (valDomainOC v.resPrime).val (P : OC v.resPrime) * R_q := by
  intro J_p J b_pre B_q C_q R_q
  obtain ⟨hJP, hinf⟩ := rem_B6truncated_self Z hκ b I hD₀ D_k hD_disj hD_union req_k hrow_k P m' hd hH hle_H hprec
  have hloc0 : ∀ k : ι_p,
      localColength (req_k k) (hInd_k k) (fun _ => 0) =
        pairContactSum (p := v.resPrime) (K := K) (req_k k).slot (fun a => ((req_k k).order a : ℝ)) := fun k => by
    have hz : (fun _ : Fin 1 => (0 : ℝ)) = fun _ => (valDomainV0 v.resPrime).val (1 : V0 v.resPrime) := by
      ext _; exact (valDomainV0 v.resPrime).val_one.symm
    rw [hz, localColength_val (req_k k) (hInd_k k) (fun _ => (1 : V0 v.resPrime)) (fun _ => one_ne_zero),
      localColengthVal_scalar_eq_pairContactSum (req_k k) (hInd_k k) (hrow_k k)]
  have hInd_scale : ∀ (Q : ℕ), Q ≠ 0 → ∀ k : ι_p, ((req_k k).scaleNat Q).Indep := fun Q hQ k a ha => by
    obtain ⟨w, hw_ne, hw_kill⟩ := hInd_k k a ha
    have hQ_oc : (Q : OC v.resPrime) ≠ 0 := fun h0 =>
      hQ (Nat.cast_eq_zero (R := ℂ_[v.resPrime]).mp
        (by rw [← map_natCast (OC v.resPrime).subtype Q]; exact congrArg Subtype.val h0))
    refine ⟨w, ?_, fun b hba hslot hb => ?_⟩
    · change evOC (p := v.resPrime) (K := K) ((req_k k).slot a).1 ((req_k k).slot a).2
        (∑ j, (Q : SCoef v.resPrime K) * (req_k k).row a j * w j) ≠ 0
      simp only [mul_assoc, ← Finset.mul_sum, map_mul, map_natCast]
      exact mul_ne_zero hQ_oc hw_ne
    · change ∑ j, (Q : SCoef v.resPrime K) * (req_k k).row b j * w j = 0
      simp only [mul_assoc, ← Finset.mul_sum, hw_kill b hba hslot hb, mul_zero]
  have hstP := lem_B6cost_stable D_k req_k hInd_k (NeZero.ne P) (hInd_scale P (NeZero.ne P))
    hH (fun _ => 0) (fun _ => le_rfl) fun k => by
      rw [hloc0 k]; exact ⟨hstab k, fun _ => by simpa only [sub_zero] using hstab k⟩
  have hst1 := lem_B6cost_stable D_k req_k hInd_k one_ne_zero (hInd_scale 1 one_ne_zero)
    hH (fun _ => 0) (fun _ => le_rfl) fun k => by
      rw [hloc0 k, Nat.cast_one, (valDomainOC v.resPrime).val_one, zero_mul, add_zero]
      have hnn : 0 ≤ (valDomainOC v.resPrime).val (P : OC v.resPrime) *
          ∑ a : α_k k, ((req_k k).order a : ℝ) * ((v.resPrime.val : ℝ) ^ ((req_k k).slot a).1)⁻¹ :=
        mul_nonneg ((valDomainOC v.resPrime).val_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
      exact ⟨by linarith [hstab k], fun _ => by simpa only [sub_zero] using (by linarith [hstab k])⟩
  simp only [mul_zero] at hstP hst1
  have hconst_int : ∑ k : ι_p, ∫ u in (D_k k : Set ℝ),
      localColength (req_k k) (hInd_k k) (fun _ => 0) * u⁻¹ ∂logHaar = C_q := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hloc0 k, integral_const_mul, (D_k k).integral_inv, mul_comm]
  rw [hconst_int] at hstP hst1
  rw [Nat.cast_one, (valDomainOC v.resPrime).val_one, zero_mul, add_zero] at hst1
  have hB_eq : ∑ k : ι_p, H * (totalOrder (req_k k) : ℝ) * (D_k k).len = H * B_q := by
    dsimp only [B_q]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨?_, ?_⟩
  · rw [hJP, Finset.sum_sub_distrib, hB_eq, hstP]
    dsimp only [R_q]; ring
  · rw [hinf, hstP, hst1]
    dsimp only [R_q]; ring

set_option maxHeartbeats 800000 in
/-- Abstract frame-level depth loss bound under `T.C.star (T.P.of P)`:
proved for an arbitrary `Frame` so the kernel never unfolds `buildFrame`. -/
private lemma jet_le_star_nat {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {b : Budget p} {Pr : Prism p K} (T : Frame L Pr b)
    (I : Sector) (D : Band) (τ : AlignedSlot p K) (q P : ℕ) [NeZero P]
    {U H : ℝ} (hU : 0 ≤ U) (hH : 0 ≤ H)
    (hle_U : D.hi * U ≤ b.energy) (hle_H : D.hi * H ≤ b.energy)
    (hs : τ.1 ≤ b.shifts) (hq : 2 * q ≤ b.n)
    (hdepth : U + (q : ℝ) * (valDomainOC p).val (P : OC p) / ((p.val : ℝ) ^ τ.1 * D.lo) ≤ H) :
    T.jet I τ q (Strip.rect b D U) ≤ T.C.star (Pr.of (P : 𝓞 K)) (T.jet I τ q (Strip.rect b D H)) := by
  have hP_cast : τ.2 ((P : 𝓞 K) : K) = (P : ℂ_[p]) := by simp
  have hP_ev : Pr.ev τ (Pr.of (P : 𝓞 K)) ≠ 0 := by
    rw [Pr.ev_of, hP_cast]
    exact Nat.cast_ne_zero.mpr (NeZero.ne P)
  obtain ⟨z, c', hz_teich, hz_ne, hz_w, hdvd⟩ :=
    common_teich_weighted Pr ({()} : Finset Unit) (fun _ => τ) (fun _ => q) (Pr.of (P : 𝓞 K))
      (fun _ _ => hP_ev)
  simp only [Finset.sum_singleton, Finset.prod_singleton] at hz_w hdvd
  have hw_P : Pr.w τ (Pr.of (P : 𝓞 K)) = (valDomainOC p).val (P : OC p) / (p.val : ℝ) ^ τ.1 := by
    have hP_oc : (P : OC p) ≠ 0 := fun h0 =>
      NeZero.ne P (Nat.cast_eq_zero (R := ℂ_[p]).mp
        (by rw [← map_natCast (OC p).subtype P]; exact congrArg Subtype.val h0))
    have hval : (valDomainOC p).val (P : OC p) = -Real.log ‖(P : ℂ_[p])‖ := by
      simp [valDomainOC, hP_oc]
    rw [Prism.w, Pr.ev_of, hP_cast, hval]
  have hstrip_le : Strip.rect b D U ≤ (Strip.rect b D H).tilt (Pr.w τ z) := by
    have hflatU := Strip.rect_flat (b := b) (D := D) hU hle_U
    have hflatH := Strip.rect_flat (b := b) (D := D) hH hle_H
    have hwz_nn : 0 ≤ Pr.w τ z := Pr.w_nonneg τ z
    refine Strip.le_of_pos fun u hu => ?_
    rw [Strip.tilt_apply _ hwz_nn hu]
    by_cases hmem : u ∈ D
    · rw [hflatU.of_mem hmem, hflatH.of_mem hmem]
      refine le_max_of_le_right ?_
      rw [hz_w τ, hw_P, mul_div_assoc', div_div]
      have h1 : (q : ℝ) * (valDomainOC p).val (P : OC p) / ((p.val : ℝ) ^ τ.1 * u) ≤
          (q : ℝ) * (valDomainOC p).val (P : OC p) / ((p.val : ℝ) ^ τ.1 * D.lo) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (Nat.cast_nonneg q) ((valDomainOC p).val_nonneg _))
          (mul_pos (pow_pos (Nat.cast_pos.mpr p.prop.pos) _) D.pos)
          (mul_le_mul_of_nonneg_left hmem.1 (pow_nonneg (Nat.cast_nonneg _) _))
      linarith
    · rw [hflatU.onBand hmem]
      exact le_max_left _ _
  calc T.jet I τ q (Strip.rect b D U)
      ≤ T.jet I τ q ((Strip.rect b D H).tilt (Pr.w τ z)) := T.jet_mono I τ q hstrip_le
    _ = T.C.star z (T.jet I τ q (Strip.rect b D H)) := (T.jet_teich I τ q hz_teich hz_ne _).symm
    _ = T.C.star (Pr.of (P : 𝓞 K) * c') (T.jet I τ q (Strip.rect b D H)) :=
        star_congr' T I hs hq hdvd _
    _ = T.C.star (Pr.of (P : 𝓞 K)) (T.C.star c' (T.jet I τ q (Strip.rect b D H))) := by
        rw [mul_comm, Coeff.star_mul]
    _ ≤ T.C.star (Pr.of (P : 𝓞 K)) (T.jet I τ q (Strip.rect b D H)) :=
        T.C.star_mono (Pr.of (P : 𝓞 K)) (T.C.star_le (T.stable_jet I τ q _) c')

/-- **`prop:B2 (ii)` (Depth loss bound under multiplication by `P ≠ 0`)**:
for `U > 0`, `P ≠ 0`, and `H ≥ U + sup_{k, a} (q_{k, a} * val_{OC}(P) / (p^{s_{k, a}} * (D_k k).lo))`,
we have `J(q, U) ≤ J(q, H).pull (mulBy P)` on `ModO K m` (`p^{b.n} ∣ m`)! -/
theorem prop_B2_part2 (I : Sector)
    {ι_p : Type*} [Fintype ι_p] (D_k : ι_p → Band)
    {α_k : ι_p → Type*} [∀ k, Fintype (α_k k)]
    (slot_k : ∀ k : ι_p, α_k k → AlignedSlot v.resPrime K)
    (ord_k : ∀ k : ι_p, α_k k → ℕ)
    (P m : ℕ) [NeZero P] [NeZero m] (hd : v.resPrime.val ^ b.n ∣ m)
    {U H : ℝ} (hU : 0 ≤ U) (hH : 0 ≤ H)
    (hle_U : ∀ k : ι_p, (D_k k).hi * U ≤ b.energy)
    (hle_H : ∀ k : ι_p, (D_k k).hi * H ≤ b.energy)
    (hprec : ∀ k : ι_p, ∀ a : α_k k, 0 < ord_k k a →
      (slot_k k a).1 ≤ b.shifts ∧ 2 * ord_k k a ≤ b.n)
    (hdepth : ∀ k : ι_p, ∀ a : α_k k, 0 < ord_k k a →
      U + (ord_k k a : ℝ) * (valDomainOC v.resPrime).val (P : OC v.resPrime) /
          ((v.resPrime.val : ℝ) ^ (slot_k k a).1 * (D_k k).lo) ≤ H) :
    let J_at (t : ℝ) : BProbe Z.series I (fun _ => ModO K m) :=
      (Finset.univ.sup fun k : ι_p =>
        (Finset.univ.filter fun a : α_k k => 0 < ord_k k a).sup fun a =>
          ((buildFrame Z b hκ).jet I (slot_k k a) (ord_k k a) (Strip.rect b (D_k k) t)).pull
            (fun j => (Build.lit Z b j).toAddMonoidHom)).pull (down hd)
    J_at U ≤ (J_at H).pull (mulBy (P : 𝓞 K)) := by
  intro J_at
  dsimp only [J_at]
  rw [down_mulBy]
  refine pull_mono (down hd) ?_
  rw [pull_finset_sup]
  refine Finset.sup_mono_fun fun k _ => ?_
  rw [pull_finset_sup]
  refine Finset.sup_mono_fun fun a ha => ?_
  have hpos : 0 < ord_k k a := (Finset.mem_filter.mp ha).2
  obtain ⟨hs, hq⟩ := hprec k a hpos
  refine (pull_mono (fun j => (Build.lit Z b j).toAddMonoidHom)
    (jet_le_star_nat (buildFrame Z b hκ) I (D_k k) (slot_k k a) (ord_k k a) P
      hU hH (hle_U k) (hle_H k) hs hq (hdepth k a hpos))).trans_eq ?_
  exact ((buildFrame Z b hκ).lit_mulBy _ (P : 𝓞 K)).symm

end PropB2

end PrefixAndSelfOverlap

/-! ## Section 4 · Simultaneous Portal Overlap Above a Prefix (`thm:B4`, `rem:B6truncated`) -/

section ThmB4

/-! ### 4.1 Algebraic Digits Lemma (`eq:B6digits`) -/

section DigitsAlgebra

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- **`eq:B6digits` (algebraic core)**: for any finite set `τSet` of active slots with orders
`J τ ≥ 1`, `z ≠ 0` in `V0 p`, and `p^{τ.1} * val z ≤ n τ * log p`, we have
`p^l ∈ (∏_{τ ∈ τSet} ξ_τ^{J τ}, [z])` for every `l ≥ ∑_{τ ∈ τSet} (J τ + n τ - 1)`. -/
theorem pow_p_mem_span_prod_eta_teich
    (τSet : Finset (AlignedSlot p K)) (J n : AlignedSlot p K → ℕ)
    (hJ : ∀ τ ∈ τSet, 1 ≤ J τ)
    (z : V0 p) (hz : z ≠ 0)
    (hX : ∀ τ ∈ τSet, (p.val : ℝ) ^ τ.1 * (valDomainV0 p).val z ≤ (n τ : ℝ) * Real.log p.val)
    (l : ℕ) (hl : ∑ τ ∈ τSet, (J τ + n τ - 1) ≤ l) :
    let Tz : SCoef p K := (fontaineModel p).incl K (WittVector.teichmuller p.val z)
    (p.val : SCoef p K) ^ l ∈
      Ideal.span ({∏ τ ∈ τSet, etaSlot (p := p) (K := K) τ ^ J τ, Tz} : Set (SCoef p K)) := by
  intro Tz
  have hbase : ∀ S : Finset (AlignedSlot p K), S ⊆ τSet →
      (p.val : SCoef p K) ^ (∑ τ ∈ S, (J τ + n τ - 1)) ∈
        Ideal.span ({∏ τ ∈ S, etaSlot (p := p) (K := K) τ ^ J τ, Tz} : Set (SCoef p K)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty, pow_zero, Finset.prod_empty]
      exact Ideal.subset_span (Set.mem_insert 1 _)
    | @insert τ S hτ ih =>
      intro hsub
      have hτ_mem : τ ∈ τSet := hsub (Finset.mem_insert_self τ S)
      have hS_sub : S ⊆ τSet := (Finset.subset_insert τ S).trans hsub
      obtain ⟨η, hcong, _⟩ := lem_B2trunc_alg (p := p) (K := K) τ.1 τ.2 (J τ) (n τ) (J τ + n τ - 1)
        (hJ τ hτ_mem) le_rfl z hz (hX τ hτ_mem)
      obtain ⟨r₁, hr₁⟩ := Ideal.mem_span_singleton.mp hcong
      change (p.val : SCoef p K) ^ (J τ + n τ - 1) - η * etaSlot (p := p) (K := K) τ ^ J τ = Tz * r₁ at hr₁
      have hIH := ih hS_sub
      rw [Ideal.mem_span_pair] at hIH ⊢
      obtain ⟨a, r₂, h2⟩ := hIH
      refine ⟨a * η, r₁ * (a * ∏ τ' ∈ S, etaSlot (p := p) (K := K) τ' ^ J τ') +
        (η * etaSlot (p := p) (K := K) τ ^ J τ) * r₂ + Tz * r₁ * r₂, ?_⟩
      rw [Finset.sum_insert hτ, pow_add, Finset.prod_insert hτ]
      have h1 : (p.val : SCoef p K) ^ (J τ + n τ - 1) =
          η * etaSlot (p := p) (K := K) τ ^ J τ + Tz * r₁ := by
        linear_combination hr₁
      rw [h1, ← h2]
      ring
  have hL := hbase τSet (Finset.Subset.refl τSet)
  have hpow : (p.val : SCoef p K) ^ l =
      (p.val : SCoef p K) ^ (l - ∑ τ ∈ τSet, (J τ + n τ - 1)) *
        (p.val : SCoef p K) ^ (∑ τ ∈ τSet, (J τ + n τ - 1)) := by
    rw [← pow_add, Nat.sub_add_cancel hl]
  rw [hpow]
  exact Ideal.mul_mem_left _ _ hL

/-- Real-shift version of `lem:B3(b)` (`localColengthVal_rowChange`):
a filtration-preserving invertible row change at slot `τ₀` adds `p^{-τ₀.1} * ∑_i val_{OC}(det M_i)`
for arbitrary signed real shifts `d : Fin r → ℝ`. -/
theorem localColength_rowChange {α : Type*} [Fintype α] {r : ℕ}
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
    (d : Fin r → ℝ) :
    localColength req₂ hInd₂ d =
      localColength req₁ hInd₁ d +
        ((p.val : ℝ) ^ τ₀.1)⁻¹ *
          ∑ i : Fin D,
            (valDomainOC p).val
              (Matrix.det (fun a b : {a : α // req₁.slot a = τ₀ ∧ i.1 + 1 ≤ req₁.order a} =>
                evOC (p := p) (K := K) τ₀.1 τ₀.2 (M a.1 b.1))) := by
  let Δ : ℝ := ((p.val : ℝ) ^ τ₀.1)⁻¹ *
    ∑ i : Fin D,
      (valDomainOC p).val
        (Matrix.det (fun a b : {a : α // req₁.slot a = τ₀ ∧ i.1 + 1 ≤ req₁.order a} =>
          evOC (p := p) (K := K) τ₀.1 τ₀.2 (M a.1 b.1)))
  have hnonneg : ∀ d₀ : Fin r → ℝ, (∀ j, 0 ≤ d₀ j) →
      localColength req₂ hInd₂ d₀ = localColength req₁ hInd₁ d₀ + Δ := fun d₀ hd₀ => by
    have hclose : ∀ ε : ℝ, 0 < ε →
        |localColength req₂ hInd₂ d₀ - (localColength req₁ hInd₁ d₀ + Δ)| ≤
          ((totalOrder req₁ : ℝ) + (totalOrder req₂ : ℝ)) * ε := fun ε hε => by
      have hex : ∀ j : Fin r, ∃ z : V0 p, z ≠ 0 ∧
          d₀ j ≤ (valDomainV0 p).val z ∧ (valDomainV0 p).val z < d₀ j + ε := fun j =>
        exists_valGroupV0_between (hd₀ j) (lt_add_of_pos_right (d₀ j) hε)
      choose z hz hlb hub using hex
      have hrc := localColengthVal_rowChange req₁ req₂ hInd₁ hInd₂ hslot hord τ₀ hother M
        hM_filt hM_row D hD hdet z hz
      have hdiff : ∀ j, |(valDomainV0 p).val (z j) - d₀ j| ≤ ε := fun j => by
        rw [abs_le]; constructor <;> linarith [hlb j, hub j]
      have hl1 := localColength_lipschitz req₁ hInd₁ (fun j => (valDomainV0 p).val (z j)) d₀ hdiff
      have hl2 := localColength_lipschitz req₂ hInd₂ (fun j => (valDomainV0 p).val (z j)) d₀ hdiff
      rw [localColength_val req₁ hInd₁ z hz] at hl1
      rw [localColength_val req₂ hInd₂ z hz] at hl2
      have hrewrite : localColength req₂ hInd₂ d₀ - (localColength req₁ hInd₁ d₀ + Δ) =
          (localColength req₂ hInd₂ d₀ - localColengthVal req₂ hInd₂ z hz) +
          (localColengthVal req₁ hInd₁ z hz - localColength req₁ hInd₁ d₀) := by
        dsimp only [Δ]; linarith
      rw [hrewrite]
      calc |(_ - _) + (_ - _)|
          ≤ |localColength req₂ hInd₂ d₀ - localColengthVal req₂ hInd₂ z hz| +
            |localColengthVal req₁ hInd₁ z hz - localColength req₁ hInd₁ d₀| := abs_add_le _ _
        _ = |localColengthVal req₂ hInd₂ z hz - localColength req₂ hInd₂ d₀| +
            |localColengthVal req₁ hInd₁ z hz - localColength req₁ hInd₁ d₀| := by rw [abs_sub_comm]
        _ ≤ (totalOrder req₂ : ℝ) * ε + (totalOrder req₁ : ℝ) * ε := add_le_add hl2 hl1
        _ = ((totalOrder req₁ : ℝ) + (totalOrder req₂ : ℝ)) * ε := by ring
    have h0 : |localColength req₂ hInd₂ d₀ - (localColength req₁ hInd₁ d₀ + Δ)| ≤ 0 := by
      by_contra hpos
      push Not at hpos
      let C : ℝ := (totalOrder req₁ : ℝ) + (totalOrder req₂ : ℝ) + 1
      have hC : 0 < C := by positivity
      let ε := |localColength req₂ hInd₂ d₀ - (localColength req₁ hInd₁ d₀ + Δ)| / (2 * C)
      have hε : 0 < ε := div_pos hpos (by positivity)
      have h1 := hclose ε hε
      have h2 : ((totalOrder req₁ : ℝ) + (totalOrder req₂ : ℝ)) * ε < C * ε :=
        mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) hε
      have h3 : C * ε = |localColength req₂ hInd₂ d₀ - (localColength req₁ hInd₁ d₀ + Δ)| / 2 := by
        dsimp only [ε]; field_simp
      linarith
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  let c : ℝ := ∑ j : Fin r, |d j|
  have hc : ∀ j, 0 ≤ d j + c := fun j => by
    have h1 : -d j ≤ |d j| := neg_le_abs (d j)
    have h2 : |d j| ≤ c := Finset.single_le_sum (fun i _ => abs_nonneg (d i)) (Finset.mem_univ j)
    linarith
  have h1 := localColength_add_common req₁ hInd₁ d c
  have h2 := localColength_add_common req₂ hInd₂ d c
  have htot : totalOrder req₂ = totalOrder req₁ := by unfold totalOrder; rw [hord]
  have hnn := hnonneg (fun j => d j + c) hc
  rw [htot] at h2
  linarith

/-- Multi-slot real-shift row change (`lem:B3(b)` applied across any finite set of slots `S`). -/
theorem localColength_rowChange_multi {α : Type*} [Fintype α] {r : ℕ}
    (req₁ req₂ : LocalReq p K α r) (hInd₁ : req₁.Indep) (hInd₂ : req₂.Indep)
    (hslot : req₂.slot = req₁.slot) (hord : req₂.order = req₁.order)
    (S : Finset (AlignedSlot p K))
    (hother : ∀ a : α, req₁.slot a ∉ S → req₂.row a = req₁.row a)
    (M : α → α → SCoef p K)
    (hM_filt : ∀ a b : α, req₁.slot a ∈ S → M a b ≠ 0 →
      req₁.slot b = req₁.slot a ∧ req₁.order a ≤ req₁.order b)
    (hM_row : ∀ a : α, req₁.slot a ∈ S → ∀ j : Fin r,
      req₂.row a j = ∑ b : α, M a b * req₁.row b j)
    (D : AlignedSlot p K → ℕ) (hD : ∀ τ ∈ S, ∀ a : α, req₁.slot a = τ → req₁.order a ≤ D τ)
    (hdet : ∀ τ ∈ S, ∀ i : Fin (D τ),
      let S_i := {a : α // req₁.slot a = τ ∧ i.1 + 1 ≤ req₁.order a}
      let Mi : Matrix S_i S_i (OC p) := fun a b => evOC (p := p) (K := K) τ.1 τ.2 (M a.1 b.1)
      Mi.det ≠ 0)
    (d : Fin r → ℝ) :
    localColength req₂ hInd₂ d =
      localColength req₁ hInd₁ d +
        ∑ τ ∈ S, ((p.val : ℝ) ^ τ.1)⁻¹ *
          ∑ i : Fin (D τ),
            (valDomainOC p).val
              (Matrix.det (fun a b : {a : α // req₁.slot a = τ ∧ i.1 + 1 ≤ req₁.order a} =>
                evOC (p := p) (K := K) τ.1 τ.2 (M a.1 b.1))) := by
  induction S using Finset.induction_on generalizing req₁ with
  | empty =>
    have heq : req₂ = req₁ := by
      cases req₁; cases req₂; dsimp only at hslot hord hother
      subst hslot; subst hord
      congr 1; funext a; exact hother a (Finset.notMem_empty _)
    subst heq
    simp
  | @insert τ₀ S hτ₀ ih =>
    let req_mid : LocalReq p K α r :=
      { slot := req₁.slot
        row := fun a => if req₁.slot a = τ₀ then req₂.row a else req₁.row a
        order := req₁.order }
    have hInd_mid : req_mid.Indep := fun a ha => by
      by_cases hs : req₁.slot a = τ₀
      · have ha₂ : 0 < req₂.order a := by rwa [hord]
        obtain ⟨w, hw1, hw2⟩ := hInd₂ a ha₂
        refine ⟨w, ?_, fun b hba hsb hb => ?_⟩
        · dsimp only [req_mid] at hs ⊢
          rw [ite_eq_left hs]
          rwa [← hslot]
        · dsimp only [req_mid] at hsb hb ⊢
          have hbs : req₁.slot b = τ₀ := hsb.trans hs
          rw [ite_eq_left hbs]
          exact hw2 b hba (by rw [hslot]; exact hsb) (by rw [hord]; exact hb)
      · obtain ⟨w, hw1, hw2⟩ := hInd₁ a ha
        refine ⟨w, ?_, fun b hba hsb hb => ?_⟩
        · dsimp only [req_mid]; rw [ite_eq_right hs]; exact hw1
        · dsimp only [req_mid] at hsb hb ⊢
          rw [ite_eq_right (fun hbs => hs (hsb.symm.trans hbs))]
          exact hw2 b hba hsb hb
    have hstep : localColength req_mid hInd_mid d =
        localColength req₁ hInd₁ d +
          ((p.val : ℝ) ^ τ₀.1)⁻¹ *
            ∑ i : Fin (D τ₀),
              (valDomainOC p).val
                (Matrix.det (fun a b : {a : α // req₁.slot a = τ₀ ∧ i.1 + 1 ≤ req₁.order a} =>
                  evOC (p := p) (K := K) τ₀.1 τ₀.2 (M a.1 b.1))) :=
      localColength_rowChange req₁ req_mid hInd₁ hInd_mid rfl rfl τ₀
        (fun a ha => by dsimp only [req_mid]; rw [ite_eq_right ha])
        M
        (fun a b ha hM => by
          have := hM_filt a b (ha ▸ Finset.mem_insert_self τ₀ S) hM
          exact ⟨this.1.trans ha, this.2⟩)
        (fun a ha j => by
          dsimp only [req_mid]; rw [ite_eq_left ha]
          exact hM_row a (ha ▸ Finset.mem_insert_self τ₀ S) j)
        (D τ₀) (hD τ₀ (Finset.mem_insert_self τ₀ S))
        (hdet τ₀ (Finset.mem_insert_self τ₀ S)) d
    have hrest : localColength req₂ hInd₂ d =
        localColength req_mid hInd_mid d +
          ∑ τ ∈ S, ((p.val : ℝ) ^ τ.1)⁻¹ *
            ∑ i : Fin (D τ),
              (valDomainOC p).val
                (Matrix.det (fun a b : {a : α // req₁.slot a = τ ∧ i.1 + 1 ≤ req₁.order a} =>
                  evOC (p := p) (K := K) τ.1 τ.2 (M a.1 b.1))) :=
      ih req_mid hInd_mid hslot hord
        (fun a ha => by
          dsimp only [req_mid]
          by_cases hs : req₁.slot a = τ₀
          · rw [ite_eq_left hs]
          · rw [ite_eq_right hs]
            exact hother a (fun hm => (Finset.mem_insert.mp hm).elim hs ha))
        (fun a b ha hM => hM_filt a b (Finset.mem_insert_of_mem ha) hM)
        (fun a ha j => by
          have h1 := hM_row a (Finset.mem_insert_of_mem ha) j
          rw [h1]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hM0 : M a b = 0
          · rw [hM0, zero_mul, zero_mul]
          · have hbs : req₁.slot b ≠ τ₀ := fun h => hτ₀ (by
              rw [← h, (hM_filt a b (Finset.mem_insert_of_mem ha) hM0).1]; exact ha)
            dsimp only [req_mid]; rw [ite_eq_right hbs])
        (fun τ hτ => hD τ (Finset.mem_insert_of_mem hτ))
        (fun τ hτ => hdet τ (Finset.mem_insert_of_mem hτ))
    rw [Finset.sum_insert hτ₀, hrest, hstep]
    ring

end DigitsAlgebra

/-! ### 4.2 Tuple Reduction, Portal Coordinate Change & Frame Killing -/

section PortalCoordsAndKilling

variable {K : Type} [Field K]

/-- Componentwise reduction `(α → ModO K m) →+ (α → ModO K d)` for `d ∣ m`. -/
def downTupleHom {α : Type} {d m : ℕ} (hd : d ∣ m) :
    (α → ModO K m) →+ (α → ModO K d) :=
  AddMonoidHom.pi fun a => (reduce hd).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ a)

/-- Indexed family wrapper for `downTupleHom`. -/
def downTuple {ι : Type} {α : Type} {d m : ℕ} (hd : d ∣ m) (_ : ι) :
    (α → ModO K m) →+ (α → ModO K d) :=
  downTupleHom hd

lemma downTupleHom_surjective {α : Type} {d m : ℕ} (hd : d ∣ m) :
    Function.Surjective (downTupleHom (K := K) (α := α) hd) := fun y => by
  have hsurj : ∀ z : ModO K d, ∃ x : ModO K m, reduce hd x = z := fun z => by
    obtain ⟨a, rfl⟩ := modO_surjective z
    exact ⟨modO m a, reduce_modO hd a⟩
  choose x hx using fun a : α => hsurj (y a)
  exact ⟨x, funext hx⟩

lemma surj_downTuple {ι : Type} {u : Ultrafilter ι} {α : Type} {d m : ℕ} (hd : d ∣ m) :
    ∀ᶠ i : ι in u, Function.Surjective (downTuple (K := K) (α := α) hd i) :=
  Eventually.of_forall fun _ => downTupleHom_surjective hd

/-- Portal coordinate change `(x, y) ↦ (x - L_row y, F_v y)` on `Fin (k + r) → ModO K m`. -/
def portalCoord {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 K) (F_v : Matrix (Fin r) (Fin r) (𝓞 K))
    (m : ℕ) : (Fin (k + r) → ModO K m) →+ (Fin (k + r) → ModO K m) where
  toFun X a :=
    Fin.addCases (motive := fun _ => ModO K m)
      (fun i => X (Fin.castAdd r i) - ∑ j : Fin r, modO m (L_row i j) * X (Fin.natAdd k j))
      (fun j => ∑ l : Fin r, modO m (F_v j l) * X (Fin.natAdd k l))
      a
  map_zero' := funext fun a => Fin.addCases (motive := fun a =>
      Fin.addCases (motive := fun _ => ModO K m)
        (fun i => (0 : Fin (k + r) → ModO K m) (Fin.castAdd r i) -
          ∑ j : Fin r, modO m (L_row i j) * (0 : Fin (k + r) → ModO K m) (Fin.natAdd k j))
        (fun j => ∑ l : Fin r, modO m (F_v j l) * (0 : Fin (k + r) → ModO K m) (Fin.natAdd k l)) a = 0)
    (fun i => by simp) (fun j => by simp) a
  map_add' X Y := funext fun a => Fin.addCases (motive := fun a =>
      Fin.addCases (motive := fun _ => ModO K m)
        (fun i => (X + Y) (Fin.castAdd r i) - ∑ j : Fin r, modO m (L_row i j) * (X + Y) (Fin.natAdd k j))
        (fun j => ∑ l : Fin r, modO m (F_v j l) * (X + Y) (Fin.natAdd k l)) a =
      Fin.addCases (motive := fun _ => ModO K m)
        (fun i => X (Fin.castAdd r i) - ∑ j : Fin r, modO m (L_row i j) * X (Fin.natAdd k j))
        (fun j => ∑ l : Fin r, modO m (F_v j l) * X (Fin.natAdd k l)) a +
      Fin.addCases (motive := fun _ => ModO K m)
        (fun i => Y (Fin.castAdd r i) - ∑ j : Fin r, modO m (L_row i j) * Y (Fin.natAdd k j))
        (fun j => ∑ l : Fin r, modO m (F_v j l) * Y (Fin.natAdd k l)) a)
    (fun i => by
      simp only [Fin.addCases_left, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      abel)
    (fun j => by
      simp only [Fin.addCases_right, Pi.add_apply, mul_add, Finset.sum_add_distrib]) a

/-- Inverse portal coordinate change `(z, u) ↦ (z + L_row (F_inv u), F_inv u)` on `Fin (k + r) → ModO K m`. -/
def portalCoordInv {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 K) (F_inv : Matrix (Fin r) (Fin r) (𝓞 K))
    (m : ℕ) : (Fin (k + r) → ModO K m) →+ (Fin (k + r) → ModO K m) where
  toFun Z a :=
    Fin.addCases (motive := fun _ => ModO K m)
      (fun i => Z (Fin.castAdd r i) + ∑ t : Fin r, modO m (∑ j : Fin r, L_row i j * F_inv j t) * Z (Fin.natAdd k t))
      (fun l => ∑ t : Fin r, modO m (F_inv l t) * Z (Fin.natAdd k t))
      a
  map_zero' := funext fun a => Fin.addCases (motive := fun a =>
      Fin.addCases (motive := fun _ => ModO K m)
        (fun i => (0 : Fin (k + r) → ModO K m) (Fin.castAdd r i) +
          ∑ t : Fin r, modO m (∑ j : Fin r, L_row i j * F_inv j t) * (0 : Fin (k + r) → ModO K m) (Fin.natAdd k t))
        (fun l => ∑ t : Fin r, modO m (F_inv l t) * (0 : Fin (k + r) → ModO K m) (Fin.natAdd k t)) a = 0)
    (fun i => by simp) (fun l => by simp) a
  map_add' Z₁ Z₂ := funext fun a => Fin.addCases (motive := fun a =>
      Fin.addCases (motive := fun _ => ModO K m)
        (fun i => (Z₁ + Z₂) (Fin.castAdd r i) +
          ∑ t : Fin r, modO m (∑ j : Fin r, L_row i j * F_inv j t) * (Z₁ + Z₂) (Fin.natAdd k t))
        (fun l => ∑ t : Fin r, modO m (F_inv l t) * (Z₁ + Z₂) (Fin.natAdd k t)) a =
      Fin.addCases (motive := fun _ => ModO K m)
        (fun i => Z₁ (Fin.castAdd r i) +
          ∑ t : Fin r, modO m (∑ j : Fin r, L_row i j * F_inv j t) * Z₁ (Fin.natAdd k t))
        (fun l => ∑ t : Fin r, modO m (F_inv l t) * Z₁ (Fin.natAdd k t)) a +
      Fin.addCases (motive := fun _ => ModO K m)
        (fun i => Z₂ (Fin.castAdd r i) +
          ∑ t : Fin r, modO m (∑ j : Fin r, L_row i j * F_inv j t) * Z₂ (Fin.natAdd k t))
        (fun l => ∑ t : Fin r, modO m (F_inv l t) * Z₂ (Fin.natAdd k t)) a)
    (fun i => by
      simp only [Fin.addCases_left, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      abel)
    (fun l => by
      simp only [Fin.addCases_right, Pi.add_apply, mul_add, Finset.sum_add_distrib]) a

lemma portalCoord_castAdd {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 K)
    (F_v : Matrix (Fin r) (Fin r) (𝓞 K)) (m : ℕ) (X : Fin (k + r) → ModO K m) (i : Fin k) :
    portalCoord L_row F_v m X (Fin.castAdd r i) =
      X (Fin.castAdd r i) - ∑ j : Fin r, modO m (L_row i j) * X (Fin.natAdd k j) := by
  simp [portalCoord]

lemma portalCoord_natAdd {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 K)
    (F_v : Matrix (Fin r) (Fin r) (𝓞 K)) (m : ℕ) (X : Fin (k + r) → ModO K m) (j : Fin r) :
    portalCoord L_row F_v m X (Fin.natAdd k j) =
      ∑ l : Fin r, modO m (F_v j l) * X (Fin.natAdd k l) := by
  simp [portalCoord]

lemma portalCoordInv_castAdd {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 K)
    (F_inv : Matrix (Fin r) (Fin r) (𝓞 K)) (m : ℕ) (Z : Fin (k + r) → ModO K m) (i : Fin k) :
    portalCoordInv L_row F_inv m Z (Fin.castAdd r i) =
      Z (Fin.castAdd r i) + ∑ t : Fin r, modO m (∑ j : Fin r, L_row i j * F_inv j t) * Z (Fin.natAdd k t) := by
  simp [portalCoordInv]

lemma portalCoordInv_natAdd {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 K)
    (F_inv : Matrix (Fin r) (Fin r) (𝓞 K)) (m : ℕ) (Z : Fin (k + r) → ModO K m) (l : Fin r) :
    portalCoordInv L_row F_inv m Z (Fin.natAdd k l) =
      ∑ t : Fin r, modO m (F_inv l t) * Z (Fin.natAdd k t) := by
  simp [portalCoordInv]

lemma portalCoord_portalCoordInv {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 K)
    (F_v F_inv : Matrix (Fin r) (Fin r) (𝓞 K)) (hFF : F_v * F_inv = 1) (m : ℕ)
    (Z : Fin (k + r) → ModO K m) :
    portalCoord L_row F_v m (portalCoordInv L_row F_inv m Z) = Z := by
  ext a
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · rw [portalCoord_castAdd, portalCoordInv_castAdd]
    have hsum : ∑ j : Fin r, modO m (L_row i j) * portalCoordInv L_row F_inv m Z (Fin.natAdd k j) =
        ∑ t : Fin r, modO m (∑ j : Fin r, L_row i j * F_inv j t) * Z (Fin.natAdd k t) := by
      simp_rw [portalCoordInv_natAdd, Finset.mul_sum, map_sum, Finset.sum_mul, map_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hsum, add_sub_cancel_right]
  · rw [portalCoord_natAdd]
    simp_rw [portalCoordInv_natAdd, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have hterm : ∀ t : Fin r, (∑ l : Fin r, modO m (F_v j l) * modO m (F_inv l t) * Z (Fin.natAdd k t)) =
        (if j = t then Z (Fin.natAdd k t) else 0) := fun t => by
      rw [← Finset.sum_mul]
      have hmat : (∑ l : Fin r, modO m (F_v j l) * modO m (F_inv l t)) = modO m ((F_v * F_inv) j t) := by
        rw [Matrix.mul_apply, map_sum]
        exact Finset.sum_congr rfl fun l _ => (map_mul (modO m) (F_v j l) (F_inv l t)).symm
      rw [hmat, hFF, Matrix.one_apply]
      split_ifs <;> simp
    simp_rw [hterm]
    simp

lemma portalCoordInv_portalCoord {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 K)
    (F_v F_inv : Matrix (Fin r) (Fin r) (𝓞 K)) (hFF : F_inv * F_v = 1) (m : ℕ)
    (X : Fin (k + r) → ModO K m) :
    portalCoordInv L_row F_inv m (portalCoord L_row F_v m X) = X := by
  ext a
  refine Fin.addCases (fun i => ?_) (fun l => ?_) a
  · rw [portalCoordInv_castAdd, portalCoord_castAdd]
    have hsum : ∑ t : Fin r, modO m (∑ j : Fin r, L_row i j * F_inv j t) *
          portalCoord L_row F_v m X (Fin.natAdd k t) =
        ∑ j : Fin r, modO m (L_row i j) * X (Fin.natAdd k j) := by
      simp_rw [portalCoord_natAdd, map_sum, Finset.sum_mul, Finset.mul_sum, map_mul]
      calc ∑ t : Fin r, ∑ j : Fin r, ∑ s : Fin r,
              modO m (L_row i j) * modO m (F_inv j t) * (modO m (F_v t s) * X (Fin.natAdd k s))
          = ∑ j : Fin r, ∑ s : Fin r,
              modO m (L_row i j) * (∑ t : Fin r, modO m (F_inv j t) * modO m (F_v t s)) * X (Fin.natAdd k s) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ j : Fin r, modO m (L_row i j) * X (Fin.natAdd k j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hinner : ∀ s : Fin r,
                (∑ t : Fin r, modO m (F_inv j t) * modO m (F_v t s)) = modO m ((F_inv * F_v) j s) := fun s => by
              rw [Matrix.mul_apply, map_sum]
              exact Finset.sum_congr rfl fun t _ => (map_mul (modO m) (F_inv j t) (F_v t s)).symm
            simp_rw [hinner, hFF, Matrix.one_apply]
            rw [Finset.sum_eq_single j]
            · simp
            · intro s _ hs; simp [Ne.symm hs]
            · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum, sub_add_cancel]
  · rw [portalCoordInv_natAdd]
    simp_rw [portalCoord_natAdd, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have hterm : ∀ s : Fin r, (∑ t : Fin r, modO m (F_inv l t) * modO m (F_v t s) * X (Fin.natAdd k s)) =
        (if l = s then X (Fin.natAdd k s) else 0) := fun s => by
      rw [← Finset.sum_mul]
      have hmat : (∑ t : Fin r, modO m (F_inv l t) * modO m (F_v t s)) = modO m ((F_inv * F_v) l s) := by
        rw [Matrix.mul_apply, map_sum]
        exact Finset.sum_congr rfl fun t _ => (map_mul (modO m) (F_inv l t) (F_v t s)).symm
      rw [hmat, hFF, Matrix.one_apply]
      split_ifs <;> simp
    simp_rw [hterm]
    simp

lemma portalCoordInv_surjective {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 K)
    (F_v F_inv : Matrix (Fin r) (Fin r) (𝓞 K)) (hFF : F_inv * F_v = 1) (m : ℕ) :
    Function.Surjective (portalCoordInv L_row F_inv m) := fun X =>
  ⟨portalCoord L_row F_v m X, portalCoordInv_portalCoord L_row F_v F_inv hFF m X⟩

lemma portalCoord_comp_mulIncTuple {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 K)
    (F_v : Matrix (Fin r) (Fin r) (𝓞 K)) (P m' : ℕ) (X : Fin (k + r) → ModO K m') :
    portalCoord L_row F_v (P * m') (mulIncTupleHom P m' X) =
      mulIncTupleHom P m' (portalCoord L_row F_v m' X) := by
  ext a
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · rw [portalCoord_castAdd]
    change mulInc P m' (X (Fin.castAdd r i)) - ∑ j : Fin r, modO (P * m') (L_row i j) * mulInc P m' (X (Fin.natAdd k j)) =
      mulInc P m' (portalCoord L_row F_v m' X (Fin.castAdd r i))
    rw [portalCoord_castAdd, map_sub, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (mulInc_comm_mul P m' (L_row i j) _).symm
  · rw [portalCoord_natAdd]
    change ∑ l : Fin r, modO (P * m') (F_v j l) * mulInc P m' (X (Fin.natAdd k l)) =
      mulInc P m' (portalCoord L_row F_v m' X (Fin.natAdd k j))
    rw [portalCoord_natAdd, map_sum]
    exact Finset.sum_congr rfl fun l _ => (mulInc_comm_mul P m' (F_v j l) _).symm

lemma portalCoord_comp_downTuple {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 K)
    (F_v : Matrix (Fin r) (Fin r) (𝓞 K)) {d m : ℕ} (hd : d ∣ m) (X : Fin (k + r) → ModO K m) :
    portalCoord L_row F_v d (downTupleHom hd X) = downTupleHom hd (portalCoord L_row F_v m X) := by
  ext a
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · rw [portalCoord_castAdd]
    change reduce hd (X (Fin.castAdd r i)) - ∑ j : Fin r, modO d (L_row i j) * reduce hd (X (Fin.natAdd k j)) =
      reduce hd (portalCoord L_row F_v m X (Fin.castAdd r i))
    rw [portalCoord_castAdd, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, reduce_modO]
  · rw [portalCoord_natAdd]
    change ∑ l : Fin r, modO d (F_v j l) * reduce hd (X (Fin.natAdd k l)) =
      reduce hd (portalCoord L_row F_v m X (Fin.natAdd k j))
    rw [portalCoord_natAdd, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, reduce_modO]

/-- Integral rows `(e_i, L_i F_v^{-1})` on `Fin (k + r)` for the combined portal volume `D_v^{gr}`. -/
def rowIntGr {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 K) (F_inv : Matrix (Fin r) (Fin r) (𝓞 K))
    (i : Fin k) : Fin (k + r) → 𝓞 K :=
  Fin.addCases (fun i' => if i' = i then 1 else 0) (fun t => ∑ j : Fin r, L_row i j * F_inv j t)

lemma rowModO_rowIntGr {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 K)
    (F_inv : Matrix (Fin r) (Fin r) (𝓞 K)) (m : ℕ) (i : Fin k) (Z : Fin (k + r) → ModO K m) :
    rowModO (rowIntGr L_row F_inv i) Z = portalCoordInv L_row F_inv m Z (Fin.castAdd r i) := by
  rw [portalCoordInv_castAdd]
  change ∑ a : Fin (k + r), modO m (rowIntGr L_row F_inv i a) * Z a = _
  rw [Fin.sum_univ_add]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp [rowIntGr]
    · intro i' _ hi'; simp [rowIntGr, hi']
    · intro h; exact absurd (Finset.mem_univ i) h
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp [rowIntGr]

/-- Combined request list `req_gr` on `Fin (k + r)` from per-input scalar request lists `req_i`. -/
def reqGr {p : Nat.Primes} [NumberField K] {k r : ℕ}
    {α_i : Fin k → Type*} (req_i : ∀ i : Fin k, LocalReq p K (α_i i) 1)
    (L_row : Fin k → Fin r → 𝓞 K) (F_inv : Matrix (Fin r) (Fin r) (𝓞 K)) :
    LocalReq p K ((i : Fin k) × α_i i) (k + r) where
  slot x := (req_i x.1).slot x.2
  row x := fun a => (fontaineModel p).const K (rowIntGr L_row F_inv x.1 a)
  order x := (req_i x.1).order x.2

lemma totalOrder_reqGr {p : Nat.Primes} [NumberField K] {k r : ℕ}
    {α_i : Fin k → Type*} [∀ i, Fintype (α_i i)]
    (req_i : ∀ i : Fin k, LocalReq p K (α_i i) 1)
    (L_row : Fin k → Fin r → 𝓞 K) (F_inv : Matrix (Fin r) (Fin r) (𝓞 K)) :
    totalOrder (reqGr req_i L_row F_inv) = ∑ i : Fin k, totalOrder (req_i i) := by
  unfold totalOrder reqGr
  exact Fintype.sum_sigma _

/-- Distinct-slot independence on each input `x_i` automatically implies independence of `reqGr`! -/
lemma reqGr_indep {p : Nat.Primes} [NumberField K] [IsGalois ℚ K] {k r : ℕ}
    {α_i : Fin k → Type*} [∀ i, Fintype (α_i i)]
    (req_i : ∀ i : Fin k, LocalReq p K (α_i i) 1)
    (hInd_i : ∀ i : Fin k, (req_i i).Indep)
    (L_row : Fin k → Fin r → 𝓞 K) (F_inv : Matrix (Fin r) (Fin r) (𝓞 K)) :
    (reqGr req_i L_row F_inv).Indep := by
  rintro ⟨i, a⟩ ha
  have hdisj_i : ∀ b : α_i i, b ≠ a → (req_i i).slot b = (req_i i).slot a →
      0 < (req_i i).order b → False := fun b hba hsb hb => by
    obtain ⟨w, hw1, hw2⟩ := hInd_i i a ha
    have hw0 := hw2 b hba hsb hb
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hw0 hw1
    have hrow_ne : evOC (p := p) (K := K) ((req_i i).slot a).1 ((req_i i).slot a).2 (w 0) ≠ 0 := by
      intro h0
      rw [map_mul, h0, mul_zero] at hw1; exact hw1 rfl
    have hreq_b := hInd_i i b hb
    obtain ⟨wb, hwb1, _⟩ := hreq_b
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hwb1
    have hrb_ne : evOC (p := p) (K := K) ((req_i i).slot b).1 ((req_i i).slot b).2 ((req_i i).row b 0) ≠ 0 := by
      intro h0; rw [map_mul, h0, zero_mul] at hwb1; exact hwb1 rfl
    have hprod0 := congrArg (evOC (p := p) (K := K) ((req_i i).slot b).1 ((req_i i).slot b).2) hw0
    rw [map_mul, map_zero] at hprod0
    rw [hsb] at hprod0
    exact mul_ne_zero (hsb ▸ hrb_ne) hrow_ne hprod0
  refine ⟨Pi.single (Fin.castAdd r i) 1, ?_, fun ⟨i', b⟩ hne hslot hb => ?_⟩
  · change evOC (p := p) (K := K) ((req_i i).slot a).1 ((req_i i).slot a).2
      (∑ t : Fin (k + r), (fontaineModel p).const K (rowIntGr L_row F_inv i t) *
        Pi.single (M := fun _ : Fin (k + r) => SCoef p K) (Fin.castAdd r i) 1 t) ≠ 0
    rw [Finset.sum_eq_single (Fin.castAdd r i)]
    · rw [Pi.single_eq_same, mul_one]
      simp [rowIntGr]
    · intro t _ ht; rw [Pi.single_eq_of_ne ht, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · change ∑ t : Fin (k + r), (fontaineModel p).const K (rowIntGr L_row F_inv i' t) *
        Pi.single (M := fun _ : Fin (k + r) => SCoef p K) (Fin.castAdd r i) 1 t = 0
    rw [Finset.sum_eq_single (Fin.castAdd r i)]
    · rw [Pi.single_eq_same, mul_one]
      by_cases hii : i' = i
      · subst hii
        have hba : b ≠ a := fun h => hne (by subst h; rfl)
        exact absurd hba (fun h => hdisj_i b h hslot hb)
      · simp [rowIntGr, Ne.symm hii]
    · intro t _ ht; rw [Pi.single_eq_of_ne ht, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Uniform unshifted colength (`thm:B4` uniform `C_0`)**: at zero shifts (`z = 1`),
`localColengthVal (reqGr req_i L_row F_inv) 1 = ∑ i, localColengthVal (req_i i) 1`,
completely independent of `L_row` and `F_inv`! -/
theorem localColengthVal_reqGr_zero {p : Nat.Primes} [NumberField K] [IsGalois ℚ K] {k r : ℕ}
    {α_i : Fin k → Type*} [∀ i, Fintype (α_i i)]
    (req_i : ∀ i : Fin k, LocalReq p K (α_i i) 1)
    (hInd_i : ∀ i : Fin k, (req_i i).Indep)
    (hrow_i : ∀ i a, (req_i i).row a 0 = 1)
    (L_row : Fin k → Fin r → 𝓞 K) (F_inv : Matrix (Fin r) (Fin r) (𝓞 K)) :
    localColengthVal (reqGr req_i L_row F_inv) (reqGr_indep req_i hInd_i L_row F_inv)
        (fun _ => 1) (fun _ => one_ne_zero) =
      ∑ i : Fin k, localColengthVal (req_i i) (hInd_i i) (fun _ => 1) (fun _ => one_ne_zero) := by
  let reqG := reqGr req_i L_row F_inv
  have hIndG := reqGr_indep req_i hInd_i L_row F_inv
  let eN : LocalTarget reqG ≃ₗ[SCoef p K] (∀ i : Fin k, LocalTarget (req_i i)) :=
    { toFun := fun x i a => x ⟨i, a⟩
      invFun := fun y s => y s.1 s.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrange : ∀ y : (∀ i : Fin k, LocalTarget (req_i i)),
      (∃ c : Fin (k + r) → SCoef p K, eN (localVolMap reqG (fun _ => 1) c) = y) ↔
      ∀ i : Fin k, y i ∈ LinearMap.range (localVolMap (req_i i) (fun _ => 1)) := by
    intro y
    constructor
    · rintro ⟨c, rfl⟩ i
      let ci : SCoef p K := c (Fin.castAdd r i) +
        ∑ t : Fin r, (fontaineModel p).const K (∑ j : Fin r, L_row i j * F_inv j t) * c (Fin.natAdd k t)
      refine ⟨fun _ => ci, ?_⟩
      ext a
      change Ideal.Quotient.mk _ (shiftedRowMap ((req_i i).row a) (fun _ => 1) (fun _ => ci)) =
        Ideal.Quotient.mk _ (shiftedRowMap (reqG.row ⟨i, a⟩) (fun _ => 1) c)
      congr 1
      have h1_s : (fontaineModel p).incl K (WittVector.teichmuller p (1 : V0 p)) = 1 :=
        (congrArg ((fontaineModel p).incl K) (map_one (WittVector.teichmuller p.val))).trans
          (map_one ((fontaineModel p).incl K))
      change (∑ _j : Fin 1, (req_i i).row a 0 * ((fontaineModel p).incl K (WittVector.teichmuller p (1 : V0 p)) * ci)) =
        ∑ s : Fin (k + r), (fontaineModel p).const K (rowIntGr L_row F_inv i s) *
          ((fontaineModel p).incl K (WittVector.teichmuller p (1 : V0 p)) * c s)
      rw [Finset.univ_unique (α := Fin 1), Finset.sum_singleton, hrow_i i a, one_mul,
        h1_s, one_mul, Fin.sum_univ_add]
      simp_rw [one_mul]
      dsimp only [ci]
      congr 1
      · rw [Finset.sum_eq_single i]
        · simp [rowIntGr]
        · intro i' _ hi'; simp [rowIntGr, hi']
        · intro h; exact absurd (Finset.mem_univ i) h
      · refine Finset.sum_congr rfl fun t _ => ?_
        simp [rowIntGr]
    · intro hy
      choose c_i hc_i using hy
      let c : Fin (k + r) → SCoef p K := Fin.addCases (fun i => c_i i 0) (fun _ => 0)
      refine ⟨c, funext fun i => funext fun a => ?_⟩
      rw [← hc_i i]
      change Ideal.Quotient.mk _ (shiftedRowMap (reqG.row ⟨i, a⟩) (fun _ => 1) c) =
        Ideal.Quotient.mk _ (shiftedRowMap ((req_i i).row a) (fun _ => 1) (c_i i))
      congr 1
      have h1_s : (fontaineModel p).incl K (WittVector.teichmuller p (1 : V0 p)) = 1 :=
        (congrArg ((fontaineModel p).incl K) (map_one (WittVector.teichmuller p.val))).trans
          (map_one ((fontaineModel p).incl K))
      change ∑ s : Fin (k + r), (fontaineModel p).const K (rowIntGr L_row F_inv i s) *
          ((fontaineModel p).incl K (WittVector.teichmuller p (1 : V0 p)) * c s) =
        ∑ _j : Fin 1, (req_i i).row a 0 * ((fontaineModel p).incl K (WittVector.teichmuller p (1 : V0 p)) * c_i i 0)
      rw [Finset.univ_unique (α := Fin 1), Finset.sum_singleton, hrow_i i a, one_mul,
        h1_s, one_mul, Fin.sum_univ_add]
      simp_rw [one_mul]
      have hzero : ∑ t : Fin r, (fontaineModel p).const K (rowIntGr L_row F_inv i (Fin.natAdd k t)) *
          c (Fin.natAdd k t) = 0 :=
        Finset.sum_eq_zero fun t _ => by simp [c]
      rw [hzero, add_zero, Finset.sum_eq_single i]
      · simp [rowIntGr, c]
      · intro i' _ hi'; simp [rowIntGr, hi']
      · intro h; exact absurd (Finset.mem_univ i) h
  let Q (i : Fin k) := LocalTarget (req_i i) ⧸ LinearMap.range (localVolMap (req_i i) (fun _ => 1))
  let _ : ∀ i : Fin k, AddCommGroup (Q i) := fun i => Submodule.Quotient.addCommGroup _
  let _ : ∀ i : Fin k, Module (SCoef p K) (Q i) := fun i => Submodule.Quotient.module _
  let _ : AddCommGroup (∀ i : Fin k, Q i) := Pi.addCommGroup
  let _ : Module (SCoef p K) (∀ i : Fin k, Q i) := Pi.module _ _ _
  let πQ : LocalTarget reqG →ₗ[SCoef p K] (∀ i : Fin k, Q i) :=
    { toFun := fun x i => Submodule.mkQ _ (eN x i)
      map_add' := fun x₁ x₂ => funext fun i => (Submodule.mkQ _).map_add (eN x₁ i) (eN x₂ i)
      map_smul' := fun s x => funext fun i => (Submodule.mkQ _).map_smul s (eN x i) }
  have hπQ_ker : LinearMap.ker πQ = LinearMap.range (localVolMap reqG (fun _ => 1)) := by
    ext x
    rw [LinearMap.mem_ker]
    have h1 : πQ x = 0 ↔ ∀ i : Fin k, eN x i ∈ LinearMap.range (localVolMap (req_i i) (fun _ => 1)) := by
      constructor
      · intro hx i; exact (Submodule.Quotient.mk_eq_zero _).mp (congrFun hx i)
      · intro hx; ext i; exact (Submodule.Quotient.mk_eq_zero _).mpr (hx i)
    rw [h1, ← hrange (eN x)]
    constructor
    · rintro ⟨c, hc⟩; exact ⟨c, eN.injective hc⟩
    · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
  let fQ_add : (LocalTarget reqG ⧸ LinearMap.range (localVolMap reqG (fun _ => 1))) →+ (∀ i : Fin k, Q i) :=
    QuotientAddGroup.lift (LinearMap.range (localVolMap reqG (fun _ => 1))).toAddSubgroup πQ.toAddMonoidHom
      (fun x hx => by rw [Submodule.mem_toAddSubgroup, ← hπQ_ker] at hx; exact hx)
  let fQ : (LocalTarget reqG ⧸ LinearMap.range (localVolMap reqG (fun _ => 1))) →ₗ[SCoef p K] (∀ i : Fin k, Q i) :=
    { toFun := fQ_add
      map_add' := fQ_add.map_add
      map_smul' := fun s q => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        exact πQ.map_smul s x }
  let eQ : (LocalTarget reqG ⧸ LinearMap.range (localVolMap reqG (fun _ => 1))) ≃ₗ[SCoef p K] (∀ i : Fin k, Q i) :=
    LinearEquiv.ofBijective fQ
      ⟨fun q₁ q₂ hq => by
        obtain ⟨x₁, rfl⟩ := Submodule.mkQ_surjective _ q₁
        obtain ⟨x₂, rfl⟩ := Submodule.mkQ_surjective _ q₂
        have hker : x₁ - x₂ ∈ LinearMap.ker πQ := by
          rw [LinearMap.mem_ker, map_sub, show πQ x₁ = πQ x₂ from hq]
          exact funext fun i => sub_self (πQ x₂ i)
        rw [hπQ_ker] at hker
        exact (Submodule.Quotient.eq _).mpr hker,
       fun q => by
        choose y hy using fun i : Fin k => Submodule.mkQ_surjective _ (q i)
        exact ⟨Submodule.Quotient.mk (eN.symm y), funext fun i => by
          change Submodule.Quotient.mk (eN (eN.symm y) i) = q i
          rw [eN.apply_symm_apply]; exact hy i⟩⟩
  have hpiW := HasWittLen.pi_fintype (p := p) (K := K) Q
    (fun i : Fin k => localColengthVal (req_i i) (hInd_i i) (fun _ => 1) (fun _ => one_ne_zero))
    (fun i : Fin k => localColengthVal_hasWittLen (req_i i) (hInd_i i) (fun _ => 1) (fun _ => one_ne_zero))
  exact localColengthVal_eq_of_hasWittLen reqG hIndG (fun _ => 1) (fun _ => one_ne_zero) (hpiW.congr eQ.symm)

end PortalCoordsAndKilling

/-! ### 4.3 Frame Tuple Scaling & Ideal Killing -/

section FrameKilling

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)

/-- Diagonal `S`-scalar multiplication on `Fin N → Build.X Z b i`. -/
def scaleTupleS {N : ℕ} (c : SCoef v.resPrime K) (i : Z.ι) :
    (Fin N → Build.X Z b i) →+ (Fin N → Build.X Z b i) :=
  AddMonoidHom.pi fun a => ((coeffS Z b).act c i).comp (Pi.evalAddMonoidHom _ a)

/-- Abstract ideal-killing lemma on tuples over any `Coeff u R X`. -/
private lemma coeff_tuple_kill_ideal {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {R : Type} [CommRing R] {X : ι → Type} [∀ i, CommRing (X i)] [∀ i, Finite (X i)]
    (C : Coeff u R X) {I : Sector} {N : ℕ}
    (A : BProbe L I (fun i => Fin N → X i))
    {c₁ c₂ c : R}
    (actTuple : R → ∀ i, (Fin N → X i) →+ (Fin N → X i))
    (hact : ∀ r i x a, actTuple r i x a = C.rep r i * x a)
    (h1 : A.pull (actTuple c₁) = ⊥)
    (h2 : A.pull (actTuple c₂) = ⊥)
    (hc : c ∈ Ideal.span ({c₁, c₂} : Set R)) :
    A.pull (actTuple c) = ⊥ := by
  rw [Ideal.mem_span_pair] at hc
  obtain ⟨a₁, a₂, rfl⟩ := hc
  refine le_antisymm (le_iff.mpr fun W x hx => ?_) bot_le
  have h0 : W.Has (Probe.tap 0 : Probe L I (fun i => Fin N → X i)) x :=
    hx.mono (⊥ : BProbe L I (fun i => Fin N → X i)).floor
  change W.Has (A.pull (actTuple (a₁ * c₁ + a₂ * c₂))).raw x
  rw [has_pull]
  refine ⟨h0, ?_⟩
  have hhas1 : W.Has A.raw (fun i ω => actTuple c₁ i (actTuple a₁ i (x i ω))) := by
    have htap1 : W.Has (Probe.tap 0 : Probe L I (fun i => Fin N → X i))
        (fun i ω => actTuple a₁ i (x i ω)) := tap_map h0 (fun i y => actTuple a₁ i y)
    have hraw1 : W.Has (A.pull (actTuple c₁)).raw (fun i ω => actTuple a₁ i (x i ω)) :=
      (le_iff.mp h1.le) W _ htap1
    exact (has_pull.mp hraw1).2
  have hhas2 : W.Has A.raw (fun i ω => actTuple c₂ i (actTuple a₂ i (x i ω))) := by
    have htap2 : W.Has (Probe.tap 0 : Probe L I (fun i => Fin N → X i))
        (fun i ω => actTuple a₂ i (x i ω)) := tap_map h0 (fun i y => actTuple a₂ i y)
    have hraw2 : W.Has (A.pull (actTuple c₂)).raw (fun i ω => actTuple a₂ i (x i ω)) :=
      (le_iff.mp h2.le) W _ htap2
    exact (has_pull.mp hraw2).2
  refine (hhas1.add hhas2).congr ?_
  filter_upwards [C.add (a₁ * c₁) (a₂ * c₂), C.mul a₁ c₁, C.mul a₂ c₂] with i hadd hm1 hm2
  funext ω a
  change actTuple c₁ i (actTuple a₁ i (x i ω)) a + actTuple c₂ i (actTuple a₂ i (x i ω)) a =
    actTuple (a₁ * c₁ + a₂ * c₂) i (x i ω) a
  rw [hact, hact, hact, hact, hact, hadd, hm1, hm2]; ring

omit [IsGalois ℚ K] [Z.WindowLaws] in
/-- If both `c₁` and `c₂` kill a probe `A` on `Fin N → Build.X Z b`, then every element `c`
in `Ideal.span {c₁, c₂}` also kills `A`! -/
lemma scaleTupleS_kill_ideal {I : Sector} {N : ℕ}
    (A : BProbe Z.series I (fun i => Fin N → Build.X Z b i))
    {c₁ c₂ c : SCoef v.resPrime K}
    (h1 : A.pull (scaleTupleS Z b c₁) = ⊥)
    (h2 : A.pull (scaleTupleS Z b c₂) = ⊥)
    (hc : c ∈ Ideal.span ({c₁, c₂} : Set (SCoef v.resPrime K))) :
    A.pull (scaleTupleS Z b c) = ⊥ :=
  coeff_tuple_kill_ideal (coeffS Z b) A (scaleTupleS Z b) (fun _ _ _ _ => rfl) h1 h2 hc

include hκ in
/-- Compatibility of `scaleTupleS` at natural scalars with `litTuple` and `mulTuple`. -/
lemma scaleTupleS_natCast_litTuple {I : Sector} {N : ℕ}
    (A : BProbe Z.series I (fun i => Fin N → Build.X Z b i)) (m : ℕ) :
    (A.pull (scaleTupleS Z b (m : SCoef v.resPrime K))).pull (litTuple Z b N) =
      (A.pull (litTuple Z b N)).pull (mulTuple Z m) := by
  rw [pull_pull, pull_pull]
  have hcomp : ∀ᶠ i in Z.U, (coeffS Z b).rep (m : SCoef v.resPrime K) i =
      Build.lit Z b i (modO (v.resPrime.val ^ b.n) (m : 𝓞 K)) := by
    have h1 : (m : SCoef v.resPrime K) = (fontaineModel v.resPrime).const K (m : 𝓞 K) := by
      rw [map_natCast]
    rw [h1]
    exact (buildFrame Z b hκ).compatible (m : 𝓞 K)
  refine pull_congr A (hcomp.mono fun i hi x => funext fun a => ?_)
  change (coeffS Z b).rep (m : SCoef v.resPrime K) i * Build.lit Z b i (x a) =
    Build.lit Z b i (modO (v.resPrime.val ^ b.n) (m : 𝓞 K) * x a)
  rw [hi, map_mul]

/-- Abstract helper: Teichmüller element `[z]` with `D₀.hi * U ≤ val z` kills `T.F I (Strip.rect b D₀ U)`. -/
private lemma frame_F_kill_teich {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {b : Budget p} {Pr : Prism p K} (T : Frame L Pr b)
    (I : Sector) (D₀ : Band) {U : ℝ} (hU : 0 ≤ U) (hle_U : D₀.hi * U ≤ b.energy)
    (z : Pr.R) (hz_teich : Pr.isTeich z) (τ₀ : AlignedSlot p K) (hz_ne : Pr.ev τ₀ z ≠ 0)
    (hw : D₀.hi * U ≤ Pr.w τ₀ z) :
    T.C.star z (T.F I (Strip.rect b D₀ U)) = ⊥ := by
  have hz0 : z ≠ 0 := fun h0 => hz_ne (h0.symm ▸ map_zero (Pr.ev τ₀))
  unfold Coeff.star
  refine (T.teich I τ₀ hz_teich hz0 ?_).trans (T.F_bot I)
  have hflat := Strip.rect_flat (b := b) (D := D₀) hU hle_U
  intro r hr
  rw [Strip.bot_apply]
  symm
  refine max_eq_left (sub_nonpos.mpr ?_)
  by_cases hmem : r ∈ D₀
  · rw [hflat.of_mem hmem, le_div_iff₀' hr]
    exact (mul_le_mul_of_nonneg_right hmem.2.le hU).trans hw
  · rw [hflat.onBand hmem]
    exact div_nonneg (Pr.w_nonneg τ₀ z) hr.le

set_option maxHeartbeats 600000 in
/-- `[z_d]` with `D₀.hi * U ≤ val z_d` kills `prodMasterS (Strip.rect b D₀ U) N` via `scaleTupleS`. -/
lemma prodMasterS_kill_teich (I : Sector) (D₀ : Band) {U : ℝ} (hU : 0 ≤ U)
    (hle_U : D₀.hi * U ≤ b.energy) (N : ℕ)
    (z : V0 v.resPrime) (hz : z ≠ 0) (hz_ge : D₀.hi * U ≤ (valDomainV0 v.resPrime).val z) :
    (prodMasterS Z hκ b I (Strip.rect b D₀ U) N).pull
        (scaleTupleS Z b ((fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime.val z))) = ⊥ := by
  let Tz : SCoef v.resPrime K := (fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime.val z)
  dsimp only [prodMasterS]
  rw [pull_finset_sup]
  refine le_antisymm (Finset.sup_le fun a _ => ?_) bot_le
  let FP : BProbe Z.series I (Build.X Z b) := Build.mainProbe Z hκ b I (Strip.rect b D₀ U)
  have hcomm : (FP.pull (fun _ => Pi.evalAddMonoidHom (fun _ : Fin N => Build.X Z b _) a)).pull
      (scaleTupleS Z b Tz) =
      (FP.pull ((coeffS Z b).act Tz)).pull
        (fun _ => Pi.evalAddMonoidHom (fun _ : Fin N => Build.X Z b _) a) :=
    (pull_pull FP (fun _ => Pi.evalAddMonoidHom (fun _ : Fin N => Build.X Z b _) a) (scaleTupleS Z b Tz)).trans
      ((pull_congr FP (Eventually.of_forall fun _ _ => rfl)).trans
        (pull_pull FP ((coeffS Z b).act Tz)
          (fun _ => Pi.evalAddMonoidHom (fun _ : Fin N => Build.X Z b _) a)).symm)
  rw [hcomm]
  let τ₀ : AlignedSlot v.resPrime K := (0, emb v 1)
  have hteich : (fontainePrism v.resPrime K).isTeich Tz := ⟨_, ⟨z, rfl⟩, rfl⟩
  have hev : (fontainePrism v.resPrime K).ev τ₀ Tz = (z.untilt : ℂ_[v.resPrime]) := by
    change (fontaineModel v.resPrime).ev 0 (emb v 1)
        ((fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime.val z)) = _
    rw [(fontaineModel v.resPrime).ev_incl 0 (emb v 1) (WittVector.teichmuller v.resPrime.val z),
      (fontaineModel v.resPrime).atShift_T 0 ⟨z, rfl⟩, pow_zero, pow_one]
    exact ainfTheta_teich v.resPrime z
  have hz_untilt_ne : (z.untilt : ℂ_[v.resPrime]) ≠ 0 := by
    intro h0
    have h0u : ((0 : V0 v.resPrime).untilt : ℂ_[v.resPrime]) = 0 := by
      have : (0 : V0 v.resPrime).untilt = 0 := by
        rw [← WittVector.fontaineTheta_teichmuller, WittVector.teichmuller_zero, map_zero]
      simp [this]
    exact hz (zero_dvd_iff.mp (v0_dvd_of_untilt v.resPrime (by rw [h0, h0u])))
  have hev_ne : (fontainePrism v.resPrime K).ev τ₀ Tz ≠ 0 := hev ▸ hz_untilt_ne
  have hw_eq : (fontainePrism v.resPrime K).w τ₀ Tz = (valDomainV0 v.resPrime).val z := by
    change -Real.log ‖(fontainePrism v.resPrime K).ev τ₀ Tz‖ / (v.resPrime.val : ℝ) ^ τ₀.1 = _
    rw [hev, show τ₀.1 = 0 from rfl, pow_zero, div_one]
    simp [valDomainV0, hz]
  have hkill := frame_F_kill_teich (buildFrame Z b hκ) I D₀ hU hle_U Tz hteich τ₀ hev_ne (hw_eq ▸ hz_ge)
  exact (congrArg (fun Q : BProbe Z.series I (Build.X Z b) =>
    Q.pull (fun _ => Pi.evalAddMonoidHom (fun _ : Fin N => Build.X Z b _) a)) hkill).trans_le (pull_bot _).le

/-- Abstract helper: any multiple `Ξ` of `Pr.eta τ ^ q` kills `T.jet I τ q g`. -/
private lemma frame_jet_kill_dvd {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {b : Budget p} {Pr : Prism p K} (T : Frame L Pr b)
    (I : Sector) (τ : AlignedSlot p K) (q : ℕ) (hs : τ.1 ≤ b.shifts) (hq : 2 * q ≤ b.n)
    (g : Strip b) {Ξ : Pr.R} (hdvd : Pr.eta τ ^ q ∣ Ξ) :
    T.C.star Ξ (T.jet I τ q g) = ⊥ := by
  obtain ⟨d, rfl⟩ := hdvd
  rw [Coeff.star_mul, kill_jet' T I hs hq g, Coeff.star_bot]

omit [IsGalois ℚ K] [Z.WindowLaws] in
/-- Abstract helper: pulling an evaluation of a frame probe along `litTuple` commutes with `Build.lit`. -/
private lemma pull_eval_litTuple {I : Sector} {N : ℕ}
    (Q : BProbe Z.series I (Build.X Z b)) (a : Fin N) :
    (Q.pull (fun j => Pi.evalAddMonoidHom (fun _ : Fin N => Build.X Z b j) a)).pull (litTuple Z b N) =
      (Q.pull (fun j => (Build.lit Z b j).toAddMonoidHom)).pull
        (fun _ => Pi.evalAddMonoidHom (fun _ : Fin N => ModO K (v.resPrime.val ^ b.n)) a) := by
  rw [pull_pull, pull_pull]
  exact pull_congr Q (Eventually.of_forall fun _ _ => rfl)

omit [IsGalois ℚ K] [Z.WindowLaws] in
/-- Abstract helper: pulling an evaluation of a frame probe along `scaleTupleS` commutes with `coeffS.act`. -/
private lemma pull_eval_scaleTupleS {I : Sector} {N : ℕ}
    (Q : BProbe Z.series I (Build.X Z b)) (c : SCoef v.resPrime K) (a : Fin N) :
    (Q.pull (fun j => Pi.evalAddMonoidHom (fun _ : Fin N => Build.X Z b j) a)).pull (scaleTupleS Z b c) =
      (Q.pull ((coeffS Z b).act c)).pull
        (fun j => Pi.evalAddMonoidHom (fun _ : Fin N => Build.X Z b j) a) := by
  rw [pull_pull, pull_pull]
  exact pull_congr Q (Eventually.of_forall fun _ _ => rfl)

end FrameKilling

/-! ### 4.4 Theorem `thm:B4` (Digits Bound, `rem:B6truncated` Part 2, `eq:B6portal` & `eq:B6triportal`) -/

section MainPortal

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)

omit [IsGalois ℚ K] [Z.WindowLaws] in
/-- A probe bounded by a tap and killed by multiplication by q reads only
the prefix modulo q. The ambient modulus need only be divisible by q. -/
private lemma le_prefix_of_mul_kill {I : Sector} {α : Type} [Fintype α]
    {q m : ℕ} [NeZero q] [NeZero m] (hd : q ∣ m) {U : ℝ} (hU : 0 ≤ U)
    (A : BProbe Z.series I (fun _ => α → ModO K m))
    (hAU : A ≤ BProbe.tap U) (hA0 : A.pull (mulTuple Z q) = ⊥) :
    A ≤ (BProbe.tap U).pull (downTuple hd) := by
  obtain ⟨m', rfl⟩ := hd
  have : NeZero m' := ⟨right_ne_zero_of_mul (NeZero.ne (q * m'))⟩
  have hs := prefix_split_modO_tuple (L := Z.series) (I := I) (K := K) (α := α) q m' hU
  have hcomp : (A.pull (mulIncTuple q m')).pull (downTuple (dvd_mul_left m' q)) =
      A.pull (mulTuple Z q) := by
    rw [pull_pull]
    exact pull_congr A (Eventually.of_forall fun _ x => funext fun a => mulInc_reduce_eq_mul _ _ (x a))
  have hz : (A.pull (mulIncTuple q m')).cap = 0 := by
    rw [← cap_pull _ _ (surj_downTuple (dvd_mul_left m' q)), hcomp, hA0, cap_bot]
  have hprem := (prefix_removal_cap_inf (mulIncTuple q m') hs.1 hs.2.1 hs.2.2 hAU).1
  rw [hz, sub_zero] at hprem
  exact inf_eq_left.mp (eq_of_cap_le inf_le_left hprem.symm.le)

set_option maxHeartbeats 1800000 in
/-- **`thm:B4` (Part 1: Fixed-digit bound `Q = Q_2`, `eq:B6digits`) & `rem:B6truncated` (Part 2)**:
for any `k, r`, period partition `D_k` of `D₀`, per-input scalar jet profiles `req_i`,
difference rows `L_row`, unimodular flag `F_v` (`F_v * F_inv = 1`, `F_inv * F_v = 1`),
weights `0 ≤ w' j ≤ U ≤ H`, positive integers `P, m', l` with `p^{b.n} ∣ m'` and `p^l ∣ m'`:
1. Whenever `l` satisfies the fixed-digit bound `∑_{τ ∈ τSet} (J_τ + n_τ - 1) ≤ l` (independent of
   `P, H, L_row, F_v, Z, κ`), the common probe satisfies `Q = Q_2`.
2. For every `H ≥ U` (with `l` as above),
   `Q.cap - b_pre.cap = D_{v,H}^{gr}(P) - ∑_i D_{v,H}^{(i)}(P)` (`rem:B6truncated` part 2)! -/
theorem thm_B4_digits_and_truncated (I : Sector)
    {D₀ : Band} (hD₀ : Period v.resPrime D₀)
    {ι_p : Type*} [Fintype ι_p] (D_k : ι_p → Band)
    (hD_disj : Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ))
    (hD_union : (⋃ k ∈ (Finset.univ : Finset ι_p), (D_k k : Set ℝ)) = (D₀ : Set ℝ))
    {k r : ℕ}
    {α_ki : ι_p → Fin k → Type*} [∀ m i, Fintype (α_ki m i)]
    (req_i : ∀ (m : ι_p) (i : Fin k), LocalReq v.resPrime K (α_ki m i) 1)
    (hrow_i : ∀ m i a, (req_i m i).row a 0 = 1)
    (L_row : Fin k → Fin r → 𝓞 K)
    (F_v F_inv : Matrix (Fin r) (Fin r) (𝓞 K))
    (hFF_inv : F_v * F_inv = 1) (hF_invF : F_inv * F_v = 1)
    {U H : ℝ} (hU : 0 < U) (hUH : U ≤ H) (w' : Fin r → ℝ)
    (hw'0 : ∀ j, 0 ≤ w' j) (hw'U : ∀ j, w' j ≤ U)
    (hle_H : D₀.hi * H ≤ b.energy)
    (hprec : ∀ m : ι_p, ∀ i : Fin k, ∀ a : α_ki m i, 0 < (req_i m i).order a →
      ((req_i m i).slot a).1 ≤ b.shifts ∧ 2 * (req_i m i).order a ≤ b.n ∧
      ∃ n : ℕ, (req_i m i).order a + n - 1 ≤ b.n ∧
        (v.resPrime.val : ℝ) ^ ((req_i m i).slot a).1 * ((D_k m).hi * H) ≤ (n : ℝ) * Real.log v.resPrime.val)
    (P m' l : ℕ) [NeZero P] [NeZero m'] (hd : v.resPrime.val ^ b.n ∣ m')
    (hl_div : v.resPrime.val ^ l ∣ m')
    -- Fixed-digit parameters `τSet, J_max, n_U` depending ONLY on `(E, v, U, req_i, D₀)`!
    (τSet : Finset (AlignedSlot v.resPrime K))
    (J_max n_U : AlignedSlot v.resPrime K → ℕ)
    (hJ_pos : ∀ τ ∈ τSet, 1 ≤ J_max τ)
    (hJ_cover : ∀ (m : ι_p) (i : Fin k) (a : α_ki m i), 0 < (req_i m i).order a →
      (req_i m i).slot a ∈ τSet ∧ (req_i m i).order a ≤ J_max ((req_i m i).slot a))
    (hn_U : ∀ τ ∈ τSet, (v.resPrime.val : ℝ) ^ τ.1 * (D₀.hi * U) < (n_U τ : ℝ) * Real.log v.resPrime.val)
    (hl_digits : ∑ τ ∈ τSet, (J_max τ + n_U τ - 1) ≤ l) :
    let J_p (i : Fin k) : BProbe Z.series I (fun _ => ModO K (v.resPrime.val ^ b.n)) :=
      Finset.univ.sup fun m : ι_p =>
        (Finset.univ.filter fun a : α_ki m i => 0 < (req_i m i).order a).sup fun a =>
          ((buildFrame Z b hκ).jet I ((req_i m i).slot a) ((req_i m i).order a) (Strip.rect b (D_k m) H)).pull
            (fun j => (Build.lit Z b j).toAddMonoidHom)
    let w_all : Fin (k + r) → ℝ := Fin.addCases (fun _ => U) w'
    let b_pre : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (P * m')) :=
      (BProbe.tap H).pull (downTuple (dvd_mul_right P m'))
    let M : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (P * m')) :=
      (Finset.univ.sup fun i : Fin k =>
        (J_p i).pull (fun _ => Pi.evalAddMonoidHom _ (Fin.castAdd r i))).pull
        (downTuple (hd.trans (dvd_mul_left m' P)))
    let A_0 : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (P * m')) :=
      (Finset.univ.sup fun a : Fin (k + r) =>
        (BProbe.tap (w_all a)).pull (fun _ => Pi.evalAddMonoidHom _ a)).pull
        (fun _ => portalCoord L_row F_v (P * m'))
    let T_ext : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (P * m')) :=
      (BProbe.tap U).pull (downTuple (mul_dvd_mul_left P hl_div))
    let Q_2 : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (P * m')) :=
      (b_pre ⊔ M) ⊓ (b_pre ⊔ A_0)
    let Q : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (P * m')) :=
      Q_2 ⊓ (b_pre ⊔ T_ext)
    Q = Q_2 ∧
    Q.cap - b_pre.cap =
      (∑ m : ι_p, ∫ u in (D_k m : Set ℝ),
          truncColength (reqGr (req_i m) L_row F_inv) P (u * H) (fun a => u * w_all a) * u⁻¹ ∂logHaar) -
      (∑ i : Fin k, ∑ m : ι_p, ∫ u in (D_k m : Set ℝ),
          truncColength (req_i m i) P (u * H) (fun _ => 0) * u⁻¹ ∂logHaar) := by
  intro J_p w_all b_pre M A_0 T_ext Q_2 Q
  have hH : 0 < H := hU.trans_le hUH
  have hw_all0 : ∀ a : Fin (k + r), 0 ≤ w_all a := fun a =>
    Fin.addCases (motive := fun a => 0 ≤ w_all a) (fun _ => by simp [w_all, hU.le]) (fun j => by simp [w_all, hw'0 j]) a
  have hw_allU : ∀ a : Fin (k + r), w_all a ≤ U := fun a =>
    Fin.addCases (motive := fun a => w_all a ≤ U) (fun _ => by simp [w_all]) (fun j => by simp [w_all, hw'U j]) a
  have hw_allH : ∀ a : Fin (k + r), w_all a ≤ H := fun a => (hw_allU a).trans hUH
  have hle_U : D₀.hi * U ≤ b.energy :=
    (mul_le_mul_of_nonneg_left hUH D₀.hi_pos.le).trans hle_H
  have hDm_le : ∀ m : ι_p, D_k m ≤ D₀ := fun m u hu => by
    rw [← hD_union]; exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_univ m, hu⟩
  have hrect_D0_simple : (Strip.rect b D₀ H).Simple :=
    ⟨D₀, hD₀, ((Strip.le_rect hH.le).mp le_rfl).1⟩
  -- Define `M_p`, `M_small`, `A_0_p`, `A_0_small` on `ModO K (p^{b.n})` and `ModO K m'`.
  let M_p : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (v.resPrime.val ^ b.n)) :=
    Finset.univ.sup fun i : Fin k => (J_p i).pull (fun _ => Pi.evalAddMonoidHom _ (Fin.castAdd r i))
  let M_small : BProbe Z.series I (fun _ => Fin (k + r) → ModO K m') := M_p.pull (downTuple hd)
  let A_0_p : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (v.resPrime.val ^ b.n)) :=
    (Finset.univ.sup fun a : Fin (k + r) =>
      (BProbe.tap (w_all a)).pull (fun _ => Pi.evalAddMonoidHom _ a)).pull
      (fun _ => portalCoord L_row F_v (v.resPrime.val ^ b.n))
  let A_0_small : BProbe Z.series I (fun _ => Fin (k + r) → ModO K m') :=
    (Finset.univ.sup fun a : Fin (k + r) =>
      (BProbe.tap (w_all a)).pull (fun _ => Pi.evalAddMonoidHom _ a)).pull
      (fun _ => portalCoord L_row F_v m')
  -- Step 1: Prefix removal at `P` on `[b_pre, tap H]` via `mulIncTuple P m'`.
  have hJp_le : ∀ i : Fin k, J_p i ≤ BProbe.tap H := fun i =>
    Finset.sup_le fun m _ => Finset.sup_le fun a _ =>
      (le_tap hH.le).mpr (((buildFrame Z b hκ).ceil_jet I _ _ ((Strip.le_rect hH.le).mp le_rfl).2).pull hH.le _)
  have hMp_le : M_p ≤ BProbe.tap H :=
    Finset.sup_le fun i _ => (pull_mono _ (hJp_le i)).trans ((le_tap hH.le).mpr ((ceil_tap hH.le).pull hH.le _))
  have hM_le : M ≤ BProbe.tap H :=
    (pull_mono _ hMp_le).trans ((le_tap hH.le).mpr ((ceil_tap hH.le).pull hH.le _))
  have hA0_le_U : A_0 ≤ BProbe.tap U := by
    refine (pull_mono _ (Finset.sup_le fun a _ =>
      (pull_mono _ (tap_mono (hw_allU a))).trans ((le_tap hU.le).mpr ((ceil_tap hU.le).pull hU.le _)))).trans
      ((le_tap hU.le).mpr ((ceil_tap hU.le).pull hU.le _))
  have hA0_le : A_0 ≤ BProbe.tap H := hA0_le_U.trans (tap_mono hUH)
  have hText_le : T_ext ≤ BProbe.tap H :=
    ((le_tap hU.le).mpr ((ceil_tap hU.le).pull hU.le _)).trans (tap_mono hUH)
  have hb_le : b_pre ≤ BProbe.tap H := (le_tap hH.le).mpr ((ceil_tap hH.le).pull hH.le _)
  have hb_pull0 : b_pre.pull (mulIncTuple P m') = ⊥ := by
    dsimp only [b_pre]; rw [pull_pull]
    have h0 : (BProbe.tap H : BProbe Z.series I (fun _ => Fin (k + r) → ModO K P)).pull
        (fun i => (downTuple (dvd_mul_right P m') i).comp (mulIncTuple P m' i)) =
        (BProbe.tap H).pull (0 : ∀ _ : Z.ι, (Fin (k + r) → ModO K m') →+ (Fin (k + r) → ModO K P)) :=
      pull_congr _ (Eventually.of_forall fun _ x => funext fun a => reduce_mulInc_zero P m' (x a))
    rw [h0, pull_zero]
  have hdiff_P : ((BProbe.tap H : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (P * m'))).pull
        (mulIncTuple P m')).cap - (b_pre.pull (mulIncTuple P m')).cap =
      (BProbe.tap H : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (P * m'))).cap - b_pre.cap := by
    rw [hb_pull0, cap_bot, sub_zero, tap_pull_mulIncTuple P m' hH.le]
    dsimp only [b_pre]
    rw [cap_pull _ _ (surj_downTuple (dvd_mul_right P m')),
      cap_tap_modO_tuple m' hH.le, cap_tap_modO_tuple (P * m') hH.le, cap_tap_modO_tuple P hH.le,
      Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne P))
        (Nat.cast_ne_zero.mpr (NeZero.ne m'))]
    ring
  -- Compute pulls along `mulIncTuple P m'` of `M`, `A_0`, `T_ext`.
  have hM_pull : M.pull (mulIncTuple P m') = M_small.pull (mulTuple Z P) := by
    dsimp only [M, M_small]
    rw [pull_pull, pull_pull]
    refine pull_congr M_p (Eventually.of_forall fun _ x => funext fun a => ?_)
    change reduce (hd.trans (dvd_mul_left m' P)) (mulInc P m' (x a)) = reduce hd (modO m' (P : 𝓞 K) * x a)
    rw [reduce_mulInc_of_dvd hd (x a), map_mul, reduce_modO]
  have hA0_pull : A_0.pull (mulIncTuple P m') = A_0_small := by
    dsimp only [A_0, A_0_small]
    rw [pull_pull]
    have hcomm : (Finset.univ.sup fun a : Fin (k + r) =>
          (BProbe.tap (w_all a) : BProbe Z.series I (fun _ => ModO K (P * m'))).pull
            (fun _ => Pi.evalAddMonoidHom _ a)).pull
          (fun i => (portalCoord L_row F_v (P * m')).comp (mulIncTuple P m' i)) =
        ((Finset.univ.sup fun a : Fin (k + r) =>
          (BProbe.tap (w_all a) : BProbe Z.series I (fun _ => ModO K (P * m'))).pull
            (fun _ => Pi.evalAddMonoidHom _ a)).pull (mulIncTuple P m')).pull
          (fun _ => portalCoord L_row F_v m') := by
      rw [pull_pull]
      exact pull_congr _ (Eventually.of_forall fun _ x => portalCoord_comp_mulIncTuple L_row F_v P m' x)
    rw [hcomm, pull_finset_sup]
    congr 1
    refine Finset.sup_congr rfl fun a _ => ?_
    rw [pull_pull]
    have hev : (BProbe.tap (w_all a) : BProbe Z.series I (fun _ => ModO K (P * m'))).pull
        (fun i => (Pi.evalAddMonoidHom (fun _ : Fin (k + r) => ModO K (P * m')) a).comp (mulIncTuple P m' i)) =
        ((BProbe.tap (w_all a) : BProbe Z.series I (fun _ => ModO K (P * m'))).pull
          (fun _ => mulInc P m')).pull (fun _ => Pi.evalAddMonoidHom _ a) := by
      rw [pull_pull]; exact pull_congr _ (Eventually.of_forall fun _ _ => rfl)
    rw [hev, tap_pull_mulInc P m' (hw_all0 a)]
  have hText_pull : T_ext.pull (mulIncTuple P m') = (BProbe.tap U).pull (downTuple hl_div) := by
    dsimp only [T_ext]; rw [pull_pull]
    have : NeZero (v.resPrime.val ^ l) := ⟨pow_ne_zero l v.resPrime.prop.ne_zero⟩
    have hcomm : (BProbe.tap U : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (P * v.resPrime.val ^ l))).pull
        (fun i => (downTuple (mul_dvd_mul_left P hl_div) i).comp (mulIncTuple P m' i)) =
        ((BProbe.tap U : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (P * v.resPrime.val ^ l))).pull
          (mulIncTuple P (v.resPrime.val ^ l))).pull (downTuple hl_div) := by
      rw [pull_pull]
      exact pull_congr _ (Eventually.of_forall fun _ x => funext fun a => reduce_mulInc_mul hl_div (x a))
    rw [hcomm, tap_pull_mulIncTuple P (v.resPrime.val ^ l) hU.le]
  have hQ2_pull : Q_2.pull (mulIncTuple P m') = M_small.pull (mulTuple Z P) ⊓ A_0_small := by
    dsimp only [Q_2]
    rw [pull_inf_interval_bprobe (mulIncTuple P m') hdiff_P le_sup_left (sup_le hb_le hM_le)
      le_sup_left (sup_le hb_le hA0_le), pull_sup, pull_sup, hb_pull0, bot_sup_eq, bot_sup_eq,
      hM_pull, hA0_pull]
  -- Step 2: `M_small.pull (mulTuple Z P) ≤ M_small` (scalar stability) and `A_0_small ≤ tap U`.
  have hMp_stab : M_p.pull (mulTuple Z P) ≤ M_p := by
    dsimp only [M_p]; rw [pull_finset_sup]
    refine Finset.sup_mono_fun fun i _ => ?_
    have hcomm : ((J_p i).pull (fun _ => Pi.evalAddMonoidHom _ (Fin.castAdd r i))).pull (mulTuple Z P) =
        ((J_p i).pull (mulBy (P : 𝓞 K))).pull (fun _ => Pi.evalAddMonoidHom _ (Fin.castAdd r i)) := by
      rw [pull_pull, pull_pull]; exact pull_congr _ (Eventually.of_forall fun _ _ => rfl)
    rw [hcomm]; refine pull_mono _ ?_
    dsimp only [J_p]; rw [pull_finset_sup]
    refine Finset.sup_mono_fun fun m _ => ?_
    rw [pull_finset_sup]
    refine Finset.sup_mono_fun fun a _ => ?_
    have hlit : (((buildFrame Z b hκ).jet I ((req_i m i).slot a) ((req_i m i).order a) (Strip.rect b (D_k m) H)).pull
        (fun j => (Build.lit Z b j).toAddMonoidHom)).pull (mulBy (P : 𝓞 K)) =
        ((buildFrame Z b hκ).C.star ((fontainePrism v.resPrime K).of (P : 𝓞 K))
          ((buildFrame Z b hκ).jet I ((req_i m i).slot a) ((req_i m i).order a) (Strip.rect b (D_k m) H))).pull
          (fun j => (Build.lit Z b j).toAddMonoidHom) :=
      (buildFrame Z b hκ).lit_mulBy _ (P : 𝓞 K)
    rw [hlit]
    exact pull_mono _ ((buildFrame Z b hκ).C.star_le ((buildFrame Z b hκ).stable_jet I _ _ _) _)
  have hMsmall_stab : M_small.pull (mulTuple Z P) ≤ M_small := by
    dsimp only [M_small]
    have hcomm : (M_p.pull (downTuple hd)).pull (mulTuple Z P) = (M_p.pull (mulTuple Z P)).pull (downTuple hd) := by
      rw [pull_pull, pull_pull]
      refine pull_congr M_p (Eventually.of_forall fun _ x => funext fun a => ?_)
      change reduce hd (modO m' (P : 𝓞 K) * x a) = modO (v.resPrime.val ^ b.n) (P : 𝓞 K) * reduce hd (x a)
      rw [map_mul, reduce_modO]
    rw [hcomm]; exact pull_mono _ hMp_stab
  have hA0_small_le_U : A_0_small ≤ BProbe.tap U :=
    (pull_mono _ (Finset.sup_le fun a _ =>
      (pull_mono _ (tap_mono (hw_allU a))).trans ((le_tap hU.le).mpr ((ceil_tap hU.le).pull hU.le _)))).trans
      ((le_tap hU.le).mpr ((ceil_tap hU.le).pull hU.le _))
  -- Step 3: Modulus extension (`modulus_extension_coord`) drops prime-to-`p` digits!
  have hMp_le_H_small : M_small ≤ (BProbe.tap H).pull (downTuple hd) := pull_mono _ hMp_le
  have hdrop_U : (BProbe.tap U : BProbe Z.series I (fun _ => Fin (k + r) → ModO K m')) ⊓ M_small =
      ((BProbe.tap U : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (v.resPrime.val ^ b.n))) ⊓ M_p).pull
        (downTuple hd) := by
    have hme := (modulus_extension_coord (L := Z.series) (I := I) (K := K) (α := Fin (k + r))
      (q := v.resPrime.val ^ b.n) (m' := m') hd hH.le (fun _ => U)
      (fun _ => hU.le) (fun _ => hUH) hMp_le_H_small).2
    have htap_pi : ∀ (N_mod : ℕ) [NeZero N_mod],
        (BProbe.tap U : BProbe Z.series I (fun _ => Fin (k + r) → ModO K N_mod)) =
        Finset.univ.sup fun a : Fin (k + r) =>
          (BProbe.tap U : BProbe Z.series I (fun _ => ModO K N_mod)).pull (fun _ => Pi.evalAddMonoidHom _ a) := by
      intro N_mod _
      refine (eq_of_cap_le (Finset.sup_le fun a _ => (le_tap hU.le).mpr ((ceil_tap hU.le).pull hU.le _)) ?_).symm
      rw [cap_pi_sup, cap_tap_modO_tuple N_mod hU.le]
      simp_rw [cap_tap_modO N_mod hU.le]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    rw [htap_pi m'] at *
    rw [hme, ← htap_pi (v.resPrime.val ^ b.n)]
    have hdiff_d : ((BProbe.tap H : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (v.resPrime.val ^ b.n))).pull
          (downTuple hd)).cap -
        ((⊥ : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (v.resPrime.val ^ b.n))).pull (downTuple hd)).cap =
        (BProbe.tap H : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (v.resPrime.val ^ b.n))).cap -
        (⊥ : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (v.resPrime.val ^ b.n))).cap := by
      rw [cap_pull _ _ (surj_downTuple hd), pull_bot, cap_bot, cap_bot]
    exact (pull_inf_interval_bprobe (downTuple hd) hdiff_d bot_le (tap_mono hUH) bot_le hMp_le).symm
  -- Step 4: Lift `M_p ⊓ tap U` to the frame and kill by `(p^l : SCoef)` via `pow_p_mem_span_prod_eta_teich`!
  let M_f : BProbe Z.series I (fun j => Fin (k + r) → Build.X Z b j) :=
    Finset.univ.sup fun i : Fin k =>
      Finset.univ.sup fun m : ι_p =>
        (Finset.univ.filter fun a : α_ki m i => 0 < (req_i m i).order a).sup fun a =>
          ((buildFrame Z b hκ).jet I ((req_i m i).slot a) ((req_i m i).order a) (Strip.rect b (D_k m) H)).pull
            (fun _ => Pi.evalAddMonoidHom _ (Fin.castAdd r i))
  let T_Uf : BProbe Z.series I (fun j => Fin (k + r) → Build.X Z b j) :=
    prodMasterS Z hκ b I (Strip.rect b D₀ U) (k + r)
  have hMf_pull : M_f.pull (litTuple Z b (k + r)) = M_p := by
    dsimp only [M_f, M_p, J_p]
    rw [pull_finset_sup]
    refine Finset.sup_congr rfl fun i _ => ?_
    rw [pull_finset_sup, pull_finset_sup]
    refine Finset.sup_congr rfl fun m _ => ?_
    rw [pull_finset_sup, pull_finset_sup]
    refine Finset.sup_congr rfl fun a _ =>
      pull_eval_litTuple Z b
        ((buildFrame Z b hκ).jet I ((req_i m i).slot a) ((req_i m i).order a) (Strip.rect b (D_k m) H))
        (Fin.castAdd r i)
  have hTUf_pull : T_Uf.pull (litTuple Z b (k + r)) = BProbe.tap U := by
    have htap_pi : (BProbe.tap U : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (v.resPrime.val ^ b.n))) =
        Finset.univ.sup fun a : Fin (k + r) => (BProbe.tap U).pull (fun _ => Pi.evalAddMonoidHom _ a) := by
      refine (eq_of_cap_le (Finset.sup_le fun a _ => (le_tap hU.le).mpr ((ceil_tap hU.le).pull hU.le _)) ?_).symm
      rw [cap_pi_sup, cap_tap_modO_tuple (v.resPrime.val ^ b.n) hU.le]
      simp_rw [cap_tap_modO (v.resPrime.val ^ b.n) hU.le]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith
    rw [htap_pi]
    dsimp only [T_Uf, prodMasterS]
    rw [pull_finset_sup]
    refine Finset.sup_congr rfl fun a _ => ?_
    rw [pull_pull]
    have hcomp : (Build.mainProbe Z hκ b I (Strip.rect b D₀ U)).pull
        (fun j => (Pi.evalAddMonoidHom (fun _ : Fin (k + r) => Build.X Z b j) a).comp (litTuple Z b (k + r) j)) =
        ((Build.mainProbe Z hκ b I (Strip.rect b D₀ U)).pull
          (fun j => (Build.lit Z b j).toAddMonoidHom)).pull (fun _ => Pi.evalAddMonoidHom _ a) := by
      rw [pull_pull]; exact pull_congr _ (Eventually.of_forall fun _ _ => rfl)
    rw [hcomp, Build.saturate_main hD₀ (Strip.rect_flat hU.le hle_U)]
  have hMf_le : M_f ≤ prodMasterS Z hκ b I (Strip.rect b D₀ H) (k + r) := by
    refine Finset.sup_le fun i _ => Finset.sup_le fun m _ => Finset.sup_le fun a _ => ?_
    refine ((pull_mono _ ((buildFrame Z b hκ).jet_le I _ _ _)).trans
      (pull_mono _ ((buildFrame Z b hκ).F_mono I
        ((Strip.le_rect hH.le).mpr ⟨((Strip.le_rect hH.le).mp le_rfl).1.mono (hDm_le m),
          ((Strip.le_rect hH.le).mp le_rfl).2⟩)))).trans ?_
    exact Finset.le_sup (f := fun a : Fin (k + r) =>
      (Build.mainProbe Z hκ b I (Strip.rect b D₀ H)).pull (fun _ => Pi.evalAddMonoidHom _ a))
      (Finset.mem_univ (Fin.castAdd r i))
  have hTUf_le : T_Uf ≤ prodMasterS Z hκ b I (Strip.rect b D₀ H) (k + r) :=
    Finset.sup_mono_fun fun a _ => pull_mono _ ((buildFrame Z b hκ).F_mono I
      ((Strip.le_rect hH.le).mpr ⟨((Strip.le_rect hU.le).mp le_rfl).1,
        (((Strip.le_rect hU.le).mp le_rfl).2).mono hUH⟩))
  -- Pick `z_d ∈ V0 p` with `D₀.hi * U < val z_d` and `p^{τ.1} * val z_d ≤ n_U τ * log p` for all `τ ∈ τSet`!
  have hex_zd : ∃ z_d : V0 v.resPrime, z_d ≠ 0 ∧
      D₀.hi * U ≤ (valDomainV0 v.resPrime).val z_d ∧
      ∀ τ ∈ τSet, (v.resPrime.val : ℝ) ^ τ.1 * (valDomainV0 v.resPrime).val z_d ≤
        (n_U τ : ℝ) * Real.log v.resPrime.val := by
    by_cases hne : τSet.Nonempty
    · let bound (τ : AlignedSlot v.resPrime K) : ℝ :=
        ((n_U τ : ℝ) * Real.log v.resPrime.val) / (v.resPrime.val : ℝ) ^ τ.1
      let B_min : ℝ := τSet.inf' hne bound
      have hlt : D₀.hi * U < B_min := by
        rw [Finset.lt_inf'_iff]
        intro τ hτ
        dsimp only [bound]
        rw [lt_div_iff₀ (pow_pos (Nat.cast_pos.mpr v.resPrime.prop.pos) _), mul_comm]
        exact hn_U τ hτ
      obtain ⟨z_d, hz_d, hlb, hub⟩ := exists_valGroupV0_between (p := v.resPrime)
        (mul_nonneg D₀.hi_pos.le hU.le) hlt
      refine ⟨z_d, hz_d, hlb, fun τ hτ => ?_⟩
      have hle_τ : (valDomainV0 v.resPrime).val z_d ≤ bound τ := hub.le.trans (Finset.inf'_le bound hτ)
      dsimp only [bound] at hle_τ
      rwa [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr v.resPrime.prop.pos) _), mul_comm] at hle_τ
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      obtain ⟨z_d, hz_d, hlb, _⟩ := exists_valGroupV0_between (p := v.resPrime)
        (mul_nonneg D₀.hi_pos.le hU.le) (lt_add_one (D₀.hi * U))
      exact ⟨z_d, hz_d, hlb, fun τ hτ => absurd (hne ▸ hτ) (Finset.notMem_empty _)⟩
  obtain ⟨z_d, hz_d, hzd_ge, hzd_ub⟩ := hex_zd
  let Ξ : SCoef v.resPrime K := ∏ τ ∈ τSet, etaSlot (p := v.resPrime) (K := K) τ ^ J_max τ
  let Tz : SCoef v.resPrime K := (fontaineModel v.resPrime).incl K (WittVector.teichmuller v.resPrime.val z_d)
  have hMf_kill : M_f.pull (scaleTupleS Z b Ξ) = ⊥ := by
    dsimp only [M_f]; rw [pull_finset_sup]
    refine le_antisymm (Finset.sup_le fun i _ => ?_) bot_le
    rw [pull_finset_sup]
    refine Finset.sup_le fun m _ => ?_
    rw [pull_finset_sup]
    refine Finset.sup_le fun a ha => ?_
    have hpos : 0 < (req_i m i).order a := (Finset.mem_filter.mp ha).2
    obtain ⟨hs, hq, _⟩ := hprec m i a hpos
    obtain ⟨hmem, hJle⟩ := hJ_cover m i a hpos
    have hcomm : (((buildFrame Z b hκ).jet I ((req_i m i).slot a) ((req_i m i).order a) (Strip.rect b (D_k m) H)).pull
        (fun _ => Pi.evalAddMonoidHom _ (Fin.castAdd r i))).pull (scaleTupleS Z b Ξ) =
        ((buildFrame Z b hκ).C.star Ξ
          ((buildFrame Z b hκ).jet I ((req_i m i).slot a) ((req_i m i).order a) (Strip.rect b (D_k m) H))).pull
          (fun _ => Pi.evalAddMonoidHom _ (Fin.castAdd r i)) :=
      pull_eval_scaleTupleS Z b
        ((buildFrame Z b hκ).jet I ((req_i m i).slot a) ((req_i m i).order a) (Strip.rect b (D_k m) H))
        Ξ (Fin.castAdd r i)
    rw [hcomm]
    have hdvd_Ξ : (fontainePrism v.resPrime K).eta ((req_i m i).slot a) ^ (req_i m i).order a ∣ Ξ :=
      (pow_dvd_pow _ hJle).trans (Finset.dvd_prod_of_mem _ hmem)
    have hk := frame_jet_kill_dvd (buildFrame Z b hκ) I ((req_i m i).slot a)
      ((req_i m i).order a) hs hq (Strip.rect b (D_k m) H) (Ξ := Ξ) hdvd_Ξ
    rw [hk]
    exact (pull_bot (fun j => Pi.evalAddMonoidHom (fun _ : Fin (k + r) => Build.X Z b j)
      (Fin.castAdd r i))).le
  have hTUf_kill : T_Uf.pull (scaleTupleS Z b Tz) = ⊥ :=
    prodMasterS_kill_teich Z hκ b I D₀ hU.le hle_U (k + r) z_d hz_d hzd_ge
  have hmeet_kill_Ξ : (M_f ⊓ T_Uf).pull (scaleTupleS Z b Ξ) = ⊥ :=
    le_antisymm ((pull_mono _ inf_le_left).trans hMf_kill.le) bot_le
  have hmeet_kill_Tz : (M_f ⊓ T_Uf).pull (scaleTupleS Z b Tz) = ⊥ :=
    le_antisymm ((pull_mono _ inf_le_right).trans hTUf_kill.le) bot_le
  have hpl_mem : (v.resPrime.val : SCoef v.resPrime K) ^ l ∈ Ideal.span ({Ξ, Tz} : Set (SCoef v.resPrime K)) :=
    pow_p_mem_span_prod_eta_teich τSet J_max n_U hJ_pos z_d hz_d hzd_ub l hl_digits
  have hmeet_kill_pl : (M_f ⊓ T_Uf).pull (scaleTupleS Z b ((v.resPrime.val ^ l : ℕ) : SCoef v.resPrime K)) = ⊥ := by
    rw [Nat.cast_pow]
    exact scaleTupleS_kill_ideal Z b (M_f ⊓ T_Uf) hmeet_kill_Ξ hmeet_kill_Tz hpl_mem
  have hMpU_kill_pl : (M_p ⊓ BProbe.tap U).pull (mulTuple Z (v.resPrime.val ^ l)) = ⊥ := by
    have hinf_lit : (M_f ⊓ T_Uf).pull (litTuple Z b (k + r)) = M_p ⊓ BProbe.tap U := by
      rw [litTuple_preserves_inf Z hκ b I hrect_D0_simple hMf_le hTUf_le, hMf_pull, hTUf_pull]
    rw [← hinf_lit, ← scaleTupleS_natCast_litTuple Z hκ b (M_f ⊓ T_Uf) (v.resPrime.val ^ l),
      hmeet_kill_pl, pull_bot]
  -- Step 5: Prefix removal at `p^l` on `ModO K m'` yields `M_small ⊓ tap U ≤ (tap U).pull (downTuple hl_div)`!
  have hQ2_le_ext : Q_2.pull (mulIncTuple P m') ≤ (BProbe.tap U).pull (downTuple hl_div) := by
    have hle1 : Q_2.pull (mulIncTuple P m') ≤ BProbe.tap U ⊓ M_small := by
      rw [hQ2_pull, inf_comm]
      exact inf_le_inf hA0_small_le_U hMsmall_stab
    refine hle1.trans ?_
    have hkill_small : (BProbe.tap U ⊓ M_small).pull (mulTuple Z (v.resPrime.val ^ l)) = ⊥ := by
      rw [hdrop_U, pull_pull]
      have hcomm : ((BProbe.tap U ⊓ M_p).pull (downTuple hd)).pull (mulTuple Z (v.resPrime.val ^ l)) =
          ((BProbe.tap U ⊓ M_p).pull (mulTuple Z (v.resPrime.val ^ l))).pull (downTuple hd) := by
        rw [pull_pull, pull_pull]
        refine pull_congr _ (Eventually.of_forall fun _ x => funext fun a => ?_)
        change reduce hd (modO m' ((v.resPrime.val ^ l : ℕ) : 𝓞 K) * x a) =
          modO (v.resPrime.val ^ b.n) ((v.resPrime.val ^ l : ℕ) : 𝓞 K) * reduce hd (x a)
        rw [map_mul, reduce_modO]
      rw [← pull_pull, hcomm, inf_comm, hMpU_kill_pl, pull_bot]
    exact le_prefix_of_mul_kill Z hl_div hU.le (BProbe.tap U ⊓ M_small) inf_le_left hkill_small
  have hQ_eq_Q2 : Q = Q_2 := by
    dsimp only [Q]
    refine inf_eq_left.mpr ?_
    rw [← pull_le_iff_interval_bprobe (mulIncTuple P m') hdiff_P
      (le_inf le_sup_left le_sup_left) (inf_le_left.trans (sup_le hb_le hM_le))
      le_sup_left (sup_le hb_le hText_le), pull_sup, hb_pull0, bot_sup_eq, hText_pull]
    exact hQ2_le_ext
  -- Step 6: Compute `Q.cap - b_pre.cap = D_{v,H}^{gr}(P) - ∑_i D_{v,H}^{(i)}(P)`!
  have hQ_cap : Q.cap - b_pre.cap =
      (M_p.pull (mulTuple Z P)).cap - ((A_0_p ⊔ M_p.pull (mulTuple Z P)).cap - A_0_p.cap) := by
    rw [hQ_eq_Q2]
    have hdiff_Q2 := cap_sub_pull_interval_bprobe (mulIncTuple P m') hdiff_P (U := Q_2) (V := b_pre)
      (le_inf le_sup_left le_sup_left) (inf_le_left.trans (sup_le hb_le hM_le)) le_rfl hb_le
    rw [hb_pull0, cap_bot, sub_zero, hQ2_pull] at hdiff_Q2
    rw [← hdiff_Q2]
    -- Drop prime-to-`p` digits from `A_0_small` via `portalCoordInv` + `modulus_extension_coord`!
    let B_small : BProbe Z.series I (fun _ => Fin (k + r) → ModO K m') :=
      Finset.univ.sup fun a : Fin (k + r) => (BProbe.tap (w_all a)).pull (fun _ => Pi.evalAddMonoidHom _ a)
    let B_p : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (v.resPrime.val ^ b.n)) :=
      Finset.univ.sup fun a : Fin (k + r) => (BProbe.tap (w_all a)).pull (fun _ => Pi.evalAddMonoidHom _ a)
    have hMP_small_eq : M_small.pull (mulTuple Z P) = (M_p.pull (mulTuple Z P)).pull (downTuple hd) := by
      dsimp only [M_small]; rw [pull_pull, pull_pull]
      refine pull_congr M_p (Eventually.of_forall fun _ x => funext fun a => ?_)
      change reduce hd (modO m' (P : 𝓞 K) * x a) = modO (v.resPrime.val ^ b.n) (P : 𝓞 K) * reduce hd (x a)
      rw [map_mul, reduce_modO]
    have hA0_inv : A_0_small.pull (fun _ => portalCoordInv L_row F_inv m') = B_small := by
      dsimp only [A_0_small, B_small]; rw [pull_pull]
      exact (pull_congr _ (Eventually.of_forall fun _ x =>
        portalCoord_portalCoordInv L_row F_v F_inv hFF_inv m' x)).trans (pull_id _)
    have hA0p_inv : A_0_p.pull (fun _ => portalCoordInv L_row F_inv (v.resPrime.val ^ b.n)) = B_p := by
      dsimp only [A_0_p, B_p]; rw [pull_pull]
      exact (pull_congr _ (Eventually.of_forall fun _ x =>
        portalCoord_portalCoordInv L_row F_v F_inv hFF_inv (v.resPrime.val ^ b.n) x)).trans (pull_id _)
    have hcomm : ((M_small.pull (mulTuple Z P)).pull (fun _ => portalCoordInv L_row F_inv m')) =
        ((M_p.pull (mulTuple Z P)).pull (fun _ => portalCoordInv L_row F_inv (v.resPrime.val ^ b.n))).pull
          (downTuple hd) := by
      rw [hMP_small_eq, pull_pull (M_p.pull (mulTuple Z P)), pull_pull (M_p.pull (mulTuple Z P))]
      refine pull_congr (M_p.pull (mulTuple Z P)) (Eventually.of_forall fun _ x => ?_)
      ext a
      refine Fin.addCases (fun i => ?_) (fun l => ?_) a
      · change reduce hd (portalCoordInv L_row F_inv m' x (Fin.castAdd r i)) =
          portalCoordInv L_row F_inv (v.resPrime.val ^ b.n) (downTupleHom hd x) (Fin.castAdd r i)
        rw [portalCoordInv_castAdd, portalCoordInv_castAdd, map_add, map_sum]
        congr 1; refine Finset.sum_congr rfl fun t _ => ?_; rw [map_mul, reduce_modO]; rfl
      · change reduce hd (portalCoordInv L_row F_inv m' x (Fin.natAdd k l)) =
          portalCoordInv L_row F_inv (v.resPrime.val ^ b.n) (downTupleHom hd x) (Fin.natAdd k l)
        rw [portalCoordInv_natAdd, portalCoordInv_natAdd, map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_; rw [map_mul, reduce_modO]; rfl
    have hM_inv_le : ((M_small.pull (mulTuple Z P)).pull (fun _ => portalCoordInv L_row F_inv m')) ≤
        (BProbe.tap H).pull (downTuple hd) := by
      rw [hcomm]
      exact pull_mono _ ((pull_mono _ (hMp_stab.trans hMp_le)).trans ((le_tap hH.le).mpr ((ceil_tap hH.le).pull hH.le _)))
    have hme_inc := (modulus_extension_coord (L := Z.series) (I := I) (K := K) (α := Fin (k + r))
      (q := v.resPrime.val ^ b.n) (m' := m') hd hH.le w_all hw_all0 hw_allH hM_inv_le).1
    have hsurj_inv : ∀ m₀ : ℕ, ∀ᶠ _ : Z.ι in Z.U, Function.Surjective (portalCoordInv L_row F_inv m₀) := fun m₀ =>
      Eventually.of_forall fun _ => portalCoordInv_surjective L_row F_v F_inv hF_invF m₀
    have hinc_eq : (A_0_small ⊔ M_small.pull (mulTuple Z P)).cap - A_0_small.cap =
        (A_0_p ⊔ M_p.pull (mulTuple Z P)).cap - A_0_p.cap := by
      have h1 : (A_0_small ⊔ M_small.pull (mulTuple Z P)).cap - A_0_small.cap =
          (B_small ⊔ (M_small.pull (mulTuple Z P)).pull (fun _ => portalCoordInv L_row F_inv m')).cap - B_small.cap := by
        rw [← cap_pull (fun _ => portalCoordInv L_row F_inv m') (A_0_small ⊔ _) (hsurj_inv m'),
          ← cap_pull (fun _ => portalCoordInv L_row F_inv m') A_0_small (hsurj_inv m'), pull_sup, hA0_inv]
      rw [h1, hme_inc, hcomm]
      change (B_p.pull (downTuple hd) ⊔
          ((M_p.pull (mulTuple Z P)).pull (fun _ => portalCoordInv L_row F_inv (v.resPrime.val ^ b.n))).pull
            (downTuple hd)).cap - (B_p.pull (downTuple hd)).cap = _
      rw [← pull_sup, cap_pull _ _ (surj_downTuple hd), cap_pull _ _ (surj_downTuple hd)]
      rw [← hA0p_inv, ← pull_sup,
        cap_pull (fun _ => portalCoordInv L_row F_inv (v.resPrime.val ^ b.n)) (A_0_p ⊔ _) (hsurj_inv _),
        cap_pull (fun _ => portalCoordInv L_row F_inv (v.resPrime.val ^ b.n)) A_0_p (hsurj_inv _)]
    have hmod := cap_modular (M_small.pull (mulTuple Z P)) A_0_small
    rw [sup_comm] at hmod
    have hMcap : (M_small.pull (mulTuple Z P)).cap = (M_p.pull (mulTuple Z P)).cap := by
      rw [hMP_small_eq, cap_pull _ _ (surj_downTuple hd)]
    linarith
  -- Evaluate `(M_p.pull (mulTuple Z P)).cap` via `cap_pi_sup` + `rem_B6truncated_self`!
  have hMp_cap : (M_p.pull (mulTuple Z P)).cap =
      ∑ i : Fin k, ∑ m : ι_p,
        (H * (totalOrder (req_i m i) : ℝ) * (D_k m).len -
          ∫ u in (D_k m : Set ℝ), truncColength (req_i m i) P (u * H) (fun _ => 0) * u⁻¹ ∂logHaar) := by
    let coordP (a : Fin (k + r)) : BProbe Z.series I (fun _ => ModO K (v.resPrime.val ^ b.n)) :=
      Fin.addCases (fun i => (J_p i).pull (mulBy (P : 𝓞 K))) (fun _ => ⊥) a
    have hMp_eq : M_p.pull (mulTuple Z P) =
        Finset.univ.sup fun a : Fin (k + r) => (coordP a).pull (fun _ => Pi.evalAddMonoidHom _ a) := by
      let input (i : Fin k) : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (v.resPrime.val ^ b.n)) :=
        ((J_p i).pull (fun _ => Pi.evalAddMonoidHom _ (Fin.castAdd r i))).pull (mulTuple Z P)
      let whole (a : Fin (k + r)) : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (v.resPrime.val ^ b.n)) :=
        (coordP a).pull (fun _ => Pi.evalAddMonoidHom _ a)
      have hleft (i : Fin k) : whole (Fin.castAdd r i) = input i := by
        dsimp only [input, whole, coordP]
        rw [Fin.addCases_left, pull_pull, pull_pull]
        exact pull_congr (J_p i) (Eventually.of_forall fun _ _ => rfl)
      have hright (j : Fin r) : whole (Fin.natAdd k j) = ⊥ := by
        dsimp only [whole, coordP]
        rw [Fin.addCases_right, pull_bot]
      dsimp only [M_p]
      rw [pull_finset_sup]
      change Finset.univ.sup input = Finset.univ.sup whole
      apply le_antisymm
      · refine Finset.sup_le fun i _ => ?_
        rw [← hleft i]
        exact Finset.le_sup (f := whole) (Finset.mem_univ _)
      · refine Finset.sup_le fun a _ => Fin.addCases (fun i => ?_) (fun j => ?_) a
        · rw [hleft i]
          exact Finset.le_sup (f := input) (Finset.mem_univ i)
        · rw [hright j]
          exact bot_le
    rw [hMp_eq, cap_pi_sup, Fin.sum_univ_add]
    have hbot0 : ∑ j : Fin r, (coordP (Fin.natAdd k j)).cap = 0 :=
      Finset.sum_eq_zero fun j _ => by dsimp only [coordP]; rw [Fin.addCases_right, cap_bot]
    rw [hbot0, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [coordP]; rw [Fin.addCases_left]
    have hself := (rem_B6truncated_self Z hκ b I hD₀ D_k hD_disj hD_union (fun m => req_i m i)
      (fun m a => hrow_i m i a) P m' hd hH hle_H (fun m a ha => hprec m i a ha)).1
    have heq : (((J_p i).pull (down (hd.trans (dvd_mul_left m' P)))).pull (mulBy (P : 𝓞 K))).cap =
        ((J_p i).pull (mulBy (P : 𝓞 K))).cap := by
      rw [down_mulBy, cap_pull _ _ (surj_down _)]
    exact heq.symm.trans hself
  -- Evaluate `(A_0_p ⊔ M_p.pull (mulTuple Z P)).cap - A_0_p.cap` via `portalCoordInv` + `lem_B6cost_std`!
  have hinc_gr : (A_0_p ⊔ M_p.pull (mulTuple Z P)).cap - A_0_p.cap =
      ∑ m : ι_p,
        (H * (totalOrder (reqGr (req_i m) L_row F_inv) : ℝ) * (D_k m).len -
          ∫ u in (D_k m : Set ℝ),
            truncColength (reqGr (req_i m) L_row F_inv) P (u * H) (fun a => u * w_all a) * u⁻¹ ∂logHaar) := by
    have hsurj_inv : ∀ᶠ _ : Z.ι in Z.U, Function.Surjective (portalCoordInv L_row F_inv (v.resPrime.val ^ b.n)) :=
      Eventually.of_forall fun _ => portalCoordInv_surjective L_row F_v F_inv hF_invF (v.resPrime.val ^ b.n)
    rw [← cap_pull (fun _ => portalCoordInv L_row F_inv (v.resPrime.val ^ b.n)) (A_0_p ⊔ _) hsurj_inv,
      ← cap_pull (fun _ => portalCoordInv L_row F_inv (v.resPrime.val ^ b.n)) A_0_p hsurj_inv, pull_sup]
    have hA0p_inv : A_0_p.pull (fun _ => portalCoordInv L_row F_inv (v.resPrime.val ^ b.n)) =
        Finset.univ.sup fun a : Fin (k + r) => (BProbe.tap (w_all a)).pull (fun _ => Pi.evalAddMonoidHom _ a) := by
      dsimp only [A_0_p]; rw [pull_pull]
      exact (pull_congr _ (Eventually.of_forall fun _ x =>
        portalCoord_portalCoordInv L_row F_v F_inv hFF_inv _ x)).trans (pull_id _)
    let rowInt_k (m : ι_p) (x : (i : Fin k) × α_ki m i) : Fin (k + r) → 𝓞 K :=
      rowIntGr L_row F_inv x.1
    have hMp_inv : (M_p.pull (mulTuple Z P)).pull (fun _ => portalCoordInv L_row F_inv (v.resPrime.val ^ b.n)) =
        (Finset.univ.sup fun m : ι_p =>
          (Finset.univ.filter fun x : (i : Fin k) × α_ki m i => 0 < (reqGr (req_i m) L_row F_inv).order x).sup fun x =>
            (((buildFrame Z b hκ).jet I ((reqGr (req_i m) L_row F_inv).slot x)
              ((reqGr (req_i m) L_row F_inv).order x) (Strip.rect b (D_k m) H)).pull
              (fun j => (Build.lit Z b j).toAddMonoidHom)).pull (fun _ => rowModO (rowInt_k m x))).pull
          (mulTuple Z P) := by
      -- Commute `mulTuple Z P` and `portalCoordInv`, then flatten the sigma sup!
      have hcomm : (M_p.pull (mulTuple Z P)).pull (fun _ => portalCoordInv L_row F_inv (v.resPrime.val ^ b.n)) =
          (M_p.pull (fun _ => portalCoordInv L_row F_inv (v.resPrime.val ^ b.n))).pull (mulTuple Z P) := by
        rw [pull_pull, pull_pull]
        refine pull_congr M_p (Eventually.of_forall fun _ x => ?_)
        ext a
        refine Fin.addCases (fun i => ?_) (fun l => ?_) a
        · change modO _ (P : 𝓞 K) * portalCoordInv L_row F_inv _ x (Fin.castAdd r i) =
            portalCoordInv L_row F_inv _ (mulTuple Z P _ x) (Fin.castAdd r i)
          rw [portalCoordInv_castAdd, portalCoordInv_castAdd, mul_add, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun t _ => ?_
          exact mul_left_comm _ _ (x (Fin.natAdd k t))
        · change modO _ (P : 𝓞 K) * portalCoordInv L_row F_inv _ x (Fin.natAdd k l) =
            portalCoordInv L_row F_inv _ (mulTuple Z P _ x) (Fin.natAdd k l)
          rw [portalCoordInv_natAdd, portalCoordInv_natAdd, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          exact mul_left_comm _ _ (x (Fin.natAdd k t))
      rw [hcomm]; congr 1
      dsimp only [M_p, J_p]
      rw [pull_finset_sup]
      apply le_antisymm
      · refine Finset.sup_le fun i _ => ?_
        rw [pull_pull, pull_finset_sup]
        refine Finset.sup_le fun m _ => ?_
        rw [pull_finset_sup]
        refine Finset.sup_le fun a ha => ?_
        have hx_mem : (⟨i, a⟩ : (i : Fin k) × α_ki m i) ∈
            Finset.univ.filter (fun x : (i : Fin k) × α_ki m i => 0 < (reqGr (req_i m) L_row F_inv).order x) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
        have heq_a : (((buildFrame Z b hκ).jet I ((req_i m i).slot a) ((req_i m i).order a) (Strip.rect b (D_k m) H)).pull
            (fun j => (Build.lit Z b j).toAddMonoidHom)).pull
            (fun _ => (Pi.evalAddMonoidHom _ (Fin.castAdd r i)).comp (portalCoordInv L_row F_inv (v.resPrime.val ^ b.n))) =
            (((buildFrame Z b hκ).jet I ((reqGr (req_i m) L_row F_inv).slot ⟨i, a⟩)
              ((reqGr (req_i m) L_row F_inv).order ⟨i, a⟩) (Strip.rect b (D_k m) H)).pull
              (fun j => (Build.lit Z b j).toAddMonoidHom)).pull (fun _ => rowModO (rowInt_k m ⟨i, a⟩)) :=
          pull_congr _ (Eventually.of_forall fun _ x => (rowModO_rowIntGr L_row F_inv _ i x).symm)
        rw [heq_a]
        refine Finset.le_sup_of_le (Finset.mem_univ m) ?_
        exact Finset.le_sup_of_le hx_mem le_rfl
      · refine Finset.sup_le fun m _ => Finset.sup_le fun ⟨i, a⟩ hx => ?_
        have ha : a ∈ Finset.univ.filter (fun a : α_ki m i => 0 < (req_i m i).order a) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
        have heq_a : (((buildFrame Z b hκ).jet I ((reqGr (req_i m) L_row F_inv).slot ⟨i, a⟩)
              ((reqGr (req_i m) L_row F_inv).order ⟨i, a⟩) (Strip.rect b (D_k m) H)).pull
              (fun j => (Build.lit Z b j).toAddMonoidHom)).pull (fun _ => rowModO (rowInt_k m ⟨i, a⟩)) =
            (((buildFrame Z b hκ).jet I ((req_i m i).slot a) ((req_i m i).order a) (Strip.rect b (D_k m) H)).pull
              (fun j => (Build.lit Z b j).toAddMonoidHom)).pull
              (fun _ => (Pi.evalAddMonoidHom _ (Fin.castAdd r i)).comp (portalCoordInv L_row F_inv (v.resPrime.val ^ b.n))) :=
          pull_congr _ (Eventually.of_forall fun _ x => rowModO_rowIntGr L_row F_inv _ i x)
        rw [heq_a]
        refine Finset.le_sup_of_le (Finset.mem_univ i) ?_
        conv_rhs => rw [pull_pull, pull_finset_sup]
        refine Finset.le_sup_of_le (Finset.mem_univ m) ?_
        conv_rhs => rw [pull_finset_sup]
        exact Finset.le_sup_of_le ha le_rfl
    rw [hA0p_inv, hMp_inv]
    exact lem_B6cost_std Z hκ b I hD₀ D_k hD_disj hD_union rowInt_k
      (fun m => reqGr (req_i m) L_row F_inv) (fun _ _ _ => rfl) P hH w_all hw_all0 hw_allH hle_H
      (fun m ⟨i, a⟩ ha => hprec m i a ha)
  refine ⟨hQ_eq_Q2, ?_⟩
  rw [hQ_cap, hMp_cap, hinc_gr]
  have hB_cancel : ∑ i : Fin k, ∑ m : ι_p, H * (totalOrder (req_i m i) : ℝ) * (D_k m).len =
      ∑ m : ι_p, H * (totalOrder (reqGr (req_i m) L_row F_inv) : ℝ) * (D_k m).len := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [totalOrder_reqGr, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
  simp only [Finset.sum_sub_distrib]
  linarith

set_option maxHeartbeats 1200000 in
/-- **`thm:B4` (Part 2: Stabilized portal overlap `eq:B6portal`)**:
under distinct-slot independence `hInd_i`, whenever `H` exceeds the uniform linear threshold
depending ONLY on `(req_i, D_k, U, val_{OC}(P))` (independent of `L_row, F_v, Z, κ`),
`Q.cap - b_pre.cap = D_v^{gr} - ∑_i C_v(q_i)`! -/
theorem thm_B4_portal (I : Sector)
    {D₀ : Band} (hD₀ : Period v.resPrime D₀)
    {ι_p : Type*} [Fintype ι_p] (D_k : ι_p → Band)
    (hD_disj : Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ))
    (hD_union : (⋃ k ∈ (Finset.univ : Finset ι_p), (D_k k : Set ℝ)) = (D₀ : Set ℝ))
    {k r : ℕ}
    {α_ki : ι_p → Fin k → Type*} [∀ m i, Fintype (α_ki m i)] [∀ m i, LinearOrder (α_ki m i)]
    (req_i : ∀ (m : ι_p) (i : Fin k), LocalReq v.resPrime K (α_ki m i) 1)
    (hInd_i : ∀ m i, (req_i m i).Indep)
    (hrow_i : ∀ m i a, (req_i m i).row a 0 = 1)
    (L_row : Fin k → Fin r → 𝓞 K)
    (F_v F_inv : Matrix (Fin r) (Fin r) (𝓞 K))
    (hFF_inv : F_v * F_inv = 1) (hF_invF : F_inv * F_v = 1)
    {U H : ℝ} (hU : 0 < U) (hUH : U ≤ H) (w' : Fin r → ℝ)
    (hw'0 : ∀ j, 0 ≤ w' j) (hw'U : ∀ j, w' j ≤ U)
    (hle_H : D₀.hi * H ≤ b.energy)
    (hprec : ∀ m : ι_p, ∀ i : Fin k, ∀ a : α_ki m i, 0 < (req_i m i).order a →
      ((req_i m i).slot a).1 ≤ b.shifts ∧ 2 * (req_i m i).order a ≤ b.n ∧
      ∃ n : ℕ, (req_i m i).order a + n - 1 ≤ b.n ∧
        (v.resPrime.val : ℝ) ^ ((req_i m i).slot a).1 * ((D_k m).hi * H) ≤ (n : ℝ) * Real.log v.resPrime.val)
    (P m' l : ℕ) [NeZero P] [NeZero m'] (hd : v.resPrime.val ^ b.n ∣ m')
    (hl_div : v.resPrime.val ^ l ∣ m')
    (τSet : Finset (AlignedSlot v.resPrime K))
    (J_max n_U : AlignedSlot v.resPrime K → ℕ)
    (hJ_pos : ∀ τ ∈ τSet, 1 ≤ J_max τ)
    (hJ_cover : ∀ (m : ι_p) (i : Fin k) (a : α_ki m i), 0 < (req_i m i).order a →
      (req_i m i).slot a ∈ τSet ∧ (req_i m i).order a ≤ J_max ((req_i m i).slot a))
    (hn_U : ∀ τ ∈ τSet, (v.resPrime.val : ℝ) ^ τ.1 * (D₀.hi * U) < (n_U τ : ℝ) * Real.log v.resPrime.val)
    (hl_digits : ∑ τ ∈ τSet, (J_max τ + n_U τ - 1) ≤ l)
    -- Uniform stabilization threshold (independent of `L_row, F_v, w', Z, κ`!):
    (hstab : ∀ m : ι_p,
      (∑ i : Fin k, pairContactSum (p := v.resPrime) (K := K) (req_i m i).slot (fun a => ((req_i m i).order a : ℝ))) +
        (valDomainOC v.resPrime).val (P : OC v.resPrime) *
          (∑ i : Fin k, ∑ a : α_ki m i, ((req_i m i).order a : ℝ) * ((v.resPrime.val : ℝ) ^ ((req_i m i).slot a).1)⁻¹) <
        (D_k m).lo * (H - U)) :
    let J_p (i : Fin k) : BProbe Z.series I (fun _ => ModO K (v.resPrime.val ^ b.n)) :=
      Finset.univ.sup fun m : ι_p =>
        (Finset.univ.filter fun a : α_ki m i => 0 < (req_i m i).order a).sup fun a =>
          ((buildFrame Z b hκ).jet I ((req_i m i).slot a) ((req_i m i).order a) (Strip.rect b (D_k m) H)).pull
            (fun j => (Build.lit Z b j).toAddMonoidHom)
    let w_all : Fin (k + r) → ℝ := Fin.addCases (fun _ => U) w'
    let b_pre : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (P * m')) :=
      (BProbe.tap H).pull (downTuple (dvd_mul_right P m'))
    let M : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (P * m')) :=
      (Finset.univ.sup fun i : Fin k =>
        (J_p i).pull (fun _ => Pi.evalAddMonoidHom _ (Fin.castAdd r i))).pull
        (downTuple (hd.trans (dvd_mul_left m' P)))
    let A_0 : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (P * m')) :=
      (Finset.univ.sup fun a : Fin (k + r) =>
        (BProbe.tap (w_all a)).pull (fun _ => Pi.evalAddMonoidHom _ a)).pull
        (fun _ => portalCoord L_row F_v (P * m'))
    let T_ext : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (P * m')) :=
      (BProbe.tap U).pull (downTuple (mul_dvd_mul_left P hl_div))
    let Q : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (P * m')) :=
      ((b_pre ⊔ M) ⊓ (b_pre ⊔ A_0)) ⊓ (b_pre ⊔ T_ext)
    let D_v_gr : ℝ := ∑ m : ι_p, ∫ u in (D_k m : Set ℝ),
      localColength (reqGr (req_i m) L_row F_inv) (reqGr_indep (req_i m) (hInd_i m) L_row F_inv)
        (fun a => u * w_all a) * u⁻¹ ∂logHaar
    let C_v_sum : ℝ := ∑ i : Fin k, ∑ m : ι_p, (D_k m).width *
      pairContactSum (p := v.resPrime) (K := K) (req_i m i).slot (fun a => ((req_i m i).order a : ℝ))
    Q.cap - b_pre.cap = D_v_gr - C_v_sum := by
  intro J_p w_all b_pre M A_0 T_ext Q D_v_gr C_v_sum
  have hH : 0 < H := hU.trans_le hUH
  have hw_all0 : ∀ a : Fin (k + r), 0 ≤ w_all a := fun a =>
    Fin.addCases (motive := fun a => 0 ≤ w_all a) (fun _ => by simp [w_all, hU.le]) (fun j => by simp [w_all, hw'0 j]) a
  have hw_allU : ∀ a : Fin (k + r), w_all a ≤ U := fun a =>
    Fin.addCases (motive := fun a => w_all a ≤ U) (fun _ => by simp [w_all]) (fun j => by simp [w_all, hw'U j]) a
  have htrunc := (thm_B4_digits_and_truncated Z hκ b I hD₀ D_k hD_disj hD_union req_i hrow_i L_row
    F_v F_inv hFF_inv hF_invF hU hUH w' hw'0 hw'U hle_H hprec P m' l hd hl_div
    τSet J_max n_U hJ_pos hJ_cover hn_U hl_digits).2
  -- Helper: scaling by `P ≠ 0` preserves `Indep` for any `LocalReq`.
  have hInd_scale : ∀ {α : Type _} [Fintype α] {r₀ : ℕ} (req : LocalReq v.resPrime K α r₀),
      req.Indep → (req.scaleNat P).Indep := fun req hInd a ha => by
    obtain ⟨w, hw1, hw2⟩ := hInd a ha
    have hP_oc : (P : OC v.resPrime) ≠ 0 := fun h0 =>
      NeZero.ne P (Nat.cast_eq_zero (R := ℂ_[v.resPrime]).mp
        (by rw [← map_natCast (OC v.resPrime).subtype P]; exact congrArg Subtype.val h0))
    refine ⟨w, ?_, fun b hba hslot hb => ?_⟩
    · change evOC (p := v.resPrime) (K := K) (req.slot a).1 (req.slot a).2
        (∑ j, (P : SCoef v.resPrime K) * req.row a j * w j) ≠ 0
      simp only [mul_assoc, ← Finset.mul_sum, map_mul, map_natCast]
      exact mul_ne_zero hP_oc hw1
    · change ∑ j, (P : SCoef v.resPrime K) * req.row b j * w j = 0
      simp only [mul_assoc, ← Finset.mul_sum, hw2 b hba hslot hb, mul_zero]
  -- Evaluate `localColength (reqGr m) 0` uniformly via `localColengthVal_reqGr_zero`!
  have hloc_i0 : ∀ (m : ι_p) (i : Fin k),
      localColength (req_i m i) (hInd_i m i) (fun _ => 0) =
        pairContactSum (p := v.resPrime) (K := K) (req_i m i).slot (fun a => ((req_i m i).order a : ℝ)) := fun m i => by
    have hz : (fun _ : Fin 1 => (0 : ℝ)) = fun _ => (valDomainV0 v.resPrime).val (1 : V0 v.resPrime) := by
      ext _; exact (valDomainV0 v.resPrime).val_one.symm
    rw [hz, localColength_val (req_i m i) (hInd_i m i) (fun _ => 1) (fun _ => one_ne_zero),
      localColengthVal_scalar_eq_pairContactSum (req_i m i) (hInd_i m i) (hrow_i m i)]
  have hloc_gr0 : ∀ m : ι_p,
      localColength (reqGr (req_i m) L_row F_inv) (reqGr_indep (req_i m) (hInd_i m) L_row F_inv) (fun _ => 0) =
        ∑ i : Fin k, pairContactSum (p := v.resPrime) (K := K) (req_i m i).slot
          (fun a => ((req_i m i).order a : ℝ)) := fun m => by
    have hz : (fun _ : Fin (k + r) => (0 : ℝ)) = fun _ => (valDomainV0 v.resPrime).val (1 : V0 v.resPrime) := by
      ext _; exact (valDomainV0 v.resPrime).val_one.symm
    rw [hz, localColength_val _ _ (fun _ => 1) (fun _ => one_ne_zero),
      localColengthVal_reqGr_zero (req_i m) (hInd_i m) (hrow_i m) L_row F_inv]
    refine Finset.sum_congr rfl fun i _ =>
      localColengthVal_scalar_eq_pairContactSum (req_i m i) (hInd_i m i) (hrow_i m i)
  -- Stabilize `reqGr` via `lem_B6cost_stable`!
  have hst_gr := lem_B6cost_stable D_k (fun m => reqGr (req_i m) L_row F_inv)
    (fun m => reqGr_indep (req_i m) (hInd_i m) L_row F_inv) (NeZero.ne P)
    (fun m => hInd_scale _ (reqGr_indep (req_i m) (hInd_i m) L_row F_inv)) hH w_all hw_all0 fun m => by
      rw [hloc_gr0 m]
      have hsum_R : ∑ x : (i : Fin k) × α_ki m i,
            ((reqGr (req_i m) L_row F_inv).order x : ℝ) *
              ((v.resPrime.val : ℝ) ^ ((reqGr (req_i m) L_row F_inv).slot x).1)⁻¹ =
          ∑ i : Fin k, ∑ a : α_ki m i,
            ((req_i m i).order a : ℝ) * ((v.resPrime.val : ℝ) ^ ((req_i m i).slot a).1)⁻¹ :=
        Fintype.sum_sigma _
      rw [hsum_R]
      have h1 := hstab m
      have hU_nonneg : 0 ≤ (D_k m).lo * U := mul_nonneg (D_k m).pos.le hU.le
      constructor
      · nlinarith
      · intro a
        have hle_a : (D_k m).lo * (H - U) ≤ (D_k m).lo * (H - w_all a) :=
          mul_le_mul_of_nonneg_left (by linarith [hw_allU a]) (D_k m).pos.le
        linarith
  -- Stabilize each `req_i · i` via `lem_B6cost_stable`!
  have hst_i : ∀ i : Fin k,
      ∑ m : ι_p, ∫ u in (D_k m : Set ℝ), truncColength (req_i m i) P (u * H) (fun _ => 0) * u⁻¹ ∂logHaar =
        (∑ m : ι_p, (D_k m).width *
            pairContactSum (p := v.resPrime) (K := K) (req_i m i).slot (fun a => ((req_i m i).order a : ℝ))) +
        (valDomainOC v.resPrime).val (P : OC v.resPrime) *
          ∑ m : ι_p, (D_k m).width *
            ∑ a : α_ki m i, ((req_i m i).order a : ℝ) * ((v.resPrime.val : ℝ) ^ ((req_i m i).slot a).1)⁻¹ := fun i => by
    have hst := lem_B6cost_stable D_k (fun m => req_i m i) (fun m => hInd_i m i) (NeZero.ne P)
      (fun m => hInd_scale _ (hInd_i m i)) hH (fun _ => 0) (fun _ => le_rfl) fun m => by
        rw [hloc_i0 m i]
        have hpc_nn : ∀ i' : Fin k, 0 ≤ pairContactSum (p := v.resPrime) (K := K) (req_i m i').slot
            (fun a => ((req_i m i').order a : ℝ)) := fun i' => by
          rw [← hloc_i0 m i']
          have hz : (fun _ : Fin 1 => (0 : ℝ)) = fun _ => (valDomainV0 v.resPrime).val (1 : V0 v.resPrime) := by
            ext _; exact (valDomainV0 v.resPrime).val_one.symm
          rw [hz, localColength_val (req_i m i') (hInd_i m i') (fun _ => 1) (fun _ => one_ne_zero)]
          exact localColengthVal_nonneg _ _ _ _
        have hpc_le : pairContactSum (p := v.resPrime) (K := K) (req_i m i).slot
            (fun a => ((req_i m i).order a : ℝ)) ≤
            ∑ i' : Fin k, pairContactSum (p := v.resPrime) (K := K) (req_i m i').slot
              (fun a => ((req_i m i').order a : ℝ)) :=
          Finset.single_le_sum (fun i' _ => hpc_nn i') (Finset.mem_univ i)
        have hR_le : ∑ a : α_ki m i, ((req_i m i).order a : ℝ) * ((v.resPrime.val : ℝ) ^ ((req_i m i).slot a).1)⁻¹ ≤
            ∑ i' : Fin k, ∑ a : α_ki m i', ((req_i m i').order a : ℝ) * ((v.resPrime.val : ℝ) ^ ((req_i m i').slot a).1)⁻¹ :=
          Finset.single_le_sum
            (f := fun i' : Fin k => ∑ a : α_ki m i',
              ((req_i m i').order a : ℝ) * ((v.resPrime.val : ℝ) ^ ((req_i m i').slot a).1)⁻¹)
            (fun i' _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)
        have hP_nn : 0 ≤ (valDomainOC v.resPrime).val (P : OC v.resPrime) := (valDomainOC v.resPrime).val_nonneg _
        have hU_nn : 0 ≤ (D_k m).lo * U := mul_nonneg (D_k m).pos.le hU.le
        have h1 := hstab m
        constructor
        · nlinarith
        · intro _; simp only [sub_zero]; nlinarith
    simp only [mul_zero] at hst
    rw [hst]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hloc_i0 m i, integral_const_mul, (D_k m).integral_inv, mul_comm]
  -- Cancel the `val_{OC}(P) * ∑ R(q_i)` terms!
  rw [htrunc, hst_gr]
  simp_rw [hst_i, Finset.sum_add_distrib]
  have hR_cancel : ∑ m : ι_p, (D_k m).width *
        ∑ x : (i : Fin k) × α_ki m i, ((reqGr (req_i m) L_row F_inv).order x : ℝ) *
          ((v.resPrime.val : ℝ) ^ ((reqGr (req_i m) L_row F_inv).slot x).1)⁻¹ =
      ∑ i : Fin k, ∑ m : ι_p, (D_k m).width *
        ∑ a : α_ki m i, ((req_i m i).order a : ℝ) * ((v.resPrime.val : ℝ) ^ ((req_i m i).slot a).1)⁻¹ := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fintype.sum_sigma, Finset.mul_sum]
    rfl
  rw [← Finset.mul_sum, ← hR_cancel]
  dsimp only [D_v_gr, C_v_sum]
  ring

/-- Pure local-volume piece evaluation for `thm:B4` Part 3 (`eq:B6triportal`), factored out of `BProbe`
for fast kernel checking! -/
private lemma triportal_local_piece {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (D : Band) {k r B : ℕ}
    {α : Type*} [Fintype α]
    (reqGr_m reqNew_m : LocalReq p K α (k + r))
    (hIndGr : reqGr_m.Indep) (hIndNew : reqNew_m.Indep)
    (hslotNew : reqNew_m.slot = reqGr_m.slot) (hordNew : reqNew_m.order = reqGr_m.order)
    (S_chg : Finset (AlignedSlot p K))
    (hotherNew : ∀ x, reqGr_m.slot x ∉ S_chg → reqNew_m.row x = reqGr_m.row x)
    (M_chg : α → α → SCoef p K)
    (hM_filt : ∀ x y, reqGr_m.slot x ∈ S_chg → M_chg x y ≠ 0 →
      reqGr_m.slot y = reqGr_m.slot x ∧ reqGr_m.order x ≤ reqGr_m.order y)
    (hM_row : ∀ x, reqGr_m.slot x ∈ S_chg → ∀ a : Fin (k + r),
      reqNew_m.row x a = ∑ y, M_chg x y * reqGr_m.row y a)
    (D_chg : AlignedSlot p K → ℕ)
    (hD_chg : ∀ τ ∈ S_chg, ∀ x, reqGr_m.slot x = τ → reqGr_m.order x ≤ D_chg τ)
    (hdet_chg : ∀ τ ∈ S_chg, ∀ idx : Fin (D_chg τ),
      let S_idx := {x : α // reqGr_m.slot x = τ ∧ idx.1 + 1 ≤ reqGr_m.order x}
      let Mi : Matrix S_idx S_idx (OC p) := fun a b => evOC (p := p) (K := K) τ.1 τ.2 (M_chg a.1 b.1)
      Mi.det ≠ 0)
    (yBlock : Fin r → Fin B) (rB : Fin B → ℕ)
    (eB : ∀ h : Fin B, Fin (rB h) ≃ {j : Fin r // yBlock j = h})
    (t_h : Fin B → ℝ) (w_y : Fin r → ℝ) {U : ℝ} (hU : 0 < U)
    (hw'0 : ∀ j : Fin r, 0 ≤ t_h (yBlock j) + w_y j)
    (hw'U : ∀ j : Fin r, t_h (yBlock j) + w_y j ≤ U)
    (reqBlock : α → Fin B)
    (hupper : ∀ (x : α) (j : Fin r), reqBlock x < yBlock j → reqNew_m.row x (Fin.natAdd k j) = 0)
    (reqLead : ∀ h : Fin B, LocalReq p K {x : α // reqBlock x = h} (rB h))
    (hreqLead : ∀ (h : Fin B) (x : {x : α // reqBlock x = h}),
      (reqLead h).slot x = reqNew_m.slot x.1 ∧
      (reqLead h).order x = reqNew_m.order x.1 ∧
      ∀ j : Fin (rB h), (reqLead h).row x j = reqNew_m.row x.1 (Fin.natAdd k (eB h j).1))
    (hIndLead : ∀ h : Fin B, (reqLead h).Indep)
    (hgap_U : ∀ h : Fin B,
      localColengthVal (reqLead h) (hIndLead h) (fun _ => 1) (fun _ => one_ne_zero) ≤ D.lo * U ∧
      ∀ (jh : Fin (rB h)),
        localColengthVal (reqLead h) (hIndLead h) (fun _ => 1) (fun _ => one_ne_zero) +
          D.lo * (t_h h + w_y (eB h jh).1) ≤ D.lo * U)
    (hgap_blocks : ∀ (h₁ h₂ : Fin B), h₁ < h₂ →
      ∀ (j₁ : Fin (rB h₁)),
        localColengthVal (reqLead h₂) (hIndLead h₂) (fun _ => 1) (fun _ => one_ne_zero) ≤
          D.lo * (t_h h₁ + w_y (eB h₁ j₁).1) ∧
        ∀ (j₂ : Fin (rB h₂)),
          localColengthVal (reqLead h₂) (hIndLead h₂) (fun _ => 1) (fun _ => one_ne_zero) +
            D.lo * (t_h h₂ + w_y (eB h₂ j₂).1) ≤ D.lo * (t_h h₁ + w_y (eB h₁ j₁).1)) :
    let w_all : Fin (k + r) → ℝ := Fin.addCases (fun _ => U) (fun j => t_h (yBlock j) + w_y j)
    ∫ u in (D : Set ℝ), localColength reqGr_m hIndGr (fun a => u * w_all a) * u⁻¹ ∂logHaar =
      (∑ h : Fin B, (t_h h * ((totalOrder (reqLead h) : ℝ) * D.len) +
        ∫ u in (D : Set ℝ),
          localColength (reqLead h) (hIndLead h) (fun j => u * w_y (eB h j).1) * u⁻¹ ∂logHaar)) -
      D.width *
        ∑ τ ∈ S_chg, ((p.val : ℝ) ^ τ.1)⁻¹ *
          ∑ idx : Fin (D_chg τ),
            (valDomainOC p).val
              (Matrix.det (fun a b : {x : α // reqGr_m.slot x = τ ∧ idx.1 + 1 ≤ reqGr_m.order x} =>
                evOC (p := p) (K := K) τ.1 τ.2 (M_chg a.1 b.1))) := by
  intro w_all
  let Δm : ℝ := ∑ τ ∈ S_chg, ((p.val : ℝ) ^ τ.1)⁻¹ *
    ∑ idx : Fin (D_chg τ),
      (valDomainOC p).val
        (Matrix.det (fun a b : {x : α // reqGr_m.slot x = τ ∧ idx.1 + 1 ≤ reqGr_m.order x} =>
          evOC (p := p) (K := K) τ.1 τ.2 (M_chg a.1 b.1)))
  let blockOf : Fin (k + r) → Fin (B + 1) := Fin.addCases (fun _ => 0) (fun j => (yBlock j).succ)
  let rB' : Fin (B + 1) → ℕ := Fin.cases k rB
  let eB_zero : Fin k ≃ {a : Fin (k + r) // blockOf a = 0} :=
    { toFun := fun i => ⟨Fin.castAdd r i, Fin.addCases_left ..⟩
      invFun := fun a =>
        Fin.addCases (motive := fun x => blockOf x = 0 → Fin k)
          (fun i _ => i)
          (fun j hj => by simp [blockOf] at hj)
          a.1 a.2
      left_inv := fun i => by simp
      right_inv := fun ⟨a, ha⟩ => by
        refine Subtype.ext ?_
        exact Fin.addCases (motive := fun x => ∀ hx : blockOf x = 0,
            Fin.castAdd r (Fin.addCases (motive := fun x => blockOf x = 0 → Fin k)
              (fun i _ => i)
              (fun j hj => by simp [blockOf] at hj)
              x hx) = x)
          (fun i _ => by simp)
          (fun j hj => by simp [blockOf] at hj)
          a ha }
  let eB_succ (h : Fin B) : Fin (rB h) ≃ {a : Fin (k + r) // blockOf a = h.succ} :=
    { toFun := fun j => ⟨Fin.natAdd k (eB h j).1, by simp [blockOf, (eB h j).2]⟩
      invFun := fun a =>
        Fin.addCases (motive := fun x => blockOf x = h.succ → Fin (rB h))
          (fun i hi => absurd (by simpa [blockOf] using hi : (0 : Fin (B + 1)) = h.succ) (Fin.succ_ne_zero _).symm)
          (fun j hj => (eB h).symm ⟨j, Fin.succ_injective _ (by simpa [blockOf] using hj)⟩)
          a.1 a.2
      left_inv := fun j => by simp
      right_inv := fun ⟨a, ha⟩ => by
        refine Subtype.ext ?_
        exact Fin.addCases (motive := fun x => ∀ hx : blockOf x = h.succ,
            Fin.natAdd k (eB h (Fin.addCases (motive := fun x => blockOf x = h.succ → Fin (rB h))
              (fun i hi => absurd (by simpa [blockOf] using hi : (0 : Fin (B + 1)) = h.succ) (Fin.succ_ne_zero _).symm)
              (fun j hj => (eB h).symm ⟨j, Fin.succ_injective _ (by simpa [blockOf] using hj)⟩)
              x hx)).1 = x)
          (fun i hi => absurd (by simpa [blockOf] using hi : (0 : Fin (B + 1)) = h.succ) (Fin.succ_ne_zero _).symm)
          (fun j hj => by simp)
          a ha }
  let eB' : ∀ h : Fin (B + 1), Fin (rB' h) ≃ {a : Fin (k + r) // blockOf a = h} :=
    Fin.cases (motive := fun h => Fin (rB' h) ≃ {a : Fin (k + r) // blockOf a = h}) eB_zero eB_succ
  let reqBlock' (x : α) : Fin (B + 1) := (reqBlock x).succ
  let reqB' : ∀ h : Fin (B + 1), LocalReq p K {x : α // reqBlock' x = h} (rB' h) :=
    Fin.cases (motive := fun h => LocalReq p K {x : α // reqBlock' x = h} (rB' h))
      { slot := fun x => absurd x.2 (Fin.succ_ne_zero _)
        row := fun x => absurd x.2 (Fin.succ_ne_zero _)
        order := fun x => absurd x.2 (Fin.succ_ne_zero _) }
      (fun h =>
        { slot := fun x => (reqLead h).slot ⟨x.1, Fin.succ_injective _ x.2⟩
          row := fun x => (reqLead h).row ⟨x.1, Fin.succ_injective _ x.2⟩
          order := fun x => (reqLead h).order ⟨x.1, Fin.succ_injective _ x.2⟩ })
  have hIndB' : ∀ h : Fin (B + 1), (reqB' h).Indep :=
    Fin.cases (motive := fun h => (reqB' h).Indep)
      (fun x _ => absurd x.2 (Fin.succ_ne_zero _))
      (fun h x hx => by
        obtain ⟨w, hw1, hw2⟩ := hIndLead h ⟨x.1, Fin.succ_injective _ x.2⟩ hx
        exact ⟨w, hw1, fun b hba hsb hb =>
          hw2 ⟨b.1, Fin.succ_injective _ b.2⟩
            (fun heq => hba (Subtype.ext (congrArg (fun t : {y : α // reqBlock y = h} => t.1) heq))) hsb hb⟩)
  have hreqB'_eq_lead : ∀ (h : Fin B) (d : Fin (rB h) → ℝ),
      localColength (reqB' h.succ) (hIndB' h.succ) d = localColength (reqLead h) (hIndLead h) d := fun h d => by
    let eIdx : {x : α // reqBlock' x = h.succ} ≃ {x : α // reqBlock x = h} :=
      { toFun := fun x => ⟨x.1, Fin.succ_injective _ x.2⟩
        invFun := fun x => ⟨x.1, congrArg Fin.succ x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hval : ∀ (z : Fin (rB h) → V0 p) (hz : ∀ j, z j ≠ 0),
        localColengthVal (reqB' h.succ) (hIndB' h.succ) z hz =
          localColengthVal (reqLead h) (hIndLead h) z hz := fun z hz => by
      let eT : LocalTarget (reqB' h.succ) ≃ₗ[SCoef p K] LocalTarget (reqLead h) :=
        { toFun := fun y x => y (eIdx.symm x)
          invFun := fun y x => y (eIdx x)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hmap : (LinearMap.range (localVolMap (reqB' h.succ) z)).map eT.toLinearMap =
          LinearMap.range (localVolMap (reqLead h) z) := by
        ext y; simp only [Submodule.mem_map, LinearMap.mem_range]
        constructor
        · rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨c, rfl⟩
        · rintro ⟨c, rfl⟩; exact ⟨_, ⟨c, rfl⟩, rfl⟩
      let eQ : (LocalTarget (reqB' h.succ) ⧸ LinearMap.range (localVolMap (reqB' h.succ) z)) ≃ₗ[SCoef p K]
          (LocalTarget (reqLead h) ⧸ LinearMap.range (localVolMap (reqLead h) z)) :=
        Submodule.Quotient.equiv _ _ eT hmap
      exact localColengthVal_eq_of_hasWittLen (reqB' h.succ) (hIndB' h.succ) z hz
        ((localColengthVal_hasWittLen (reqLead h) (hIndLead h) z hz).congr eQ.symm)
    have hnonneg : ∀ d₀ : Fin (rB h) → ℝ, (∀ j, 0 ≤ d₀ j) →
        localColength (reqB' h.succ) (hIndB' h.succ) d₀ = localColength (reqLead h) (hIndLead h) d₀ := fun d₀ hd₀ => by
      have hclose : ∀ ε : ℝ, 0 < ε →
          |localColength (reqB' h.succ) (hIndB' h.succ) d₀ - localColength (reqLead h) (hIndLead h) d₀| ≤
            ((totalOrder (reqB' h.succ) : ℝ) + (totalOrder (reqLead h) : ℝ)) * ε := fun ε hε => by
        choose z hz hlb hub using fun j : Fin (rB h) =>
          exists_valGroupV0_between (p := p) (hd₀ j) (lt_add_of_pos_right (d₀ j) hε)
        have hdiff : ∀ j, |(valDomainV0 p).val (z j) - d₀ j| ≤ ε := fun j => by
          rw [abs_le]; constructor <;> linarith [hlb j, hub j]
        have hl1 := localColength_lipschitz (reqB' h.succ) (hIndB' h.succ) _ d₀ hdiff
        have hl2 := localColength_lipschitz (reqLead h) (hIndLead h) _ d₀ hdiff
        rw [localColength_val (reqB' h.succ) (hIndB' h.succ) z hz] at hl1
        rw [localColength_val (reqLead h) (hIndLead h) z hz] at hl2
        rw [hval z hz] at hl1
        have hrw : localColength (reqB' h.succ) (hIndB' h.succ) d₀ - localColength (reqLead h) (hIndLead h) d₀ =
            (localColength (reqB' h.succ) (hIndB' h.succ) d₀ - localColengthVal (reqLead h) (hIndLead h) z hz) +
            (localColengthVal (reqLead h) (hIndLead h) z hz - localColength (reqLead h) (hIndLead h) d₀) := by ring
        rw [hrw]
        calc |(_ - _) + (_ - _)| ≤ |_| + |_| := abs_add_le _ _
          _ = |localColengthVal (reqLead h) (hIndLead h) z hz - localColength (reqB' h.succ) (hIndB' h.succ) d₀| +
              |localColengthVal (reqLead h) (hIndLead h) z hz - localColength (reqLead h) (hIndLead h) d₀| := by
              rw [abs_sub_comm]
          _ ≤ (totalOrder (reqB' h.succ) : ℝ) * ε + (totalOrder (reqLead h) : ℝ) * ε := add_le_add hl1 hl2
          _ = _ := by ring
      have h0 : |localColength (reqB' h.succ) (hIndB' h.succ) d₀ - localColength (reqLead h) (hIndLead h) d₀| ≤ 0 := by
        by_contra hpos; push Not at hpos
        let C : ℝ := (totalOrder (reqB' h.succ) : ℝ) + (totalOrder (reqLead h) : ℝ) + 1
        have hC : 0 < C := by positivity
        let ε := |localColength (reqB' h.succ) (hIndB' h.succ) d₀ - localColength (reqLead h) (hIndLead h) d₀| / (2 * C)
        have hε : 0 < ε := div_pos hpos (by positivity)
        have h1 := hclose ε hε
        have h2 : ((totalOrder (reqB' h.succ) : ℝ) + (totalOrder (reqLead h) : ℝ)) * ε < C * ε :=
          mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) hε
        have h3 : C * ε = |localColength (reqB' h.succ) (hIndB' h.succ) d₀ - localColength (reqLead h) (hIndLead h) d₀| / 2 := by
          dsimp only [ε]; field_simp [hC.ne']
        linarith
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
    let c : ℝ := ∑ j : Fin (rB h), |d j|
    have hc : ∀ j, 0 ≤ d j + c := fun j => by
      have h1 : -d j ≤ |d j| := neg_le_abs (d j)
      have h2 : |d j| ≤ c := Finset.single_le_sum (fun i _ => abs_nonneg (d i)) (Finset.mem_univ j)
      linarith
    have htot : totalOrder (reqB' h.succ) = totalOrder (reqLead h) := by
      unfold totalOrder
      exact Equiv.sum_comp eIdx (fun x => (reqLead h).order x)
    have h1 : localColength (reqB' h.succ) (hIndB' h.succ) (fun j : Fin (rB h) => d j + c) =
        localColength (reqB' h.succ) (hIndB' h.succ) d + (totalOrder (reqB' h.succ) : ℝ) * c :=
      localColength_add_common (reqB' h.succ) (hIndB' h.succ) d c
    have h2 := localColength_add_common (reqLead h) (hIndLead h) d c
    have h3 := hnonneg (fun j => d j + c) hc
    rw [htot, h3] at h1; linarith
  have hreqB'0 : ∀ d : Fin (rB' 0) → ℝ, localColength (reqB' 0) (hIndB' 0) d = 0 := fun d => by
    have hval0 : ∀ (z : Fin (rB' 0) → V0 p) (hz : ∀ j, z j ≠ 0),
        localColengthVal (reqB' 0) (hIndB' 0) z hz = 0 := fun z hz => by
      have : Subsingleton (LocalTarget (reqB' 0) ⧸ LinearMap.range (localVolMap (reqB' 0) z)) :=
        ⟨fun a b => by
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
          obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ b
          congr 1; funext t; exact absurd t.2 (Fin.succ_ne_zero _)⟩
      exact localColengthVal_eq_of_hasWittLen (reqB' 0) (hIndB' 0) z hz
        (HasWittLen.subsingleton (p := p) (K := K))
    have htot0 : totalOrder (reqB' 0) = 0 := by
      unfold totalOrder; exact Finset.sum_eq_zero fun x _ => absurd x.2 (Fin.succ_ne_zero _)
    have hlip := localColength_lipschitz (reqB' 0) (hIndB' 0) d (fun _ => 0)
      (δ := ∑ j : Fin (rB' 0), |d j|) fun j => by
        rw [sub_zero]; exact Finset.single_le_sum (fun i _ => abs_nonneg (d i)) (Finset.mem_univ j)
    rw [htot0, Nat.cast_zero, zero_mul] at hlip
    have hzero : localColength (reqB' 0) (hIndB' 0) (fun _ => 0) = 0 := by
      have hz : (fun _ : Fin (rB' 0) => (0 : ℝ)) = fun _ => (valDomainV0 p).val (1 : V0 p) := by
        ext _; exact (valDomainV0 p).val_one.symm
      rw [hz, localColength_val (reqB' 0) (hIndB' 0) (fun _ => 1) (fun _ => one_ne_zero), hval0]
    rw [hzero, sub_zero] at hlip
    exact abs_nonpos_iff.mp hlip
  have hpt : ∀ u ∈ (D : Set ℝ),
      localColength reqGr_m hIndGr (fun a => u * w_all a) * u⁻¹ =
        (∑ h : Fin B, (t_h h * (totalOrder (reqLead h) : ℝ) +
          localColength (reqLead h) (hIndLead h) (fun j => u * w_y (eB h j).1) * u⁻¹)) -
        Δm * u⁻¹ := fun u hu => by
    have hu_pos : 0 < u := D.mem_pos hu
    have hrc := localColength_rowChange_multi reqGr_m reqNew_m hIndGr hIndNew hslotNew hordNew
      S_chg hotherNew M_chg hM_filt hM_row D_chg hD_chg hdet_chg (fun a => u * w_all a)
    have hval_B' : ∀ h : Fin B,
        localColengthVal (reqB' h.succ) (hIndB' h.succ) (fun _ => 1) (fun _ => one_ne_zero) =
          localColengthVal (reqLead h) (hIndLead h) (fun _ => 1) (fun _ => one_ne_zero) := fun h => by
      rw [← localColength_val (reqB' h.succ) (hIndB' h.succ) (fun _ => 1) (fun _ => one_ne_zero),
        ← localColength_val (reqLead h) (hIndLead h) (fun _ => 1) (fun _ => one_ne_zero)]
      exact hreqB'_eq_lead h _
    have heB0 : ∀ jk : Fin (rB' 0), (eB' 0 jk).1 = Fin.castAdd r jk := fun _ => rfl
    have heBs : ∀ (h : Fin B) (j : Fin (rB' h.succ)), (eB' h.succ j).1 = Fin.natAdd k (eB h j).1 := fun _ _ => rfl
    have hw_all_left : ∀ jk : Fin (rB' 0), w_all (eB' 0 jk).1 = U := fun jk => by
      rw [heB0 jk]
      exact Fin.addCases_left (m := k) (n := r) (motive := fun _ => ℝ)
        (left := fun _ => U) (right := fun j => t_h (yBlock j) + w_y j) jk
    have hw_all_right : ∀ (h : Fin B) (j : Fin (rB' h.succ)),
        w_all (eB' h.succ j).1 = t_h h + w_y (eB h j).1 := fun h j => by
      rw [heBs h j]; dsimp only [w_all]; rw [Fin.addCases_right, (eB h j).2]
    have hsplit := localColength_blockSplit reqNew_m hIndNew blockOf reqBlock'
      (fun x a hlt => by
        refine Fin.addCases (motive := fun a => reqBlock' x < blockOf a → reqNew_m.row x a = 0)
          (fun i hi => by
            exfalso; dsimp only [blockOf, reqBlock'] at hi
            rw [Fin.addCases_left] at hi; exact Fin.not_lt_zero _ hi)
          (fun j hj => by
            dsimp only [blockOf, reqBlock'] at hj
            rw [Fin.addCases_right] at hj
            exact hupper x j (Fin.succ_lt_succ_iff.mp hj)) a hlt)
      rB' eB' reqB'
      (fun h x => by
        refine Fin.cases (motive := fun h => ∀ x : {x : α // reqBlock' x = h},
            (reqB' h).slot x = reqNew_m.slot x.1 ∧ (reqB' h).order x = reqNew_m.order x.1 ∧
            ∀ j : Fin (rB' h), (reqB' h).row x j = reqNew_m.row x.1 (eB' h j).1)
          (fun x => absurd x.2 (Fin.succ_ne_zero _))
          (fun h x => hreqLead h ⟨x.1, Fin.succ_injective _ x.2⟩) h x)
      hIndB' (fun a => u * w_all a)
      (fun h₁ h₂ hlt => by
        refine Fin.cases (motive := fun h₂ => h₁ < h₂ → ∀ (jk : Fin (rB' h₁)),
            localColengthVal (reqB' h₂) (hIndB' h₂) (fun _ => 1) (fun _ => one_ne_zero) ≤
              u * w_all (eB' h₁ jk).1 - 0 ∧
            ∀ (jh : Fin (rB' h₂)),
              localColengthVal (reqB' h₂) (hIndB' h₂) (fun _ => 1) (fun _ => one_ne_zero) +
                u * w_all (eB' h₂ jh).1 ≤ u * w_all (eB' h₁ jk).1)
          (fun hlt => absurd hlt (Fin.not_lt_zero _))
          (fun h₂' hlt => by
            refine Fin.cases (motive := fun h₁ => h₁ < h₂'.succ → ∀ (jk : Fin (rB' h₁)),
                localColengthVal (reqB' h₂'.succ) (hIndB' h₂'.succ) (fun _ => 1) (fun _ => one_ne_zero) ≤
                  u * w_all (eB' h₁ jk).1 - 0 ∧
                ∀ (jh : Fin (rB' h₂'.succ)),
                  localColengthVal (reqB' h₂'.succ) (hIndB' h₂'.succ) (fun _ => 1) (fun _ => one_ne_zero) +
                    u * w_all (eB' h₂'.succ jh).1 ≤ u * w_all (eB' h₁ jk).1)
              (fun _ jk => by
                rw [hval_B' h₂']
                have h1 := (hgap_U h₂').1
                have h2 := (hgap_U h₂').2
                constructor
                · rw [hw_all_left jk, sub_zero]
                  exact h1.trans (mul_le_mul_of_nonneg_right hu.1 hU.le)
                · intro jh
                  rw [hw_all_left jk, hw_all_right h₂' jh]
                  have hU_jh : t_h h₂' + w_y (eB h₂' jh).1 ≤ U := by
                    simpa only [(eB h₂' jh).2] using hw'U (eB h₂' jh).1
                  have hdiff_le : D.lo * (U - (t_h h₂' + w_y (eB h₂' jh).1)) ≤
                      u * (U - (t_h h₂' + w_y (eB h₂' jh).1)) :=
                    mul_le_mul_of_nonneg_right hu.1 (sub_nonneg.mpr hU_jh)
                  linarith [h2 jh])
              (fun h₁' hlt j₁ => by
                rw [hval_B' h₂']
                have hlt' : h₁' < h₂' := Fin.succ_lt_succ_iff.mp hlt
                have h1 := (hgap_blocks h₁' h₂' hlt' j₁).1
                have h2 := (hgap_blocks h₁' h₂' hlt' j₁).2
                constructor
                · rw [hw_all_right h₁' j₁, sub_zero]
                  have h0_j1 : 0 ≤ t_h h₁' + w_y (eB h₁' j₁).1 := by
                    simpa only [(eB h₁' j₁).2] using hw'0 (eB h₁' j₁).1
                  exact h1.trans (mul_le_mul_of_nonneg_right hu.1 h0_j1)
                · intro j₂
                  rw [hw_all_right h₁' j₁, hw_all_right h₂' j₂]
                  have hnn : 0 ≤ (t_h h₁' + w_y (eB h₁' j₁).1) - (t_h h₂' + w_y (eB h₂' j₂).1) := by
                    have hv_nn : 0 ≤ localColengthVal (reqLead h₂') (hIndLead h₂') (fun _ => 1) (fun _ => one_ne_zero) :=
                      localColengthVal_nonneg _ _ _ _
                    have h3 := h2 j₂
                    have hlo_pos : 0 < D.lo := D.pos
                    nlinarith
                  have hdiff_le : D.lo * ((t_h h₁' + w_y (eB h₁' j₁).1) - (t_h h₂' + w_y (eB h₂' j₂).1)) ≤
                      u * ((t_h h₁' + w_y (eB h₁' j₁).1) - (t_h h₂' + w_y (eB h₂' j₂).1)) :=
                    mul_le_mul_of_nonneg_right hu.1 hnn
                  linarith [h2 j₂]) h₁ hlt) h₂ hlt)
      (fun a => mul_nonneg hu_pos.le
        (Fin.addCases (motive := fun a => 0 ≤ w_all a) (fun _ => by simp [w_all, hU.le])
          (fun j => by simp [w_all, hw'0 j]) a))
    rw [Fin.sum_univ_succ, hreqB'0, zero_add] at hsplit
    have hterm : ∀ h : Fin B,
        localColength (reqB' h.succ) (hIndB' h.succ) (fun j => u * w_all (eB' h.succ j).1) =
          localColength (reqLead h) (hIndLead h) (fun j => u * w_y (eB h j).1) +
          (totalOrder (reqLead h) : ℝ) * (u * t_h h) := fun h => by
      change localColength (reqB' h.succ) (hIndB' h.succ) (fun j : Fin (rB h) => u * w_all (eB' h.succ j).1) = _
      rw [hreqB'_eq_lead h]
      have hfun : (fun j : Fin (rB h) => u * w_all (eB' h.succ j).1) =
          fun j => u * w_y (eB h j).1 + u * t_h h := by
        ext j; rw [hw_all_right h j]; ring
      rw [hfun]
      exact localColength_add_common (reqLead h) (hIndLead h) _ (u * t_h h)
    simp_rw [hterm] at hsplit
    have hgr_eq : localColength reqGr_m hIndGr (fun a => u * w_all a) =
        (∑ h : Fin B, (localColength (reqLead h) (hIndLead h) (fun j => u * w_y (eB h j).1) +
          (totalOrder (reqLead h) : ℝ) * (u * t_h h))) - Δm := by
      dsimp only [Δm]; linarith
    rw [hgr_eq, sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    have hcancel : u * t_h h * u⁻¹ = t_h h := by field_simp [hu_pos.ne']
    linear_combination (totalOrder (reqLead h) : ℝ) * hcancel
  have hint_lead : ∀ h : Fin B,
      IntegrableOn (fun u : ℝ => localColength (reqLead h) (hIndLead h)
        (fun j => u * w_y (eB h j).1) * u⁻¹) (D : Set ℝ) logHaar := fun h => by
    have hcont : Continuous (fun u : ℝ => localColength (reqLead h) (hIndLead h) (fun j => u * w_y (eB h j).1)) := by
      let M_w : ℝ := ∑ j : Fin (rB h), |w_y (eB h j).1|
      refine continuous_iff_continuousAt.mpr fun u₀ => Metric.continuousAt_iff.mpr fun ε hε => ?_
      let C : ℝ := (totalOrder (reqLead h) : ℝ) * M_w + 1
      refine ⟨ε / C, div_pos hε (by positivity), fun u hu => ?_⟩
      rw [Real.dist_eq] at hu ⊢
      have hlip := localColength_lipschitz (reqLead h) (hIndLead h)
        (fun j => u * w_y (eB h j).1) (fun j => u₀ * w_y (eB h j).1)
        (δ := |u - u₀| * M_w) fun j => by
          rw [← sub_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun i _ => abs_nonneg (w_y (eB h i).1)) (Finset.mem_univ j))
            (abs_nonneg _)
      have hlt : (totalOrder (reqLead h) : ℝ) * (|u - u₀| * M_w) < ε := by
        have hMw_nn : 0 ≤ M_w := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hC_pos : 0 < C := by positivity
        have h1 : (totalOrder (reqLead h) : ℝ) * (|u - u₀| * M_w) ≤
            ((totalOrder (reqLead h) : ℝ) * M_w) * |u - u₀| := by ring_nf; exact le_rfl
        have h2 : ((totalOrder (reqLead h) : ℝ) * M_w) * |u - u₀| < C * (ε / C) :=
          calc ((totalOrder (reqLead h) : ℝ) * M_w) * |u - u₀|
              ≤ ((totalOrder (reqLead h) : ℝ) * M_w) * (ε / C) :=
                mul_le_mul_of_nonneg_left hu.le (by positivity)
            _ < C * (ε / C) := mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) (div_pos hε hC_pos)
        have h3 : C * (ε / C) = ε := mul_div_cancel₀ ε hC_pos.ne'
        linarith
      exact hlip.trans_lt hlt
    have hmeas : AEStronglyMeasurable
        (fun u : ℝ => localColength (reqLead h) (hIndLead h) (fun j => u * w_y (eB h j).1) * u⁻¹)
        (logHaar.restrict (D : Set ℝ)) :=
      hcont.aestronglyMeasurable.mul D.integrable_inv.aestronglyMeasurable
    obtain ⟨K_b, hKb⟩ := (isCompact_Icc (a := D.lo) (b := D.hi)).exists_bound_of_continuousOn hcont.continuousOn
    refine (D.integrable_inv.const_mul K_b).mono' hmeas ?_
    filter_upwards [ae_restrict_mem D.measurableSet] with u hu
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (D.mem_pos hu))]
    exact mul_le_mul_of_nonneg_right (hKb u ⟨hu.1, hu.2.le⟩) (inv_nonneg.mpr (D.mem_pos hu).le)
  have hint_const : ∀ c : ℝ, IntegrableOn (fun _ : ℝ => c) (D : Set ℝ) logHaar := fun c => by
    refine (D.integrable_inv.const_mul (|c| * D.hi)).mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem D.measurableSet] with u hu
    rw [Real.norm_eq_abs]
    have h1 : (1 : ℝ) ≤ D.hi * u⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (D.mem_pos hu)]; exact hu.2.le
    calc |c| = |c| * 1 := (mul_one _).symm
      _ ≤ |c| * (D.hi * u⁻¹) := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
      _ = |c| * D.hi * u⁻¹ := by ring
  have hint_term : ∀ h : Fin B, IntegrableOn
      (fun u : ℝ => t_h h * (totalOrder (reqLead h) : ℝ) +
        localColength (reqLead h) (hIndLead h) (fun j => u * w_y (eB h j).1) * u⁻¹)
      (D : Set ℝ) logHaar := fun h => (hint_const _).add (hint_lead h)
  have hint_Δ : IntegrableOn (fun u : ℝ => Δm * u⁻¹) (D : Set ℝ) logHaar :=
    D.integrable_inv.const_mul Δm
  rw [setIntegral_congr_fun D.measurableSet hpt,
    integral_sub (integrable_finsetSum _ fun h _ => hint_term h) hint_Δ,
    integral_finsetSum _ fun h _ => hint_term h,
    integral_const_mul, D.integral_inv]
  congr 1
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [integral_add (hint_const _) (hint_lead h), setIntegral_const, smul_eq_mul, D.logHaar_real]
    ring
  · ring

/-- Determinant of a filtered row matrix. The equality decision for the
filtered indices is fixed before specializing the row type to a sigma type. -/
abbrev filteredRowDet {α : Type*} [Fintype α] {s : α → Prop} [DecidablePred s]
    {R : Type*} [CommRing R] (M : Matrix (Subtype s) (Subtype s) R) : R :=
  Matrix.det M

set_option maxHeartbeats 1800000 in
/-- **`thm:B4` (Part 3: Triangular block-separated portal formula `eq:B6triportal`)**:
combining `thm_B4_portal` with piecewise-constant filtration-preserving row change (`localColength_rowChange_multi`),
ordered block separation (`localColength_blockSplit`) with the `z`-block preceding the `B` blocks of `y`,
and common block translations (`localColength_add_common`), yields `eq:B6triportal`! -/
theorem thm_B4_triportal (I : Sector)
    {D₀ : Band} (hD₀ : Period v.resPrime D₀)
    {ι_p : Type*} [Fintype ι_p] (D_k : ι_p → Band)
    (hD_disj : Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ))
    (hD_union : (⋃ k ∈ (Finset.univ : Finset ι_p), (D_k k : Set ℝ)) = (D₀ : Set ℝ))
    {k r B : ℕ}
    {α_ki : ι_p → Fin k → Type*} [∀ m i, Fintype (α_ki m i)] [∀ m i, LinearOrder (α_ki m i)]
    (req_i : ∀ (m : ι_p) (i : Fin k), LocalReq v.resPrime K (α_ki m i) 1)
    (hInd_i : ∀ m i, (req_i m i).Indep)
    (hrow_i : ∀ m i a, (req_i m i).row a 0 = 1)
    (L_row : Fin k → Fin r → 𝓞 K)
    (F_v F_inv : Matrix (Fin r) (Fin r) (𝓞 K))
    (hFF_inv : F_v * F_inv = 1) (hF_invF : F_inv * F_v = 1)
    (yBlock : Fin r → Fin B) (rB : Fin B → ℕ)
    (eB : ∀ h : Fin B, Fin (rB h) ≃ {j : Fin r // yBlock j = h})
    (t_h : Fin B → ℝ) (w_y : Fin r → ℝ)
    {U H : ℝ} (hU : 0 < U) (hUH : U ≤ H)
    (hw'0 : ∀ j : Fin r, 0 ≤ t_h (yBlock j) + w_y j)
    (hw'U : ∀ j : Fin r, t_h (yBlock j) + w_y j ≤ U)
    (hle_H : D₀.hi * H ≤ b.energy)
    (hprec : ∀ m : ι_p, ∀ i : Fin k, ∀ a : α_ki m i, 0 < (req_i m i).order a →
      ((req_i m i).slot a).1 ≤ b.shifts ∧ 2 * (req_i m i).order a ≤ b.n ∧
      ∃ n : ℕ, (req_i m i).order a + n - 1 ≤ b.n ∧
        (v.resPrime.val : ℝ) ^ ((req_i m i).slot a).1 * ((D_k m).hi * H) ≤ (n : ℝ) * Real.log v.resPrime.val)
    (P m' l : ℕ) [NeZero P] [NeZero m'] (hd : v.resPrime.val ^ b.n ∣ m')
    (hl_div : v.resPrime.val ^ l ∣ m')
    (τSet : Finset (AlignedSlot v.resPrime K))
    (J_max n_U : AlignedSlot v.resPrime K → ℕ)
    (hJ_pos : ∀ τ ∈ τSet, 1 ≤ J_max τ)
    (hJ_cover : ∀ (m : ι_p) (i : Fin k) (a : α_ki m i), 0 < (req_i m i).order a →
      (req_i m i).slot a ∈ τSet ∧ (req_i m i).order a ≤ J_max ((req_i m i).slot a))
    (hn_U : ∀ τ ∈ τSet, (v.resPrime.val : ℝ) ^ τ.1 * (D₀.hi * U) < (n_U τ : ℝ) * Real.log v.resPrime.val)
    (hl_digits : ∑ τ ∈ τSet, (J_max τ + n_U τ - 1) ≤ l)
    (hstab : ∀ m : ι_p,
      (∑ i : Fin k, pairContactSum (p := v.resPrime) (K := K) (req_i m i).slot (fun a => ((req_i m i).order a : ℝ))) +
        (valDomainOC v.resPrime).val (P : OC v.resPrime) *
          (∑ i : Fin k, ∑ a : α_ki m i, ((req_i m i).order a : ℝ) * ((v.resPrime.val : ℝ) ^ ((req_i m i).slot a).1)⁻¹) <
        (D_k m).lo * (H - U))
    (reqNew : ∀ m : ι_p, LocalReq v.resPrime K ((i : Fin k) × α_ki m i) (k + r))
    (hIndNew : ∀ m : ι_p, (reqNew m).Indep)
    (hslotNew : ∀ m : ι_p, (reqNew m).slot = (reqGr (req_i m) L_row F_inv).slot)
    (hordNew : ∀ m : ι_p, (reqNew m).order = (reqGr (req_i m) L_row F_inv).order)
    (S_chg : ι_p → Finset (AlignedSlot v.resPrime K))
    (hotherNew : ∀ m x, (reqGr (req_i m) L_row F_inv).slot x ∉ S_chg m →
      (reqNew m).row x = (reqGr (req_i m) L_row F_inv).row x)
    (M_chg : ∀ m : ι_p, ((i : Fin k) × α_ki m i) → ((i : Fin k) × α_ki m i) → SCoef v.resPrime K)
    (hM_filt : ∀ m x y, (reqGr (req_i m) L_row F_inv).slot x ∈ S_chg m → M_chg m x y ≠ 0 →
      (reqGr (req_i m) L_row F_inv).slot y = (reqGr (req_i m) L_row F_inv).slot x ∧
      (reqGr (req_i m) L_row F_inv).order x ≤ (reqGr (req_i m) L_row F_inv).order y)
    (hM_row : ∀ m x, (reqGr (req_i m) L_row F_inv).slot x ∈ S_chg m → ∀ a : Fin (k + r),
      (reqNew m).row x a = ∑ y, M_chg m x y * (reqGr (req_i m) L_row F_inv).row y a)
    (D_chg : ι_p → AlignedSlot v.resPrime K → ℕ)
    (hD_chg : ∀ m, ∀ τ ∈ S_chg m, ∀ x, (reqGr (req_i m) L_row F_inv).slot x = τ →
      (reqGr (req_i m) L_row F_inv).order x ≤ D_chg m τ)
    (hdet_chg : ∀ m, ∀ τ ∈ S_chg m, ∀ idx : Fin (D_chg m τ),
      let S_idx := {x : (i : Fin k) × α_ki m i //
        (reqGr (req_i m) L_row F_inv).slot x = τ ∧ idx.1 + 1 ≤ (reqGr (req_i m) L_row F_inv).order x}
      let Mi : Matrix S_idx S_idx (OC v.resPrime) := fun a b =>
        evOC (p := v.resPrime) (K := K) τ.1 τ.2 (M_chg m a.1 b.1)
      filteredRowDet Mi ≠ 0)
    (reqBlock : ∀ m : ι_p, ((i : Fin k) × α_ki m i) → Fin B)
    (hupper : ∀ (m : ι_p) (x : (i : Fin k) × α_ki m i) (j : Fin r),
      reqBlock m x < yBlock j → (reqNew m).row x (Fin.natAdd k j) = 0)
    (reqLead : ∀ (m : ι_p) (h : Fin B),
      LocalReq v.resPrime K {x : (i : Fin k) × α_ki m i // reqBlock m x = h} (rB h))
    (hreqLead : ∀ (m : ι_p) (h : Fin B) (x : {x : (i : Fin k) × α_ki m i // reqBlock m x = h}),
      (reqLead m h).slot x = (reqNew m).slot x.1 ∧
      (reqLead m h).order x = (reqNew m).order x.1 ∧
      ∀ j : Fin (rB h), (reqLead m h).row x j = (reqNew m).row x.1 (Fin.natAdd k (eB h j).1))
    (hIndLead : ∀ m h, (reqLead m h).Indep)
    (hgap_U : ∀ (m : ι_p) (h : Fin B),
      localColengthVal (reqLead m h) (hIndLead m h) (fun _ => 1) (fun _ => one_ne_zero) ≤ (D_k m).lo * U ∧
      ∀ (jh : Fin (rB h)),
        localColengthVal (reqLead m h) (hIndLead m h) (fun _ => 1) (fun _ => one_ne_zero) +
          (D_k m).lo * (t_h h + w_y (eB h jh).1) ≤ (D_k m).lo * U)
    (hgap_blocks : ∀ (m : ι_p) (h₁ h₂ : Fin B), h₁ < h₂ →
      ∀ (j₁ : Fin (rB h₁)),
        localColengthVal (reqLead m h₂) (hIndLead m h₂) (fun _ => 1) (fun _ => one_ne_zero) ≤
          (D_k m).lo * (t_h h₁ + w_y (eB h₁ j₁).1) ∧
        ∀ (j₂ : Fin (rB h₂)),
          localColengthVal (reqLead m h₂) (hIndLead m h₂) (fun _ => 1) (fun _ => one_ne_zero) +
            (D_k m).lo * (t_h h₂ + w_y (eB h₂ j₂).1) ≤ (D_k m).lo * (t_h h₁ + w_y (eB h₁ j₁).1)) :
    let J_p (i : Fin k) : BProbe Z.series I (fun _ => ModO K (v.resPrime.val ^ b.n)) :=
      Finset.univ.sup fun m : ι_p =>
        (Finset.univ.filter fun a : α_ki m i => 0 < (req_i m i).order a).sup fun a =>
          ((buildFrame Z b hκ).jet I ((req_i m i).slot a) ((req_i m i).order a) (Strip.rect b (D_k m) H)).pull
            (fun j => (Build.lit Z b j).toAddMonoidHom)
    let w' : Fin r → ℝ := fun j => t_h (yBlock j) + w_y j
    let w_all : Fin (k + r) → ℝ := Fin.addCases (fun _ => U) w'
    let b_pre : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (P * m')) :=
      (BProbe.tap H).pull (downTuple (dvd_mul_right P m'))
    let M : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (P * m')) :=
      (Finset.univ.sup fun i : Fin k =>
        (J_p i).pull (fun _ => Pi.evalAddMonoidHom _ (Fin.castAdd r i))).pull
        (downTuple (hd.trans (dvd_mul_left m' P)))
    let A_0 : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (P * m')) :=
      (Finset.univ.sup fun a : Fin (k + r) =>
        (BProbe.tap (w_all a)).pull (fun _ => Pi.evalAddMonoidHom _ a)).pull
        (fun _ => portalCoord L_row F_v (P * m'))
    let T_ext : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (P * m')) :=
      (BProbe.tap U).pull (downTuple (mul_dvd_mul_left P hl_div))
    let Q : BProbe Z.series I (fun _ => Fin (k + r) → ModO K (P * m')) :=
      ((b_pre ⊔ M) ⊓ (b_pre ⊔ A_0)) ⊓ (b_pre ⊔ T_ext)
    let B_h (h : Fin B) : ℝ := ∑ m : ι_p, (totalOrder (reqLead m h) : ℝ) * (D_k m).len
    let D_v_h (h : Fin B) : ℝ := ∑ m : ι_p, ∫ u in (D_k m : Set ℝ),
      localColength (reqLead m h) (hIndLead m h) (fun j => u * w_y (eB h j).1) * u⁻¹ ∂logHaar
    let D_mult_int : ℝ := ∑ m : ι_p, (D_k m).width *
      ∑ τ ∈ S_chg m, ((v.resPrime.val : ℝ) ^ τ.1)⁻¹ *
        ∑ idx : Fin (D_chg m τ),
          (valDomainOC v.resPrime).val
            (filteredRowDet (fun a b : {x : (i : Fin k) × α_ki m i //
                (reqGr (req_i m) L_row F_inv).slot x = τ ∧
                idx.1 + 1 ≤ (reqGr (req_i m) L_row F_inv).order x} =>
              evOC (p := v.resPrime) (K := K) τ.1 τ.2 (M_chg m a.1 b.1)))
    let C_v_sum : ℝ := ∑ i : Fin k, ∑ m : ι_p, (D_k m).width *
      pairContactSum (p := v.resPrime) (K := K) (req_i m i).slot (fun a => ((req_i m i).order a : ℝ))
    Q.cap - b_pre.cap = (∑ h : Fin B, (t_h h * B_h h + D_v_h h)) - D_mult_int - C_v_sum := by
  intro J_p w' w_all b_pre M A_0 T_ext Q B_h D_v_h D_mult_int C_v_sum
  have hportal := thm_B4_portal Z hκ b I hD₀ D_k hD_disj hD_union req_i hInd_i hrow_i
    L_row F_v F_inv hFF_inv hF_invF hU hUH w' hw'0 hw'U hle_H hprec P m' l hd hl_div
    τSet J_max n_U hJ_pos hJ_cover hn_U hl_digits hstab
  have hpiece : ∀ m : ι_p,
      ∫ u in (D_k m : Set ℝ),
          localColength (reqGr (req_i m) L_row F_inv) (reqGr_indep (req_i m) (hInd_i m) L_row F_inv)
            (fun a => u * w_all a) * u⁻¹ ∂logHaar =
        (∑ h : Fin B, (t_h h * ((totalOrder (reqLead m h) : ℝ) * (D_k m).len) +
          ∫ u in (D_k m : Set ℝ),
            localColength (reqLead m h) (hIndLead m h) (fun j => u * w_y (eB h j).1) * u⁻¹ ∂logHaar)) -
        (D_k m).width *
          ∑ τ ∈ S_chg m, ((v.resPrime.val : ℝ) ^ τ.1)⁻¹ *
            ∑ idx : Fin (D_chg m τ),
              (valDomainOC v.resPrime).val
                (filteredRowDet (fun a b : {x : (i : Fin k) × α_ki m i //
                    (reqGr (req_i m) L_row F_inv).slot x = τ ∧
                    idx.1 + 1 ≤ (reqGr (req_i m) L_row F_inv).order x} =>
                  evOC (p := v.resPrime) (K := K) τ.1 τ.2 (M_chg m a.1 b.1))) := fun m =>
    triportal_local_piece (D_k m) (reqGr (req_i m) L_row F_inv) (reqNew m)
      (reqGr_indep (req_i m) (hInd_i m) L_row F_inv) (hIndNew m) (hslotNew m) (hordNew m)
      (S_chg m) (hotherNew m) (M_chg m) (hM_filt m) (hM_row m) (D_chg m) (hD_chg m) (hdet_chg m)
      yBlock rB eB t_h w_y hU hw'0 hw'U (reqBlock m) (hupper m) (reqLead m) (hreqLead m) (hIndLead m)
      (hgap_U m) (hgap_blocks m)
  have hsum_eq :
      (∑ m : ι_p, ∫ u in (D_k m : Set ℝ),
          localColength (reqGr (req_i m) L_row F_inv) (reqGr_indep (req_i m) (hInd_i m) L_row F_inv)
            (fun a => u * w_all a) * u⁻¹ ∂logHaar) =
        (∑ h : Fin B, (t_h h * B_h h + D_v_h h)) - D_mult_int := by
    have h1 : (∑ m : ι_p, ∫ u in (D_k m : Set ℝ),
          localColength (reqGr (req_i m) L_row F_inv) (reqGr_indep (req_i m) (hInd_i m) L_row F_inv)
            (fun a => u * w_all a) * u⁻¹ ∂logHaar) =
        (∑ m : ι_p, ∑ h : Fin B, (t_h h * ((totalOrder (reqLead m h) : ℝ) * (D_k m).len) +
          ∫ u in (D_k m : Set ℝ),
            localColength (reqLead m h) (hIndLead m h) (fun j => u * w_y (eB h j).1) * u⁻¹ ∂logHaar)) -
        D_mult_int := by
      dsimp only [D_mult_int]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => hpiece m
    rw [h1]
    congr 1
    simp_rw [Finset.sum_add_distrib]
    have hswap1 : ∑ m : ι_p, ∑ h : Fin B, t_h h * ((totalOrder (reqLead m h) : ℝ) * (D_k m).len) =
        ∑ h : Fin B, t_h h * B_h h := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      dsimp only [B_h]; rw [Finset.mul_sum]
    have hswap2 : ∑ m : ι_p, ∑ h : Fin B,
          ∫ u in (D_k m : Set ℝ),
            localColength (reqLead m h) (hIndLead m h) (fun j => u * w_y (eB h j).1) * u⁻¹ ∂logHaar =
        ∑ h : Fin B, D_v_h h :=
      Finset.sum_comm
    rw [hswap1, hswap2]
  exact hportal.trans (by rw [hsum_eq])

end MainPortal

end ThmB4

/-! ### Uniform constants for §6.7 and §6.8 -/

/-- Uniform stabilization for the finite family of affine inequalities in
`lem_B6cost_stable`, `prop_B2_part1`, and `thm_B4_portal`.  Take `x = ν(P)`;
for the self-overlap take `U = 0`. -/
theorem exists_stabilization_threshold {ι : Type*} [Fintype ι] (D : ι → Band)
    (a b : ι → ℝ) {U : ℝ} (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → ∀ H : ℝ, C * (1 + x) < H →
      U < H ∧ ∀ i, a i + x * b i < (D i).lo * (H - U) := by
  let f (i : ι) := (|a i| + |b i|) / (D i).lo
  have hf (i : ι) : 0 ≤ f i :=
    div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (D i).pos.le
  let C := 1 + U + ∑ i, f i
  have hUC : U < C := by
    unfold C
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hf i)]
  have hC := hU.trans_lt hUC
  refine ⟨C, hC, fun x hx H hH => ⟨?_, fun i => ?_⟩⟩
  · linarith [mul_nonneg hC.le hx]
  have hfi : f i ≤ ∑ j, f j := Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
  have hfi' : f i ≤ C - U := by unfold C; linarith only [hfi]
  have hbound := (div_le_iff₀' (D i).pos).mp hfi'
  have ha : a i ≤ (D i).lo * (C - U) :=
    (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hbound)
  have hb : b i ≤ (D i).lo * C := by
    linarith only [hbound, le_abs_self (b i), abs_nonneg (a i), mul_nonneg (D i).pos.le hU]
  linarith only [ha, mul_le_mul_of_nonneg_left hb hx, mul_lt_mul_of_pos_left hH (D i).pos]

/-- Supply both uniform constants of `thm:B4` from the bands and order profiles alone.
The same witnesses work for all row maps, models, precisions, and prefix moduli. -/
theorem exists_B4_thresholds {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (D₀ : Band) {ι : Type*} [Fintype ι] (D : ι → Band)
    {k : ℕ} {α : ι → Fin k → Type*} [∀ m i, Fintype (α m i)] [∀ m i, LinearOrder (α m i)]
    (q : ∀ (m : ι) (i : Fin k), LocalReq p K (α m i) 1) {U : ℝ} (hU : 0 ≤ U) :
    ∃ (T : Finset (AlignedSlot p K)) (J n : AlignedSlot p K → ℕ) (l₀ : ℕ) (C : ℝ),
      (∀ τ ∈ T, 1 ≤ J τ) ∧
      (∀ m i a, 0 < (q m i).order a →
        (q m i).slot a ∈ T ∧ (q m i).order a ≤ J ((q m i).slot a)) ∧
      (∀ τ ∈ T, (p.val : ℝ) ^ τ.1 * (D₀.hi * U) < (n τ : ℝ) * Real.log p.val) ∧
      (∀ l ≥ l₀, ∑ τ ∈ T, (J τ + n τ - 1) ≤ l) ∧
      0 < C ∧ ∀ x : ℝ, 0 ≤ x → ∀ H : ℝ, C * (1 + x) < H → U < H ∧ ∀ m,
        (∑ i, pairContactSum (p := p) (K := K) (q m i).slot (fun a => ((q m i).order a : ℝ))) +
          x * (∑ i, ∑ a, ((q m i).order a : ℝ) * ((p.val : ℝ) ^ ((q m i).slot a).1)⁻¹) <
            (D m).lo * (H - U) := by
  let I := (m : ι) × (i : Fin k) × α m i
  let slot (j : I) := (q j.1 j.2.1).slot j.2.2
  let ord (j : I) := (q j.1 j.2.1).order j.2.2
  let T := (Finset.univ.filter fun j => 0 < ord j).image slot
  let J := fun _ : AlignedSlot p K => 1 + ∑ j, ord j
  have hlog : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.prop.one_lt)
  have ex (τ : AlignedSlot p K) :
      ∃ n : ℕ, (p.val : ℝ) ^ τ.1 * (D₀.hi * U) < (n : ℝ) * Real.log p.val := by
    obtain ⟨n, hn⟩ := exists_nat_gt (((p.val : ℝ) ^ τ.1 * (D₀.hi * U)) / Real.log p.val)
    exact ⟨n, (div_lt_iff₀ hlog).mp hn⟩
  choose n hn using ex
  obtain ⟨C, hC, hstab⟩ := exists_stabilization_threshold D
    (fun m => ∑ i, pairContactSum (p := p) (K := K) (q m i).slot (fun a => ((q m i).order a : ℝ)))
    (fun m => ∑ i, ∑ a, ((q m i).order a : ℝ) * ((p.val : ℝ) ^ ((q m i).slot a).1)⁻¹) hU
  refine ⟨T, J, n, ∑ τ ∈ T, (J τ + n τ - 1), C, fun _ _ => Nat.le_add_right _ _,
    ?_, fun τ _ => hn τ, fun _ h => h, hC, hstab⟩
  intro m i a ha
  have hm := Finset.mem_univ (⟨m, i, a⟩ : I)
  exact ⟨Finset.mem_image_of_mem slot (Finset.mem_filter.mpr ⟨hm, ha⟩),
    (Finset.single_le_sum (fun j _ => Nat.zero_le (ord j)) hm).trans (Nat.le_add_left _ _)⟩

end TwoBand.Jets
