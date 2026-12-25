import TwoBand.Calibration.PeriodCompletion

/-!
# Literal tree period recovery (§7.4)

Tree evaluation is available after reduction in finite rings. For a finite
set of possible values, a single nonzero coefficient ideal separates all
of them, so the resulting reading is an exact reading in the batch ring.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration

open NumberField Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Width
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
  {q : ℕ} [NeZero q] {δ : 𝓞 K}

namespace BatchRing

/-- A nonzero ideal avoiding any finite list of nonzero coefficients. -/
private theorem avoiding (S : Finset (𝓞 K)) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ ∀ x ∈ S, x ∈ I → x = 0 := by
  have hex : ∃ t : 𝓞 K, t ≠ 0 ∧ ∀ y, t * y ≠ 1 := by
    by_contra! h
    exact RingOfIntegers.not_isField K ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {_} hx => h _ hx⟩
  obtain ⟨t, ht, hnu⟩ := hex
  let d := ∏ x ∈ S.erase 0, x
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ hx => (Finset.mem_erase.mp hx).1
  refine ⟨Ideal.span {t * d}, mt Ideal.span_singleton_eq_bot.mp (mul_ne_zero ht hd), ?_⟩
  intro x hx hm
  by_contra hne
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hm
  obtain ⟨z, hz⟩ : x ∣ d := Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨hne, hx⟩)
  apply hnu (z * y)
  apply mul_left_cancel₀ hne
  calc
    x * (t * (z * y)) = t * (x * z) * y := by ring
    _ = x * 1 := by rw [← hz, ← hy, mul_one]

/-- Reduction of every coefficient modulo the same ideal respects twisting. -/
def coeffIdeal (I : Ideal (𝓞 K)) : Ideal (BatchRing K q δ) where
  carrier := {x | ∀ k : Fin q, x.coeff k ∈ I}
  add_mem' {x y} hx hy k := I.add_mem (hx k) (hy k)
  zero_mem' _ := I.zero_mem
  smul_mem' r {x} hx k := by
    change (r * x).coeff k ∈ I
    rw [mul_coeff]
    exact I.sum_mem fun i _ => I.sum_mem fun j _ =>
      I.mul_mem_left _ (I.mul_mem_left _ (hx j))

theorem finite_coeffIdeal (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    Finite (BatchRing K q δ ⧸ coeffIdeal I) := by
  let _ : Finite (𝓞 K ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot _ hI
  let F (f : Fin q → (𝓞 K ⧸ I)) := Ideal.Quotient.mk (coeffIdeal I)
    (⟨fun j => (Ideal.Quotient.mk_surjective (f j)).choose⟩ : BatchRing K q δ)
  refine Finite.of_surjective F fun z => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨fun k => Ideal.Quotient.mk I (x.coeff k), Ideal.Quotient.eq.mpr ?_⟩
  intro k
  exact Ideal.Quotient.eq.mp (Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk I (x.coeff k))).choose_spec

/-- One finite ring separates the image of a prescribed finite alphabet.
No ramified place or divisibility hypothesis on δ is needed. -/
theorem finite_separation {X : Type} [Finite X] (f : X → BatchRing K q δ) :
    ∃ J : Ideal (BatchRing K q δ), Finite (BatchRing K q δ ⧸ J) ∧
      ∀ x y, Ideal.Quotient.mk J (f x) = Ideal.Quotient.mk J (f y) → f x = f y := by
  let _ := Fintype.ofFinite X
  let d (a : X × X × Fin q) := ((f a.1 - f a.2.1).coeff a.2.2)
  obtain ⟨I, hI, h⟩ := avoiding (Finset.univ.image d)
  refine ⟨coeffIdeal I, finite_coeffIdeal I hI, fun x y he => ?_⟩
  apply BatchRing.ext
  funext k
  apply sub_eq_zero.mp
  exact h _ (Finset.mem_image.mpr ⟨(x, y, k), Finset.mem_univ _, rfl⟩)
    ((Ideal.Quotient.eq.mp he) k)

end BatchRing

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
  {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
  {H T s : ℝ}

namespace IsTreeShadow

variable {H' s' h : ℝ} {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {A : Env X} {B : Env Y} {Aux Aux' : Type}
  [Finite Aux] [Nonempty Aux] [Finite Aux'] [Nonempty Aux']
  {auxEnv : Env Aux} {auxEnv' : Env Aux'}
  {ch : ShadowChain A Aux auxEnv} {ch' : ShadowChain B Aux' auxEnv'}
  {x : LeafPath t → X → BatchRing K q δ} {x' : LeafPath t → Y → BatchRing K q δ}
  {y : X × Aux → BatchRing K q δ} {y' : Y × Aux' → BatchRing K q δ}
  {z : W.Val (fun _ => X × Aux)} {z' : W.Val (fun _ => Y × Aux')}

omit [NumberField K] in
theorem leaf_typed (he : IsTreeShadow A δ ta H x ch y) (l : LeafPath t) :
    A.Typed (ta.leafSec l) (x l) := by
  induction he with
  | leaf ta _ _ hx => cases l; cases ta; exact hx
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ ihl ihr =>
    cases l with
    | left p => exact ihl p
    | right p => exact ihr p

omit [NumberField K] in
theorem leaf_diff_typed (he : IsTreeShadow A δ ta H x ch y)
    (he' : IsTreeShadow B δ ta H' x' ch' y')
    (hz : W.Sees (ch.read L s) z) (hz' : W.Sees (ch'.read L s') z')
    (c : LeafPath t → BatchRing K q δ) (l : LeafPath t) :
    W.Typed (ta.leafSec l) (fun i w => x' l (z' i w).1 - c l * x l (z i w).1) := by
  have ht := hz.assigns.typed (I := ta.leafSec l) (f := fun _ a => x l a.1)
    (.of_forall fun _ _ _ h => he.leaf_typed l h.1)
  have ht' := hz'.assigns.typed (I := ta.leafSec l) (f := fun _ a => x' l a.1)
    (.of_forall fun _ _ _ h => he'.leaf_typed l h.1)
  exact ht'.map₂ ht (fun _ a b => a - c l * b)

/-- Literal period recovery for two tree shadows, allowing different
alphabets and scales and any common accessible depth at the root. -/
theorem recover_literal (he : IsTreeShadow A δ ta H x ch y)
    (he' : IsTreeShadow B δ ta H' x' ch' y')
    (hs : 0 ≤ s) (hs' : 0 ≤ s') (hz : W.Sees (ch.read L s) z)
    (hz' : W.Sees (ch'.read L s') z')
    (hh : 0 ≤ h) (hh₁ : h ≤ s * H) (hh₂ : h ≤ s' * H') (hT : 3 ^ t.height * h ≤ T)
    (c : LeafPath t → BatchRing K q δ)
    (hd : ∀ l, W.At (up T) (fun i w => x' l (z' i w).1 - c l * x l (z i w).1)) :
    W.At (up h) (fun i w => y' (z' i w) - (∏ l, c l) * y (z i w)) := by
  let d (a : (Y × Aux') × (X × Aux)) := y' a.1 - (∏ l, c l) * y a.2
  obtain ⟨J, hJ, hinj⟩ := BatchRing.finite_separation d
  let φ := Ideal.Quotient.mk J
  have ha := (he.treeEval φ L hs W z hz).mono hh₁
  have ha' := (he'.treeEval φ L hs' W z' hz').mono hh₂
  have hres := TreeEval.recover_output hh hT ha ha' (fun l => φ (c l)) (by
    intro l
    have ht := he.leaf_diff_typed he' hz hz' c l
    refine World.has_tap.mpr ⟨?_, ?_⟩
    · simpa only [map_sub, map_mul, Pi.sub_def] using ht.map (fun _ x => φ x)
    · simpa only [map_sub, map_mul, Pi.sub_def] using (hd l).map (fun _ x => φ x))
  refine (World.has_tap.mp hres).2.of_factors (.of_forall fun i w v hv => ?_)
  apply hinj (z' i w, z i w) (z' i v, z i v)
  simpa only [d, φ, Pi.sub_apply, map_sub, map_mul, map_prod] using hv

end IsTreeShadow

end TwoBand.Calibration
