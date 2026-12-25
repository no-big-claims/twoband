import TwoBand.Calibration.PeriodCost

/-!
# Reindexing a period alphabet (§7.4)

The literal enlarged alphabet is the range of the coordinate vector
z' = c z + d. Its observations in each sector are precisely equality
of the visible coordinates. This section constructs that environment
and compares prices with the separate old alphabet and fresh digits.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period

open NumberField Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
  {X F : Type} [Fintype F] {A : Env X} {v : FinPlace K} {κ T M : ℝ}

omit [Fintype F] in
theorem Row.change_eq_iff {r : Row K X A} (hg : r.Good v κ T M)
    (x y : X × r.Digit) :
    r.change id x = r.change id y ↔ r.z x.1 = r.z y.1 ∧ x.2 = y.2 := by
  constructor
  · intro h
    have hc : r.c ≠ 0 := by
      intro he
      have hh := hg.hdiv
      rw [he, zero_dvd_iff] at hh
      exact v.resPrime.property.ne_zero (by exact_mod_cast hh)
    have hd (a : X × r.Digit) : Ideal.Quotient.mk r.P (r.change id a) = a.2 := by
      rw [Row.change, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hg.hp,
        zero_mul, zero_add, r.hrep]
      rfl
    have he := (hd x).symm.trans ((congrArg (Ideal.Quotient.mk r.P) h).trans (hd y))
    simp only [Row.change, id_eq, he, add_left_inj] at h
    exact ⟨mul_left_cancel₀ hc h, he⟩
  · rintro ⟨hz,hd⟩
    rw [Row.change, Row.change, hz, hd]

variable (R : F → Row K X A)

/-- A list of rows presents the old alphabet if its visible entries
determine each visible old label. The reverse implication follows
from the individual row typings. -/
def Presents : Prop :=
  ∀ (I : Sector) (x y : X), (∀ r, (R r).I ≤ I → (R r).z x = (R r).z y) → A.rel I x y

def values (x : X × Digits R) (r : F) : 𝓞 K :=
  (R r).change (fun d => d r) x

abbrev Alphabet := Set.range (values R)

variable {R} (hp : Presents R) (hg : ∀ r, (R r).Good v κ T M)

include hp hg in
theorem values_rel (I : Sector) (x y : X × Digits R) :
    (A.prod (tags R)).rel I x y ↔ ∀ r, (R r).I ≤ I → values R x r = values R y r := by
  have he (r : F) : values R x r = values R y r ↔
      (R r).z x.1 = (R r).z y.1 ∧ x.2 r = y.2 r :=
    Row.change_eq_iff (hg r) (x.1,x.2 r) (y.1,y.2 r)
  constructor
  · exact fun h r hr => (he r).mpr ⟨((R r).typed.mono hr) h.1, h.2 r hr⟩
  · intro h
    exact ⟨hp I _ _ fun r hr => ((he r).mp (h r hr)).1,
      fun r hr => ((he r).mp (h r hr)).2⟩

include hp hg in
theorem values_injective : Function.Injective (values R) := by
  obtain ⟨I,ht⟩ := (A.prod (tags R)).typed_exists
  exact fun x y h => ht ((values_rel hp hg I x y).mpr fun r _ => congrFun h r)

def valueEquiv (hp : Presents R) (hg : ∀ r, (R r).Good v κ T M) :
    (X × Digits R) ≃ Alphabet R :=
  Equiv.ofInjective (values R) (values_injective hp hg)

/-- The literal observed alphabet. Two assignments agree at a sector
precisely when their enlarged coordinates there agree. -/
def literal (hp : Presents R) (hg : ∀ r, (R r).Good v κ T M) : Env (Alphabet R) where
  rel I x y := ∀ r, (R r).I ≤ I → x.1 r = y.1 r
  valid := by
    obtain ⟨S,hS⟩ := (A.prod (tags R)).valid
    let e := valueEquiv hp hg
    let B : Rows (Alphabet R) := {
      ι := S.ι
      α := S.α
      tag := S.tag
      equiv := e.symm.trans S.equiv }
    refine ⟨B, ?_⟩
    funext I x y
    change S.rel I (e.symm x) (e.symm y) = _
    rw [hS, propext (values_rel hp hg I (e.symm x) (e.symm y))]
    change (∀ r, (R r).I ≤ I → (e (e.symm x)).1 r = (e (e.symm y)).1 r) = _
    rw [e.apply_symm_apply, e.apply_symm_apply]

theorem values_iso : (A.prod (tags R)).IsIso (literal hp hg) (valueEquiv hp hg) :=
  values_rel hp hg

theorem literal_typed (r : F) : (literal hp hg).Typed (R r).I (fun y => y.1 r) :=
  fun _ _ h => h r le_rfl

/-- All old and new markers evaluated directly on enlarged coordinates. -/
def literalTests (hp : Presents R) (hg : ∀ r, (R r).Good v κ T M) (H : ℝ) :
    Test K (literal hp hg) :=
  ∑ r, (stack (literal_typed hp hg r) (R r).old H +
    ∑ j, ∑ i ∈ (R r).s j,
      test (literal_typed hp hg r) ⟨(R r).g j, (R r).D j i⟩ H)

theorem pull_literalTests (H : ℝ) :
    (literalTests hp hg H).pull (values_iso hp hg).local = afterStep R H := by
  simp only [literalTests, afterStep, Row.enlarged, stack, map_add, map_sum,
    test, Test.win, Test.pull_run, Cmd.pull]
  rfl

variable [Finite X] [Nonempty X] {w : FinPlace K} {α : ℝ}

theorem cost_literalTests [Profiles] {b : TestPrice K} (hb : b.At w α)
    (t : Test K (literal hp hg)) :
    b.cost (afterStep R T + t.pull (values_iso hp hg).local) =
      b.cost (literalTests hp hg T + t) := by
  rw [← pull_literalTests hp hg, ← map_add]
  exact hb.cost_iso (values_iso hp hg) _

section Auxiliary

variable {U : Type} [Finite U] [Nonempty U] (E : Env U)
  {L : ScaledModel w α}

omit [Finite X] [Nonempty X] [Finite U] [Nonempty U] in
theorem values_prod_iso :
    ((A.prod (tags R)).prod E).IsIso ((literal hp hg).prod E)
      ((valueEquiv hp hg).prodCongr (Equiv.refl U)) := by
  intro I x y
  exact and_congr (values_iso hp hg I x.1 y.1) Iff.rfl

/-- This comparison permits an arbitrary attached shadow background and
an output test. Both the total cost and the subtracted background cost
are invariant under the same change of alphabet. -/
theorem cost_literal_read
    (t d : Read L.series (fun _ => (literal hp hg).prod E)) :
    let e := (valueEquiv hp hg).prodCongr (Equiv.refl U)
    let t' : Read L.series (fun _ => (A.prod (tags R)).prod E) := t.comap (fun _ => e)
    let d' : Read L.series (fun _ => (A.prod (tags R)).prod E) := d.comap (fun _ => e)
    (((afterStep R T).read L).left (fun _ => E) ⊔ t' ⊔ d').cost - d'.cost =
      (((literalTests hp hg T).read L).left (fun _ => E) ⊔ t ⊔ d).cost - d.cost := by
  have he := values_prod_iso hp hg E
  dsimp only
  rw [← Read.cost_comap (.of_forall fun _ => he)
    (((literalTests hp hg T).read L).left (fun _ => E) ⊔ t ⊔ d),
    Read.cost_comap (.of_forall fun _ => he) d,
    Read.comap_sup (.of_forall fun _ => he.local), Read.comap_sup (.of_forall fun _ => he.local),
    ← pull_literalTests hp hg, Test.read_pull]
  unfold Read.left
  rw [Read.comap_comap (.of_forall fun _ => (values_iso hp hg).local)
        (.of_forall fun _ => Env.local_fst),
      Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => he.local)]
  rfl

end Auxiliary

omit [Finite X] [Nonempty X] in
/-- The enlarged coordinates present the next literal alphabet. -/
theorem literal_presents (R' : F → Row K (Alphabet R) (literal hp hg))
    (hI : ∀ r, (R' r).I = (R r).I) (hz : ∀ r x, (R' r).z x = x.1 r) :
    Presents R' := by
  intro I x y h r hr
  rw [← hz, ← hz]
  exact h r (by rw [hI]; exact hr)

omit [Fintype F] in
/-- For the original C1 packet there is no extra injectivity hypothesis.
The exact digit bijection separates old leaf letters. -/
theorem raw_presents {t : GateTree} {η : ℝ} {S : Sector} {D : ℕ}
    (B : TreeAlphabet K t D) (ta : TreeAngle t η S) (n : ℕ)
    (Q : F → Row K _ (rawLeafEnv B ta n)) (idx : LeafPath t → Fin B.q → F)
    (hI : ∀ l k, (Q (idx l k)).I = ta.leafSec l)
    (hz : ∀ l k x, (Q (idx l k)).z x = (B.leaf n l).sig (x l) k) :
    Presents Q := by
  intro I x y h l hl
  have hs : (B.leaf n l).sig (x l) = (B.leaf n l).sig (y l) := by
    funext k
    rw [← hz, ← hz]
    exact h (idx l k) (by rw [hI]; exact hl)
  apply (B.leafDigitMap_bijective n l).1
  unfold TreeAlphabet.leafDigitMap
  rw [hs]

end TwoBand.Calibration.Period
