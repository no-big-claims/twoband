import TwoBand.Calibration.ScheduleGap
import TwoBand.Calibration.CompletionRow

/-!
# Installing a scheduled completion (§7.4)

An old marker is identified by its origin in the schedule. The ordered
slots then supply the lower cutoff for every old marker and the upper
cutoff for every new band, including the enlargement at each endpoint.
The completion can be used as a step of the zero-scale comparison.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule

open Real NumberField Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Transcendence.Arith

variable {F Y : Type} {k e L J s : ℕ} {R : ℕ → ℝ} {H S W G ε B C : ℝ}
    {P : F → TilingPlan k H R} {t : Slot P e L J → ℝ}

/-- The possible origins of a marker installed before the completion of
symbol s at l. Higher levels have already been built in full. -/
inductive Prior (P : F → TilingPlan k H R) (t : Slot P e L J → ℝ)
    (l : Fin L) (s : ℕ) (C G ε : ℝ) : Band → Prop
  | same (a : Label P e) (c : ℝ) (hg : s < group P a) (hc : C - c + 2 * ε ≤ 2 * G) :
      Prior P t l s C G ε (singletonBand P t l a c ε)
  | higher (l' : Fin L) (a : Label P e) (c : ℝ) (hl : l < l')
      (hc : C - c + 2 * ε ≤ 2 * G) :
      Prior P t l s C G ε (singletonBand P t l' a c ε)
  | completion (l' : Fin L) (j : Fin J) (f : F) (s' : ℕ) (c : ℝ)
      (hl : l < l') (hs : s' ≤ k) (hc : C - c + 2 * ε ≤ 2 * G)
      (i : ℕ) (hi : i ∈ range (bands P t l' j f s' c ε).n) :
      Prior P t l s C G ε ((bands P t l' j f s' c ε).D i)

/-- The same candidate is used by all scalar rows. Each row selects
the pattern for each conjugate and applies one common leaf shift. -/
def assigned (P : F → TilingPlan k H R) (t : Slot P e L J → ℝ) (l : Fin L) (j : Fin J)
    (s : ℕ) (source : Y → Fin e → F) (shift : Y → ℝ) (ε : ℝ) (y : Y) (i : Fin e) :=
  bands P t l j (source y i) s (shift y) ε

theorem assigned_blank (l : Fin L) (j j' : Fin J) (source : Y → Fin e → F) (shift : Y → ℝ) :
    assigned P t l j 0 source shift ε = assigned P t l j' 0 source shift ε :=
  funext fun _ => funext fun _ => same_blank P t l j j' _ _ _

theorem Prior.lower {l l' : Fin L} {s' : ℕ} {D : Band}
    (h : Prior P t l s C G ε D) (hl : l' < l) : Prior P t l' s' C G ε D := by
  cases h with
  | same a c _ hc => exact .higher l a c hl hc
  | higher r a c hr hc => exact .higher r a c (hl.trans hr) hc
  | completion r j f b c hr hb hc i hi =>
    exact .completion r j f b c (hl.trans hr) hb hc i hi

/-- After adjoining the digits and flattening the marker list, every
occurrence has a valid origin for any completion at a lower level. -/
theorem prior_after {K X : Type} [Field K] [NumberField K] {A : Env X} [Fintype Y]
    {l l' : Fin L} {s' : ℕ} (j : Fin J) (source : Y → Fin e → F) (shift : Y → ℝ)
    (rows : Y → Row K X A) (v : FinPlace K) (σ : Fin e ≃ Gal(K/ℚ))
    (N : Y → Row K (X × Digits (completionRows rows v σ))
      (A.prod (tags (completionRows rows v σ))))
    (hl : l' < l) (hs : s ≤ k) (hc : ∀ y, C - shift y + 2 * ε ≤ 2 * G)
    (hold : ∀ y z, Prior P t l s C G ε ((rows y).old z).D) :
    let a := BandFamily.install (completionRows rows v σ) (assigned P t l j s source shift ε)
    ∀ y z, Prior P t l' s' C G ε ((updated a N y).old z).D := by
  intro a y
  exact ((a y).forall_flattened (fun m => Prior P t l' s' C G ε m.D)).mpr
    ⟨fun z => (hold y z).lower hl,
      fun i z hz => .completion l j (source y i) s (shift y) hl hs (hc y) z hz⟩

namespace Placed
variable [Fintype F] (Q : Placed P S W G ε B t)
    (l : Fin L) (j : Fin J) (source : Y → Fin e → F) (shift : Y → ℝ)

include Q j

/-- The same cutoff handles every candidate at the chosen level. -/
theorem completion_geometry {p ρ : ℝ} (hs : s ≤ k) (hp : 1 < p) (hR : R s = log p)
    (hshift : ∀ y, shift y ≤ C) (hamt : ∀ y i, amount P e s (source y i) ε ≤ ρ) :
    ∃ U : ℝ, 0 < U ∧
      (∀ j' y i, (assigned P t l j' s source shift ε y i).Good p ρ U) ∧
      (∀ D, Prior P t l s C G ε D → U * exp G ≤ D.lo) := by
  obtain ⟨U,hU,hb,hg,hl,hr⟩ := Q.separated hs hp hR l j C
  refine ⟨U,hU,fun j' y i => hb j' _ _ _ (hshift y) (hamt y i),?_⟩
  intro D hD
  cases hD with
  | same a c ha hc => exact hg a c ha hc
  | higher l' a c ha hc => exact hl l' a c ha hc
  | completion l' j' f s' c ha hs' hc i hi => exact hr l' j' f s' c ha hs' hc i hi

variable {K X : Type} [Field K] [NumberField K] [IsGalois ℚ K] {A : Env X}
    (rows : Y → Row K X A) (v : FinPlace K) (σ : Fin e ≃ Gal(K/ℚ)) {T : ℝ}

/-- The installed rows satisfy exactly the placement and charged-length
hypotheses of the normalized comparison. -/
theorem completionPlacement {ρ : ℝ} (hs : s ≤ k) (hR : R s = log (v.resPrime.val : ℝ))
    (hshift : ∀ y, shift y ≤ C) (hamt : ∀ y i, amount P e s (source y i) ε ≤ ρ)
    (hold : ∀ y z, Prior P t l s C G ε ((rows y).old z).D)
    (he : v.e = 1) (hf : v.f = 1) (hT : 0 ≤ T) (hcap : T ≤ exp (G/2) * R s) :
    let a := BandFamily.install (completionRows rows v σ) (assigned P t l j s source shift ε)
    ∃ U : ℝ, Placement a v T (U * exp G) U G ∧
      ∀ y i, ∑ z ∈ (a y).s i, addedLen a y i z ≤ log (v.resPrime.val : ℝ) + ρ := by
  have hp : 1 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  obtain ⟨U,hU,hb,hlo⟩ := Q.completion_geometry l j source shift hs hp hR hshift hamt
  rw [hR] at hcap
  exact ⟨U, completion_placement rows v σ _ (hb j) he hf (fun y z => hlo _ (hold y z))
    hU le_rfl hT hcap, BandFamily.hlen (completionRows rows v σ) _ (hb j)⟩

variable [Finite X] [Nonempty X] [Fintype Y] {m : ℝ} {D₁ D₂ : Polynomial ℝ}
    {Z : Type} {I : Sector} {tree : GateTree} {η : ℝ} {n : ℕ}
    {ta : TreeAngle tree η I} {idx : Z → LeafPath tree → Fin n → Y}

/-- The actual next alphabet and its enlarged marker list, with one
step at the chosen split prime. The input bounds apply to the original
scalar rows equipped with the completion's conjugate and residue data. -/
theorem completionStep {err : ℝ → ℝ} (hs : s ≤ k) (hR : R s = log (v.resPrime.val : ℝ))
    (hshift : ∀ y, shift y ≤ C) (hamt : ∀ y i, amount P e s (source y i) ε ≤ err G)
    (hold : ∀ y z, Prior P t l s C G ε ((rows y).old z).D)
    (he : v.e = 1) (hf : v.f = 1) (hT : 0 ≤ T) (hcap : T ≤ exp (G/2) * R s)
    (hsectors : ∀ j' b u, (rows (idx j' b u)).I = ta.leafSec b)
    (hsize : Controlled (completionRows rows v σ) v T m G D₁ D₂)
    (N : Y → Row K (X × Digits (completionRows rows v σ))
      (A.prod (tags (completionRows rows v σ)))) :
    let a := BandFamily.state (completionRows rows v σ) (assigned P t l j s source shift ε)
    Steps ta idx T m G D₁ D₂ err a (a.next N) {v.resPrime.val} 1 := by
  have hp : 1 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  obtain ⟨U,hU,hb,hlo⟩ := Q.completion_geometry l j source shift hs hp hR hshift hamt
  rw [hR] at hcap
  exact completion_step rows v σ _ (hb j) he hf (fun y z => hlo _ (hold y z))
    hU le_rfl hT hcap hsectors hsize N

end Placed
end TwoBand.Calibration.Period.Schedule
