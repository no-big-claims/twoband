import TwoBand.Calibration.PlacedCompletion
import TwoBand.Calibration.RunRow
import TwoBand.Calibration.SplitRun

/-!
# Installing a scheduled singleton (§7.4)

Every marker already present lies either in a strictly higher filler
slot or in a completion at a higher level. This invariant passes through
the enlarged alphabet, both to the next singleton and to the completion.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule

open Real NumberField Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith

variable {F Y : Type} [Fintype F] {k e L J s : ℕ} {R : ℕ → ℝ} {H S W G ε B C c : ℝ}
    {P : F → TilingPlan k H R} {t : Slot P e L J → ℝ}
    {Q : Placed P S W G ε B t} {l l' : Fin L} {a a' : Label P e} {D : Band}

def ShiftOK (C G ε c : ℝ) : Prop := c ≤ C ∧ C - c + 2 * ε ≤ 2 * G

inductive BeforeSlot (Q : Placed P S W G ε B t) (l : Fin L) (a : Label P e) (C : ℝ) :
    Band → Prop
  | singleton (r : Fin L) (b : Label P e) (d : ℝ)
      (ho : Q.idx (l,.inr a) < Q.idx (r,.inr b)) (hd : ShiftOK C G ε d) :
      BeforeSlot Q l a C (singletonBand P t r b d ε)
  | completion (r : Fin L) (j : Fin J) (f : F) (s' : ℕ) (d : ℝ)
      (hr : l < r) (hs : s' ≤ k) (hd : ShiftOK C G ε d)
      (i : ℕ) (hi : i ∈ range (bands P t r j f s' d ε).n) :
      BeforeSlot Q l a C ((bands P t r j f s' d ε).D i)

theorem Placed.slot_level (ho : Q.idx (l,.inr a) < Q.idx (l',.inr a')) : l ≤ l' :=
  le_of_not_gt fun h => ho.not_ge (Q.order.level _ _ _ _ h).le

theorem Placed.slot_group (ho : Q.idx (l,.inr a) < Q.idx (l,.inr a')) :
    group P a ≤ group P a' :=
  le_of_not_gt fun h => ho.not_ge (Q.order.groups _ _ _ h).le

theorem BeforeSlot.lower (h : BeforeSlot Q l a C D)
    (ho : Q.idx (l',.inr a') < Q.idx (l,.inr a)) : BeforeSlot Q l' a' C D := by
  cases h with
  | singleton r b d hr hd => exact .singleton r b d (ho.trans hr) hd
  | completion r j f u d hr hs hd i hi =>
    exact .completion r j f u d ((Q.slot_level ho).trans_lt hr) hs hd i hi

/-- All higher filler slots of the same level belong to groups at
least as high as the current one. -/
theorem BeforeSlot.prior (h : BeforeSlot Q l a C D) (hs : s < group P a) :
    Prior P t l s C G ε D := by
  cases h with
  | singleton r b d hr hd =>
    rcases (Q.slot_level hr).eq_or_lt with rfl|h
    · exact .same b d (hs.trans_le (Q.slot_group hr)) hd.2
    · exact .higher r b d h hd.2
  | completion r j f u d hr hu hd i hi => exact .completion r j f u d hr hu hd.2 i hi

theorem BeforeSlot.gap (h : BeforeSlot Q l a C D) (hc : ShiftOK C G ε c) :
    (singletonBand P t l a c ε).hi * exp G ≤ D.lo := by
  cases h with
  | singleton r b d hr hd =>
    exact Q.between_runs l r a b hr (by linarith only [hc.1,hd.2])
  | completion r j f u d hr hu hd i hi =>
    have hgap (x : Fin J ⊕ Label P e) (_ : used P u x) :
        t (l,.inr a) + W + 3 * G ≤ t (r,x) :=
      Q.slots.gap _ _ (Q.order.level _ _ _ _ hr)
    refine le_trans ?_ (Q.lower hu r j f d hgap i hi)
    rw [singletonBand,logBand_hi _ (Q.span_bounds _).1 Q.margin.le,← exp_add,exp_le_exp]
    linarith only [hc.1,hd.2,(Q.span_bounds a).2]

namespace Placed
variable (Q : Placed P S W G ε B t) (l : Fin L) (a : Label P e) (c : ℝ)

include Q in
theorem run_geometry {p ρ : ℝ} (hp : 1 < p) (hl : span P a ≤ log p)
    (hh : log p ≤ span P a + 2 * ε) (hr : 2 * ε ≤ ρ) :
    Covers p (singletonBand P t l a c ε : Set ℝ) ∧
      (singletonBand P t l a c ε).len ≤ log p + ρ := by
  have ha := (Q.span_bounds a).1
  refine ⟨logBand_single _ hp Q.margin.le ha hh,?_⟩
  rw [singletonBand,logBand_len _ ha Q.margin.le]
  exact add_le_add hl hr

end Placed

variable {K X : Type} [Field K] [NumberField K] {A : Env X} [Fintype Y]

/-- Every new occurrence from the completion has a valid origin for the
first singleton in any lower level, including occurrences in blank rows. -/
theorem before_after_completion (j : Fin J) (source : Y → Fin e → F) (shift : Y → ℝ)
    (rows : Y → Row K X A) (v : FinPlace K) (σ : Fin e ≃ Gal(K/ℚ))
    (N : Y → Row K (X × Digits (completionRows rows v σ))
      (A.prod (tags (completionRows rows v σ))))
    (hl : l' < l) (hs : s ≤ k) (hc : ∀ y, ShiftOK C G ε (shift y))
    (hold : ∀ y z, BeforeSlot Q l' a C ((rows y).old z).D) :
    let b := BandFamily.install (completionRows rows v σ) (assigned P t l j s source shift ε)
    ∀ y z, BeforeSlot Q l' a C ((updated b N y).old z).D := by
  intro b y
  exact ((b y).forall_flattened (fun m => BeforeSlot Q l' a C m.D)).mpr
    ⟨hold y,fun i z hz => .completion l j (source y i) s (shift y) hl hs (hc y) z hz⟩

section
variable (rows : Y → Row K X A) (v : FinPlace K) (g : 𝓞 K ≃+* 𝓞 K)
    (gen : 𝓞 K) (mask : Y → Prop)
    (N : Y → Row K (X × Digits (runRows rows v g gen (singletonBand P t l a c ε) mask))
      (A.prod (tags (runRows rows v g gen (singletonBand P t l a c ε) mask))))

/-- All updated occurrences, including those on inactive rows, satisfy
the invariant for every lower slot. -/
theorem before_after_run (ho : Q.idx (l',.inr a') < Q.idx (l,.inr a))
    (hc : ShiftOK C G ε c) (hold : ∀ y z, BeforeSlot Q l a C ((rows y).old z).D) :
    let b := runRows rows v g gen (singletonBand P t l a c ε) mask
    ∀ y z, BeforeSlot Q l' a' C ((updated b N y).old z).D := by
  intro b y
  exact (runRow_forall_flattened (rows y) v g gen (singletonBand P t l a c ε)
    (mask y) (fun m => BeforeSlot Q l' a' C m.D)).mpr
      ⟨fun z => (hold y z).lower ho,fun _ => .singleton l a c ho hc⟩

/-- After the last singleton, the updated rows satisfy the old-marker
condition for the completion. -/
theorem prior_after_run (hs : s < group P a) (hc : ShiftOK C G ε c)
    (hold : ∀ y z, BeforeSlot Q l a C ((rows y).old z).D) :
    let b := runRows rows v g gen (singletonBand P t l a c ε) mask
    ∀ y z, Prior P t l s C G ε ((updated b N y).old z).D := by
  intro b y
  exact (runRow_forall_flattened (rows y) v g gen (singletonBand P t l a c ε)
    (mask y) (fun m => Prior P t l s C G ε m.D)).mpr
      ⟨fun z => (hold y z).prior hs,fun _ => .same a c hs hc.2⟩

end

namespace Placed
variable (Q : Placed P S W G ε B t) (l : Fin L) (a : Label P e) (c : ℝ)
    (rows : Y → Row K X A) (v : FinPlace K) (g : 𝓞 K ≃+* 𝓞 K)
    (gen : 𝓞 K) (mask : Y → Prop) {T : ℝ}
    [Finite X] [Nonempty X] {m : ℝ} {D₁ D₂ : Polynomial ℝ}
    {Z : Type} {I : Sector} {tree : GateTree} {η : ℝ} {n : ℕ}
    {ta : TreeAngle tree η I} {idx : Z → LeafPath tree → Fin n → Y}

/-- One step at the actual location of this label, with the earlier
markers certified by their slot order. -/
theorem runStep (action : LeafPath tree → Prop) {err : ℝ → ℝ}
    (hgen : v.asIdeal.comap g = Ideal.span {gen})
    (hl : span P a ≤ log (v.resPrime.val : ℝ)) (hh : log (v.resPrime.val : ℝ) ≤ span P a + 2 * ε)
    (hr : 2 * ε ≤ err G) (hc : ShiftOK C G ε c)
    (hold : ∀ y z, BeforeSlot Q l a C ((rows y).old z).D)
    (he : v.e = 1) (hf : v.f = 1) (hT : 0 ≤ T) (hcap : T ≤ exp (G/2) * log (v.resPrime.val : ℝ))
    (hsectors : ∀ j b u, (rows (idx j b u)).I = ta.leafSec b)
    (hmask : ∀ j b u, mask (idx j b u) ↔ action b)
    (hsize : Controlled (runRows rows v g gen (singletonBand P t l a c ε) mask) v T m G D₁ D₂)
    (N : Y → Row K (X × Digits (runRows rows v g gen (singletonBand P t l a c ε) mask))
      (A.prod (tags (runRows rows v g gen (singletonBand P t l a c ε) mask)))) :
    let b := runState rows v g gen (singletonBand P t l a c ε) mask
    Steps ta idx T m G D₁ D₂ err b (b.next N) {v.resPrime.val} 1 := by
  have hp : 1 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  obtain ⟨hcov,hlen⟩ := Q.run_geometry l a c hp hl hh hr
  exact run_step rows v g gen (singletonBand P t l a c ε) mask action hgen hcov hlen le_rfl
    he hf (fun y z => (hold y z).gap hc) (Band.hi_pos _) le_rfl hT hcap hsectors hmask hsize N

/-- At the i-th place of an actual conjugate run, the generator,
splitting and rational prime are supplied by the common run data. -/
theorem conjugateStep [IsGalois ℚ K] {q : SplitPrime K} {g : 𝓞 K ≃+* 𝓞 K}
    {σ : Fin e ≃ Gal(K/ℚ)} {C₀ : ℝ} (d : RunData q g σ C₀) (i : Fin e)
    (mask : Y → Prop) (action : LeafPath tree → Prop) {err : ℝ → ℝ}
    (hl : span P a ≤ q.lp) (hh : q.lp ≤ span P a + 2 * ε)
    (hr : 2 * ε ≤ err G) (hc : ShiftOK C G ε c)
    (hold : ∀ y z, BeforeSlot Q l a C ((rows y).old z).D)
    (hT : 0 ≤ T) (hcap : T ≤ exp (G/2) * q.lp)
    (hsectors : ∀ j b u, (rows (idx j b u)).I = ta.leafSec b)
    (hmask : ∀ j b u, mask (idx j b u) ↔ action b)
    (hsize : Controlled (runRows rows (q.place σ i) g (d.c i) (singletonBand P t l a c ε) mask)
      (q.place σ i) T m G D₁ D₂)
    (N : let r := runRows rows (q.place σ i) g (d.c i) (singletonBand P t l a c ε) mask
         Y → Row K (X × Digits r) (A.prod (tags r))) :
    let b := runState rows (q.place σ i) g (d.c i) (singletonBand P t l a c ε) mask
    Steps ta idx T m G D₁ D₂ err b (b.next N) {q.v.resPrime.val} 1 := by
  have heq : log ((q.place σ i).resPrime.val : ℝ) = q.lp := by rw [q.place_prime]; rfl
  have h := Q.runStep l a c rows (q.place σ i) g (d.c i) mask action (d.ideal i)
    (hl.trans_eq heq.symm) (heq.trans_le hh) hr hc hold (q.place_e σ i) (q.place_f σ i) hT
    (by rw [heq]; exact hcap) hsectors hmask hsize N
  simpa only [q.place_prime] using h

end Placed
end TwoBand.Calibration.Period.Schedule
