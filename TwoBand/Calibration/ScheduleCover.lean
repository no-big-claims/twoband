import TwoBand.Calibration.BandSchedule

/-!
Physical locations give actual period covers. A common upper cutoff
works for every candidate in one completion, before any packet chooses
a candidate. The same cutoff leaves room for the other groups above it.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {F : Type} {k e L J s : ℕ} {R : ℕ → ℝ} {H S W G ε B : ℝ}
    {P : F → TilingPlan k H R} {t : Slot P e L J → ℝ}

def used (P : F → TilingPlan k H R) (s : ℕ) : Fin J ⊕ Label P e → Prop :=
  Sum.elim (fun _ => True) (fun a => group P a ≤ s)

def amount (P : F → TilingPlan k H R) (e s : ℕ) (f : F) (ε : ℝ) :=
  ((P f).tiles e s).card * (2 * ε)

namespace Placed
variable [Fintype F] (Q : Placed P S W G ε B t)
include Q

lemma slot_span (hs : s ≤ k) (l : Fin L) (j : Fin J) (f : F)
    (i : Tile e) (hi : i ∈ (P f).tiles e s) :
    ∃ x, used P s x ∧ t (l,x) ≤ placedStart (t (l,.inl j)) (start P t l f) i ∧
      placedStart (t (l,.inl j)) (start P t l f) i + (P f).size s i ≤ t (l,x) + W := by
  cases i with
  | inl a =>
    obtain ⟨hl,hu⟩ := ((P f).pat s).bounds a (inl_mem_disjSum.mp hi)
    refine ⟨.inl j, trivial,le_add_of_nonneg_right hl,?_⟩
    change t (l,.inl j) + a + ((P f).pat s).len a ≤ _
    rw [add_assoc]
    exact add_le_add_right (hu.trans ((P f).period_le hs) |>.trans (Q.fit s hs)) _
  | inr i =>
    have h := inr_mem_disjSum.mp hi
    have hm := (P f).pieces_mono e hs h
    let a : Label P e := ⟨f,⟨i,hm⟩⟩
    have he : start P t l f i = t (l,.inr a) := dite_eq_left hm
    have hb := ((P f).piece_bounds Q.degree hs i h).2
    have hw := (le_add_of_nonneg_left hb.1).trans (hb.2.trans (Q.fit s hs))
    exact ⟨.inr a,((P f).active hm).mp h,he.ge,add_le_add he.le hw⟩

lemma candidate_phase (hs : s ≤ k) (l : Fin L) (j : Fin J) :
    ∃ z : ℤ, |t (l,.inl j) - z * R s| ≤ ε := by
  have hh := Q.slots.phases (l,.inl j) ⟨s,Nat.lt_succ_of_le hs⟩
  simpa only [phase, Sum.elim_inl, sub_zero, clocks] using hh

lemma filler_phase (hs : s ≤ k) (l : Fin L) (f : F)
    (i : Filler e) (hi : i ∈ (P f).pieces e s) :
    ∃ z : ℤ, |start P t l f i - (P f).target s i - z * R s| ≤ ε := by
  have hm := (P f).pieces_mono e hs hi
  rw [start,dite_eq_left hm]
  exact Q.slots.phases (l,.inr ⟨f,⟨i,hm⟩⟩) ⟨s,Nat.lt_succ_of_le hs⟩

lemma good {p : ℝ} (hs : s ≤ k) (hp : 1 < p) (hR : R s = log p)
    (l : Fin L) (j : Fin J) (f : F) (c : ℝ) {b : ℝ}
    (hb : ∀ x, used P s x → t (l,x) ≤ b) :
    (bands P t l j f s c ε).Good p (amount P e s f ε) (exp (b + W + c + ε)) := by
  apply (P f).completion_good Q.degree hs hp hR c Q.margin.le
    (Q.candidate_phase hs l j) (Q.filler_phase hs l f)
  intro i hi
  obtain ⟨x,hx,_,hu⟩ := Q.slot_span hs l j f i hi
  exact hu.trans (add_le_add_left (hb x hx) _)

/-- Uniform across all rows and candidates, with any larger rounding
allowance. This is the predicate used by the period comparison. -/
theorem cutoff {p : ℝ} (hs : s ≤ k) (hp : 1 < p) (hR : R s = log p)
    (l : Fin L) (j₀ : Fin J) (C : ℝ) :
    ∃ b : ℝ, b ≤ B ∧
      (∀ j f c ρ, c ≤ C → amount P e s f ε ≤ ρ →
        (bands P t l j f s c ε).Good p ρ (exp (b + W + C + ε))) ∧
      (∀ a, s < group P a → b + W + 3 * G ≤ t (l,.inr a)) ∧
      (∀ l' x, l < l' → b + W + 3 * G ≤ t (l',x)) := by
  let A := univ.filter (used P (J := J) (e := e) s)
  have ha : A.Nonempty := ⟨.inl j₀,mem_filter.mpr ⟨mem_univ _,trivial⟩⟩
  obtain ⟨x,hx,hmax⟩ := A.exists_max_image (fun x => t (l,x)) ha
  have hh : ∀ y, used P s y → t (l,y) ≤ t (l,x) :=
    fun y hy => hmax y (mem_filter.mpr ⟨mem_univ _,hy⟩)
  refine ⟨t (l,x),Q.slots.upper _,?_,?_,fun l' y h => Q.slots.gap _ _ (Q.order.level l l' x y h)⟩
  · intro j f c ρ hc hρ
    have h := Q.good hs hp hR l j f c hh
    exact ⟨h.cover,h.length.trans (add_le_add_right hρ _),fun i hi =>
      (h.upper _ hi).trans (exp_le_exp.mpr (by linarith only [hc]))⟩
  · intro a ha'
    refine Q.slots.gap _ _ ?_
    cases x with
    | inl j => exact Q.order.first l j a
    | inr y =>
      have hy : group P y ≤ s := (mem_filter.mp hx).2
      exact Q.order.groups l y a (hy.trans_lt ha')

/-- All the narrow bands in later levels are above this cutoff even
after applying their respective leaf shifts and enlargements. -/
theorem lower (hs : s ≤ k) (l : Fin L) (j : Fin J) (f : F) (c : ℝ)
    {b : ℝ} (hb : ∀ x, used P s x → b ≤ t (l,x)) :
    ∀ i ∈ range (bands P t l j f s c ε).n,
      exp (b + c - ε) ≤ ((bands P t l j f s c ε).D i).lo := by
  apply (BandFamily.forall_enc _ _ (fun D => exp (b + c - ε) ≤ D.lo)).mpr
  intro i hi
  obtain ⟨x,hx,hl,_⟩ := Q.slot_span hs l j f i hi
  rw [logBand_lo _ ((P f).sizes_pos Q.degree hs i hi) Q.margin.le,exp_le_exp]
  linarith only [hb x hx,hl]

end Placed
end TwoBand.Calibration.Period.Schedule
