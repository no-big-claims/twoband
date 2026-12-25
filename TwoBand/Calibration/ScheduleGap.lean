import TwoBand.Calibration.ScheduleCover

/-!
Between completion and a remaining run, between two singleton steps,
and across consecutive levels, the enlarged leaf bands still admit the
gap required by Placement. Each inactive slot is charged exactly once.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {F : Type} {k e L J s : ℕ} {R : ℕ → ℝ} {H S W G ε B : ℝ}
    {P : F → TilingPlan k H R} {t : Slot P e L J → ℝ}

def span (P : F → TilingPlan k H R) (a : Label P e) := (P a.1).width a.2.val

def singletonBand (P : F → TilingPlan k H R) (t : Slot P e L J → ℝ)
    (l : Fin L) (a : Label P e) (c ε : ℝ) :=
  logBand (t (l,.inr a) + c) (span P a) ε

def remaining (P : F → TilingPlan k H R) (e s : ℕ) (f : F) :=
  (P f).pieces e k \ (P f).pieces e s

/-- All pieces outside the completion are entire runs. -/
theorem mem_remaining (f : F) (i : Filler e) :
    i ∈ remaining P e s f ↔ ∃ r : RunPart e, i = .inr r ∧ s ≤ r.1 ∧ r.1 < k := by
  cases i <;> simp [remaining,TilingPlan.pieces,mem_runParts,and_comm]

theorem remaining_count (hs : s ≤ k) (f : F) :
    (remaining P e s f).card = (k - s) * e := by
  rw [remaining,card_sdiff_of_subset ((P f).pieces_mono e hs),
    (P f).piece_count,(P f).piece_count,Nat.add_sub_add_left,Nat.sub_mul]

theorem split_pieces (hs : s ≤ k) (f : F) :
    Disjoint ((P f).pieces e s) (remaining P e s f) ∧
    (P f).pieces e s ∪ remaining P e s f = (P f).pieces e k :=
  ⟨disjoint_sdiff_self_right,union_sdiff_of_subset ((P f).pieces_mono e hs)⟩

namespace Placed
variable [Fintype F] (Q : Placed P S W G ε B t)
include Q

lemma span_bounds (a : Label P e) : 0 < span P a ∧ span P a ≤ W := by
  obtain ⟨hp,hl,hu⟩ := (P a.1).piece_bounds Q.degree le_rfl _ a.2.property
  exact ⟨hp,(le_add_of_nonneg_left hl).trans (hu.trans (Q.fit _ le_rfl))⟩

/-- Only the length enters the condition for the one prime used by
all e pieces of a remaining run. -/
lemma run_good (l : Fin L) (a : Label P e) (c : ℝ) {p : ℝ} (hp : 1 < p)
    (hl : span P a ≤ log p) (hu : log p ≤ span P a + 2 * ε) :
    (alone (t (l,.inr a)) (span P a) c ε).Good p (2 * ε)
      (exp (t (l,.inr a) + span P a + c + ε)) :=
  alone_good _ _ hp Q.margin.le (Q.span_bounds _).1 hl hu

lemma between_runs (l l' : Fin L) (a a' : Label P e) {c c' : ℝ}
    (ho : Q.idx (l,.inr a) < Q.idx (l',.inr a')) (h : c - c' + 2 * ε ≤ 2 * G) :
    (singletonBand P t l a c ε).hi * exp G ≤ (singletonBand P t l' a' c' ε).lo := by
  apply logBand_gap (Q.span_bounds _).1 (Q.span_bounds _).1 Q.margin.le
  linarith only [Q.slots.gap _ _ ho,(Q.span_bounds a).2,h]

/-- Every intervening slot in a positive group belongs to the same pair
and the same group. Thus no step of another run has to be interleaved. -/
lemma together {l : Fin L} {a b : Label P e} (hg : group P a = group P b)
    (hr : a.1 = b.1) {i : Fin (Fintype.card (Slot P e L J))}
    (hl : Q.idx (l,.inr a) ≤ i) (hu : i ≤ Q.idx (l,.inr b)) :
    ∃ c, group P c = group P a ∧ c.1 = a.1 ∧ Q.idx (l,.inr c) = i := by
  obtain ⟨c,hc,he,hi⟩ := run_consecutive Q.order.level Q.order.first Q.order.groups
    Q.order.runs hg (show run P a = run P b by simp only [run,hr]) hl hu
  exact ⟨c,hc,(Fintype.equivFin F).injective (Fin.ext he),hi⟩

/-- For the old-marker hypothesis, everything built ahead of this
completion is above M, while the new bands stop at U with U exp G ≤ M. -/
theorem separated {p : ℝ} (hs : s ≤ k) (hp : 1 < p) (hR : R s = log p)
    (l : Fin L) (j₀ : Fin J) (C : ℝ) :
    ∃ U : ℝ, 0 < U ∧
      (∀ j f c ρ, c ≤ C → amount P e s f ε ≤ ρ → (bands P t l j f s c ε).Good p ρ U) ∧
      (∀ a c, s < group P a → C - c + 2 * ε ≤ 2 * G →
        U * exp G ≤ (singletonBand P t l a c ε).lo) ∧
      (∀ l' a c, l < l' → C - c + 2 * ε ≤ 2 * G →
        U * exp G ≤ (singletonBand P t l' a c ε).lo) ∧
      (∀ l' j f s' c, l < l' → s' ≤ k → C - c + 2 * ε ≤ 2 * G →
        ∀ i ∈ range (bands P t l' j f s' c ε).n,
          U * exp G ≤ ((bands P t l' j f s' c ε).D i).lo) := by
  obtain ⟨b,_,hgood,hgroup,hlevel⟩ := Q.cutoff hs hp hR l j₀ C
  have lane (l' : Fin L) (a : Label P e) (c : ℝ)
      (hg : b + W + 3 * G ≤ t (l',.inr a)) (hc : C - c + 2 * ε ≤ 2 * G) :
      exp (b + W + C + ε) * exp G ≤ (singletonBand P t l' a c ε).lo := by
    rw [singletonBand,logBand_lo _ (Q.span_bounds _).1 Q.margin.le,← exp_add,exp_le_exp]
    linarith only [hg,hc]
  refine ⟨_,exp_pos _,hgood,fun a c h => lane l a c (hgroup a h),
    fun l' a c h => lane l' a c (hlevel l' _ h),?_⟩
  intro l' j f s' c hl hs' hc i hi
  refine le_trans ?_ (Q.lower hs' l' j f c (fun x _ => hlevel l' x hl) i hi)
  rw [← exp_add,exp_le_exp]
  linarith only [hc]

end Placed
end TwoBand.Calibration.Period.Schedule
