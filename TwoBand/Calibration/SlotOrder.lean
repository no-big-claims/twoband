import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sum.Order

/-!
# Ordering candidates and common fillers across levels (§7.4)

The order here is increasing log frequency. Index levels in that order,
so construction in decreasing frequency visits them in reverse. A run
belongs to one level and one group and occupies a consecutive interval.
-/

set_option autoImplicit false

namespace TwoBand.Calibration.Period

/-- Order by an arbitrary linear key, breaking ties by any enumeration. -/
theorem order_slots_by {ι β : Type} [Fintype ι] [LinearOrder β] (key : ι → β) :
    ∃ f : ι ≃ Fin (Fintype.card ι), ∀ i j, key i < key j → f i < f j := by
  let e := Fintype.equivFin ι
  let g (i : ι) := toLex (key i, e i)
  have hg : Function.Injective g := fun _ _ h =>
    e.injective (congrArg Prod.snd (toLex.injective h))
  let : LinearOrder ι := LinearOrder.lift' g hg
  let f := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  refine ⟨f.toEquiv, fun i j h => f.strictMono ?_⟩
  change toLex (key i, e i) < toLex (key j, e j)
  exact Prod.Lex.toLex_lt_toLex.mpr (.inl h)

/-- Enumerate any finite set in order of increasing natural rank. -/
theorem order_slots {ι : Type} [Fintype ι] (rank : ι → ℕ) :
    ∃ f : ι ≃ Fin (Fintype.card ι), ∀ i j, rank i < rank j → f i < f j :=
  order_slots_by rank

/-- Each level contains the same candidate indices and filler labels. -/
abbrev LevelSlot (L J : ℕ) (A : Type) := Fin L × (Fin J ⊕ A)

/-- Simultaneous enumeration. Each level begins with candidates in order
and continues with fillers sorted by group, run and position in the run.
Equal keys are allowed, including an arbitrary number of identical pieces. -/
theorem level_order_slots (L J : ℕ) {A : Type} [Fintype A] (group run pos : A → ℕ) :
    ∃ f : LevelSlot L J A ≃ Fin (Fintype.card (LevelSlot L J A)),
      (∀ (l l' : Fin L) x y, l < l' → f (l,x) < f (l',y)) ∧
      (∀ l j a, f (l,.inl j) < f (l,.inr a)) ∧
      (∀ l (j j' : Fin J), j < j' → f (l,.inl j) < f (l,.inl j')) ∧
      (∀ l a b, group a < group b → f (l,.inr a) < f (l,.inr b)) ∧
      (∀ l a b, group a = group b → run a < run b → f (l,.inr a) < f (l,.inr b)) ∧
      (∀ l a b, group a = group b → run a = run b → pos a < pos b →
        f (l,.inr a) < f (l,.inr b)) := by
  let priority : Fin J ⊕ A → Fin J ⊕ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ)) :=
    Sum.elim Sum.inlₗ (fun a => Sum.inrₗ (toLex (group a, toLex (run a, pos a))))
  let key (s : LevelSlot L J A) := toLex (s.1, priority s.2)
  obtain ⟨f, hf⟩ := order_slots_by key
  have withinLevel (l : Fin L) (x y : Fin J ⊕ A) (h : priority x < priority y) :
      f (l,x) < f (l,y) :=
    hf _ _ (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,h⟩))
  have withinFillers (l : Fin L) (a b : A)
      (h : group a < group b ∨
        group a = group b ∧ (run a < run b ∨ run a = run b ∧ pos a < pos b)) :
      f (l,.inr a) < f (l,.inr b) := by
    refine withinLevel l _ _ (Sum.Lex.inr_lt_inr_iff.mpr (Prod.Lex.toLex_lt_toLex.mpr ?_))
    exact h.imp_right fun h' => ⟨h'.1, Prod.Lex.toLex_lt_toLex.mpr h'.2⟩
  exact ⟨f, fun _ _ _ _ h => hf _ _ (Prod.Lex.toLex_lt_toLex.mpr (.inl h)),
    fun l j a => withinLevel l _ _ (Sum.Lex.inl_lt_inr j _),
    fun l _ _ h => withinLevel l _ _ (Sum.Lex.inl_lt_inl_iff.mpr h),
    fun l a b h => withinFillers l a b (.inl h),
    fun l a b hg hr => withinFillers l a b (.inr ⟨hg,.inl hr⟩),
    fun l a b hg hr hp => withinFillers l a b (.inr ⟨hg,.inr ⟨hr,hp⟩⟩)⟩

/-- Every intervening index of a run belongs to that same run, even
when several other runs have the same size or contain repeated keys. -/
theorem run_consecutive {L J : ℕ} {A : Type} [Fintype A] {group run : A → ℕ}
    {f : LevelSlot L J A ≃ Fin (Fintype.card (LevelSlot L J A))}
    (hlevel : ∀ (l l' : Fin L) x y, l < l' → f (l,x) < f (l',y))
    (hfirst : ∀ l j a, f (l,.inl j) < f (l,.inr a))
    (hgroup : ∀ l a b, group a < group b → f (l,.inr a) < f (l,.inr b))
    (hrun : ∀ l a b, group a = group b → run a < run b → f (l,.inr a) < f (l,.inr b))
    {l : Fin L} {a b : A} (hg : group a = group b) (hr : run a = run b)
    {i : Fin (Fintype.card (LevelSlot L J A))}
    (hlo : f (l,.inr a) ≤ i) (hhi : i ≤ f (l,.inr b)) :
    ∃ c, group c = group a ∧ run c = run a ∧ f (l,.inr c) = i := by
  obtain ⟨⟨k,x⟩,rfl⟩ := f.surjective i
  have hk : k = l :=
    le_antisymm (le_of_not_gt fun h => (hlevel _ _ _ _ h).not_ge hhi)
      (le_of_not_gt fun h => (hlevel _ _ _ _ h).not_ge hlo)
  subst k
  rcases x with j | c
  · exact ((hfirst l j a).not_ge hlo).elim
  have hc : group c = group a :=
    le_antisymm (le_of_not_gt fun h => (hgroup l b c (hg ▸ h)).not_ge hhi)
      (le_of_not_gt fun h => (hgroup l c a h).not_ge hlo)
  refine ⟨c,hc,le_antisymm ?_ ?_,rfl⟩
  · exact le_of_not_gt fun h => (hrun l b c (hg.symm.trans hc.symm) (hr ▸ h)).not_ge hhi
  · exact le_of_not_gt fun h => (hrun l c a hc h).not_ge hlo

end TwoBand.Calibration.Period
