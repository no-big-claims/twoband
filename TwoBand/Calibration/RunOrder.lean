import TwoBand.Calibration.ScheduleGap

/-!
For a chosen symbol, enumerate the unused runs in the construction
order. A run is indexed by a (leaf,embedding) pair and one positive
group. Each member is used exactly once, in decreasing frequency.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule
open Finset
open scoped Classical

variable {F : Type} {k e L J s : ℕ} {R : ℕ → ℝ} {H S W G ε B : ℝ}
    {P : F → TilingPlan k H R} {t : Slot P e L J → ℝ}

abbrev RunKey (F : Type) (k e : ℕ) := (F × Fin k) × Fin e

def label (P : F → TilingPlan k H R) (i : RunKey F k e) : Label P e :=
  ⟨i.1.1,⟨.inr (i.1.2.val,i.2),inr_mem_disjSum.mpr (mem_runParts.mpr i.1.2.isLt)⟩⟩

lemma label_injective (P : F → TilingPlan k H R) :
    Function.Injective (label P (e := e)) := by
  rintro ⟨⟨f,i⟩,j⟩ ⟨⟨g,i'⟩,j'⟩ h
  have he : f = g := congrArg Sigma.fst h
  subst g
  have h' : (i.val,j) = (i'.val,j') := by
    exact Sum.inr.inj (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2))
  obtain ⟨hi,hj⟩ := Prod.mk.inj h'
  rw [Fin.ext hi, hj]

variable [Fintype F]

def runSet (F : Type) [Fintype F] (k e s : ℕ) : Finset (RunKey F k e) :=
  (univ ×ˢ (univ.filter fun i : Fin k => s ≤ i.val)) ×ˢ univ

lemma key_mem (i : RunKey F k e) :
    i ∈ runSet F k e s ↔ s < group P (label P i) := by
  simp only [runSet,mem_product,mem_univ,mem_filter,true_and,and_true]
  exact Nat.lt_succ_iff.symm

lemma key_surj (a : Label P e) (h : s < group P a) :
    ∃ i ∈ runSet F k e s, label P i = a := by
  obtain ⟨f,⟨x|⟨g,j⟩,hx⟩⟩ := a
  · exact False.elim (Nat.not_lt_zero s h)
  · let i : RunKey F k e := ((f,⟨g,mem_runParts.mp (inr_mem_disjSum.mp hx)⟩),j)
    exact ⟨i,(key_mem (P := P) i).mpr h,rfl⟩

theorem run_count (F : Type) [Fintype F] (k e s : ℕ) :
    (runSet F k e s).card = Fintype.card F * (k-s) * e := by
  have hc : (univ.filter (fun i : Fin k => s ≤ i.val)).card = (Ico s k).card := by
    apply card_bij fun i _ => i.val
    · exact fun i h => mem_Ico.mpr ⟨(mem_filter.mp h).2,i.isLt⟩
    · exact fun _ _ _ _ h => Fin.ext h
    · intro a ha
      obtain ⟨h,h'⟩ := mem_Ico.mp ha
      exact ⟨⟨a,h'⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  rw [runSet,card_product,card_product,hc,Nat.card_Ico,card_univ,card_univ,Fintype.card_fin]

namespace Placed
variable (Q : Placed P S W G ε B t) (l : Fin L)

def rank (i : RunKey F k e) := Q.idx (l,.inr (label P i))

lemma rank_injective : Function.Injective (Q.rank l) := by
  intro i j h
  exact label_injective P (Sum.inr.inj (Prod.mk.inj (Q.idx.injective h)).2)

theorem run_order (s : ℕ) :
    ∃ xs : List (RunKey F k e), xs.Nodup ∧ xs.toFinset = runSet F k e s ∧
      xs.length = Fintype.card F * (k-s) * e ∧
      xs.Pairwise (fun i j => Q.rank l j < Q.rank l i) := by
  let : LinearOrder (RunKey F k e) := LinearOrder.lift' (Q.rank l) (Q.rank_injective l)
  let r : RunKey F k e → RunKey F k e → Prop := (· ≥ ·)
  let T := runSet F k e s
  have hn := T.sort_nodup r
  refine ⟨T.sort r,hn,?_,(length_sort _).trans (run_count _ _ _ _),?_⟩
  · ext a
    exact List.mem_toFinset.trans (mem_sort _)
  · have hne : (T.sort r).Pairwise (· ≠ ·) := hn
    exact ((T.pairwise_sort r).and hne).imp fun {i j} h =>
      lt_of_le_of_ne h.1 (fun h' => h.2 ((Q.rank_injective l) h'.symm))

end Placed
end TwoBand.Calibration.Period.Schedule
