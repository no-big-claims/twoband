import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The common subdivision in §7.4. Logarithmic coordinates, half-open intervals.
The set of left endpoints includes zero. Its last piece ends at H.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period
open Finset
open scoped Classical

structure Strip (H : ℝ) where
  cuts : Finset ℝ
  zero : 0 ∈ cuts
  mem : ∀ a ∈ cuts, 0 ≤ a ∧ a < H

namespace Strip
variable {H : ℝ} (C : Strip H)

private def later (a : ℝ) := insert H (C.cuts.filter (a < ·))

/-- The extra right endpoint makes the definition total. -/
def edge (a : ℝ) : ℝ := (C.later a).min' ⟨H, mem_insert_self _ _⟩

lemma edge_mem (a : ℝ) : C.edge a = H ∨ C.edge a ∈ C.cuts ∧ a < C.edge a :=
  mem_insert.mp (show C.edge a ∈ C.later a from min'_mem _ _) |>.imp_right mem_filter.mp

lemma edge_le (a : ℝ) : C.edge a ≤ H :=
  min'_le (C.later a) H (mem_insert_self _ _)

lemma edge_cut {a b : ℝ} (hb : b ∈ C.cuts) (h : a < b) : C.edge a ≤ b :=
  min'_le (C.later a) b (mem_insert_of_mem (mem_filter.mpr ⟨hb,h⟩))

lemma lt_edge {a : ℝ} (ha : a ∈ C.cuts) : a < C.edge a := by
  rcases C.edge_mem a with h|h
  · exact (C.mem a ha).2.trans_eq h.symm
  · exact h.2

private lemma prev {b : ℝ} (hb : 0 < b) (hu : b ≤ H) :
    ∃ a ∈ C.cuts, C.edge a = b ∨ (a < b ∧ b < C.edge a) := by
  obtain ⟨a,ha,hmax⟩ := exists_max_image (C.cuts.filter (· < b)) id
    ⟨0,mem_filter.mpr ⟨C.zero,hb⟩⟩
  obtain ⟨hm,hlt⟩ := mem_filter.mp ha
  have he : b ≤ C.edge a := by
    rcases C.edge_mem a with h|⟨h,h'⟩
    · exact hu.trans_eq h.symm
    · exact le_of_not_gt fun hlt' => h'.not_ge (hmax _ (mem_filter.mpr ⟨h,hlt'⟩))
  exact ⟨a,hm,he.eq_or_lt.imp Eq.symm fun h => ⟨hlt,h⟩⟩

theorem cover {x : ℝ} (hx : 0 ≤ x) (h : x < H) :
    ∃ a ∈ C.cuts, a ≤ x ∧ x < C.edge a := by
  by_cases hm : x ∈ C.cuts
  · exact ⟨x,hm,le_rfl,C.lt_edge hm⟩
  obtain ⟨a,ha,he|he⟩ := C.prev (hx.lt_of_ne (by rintro rfl; exact hm C.zero)) h.le
  · rcases C.edge_mem a with h'|h'
    · exact False.elim (h.ne (he.symm.trans h'))
    · exact False.elim (hm (he ▸ h'.1))
  · exact ⟨a,ha,he.1.le,he.2⟩

theorem total : ∑ a ∈ C.cuts, (C.edge a - a) = H := by
  have hH : H ∉ C.cuts := fun h => lt_irrefl H (C.mem H h).2
  have hsum : ∑ a ∈ C.cuts, C.edge a = ∑ b ∈ insert H (C.cuts.erase 0), b := by
    apply sum_bij fun a _ => C.edge a
    · intro a ha
      rcases C.edge_mem a with h|h
      · exact mem_insert.mpr (.inl h)
      · exact mem_insert.mpr (.inr (mem_erase.mpr
          ⟨((C.mem a ha).1.trans_lt h.2).ne',h.1⟩))
    · intro a ha b hb he
      rcases lt_trichotomy a b with h|h|h
      · exact False.elim ((C.lt_edge hb).not_ge (he ▸ C.edge_cut hb h))
      · exact h
      · exact False.elim ((C.lt_edge ha).not_ge (he.symm ▸ C.edge_cut ha h))
    · intro b hb
      have h : 0 < b ∧ b ≤ H ∧ (b = H ∨ b ∈ C.cuts) := by
        rcases mem_insert.mp hb with rfl|h
        · exact ⟨(C.mem 0 C.zero).2,le_rfl,.inl rfl⟩
        obtain ⟨h0,hb⟩ := mem_erase.mp h
        exact ⟨(C.mem b hb).1.lt_of_ne h0.symm,(C.mem b hb).2.le,.inr hb⟩
      obtain ⟨a,ha,h'|h'⟩ := C.prev h.1 h.2.1
      · exact ⟨a,ha,h'⟩
      · rcases h.2.2 with rfl|hm
        · exact False.elim (h'.2.not_ge (C.edge_le a))
        · exact False.elim (h'.2.not_ge (C.edge_cut hm h'.1))
    · exact fun _ _ => rfl
  rw [sum_sub_distrib,hsum,sum_insert (fun h => hH (mem_of_mem_erase h))]
  have hh := add_sum_erase C.cuts id C.zero
  simp only [id_eq,zero_add] at hh
  rw [hh,add_sub_cancel_right]

end Strip
end TwoBand.Calibration.Period
