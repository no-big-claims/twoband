import TwoBand.Calibration.PatternCuts

/-!
Shared filler lengths for the symbols 0,…,k at a single (leaf,embedding).
R is the list of log periods. The blank symbol uses no prescribed bands.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period
open Finset
open scoped Classical

structure TilingPlan (k : ℕ) (H : ℝ) (R : ℕ → ℝ) where
  pat : ℕ → Pattern H
  blank : (pat 0).starts = ∅
  pos : 0 < H
  first : R 0 = H
  growth : ∀ i < k, R i - (pat i).mass < R (i+1) - (pat (i+1)).mass

namespace TilingPlan
variable {k : ℕ} {H : ℝ} {R : ℕ → ℝ} (P : TilingPlan k H R)

/-- Length left over after the prescribed intervals have been removed. -/
def free (s : ℕ) := R s - (P.pat s).mass

lemma free_zero : P.free 0 = H := by simp [free, P.first, Pattern.mass, P.blank]

lemma inc {s : ℕ} (hs : s ≤ k) : ∀ i < s, P.free i < P.free (i+1) :=
  fun i hi => P.growth i (hi.trans_le hs)

lemma base_le {s : ℕ} (hs : s ≤ k) : H ≤ P.free s := by
  induction s with
  | zero => exact P.free_zero.ge
  | succ s ih => exact (ih (Nat.le_of_succ_le hs)).trans (P.growth s hs).le

lemma period_eq (s : ℕ) : R s = P.free s + (P.pat s).mass := (sub_add_cancel _ _).symm

lemma mass_nonneg (s : ℕ) : 0 ≤ (P.pat s).mass :=
  sum_nonneg fun _ ha => ((P.pat s).pos _ ha).le

include P in
lemma period_le {s : ℕ} (hs : s ≤ k) : H ≤ R s := by
  rw [P.period_eq s]
  exact (P.base_le hs).trans (le_add_of_nonneg_right (P.mass_nonneg _))

/-- Union is taken in compressed coordinates, so a cut made for one
symbol never bisects a prescribed interval of another symbol. -/
def strip : Strip H where
  cuts := insert 0 ((range (k+1)).biUnion fun i =>
    (P.pat i).starts.image (P.pat i).shrink)
  zero := mem_insert_self _ _
  mem := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact ⟨le_rfl,P.pos⟩
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact (P.pat i).cut_bounds ha

lemma cut {s : ℕ} (hs : s ≤ k) : ∀ a ∈ (P.pat s).starts, (P.pat s).shrink a ∈ P.strip.cuts :=
  fun _ ha => mem_insert_of_mem (mem_biUnion.mpr
    ⟨s,mem_range.mpr (Nat.lt_succ_of_le hs),mem_image_of_mem _ ha⟩)

theorem cut_count : P.strip.cuts.card ≤ 1 + ∑ s ∈ range (k+1), (P.pat s).starts.card := by
  rw [add_comm]
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)) _)

/-- Lower bound independent of H once H exceeds all the cut locations
by δ. Only the distances between distinct fixed cut locations matter. -/
theorem piece_min {δ : ℝ}
    (hH : ∀ x ∈ P.strip.cuts, x + δ ≤ H)
    (hsep : ∀ x ∈ P.strip.cuts, ∀ y ∈ P.strip.cuts, x < y → x + δ ≤ y)
    {x : ℝ} (hx : x ∈ P.strip.cuts) : δ ≤ P.strip.edge x - x := by
  rw [le_sub_iff_add_le', add_comm]
  rcases P.strip.edge_mem x with h|h
  · rw [h]; linarith only [hH x hx]
  · linarith only [hsep _ hx _ h.1 h.2]

end TilingPlan
end TwoBand.Calibration.Period
