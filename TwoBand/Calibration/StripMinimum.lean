import TwoBand.Calibration.CommonStrip

/-!
For fixed prescribed patterns the cuts are independent of every period.
The minimum of the positive spacings and one works uniformly for the
whole family once the right endpoints lie sufficiently far out.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period
open Finset
open scoped Classical

/-- A common positive lower bound for all pieces from finitely many
fixed sets of cuts, allowing the last endpoint to vary. -/
theorem strip_minimum {F : Type} [Fintype F] (cuts : F → Finset ℝ) (C : ℝ)
    (hb : ∀ f a, a ∈ cuts f → a ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {H : ℝ}, C + 1 ≤ H → ∀ f, ∀ D : Strip H,
      D.cuts = cuts f → ∀ a ∈ D.cuts, δ ≤ D.edge a - a := by
  let s := univ.biUnion cuts
  let distances := (s ×ˢ s).image fun pair => pair.2 - pair.1
  let gaps := insert 1 (distances.filter (0 < ·))
  have hone : (1 : ℝ) ∈ gaps := mem_insert_self _ _
  have hn : gaps.Nonempty := ⟨1,hone⟩
  refine ⟨gaps.min' hn, ?_, ?_⟩
  · rcases mem_insert.mp (min'_mem _ hn) with h|h
    · exact h.symm ▸ zero_lt_one
    · exact (mem_filter.mp h).2
  intro H hH f D he a ha
  have hs : D.cuts ⊆ s := fun b h => mem_biUnion.mpr ⟨f,mem_univ _,he ▸ h⟩
  rcases D.edge_mem a with h|⟨h,hlt⟩
  · exact (min'_le _ _ hone).trans (by linarith only [h,hH,hb f a (he ▸ ha)])
  · apply min'_le
    exact mem_insert_of_mem (mem_filter.mpr
      ⟨mem_image.mpr ⟨(a,D.edge a),mem_product.mpr ⟨hs ha,hs h⟩,rfl⟩,sub_pos.mpr hlt⟩)

/-- The compressed cuts depend only on the starts and the lengths of
the prescribed intervals, even when the period and strip length change. -/
theorem same_cuts {k : ℕ} {H H' : ℝ} {R R' : ℕ → ℝ}
    (P : TilingPlan k H R) (Q : TilingPlan k H' R')
    (hs : ∀ i ≤ k, (P.pat i).starts = (Q.pat i).starts)
    (hl : ∀ i ≤ k, ∀ a ∈ (P.pat i).starts, (P.pat i).len a = (Q.pat i).len a) :
    P.strip.cuts = Q.strip.cuts := by
  unfold TilingPlan.strip
  apply congrArg (insert (0 : ℝ))
  refine biUnion_congr rfl ?_
  intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [← hs i h]
  apply image_congr
  intro a _
  unfold Pattern.shrink Pattern.beforeLen Pattern.left
  rw [← hs i h]
  exact congrArg (a - ·) (sum_congr rfl fun b hb => hl i h b (mem_filter.mp hb).1)

end TwoBand.Calibration.Period
