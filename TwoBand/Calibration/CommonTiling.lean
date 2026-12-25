import TwoBand.Calibration.CommonStrip
import TwoBand.Calibration.FillerRuns

/-!
For each symbol, restore the original pattern, the common strip and
the equal-piece runs up through the current symbol. The widths do not
depend on the requested symbol. No phase or covering hypothesis is used.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period
open Finset
open scoped Classical

abbrev Filler (e : ℕ) := ℝ ⊕ RunPart e
abbrev Tile (e : ℕ) := ℝ ⊕ Filler e

def groupNo {e : ℕ} : Filler e → ℕ := Sum.elim (fun _ => 0) (fun r => r.1 + 1)

namespace TilingPlan
variable {k e s : ℕ} {H : ℝ} {R : ℕ → ℝ} (P : TilingPlan k H R)

def pieces (e s : ℕ) : Finset (Filler e) := P.strip.cuts.disjSum (runParts e s)

def width : Filler e → ℝ :=
  Sum.elim (fun a => P.strip.edge a - a) (fun r => runWidth P.free e r.1)

def dest (s : ℕ) : Filler e → ℝ :=
  Sum.elim (P.pat s).expand (fun r => runStart P.free r + (P.pat s).mass)

def tiles (e s : ℕ) : Finset (Tile e) := (P.pat s).starts.disjSum (P.pieces e s)

def size (s : ℕ) : Tile e → ℝ := Sum.elim (P.pat s).len P.width

def ideal (s : ℕ) : Tile e → ℝ := Sum.elim id (P.dest s)

lemma pieces_mono (e : ℕ) {j : ℕ} (h : s ≤ j) : P.pieces e s ⊆ P.pieces e j :=
  disjSum_mono (Finset.Subset.refl _) (product_subset_product (range_mono h) (Finset.Subset.refl _))

lemma active {i : Filler e} (hi : i ∈ P.pieces e k) :
    i ∈ P.pieces e s ↔ groupNo i ≤ s := by
  cases i with
  | inl a => exact iff_of_true (inl_mem_disjSum.mpr (inl_mem_disjSum.mp hi)) (Nat.zero_le _)
  | inr r => rw [pieces,inr_mem_disjSum,mem_runParts]; rfl

theorem piece_count (e s : ℕ) : (P.pieces e s).card = P.strip.cuts.card + s * e := by
  rw [pieces,card_disjSum,run_card]

lemma piece_bounds (he : 0 < e) (hs : s ≤ k) :
    ∀ i ∈ P.pieces e s, 0 < P.width i ∧ 0 ≤ P.dest s i ∧ P.dest s i + P.width i ≤ R s := by
  intro i hi
  rw [P.period_eq s]
  cases i with
  | inl a =>
    have ha := inl_mem_disjSum.mp hi
    have hh := (P.pat s).expand_bounds (P.strip.mem _ ha).1
    exact ⟨sub_pos.mpr (P.strip.lt_edge ha),hh.1,by
      change (P.pat s).expand a + (P.strip.edge a - a) ≤ _
      linarith only [hh.2,P.strip.edge_le a,P.base_le hs]⟩
  | inr r =>
    obtain ⟨hp,hl,hu⟩ := run_bounds he (P.inc hs) r (inr_mem_disjSum.mp hi)
    refine ⟨hp,add_nonneg ((P.pos.le.trans_eq P.free_zero.symm).trans hl) (P.mass_nonneg _),?_⟩
    change runStart P.free r + _ + runWidth P.free e r.1 ≤ _
    linarith only [hu]

lemma sizes_pos (he : 0 < e) (hs : s ≤ k) : ∀ i ∈ P.tiles e s, 0 < P.size s i := by
  rintro (a|a) ha
  · exact (P.pat s).pos _ (inl_mem_disjSum.mp ha)
  · exact (P.piece_bounds he hs _ (inr_mem_disjSum.mp ha)).1

/-- Exact amount of nominal log length charged by the completion. -/
theorem total (he : 0 < e) (s : ℕ) : ∑ i ∈ P.tiles e s, P.size s i = R s := by
  rw [tiles,sum_disjSum,pieces,sum_disjSum]
  change (P.pat s).mass + ((∑ a ∈ P.strip.cuts, (P.strip.edge a - a)) +
    ∑ r ∈ runParts e s, runWidth P.free e r.1) = R s
  rw [P.strip.total,run_sum _ _ he,P.free_zero,P.period_eq s]
  ring

/-- Every point of the period is hit, including each internal endpoint. -/
theorem covers (he : 0 < e) (hs : s ≤ k) (x : ℝ) (hx : 0 ≤ x) (hu : x < R s) :
    ∃ i ∈ P.tiles e s, P.ideal s i ≤ x ∧ x < P.ideal s i + P.size s i := by
  rcases lt_or_ge x (H + (P.pat s).mass) with h|h
  · rcases (P.pat s).cover P.strip (P.cut hs) hx h with ⟨a,ha,ha'⟩|⟨a,ha,ha'⟩
    · exact ⟨.inl a,inl_mem_disjSum.mpr ha,ha'⟩
    · exact ⟨.inr (.inl a),inr_mem_disjSum.mpr (inl_mem_disjSum.mpr ha),ha'⟩
  · have hl : P.free 0 ≤ x - (P.pat s).mass := by rw [P.free_zero]; linarith only [h]
    have hr : x - (P.pat s).mass < P.free s := by unfold free; linarith only [hu]
    obtain ⟨r,hr',hl',hu'⟩ := run_cover he (P.inc hs) hl hr
    refine ⟨.inr (.inr r),inr_mem_disjSum.mpr (inr_mem_disjSum.mpr hr'),?_⟩
    change runStart P.free r + (P.pat s).mass ≤ x ∧
      x < runStart P.free r + (P.pat s).mass + runWidth P.free e r.1
    constructor <;> linarith only [hl',hu']

end TilingPlan
end TwoBand.Calibration.Period
