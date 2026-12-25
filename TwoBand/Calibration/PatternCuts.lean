import TwoBand.Calibration.CutStrip

/-!
For each prescribed pattern, collapse its half-open intervals to points.
Subdividing the filler strip at those points makes every piece usable
without further cuts. Touching endpoints may coalesce.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period
open Finset
open scoped Classical

structure Pattern (H : ℝ) where
  starts : Finset ℝ
  len : ℝ → ℝ
  pos : ∀ a ∈ starts, 0 < len a
  bounds : ∀ a ∈ starts, 0 ≤ a ∧ a + len a ≤ H
  sep : ∀ a ∈ starts, ∀ b ∈ starts, a < b → a + len a ≤ b

namespace Pattern
variable {H : ℝ} (P : Pattern H)

def mass := ∑ a ∈ P.starts, P.len a

def left (x : ℝ) := P.starts.filter (· < x)

def beforeLen (x : ℝ) := ∑ a ∈ P.left x, P.len a

def shrink (x : ℝ) := x - P.beforeLen x

def expand (y : ℝ) :=
  y + ∑ a ∈ P.starts with P.shrink a ≤ y, P.len a

def gap (x : ℝ) := ∀ a ∈ P.starts, a < x → a + P.len a ≤ x

private lemma pack {s : Finset ℝ} {a b : ℝ} (hab : a ≤ b) (hs : s ⊆ P.starts)
    (h : ∀ u ∈ s, a ≤ u ∧ u + P.len u ≤ b) : ∑ u ∈ s, P.len u ≤ b - a := by
  induction s using Finset.induction_on_max generalizing b with
  | empty => simpa using sub_nonneg.mpr hab
  | insert x s hlt ih =>
    obtain ⟨hl,hu⟩ := h x (mem_insert_self _ _)
    have hsub : s ⊆ P.starts := (subset_insert _ _).trans hs
    have hh := ih hl hsub fun y hy =>
      ⟨(h y (mem_insert_of_mem hy)).1, P.sep y (hsub hy) x (hs (mem_insert_self _ _)) (hlt y hy)⟩
    rw [sum_insert (fun hx => lt_irrefl x (hlt x hx))]
    linarith

lemma before_nonneg (x : ℝ) : 0 ≤ P.beforeLen x :=
  sum_nonneg fun a ha => (P.pos a (mem_filter.mp ha).1).le

lemma shrink_nonneg {x : ℝ} (hx : 0 ≤ x) (hg : P.gap x) : 0 ≤ P.shrink x := by
  have he := P.pack hx (filter_subset (· < x) P.starts) fun u hu =>
    ⟨(P.bounds u (mem_filter.mp hu).1).1, hg u (mem_filter.mp hu).1 (mem_filter.mp hu).2⟩
  rw [sub_zero] at he
  exact sub_nonneg.mpr he

lemma cut_bounds {a : ℝ} (ha : a ∈ P.starts) : 0 ≤ P.shrink a ∧ P.shrink a < H := by
  refine ⟨P.shrink_nonneg (P.bounds _ ha).1 (fun b hb h => P.sep b hb a ha h),?_⟩
  exact (sub_le_self _ (P.before_nonneg _)).trans_lt
    ((lt_add_of_pos_right _ (P.pos _ ha)).trans_le (P.bounds _ ha).2)

private lemma shrink_mono {x y : ℝ} (h : x ≤ y) (hg : P.gap y) :
    P.shrink x ≤ P.shrink y := by
  have hh := P.pack h (s := (P.left y).filter (fun a => ¬a < x))
    ((filter_subset _ _).trans (filter_subset _ _)) (by
      intro a ha
      obtain ⟨ha,hx⟩ := mem_filter.mp ha
      obtain ⟨hm,hy⟩ := mem_filter.mp ha
      exact ⟨le_of_not_gt hx,hg a hm hy⟩)
  have he := sum_filter_add_sum_filter_not (P.left y) (· < x) P.len
  have hf : (P.left y).filter (· < x) = P.left x := by
    ext a
    simp only [left,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun ha => ⟨⟨ha.1,ha.2.trans_le h⟩,ha.2⟩⟩
  rw [hf] at he
  unfold shrink beforeLen
  linarith only [hh,he]

private lemma shrink_strict {x a : ℝ} (h : x < a) (ha : a ∈ P.starts)
    (hx : x ∉ P.starts) : P.shrink x < P.shrink a := by
  let s := P.starts.filter (x < ·)
  have hm : a ∈ s := mem_filter.mpr ⟨ha,h⟩
  let b := s.min' ⟨a,hm⟩
  have hb : b ∈ s := min'_mem _ _
  have hx' := (mem_filter.mp hb).2
  have he : P.left b = P.left x := by
    ext u
    simp only [left,mem_filter]
    refine ⟨fun hu => ⟨hu.1,?_⟩,fun hu => ⟨hu.1,hu.2.trans hx'⟩⟩
    exact lt_of_le_of_ne (le_of_not_gt fun h' =>
      hu.2.not_ge (min'_le s u (mem_filter.mpr ⟨hu.1,h'⟩))) (by rintro rfl; exact hx hu.1)
  refine lt_of_lt_of_le (b := P.shrink b) ?_
    (P.shrink_mono (min'_le s _ hm) (fun u hu h' => P.sep _ hu _ ha h'))
  unfold shrink beforeLen
  rw [he]
  exact sub_lt_sub_right hx' _

lemma expand_bounds {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ P.expand y ∧ P.expand y ≤ y + P.mass := by
  refine ⟨add_nonneg hy (sum_nonneg fun u hu => (P.pos _ (mem_filter.mp hu).1).le),?_⟩
  exact add_le_add_right (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun u hu _ => (P.pos u hu).le)) _

/-- In a gap the piece that contains the compressed coordinate restores
the original coordinate by a single translation. -/
theorem restore (C : Strip H) (hc : ∀ a ∈ P.starts, P.shrink a ∈ C.cuts)
    {x : ℝ} (hg : P.gap x) (hx : x ∉ P.starts) {d : ℝ}
    (hl : d ≤ P.shrink x) (hr : P.shrink x < C.edge d) :
    P.expand d ≤ x ∧ x < P.expand d + (C.edge d - d) := by
  have he : P.starts.filter (fun a => P.shrink a ≤ d) = P.left x := by
    ext a
    simp only [left,mem_filter]
    refine and_congr_right fun ha => ⟨fun h => ?_,fun h => ?_⟩
    · exact lt_of_le_of_ne (le_of_not_gt fun h' =>
        (P.shrink_strict h' ha hx).not_ge (h.trans hl)) (by rintro rfl; contradiction)
    · exact le_of_not_gt fun h' =>
        hr.not_ge ((C.edge_cut (hc _ ha) h').trans (P.shrink_mono h.le hg))
  unfold expand
  rw [he]
  unfold shrink beforeLen at hl hr
  constructor <;> linarith only [hl,hr]

lemma full {x : ℝ} (h : H ≤ x) : P.beforeLen x = P.mass := by
  have hl : P.left x = P.starts := filter_true_of_mem fun a ha =>
    (lt_add_of_pos_right a (P.pos _ ha)).trans_le ((P.bounds _ ha).2.trans h)
  rw [beforeLen,hl,mass]

theorem cover (C : Strip H) (hc : ∀ a ∈ P.starts, P.shrink a ∈ C.cuts)
    {x : ℝ} (hx : 0 ≤ x) (hu : x < H + P.mass) :
    (∃ a ∈ P.starts, a ≤ x ∧ x < a + P.len a) ∨
    (∃ d ∈ C.cuts, P.expand d ≤ x ∧ x < P.expand d + (C.edge d - d)) := by
  by_cases hm : ∃ a ∈ P.starts, a ≤ x ∧ x < a + P.len a
  · exact .inl hm
  have hg : P.gap x := fun a ha h => le_of_not_gt fun h' => hm ⟨a,ha,h.le,h'⟩
  have hn : x ∉ P.starts := fun h => hm ⟨x,h,le_rfl,lt_add_of_pos_right _ (P.pos _ h)⟩
  have hlt : P.shrink x < H := by
    rcases lt_or_ge x H with h|h
    · exact (sub_le_self _ (P.before_nonneg x)).trans_lt h
    · rw [shrink,P.full h]; linarith
  obtain ⟨d,hd,hl,hr⟩ := C.cover (P.shrink_nonneg hx hg) hlt
  exact .inr ⟨d,hd,P.restore C hc hg hn hl hr⟩

end Pattern
end TwoBand.Calibration.Period
