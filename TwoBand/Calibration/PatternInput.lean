import TwoBand.Calibration.CommonStrip
import OAI.NumberTheory.Beal.Band

/-!
# Translating the prescribed bands for the common tiling

We take logarithms after one common dilation, preserving each interval,
its length and its label. Disjointness is needed only within one pattern.
The shift and a sufficient lower bound for the first period are chosen
before the periods, simultaneously across all symbols and places.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.PatternInput
open Finset Real OAI.NumberTheory.Beal
open scoped Classical

def Apart (s : Finset Band) : Prop :=
  (s : Set Band).PairwiseDisjoint (fun D => (D : Set ℝ))

def Inside (s : Finset Band) (θ H : ℝ) : Prop :=
  ∀ D ∈ s, 0 ≤ θ + log D.lo ∧ θ + log D.hi ≤ H

section
variable (s : Finset Band) (θ : ℝ) {H : ℝ} (hd : Apart s) (hb : Inside s θ H)

theorem inj (hd : Apart s) :
    Set.InjOn (fun D : Band => θ + log D.lo) (s : Set Band) := by
  intro D hD E hE he
  have heq : D.lo = E.lo := log_injOn_pos D.pos E.pos (add_left_cancel he)
  by_contra hne
  exact Set.disjoint_left.mp (hd hD hE hne) D.lo_mem (heq.symm ▸ E.lo_mem)

def pat : Pattern H where
  starts := s.image (fun D => θ + log D.lo)
  len := fun a => (Function.invFunOn (fun D : Band => θ + log D.lo) (s : Set Band) a).len
  pos := fun _ _ => Band.len_pos _
  bounds := by
    intro a ha
    obtain ⟨D,hD,rfl⟩ := mem_image.mp ha
    rw [(inj s θ hd).leftInvOn_invFunOn hD, Band.len_eq]
    exact ⟨(hb D hD).1, by linarith only [(hb D hD).2]⟩
  sep := by
    intro a ha b hb' hlt
    obtain ⟨D,hD,rfl⟩ := mem_image.mp ha
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hb'
    have h : D.lo < E.lo := (log_lt_log_iff D.pos E.pos).mp (lt_of_add_lt_add_left hlt)
    have hne : D ≠ E := fun he => h.ne (congrArg Band.lo he)
    have hle : D.hi ≤ E.lo := le_of_not_gt fun hh =>
      Set.disjoint_left.mp (hd hD hE hne) (show E.lo ∈ D from ⟨h.le,hh⟩) E.lo_mem
    rw [(inj s θ hd).leftInvOn_invFunOn hD, Band.len_eq]
    linarith only [log_le_log D.hi_pos hle]

theorem pat_starts :
    (pat s θ hd hb).starts = s.image (fun D => θ + log D.lo) := rfl

theorem pat_len {D : Band} (hD : D ∈ s) : (pat s θ hd hb).len (θ + log D.lo) = D.len :=
  congrArg Band.len ((inj s θ hd).leftInvOn_invFunOn hD)

theorem pat_card : (pat s θ hd hb).starts.card = s.card :=
  card_image_of_injOn (inj s θ hd)

theorem pat_mass : (pat s θ hd hb).mass = ∑ D ∈ s, D.len := by
  rw [Pattern.mass, pat_starts, sum_image (inj s θ hd)]
  exact sum_congr rfl fun _ hD => pat_len s θ hd hb hD

theorem pat_blank (h : s = ∅) : (pat s θ hd hb).starts = ∅ := by
  rw [pat_starts, h, image_empty]

/-- At every candidate translation the two reconstructed endpoints are
exactly those of the original band scaled by exp (t + θ). -/
theorem pat_scale {D : Band} (hD : D ∈ s) (t : ℝ) :
    exp (t + (θ + log D.lo)) = (D.scale (exp (t + θ)) (exp_pos _)).lo ∧
    exp (t + (θ + log D.lo) + (pat s θ hd hb).len (θ + log D.lo)) =
      (D.scale (exp (t + θ)) (exp_pos _)).hi := by
  rw [pat_len s θ hd hb hD, D.len_eq, Band.lo_scale, Band.hi_scale,
    show t + (θ + log D.lo) + (log D.hi - log D.lo) = (t + θ) + log D.hi by ring,
    ← add_assoc, exp_add (t + θ) (log D.hi), exp_add (t + θ) (log D.lo),
    exp_log D.pos, exp_log D.hi_pos]
  exact ⟨rfl,rfl⟩

end

/-- The extra unit of slack ensures that all prescribed intervals, and
the translated origin, fit in the interior for any sufficiently large H. -/
theorem common_strict (s : Finset Band) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < C ∧ ∀ D ∈ s, 0 < θ + log D.lo ∧ θ + log D.hi < C := by
  obtain ⟨A,hA⟩ := (s.image (fun D => -log D.lo)).exists_le
  obtain ⟨B,hB⟩ := (s.image (fun D => log D.hi)).exists_le
  obtain ⟨θ,hθ⟩ := exists_gt (max 0 A)
  obtain ⟨C,hC⟩ := exists_gt (max θ (θ + B))
  refine ⟨θ,C,(max_lt_iff.mp hθ).1,(max_lt_iff.mp hC).1,?_⟩
  intro D hD
  have hlo : - log D.lo ≤ A := hA _ (mem_image_of_mem _ hD)
  have hhi : log D.hi ≤ B := hB _ (mem_image_of_mem _ hD)
  constructor <;> linarith only [hlo,hhi,(max_lt_iff.mp hθ).2,(max_lt_iff.mp hC).2]

theorem common (s : Finset Band) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < C ∧ ∀ H ≥ C, Inside s θ H := by
  obtain ⟨θ,C,hθ,hC,h⟩ := common_strict s
  exact ⟨θ,C,hθ,hC,fun _ hH D hD => ⟨(h D hD).1.le,(h D hD).2.le.trans hH⟩⟩

theorem common_family {ι : Type} (t : Finset ι) (s : ι → Finset Band) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < C ∧ ∀ H ≥ C, ∀ i ∈ t, Inside (s i) θ H := by
  obtain ⟨θ,C,hθ,hC,h⟩ := common (t.biUnion s)
  exact ⟨θ,C,hθ,hC,fun H hH i hi D hD => h H hH D (mem_biUnion.mpr ⟨i,hi,hD⟩)⟩

def plan (s : ℕ → Finset Band) (θ : ℝ) {k : ℕ} {H : ℝ} {R : ℕ → ℝ}
    (hd : ∀ i, Apart (s i)) (hb : ∀ i, Inside (s i) θ H)
    (h0 : s 0 = ∅) (hH : 0 < H) (hfirst : R 0 = H)
    (hg : ∀ i < k, R i + (∑ D ∈ s (i+1), D.len) < R (i+1)) :
    TilingPlan k H R where
  pat i := pat (s i) θ (hd i) (hb i)
  blank := pat_blank _ _ _ _ h0
  pos := hH
  first := hfirst
  growth := by
    intro i hi
    rw [pat_mass,pat_mass]
    have hn : 0 ≤ ∑ D ∈ s i, D.len := sum_nonneg fun D _ => D.len_pos.le
    linarith only [hn,hg i hi]

/-- Uniform input for all places and symbols through k. The same shift
and threshold work for every later choice of the log periods. The data
at unused symbols are unrestricted. -/
theorem uniform {ι : Type} [Fintype ι] (k : ℕ) (s : ι → ℕ → Finset Band)
    (hd : ∀ l i, i ≤ k → Apart (s l i)) (h0 : ∀ l, s l 0 = ∅) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < C ∧ (∀ l i, i ≤ k → Inside (s l i) θ C) ∧
      ∀ R : ℕ → ℝ, C ≤ R 0 → (∀ i < k, R i + C < R (i+1)) →
      ∃ P : ι → TilingPlan k (R 0) R, ∀ l i, i ≤ k →
        ((P l).pat i).starts = (s l i).image (fun D => θ + log D.lo) ∧
        (∀ D ∈ s l i, ((P l).pat i).len (θ + log D.lo) = D.len) ∧
        ((P l).pat i).starts.card = (s l i).card ∧
        ((P l).pat i).mass = ∑ D ∈ s l i, D.len := by
  let t : Finset (ι × ℕ) := univ ×ˢ range (k+1)
  have ht (l : ι) {i : ℕ} (hi : i ≤ k) : (l,i) ∈ t :=
    mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le hi)⟩
  obtain ⟨θ,A,hθ,hA,ha⟩ := common_family t (fun p => s p.1 p.2)
  obtain ⟨B,hB⟩ := (t.image (fun p => ∑ D ∈ s p.1 p.2, D.len)).exists_le
  let C := max A B
  have hc : θ < C := hA.trans_le (le_max_left _ _)
  refine ⟨θ,C,hθ,hc,fun l i hi => ha C (le_max_left _ _) (l,i) (ht l hi),?_⟩
  intro R hR hg
  let z (l : ι) (i : ℕ) := if i ≤ k then s l i else ∅
  have hz (l : ι) {i : ℕ} (hi : i ≤ k) : z l i = s l i := ite_eq_left hi
  have hd' (l : ι) (i : ℕ) : Apart (z l i) := by
    by_cases hi : i ≤ k
    · rw [hz l hi]
      exact hd l i hi
    · simp [z,hi,Apart]
  have hb (l : ι) (i : ℕ) : Inside (z l i) θ (R 0) := by
    by_cases hi : i ≤ k
    · rw [hz l hi]
      exact ha (R 0) ((le_max_left _ _).trans hR) (l,i) (ht l hi)
    · simp [z,hi,Inside]
  have hblank (l : ι) : z l 0 = ∅ := (hz l (Nat.zero_le k)).trans (h0 l)
  have hg' (l : ι) (i : ℕ) (hi : i < k) : R i + (∑ D ∈ z l (i+1), D.len) < R (i+1) := by
    rw [hz l hi]
    have h : (∑ D ∈ s l (i+1), D.len) ≤ B := hB _ (mem_image_of_mem _ (ht l hi))
    exact (add_le_add_right (h.trans (le_max_right _ _)) _).trans_lt (hg i hi)
  have hH := (hθ.trans hc).trans_le hR
  refine ⟨fun l => plan (z l) θ (hd' l) (hb l) (hblank l) hH rfl (hg' l),?_⟩
  intro l i hi
  change (pat _ _ (hd' l i) (hb l i)).starts = _ ∧ _
  rw [← hz l hi]
  exact ⟨rfl,fun _ hD => pat_len _ _ (hd' l i) (hb l i) hD,
    pat_card _ _ (hd' l i) (hb l i),pat_mass _ _ (hd' l i) (hb l i)⟩

end TwoBand.Calibration.Period.PatternInput
