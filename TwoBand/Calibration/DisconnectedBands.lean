import TwoBand.Calibration.BandClocks
import TwoBand.Calibration.UniformPatterns
import TwoBand.Calibration.ScheduleGap

/-!
Finite simultaneous placement (§7.4). The hypotheses concern the input
bands, numerical scales and availability of objects in specified short
intervals. No phase vector, tiling, ordering, or recovery data are inputs.
An object can, for instance, be a split place outside the excluded set.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {F α : Type} [Fintype F] {k e L J : ℕ} {u v τ ξ C θ δ W G ε : ℝ}

/-- The sweep and completion objects, the prescribed patterns and all
translations. Logarithms are taken by w. For a symbol s the active
fillers are exactly the groups through s. -/
structure Construction (A : F → ℕ → Finset Band) (k e L J : ℕ)
    (w : α → ℝ) (θ δ u v τ ξ W G ε : ℝ) where
  p : Option (Fin (k+1)) → α
  P : F → TilingPlan k (periods w p 0) (periods w p)
  t : Slot P e L J → ℝ
  actual : Exact A θ P
  sweep : v ≤ w (p none) ∧ w (p none) < v + u + ⌈v / u⌉₊ * excess k u v τ + ξ
  placed : Placed P (w (p none)) W G ε (roundBound k (slotsNeeded A k e L J) u v τ W G) t
  minimum : ∀ f a, a ∈ (P f).strip.cuts → δ ≤ (P f).strip.edge a - a
  runs : ∀ f i, i < k → u / 2 / e ≤ runWidth (P f).free e i
  small : ξ ≤ 2 * ε

/-- All of the choices, simultaneously for arbitrary numbers of levels
and candidates. The constants for the pattern translation and proper
cuts are chosen before the arithmetic inputs. -/
theorem disconnected (A : F → ℕ → Finset Band) (hd : ∀ l i, i ≤ k → PatternInput.Apart (A l i))
    (h0 : ∀ l, A l 0 = ∅) :
    ∃ θ C δ : ℝ, 0 < θ ∧ θ < C ∧ 0 < δ ∧
      ∀ {α : Type} (w : α → ℝ) {e L J : ℕ} {u v τ ξ W G ε : ℝ}, 0 < e →
      Scales k (slotsNeeded A k e L J) C u v τ ξ W G ε →
      Supply w k τ u v ξ →
      Nonempty (Construction A k e L J w θ δ u v τ ξ W G ε) := by
  obtain ⟨θ,C₀,δ,hθ,hc,hδ,hplan⟩ := uniform_strip A hd h0
  let T : Finset (F × ℕ) := univ ×ˢ range (k+1)
  obtain ⟨M,hm⟩ := (T.image fun y => ∑ D ∈ A y.1 y.2, D.len).exists_le
  let C := max C₀ M
  have hc' : C₀ ≤ C := le_max_left _ _
  refine ⟨θ,C,δ,hθ,hc.trans_le hc',hδ,?_⟩
  intro α w e L J u v τ ξ W G ε he h hs
  obtain ⟨p,⟨D,hb⟩,hv,hc₁,hw,hg⟩ := h.get w hs
  have hu := h.base
  obtain ⟨P,hP,hmin⟩ := hplan (periods w p) (hc'.trans hc₁)
    (fun i hi => by linarith only [hc',hu,hg i hi])
  obtain ⟨t,⟨ht⟩⟩ := simultaneous P he (fun i hi => (hw i hi).1) (fun i hi => (hw i hi).2)
    D (enough_slots A hP e L J)
  rw [hb] at ht
  have hτ : τ ≤ ε := by
    have hτ := h.mesh
    have hG := h.gap
    have hW := h.width
    have hξ := h.window
    refine le_trans (le_add_of_nonneg_right ?_)
      (gridTolerance_spec h.mesh h.window h.width h.gap h.tolerance)
    unfold slotBound
    dsimp only
    positivity
  refine ⟨⟨p,P,t,hP,hv,ht,hmin,?_,by
    linarith only [hτ,(le_min_iff.mp h.tolerance).1,h.mesh]⟩⟩
  intro f i hi
  have hmem : (f,i+1) ∈ T := mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le hi)⟩
  have hmass : ((P f).pat (i+1)).mass ≤ C := by
    rw [(hP f _ hi).2.2.2]
    exact (hm _ (mem_image_of_mem _ hmem)).trans (le_max_right _ _)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold TilingPlan.free
  linarith only [hmass,(P f).mass_nonneg i,hg i hi]

namespace Construction
variable {A : F → ℕ → Finset Band} {w : α → ℝ}
    (Z : Construction A k e L J w θ δ u v τ ξ W G ε)

/-- One common lower bound for every physical filler in the array. -/
theorem widths (a : Label Z.P e) :
    min δ (u / 2 / e) ≤ span Z.P a ∧ span Z.P a ≤ W := by
  refine ⟨?_,(Z.placed.span_bounds a).2⟩
  obtain ⟨f,⟨x|r,h⟩⟩ := a
  · exact (min_le_left _ _).trans (Z.minimum f x (inl_mem_disjSum.mp h))
  · exact (min_le_right _ _).trans (Z.runs f r.1 (mem_runParts.mp (inr_mem_disjSum.mp h)))

/-- A single object for each run, independent of symbol, candidate,
level and position within the run. Only targets between u/(2e) and W
are needed for these additional objects. -/
theorem choose_runs
    (hs : ∀ x : ℝ, u / 2 / e ≤ x → x ≤ W → ∃ q : α, x ≤ w q ∧ w q ≤ x + ξ) :
    ∃ q : F → Fin k → α, ∀ f (i : Fin k),
      let d := runWidth (Z.P f).free e i.val
      d ≤ w (q f i) ∧ w (q f i) ≤ d + 2 * ε := by
  have step (f : F) (i : Fin k) : ∃ q : α,
      runWidth (Z.P f).free e i.val ≤ w q ∧
      w q ≤ runWidth (Z.P f).free e i.val + 2 * ε := by
    let r : RunPart e := (i.val,⟨0,Z.placed.degree⟩)
    have hm : Sum.inr r ∈ (Z.P f).pieces e k :=
      inr_mem_disjSum.mpr (mem_runParts.mpr i.isLt)
    have hw : runWidth (Z.P f).free e i.val ≤ W :=
      (Z.widths ⟨f,⟨_,hm⟩⟩).2
    obtain ⟨q,hq,hq'⟩ := hs _ (Z.runs f i.val i.isLt) hw
    exact ⟨q,hq,hq'.trans (add_le_add_right Z.small _)⟩
  choose q hq using step
  exact ⟨q,hq⟩

end Construction
end TwoBand.Calibration.Period.Schedule
