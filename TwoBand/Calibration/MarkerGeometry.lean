import TwoBand.Calibration.CorrectedSequence
import TwoBand.Calibration.LevelBounds

/-!
# Uniform marker lengths on corrected levels

The finite input patterns give a positive minimum. The strip spacing
and the run cutoff then control every filler. All nominal tiles fit
inside the period bound before the two endpoint enlargements.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField Finset
open OAI.NumberTheory.Beal
open scoped Classical

variable {F K Y : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}

/-- The minimum is independent of every schedule parameter. Including
the cap in the finite set also handles empty pattern families. -/
theorem marker_minimum (A : F → ℕ → Finset Band) (k : ℕ) (hδ : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ min δ 1 ∧ ∀ f s, s ≤ k → ∀ D ∈ A f s, d ≤ D.len := by
  let S := (univ : Finset F).biUnion fun f => (range (k+1)).biUnion (A f)
  let T := insert (min δ 1) (S.image Band.len)
  have hc : min δ 1 ∈ T := mem_insert_self _ _
  have hn : T.Nonempty := ⟨_,hc⟩
  refine ⟨T.min' hn,?_,min'_le _ _ hc,?_⟩
  · rcases mem_insert.mp (min'_mem _ hn) with h|h
    · exact h.symm ▸ lt_min hδ zero_lt_one
    · obtain ⟨D,_,he⟩ := mem_image.mp h
      exact he ▸ D.len_pos
  · intro f s hs D hD
    have hm : D ∈ S := mem_biUnion.mpr ⟨f,mem_univ _,mem_biUnion.mpr
      ⟨s,mem_range.mpr (Nat.lt_succ_of_le hs),hD⟩⟩
    exact min'_le _ _ (mem_insert_of_mem (mem_image_of_mem Band.len hm))

private theorem tile_limits {d : ℝ} (hdδ : d ≤ δ) (hdu : d ≤ u / 2 / e)
    (hA : ∀ f s, s ≤ k → ∀ D ∈ A f s, d ≤ D.len)
    (f : F) (s : ℕ) (hs : s ≤ k) (i : Tile e) (hi : i ∈ (U.Z.P f).tiles e s) :
    d ≤ (U.Z.P f).size s i ∧ (U.Z.P f).size s i ≤ W := by
  cases i with
  | inl a =>
    have hm := inl_mem_disjSum.mp hi
    obtain ⟨hl,hu⟩ := ((U.Z.P f).pat s).bounds a hm
    refine ⟨?_,(le_add_of_nonneg_left hl).trans (hu.trans
      (((U.Z.P f).period_le hs).trans (U.Z.placed.fit s hs)))⟩
    rw [(U.Z.actual f s hs).1] at hm
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hm
    exact (hA f s hs D hD).trans_eq ((U.Z.actual f s hs).2.1 D hD).symm
  | inr i =>
    have hm := (U.Z.P f).pieces_mono e hs (inr_mem_disjSum.mp hi)
    have hw := U.Z.widths ⟨f,⟨i,hm⟩⟩
    exact ⟨(le_min hdδ hdu).trans hw.1,hw.2⟩

/-- Each installed marker has the same positive lower bound whenever
the original bands, strips and runs do. The upper bound allows the
enlargement of both endpoints. -/
theorem band_limits (r : CorrectedRoute U Y) {d : ℝ} (hdδ : d ≤ δ) (hdu : d ≤ u / 2 / e)
    (hA : ∀ f s, s ≤ k → ∀ D ∈ A f s, d ≤ D.len) (hε : 2 * ε ≤ 1) :
    (∀ i, d ≤ (r.single i).len ∧ (r.single i).len ≤ W + 1) ∧
    (∀ y i z, z ∈ range
        (assigned U.Z.P U.Z.t r.level r.candidate r.symbol.val r.source r.shift ε y i).n →
      let D := (assigned U.Z.P U.Z.t r.level r.candidate r.symbol.val r.source r.shift ε y i).D z
      d ≤ D.len ∧ D.len ≤ W + 1) := by
  have limits (x w : ℝ) (hw : 0 < w) (hl : d ≤ w) (hu : w ≤ W) :
      d ≤ (logBand x w ε).len ∧ (logBand x w ε).len ≤ W + 1 := by
    rw [logBand_len x hw U.Z.placed.margin.le]
    exact ⟨hl.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) U.Z.placed.margin.le)),
      add_le_add hu hε⟩
  constructor
  · intro i
    have hw := U.Z.widths (label U.Z.P i)
    exact limits _ _ (U.Z.placed.span_bounds _).1 ((le_min hdδ hdu).trans hw.1) hw.2
  · intro y i
    unfold assigned bands TilingPlan.completion
    refine (BandFamily.forall_enc _ _ (fun D => d ≤ D.len ∧ D.len ≤ W + 1)).mpr ?_
    intro z hz
    have hs := Nat.le_of_lt_succ r.symbol.isLt
    have hw := tile_limits (U := U) hdδ hdu hA (r.source y i) _ hs z hz
    exact limits _ _ ((U.Z.P _).sizes_pos U.Z.placed.degree hs z hz) hw.1 hw.2

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
