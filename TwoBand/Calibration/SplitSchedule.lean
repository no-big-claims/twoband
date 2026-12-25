import TwoBand.Calibration.WindowScales
import TwoBand.Calibration.SplitWindows
import TwoBand.Calibration.PrimeWindows

/-!
Prime choices for the entire simultaneous placement. At fixed finite
parameters, one lower cutoff works for every clock and every run.
The exclusion set can be enlarged to keep all primes above any given
bound on the auxiliary norms.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule
open Real NumberField Finset OAI.NumberTheory.Beal
open scoped Classical

variable {F K : Type} [Fintype F] [Field K] [NumberField K]
  {k e L J : ℕ} {u v τ ξ C θ δ W G ε D : ℝ} {M R : ℕ} {bad : Finset ℕ}
  {A : F → ℕ → Finset Band}

/-- A place outside the excluded set and above the auxiliary norms. -/
structure Fresh (K : Type) [Field K] [NumberField K] (bad : Finset ℕ) (R : ℕ)
    extends RawSplit K where
  outside : v.resPrime.val ∉ bad
  large : R < v.resPrime.val

def Fresh.weight (q : Fresh K bad R) := q.toRawSplit.lp

theorem Fresh.coprime (q : Fresh K bad R) {N : ℕ} (h : 0 < N) (hl : N ≤ R) :
    N.Coprime q.v.resPrime.val :=
  (q.v.resPrime.property.coprime_iff_not_dvd.mpr
    (fun hd => (hl.trans_lt q.large).not_ge (Nat.le_of_dvd h hd))).symm

/-- All short-window inputs are discharged. The base cutoff can be made
arbitrarily large, even after the forbidden set has been specified. -/
theorem RawWindows.scales (h : RawWindows K) (bad : Finset ℕ) (R k n : ℕ)
    (he : 0 < e) (hg : 0 ≤ G) (hε : 0 < ε) (hs : 2 * ε < 1) (C X : ℝ) :
    ∃ u v τ ξ W : ℝ, Scales k n C u v τ ξ W G ε ∧ X ≤ u / 2 / e ∧
      ∀ x : ℝ, u / 2 / e ≤ x → ∃ q : Fresh K bad R, x ≤ q.weight ∧ q.weight ≤ x + ξ := by
  obtain ⟨c,X₀,hc,_,hw⟩ := h
  let T := bad ∪ range (R+1)
  obtain ⟨Y,hy⟩ := (T.image fun p : ℕ => log (p:ℝ)).exists_le
  obtain ⟨u,v,τ,ξ,W,hsc,hx,he'⟩ :=
    window_scales k n he hc hg hε hs C (max (max X₀ Y) X)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (max_le_iff.mp hx).1
  refine ⟨u,v,τ,ξ,W,hsc,(max_le_iff.mp hx).2,?_⟩
  intro x hx'
  obtain ⟨q,hq,hw'⟩ := hw _ h₁ _ he' T (fun p hp => (hy _ (mem_image_of_mem _ hp)).trans h₂) x hx'
  refine ⟨⟨q,fun ht => hq (mem_union_left _ ht),?_⟩,hw'⟩
  exact lt_of_not_ge fun hh => hq (mem_union_right _ (mem_range.mpr (Nat.lt_succ_of_le hh)))

/-- The selected primes for the clocks and singletons together with
all the patterns and translations. This does not choose generators. -/
structure SplitSchedule (A : F → ℕ → Finset Band) (k e L J : ℕ) (K : Type)
    [Field K] [NumberField K] (bad : Finset ℕ) (R : ℕ) (θ δ u v τ ξ W G ε : ℝ) where
  Z : Construction A k e L J (Fresh.weight (K := K) (bad := bad) (R := R)) θ δ u v τ ξ W G ε
  q : F × Fin k → Fresh K bad R
  window : ∀ a, let d := runWidth (Z.P a.1).free e a.2.val
                d ≤ (q a).weight ∧ (q a).weight ≤ d + 2 * ε

/-- Uniform in the finite numbers of candidates and levels. The
scales are selected after those numbers, the gap and the precision. -/
theorem split_schedule (h : RawWindows K) (A : F → ℕ → Finset Band)
    (hd : ∀ l i, i ≤ k → PatternInput.Apart (A l i)) (h0 : ∀ l, A l 0 = ∅) :
    ∃ θ C δ : ℝ, 0 < θ ∧ θ < C ∧ 0 < δ ∧
      ∀ (bad : Finset ℕ) (R e L J : ℕ) (G ε X : ℝ), 0 < e → 0 ≤ G → 0 < ε → 2 * ε < 1 →
      ∃ u v τ ξ W : ℝ, Scales k (slotsNeeded A k e L J) C u v τ ξ W G ε ∧
        X ≤ u / 2 / e ∧ Nonempty (SplitSchedule A k e L J K bad R θ δ u v τ ξ W G ε) := by
  obtain ⟨θ,C,δ,hθ,hc,hδ,hz⟩ := disconnected A hd h0
  refine ⟨θ,C,δ,hθ,hc,hδ,?_⟩
  intro bad R e L J G ε X he hg hε hs
  obtain ⟨u,v,τ,ξ,W,spec,hx,win⟩ :=
    h.scales bad R k (slotsNeeded A k e L J) he hg hε hs C X
  have supply := supply_of_windows (Fresh.weight (K := K) (bad := bad) (R := R))
    (k := k) spec.base spec.sweep spec.mesh he win
  obtain ⟨Z⟩ := hz _ he spec supply
  obtain ⟨q,hq⟩ := Z.choose_runs (fun x hx _ => win x hx)
  exact ⟨u,v,τ,ξ,W,spec,hx,⟨⟨Z,fun a => q a.1 a.2,fun a => hq a.1 a.2⟩⟩⟩


/-- In a field where principal windows are available, the original
uncorrected packet API needs no scale or window input either. -/
theorem HasWindows.assembly [IsGalois ℚ K] (h : HasWindows K) (A : F → ℕ → Finset Band)
    (hd : ∀ l i, i ≤ k → PatternInput.Apart (A l i)) (h0 : ∀ l, A l 0 = ∅) :
    ∃ θ C δ C₀ : ℝ, 0 < θ ∧ θ < C ∧ 0 < δ ∧ 0 ≤ C₀ ∧
    ∀ (bad : Finset ℕ) {e : ℕ} (L J : ℕ) (g : F → 𝓞 K ≃+* 𝓞 K) (σ : Fin e ≃ Gal(K/ℚ))
      (G ε X : ℝ), 0 ≤ G → 0 < ε → 2 * ε < 1 →
      ∃ u v τ ξ W : ℝ, Scales k (slotsNeeded A k e L J) C u v τ ξ W G ε ∧
        X ≤ u / 2 / e ∧ Nonempty (Assembly A k L J bad g σ θ δ u v τ ξ W G ε C₀) := by
  obtain ⟨θ,C,δ,C₀,hθ,hc,hδ,hc₀,ha⟩ := common_fillers K A hd h0
  refine ⟨θ,C,δ,C₀,hθ,hc,hδ,hc₀,?_⟩
  intro bad e L J g σ G ε X hg hε hs
  obtain ⟨c,X₀,hc,_,hw⟩ := h.uniform
  obtain ⟨Y,hy⟩ := (bad.image fun p : ℕ => log (p:ℝ)).exists_le
  have he : 0 < e := Nat.zero_lt_of_lt (σ.symm 1).isLt
  obtain ⟨u,v,τ,ξ,W,spec,hx,he'⟩ := window_scales k (slotsNeeded A k e L J) he hc hg hε hs C
    (max (max X₀ Y) X)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (max_le_iff.mp hx).1
  have win := hw _ h₁ _ he' bad (fun p hp => (hy _ (mem_image_of_mem _ hp)).trans h₂)
  exact ⟨u,v,τ,ξ,W,spec,(max_le_iff.mp hx).2,ha bad g σ spec
    (supply_of_windows _ spec.base spec.sweep spec.mesh he win) (fun x hx _ => win x hx)⟩

end TwoBand.Calibration.Period.Schedule
