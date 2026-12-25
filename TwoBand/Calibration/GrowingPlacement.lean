import TwoBand.Calibration.GrowingWindows
import TwoBand.Calibration.GridGrowth
import TwoBand.Calibration.LevelGrowth

/-!
The selected schedules at the simultaneous scales of §7.4.
The number of levels grows with the gap G, and each level has G²
candidates. All bounds below hold for every sufficiently large integer G.
The output support M and the pattern family are fixed first.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule
open Real NumberField Finset Filter OAI.NumberTheory.Beal
open scoped Classical

variable {F K : Type} [Fintype F] [Field K] [NumberField K]
    {k e : ℕ}

def PhaseBounds (k n : ℕ) (C G : ℝ) : Prop :=
  let t := log G
  let u := t^8
  let v := G^6
  let W := ((k : ℝ)+2)*u
  let ε := exp (-(t^2))
  let τ := ε/100
  let ξ := exp (-(t^3))
  Scales k n C u v τ ξ W G ε ∧ roundBound k n u v τ W G ≤ exp (t^2) ^ (10 * (k+3))

theorem phase_bounds (A : F → ℕ → Finset Band) (k e : ℕ) (C : ℝ) :
    ∀ᶠ l : ℕ in atTop, PhaseBounds k (slotsNeeded A k e l (l^2)) C (l:ℝ) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ht
  have hf := (tendsto_exp_atTop.comp hs).eventually
    (eventually_ge_atTop (((k+1).factorial : ℕ) : ℝ))
  have hε := (tendsto_exp_neg_atTop_nhds_zero.comp hs).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [level_growth A k e C,ht.eventually (eventually_ge_atTop (10 * (k+4 : ℝ))),
    hf,hε,eventually_gt_atTop 0] with l hl hlt hfac hsmall hG
  let G := (l : ℝ)
  let t := log G
  let u := t^8
  let v := G^6
  let W := ((k:ℝ)+2)*u
  let n := slotsNeeded A k e l (l^2)
  change 10 * (k+4 : ℝ) ≤ t at hlt
  change exp (-(t^2)) < 1/2 at hsmall
  have hg : 0 < G := Nat.cast_pos.mpr hG
  have ht1 : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hu : 1 ≤ u := one_le_pow₀ ht1
  have hu0 := zero_lt_one.trans_le hu
  have hv : 0 < v := by unfold v; positivity
  have hw : 0 < W := by unfold W; positivity
  obtain ⟨hfit,hroom,hwide,hn,hu',hv',hw',hg'⟩ := hl
  have htol := grid_growth k (n := n) hlt hu hv hw hg.le hn hu' hv' hw' hg' hfac
  have hbound := slotBound_growth k (n := n) hlt hu hv hw hg.le hn hu' hv' hw' hg' hfac
  exact ⟨⟨hu0,hv,by positivity,(exp_pos _).le,hw,hg.le,
    by change 2 * exp (-(t^2)) < 1; linarith only [hsmall],hfit,htol,hroom,hwide⟩,hbound⟩

/-- The excluded prime set can depend on the level count as well as on
all the constants. Its log cutoff includes the auxiliary prime of order
exp((log G)^3) for sufficiently large G. -/
def HasGrowingPlacements (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ {F : Type} [Fintype F] {k : ℕ} (M : ℕ), 0 < M →
    ∀ A : F → ℕ → Finset Band, (∀ l i, i ≤ k → PatternInput.Apart (A l i)) →
      (∀ l, A l 0 = ∅) →
      ∃ (R : ℕ) (D θ C δ : ℝ), 0 ≤ D ∧ 0 < θ ∧ θ < C ∧ 0 < δ ∧
        ∀ {e : ℕ} (σ : Fin e ≃ Gal(K/ℚ)), ∀ᶠ l : ℕ in atTop,
          let G := (l:ℝ)
          let t := log G
          let u := t^8
          let W := ((k:ℝ)+2)*u
          let ε := exp (-(t^2))
          PhaseBounds k (slotsNeeded A k e l (l^2)) C G ∧
          2*t^3 ≤ u/2/e ∧
          ∀ (bad : Finset ℕ), (∀ p ∈ bad, log (p:ℝ) ≤ u/2/e) →
            ∀ g : F → 𝓞 K ≃+* 𝓞 K, Nonempty (CorrectedAssembly A k l (l^2) bad g σ M R D θ δ
              u (G^6) (ε/100) (exp (-(t^3))) W G ε)

theorem growing_placements [IsGalois ℚ K] (h : RawWindows K) : HasGrowingPlacements K := by
  intro F inst k M hM A hd h0
  obtain ⟨R,D,hD,hr⟩ := corrected_runs K M hM
  obtain ⟨θ,C,δ,hθ,hc,hδ,hz⟩ := disconnected A hd h0
  refine ⟨R,D,θ,C,δ,hD,hθ,hc,hδ,?_⟩
  intro e σ
  have he : 0 < e := Nat.zero_lt_of_lt (σ.symm 1).isLt
  filter_upwards [phase_bounds A k e C,h.at_levels R he] with l hsc hw
  refine ⟨hsc,hw.1,?_⟩
  intro bad hbad g
  have win := hw.2 bad hbad
  have spec := hsc.1
  have supply := supply_of_windows (Fresh.weight (K := K) (bad := bad) (R := R))
    (k := k) spec.base spec.sweep spec.mesh he win
  obtain ⟨Z⟩ := hz _ he spec supply
  obtain ⟨q,hq⟩ := Z.choose_runs (fun x hx _ => win x hx)
  exact ⟨⟨⟨Z,fun a => q a.1 a.2,fun a => hq a.1 a.2⟩,
    fun a => Classical.choice (hr (q a.1 a.2).toRawSplit (g a.1) σ)⟩⟩

end TwoBand.Calibration.Period.Schedule
