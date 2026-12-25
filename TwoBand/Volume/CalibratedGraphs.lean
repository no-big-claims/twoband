import TwoBand.Volume.CalibratedGraphAssembly
import TwoBand.Calibration.TheoremC
import OAI.NumberTheory.Beal.Cone.Costs
import OAI.NumberTheory.Beal.Bose
import OAI.NumberTheory.Beal.Degree.Segre

/-!
# M3.10 · Unconditional Calibrated Graph Family for `PresentedFrame` (Bridge 3B Finale)

Combines **Theorem C** (`TwoBand.Calibration.TheoremC.thm_C`) with the TheoremC-parametric
Bridge 3B assembly (`TwoBand.Volume.exists_params_for_calibrated`) to prove
`pf.frame.CalibratedGraphs` unconditionally for every concrete `PresentedFrame spec`
for every concrete `PresentedFrame spec` of any `spec : TwoBandSpec`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Volume

open Real Filter Topology NumberField Matrix
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open TwoBand.Calibration TwoBand.Calibration.TheoremC TwoBand.Core
open scoped BigOperators Classical

/-- **Unconditional Bridge 3B Finale (`presentedFrame_calibratedGraphs`):**
for any `spec : TwoBandSpec`, the concrete metric frame `pf.frame` of `PresentedFrame spec` satisfies
`pf.frame.CalibratedGraphs` unconditionally! -/
theorem presentedFrame_calibratedGraphs {spec : TwoBandSpec}
    (pf : PresentedFrame spec) :
    pf.frame.CalibratedGraphs := by
  intro a A ha_ne ha_int
  let S : FrameGraphSetup pf a A :=
    Classical.choice (FrameGraphSetup.exists_frameGraphSetup pf a ha_ne A ha_int)
  refine ⟨fun g : ℕ => 1 / ((g : ℝ) + 1), ?_, Filter.Eventually.of_forall fun g => ?_⟩
  · exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · have hε_tgt : (0 : ℝ) < 1 / ((g : ℝ) + 1) := by positivity
    obtain ⟨slack, ε_err, G₀, hslack_pos, hε_err_pos, _, hG₀⟩ :=
      exists_params_for_calibrated S hε_tgt
    have hkr_ne : NeZero (S.k_tot + S.r) :=
      ⟨by
        have hr : 0 < frameRank pf := by unfold frameRank; omega
        dsimp only [FrameGraphSetup.k_tot, FrameGraphSetup.r]; omega⟩
    have hdisj_slots : ∀ u₁ u₂ : Fin S.fsp.N_part × Gal(EM spec.base pf.M / ℚ), u₁ ≠ u₂ →
        (S.slots u₁).g = (S.slots u₂).g →
        Disjoint ((S.slots u₁).band : Set ℝ) ((S.slots u₂).band : Set ℝ) :=
      fun u₁ u₂ hne hg => frameMarkingSlots_disj S.fsp (S.r + S.r) u₁ u₂ hne hg
    have hind_slots : ∀ u : Fin S.fsp.N_part × Gal(EM spec.base pf.M / ℚ),
        IndepOnOrder S.L_row (S.slots u).order := fun u => by
      refine frameMarkingSlots_indepOnOrder S.fsp (S.r + S.r) (coldColEquiv pf) a ha_ne S.L_row ?_ u
      intro j col
      have hidx : finCongr (Nat.add_assoc (Fintype.card pf.pres.ιP) S.r S.r).symm
          (Fin.castAdd (S.r + S.r) j) = Fin.castAdd S.r (Fin.castAdd S.r j) := Fin.ext rfl
      have hL_eq : S.L_row (Fin.castAdd (S.r + S.r) j) col = S.L_pkt j col := by
        change augmentedPacketMatrix S.L_pkt (A.submatrix (coldColEquiv pf) (coldColEquiv pf))
            (finCongr (Nat.add_assoc (Fintype.card pf.pres.ιP) S.r S.r).symm
              (Fin.castAdd (S.r + S.r) j)) col = S.L_pkt j col
        rw [hidx]
        unfold augmentedPacketMatrix
        rw [Matrix.of_apply, Fin.addCases_left (motive := fun _ => 𝓞 (EM spec.base pf.M)),
          Fin.addCases_left (motive := fun _ => 𝓞 (EM spec.base pf.M))]
      rw [hL_eq]
      exact S.hL_pkt j col
    let instCosts : Cone.Costs := Cone.costs
    let instBose : Bose := @bose instCosts
    let instSegre : Degree.SegreTheory := @Degree.segreTheory instCosts
    have hev := @TwoBand.Calibration.TheoremC.thm_C (EM spec.base pf.M) _ _ canonicalProfiles instBose
      instSegre _ S.hCheb S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r hkr_ne _ _
      S.slots hdisj_slots S.L_row hind_slots S.S_0 S.U S.hU_pos S.a_max
      slack ε_err hslack_pos hε_err_pos
    obtain ⟨l, hl_ge, cs, hcs_err⟩ :=
      (Filter.eventually_ge_atTop (Nat.ceil G₀) |>.and hev).exists
    have hG_ge : G₀ ≤ (l : ℝ) := (Nat.le_ceil G₀).trans (by exact_mod_cast hl_ge)
    exact hG₀ hG_ge cs hcs_err

end TwoBand.Volume
