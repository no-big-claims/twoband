import TwoBand.Calibration.GrowingFamily
import TwoBand.Calibration.GrowingSplit
import TwoBand.Calibration.RawBatch
import TwoBand.Calibration.NominalWidth

/-!
# Calibrated packet comparison at the growing scales

A single split place is used both in constructing the raw digits and in
the output support. The placement is independent of every packet size
multiplier, index, angle, branch of the schedule and output test. Fix the
shaping slack before the asymptotic parameter. The joint tests can mix
packets that follow the same history from different residual widths.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField Finset Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Width
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

/-- All bounds and the polynomial loss are uniform in the program.
The fixed support M may be any positive multiple of the digit step D.
The RMS estimate holds above the stated width threshold, reached for
index l^100. It keeps the original fixed shaping slack. -/
def HasPacketComparison (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ {tree : GateTree} {k e : ℕ} (σ : Fin e ≃ Gal(K/ℚ)) (M D : ℕ),
    0 < M → 1 < D → D ∣ M → ∀ slack : ℝ, 0 < slack →
    ∀ A : LeafPath tree × Fin e → ℕ → Finset Band,
      (∀ a i, i ≤ k → PatternInput.Apart (A a i)) → (∀ a, A a 0 = ∅) →
      ∃ (b R : ℕ) (C₀ θ δ : ℝ) (H₀ D₁ D₂ : Polynomial ℝ),
        0 < b ∧ 0 ≤ C₀ ∧ 0 < θ ∧ 0 < δ ∧ Negligible (totalLoss A k e D₁ D₂) ∧
        (∀ p : LeafPath tree, Negligible (momentError K k e C₀ p)) ∧
        ∀ᶠ l : ℕ in atTop,
          let G := (l:ℝ)
          let t := log G
          let u := t^8
          let W := ((k:ℝ)+2)*u
          let ε := exp (-(t^2))
          ∃ (q : RawSplit K)
            (U : CorrectedAssembly A k l (l^2) (insert q.v.resPrime.val M.primeFactors)
              (fun a => runAut (σ a.2)) σ M R C₀ θ δ u (G^6) (ε/100) (exp (-(t^3))) W G ε),
            R < q.v.resPrime.val ∧ M < q.v.resPrime.val ∧ t^3 ≤ q.lp ∧ q.lp ≤ t^3 + 1 ∧
            ProgramBounds U tree tree.numLeaves H₀ D₁ D₂ ∧
            ∀ m : ℕ, 0 < m → ∃ a : TreeAlphabet K tree D,
              a.q = m * b ∧ a.v₀ = q.v ∧ a.ε = slack ∧
              G^90 ≤ a.width (l^100) ∧
              (∀ n : ℕ, n ≤ l^100 → a.width n + log (max 1 (a.C + a.B)) ≤ H₀.eval G) ∧
              ∀ {η : ℝ} {I : Sector} (ta : TreeAngle tree η I) (shift : LeafPath tree → ℝ),
                (∀ p, |shift p| ≤ G/2) →
                ∀ (candidate : Fin l → Fin (l^2)) (symbol : Fin l → Fin (k+1)),
                  (∀ n : ℕ, n ≤ l^100 → RawComparison U a ta n shift candidate symbol
                    (M * q.v.resPrime.val) (totalLoss A k e D₁ D₂ G)) ∧
                  (∀ {Z : Type} [Fintype Z] [Nonempty Z] (r : Z → ℕ), (∀ j, r j ≤ l^100) →
                    BatchComparison U a ta r shift candidate symbol
                      (M * q.v.resPrime.val) (totalLoss A k e D₁ D₂ G)) ∧
                  ∀ n : ℕ, G^90 ≤ a.width n → ∀ p : LeafPath tree,
                    let xs := program U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
                      shift candidate symbol
                    let Ω := p.share * a.width n + nominalLength U symbol p / (e:ℝ)
                    packetRms (finishAt xs (rawState a ta n)) (fun j => (p,j)) ≤
                      exp (Ω + sphereTerm K + slack +
                        momentError K k e C₀ p G)

set_option maxHeartbeats 1500000 in
theorem packet_comparison {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (h : RawWindows K) : HasPacketComparison K := by
  intro tree k e σ M D hM hD hDM slack hslack A hd h0
  obtain ⟨b,H₀,Y,hb,hraw⟩ := growing_family K tree hD hslack
  obtain ⟨R,C₀,θ,C,δ,D₁,D₂,hC₀,hθ,_,hδ,hloss,hall⟩ :=
    controlled_placements (growing_placements h) tree M hM A hd h0 σ
      (Nat.cast_nonneg tree.numLeaves) H₀
  refine ⟨b,R,C₀,θ,δ,H₀,D₁,D₂,hb,hC₀,hθ,hδ,hloss,momentError_negligible K k e C₀,?_⟩
  filter_upwards [hall,growing_split h M R Y,eventually_ge_atTop 1,wide_index K tree hD]
    with l hl hq hl₁ hwide
  obtain ⟨phase,hcut,hsel⟩ := hl
  obtain ⟨q,hR,hbig,hlo,hhi,hY,hexcl⟩ := hq
  obtain ⟨U,hU⟩ := hsel _ (fun p hp => (hexcl p hp).trans hcut) (fun a => runAut (σ a.2))
  refine ⟨q,U,hR,hbig,hlo,hhi,hU,fun m hm => ?_⟩
  obtain ⟨a,ha,hv,hε,hs⟩ := hraw l hl₁ q ((Nat.le_of_dvd hM hDM).trans_lt hbig) hY hhi m hm
  refine ⟨a,ha,hv,hε,hwide a,hs,?_⟩
  intro η I ta shift hshift candidate symbol
  have hh : ∀ p, ShiftOK ((l:ℝ)/2) l (exp (-(log (l:ℝ)^2))) (shift p) := by
    intro p
    obtain ⟨hleft,hright⟩ := abs_le.mp (hshift p)
    have hG : (1:ℝ) ≤ l := by exact_mod_cast hl₁
    exact ⟨hright,by linarith only [hleft,hG,phase.1.enlarge]⟩
  refine ⟨fun n hn => ?_,?_,?_⟩
  · exact hU.compare_raw a ta n (hs n hn) shift hh candidate symbol hM
      (subset_insert _ _) q.v.resPrime.property (mem_insert_self _ _) hR
  · intro Z hZ hnZ r hr
    exact hU.compare_batch a ta r (fun j => hs (r j) (hr j)) shift hh candidate symbol hM
      (subset_insert _ _) q.v.resPrime.property (mem_insert_self _ _) hR
  · intro n hw p
    rw [← hε]
    exact nominal_moment U a ta n shift candidate symbol p phase.1.enlarge.le hC₀
      rfl rfl rfl hw

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
