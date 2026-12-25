import TwoBand.Calibration.CorrectedPackets

/-!
# Nominal marker lengths on a single leaf

Count the completion tiles at each embedding and the singleton markers
in each remaining run before enlarging the intervals.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField Finset OAI.NumberTheory.Beal
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u v τ ξ W G ε)

def nominalTiles (s : Fin (k+1)) (p : LeafPath tree) : ℝ :=
  ∑ i : Fin e, ∑ j ∈ (U.Z.P (p,i)).tiles e s.val, (U.Z.P (p,i)).size s.val j

theorem nominalTiles_eq (s : Fin (k+1)) (p : LeafPath tree) :
    nominalTiles U s p = (e : ℝ) * (U.Z.p (some s)).weight := by
  calc
    _ = ∑ _ : Fin e, periods Fresh.weight U.Z.p s.val := sum_congr rfl fun i _ =>
      (U.Z.P (p,i)).total U.Z.placed.degree s.val
    _ = _ := by rw [periods_at,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

def nominalSingletons (s : Fin (k+1)) (p : LeafPath tree) : ℝ :=
  ∑ a ∈ CorrectedAssembly.pairs (LeafPath tree × Fin e) s,
    ∑ _ : Fin e, if p = a.1.1 then runWidth (U.Z.P a.1).free e a.2.val else 0

theorem nominalSingletons_eq (s : Fin (k+1)) (p : LeafPath tree) :
    nominalSingletons U s p = (e : ℝ) *
      ∑ a ∈ CorrectedAssembly.pairs (LeafPath tree × Fin e) s,
        if p = a.1.1 then runWidth (U.Z.P a.1).free e a.2.val else 0 := by
  rw [nominalSingletons,mul_sum]
  exact sum_congr rfl fun a _ => by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
