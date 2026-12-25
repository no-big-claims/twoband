import TwoBand.Calibration.LogProduct
import TwoBand.Calibration.NominalRuns
import TwoBand.Calibration.NominalTiles

/-!
The nominal length includes the completion tiles and every active
singleton. The rounding error between this quantity divided by the
degree and log of the absolute integer multiplier is negligible.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField Finset Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Width
open scoped Classical

variable {K Y : Type} [Field K] [NumberField K]
    {k e L J M R D : ℕ} {u v τ ξ θ δ W G ε C₀ η : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)} {I : Sector}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u v τ ξ W G ε)


/-- Sum of the nominal log lengths over the entire schedule, per leaf. -/
def nominalLength (symbol : Fin L → Fin (k+1)) (p : LeafPath tree) :=
  ∑ l, (nominalTiles U (symbol l) p + nominalSingletons U (symbol l) p)

theorem nominalLength_eq (symbol : Fin L → Fin (k+1)) (p : LeafPath tree) :
    nominalLength U symbol p / (e:ℝ) =
      ∑ l, ((U.Z.p (some (symbol l))).weight + U.nominalRuns (symbol l) (fun f => p = f.1)) := by
  have he : (e:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr U.Z.placed.degree.ne'
  rw [nominalLength,Finset.sum_div]
  refine sum_congr rfl fun l _ => ?_
  rw [nominalTiles_eq,nominalSingletons_eq,← mul_add,mul_div_cancel_left₀ _ he]
  unfold CorrectedAssembly.nominalRuns
  refine congrArg (_ + ·) (sum_congr rfl fun a _ => ?_)
  by_cases ha : p = a.1.1 <;> simp [ha]

theorem nominal_product (leaf : Y → LeafPath tree) (shift : LeafPath tree → ℝ)
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k+1)) (y : Y)
    (hL : (L:ℝ) = G) (hε : ε = exp (-((log G)^2))) :
    let P := ((signedProduct (program U leaf shift candidate symbol) y).natAbs:ℝ)
    let d := log P - nominalLength U symbol (leaf y) / (e:ℝ)
    0 ≤ d ∧ d ≤ productError tree k e G := by
  have hpos : 0 ≤ ε := hε.symm ▸ (exp_pos _).le
  dsimp only
  rw [log_product,nominalLength_eq,← sum_sub_distrib]
  have h l := U.log_prime_product (symbol l) (fun f => leaf y = f.1) hpos
  refine ⟨sum_nonneg fun l _ => (h l).1,?_⟩
  refine (sum_le_sum fun l _ => (h l).2).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hL,hε]
  rfl

def momentError (K : Type) [Field K] [NumberField K] (k e : ℕ) (C₀ : ℝ)
    (p : LeafPath tree) (G : ℝ) :=
  productError tree k e G + rmsError K k e C₀ p G

theorem momentError_negligible (K : Type) [Field K] [NumberField K] (k e : ℕ)
    (C₀ : ℝ) (p : LeafPath tree) : Negligible (momentError K k e C₀ p) :=
  (productError_negligible tree k e).add (rmsError_negligible K k e C₀ p)

/-- The quadratic-mean estimate in nominal coordinates, with the
original shaping slack and a separate negligible error. -/
theorem nominal_moment
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I) (n : ℕ)
    (shift : LeafPath tree → ℝ) (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k+1))
    (p : LeafPath tree) (hε : 2 * ε ≤ 1) (hC : 0 ≤ C₀) (hL : (L : ℝ) = G)
    (hscale : ε = exp (-((log G)^2))) (hW : W = ((k:ℝ)+2)*(log G)^8)
    (hw : G^90 ≤ a.width n) :
    let xs := program U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree) shift candidate symbol
    let Ω := p.share * a.width n + nominalLength U symbol p / (e:ℝ)
    packetRms (finishAt xs (rawState a ta n)) (fun j => (p,j)) ≤
      exp (Ω + sphereTerm K + a.ε + momentError K k e C₀ p G) := by
  intro xs Ω
  have h := (nominal_product U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
    shift candidate symbol (p,0) hL hscale).2
  refine (program_moment (U := U) a ta n shift candidate symbol p hε hC hL.le hW hw).trans ?_
  apply exp_le_exp.mpr
  unfold Ω momentError
  linarith only [h]

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
