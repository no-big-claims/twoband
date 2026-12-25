import TwoBand.Calibration.WidthMoments

/-! The exact logarithmic growth of a complete leaf route depends on the
chosen symbols. Shifts and candidate choices do not affect its value. -/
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


theorem log_product (leaf : Y → LeafPath tree) (shift : LeafPath tree → ℝ)
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k+1)) (y : Y) :
    log ((signedProduct (program U leaf shift candidate symbol) y).natAbs : ℝ) =
      ∑ l, log (U.primeProduct (symbol l) (fun f => leaf y = f.1) : ℝ) := by
  let f := fun l => U.primeProduct (symbol l) (fun a => leaf y = a.1)
  have he (l : Fin L) :
      (fun a => (atLevel U leaf shift candidate symbol l).active a y) = (fun a => leaf y = a.1) :=
    funext fun a => propext (active_iff U leaf shift candidate symbol l y a)
  have hx : (signedProduct (program U leaf shift candidate symbol) y).natAbs = ∏ l, f l := by
    rw [signedProduct_abs,program,List.map_map]
    simp only [Function.comp_def,he]
    exact (List.prod_toFinset f (sort_nodup (univ : Finset (Fin L)) (· ≥ ·)) |>.symm).trans
      (by rw [sort_toFinset])
  have hn : (0:ℝ) < ∏ l, (f l:ℝ) := by
    rw [← Nat.cast_prod,← hx]
    exact Nat.cast_pos.mpr (signedProduct_pos _ _)
  rw [hx,Nat.cast_prod,Real.log_prod (fun l hl => (Finset.prod_ne_zero_iff.mp hn.ne' l hl))]

def productError (tree : GateTree) (k e : ℕ) (G : ℝ) :=
  G * ((Fintype.card (LeafPath tree × Fin e):ℝ) * k * (2 * exp (-((log G)^2))))

theorem productError_negligible (tree : GateTree) (k e : ℕ) :
    Negligible (productError tree k e) := by
  have h : Negligible (fun G : ℝ => exp (-((log G)^2))) := by
    refine negligible_iff.mpr ?_
    intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      tendsto_log_atTop.eventually (eventually_ge_atTop a)] with G hG hlog
    rw [abs_of_pos (exp_pos _), Real.rpow_def_of_pos hG, exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left hlog (ha.le.trans hlog)]
  intro n
  have hn := (h (n+1)).const_mul ((Fintype.card (LeafPath tree × Fin e):ℝ) * k * 2)
  rw [mul_zero] at hn
  refine hn.congr' (Eventually.of_forall fun x => ?_)
  unfold productError
  rw [pow_succ]
  ring

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
