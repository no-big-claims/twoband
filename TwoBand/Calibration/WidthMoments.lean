import TwoBand.Calibration.RawRms
import TwoBand.Calibration.ProgramRms
import TwoBand.Calibration.RmsDecay

/-!
The full-level RMS bound uses the exact prime product. The price
of the digit remainder, relative to the raw width, is negligible.
Here the original shaping slack is separate and remains fixed.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Width
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    {k e L J M R D : ℕ} {u v τ ξ θ δ W G ε C₀ η : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)} {I : Sector}
    {U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u v τ ξ W G ε}

theorem wide_index (K : Type) [Field K] [NumberField K] (t : GateTree) {D : ℕ}
    (hD : 1 < D) : ∀ᶠ l : ℕ in atTop, ∀ a : TreeAlphabet K t D,
      (l:ℝ)^90 ≤ a.width (l^100) := by
  have hd : 0 < log (D:ℝ) := log_pos (by exact_mod_cast hD)
  have ht := (tendsto_pow_atTop (by decide : (10:ℕ) ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (1 / log (D:ℝ)))] with l hl
  intro a
  have h : 1 ≤ (l:ℝ)^10 * log (D:ℝ) := (div_le_iff₀ hd).mp hl
  have hm : (1:ℝ) ≤ t.denom := by exact_mod_cast t.denom_pos
  have hs : 0 ≤ Width.start a.v₀ :=
    div_nonneg (log_natCast_nonneg _) (by positivity)
  unfold TreeAlphabet.width
  rw [Nat.cast_mul,Nat.cast_pow]
  refine le_add_of_nonneg_of_le hs ?_
  calc
    _ ≤ (l:ℝ)^90 * ((l:ℝ)^10 * log (D:ℝ)) := le_mul_of_one_le_right (by positivity) h
    _ = (l:ℝ)^100 * log (D:ℝ) := by rw [← mul_assoc,← pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hm) hd.le

def rmsError (K : Type) [Field K] [NumberField K] (k e : ℕ) (C₀ : ℝ)
    (p : LeafPath tree) (G : ℝ) :=
  exp (maxSteps (LeafPath tree × Fin e) k e G *
    (log 2 + C₀ + log (digitConstant K) + (((k:ℝ)+2)*(log G)^8+1)) -
    p.share * G^90) * exp (-sphereTerm K)

theorem rmsError_negligible (K : Type) [Field K] [NumberField K] (k e : ℕ)
    (C₀ : ℝ) (p : LeafPath tree) : Negligible (rmsError K k e C₀ p) := by
  have h := rms_decay p.share_pos (↑(Fintype.card (LeafPath tree × Fin e) * k * e + 1) : ℝ)
    (log 2 + C₀ + log (digitConstant K)) ((k:ℝ)+2)
  have h' := h.mul_polynomial (Polynomial.C (exp (-sphereTerm K)))
  simp only [Polynomial.eval_C] at h'
  exact h'

theorem signedProduct_pos {Y : Type} (rs : List (CorrectedRoute U Y)) (y : Y) :
    0 < (signedProduct rs y).natAbs := by
  rw [signedProduct_abs]
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons,List.prod_cons]
    refine Nat.mul_pos (Nat.mul_pos (U.Z.p (some r.symbol)).v.resPrime.property.pos ?_) ih
    apply Finset.prod_pos
    intro a _
    split
    · exact (U.q a).v.resPrime.property.pos
    · exact one_pos

private theorem absorb_digits {P x y s z r : ℝ} (hP : 1 ≤ P) (hxy : y ≤ x) (hz : 0 ≤ z) :
    P * exp (x+s+z) + exp r ≤ exp (log P + x + s + z + exp (r-y) * exp (-s)) := by
  let E := exp (r-y) * exp (-s)
  have hp := zero_lt_one.trans_le hP
  have h1 : exp r ≤ (P * exp (x+s+z)) * E := by
    unfold E
    rw [mul_assoc,← exp_add,← exp_add]
    exact (exp_le_exp.mpr (by linarith only [hxy,hz])).trans
      (le_mul_of_one_le_left (exp_pos _).le hP)
  rw [exp_add (log P + x + s + z),show log P + x + s + z = log P + (x+s+z) by ring,
    exp_add (log P),exp_log hp]
  calc
    _ ≤ P * exp (x+s+z) + P * exp (x+s+z) * E := add_le_add le_rfl h1
    _ = P * exp (x+s+z) * (E+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp E) (by positivity)

theorem program_moment
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I) (n : ℕ)
    (shift : LeafPath tree → ℝ) (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k+1))
    (p : LeafPath tree) (hε : 2 * ε ≤ 1) (hC : 0 ≤ C₀) (hL : (L : ℝ) ≤ G)
    (hW : W = ((k:ℝ)+2)*(log G)^8) (hw : G^90 ≤ a.width n) :
    let xs := program U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree) shift candidate symbol
    let row := fun j : Fin a.q => (p,j)
    let P := ((signedProduct xs (p,0)).natAbs : ℝ)
    packetRms (finishAt xs (rawState a ta n)) row ≤
      exp (log P + p.share * a.width n + sphereTerm K + a.ε + rmsError K k e C₀ p G) := by
  subst W
  intro xs row P
  have hp : 1 ≤ P := by unfold P; exact_mod_cast signedProduct_pos xs (p,0)
  refine (program_rms U a ta n shift candidate symbol p hε hC hL).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (raw_rms a ta n p) (Nat.cast_nonneg _)) le_rfl).trans ?_
  exact absorb_digits hp (mul_le_mul_of_nonneg_left hw p.share_pos.le) a.hε.le

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
