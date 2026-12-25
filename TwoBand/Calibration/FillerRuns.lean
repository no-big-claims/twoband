import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
The later filler groups of §7.4. The end of group zero is `D 0`.
Each extra interval from `D g` to `D (g+1)` is cut into a run of `e`
equal pieces, one for each place over a split prime. A symbol uses
a prefix of the same list, with no change in the piece lengths.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period

open Finset

abbrev RunPart (e : ℕ) := ℕ × Fin e

def runParts (e s : ℕ) : Finset (RunPart e) := range s ×ˢ univ

def runWidth (D : ℕ → ℝ) (e g : ℕ) := (D (g + 1) - D g) / e

def runStart {e : ℕ} (D : ℕ → ℝ) (r : RunPart e) :=
  D r.1 + r.2.val * runWidth D e r.1

theorem run_card (e s : ℕ) : (runParts e s).card = s * e := by
  simp [runParts]

variable {e s : ℕ} {D : ℕ → ℝ} {x : ℝ}

theorem mem_runParts {r : RunPart e} : r ∈ runParts e s ↔ r.1 < s := by
  simp [runParts]

private lemma run_full (D : ℕ → ℝ) (g : ℕ) (he : 0 < e) :
    e * runWidth D e g = D (g + 1) - D g :=
  mul_div_cancel₀ _ (show (e : ℝ) ≠ 0 by positivity)

theorem run_sum (D : ℕ → ℝ) (s : ℕ) (he : 0 < e) :
    ∑ r ∈ runParts e s, runWidth D e r.1 = D s - D 0 := by
  rw [runParts, sum_product]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, run_full D _ he]
  exact sum_range_sub D s

private lemma run_slice (f : ℕ → ℝ) (hx : f 0 ≤ x) (hxs : x < f s) :
    ∃ i < s, f i ≤ x ∧ x < f (i + 1) := by
  induction s with
  | zero => exact False.elim (hxs.not_ge hx)
  | succ s ih =>
    rcases lt_or_ge x (f s) with h|h
    · obtain ⟨i,hi,hx'⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, hx'⟩
    · exact ⟨s, Nat.lt_succ_self _, h, hxs⟩

theorem run_cover (he : 0 < e) (_hD : ∀ i < s, D i < D (i+1))
    (hx : D 0 ≤ x) (hxs : x < D s) :
    ∃ r ∈ runParts e s, runStart D r ≤ x ∧ x < runStart D r + runWidth D e r.1 := by
  obtain ⟨g,hg,hl,hu⟩ := run_slice D hx hxs
  let f (i : ℕ) := D g + i * runWidth D e g
  have h0 : f 0 ≤ x := by simpa [f] using hl
  have h1 : x < f e := by simpa [f,run_full D g he] using hu
  obtain ⟨i,hi,hl',hu'⟩ := run_slice f h0 h1
  refine ⟨(g,⟨i,hi⟩),mem_runParts.mpr hg,hl',?_⟩
  change x < D g + i * runWidth D e g + runWidth D e g
  simpa only [f, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc] using hu'

private lemma run_mono (hD : ∀ i < s, D i < D (i+1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ s) : D i ≤ D j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (hD j hj).le

theorem run_bounds (he : 0 < e) (hD : ∀ i < s, D i < D (i+1))
    (r : RunPart e) (hr : r ∈ runParts e s) :
    0 < runWidth D e r.1 ∧ D 0 ≤ runStart D r ∧
      runStart D r + runWidth D e r.1 ≤ D s := by
  have hg := mem_runParts.mp hr
  have hw : 0 < runWidth D e r.1 := div_pos (sub_pos.mpr (hD _ hg)) (by positivity)
  have hc : (r.2.val : ℝ) + 1 ≤ e := by
    exact_mod_cast (show r.2.val + 1 ≤ e from r.2.isLt)
  unfold runStart
  refine ⟨hw, (run_mono hD (Nat.zero_le _) hg.le).trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) hw.le)), ?_⟩
  refine le_trans ?_ (run_mono hD (show r.1 + 1 ≤ s from hg) le_rfl)
  linarith only [mul_le_mul_of_nonneg_right hc hw.le, run_full D r.1 he]

end TwoBand.Calibration.Period
