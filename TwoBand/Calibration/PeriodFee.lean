import TwoBand.Calibration.PeriodPackets
import TwoBand.Calibration.PeriodBand

/-!
Product pullback and the size of the old-marker fee. Only the original
windows enter the fee, even after adjoining a product of shadow variables
and querying linear images of all the packet outputs.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period
open Real NumberField Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical
open OAI.NumberTheory.Beal.Width

variable {K : Type} [Field K] [NumberField K]
    {X Y : Type} [Finite X] [Finite Y] [Nonempty Y] {A : Env X}

/-- Averaging over a new, independent nonempty finite factor leaves a
window's root-mean-square term unchanged. -/
theorem rms_fst (B : Env Y) (w : Win K A) :
    (w.pull (E := A.prod B) Env.local_fst).rms = w.rms := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  unfold Win.rms
  dsimp only [Win.pull, Function.comp_apply]
  rw [Subsingleton.elim (Fintype.ofFinite (X × Y)) (inferInstance : Fintype (X × Y))]
  simp only [← Finset.univ_product_univ, Finset.expect_product, Fintype.expect_const]
  rfl

theorem fee_fst (B : Env Y) (m : Test K A) :
    (m.pull (E := A.prod B) Env.local_fst).fee = m.fee := by
  induction m using Test.induct2 with
  | zero => simp
  | tap => simp [Test.tap]
  | win => simp [Test.win, rms_fst]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]

theorem family_fee {J N : Type} [Fintype J] [Fintype N] [Nonempty X]
    {I : Sector} {t : GateTree} {η : ℝ} {q : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle t η I} {H : ℝ}
    {x : J → LeafPath t → X → BatchRing K q δ}
    (r : Family A δ ta H x) (m : Test K A) (b : N → Request K (J × Fin q) I) :
    (m.pull (E := A.prod r.E) Env.local_fst + queries b r.typed).fee = m.fee := by
  rw [map_add, fee_fst, (taps b r.typed).fee, add_zero]

variable {F : Type} [Fintype F] (R : F → Row K X A)

/-- Coefficient of the reciprocal lower-frequency bound for the old fee.
This depends only on the original signals, sectors and markers. -/
def oldFee : ℝ :=
  ∑ l, ∑ j, (R l).I.mass * max 0
    (psi (((R l).old j).D.lo / ((R l).old j).D.hi) +
      (Win.marker (R l).I (((R l).old j).g ∘ (R l).z)
        ((R l).typed.post ((R l).old j).g)).rms)

theorem oldFee_nonneg : 0 ≤ oldFee R := by
  refine Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun _ _ => ?_
  exact mul_nonneg (R l).I.mass_pos.le (le_max_left ..)

theorem before_fee_le (T : ℝ) {M : ℝ} (hM : 0 < M)
    (hlo : ∀ l j u, u ∈ ((R l).old j).D → M ≤ u) :
    (before R T).fee ≤ (1 / M) * oldFee R := by
  simp only [before, Row.original, stack, test, Test.win, map_sum, Test.fee_run,
    Cmd.fee, oldFee, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => ?_
  let D := ((R l).old j).D
  have hw : D.width ≤ 1 / M :=
    (sub_le_self _ (one_div_pos.mpr D.hi_pos).le).trans
      (one_div_le_one_div_of_le hM (hlo l j _ D.lo_mem))
  rw [mul_comm (1 / M), mul_right_comm]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (le_max_right ..) (R l).I.mass_pos.le)
    hw D.width_pos.le (mul_nonneg (R l).I.mass_pos.le (le_max_left ..))

omit [Finite X] in
theorem restoration_scale (a p : ℝ) :
    restoration R (a * p) = a * restoration R p := by
  simp only [restoration, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem before_loss_le (T : ℝ) {M κ w : ℝ} (hM : 0 < M)
    (hlo : ∀ l j u, u ∈ ((R l).old j).D → M ≤ u) (hκ : 0 ≤ κ) (hw : 0 ≤ w) (p : ℝ) :
    κ * (before R T).fee / w + restoration R (κ * p / M) ≤
      (κ / M) * (oldFee R / w + restoration R p) := by
  rw [show κ * p / M = κ / M * p by ring, restoration_scale, mul_add]
  apply add_le_add_left
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (before_fee_le R T hM hlo) hκ) hw).trans_eq (by ring)

end TwoBand.Calibration.Period
