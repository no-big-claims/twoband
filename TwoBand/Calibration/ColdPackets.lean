import TwoBand.Calibration.FamilyPrice
import TwoBand.Calibration.PeriodFee
import TwoBand.Calibration.PeriodScale

/-!
Zero-scale comparison of a period step (§7.4) for a finite set of
packets. No restriction is put on the number of linear output taps.
The auxiliary readings on either side are kept fixed.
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

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {X : Type} [Finite X] [Nonempty X]
    {A : Env X}
variable {J N : Type} [Fintype J] [Fintype N]
    {I : Sector} {t : GateTree} {η : ℝ} {q : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle t η I} {H : ℝ}
    {F : Type} [Fintype F] {T M : ℝ} (R : F → Row K X A)

def markerCost (v : FinPlace K) : ℝ :=
  oldFee R / v.place.weight + restoration R (log (v.resPrime.val : ℝ))

def roundingWeight (T : ℝ) : ℝ :=
  ∑ l, (R l).I.mass * T * (R l).k

variable {x : J → LeafPath t → X → BatchRing K q δ}
    {x' : J → LeafPath t → X × Digits R → BatchRing K q δ}
    (r : Family A δ ta H x) (r' : Family (A.prod (tags R)) δ ta H x')

set_option maxHeartbeats 650000 in
/-- Fixed shadows, arbitrary permitted tests, no change of input or
output coordinates between the warm and cold bounds. -/
theorem cold_family [Profiles] (P : System K) (hκ : 0 < κ)
    (hM : 0 < M) (hT : 0 ≤ T) (hH : 0 ≤ H) (hdepth : 3 ^ t.height * H ≤ T)
    (hg : ∀ l, (R l).Good v κ T M) (he : v.e = 1) (hf : v.f = 1)
    (c : LeafPath t → 𝓞 K) (hp : ∀ l, c l ∣ (v.resPrime.val : 𝓞 K))
    (noise : J → LeafPath t → Digits R → BatchRing K q δ)
    (hx : ∀ j l w d, x' j l (w,d) = BatchRing.scalar (c l) * x j l w + noise j l d)
    (b : N → Request K (J × Fin q) I)
    (hm : ∀ i, (b i).m = 0 ∨ v.resPrime.val.Coprime (b i).m) (hh : ∀ i, (b i).h ≤ H) :
    r.netPrice (before R T) b P.C + capacity R T ≤
      r'.netPrice (afterStep R T) b P.C +
        (r.C.err + r'.C.err + κ / M * markerCost R v) := by
  have hw (L : ScaledModel v κ) :
      r.price L (before R T) b + Asymptotic.const L.U (capacity R T) ≤
        r'.price L (afterStep R T) b + Asymptotic.const L.U
          (r.C.err + r'.C.err + restoration R (κ * log (v.resPrime.val : ℝ) / M)) := by
    have hs := sends_family R r r' L hH hdepth c hp noise hx b hm hh
    have h := warm_shadows R hM hT hg he hf zero_le_one zero_le_one hs
    rw [one_mul,one_mul, ← sub_add_eq_add_sub] at h
    exact h
  have h := r.transfer_price_zero (before R T) b P hκ r' (afterStep R T)
    (before_pure R T) (after_pure R T) hw
  rw [Family.listTest,family_fee, ← mul_div_assoc] at h
  have hc := before_loss_le R T hM (fun j => (hg j).hM) hκ.le v.place.weight_pos.le
    (log (v.resPrime.val : ℝ))
  unfold markerCost
  linarith only [h,hc]

omit [Finite X] [Nonempty X] in
lemma rounding (ρ : ℝ) :
    (∑ l, (R l).I.mass * T * ((R l).k * ρ)) = ρ * roundingWeight R T := by
  rw [roundingWeight,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The same comparison with the nominal log lengths charged, so
the period gain can be subtracted from the marker budget. -/
theorem cold_debit [Profiles] (P : System K) (hκ : 0 < κ)
    (hM : 0 < M) (hT : 0 ≤ T) (hH : 0 ≤ H) (hdepth : 3 ^ t.height * H ≤ T)
    (hg : ∀ l, (R l).Good v κ T M) (he : v.e = 1) (hf : v.f = 1)
    (hi : ∀ l, independent (R l) v)
    (c : LeafPath t → 𝓞 K) (hp : ∀ l, c l ∣ (v.resPrime.val : 𝓞 K))
    (noise : J → LeafPath t → Digits R → BatchRing K q δ)
    (hx : ∀ j l w d, x' j l (w,d) = BatchRing.scalar (c l) * x j l w + noise j l d)
    (b : N → Request K (J × Fin q) I)
    (hm : ∀ i, (b i).m = 0 ∨ v.resPrime.val.Coprime (b i).m) (hh : ∀ i, (b i).h ≤ H)
    (len : ∀ l, Fin (R l).k → ℕ → ℝ) {ρ : ℝ}
    (hlen : ∀ l j, ∑ i ∈ (R l).s j, len l j i ≤ log (v.resPrime.val : ℝ) + ρ) :
    r.netPrice (before R T) b P.C + debit R T len ≤
      r'.netPrice (afterStep R T) b P.C +
        (r.C.err + r'.C.err + κ / M * markerCost R v + ρ * roundingWeight R T) := by
  have ha := cold_family R r r' P hκ hM hT hH hdepth hg he hf c hp noise hx b hm hh
  have hb := debit_le R hg hf hi hT hlen
  rw [rounding] at hb
  linarith only [ha,hb]

end TwoBand.Calibration.Period
