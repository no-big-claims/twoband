import TwoBand.Calibration.PeriodPackets

/-!
# Cost of replacing a plane tap by a one-sided approximation

A common upward shift costs at most the mass times its height times
the logarithm of the alphabet size. This is uniform in the series.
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

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
  {G : Type} [Finite G] [AddCommGroup G]
  {P Q : Probe L I (fun _ => G)} {p : Plane} {ε : ℝ}

/-- The upper sandwich alone suffices for the one-sided defect. -/
theorem shift_defect (hε : 0 ≤ ε) (hq : Q ≤ P.shift (up ε)) :
    Q.defect P ≤ Asymptotic.const u (I.mass * ε * Real.log (Nat.card G)) := by
  have hs := P.defect_shift_le (up ε) 0
  rw [Probe.shift_zero, Probe.defect_tap] at hs
  have he : I.width (fun r => max (temp r (up ε) - temp r 0) 0) = I.mass * ε := by
    simp only [temp_up,temp_zero,sub_zero,max_eq_left hε,Sector.width_const]
  rw [he,Asymptotic.mk_const] at hs
  exact (Probe.defect_mono hq le_rfl).trans hs

theorem plane_defect (hε : 0 ≤ ε)
    (hq : Q ≤ (Probe.tap 0 ⊔ Probe.tap p).shift (up ε)) :
    Q.defect (Probe.tap 0 ⊔ Probe.tap p) ≤
      Asymptotic.const u (I.mass * ε * Real.log (Nat.card G)) :=
  shift_defect hε hq

variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
  {A : ∀ i, Env (X i)} {f : ∀ i, X i → G}

theorem plane_read_base (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (((Probe.tap 0 ⊔ Probe.tap p : Probe L I (fun _ => G))).read f : Read L A) =
      Read.tap p f := by
  rw [Probe.read_sup hf,Probe.read_tap hf,Probe.read_tap hf,Read.tap_zero,bot_sup_eq]

theorem plane_read_ub (hε : 0 ≤ ε)
    (hq : Q ≤ (Probe.tap 0 ⊔ Probe.tap p).shift (up ε))
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (Q.read f : Read L A).UB (Read.tap p f)
      (Asymptotic.const u (I.mass * ε * Real.log (Nat.card G))) := by
  rw [← plane_read_base (p := p) (L := L) hf]
  exact (Probe.read_ub hf _ _).weaken (plane_defect hε hq)

theorem plane_read_le (hq : Probe.tap 0 ⊔ Probe.tap p ≤ Q)
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (Read.tap p f : Read L A) ≤ Q.read f := by
  rw [← plane_read_base (p := p) (L := L) hf]
  exact Probe.read_mono hf hq

end TwoBand.Calibration.Period
