import TwoBand.Calibration.RunRow
import TwoBand.Calibration.CorrectedDigits

/-!
Singleton steps with auxiliary factors. The support integer `p*N`
controls cancellation in output tests. The digit lift of each row can
use a separate factor coprime to `p`. The latter does not change the
digit ideal, the markers or the support integer.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period

open Real NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K X Y : Type} [Field K] [NumberField K] {A : Env X}

section
variable (b : Row K X A) (v : FinPlace K) (g : 𝓞 K ≃+* 𝓞 K)
    (c : 𝓞 K) (D : Band) (active : Prop) (r : ℕ) (hr : r.Coprime v.resPrime.val)

/-- Change the digit lift alone. In particular inactive rows still
add zero in the trivial quotient and do not move the old input. -/
def correctedRow : Row K X A :=
  { runRow b v g c D active with
    rep := fun d => if active then scaledDigitRep v.resPrime.val r d else 0
    hrep := by
      intro d
      split
      · rename_i h
        apply scaledDigitRep_mk _ hr
        change (v.resPrime.val : 𝓞 K) ∈ (if active then v.asIdeal.comap g else ⊤)
        rw [ite_eq_left h,Ideal.mem_comap,map_natCast]
        exact v.resPrime_mem
      · rename_i h
        have : Subsingleton (𝓞 K ⧸ (runRow b v g c D active).P) :=
          Ideal.Quotient.subsingleton_iff.mpr (ite_eq_right h)
        exact Subsingleton.elim _ _ }

theorem correctedRow_rep_dvd (d : (correctedRow b v g c D active r hr).Digit) :
    (r : 𝓞 K) ∣ (correctedRow b v g c D active r hr).rep d := by
  change (r : 𝓞 K) ∣ if active then scaledDigitRep v.resPrime.val r d else 0
  split
  · exact scaledDigitRep_dvd _ _ _
  · exact dvd_zero _

theorem correctedRow_rep_log (d : (correctedRow b v g c D active r hr).Digit)
    (ρ : K →+* ℂ) :
    log (max 1 ‖ρ ((correctedRow b v g c D active r hr).rep d : K)‖) ≤
      log (r : ℝ) + (log (digitConstant K) + log (v.resPrime.val : ℝ)) := by
  change log (max 1 ‖ρ (↑(if active then scaledDigitRep v.resPrime.val r d else 0) : K)‖) ≤ _
  split
  · have hpos : 0 < r := Nat.pos_of_ne_zero fun hz =>
      v.resPrime.property.coprime_iff_not_dvd.mp hr.symm (hz ▸ dvd_zero _)
    exact scaledDigitRep_log v.resPrime.property.pos hpos d ρ
  · simp only [map_zero,norm_zero,max_eq_left zero_le_one,log_one]
    exact add_nonneg (log_natCast_nonneg _) (add_nonneg
      (log_nonneg (one_le_digitConstant K)) (log_natCast_nonneg _))

theorem correctedRow_forall_flattened (P : Marker K → Prop) :
    (∀ i, P ((correctedRow b v g c D active r hr).flattened i)) ↔
      (∀ i, P (b.old i)) ∧ (active → P ⟨g.toRingHom,D⟩) := by
  rw [Row.forall_flattened]
  exact ((runRow b v g c D active).forall_flattened P).symm.trans
    (runRow_forall_flattened b v g c D active P)

end

variable (R : Y → Row K X A) (v : FinPlace K) (g : 𝓞 K ≃+* 𝓞 K)
    (c : 𝓞 K) (D : Band) (mask : Y → Prop) (r : Y → ℕ)
    (hr : ∀ y, (r y).Coprime v.resPrime.val)
    {T M U G : ℝ} {J : Type} {I : Sector} {t : GateTree} {η : ℝ} {k N : ℕ}
    {ta : TreeAngle t η I} {idx : J → LeafPath t → Fin k → Y}

abbrev correctedRows :=
  fun y => correctedRow (R y) v g c D (mask y) (r y) (hr y)

theorem correctedRows_rep_dvd (y : Y) (d : (correctedRows R v g c D mask r hr y).Digit) :
    (r y : 𝓞 K) ∣ (correctedRows R v g c D mask r hr y).rep d :=
  correctedRow_rep_dvd (R y) v g c D (mask y) (r y) (hr y) d

/-- The factor left after dividing the new lift by its row scale is
uniformly bounded in all embeddings, without any dependence on that scale. -/
theorem correctedRows_rep_factor (y : Y) (d : (correctedRows R v g c D mask r hr y).Digit) :
    ∃ z : 𝓞 K, (correctedRows R v g c D mask r hr y).rep d = (r y : 𝓞 K) * z ∧
      ∀ ρ : K →+* ℂ, ‖ρ (z : K)‖ ≤ digitConstant K * v.resPrime.val := by
  by_cases h : mask y
  · exact ⟨unscaledDigitRep v.resPrime.val (r y) d, ite_eq_left h,
      unscaledDigitRep_bound v.resPrime.property.pos _ _⟩
  · refine ⟨0, (ite_eq_right h).trans (mul_zero _).symm, fun ρ => ?_⟩
    simp only [map_zero,norm_zero]
    exact mul_nonneg (zero_le_one.trans (one_le_digitConstant K)) (Nat.cast_nonneg _)

theorem corrected_admissible (hc : c ∈ v.asIdeal.comap g)
    (hd : c ∣ ((v.resPrime.val * N : ℕ) : 𝓞 K)) (hN : N.Coprime v.resPrime.val)
    (hcover : Covers (v.resPrime.val : ℝ) (D : Set ℝ)) (hupper : D.hi ≤ U)
    (he : v.e = 1) (hf : v.f = 1) (hold : ∀ y j, M ≤ ((R y).old j).D.lo)
    (hU : 0 < U) (hgap : U * exp G ≤ M) (hT : 0 ≤ T)
    (hcap : T ≤ exp (G/2) * log (v.resPrime.val : ℝ)) :
    Admissible (correctedRows R v g c D mask r hr) v T M U G (v.resPrime.val * N) := by
  refine ⟨he,hf,⟨N,hN,rfl⟩,?_,fun y => runRow_independent (R y) v g c D (mask y),
    hU,hgap,hT⟩
  intro y
  refine ⟨runRow_ideal (R y) v g c D (mask y),?_,?_,?_,?_,?_⟩
  · change (if mask y then c else 1) ∈ (if mask y then v.asIdeal.comap g else ⊤)
    by_cases h : mask y <;> simp [h,hc]
  · change (if mask y then c else 1) ∣ _
    split
    · exact hd
    · exact one_dvd _
  · intro j
    change Covers _ (⋃ _ ∈ ({0} : Finset ℕ), (D : Set ℝ))
    simpa only [Finset.mem_singleton,Set.iUnion_iUnion_eq_left] using hcover
  · intro j i hi u hu
    exact midScale_span hU hT hcap (hu.2.le.trans hupper)
  · intro j u hu
    exact (hold y j).trans hu.1

theorem corrected_layout (action : LeafPath t → Prop)
    (hd : c ∣ ((v.resPrime.val * N : ℕ) : 𝓞 K))
    (hsectors : ∀ j l u, (R (idx j l u)).I = ta.leafSec l)
    (hmask : ∀ j l u, mask (idx j l u) ↔ action l) :
    Layout (correctedRows R v g c D mask r hr) ta idx v
      (fun l => if action l then c else 1) (v.resPrime.val * N) := by
  refine ⟨hsectors, ?_, ?_⟩
  · intro j l u
    change (if mask (idx j l u) then c else 1) = _
    simp only [hmask j l u]
  · intro l
    split
    · exact hd
    · exact one_dvd _

variable [Finite X] [Nonempty X] [Fintype Y] {m : ℝ} {P Q : Polynomial ℝ}

def correctedState : MarkerState K Y := ⟨X,A,correctedRows R v g c D mask r hr⟩

omit [Nonempty X] in
theorem corrected_controlled_iff :
    Controlled (correctedRows R v g c D mask r hr) v T m G P Q ↔
      Controlled (runRows R v g c D mask) v T m G P Q :=
  ⟨fun h => ⟨h.old,h.fresh⟩,fun h => ⟨h.old,h.fresh⟩⟩

/-- A single step with coprime correction. The only required ideal
condition on the multiplier is membership. No principal generator of
the place ideal is assumed. The geometric period remains log p. -/
theorem corrected_step {err : ℝ → ℝ} (action : LeafPath t → Prop)
    (hc : c ∈ v.asIdeal.comap g)
    (hd : c ∣ ((v.resPrime.val * N : ℕ) : 𝓞 K)) (hN : N.Coprime v.resPrime.val)
    (hcover : Covers (v.resPrime.val : ℝ) (D : Set ℝ))
    (hlen : D.len ≤ log (v.resPrime.val : ℝ) + err G) (hupper : D.hi ≤ U)
    (he : v.e = 1) (hf : v.f = 1) (hold : ∀ y j, M ≤ ((R y).old j).D.lo)
    (hU : 0 < U) (hgap : U * exp G ≤ M) (hT : 0 ≤ T)
    (hcap : T ≤ exp (G/2) * log (v.resPrime.val : ℝ))
    (hsectors : ∀ j l u, (R (idx j l u)).I = ta.leafSec l)
    (hmask : ∀ j l u, mask (idx j l u) ↔ action l)
    (hs : Controlled (correctedRows R v g c D mask r hr) v T m G P Q)
    (S : Y → Row K (X × Digits (correctedRows R v g c D mask r hr))
      (A.prod (tags (correctedRows R v g c D mask r hr)))) :
    Steps ta idx T m G P Q err (correctedState R v g c D mask r hr)
      ((correctedState R v g c D mask r hr).next S) {v.resPrime.val * N} 1 := by
  refine Steps.supported (correctedState R v g c D mask r hr) S
    (corrected_admissible R v g c D mask r hr hc hd hN hcover hupper he hf hold hU hgap hT hcap)
    (corrected_layout R v g c D mask r hr action hd hsectors hmask) hs ?_
  intro y j
  change ∑ _ ∈ ({0} : Finset ℕ), D.len ≤ _
  simpa only [Finset.sum_singleton] using hlen

end TwoBand.Calibration.Period
