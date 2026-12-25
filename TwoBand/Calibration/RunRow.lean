import TwoBand.Calibration.PeriodChain
import TwoBand.Calibration.Representative

/-!
# Single pieces of a conjugate run (§7.4)

An active row receives one fresh marker at one split place. Every
other row uses the trivial quotient, unit multiplier and zero digit.
The mask depends only on the leaf across packets and input columns.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period

open Real NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K X Y : Type} [Field K] [NumberField K] {A : Env X}

private theorem run_mem (v : FinPlace K) (g : 𝓞 K ≃+* 𝓞 K) :
    (v.resPrime.val : 𝓞 K) ∈ v.asIdeal.comap g := by
  rw [Ideal.mem_comap, map_natCast]
  exact v.resPrime_mem

private theorem run_finite (v : FinPlace K) (g : 𝓞 K ≃+* 𝓞 K) :
    Finite (𝓞 K ⧸ v.asIdeal.comap g) := by
  apply (Ideal.absNorm_ne_zero_iff _).mp
  rw [Ne,Ideal.absNorm_eq_zero_iff]
  intro h
  have hp := run_mem v g
  rw [h, Ideal.mem_bot] at hp
  exact v.resPrime.property.ne_zero (by exact_mod_cast hp)

/-- Change only the fresh part. The old row, including its whole list
of previous markers, is retained definitionally. -/
def runRow (r : Row K X A) (v : FinPlace K) (g : 𝓞 K ≃+* 𝓞 K)
    (c : 𝓞 K) (D : Band) (active : Prop) : Row K X A :=
  { I := r.I
    z := r.z
    typed := r.typed
    P := if active then v.asIdeal.comap g else ⊤
    finite := by
      by_cases h : active
      · rw [ite_eq_left h]
        exact run_finite v g
      · rw [ite_eq_right h]
        infer_instance
    c := if active then c else 1
    rep := fun d => if active then digitRep v.resPrime.val d else 0
    hrep := by
      intro d
      split
      · rename_i h
        exact digitRep_mk _ (by rw [ite_eq_left h]; exact run_mem v g) d
      · rename_i h
        have : Subsingleton (𝓞 K ⧸ (if active then v.asIdeal.comap g else ⊤)) :=
          Ideal.Quotient.subsingleton_iff.mpr (ite_eq_right h)
        exact Subsingleton.elim _ _
    n := r.n
    old := r.old
    k := if active then 1 else 0
    g := fun _ => g.toRingHom
    s := fun _ => {0}
    D := fun _ _ => D }

abbrev runRows (R : Y → Row K X A) (v : FinPlace K) (g : 𝓞 K ≃+* 𝓞 K)
    (c : 𝓞 K) (D : Band) (mask : Y → Prop) :=
  fun y => runRow (R y) v g c D (mask y)

section
variable (r : Row K X A) (v : FinPlace K) (g : 𝓞 K ≃+* 𝓞 K)
    (c : 𝓞 K) (D : Band) (active : Prop)

/-- Each new entry on an active row is precisely the specified marker. -/
theorem runRow_forall_flattened (P : Marker K → Prop) :
    (∀ i, P ((runRow r v g c D active).flattened i)) ↔
      (∀ i, P (r.old i)) ∧ (active → P ⟨g.toRingHom,D⟩) := by
  rw [Row.forall_flattened]
  change ((∀ i, P (r.old i)) ∧
    ∀ _ : Fin (if active then 1 else 0), ∀ _ ∈ ({0} : Finset ℕ), P ⟨g.toRingHom,D⟩) ↔ _
  by_cases h : active <;> simp [h]

theorem runRow_rep_log (d : (runRow r v g c D active).Digit) (τ : K →+* ℂ) :
    log (max 1 ‖τ ((runRow r v g c D active).rep d : K)‖) ≤
      log (digitConstant K) + log (v.resPrime.val : ℝ) := by
  change log (max 1 ‖τ (↑(if active then digitRep v.resPrime.val d else 0) : K)‖) ≤ _
  split
  · exact digitRep_log v.resPrime.property.pos d τ
  · simp only [map_zero, norm_zero,
      max_eq_left zero_le_one, log_one]
    exact add_nonneg (log_nonneg (one_le_digitConstant K))
      (log_nonneg (by exact_mod_cast v.resPrime.property.pos))

theorem runRow_ideal : (runRow r v g c D active).P =
    ⨅ j, v.asIdeal.comap ((runRow r v g c D active).g j) := by
  change (if active then v.asIdeal.comap g else ⊤) =
    ⨅ _ : Fin (if active then 1 else 0), v.asIdeal.comap g
  by_cases h : active
  · have : Nonempty (Fin (if active then 1 else 0)) := by
      rw [ite_eq_left h]
      infer_instance
    exact (ite_eq_left h).trans iInf_const.symm
  · simp [h]

theorem runRow_generator (hc : v.asIdeal.comap g = Ideal.span {c}) :
    (runRow r v g c D active).P = Ideal.span {(runRow r v g c D active).c} := by
  change (if active then v.asIdeal.comap g else ⊤) = Ideal.span {if active then c else 1}
  by_cases h : active <;> simp [h,hc]

theorem runRow_independent : independent (runRow r v g c D active) v := by
  have : Subsingleton (Fin (runRow r v g c D active).k) := by
    change Subsingleton (Fin (if active then 1 else 0))
    by_cases h : active <;> simp only [h, ite_true, ite_false] <;> infer_instance
  exact fun _ _ ne => (ne (Subsingleton.elim _ _)).elim

end

variable (R : Y → Row K X A) (v : FinPlace K) (g : 𝓞 K ≃+* 𝓞 K)
    (c : 𝓞 K) (D : Band) (mask : Y → Prop) {T M U G : ℝ} {J : Type} {I : Sector}
    {t : GateTree} {η : ℝ} {k : ℕ} {ta : TreeAngle t η I} {idx : J → LeafPath t → Fin k → Y}

theorem run_placement (hc : v.asIdeal.comap g = Ideal.span {c})
    (hcover : Covers (v.resPrime.val : ℝ) (D : Set ℝ)) (hupper : D.hi ≤ U)
    (he : v.e = 1) (hf : v.f = 1) (hold : ∀ y j, M ≤ ((R y).old j).D.lo)
    (hU : 0 < U) (hgap : U * exp G ≤ M) (hT : 0 ≤ T)
    (hcap : T ≤ exp (G/2) * log (v.resPrime.val : ℝ)) :
    Placement (runRows R v g c D mask) v T M U G := by
  refine ⟨he,hf,fun y => runRow_ideal _ _ _ _ _ _, fun y => runRow_generator _ _ _ _ _ _ hc,
    fun y => runRow_independent _ _ _ _ _ _, ?_,fun _ _ _ _ => hupper,hold,hU,hgap,hT,hcap⟩
  intro y j
  change Covers _ (⋃ _ ∈ ({0} : Finset ℕ), (D : Set ℝ))
  simpa only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left] using hcover

theorem run_layout (action : LeafPath t → Prop) (hc : v.asIdeal.comap g = Ideal.span {c})
    (hsectors : ∀ j l u, (R (idx j l u)).I = ta.leafSec l)
    (hmask : ∀ j l u, mask (idx j l u) ↔ action l) :
    Layout (runRows R v g c D mask) ta idx v (fun l => if action l then c else 1) := by
  refine ⟨hsectors, ?_, ?_⟩
  · intro j l u
    change (if mask (idx j l u) then c else 1) = _
    simp only [hmask j l u]
  · intro l
    split
    · rw [← Ideal.mem_span_singleton, ← hc]
      exact run_mem _ _
    · exact one_dvd _

variable [Finite X] [Nonempty X] [Fintype Y] {m : ℝ} {P Q : Polynomial ℝ}

def runState : MarkerState K Y := ⟨X,A,runRows R v g c D mask⟩

/-- A complete singleton step with one active marker on selected leaves,
and no change in digits or markers on the other leaves. -/
theorem run_step {err : ℝ → ℝ} (action : LeafPath t → Prop)
    (hc : v.asIdeal.comap g = Ideal.span {c})
    (hcover : Covers (v.resPrime.val : ℝ) (D : Set ℝ))
    (hlen : D.len ≤ log (v.resPrime.val : ℝ) + err G) (hupper : D.hi ≤ U)
    (he : v.e = 1) (hf : v.f = 1) (hold : ∀ y j, M ≤ ((R y).old j).D.lo)
    (hU : 0 < U) (hgap : U * exp G ≤ M) (hT : 0 ≤ T)
    (hcap : T ≤ exp (G/2) * log (v.resPrime.val : ℝ))
    (hsectors : ∀ j l u, (R (idx j l u)).I = ta.leafSec l)
    (hmask : ∀ j l u, mask (idx j l u) ↔ action l)
    (hs : Controlled (runRows R v g c D mask) v T m G P Q)
    (S : Y → Row K (X × Digits (runRows R v g c D mask)) (A.prod (tags (runRows R v g c D mask)))) :
    Steps ta idx T m G P Q err (runState R v g c D mask)
      ((runState R v g c D mask).next S) {v.resPrime.val} 1 := by
  refine Steps.single (runState R v g c D mask) S (run_placement R v g c D mask hc hcover hupper he hf hold hU hgap hT hcap)
    (run_layout R v g c D mask action hc hsectors hmask) hs ?_
  intro y j
  change ∑ _ ∈ ({0} : Finset ℕ), D.len ≤ _
  simpa only [Finset.sum_singleton] using hlen

end TwoBand.Calibration.Period
