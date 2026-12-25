import TwoBand.Calibration.PeriodChain

/-!
# Installing arbitrary finite band families in the period comparison

The labels in a log tiling may be cuts, runs, or prescribed intervals.
Each place of each row gets its own finite enumeration. Occurrences
with identical bands are kept separate for every additive count.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period
open Real NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith

structure BandFamily where
  n : ℕ
  D : ℕ → Band

namespace BandFamily

structure Good (b : BandFamily) (p ρ U : ℝ) : Prop where
  cover : Covers p (⋃ i ∈ Finset.range b.n, (b.D i : Set ℝ))
  length : ∑ i ∈ Finset.range b.n, (b.D i).len ≤ log p + ρ
  upper : ∀ i ∈ Finset.range b.n, (b.D i).hi ≤ U

section
variable {ι : Type} (s : Finset ι) (D : ι → Band)

/-- Index the occurrences by the initial segment of the naturals.
The fallback is never used by a marker in the row. -/
def enc : BandFamily :=
  ⟨s.card, fun i => if h : i < s.card then D (s.equivFin.symm ⟨i,h⟩) else default⟩

@[simp] theorem enc_n : (enc s D).n = s.card := rfl

theorem enc_fin (i : Fin s.card) : (enc s D).D i = D (s.equivFin.symm i) := by
  simp [enc, i.isLt]

theorem forall_enc (P : Band → Prop) :
    (∀ i ∈ Finset.range (enc s D).n, P ((enc s D).D i)) ↔ ∀ i ∈ s, P (D i) := by
  constructor
  · intro h i hi
    have hh := h (s.equivFin ⟨i,hi⟩) (Finset.mem_range.mpr (s.equivFin ⟨i,hi⟩).isLt)
    rw [enc_fin, Equiv.symm_apply_apply] at hh
    exact hh
  · intro h i hi
    let j : Fin s.card := ⟨i,Finset.mem_range.mp hi⟩
    change P ((enc s D).D j)
    rw [enc_fin]
    exact h _ (s.equivFin.symm j).property

theorem union_enc :
    (⋃ i ∈ Finset.range (enc s D).n, ((enc s D).D i : Set ℝ)) = ⋃ i ∈ s, (D i : Set ℝ) := by
  ext x
  rw [← not_iff_not]
  simp only [Set.mem_iUnion, not_exists]
  exact forall_enc s D (fun b => x ∉ (b : Set ℝ))

theorem sum_enc {Z : Type} [AddCommMonoid Z] (f : Band → Z) :
    ∑ i ∈ Finset.range (enc s D).n, f ((enc s D).D i) = ∑ i ∈ s, f (D i) := by
  rw [enc_n, ← Fin.sum_univ_eq_sum_range (fun i => f ((enc s D).D i))]
  simp only [enc_fin]
  exact (s.equivFin.symm.sum_comp (fun j => f (D j))).trans (Finset.sum_attach s (fun j => f (D j)))

theorem good_enc {p ρ U : ℝ} (hc : Covers p (⋃ i ∈ s, (D i : Set ℝ)))
    (hl : ∑ i ∈ s, (D i).len ≤ log p + ρ) (hu : ∀ i ∈ s, (D i).hi ≤ U) :
    (enc s D).Good p ρ U := by
  refine ⟨?_,?_,(forall_enc s D (fun b => b.hi ≤ U)).mpr hu⟩
  · rw [union_enc]
    exact hc
  · rw [sum_enc s D Band.len]
    exact hl

end

variable {K X F : Type} [Field K] [NumberField K] {A : Env X}
    (R : F → Row K X A) (bands : ∀ l, Fin (R l).k → BandFamily)
    {v : FinPlace K} {T M U G ρ : ℝ}

/-- Replace only the fresh marker indices and their bands. -/
def install (l : F) : Row K X A :=
  { R l with
    s := fun j => Finset.range (bands l j).n
    D := fun j => (bands l j).D }

theorem placement (hb : ∀ l j, (bands l j).Good (v.resPrime.val : ℝ) ρ U)
    (he : v.e = 1) (hf : v.f = 1)
    (hP : ∀ l, (R l).P = ⨅ j, v.asIdeal.comap ((R l).g j))
    (hgen : ∀ l, (R l).P = Ideal.span {(R l).c})
    (hi : ∀ l, independent (R l) v)
    (hold : ∀ l j, M ≤ ((R l).old j).D.lo) (hU : 0 < U)
    (hgap : U * exp G ≤ M) (hT : 0 ≤ T) (hcap : T ≤ exp (G/2) * log (v.resPrime.val : ℝ)) :
    Placement (install R bands) v T M U G :=
  ⟨he,hf,hP,hgen,hi,fun l j => (hb l j).cover,fun l j => (hb l j).upper,
    hold,hU,hgap,hT,hcap⟩

theorem hlen {p : ℝ} (hb : ∀ l j, (bands l j).Good p ρ U) :
    ∀ l j, ∑ i ∈ (install R bands l).s j, addedLen (install R bands) l j i ≤ log p + ρ :=
  fun l j => (hb l j).length

variable [Finite X] [Nonempty X] [Fintype F] {J : Type} {I : Sector}
    {t : GateTree} {η : ℝ} {k : ℕ} {ta : TreeAngle t η I} {idx : J → LeafPath t → Fin k → F}
    {c : LeafPath t → 𝓞 K} {m : ℝ} {P Q : Polynomial ℝ}

def state : MarkerState K F := ⟨X,A,install R bands⟩

omit [Finite X] [Nonempty X] in
/-- Fresh bands for the next step can be chosen after updating a row
and yield the very same state as choosing them before the update. -/
theorem install_updated (S : F → Row K (X × Digits R) (A.prod (tags R)))
    (nextBands : ∀ l, Fin (S l).k → BandFamily) :
    install (updated R S) nextBands = updated R (install S nextBands) := rfl

/-- A supplied family at each requested place produces a chain step.
The polynomial size bounds and packet layout use the original rows. -/
theorem step {err : ℝ → ℝ} (hb : ∀ l j, (bands l j).Good (v.resPrime.val : ℝ) (err G) U)
    (he : v.e = 1) (hf : v.f = 1)
    (hP : ∀ l, (R l).P = ⨅ j, v.asIdeal.comap ((R l).g j))
    (hgen : ∀ l, (R l).P = Ideal.span {(R l).c})
    (hi : ∀ l, independent (R l) v)
    (hold : ∀ l j, M ≤ ((R l).old j).D.lo) (hU : 0 < U)
    (hgap : U * exp G ≤ M) (hT : 0 ≤ T) (hcap : T ≤ exp (G/2) * log (v.resPrime.val : ℝ))
    (hc : Layout R ta idx v c) (hs : Controlled R v T m G P Q)
    (S : F → Row K (X × Digits R) (A.prod (tags R))) :
    Steps ta idx T m G P Q err (state R bands) ((state R bands).next S) {v.resPrime.val} 1 :=
  Steps.single (state R bands) S (placement R bands hb he hf hP hgen hi hold hU hgap hT hcap)
    (c := c) ⟨hc.sectors,hc.common,hc.divisor⟩ ⟨hs.old,hs.fresh⟩ (hlen R bands hb)

end BandFamily
end TwoBand.Calibration.Period
