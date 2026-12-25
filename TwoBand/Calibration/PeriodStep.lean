import TwoBand.Calibration.ColdPackets
import TwoBand.Calibration.BackgroundIso
import OAI.NumberTheory.Beal.Cone
import OAI.NumberTheory.Beal.Bose.Existence
import OAI.NumberTheory.Beal.Profile.Existence

/-!
The finite §7.4 comparison with the intermediate positive scale eliminated.
The parameters of the two systems of auxiliary readings are fixed
before the output taps and the pricing system are chosen.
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

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
    {X : Type} [Finite X] [Nonempty X]
    {A : Env X}
variable {J N : Type} [Fintype J] [Fintype N]
    {I : Sector} {t : GateTree} {η : ℝ} {q : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle t η I} {H : ℝ}
    {F : Type} [Fintype F] {T M : ℝ} (R : F → Row K X A)
    {k : ℕ} (δ : 𝓞 K) (ta : TreeAngle t η I)
    (idx : J → LeafPath t → Fin k → F) (B : J → LeafPath t → Matrix (Fin q) (Fin k) (𝓞 K))

/-- All data for one band placement. The hypotheses are arithmetic or
geometric. There is no auxiliary reading, price or limiting assumption. -/
structure Placement (v : FinPlace K) (T M M' G : ℝ) : Prop where
  split_e : v.e = 1
  split_f : v.f = 1
  ideal : ∀ l, (R l).P = ⨅ j, v.asIdeal.comap ((R l).g j)
  generator : ∀ l, (R l).P = Ideal.span {(R l).c}
  distinct : ∀ l, independent (R l) v
  cover : ∀ l j, Covers (v.resPrime.val : ℝ) (⋃ i ∈ (R l).s j, ((R l).D j i : Set ℝ))
  new_upper : ∀ l j i, i ∈ (R l).s j → ((R l).D j i).hi ≤ M'
  old_lower : ∀ l j, M ≤ ((R l).old j).D.lo
  positive : 0 < M'
  gap : M' * exp G ≤ M
  nonneg : 0 ≤ T
  cap : T ≤ exp (G/2) * log (v.resPrime.val : ℝ)

variable {M' G : ℝ}

omit [Finite X] [Nonempty X] [Fintype F] in
theorem Placement.good {R : F → Row K X A} (h : Placement R v T M M' G) (l : F) :
    (R l).Good v (midScale M' G) T M := by
  obtain ⟨hc,hd⟩ := principal (R l) v (h.ideal l) (h.generator l)
  refine ⟨h.ideal l,hc,hd,h.cover l,?_,?_⟩
  · intro j i hi u hu
    exact midScale_span h.positive h.nonneg h.cap (hu.2.le.trans (h.new_upper l j i hi))
  · exact fun j _ hu => (h.old_lower l j).trans hu.1

/-- The extra scalar may have factors away from the selected prime.
Only the local depth at that prime enters the restoration cost. -/
structure Admissible (v : FinPlace K) (T M M' G : ℝ) (p : ℕ) : Prop where
  split_e : v.e = 1
  split_f : v.f = 1
  unit : ∃ N : ℕ, Nat.Coprime N v.resPrime.val ∧ p = v.resPrime.val * N
  good : ∀ l, (R l).Good v (midScale M' G) T M p
  distinct : ∀ l, independent (R l) v
  positive : 0 < M'
  gap : M' * exp G ≤ M
  nonneg : 0 ≤ T

omit [Finite X] [Nonempty X] [Fintype F] in
theorem Placement.admissible {R : F → Row K X A} (h : Placement R v T M M' G) :
    Admissible R v T M M' G v.resPrime.val :=
  ⟨h.split_e,h.split_f,⟨1,Nat.coprime_one_left _, (Nat.mul_one _).symm⟩,
    h.good,h.distinct,h.positive,h.gap,h.nonneg⟩

abbrev Original (H : ℝ) := Family A δ ta H (fun j => input δ R (idx j) (B j))
abbrev Enlarged (H : ℝ) := Family (A.prod (tags R)) δ ta H
  (fun j => enlargedInput δ R (idx j) (B j))

/-- The arithmetic layout of the packets is shared by the two lists. -/
structure Layout (v : FinPlace K) (c : LeafPath t → 𝓞 K) (p : ℕ := v.resPrime.val) : Prop where
  sectors : ∀ j l u, (R (idx j l u)).I = ta.leafSec l
  common : ∀ j l u, (R (idx j l u)).c = c l
  divisor : ∀ l, c l ∣ (p : 𝓞 K)

set_option maxHeartbeats 650000 in
theorem cold_packets (h : Placement R v T M M' G)
    {c : LeafPath t → 𝓞 K} (hc : Layout R ta idx v c)
    (hH : 0 ≤ H) (hdepth : 3 ^ t.height * H ≤ T)
    (r : Original R δ ta idx B H) (r' : Enlarged R δ ta idx B H)
    (P : System K) (b : N → Request K (J × Fin q) I)
    (hm : ∀ i, (b i).m = 0 ∨ v.resPrime.val.Coprime (b i).m) (hh : ∀ i, (b i).h ≤ H)
    (len : ∀ l, Fin (R l).k → ℕ → ℝ) {ρ : ℝ}
    (hlen : ∀ l j, ∑ i ∈ (R l).s j, len l j i ≤ log (v.resPrime.val : ℝ) + ρ) :
    r.netPrice (before R T) b P.C + debit R T len ≤
      r'.netPrice (afterStep R T) b P.C +
        (r.C.err + r'.C.err + midScale M' G / M * markerCost R v + ρ * roundingWeight R T) := by
  have := Cone.costs
  have := bose
  have := profiles
  obtain ⟨hM,hκ,_⟩ := midScale_bounds h.positive h.gap
  exact cold_debit R r r' P hκ hM h.nonneg hH hdepth h.good h.split_e h.split_f h.distinct
    c hc.divisor (fun j => digitInput δ R (idx j) (B j))
    (fun j => input_eq δ R (idx j) (B j) c (hc.common j)) b hm hh len hlen

set_option maxHeartbeats 650000 in
theorem choose_packets {c : LeafPath t → 𝓞 K} (hc : Layout R ta idx v c)
    (hH : 0 ≤ H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : Original R δ ta idx B H) (r' : Enlarged R δ ta idx B H),
      r.C.err + r'.C.err ≤ ε := by
  obtain ⟨r, hr⟩ := family_exists (ta := ta)
    (fun j => input_typed δ R (idx j) (B j) ta (hc.sectors j)) hH (half_pos hε)
  obtain ⟨r', hr'⟩ := family_exists (ta := ta)
    (fun j => enlargedInput_typed δ R (idx j) (B j) ta (hc.sectors j)) hH (half_pos hε)
  exact ⟨r,r',by linarith⟩

end TwoBand.Calibration.Period
