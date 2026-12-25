import TwoBand.Calibration.PeriodControl
import TwoBand.Calibration.PeriodDecay

/-!
Chains of period steps. Endpoints carry the actual alphabet and its
sector labels. Every transition uses the preceding enlarged coordinates
as its old inputs. We can use one common shadow at every junction and
cancel the intermediate normalized costs exactly.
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
    {J F : Type} [Fintype F] [Fintype J] {I : Sector} {t : GateTree} {η : ℝ} {k q : ℕ}
    [NeZero q] {ta : TreeAngle t η I} {idx : J → LeafPath t → Fin k → F}
    {T H m G : ℝ} {P Q : Polynomial ℝ} {ρ : ℝ → ℝ}

/-- The current inputs, before adjoining the next independent digits. -/
structure MarkerState (K F : Type) [Field K] [NumberField K] where
  X : Type
  [finite : Finite X]
  [nonempty : Nonempty X]
  A : Env X
  R : F → Row K X A

attribute [instance] MarkerState.finite MarkerState.nonempty

def MarkerState.next (a : MarkerState K F)
    (S : F → Row K (a.X × Digits a.R) (a.A.prod (tags a.R))) : MarkerState K F :=
  ⟨_,_,updated a.R S⟩

/-- A nonempty finite sequence of prescribed steps. The index set of
positive scalars records exactly where a finite target must allow cancellation. -/
inductive Steps (ta : TreeAngle t η I) (idx : J → LeafPath t → Fin k → F)
    (T m G : ℝ) (P Q : Polynomial ℝ) (ρ : ℝ → ℝ) :
    MarkerState K F → MarkerState K F → Finset ℕ → ℕ → Prop
  | supported (a : MarkerState K F)
      (S : F → Row K (a.X × Digits a.R) (a.A.prod (tags a.R)))
      {v : FinPlace K} {M M' : ℝ} {c : LeafPath t → 𝓞 K}
      {p : ℕ} (h : Admissible a.R v T M M' G p) (hc : Layout a.R ta idx v c p)
      (hs : Controlled a.R v T m G P Q)
      (hlen : ∀ l j, ∑ i ∈ (a.R l).s j, addedLen a.R l j i ≤
        log (v.resPrime.val : ℝ) + ρ G) :
      Steps ta idx T m G P Q ρ a (a.next S) {p} 1
  | append {a b d : MarkerState K F} {s s' : Finset ℕ} {n n' : ℕ}
      (first : Steps ta idx T m G P Q ρ a b s n)
      (last : Steps ta idx T m G P Q ρ b d s' n') :
      Steps ta idx T m G P Q ρ a d (s ∪ s') (n+n')

omit [Fintype J] in
theorem Steps.single (a : MarkerState K F)
      (S : F → Row K (a.X × Digits a.R) (a.A.prod (tags a.R)))
      {v : FinPlace K} {M M' : ℝ} {c : LeafPath t → 𝓞 K}
      (h : Placement a.R v T M M' G) (hc : Layout a.R ta idx v c)
      (hs : Controlled a.R v T m G P Q)
      (hlen : ∀ l j, ∑ i ∈ (a.R l).s j, addedLen a.R l j i ≤
        log (v.resPrime.val : ℝ) + ρ G) :
      Steps ta idx T m G P Q ρ a (a.next S) {v.resPrime.val} 1 :=
  .supported a S h.admissible hc hs hlen

variable (δ : 𝓞 K) (B : J → LeafPath t → Matrix (Fin q) (Fin k) (𝓞 K))
    {a d : MarkerState K F} {s : Finset ℕ} {n : ℕ}

/-- A single choice of a small-error shadow works for every permitted
output test. The requested precision depends on the gap and reporting
unit alone. -/
def MarkerState.Ready (a : MarkerState K F) (ta : TreeAngle t η I)
    (idx : J → LeafPath t → Fin k → F) (H m G : ℝ) : Prop :=
  ∃ r : Original a.R δ ta idx B H, r.C.err ≤ exp (-G) * m / 2

omit [Fintype F] in
theorem ready_of_tags (a : MarkerState K F) (hH : 0 ≤ H) (hm : 0 < m)
    (h : ∀ j l u, (a.R (idx j l u)).I = ta.leafSec l) :
    MarkerState.Ready δ B a ta idx H m G := by
  exact family_exists (ta := ta)
    (fun j => input_typed δ a.R (idx j) (B j) ta (h j)) hH
    (half_pos (mul_pos (exp_pos _) hm))

theorem Steps.ready (chain : Steps ta idx T m G P Q ρ a d s n) (hH : 0 ≤ H) (hm : 0 < m) :
    MarkerState.Ready δ B a ta idx H m G ∧ MarkerState.Ready δ B d ta idx H m G := by
  induction chain with
  | supported a S h hc hs hlen =>
    exact ⟨ready_of_tags δ B a hH hm hc.sectors, ready_of_tags δ B (a.next S) hH hm hc.sectors⟩
  | append _ _ ih ih' => exact ⟨ih.1,ih'.2⟩

set_option maxHeartbeats 1300000 in
/-- Each junction uses exactly the same price, background, marker
multiplicities and output taps on the two sides. There is no cost
for changing choices of shadows at a junction. -/
theorem Steps.compare (chain : Steps ta idx T m G P Q ρ a d s n)
    (hH : 0 ≤ H) (hdepth : 3 ^ t.height * H ≤ T) (hm : 0 < m) (hr : 0 ≤ ρ G)
    (r : Original a.R δ ta idx B H) (r' : Original d.R δ ta idx B H)
    (h₁ : r.C.err ≤ exp (-G) * m / 2) (h₂ : r'.C.err ≤ exp (-G) * m / 2)
    (sys : System K) {N : Type} [Fintype N] (b : N → Output K (J × Fin q))
    (hf : ∀ i p, p ∈ s → (b i).Good p) (hh : ∀ i, (b i).h ≤ H) :
    normalized a.R δ ta idx B r sys T m b - n * loss P Q ρ G ≤
      normalized d.R δ ta idx B r' sys T m b := by
  induction chain with
  | @supported a S v M M' c p h hc hs hlen =>
    have he := error_le_supported a.R h hs hm hr
      (show r.C.err + r'.C.err ≤ exp (-G) * m by linarith only [h₁,h₂])
    have hn := period_comparison_supported a.R δ ta idx B h hc hH hdepth r r' sys b
      (fun i => hf i p (Finset.mem_singleton_self _)) hh hlen S hm
    rw [Nat.cast_one,one_mul]
    exact (sub_le_sub le_rfl he).trans hn
  | @append a z d s s' n n' first last ih ih' =>
    obtain ⟨mid,hmid⟩ := (Steps.ready δ B first hH hm).2
    have hu := ih r mid h₁ hmid (fun i p hp => hf i p (Finset.mem_union_left _ hp))
    have hv := ih' mid r' hmid h₂ (fun i p hp => hf i p (Finset.mem_union_right _ hp))
    rw [Nat.cast_add,add_mul,← sub_sub]
    exact (sub_le_sub hu le_rfl).trans hv

/-- Uniform in the pricing system, number of output taps and test maps.
All endpoints are chosen before the pricing system and output tests. -/
theorem Steps.uniform (chain : Steps ta idx T m G P Q ρ a d s n)
    (hH : 0 ≤ H) (hdepth : 3 ^ t.height * H ≤ T) (hm : 0 < m) (hr : 0 ≤ ρ G) :
    ∃ (r : Original a.R δ ta idx B H) (r' : Original d.R δ ta idx B H),
      ∀ (sys : System K) (N : Type) [Fintype N] (b : N → Output K (J × Fin q)),
        (∀ i p, p ∈ s → (b i).Good p) → (∀ i, (b i).h ≤ H) →
        normalized a.R δ ta idx B r sys T m b - n * loss P Q ρ G ≤
          normalized d.R δ ta idx B r' sys T m b := by
  obtain ⟨⟨r,h₁⟩,⟨r',h₂⟩⟩ := Steps.ready δ B chain hH hm
  exact ⟨r,r',fun sys _ _ b hf hh =>
    Steps.compare δ B chain hH hdepth hm hr r r' h₁ h₂ sys b hf hh⟩

/-- Even after summing over polynomially many steps, the same
uniform loss decays faster than any fixed inverse power. -/
theorem chain_negligible (P Q D : Polynomial ℝ) (h : Negligible ρ)
    {steps : ℝ → ℕ} (hs : ∀ᶠ G in atTop, (steps G : ℝ) ≤ D.eval G) :
    Negligible (fun G => (steps G : ℝ) * loss P Q ρ G) :=
  (loss_negligible P Q h).mul_steps D hs

end TwoBand.Calibration.Period
