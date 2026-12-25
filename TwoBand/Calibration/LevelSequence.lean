import TwoBand.Calibration.LevelProgram
import TwoBand.Calibration.LevelMarkers

/-!
Run any nonempty descending sequence of levels, carrying the enlarged
inputs across the boundaries. The same array works for every sequence
of candidate and symbol choices. The selected dimensions and sector tags
are the only layout data shared across the comparison.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.Route

open Real NumberField Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {F K Y : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J : ℕ} {u v τ ξ C θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : Assembly A k L J bad g σ θ δ u v τ ξ W G ε C₀}
    [Fintype Y] (r : Route U Y) {Z : Type} {I : Sector} {tree : GateTree} {η : ℝ}
    {n : ℕ} {ta : TreeAngle tree η I} {idx : Z → LeafPath tree → Fin n → Y}
    {T m : ℝ} {D₁ D₂ : Polynomial ℝ} {err : ℝ → ℝ}

variable [IsGalois ℚ K] (rs : List (Route U Y))

set_option maxHeartbeats 1500000 in
theorem sequence (a : MarkerState K Y)
    (hne : rs ≠ []) (ho : rs.Pairwise (fun x y => y.level < x.level))
    (h : ∀ x ∈ rs, x.Bounds C T err)
    (hold : ∀ x ∈ rs, ∀ y z, x.Earlier C x.order.head? ((a.R y).old z).D)
    (hsectors : ∀ j b d, (a.R (idx j b d)).I = ta.leafSec b)
    (hmasks : ∀ x ∈ rs, ∃ action : F → LeafPath tree → Prop,
      ∀ f j b d, x.active f (idx j b d) ↔ action f b)
    (hs : AllSizes T m D₁ D₂ rs a) :
    Steps ta idx T m G D₁ D₂ err (startAt rs a) (finishAt rs a) (visits rs) (costSteps rs) := by
  induction rs generalizing a with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp ho
    obtain ⟨action,ha⟩ := hmasks x List.mem_cons_self
    have hh := h x List.mem_cons_self
    rw [AllSizes] at hs
    have first := x.one_level a hh (hold x List.mem_cons_self) hsectors action ha hs.1
    have tags : ∀ j b d, ((x.endAt a).R (idx j b d)).I = ta.leafSec b :=
      fun j b d => (x.result_sector x.order a _).trans (hsectors j b d)
    have old : ∀ y ∈ xs, ∀ z i, y.Earlier C y.order.head? (((x.endAt a).R z).old i).D :=
      fun y hy => x.propagate y a x.order hh (hl y hy) y.order.head?
        (hold y (List.mem_cons_of_mem _ hy))
    rw [startAt,finishAt,visits,costSteps]
    by_cases hx : xs = []
    · subst xs
      rw [finishAt,visits,union_empty,costSteps,Nat.add_zero]
      exact first
    · have last := ih (x.endAt a) hx ht (fun y hy => h y (List.mem_cons_of_mem _ hy))
        old tags (fun y hy => hmasks y (List.mem_cons_of_mem _ hy)) hs.2
      cases xs with
      | nil => contradiction
      | cons y ys => exact (y.next_stage first).append last

set_option maxHeartbeats 1300000 in
/-- The uniform zero-scale comparison for the concrete schedule, starting
from a packet without old markers. The polynomial controls are required
only on the alphabets reached by that schedule. -/
theorem compare [Fintype Z] {q : ℕ} [NeZero q] (a : MarkerState K Y)
    (hne : rs ≠ []) (ho : rs.Pairwise (fun x y => y.level < x.level))
    (h : ∀ x ∈ rs, x.Bounds C T err) (hraw : ∀ y, (a.R y).n = 0)
    (hsectors : ∀ j b d, (a.R (idx j b d)).I = ta.leafSec b)
    (hmasks : ∀ x ∈ rs, ∃ action : F → LeafPath tree → Prop,
      ∀ f j b d, x.active f (idx j b d) ↔ action f b)
    (hs : AllSizes T m D₁ D₂ rs a)
    (d : 𝓞 K) (B : Z → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    {H : ℝ} (hH : 0 ≤ H) (hdepth : 3 ^ tree.height * H ≤ T) (hm : 0 < m)
    (hr : 0 ≤ err G) :
    ∃ (r₁ : Original (startAt rs a).R d ta idx B H)
      (r₂ : Original (finishAt rs a).R d ta idx B H),
      ∀ (sys : System K) (N : Type) [Fintype N] (b : N → Output K (Z × Fin q)),
        (∀ i p, p ∈ visits rs → (b i).Good p) → (∀ i, (b i).h ≤ H) →
        normalized (startAt rs a).R d ta idx B r₁ sys T m b -
            costSteps rs * loss D₁ D₂ err G ≤
          normalized (finishAt rs a).R d ta idx B r₂ sys T m b := by
  apply Steps.uniform d B _ hH hdepth hm hr
  apply sequence rs a hne ho h _ hsectors hmasks hs
  intro _ _ y z
  exact False.elim (Nat.not_lt_zero z.val (z.isLt.trans_eq (hraw y)))

end TwoBand.Calibration.Period.Schedule.Route
