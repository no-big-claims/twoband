import TwoBand.Calibration.CorrectedPrice
import TwoBand.Calibration.CorrectedMarkers

/-!
Comparison through all the selected levels, with exact division between
levels. A single intermediate shadow is used at each junction, for every
subsequent choice of pricing system and output tests.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {F K Y : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ C θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}
    [Fintype Y] (r : CorrectedRoute U Y) {Z : Type} {I : Sector} {tree : GateTree} {η : ℝ}
    {n : ℕ} {ta : TreeAngle tree η I} {idx : Z → LeafPath tree → Fin n → Y}
    {T m : ℝ} {D₁ D₂ : Polynomial ℝ} {err : ℝ → ℝ}

variable (rs : List (CorrectedRoute U Y))

def finishAt : List (CorrectedRoute U Y) → MarkerState K Y → MarkerState K Y
  | [], a => a
  | x :: xs, a => finishAt xs (x.endAt a)

def visits : List (CorrectedRoute U Y) → Finset ℕ
  | [] => ∅
  | x :: xs => x.supports x.order ∪ visits xs

def costSteps : List (CorrectedRoute U Y) → ℕ
  | [] => 0
  | x :: xs => x.order.length + 1 + costSteps xs

/-- Only the size tests for the actual intermediate alphabets are used. -/
def AllSizes (T m : ℝ) (D₁ D₂ : Polynomial ℝ) :
    List (CorrectedRoute U Y) → MarkerState K Y → Prop
  | [], _ => True
  | x :: xs, a => x.Sizes T m D₁ D₂ x.order a ∧ AllSizes T m D₁ D₂ xs (x.endAt a)

omit [Fintype Y] in
theorem costSteps_le : costSteps rs ≤ rs.length * (Fintype.card F * k * e + 1) := by
  induction rs with
  | nil => simp [costSteps]
  | cons x xs ih =>
    rw [costSteps,x.order_count,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (Nat.add_le_add_right
      (Nat.mul_le_mul_right e (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) _)


variable [IsGalois ℚ K] [Fintype Z] {q : ℕ} [NeZero q]

set_option maxHeartbeats 1500000 in
theorem sequence (a : MarkerState K Y)
    (ho : rs.Pairwise (fun x y => y.level < x.level))
    (h : ∀ x ∈ rs, x.Bounds C T err)
    (hold : ∀ x ∈ rs, ∀ y z, x.Earlier C x.order.head? ((a.R y).old z).D)
    (hsectors : ∀ j b d, (a.R (idx j b d)).I = ta.leafSec b)
    (hmasks : ∀ x ∈ rs, ∃ action : F → LeafPath tree → Prop,
      ∀ f j b d, x.active f (idx j b d) ↔ action f b)
    (hs : AllSizes T m D₁ D₂ rs a)
    (d : 𝓞 K) (B : Z → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    {H : ℝ} (hH : 0 ≤ H) (hdepth : 3 ^ tree.height * H ≤ T) (hm : 0 < m)
    (hr : 0 ≤ err G) (ra : Original a.R d ta idx B H)
    (ha : ra.C.err ≤ exp (-G) * m / 2) :
    ∃ rb : Original (finishAt rs a).R d ta idx B H,
      ∀ (sys : System K) (N : Type) [Fintype N] (b : N → Output K (Z × Fin q)),
        (∀ i p, p ∈ visits rs → (b i).Good p) → (∀ i, (b i).h ≤ H) →
        normalized a.R d ta idx B ra sys T m b - costSteps rs * loss D₁ D₂ err G ≤
          normalized (finishAt rs a).R d ta idx B rb sys T m b := by
  induction rs generalizing a with
  | nil =>
    rw [finishAt,costSteps]
    exact ⟨ra,fun _ _ _ _ _ _ => by simp⟩
  | cons x xs ih =>
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp ho
    obtain ⟨action,hmk⟩ := hmasks x List.mem_cons_self
    have hh := h x List.mem_cons_self
    rw [AllSizes] at hs
    have tags : ∀ j b d, ((x.endAt a).R (idx j b d)).I = ta.leafSec b :=
      fun j b d => (x.result_sector x.order a _).trans (hsectors j b d)
    have old : ∀ y ∈ xs, ∀ z i, y.Earlier C y.order.head? (((x.endAt a).R z).old i).D :=
      fun y hy => x.propagate y a x.order hh (hl y hy) y.order.head?
        (hold y (List.mem_cons_of_mem _ hy))
    obtain ⟨mid,hmid⟩ := ready_of_tags d B (x.endAt a) (G := G) hH hm tags
    obtain ⟨rb,last⟩ := ih (x.endAt a) ht (fun y hy => h y (List.mem_cons_of_mem _ hy))
      old tags (fun y hy => hmasks y (List.mem_cons_of_mem _ hy)) hs.2 mid hmid
    rw [finishAt,visits,costSteps]
    refine ⟨rb,?_⟩
    intro sys N inst b hf hht
    have first := x.compare_level d B a hh (hold x List.mem_cons_self) hsectors action hmk hs.1
      hH hdepth hm hr ra mid ha hmid sys b (fun i p hp => hf i p (mem_union_left _ hp)) hht
    rw [Nat.cast_add,add_mul,← sub_sub]
    exact (sub_le_sub first le_rfl).trans
      (last sys N b (fun i p hp => hf i p (mem_union_right _ hp)) hht)

/-- Comparison from the original packet with no pre-existing markers. -/
theorem compare (a : MarkerState K Y)
    (_hne : rs ≠ []) (ho : rs.Pairwise (fun x y => y.level < x.level))
    (h : ∀ x ∈ rs, x.Bounds C T err) (hraw : ∀ y, (a.R y).n = 0)
    (hsectors : ∀ j b d, (a.R (idx j b d)).I = ta.leafSec b)
    (hmasks : ∀ x ∈ rs, ∃ action : F → LeafPath tree → Prop,
      ∀ f j b d, x.active f (idx j b d) ↔ action f b)
    (hs : AllSizes T m D₁ D₂ rs a)
    (d : 𝓞 K) (B : Z → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    {H : ℝ} (hH : 0 ≤ H) (hdepth : 3 ^ tree.height * H ≤ T) (hm : 0 < m)
    (hr : 0 ≤ err G) :
    ∃ (ra : Original a.R d ta idx B H) (rb : Original (finishAt rs a).R d ta idx B H),
      ∀ (sys : System K) (N : Type) [Fintype N] (b : N → Output K (Z × Fin q)),
        (∀ i p, p ∈ visits rs → (b i).Good p) → (∀ i, (b i).h ≤ H) →
        normalized a.R d ta idx B ra sys T m b - costSteps rs * loss D₁ D₂ err G ≤
          normalized (finishAt rs a).R d ta idx B rb sys T m b := by
  obtain ⟨ra,ha⟩ := ready_of_tags d B a (G := G) hH hm hsectors
  refine ⟨ra,sequence rs a ho h ?_ hsectors hmasks hs d B hH hdepth hm hr ra ha⟩
  intro _ _ y z
  exact False.elim (Nat.not_lt_zero z.val (z.isLt.trans_eq (hraw y)))

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
