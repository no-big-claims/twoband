import TwoBand.Calibration.MarkerGeometry
import TwoBand.Calibration.SignalGrowth
import TwoBand.Calibration.StepCounts

/-!
Uniform bounds on the actual marker states at every prefix of a corrected
program. The counter counts singletons and completions, with no charge for
the division between levels. Both empty runs and empty histories are allowed.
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
    [Fintype Y] {d P S H B jmax T₀ : ℝ}
    {T m : ℝ} {D₁ D₂ : Polynomial ℝ} {err : ℝ → ℝ}

/-- Common geometric bounds. No property of the intermediate signals
or states enters here. -/
structure SizeRange (U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε)
    (d P : ℝ) : Prop where
  positive : 0 < d
  cut : d ≤ δ
  run : d ≤ u / 2 / e
  raw : ∀ f s, s ≤ k → ∀ D ∈ A f s, d ≤ D.len
  margin : 2 * ε ≤ 1
  width : W + 1 ≤ P
  pos : 0 ≤ P
  constant : 0 ≤ C₀

def perStep (A : F → ℕ → Finset Band) (k e : ℕ) := (e+1) * roundingUnits A k e

def charge (_U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε) (P : ℝ) :=
  signalCharge K R k (Fintype.card F) C₀ P

/-- After j steps the logarithmic height and the marker count both
grow at most linearly in j. -/
structure SizeState (U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε)
    (d P S H : ℝ) (j : ℕ) (a : MarkerState K Y) : Prop where
  mass : (∑ y, (a.R y).I.mass) ≤ S
  count : ∀ y, (a.R y).n ≤ j * perStep A k e
  bands : ∀ y z, d ≤ ((a.R y).old z).D.len ∧ ((a.R y).old z).D.len ≤ P
  signal : Signal a (H + j * charge U P)

variable {j : ℕ} {a : MarkerState K Y}

theorem size_initial (ha : Signal a H) (h0 : ∀ y, (a.R y).n = 0)
    (hmass : (∑ y, (a.R y).I.mass) ≤ S) : SizeState U d P S H 0 a := by
  refine ⟨hmass,fun y => by simp [h0],?_,by simpa using ha⟩
  intro y z
  exact False.elim (Nat.not_lt_zero z.val (z.isLt.trans_eq (h0 y)))

omit [Fintype Y] in
theorem SizeRange.charge_nonneg (h : SizeRange U d P) : 0 ≤ charge U P :=
  signalCharge_nonneg K R k (Fintype.card F) h.constant h.pos

def stepPlace (r : CorrectedRoute U Y) (o : Option (RunKey F k e)) :=
  match o with
  | none => r.finalPrime.v
  | some i => place (U := U) i

omit [Fintype Y] in
theorem SizeRange.log_bound (h : SizeRange U d P) (r : CorrectedRoute U Y)
    (o : Option (RunKey F k e)) :
    log ((r.stepPlace o).resPrime.val : ℝ) ≤ P := by
  obtain ⟨hq,hp⟩ := prime_limits U h.margin
  cases o with
  | none => exact (hp r.symbol).trans h.width
  | some i =>
    simp only [stepPlace,place,RawSplit.place_prime]
    exact (hq i.1).trans h.width

set_option maxHeartbeats 950000 in
theorem SizeState.advance (b : SizeState U d P S H j a) (h : SizeRange U d P)
    (hH : 0 ≤ H) (r : CorrectedRoute U Y) (o : Option (RunKey F k e)) :
    SizeState U d P S H (j+1) (Route.advance (r.prepare o a)) := by
  have hcount (y : Y) := (occurrence_le r a o y).trans
    (Nat.add_le_add_right (b.count y) (perStep A k e))
  obtain ⟨hq,hp⟩ := prime_limits U h.margin
  have hs := signal_advance r a o
    (add_nonneg hH (mul_nonneg (Nat.cast_nonneg _) h.charge_nonneg)) h.constant h.pos
    (fun i => (hq i).trans h.width) ((hp r.symbol).trans h.width) b.signal
  refine ⟨?_,fun y => by rw [Nat.succ_mul]; exact hcount y,?_,?_⟩
  · cases o <;> exact b.mass
  · obtain ⟨h₁,h₂⟩ := band_limits r h.cut h.run h.raw h.margin
    intro y
    refine (((r.prepare o a).R y).forall_flattened
      (fun z => d ≤ z.D.len ∧ z.D.len ≤ P)).mpr ⟨?_,?_⟩
    · cases o <;> exact b.bands y
    · cases o with
      | none =>
        intro i z hz
        exact ⟨(h₂ y i z hz).1,(h₂ y i z hz).2.trans h.width⟩
      | some i => exact fun _ _ _ => ⟨(h₁ i).1,(h₁ i).2.trans h.width⟩
  · rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
    exact hs

/-- The factor extracted at a level boundary cannot enlarge any
embedding. All marker data are unchanged. -/
theorem SizeState.divide (r : CorrectedRoute U Y) (a : MarkerState K Y)
    (b : SizeState U d P S H j (r.result r.order a)) :
    SizeState U d P S H j (r.endAt a) :=
  ⟨b.mass,b.count,b.bands,signal_endAt r a b.signal⟩


/-- The two scalar inequalities suffice at *every* step up to the
counter limit, including each intermediate stage of a run. -/
structure CostBounds (U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε)
    (d P S H T m jmax : ℝ) (D₁ D₂ : Polynomial ℝ) : Prop where
  range : SizeRange U d P
  raw : 0 ≤ H
  depth : 0 ≤ T
  mass : 0 ≤ S
  old : S * (jmax * perStep A k e) *
    (markerSize d (H + jmax * charge U P) * (Module.finrank ℚ K : ℝ) + P * P) ≤
    |D₁.eval G| * m
  fresh : S * T * (↑(e+1) : ℝ) ≤ |D₂.eval G| * m

variable (b : CostBounds U d P S H T m jmax D₁ D₂)
include b

set_option maxHeartbeats 850000 in
theorem CostBounds.control (h : SizeState U d P S H j a) (hj : (j:ℝ) ≤ jmax)
    (r : CorrectedRoute U Y) (o : Option (RunKey F k e)) :
    Controlled (r.prepare o a).R (r.stepPlace o) T m G D₁ D₂ := by
  have hn := (Nat.cast_nonneg j).trans hj
  have hc := b.range.charge_nonneg
  have hP := b.range.pos
  have hS := b.mass
  let Z := H + jmax * charge U P
  have hz : 0 ≤ Z := add_nonneg b.raw (mul_nonneg hn hc)
  apply controlled_of_sizes _ b.depth b.range.positive hP hz
    (show 0 ≤ jmax * (perStep A k e : ℝ) by positivity) (Nat.cast_nonneg (e+1))
    (S := S)
  · cases o <;> exact h.mass
  · intro y
    have hu : ((a.R y).n : ℝ) ≤ jmax * (perStep A k e : ℝ) := by
      refine (Nat.cast_le.mpr (h.count y)).trans ?_
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _)
    cases o <;> exact hu
  · exact fun y => Nat.cast_le.mpr (r.prepare_k_le a o y)
  · cases o <;> exact fun y z => (h.bands y z).1
  · cases o <;> exact fun y z => (h.bands y z).2
  · have hs : Signal a Z := fun y ρ x =>
      (h.signal y ρ x).trans (add_le_add_right (mul_le_mul_of_nonneg_right hj hc) H)
    cases o <;> exact hs
  · refine le_trans ?_ b.old
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left (b.range.log_bound r o) hP) _)
      (by positivity)
  · exact b.fresh

set_option maxHeartbeats 1200000 in
theorem CostBounds.one_level (r : CorrectedRoute U Y) (xs : List (RunKey F k e))
    (h : SizeState U d P S H j a) (hl : (↑(j + (xs.length + 1)) : ℝ) ≤ jmax) :
    r.Sizes T m D₁ D₂ xs a ∧ SizeState U d P S H (j + (xs.length + 1)) (r.result xs a) := by
  induction xs generalizing a j with
  | nil =>
    have h₀ := b.control h ((Nat.cast_le.mpr (Nat.le_add_right _ _)).trans hl) r none
    exact ⟨⟨h₀.old,h₀.fresh⟩,h.advance b.range b.raw r none⟩
  | cons i xs ih =>
    have h₁ := b.control h ((Nat.cast_le.mpr (Nat.le_add_right _ _)).trans hl) r (some i)
    have he : j + ((i :: xs).length + 1) = j + 1 + (xs.length + 1) := by
      rw [List.length_cons]; omega
    rw [he] at hl ⊢
    obtain ⟨h₂,h₃⟩ := ih (h.advance b.range b.raw r (some i)) hl
    exact ⟨⟨h₁,h₂⟩,h₃⟩

/-- All prefix comparisons and the final height and marker bounds,
including the exact division at each level. -/
theorem CostBounds.induct_levels (rs : List (CorrectedRoute U Y))
    (h : SizeState U d P S H j a) (hl : (↑(j + costSteps rs) : ℝ) ≤ jmax) :
    AllSizes T m D₁ D₂ rs a ∧ SizeState U d P S H (j + costSteps rs) (finishAt rs a) := by
  induction rs generalizing a j with
  | nil => exact ⟨trivial,h⟩
  | cons r rs ih =>
    rw [costSteps,← Nat.add_assoc] at hl ⊢
    obtain ⟨h₁,h₂⟩ := b.one_level r r.order h ((Nat.cast_le.mpr (Nat.le_add_right _ _)).trans hl)
    obtain ⟨h₃,h₄⟩ := ih (SizeState.divide r a h₂) hl
    exact ⟨⟨h₁,h₃⟩,h₄⟩

end TwoBand.Calibration.Period.Schedule.CorrectedRoute

