import TwoBand.Calibration.LevelRoute

/-!
A full level of the zero-scale comparison. Follow the actual ordered
runs, carrying every previously installed marker and every digit, then
finish at the prime for the symbol. This includes the empty-run case.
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

/-- Slot-independent hypotheses needed for the calibrated comparison.
The estimates at the successive alphabets are stated in Sizes. -/
structure Bounds (C T : ℝ) (err : ℝ → ℝ) : Prop where
  shift : ∀ y, ShiftOK C G ε (r.shift y)
  offset : ∀ f, ShiftOK C G ε (r.offset f)
  fresh : ∀ y i, amount U.Z.P e r.symbol.val (r.source y i) ε ≤ err G
  rounding : 2 * ε ≤ err G
  nonneg : 0 ≤ T
  cap : T ≤ exp (G/2) * r.finalPrime.lp
  caps : ∀ b, T ≤ exp (G/2) * (U.q b).val.lp

/-- After a singleton, the new marker list is admissible at the next
instruction, whether that is another singleton or the completion. -/
theorem move (a : MarkerState K Y) (i : RunKey F k e) (xs : List (RunKey F k e))
    (h : r.Bounds C T err) (hi : r.symbol.val < group U.Z.P (label U.Z.P i))
    (ho : ∀ j ∈ xs, r.rank j < r.rank i)
    (hold : ∀ y z, r.Earlier C (some i) ((a.R y).old z).D) :
    ∀ y z, r.Earlier C xs.head? (((r.After a i).R y).old z).D := by
  let N := parked (r.prepare (some i) a)
  have old : ∀ y z, BeforeSlot U.Z.placed r.level (label U.Z.P i) C ((a.R y).old z).D := hold
  cases xs with
  | nil =>
    exact prior_after_run a.R ((U.q i.1).val.place σ i.2) (g i.1.1) ((U.data i.1).c i.2)
      (r.active i.1.1) N hi (h.offset i.1.1) old
  | cons j ys =>
    exact before_after_run a.R ((U.q i.1).val.place σ i.2) (g i.1.1) ((U.data i.1).c i.2)
      (r.active i.1.1) N (a' := label U.Z.P j) (l' := r.level)
      (ho j List.mem_cons_self) (h.offset i.1.1) old

variable [IsGalois ℚ K]

set_option maxHeartbeats 1300000 in
theorem steps (a : MarkerState K Y) (xs : List (RunKey F k e))
    (h : r.Bounds C T err)
    (hx : ∀ i ∈ xs, r.symbol.val < group U.Z.P (label U.Z.P i))
    (ho : xs.Pairwise (fun i j => r.rank j < r.rank i))
    (hold : ∀ y z, r.Earlier C xs.head? ((a.R y).old z).D)
    (hsectors : ∀ j b d, (a.R (idx j b d)).I = ta.leafSec b)
    (action : F → LeafPath tree → Prop)
    (hmask : ∀ f j b d, r.active f (idx j b d) ↔ action f b)
    (hsize : r.Sizes T m D₁ D₂ xs a) :
    Steps ta idx T m G D₁ D₂ err (r.prepare xs.head? a) (r.result xs a)
      (r.primes xs) (xs.length + 1) := by
  induction xs generalizing a with
  | nil =>
    have hp : periods (lp K bad) U.Z.p r.symbol.val =
        log (r.finalPrime.v.resPrime.val : ℝ) := periods_at _ _ _
    exact U.Z.placed.completionStep r.level r.candidate r.source r.shift a.R r.finalPrime.v σ
      (Nat.le_of_lt_succ r.symbol.isLt) hp (fun y => (h.shift y).1) h.fresh hold
      r.finalPrime.he r.finalPrime.hf h.nonneg (hp.symm ▸ h.cap) hsectors hsize
      (parked (r.prepare none a))
  | cons i xs ih =>
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp ho
    rw [Sizes] at hsize
    have second := ih (r.After a i) (fun j hj => hx j (List.mem_cons_of_mem _ hj)) ht
      (r.move a i xs h (hx i List.mem_cons_self) hl hold) hsectors hsize.2
    have first : Steps ta idx T m G D₁ D₂ err (r.prepare (some i) a)
        (r.prepare xs.head? (r.After a i)) {(U.q i.1).val.v.resPrime.val} 1 := by
      rw [After,commute]
      exact U.Z.placed.conjugateStep r.level (label U.Z.P i) (r.offset i.1.1) a.R
        (U.data i.1) i.2 (r.active i.1.1) (action i.1.1) (U.window i.1).1 (U.window i.1).2
        h.rounding (h.offset i.1.1) hold h.nonneg (h.caps i.1) hsectors (hmask i.1.1)
        hsize.1 (r.write xs.head? (parked (r.prepare (some i) a)))
    rw [List.length_cons,← Nat.add_comm 1 (xs.length + 1)]
    exact first.append second

end TwoBand.Calibration.Period.Schedule.Route
