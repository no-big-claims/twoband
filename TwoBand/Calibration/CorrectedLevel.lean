import TwoBand.Calibration.CorrectedAssembly
import TwoBand.Calibration.CorrectedRows
import TwoBand.Calibration.ScaledCompletion
import TwoBand.Calibration.LevelRoute

/-!
One complete corrected level. Every singleton occurs in the required
frequency order, which can interleave several conjugate runs. All
the digits of a row use the same product of auxiliary factors, including
the final completion digit. No contiguity of any run is assumed.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule

open Real NumberField Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open scoped Classical

variable {F K Y : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ C θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}

/-- A packet layout specifies which pair supplies each row and conjugate.
The level index increases with frequency. -/
structure CorrectedRoute (U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε) (Y : Type) where
  level : Fin L
  candidate : Fin J
  symbol : Fin (k+1)
  source : Y → Fin e → F
  shift : Y → ℝ
  offset : F → ℝ

namespace CorrectedRoute
open Route (parked advance)
variable (r : CorrectedRoute U Y)

def active (f : F) (y : Y) := ∃ i, r.source y i = f

def factor (y : Y) := U.correction r.symbol (fun f => r.active f y)

def finalPrime := U.Z.p (some r.symbol)

def place (i : RunKey F k e) := (U.q i.1).toRawSplit.place σ i.2

theorem factor_run (i : RunKey F k e) (y : Y) :
    (r.factor y).Coprime (place (U := U) i).resPrime.val := by
  rw [place,RawSplit.place_prime]
  exact U.correction_fresh _ _ _

theorem factor_final (y : Y) : (r.factor y).Coprime r.finalPrime.v.resPrime.val :=
  U.correction_fresh _ _ _

def single (i : RunKey F k e) :=
  singletonBand U.Z.P U.Z.t r.level (label U.Z.P i) (r.offset i.1.1) ε

def rank := U.Z.placed.rank r.level

def Earlier (C : ℝ) (o : Option (RunKey F k e)) : Band → Prop :=
  match o with
  | none => Prior U.Z.P U.Z.t r.level r.symbol.val C G ε
  | some i => BeforeSlot U.Z.placed r.level (label U.Z.P i) C

def write {X : Type} {E : Env X} (o : Option (RunKey F k e))
    (rows : Y → Row K X E) : Y → Row K X E :=
  match o with
  | none => BandFamily.install (scaledCompletion rows r.finalPrime.v σ r.factor r.factor_final)
      (assigned U.Z.P U.Z.t r.level r.candidate r.symbol.val r.source r.shift ε)
  | some i => correctedRows rows (place (U := U) i) (g i.1.1)
      ((U.data i.1).c i.2) (r.single i) (r.active i.1.1) r.factor (r.factor_run i)

def prepare (o : Option (RunKey F k e)) (a : MarkerState K Y) : MarkerState K Y :=
  ⟨a.X,a.A,r.write o a.R⟩

variable [Fintype Y]

/-- Exact equality is needed to append comparisons with different
pending prime and band data, including the last singleton. -/
lemma commute (o : Option (RunKey F k e)) (a : MarkerState K Y) :
    r.prepare o (advance a) = a.next (r.write o (parked a)) := by
  cases o <;> rfl

def After (a : MarkerState K Y) (i : RunKey F k e) := advance (r.prepare (some i) a)

/-- Check the two numerical size bounds at the actual inputs reached
by the list. There are no placement, covering or price assumptions here. -/
def Sizes (T m : ℝ) (D₁ D₂ : Polynomial ℝ) :
    List (RunKey F k e) → MarkerState K Y → Prop
  | [], a => Controlled (completionRows a.R r.finalPrime.v σ) r.finalPrime.v T m G D₁ D₂
  | i :: xs, a => Controlled (r.prepare (some i) a).R
      (place (U := U) i) T m G D₁ D₂ ∧ Sizes T m D₁ D₂ xs (r.After a i)

def result : List (RunKey F k e) → MarkerState K Y → MarkerState K Y
  | [], a => advance (r.prepare none a)
  | i :: xs, a => result xs (r.After a i)

def supports : List (RunKey F k e) → Finset ℕ
  | [] => {r.finalPrime.v.resPrime.val}
  | i :: xs => {(U.q i.1).v.resPrime.val * (U.data i.1).N} ∪ supports xs

variable {Z : Type} {I : Sector} {tree : GateTree} {η : ℝ}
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
  cap : T ≤ exp (G/2) * r.finalPrime.weight
  caps : ∀ b, T ≤ exp (G/2) * (U.q b).weight

/-- After a singleton, the new marker list is admissible at the next
instruction, whether that is another singleton or the completion. -/
theorem move (a : MarkerState K Y) (i : RunKey F k e) (xs : List (RunKey F k e))
    (h : r.Bounds C T err) (hi : r.symbol.val < group U.Z.P (label U.Z.P i))
    (ho : ∀ j ∈ xs, r.rank j < r.rank i)
    (hold : ∀ y z, r.Earlier C (some i) ((a.R y).old z).D) :
    ∀ y z, r.Earlier C xs.head? (((r.After a i).R y).old z).D := by
  have old : ∀ y z, BeforeSlot U.Z.placed r.level (label U.Z.P i) C ((a.R y).old z).D := hold
  intro y
  refine (correctedRow_forall_flattened (a.R y) (place (U := U) i) (g i.1.1) ((U.data i.1).c i.2)
    (r.single i) (r.active i.1.1 y) (r.factor y) (r.factor_run i y)
      (fun z => r.Earlier C xs.head? z.D)).mpr ?_
  cases xs with
  | nil => exact ⟨fun z => (old y z).prior hi,fun _ =>
      .same _ _ hi (h.offset i.1.1).2⟩
  | cons j ys =>
    have hlt : U.Z.placed.idx (r.level,.inr (label U.Z.P j)) <
        U.Z.placed.idx (r.level,.inr (label U.Z.P i)) := ho j List.mem_cons_self
    exact ⟨fun z => (old y z).lower hlt,fun _ =>
      .singleton _ _ _ hlt (h.offset i.1.1)⟩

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
      (r.supports xs) (xs.length + 1) := by
  induction xs generalizing a with
  | nil =>
    have hp : periods Fresh.weight U.Z.p r.symbol.val =
        log (r.finalPrime.v.resPrime.val : ℝ) := periods_at _ _ _
    exact U.Z.placed.scaledCompletionStep r.level r.candidate r.source r.shift a.R r.finalPrime.v σ r.factor r.factor_final
      (Nat.le_of_lt_succ r.symbol.isLt) hp (fun y => (h.shift y).1) h.fresh hold
      r.finalPrime.he r.finalPrime.hf h.nonneg (hp.symm ▸ h.cap) hsectors hsize
      (parked (r.prepare none a))
  | cons i xs ih =>
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp ho
    rw [Sizes] at hsize
    have second := ih (r.After a i) (fun j hj => hx j (List.mem_cons_of_mem _ hj)) ht
      (r.move a i xs h (hx i List.mem_cons_self) hl hold) hsectors hsize.2
    have first : Steps ta idx T m G D₁ D₂ err (r.prepare (some i) a)
        (r.prepare xs.head? (r.After a i)) {(U.q i.1).v.resPrime.val * (U.data i.1).N} 1 := by
      rw [After,commute]

      let q := U.q i.1
      let d := U.data i.1
      let w := place (U := U) i
      have hw : w.resPrime.val = q.v.resPrime.val := q.toRawSplit.place_prime σ i.2
      have hp : 1 < (q.v.resPrime.val : ℝ) := by exact_mod_cast q.v.resPrime.property.one_lt
      obtain ⟨hl',hu⟩ := U.window i.1
      obtain ⟨hcov,hlen⟩ := U.Z.placed.run_geometry r.level (label U.Z.P i) (r.offset i.1.1)
        hp hl' hu h.rounding
      have hN := q.coprime d.pos d.le
      have hs := h.caps i.1
      have hv : log (w.resPrime.val : ℝ) = q.weight := by rw [hw]; rfl
      have hstep := corrected_step a.R w (g i.1.1) (d.c i.2) (r.single i) (r.active i.1.1)
        r.factor (r.factor_run i) (action i.1.1) (N := d.N) (d.mem i.2)
        (by rw [hw]; exact d.divisor i.2) (hw.symm ▸ hN) (by rw [hw]; exact hcov)
        (by rw [hw]; exact hlen) le_rfl (q.toRawSplit.place_e σ i.2) (q.toRawSplit.place_f σ i.2)
        (fun y z => BeforeSlot.gap (hold y z) (h.offset i.1.1)) (Band.hi_pos _) le_rfl
        h.nonneg (by rw [hv]; exact hs) hsectors (hmask i.1.1) hsize.1
        (r.write xs.head? (parked (r.prepare (some i) a)))
      rw [hw] at hstep
      exact hstep
    rw [List.length_cons,← Nat.add_comm 1 (xs.length + 1)]
    exact first.append second

end CorrectedRoute
end TwoBand.Calibration.Period.Schedule
