import TwoBand.Calibration.SplitAssembly
import TwoBand.Calibration.PlacedRun

/-!
Run the selected slots followed by the completion. At each junction
the next residue data can be installed after updating the current
alphabet or before. The two marker states are definitionally equal.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule

open Real NumberField Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {F K Y : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J : ℕ} {u v τ ξ C θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : Assembly A k L J bad g σ θ δ u v τ ξ W G ε C₀}

/-- A packet layout specifies which pair supplies each row and conjugate.
The level index increases with frequency. -/
structure Route (U : Assembly A k L J bad g σ θ δ u v τ ξ W G ε C₀) (Y : Type) where
  level : Fin L
  candidate : Fin J
  symbol : Fin (k+1)
  source : Y → Fin e → F
  shift : Y → ℝ
  offset : F → ℝ

namespace Route
variable (r : Route U Y)

def active (f : F) (y : Y) := ∃ i, r.source y i = f

def finalPrime := (U.Z.p (some r.symbol)).val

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
  | none => BandFamily.install (completionRows rows r.finalPrime.v σ)
      (assigned U.Z.P U.Z.t r.level r.candidate r.symbol.val r.source r.shift ε)
  | some i => runRows rows ((U.q i.1).val.place σ i.2) (g i.1.1)
      ((U.data i.1).c i.2) (r.single i) (r.active i.1.1)

def prepare (o : Option (RunKey F k e)) (a : MarkerState K Y) : MarkerState K Y :=
  ⟨a.X,a.A,r.write o a.R⟩

variable [Fintype Y]

/-- Temporary row with no pending step, used only to expose the enlarged
inputs between two instructions. The next write replaces its fresh data. -/
def parked (a : MarkerState K Y) (y : Y) :
    Row K (a.X × Digits a.R) (a.A.prod (tags a.R)) where
  I := (a.R y).I
  z := (a.R y).change (fun d => d y)
  typed := (a.R y).change_typed (component a.R y)
  P := ⊤
  finite := inferInstance
  c := 1
  rep := fun _ => 0
  hrep := fun _ => Subsingleton.elim _ _
  n := 0
  old := Fin.elim0
  k := 0
  g := Fin.elim0
  s := Fin.elim0
  D := Fin.elim0

def advance (a : MarkerState K Y) := a.next (parked a)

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
      ((U.q i.1).val.place σ i.2) T m G D₁ D₂ ∧ Sizes T m D₁ D₂ xs (r.After a i)

def result : List (RunKey F k e) → MarkerState K Y → MarkerState K Y
  | [], a => advance (r.prepare none a)
  | i :: xs, a => result xs (r.After a i)

def primes : List (RunKey F k e) → Finset ℕ
  | [] => {r.finalPrime.v.resPrime.val}
  | i :: xs => {(U.q i.1).val.v.resPrime.val} ∪ primes xs

omit [Fintype Y] in
lemma disjoint (xs : List (RunKey F k e)) : Disjoint (r.primes xs) bad := by
  induction xs with
  | nil => exact disjoint_singleton_left.mpr (U.Z.p (some r.symbol)).property
  | cons i xs ih =>
    rw [primes]
    exact disjoint_union_left.mpr ⟨disjoint_singleton_left.mpr (U.q i.1).property,ih⟩

end Route
end TwoBand.Calibration.Period.Schedule
