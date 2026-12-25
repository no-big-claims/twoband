import TwoBand.Calibration.PeriodCost

/-!
# Period inputs and the leaf matrices (§7.4)

The independent residues change each scalar row before the rectangular
matrix at its leaf. The common multiplier commutes with the matrix, so
the change in a transformed leaf is a function of its digits alone.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period

open NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Width
open scoped BigOperators Classical Matrix

variable {K : Type} [Field K] [NumberField K]
  {q b : ℕ} [NeZero q] {t : GateTree} {X F : Type} [Fintype F] {A : Env X}

section Transform

variable (δ : 𝓞 K) (R : F → Row K X A) (idx : LeafPath t → Fin b → F)
  (M : LeafPath t → Matrix (Fin q) (Fin b) (𝓞 K))

/-- The selected old rows after the leaf matrix. -/
def input (l : LeafPath t) (x : X) : BatchRing K q δ :=
  ⟨M l *ᵥ fun k => (R (idx l k)).z x⟩

/-- The enlarged rows use their own independent digits before the matrix. -/
def enlargedInput (l : LeafPath t) (x : X × Digits R) : BatchRing K q δ :=
  ⟨M l *ᵥ fun k => (R (idx l k)).change (fun d => d (idx l k)) x⟩

def digitInput (l : LeafPath t) (d : Digits R) : BatchRing K q δ :=
  ⟨M l *ᵥ fun k => (R (idx l k)).rep (d (idx l k))⟩

omit [Fintype F] in
theorem sub_input_eq (c : LeafPath t → 𝓞 K) (hc : ∀ l k, (R (idx l k)).c = c l)
    (l : LeafPath t) (x : X × Digits R) :
    enlargedInput δ R idx M l x - BatchRing.scalar (c l) * input δ R idx M l x.1 =
      digitInput δ R idx M l x.2 := by
  let a := fun k => (R (idx l k)).z x.1
  let d := fun k => (R (idx l k)).rep (x.2 (idx l k))
  have hv : (enlargedInput δ R idx M l x).coeff = M l *ᵥ (c l • a + d) := by
    refine congrArg (M l *ᵥ ·) ?_
    funext k
    simp only [Row.change, hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, d]
  apply BatchRing.ext
  funext k
  rw [BatchRing.sub_coeff, BatchRing.scalar_mul_coeff, hv, Matrix.mulVec_add,
    Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_sub_cancel_left _ _

omit [Fintype F] in
theorem input_eq (c : LeafPath t → 𝓞 K) (hc : ∀ l k, (R (idx l k)).c = c l)
    (l : LeafPath t) (w : X) (d : Digits R) :
    enlargedInput δ R idx M l (w,d) =
      BatchRing.scalar (c l) * input δ R idx M l w + digitInput δ R idx M l d := by
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp (sub_input_eq δ R idx M c hc l (w,d))

variable {η : ℝ} {S : Sector} (ta : TreeAngle t η S)

omit [Fintype F] [NeZero q] in
theorem input_typed (hI : ∀ l k, (R (idx l k)).I = ta.leafSec l) (l : LeafPath t) :
    A.Typed (ta.leafSec l) (input δ R idx M l) := by
  intro x y he
  apply BatchRing.ext
  apply congrArg (M l *ᵥ ·)
  funext k
  exact (R (idx l k)).typed (by rw [hI]; exact he)

omit [NeZero q] in
theorem enlargedInput_typed (hI : ∀ l k, (R (idx l k)).I = ta.leafSec l) (l : LeafPath t) :
    (A.prod (tags R)).Typed (ta.leafSec l) (enlargedInput δ R idx M l) := by
  intro x y he
  apply BatchRing.ext
  apply congrArg (M l *ᵥ ·)
  funext k
  exact (R (idx l k)).change_typed (component R (idx l k)) (by rw [hI]; exact he)

end Transform

end TwoBand.Calibration.Period
