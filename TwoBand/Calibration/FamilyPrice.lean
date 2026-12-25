import TwoBand.Calibration.ShadowPrice

/-!
Net packet prices. The shadow itself may use arbitrary tilted readings.
On a simulated price system the net cost is defined via finite tap covers.
In any model it agrees exactly with the previously constructed price.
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

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y}
variable {J N : Type} [Fintype J] [Fintype N]
    {I : Sector} {t : GateTree} {η : ℝ} {q : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle t η I} {H : ℝ}
    {x : J → LeafPath t → X → BatchRing K q δ}
    {y : J → LeafPath t → Y → BatchRing K q δ}

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [NumberField K] in
theorem pull_pure {f : Y → X} (hf : B.Local A f) {m : Test K A} (hm : m.Pure) :
    (m.pull hf).Pure := by
  induction m using Test.induct2 with
  | zero => simp [Test.Pure]
  | tap =>
    rw [Test.tap,Test.pull_run,Cmd.pull]
    exact Test.all_tap _ _ _
  | win =>
    rw [Test.win,Test.pull_run,Cmd.pull]
    exact (Test.all_win ..).mpr ((Test.all_win ..).mp hm)
  | add a b ha hb =>
    obtain ⟨h₁,h₂⟩ := (Test.all_add _ _ _).mp hm
    rw [map_add]
    exact (Test.all_add _ _ _).mpr ⟨ha h₁,hb h₂⟩

namespace Family
variable (r : Family A δ ta H x) (m : Test K A) (b : N → Request K (J × Fin q) I)

def listTest : Test K (A.prod r.E) :=
  m.pull Env.local_fst + queries b r.typed

theorem list_pure (hm : m.Pure) : (r.listTest m b).Pure :=
  (Test.all_add ..).mpr ⟨pull_pure Env.local_fst hm,(taps b r.typed).pure⟩

/-- A single real number for each family and list, using the same
background in the joint test and the subtracted term. -/
def netPrice (p : TestPrice K) : ℝ :=
  (background r.C 1).net p (r.listTest m b)

theorem const_netPrice [Profiles] (L : ScaledModel v κ) :
    Asymptotic.const L.U (r.netPrice m b L.testPrice) = r.price L m b := by
  rw [netPrice, Background.const_net (approx_background r.C 1), listTest, Test.read_add,
    Test.read_pull]
  rfl

theorem transfer_price_zero [Profiles] (P : System K) (hκ : 0 < κ)
    (r' : Family B δ ta H y) (m' : Test K B) (hm : m.Pure) (hm' : m'.Pure)
    {D E : ℝ} (h : ∀ L : ScaledModel v κ,
      r.price L m b + Asymptotic.const L.U D ≤ r'.price L m' b + Asymptotic.const L.U E) :
    r.netPrice m b P.C + D ≤ r'.netPrice m' b P.C +
      (E + κ * ((r.listTest m b).fee / v.place.weight)) := by
  apply Background.cold P hκ (approx_background r.C 1) (approx_background r'.C 1)
    (r.list_pure m b hm) (r'.list_pure m' b hm')
  intro L
  simp only [listTest,Test.read_add,Test.read_pull]
  exact h L

end Family

omit [Finite X] [Nonempty X] in
theorem before_pure {F : Type} [Fintype F] (R : F → Row K X A) (T : ℝ) :
    (before R T).Pure := by
  unfold before Row.original stack
  exact (Test.all_sum ..).mpr fun _ _ => (Test.all_sum ..).mpr fun _ _ => pure _ _ _

omit [Finite X] [Nonempty X] in
theorem after_pure {F : Type} [Fintype F] (R : F → Row K X A) (T : ℝ) :
    (afterStep R T).Pure := by
  unfold afterStep Row.enlarged stack
  refine (Test.all_sum ..).mpr fun _ _ => (Test.all_add ..).mpr ⟨?_,?_⟩
  · exact (Test.all_sum ..).mpr fun _ _ => pure _ _ _
  · exact (Test.all_sum ..).mpr fun _ _ => (Test.all_sum ..).mpr fun _ _ => pure _ _ _

end TwoBand.Calibration.Period
