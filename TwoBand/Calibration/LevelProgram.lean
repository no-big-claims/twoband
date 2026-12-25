import TwoBand.Calibration.LevelSteps

/-!
Select the order once per level and symbol. The length and the product
are independent of the candidate. At the end of each level the next
step can be set up without changing the last comparison.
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

def order := (U.ordered_level r.level r.symbol).choose

omit [Fintype Y] in
theorem order_set : r.order.toFinset = runSet F k e r.symbol.val :=
  (U.ordered_level r.level r.symbol).choose_spec.2.1

omit [Fintype Y] in
theorem order_count : r.order.length = Fintype.card F * (k-r.symbol.val) * e :=
  (U.ordered_level r.level r.symbol).choose_spec.2.2.1

omit [Fintype Y] in
theorem order_product (y : Y) :
    ∃ z : ℤ, (r.finalPrime.v.resPrime.val : 𝓞 K) *
      (r.order.map (U.mult (fun f => r.active f y))).prod = (z : 𝓞 K) :=
  (U.ordered_level r.level r.symbol).choose_spec.2.2.2.2 _

def beginAt (a : MarkerState K Y) := r.prepare r.order.head? a
def endAt (a : MarkerState K Y) := r.result r.order a

theorem reindex (o : Option (RunKey F k e)) (a : MarkerState K Y)
    (N : Y → Row K (a.X × Digits a.R) (a.A.prod (tags a.R))) :
    r.prepare o (a.next N) = a.next (r.write o N) := by cases o <;> rfl

theorem next_stage {a d : MarkerState K Y} {pr : Finset ℕ} {len : ℕ}
    (chain : Steps ta idx T m G D₁ D₂ err a d pr len) :
    Steps ta idx T m G D₁ D₂ err a (r.beginAt d) pr len := by
  induction chain with
  | supported a N h hc hs hl =>
    rw [beginAt,reindex]
    exact Steps.supported _ _ h hc hs hl
  | append h _ _ ih => exact h.append ih

theorem one_level [IsGalois ℚ K] (a : MarkerState K Y)
    (h : r.Bounds C T err)
    (hold : ∀ y z, r.Earlier C r.order.head? ((a.R y).old z).D)
    (hsectors : ∀ j b d, (a.R (idx j b d)).I = ta.leafSec b)
    (action : F → LeafPath tree → Prop)
    (hmask : ∀ f j b d, r.active f (idx j b d) ↔ action f b)
    (hsize : r.Sizes T m D₁ D₂ r.order a) :
    Steps ta idx T m G D₁ D₂ err (r.beginAt a) (r.endAt a)
      (r.primes r.order) (r.order.length + 1) := by
  refine r.steps a r.order h ?_ (U.ordered_level r.level r.symbol).choose_spec.2.2.2.1
    hold hsectors action hmask hsize
  intro i hi
  exact (key_mem i).mp (r.order_set ▸ List.mem_toFinset.mpr hi)

variable (rs : List (Route U Y))

def startAt (a : MarkerState K Y) : MarkerState K Y :=
  match rs with
  | [] => a
  | x :: _ => x.beginAt a

def finishAt : List (Route U Y) → MarkerState K Y → MarkerState K Y
  | [], a => a
  | x :: xs, a => finishAt xs (x.endAt a)

def visits : List (Route U Y) → Finset ℕ
  | [] => ∅
  | x :: xs => x.primes x.order ∪ visits xs

def costSteps : List (Route U Y) → ℕ
  | [] => 0
  | x :: xs => x.order.length + 1 + costSteps xs

/-- Only the size tests for the actual intermediate alphabets are used. -/
def AllSizes (T m : ℝ) (D₁ D₂ : Polynomial ℝ) :
    List (Route U Y) → MarkerState K Y → Prop
  | [], _ => True
  | x :: xs, a => x.Sizes T m D₁ D₂ x.order a ∧ AllSizes T m D₁ D₂ xs (x.endAt a)

omit [Fintype Y] in
theorem visits_ok : Disjoint (visits rs) bad := by
  induction rs with
  | nil => simp [visits]
  | cons x xs ih =>
    rw [visits]
    exact disjoint_union_left.mpr ⟨x.disjoint x.order,ih⟩

omit [Fintype Y] in
theorem costSteps_le : costSteps rs ≤ rs.length * (Fintype.card F * k * e + 1) := by
  induction rs with
  | nil => simp [costSteps]
  | cons x xs ih =>
    rw [costSteps,x.order_count,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (Nat.add_le_add_right
      (Nat.mul_le_mul_right e (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) _)

end TwoBand.Calibration.Period.Schedule.Route
