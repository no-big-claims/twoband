import TwoBand.Calibration.PeriodComparison

/-!
# Exact rescaling of packet signals

The leaf multipliers may differ between leaves, but each leaf has a fixed
multiplier across packets and input coordinates. Multiplying the output
at each node by the product of its leaf multipliers preserves the same
shadow chain. All marker and output readings then descend at unchanged
heights, including module targets on which a multiplier is a zero divisor.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration

open NumberField Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Width
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical Matrix

variable {K X : Type} [Field K] [Finite X] [Nonempty X] {A : Env X}
  {q : ℕ} [NeZero q] {δ : 𝓞 K} {t : GateTree} {η : ℝ} {I : Sector}
  {ta : TreeAngle t η I} {H : ℝ}

private theorem leaf_product {l r : GateTree} (c : LeafPath (.node l r) → 𝓞 K) :
    (∏ p, c p) = (∏ p, c (.left p)) * (∏ p, c (.right p)) := by
  rw [Fintype.prod_equiv (LeafPath.nodeEquiv l r) _
    (Sum.elim (fun p => c (.left p)) (fun p => c (.right p)))
    (fun p => by cases p <;> rfl), Fintype.prod_sum_type]
  rfl

set_option maxHeartbeats 850000 in
/-- The gate congruences are preserved on the original chain, even for
nonunits. At a node the discrepancy is multiplied by the product of the
two subtree factors. -/
theorem IsTreeShadow.rescale {U : Type} [Finite U] [Nonempty U] {E : Env U}
    {x : LeafPath t → X → BatchRing K q δ} {C : ShadowChain A U E}
    {y : X × U → BatchRing K q δ} (h : IsTreeShadow A δ ta H x C y)
    (c : LeafPath t → 𝓞 K) :
    IsTreeShadow A δ ta H (fun l w => BatchRing.scalar (c l) * x l w) C
      (fun z => BatchRing.scalar (∏ l, c l) * y z) := by
  induction h with
  | leaf ta H leaf typed =>
    have hu : (Finset.univ : Finset (LeafPath .leaf)) = {.here} := by
      ext p; cases p; simp
    rw [hu, Finset.prod_singleton]
    exact .leaf ta H _ (typed.post (BatchRing.scalar (c .here) * ·))
  | node a he hall H leaf _ _ projL projR ht hl hr htap ihl ihr =>
    refine .node a he hall H _ (ihl (fun p => c (.left p))) (ihr (fun p => c (.right p)))
      projL projR (ht.post (BatchRing.scalar (∏ l, c l) * ·)) hl hr ?_
    intro ι u L s hs W z hw k
    apply ((htap L hs W z hw k).mul_left (∏ l, c l)).congr
    refine .of_forall fun i => funext fun w => ?_
    rw [mul_sub, mul_mul_mul_comm (BatchRing.scalar _) _ (BatchRing.scalar _),
      ← map_mul, ← leaf_product c, BatchRing.scalar_mul_coeff, BatchRing.scalar_mul_coeff]

namespace Period

variable [NumberField K] {F J N : Type} {k : ℕ} (R : F → Row K X A)
    (z : F → X → 𝓞 K) (hz : ∀ i, A.Typed (R i).I (z i))
    (s : F → 𝓞 K) (c : LeafPath t → 𝓞 K)
    (hs : ∀ i w, (R i).z w = s i * z i w)
    {idx : J → LeafPath t → Fin k → F}
    {B : J → LeafPath t → Matrix (Fin q) (Fin k) (𝓞 K)}
    (hc : ∀ j l u, s (idx j l u) = c l)

/-- Change the signals, preserving sector, markers and pending instructions. -/
def replaceSignals (i : F) : Row K X A :=
  { R i with z := z i, typed := hz i }

include hs hc in
omit [Finite X] [Nonempty X] in
theorem input_rescale (j : J) (l : LeafPath t) (w : X)
    (B : J → LeafPath t → Matrix (Fin q) (Fin k) (𝓞 K)) :
    input δ R (idx j) (B j) l w =
      BatchRing.scalar (c l) * input δ (replaceSignals R z hz) (idx j) (B j) l w := by
  have he : (fun u => (R (idx j l u)).z w) = c l • (fun u => z (idx j l u) w) := by
    funext u
    rw [hs, hc, Pi.smul_apply, smul_eq_mul]
  apply BatchRing.ext
  funext u
  rw [BatchRing.scalar_mul_coeff]
  simp only [input, replaceSignals, he, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

variable (r : Original (replaceSignals R z hz) δ ta idx B H)

/-- A family for the original signals can use the identical background
as the normalized family, on every packet and on their joint alphabet. -/
def rescaleShadow (hs : ∀ i w, (R i).z w = s i * z i w)
    (hc : ∀ j l u, s (idx j l u) = c l)
    (r : Original (replaceSignals R z hz) δ ta idx B H) : Original R δ ta idx B H where
  packet j :=
    { U := (r.packet j).U
      E := (r.packet j).E
      C := (r.packet j).C
      y := fun w => BatchRing.scalar (∏ l, c l) * (r.packet j).y w
      realizes := by
        have h := (r.packet j).realizes.rescale c
        have he : input δ R (idx j) (B j) = fun l w =>
            BatchRing.scalar (c l) * input δ (replaceSignals R z hz) (idx j) (B j) l w :=
          funext fun l => funext fun w => input_rescale R z hz s c hs hc j l w B
        rw [he]
        exact h }
  U := r.U
  E := r.E
  C := r.C
  proj := r.proj
  projects := r.projects

theorem rescaleShadow_out (w : X × r.U) :
    (rescaleShadow R z hz s c hs hc r).out w = (∏ l, c l) • r.out w := by
  funext j
  exact BatchRing.scalar_mul_coeff _ _ _

variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

include hs in
theorem before_rescale [Fintype F] [L.WindowLaws] (T : ℝ) :
    (before R T).read L ≤ (before (replaceSignals R z hz) T).read L := by
  rw [before, before, Test.read_sum, Test.read_sum]
  apply Read.le_iff.mpr
  intro W w hw
  refine World.sees_finset_sup.mpr ⟨hw.assigns, fun i hi => ?_⟩
  have h := (World.sees_finset_sup.mp hw).2 i hi
  rw [Row.original, stack, Test.read_sum] at h ⊢
  refine World.sees_finset_sup.mpr ⟨hw.assigns, fun j hj => ?_⟩
  have hj' := (sees.mp ((World.sees_finset_sup.mp h).2 j hj)).2
  let d := (R i).old j
  refine sees.mpr ⟨hw.assigns, ?_⟩
  simp only [hs, map_mul]
  exact hj'.smul (d.D.isBand.window_rise 0 T).toRadial (d.g (s i))

theorem outputs_rescale [Fintype N] (b : N → Output K (J × Fin q)) :
    (outputs b (rescaleShadow R z hz s c hs hc r).typed).read L ≤ (outputs b r.typed).read L := by
  apply Read.le_iff.mpr
  intro W w hw
  refine sees_outputs.mpr ⟨hw.assigns, fun j => ?_⟩
  apply (((sees_outputs.mp hw).2 j).map (fun _ x => (∏ l, c l) • x)).congr
  refine .of_forall fun i => funext fun a => ?_
  rw [rescaleShadow_out R z hz s c hs hc r (w i a), map_smul]

set_option maxHeartbeats 850000 in
/-- Exact one-way comparison after division. The signal identity is the
only arithmetic hypothesis. The marker budget and shadow error are
unchanged, with no modification of the requested heights. -/
theorem normalized_rescale [Fintype F] [Fintype J] [Fintype N]
    (P : System K) (T : ℝ) {m : ℝ} (hm : 0 ≤ m) (b : N → Output K (J × Fin q)) :
    normalized R δ ta idx B (rescaleShadow R z hz s c hs hc r) P T m b ≤
      normalized (replaceSignals R z hz) δ ta idx B r P T m b := by
  have := Cone.costs
  have := bose
  have := profiles
  unfold normalized relative
  refine div_le_div_of_nonneg_right (sub_le_sub ?_ le_rfl) hm
  apply (add_le_add_iff_right (0 : ℝ)).mp
  apply Background.transfer P.C_transfer (approx_background r.C 1) (approx_background r.C 1)
  intro L
  refine add_le_add (sub_le_sub (Read.cost_mono (sup_le_sup ?_ le_rfl)) le_rfl) le_rfl
  erw [Test.read_add, Test.read_add, Test.read_pull, Test.read_pull]
  exact sup_le_sup (Read.comap_mono (.of_forall fun _ => Env.local_fst)
    (before_rescale R z hz s hs L T)) (outputs_rescale R z hz s c hs hc r L b)

section Division

variable (hn : ∀ i, s i ≠ 0) (hd : ∀ i w, s i ∣ (R i).z w)

/-- Exact coordinatewise division in the ring of integers. -/
def divideSignals (hd : ∀ i w, s i ∣ (R i).z w) (i : F) (w : X) : 𝓞 K :=
  (hd i w).choose

omit [Finite X] [Nonempty X] in
theorem divideSignals_eq (i : F) (w : X) :
    (R i).z w = s i * divideSignals R s hd i w := (hd i w).choose_spec

include hn in
omit [Finite X] [Nonempty X] in
theorem divideSignals_typed (i : F) :
    A.Typed (R i).I (divideSignals R s hd i) := by
  intro w w' he
  apply mul_left_cancel₀ (hn i)
  rw [← divideSignals_eq, ← divideSignals_eq, (R i).typed he]

/-- Divide every signal by its prescribed nonzero factor. -/
def divideRows (hn : ∀ i, s i ≠ 0) (hd : ∀ i w, s i ∣ (R i).z w) :=
  replaceSignals R (divideSignals R s hd) (divideSignals_typed R s hn hd)

/-- Lift any choice of shadows on the divided rows to the same background
on the undivided rows. -/
def liftDivision (hn : ∀ i, s i ≠ 0) (hd : ∀ i w, s i ∣ (R i).z w)
    (hc : ∀ j l u, s (idx j l u) = c l)
    (d : Original (divideRows R s hn hd) δ ta idx B H) : Original R δ ta idx B H :=
  rescaleShadow R _ (divideSignals_typed R s hn hd) s c (divideSignals_eq R s hd) hc d

theorem liftDivision_err (hn : ∀ i, s i ≠ 0) (hd : ∀ i w, s i ∣ (R i).z w)
    (hc : ∀ j l u, s (idx j l u) = c l)
    (d : Original (divideRows R s hn hd) δ ta idx B H) :
    (liftDivision R s c hn hd hc d).C.err = d.C.err := rfl

theorem normalized_divide [Fintype F] [Fintype J] [Fintype N]
    (hn : ∀ i, s i ≠ 0) (hd : ∀ i w, s i ∣ (R i).z w)
    (hc : ∀ j l u, s (idx j l u) = c l)
    (d : Original (divideRows R s hn hd) δ ta idx B H)
    (P : System K) (T : ℝ) {m : ℝ} (hm : 0 ≤ m) (b : N → Output K (J × Fin q)) :
    normalized R δ ta idx B (liftDivision R s c hn hd hc d) P T m b ≤
      normalized (divideRows R s hn hd) δ ta idx B d P T m b :=
  normalized_rescale R _ (divideSignals_typed R s hn hd) s c (divideSignals_eq R s hd) hc d P T hm b

end Division
end Period
end TwoBand.Calibration
