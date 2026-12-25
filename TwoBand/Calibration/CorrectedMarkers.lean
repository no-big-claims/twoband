import TwoBand.Calibration.CorrectedLevel

/-!
# Carrying marker origins across corrected levels (§7.4)

Every occurrence inserted at a level has a valid origin for any
instruction at a lower level. This argument uses the order of levels
alone. It does not depend on the ordering of the runs within one level.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute

open NumberField Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone

variable {F K Y : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ C θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}
    (r : CorrectedRoute U Y) {T : ℝ} {err : ℝ → ℝ}

variable [Fintype Y]

/-- Every input keeps its sector through all singletons and the completion. -/
theorem result_sector (xs : List (RunKey F k e)) (a : MarkerState K Y) (y : Y) :
    ((r.result xs a).R y).I = (a.R y).I := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih => exact ih (r.After a i)

/-- A predicate on the carried bands passes to the end of the level
if the actual completion bands and each selected singleton satisfy it. -/
theorem result_forall (a : MarkerState K Y) (xs : List (RunKey F k e)) (P : Band → Prop)
    (hold : ∀ y z, P ((a.R y).old z).D)
    (hs : ∀ i ∈ xs, P (r.single i))
    (hc : ∀ y i z, z ∈ range
        (assigned U.Z.P U.Z.t r.level r.candidate r.symbol.val r.source r.shift ε y i).n →
      P ((assigned U.Z.P U.Z.t r.level r.candidate r.symbol.val r.source r.shift ε y i).D z)) :
    ∀ y z, P (((r.result xs a).R y).old z).D := by
  induction xs generalizing a with
  | nil =>
    intro y
    exact (((r.prepare none a).R y).forall_flattened (fun m => P m.D)).mpr ⟨hold y,hc y⟩
  | cons i xs ih =>
    refine ih (r.After a i) ?_ (fun j hj => hs j (List.mem_cons_of_mem _ hj))
    intro y
    exact (correctedRow_forall_flattened (a.R y) (place (U := U) i) (g i.1.1)
      ((U.data i.1).c i.2) (r.single i) (r.active i.1.1 y) (r.factor y)
      (r.factor_run i y) (fun m => P m.D)).mpr
        ⟨hold y,fun _ => hs i List.mem_cons_self⟩

/-- All previous origins remain valid at a fixed lower instruction,
and all newly inserted markers have valid origins there as well. -/
theorem propagate (r' : CorrectedRoute U Y) (a : MarkerState K Y) (xs : List (RunKey F k e))
    (h : r.Bounds C T err) (hl : r'.level < r.level) (o : Option (RunKey F k e))
    (hold : ∀ y z, r'.Earlier C o ((a.R y).old z).D) :
    ∀ y z, r'.Earlier C o (((r.result xs a).R y).old z).D := by
  refine r.result_forall a xs (r'.Earlier C o) hold ?_ ?_
  · intro i _
    cases o with
    | none =>
      exact Prior.higher r.level (label U.Z.P i) (r.offset i.1.1) hl (h.offset i.1.1).2
    | some j =>
      exact BeforeSlot.singleton r.level (label U.Z.P i) (r.offset i.1.1)
        (U.Z.placed.order.level _ _ _ _ hl) (h.offset i.1.1)
  · intro y i z hz
    have hu : r.symbol.val ≤ k := Nat.le_of_lt_succ r.symbol.isLt
    cases o with
    | none =>
      exact Prior.completion r.level r.candidate (r.source y i) r.symbol.val (r.shift y)
        hl hu (h.shift y).2 z hz
    | some j =>
      exact BeforeSlot.completion r.level r.candidate (r.source y i) r.symbol.val (r.shift y)
        hl hu (h.shift y) z hz

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
