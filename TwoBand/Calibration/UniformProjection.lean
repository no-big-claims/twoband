import TwoBand.Calibration.CorrectedSequence

/-!
# Projection onto the original assignment

Each update is a finite product with a fresh digit alphabet. The
normalization at the end of a level changes only signal values.
For every enlarged assignment the same projection is available at
every row, and its pushforward preserves the uniform law.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open NumberField Finset OAI.NumberTheory.Beal
open scoped BigOperators Classical

/-- Uniform real average, independent of any chosen enumeration. -/
def uniformAverage {X : Type} [Finite X] (f : X → ℝ) : ℝ :=
  letI := Fintype.ofFinite X
  𝔼 x, f x

theorem uniformAverage_eq {X : Type} [Fintype X] (f : X → ℝ) :
    uniformAverage f = 𝔼 x, f x := by
  unfold uniformAverage
  rw [Subsingleton.elim (Fintype.ofFinite X) (inferInstance : Fintype X)]

theorem uniformAverage_fst {X D : Type} [Finite X] [Finite D] [Nonempty D] (f : X → ℝ) :
    uniformAverage (fun w : X × D => f w.1) = uniformAverage f := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite D
  rw [uniformAverage_eq, uniformAverage_eq, ← univ_product_univ, expect_product]
  simp only [Fintype.expect_const]

variable {F K Y : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}
    [Fintype Y] (r : CorrectedRoute U Y)

/-- Forget the completion digit and each preceding singleton digit. -/
def resultProj : (xs : List (RunKey F k e)) → (a : MarkerState K Y) → (r.result xs a).X → a.X
  | [], a, w => (show a.X × Digits (r.prepare none a).R from w).1
  | i :: xs, a, w => (resultProj xs (r.After a i) w).1

theorem result_uniform (xs : List (RunKey F k e)) (a : MarkerState K Y) (f : a.X → ℝ) :
    uniformAverage (fun w => f (r.resultProj xs a w)) = uniformAverage f := by
  induction xs generalizing a with
  | nil => exact uniformAverage_fst (D := Digits (r.prepare none a).R) f
  | cons i xs ih =>
    exact (ih (r.After a i) (fun w => f w.1)).trans
      (uniformAverage_fst (D := Digits (r.prepare (some i) a).R) f)

def endProj (a : MarkerState K Y) : (r.endAt a).X → a.X := r.resultProj r.order a

theorem endAt_uniform (a : MarkerState K Y) (f : a.X → ℝ) :
    uniformAverage (fun w => f (r.endProj a w)) = uniformAverage f :=
  r.result_uniform r.order a f

/-- Projection through any number of levels, including the empty program. -/
def finishProj : (rs : List (CorrectedRoute U Y)) → (a : MarkerState K Y) →
    (finishAt rs a).X → a.X
  | [], _, w => w
  | x :: xs, a, w => x.endProj a (finishProj xs (x.endAt a) w)

theorem finishAt_uniform (rs : List (CorrectedRoute U Y)) (a : MarkerState K Y) (f : a.X → ℝ) :
    uniformAverage (fun w => f (finishProj rs a w)) = uniformAverage f := by
  induction rs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (x.endAt a) (fun w => f (x.endProj a w))).trans (x.endAt_uniform a f)

private theorem project_first_digit (a : MarkerState K Y) (i : RunKey F k e)
    (w : (r.After a i).X) (y : Y) :
    ∃ d : 𝓞 K, ((r.After a i).R y).z w =
        U.mult (fun f => r.active f y) i * (a.R y).z w.1 + (r.factor y : 𝓞 K) * d ∧
      ∀ ρ : K →+* ℂ, ‖ρ (d : K)‖ ≤ digitConstant K * (place (U := U) i).resPrime.val := by
  obtain ⟨d,hd,hρ⟩ := correctedRows_rep_factor a.R (place (U := U) i) (g i.1.1)
    ((U.data i.1).c i.2) (r.single i) (r.active i.1.1) r.factor (r.factor_run i) y (w.2 y)
  exact ⟨d,congrArg (U.mult (fun f => r.active f y) i * (a.R y).z w.1 + ·) hd,hρ⟩

set_option maxHeartbeats 850000 in
/-- The uniform projection supplies the starting signal for every row
of the expansion, independently of the chosen embedding. -/
theorem result_expansion_proj (xs : List (RunKey F k e)) (a : MarkerState K Y)
    (w : (r.result xs a).X) (y : Y) :
    ∃ b : 𝓞 K, ((r.result xs a).R y).z w =
        r.suffixMultiplier y xs * (a.R y).z (r.resultProj xs a w) + (r.factor y : 𝓞 K) * b ∧
      ∀ ρ : K →+* ℂ, ‖ρ (b : K)‖ ≤ r.digitBound y ρ xs := by
  induction xs generalizing a with
  | nil =>
    let w' : a.X × Digits (r.prepare none a).R := w
    obtain ⟨b,hb,hρ⟩ := scaledCompletion_rep_factor a.R r.finalPrime.v σ
      r.factor r.factor_final y (w'.2 y)
    refine ⟨b,?_,hρ⟩
    rw [suffixMultiplier,List.map_nil,List.prod_nil,mul_one]
    exact congrArg ((r.finalPrime.v.resPrime.val : 𝓞 K) * (a.R y).z w'.1 + ·) hb
  | cons i xs ih =>
    let w' := r.resultProj xs (r.After a i) w
    obtain ⟨d,hd,hdρ⟩ := r.project_first_digit a i w' y
    obtain ⟨b,hb,hbρ⟩ := ih (r.After a i) w
    refine ⟨r.suffixMultiplier y xs * d + b,?_,fun ρ => ?_⟩
    · refine hb.trans ?_
      change _ * ((r.After a i).R y).z w' + _ =
        r.suffixMultiplier y (i :: xs) * (a.R y).z w'.1 + _
      rw [hd,suffixMultiplier_cons]
      ring
    · rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_add, map_mul, digitBound]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hdρ ρ) (norm_nonneg _)) (hbρ ρ)

/-- This signed multiplier depends only on the itinerary and row. -/
def signed (y : Y) : ℤ :=
  ((U.ordered_level r.level r.symbol).choose_spec.2.2.2.2 (fun f => r.active f y)).choose

omit [Fintype Y] in
theorem signed_abs (y : Y) :
    (r.signed y).natAbs = U.primeProduct r.symbol (fun f => r.active f y) :=
  ((U.ordered_level r.level r.symbol).choose_spec.2.2.2.2 (fun f => r.active f y)).choose_spec.1

omit [Fintype Y] in
theorem signed_eq (y : Y) :
    r.suffixMultiplier y r.order = r.scale y * (r.signed y : 𝓞 K) :=
  ((U.ordered_level r.level r.symbol).choose_spec.2.2.2.2 (fun f => r.active f y)).choose_spec.2

/-- After exact division, the linear coefficient is a fixed rational
integer. The projection forgets only the new digits. -/
theorem endAt_expansion_proj (a : MarkerState K Y) (w : (r.endAt a).X) (y : Y) :
    ∃ b : 𝓞 K, ((r.endAt a).R y).z w =
        (r.signed y : 𝓞 K) * (a.R y).z (r.endProj a w) + b ∧
      ∀ ρ : K →+* ℂ, ‖ρ (b : K)‖ ≤ r.digitBound y ρ r.order := by
  obtain ⟨b,hb,hρ⟩ := r.result_expansion_proj r.order a w y
  refine ⟨b,?_,hρ⟩
  apply mul_left_cancel₀ (r.scale_ne y)
  have hd : ((r.result r.order a).R y).z w = r.scale y * ((r.endAt a).R y).z w :=
    divideSignals_eq _ _ (r.divisible a) y w
  rw [← hd,hb,r.signed_eq,mul_add,mul_assoc]
  rfl


/-- Integer multiplier over all levels, before taking the absolute value. -/
def signedProduct (rs : List (CorrectedRoute U Y)) (y : Y) : ℤ :=
  (rs.map (fun x => x.signed y)).prod

omit [Fintype Y] in
theorem signedProduct_abs (rs : List (CorrectedRoute U Y)) (y : Y) :
    (signedProduct rs y).natAbs =
      (rs.map (fun x => U.primeProduct x.symbol (fun f => x.active f y))).prod := by
  induction rs with
  | nil => simp [signedProduct]
  | cons x xs ih =>
    change (x.signed y * signedProduct xs y).natAbs = _
    rw [Int.natAbs_mul,x.signed_abs,ih,List.map_cons,List.prod_cons]

/-- Every residual digit is scaled only by the remaining whole levels. -/
def finishBound : List (CorrectedRoute U Y) → Y → (K →+* ℂ) → ℝ
  | [], _, _ => 0
  | x :: xs, y, ρ => ((signedProduct xs y).natAbs : ℝ) * x.digitBound y ρ x.order +
      finishBound xs y ρ

omit [NumberField K] in
theorem norm_integer (ρ : K →+* ℂ) (z : ℤ) :
    ‖ρ ((z : 𝓞 K) : K)‖ = (z.natAbs : ℝ) := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_intCast, map_intCast, Complex.norm_intCast,
    ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

set_option maxHeartbeats 850000 in
/-- Uniform projection and assignment-independent multipliers for the
whole program, with an explicit additive bound at each embedding. -/
theorem finishAt_expansion_proj (rs : List (CorrectedRoute U Y)) (a : MarkerState K Y)
    (w : (finishAt rs a).X) (y : Y) :
    ∃ b : 𝓞 K, ((finishAt rs a).R y).z w =
        (signedProduct rs y : 𝓞 K) * (a.R y).z (finishProj rs a w) + b ∧
      ∀ ρ : K →+* ℂ, ‖ρ (b : K)‖ ≤ finishBound rs y ρ := by
  induction rs generalizing a with
  | nil =>
    refine ⟨0,?_,fun ρ => ?_⟩
    · simp [finishAt,finishProj,signedProduct]
    · simp [finishBound]
  | cons x xs ih =>
    let w' := finishProj xs (x.endAt a) w
    obtain ⟨d,hd,hdρ⟩ := x.endAt_expansion_proj a w' y
    obtain ⟨b,hb,hbρ⟩ := ih (x.endAt a) w
    let m : 𝓞 K := signedProduct xs y
    refine ⟨m * d + b,?_,fun ρ => ?_⟩
    · refine hb.trans ?_
      change m * ((x.endAt a).R y).z w' + b =
        ((x.signed y * signedProduct xs y : ℤ) : 𝓞 K) *
          (a.R y).z (x.endProj a w') + (m * d + b)
      rw [hd,Int.cast_mul]
      unfold m
      ring
    · have hnorm : ‖ρ (m : K)‖ = ((signedProduct xs y).natAbs : ℝ) :=
        norm_integer ρ (signedProduct xs y)
      rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_add, map_mul, finishBound]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      refine add_le_add ?_ (hbρ ρ)
      rw [← hnorm]
      exact mul_le_mul_of_nonneg_left (hdρ ρ) (norm_nonneg _)

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
