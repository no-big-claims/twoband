import TwoBand.Calibration.UniformProjection

/-!
# Root mean square after full levels (§7.4)

The average uses the actual enlarged alphabet, the chosen coordinate
list and all complex embeddings. Projecting the linear part back to the
initial assignments preserves its mean square exactly.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField Finset OAI.NumberTheory.Beal
open scoped BigOperators Classical

theorem uniformAverage_prod {X Z : Type} [Finite X] [Finite Z] (f : X × Z → ℝ) :
    uniformAverage f = uniformAverage (fun x => uniformAverage (fun z => f (x,z))) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Z
  simp only [uniformAverage_eq]
  rw [← univ_product_univ,expect_product]

/-- A pointwise affine upper bound with a constant error passes to
root mean squares with the same two constants. -/
theorem rms_affine {X : Type} [Finite X] [Nonempty X] (g f : X → ℝ) {P D : ℝ}
    (hP : 0 ≤ P) (hD : 0 ≤ D) (hg : ∀ x, 0 ≤ g x) (h : ∀ x, g x ≤ P * f x + D) :
    √(uniformAverage (fun x => g x ^ 2)) ≤ P * √(uniformAverage (fun x => f x ^ 2)) + D := by
  let _ := Fintype.ofFinite X
  rw [uniformAverage_eq,uniformAverage_eq]
  have hs : 0 ≤ 𝔼 x, f x ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have hm : (𝔼 x, f x) ≤ √(𝔼 x, f x ^ 2) := by
    apply le_sqrt_of_sq_le
    simpa only [mul_one,one_pow,Fintype.expect_const] using
      expect_mul_sq_le_sq_mul_sq univ f (fun _ => 1)
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 𝔼 x, (P^2 * f x ^ 2 + 2 * P * D * f x + D^2) := by
      refine expect_le_expect fun x _ => ?_
      refine ((sq_le_sq₀ (hg x) ((hg x).trans (h x))).mpr (h x)).trans_eq ?_
      ring
    _ ≤ P^2 * (𝔼 x, f x ^ 2) + 2 * P * D * √(𝔼 x, f x ^ 2) + D^2 := by
      rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,← mul_expect,← mul_expect]
      exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left hm (by positivity)) _) _
    _ = _ := by
      rw [add_sq,mul_pow,Real.sq_sqrt hs]
      ring

variable {F K Y I : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}

/-- The chosen coordinates can be a packet leaf with row map idx j l. -/
def packetRms [Finite I] (a : MarkerState K Y) (row : I → Y) : ℝ :=
  √(uniformAverage fun w : I × (K →+* ℂ) × a.X =>
    ‖w.2.1 ((a.R (row w.1)).z w.2.2 : K)‖ ^ 2)

theorem packetRms_eq [Fintype I] (a : MarkerState K Y) (row : I → Y) :
    packetRms a row = √(𝔼 i, 𝔼 ρ : K →+* ℂ,
      uniformAverage (fun x => ‖ρ ((a.R (row i)).z x : K)‖ ^ 2)) := by
  rw [packetRms, uniformAverage_prod, uniformAverage_eq]
  congr 1
  apply expect_congr rfl
  intro i _
  rw [uniformAverage_prod,uniformAverage_eq]

variable [Fintype Y] (rs : List (CorrectedRoute U Y)) (a : MarkerState K Y)

/-- The input RMS can be evaluated on the enlarged space without any
change in its value, including for repeated or omitted coordinates. -/
theorem packetRms_projection [Finite I] (row : I → Y) :
    √(uniformAverage fun w : I × (K →+* ℂ) × (finishAt rs a).X =>
      ‖w.2.1 ((a.R (row w.1)).z (finishProj rs a w.2.2) : K)‖ ^ 2) = packetRms a row := by
  let _ := Fintype.ofFinite I
  rw [packetRms_eq,uniformAverage_prod,uniformAverage_eq]
  congr 1
  apply expect_congr rfl
  intro i _
  rw [uniformAverage_prod,uniformAverage_eq]
  apply expect_congr rfl
  intro ρ _
  exact finishAt_uniform rs a (fun x => ‖ρ ((a.R (row i)).z x : K)‖ ^ 2)


/-- Pointwise version at a single embedding with the exact multiplier. -/
theorem finishAt_norm_le (w : (finishAt rs a).X) (y : Y) (ρ : K →+* ℂ) :
    ‖ρ (((finishAt rs a).R y).z w : K)‖ ≤
      ((signedProduct rs y).natAbs : ℝ) * ‖ρ ((a.R y).z (finishProj rs a w) : K)‖ +
      finishBound rs y ρ := by
  obtain ⟨b,hb,hρ⟩ := finishAt_expansion_proj rs a w y
  rw [hb,RingOfIntegers.coe_eq_algebraMap,map_add,map_mul,map_add,map_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hρ ρ))
  rw [norm_mul,← norm_integer ρ]

/-- RMS projection inequality for an arbitrary packet coordinate list.
Only bounds on the signed integer product and the digit term are needed.
They are independent of the assignment in the enlarged alphabet. -/
theorem finishAt_rms_le [Finite I] [Nonempty I] (row : I → Y) {P D : ℝ}
    (hP : ∀ i, ((signedProduct rs (row i)).natAbs : ℝ) ≤ P)
    (hD : ∀ i ρ, finishBound rs (row i) ρ ≤ D) :
    packetRms (finishAt rs a) row ≤ P * packetRms a row + D := by
  let i : I := Classical.choice inferInstance
  have hp : 0 ≤ P := (Nat.cast_nonneg _).trans (hP i)
  have hd : 0 ≤ D := by
    let w : (finishAt rs a).X := Classical.choice inferInstance
    let ρ : K →+* ℂ := Classical.choice inferInstance
    obtain ⟨b,_,hρ⟩ := finishAt_expansion_proj rs a w (row i)
    exact (norm_nonneg _).trans ((hρ ρ).trans (hD i ρ))
  rw [← packetRms_projection rs a row]
  unfold packetRms
  refine rms_affine _ _ hp hd (fun _ => norm_nonneg _) ?_
  rintro ⟨j,ρ,w⟩
  exact (finishAt_norm_le rs a w (row j) ρ).trans
    (add_le_add (mul_le_mul_of_nonneg_right (hP j) (norm_nonneg _)) (hD j ρ))

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
