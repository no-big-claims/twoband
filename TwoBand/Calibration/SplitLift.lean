import OAI.NumberTheory.Beal.Width.Setup

/-!
For a residue field of prime order p, the natural representatives
0 through p − 1 give an explicit entry bound on the shaping matrix.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open NumberField Matrix
open OAI.NumberTheory.Beal.Width
open OAI.NumberTheory.Transcendence.Arith
open scoped Matrix

theorem split_lift {K : Type} [Field K] [NumberField K] {v : FinPlace K}
    {D : ℕ} (h : (D : 𝓞 K) ∉ v.asIdeal) (hf : v.f = 1) :
    ∀ {q d : ℕ} (T : Matrix (Fin d) (Fin q) (Res v)),
      ∃ M : Matrix (Fin q) (Fin q) (𝓞 K),
        (∀ i, Small (1 + (D : ℝ) ^ 2 * (v.resPrime.val : ℝ)) (M i)) ∧
        (∀ x i, (D : 𝓞 K) ^ 2 ∣ (M *ᵥ x) i - x i) ∧
        ∀ x (i : Fin q), Res.red v ((M *ᵥ x) i) =
          if h : i.val < d then (T *ᵥ (fun j => Res.red v (x j))) ⟨i, h⟩ else 0 := by
  have hn : (Res.red v (D : 𝓞 K)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mt (Res.red_eq_zero v).mp h)
  let : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
  have hc : Fintype.card (Res v) = v.resPrime.val := by
    rw [Res.card, v.absNorm_eq, hf, pow_one]
  let e := ZMod.ringEquivOfPrime (Res v) v.resPrime.property hc
  have hlift (y : Res v) : ∃ z, Res.red v z = y ∧ (D : 𝓞 K) ^ 2 ∣ z ∧
      ∀ σ : K →+* ℂ, ‖embO σ z‖ ≤ (D : ℝ) ^ 2 * (v.resPrime.val : ℝ) := by
    let a := e.symm (y / (Res.red v (D : 𝓞 K)) ^ 2)
    have ha : Res.red v (a.val : 𝓞 K) = y / (Res.red v (D : 𝓞 K)) ^ 2 := by
      rw [map_natCast, ← map_natCast e, ZMod.natCast_zmod_val]
      exact e.apply_symm_apply _
    refine ⟨(D : 𝓞 K) ^ 2 * a.val, by rw [map_mul, map_pow, ha, mul_div_cancel₀ _ hn],
      dvd_mul_right _ _, fun σ => ?_⟩
    rw [map_mul, map_pow, map_natCast, map_natCast, norm_mul, norm_pow,
      Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a.val_lt.le) (sq_nonneg _)
  choose f hred hdvd hC using hlift
  intro q d T
  let I : Matrix (Fin q) (Fin q) (𝓞 K) := 1
  let F := Matrix.of fun i j => f ((if h : (i : Fin q).val < d then T ⟨i, h⟩ j else 0) -
    Res.red v (I i j))
  refine ⟨I + F, fun i j σ => ?_, fun x i => ?_, fun x i => ?_⟩
  · rw [Matrix.add_apply, map_add]
    refine (norm_add_le ..).trans (add_le_add ?_ (hC _ σ))
    simp only [I, Matrix.one_apply]
    split <;> simp
  · rw [add_mulVec, show I = 1 from rfl, one_mulVec, Pi.add_apply, add_sub_cancel_left]
    simp only [mulVec, dotProduct, F, Matrix.of_apply]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hdvd _) _
  · simp only [mulVec, dotProduct, Matrix.add_apply, F, Matrix.of_apply, map_sum, map_mul,
      map_add, hred, add_sub_cancel]
    by_cases hi : i.val < d <;> simp only [hi, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
    rfl

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
