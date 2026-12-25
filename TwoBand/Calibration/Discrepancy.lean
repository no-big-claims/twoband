import TwoBand.Calibration.SweepPolar

/-!
# Discrepancy of tensor depths (§7.5)

A finite exponential moment calculation bounds the mean amount clipped
directly. It avoids any bound on the largest untruncated depth and permits
different alphabets at each position. The common shift bound is the
interior slope estimate for the convex discrepancy.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration
open Real
open scoped BigOperators Classical

section Product
variable {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)]

lemma tensor_mgf (x : ∀ i, A i → ℝ) (hx : ∀ i, ∑ j, x i j = 0)
    {t r : ℝ} (hb : ∀ i j, |t * x i j| ≤ r) (hr : r ≤ 1) :
    (∑ j : ∀ i, A i, exp (t * ∑ i, x i (j i))) ≤
      (Fintype.card (∀ i, A i) : ℝ) * exp (Fintype.card ι * r^2) := by
  have hc (i : ι) : (∑ j, exp (t*x i j)) ≤ (Fintype.card (A i) : ℝ) * exp (r^2) := by
    calc
      _ ≤ ∑ j, (t * x i j + exp (r^2)) := by
        apply Finset.sum_le_sum
        intro j _
        have hh := (abs_le.mp (abs_exp_sub_one_sub_id_le ((hb i j).trans hr))).2
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (hb i j) 2
        rw [sq_abs] at hsq
        linarith only [hh,hsq,add_one_le_exp (r^2)]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx]; simp
  simp_rw [Finset.mul_sum, Real.exp_sum]
  rw [← Fintype.prod_sum (fun i j => exp (t * x i j))]
  refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => (exp_pos _).le)
    (fun i _ => hc i)).trans_eq ?_
  rw [Finset.prod_mul_distrib, Fintype.card_pi, Nat.cast_prod, Finset.prod_const,
    Finset.card_univ, Real.exp_nat_mul]

/-- Mean positive part beyond b, in unnormalized units. Negating the
increments gives the lower-tail estimate with the same constants. -/
theorem tensor_clip (x : ∀ i, A i → ℝ) (hx : ∀ i, ∑ j, x i j = 0)
    {t r : ℝ} (ht : 0 < t) (hb : ∀ i j, |t * x i j| ≤ r) (hr : r ≤ 1) (b : ℝ) :
    (∑ j : ∀ i, A i, max ((∑ i, x i (j i)) - b) 0) ≤
      (Fintype.card (∀ i, A i) : ℝ) * exp (Fintype.card ι * r^2 - t*b) / t := by
  apply (le_div_iff₀ ht).mpr
  rw [Finset.sum_mul, Real.exp_sub, ← mul_div_assoc]
  calc
    _ ≤ ∑ j : ∀ i, A i, exp (t * ∑ i, x i (j i)) / exp (t*b) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← exp_sub]
      generalize (∑ i, x i (j i)) = y
      rcases le_total (y-b) 0 with h|h
      · rw [max_eq_right h, zero_mul]; exact (exp_pos _).le
      rw [max_eq_left h]
      linarith only [add_one_le_exp (t*y - t*b)]
    _ ≤ _ := by rw [← Finset.sum_div]; gcongr; exact tensor_mgf x hx hb hr


/-- Both one-sided clipping errors with a common constant, for tensor
depths formed by independent choices at each position. -/
theorem tensor_clip_both (x : ∀ i, A i → ℝ) (hx : ∀ i, ∑ j, x i j = 0)
    {t r : ℝ} (ht : 0 < t) (hb : ∀ i j, |t * x i j| ≤ r) (hr : r ≤ 1) (b μ : ℝ)
    (d : (∀ i, A i) → ℝ) (hd : ∀ j, d j = μ + ∑ i, x i (j i)) :
    let δ := (Fintype.card (∀ i, A i) : ℝ) * exp (Fintype.card ι * r^2 - t*b) / t
    (∑ j, max (μ - b - d j) 0) ≤ δ ∧ (∑ j, max (d j - (μ+b)) 0) ≤ δ := by
  constructor
  · have hh := tensor_clip (A := A) (fun i j => -(x i j)) (fun i => by simp [hx])
      ht (by intro i j; simpa using hb i j) hr b
    apply le_trans (le_of_eq _) hh
    apply Finset.sum_congr rfl
    intro j _
    rw [hd, Finset.sum_neg_distrib]
    congr 1
    ring
  · apply le_trans (le_of_eq _) (tensor_clip x hx ht hb hr b)
    apply Finset.sum_congr rfl
    intro j _
    rw [hd]
    congr 1
    ring

/-- Centering each factor centers the entire product. This proof includes
the case of an empty factor or an empty family of factors. -/
theorem tensor_sum_centered (x : ∀ i, A i → ℝ) (hx : ∀ i, ∑ j, x i j = 0)
    (μ : ℝ) (d : (∀ i, A i) → ℝ) (hd : ∀ j, d j = μ + ∑ i, x i (j i)) :
    (∑ j, d j) = Fintype.card (∀ i, A i) * μ := by
  simp_rw [hd]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Finset.sum_comm]
  suffices hh : ∀ i, ∑ j : ∀ i, A i, x i (j i) = 0 by simp [hh]
  intro i
  let y (a : ι) (j : A a) := if a = i then x a j else (1 : ℝ)
  have he (j : ∀ i, A i) : (∏ a, y a (j a)) = x i (j i) := by
    rw [Finset.prod_eq_single i]
    · simp [y]
    · intro a _ ha; simp [y,ha]
    · simp
  simp_rw [← he]
  rw [← Fintype.prod_sum y]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [y,hx])


end Product

/-- On the interior half of the admissible shift interval no secant has
absolute slope larger than 8A/D. No smoothness assumption is used. -/
theorem common_shift {D A x y : ℝ} (hD : 0 < D)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc (D/2) (2*D)) f)
    (hb : ∀ t ∈ Set.Icc (D/2) (2*D), |f t| ≤ A)
    (hx : 3*D/4 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3*D/2) :
    |f y - f x| ≤ 8*A/D * (y-x) := by
  rcases hxy.eq_or_lt with rfl|hlt
  · simp
  have hl : D/2 < x := by linarith
  have hr : y < 2*D := by linarith
  have hL : D/2 ∈ Set.Icc (D/2) (2*D) := ⟨le_rfl,by linarith⟩
  have hR : 2*D ∈ Set.Icc (D/2) (2*D) := ⟨by linarith,le_rfl⟩
  have hX : x ∈ Set.Icc (D/2) (2*D) := ⟨hl.le,by linarith⟩
  have hY : y ∈ Set.Icc (D/2) (2*D) := ⟨by linarith,hr.le⟩
  have hA := (abs_nonneg _).trans (hb _ hX)
  have hlo : -(8*A/D) ≤ (f x - f (D/2)) / (x - D/2) := by
    rw [← neg_div, div_le_div_iff₀ hD (sub_pos.mpr hl)]
    nlinarith [abs_le.mp (hb _ hX),abs_le.mp (hb _ hL)]
  have hup : (f (2*D) - f y) / (2*D-y) ≤ 8*A/D := by
    rw [div_le_div_iff₀ (sub_pos.mpr hr) hD]
    nlinarith [abs_le.mp (hb _ hY),abs_le.mp (hb _ hR)]
  rw [← div_le_iff₀ (sub_pos.mpr hlt), ← abs_of_pos (sub_pos.mpr hlt), ← abs_div]
  exact abs_le.mpr ⟨hlo.trans (hf.slope_mono_adjacent hL hY hl hlt),
    (hf.slope_mono_adjacent hX hR hlt hr).trans hup⟩

section Sweep
variable {J : Type} [Fintype J]

/-- The linear depth predictor in total cost units. -/
def depthPredictor (a d : J → ℝ) : ℝ := ∑ j, d j * a j

lemma sweep_arithmetic (a x y : J → ℝ) (R : ℝ) :
    (∑ j, (y j - x j) * (a j + R)) =
      depthPredictor a y - depthPredictor a x + ((∑ j, y j) - ∑ j, x j) * R := by
  simp only [depthPredictor, mul_add, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_mul]

lemma clip_charge (a d z : J → ℝ) {W : ℝ} (ha : ∀ j, a j ≤ W) (hz : ∀ j, 0 ≤ z j) :
    depthPredictor a (d + z) ≤ depthPredictor a d + (∑ j, z j) * W := by
  unfold depthPredictor
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun j _ => by
    rw [Pi.add_apply, add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ha j) (hz j)))

/-- The two C5 sweeps. L and U bound the uniform depths; the clipping
errors are total positive parts at those ends. Both sweep costs use
the same predictor widths. Only the two indicated sweeps are required. -/
theorem two_sweeps (a d : J → ℝ) (f : (J → ℝ) → ℝ) (hf : Monotone f)
    {W R E δ μ b : ℝ} (ha : ∀ j, a j ≤ W) (hw : 0 ≤ W) (hr : 0 ≤ R)
    (hmean : ∑ j, d j = Fintype.card J * μ)
    (hlo : (∑ j, max (μ - b - d j) 0) ≤ δ) (hhi : (∑ j, max (d j - (μ + b)) 0) ≤ δ)
    (hstart : f (fun _ => μ-b) ≤ depthPredictor a (fun _ => μ-b) + E)
    (hend : depthPredictor a (fun _ => μ+b) ≤ f (fun _ => μ+b) + E)
    (hs : f (fun j => max (d j) (μ-b)) - f (fun _ => μ-b) ≤
      ∑ j, (max (d j) (μ-b) - (μ-b)) * (a j + R))
    (ht : f (fun _ => μ+b) - f (fun j => min (d j) (μ+b)) ≤
      ∑ j, (μ+b - min (d j) (μ+b)) * (a j + R)) :
    |f d - depthPredictor a d| ≤ E + δ * W + ((Fintype.card J : ℝ)*b + δ) * R := by
  let L : J → ℝ := fun j => max (μ-b-d j) 0
  let U : J → ℝ := fun j => max (d j-(μ+b)) 0
  let top : J → ℝ := fun j => max (d j) (μ-b)
  let bot : J → ℝ := fun j => min (d j) (μ+b)
  have he1 : top = d + L := by
    ext j
    simp only [top,L,Pi.add_apply]
    rcases le_total (d j) (μ-b) with h|h
    · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
    rw [max_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  have he2 : d = bot + U := by
    ext j
    simp only [bot,U,Pi.add_apply]
    rcases le_total (d j) (μ+b) with h|h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
    rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
  have hp := clip_charge a d L ha (fun _ => le_max_right _ _)
  have hq := clip_charge a bot U ha (fun _ => le_max_right _ _)
  rw [← he1] at hp
  rw [← he2] at hq
  have ht1 := hf (show d ≤ top from fun j => le_max_left _ _)
  have ht2 := hf (show bot ≤ d from fun j => min_le_left _ _)
  have hsumL : (∑ j, top j) - ∑ _j : J, (μ-b) ≤ Fintype.card J * b + δ := by
    rw [he1, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    simp only [Pi.add_apply, Finset.sum_add_distrib, hmean]
    linarith only [show ∑ j, L j ≤ δ from hlo]
  have hsumU : (∑ _j : J, (μ+b)) - ∑ j, bot j ≤ Fintype.card J * b + δ := by
    have hh := hmean
    rw [he2] at hh
    simp only [Pi.add_apply, Finset.sum_add_distrib] at hh
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    linarith only [show ∑ j, U j ≤ δ from hhi, hh]
  rw [sweep_arithmetic a (fun _ => μ-b) top R] at hs
  rw [sweep_arithmetic a bot (fun _ => μ+b) R] at ht
  apply abs_le.mpr
  constructor
  · linarith only [ht2, ht, hend, hq, mul_le_mul_of_nonneg_right hsumU hr,
      mul_le_mul_of_nonneg_right (show ∑ j, U j ≤ δ from hhi) hw]
  · linarith only [ht1, hs, hstart, hp, mul_le_mul_of_nonneg_right hsumL hr,
      mul_le_mul_of_nonneg_right (show ∑ j, L j ≤ δ from hlo) hw]

end Sweep

end TwoBand.Calibration
