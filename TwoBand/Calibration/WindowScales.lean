import TwoBand.Calibration.DisconnectedBands
import Mathlib.Analysis.SpecialFunctions.PolynomialExp

/-!
Quantitative feasibility of the grid at a fixed finite level count.
We keep v/u a fixed integer. All auxiliary moduli are then linear in
u up to bounded rounding, so one polynomial controls every translation.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule
open Real Filter Finset

/-- All clock targets are above the lower cutoff for the run windows. -/
theorem supply_of_windows {α : Type} (w : α → ℝ) {k e : ℕ} {u v τ ξ : ℝ}
    (hu : 0 < u) (hv : 0 < v) (ht : 0 < τ) (he : 0 < e)
    (win : ∀ x : ℝ, u / 2 / e ≤ x → ∃ q, x ≤ w q ∧ w q ≤ x + ξ) :
    Supply w k τ u v ξ := by
  let B := ⌈v / u⌉₊
  let N := gridCount (k+1) B τ u
  have hb : 0 < B := Nat.ceil_pos.mpr (div_pos hv hu)
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hl : u / 2 / e ≤ u :=
    (div_le_self (half_pos hu).le he').trans (half_le_self hu.le)
  intro i
  apply win
  refine hl.trans ((gridCount_spec (k+1) hb ht hu).2.2.2.1.trans ?_)
  apply mul_le_mul_of_nonneg_left _ ht.le
  apply Nat.cast_le.mpr
  change N ≤ auxModuli (k+1) B N i
  cases i with
  | none => exact Nat.le_mul_of_pos_left N hb
  | some i => exact (Nat.le_mul_of_pos_left N (Nat.succ_pos i.val)).trans (Nat.le_succ _)

private def cap (k B : ℕ) (τ u : ℝ) : ℝ :=
  ((((B : ℝ) + k + 1) * (u * τ⁻¹ + (↑(B * (k+1).factorial) : ℝ))) + 1) ^ (k+2)

private theorem grid_cap (k : ℕ) {B : ℕ} {τ u : ℝ} (hb : 0 < B)
    (ht : 0 < τ) (hu : 0 < u) :
    (↑(∏ i, scaleModuli (k+1) τ u (B * u) i) : ℝ) ≤ cap k B τ u := by
  let N := gridCount (k+1) B τ u
  let d : ℝ := ↑(B * (k+1).factorial)
  have hn : (N : ℝ) ≤ u * τ⁻¹ + d := by
    have hh : τ * N < u + τ * d := (gridCount_spec (k+1) hb ht hu).2.2.2.2
    apply le_of_mul_le_mul_left _ ht
    rw [mul_add, mul_left_comm, mul_inv_cancel₀ ht.ne', mul_one]
    exact hh.le
  have hh : ⌈((B : ℝ) * u) / u⌉₊ = B := by rw [mul_div_cancel_right₀ _ hu.ne',Nat.ceil_natCast]
  simp only [scaleModuli,hh,Nat.cast_prod]
  let R := (B : ℝ) + k + 1
  let M := R * (u * τ⁻¹ + d) + 1
  have hr : 0 ≤ R := by unfold R; positivity
  have h := mul_le_mul_of_nonneg_left hn hr
  have h' (i : Option (Fin (k+1))) : (auxModuli (k+1) B N i : ℝ) ≤ M := by
    refine le_trans ?_ (add_le_add_left h 1)
    cases i with
    | none =>
      simp only [auxModuli,Nat.cast_mul]
      apply le_trans _ (le_add_of_nonneg_right zero_le_one)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      unfold R
      linarith [Nat.cast_nonneg (α := ℝ) k]
    | some i =>
      simp only [auxModuli,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      have hi : (i.val : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast i.isLt
      unfold R
      linarith [Nat.cast_nonneg (α := ℝ) B]
  refine (Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => h' i)).trans ?_
  rw [prod_const,card_univ,Fintype.card_option,Fintype.card_fin]
  exact le_rfl


private def denom (k n B : ℕ) (τ u G : ℝ) : ℝ :=
  let step := τ * (cap k B τ u + 1)
  (n * (1 + ((k : ℝ) + 2) * u + 3 * G + step) + step) * τ⁻¹ + 2

private theorem grid_denom (k n : ℕ) {B : ℕ} {τ u G : ℝ}
    (hb : 0 < B) (ht : 0 < τ) (hu : 0 < u) :
    slotBound (scaleModuli (k+1) τ u (B * u)) τ (((k:ℝ)+2)*u) G n / τ + 2 ≤
      denom k n B τ u G := by
  have hh := mul_le_mul_of_nonneg_left (add_le_add_left (grid_cap k hb ht hu) 1) ht.le
  unfold slotBound denom
  dsimp only
  rw [div_eq_mul_inv]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right hh _) (Nat.cast_nonneg _)) hh)
      (inv_nonneg.mpr ht.le)) 2

open Polynomial in
private theorem mesh_eventually (k n B e : ℕ) {τ ε : ℝ} (ht : τ < ε) (c G : ℝ) :
    ∀ᶠ t : ℝ in atTop,
      exp (-t) * denom k n B τ ((t / c)^2 * 2 * e) G ≤ ε - τ := by
  let U : ℝ[X] := (X * C c⁻¹)^2 * C 2 * C (e : ℝ)
  let R : ℝ[X] := (C ((B:ℝ) + k + 1) * (U * C τ⁻¹ + C (↑(B * (k+1).factorial) : ℝ)) + 1) ^ (k+2)
  let S := C τ * (R+1)
  let P := (C (n:ℝ) * (1 + C ((k:ℝ)+2) * U + C (3 * G) + S) + S) * C τ⁻¹ + C 2
  filter_upwards [(P.tendsto_div_exp_atTop).eventually_le_const (sub_pos.mpr ht)] with t h
  rw [mul_comm,exp_neg,← div_eq_mul_inv]
  simpa only [P,S,R,U,eval_add,eval_one,eval_mul,eval_C,eval_pow,eval_X,
    denom,cap,div_eq_mul_inv] using h


/-- For any fixed finite number of slots and any requested log cutoff,
choose scales on which the analytic window fits inside the grid tolerance.
The tolerance is allowed to be very small relative to the number of slots. -/
theorem window_scales (k n : ℕ) {e : ℕ} (he : 0 < e) {c G ε : ℝ}
    (hc : 0 < c) (hg : 0 ≤ G) (hε : 0 < ε) (hs : 2 * ε < 1) (C X : ℝ) :
    ∃ u v τ ξ W : ℝ, Scales k n C u v τ ξ W G ε ∧
      X ≤ u / 2 / e ∧ exp (-c * √(u / 2 / e)) ≤ ξ := by
  let B := (n+1)*(k+3)
  have hb : 0 < B := by unfold B; positivity
  let τ := ε / 2
  have ht : 0 < τ := half_pos hε
  let D := τ * (↑(B * (k+1).factorial) : ℝ)
  let b := fun t : ℝ => (t / c)^2
  let U := fun t : ℝ => b t * 2 * e
  have hlim : Tendsto b atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (tendsto_id.atTop_div_const hc)
  have ulim : Tendsto U atTop atTop :=
    (hlim.atTop_mul_const (by norm_num : (0:ℝ) < 2)).atTop_mul_const (by positivity)
  have helim := tendsto_exp_neg_atTop_nhds_zero.eventually_le_const ht
  obtain ⟨t, hpos, hx, h1, hroom, hwide, hsmall, hpoly⟩ :=
    ((eventually_gt_atTop (0:ℝ)).and ((hlim.eventually (eventually_ge_atTop X)).and
    ((ulim.eventually (eventually_ge_atTop 1)).and
    ((ulim.eventually (eventually_ge_atTop (2 * (C + ((k:ℝ)+1) * D + τ)))).and
    ((ulim.eventually (eventually_ge_atTop (((k:ℝ)+1) * D + 2 * τ))).and
    (helim.and (mesh_eventually k n B e (half_lt_self hε) c G))))))).exists
  let u := U t
  let W := ((k : ℝ) + 2) * u
  have hu : 0 < u := zero_lt_one.trans_le h1
  have hw : 0 < W := by unfold W; positivity
  have hex : excess k u (B * u) τ = D := by
    rw [excess,mul_div_cancel_right₀ _ hu.ne',Nat.ceil_natCast]
  have hid : u / 2 / e = b t := by
    change b t * 2 * (e : ℝ) / 2 / e = b t
    field_simp
  refine ⟨u,B*u,τ,exp (-t),W,⟨hu, by positivity,ht,(exp_pos _).le,hw,hg,hs,?_,?_,?_,?_⟩,
    hid.symm ▸ hx,?_⟩
  · have hnf : W + 1 ≤ ((k:ℝ)+3)*u := by
      unfold W
      linarith only [show 1 ≤ u from h1]
    refine (mul_le_mul_of_nonneg_left hnf (Nat.cast_nonneg n)).trans ?_
    unfold B
    push_cast
    rw [← mul_assoc]
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  · refine le_min hsmall ?_
    have hden : 0 < slotBound (scaleModuli (k+1) τ u (B*u)) τ W G n / τ + 2 := by
      unfold slotBound
      dsimp only
      positivity
    apply (le_div_iff₀ hden).mpr
    exact (mul_le_mul_of_nonneg_left (grid_denom k n hb ht hu) (exp_pos _).le).trans hpoly
  · rw [hex]
    change 2 * (C + ((k:ℝ)+1) * D + τ) ≤ u at hroom
    linarith only [hroom,hsmall]
  · rw [hex]
    unfold W
    change ((k:ℝ)+1) * D + 2 * τ ≤ u at hwide
    linarith only [hwide,hsmall]
  · rw [hid,show b t = (t / c)^2 from rfl,Real.sqrt_sq (by positivity),
      neg_mul,mul_div_cancel₀ _ hc.ne']

end TwoBand.Calibration.Period.Schedule
