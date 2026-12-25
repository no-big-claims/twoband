import TwoBand.Calibration.WindowScales

/-!
Quantitative simultaneous phase rounding with growing slot counts.
At mesh exp(−t²)/100 all translations admit a bound exp(Oₖ(t²)),
and the allowable window radius is at least exp(−t³).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule
open Real Finset

private lemma double_power {x : ℝ} (hx : 2 ≤ x) (d : ℕ) :
    x ^ d + x ^ d ≤ x ^ (d + 1) := by
  have hx' : 0 ≤ x := by linarith
  rw [← mul_two, pow_succ]
  exact mul_le_mul_of_nonneg_left hx (pow_nonneg hx' d)

private lemma grid_base (k : ℕ) {t : ℝ} (ht : 10 * (k+4 : ℝ) ≤ t) :
    100 ≤ exp (t^2) ∧ (k : ℝ) + 1 ≤ exp (t^2) ∧
      (exp (-(t^2))/100)⁻¹ ≤ exp (t^2) ^ 2 ∧ exp (-(t^2))/100 ≤ 1 := by
  have ht' : 40 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := add_one_le_exp (t ^ 2)
  have hx : 100 ≤ exp (t^2) := by nlinarith
  refine ⟨hx,by nlinarith,?_,?_⟩
  · rw [exp_neg,inv_div,div_inv_eq_mul,sq (exp (t^2))]
    exact mul_le_mul_of_nonneg_right hx (exp_pos _).le
  · have hh := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t))
    linarith only [hh]

/-- Every completion modulus and the sweep modulus are at most x⁷. -/
private lemma moduli_cap (k : ℕ) {u v x τ : ℝ} (hx : 100 ≤ x)
    (hk : (k : ℝ) + 1 ≤ x) (hu : 1 ≤ u) (hv : 0 < v) (ht : 0 < τ)
    (hu' : u ≤ x) (hv' : v ≤ x) (hf : ((k+1).factorial : ℝ) ≤ x)
    (ht' : τ⁻¹ ≤ x^2) (i : Option (Fin (k+1))) :
    (scaleModuli (k+1) τ u v i : ℝ) ≤ x^7 := by
  let B := ⌈v / u⌉₊
  let N := gridCount (k+1) B τ u
  have hx₀ : 0 ≤ x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hx₂ : 2 ≤ x := by linarith
  have hu₀ := zero_lt_one.trans_le hu
  have hb : 0 < B := Nat.ceil_pos.mpr (div_pos hv hu₀)
  have hb' : (B : ℝ) ≤ x^2 := by
    have hh : (B : ℝ) < v / u + 1 := Nat.ceil_lt_add_one (div_pos hv hu₀).le
    nlinarith only [hh,div_le_self hv.le hu,hv',hx]
  have hn : (N : ℝ) ≤ u * τ⁻¹ + (↑(B * (k+1).factorial) : ℝ) := by
    apply le_of_mul_le_mul_left _ ht
    rw [mul_add,mul_left_comm,mul_inv_cancel₀ ht.ne',mul_one]
    exact (gridCount_spec (k+1) hb ht hu₀).2.2.2.2.le
  have hn' : (N : ℝ) ≤ x^4 := by
    refine hn.trans (le_trans ?_ (double_power hx₂ 3))
    rw [Nat.cast_mul]
    apply add_le_add
    · exact (mul_le_mul hu' ht' (by positivity) hx₀).trans_eq (by ring)
    · exact (mul_le_mul hb' hf (by positivity) (sq_nonneg _)).trans_eq (by ring)
  have haux : (auxModuli (k+1) B N i : ℝ) ≤ x^2 * N + 1 := by
    cases i with
    | none =>
      rw [auxModuli,Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg _)).trans
        (le_add_of_nonneg_right zero_le_one)
    | some j =>
      have hj : (j.val : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast j.isLt
      rw [auxModuli,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        ((hj.trans hk).trans (by nlinarith only [hx₁])) (Nat.cast_nonneg _)) _
  refine haux.trans (le_trans ?_ (double_power hx₂ 6))
  exact add_le_add ((mul_le_mul_of_nonneg_left hn' (sq_nonneg x)).trans_eq (by ring))
    (one_le_pow₀ hx₁)

private lemma product_cap (k : ℕ) {u v x τ : ℝ} (hx : 100 ≤ x)
    (hk : (k : ℝ) + 1 ≤ x) (hu : 1 ≤ u) (hv : 0 < v) (ht : 0 < τ)
    (hu' : u ≤ x) (hv' : v ≤ x) (hf : ((k+1).factorial : ℝ) ≤ x)
    (ht' : τ⁻¹ ≤ x^2) :
    (↑(∏ i, scaleModuli (k+1) τ u v i) : ℝ) ≤ x^(7*(k+2)) := by
  rw [Nat.cast_prod]
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    (fun i _ => moduli_cap k hx hk hu hv ht hu' hv' hf ht' i)).trans ?_
  rw [prod_const,card_univ,Fintype.card_option,Fintype.card_fin,pow_mul]

private lemma translations_cap {x a τ N W G : ℝ} {d : ℕ}
    (hx : 100 ≤ x) (hd : 1 ≤ d) (ht : 0 < τ) (ht' : τ ≤ 1) (ha : 0 ≤ a)
    (hw : 0 < W) (hg : 0 ≤ G) (hn : N ≤ x)
    (hw' : W ≤ x) (hg' : G ≤ x) (hp : a ≤ x^d) :
    N * (1 + W + 3 * G + τ * (a + 1)) + τ * (a + 1) ≤ x^(d+2) := by
  have hx₀ : 0 ≤ x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hxd : x ≤ x^d := (pow_one x).symm.le.trans (pow_le_pow_right₀ hx₁ hd)
  have he : τ * (a + 1) ≤ a + 1 := mul_le_of_le_one_left (by positivity) ht'
  have hu : 1 + W + 3 * G + τ * (a + 1) ≤ 7 * x^d := by linarith only [hx₁,hxd,he,hp,hw',hg']
  have hb : τ * (a+1) ≤ 2 * x^d := by linarith only [hx₁,hxd,he,hp]
  have hx' : 7*x + 2 ≤ x^2 := by nlinarith only [hx]
  refine le_trans (add_le_add (mul_le_mul hn hu (by positivity) hx₀) hb) ?_
  rw [pow_add]
  exact le_trans (le_of_eq (show x * (7 * x^d) + 2 * x^d = x^d * (7*x + 2) by ring))
    (mul_le_mul_of_nonneg_left hx' (pow_nonneg hx₀ _))

/-- The translation bound, allowing all geometric parameters and the
slot count to grow with t. -/
theorem slotBound_growth (k : ℕ) {n : ℕ} {u v W G t : ℝ}
    (ht : 10 * (k+4 : ℝ) ≤ t) (hu : 1 ≤ u) (hv : 0 < v) (hw : 0 < W) (hg : 0 ≤ G)
    (hn : (n : ℝ) ≤ exp (t^2)) (hu' : u ≤ exp (t^2)) (hv' : v ≤ exp (t^2))
    (hw' : W ≤ exp (t^2)) (hg' : G ≤ exp (t^2))
    (hf : ((k+1).factorial : ℝ) ≤ exp (t^2)) :
    let τ := exp (-(t^2))/100
    slotBound (scaleModuli (k+1) τ u v) τ W G n ≤ exp (t^2) ^ (10 * (k+3)) := by
  intro τ
  obtain ⟨hx,hk,hinv,ht'⟩ := grid_base k ht
  have htau : 0 < τ := by unfold τ; positivity
  have hp := product_cap k hx hk hu hv htau hu' hv' hf hinv
  have hd : 1 ≤ 7 * (k+2) := by omega
  refine (translations_cap hx hd htau ht' (Nat.cast_nonneg _) hw hg
    hn hw' hg' hp).trans ?_
  exact pow_le_pow_right₀ (by linarith only [hx]) (by omega)

private lemma window_small {t τ : ℝ} {d : ℕ} (htau : 0 < τ)
    (hinv : τ⁻¹ ≤ exp (t^2) ^ 2) (hd : (d : ℝ) + 2 ≤ t) :
    exp (-(t^3)) * exp (t^2) ^ d ≤ τ := by
  rw [← div_le_one htau, div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left hinv (by positivity)).trans ?_
  rw [mul_assoc, ← pow_add, ← exp_nat_mul, ← exp_add, exp_le_one_iff]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg t)]

/-- The paper's cubic window exponent absorbs both the CRT spacing
and the inverse mesh. No uniformity in k is needed beyond the lower
bound on t. -/
theorem grid_growth (k : ℕ) {n : ℕ} {u v W G t : ℝ}
    (ht : 10 * (k+4 : ℝ) ≤ t) (hu : 1 ≤ u) (hv : 0 < v) (hw : 0 < W) (hg : 0 ≤ G)
    (hn : (n : ℝ) ≤ exp (t^2)) (hu' : u ≤ exp (t^2)) (hv' : v ≤ exp (t^2))
    (hw' : W ≤ exp (t^2)) (hg' : G ≤ exp (t^2))
    (hf : ((k+1).factorial : ℝ) ≤ exp (t^2)) :
    let τ := exp (-(t^2))/100
    exp (-(t^3)) ≤ gridTolerance (scaleModuli (k+1) τ u v) τ W G (exp (-(t^2))) n := by
  intro τ
  let d := 10 * (k+3)
  let m := scaleModuli (k+1) τ u v
  let B := slotBound m τ W G n
  let x := exp (t^2)
  have htau : 0 < τ := by unfold τ; positivity
  have hb : B ≤ x^d := slotBound_growth k ht hu hv hw hg hn hu' hv' hw' hg' hf
  have hb₀ : 0 ≤ B := by unfold B slotBound; dsimp only; positivity
  obtain ⟨hx,_,hinv,_⟩ := grid_base k ht
  have hx₂ : 2 ≤ x := by unfold x; linarith only [hx]
  have hx₁ : 1 ≤ x := by linarith only [hx₂]
  have hden : B / τ + 2 ≤ x^(d+3) := by
    have hh : 2 ≤ x^(d+2) := hx₂.trans ((pow_one x).symm.le.trans
      (pow_le_pow_right₀ hx₁ (by omega)))
    have hh' : B / τ ≤ x^(d+2) := by
      rw [div_eq_mul_inv,pow_add]
      exact mul_le_mul hb hinv (inv_nonneg.mpr htau.le) (pow_nonneg (exp_pos _).le _)
    exact (add_le_add hh' hh).trans (double_power hx₂ (d+2))
  have hd : (↑(d+3) : ℝ) + 2 ≤ t := by unfold d; push_cast; linarith only [ht]
  have hsmall : exp (-(t^3)) * x^(d+3) ≤ τ := window_small htau hinv hd
  refine le_min ?_ ((le_div_iff₀ (show 0 < B / τ + 2 by positivity)).mpr ?_)
  · exact (le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ hx₁)).trans hsmall
  · have hs : τ ≤ exp (-(t^2)) - τ := by unfold τ; linarith only [exp_pos (-(t^2))]
    exact (mul_le_mul_of_nonneg_left hden (exp_pos _).le).trans (hsmall.trans hs)

end TwoBand.Calibration.Period.Schedule
