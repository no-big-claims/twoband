import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Realizing phases for the common fillers of §7.4

For any finite family of periods close to the same grid times pairwise
coprime integers, the same translation approximates every target phase.
The window starts at a prescribed lower bound. Its length and the phase
error are explicit, so the lemma can be used repeatedly for ordered bands.
-/

set_option autoImplicit false

namespace TwoBand.Calibration.Period

variable {ι : Type*} [Fintype ι]

/-- Search one complete CRT period starting at any prescribed grid point. -/
private theorem crt_shift (m a : ι → ℕ) (b : ℕ) (hm : ∀ i, 0 < m i)
    (hp : Pairwise (fun i j => (m i).Coprime (m j))) :
    ∃ n : ℕ, b ≤ n ∧ n < b + ∏ i, m i ∧ ∀ i, a i ≡ n [MOD m i] := by
  let d (i : ι) := a i + m i * b - b
  have hn : ∀ i ∈ Finset.univ, m i ≠ 0 := fun i _ => (hm i).ne'
  let r := Nat.chineseRemainderOfFinset d m Finset.univ hn (hp.set_pairwise _)
  have hr : r.val < ∏ i, m i := Nat.chineseRemainderOfFinset_lt_prod d m hn (hp.set_pairwise _)
  refine ⟨b + r.val, Nat.le_add_right _ _, Nat.add_lt_add_left hr b, fun i => ?_⟩
  have hd : b + d i = a i + m i * b :=
    Nat.add_sub_of_le ((Nat.le_mul_of_pos_left b (hm i)).trans (Nat.le_add_left _ _))
  have hi := (r.property i (Finset.mem_univ _)).add_left b
  rw [hd, Nat.modEq_add_modulus_mul_iff] at hi
  exact hi.symm

/-- Passing from the rounded integer grid back to the real period
costs one mesh size plus the error accumulated over all turns. -/
private theorem phase_error {n m : ℕ} {R p τ ξ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hξ : 0 ≤ ξ) (hR : |R - τ * (m : ℝ)| ≤ ξ) (hp : 0 ≤ p ∧ p ≤ R)
    (hn : ⌊p / τ⌋₊ ≡ n [MOD m]) :
    ∃ z : ℤ, |τ * n - p - z * R| ≤ τ + ((n : ℝ) + ξ / τ + 1) * ξ := by
  let a := ⌊p / τ⌋₊
  obtain ⟨z, hz⟩ := hn.dvd
  have he : (n : ℝ) - a = m * (z : ℝ) := by exact_mod_cast hz
  have h₁ : (a : ℝ) ≤ p / τ := Nat.floor_le (div_nonneg hp.1 hτ.le)
  have h₂ : p / τ < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  have hround : |τ * a - p| ≤ τ := by
    rw [abs_le]
    constructor <;> linarith only [hτ, (le_div_iff₀ hτ).mp h₁, (div_lt_iff₀ hτ).mp h₂]
  have ha : (a : ℝ) ≤ m + ξ / τ := by
    have hu : p ≤ τ * m + ξ := by linarith only [hp.2, (abs_le.mp hR).2]
    have h := h₁.trans (div_le_div_of_nonneg_right hu hτ.le)
    rwa [add_div, mul_div_cancel_left₀ _ hτ.ne'] at h
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hz' : |(z : ℝ)| ≤ (n : ℝ) + ξ / τ + 1 := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hm')
    rw [show (m : ℝ) * |(z : ℝ)| = |(m : ℝ) * z| from by
      rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hm')], ← he]
    have hmz := le_mul_of_one_le_left
      (show 0 ≤ (n : ℝ) + ξ / τ by positivity) hm'
    rw [abs_le]
    constructor <;> linarith only [hmz, ha, Nat.cast_nonneg (α := ℝ) n,
      Nat.cast_nonneg (α := ℝ) a, hm']
  refine ⟨z, ?_⟩
  have heq : τ * n - p - z * R = (τ * a - p) - z * (R - τ * m) := by
    rw [show (n : ℝ) = a + m * (z : ℝ) from by linarith only [he]]
    ring
  rw [heq]
  refine (abs_sub _ _).trans (add_le_add hround ?_)
  rw [abs_mul]
  exact mul_le_mul hz' hR (abs_nonneg _) (by positivity)

/-- Simultaneous approximation of all prescribed phases in one bounded interval.
The hypotheses refer only to the moduli and the target positions. -/
theorem phase_crt (m : ι → ℕ) (R phase : ι → ℝ) {τ ξ L : ℝ}
    (hm : ∀ i, 0 < m i) (hp : Pairwise (fun i j => (m i).Coprime (m j)))
    (hτ : 0 < τ) (hξ : 0 ≤ ξ) (hR : ∀ i, |R i - τ * (m i : ℝ)| ≤ ξ)
    (hphase : ∀ i, 0 ≤ phase i ∧ phase i ≤ R i) (hL : 0 ≤ L) :
    ∃ t : ℝ, L ≤ t ∧ t ≤ L + τ * ((↑(∏ i, m i) : ℝ) + 1) ∧
      ∀ i, ∃ z : ℤ, |t - phase i - z * R i| ≤ τ + (t / τ + ξ / τ + 1) * ξ := by
  obtain ⟨n, hlo, hhi, hn⟩ := crt_shift m (fun i => ⌊phase i / τ⌋₊) ⌈L / τ⌉₊ hm hp
  refine ⟨τ * n, ?_, ?_, fun i => ?_⟩
  · rw [mul_comm, ← div_le_iff₀ hτ]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hlo)
  · have h : (n : ℝ) < ↑⌈L / τ⌉₊ + (↑(∏ i, m i) : ℝ) := by exact_mod_cast hhi
    have h' := Nat.ceil_lt_add_one (div_nonneg hL hτ.le)
    have h'' := mul_lt_mul_of_pos_left (h.trans (add_lt_add_left h' _)) hτ
    rw [mul_add, mul_add, mul_div_cancel₀ _ hτ.ne'] at h''
    linarith only [h'']
  · rw [mul_div_cancel_left₀ _ hτ.ne']
    exact phase_error (hm i) hτ hξ (hR i) (hphase i) (hn i)

end TwoBand.Calibration.Period
