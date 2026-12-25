import TwoBand.Calibration.AuxiliaryGrid
import TwoBand.Calibration.BandSchedule

/-!
Numerical hypotheses for the finite construction. Only the objects
at the prescribed short intervals are inputs. The auxiliary integer
moduli, their coprimality and the resulting phases are constructed.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule
open Real

variable {α : Type} {k n : ℕ} {u v τ ξ C W G ε : ℝ}

def excess (k : ℕ) (u v τ : ℝ) :=
  τ * (↑(⌈v / u⌉₊ * (k+1).factorial) : ℝ)

def roundBound (k n : ℕ) (u v τ W G : ℝ) :=
  slotBound (scaleModuli (k+1) τ u v) τ W G n

structure Scales (k n : ℕ) (C u v τ ξ W G ε : ℝ) : Prop where
  base : 0 < u
  sweep : 0 < v
  mesh : 0 < τ
  window : 0 ≤ ξ
  width : 0 < W
  gap : 0 ≤ G
  enlarge : 2 * ε < 1
  fit : n * (W + 1) ≤ v
  tolerance : ξ ≤ gridTolerance (scaleModuli (k+1) τ u v) τ W G ε n
  room : C + ((k : ℝ) + 1) * excess k u v τ + ξ ≤ u / 2
  wide : ((k : ℝ) + 1) * (u + excess k u v τ) + τ + ξ ≤ W

/-- After s=k the internal sequence is irrelevant, so extend it constantly. -/
def periods (w : α → ℝ) (p : Option (Fin (k+1)) → α) (s : ℕ) : ℝ :=
  w (p (some ⟨min s k,Nat.lt_succ_of_le (min_le_right _ _)⟩))

lemma periods_at (w : α → ℝ) (p : Option (Fin (k+1)) → α) (i : Fin (k+1)) :
    periods w p i.val = w (p (some i)) := by
  unfold periods
  congr 3
  exact Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))

def Supply (w : α → ℝ) (k : ℕ) (τ u v ξ : ℝ) :=
  ∀ i, ∃ p : α, τ * scaleModuli (k+1) τ u v i ≤ w p ∧ w p ≤ τ * scaleModuli (k+1) τ u v i + ξ

theorem Scales.get (h : Scales k n C u v τ ξ W G ε) (w : α → ℝ)
    (hs : Supply w k τ u v ξ) :
    ∃ p : Option (Fin (k+1)) → α,
      (∃ D : SlotData (clocks k (periods w p) (w (p none))) W G ε n,
        D.bound = roundBound k n u v τ W G) ∧
      (v ≤ w (p none) ∧ w (p none) < v + u + ⌈v / u⌉₊ * excess k u v τ + ξ) ∧
      C ≤ periods w p 0 ∧ (∀ i ≤ k, 0 < periods w p i ∧ periods w p i ≤ W) ∧
      ∀ i < k, periods w p i + C + u / 2 < periods w p (i+1) := by
  obtain ⟨p,hD,hv,hp⟩ := scale_slots w (k+1) n h.base h.sweep h.mesh h.window
    h.width h.gap h.enlarge h.fit h.tolerance hs
  have he : w ∘ p = clocks k (periods w p) (w (p none)) := by
    funext a
    cases a with
    | none => rfl
    | some i => exact (periods_at w p i).symm
  rw [he] at hD
  have hl (i : ℕ) (hi : i ≤ k) :
      ((i : ℝ) + 1) * u + τ ≤ periods w p i ∧
        periods w p i < ((i : ℝ) + 1) * (u + excess k u v τ) + τ + ξ := by
    have hh := hp ⟨i,Nat.lt_succ_of_le hi⟩
    rw [← periods_at w p] at hh
    exact hh
  have hu := h.base
  have ht := h.mesh
  have hn : 0 ≤ excess k u v τ := mul_nonneg ht.le (Nat.cast_nonneg _)
  have hc : C ≤ u / 2 := by
    have hx : 0 ≤ ((k : ℝ) + 1) * excess k u v τ := by positivity
    linarith only [hx,h.room,h.window]
  refine ⟨p,hD,hv,?_,?_,?_⟩
  · have hh := (hl 0 (Nat.zero_le k)).1
    norm_num at hh
    linarith only [hh,hc,hu,ht]
  · intro i hi
    have hle : (i : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hi
    have hp' : 0 < ((i : ℝ) + 1) * u + τ := by positivity
    obtain ⟨ha,hb⟩ := hl i hi
    exact ⟨hp'.trans_le ha,hb.le.trans ((add_le_add_left (add_le_add_left
      (mul_le_mul_of_nonneg_right hle (add_nonneg hu.le hn)) _) _).trans h.wide)⟩
  · intro i hi
    have hle : (i : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hi.le
    have hh := (hl (i+1) hi).1
    rw [Nat.cast_add,Nat.cast_one] at hh
    linarith only [hh,(hl i hi.le).2,mul_le_mul_of_nonneg_right hle hn,h.room]

end TwoBand.Calibration.Period.Schedule
