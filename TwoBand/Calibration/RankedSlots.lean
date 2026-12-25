import TwoBand.Calibration.SweepSlots

/-!
Applying the simultaneous phase construction to named candidates and
fillers. An ordering equivalence expresses the frequency order. Only
the number of slots enters the quantitative hypotheses.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Inputs for the Chinese remainder construction, independent of all
symbol patterns and of the choice of order. `n` can be an upper bound
on the total number of slots. -/
structure SlotData (R : Option ι → ℝ) (W G ε : ℝ) (n : ℕ) where
  m : Option ι → ℕ
  τ : ℝ
  ξ : ℝ
  hm : ∀ i, 0 < m i
  hp : Pairwise (fun i j => (m i).Coprime (m j))
  hτ : 0 < τ
  hξ : 0 ≤ ξ
  hR : ∀ i, |R i - τ * (m i : ℝ)| ≤ ξ
  hW : 0 < W
  hG : 0 ≤ G
  hε : 2 * ε < 1
  hfit : n * (W + 1) ≤ R none
  herr : τ + (slotBound m τ W G n / τ + ξ / τ + 1) * ξ ≤ ε

variable {R : Option ι → ℝ} {W G ε B : ℝ}

def SlotData.bound (D : SlotData R W G ε n) : ℝ := slotBound D.m D.τ W G n

theorem SlotData.pos (D : SlotData R W G ε n) : 0 < ε := by
  have ht := D.hτ
  have hx := D.hξ
  have hw := D.hW
  have hg := D.hG
  refine lt_of_lt_of_le ?_ D.herr
  unfold slotBound
  dsimp only
  positivity

theorem SlotData.bound_mono (D : SlotData R W G ε n) {k : ℕ} (h : k ≤ n) :
    slotBound D.m D.τ W G k ≤ D.bound := by
  have ht := D.hτ
  have hw := D.hW
  have hg := D.hG
  unfold bound slotBound
  dsimp only
  exact add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) _

/-- An arithmetic choice made for a slot count bound works for every
smaller actual count, with the same periods, mesh and tolerance. -/
def SlotData.restrict (D : SlotData R W G ε n) {k : ℕ} (h : k ≤ n) : SlotData R W G ε k where
  m := D.m
  τ := D.τ
  ξ := D.ξ
  hm := D.hm
  hp := D.hp
  hτ := D.hτ
  hξ := D.hξ
  hR := D.hR
  hW := D.hW
  hG := D.hG
  hε := D.hε
  hfit := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
    (show 0 ≤ W + 1 by linarith only [D.hW])).trans D.hfit
  herr := by
    have hu := div_le_div_of_nonneg_right (D.bound_mono h) D.hτ.le
    exact (add_le_add_right
      (mul_le_mul_of_nonneg_right (add_le_add_left (add_le_add_left hu _) _) D.hξ) _).trans D.herr

variable {A : Type*} [Fintype A]

/-- Simultaneous placement in a given total order of the named slots.
Injection tests all pairs, including two points of the same slot. -/
structure RankedPlacement (R : Option ι → ℝ) (f : A ≃ Fin (Fintype.card A))
    (phase : A → ι → ℝ) (W G ε B : ℝ) (t : A → ℝ) : Prop where
  pos : ∀ j, 0 < t j
  upper : ∀ j, t j ≤ B
  gap : ∀ i j, f i < f j → t i + W + 3 * G ≤ t j
  phases : ∀ j i, ∃ z : ℤ, |t j - phase j i - z * R (some i)| ≤ ε
  inj : ∀ i j x y (z : ℤ), 0 ≤ x → x ≤ W → 0 ≤ y → y ≤ W →
    t i + x - (t j + y) = z * R none → i = j ∧ x = y

theorem SlotData.place (D : SlotData R W G ε (Fintype.card A))
    (f : A ≃ Fin (Fintype.card A)) (phase : A → ι → ℝ)
    (hp : ∀ a i, 0 ≤ phase a i ∧ phase a i ≤ R (some i)) :
    ∃ t, RankedPlacement R f phase W G ε D.bound t := by
  obtain ⟨t,h⟩ := sweep_slots D.m R (fun j => phase (f.symm j)) D.hm D.hp D.hτ D.hξ D.hR
    (fun j => hp (f.symm j)) D.hW D.hG D.hε D.hfit D.herr
  refine ⟨fun a => t (f a), fun a => h.pos (f a), fun a => h.upper (f a),
    fun a b => h.gap (f a) (f b), ?_, ?_⟩
  · intro j i
    simpa only [Equiv.symm_apply_apply] using h.phases (f j) i
  · intro a b x y z hx hx' hy hy' he
    obtain ⟨hab,hxy⟩ := h.inj (f a) (f b) x y z hx hx' hy hy' he
    exact ⟨f.injective hab,hxy⟩

end TwoBand.Calibration.Period
