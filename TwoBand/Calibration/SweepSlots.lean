import TwoBand.Calibration.PhaseCRT
import Mathlib.Data.Fintype.Option

/-!
Simultaneous placement of finitely many candidate intervals and fillers (§7.4).

Each slot can carry an arbitrary subset of its closed interval of width
`W`. The completion periods are indexed by `some i`. The extra period
`none` is reserved for the sweep. On that circle we leave a unit margin
between slots, including across the seam. This absorbs two phase errors
even when the first slot wraps through zero.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- An explicit upper bound on the final translation, using the CRT
progression spacing for each slot. -/
def slotBound (m : Option ι → ℕ) (τ W G : ℝ) (n : ℕ) : ℝ :=
  let step := τ * ((↑(∏ i, m i) : ℝ) + 1)
  n * (1 + W + 3 * G + step) + step

/-- All order and residue conditions for the translated bounding intervals. -/
structure SlotPlacement (R : Option ι → ℝ) (phase : Fin n → ι → ℝ)
    (W G ε B : ℝ) (t : Fin n → ℝ) : Prop where
  pos : ∀ j, 0 < t j
  upper : ∀ j, t j ≤ B
  gap : ∀ i j, i < j → t i + W + 3 * G ≤ t j
  phases : ∀ j i, ∃ z : ℤ, |t j - phase j i - z * R (some i)| ≤ ε
  inj : ∀ i j x y (z : ℤ), 0 ≤ x → x ≤ W → 0 ≤ y → y ≤ W →
    t i + x - (t j + y) = z * R none → i = j ∧ x = y

private def start (W : ℝ) (i : Fin n) : ℝ := (i.val : ℝ) * (W + 1)

private lemma start_gap {W : ℝ} (hW : 0 < W) {i j : Fin n} (hij : i < j) :
    start W i + W + 1 ≤ start W j := by
  have hc : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
    exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  unfold start
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ W + 1 by positivity)]

private lemma start_bounds {W R : ℝ} (hW : 0 < W) (hfit : n * (W + 1) ≤ R)
    (i : Fin n) : 0 ≤ start W i ∧ start W i + W + 1 ≤ R := by
  have hc : (i.val : ℝ) + 1 ≤ n := by
    exact_mod_cast (show i.val + 1 ≤ n from i.isLt)
  unfold start
  exact ⟨by positivity, by
    linarith only [hfit, mul_le_mul_of_nonneg_right hc (show 0 ≤ W + 1 by positivity)]⟩

private lemma eq_of_short_diff {x y R ε : ℝ} (z : ℤ)
    (hx : -ε ≤ x ∧ x ≤ R - 1 + ε) (hy : -ε ≤ y ∧ y ≤ R - 1 + ε)
    (hε : 2 * ε < 1) (he : x - y = z * R) : x = y := by
  have hR : 0 ≤ R := by linarith
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have hc : (z : ℝ) + 1 ≤ 0 := by exact_mod_cast Int.add_one_le_of_lt hz
    linarith only [hx.1, hy.2, hε, he, mul_le_mul_of_nonneg_right hc hR]
  · simpa [hz, sub_eq_zero] using he
  · have hc : (1 : ℝ) ≤ z := by exact_mod_cast Int.add_one_le_of_lt hz
    linarith only [hx.2, hy.1, hε, he, mul_le_mul_of_nonneg_right hc hR]

/-- Two closed envelopes cannot meet modulo the sweep period.
The lift is chosen once per slot, not once per point. -/
theorem sweep_injective {t : Fin n → ℝ} {W R ε : ℝ} (hW : 0 < W)
    (hε : 2 * ε < 1) (hfit : n * (W + 1) ≤ R)
    (h : ∀ i, ∃ z : ℤ, |t i - (i.val : ℝ) * (W + 1) - z * R| ≤ ε)
    (i j : Fin n) (x y : ℝ) (z : ℤ) (hx : 0 ≤ x) (hx' : x ≤ W)
    (hy : 0 ≤ y) (hy' : y ≤ W) (he : t i + x - (t j + y) = z * R) :
    i = j ∧ x = y := by
  choose q hq using h
  let lift (k : Fin n) (a : ℝ) := t k + a - q k * R
  have near (k : Fin n) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ W) :
      start W k - ε ≤ lift k a ∧ lift k a ≤ start W k + W + ε := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hq k)
    unfold lift start
    constructor <;> linarith only [ha,ha',hl,hu]
  have bounds (k : Fin n) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ W) :
      -ε ≤ lift k a ∧ lift k a ≤ R - 1 + ε := by
    constructor <;> linarith only [near k a ha ha', start_bounds hW hfit k]
  have heq : lift i x = lift j y := by
    apply eq_of_short_diff (z - q i + q j) (bounds i x hx hx') (bounds j y hy hy') hε
    unfold lift
    push_cast
    linarith only [he]
  have hij : i = j := by
    rcases lt_trichotomy i j with hij | hij | hij
    · linarith only [heq, near i x hx hx', near j y hy hy', start_gap hW hij, hε]
    · exact hij
    · linarith only [heq, near i x hx hx', near j y hy hy', start_gap hW hij, hε]
  subst j
  unfold lift at heq
  exact ⟨rfl, by linarith only [heq]⟩

/-- Give each slot its own CRT window. The windows are ordered with
sufficient room for the entire translated interval and a further gap
of `3 * G`. The simultaneous phase vector includes the reserved sweep
position, so translations satisfying the completion phases also give
disjoint images on the sweep circle. -/
theorem sweep_slots (m : Option ι → ℕ) (R : Option ι → ℝ) (phase : Fin n → ι → ℝ)
    {τ ξ W G ε : ℝ} (hm : ∀ i, 0 < m i)
    (hp : Pairwise (fun i j => (m i).Coprime (m j))) (hτ : 0 < τ) (hξ : 0 ≤ ξ)
    (hR : ∀ i, |R i - τ * (m i : ℝ)| ≤ ξ)
    (hphase : ∀ j i, 0 ≤ phase j i ∧ phase j i ≤ R (some i))
    (hW : 0 < W) (hG : 0 ≤ G) (hε : 2 * ε < 1) (hfit : n * (W + 1) ≤ R none)
    (herr : τ + (slotBound m τ W G n / τ + ξ / τ + 1) * ξ ≤ ε) :
    ∃ t, SlotPlacement R phase W G ε (slotBound m τ W G n) t := by
  let step := τ * ((↑(∏ i, m i) : ℝ) + 1)
  let d := 1 + W + 3 * G + step
  have hd : 0 < d := by unfold d step; positivity
  let L (j : Fin n) := ((j.val : ℝ) + 1) * d
  have hL (j : Fin n) : 0 < L j := by unfold L; positivity
  let p (j : Fin n) : Option ι → ℝ
    | none => start W j
    | some i => phase j i
  have hbound (j : Fin n) : ∀ i, 0 ≤ p j i ∧ p j i ≤ R i := by
    rintro (_|i)
    · obtain ⟨hl,hu⟩ := start_bounds hW hfit j
      exact ⟨hl, show start W j ≤ R none by linarith only [hu,hW]⟩
    · exact hphase j i
  choose t hlo hhi ht using fun j =>
    phase_crt m R (p j) hm hp hτ hξ hR (hbound j) (hL j).le
  have hup (j : Fin n) : t j ≤ slotBound m τ W G n := by
    have hc : (j.val : ℝ) + 1 ≤ n := by
      exact_mod_cast (show j.val + 1 ≤ n from j.isLt)
    exact (hhi j).trans (add_le_add_left (mul_le_mul_of_nonneg_right hc hd.le) _)
  have he (j : Fin n) (i : Option ι) : ∃ z : ℤ, |t j - p j i - z * R i| ≤ ε := by
    obtain ⟨z,hz⟩ := ht j i
    refine ⟨z, hz.trans (le_trans ?_ herr)⟩
    have h := div_le_div_of_nonneg_right (hup j) hτ.le
    exact add_le_add_right
      (mul_le_mul_of_nonneg_right (add_le_add_left (add_le_add_left h _) _) hξ) _
  refine ⟨t, fun j => (hL j).trans_le (hlo j), hup, ?_, fun j i => he j (some i),
    sweep_injective hW hε hfit (fun j => he j none)⟩
  intro i j hij
  have hc : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
    exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  have hs : L i + d ≤ L j := by
    unfold L
    linarith only [mul_le_mul_of_nonneg_right hc hd.le]
  have hi : t i ≤ L i + step := hhi i
  change L i + (1 + W + 3 * G + step) ≤ L j at hs
  linarith only [hi, hs, hlo j]

end TwoBand.Calibration.Period
