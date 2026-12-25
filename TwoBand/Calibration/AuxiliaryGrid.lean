import TwoBand.Calibration.RankedSlots
import Mathlib.Data.Nat.Factorial.Basic

/-!
Explicit coprime moduli for the simultaneous approximation in §7.4.

It is enough to take `N` a multiple of `B * k!`. The completion moduli
are `N+1, 2*N+1, ..., k*N+1`, and the sweep modulus is `B*N`. This
avoids a second prime-selection problem for the auxiliary grid. The
actual step and sweep primes still have to lie in the short windows.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period

def auxModuli (k B N : ℕ) : Option (Fin k) → ℕ
  | none => B * N
  | some i => (i.val + 1) * N + 1

variable {k B N : ℕ}

theorem auxModuli_pos (k : ℕ) (hB : 0 < B) (hN : 0 < N) :
    ∀ i, 0 < auxModuli k B N i
  | none => Nat.mul_pos hB hN
  | some _ => Nat.succ_pos _

private lemma coprime_base (a N : ℕ) : ((a + 1) * N + 1).Coprime N := by
  rw [Nat.add_comm _ 1, Nat.coprime_add_mul_right_left]
  exact Nat.coprime_one_left _

/-- Subtracting two completion moduli gives `(j-i)*N`.
Both factors are coprime to the smaller modulus since `j-i ∣ N`. -/
private lemma coprime_pair (hk : k.factorial ∣ N) {i j : Fin k} (h : i < j) :
    ((i.val + 1) * N + 1).Coprime ((j.val + 1) * N + 1) := by
  have hd : j.val - i.val ∣ N :=
    (Nat.dvd_factorial (Nat.sub_pos_of_lt h) ((Nat.sub_le _ _).trans j.isLt.le)).trans hk
  have hb := coprime_base i.val N
  apply (Nat.coprime_sub_self_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right N (Nat.add_le_add_right (Fin.le_def.mp h.le) 1)) 1)).mp
  rw [Nat.add_sub_add_right, ← Nat.sub_mul, Nat.add_sub_add_right]
  exact (hb.of_dvd_right hd).mul_right hb

theorem auxModuli_coprime (hB : B ∣ N) (hk : k.factorial ∣ N) :
    Pairwise (fun i j => (auxModuli k B N i).Coprime (auxModuli k B N j)) := by
  rintro (_|i) (_|j) hij
  · exact False.elim (hij rfl)
  · have hb := coprime_base j.val N
    exact ((hb.of_dvd_right hB).mul_right hb).symm
  · have hb := coprime_base i.val N
    exact (hb.of_dvd_right hB).mul_right hb
  · rcases lt_or_gt_of_ne (show i ≠ j from fun h => hij (congrArg some h)) with h|h
    · exact coprime_pair hk h
    · exact (coprime_pair hk h).symm

variable {τ ξ u W G ε : ℝ}

def gridCount (k B : ℕ) (τ u : ℝ) : ℕ :=
  let d := B * k.factorial
  d * ⌈u / (τ * d)⌉₊

/-- Round up to the next admissible grid size. The loss is at most
one mesh times the required divisor, before scaling by the slot index. -/
theorem gridCount_spec (k : ℕ) (hB : 0 < B) (hτ : 0 < τ) (hu : 0 < u) :
    let N := gridCount k B τ u
    0 < N ∧ B ∣ N ∧ k.factorial ∣ N ∧
      u ≤ τ * N ∧ τ * N < u + τ * (↑(B * k.factorial) : ℝ) := by
  let d := B * k.factorial
  have hd : 0 < d := Nat.mul_pos hB (Nat.factorial_pos _)
  have ht : 0 < τ * d := by positivity
  have hdiv := div_pos hu ht
  let a := ⌈u / (τ * d)⌉₊
  change 0 < d * a ∧ B ∣ d * a ∧ k.factorial ∣ d * a ∧
    u ≤ τ * (↑(d * a) : ℝ) ∧ τ * (↑(d * a) : ℝ) < u + τ * d
  refine ⟨Nat.mul_pos hd (Nat.ceil_pos.mpr hdiv),
    (Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_right d a),
    (Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_right d a), ?_, ?_⟩
  · rw [Nat.cast_mul, ← mul_assoc, mul_comm]
    exact (div_le_iff₀ ht).mp (Nat.le_ceil _)
  · have hh := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one hdiv.le) ht
    rw [mul_add, mul_div_cancel₀ _ ht.ne', mul_one] at hh
    rw [Nat.cast_mul, ← mul_assoc]
    exact hh

theorem auxiliary_size (k : ℕ) (hB : 0 < B) (hτ : 0 < τ) (hu : 0 < u) :
    ∃ N : ℕ, 0 < N ∧ B ∣ N ∧ k.factorial ∣ N ∧
      u ≤ τ * N ∧ τ * N < u + τ * (↑(B * k.factorial) : ℝ) :=
  ⟨gridCount k B τ u, gridCount_spec k hB hτ hu⟩

/-- A sufficient error tolerance requiring no self-referential estimate. -/
def gridTolerance {ι : Type*} [Fintype ι] (m : Option ι → ℕ)
    (τ W G ε : ℝ) (n : ℕ) : ℝ :=
  min τ ((ε - τ) / (slotBound m τ W G n / τ + 2))

variable {ι : Type*} [Fintype ι] {m : Option ι → ℕ} {n : ℕ}

private lemma gridDen_pos (m : Option ι → ℕ) (n : ℕ)
    (hτ : 0 < τ) (hW : 0 < W) (hG : 0 ≤ G) :
    0 < slotBound m τ W G n / τ + 2 := by
  unfold slotBound
  dsimp only
  positivity

theorem gridTolerance_pos (m : Option ι → ℕ) (n : ℕ)
    (hτ : 0 < τ) (hle : τ < ε) (hW : 0 < W) (hG : 0 ≤ G) :
    0 < gridTolerance m τ W G ε n :=
  lt_min hτ (div_pos (sub_pos.mpr hle) (gridDen_pos m n hτ hW hG))

theorem gridTolerance_spec (hτ : 0 < τ) (hξ : 0 ≤ ξ) (hW : 0 < W) (hG : 0 ≤ G)
    (h : ξ ≤ gridTolerance m τ W G ε n) :
    τ + (slotBound m τ W G n / τ + ξ / τ + 1) * ξ ≤ ε := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
  have hu := (le_div_iff₀ (gridDen_pos m n hτ hW hG)).mp h₂
  have hl := (div_le_one hτ).mpr h₁
  linarith only [hu, mul_le_mul_of_nonneg_right hl hξ]

/-- Supply actual periods in the short windows. The type `α` can
bundle a prime with the splitting, principality and exclusion data.
The selected objects and their window bounds are retained. -/
theorem auxiliary_slots {α : Type*} (logSize : α → ℝ) (k n : ℕ)
    (hB : 0 < B) (hN : 0 < N) (hd : B ∣ N) (hk : k.factorial ∣ N)
    (hτ : 0 < τ) (hξ : 0 ≤ ξ) (hW : 0 < W) (hG : 0 ≤ G) (hε : 2 * ε < 1)
    (hfit : n * (W + 1) ≤ τ * (↑(B * N) : ℝ))
    (htol : ξ ≤ gridTolerance (auxModuli k B N) τ W G ε n)
    (supply : ∀ i, ∃ p : α, τ * auxModuli k B N i ≤ logSize p ∧
      logSize p ≤ τ * auxModuli k B N i + ξ) :
    ∃ p : Option (Fin k) → α,
      (∀ i, τ * auxModuli k B N i ≤ logSize (p i) ∧ logSize (p i) ≤ τ * auxModuli k B N i + ξ) ∧
      (∃ D : SlotData (logSize ∘ p) W G ε n,
        D.bound = slotBound (auxModuli k B N) τ W G n) := by
  choose p hp using supply
  refine ⟨p,hp,⟨⟨auxModuli k B N,τ,ξ,auxModuli_pos k hB hN,auxModuli_coprime hd hk,
    hτ,hξ,?_,hW,hG,hε,hfit.trans (hp none).1,gridTolerance_spec hτ hξ hW hG htol⟩,rfl⟩⟩
  intro i
  rw [Function.comp_apply, abs_of_nonneg (sub_nonneg.mpr (hp i).1)]
  linarith only [(hp i).2]

/-- All auxiliary moduli directly from the base scale and sweep scale. -/
def scaleModuli (k : ℕ) (τ u v : ℝ) : Option (Fin k) → ℕ :=
  let b := ⌈v / u⌉₊
  auxModuli k b (gridCount k b τ u)

/-- At fixed scales `u,v`, assume only the numerical bounds and
short windows at the explicit targets. The bounds track the excess
from both upward roundings and the choice inside each window. -/
theorem scale_slots {α : Type*} (logSize : α → ℝ) (k n : ℕ) {v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hτ : 0 < τ) (hξ : 0 ≤ ξ)
    (hW : 0 < W) (hG : 0 ≤ G) (hε : 2 * ε < 1) (hfit : n * (W + 1) ≤ v)
    (htol : ξ ≤ gridTolerance (scaleModuli k τ u v) τ W G ε n)
    (supply : ∀ i, ∃ p : α, τ * scaleModuli k τ u v i ≤ logSize p ∧
      logSize p ≤ τ * scaleModuli k τ u v i + ξ) :
    let b := ⌈v / u⌉₊
    let loss := τ * (↑(b * k.factorial) : ℝ)
    ∃ p : Option (Fin k) → α,
      (∃ D : SlotData (logSize ∘ p) W G ε n, D.bound = slotBound (scaleModuli k τ u v) τ W G n) ∧
      (v ≤ logSize (p none) ∧ logSize (p none) < v + u + b * loss + ξ) ∧
      ∀ i : Fin k, ((i.val : ℝ) + 1) * u + τ ≤ logSize (p (some i)) ∧
        logSize (p (some i)) < ((i.val : ℝ) + 1) * (u + loss) + τ + ξ := by
  intro b loss
  let N := gridCount k b τ u
  have hb : 0 < b := Nat.ceil_pos.mpr (div_pos hv hu)
  obtain ⟨hN,hd,hk,hl,hr⟩ := gridCount_spec k hb hτ hu
  have hb₀ : v ≤ b * u := (div_le_iff₀ hu).mp (Nat.le_ceil _)
  have hb₁ : b * u < v + u := by
    have hh := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos hv hu).le) hu
    rwa [add_mul, div_mul_cancel₀ _ hu.ne', one_mul] at hh
  have hb' : (0 : ℝ) < b := by positivity
  have he : τ * (↑(b * N) : ℝ) = b * (τ * N) := by rw [Nat.cast_mul, mul_left_comm]
  have hlo : v ≤ τ * (↑(b * N) : ℝ) :=
    (hb₀.trans (mul_le_mul_of_nonneg_left hl hb'.le)).trans_eq he.symm
  obtain ⟨p,hp,D⟩ := auxiliary_slots logSize k n hb hN hd hk hτ hξ hW hG hε
    (hfit.trans hlo) htol supply
  refine ⟨p,D,⟨hlo.trans (hp none).1, (hp none).2.trans_lt ?_⟩, ?_⟩
  · change τ * (↑(b * N) : ℝ) + ξ < _
    rw [he]
    have ht : τ * N < u + loss := hr
    linarith only [hb₁,mul_lt_mul_of_pos_left ht hb']
  · intro i
    have hi : (0 : ℝ) < i.val + 1 := by positivity
    have ht : τ * N < u + loss := hr
    have hl' : u ≤ τ * N := hl
    have h := hp (some i)
    simp only [auxModuli, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h
    constructor <;> linarith only [h, mul_lt_mul_of_pos_left ht hi,
      mul_le_mul_of_nonneg_left hl' hi.le]

end TwoBand.Calibration.Period
