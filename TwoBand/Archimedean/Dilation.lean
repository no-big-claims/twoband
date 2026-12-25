import TwoBand.Archimedean.Cascade
import TwoBand.Archimedean.PolyDeform
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Reciprocal weights of cascade edges and simplex dilations

This file treats the accounting at the end of §5.5 and the dilation step of §5.6.
The product formula supplies an inequality for each finite family. The argument
here removes its terminal fee. The original windows can have different ratios.
-/

noncomputable section
set_option autoImplicit false
open Real Filter Topology NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open scoped BigOperators Classical

namespace TwoBand.Archimedean

namespace EdgePrices

/-- The entries of l and u are logarithms of positive pivots.
The parameter γ is the Euler constant in the application. -/
def node {m : ℕ} (γ B : ℝ) (p q l u : Fin m → ℝ) : ℝ :=
  B + ∑ i, ((p i * (log (p i) - γ) - q i * (log (q i) - γ)) / 2 -
             (p i * l i + q i * u i))

theorem node_scale {m : ℕ} (γ B : ℝ) (p q l u : Fin m → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) {a : ℝ} (ha : 0 < a) :
    node γ (a * B) (fun i => a * p i) (fun i => a * q i)
      (fun i => l i + log a / 2) (fun i => u i - log a / 2) =
    a * node γ B p q l u := by
  unfold node
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_mul ha.ne' (hp i).ne', Real.log_mul ha.ne' (hq i).ne']
  ring

/-- Each triangular pivot occurs exactly once in the weighted sum of log radii. -/
lemma sum_radii {n : ℕ} (p ρ l : Fin (n+1) → ℝ) (u : Fin n → ℝ) (C : ℝ)
    (h₀ : ρ 0 = C + l 0) (h : ∀ j : Fin n, ρ j.succ = u j + l j.succ)
    (ht : l (Fin.last n) = log (p (Fin.last n)) / 2) :
    ∑ j, p j * ρ j = p 0 * C + p (Fin.last n) * log (p (Fin.last n)) / 2 +
      ∑ j : Fin n, (p j.castSucc * l j.castSucc + p j.succ * u j) := by
  have hh := Fin.sum_univ_castSucc (fun j => p j * l j)
  rw [Fin.sum_univ_succ, ht] at hh
  rw [Fin.sum_univ_succ, h₀]
  simp_rw [h, mul_add, Finset.sum_add_distrib]
  linarith

/-- Telescope of the archimedean expression after the penalty and height estimates,
including the terminal term of the cascade product formula. -/
theorem telescope {n m : ℕ} (γ C : ℝ) (B : Fin n → ℝ)
    (p ρ l : Fin (n+1) → Fin m → ℝ) (u : Fin n → Fin m → ℝ)
    (h₀ : ∀ i, ρ 0 i = C + l 0 i)
    (h : ∀ j : Fin n, ∀ i, ρ j.succ i = u j i + l j.succ i)
    (ht : ∀ i, l (Fin.last n) i = log (p (Fin.last n) i) / 2) :
    (∑ j, B j) + (∑ i, p (Fin.last n) i) / 2 -
      (∑ j, ∑ i, p j i * ρ j i) +
      (∑ i, p 0 i * (C + (log (p 0 i) - γ) / 2)) =
    (∑ j : Fin n, node γ (B j) (p j.castSucc) (p j.succ) (l j.castSucc) (u j)) +
      (1 - γ) * (∑ i, p (Fin.last n) i) / 2 := by
  have col (i : Fin m) :
      p (Fin.last n) i / 2 - (∑ j, p j i * ρ j i) +
        p 0 i * (C + (log (p 0 i) - γ) / 2) =
      (∑ j : Fin n, ((p j.castSucc i * (log (p j.castSucc i) - γ) -
          p j.succ i * (log (p j.succ i) - γ)) / 2 -
          (p j.castSucc i * l j.castSucc i + p j.succ i * u j i))) +
        (1 - γ) * p (Fin.last n) i / 2 := by
    have hs := sum_radii (fun j => p j i) (fun j => ρ j i)
      (fun j => l j i) (fun j => u j i) C (h₀ i) (fun j => h j i) (ht i)
    have hh := Fin.sum_univ_castSucc (fun j => p j i * (log (p j i) - γ))
    rw [Fin.sum_univ_succ] at hh
    rw [hs, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib]
    linarith
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => col i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_comm,
    Finset.sum_add_distrib, Finset.sum_comm (f := fun i (j : Fin n) =>
      (p j.castSucc i * (log (p j.castSucc i) - γ) -
        p j.succ i * (log (p j.succ i) - γ)) / 2 -
        (p j.castSucc i * l j.castSucc i + p j.succ i * u j i)),
    ← Finset.sum_div, ← Finset.mul_sum] at hh
  unfold node
  rw [Finset.sum_add_distrib]
  linarith

end EdgePrices


namespace Simplex

variable {ι : Type} [Fintype ι]

/-- Copies on level r of the simplex. -/
def Level (ι : Type) [Fintype ι] (r : ℕ) := {x : ι → ℕ // ∑ i, x i = r}

namespace Level

variable {n : ℕ}

def coord (x : Level ι n) : ι → ℕ := x.val

theorem sum_coord (x : Level ι n) : ∑ i, x.coord i = n := x.property

theorem le (x : Level ι n) (i : ι) : x.coord i ≤ n := by
  exact (Finset.single_le_sum (f := x.coord) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq x.sum_coord

def repr (x : Level ι n) (i : ι) : Fin (n+1) :=
  ⟨x.coord i, Nat.lt_succ_iff.mpr (x.le i)⟩

@[ext] theorem ext {x y : Level ι n} (h : ∀ i, x.coord i = y.coord i) : x = y :=
  Subtype.ext (funext h)

theorem repr_inj : Function.Injective (repr (ι := ι) (n := n)) :=
  fun _ _ h => ext fun i => congrArg Fin.val (congrFun h i)

instance : Fintype (Level ι n) := Fintype.ofInjective repr repr_inj

theorem card_le : Fintype.card (Level ι n) ≤ (n + 1) ^ Fintype.card ι := by
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective (repr (ι := ι) (n := n)) repr_inj

def origin : Level ι 0 := ⟨fun _ => 0, by simp⟩

def vertex (i : ι) (n : ℕ) : Level ι n :=
  ⟨fun a => if i = a then n else 0, by simp⟩

instance [Nonempty ι] : Nonempty (Level ι n) :=
  ⟨vertex (Classical.arbitrary ι) n⟩

/-- B(x) is the logarithm of the dilation of a copy, with s the log ratios. -/
def B (s : ι → ℝ) (x : Level ι n) : ℝ := ∑ i, (x.coord i : ℝ) * s i

theorem B_ge {s : ι → ℝ} {a : ℝ} (ha : ∀ i, a ≤ s i) (x : Level ι n) :
    (n : ℝ) * a ≤ B s x := by
  calc
    _ = ∑ i, (x.coord i : ℝ) * a := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, x.sum_coord]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (ha i) (by positivity)

def scale (s : ι → ℝ) (x : Level ι n) : Factor := ⟨exp (B s x), exp_pos _⟩

def weight (s : ι → ℝ) (x : Level ι n) : ℝ := (x.scale s).val⁻¹

lemma origin_weight (s : ι → ℝ) : weight s origin = 1 := by
  simp [weight, scale, B, coord, origin]

lemma weight_pos (s : ι → ℝ) (x : Level ι n) : 0 < weight s x :=
  inv_pos.mpr (x.scale s).property

end Level

/-- Weighted size of the terminal level. -/
def boundary (s : ι → ℝ) (n : ℕ) : ℝ := ∑ x : Level ι n, x.weight s

theorem boundary_ge (s : ι → ℝ) (n : ℕ) : 0 ≤ boundary s n :=
  Finset.sum_nonneg fun x _ => (x.weight_pos s).le

theorem boundary_le {s : ι → ℝ} {a : ℝ} (ha : ∀ i, a ≤ s i) (n : ℕ) :
    boundary s n ≤ ((n : ℝ)+1) ^ Fintype.card ι / exp a ^ n := by
  calc
    _ ≤ ∑ _x : Level ι n, (exp a ^ n)⁻¹ := by
      refine Finset.sum_le_sum fun x _ => ?_
      apply (inv_le_inv₀ (x.scale s).property (by positivity)).mpr
      exact (Real.exp_nat_mul a n).symm.le.trans (exp_le_exp.mpr (x.B_ge ha))
    _ = (Fintype.card (Level ι n) : ℝ) / exp a ^ n := by
      simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast Level.card_le) (by positivity)

theorem boundary_tendsto {s : ι → ℝ} (hs : ∀ i, 0 < s i) :
    Tendsto (boundary s) atTop (𝓝 0) := by
  obtain ⟨a, ha, hmin⟩ : ∃ a : ℝ, 0 < a ∧ ∀ i, a ≤ s i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ s Finset.univ_nonempty
    exact ⟨s i, hs i, fun j => hi j (Finset.mem_univ _)⟩
  have hg := tendsto_pow_const_div_const_pow_of_one_lt (Fintype.card ι)
    (Real.one_lt_exp_iff.mpr ha)
  have he := (hg.comp (tendsto_add_atTop_nat 1)).mul_const (exp a)
  rw [zero_mul] at he
  refine squeeze_zero (boundary_ge s) (fun n => (boundary_le hmin n).trans ?_) he
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [← div_div, div_mul_cancel₀ _ (exp_pos a).ne']

/-- Copies carrying original windows, up to and including the last level. -/
abbrev Copies (ι : Type) [Fintype ι] (n : ℕ) := Σ j : Fin (n + 1), Level ι j.val

def origin (ι : Type) [Fintype ι] (n : ℕ) : Copies ι n := ⟨0, Level.origin⟩

private lemma total_mass {J : Type} [Fintype J] (w : J → ℝ)
    (hw : ∀ x, 0 < w x) (x₀ : J) (h : w x₀ = 1) : 1 ≤ ∑ j, w j :=
  h.symm.le.trans (Finset.single_le_sum (f := w) (fun j _ => (hw j).le) (Finset.mem_univ x₀))

set_option maxHeartbeats 600000 in
/-- Remove the terminal term, allowing an arbitrary additive error for
approximation of endpoints and zero padding. -/
theorem remove_tail {s : ι → ℝ} (hs : ∀ i, 0 < s i)
    {f : Factor → ℝ} (hf : Mean.Bdd f) (C : ℝ)
    (h : ∀ n : ℕ, ∀ g : Factor, ∀ ε : ℝ, 0 < ε →
      (∑ x : Copies ι n, x.2.weight s * f (g * x.2.scale s)) ≤ C * boundary s n + ε) :
    invFactorMean f ≤ 0 := by
  have ht := (boundary_tendsto hs).const_mul |C|
  rw [mul_zero] at ht
  refine ge_of_tendsto ht (.of_forall fun n => ?_)
  have hmass : 1 ≤ ∑ x : Copies ι n, x.2.weight s :=
    total_mass (fun x : Copies ι n => x.2.weight s) (fun x => x.2.weight_pos s)
      (origin ι n) (Level.origin_weight s)
  refine invFactorMean_le_weighted hf (fun x : Copies ι n => x.2.scale s)
    (fun x => x.2.weight s) (zero_lt_one.trans_le hmass) fun g => ?_
  have h₁ := le_of_forall_pos_le_add (h n g)
  exact h₁.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (boundary_ge s n)).trans
    (le_mul_of_one_le_left (mul_nonneg (abs_nonneg C) (boundary_ge s n)) hmass))

end Simplex


namespace Simplex

variable {ι : Type} [Fintype ι] {n : ℕ}

namespace Level

/-- Which terminal column receives window i from this copy on level j. -/
def extend {j : ℕ} (hj : j ≤ n) (i : ι) (x : Level ι j) : Level ι n :=
  ⟨fun a => x.coord a + if i = a then n - j else 0, by
    simp only [Finset.sum_add_distrib, x.sum_coord, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    omega⟩

lemma B_extend {j : ℕ} (hj : j ≤ n) (i : ι) (x : Level ι j) (s : ι → ℝ) :
    (x.extend hj i).B s = x.B s + ((n - j : ℕ) : ℝ) * s i := by
  simp [B, extend, coord, add_mul, Finset.sum_add_distrib, ite_mul]

/-- At each active level, subtract the remaining steps in coordinate i. -/
def cut {j : ℕ} (hj : j ≤ n) (i : ι) (x : Level ι n) (h : n - j ≤ x.coord i) : Level ι j :=
  ⟨fun a => x.coord a - if i = a then n - j else 0, by
    have hh : ∀ a, (if i = a then n - j else 0) ≤ x.coord a := by
      intro a
      split
      · subst a; exact h
      · exact Nat.zero_le _
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun a _ => Nat.sub_add_cancel (hh a)
    rw [Finset.sum_add_distrib, x.sum_coord] at hs
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hs
    dsimp only
    omega⟩

/-- At level j the active terminal columns for i are in bijection with
the copies of that level. In particular there is no multiplicity factor. -/
def activeEquiv {j : ℕ} (hj : j ≤ n) (i : ι) :
    Level ι j ≃ {x : Level ι n // n - j ≤ x.coord i} where
  toFun x := ⟨x.extend hj i, by simp [extend, coord]⟩
  invFun x := x.val.cut hj i x.property
  left_inv x := by ext a; simp [cut, extend, coord]
  right_inv x := by
    apply Subtype.ext
    ext a
    change x.val.coord a - (if i = a then n - j else 0) +
      (if i = a then n - j else 0) = x.val.coord a
    apply Nat.sub_add_cancel
    split
    · subst a; exact x.property
    · exact Nat.zero_le _

lemma eq_of_away {x y : Level ι n} (i : ι)
    (h : ∀ k, k ≠ i → x.coord k = y.coord k) : x = y := by
  have he := Finset.sum_congr (s₁ := Finset.univ.erase i) rfl fun k hk =>
    h k (Finset.mem_erase.mp hk).1
  have hx := Finset.sum_erase_add _ x.coord (Finset.mem_univ i)
  have hy := Finset.sum_erase_add _ y.coord (Finset.mem_univ i)
  rw [x.sum_coord, he] at hx
  rw [y.sum_coord] at hy
  ext k
  by_cases hk : k = i
  · subst k; exact Nat.add_left_cancel (hx.trans hy.symm)
  · exact h k hk

end Level

/-- Logarithms of left endpoints and of the ratios of the original windows. -/
abbrev Logs (ι : Type) := (ι → ℝ) × (ι → ℝ)

abbrev Column (ι : Type) [Fintype ι] (n : ℕ) := ι × Level ι n

/-- Number of zero-signal bands between an edge and the start of the actual path. -/
def missing (j : ℕ) (y : Column ι n) : ℕ := n - j - y.2.coord y.1

/-- Log frequency at edge j. The last edge is numbered n+1.
At padding steps the log frequency increases by δ instead of the log ratio. -/
def edge (p : Logs ι) (δ : ℝ) (j : ℕ) (y : Column ι n) : ℝ :=
  p.1 y.1 + y.2.B p.2 + ((j : ℝ) - n + missing j y) * p.2 y.1 -
    missing j y * δ

lemma edge_tail (p : Logs ι) (δ : ℝ) (i : ι) (x : Level ι n) :
    edge p δ (n+1) (i,x) = p.1 i + p.2 i + x.B p.2 := by
  simp [edge, missing]; ring

lemma edge_step (p : Logs ι) (δ : ℝ) (j : ℕ) (y : Column ι n) :
    edge p δ (j+1) y = edge p δ j y +
      if n - j ≤ y.2.coord y.1 then p.2 y.1 else δ := by
  by_cases h : n - j ≤ y.2.coord y.1
  · have h₀ : missing j y = 0 := Nat.sub_eq_zero_of_le h
    have h₁ : missing (j+1) y = 0 := by unfold missing; omega
    rw [ite_eq_left h, edge, edge, h₁, h₀, Nat.cast_add, Nat.cast_one, Nat.cast_zero]; ring
  · have h₁ : missing j y = missing (j+1) y + 1 := by unfold missing; omega
    rw [ite_eq_right h, edge, edge, h₁]; push_cast; ring

lemma edge_active (p : Logs ι) (δ : ℝ) {j : ℕ} (hj : j ≤ n)
    (i : ι) (x : Level ι j) :
    edge p δ j (i,x.extend hj i) = p.1 i + x.B p.2 ∧
    edge p δ (j+1) (i,x.extend hj i) = p.1 i + x.B p.2 + p.2 i := by
  have he : n - j ≤ (x.extend hj i).coord i :=
    (Level.activeEquiv hj i x).property
  have h₀ : missing j (i,x.extend hj i) = 0 := Nat.sub_eq_zero_of_le he
  rw [edge_step, ite_eq_left he]
  suffices hh : edge p δ j (i,x.extend hj i) = p.1 i + x.B p.2 by
    rw [hh]; exact ⟨rfl,rfl⟩
  rw [edge, h₀, Level.B_extend, Nat.cast_sub hj, Nat.cast_zero]
  ring

end Simplex


namespace Simplex

variable {ι : Type} [Fintype ι] {n : ℕ}

def edgeForm (j : ℕ) (y : Column ι n) : Module.Dual ℝ (Logs ι) where
  toFun p := edge p 0 j y
  map_add' p q := by
    simp [edge, Level.B, mul_add, Finset.sum_add_distrib]; ring
  map_smul' t p := by
    simp only [edge, Level.B, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul, mul_add, mul_sub, Finset.mul_sum]
    simp_rw [mul_left_comm _ t]
    ring

lemma edgeForm_separates (j : ℕ) {y z : Column ι n} (hne : y ≠ z) :
    ∃ p, edgeForm j y p ≠ edgeForm j z p := by
  obtain ⟨i,x⟩ := y
  obtain ⟨k,y⟩ := z
  by_cases hik : i = k
  · subst k
    obtain ⟨a, ha, he⟩ : ∃ a, a ≠ i ∧ x.coord a ≠ y.coord a := by
      by_contra! h
      exact hne (Prod.ext rfl (Level.eq_of_away i h))
    refine ⟨(0, fun u => if a = u then 1 else 0), ?_⟩
    simpa [edgeForm, edge, Level.B, ha, mul_ite] using he
  · refine ⟨(fun u => if i = u then 1 else 0, 0), ?_⟩
    simp [edgeForm, edge, Level.B, hik]

/-- At δ = 0 the paths are allowed to start with zero-length padding
bands. We arrange distinct frequencies even on these edges. -/
def Regular (n : ℕ) (p : Logs ι) (δ : ℝ) : Prop :=
  ∀ j : Fin (n+2), Function.Injective (edge p δ j.val : Column ι n → ℝ)

private lemma perturb {V I : Type} [AddCommGroup V] [Module ℝ V] [Finite I]
    (F : I → Module.Dual ℝ V) (hne : ∀ i, ∃ v, F i v ≠ 0) (v : V) :
    ∃ u, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, F i (v + t • u) ≠ 0 := by
  obtain ⟨u, hu⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists F hne
  refine ⟨u, eventually_all.mpr fun i => ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  by_cases h : F i v = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [h, zero_add]
    exact mul_ne_zero (ne_of_gt ht) (hu i)
  · have hc : Continuous (fun t : ℝ => F i v + t * F i u) := by fun_prop
    exact (hc.continuousWithinAt.tendsto.eventually_ne (by simpa using h))

/-- Only finitely many coincidences need to be avoided for a fixed simplex.
This replaces a countable rational-independence condition by finitely many
linear constraints, including all potential padding edges. -/
theorem regular_dense (n : ℕ) (p : Logs ι) :
    ∃ u : Logs ι, ∀ᶠ t : ℝ in 𝓝[>] 0, Regular n (p + t • u) 0 := by
  let I := Fin (n+2) × {yz : Column ι n × Column ι n // yz.1 ≠ yz.2}
  let F : I → Module.Dual ℝ (Logs ι) := fun y =>
    edgeForm y.1.val y.2.val.1 - edgeForm y.1.val y.2.val.2
  have hne (i : I) : ∃ v, F i v ≠ 0 := by
    obtain ⟨v,hv⟩ := edgeForm_separates i.1.val i.2.property
    exact ⟨v, sub_ne_zero.mpr hv⟩
  obtain ⟨u,hu⟩ := perturb F hne p
  refine ⟨u, ?_⟩
  filter_upwards [hu] with t ht
  intro j x y he
  by_contra hxy
  exact ht ⟨j,⟨(x,y),hxy⟩⟩ (sub_eq_zero.mpr he)

/-- Once frequencies are distinct, they stay distinct for sufficiently
small positive log padding. -/
theorem regular_padding {p : Logs ι} (hp : Regular n p 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, Regular n p δ := by
  unfold Regular Function.Injective
  simp only [eventually_all]
  intro j x y
  by_cases h : x = y
  · exact .of_forall fun _ _ => h
  have hc : Continuous (fun δ => edge p δ j.val x - edge p δ j.val y) := by
    unfold edge; fun_prop
  have h0 := sub_ne_zero.mpr (fun he => h (hp j he))
  filter_upwards [hc.continuousWithinAt.tendsto.eventually_ne h0] with δ hd
  exact fun he => (hd (sub_eq_zero.mpr he)).elim

end Simplex


namespace Simplex

variable {ι K X : Type} [Fintype ι] [Field K]
  {A : Env X} {n : ℕ}

open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus

/-- One group of windows with the same full sector. The map into the
global index is needed because different blocks use the same simplex. -/
structure Block (ι K : Type) [Field K] {X : Type} (A : Env X) where
  m : ℕ
  hm : 0 < m
  idx : Fin m ↪ ι
  sec : Sector
  sig : Fin m → X → 𝓞 K
  typed : ∀ i, A.Typed sec (sig i)
  top : Fin m → ℝ

/-- A single assignment stores independent coordinates of all copies.
Each page reads just the copies belonging to its level. -/
def cube (A : Env X) (ι : Type) [Fintype ι] (n : ℕ) : Env (Copies ι n → X) :=
  Env.pi (fun _ => A)

theorem cube_proj (A : Env X) (c : Copies ι n) :
    (cube A ι n).Local A (fun x => x c) := fun _ _ _ h => h c

def dilation (s : ι → ℝ) (g : Factor) (x : Copies ι n) : Factor :=
  g * x.2.scale s

namespace Block

variable (b : Block ι K A)

abbrev Paths (n : ℕ) := Fin b.m × Level ι n

def col (y : b.Paths n) : Column ι n := (b.idx y.1, y.2)

lemma col_injective : Function.Injective (b.col (n := n)) := by
  intro x y he
  exact Prod.ext (b.idx.injective (congrArg Prod.fst he)) (congrArg (fun z : Column ι n => z.2) he)

def path (n : ℕ) : Fin (Fintype.card (b.Paths n)) ≃ b.Paths n :=
  (Fintype.equivFin _).symm

lemma card_pos [Nonempty ι] (n : ℕ) : 0 < Fintype.card (b.Paths n) := by
  have : Nonempty (Fin b.m) := ⟨⟨0,b.hm⟩⟩
  exact Fintype.card_pos

def src (j : Fin (n+1)) (y : b.Paths n)
    (h : n - j.val ≤ y.2.coord (b.idx y.1)) : Copies ι n :=
  ⟨j, y.2.cut (Nat.le_of_lt_succ j.isLt) (b.idx y.1) h⟩

def dest (j : Fin (n+1)) (i : Fin b.m) (x : Level ι j.val) : b.Paths n :=
  (i, x.extend (Nat.le_of_lt_succ j.isLt) (b.idx i))

lemma active_dest (j : Fin (n+1)) (i : Fin b.m) (x : Level ι j.val) :
    n - j.val ≤ (b.dest j i x).2.coord (b.idx (b.dest j i x).1) :=
  (Level.activeEquiv (Nat.le_of_lt_succ j.isLt) (b.idx i) x).property

lemma src_dest (j : Fin (n+1)) (i : Fin b.m) (x : Level ι j.val) :
    b.src j (b.dest j i x) (b.active_dest j i x) = ⟨j,x⟩ :=
  congrArg (Sigma.mk (β := fun j : Fin (n+1) => Level ι j.val) j)
    ((Level.activeEquiv (Nat.le_of_lt_succ j.isLt) (b.idx i)).left_inv x)

lemma dest_src (j : Fin (n+1)) (y : b.Paths n) (h : n - j.val ≤ y.2.coord (b.idx y.1)) :
    b.dest j y.1 (b.src j y h).2 = y :=
  Prod.ext rfl (congrArg Subtype.val
    ((Level.activeEquiv (Nat.le_of_lt_succ j.isLt) (b.idx y.1)).right_inv ⟨y.2,h⟩))

def argument (j : Fin (n+1)) (y : b.Paths n) (z : Copies ι n → X) : 𝓞 K :=
  if h : n - j.val ≤ y.2.coord (b.idx y.1) then b.sig y.1 (z (b.src j y h)) else 0

def height (s : ι → ℝ) (g : Factor) (j : Fin (n+1)) (y : b.Paths n) : ℝ :=
  if h : n - j.val ≤ y.2.coord (b.idx y.1) then
    b.top y.1 / (dilation s g (b.src j y h)).val else 0

lemma argument_typed (j : Fin (n+1)) (y : b.Paths n) :
    (cube A ι n).Typed b.sec (b.argument j y) := by
  intro z z' h
  unfold argument
  split
  · exact b.typed y.1 (h _)
  · rfl

variable [NumberField K] [Nonempty ι]

/-- The actual cascade for the block. The scalar t multiplies frequencies
and is κ in the application, while g scales frequencies and divides tops. -/
def cascade (p : Logs ι) (hp : ∀ i, 0 < p.2 i) {δ : ℝ} (hd : 0 < δ)
    (hr : Regular n p δ) (t g : Factor) :
    CascadeSpec K (cube A ι n) (Fin (n+1)) where
  n := n+1
  m := Fintype.card (b.Paths n)
  n_pos := Nat.succ_pos _
  m_pos := b.card_pos n
  sec := b.sec
  start := (n : ℝ) + 2
  start_gt := by push_cast; linarith
  page := id
  l j y := t.val * g.val * exp (edge p δ j.val (b.col (b.path n y)))
  l_pos i := mul_pos (mul_pos t.property g.property) (exp_pos _)
  l_strictMono y j := by
    refine mul_lt_mul_of_pos_left (exp_lt_exp.mpr ?_) (mul_pos t.property g.property)
    rw [Fin.val_succ, Fin.val_castSucc, edge_step]
    apply lt_add_of_pos_right
    split
    · exact hp _
    · exact hd
  l_inj j := by
    intro x y he
    have hu := mul_left_cancel₀ (mul_pos t.property g.property).ne' he
    exact (b.path n).injective (b.col_injective (hr j (Real.exp_injective hu)))
  x j y := b.argument j (b.path n y)
  x_typed j y := b.argument_typed j (b.path n y)
  top j y := b.height p.2 g j (b.path n y)

lemma window_at_dest (p : Logs ι) (hp : ∀ i, 0 < p.2 i) {δ : ℝ} (hd : 0 < δ)
    (hr : Regular n p δ) (t g : Factor) (j : Fin (n+1)) (i : Fin b.m) (x : Level ι j.val) :
    let C := b.cascade p hp hd hr t g
    let y := (b.path n).symm (b.dest j i x)
    let q := dilation p.2 g (n := n) ⟨j,x⟩
    C.l j.castSucc y = t.val * q.val * exp (p.1 (b.idx i)) ∧
    C.l j.succ y = t.val * q.val * exp (p.1 (b.idx i) + p.2 (b.idx i)) ∧
    C.x j y = (fun z => b.sig i (z ⟨j,x⟩)) ∧ C.top j y = b.top i / q.val := by
  dsimp only [cascade, Fin.val_castSucc, Fin.val_succ]
  rw [Equiv.apply_symm_apply]
  obtain ⟨hl,hu⟩ := edge_active p δ (Nat.le_of_lt_succ j.isLt) (b.idx i) x
  change edge p δ j.val (b.col (b.dest j i x)) = _ at hl
  change edge p δ (j.val+1) (b.col (b.dest j i x)) = _ at hu
  rw [hl, hu]
  refine ⟨?_,?_,?_,?_⟩
  · change _ = t.val * (g.val * exp (x.B p.2)) * _
    rw [exp_add]; ring
  · change _ = t.val * (g.val * exp (x.B p.2)) * _
    rw [exp_add, exp_add, exp_add]; ring
  · funext z
    rw [argument, dite_eq_left (b.active_dest j i x), b.src_dest]
    rfl
  · rw [height, dite_eq_left (b.active_dest j i x), b.src_dest]
    rfl

end Block

end Simplex


namespace Simplex

variable {ι K X D C : Type} [Fintype ι] [Field K] [NumberField K]
  {A : Env X} {n : ℕ}

open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus

/-- Ordinary windows use single slots on copies of their original page.
Their dilations agree with those of the active block windows. -/
def ordinary (n : ℕ) (s : ι → ℝ) (g : Factor) (P : Mux K A Unit D 1) :
    Mux K (cube A ι n) (Fin (n+1)) (Copies ι n × D) 1 where
  off j := (n : ℝ) + 2 - j.val
  off_pos j := by
    have hj : (j.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    linarith
  tap j := ∑ x : Level ι j.val,
    ((P.tap ()).scale (dilation (n := n) s g ⟨j,x⟩).val⁻¹).pull (fun z => z ⟨j,x⟩)
  win y := (P.win y.2).pull (cube_proj A y.1)
  base y := (P.base y.2).scale (dilation s g y.1).val (dilation s g y.1).property
  start y := (n : ℝ) + 2 - y.1.1.val
  start_gt y := by
    have hj : (y.1.1.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ y.1.1.isLt
    push_cast; linarith
  page y _ := y.1.1
  page_off y j := by rw [Subsingleton.elim j 0]; simp
  top y _ := P.top y.2 0 / (dilation s g y.1).val

/-- A finite family of actual sheets, with all blocks and ordinary modes
on the same assignment space. -/
def family [Nonempty ι] (p : Logs ι) (hp : ∀ i, 0 < p.2 i) {δ : ℝ} (hd : 0 < δ)
    (hr : Regular n p δ) (t g : Factor) (P : Mux K A Unit D 1) (b : C → Block ι K A) :
    CascadeFamily K (cube A ι n) (Fin (n+1)) (Copies ι n × D) 1 C where
  ordMux := ordinary n p.2 g P
  casc c := (b c).cascade p hp hd hr t g
  page_off _ _ := rfl

/-- Cost of the one-dimensional zero signal with p > q and G = p - q. -/
def zeroFee (γ p q : ℝ) :=
  ((1 - γ) * (p - q) + p * log p - q * log q - (p - q) * log (p - q)) / 2

lemma zeroFee_limit (γ : ℝ) (p : Logs ι) (j : ℕ) (t : ℝ)
    (y : Column ι n) (h : y.2.coord y.1 < n - j) :
    Tendsto (fun δ => zeroFee γ (t / exp (edge p δ j y))
      (t / exp (edge p δ (j+1) y))) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun δ => zeroFee γ (t / exp (edge p δ j y))
      (t / exp (edge p δ (j+1) y))) := by
    have h₁ : Continuous (fun δ => t / exp (edge p δ j y)) := by
      unfold edge; fun_prop (disch := intro; exact (exp_pos _).ne')
    have h₂ : Continuous (fun δ => t / exp (edge p δ (j+1) y)) := by
      unfold edge; fun_prop (disch := intro; exact (exp_pos _).ne')
    exact ((((h₁.sub h₂).const_mul (1-γ)).add (Real.continuous_mul_log.comp h₁)).sub
      (Real.continuous_mul_log.comp h₂) |>.sub
      (Real.continuous_mul_log.comp (h₁.sub h₂))).div_const 2
  have he := hc.continuousWithinAt (x := 0) (s := Set.Ioi (0 : ℝ))
  have h0 : edge p 0 (j+1) y = edge p 0 j y := by
    rw [edge_step, ite_eq_right (not_le_of_gt h), add_zero]
  have hh : zeroFee γ (t / exp (edge p 0 j y)) (t / exp (edge p 0 (j+1) y)) = 0 := by
    rw [h0]; unfold zeroFee; ring
  simpa only [hh] using he.tendsto

omit [NumberField K] in
/-- Sum of terminal reciprocal weights, one per original window and
per last-level copy. It is independent of the padding parameter. -/
theorem sum_tail (b : Block ι K A) (p : Logs ι) (δ ω : ℝ) (n : ℕ) :
    (∑ y : b.Paths n, ω / exp (edge p δ (n+1) (b.col y))) =
      (∑ i : Fin b.m, ω / exp (p.1 (b.idx i) + p.2 (b.idx i))) * boundary p.2 n := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [boundary, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ω / exp (edge p δ (n+1) (b.idx i,x)) =
    ω / exp (p.1 (b.idx i) + p.2 (b.idx i)) * (exp (x.B p.2))⁻¹
  rw [edge_tail, Real.exp_add (_ + _) _, div_mul_eq_div_div, div_eq_mul_inv (ω / _)]

end Simplex


namespace Simplex

variable {ι : Type} [Fintype ι] {n : ℕ}

def totalPadding (γ : ℝ) (p : Logs ι) (n : ℕ) (t : ι → ℝ) (δ : ℝ) : ℝ :=
  ∑ j : Fin (n+1), ∑ y : Column ι n,
    if n - j.val ≤ y.2.coord y.1 then 0 else
      zeroFee γ (t y.1 / exp (edge p δ j.val y)) (t y.1 / exp (edge p δ (j.val+1) y))

lemma totalPadding_limit (γ : ℝ) (p : Logs ι) (n : ℕ) (t : ι → ℝ) :
    Tendsto (totalPadding γ p n t) (𝓝[>] 0) (𝓝 0) := by
  convert tendsto_finsetSum Finset.univ (fun j (_ : j ∈ (Finset.univ : Finset (Fin (n+1)))) =>
    tendsto_finsetSum Finset.univ (fun y (_ : y ∈ (Finset.univ : Finset (Column ι n))) =>
      show Tendsto (fun δ => if n - j.val ≤ y.2.coord y.1 then (0 : ℝ) else
        zeroFee γ (t y.1 / exp (edge p δ j.val y)) (t y.1 / exp (edge p δ (j.val+1) y)))
          (𝓝[>] 0) (𝓝 0) from by
          by_cases h : n - j.val ≤ y.2.coord y.1
          · simp [h]
          · simp only [ite_eq_right h]
            exact zeroFee_limit γ p j.val _ y (not_le.mp h))) using 1
  all_goals simp [totalPadding, funext_iff]

lemma continuous_boundary (n : ℕ) : Continuous (fun p : Logs ι => boundary p.2 n) := by
  unfold boundary Level.weight Level.scale Level.B
  simp only [← exp_neg]
  fun_prop

lemma regular_closure {U : Set (Logs ι)} (hU : IsOpen U) {p : Logs ι} (hp : p ∈ closure U)
    (n : ℕ) : p ∈ closure {q ∈ U | Regular n q 0} := by
  refine closure_minimal ?_ isClosed_closure hp
  intro q hq
  obtain ⟨u,hu⟩ := regular_dense n q
  have ht : Tendsto (fun r : ℝ => q + r • u) (𝓝[>] 0) (𝓝 q) := by
    have hc : Continuous (fun r : ℝ => q + r • u) := by fun_prop
    simpa using hc.continuousWithinAt (x := 0) (s := Set.Ioi (0 : ℝ)) |>.tendsto
  exact mem_closure_of_tendsto ht ((ht.eventually (hU.mem_nhds hq)).and hu)

def bundle (n : ℕ) (s : ι → ℝ) (g : Factor) (f : Factor → ℝ) : ℝ :=
  ∑ x : Copies ι n, x.2.weight s * f (g * x.2.scale s)

lemma remove_padding {γ : ℝ} {p : Logs ι} (hp : Regular n p 0) {t : ι → ℝ}
    {B D : ℝ} (h : ∀ δ : ℝ, 0 < δ → Regular n p δ → D ≤ B + totalPadding γ p n t δ) :
    D ≤ B := by
  have ht := (totalPadding_limit γ p n t).const_add B
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, regular_padding hp] with δ hd hr
  exact h δ hd hr

/-- Dilation and tail removal for the matrix rule. Here f is the test
deficit before averaging over the common change of units. U is any open
choice of strict endpoint orders whose closure contains the target p.
Continuity is needed only for the averaged deficit at p, not for individual
realizations as the dilation varies. The hypothesis on families is the
finite cascade comparison after the direct sums of the node metrics.
The weight t for zero padding may depend on the dilation and the level count. -/
theorem matrix_rule_of_finite {U : Set (Logs ι)} (hU : IsOpen U) {p : Logs ι}
    (hp : p ∈ closure U) (hs : ∀ i, 0 < p.2 i)
    (γ : ℝ) (T : Logs ι → ℝ) (f : Logs ι → Factor → ℝ)
    (hf : ∀ q ∈ U, Mean.Bdd (f q))
    (hT : ContinuousAt T p) (hc : ContinuousAt (fun q => invFactorMean (f q)) p)
    (h : ∀ n : ℕ, ∀ q ∈ U, ∀ g : Factor, ∃ t : ι → ℝ, ∀ δ : ℝ, 0 < δ → Regular n q δ →
      bundle n q.2 g (f q) ≤ T q * boundary q.2 n + totalPadding γ q n t δ) :
    invFactorMean (f p) ≤ 0 := by
  have ht := (boundary_tendsto hs).const_mul |T p|
  rw [mul_zero] at ht
  refine ge_of_tendsto ht (.of_forall fun n => ?_)
  let S := {q ∈ U | Regular n q 0}
  have : (𝓝[S] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (regular_closure hU hp n)
  have hc' : Tendsto (fun q => invFactorMean (f q)) (𝓝[S] p) (𝓝 (invFactorMean (f p))) :=
    hc.continuousWithinAt.tendsto
  have hg : ContinuousAt (fun q => |T q| * boundary q.2 n) p :=
    hT.abs.mul (continuous_boundary n).continuousAt
  refine le_of_tendsto_of_tendsto hc' hg.continuousWithinAt.tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hmass : 1 ≤ ∑ x : Copies ι n, x.2.weight q.2 :=
    total_mass (fun x : Copies ι n => x.2.weight q.2) (fun x => x.2.weight_pos q.2)
      (origin ι n) (Level.origin_weight q.2)
  refine invFactorMean_le_weighted (hf q hq.1) (fun x : Copies ι n => x.2.scale q.2)
    (fun x => x.2.weight q.2) (zero_lt_one.trans_le hmass) fun g => ?_
  obtain ⟨t, hcomp⟩ := h n q hq.1 g
  exact (remove_padding hq.2 hcomp).trans
    ((mul_le_mul_of_nonneg_right (le_abs_self (T q)) (boundary_ge q.2 n)).trans
      (le_mul_of_one_le_left (mul_nonneg (abs_nonneg _) (boundary_ge q.2 n)) hmass))

end Simplex

end TwoBand.Archimedean
