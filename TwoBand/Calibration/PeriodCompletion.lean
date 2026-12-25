import TwoBand.Calibration.TreeShadow

/-!
Period completion, §7.4. The arguments here work in the existing probe
model. A change to a leaf that is known to sufficient depth leaves a
valid evaluation witness valid. This avoids expanding a product into
exponentially many mixed terms when recovering a linear test.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration

open Real NumberField Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Width
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical

section Tree
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {R : Type} [CommRing R] [Finite R]
variable {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
variable {H : ℝ} {x x' : LeafPath t → W.Val (fun _ => R)} {y y' : W.Val (fun _ => R)}

/-- At depth H an input at leaf l matters only up to the tap at
3^depth(l) H. The witness at each internal multiplication gate stays fixed. -/
theorem TreeEval.change_inputs (he : TreeEval W ta H x y)
    (h : ∀ l, W.Has (Probe.tap (up (3 ^ l.depth * H)) : Probe L (ta.leafSec l) _)
      (x' l - x l)) : TreeEval W ta H x' y := by
  induction ta generalizing H y with
  | leaf _ _ sec _ _ =>
    obtain ⟨hy, hxy⟩ := he
    have h' : W.Has (Probe.tap (up H) : Probe L sec _) (x' .here - x .here) := by
      simpa only [LeafPath.depth, pow_zero, one_mul, TreeAngle.leafSec] using h .here
    exact ⟨hy, by simpa only [sub_add_sub_cancel] using h'.add hxy⟩
  | node a _ tl tr _ ihl ihr =>
    obtain ⟨yl, yr, hl, hr, hy, hd⟩ := he
    refine ⟨yl, yr, ihl hl ?_, ihr hr ?_, hy, hd⟩
    · intro l
      have hh := h (.left l)
      simp only [LeafPath.depth, pow_succ, mul_assoc] at hh
      exact hh
    · intro l
      have hh := h (.right l)
      simp only [LeafPath.depth, pow_succ, mul_assoc] at hh
      exact hh

/-- Recover the literal difference in any finite quotient. Different
leaves can have different multipliers, including the unit multiplier. -/
theorem TreeEval.recover_output {T : ℝ} (hH : 0 ≤ H) (hT : 3 ^ t.height * H ≤ T)
    (he : TreeEval W ta H x y) (he' : TreeEval W ta H x' y')
    (c : LeafPath t → R)
    (hd : ∀ l, W.Has (Probe.tap (up T) : Probe L (ta.leafSec l) _)
        (x' l - fun i w => c l * x l i w)) :
    W.Has (Probe.tap (up H) : Probe L sec _)
      (y' - fun i w => (∏ l, c l) * y i w) := by
  have hc := he.smul_finset Finset.univ c
  simp only [Finset.mem_univ, ↓reduceIte] at hc
  apply TreeEval.sub_has hH he'
  refine hc.change_inputs ?_
  intro l
  have hle : (3 : ℝ) ^ l.depth * H ≤ T :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) l.depth_le_height) hH).trans hT
  exact World.has_tap.mpr ⟨(hd l).typed, (World.has_tap.mp (hd l)).2.cool (by simpa using hle)⟩

/-- Linear tests may mix all packets. The same multiplier at each
packet permits one cancellation after the linear combination. -/
theorem recover_linear_test {J : Type} [Fintype J] (a : J → R) {c : R} (hc : IsUnit c)
    {Y Z : J → W.Val (fun _ => R)}
    (hd : ∀ j, W.Has (Probe.tap (up H) : Probe L sec _) (Z j - fun i w => c * Y j i w))
    (hz : W.Has (Probe.tap (up H) : Probe L sec _)
      (fun i w => ∑ j, a j * Z j i w : W.Val (fun _ => R))) :
    W.Has (Probe.tap (up H) : Probe L sec _)
      (fun i w => ∑ j, a j * Y j i w : W.Val (fun _ => R)) := by
  have hs (s : Finset J) : W.Has (Probe.tap (up H) : Probe L sec _)
      (fun i w => ∑ j ∈ s, a j * (Z j i w - c * Y j i w) : W.Val (fun _ => R)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact World.has_zero
    | @insert j s hj ih =>
      have h := hd j
      have ha : W.Has (Probe.tap (up H) : Probe L sec _)
          (fun i w => a j * (Z j i w - c * Y j i w) : W.Val (fun _ => R)) :=
        World.has_tap.mpr ⟨h.typed.map (fun _ r => a j * r),
          (World.has_tap.mp h).2.map (fun _ r => a j * r)⟩
      simp only [Finset.sum_insert hj]
      exact ha.add ih
  have h := hz.sub (hs Finset.univ)
  obtain ⟨d, hcd⟩ := hc.exists_right_inv
  have h' : W.Has (Probe.tap (up H) : Probe L sec _)
      (fun i w => d * ((∑ j, a j * Z j i w) - ∑ j, a j * (Z j i w - c * Y j i w)) :
        W.Val (fun _ => R)) :=
    World.has_tap.mpr ⟨h.typed.map (fun _ r => d * r),
      (World.has_tap.mp h).2.map (fun _ r => d * r)⟩
  apply h'.congr
  exact .of_forall fun i => funext fun w => by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = c * d * (a j * Y j i w) := by ring
      _ = _ := by rw [hcd, one_mul]

end Tree

section Digit

variable {A : Type} [CommRing A] {J : Type}

/-- At each chosen place, the new coordinate and the fresh digit
have the same residue. Taken together these residues recover the digit.
The intersection description suffices, even for an empty list. -/
theorem recover_digit (I : J → Ideal A) (c : A) (hc : ∀ j, c ∈ I j)
    (rep : (A ⧸ ⨅ j, I j) → A)
    (hrep : ∀ z, Ideal.Quotient.mk (⨅ j, I j) (rep z) = z)
    (z : A) (d : A ⧸ ⨅ j, I j) :
    Ideal.quotientInfToPiQuotient I d =
      fun j => Ideal.Quotient.mk (I j) (c * z + rep d) := by
  conv_lhs => rw [← hrep d, Ideal.quotientInfToPiQuotient_mk]
  funext j
  rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (hc j), zero_mul, zero_add]

/-- Uniqueness of both pieces of the enlarged alphabet (C4:digit). -/
theorem digit_injective [IsDomain A] (I : J → Ideal A) (c : A)
    (hc : ∀ j, c ∈ I j) (hc0 : c ≠ 0)
    (rep : (A ⧸ ⨅ j, I j) → A)
    (hrep : ∀ z, Ideal.Quotient.mk (⨅ j, I j) (rep z) = z) :
    Function.Injective (fun w : A × (A ⧸ ⨅ j, I j) => c * w.1 + rep w.2) := by
  rintro ⟨x, d⟩ ⟨y, e⟩ (he : c * x + rep d = c * y + rep e)
  have hde : d = e := by
    apply Ideal.quotientInfToPiQuotient_inj I
    rw [recover_digit I c hc rep hrep x d, recover_digit I c hc rep hrep y e, he]
  subst e
  have hxy := mul_left_cancel₀ hc0 (add_right_cancel he)
  exact Prod.ext hxy rfl

/-- Exact capacity of b independent residue coordinates at a split prime. -/
theorem digit_log_card [Fintype J] (I : J → Ideal A) (hc : Pairwise (Function.onFun IsCoprime I))
    {p : ℕ} (hcard : ∀ j, Nat.card (A ⧸ I j) = p) (b : ℕ) :
    Real.log (Nat.card (Fin b → (A ⧸ ⨅ j, I j)) : ℝ) =
      (b : ℝ) * (Fintype.card J * Real.log (p : ℝ)) := by
  have hc' : Nat.card (A ⧸ ⨅ j, I j) = p ^ Fintype.card J := by
    rw [Nat.card_congr (Ideal.quotientInfRingEquivPiQuotient I hc).toEquiv, Nat.card_pi]
    simp only [hcard, Finset.prod_const, Finset.card_univ]
  rw [Nat.card_pi]
  simp only [hc', Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

end Digit

/-- Positive scale to scale zero in the period step. Old and new tests can
have different alphabets, backgrounds and numbers of taps. The bound is
independent of how many output taps are in the test. -/
theorem period_step {K : Type} [Field K] [NumberField K] (P : System K)
    {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y} {a : Test K A} {b : Test K B}
    (ha : a.Pure) (hb : b.Pure) (v : FinPlace K) {κ : ℝ} (hκ : 0 < κ)
    {D C C' m r δ : ℝ} (hm : 0 < m)
    (hrecovered : (P.W v κ).cost a + D ≤ (P.W v κ).cost b + r)
    (hperiod : C' - C ≤ D + δ) :
    (P.C.cost a - C) / m - (κ * (a.fee / v.place.weight) + r + δ) / m ≤
      (P.C.cost b - C') / m := by
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [P.pf_single v hκ ha, P.dom v hκ hb]) hm.le

end TwoBand.Calibration
