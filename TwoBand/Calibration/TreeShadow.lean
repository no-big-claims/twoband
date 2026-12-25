import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import OAI.NumberTheory.Beal.Angle.Small
import OAI.NumberTheory.Beal.Packet.Laws
import OAI.NumberTheory.Beal.Packet.Sees
import OAI.NumberTheory.Beal.Packet.Bounds
import OAI.NumberTheory.Beal.Width.Setup
import OAI.NumberTheory.Beal.Width.Laws
import OAI.NumberTheory.Beal.Width.Result
import OAI.NumberTheory.Beal.Width.Pure
import OAI.NumberTheory.Beal.Width.Cross
import OAI.NumberTheory.Beal.Segre
import OAI.NumberTheory.Beal.SectorTap.Casting
import OAI.NumberTheory.Beal.SectorTap.Exact
import OAI.NumberTheory.Beal.JetBounds.Bridge
import OAI.NumberTheory.Beal.JetBounds.Mark
import OAI.NumberTheory.Beal.Calibration.TreeDefinitions
import OAI.NumberTheory.Beal.Calibration.TreeFrame
import OAI.NumberTheory.Beal.Calibration.State
import OAI.NumberTheory.Beal.Calibration.StateBounds
import OAI.NumberTheory.Beal.Calibration.Calibrated
import TwoBand.Jets.ArbitraryOrder
import TwoBand.Jets.MultiLayerPack

/-!
# Calibration for Trees of Multiplication Gates (`spectral-main.tex` §§7.1–7.3)

Formalizes Sections 7.1–7.3 of `spectral-main.tex` over a number field `E / ℚ`:

1. **Dyadic binary multiplication trees (`GateTree`, `LeafPath`)**: arbitrary-share dyadic
   binary trees (`c_l = 2^{-λ_l}`, `∑ c_l = 1`), Kraft dyadic tree construction
   (`exists_gateTree_of_dyadic_shares`), and exact subtree share decompositions.
2. **Systems, difference forms, layers, pivots, predictors, and shortfall (§7.1)**:
   elementary slot marking patterns, layer subspaces `V_a`, prefix subspaces `F_j`, pivot widths
   `β_j` with exact conservation `∑ β_j = ∑ B_i`, unimodular difference-form matrices, Hermitian
   Gram-Schmidt residual lengths `gsDist` with determinant identity, predictor `Φ_L` and
   equal-depth check, intermediate probe shortfall (`C1:shortfall`), and the `thm:C` interface.
3. **Tree geometry (`TreeAngle`)**: nested equal-mass `OAI.NumberTheory.Beal.Angle` frames at
   every internal gate of a `GateTree`, and iterated leaf bands.
4. **Tree alphabets (`lem:C1-abc`)**: twisted polynomial batch ring `ℬ = 𝓞_E[T]/(T^q - δ)`,
   local quotients `ℬ_v / (T^K)`, multi-share leaf shaping (`TreeShape`, `exists_tree_shapes`),
   and the exact digit bijection (`C1:digits`), quotient cardinality (`C1:quotient`), coordinate,
   and RMS bounds (`lem_C1_abc`).
5. **Finite shadows and tree terms (`lem:C1-shadow`)**: `ShadowExt`, series-independent
   `ShadowChain` with arbitrary nonnegative scaling and commuting product lifts, exact finite-group
   shadows, integral box shadows, multilinear tree-term calculus `TreeEval`, and `lem_C1_shadow`.
6. **Supply from marked leaves (`lem:C1-marker`)**: arbitrary-order jet propagation from marked
   leaves through internal multiplication gates to the root shadow and primed outputs via
   `TwoBand.Jets.gate_add`, `gate_min`, and `gate_left`.
7. **Pre-marking raw saturation (`lem:C1-convolution`, `prop:C1-raw`)**: gate backlink deficit
   comparison, finite-field tree convolution saturation (`lem_C1_convolution`), and raw packet
   saturation before marking via shifted convexity and carry elimination (`prop_C1_raw`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration

open Real NumberField Filter Module Matrix
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Width OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical Matrix

/-! ## Section 1 · Dyadic Binary Multiplication Trees (`GateTree`, `LeafPath`) -/

/-- A full binary tree of multiplication gates. -/
inductive GateTree : Type
  | leaf : GateTree
  | node (left right : GateTree) : GateTree
  deriving DecidableEq

/-- Root-to-leaf paths in a `GateTree`. -/
inductive LeafPath : GateTree → Type
  | here : LeafPath .leaf
  | left {l r : GateTree} : LeafPath l → LeafPath (.node l r)
  | right {l r : GateTree} : LeafPath r → LeafPath (.node l r)
  deriving DecidableEq

namespace GateTree

/-- Maximum leaf depth of a `GateTree` (`0` for a single leaf). -/
def height : GateTree → ℕ
  | .leaf => 0
  | .node l r => max l.height r.height + 1

/-- Number of leaves in a `GateTree`. -/
def numLeaves : GateTree → ℕ
  | .leaf => 1
  | .node l r => l.numLeaves + r.numLeaves

/-- Number of internal multiplication gates in a `GateTree`. -/
def numInternal : GateTree → ℕ
  | .leaf => 0
  | .node l r => l.numInternal + r.numInternal + 1

/-- Least common dyadic denominator `d₀ = 2^{height}`. -/
def denom (t : GateTree) : ℕ := 2 ^ t.height

lemma numLeaves_pos (t : GateTree) : 0 < t.numLeaves := by
  induction t with
  | leaf => simp [numLeaves]
  | node l r ihl _ => simp [numLeaves]; omega

lemma numInternal_add_one (t : GateTree) : t.numInternal + 1 = t.numLeaves := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr => simp [numInternal, numLeaves]; omega

lemma denom_pos (t : GateTree) : 0 < t.denom := pow_pos (by decide) _

lemma height_left_lt (l r : GateTree) : l.height < (GateTree.node l r).height := by
  simp [height]

lemma height_right_lt (l r : GateTree) : r.height < (GateTree.node l r).height := by
  simp [height]

end GateTree

namespace LeafPath

/-- Equivalence between `LeafPath (.node l r)` and `LeafPath l ⊕ LeafPath r`. -/
def nodeEquiv (l r : GateTree) : LeafPath (.node l r) ≃ LeafPath l ⊕ LeafPath r where
  toFun
    | .left p => .inl p
    | .right p => .inr p
  invFun
    | .inl p => .left p
    | .inr p => .right p
  left_inv p := by cases p <;> rfl
  right_inv s := by cases s <;> rfl

/-- Equivalence between `LeafPath .leaf` and `Unit`. -/
def leafEquiv : LeafPath .leaf ≃ Unit where
  toFun _ := ()
  invFun _ := .here
  left_inv p := by cases p; rfl
  right_inv u := by cases u; rfl

instance fintype (t : GateTree) : Fintype (LeafPath t) :=
  match t with
  | .leaf => Fintype.ofEquiv Unit leafEquiv.symm
  | .node l r =>
    letI := fintype l
    letI := fintype r
    Fintype.ofEquiv (LeafPath l ⊕ LeafPath r) (nodeEquiv l r).symm

instance nonempty (t : GateTree) : Nonempty (LeafPath t) :=
  match t with
  | .leaf => ⟨.here⟩
  | .node l _ => letI := nonempty l; ⟨.left (Classical.arbitrary _)⟩

lemma card_eq_numLeaves (t : GateTree) : Fintype.card (LeafPath t) = t.numLeaves := by
  induction t with
  | leaf =>
    change Fintype.card (LeafPath .leaf) = 1
    rw [Fintype.card_congr leafEquiv, Fintype.card_unit]
  | node l r ihl ihr =>
    rw [Fintype.card_congr (nodeEquiv l r), Fintype.card_sum, ihl, ihr, GateTree.numLeaves]

/-- Depth `λ_l` of leaf `p` in its tree. -/
def depth : {t : GateTree} → LeafPath t → ℕ
  | .leaf, .here => 0
  | .node _ _, .left p => p.depth + 1
  | .node _ _, .right p => p.depth + 1

lemma depth_le_height : {t : GateTree} → (p : LeafPath t) → p.depth ≤ t.height
  | .leaf, .here => le_rfl
  | .node l r, .left p => by
    have := depth_le_height p
    simp [depth, GateTree.height]
    omega
  | .node l r, .right p => by
    have := depth_le_height p
    simp [depth, GateTree.height]
    omega

/-- Dyadic share `c_l = 2^{-λ_l}` of leaf `p`. -/
def share {t : GateTree} (p : LeafPath t) : ℝ := (1 / 2 : ℝ) ^ p.depth

/-- Integer share `d₀ · c_l = 2^{height - λ_l}` of leaf `p`. -/
def intShare {t : GateTree} (p : LeafPath t) : ℕ := 2 ^ (t.height - p.depth)

lemma share_pos {t : GateTree} (p : LeafPath t) : 0 < p.share := by
  unfold share; positivity

lemma share_le_one {t : GateTree} (p : LeafPath t) : p.share ≤ 1 := by
  unfold share
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma intShare_pos {t : GateTree} (p : LeafPath t) : 0 < p.intShare :=
  pow_pos (by decide) _

lemma intShare_cast {t : GateTree} (p : LeafPath t) :
    (p.intShare : ℝ) = (t.denom : ℝ) * p.share := by
  unfold intShare GateTree.denom share
  have hd : p.depth ≤ t.height := p.depth_le_height
  have h1 : (2 : ℝ) ^ (t.height - p.depth) * (2 : ℝ) ^ p.depth = (2 : ℝ) ^ t.height := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow,
    eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ two_ne_zero)]
  exact h1

lemma sum_node {l r : GateTree} {M : Type*} [AddCommMonoid M]
    (f : LeafPath (.node l r) → M) :
    ∑ p : LeafPath (.node l r), f p =
      (∑ p : LeafPath l, f (.left p)) + ∑ p : LeafPath r, f (.right p) := by
  rw [← Fintype.sum_equiv (nodeEquiv l r).symm (fun s => f ((nodeEquiv l r).symm s)) f
    (fun _ => rfl), Fintype.sum_sum_type]
  rfl

lemma sum_leaf {M : Type*} [AddCommMonoid M] (f : LeafPath .leaf → M) :
    ∑ p : LeafPath .leaf, f p = f .here := by
  rw [← Fintype.sum_equiv leafEquiv.symm (fun u => f (leafEquiv.symm u)) f (fun _ => rfl)]
  simp [leafEquiv]

/-- The dyadic shares of all leaves in any `GateTree` sum to `1`. -/
theorem sum_share (t : GateTree) : ∑ p : LeafPath t, p.share = 1 := by
  induction t with
  | leaf => simp [sum_leaf, share, depth]
  | node l r ihl ihr =>
    rw [sum_node]
    have hl : ∑ p : LeafPath l, (LeafPath.left (r := r) p).share = (1 / 2 : ℝ) * ∑ p : LeafPath l, p.share := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [share, depth, pow_succ']
    have hr : ∑ p : LeafPath r, (LeafPath.right (l := l) p).share = (1 / 2 : ℝ) * ∑ p : LeafPath r, p.share := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [share, depth, pow_succ']
    rw [hl, hr, ihl, ihr]
    ring

/-- The integer shares `d₀ · c_l` sum to `d₀ = 2^{height}`. -/
theorem sum_intShare (t : GateTree) : ∑ p : LeafPath t, p.intShare = t.denom := by
  have h : ((∑ p : LeafPath t, p.intShare : ℕ) : ℝ) = (t.denom : ℝ) := by
    rw [Nat.cast_sum]
    simp_rw [intShare_cast]
    rw [← Finset.mul_sum, sum_share, mul_one]
  exact_mod_cast h

lemma two_pow_depth_dvd_denom {t : GateTree} (p : LeafPath t) :
    2 ^ p.depth ∣ t.denom :=
  Nat.pow_dvd_pow 2 p.depth_le_height

lemma div_two_pow_depth_eq {t : GateTree} {K : ℕ} (hK : t.denom ∣ K) (p : LeafPath t) :
    (K / 2 ^ p.depth : ℕ) = (K / t.denom) * p.intShare := by
  obtain ⟨m, rfl⟩ := hK
  have hden : 0 < t.denom := t.denom_pos
  have hd : p.depth ≤ t.height := p.depth_le_height
  rw [Nat.mul_div_cancel_left m hden]
  unfold GateTree.denom intShare
  have hsplit : 2 ^ t.height * m = 2 ^ p.depth * (m * 2 ^ (t.height - p.depth)) := by
    calc 2 ^ t.height * m = (2 ^ p.depth * 2 ^ (t.height - p.depth)) * m := by
          rw [← pow_add, Nat.add_sub_of_le hd]
      _ = 2 ^ p.depth * (m * 2 ^ (t.height - p.depth)) := by ring
  rw [hsplit, Nat.mul_div_cancel_left _ (pow_pos (by decide) _)]

lemma cast_div_two_pow_depth {t : GateTree} {K : ℕ} (hK : t.denom ∣ K) (p : LeafPath t) :
    ((K / 2 ^ p.depth : ℕ) : ℝ) = p.share * (K : ℝ) := by
  have hdiv : 2 ^ p.depth ∣ K := (two_pow_depth_dvd_denom p).trans hK
  have hmul : (K / 2 ^ p.depth : ℕ) * 2 ^ p.depth = K := Nat.div_mul_cancel hdiv
  have hcast : ((K / 2 ^ p.depth : ℕ) : ℝ) * (2 : ℝ) ^ p.depth = (K : ℝ) := by
    exact_mod_cast hmul
  rw [share, one_div, inv_pow, eq_comm, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ two_ne_zero),
    mul_comm]
  exact hcast.symm

lemma sum_div_two_pow_depth {t : GateTree} {K : ℕ} (hK : t.denom ∣ K) :
    ∑ p : LeafPath t, K / 2 ^ p.depth = K := by
  simp_rw [div_two_pow_depth_eq hK]
  rw [← Finset.mul_sum, sum_intShare, Nat.div_mul_cancel hK]

/-- Replace a single leaf `p₀` of a `GateTree` by an internal gate `.node .leaf .leaf`. -/
def splitAt : {t : GateTree} → LeafPath t → GateTree
  | .leaf, .here => .node .leaf .leaf
  | .node _ r, .left p => .node (splitAt p) r
  | .node l _, .right p => .node l (splitAt p)

/-- Forward map of `splitAtEquiv`. -/
def splitAtToFun : {t : GateTree} → (p₀ : LeafPath t) →
    LeafPath (splitAt p₀) → {p : LeafPath t // p ≠ p₀} ⊕ Bool
  | .leaf, .here => fun
    | .left .here => .inr false
    | .right .here => .inr true
  | .node _ _, .left p₀ => fun
    | .left ql =>
      match splitAtToFun p₀ ql with
      | .inl ⟨p, hp⟩ => .inl ⟨.left p, fun h => hp (by injection h)⟩
      | .inr b => .inr b
    | .right qr => .inl ⟨.right qr, by intro h; cases h⟩
  | .node _ _, .right p₀ => fun
    | .left ql => .inl ⟨.left ql, by intro h; cases h⟩
    | .right qr =>
      match splitAtToFun p₀ qr with
      | .inl ⟨p, hp⟩ => .inl ⟨.right p, fun h => hp (by injection h)⟩
      | .inr b => .inr b

/-- Inverse map of `splitAtEquiv`. -/
def splitAtInvFun : {t : GateTree} → (p₀ : LeafPath t) →
    {p : LeafPath t // p ≠ p₀} ⊕ Bool → LeafPath (splitAt p₀)
  | .leaf, .here => fun
    | .inl ⟨p, hp⟩ => (hp (by cases p; rfl)).elim
    | .inr false => .left .here
    | .inr true => .right .here
  | .node _ _, .left p₀ => fun
    | .inl ⟨.left p, hp⟩ =>
      .left (splitAtInvFun p₀ (.inl ⟨p, fun h => hp (by rw [h])⟩))
    | .inl ⟨.right qr, _⟩ => .right qr
    | .inr b => .left (splitAtInvFun p₀ (.inr b))
  | .node _ _, .right p₀ => fun
    | .inl ⟨.left ql, _⟩ => .left ql
    | .inl ⟨.right p, hp⟩ =>
      .right (splitAtInvFun p₀ (.inl ⟨p, fun h => hp (by rw [h])⟩))
    | .inr b => .right (splitAtInvFun p₀ (.inr b))

lemma splitAt_left_inv : {t : GateTree} → (p₀ : LeafPath t) → (q : LeafPath (splitAt p₀)) →
    splitAtInvFun p₀ (splitAtToFun p₀ q) = q
  | .leaf, .here => fun
    | .left .here => rfl
    | .right .here => rfl
  | .node l r, .left p₀ => fun
    | .left ql => by
      have ih := splitAt_left_inv p₀ ql
      change splitAtInvFun (.left (r := r) p₀)
        (match splitAtToFun p₀ ql with
          | Sum.inl ⟨p, hp⟩ => Sum.inl ⟨LeafPath.left p, fun h => hp (by injection h)⟩
          | Sum.inr b => Sum.inr b) = LeafPath.left (r := r) ql
      generalize splitAtToFun p₀ ql = z at ih ⊢
      rcases z with ⟨p, hp⟩ | b
      · exact congrArg LeafPath.left ih
      · exact congrArg LeafPath.left ih
    | .right _ => rfl
  | .node l r, .right p₀ => fun
    | .left _ => rfl
    | .right qr => by
      have ih := splitAt_left_inv p₀ qr
      change splitAtInvFun (.right (l := l) p₀)
        (match splitAtToFun p₀ qr with
          | Sum.inl ⟨p, hp⟩ => Sum.inl ⟨LeafPath.right p, fun h => hp (by injection h)⟩
          | Sum.inr b => Sum.inr b) = LeafPath.right (l := l) qr
      generalize splitAtToFun p₀ qr = z at ih ⊢
      rcases z with ⟨p, hp⟩ | b
      · exact congrArg LeafPath.right ih
      · exact congrArg LeafPath.right ih

lemma splitAt_right_inv : {t : GateTree} → (p₀ : LeafPath t) →
    (s : {p : LeafPath t // p ≠ p₀} ⊕ Bool) →
    splitAtToFun p₀ (splitAtInvFun p₀ s) = s
  | .leaf, .here => fun
    | Sum.inl ⟨p, hp⟩ => (hp (by cases p; rfl)).elim
    | Sum.inr false => rfl
    | Sum.inr true => rfl
  | .node l r, .left p₀ => fun
    | Sum.inl ⟨.left p, hp⟩ => by
      have ih := splitAt_right_inv p₀ (Sum.inl ⟨p, fun h => hp (by rw [h])⟩)
      show (match splitAtToFun p₀ (splitAtInvFun p₀ (Sum.inl ⟨p, fun h => hp (by rw [h])⟩)) with
        | Sum.inl ⟨q, hq⟩ => Sum.inl ⟨LeafPath.left q, fun h => hq (by injection h)⟩
        | Sum.inr b => Sum.inr b) = (Sum.inl ⟨LeafPath.left p, hp⟩ :
          {q : LeafPath (.node l r) // q ≠ .left p₀} ⊕ Bool)
      rw [ih]
    | Sum.inl ⟨.right _, _⟩ => rfl
    | Sum.inr b => by
      have ih := splitAt_right_inv p₀ (Sum.inr b)
      show (match splitAtToFun p₀ (splitAtInvFun p₀ (Sum.inr b)) with
        | Sum.inl ⟨q, hq⟩ => Sum.inl ⟨LeafPath.left q, fun h => hq (by injection h)⟩
        | Sum.inr b' => Sum.inr b') = (Sum.inr b :
          {q : LeafPath (.node l r) // q ≠ .left p₀} ⊕ Bool)
      rw [ih]
  | .node l r, .right p₀ => fun
    | Sum.inl ⟨.left _, _⟩ => rfl
    | Sum.inl ⟨.right p, hp⟩ => by
      have ih := splitAt_right_inv p₀ (Sum.inl ⟨p, fun h => hp (by rw [h])⟩)
      show (match splitAtToFun p₀ (splitAtInvFun p₀ (Sum.inl ⟨p, fun h => hp (by rw [h])⟩)) with
        | Sum.inl ⟨q, hq⟩ => Sum.inl ⟨LeafPath.right q, fun h => hq (by injection h)⟩
        | Sum.inr b => Sum.inr b) = (Sum.inl ⟨LeafPath.right p, hp⟩ :
          {q : LeafPath (.node l r) // q ≠ .right p₀} ⊕ Bool)
      rw [ih]
    | Sum.inr b => by
      have ih := splitAt_right_inv p₀ (Sum.inr b)
      show (match splitAtToFun p₀ (splitAtInvFun p₀ (Sum.inr b)) with
        | Sum.inl ⟨q, hq⟩ => Sum.inl ⟨LeafPath.right q, fun h => hq (by injection h)⟩
        | Sum.inr b' => Sum.inr b') = (Sum.inr b :
          {q : LeafPath (.node l r) // q ≠ .right p₀} ⊕ Bool)
      rw [ih]

/-- Equivalence between `LeafPath (splitAt p₀)` and `{p : LeafPath t // p ≠ p₀} ⊕ Bool`. -/
def splitAtEquiv {t : GateTree} (p₀ : LeafPath t) :
    LeafPath (splitAt p₀) ≃ {p : LeafPath t // p ≠ p₀} ⊕ Bool where
  toFun := splitAtToFun p₀
  invFun := splitAtInvFun p₀
  left_inv := splitAt_left_inv p₀
  right_inv := splitAt_right_inv p₀

lemma depth_splitAtEquiv_symm_inl :
    {t : GateTree} → (p₀ : LeafPath t) → (p : {p : LeafPath t // p ≠ p₀}) →
      ((splitAtEquiv p₀).symm (.inl p)).depth = p.1.depth
  | .leaf, .here, ⟨p, hp⟩ => (hp (by cases p; rfl)).elim
  | .node _ _, .left p₀, ⟨.left p, hp⟩ => by
    change ((splitAtEquiv p₀).symm (.inl ⟨p, _⟩)).depth + 1 = p.depth + 1
    rw [depth_splitAtEquiv_symm_inl p₀]
  | .node _ _, .left _, ⟨.right _, _⟩ => rfl
  | .node _ _, .right _, ⟨.left _, _⟩ => rfl
  | .node _ _, .right p₀, ⟨.right p, hp⟩ => by
    change ((splitAtEquiv p₀).symm (.inl ⟨p, _⟩)).depth + 1 = p.depth + 1
    rw [depth_splitAtEquiv_symm_inl p₀]

lemma depth_splitAtEquiv_symm_inr :
    {t : GateTree} → (p₀ : LeafPath t) → (b : Bool) →
      ((splitAtEquiv p₀).symm (.inr b)).depth = p₀.depth + 1
  | .leaf, .here, false => rfl
  | .leaf, .here, true => rfl
  | .node _ _, .left p₀, b => by
    change ((splitAtEquiv p₀).symm (.inr b)).depth + 1 = (p₀.depth + 1) + 1
    rw [depth_splitAtEquiv_symm_inr p₀ b]
  | .node _ _, .right p₀, b => by
    change ((splitAtEquiv p₀).symm (.inr b)).depth + 1 = (p₀.depth + 1) + 1
    rw [depth_splitAtEquiv_symm_inr p₀ b]

end LeafPath

/-- **Kraft dyadic tree construction (`spectral-main.tex` §7.2 L8909–8917):**
For any nonempty finite family of nonnegative integers `lam : ι → ℕ` satisfying
`∑ i, (1/2) ^ (lam i) = 1`, there exists a full binary tree `t : GateTree` and a bijection
`e : ι ≃ LeafPath t` preserving leaf depths. -/
theorem exists_gateTree_of_dyadic_shares :
    ∀ {n : ℕ} {ι : Type} [Fintype ι] (_ : Fintype.card ι = n) (lam : ι → ℕ)
      (_ : ∑ i : ι, (1 / 2 : ℝ) ^ (lam i) = 1),
      ∃ (t : GateTree) (e : ι ≃ LeafPath t), ∀ i, (e i).depth = lam i := by
  intro n
  induction n with
  | zero =>
    intro ι _ hcard lam hsum
    have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    simp at hsum
  | succ m ih =>
    intro ι _ hcard lam hsum
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    rcases eq_or_ne m 0 with rfl | hm
    · -- Single leaf: `lam i = 0`.
      have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard.le
      let i₀ : ι := Classical.arbitrary ι
      have hlam0 : lam i₀ = 0 := by
        have h1 : (1 / 2 : ℝ) ^ (lam i₀) = 1 := by
          calc (1 / 2 : ℝ) ^ (lam i₀)
              = ∑ i : ι, (1 / 2 : ℝ) ^ (lam i) :=
                (Fintype.sum_subsingleton (fun i => (1 / 2 : ℝ) ^ (lam i)) i₀).symm
            _ = 1 := hsum
        by_contra hne0
        have hlt : (1 / 2 : ℝ) ^ (lam i₀) < 1 :=
          pow_lt_one₀ (by norm_num) (by norm_num) hne0
        linarith
      let e0 : ι ≃ LeafPath .leaf :=
        { toFun := fun _ => .here
          invFun := fun _ => i₀
          left_inv := fun i => Subsingleton.elim i₀ i
          right_inv := fun p => by cases p; rfl }
      refine ⟨.leaf, e0, fun i => ?_⟩
      have hi : i = i₀ := Subsingleton.elim i i₀
      rw [hi, hlam0]
      rfl
    · -- At least 2 elements: merge two elements of maximum depth `M ≥ 1`.
      have hcard_ge : 2 ≤ Fintype.card ι := by omega
      obtain ⟨i_max, -, hmax_spec⟩ :=
        Finset.exists_max_image Finset.univ lam Finset.univ_nonempty
      set M := lam i_max
      have hM_pos : 1 ≤ M := by
        by_contra! hM0
        have h0 : lam i_max = 0 := by omega
        obtain ⟨j, -, hj⟩ := Finset.exists_mem_ne (s := (Finset.univ : Finset ι))
          (by rw [Finset.card_univ]; omega) i_max
        have hle : (1 / 2 : ℝ) ^ lam i_max + (1 / 2 : ℝ) ^ lam j ≤
            ∑ i : ι, (1 / 2 : ℝ) ^ lam i := by
          calc (1 / 2 : ℝ) ^ lam i_max + (1 / 2 : ℝ) ^ lam j
              = ∑ i ∈ ({i_max, j} : Finset ι), (1 / 2 : ℝ) ^ lam i := by
                rw [Finset.sum_pair hj.symm]
            _ ≤ ∑ i : ι, (1 / 2 : ℝ) ^ lam i :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
        rw [hsum, h0, pow_zero] at hle
        have hjpos : (0 : ℝ) < (1 / 2 : ℝ) ^ lam j := by positivity
        linarith
      -- Multiply the sum by `2^M` in `ℕ`.
      have hnat : ∑ i : ι, 2 ^ (M - lam i) = 2 ^ M := by
        have hreal : ((∑ i : ι, 2 ^ (M - lam i) : ℕ) : ℝ) = ((2 ^ M : ℕ) : ℝ) := by
          rw [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
          have h1 : (2 : ℝ) ^ M * ∑ i : ι, (1 / 2 : ℝ) ^ lam i = (2 : ℝ) ^ M := by
            rw [hsum, mul_one]
          rw [← h1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hle : lam i ≤ M := hmax_spec i (Finset.mem_univ i)
          rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow,
            eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ two_ne_zero), ← pow_add,
            Nat.sub_add_cancel hle]
        exact_mod_cast hreal
      -- Parity shows at least two indices achieve depth `M`.
      set S := Finset.univ.filter (fun i : ι => lam i = M)
      have hi_mem : i_max ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hS_even : Even S.card := by
        have h2M : Even (2 ^ M) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
        rw [← hnat] at h2M
        have hsplit : ∑ i : ι, 2 ^ (M - lam i) =
            (∑ i ∈ S, 2 ^ (M - lam i)) + ∑ i ∈ Finset.univ \ S, 2 ^ (M - lam i) := by
          rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
        have hSsum : ∑ i ∈ S, 2 ^ (M - lam i) = S.card := by
          calc ∑ i ∈ S, 2 ^ (M - lam i) = ∑ _i ∈ S, 1 := by
                refine Finset.sum_congr rfl fun i hi => ?_
                have : lam i = M := (Finset.mem_filter.mp hi).2
                simp [this]
            _ = S.card := by simp
        have hrest_even : Even (∑ i ∈ Finset.univ \ S, 2 ^ (M - lam i)) := by
          rw [even_iff_two_dvd]
          refine Finset.dvd_sum fun i hi => ?_
          have hneM : lam i ≠ M := by
            intro h; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hle : lam i ≤ M := hmax_spec i (Finset.mem_univ i)
          exact dvd_pow_self 2 (by omega)
        rw [hsplit, hSsum] at h2M
        exact (Nat.even_add.mp h2M).mpr hrest_even
      have hS_ge2 : 2 ≤ S.card := by
        obtain ⟨k, hk⟩ := hS_even
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i_max, hi_mem⟩
        omega
      obtain ⟨j_max, hj_mem, hne_ij⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) i_max
      have hj_eq : lam j_max = M := (Finset.mem_filter.mp hj_mem).2
      -- Build the reduced index type `ι' := {i : ι // i ≠ j_max}` of cardinality `m`.
      let ι' := {i : ι // i ≠ j_max}
      have hcard' : Fintype.card ι' = m := by
        have h1 : Fintype.card {x : ι // x = j_max} = 1 := Fintype.card_unique
        have h2 : Fintype.card ι' = Fintype.card ι - Fintype.card {x : ι // x = j_max} :=
          Fintype.card_subtype_compl (fun x : ι => x = j_max)
        omega
      let lam' : ι' → ℕ := fun x => if x.1 = i_max then M - 1 else lam x.1
      have hsum' : ∑ x : ι', (1 / 2 : ℝ) ^ (lam' x) = 1 := by
        let i₀' : ι' := ⟨i_max, hne_ij.symm⟩
        have hsplit1 : ∑ x : ι', (1 / 2 : ℝ) ^ (lam' x) =
            (1 / 2 : ℝ) ^ (M - 1) + ∑ x ∈ Finset.univ.erase i₀', (1 / 2 : ℝ) ^ (lam x.1) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀')]
          congr 1
          · simp [lam', i₀']
          · refine Finset.sum_congr rfl fun x hx => ?_
            have hne' : x.1 ≠ i_max := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
            simp [lam', hne']
        have hsplit2 : ∑ i : ι, (1 / 2 : ℝ) ^ (lam i) =
            (1 / 2 : ℝ) ^ M + (1 / 2 : ℝ) ^ M +
              ∑ x ∈ Finset.univ.erase i₀', (1 / 2 : ℝ) ^ (lam x.1) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j_max)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_ij.symm, Finset.mem_univ i_max⟩)]
          rw [hj_eq]
          change (1 / 2 : ℝ) ^ M + ((1 / 2 : ℝ) ^ M + _) = _
          rw [← add_assoc]
          congr 1
          refine Finset.sum_bij (fun (i : ι) (hi : i ∈ (Finset.univ.erase j_max).erase i_max) =>
              (⟨i, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1⟩ : ι'))
            (fun i hi => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hi).1 (congrArg Subtype.val h),
              Finset.mem_univ _⟩)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun x hx => ⟨x.1, Finset.mem_erase.mpr
              ⟨fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h),
               Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩, Subtype.ext rfl⟩)
            (fun _ _ => rfl)
        have hpow : (1 / 2 : ℝ) ^ (M - 1) = (1 / 2 : ℝ) ^ M + (1 / 2 : ℝ) ^ M := by
          have : M = (M - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ]
          ring
        linarith
      obtain ⟨t', e', he'⟩ := ih hcard' lam' hsum'
      let p₀ : LeafPath t' := e' ⟨i_max, hne_ij.symm⟩
      have hp₀_depth : p₀.depth = M - 1 := by
        simpa [p₀, lam'] using he' ⟨i_max, hne_ij.symm⟩
      -- Split leaf `p₀` in `t'` into two children for `i_max` and `j_max`.
      let t := LeafPath.splitAt p₀
      let toS : ι ≃ {p : LeafPath t' // p ≠ p₀} ⊕ Bool :=
        { toFun := fun i =>
            if h1 : i = i_max then .inr false
            else if h2 : i = j_max then .inr true
            else .inl ⟨e' ⟨i, h2⟩, fun heq => h1 (congrArg Subtype.val (e'.injective heq))⟩
          invFun := fun s => match s with
            | .inl ⟨p, _⟩ => (e'.symm p).1
            | .inr false => i_max
            | .inr true => j_max
          left_inv := fun i => by
            by_cases h1 : i = i_max
            · subst h1; simp
            · by_cases h2 : i = j_max
              · subst h2; simp [h1]
              · simp [h1, h2]
          right_inv := fun s => by
            rcases s with ⟨p, hp⟩ | b
            · have hne1 : (e'.symm p).1 ≠ i_max := fun h => by
                apply hp
                have hsub : e'.symm p = ⟨i_max, hne_ij.symm⟩ := Subtype.ext h
                calc p = e' (e'.symm p) := (e'.apply_symm_apply p).symm
                  _ = p₀ := congrArg e' hsub
              have hne2 : (e'.symm p).1 ≠ j_max := (e'.symm p).2
              simp [hne1, hne2]
            · cases b
              · simp
              · simp [hne_ij] }
      let e : ι ≃ LeafPath t := toS.trans (LeafPath.splitAtEquiv p₀).symm
      refine ⟨t, e, fun i => ?_⟩
      change ((LeafPath.splitAtEquiv p₀).symm (toS i)).depth = lam i
      have htoS : toS i =
          if h1 : i = i_max then .inr false
          else if h2 : i = j_max then .inr true
          else .inl ⟨e' ⟨i, h2⟩, fun heq => h1 (congrArg Subtype.val (e'.injective heq))⟩ := rfl
      rw [htoS]
      by_cases h1 : i = i_max
      · subst h1
        rw [dite_eq_left rfl, LeafPath.depth_splitAtEquiv_symm_inr, hp₀_depth]
        omega
      · rw [dite_eq_right h1]
        by_cases h2 : i = j_max
        · subst h2
          rw [dite_eq_left rfl, LeafPath.depth_splitAtEquiv_symm_inr, hp₀_depth, hj_eq]
          omega
        · rw [dite_eq_right h2, LeafPath.depth_splitAtEquiv_symm_inl]
          have hdep := he' ⟨i, h2⟩
          simpa [lam', h1] using hdep

/-! ## Section 2 · Difference Forms, Layers, Pivots, Predictors, and Shortfall (`§7.1`) -/

section SystemsAndPivots

variable {E : Type} [Field E]

/-- An elementary marking slot `(g, band, d_{il})` for `k` auxiliary rows on a tree `t`. -/
structure MarkingSlot (E : Type) [Field E] [NumberField E] (t : GateTree) (k : ℕ) where
  g : Gal(E/ℚ)
  band : Band
  marked : Fin k → LeafPath t → Bool

namespace MarkingSlot

/-- Number of marked leaves `q_i = ∑_l d_{il}` for auxiliary row `i` on slot `s`. -/
def order [NumberField E] {t : GateTree} {k : ℕ} (s : MarkingSlot E t k) (i : Fin k) : ℕ :=
  ∑ p : LeafPath t, if s.marked i p then 1 else 0

lemma order_le_numLeaves [NumberField E] {t : GateTree} {k : ℕ} (s : MarkingSlot E t k) (i : Fin k) :
    s.order i ≤ t.numLeaves := by
  rw [order, ← LeafPath.card_eq_numLeaves t]
  calc ∑ p : LeafPath t, (if s.marked i p then 1 else 0)
      ≤ ∑ _p : LeafPath t, 1 := Finset.sum_le_sum fun p _ => by split <;> omega
    _ = Fintype.card (LeafPath t) := by simp

end MarkingSlot

/-- Coerce an integral row `L_i ∈ 𝓞_E^r` to `E^r`. -/
def rowToField {r : ℕ} (v : Fin r → 𝓞 E) : Fin r → E := fun j => (v j : E)

/-- Independence of the positive-order rows `{L_i : q_i > 0}` over `E`. -/
def IndepOnOrder {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 E) (q : Fin k → ℕ) : Prop :=
  LinearIndependent E (fun i : {i : Fin k // 0 < q i} => rowToField (L_row i.1))

/-- Layer subspace `V_a = span_E {L_i : q_i ≥ a}` (`1 ≤ a ≤ m`). -/
def layerSpace {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 E) (q : Fin k → ℕ) (a : ℕ) :
    Submodule E (Fin r → E) :=
  Submodule.span E ((fun i : Fin k => rowToField (L_row i)) '' {i : Fin k | a ≤ q i})

/-- Prefix subspace `F_j` of rows supported on coordinates `< j` (`F_0 = 0`, `F_r = E^r`). -/
def prefixSpace (E : Type) [Field E] (r : ℕ) (j : ℕ) : Submodule E (Fin r → E) where
  carrier := {v | ∀ l : Fin r, j ≤ l.val → v l = 0}
  add_mem' {u v} hu hv l hl := by simp [hu l hl, hv l hl]
  zero_mem' l _ := rfl
  smul_mem' c {v} hv l hl := by simp [hv l hl]

lemma layerSpace_antitone {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 E) (q : Fin k → ℕ)
    {a b : ℕ} (hab : a ≤ b) :
    layerSpace L_row q b ≤ layerSpace L_row q a :=
  Submodule.span_mono (Set.image_mono fun _ hi => hab.trans hi)

lemma prefixSpace_zero (r : ℕ) : prefixSpace E r 0 = ⊥ := by
  ext v
  simp only [prefixSpace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Submodule.mem_bot]
  constructor
  · intro h; ext l; exact h l (Nat.zero_le _)
  · rintro rfl l _; rfl

lemma prefixSpace_full (r : ℕ) : prefixSpace E r r = ⊤ := by
  ext v
  simp only [prefixSpace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Submodule.mem_top, iff_true]
  intro l hl
  exact absurd hl (not_le_of_gt l.isLt)

lemma prefixSpace_monotone (r : ℕ) {i j : ℕ} (hij : i ≤ j) :
    prefixSpace E r i ≤ prefixSpace E r j :=
  fun _ hv l hl => hv l (hij.trans hl)

lemma finrank_layerSpace {k r : ℕ} {L_row : Fin k → Fin r → 𝓞 E} {q : Fin k → ℕ}
    (hind : IndepOnOrder L_row q) {a : ℕ} (ha : 1 ≤ a) :
    Module.finrank E (layerSpace L_row q a) = (Finset.univ.filter (fun i => a ≤ q i)).card := by
  let S := Finset.univ.filter (fun i : Fin k => a ≤ q i)
  let f : S → {i : Fin k // 0 < q i} := fun x =>
    ⟨x.1, lt_of_lt_of_le ha (Finset.mem_filter.mp x.2).2⟩
  have hf_inj : Function.Injective f := fun x y h =>
    Subtype.ext (by simpa [f] using congrArg Subtype.val h)
  have hli : LinearIndependent E (fun x : S => rowToField (L_row x.1)) :=
    hind.comp f hf_inj
  have hspan : layerSpace L_row q a = Submodule.span E (Set.range fun x : S => rowToField (L_row x.1)) := by
    unfold layerSpace
    congr 1
    ext v
    simp [S]
  rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]

lemma sum_finrank_layerSpace {k r M : ℕ} {L_row : Fin k → Fin r → 𝓞 E} {q : Fin k → ℕ}
    (hind : IndepOnOrder L_row q) (hle : ∀ i, q i ≤ M) :
    ∑ a ∈ Finset.Icc 1 M, Module.finrank E (layerSpace L_row q a) = ∑ i : Fin k, q i := by
  calc ∑ a ∈ Finset.Icc 1 M, Module.finrank E (layerSpace L_row q a)
      = ∑ a ∈ Finset.Icc 1 M, (Finset.univ.filter (fun i => a ≤ q i)).card :=
        Finset.sum_congr rfl fun a ha => finrank_layerSpace hind (Finset.mem_Icc.mp ha).1
    _ = ∑ a ∈ Finset.Icc 1 M, ∑ i : Fin k, if a ≤ q i then 1 else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
    _ = ∑ i : Fin k, ∑ a ∈ Finset.Icc 1 M, if a ≤ q i then 1 else 0 := Finset.sum_comm
    _ = ∑ i : Fin k, q i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
        have hfilt : (Finset.Icc 1 M).filter (fun a => a ≤ q i) = Finset.Icc 1 (q i) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_Icc]
          have := hle i
          omega
        rw [hfilt, Nat.card_Icc]
        omega

/-- Pivot indicator `dim(V_a ∩ F_{j+1}) - dim(V_a ∩ F_j)` at layer `a` and coordinate `j`. -/
def pivotInd {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 E) (q : Fin k → ℕ) (a : ℕ) (j : Fin r) : ℕ :=
  Module.finrank E (layerSpace L_row q a ⊓ prefixSpace E r (j.val + 1) : Submodule E (Fin r → E)) -
    Module.finrank E (layerSpace L_row q a ⊓ prefixSpace E r j.val : Submodule E (Fin r → E))

lemma finrank_inf_prefixSpace_mono {r : ℕ} (V : Submodule E (Fin r → E)) {i j : ℕ} (hij : i ≤ j) :
    Module.finrank E (V ⊓ prefixSpace E r i : Submodule E (Fin r → E)) ≤
      Module.finrank E (V ⊓ prefixSpace E r j : Submodule E (Fin r → E)) :=
  Submodule.finrank_mono (inf_le_inf_left V (prefixSpace_monotone r hij))

lemma pivotInd_le_one {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 E) (q : Fin k → ℕ)
    (a : ℕ) (j : Fin r) : pivotInd L_row q a j ≤ 1 := by
  let V := layerSpace L_row q a
  let A := (V ⊓ prefixSpace E r (j.val + 1) : Submodule E (Fin r → E))
  let B := (V ⊓ prefixSpace E r j.val : Submodule E (Fin r → E))
  let φ : A →ₗ[E] E := (LinearMap.proj (R := E) (φ := fun _ : Fin r => E) j).comp A.subtype
  have hker : LinearMap.ker φ = B.comap A.subtype := by
    ext ⟨v, hv⟩
    simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.proj_apply, Submodule.mem_comap, B, Submodule.mem_inf]
    refine ⟨fun h0 => ⟨hv.1, fun l hl => ?_⟩, fun h => h.2 j le_rfl⟩
    rcases eq_or_lt_of_le hl with hEq | hlt
    · have : l = j := Fin.ext hEq.symm
      rw [this]; exact h0
    · exact hv.2 l hlt
  have hle_B : B ≤ A := inf_le_inf_left V (prefixSpace_monotone r (Nat.le_succ _))
  have hker_dim : Module.finrank E (LinearMap.ker φ) = Module.finrank E B := by
    rw [hker]
    exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle_B)
  have hrange_dim : Module.finrank E (LinearMap.range φ) ≤ 1 := by
    calc Module.finrank E (LinearMap.range φ)
        ≤ Module.finrank E E := Submodule.finrank_le _
      _ = 1 := Module.finrank_self E
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker_dim] at hrn
  unfold pivotInd
  change Module.finrank E A - Module.finrank E B ≤ 1
  omega

/-- Consecutive block sum of pivot indicators telescopes to the difference of prefix dimensions. -/
lemma sum_pivotInd_Ico {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 E) (q : Fin k → ℕ)
    (a : ℕ) {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ r) :
    (∑ j ∈ (Finset.univ : Finset (Fin r)).filter (fun j => lo ≤ j.val ∧ j.val < hi),
        pivotInd L_row q a j) =
      Module.finrank E (layerSpace L_row q a ⊓ prefixSpace E r hi : Submodule E (Fin r → E)) -
      Module.finrank E (layerSpace L_row q a ⊓ prefixSpace E r lo : Submodule E (Fin r → E)) := by
  induction hi with
  | zero =>
    have hlo0 : lo = 0 := by omega
    subst hlo0
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · have hemp : (Finset.univ : Finset (Fin r)).filter
          (fun j => m + 1 ≤ j.val ∧ j.val < m + 1) = ∅ := by
        ext j; simp
      rw [hemp]
      simp
    · have hm : lo ≤ m := by omega
      have hmr : m < r := by omega
      let jm : Fin r := ⟨m, hmr⟩
      have hfilt : (Finset.univ : Finset (Fin r)).filter
            (fun j => lo ≤ j.val ∧ j.val < m + 1) =
          insert jm ((Finset.univ : Finset (Fin r)).filter
            (fun j => lo ≤ j.val ∧ j.val < m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, jm]
        omega
      have hnotmem : jm ∉ (Finset.univ : Finset (Fin r)).filter
          (fun j => lo ≤ j.val ∧ j.val < m) := by
        simp [jm]
      rw [hfilt, Finset.sum_insert hnotmem, ih hm (by omega)]
      have hmono1 := finrank_inf_prefixSpace_mono (layerSpace L_row q a) hm
      have hmono2 := finrank_inf_prefixSpace_mono (layerSpace L_row q a)
        (show m ≤ m + 1 by omega)
      unfold pivotInd
      dsimp only [jm]
      omega

lemma sum_pivotInd {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 E) (q : Fin k → ℕ) (a : ℕ) :
    ∑ j : Fin r, pivotInd L_row q a j = Module.finrank E (layerSpace L_row q a) := by
  have hfilt : (Finset.univ : Finset (Fin r)).filter (fun j => 0 ≤ j.val ∧ j.val < r) =
      Finset.univ := by
    ext j; simp
  have h := sum_pivotInd_Ico L_row q a (Nat.zero_le r) le_rfl
  rw [hfilt, prefixSpace_full, prefixSpace_zero, inf_top_eq, inf_bot_eq,
    finrank_bot, Nat.sub_zero] at h
  exact h

/-- Integrated leaf marking weight `B_{il} = ∫ d_{il} dB`. -/
def leafWeight [NumberField E] {t : GateTree} {k : ℕ} {ι_s : Type*} [Fintype ι_s]
    (slots : ι_s → MarkingSlot E t k) (i : Fin k) (p : LeafPath t) : ℝ :=
  ∑ s : ι_s, if (slots s).marked i p then (slots s).band.len else 0

/-- Integrated row marking weight `B_i = ∑_l B_{il} = ∫ q_i dB`. -/
def rowWeight [NumberField E] {t : GateTree} {k : ℕ} {ι_s : Type*} [Fintype ι_s]
    (slots : ι_s → MarkingSlot E t k) (i : Fin k) : ℝ :=
  ∑ p : LeafPath t, leafWeight slots i p

lemma rowWeight_eq_sum_order [NumberField E] {t : GateTree} {k : ℕ} {ι_s : Type*} [Fintype ι_s]
    (slots : ι_s → MarkingSlot E t k) (i : Fin k) :
    rowWeight slots i = ∑ s : ι_s, ((slots s).order i : ℝ) * (slots s).band.len := by
  unfold rowWeight leafWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MarkingSlot.order, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  split <;> simp

/-- Pivot width `β_j` (`spectral-main.tex` eq. `C1:pivots`). -/
def pivotWidth [NumberField E] {t : GateTree} {k r : ℕ} {ι_s : Type*} [Fintype ι_s]
    (L_row : Fin k → Fin r → 𝓞 E) (slots : ι_s → MarkingSlot E t k) (j : Fin r) : ℝ :=
  ∑ s : ι_s, (slots s).band.len *
    ∑ a ∈ Finset.Icc 1 t.numLeaves, (pivotInd L_row (slots s).order a j : ℝ)

/-- **Pivot width conservation (`spectral-main.tex` §7.1 L8519):**
When the positive-order rows are `E`-linearly independent on every elementary slot,
`∑_j β_j = ∑_i B_i`. -/
theorem sum_pivotWidth_eq_sum_rowWeight [NumberField E] {t : GateTree} {k r : ℕ}
    {ι_s : Type*} [Fintype ι_s]
    (L_row : Fin k → Fin r → 𝓞 E) (slots : ι_s → MarkingSlot E t k)
    (hind : ∀ s : ι_s, IndepOnOrder L_row (slots s).order) :
    ∑ j : Fin r, pivotWidth L_row slots j = ∑ i : Fin k, rowWeight slots i := by
  unfold pivotWidth
  rw [Finset.sum_comm]
  simp_rw [rowWeight_eq_sum_order]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k))) (t := (Finset.univ : Finset ι_s))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum,
    Finset.sum_comm (s := (Finset.univ : Finset (Fin r))) (t := Finset.Icc 1 t.numLeaves)]
  have hinner : (∑ a ∈ Finset.Icc 1 t.numLeaves,
      ∑ j : Fin r, (pivotInd L_row (slots s).order a j : ℝ)) =
      ∑ i : Fin k, ((slots s).order i : ℝ) := by
    have hnat : (∑ a ∈ Finset.Icc 1 t.numLeaves,
        ∑ j : Fin r, pivotInd L_row (slots s).order a j) =
        ∑ i : Fin k, (slots s).order i := by
      calc (∑ a ∈ Finset.Icc 1 t.numLeaves,
            ∑ j : Fin r, pivotInd L_row (slots s).order a j)
          = ∑ a ∈ Finset.Icc 1 t.numLeaves, Module.finrank E (layerSpace L_row (slots s).order a) :=
            Finset.sum_congr rfl fun a _ => sum_pivotInd L_row (slots s).order a
        _ = ∑ i : Fin k, (slots s).order i :=
            sum_finrank_layerSpace (hind s) (fun i => (slots s).order_le_numLeaves i)
    exact_mod_cast hnat
  rw [hinner, mul_comm, Finset.sum_mul]

/-- Difference-form unimodular matrix sending `(x, y) ↦ (x - L y, y)` (`§7.1` L8458). -/
def diffFormMatrix {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 E) :
    Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) (𝓞 E) :=
  Matrix.fromBlocks 1 (-Matrix.of L_row) 0 1

lemma det_diffFormMatrix {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 E) :
    (diffFormMatrix L_row).det = 1 := by
  simp [diffFormMatrix]

lemma isUnit_diffFormMatrix {k r : ℕ} (L_row : Fin k → Fin r → 𝓞 E) :
    IsUnit (diffFormMatrix L_row) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_diffFormMatrix]; exact isUnit_one)

/-! ### Gram-Schmidt residual lengths and the calibration predictor `Φ_L` (`eq. C1:predictor`) -/

section Predictor

variable [NumberField E]

/-- Row `j` of `M * diag S` viewed in `EuclideanSpace ℂ (Fin n)`. -/
def scaledRow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (S : Fin n → ℝ) (j : Fin n) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun l => M j l * (S l : ℂ))

/-- Subspace spanned by the preceding rows `i < j` of `M * diag S`. -/
def prevRowSpan {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (S : Fin n → ℝ) (j : Fin n) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
  Submodule.span ℂ ((fun i : {i : Fin n // i < j} => scaledRow M S i.1) '' Set.univ)

/-- Gram-Schmidt orthogonalized row `u_j = v_j - proj_{span_{i<j}}(v_j)`. -/
def gsVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (S : Fin n → ℝ) (j : Fin n) :
    EuclideanSpace ℂ (Fin n) :=
  scaledRow M S j - (prevRowSpan M S j).starProjection (scaledRow M S j)

/-- Hermitian distance `GS_j(M S)` of row `j` from the span of preceding rows. -/
def gsDist {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (S : Fin n → ℝ) (j : Fin n) : ℝ :=
  ‖gsVec M S j‖

lemma gsVec_orthogonal_prev {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (S : Fin n → ℝ)
    {i j : Fin n} (hij : i < j) :
    inner ℂ (gsVec M S j) (scaledRow M S i) = 0 := by
  have hi : scaledRow M S i ∈ prevRowSpan M S j :=
    Submodule.subset_span ⟨⟨i, hij⟩, Set.mem_univ _, rfl⟩
  have horth := Submodule.sub_starProjection_mem_orthogonal (K := prevRowSpan M S j)
    (scaledRow M S j)
  rw [Submodule.mem_orthogonal] at horth
  have h0 := horth (scaledRow M S i) hi
  simpa [gsVec, inner_eq_zero_symm] using h0

lemma gsVec_mem_span_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (S : Fin n → ℝ)
    {i j : Fin n} (hij : i < j) :
    gsVec M S i ∈ prevRowSpan M S j := by
  have h1 : scaledRow M S i ∈ prevRowSpan M S j :=
    Submodule.subset_span ⟨⟨i, hij⟩, Set.mem_univ _, rfl⟩
  have hle : prevRowSpan M S i ≤ prevRowSpan M S j := by
    apply Submodule.span_mono
    rintro _ ⟨⟨l, hl⟩, -, rfl⟩
    exact ⟨⟨l, hl.trans hij⟩, Set.mem_univ _, rfl⟩
  have h2 : (prevRowSpan M S i).starProjection (scaledRow M S i) ∈ prevRowSpan M S j :=
    hle (Submodule.starProjection_apply_mem _ _)
  exact Submodule.sub_mem _ h1 h2

lemma gsVec_inner_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (S : Fin n → ℝ)
    {i j : Fin n} (hne : i ≠ j) :
    inner ℂ (gsVec M S i) (gsVec M S j) = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : gsVec M S i ∈ prevRowSpan M S j := gsVec_mem_span_le M S hlt
    have horth := Submodule.sub_starProjection_mem_orthogonal (K := prevRowSpan M S j)
      (scaledRow M S j)
    rw [Submodule.mem_orthogonal] at horth
    exact horth (gsVec M S i) hmem
  · have hmem : gsVec M S j ∈ prevRowSpan M S i := gsVec_mem_span_le M S hgt
    have horth := Submodule.sub_starProjection_mem_orthogonal (K := prevRowSpan M S i)
      (scaledRow M S i)
    rw [Submodule.mem_orthogonal] at horth
    have h0 := horth (gsVec M S j) hmem
    simpa [gsVec, inner_eq_zero_symm] using h0

/-- **Gram-Schmidt determinant identity:**
`∏_j GS_j(M S) = ‖det M‖ · ∏_j S_j` for nonnegative diagonal scales `S`. -/
theorem prod_gsDist_eq_norm_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (S : Fin n → ℝ)
    (hS : ∀ j, 0 ≤ S j) :
    ∏ j : Fin n, gsDist M S j = ‖M.det‖ * ∏ j : Fin n, S j := by
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i l => M i l * (S l : ℂ)
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i l => gsVec M S i l
  -- Express each projection as a strictly lower-triangular combination of preceding rows.
  have hproj (j : Fin n) :
      ∃ c : Fin n → ℂ, (∀ i, j ≤ i → c i = 0) ∧
        (prevRowSpan M S j).starProjection (scaledRow M S j) =
          ∑ i : Fin n, c i • scaledRow M S i := by
    have hmem : (prevRowSpan M S j).starProjection (scaledRow M S j) ∈
        Submodule.span ℂ (Set.range fun i : {i : Fin n // i < j} => scaledRow M S i.1) := by
      have h0 := Submodule.starProjection_apply_mem (prevRowSpan M S j) (scaledRow M S j)
      change _ ∈ Submodule.span ℂ ((fun i : {i : Fin n // i < j} => scaledRow M S i.1) '' Set.univ)
        at h0
      rwa [Set.image_univ] at h0
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨f, hf⟩ := hmem
    refine ⟨fun i => if h : i < j then f ⟨i, h⟩ else 0,
      fun i hi => dite_eq_right (not_lt.mpr hi), ?_⟩
    rw [← hf]
    have hsub : (∑ i : Fin n, (if h : i < j then f ⟨i, h⟩ else 0) • scaledRow M S i) =
        ∑ i ∈ Finset.univ.filter (· < j), (if h : i < j then f ⟨i, h⟩ else 0) • scaledRow M S i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hsub]
    refine Finset.sum_bij (fun (x : {i : Fin n // i < j}) _ => x.1)
      (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      (fun x _ => by simp [x.2])
  choose c hc_zero hc_eq using hproj
  let L : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j i => if j = i then 1 else -c j i
  have hL_tri : L.IsLowerTriangular := by
    intro j i hji
    have hlt : j < i := hji
    have hne : j ≠ i := ne_of_lt hlt
    simp [L, hne, hc_zero j i (le_of_lt hlt)]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun j _ => ?_
    simp [L]
  have hU_eq : U = L * A := by
    ext j l
    simp only [U, L, A, Matrix.mul_apply, Matrix.of_apply]
    have hgs : gsVec M S j l = scaledRow M S j l - ∑ i : Fin n, c j i * scaledRow M S i l := by
      unfold gsVec
      rw [hc_eq j]
      simp [Finset.sum_apply]
    rw [hgs, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    have hsplit : ∑ i : Fin n, (if j = i then (1 : ℂ) else -c j i) * (M i l * (S l : ℂ)) =
        (M j l * (S l : ℂ)) + ∑ i ∈ Finset.univ.erase j, (-c j i) * (M i l * (S l : ℂ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ite_eq_right (Finset.mem_erase.mp hi).1.symm]
    rw [hsplit]
    have hcj : c j j = 0 := hc_zero j j le_rfl
    have hsum' : ∑ i : Fin n, -(c j i * scaledRow M S i l) =
        ∑ i ∈ Finset.univ.erase j, (-c j i) * (M i l * (S l : ℂ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hcj, zero_mul, neg_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ => by simp [scaledRow]
    rw [hsum']
    rfl
  -- Compute `U * Uᴴ = diag(‖gsVec j‖^2)`.
  have hUUh : U * Uᴴ = Matrix.diagonal (fun j : Fin n => ((gsDist M S j ^ 2 : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply,
      Matrix.diagonal_apply]
    have hinner : ∑ l : Fin n, gsVec M S i l * star (gsVec M S j l) =
        inner ℂ (gsVec M S j) (gsVec M S i) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [RCLike.inner_apply]
    rw [hinner]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K]
      simp [gsDist]
    · rw [ite_eq_right hij, gsVec_inner_eq_zero M S (Ne.symm hij)]
  -- Compare determinants of `U * Uᴴ` and `A = M * diag S`.
  have hdetA : A.det = M.det * ∏ l : Fin n, (S l : ℂ) := by
    have hA_eq : A = M * Matrix.diagonal (fun l => (S l : ℂ)) := by
      ext i l
      simp [A, Matrix.mul_diagonal]
    rw [hA_eq, Matrix.det_mul, Matrix.det_diagonal]
  have hdetU : U.det = A.det := by
    rw [hU_eq, Matrix.det_mul, hL_det, one_mul]
  have hdet_sq : (∏ j : Fin n, gsDist M S j) ^ 2 = (‖M.det‖ * ∏ j : Fin n, S j) ^ 2 := by
    have hc : ((∏ j : Fin n, gsDist M S j ^ 2 : ℝ) : ℂ) = ((‖A.det‖ ^ 2 : ℝ) : ℂ) := by
      have h1 := congrArg Matrix.det hUUh
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_diagonal, hdetU] at h1
      rw [Complex.ofReal_prod, ← h1, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hreal : ∏ j : Fin n, gsDist M S j ^ 2 = ‖A.det‖ ^ 2 := Complex.ofReal_injective hc
    rw [← Finset.prod_pow, hreal, hdetA, norm_mul, norm_prod]
    congr 1
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hS j)]
  have hLHS_nn : 0 ≤ ∏ j : Fin n, gsDist M S j :=
    Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hRHS_nn : 0 ≤ ‖M.det‖ * ∏ j : Fin n, S j :=
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun j _ => hS j)
  nlinarith [sq_abs (∏ j : Fin n, gsDist M S j), sq_abs (‖M.det‖ * ∏ j : Fin n, S j)]

lemma gsDist_pos_of_det_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.det ≠ 0)
    {S : Fin n → ℝ} (hS : ∀ j, 0 < S j) (j : Fin n) :
    0 < gsDist M S j := by
  have hprod : 0 < ∏ i : Fin n, gsDist M S i := by
    rw [prod_gsDist_eq_norm_det M S (fun i => (hS i).le)]
    exact mul_pos (norm_pos_iff.mpr hM) (Finset.prod_pos fun i _ => hS i)
  by_contra! hle
  have h0 : gsDist M S j = 0 := le_antisymm hle (norm_nonneg _)
  have hp0 : ∏ i : Fin n, gsDist M S i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) h0
  linarith

lemma sum_log_gsDist {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.det ≠ 0)
    {S : Fin n → ℝ} (hS : ∀ j, 0 < S j) :
    ∑ j : Fin n, Real.log (gsDist M S j) =
      Real.log ‖M.det‖ + ∑ j : Fin n, Real.log (S j) := by
  have hne : ∀ j ∈ (Finset.univ : Finset (Fin n)), gsDist M S j ≠ 0 :=
    fun j _ => (gsDist_pos_of_det_ne_zero hM hS j).ne'
  rw [← Real.log_prod hne, prod_gsDist_eq_norm_det M S (fun j => (hS j).le),
    Real.log_mul (norm_ne_zero_iff.mpr hM) (Finset.prod_ne_zero_iff.mpr fun j _ => (hS j).ne'),
    Real.log_prod (fun j _ => (hS j).ne')]

/-- Logarithmic residual length `γ_j(M, S) = ∑_ι log GS_j(ι(M) S)` (`eq. C1:predictor`). -/
def gammaJ {n : ℕ} (M : Matrix (Fin n) (Fin n) (𝓞 E)) (S : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ ι : E →+* ℂ, Real.log (gsDist (M.map fun a => ι (a : E)) S j)

/-- Diagonal enlargement scale `S_x = diag((exp(B_i/e))_{i=1}^k, 1, …, 1)` (`eq. C1:predictor`). -/
def scaleX (E : Type) [Field E] [NumberField E] {k r : ℕ} (B : Fin k → ℝ) :
    Fin (k + r) → ℝ :=
  fun j =>
    match finSumFinEquiv.symm j with
    | .inl i => Real.exp (B i / Module.finrank ℚ E)
    | .inr _ => 1

lemma scaleX_pos {k r : ℕ} (B : Fin k → ℝ) (j : Fin (k + r)) : 0 < scaleX E B j := by
  unfold scaleX
  cases finSumFinEquiv.symm j <;> positivity

/-- Common base width `b_L = e(W̄ - log P_L)` (`eq. C1:predictor`). -/
def baseWidth (E : Type) [Field E] [NumberField E] (Wbar logPL : ℝ) : ℝ :=
  Module.finrank ℚ E * (Wbar - logPL)

/-- Calibration predictor `Φ_L = ∑_j h_j (b_L + γ_j(M₀, S_x))` (`eq. C1:predictor`). -/
def predictor {n : ℕ} (M₀ : Matrix (Fin n) (Fin n) (𝓞 E)) (S : Fin n → ℝ)
    (bL : ℝ) (h : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, h j * (bL + gammaJ M₀ S j)

lemma sum_gammaJ_of_det_one {n : ℕ} {M₀ : Matrix (Fin n) (Fin n) (𝓞 E)} (hdet : M₀.det = 1)
    {S : Fin n → ℝ} (hS : ∀ j, 0 < S j) :
    ∑ j : Fin n, gammaJ M₀ S j = Module.finrank ℚ E * ∑ j : Fin n, Real.log (S j) := by
  unfold gammaJ
  rw [Finset.sum_comm]
  have hmd (ι : E →+* ℂ) : (M₀.map fun a => ι (a : E)).det = 1 := by
    change (RingHom.mapMatrix (ι.comp (algebraMap (𝓞 E) E)) M₀).det = 1
    rw [← RingHom.map_det, hdet, map_one]
  calc ∑ ι : E →+* ℂ, ∑ j : Fin n, Real.log (gsDist (M₀.map fun a => ι (a : E)) S j)
      = ∑ ι : E →+* ℂ, (Real.log ‖(M₀.map fun a => ι (a : E)).det‖ +
          ∑ j : Fin n, Real.log (S j)) := by
        refine Finset.sum_congr rfl fun ι _ =>
          sum_log_gsDist (by rw [hmd ι]; exact one_ne_zero) hS
    _ = ∑ _ι : E →+* ℂ, ∑ j : Fin n, Real.log (S j) := by
        refine Finset.sum_congr rfl fun ι _ => by
          rw [hmd ι, norm_one, Real.log_one, zero_add]
    _ = Module.finrank ℚ E * ∑ j : Fin n, Real.log (S j) := by
        rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul]

/-- Equal-depth check on `thm:C (3)` (`spectral-main.tex` L8833–8838):
When all `k + r` rows of the unimodular difference-form matrix `M₀` have the same increment `H`,
`Φ_L - ∑_j H β_j = (k + r) H b_L`. -/
theorem predictor_equal_depth_diffForm {t : GateTree} {k r : ℕ} {ι_s : Type*} [Fintype ι_s]
    (L_row : Fin k → Fin r → 𝓞 E) (slots : ι_s → MarkingSlot E t k)
    (hind : ∀ s : ι_s, IndepOnOrder L_row (slots s).order)
    (bL H : ℝ) :
    let M₀ : Matrix (Fin (k + r)) (Fin (k + r)) (𝓞 E) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (diffFormMatrix L_row)
    predictor M₀ (scaleX E (rowWeight slots)) bL (fun _ => H) -
        ∑ j : Fin r, H * pivotWidth L_row slots j =
      ((k + r : ℕ) : ℝ) * H * bL := by
  intro M₀
  have hdet : M₀.det = 1 := by
    simp [M₀, det_diffFormMatrix]
  have hsumS : Module.finrank ℚ E * ∑ j : Fin (k + r), Real.log (scaleX E (rowWeight slots) j) =
      ∑ i : Fin k, rowWeight slots i := by
    have he : (Module.finrank ℚ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    rw [← Fintype.sum_equiv finSumFinEquiv (fun s => Real.log (scaleX E (rowWeight slots) (finSumFinEquiv s)))
      (fun j => Real.log (scaleX E (rowWeight slots) j)) (fun _ => rfl), Fintype.sum_sum_type]
    simp only [scaleX, Equiv.symm_apply_apply, Real.log_exp, Real.log_one, Finset.sum_const_zero,
      add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ he
  have hpred : predictor M₀ (scaleX E (rowWeight slots)) bL (fun _ => H) =
      H * (((k + r : ℕ) : ℝ) * bL + ∑ i : Fin k, rowWeight slots i) := by
    unfold predictor
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sum_gammaJ_of_det_one hdet (scaleX_pos _), hsumS]
  rw [hpred, ← Finset.mul_sum, sum_pivotWidth_eq_sum_rowWeight L_row slots hind]
  ring

end Predictor

/-! ### Intermediate probe shortfall inequality (`eq. C1:shortfall`) -/

section Shortfall

/-- Abstract shortfall monotonicity (`eq. C1:shortfall`): any intermediate probe `Q` between
ordinary and extended prefix probes `F` has shortfall bounded by that of `F`. -/
theorem shortfall_le_of_intermediate {cQ cF ℓQ ℓF : ℝ}
    (hcQ : cQ ≤ ℓQ) (hinc : cF - cQ ≤ ℓF - ℓQ) :
    0 ≤ ℓQ - cQ ∧ ℓQ - cQ ≤ ℓF - cF :=
  ⟨sub_nonneg.mpr hcQ, by linarith⟩

/-- Reading-calculus shortfall inequality (`eq. C1:shortfall` in `ProbeCalculus.Read`):
if `Q.UB P₀ (const ℓQ)` and `F.UB Q (const (ℓF - ℓQ))`, then
`0 ≤ ℓQ - (Q.cost - P₀.cost) ≤ ℓF - (F.cost - P₀.cost)`. -/
theorem read_shortfall_le {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
    {P₀ Q F : Read L A} {ℓQ ℓF : ℝ}
    (hQ_ub : Q.UB P₀ (Asymptotic.const u ℓQ))
    (hF_ub : F.UB Q (Asymptotic.const u (ℓF - ℓQ))) :
    0 ≤ Asymptotic.const u ℓQ - (Q.cost - P₀.cost) ∧
      Asymptotic.const u ℓQ - (Q.cost - P₀.cost) ≤
        Asymptotic.const u ℓF - (F.cost - P₀.cost) := by
  have h1 : Q.cost ≤ P₀.cost + Asymptotic.const u ℓQ := hQ_ub.cost
  have h2 : F.cost ≤ Q.cost + Asymptotic.const u (ℓF - ℓQ) := hF_ub.cost
  rw [map_sub] at h2
  constructor
  · rw [sub_nonneg, sub_le_iff_le_add']
    exact h1
  · have h3 : F.cost - Q.cost ≤ Asymptotic.const u ℓF - Asymptotic.const u ℓQ :=
      sub_le_iff_le_add'.mpr h2
    have h4 : Asymptotic.const u ℓQ + F.cost ≤ Asymptotic.const u ℓF + Q.cost := by
      have h5 : (F.cost - Q.cost) + Asymptotic.const u ℓQ ≤
          (Asymptotic.const u ℓF - Asymptotic.const u ℓQ) + Asymptotic.const u ℓQ :=
        add_le_add h3 le_rfl
      rw [sub_add_cancel] at h5
      have h6 : ((F.cost - Q.cost) + Asymptotic.const u ℓQ) + Q.cost ≤
          Asymptotic.const u ℓF + Q.cost :=
        add_le_add h5 le_rfl
      calc Asymptotic.const u ℓQ + F.cost
          = (F.cost - Q.cost + Q.cost) + Asymptotic.const u ℓQ := by
            rw [sub_add_cancel, add_comm]
        _ = (F.cost - Q.cost + Asymptotic.const u ℓQ) + Q.cost := by
            rw [add_assoc, add_comm Q.cost, ← add_assoc]
        _ ≤ Asymptotic.const u ℓF + Q.cost := h6
    have h8 : Asymptotic.const u ℓQ - Q.cost ≤ Asymptotic.const u ℓF - F.cost := by
      rw [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le]
      exact h4
    have hl : Asymptotic.const u ℓQ - (Q.cost - P₀.cost) =
        (Asymptotic.const u ℓQ - Q.cost) + P₀.cost := by
      rw [sub_sub_eq_add_sub, add_sub_right_comm]
    have hr : Asymptotic.const u ℓF - (F.cost - P₀.cost) =
        (Asymptotic.const u ℓF - F.cost) + P₀.cost := by
      rw [sub_sub_eq_add_sub, add_sub_right_comm]
    rw [hl, hr]
    exact add_le_add h8 le_rfl

/-- Concrete prefix extension shortfall over `WindowPrice.System` (`§7.1` L8841–8872):
for `M₀ ∣ M_mid ∣ M₁` on a family of `n` primed coordinates at basal depths `d_α ≤ T_P`,
the shortfall of the intermediate prefix reading `M_mid` is bounded by the full extension
shortfall for `M₁`. -/
theorem reserve_prefix_shortfall [NumberField E] [Profiles] {v : FinPlace E} {κ : ℝ} {b : TestPrice E}
    (hb : b.At v κ)
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {I : Type} [Fintype I] (c : Cut) (x : I → X → 𝓞 E) (hx : ∀ i, A.Typed c.I (x i))
    (d : I → ℝ) (T_P : ℝ) (hd : ∀ i, d i ≤ T_P)
    {M₀ M_mid M₁ : ℕ} (h0m : M₀ ∣ M_mid) (hm1 : M_mid ∣ M₁) (hM₁ : M₁ ≠ 0)
    (base : Test E A)
    (hbase_d : ∀ (L : ScaledModel v κ) i,
      (Read.tapMod c (d i) M_mid (x i) : Read L.series (fun _ => A)) ≤ base.read L)
    (hbase_d1 : ∀ (L : ScaledModel v κ) i,
      (Read.tapMod c (d i) M₁ (x i) : Read L.series (fun _ => A)) ≤ base.read L)
    (hbase_m0 : ∀ (L : ScaledModel v κ) i,
      (Read.tapMod c T_P M₀ (x i) : Read L.series (fun _ => A)) ≤ base.read L) :
    let tapQ : Test E A := ∑ i : I, Test.tap ⟨c, x i, hx i, M_mid⟩ T_P
    let tapF : Test E A := ∑ i : I, Test.tap ⟨c, x i, hx i, M₁⟩ T_P
    let ℓQ : ℝ := ∑ i : I, c.J.mass * (T_P - d i) * (Module.finrank ℚ E * (Real.log M_mid - Real.log M₀))
    let ℓF : ℝ := ∑ i : I, c.J.mass * (T_P - d i) * (Module.finrank ℚ E * (Real.log M₁ - Real.log M₀))
    0 ≤ ℓQ - (b.cost (base + tapQ) - b.cost base) ∧
      ℓQ - (b.cost (base + tapQ) - b.cost base) ≤ ℓF - (b.cost (base + tapF) - b.cost base) := by
  intro tapQ tapF ℓQ ℓF
  have hMm : M_mid ≠ 0 := ne_zero_of_dvd_ne_zero hM₁ hm1
  have hQ_cost : b.cost (base + tapQ) ≤ b.cost base + ℓQ := by
    refine hb.cost_le_of_ub fun L => ?_
    rw [Test.read_add]
    have hub : (tapQ.read L).UB (base.read L) (Asymptotic.const L.U ℓQ) := by
      simp only [tapQ, Test.read_sum, Test.read_tap, Tap.read, ℓQ, map_sum]
      refine (Read.ub_finset_sup fun i _ =>
        Read.tapMod_upgrade (L := L.series) (hx i) (hd i) hMm h0m).mono le_rfl ?_
      exact Finset.sup_le fun i _ => sup_le (hbase_d L i) (hbase_m0 L i)
    have := hub.sup_left (base.read L)
    simpa [sup_idem] using this
  have hF_cost : b.cost (base + tapF) ≤ b.cost (base + tapQ) + (ℓF - ℓQ) := by
    have hdiff : ℓF - ℓQ =
        ∑ i : I, c.J.mass * (T_P - d i) * (Module.finrank ℚ E * (Real.log M₁ - Real.log M_mid)) := by
      simp only [ℓF, ℓQ, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff]
    refine hb.cost_le_of_ub fun L => ?_
    rw [Test.read_add, Test.read_add]
    have hub : (tapF.read L).UB (base.read L ⊔ tapQ.read L)
        (Asymptotic.const L.U (∑ i : I, c.J.mass * (T_P - d i) *
          (Module.finrank ℚ E * (Real.log M₁ - Real.log M_mid)))) := by
      simp only [tapF, Test.read_sum, Test.read_tap, Tap.read, map_sum]
      refine (Read.ub_finset_sup fun i _ =>
        Read.tapMod_upgrade (L := L.series) (hx i) (hd i) hM₁ hm1).mono le_rfl ?_
      refine Finset.sup_le fun i _ => sup_le (le_sup_of_le_left (hbase_d1 L i)) ?_
      refine le_sup_of_le_right ?_
      simp only [tapQ, Test.read_sum, Test.read_tap, Tap.read]
      exact Finset.le_sup (f := fun j => Read.tapMod c T_P M_mid (x j)) (Finset.mem_univ i)
    have hsup := hub.sup_left (base.read L)
    exact hsup.mono le_rfl (sup_le le_sup_left le_rfl)
  exact shortfall_le_of_intermediate (by linarith) (by linarith)

end Shortfall

/-- Scale parameters of `spectral-main.tex` §7.1 (L8589–8597) at integer parameter `G`. -/
structure ScaleParams (G : ℕ) where
  D : ℝ := (G : ℝ) ^ 6
  T_P : ℝ := (G : ℝ) ^ 250
  T_M : ℝ := (G : ℝ) ^ 300
  L_star : ℕ := G ^ 40
  eps : ℝ := Real.exp (- (Real.log G) ^ 2)
  eta : ℝ := Real.exp (- (Real.log G) ^ 4)
  batch : ℕ := Nat.ceil (Real.exp ((Real.log G) ^ 2))

/-- Interface record for the five assertions of Theorem `thm:C` (Calibration, §7.1 L8775–8831),
packaged for `PeriodCompletion.lean` and `SweepPolar.lean`. -/
structure CalibrationData (E : Type) [Field E] [NumberField E] (t : GateTree) (k r : ℕ) where
  L_row : Fin k → Fin r → 𝓞 E
  ι_slot : Type
  [fin_slot : Fintype ι_slot]
  slots : ι_slot → MarkingSlot E t k
  indep : ∀ s : ι_slot, IndepOnOrder L_row (slots s).order
  primes : Finset Nat.Primes
  h_star : ℝ
  h_star_pos : 0 < h_star

attribute [instance] CalibrationData.fin_slot

end SystemsAndPivots

/-! ## Section 3 · Tree Geometry (`TreeAngle`) and Iterated Leaf Bands (`§7.2`) -/

section TreeGeometry

private lemma mass_symmetric_deriv (c : ℝ) (r : ℝ) :
    HasDerivAt (fun x => ((c + x) / √(1 + (c + x) ^ 2) - (c - x) / √(1 + (c - x) ^ 2)) / 2)
      ((1 / √(1 + (c + r) ^ 2) ^ 3 + 1 / √(1 + (c - r) ^ 2) ^ 3) / 2) r := by
  have hd (u : ℝ) : HasDerivAt (fun y => y / √(1 + y ^ 2)) (1 / √(1 + u ^ 2) ^ 3) u := by
    have hnorm : HasDerivAt (fun x => √(1 + x ^ 2)) (u / √(1 + u ^ 2)) u := by
      convert (((hasDerivAt_id' u).fun_pow 2).const_add 1).sqrt (by positivity) using 1
      norm_num; field_simp
    have hsq : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
    convert (hasDerivAt_id' u).fun_div hnorm (by positivity) using 1
    field_simp
    linarith
  have h1 : HasDerivAt (fun x => (c + x) / √(1 + (c + x) ^ 2))
      (1 / √(1 + (c + r) ^ 2) ^ 3) r := by
    have ha : HasDerivAt (fun x => c + x) 1 r := (hasDerivAt_id' r).const_add c
    simpa [Function.comp_def] using (hd (c + r)).comp r ha
  have h2 : HasDerivAt (fun x => (c - x) / √(1 + (c - x) ^ 2))
      (-(1 / √(1 + (c - r) ^ 2) ^ 3)) r := by
    have hs : HasDerivAt (fun x => c - x) (-1) r := (hasDerivAt_id' r).const_sub c
    simpa [Function.comp_def] using (hd (c - r)).comp r hs
  convert (h1.sub h2).div_const 2 using 1
  ring

private lemma exists_sector_at_center {η c : ℝ} (hη : 0 < η) (hηs : η ≤ 1 / 10)
    (hc : |c| + (1 + η) * (η ^ 2 / 100) ≤ √(η / 4)) :
    ∃ (r : ℝ) (hr : 0 < r), r < (1 + η) * (η ^ 2 / 100) ∧
      (Sector.mk (c - r) (c + r) (by linarith)).mass = η ^ 2 / 100 := by
  set ω := η ^ 2 / 100
  set R := (1 + η) * ω
  have hω : 0 < ω := by positivity
  have hR : 0 < R := by positivity
  let f : ℝ → ℝ := fun x =>
    ((c + x) / √(1 + (c + x) ^ 2) - (c - x) / √(1 + (c - x) ^ 2)) / 2
  have hf_cont : Continuous f := by unfold f; fun_prop (disch := intro; positivity)
  have hf0 : f 0 < ω := by simp [f]; exact hω
  have hfR : ω < f R := by
    let I : Sector := ⟨c - R, c + R, by linarith⟩
    have hmass : I.mass = f R := by
      rw [Sector.mass_eq]
    rw [← hmass]
    obtain ⟨s, hs, hsm⟩ := I.mass_mvt
    rw [hsm]
    have hsub : I.hi - I.lo = 2 * R := by dsimp [I]; ring
    rw [hsub, show 2 * R / (2 * √(1 + s ^ 2) ^ 3) = R / √(1 + s ^ 2) ^ 3 by field_simp]
    rw [lt_div_iff₀ (by positivity)]
    -- Show `√(1 + s^2)^3 < 1 + η` using `s^2 ≤ η / 4`.
    have hs_abs : |s| ≤ √(η / 4) := by
      have hs1 : |s| ≤ |c| + R := by
        rw [abs_le]
        have hc1 := neg_abs_le c
        have hc2 := le_abs_self c
        constructor <;> linarith [hs.1, hs.2]
      exact hs1.trans hc
    have hs_sq : s ^ 2 ≤ η / 4 := by
      have h1 : |s| ^ 2 ≤ √(η / 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg s) hs_abs 2
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at h1
    have hcub : (1 + s ^ 2) ^ 3 < (1 + η) ^ 2 := by
      have h1 : 1 + s ^ 2 ≤ 1 + η / 4 := by linarith
      have h2 : (1 + s ^ 2) ^ 3 ≤ (1 + η / 4) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      have h3 : (1 + η / 4) ^ 3 < (1 + η) ^ 2 := by
        nlinarith [sq_nonneg η]
      exact h2.trans_lt h3
    have hsqrt_lt : √(1 + s ^ 2) ^ 3 < 1 + η := by
      have hnn : 0 ≤ √(1 + s ^ 2) ^ 3 := by positivity
      have hsq : (√(1 + s ^ 2) ^ 3) ^ 2 < (1 + η) ^ 2 := by
        calc (√(1 + s ^ 2) ^ 3) ^ 2 = (√(1 + s ^ 2) ^ 2) ^ 3 := by ring
          _ = (1 + s ^ 2) ^ 3 := by rw [Real.sq_sqrt (by positivity)]
          _ < (1 + η) ^ 2 := hcub
      nlinarith
    have := mul_lt_mul_of_pos_left hsqrt_lt hω
    simpa [R, mul_comm] using this
  obtain ⟨r, ⟨hr0, hrR⟩, hfr⟩ :=
    intermediate_value_Ioo hR.le hf_cont.continuousOn ⟨hf0, hfR⟩
  refine ⟨r, hr0, hrR, ?_⟩
  rw [Sector.mass_eq]
  exact hfr

private lemma share_shifted {η R c x y z r₁ r₂ r : ℝ} (he : 0 < η)
    (hR : R ≤ η / 24) (hR' : R ≤ η ^ 2 / 50)
    (x₁ : c - η / 8 - R ≤ x) (x₂ : x ≤ c - η / 8 + R)
    (y₁ : c + η / 8 - R ≤ y) (y₂ : y ≤ c + η / 8 + R)
    (z₁ : c - R ≤ z) (z₂ : z ≤ c + R)
    (hr : 0 ≤ r) (heq : r₁ + r₂ = r) (hv : r₁ * x + r₂ * y = r * z) :
    r₁ ∈ Set.Icc ((1 - η) / 2 * r) ((1 + η) / 2 * r) ∧
      r₂ ∈ Set.Icc ((1 - η) / 2 * r) ((1 + η) / 2 * r) := by
  have hy : η / 6 ≤ y - x := by linarith
  have key : |r₁ - r₂| ≤ r * η := by
    apply le_of_mul_le_mul_right ?_ (show 0 < y - x by linarith)
    rw [← abs_of_pos (show 0 < y - x by linarith), ← abs_mul,
      abs_of_pos (show 0 < y - x by linarith)]
    have e : (r₁ - r₂) * (y - x) = r * (x + y - 2 * z) := by
      linear_combination -2 * hv + (x + y) * heq
    rw [e, abs_mul, abs_of_nonneg hr, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr
    have ηhy := mul_le_mul_of_nonneg_left hy he.le
    rw [abs_le]
    constructor <;> linarith
  rw [abs_le] at key
  constructor <;> constructor <;> linarith

/-- Canonical symmetric radius `r(η, c)` giving mass `η^2 / 100` around center `c`. -/
def radiusAt (η c : ℝ) : ℝ :=
  if h : 0 < η ∧ η ≤ 1 / 10 ∧ |c| + (1 + η) * (η ^ 2 / 100) ≤ √(η / 4) then
    (exists_sector_at_center h.1 h.2.1 h.2.2).choose
  else 1

lemma radiusAt_spec {η c : ℝ} (hη : 0 < η) (hηs : η ≤ 1 / 10)
    (hc : |c| + (1 + η) * (η ^ 2 / 100) ≤ √(η / 4)) :
    ∃ hr : 0 < radiusAt η c, radiusAt η c < (1 + η) * (η ^ 2 / 100) ∧
      (Sector.mk (c - radiusAt η c) (c + radiusAt η c) (by linarith)).mass = η ^ 2 / 100 := by
  have hcond : 0 < η ∧ η ≤ 1 / 10 ∧ |c| + (1 + η) * (η ^ 2 / 100) ≤ √(η / 4) := ⟨hη, hηs, hc⟩
  have hrad : radiusAt η c = (exists_sector_at_center hη hηs hc).choose := dite_eq_left hcond
  simpa only [hrad] using (exists_sector_at_center hη hηs hc).choose_spec

/-- Canonical equal-mass sector centered at `c` with mass `η^2 / 100`. -/
def sectorAt (η c : ℝ) : Sector :=
  if h : 0 < η ∧ η ≤ 1 / 10 ∧ |c| + (1 + η) * (η ^ 2 / 100) ≤ √(η / 4) then
    ⟨c - radiusAt η c, c + radiusAt η c, by
      have hp := (radiusAt_spec h.1 h.2.1 h.2.2).1
      linarith⟩
  else ⟨c - 1, c + 1, by linarith⟩

lemma sectorAt_eq {η c : ℝ} (hη : 0 < η) (hηs : η ≤ 1 / 10)
    (hc : |c| + (1 + η) * (η ^ 2 / 100) ≤ √(η / 4)) :
    sectorAt η c = ⟨c - radiusAt η c, c + radiusAt η c, by
      have hp := (radiusAt_spec hη hηs hc).1; linarith⟩ :=
  dite_eq_left ⟨hη, hηs, hc⟩

lemma sectorAt_mass {η c : ℝ} (hη : 0 < η) (hηs : η ≤ 1 / 10)
    (hc : |c| + (1 + η) * (η ^ 2 / 100) ≤ √(η / 4)) :
    (sectorAt η c).mass = η ^ 2 / 100 := by
  rw [sectorAt_eq hη hηs hc]
  exact (radiusAt_spec hη hηs hc).2.2

lemma sectorAt_bounds {η c : ℝ} (hη : 0 < η) (hηs : η ≤ 1 / 10)
    (hc : |c| + (1 + η) * (η ^ 2 / 100) ≤ √(η / 4)) :
    c - (1 + η) * (η ^ 2 / 100) < (sectorAt η c).lo ∧
      (sectorAt η c).hi < c + (1 + η) * (η ^ 2 / 100) ∧
      (sectorAt η c).lo + (sectorAt η c).hi = 2 * c := by
  obtain ⟨hr0, hrR, _⟩ := radiusAt_spec hη hηs hc
  rw [sectorAt_eq hη hηs hc]
  refine ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; ring⟩

/-- Construct an `OAI.NumberTheory.Beal.Angle` centered at slope `c`, with exact mass `η^2 / 100`
and children centered at `c - η / 8` and `c + η / 8`. -/
def angleAt {η c : ℝ} (hη : 0 < η) (hηs : η ≤ 1 / 10)
    (hc : |c| + η / 8 + (1 + η) * (η ^ 2 / 100) ≤ √(η / 4)) :
    OAI.NumberTheory.Beal.Angle :=
  have hR_pos : 0 < (1 + η) * (η ^ 2 / 100) := by positivity
  have hR' : (1 + η) * (η ^ 2 / 100) ≤ η ^ 2 / 50 := by nlinarith [sq_nonneg η]
  have hR24 : (1 + η) * (η ^ 2 / 100) ≤ η / 24 := by nlinarith [sq_nonneg η]
  have hsqrt_le : √(η / 4) ≤ 1 / 2 := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith
  have hcm : |c| + (1 + η) * (η ^ 2 / 100) ≤ √(η / 4) := by linarith
  have hcl : |c - η / 8| + (1 + η) * (η ^ 2 / 100) ≤ √(η / 4) := by
    have htri : |c - η / 8| ≤ |c| + η / 8 := by
      calc |c - η / 8| = |c + -(η / 8)| := by ring_nf
        _ ≤ |c| + |-(η / 8)| := abs_add_le _ _
        _ = |c| + η / 8 := by rw [abs_neg, abs_of_pos (div_pos hη (by norm_num))]
    linarith
  have hcr : |c + η / 8| + (1 + η) * (η ^ 2 / 100) ≤ √(η / 4) := by
    have htri : |c + η / 8| ≤ |c| + η / 8 := by
      calc |c + η / 8| ≤ |c| + |η / 8| := abs_add_le _ _
        _ = |c| + η / 8 := by rw [abs_of_pos (div_pos hη (by norm_num))]
    linarith
  have hm := sectorAt_bounds hη hηs hcm
  have hl := sectorAt_bounds hη hηs hcl
  have hr := sectorAt_bounds hη hηs hcr
  let R : ℝ := (1 + η) * (η ^ 2 / 100)
  have hR_pos' : (0 : ℝ) < R := hR_pos
  { η := η
    pos := hη
    small := hηs
    ω := η ^ 2 / 100
    omega_eq := rfl
    all := ⟨-1, 1, by norm_num⟩
    left := sectorAt η (c - η / 8)
    right := sectorAt η (c + η / 8)
    mid := sectorAt η c
    wide := ⟨c - R, c + R, by linarith⟩
    left_le := by
      rw [Sector.le_iff]
      have h1 := neg_abs_le c
      have h2 := le_abs_self c
      constructor <;> dsimp <;> linarith
    right_le := by
      rw [Sector.le_iff]
      have h1 := neg_abs_le c
      have h2 := le_abs_self c
      constructor <;> dsimp <;> linarith
    mid_le_wide := by
      rw [Sector.le_iff]
      constructor <;> dsimp [R] <;> linarith
    wide_le := by
      rw [Sector.le_iff]
      have h1 := neg_abs_le c
      have h2 := le_abs_self c
      constructor <;> dsimp [R] <;> linarith
    all_lo := le_rfl
    all_hi := le_rfl
    left_lt_wide := by dsimp [R]; linarith
    wide_lt_right := by dsimp [R]; linarith
    mass_left := sectorAt_mass hη hηs hcl
    mass_right := sectorAt_mass hη hηs hcr
    mass_mid := sectorAt_mass hη hηs hcm
    mass_wide_le := by
      let W : Sector := ⟨c - R, c + R, by linarith⟩
      obtain ⟨s, -, hsm⟩ := W.mass_mvt
      change W.mass ≤ R
      rw [hsm]
      have hsub : W.hi - W.lo = 2 * R := by dsimp [W]; ring
      rw [hsub, show 2 * R / (2 * √(1 + s ^ 2) ^ 3) = R / √(1 + s ^ 2) ^ 3 by field_simp]
      exact div_le_self hR_pos'.le (one_le_pow₀ (Real.one_le_sqrt.mpr (by nlinarith)))
    mean_lo := by
      dsimp [R]
      linarith [hl.1, hr.1]
    mean_hi := by
      dsimp [R]
      linarith [hl.2.1, hr.2.1]
    radii_wide := fun hx hy hz =>
      share_shifted hη hR24 hR' (hl.1.le.trans hx.1) (hx.2.trans hl.2.1.le)
        (hr.1.le.trans hy.1) (hy.2.trans hr.2.1.le) hz.1 hz.2 }

/-- Nested equal-mass `OAI.NumberTheory.Beal.Angle` geometry on every internal node of a
`GateTree`, indexed by its root output sector (`§7.2` L8919–8946). -/
inductive TreeAngle : GateTree → ℝ → Sector → Type
  | leaf {η : ℝ} (hη : 0 < η) (hηs : η ≤ 1 / 10) (sec : Sector)
      (hsec : sec ≤ ⟨-1, 1, by norm_num⟩) (hmass : sec.mass = η ^ 2 / 100) :
      TreeAngle .leaf η sec
  | node {l r : GateTree} {η : ℝ} (angle : OAI.NumberTheory.Beal.Angle) (hη : angle.η = η)
      (left : TreeAngle l η angle.left) (right : TreeAngle r η angle.right)
      (hall : angle.all = ⟨-1, 1, by norm_num⟩) :
      TreeAngle (.node l r) η angle.mid

namespace TreeAngle

lemma η_pos : {t : GateTree} → {η : ℝ} → {sec : Sector} → TreeAngle t η sec → 0 < η
  | .leaf, _, _, .leaf hη _ _ _ _ => hη
  | .node _ _, _, _, .node a hη _ _ _ => hη ▸ a.pos

lemma η_small : {t : GateTree} → {η : ℝ} → {sec : Sector} → TreeAngle t η sec → η ≤ 1 / 10
  | .leaf, _, _, .leaf _ hηs _ _ _ => hηs
  | .node _ _, _, _, .node a hη _ _ _ => hη ▸ a.small

/-- Common ambient sector `[-1, 1]`. -/
def allSec : Sector := ⟨-1, 1, by norm_num⟩

/-- Common sector mass `ω = η^2 / 100`. -/
def ω (η : ℝ) : ℝ := η ^ 2 / 100

lemma ω_pos {η : ℝ} (hη : 0 < η) : 0 < ω η := by unfold ω; positivity

lemma sec_le_all : {t : GateTree} → {η : ℝ} → {sec : Sector} → TreeAngle t η sec → sec ≤ allSec
  | .leaf, _, _, .leaf _ _ _ h _ => h
  | .node _ _, _, _, .node a _ _ _ hall => by
    rw [allSec, ← hall]
    exact a.mid_le

lemma sec_mass : {t : GateTree} → {η : ℝ} → {sec : Sector} → TreeAngle t η sec → sec.mass = ω η
  | .leaf, _, _, .leaf _ _ _ _ hm => hm
  | .node _ _, _, _, .node a hη _ _ _ => by
    rw [a.mass_mid, a.omega_eq, hη, ω]

/-- Leaf sector along path `p`. -/
def leafSec : {t : GateTree} → {η : ℝ} → {sec : Sector} → TreeAngle t η sec → LeafPath t → Sector
  | .leaf, _, s, .leaf _ _ _ _ _, .here => s
  | .node _ _, _, _, .node _ _ tl _ _, .left p => tl.leafSec p
  | .node _ _, _, _, .node _ _ _ tr _, .right p => tr.leafSec p

lemma leafSec_le_all :
    {t : GateTree} → {η : ℝ} → {sec : Sector} → (ta : TreeAngle t η sec) → (p : LeafPath t) →
      ta.leafSec p ≤ allSec
  | .leaf, _, _, ta@(.leaf _ _ _ _ _), .here => ta.sec_le_all
  | .node _ _, _, _, .node _ _ tl _ _, .left p => tl.leafSec_le_all p
  | .node _ _, _, _, .node _ _ _ tr _, .right p => tr.leafSec_le_all p

lemma leafSec_mass :
    {t : GateTree} → {η : ℝ} → {sec : Sector} → (ta : TreeAngle t η sec) → (p : LeafPath t) →
      (ta.leafSec p).mass = ω η
  | .leaf, _, _, ta@(.leaf _ _ _ _ _), .here => ta.sec_mass
  | .node _ _, _, _, .node _ _ tl _ _, .left p => tl.leafSec_mass p
  | .node _ _, _, _, .node _ _ _ tr _, .right p => tr.leafSec_mass p

/-- Build a `TreeAngle t η (sectorAt η c)`, assuming all descendant centers stay within `√(η / 4)`. -/
def mkCentered : (t : GateTree) → {η : ℝ} → (hη : 0 < η) → (hηs : η ≤ 1 / 10) →
    (c : ℝ) → (|c| + (t.height : ℝ) * (η / 8) + (1 + η) * (η ^ 2 / 100) ≤ √(η / 4)) →
    TreeAngle t η (sectorAt η c)
  | .leaf, η, hη, hηs, c, hc =>
    have hc' : |c| + (1 + η) * (η ^ 2 / 100) ≤ √(η / 4) := by
      simpa [GateTree.height] using hc
    have hsqrt_le : √(η / 4) ≤ 1 / 2 := by
      rw [Real.sqrt_le_iff]; constructor <;> linarith
    have hb := sectorAt_bounds hη hηs hc'
    TreeAngle.leaf hη hηs (sectorAt η c)
      (by
        rw [Sector.le_iff]
        have h1 := neg_abs_le c
        have h2 := le_abs_self c
        constructor <;> dsimp <;> linarith)
      (sectorAt_mass hη hηs hc')
  | .node l r, η, hη, hηs, c, hc =>
    have hhl : (l.height : ℝ) + 1 ≤ ((GateTree.node l r).height : ℝ) := by
      simp [GateTree.height]
    have hhr : (r.height : ℝ) + 1 ≤ ((GateTree.node l r).height : ℝ) := by
      simp [GateTree.height]
    have hca : |c| + η / 8 + (1 + η) * (η ^ 2 / 100) ≤ √(η / 4) := by
      have hge1 : (1 : ℝ) ≤ ((GateTree.node l r).height : ℝ) := by
        simp [GateTree.height]
      nlinarith
    have hcl : |c - η / 8| + (l.height : ℝ) * (η / 8) + (1 + η) * (η ^ 2 / 100) ≤ √(η / 4) := by
      have htri : |c - η / 8| ≤ |c| + η / 8 := by
        calc |c - η / 8| = |c + -(η / 8)| := by ring_nf
          _ ≤ |c| + |-(η / 8)| := abs_add_le _ _
          _ = |c| + η / 8 := by rw [abs_neg, abs_of_pos (div_pos hη (by norm_num))]
      nlinarith
    have hcr : |c + η / 8| + (r.height : ℝ) * (η / 8) + (1 + η) * (η ^ 2 / 100) ≤ √(η / 4) := by
      have htri : |c + η / 8| ≤ |c| + η / 8 := by
        calc |c + η / 8| ≤ |c| + |η / 8| := abs_add_le _ _
          _ = |c| + η / 8 := by rw [abs_of_pos (div_pos hη (by norm_num))]
      nlinarith
    TreeAngle.node (angleAt hη hηs hca) rfl
      (mkCentered l hη hηs (c - η / 8) hcl)
      (mkCentered r hη hηs (c + η / 8) hcr) rfl

/-- Construct a root-centered `TreeAngle t η (sectorAt η 0)` for any `0 < η` satisfying
`16 * (t.height + 2)^2 * η ≤ 1`. -/
def ofSmall (t : GateTree) {η : ℝ} (hη : 0 < η)
    (hsmall : 16 * ((t.height : ℝ) + 2) ^ 2 * η ≤ 1) : TreeAngle t η (sectorAt η 0) :=
  have h0 : (0 : ℝ) ≤ (t.height : ℝ) := Nat.cast_nonneg _
  have hηs : η ≤ 1 / 10 := by
    have hge : (4 : ℝ) ≤ ((t.height : ℝ) + 2) ^ 2 := by nlinarith
    nlinarith
  have hc : |(0 : ℝ)| + (t.height : ℝ) * (η / 8) + (1 + η) * (η ^ 2 / 100) ≤ √(η / 4) := by
    rw [abs_zero, zero_add]
    have hR : (1 + η) * (η ^ 2 / 100) ≤ η / 4 := by nlinarith
    have h1 : (t.height : ℝ) * (η / 8) + (1 + η) * (η ^ 2 / 100) ≤ ((t.height : ℝ) + 2) * (η / 8) := by
      linarith
    refine h1.trans ?_
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith
  mkCentered t hη hηs 0 hc

end TreeAngle

/-- Enlarge a band `D` by `ε ≥ 0` in log-frequency at both endpoints: `[e^{-ε} lo, e^{ε} hi]`. -/
def enlargeBand (ε : ℝ) (hε : 0 ≤ ε) (D : Band) : Band where
  lo := Real.exp (-ε) * D.lo
  hi := Real.exp ε * D.hi
  pos := mul_pos (Real.exp_pos _) D.pos
  lt := by
    have h1 : Real.exp (-ε) ≤ Real.exp ε := Real.exp_le_exp.mpr (by linarith)
    exact mul_lt_mul' h1 D.lt D.pos.le (Real.exp_pos _)

lemma enlargeBand_len (ε : ℝ) (hε : 0 ≤ ε) (D : Band) :
    (enlargeBand ε hε D).len = D.len + 2 * ε := by
  unfold enlargeBand Band.len
  dsimp only
  rw [mul_div_mul_comm, Real.log_mul (div_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
    (div_pos D.hi_pos D.pos).ne', ← Real.exp_sub, Real.log_exp]
  ring

/-- Iterated share-expanded band `leafBand η d D = [((1-η)/2)^d lo, ((1+η)/2)^d hi]`. -/
def leafBand {η : ℝ} (hη : 0 < η) (hη1 : η < 1) (d : ℕ) (D : Band) : Band where
  lo := ((1 - η) / 2) ^ d * D.lo
  hi := ((1 + η) / 2) ^ d * D.hi
  pos := mul_pos (pow_pos (by linarith) d) D.pos
  lt := by
    have hle : ((1 - η) / 2) ^ d ≤ ((1 + η) / 2) ^ d :=
      pow_le_pow_left₀ (by linarith) (by linarith) d
    exact mul_lt_mul' hle D.lt D.pos.le (pow_pos (by linarith) d)

lemma leafBand_zero {η : ℝ} (hη : 0 < η) (hη1 : η < 1) (D : Band) :
    leafBand hη hη1 0 D = D := by
  ext <;> simp [leafBand]

lemma leafBand_succ {η : ℝ} (hη : 0 < η) (hη1 : η < 1) (d : ℕ) (D : Band)
    (a : OAI.NumberTheory.Beal.Angle) (ha : a.η = η) :
    leafBand hη hη1 (d + 1) D = a.leaf (leafBand hη hη1 d D) := by
  ext <;> simp [leafBand, Angle.leaf, ha, pow_succ', mul_assoc]

lemma leafBand_le_enlarge {η : ℝ} (hη : 0 < η) (hηs : η ≤ 1 / 10)
    (d : ℕ) (D : Band) {ε : ℝ} (hε : 2 * (d : ℝ) * η ≤ ε) :
    leafBand hη (by linarith) d D ≤
      enlargeBand ε (le_trans (by positivity) hε) (D.scale ((1 / 2 : ℝ) ^ d) (by positivity)) := by
  rw [Band.le_iff]
  have h1 : Real.exp (-2 * η) ≤ 1 - η := by
    have h := Real.add_one_le_exp (2 * η)
    have hpos : 0 < Real.exp (2 * η) := Real.exp_pos _
    rw [show -2 * η = -(2 * η) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀ hpos]
    have h3 : 1 ≤ (1 + 2 * η) * (1 - η) := by nlinarith
    have h4 : (1 + 2 * η) * (1 - η) ≤ (1 - η) * Real.exp (2 * η) := by
      rw [mul_comm (1 - η)]
      exact mul_le_mul_of_nonneg_right (by linarith : 1 + 2 * η ≤ Real.exp (2 * η))
        (by linarith : 0 ≤ 1 - η)
    exact h3.trans h4
  have h2 : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  constructor
  · change Real.exp (-ε) * ((1 / 2 : ℝ) ^ d * D.lo) ≤ ((1 - η) / 2) ^ d * D.lo
    rw [show ((1 - η) / 2) ^ d = (1 - η) ^ d * (1 / 2 : ℝ) ^ d by rw [← mul_pow]; congr 1; ring]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ D.pos.le
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc Real.exp (-ε) ≤ Real.exp (-(2 * (d : ℝ) * η)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp ((d : ℝ) * (-2 * η)) := by congr 1; ring
      _ = (Real.exp (-2 * η)) ^ d := by rw [Real.exp_nat_mul]
      _ ≤ (1 - η) ^ d := pow_le_pow_left₀ (Real.exp_pos _).le h1 d
  · change ((1 + η) / 2) ^ d * D.hi ≤ Real.exp ε * ((1 / 2 : ℝ) ^ d * D.hi)
    rw [show ((1 + η) / 2) ^ d = (1 + η) ^ d * (1 / 2 : ℝ) ^ d by rw [← mul_pow]; congr 1; ring]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ D.hi_pos.le
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (1 + η) ^ d ≤ (Real.exp η) ^ d := pow_le_pow_left₀ (by linarith) h2 d
      _ = Real.exp ((d : ℝ) * η) := (Real.exp_nat_mul η d).symm
      _ ≤ Real.exp ε := Real.exp_le_exp.mpr (by nlinarith)

end TreeGeometry

/-! ## Section 4 · Tree Alphabets (`lem:C1-abc`, `eq. C1:digits`, `eq. C1:quotient`) -/

section TreeAlphabets

/-! ### Twisted batch ring `ℬ = 𝓞_K[T] / (T^q - δ)` -/

/-- Coefficient-vector model of the twisted batch ring `ℬ = 𝓞_K[T] / (T^q - δ)`. -/
@[ext]
structure BatchRing (K : Type) [Field K] (q : ℕ) (δ : 𝓞 K) where
  coeff : Fin q → 𝓞 K

namespace BatchRing

variable {K : Type} [Field K] {q : ℕ} {δ : 𝓞 K}

/-- Twist factor for cyclic multiplication modulo `T^q - δ`. -/
def twist (q : ℕ) (δ : 𝓞 K) (k i j : Fin q) : 𝓞 K :=
  if i.val + j.val = k.val then 1 else if i.val + j.val = k.val + q then δ else 0

lemma twist_eq_mod (q : ℕ) (δ : 𝓞 K) (k i j : Fin q) :
    twist q δ k i j =
      if (i.val + j.val) % q = k.val then δ ^ ((i.val + j.val) / q) else 0 := by
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  unfold twist
  by_cases hlt : i.val + j.val < q
  · have hdiv : (i.val + j.val) / q = 0 := Nat.div_eq_of_lt hlt
    have hmod : (i.val + j.val) % q = i.val + j.val := Nat.mod_eq_of_lt hlt
    have hne : i.val + j.val ≠ k.val + q := by omega
    rw [hdiv, hmod, pow_zero]
    split_ifs <;> simp_all
  · push Not at hlt
    have hdiv : (i.val + j.val) / q = 1 := by
      have hsub : i.val + j.val - q < q := by omega
      have hq : 0 < q := by omega
      rw [Nat.div_eq_sub_div hq hlt, Nat.div_eq_of_lt hsub]
    have hmod : (i.val + j.val) % q = i.val + j.val - q := by
      rw [Nat.mod_eq_sub_mod hlt, Nat.mod_eq_of_lt (by omega)]
    have hne : i.val + j.val ≠ k.val := by omega
    have heq : i.val + j.val - q = k.val ↔ i.val + j.val = k.val + q := by omega
    rw [hdiv, hmod, pow_one, ite_eq_right hne]
    by_cases h : i.val + j.val = k.val + q
    · rw [ite_eq_left h, ite_eq_left (heq.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (mt heq.mp h)]

lemma twist_comm (q : ℕ) (δ : 𝓞 K) (k i j : Fin q) :
    twist q δ k i j = twist q δ k j i := by
  simp only [twist, add_comm]

private lemma div_add_mod_div {q : ℕ} (hq : 0 < q) (a b : ℕ) :
    a / q + (a % q + b) / q = (a + b) / q := by
  have h1 : q * (a / q) + a % q = a := Nat.div_add_mod a q
  have h2 : q * ((a % q + b) / q) + (a % q + b) % q = a % q + b :=
    Nat.div_add_mod (a % q + b) q
  have h3 : q * (a / q + (a % q + b) / q) + (a % q + b) % q = a + b := by
    linarith
  have hlt : (a % q + b) % q < q := Nat.mod_lt _ hq
  have h4 : q * ((a + b) / q) + (a + b) % q = a + b := Nat.div_add_mod (a + b) q
  have hmod : (a % q + b) % q = (a + b) % q := by simp [Nat.add_mod]
  rw [hmod] at h3
  have hmul : q * (a / q + (a % q + b) / q) = q * ((a + b) / q) := by omega
  exact Nat.eq_of_mul_eq_mul_left hq hmul

lemma sum_twist_left [NeZero q] (m i j l : Fin q) :
    ∑ k : Fin q, twist q δ m k l * twist q δ k i j =
      if (i.val + j.val + l.val) % q = m.val then δ ^ ((i.val + j.val + l.val) / q) else 0 := by
  have hq : 0 < q := NeZero.pos q
  let k₀ : Fin q := ⟨(i.val + j.val) % q, Nat.mod_lt _ hq⟩
  rw [Finset.sum_eq_single k₀]
  · rw [twist_eq_mod, twist_eq_mod]
    simp only [k₀, ↓reduceIte, ite_mul, zero_mul]
    have hmod : ((i.val + j.val) % q + l.val) % q = (i.val + j.val + l.val) % q := by
      simp [Nat.add_mod]
    rw [hmod]
    split_ifs
    · rw [← pow_add, add_comm, div_add_mod_div hq]
    · rfl
  · intro k _ hk
    rw [twist_eq_mod q δ k i j]
    have hne : (i.val + j.val) % q ≠ k.val := fun h => hk (Fin.ext h.symm)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma sum_twist_right [NeZero q] (m i j l : Fin q) :
    ∑ k : Fin q, twist q δ m i k * twist q δ k j l =
      if (i.val + j.val + l.val) % q = m.val then δ ^ ((i.val + j.val + l.val) / q) else 0 := by
  have h1 : ∀ k : Fin q, twist q δ m i k * twist q δ k j l =
      twist q δ m k i * twist q δ k j l := fun k => by rw [twist_comm q δ m i k]
  simp_rw [h1]
  rw [sum_twist_left]
  have ha : j.val + l.val + i.val = i.val + j.val + l.val := by omega
  rw [ha]

instance : Zero (BatchRing K q δ) := ⟨⟨0⟩⟩
instance : Add (BatchRing K q δ) := ⟨fun x y => ⟨x.coeff + y.coeff⟩⟩
instance : Neg (BatchRing K q δ) := ⟨fun x => ⟨-x.coeff⟩⟩
instance : Sub (BatchRing K q δ) := ⟨fun x y => ⟨x.coeff - y.coeff⟩⟩

instance [NeZero q] : One (BatchRing K q δ) :=
  ⟨⟨fun k => if k.val = 0 then 1 else 0⟩⟩

instance : Mul (BatchRing K q δ) :=
  ⟨fun x y => ⟨fun k => ∑ i : Fin q, ∑ j : Fin q, twist q δ k i j * (x.coeff i * y.coeff j)⟩⟩

@[simp] lemma zero_coeff (k : Fin q) : (0 : BatchRing K q δ).coeff k = 0 := rfl
@[simp] lemma add_coeff (x y : BatchRing K q δ) (k : Fin q) :
    (x + y).coeff k = x.coeff k + y.coeff k := rfl
@[simp] lemma neg_coeff (x : BatchRing K q δ) (k : Fin q) : (-x).coeff k = -x.coeff k := rfl
@[simp] lemma sub_coeff (x y : BatchRing K q δ) (k : Fin q) :
    (x - y).coeff k = x.coeff k - y.coeff k := rfl
@[simp] lemma one_coeff [NeZero q] (k : Fin q) :
    (1 : BatchRing K q δ).coeff k = if k.val = 0 then 1 else 0 := rfl
@[simp] lemma mul_coeff (x y : BatchRing K q δ) (k : Fin q) :
    (x * y).coeff k = ∑ i : Fin q, ∑ j : Fin q, twist q δ k i j * (x.coeff i * y.coeff j) := rfl

instance [NeZero q] : CommRing (BatchRing K q δ) where
  add_assoc a b c := by apply BatchRing.ext; funext k; exact add_assoc _ _ _
  zero_add a := by apply BatchRing.ext; funext k; exact zero_add _
  add_zero a := by apply BatchRing.ext; funext k; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply BatchRing.ext; funext k; exact neg_add_cancel _
  sub_eq_add_neg a b := by apply BatchRing.ext; funext k; exact sub_eq_add_neg _ _
  add_comm a b := by apply BatchRing.ext; funext k; exact add_comm _ _
  left_distrib a b c := by
    apply BatchRing.ext; funext k
    simp only [mul_coeff, add_coeff, mul_add, ← Finset.sum_add_distrib]
  right_distrib a b c := by
    apply BatchRing.ext; funext k
    simp only [mul_coeff, add_coeff, add_mul, mul_add, ← Finset.sum_add_distrib]
  zero_mul a := by apply BatchRing.ext; funext k; simp
  mul_zero a := by apply BatchRing.ext; funext k; simp
  mul_assoc a b c := by
    apply BatchRing.ext; funext m
    simp only [mul_coeff]
    have hL : (∑ k : Fin q, ∑ l : Fin q, twist q δ m k l *
        ((∑ i : Fin q, ∑ j : Fin q, twist q δ k i j * (a.coeff i * b.coeff j)) * c.coeff l)) =
        ∑ i : Fin q, ∑ j : Fin q, ∑ l : Fin q,
          (∑ k : Fin q, twist q δ m k l * twist q δ k i j) *
            (a.coeff i * b.coeff j * c.coeff l) := by
      calc (∑ k : Fin q, ∑ l : Fin q, twist q δ m k l *
              ((∑ i : Fin q, ∑ j : Fin q, twist q δ k i j * (a.coeff i * b.coeff j)) * c.coeff l))
          = ∑ k : Fin q, ∑ l : Fin q, ∑ i : Fin q, ∑ j : Fin q,
              twist q δ m k l * (twist q δ k i j * (a.coeff i * b.coeff j) * c.coeff l) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ l : Fin q, ∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin q,
              twist q δ m k l * twist q δ k i j * (a.coeff i * b.coeff j * c.coeff l) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ i : Fin q, ∑ j : Fin q, ∑ l : Fin q, ∑ k : Fin q,
              twist q δ m k l * twist q δ k i j * (a.coeff i * b.coeff j * c.coeff l) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
        _ = ∑ i : Fin q, ∑ j : Fin q, ∑ l : Fin q,
              (∑ k : Fin q, twist q δ m k l * twist q δ k i j) *
                (a.coeff i * b.coeff j * c.coeff l) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun l _ => (Finset.sum_mul ..).symm
    have hR : (∑ i : Fin q, ∑ k : Fin q, twist q δ m i k *
        (a.coeff i * (∑ j : Fin q, ∑ l : Fin q, twist q δ k j l * (b.coeff j * c.coeff l)))) =
        ∑ i : Fin q, ∑ j : Fin q, ∑ l : Fin q,
          (∑ k : Fin q, twist q δ m i k * twist q δ k j l) *
            (a.coeff i * b.coeff j * c.coeff l) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hL, hR]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by rw [sum_twist_left, sum_twist_right]
  one_mul a := by
    apply BatchRing.ext; funext k
    simp only [mul_coeff, one_coeff]
    let i₀ : Fin q := ⟨0, NeZero.pos q⟩
    rw [Finset.sum_eq_single i₀]
    · simp only [i₀, ↓reduceIte, one_mul]
      rw [Finset.sum_eq_single k]
      · simp [twist]
      · intro j _ hjk
        have hne1 : j.val ≠ k.val := fun h => hjk (Fin.ext h)
        have hne2 : j.val ≠ k.val + q := by have := j.isLt; omega
        simp [twist, hne1, hne2]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  mul_one a := by
    apply BatchRing.ext; funext k
    simp only [mul_coeff, one_coeff]
    let j₀ : Fin q := ⟨0, NeZero.pos q⟩
    rw [Finset.sum_comm, Finset.sum_eq_single j₀]
    · simp only [j₀, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single k]
      · simp [twist]
      · intro i _ hik
        have hne1 : i.val ≠ k.val := fun h => hik (Fin.ext h)
        have hne2 : i.val ≠ k.val + q := by have := i.isLt; omega
        simp [twist, hne1, hne2]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro j _ hj
      have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  mul_comm a b := by
    apply BatchRing.ext; funext k
    simp only [mul_coeff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
      rw [twist_comm, mul_comm (a.coeff i)]

/-- `BatchRing` multiplication coincides identically with `Stage.mul`. -/
lemma mul_eq_stageMul (M : Matrix (Fin q) (Fin q) (𝓞 K)) (x y : BatchRing K q δ) :
    (x * y).coeff = (Stage.mk δ M).mul x.coeff y.coeff := by
  funext k
  rw [mul_coeff, Width.mul_sum]
  rfl

/-- Scalar embedding `𝓞 K →+* BatchRing K q δ` into the constant coefficient. -/
def scalar [NeZero q] : 𝓞 K →+* BatchRing K q δ where
  toFun a := ⟨fun k => if k.val = 0 then a else 0⟩
  map_one' := rfl
  map_mul' a b := by
    apply BatchRing.ext; funext k
    simp only [mul_coeff]
    let i₀ : Fin q := ⟨0, NeZero.pos q⟩
    rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
    · simp only [i₀, ↓reduceIte, twist, Nat.zero_add]
      by_cases hk : k.val = 0
      · simp [hk]
      · have hne2 : 0 ≠ k.val + q := by have := NeZero.pos q; omega
        have hne0 : 0 ≠ k.val := Ne.symm hk
        simp [hk, hne0, hne2]
    · intro j _ hj; simp [show j.val ≠ 0 from fun h => hj (Fin.ext h)]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi; simp [show i.val ≠ 0 from fun h => hi (Fin.ext h)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  map_zero' := by apply BatchRing.ext; funext k; simp
  map_add' a b := by apply BatchRing.ext; funext k; simp only [add_coeff]; split_ifs <;> simp

lemma scalar_mul_coeff [NeZero q] (a : 𝓞 K) (x : BatchRing K q δ) (k : Fin q) :
    (scalar a * x).coeff k = a * x.coeff k := by
  simp only [mul_coeff, scalar, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  let i₀ : Fin q := ⟨0, NeZero.pos q⟩
  rw [Finset.sum_eq_single i₀]
  · simp only [i₀, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp [twist]
    · intro j _ hjk
      have hne1 : j.val ≠ k.val := fun h => hjk (Fin.ext h)
      have hne2 : j.val ≠ k.val + q := by have := j.isLt; omega
      simp [twist, hne1, hne2]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro i _ hi; simp [show i.val ≠ 0 from fun h => hi (Fin.ext h)]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The indeterminate power `T^n` in `BatchRing K q δ`. -/
def Tpow [NeZero q] (n : ℕ) : BatchRing K q δ :=
  ⟨fun k => if k.val = n % q then δ ^ (n / q) else 0⟩

lemma Tpow_zero [NeZero q] : (Tpow 0 : BatchRing K q δ) = 1 := by
  apply BatchRing.ext; funext k; simp [Tpow]

lemma Tpow_add [NeZero q] (m n : ℕ) :
    (Tpow (m + n) : BatchRing K q δ) = Tpow m * Tpow n := by
  have hq : 0 < q := NeZero.pos q
  apply BatchRing.ext; funext k
  simp only [mul_coeff, Tpow]
  let i₀ : Fin q := ⟨m % q, Nat.mod_lt _ hq⟩
  let j₀ : Fin q := ⟨n % q, Nat.mod_lt _ hq⟩
  rw [Finset.sum_eq_single i₀, Finset.sum_eq_single j₀]
  · simp only [i₀, j₀, ↓reduceIte]
    rw [twist_eq_mod]
    have hmod : (m % q + n % q) % q = (m + n) % q := by simp [Nat.add_mod]
    rw [hmod]
    by_cases hk : (m + n) % q = k.val
    · rw [ite_eq_left hk, ite_eq_left hk.symm]
      have hdiv : (m % q + n % q) / q + (m / q + n / q) = (m + n) / q := by
        have h1 := Nat.div_add_mod m q
        have h2 := Nat.div_add_mod n q
        have h3 := Nat.div_add_mod (m % q + n % q) q
        have h4 := Nat.div_add_mod (m + n) q
        rw [hmod] at h3
        have hmul : q * ((m % q + n % q) / q + (m / q + n / q)) = q * ((m + n) / q) := by
          linarith
        exact Nat.eq_of_mul_eq_mul_left hq hmul
      rw [← pow_add, ← pow_add, hdiv]
    · rw [ite_eq_right hk, ite_eq_right (Ne.symm hk), zero_mul]
  · intro j _ hj; simp [show j.val ≠ n % q from fun h => hj (Fin.ext h)]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro i _ hi; simp [show i.val ≠ m % q from fun h => hi (Fin.ext h)]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma Tpow_eq_pow [NeZero q] (n : ℕ) : (Tpow n : BatchRing K q δ) = (Tpow 1) ^ n := by
  induction n with
  | zero => simp [Tpow_zero]
  | succ n ih => rw [pow_succ, ← ih, ← Tpow_add]

lemma scalar_mul_Tpow_coeff [NeZero q] (a : 𝓞 K) (n : ℕ) (k : Fin q) :
    (scalar a * Tpow n : BatchRing K q δ).coeff k =
      if k.val = n % q then a * δ ^ (n / q) else 0 := by
  rw [scalar_mul_coeff, Tpow]
  by_cases h : k.val = n % q <;> simp [h]

/-- Additive equivalence `BatchRing K q δ ≃+ (Fin q → 𝓞 K)`. -/
def toVecEquiv : BatchRing K q δ ≃+ (Fin q → 𝓞 K) where
  toFun := BatchRing.coeff
  invFun := BatchRing.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

end BatchRing

/-! ### Local quotients `ℬ_v / (T^K)` and leading-digit injections -/

/-- Ideal exponent `expOf q K_len j` on coordinate `j` in `ℬ_v / (T^{K_len})`. -/
def expOf (q K_len : ℕ) (j : Fin q) : ℕ :=
  if j.val < K_len then (K_len - 1 - j.val) / q + 1 else 0

lemma expOf_le_iff {q : ℕ} [NeZero q] (K_len n : ℕ) (j : Fin q) :
    expOf q K_len j ≤ n ↔ K_len ≤ q * n + j.val := by
  have hq : 0 < q := NeZero.pos q
  unfold expOf
  by_cases hlt : j.val < K_len
  · rw [ite_eq_left hlt]
    constructor
    · intro h
      have h1 : (K_len - 1 - j.val) / q < n := by omega
      have h2 : K_len - 1 - j.val < n * q := (Nat.div_lt_iff_lt_mul hq).mp h1
      have h3 : n * q = q * n := mul_comm n q
      omega
    · intro h
      have h1 : K_len - 1 - j.val < n * q := by
        have h3 : n * q = q * n := mul_comm n q
        omega
      have h2 : (K_len - 1 - j.val) / q < n := (Nat.div_lt_iff_lt_mul hq).mpr h1
      omega
  · rw [ite_eq_right hlt]
    constructor <;> intro _ <;> omega

lemma expOf_succ {q : ℕ} [NeZero q] (K_len : ℕ) (j : Fin q) :
    expOf q (K_len + 1) j = expOf q K_len j + if j.val = K_len % q then 1 else 0 := by
  have hq : 0 < q := NeZero.pos q
  have hj := j.isLt
  apply le_antisymm
  · rw [expOf_le_iff]
    have h0 : K_len ≤ q * expOf q K_len j + j.val := (expOf_le_iff K_len _ j).mp le_rfl
    split_ifs with hmod
    · nlinarith
    · by_contra! hlt
      have heq : K_len = q * expOf q K_len j + j.val := by nlinarith
      have : K_len % q = j.val := by
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      exact hmod this.symm
  · by_cases hmod : j.val = K_len % q
    · rw [ite_eq_left hmod]
      by_contra! hlt
      have hle : expOf q (K_len + 1) j ≤ expOf q K_len j := by omega
      have h1 : K_len + 1 ≤ q * expOf q K_len j + j.val :=
        (expOf_le_iff (K_len + 1) _ j).mp hle
      have h2 : expOf q K_len j ≠ 0 → ¬ (K_len ≤ q * (expOf q K_len j - 1) + j.val) := by
        intro hne hle'
        have := (expOf_le_iff K_len (expOf q K_len j - 1) j).mpr hle'
        omega
      by_cases hz : expOf q K_len j = 0
      · rw [hz, mul_zero, zero_add] at h1
        have h0 : K_len ≤ j.val := by omega
        have : K_len % q = K_len := Nat.mod_eq_of_lt (by omega)
        omega
      · have hlt2 : q * (expOf q K_len j - 1) + j.val < K_len := by
          have := h2 hz; omega
        have hlt3 : K_len < q * expOf q K_len j + j.val := by omega
        have hkt : K_len = q * (K_len / q) + j.val := by
          rw [hmod]; exact (Nat.div_add_mod K_len q).symm
        have h_t1 : expOf q K_len j - 1 < K_len / q := by nlinarith
        have h_t2 : K_len / q < expOf q K_len j := by nlinarith
        omega
    · rw [ite_eq_right hmod, add_zero]
      rw [expOf_le_iff]
      have h1 : K_len + 1 ≤ q * expOf q (K_len + 1) j + j.val :=
        (expOf_le_iff (K_len + 1) _ j).mp le_rfl
      omega

lemma sum_expOf {q : ℕ} [NeZero q] (K_len : ℕ) :
    ∑ j : Fin q, expOf q K_len j = K_len := by
  induction K_len with
  | zero => simp [expOf]
  | succ k ih =>
    simp_rw [expOf_succ]
    rw [Finset.sum_add_distrib, ih]
    let j₀ : Fin q := ⟨k % q, Nat.mod_lt _ (NeZero.pos q)⟩
    have h1 : (∑ j : Fin q, if j.val = k % q then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single j₀]
      · simp [j₀]
      · intro j _ hj; simp [show j.val ≠ k % q from fun h => hj (Fin.ext h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1]

lemma expOf_mul_q {q : ℕ} [NeZero q] (m : ℕ) (j : Fin q) :
    expOf q (m * q) j = m := by
  have hq : 0 < q := NeZero.pos q
  have hj := j.isLt
  apply le_antisymm
  · rw [expOf_le_iff]; nlinarith
  · by_contra! hlt
    have h1 : m * q ≤ q * expOf q (m * q) j + j.val :=
      (expOf_le_iff (m * q) _ j).mp le_rfl
    have : expOf q (m * q) j + 1 ≤ m := by omega
    nlinarith

lemma expOf_of_le_q {q K_len : ℕ} (hK : K_len ≤ q) (j : Fin q) :
    expOf q K_len j = if j.val < K_len then 1 else 0 := by
  unfold expOf
  by_cases hlt : j.val < K_len
  · rw [ite_eq_left hlt, ite_eq_left hlt, Nat.div_eq_of_lt (by omega)]
  · rw [ite_eq_right hlt, ite_eq_right hlt]

section BatchQuotSec

variable {K : Type} [Field K] [NumberField K]

/-- The ideal `(T^{K_len})` in `BatchRing K q δ` at a finite place `v` with `δ ∈ v.asIdeal`. -/
def idealT (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K} (hδ : δ ∈ v.asIdeal) (K_len : ℕ) :
    Ideal (BatchRing K q δ) where
  carrier := {x | ∀ j : Fin q, x.coeff j ∈ v.asIdeal ^ expOf q K_len j}
  add_mem' {a b} ha hb j := Ideal.add_mem _ (ha j) (hb j)
  zero_mem' j := Ideal.zero_mem _
  smul_mem' r {x} hx k := by
    change (r * x).coeff k ∈ v.asIdeal ^ expOf q K_len k
    rw [BatchRing.mul_coeff]
    refine Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ => ?_
    rw [BatchRing.twist_eq_mod]
    split_ifs with hmod
    · have hpow : expOf q K_len k ≤ (i.val + j.val) / q + expOf q K_len j := by
        rw [expOf_le_iff]
        have hq : 0 < q := NeZero.pos q
        have hdiv : q * ((i.val + j.val) / q) + k.val = i.val + j.val := by
          rw [← hmod]; exact Nat.div_add_mod _ _
        have hxj : K_len ≤ q * expOf q K_len j + j.val :=
          (expOf_le_iff K_len _ j).mp le_rfl
        nlinarith
      refine Ideal.pow_le_pow_right hpow ?_
      rw [pow_add]
      have h1 : δ ^ ((i.val + j.val) / q) ∈ v.asIdeal ^ ((i.val + j.val) / q) :=
        Ideal.pow_mem_pow hδ _
      have h2 : r.coeff i * x.coeff j ∈ v.asIdeal ^ expOf q K_len j :=
        Ideal.mul_mem_left _ _ (hx j)
      exact Ideal.mul_mem_mul h1 h2
    · rw [zero_mul]; exact Ideal.zero_mem _

/-- Local quotient ring `ℬ_v / (T^{K_len})`. -/
abbrev BatchQuot (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K} (hδ : δ ∈ v.asIdeal)
    (K_len : ℕ) : Type :=
  BatchRing K q δ ⧸ idealT v q hδ K_len

/-- Canonical reduction ring homomorphism `BatchRing K q δ →+* BatchQuot v q hδ K_len`. -/
def batchQuotMk (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K} (hδ : δ ∈ v.asIdeal)
    (K_len : ℕ) : BatchRing K q δ →+* BatchQuot v q hδ K_len :=
  Ideal.Quotient.mk (idealT v q hδ K_len)

/-- Additive isomorphism `BatchQuot v q hδ K_len ≃+ ∀ j : Fin q, 𝓞 K ⧸ v.asIdeal ^ expOf q K_len j`. -/
def batchQuotAddEquiv (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K} (hδ : δ ∈ v.asIdeal)
    (K_len : ℕ) :
    BatchQuot v q hδ K_len ≃+ (∀ j : Fin q, 𝓞 K ⧸ v.asIdeal ^ expOf q K_len j) := by
  let φ : BatchRing K q δ →+ (∀ j : Fin q, 𝓞 K ⧸ v.asIdeal ^ expOf q K_len j) :=
    { toFun := fun x j => Ideal.Quotient.mk _ (x.coeff j)
      map_zero' := by funext j; simp
      map_add' := fun x y => by funext j; simp }
  have hsurj : Function.Surjective φ := by
    intro f
    refine ⟨⟨fun j => (Ideal.Quotient.mk_surjective (f j)).choose⟩, ?_⟩
    funext j
    exact (Ideal.Quotient.mk_surjective (f j)).choose_spec
  have hker : φ.ker = (idealT v q hδ K_len).toAddSubgroup := by
    ext x
    rw [AddMonoidHom.mem_ker, funext_iff]
    simp only [Pi.zero_apply, Submodule.mem_toAddSubgroup]
    change (∀ j : Fin q, Ideal.Quotient.mk (v.asIdeal ^ expOf q K_len j) (x.coeff j) = 0) ↔
      ∀ j : Fin q, x.coeff j ∈ v.asIdeal ^ expOf q K_len j
    simp only [Ideal.Quotient.eq_zero_iff_mem]
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

instance finite_batchQuot (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K}
    (hδ : δ ∈ v.asIdeal) (K_len : ℕ) : Finite (BatchQuot v q hδ K_len) := by
  have : ∀ j : Fin q, Finite (𝓞 K ⧸ v.asIdeal ^ expOf q K_len j) := fun j =>
    Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ v.ne_bot)
  exact Finite.of_equiv _ (batchQuotAddEquiv v q hδ K_len).toEquiv.symm

/-- Exact cardinality `|ℬ_v / (T^{K_len})| = |k_v|^{K_len}`. -/
theorem card_batchQuot (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K}
    (hδ : δ ∈ v.asIdeal) (K_len : ℕ) :
    Nat.card (BatchQuot v q hδ K_len) = (Fintype.card (Res v)) ^ K_len := by
  have : ∀ j : Fin q, Finite (𝓞 K ⧸ v.asIdeal ^ expOf q K_len j) := fun j =>
    Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ v.ne_bot)
  rw [Nat.card_congr (batchQuotAddEquiv v q hδ K_len).toEquiv, Nat.card_pi]
  have hterm (j : Fin q) :
      Nat.card (𝓞 K ⧸ v.asIdeal ^ expOf q K_len j) = (Fintype.card (Res v)) ^ expOf q K_len j := by
    change Ideal.absNorm (v.asIdeal ^ expOf q K_len j) = _
    rw [map_pow, Res.card]
  simp_rw [hterm]
  rw [Finset.prod_pow_eq_pow_sum, sum_expOf]

omit [NumberField K] in
lemma batchQuotMk_Tpow_eq_zero (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K}
    (hδ : δ ∈ v.asIdeal) {K_len n : ℕ} (hn : K_len ≤ n) (a : 𝓞 K) :
    batchQuotMk v q hδ K_len (BatchRing.scalar a * BatchRing.Tpow n) = 0 := by
  rw [batchQuotMk, Ideal.Quotient.eq_zero_iff_mem]
  intro k
  rw [BatchRing.scalar_mul_Tpow_coeff]
  split_ifs with hmod
  · have hle : expOf q K_len k ≤ n / q := by
      rw [expOf_le_iff, hmod, Nat.div_add_mod]
      exact hn
    exact Ideal.pow_le_pow_right hle (Ideal.mul_mem_left _ a (Ideal.pow_mem_pow hδ _))
  · exact Ideal.zero_mem _

lemma batchQuotMk_scalar_Tpow_eq_zero_iff (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K}
    (hδ : δ ∈ v.asIdeal) (hδv : v.intValuation δ = WithZero.exp (-1)) (j : ℕ) (a : 𝓞 K) :
    batchQuotMk v q hδ (j + 1) (BatchRing.scalar a * BatchRing.Tpow j) = 0 ↔ Res.red v a = 0 := by
  rw [batchQuotMk, Ideal.Quotient.eq_zero_iff_mem, Res.red_eq_zero]
  have hq : 0 < q := NeZero.pos q
  let k₀ : Fin q := ⟨j % q, Nat.mod_lt _ hq⟩
  have hexp : expOf q (j + 1) k₀ = j / q + 1 := by
    apply le_antisymm
    · rw [expOf_le_iff]; dsimp [k₀]; have := Nat.div_add_mod j q; nlinarith
    · by_contra! hlt
      have h1 : j + 1 ≤ q * expOf q (j + 1) k₀ + k₀.val :=
        (expOf_le_iff (j + 1) _ k₀).mp le_rfl
      have h2 : q * (j / q) + j % q = j := Nat.div_add_mod j q
      have h3 : expOf q (j + 1) k₀ ≤ j / q := by omega
      dsimp [k₀] at h1
      nlinarith
  constructor
  · intro h
    have hk₀ := h k₀
    rw [BatchRing.scalar_mul_Tpow_coeff, ite_eq_left rfl, hexp] at hk₀
    rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem, map_mul, map_pow, hδv] at hk₀
    have hpow : (WithZero.exp (-1 : ℤ)) ^ (j / q) = WithZero.exp (-((j / q : ℕ) : ℤ)) := by
      rw [← WithZero.exp_nsmul]; simp only [smul_neg, nsmul_eq_mul, mul_one]
    rw [hpow, Nat.cast_add, Nat.cast_one, neg_add, WithZero.exp_add, mul_comm,
      mul_le_mul_iff_right₀ WithZero.exp_pos] at hk₀
    have hmem1 := (IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem v a 1).mp
      (by simpa using hk₀)
    simpa using hmem1
  · intro ha k
    rw [BatchRing.scalar_mul_Tpow_coeff]
    split_ifs with hmod
    · have hk : k = k₀ := Fin.ext hmod
      subst hk
      rw [hexp, pow_succ, mul_comm a]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hδ _) ha
    · exact Ideal.zero_mem _

/-- Additive leading-digit injection `k_v →+ ℬ_v / (T^{j+1})`, sending `x ↦ T^j · x̃`. -/
def insertTopDigit (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K}
    (hδ : δ ∈ v.asIdeal) (hδv : v.intValuation δ = WithZero.exp (-1)) (j : ℕ) :
    Res v →+ BatchQuot v q hδ (j + 1) :=
  (Res.red v).toAddMonoidHom.liftOfSurjective (Res.red_surjective v)
    ⟨{ toFun := fun a => batchQuotMk v q hδ (j + 1) (BatchRing.scalar a * BatchRing.Tpow j)
       map_zero' := by simp
       map_add' := fun a b => by simp [add_mul] },
     fun a ha => (batchQuotMk_scalar_Tpow_eq_zero_iff v q hδ hδv j a).mpr ha⟩

lemma insertTopDigit_red (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K}
    (hδ : δ ∈ v.asIdeal) (hδv : v.intValuation δ = WithZero.exp (-1)) (j : ℕ) (a : 𝓞 K) :
    insertTopDigit v q hδ hδv j (Res.red v a) =
      batchQuotMk v q hδ (j + 1) (BatchRing.scalar a * BatchRing.Tpow j) :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

theorem insertTopDigit_injective (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K}
    (hδ : δ ∈ v.asIdeal) (hδv : v.intValuation δ = WithZero.exp (-1)) (j : ℕ) :
    Function.Injective (insertTopDigit v q hδ hδv j) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨a, rfl⟩ := Res.red_surjective v y
  rw [insertTopDigit_red] at hy
  exact (batchQuotMk_scalar_Tpow_eq_zero_iff v q hδ hδv j a).mp hy

/-- Residue-field representative `repOf v : Res v → 𝓞 K` with `repOf v 0 = 0`. -/
def repOf (v : FinPlace K) (y : Res v) : 𝓞 K :=
  if y = 0 then 0 else (Res.red_surjective v y).choose

lemma red_repOf (v : FinPlace K) (y : Res v) : Res.red v (repOf v y) = y := by
  unfold repOf
  split_ifs with h
  · simp [h]
  · exact (Res.red_surjective v y).choose_spec

lemma repOf_zero (v : FinPlace K) : repOf v 0 = 0 := by simp [repOf]

/-- Unique `T`-adic digit decomposition in `BatchRing K q δ` modulo `idealT v q hδ K_len`. -/
theorem exists_digit_decomp (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K}
    (hδ : δ ∈ v.asIdeal) (hδv : v.intValuation δ = WithZero.exp (-1))
    (K_len : ℕ) (x : BatchRing K q δ) :
    ∃! d : Fin K_len → Res v,
      x - ∑ i : Fin K_len, BatchRing.scalar (repOf v (d i)) * BatchRing.Tpow i.val ∈
        idealT v q hδ K_len := by
  -- Prove existence by induction on `K_len`, and uniqueness by injectivity of `insertTopDigit`.
  have hex : ∀ m : ℕ, ∃ d : Fin m → Res v,
      x - ∑ i : Fin m, BatchRing.scalar (repOf v (d i)) * BatchRing.Tpow i.val ∈
        idealT v q hδ m := by
    intro m
    induction m with
    | zero =>
      refine ⟨Fin.elim0, fun k => ?_⟩
      simp [expOf]
    | succ m ih =>
      obtain ⟨d, hd⟩ := ih
      let r : BatchRing K q δ :=
        x - ∑ i : Fin m, BatchRing.scalar (repOf v (d i)) * BatchRing.Tpow i.val
      have hq : 0 < q := NeZero.pos q
      let k₀ : Fin q := ⟨m % q, Nat.mod_lt _ hq⟩
      -- `r.coeff k₀ ∈ v.asIdeal ^ (m / q)` so `r.coeff k₀ / δ^(m/q)` is integral at `v`.
      have hrk₀ : r.coeff k₀ ∈ v.asIdeal ^ (m / q) := by
        have h1 := hd k₀
        have hexp : expOf q m k₀ = m / q := by
          apply le_antisymm
          · rw [expOf_le_iff]; dsimp [k₀]; rw [Nat.div_add_mod]
          · by_contra! hlt
            have h2 : m ≤ q * expOf q m k₀ + k₀.val := (expOf_le_iff m _ k₀).mp le_rfl
            have h3 : q * (m / q) + m % q = m := Nat.div_add_mod m q
            dsimp [k₀] at h2; nlinarith
        rwa [hexp] at h1
      -- Find `a : 𝓞 K` such that `r.coeff k₀ - a * δ^(m/q) ∈ v.asIdeal ^ (m/q + 1)`.
      have htop : ∃ y : Res v,
          r.coeff k₀ - repOf v y * δ ^ (m / q) ∈ v.asIdeal ^ (m / q + 1) := by
        -- Consider the additive map `Res v →+ 𝓞 K ⧸ v^(m/q+1)` sending `red a ↦ mk (a * δ^(m/q))`.
        -- Its image equals `v^(m/q) ⧸ v^(m/q+1)` by cardinality!
        let I := v.asIdeal ^ (m / q)
        let J := v.asIdeal ^ (m / q + 1)
        have hJI : J ≤ I := Ideal.pow_le_pow_right (Nat.le_succ _)
        let Q := 𝓞 K ⧸ J
        let subI : AddSubgroup Q := (I.map (Ideal.Quotient.mk J)).toAddSubgroup
        let g : 𝓞 K →+ Q :=
          { toFun := fun a => Ideal.Quotient.mk J (a * δ ^ (m / q))
            map_zero' := by simp
            map_add' := fun a b => by simp [add_mul] }
        let φ : Res v →+ Q :=
          (Res.red v).toAddMonoidHom.liftOfSurjective (Res.red_surjective v)
            ⟨g, fun a ha => by
              change Ideal.Quotient.mk J (a * δ ^ (m / q)) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem]
              dsimp only [J]
              rw [pow_succ, mul_comm a]
              exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hδ _) ((Res.red_eq_zero v).mp ha)⟩
        have hφ_red (a : 𝓞 K) : φ (Res.red v a) = Ideal.Quotient.mk J (a * δ ^ (m / q)) :=
          AddMonoidHom.liftOfRightInverse_comp_apply ..
        have hφ_inj : Function.Injective φ := by
          rw [injective_iff_map_eq_zero]
          intro y hy
          obtain ⟨a, rfl⟩ := Res.red_surjective v y
          rw [hφ_red, Ideal.Quotient.eq_zero_iff_mem,
            ← IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem,
            map_mul, map_pow, hδv] at hy
          have hpow : (WithZero.exp (-1 : ℤ)) ^ (m / q) = WithZero.exp (-((m / q : ℕ) : ℤ)) := by
            rw [← WithZero.exp_nsmul]; simp only [smul_neg, nsmul_eq_mul, mul_one]
          rw [hpow, Nat.cast_add, Nat.cast_one, neg_add, WithZero.exp_add, mul_comm,
            mul_le_mul_iff_right₀ WithZero.exp_pos] at hy
          have hmem1 := (IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem v a 1).mp
            (by simpa using hy)
          exact (Res.red_eq_zero v).mpr (by simpa using hmem1)
        have hφ_le : φ.range ≤ subI := by
          rintro _ ⟨y, rfl⟩
          obtain ⟨a, rfl⟩ := Res.red_surjective v y
          rw [hφ_red]
          exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ a (Ideal.pow_mem_pow hδ _))
        have : Finite Q := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ v.ne_bot)
        have hcard_range : Nat.card φ.range = Fintype.card (Res v) := by
          have hbij : Function.Bijective φ.rangeRestrict :=
            ⟨fun a b h => hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
          rw [Nat.card_congr (Equiv.ofBijective φ.rangeRestrict hbij).symm,
            Nat.card_eq_fintype_card]
        -- Compute `Nat.card subI = Fintype.card (Res v)` using the quotient `Q ⧸ subI ≃ 𝓞 K ⧸ I`.
        let projI : Q →+ 𝓞 K ⧸ I := (Ideal.Quotient.factor hJI).toAddMonoidHom
        have hproj_surj : Function.Surjective projI := Ideal.Quotient.factor_surjective hJI
        have hproj_ker : projI.ker = subI := by
          ext z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          rw [AddMonoidHom.mem_ker]
          change Ideal.Quotient.factor hJI (Ideal.Quotient.mk J a) = 0 ↔ _
          rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
          simp only [subI, Submodule.mem_toAddSubgroup,
            Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
          constructor
          · intro ha; exact ⟨a, ha, rfl⟩
          · rintro ⟨b, hb, hba⟩
            have hsub : a - b ∈ J := Ideal.Quotient.eq.mp hba.symm
            simpa using Ideal.add_mem I (hJI hsub) hb
        have hquot_card : Nat.card (Q ⧸ subI) = Nat.card (𝓞 K ⧸ I) := by
          rw [← hproj_ker]
          exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective projI hproj_surj).toEquiv
        have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup subI
        have hQcard : Nat.card Q = (Fintype.card (Res v)) ^ (m / q + 1) := by
          change Ideal.absNorm J = _; rw [map_pow, Res.card]
        have hIcard : Nat.card (𝓞 K ⧸ I) = (Fintype.card (Res v)) ^ (m / q) := by
          change Ideal.absNorm I = _; rw [map_pow, Res.card]
        have hcard_subI : Nat.card subI = Fintype.card (Res v) := by
          rw [hQcard, hquot_card, hIcard, pow_succ] at hlag
          exact Nat.eq_of_mul_eq_mul_left (pow_pos Fintype.card_pos _) hlag.symm
        have heq_sub : φ.range = subI := by
          let : Fintype subI := Fintype.ofFinite _
          let : Fintype φ.range := Fintype.ofFinite _
          apply SetLike.ext'
          refine Set.eq_of_subset_of_card_le hφ_le ?_
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
          change Nat.card subI ≤ Nat.card φ.range
          rw [hcard_range, hcard_subI]
        have hmem : Ideal.Quotient.mk J (r.coeff k₀) ∈ φ.range := by
          rw [heq_sub]; exact Ideal.mem_map_of_mem _ hrk₀
        obtain ⟨y, hy⟩ := hmem
        refine ⟨y, ?_⟩
        have hy' : φ y = Ideal.Quotient.mk J (repOf v y * δ ^ (m / q)) := by
          calc φ y = φ (Res.red v (repOf v y)) := by rw [red_repOf]
            _ = Ideal.Quotient.mk J (repOf v y * δ ^ (m / q)) := hφ_red (repOf v y)
        rw [hy'] at hy
        exact Ideal.Quotient.eq.mp hy.symm
      obtain ⟨y, hy⟩ := htop
      refine ⟨Fin.snoc (α := fun _ => Res v) d y, fun k => ?_⟩
      have hsum_snoc :
          (∑ i : Fin (m + 1), BatchRing.scalar (repOf v (Fin.snoc (α := fun _ => Res v) d y i)) *
            BatchRing.Tpow i.val : BatchRing K q δ) =
          (∑ i : Fin m, BatchRing.scalar (repOf v (d i)) * BatchRing.Tpow i.val) +
            BatchRing.scalar (repOf v y) * BatchRing.Tpow m := by
        rw [Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hsum_snoc, ← sub_sub]
      change (r - BatchRing.scalar (repOf v y) * BatchRing.Tpow m).coeff k ∈
        v.asIdeal ^ expOf q (m + 1) k
      rw [BatchRing.sub_coeff, BatchRing.scalar_mul_Tpow_coeff, expOf_succ]
      by_cases hmod : k.val = m % q
      · have hk : k = k₀ := Fin.ext hmod
        subst hk
        rw [ite_eq_left rfl, ite_eq_left rfl]
        have hexp : expOf q m k₀ = m / q := by
          apply le_antisymm
          · rw [expOf_le_iff]; dsimp [k₀]; rw [Nat.div_add_mod]
          · by_contra! hlt
            have h2 : m ≤ q * expOf q m k₀ + k₀.val := (expOf_le_iff m _ k₀).mp le_rfl
            have h3 : q * (m / q) + m % q = m := Nat.div_add_mod m q
            dsimp [k₀] at h2; nlinarith
        rw [hexp]
        exact hy
      · rw [ite_eq_right hmod, ite_eq_right hmod, sub_zero, add_zero]
        exact hd k
  obtain ⟨d, hd⟩ := hex K_len
  refine ⟨d, hd, fun d' hd' => ?_⟩
  have hdiff :
      ∑ i : Fin K_len, BatchRing.scalar (repOf v (d' i) - repOf v (d i)) * BatchRing.Tpow i.val ∈
        idealT v q hδ K_len := by
    have hsub := Ideal.sub_mem _ hd hd'
    have heq : (x - ∑ i : Fin K_len, BatchRing.scalar (repOf v (d i)) * BatchRing.Tpow i.val) -
        (x - ∑ i : Fin K_len, BatchRing.scalar (repOf v (d' i)) * BatchRing.Tpow i.val) =
        ∑ i : Fin K_len, BatchRing.scalar (repOf v (d' i) - repOf v (d i)) * BatchRing.Tpow i.val := by
      rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [← sub_mul, map_sub]
    rwa [← heq]
  have hrec : ∀ n (hn : n < K_len), d' ⟨n, hn⟩ = d ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hmem_succ :
          ∑ i : Fin K_len, BatchRing.scalar (repOf v (d' i) - repOf v (d i)) * BatchRing.Tpow i.val ∈
            idealT v q hδ (n + 1) := by
        intro k
        have hle : expOf q (n + 1) k ≤ expOf q K_len k := by
          rw [expOf_le_iff]
          have := (expOf_le_iff K_len (expOf q K_len k) k).mp le_rfl
          omega
        exact Ideal.pow_le_pow_right hle (hdiff k)
      have h0 : batchQuotMk v q hδ (n + 1)
          (∑ i : Fin K_len, BatchRing.scalar (repOf v (d' i) - repOf v (d i)) * BatchRing.Tpow i.val) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem_succ
      rw [map_sum] at h0
      rw [Finset.sum_eq_single ⟨n, hn⟩] at h0
      · have hred := (batchQuotMk_scalar_Tpow_eq_zero_iff v q hδ hδv n _).mp h0
        rw [map_sub, red_repOf, red_repOf, sub_eq_zero] at hred
        exact hred
      · intro i _ hi
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
        · rw [ih i.val hlt i.isLt, sub_self, map_zero, zero_mul, map_zero]
        · exact batchQuotMk_Tpow_eq_zero v q hδ hgt _
      · intro h; exact (h (Finset.mem_univ _)).elim
  funext i
  exact hrec i.val i.isLt

/-- Extracted `T`-adic digits `digitOf v q hδ hδv K_len x : Fin K_len → Res v`. -/
def digitOf (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K}
    (hδ : δ ∈ v.asIdeal) (hδv : v.intValuation δ = WithZero.exp (-1))
    (K_len : ℕ) (x : BatchRing K q δ) : Fin K_len → Res v :=
  (exists_digit_decomp v q hδ hδv K_len x).choose

lemma digitOf_spec (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K}
    (hδ : δ ∈ v.asIdeal) (hδv : v.intValuation δ = WithZero.exp (-1))
    (K_len : ℕ) (x : BatchRing K q δ) :
    x - ∑ i : Fin K_len,
        BatchRing.scalar (repOf v (digitOf v q hδ hδv K_len x i)) * BatchRing.Tpow i.val ∈
      idealT v q hδ K_len :=
  (exists_digit_decomp v q hδ hδv K_len x).choose_spec.1

lemma digitOf_unique (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K}
    (hδ : δ ∈ v.asIdeal) (hδv : v.intValuation δ = WithZero.exp (-1))
    (K_len : ℕ) {x : BatchRing K q δ} {d : Fin K_len → Res v}
    (hd : x - ∑ i : Fin K_len, BatchRing.scalar (repOf v (d i)) * BatchRing.Tpow i.val ∈
      idealT v q hδ K_len) :
    digitOf v q hδ hδv K_len x = d :=
  ((exists_digit_decomp v q hδ hδv K_len x).choose_spec.2 d hd).symm

/-- Bijection `ℬ_v / (T^{K_len}) ≃ (Fin K_len → Res v)`. -/
def batchQuotDigitEquiv (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K}
    (hδ : δ ∈ v.asIdeal) (hδv : v.intValuation δ = WithZero.exp (-1))
    (K_len : ℕ) : BatchQuot v q hδ K_len ≃ (Fin K_len → Res v) where
  toFun := Quotient.lift (digitOf v q hδ hδv K_len) fun a b hab => by
    have hmem : a - b ∈ idealT v q hδ K_len := Ideal.Quotient.eq.mp (Quotient.sound hab)
    have hdb := digitOf_spec v q hδ hδv K_len b
    have hda : a - ∑ i : Fin K_len,
        BatchRing.scalar (repOf v (digitOf v q hδ hδv K_len b i)) * BatchRing.Tpow i.val ∈
        idealT v q hδ K_len := by
      have heq : a - ∑ i : Fin K_len,
          BatchRing.scalar (repOf v (digitOf v q hδ hδv K_len b i)) * BatchRing.Tpow i.val =
          (a - b) + (b - ∑ i : Fin K_len,
          BatchRing.scalar (repOf v (digitOf v q hδ hδv K_len b i)) * BatchRing.Tpow i.val) := by
        ring
      rw [heq]; exact Ideal.add_mem _ hmem hdb
    exact digitOf_unique v q hδ hδv K_len hda
  invFun d := batchQuotMk v q hδ K_len
    (∑ i : Fin K_len, BatchRing.scalar (repOf v (d i)) * BatchRing.Tpow i.val)
  left_inv z := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    change batchQuotMk v q hδ K_len _ = batchQuotMk v q hδ K_len x
    symm
    exact Ideal.Quotient.eq.mpr (digitOf_spec v q hδ hδv K_len x)
  right_inv d := by
    exact digitOf_unique v q hδ hδv K_len (by simp)

end BatchQuotSec

/-! ### Multi-share leaf shaping (`TreeShape`, `exists_tree_shapes`) and `lem:C1-abc` -/

section TreeShaping

variable {K : Type} [Field K] [NumberField K]

local notation "eK" => Module.finrank ℚ K
local notation "ΣK" => K →+* ℂ

private def missT {X Y : Type} [Fintype X] [Fintype Y] (p : X → Y) (y : Y) : ℝ :=
  if y ∈ Set.range p then 0 else 1

private def kerT {Y : Type} [Fintype Y] (x y : Y) : ℝ :=
  (if x = y then (Fintype.card Y : ℝ) else 0) - 1

private lemma expect_kerT {Y : Type} [Fintype Y] (x : Y) : 𝔼 y, kerT x y = 0 := by
  have : Nonempty Y := ⟨x⟩
  rw [Fintype.expect_eq_sum_div_card]
  simp [kerT, Finset.sum_sub_distrib]

private lemma correlate_kerT {Y : Type} [Fintype Y] (x z : Y) :
    𝔼 y, kerT x y * kerT z y = kerT x z := by
  have : Nonempty Y := ⟨x⟩
  simp only [kerT.eq_def z, mul_sub, mul_one, Finset.expect_sub_distrib, expect_kerT, sub_zero,
    mul_ite, mul_zero]
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
    mul_div_cancel_right₀ _ (by positivity)]

private lemma missT_le {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] (p : X → Y) :
    𝔼 y, missT p y ≤ 𝔼 x, 𝔼 z, kerT (p x) (p z) := by
  calc
    _ ≤ 𝔼 y, (𝔼 x, kerT (p x) y) ^ 2 := by
      refine Finset.expect_le_expect fun y _ => ?_
      unfold missT
      split_ifs with h
      · exact sq_nonneg _
      · have hn (x) : p x ≠ y := fun he => h ⟨x, he⟩
        simp [kerT, hn]
    _ = _ := by
      simp_rw [pow_two, Finset.expect_mul, Finset.mul_expect]
      rw [Finset.expect_comm]
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [Finset.expect_comm]
      simp only [correlate_kerT]

private lemma exists_projectionT {I X Y : Type} [Fintype I] [Nonempty I]
    [Fintype X] [Nonempty X] [Fintype Y] (p : I → X → Y)
    (h : ∀ x z, x ≠ z → 𝔼 i, kerT (p i x) (p i z) = 0) :
    ∃ i, 𝔼 y, missT (p i) y ≤ (Fintype.card Y : ℝ) / Fintype.card X := by
  have aux : 𝔼 i, 𝔼 y, missT (p i) y ≤ (Fintype.card Y : ℝ) / Fintype.card X := by
    refine (Finset.expect_le_expect fun i _ => missT_le (p i)).trans ?_
    rw [Finset.expect_comm]
    refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
    rw [Finset.expect_comm, Fintype.expect_eq_sum_div_card]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Fintype.sum_eq_single x (fun z hz => h x z (Ne.symm hz))]
    simp [kerT]
  simpa using Finset.exists_le_of_expect_le Finset.univ_nonempty aux

private lemma exists_pairT {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y] {p : X → Y}
    (h : 𝔼 y, missT p y < 1 / 2) (z : Y) : ∃ x y, p x - p y = z := by
  have h₁ : 𝔼 y, (missT p (z + y) + missT p y) < 1 := by
    rw [Finset.expect_add_distrib,
      Fintype.expect_equiv (Equiv.addLeft z) (fun i => missT p (z + i)) (missT p) (fun _ => rfl)]
    exact (add_lt_add h h).trans_eq (add_halves _)
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_of_expect_lt Finset.univ_nonempty h₁
  unfold missT at hy
  split_ifs at hy with h₁ h₂ <;> try norm_num at hy
  obtain ⟨y', rfl⟩ := h₂
  obtain ⟨x, hx⟩ := h₁
  exact ⟨x, y', sub_eq_iff_eq_add.mpr hx⟩

private lemma expect_kerT_zero {I Y : Type} [Fintype I] [AddCommGroup I]
    [Fintype Y] [AddCommGroup Y] (f g : I → Y)
    (h : ∀ y, ∃ j, ∀ i, g (i + j) - f (i + j) = g i - f i + y) :
    𝔼 i, kerT (f i) (g i) = 0 := by
  have e (y : Y) : 𝔼 i, kerT (f i) (g i + y) = 𝔼 i, kerT (f i) (g i) := by
    obtain ⟨j, hj⟩ := h y
    refine Fintype.expect_equiv (Equiv.addRight j) _ _ fun i => ?_
    have he : f i = g i + y ↔ f (i + j) = g (i + j) := by
      rw [eq_comm, ← sub_eq_zero, add_sub_right_comm, ← hj, sub_eq_zero, eq_comm]
    simp [kerT, he]
    split <;> simp_all
  rw [← Fintype.expect_const (ι := Y) (𝔼 i, kerT (f i) (g i)),
    ← Finset.expect_congr rfl (fun y _ => e y), Finset.expect_comm]
  have a (i : I) : 𝔼 y, kerT (f i) (g i + y) = 0 :=
    (Fintype.expect_equiv (Equiv.addLeft _) _ _ (fun _ => rfl)).trans (expect_kerT (f i))
  simp_rw [a, Fintype.expect_const]

private lemma matrix_projectT {X F : Type} [Fintype X] [Nonempty X] [Field F] [Fintype F]
    {q d : ℕ} (v : X → Fin q → F) (hv : Function.Injective v) :
    ∃ M : Matrix (Fin d) (Fin q) F,
      𝔼 y, missT (fun x => M *ᵥ v x) y ≤ (Fintype.card F : ℝ) ^ d / Fintype.card X := by
  rw [show (Fintype.card F : ℝ) ^ d = Fintype.card (Fin d → F) by simp]
  apply exists_projectionT
  intro x z h
  apply expect_kerT_zero
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (hv.ne h.symm)
  intro y
  let T : Matrix (Fin d) (Fin q) F :=
    Matrix.of fun i j' => if j' = j then y i / (v z j - v x j) else 0
  have hT : T *ᵥ (v z - v x) = y := by
    funext i
    simpa [mulVec, dotProduct, T, ite_mul] using div_mul_cancel₀ (y i) (sub_ne_zero.mpr hj)
  refine ⟨T, fun M => ?_⟩
  simp only [← mulVec_sub]
  rw [add_mulVec, hT]

private lemma start_powT (v : FinPlace K) :
    Real.exp (start v) ^ (2 * eK) = Fintype.card (Res v) := by
  have he : 0 < eK := Module.finrank_pos
  rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, start,
    mul_div_cancel₀ _ (by positivity), Real.exp_log (by positivity)]

private lemma choose_primeT {D : ℕ} (hD : 0 < D) {P : ℝ → Prop}
    (h : ∀ᶠ t in atTop, P t) :
    ∃ v : FinPlace K, (D : 𝓞 K) ∉ v.asIdeal ∧ P (Real.exp (start v)) := by
  obtain ⟨t, ht⟩ := eventually_atTop.mp h
  obtain ⟨N, hN⟩ := exists_nat_gt (t ^ (2 * eK))
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (D + N + 1)
  have : Fact p.Prime := ⟨hp'⟩
  obtain ⟨v, hv⟩ := Classical.ofNonempty (α := PPlace K p)
  refine ⟨v, ?_, ht _ ?_⟩
  · rw [v.natCast_mem, hv]
    exact fun h => (Nat.le_of_dvd hD h).not_gt (by omega)
  · have le : N ≤ Fintype.card (Res v) := by
      rw [Res.card, v.absNorm_eq, hv]
      exact (show N ≤ p by omega).trans (Nat.le_self_pow (by have := v.f_pos; omega) p)
    by_contra! hlt
    exact hN.not_ge (by
      calc _ ≤ Real.exp (start v) ^ (2 * eK) := by rw [start_powT]; exact_mod_cast le
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hlt.le _)

private lemma vanish_shortT {v : FinPlace K} {x : 𝓞 K} (hx : Res.red v x = 0)
    {r : ℝ} (h : ∀ σ : ΣK, ‖embO σ x‖ ≤ r) (hr : r < Real.exp (start v) ^ 2) : x = 0 := by
  by_contra hne
  have hn : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hne
  suffices (Ideal.absNorm v.asIdeal : ℝ) < Ideal.absNorm v.asIdeal from lt_irrefl _ this
  calc _ ≤ |(Algebra.norm ℤ x : ℝ)| := by
        exact_mod_cast Int.le_of_dvd (abs_pos.mpr hn)
          (by simpa only [Int.natCast_natAbs] using
            Int.dvd_natAbs.mpr (Ideal.absNorm_dvd_norm_of_mem ((Res.red_eq_zero v).mp hx)))
    _ = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : K))‖ := by
        rw [← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast]
    _ ≤ r ^ eK := by
        rw [Algebra.norm_eq_prod_embeddings, norm_prod]
        refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun σ _ => h σ.toRingHom)).trans_eq ?_
        rw [Finset.prod_const, Finset.card_univ, AlgHom.card]
    _ < (Real.exp (start v) ^ 2) ^ eK :=
        pow_lt_pow_left₀ hr ((norm_nonneg _).trans (h Classical.ofNonempty)) Module.finrank_pos.ne'
    _ = _ := by rw [← pow_mul, start_powT, Res.card]

omit [NumberField K] in
private lemma small_subT {q : ℕ} {C : ℝ} {x y : Fin q → 𝓞 K}
    (hx : Small C x) (hy : Small C y) : Small (2 * C) (x - y) := by
  intro i σ
  rw [Pi.sub_apply, map_sub, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hx i σ) (hy i σ))

private lemma power_subT {q : ℕ} {B : ℝ} (hB : 0 ≤ B) (x y : Fin q → 𝓞 K) :
    power B (x - y) ≤ 2 * (power B x + power B y) := by
  have h (z w : ℂ) :
      1 + (‖z - w‖ + B) ^ 2 ≤ 2 * (1 + (‖z‖ + B) ^ 2 + (1 + (‖w‖ + B) ^ 2)) := by
    have e : ‖z - w‖ + B ≤ (‖z‖ + B) + (‖w‖ + B) := by linarith [norm_sub_le z w]
    linarith only [(pow_le_pow_left₀ (by positivity) e 2).trans add_sq_le]
  simp only [power, ← Finset.expect_add_distrib, Finset.mul_expect, Pi.sub_apply, map_sub]
  exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => h _ _

private lemma small_of_msT {q : ℕ} {W : ℝ} (hW : 0 ≤ W) {x : Fin q → 𝓞 K}
    (hx : ms x ≤ W ^ 2) : Small (W * √((q : ℝ) * eK)) x := by
  intro i σ
  have hq := i.pos
  have he : 0 < eK := Module.finrank_pos
  rw [ms_eq_sum, div_le_iff₀ (by positivity)] at hx
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine le_trans ?_ hx
  exact (Finset.single_le_sum (f := fun τ : ΣK => ‖τ (x i)‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ σ)).trans (Finset.single_le_sum
    (f := fun i => ∑ τ : ΣK, ‖τ (x i)‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

private lemma power_boundT {q : ℕ} [NeZero q] {C B : ℝ} (hB : 0 ≤ B) {x : Fin q → 𝓞 K}
    (h : Small C x) : power B x ≤ ms x + (1 + B ^ 2 + 2 * C * B) := by
  calc
    _ ≤ 𝔼 i, 𝔼 σ : ΣK, (‖embO σ (x i)‖ ^ 2 + (1 + B ^ 2 + 2 * C * B)) := by
      unfold power
      refine Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun σ _ => ?_
      linarith only [mul_le_mul_of_nonneg_right (h i σ) hB]
    _ = _ := by
      rw [Finset.expect_congr rfl (fun _ _ => Finset.expect_add_distrib ..),
        Finset.expect_add_distrib, Fintype.expect_const, Fintype.expect_const]
      rfl

private lemma enlargeT {A A' : ℝ} (hA : 0 < A) (h : A < A') (B C : ℝ) :
    ∀ᶠ t in atTop, (t * A) ^ 2 + (1 + B ^ 2 + 2 * (t * C) * B) ≤ (t * A') ^ 2 := by
  have hp := sub_pos.mpr (pow_lt_pow_left₀ h hA.le two_ne_zero)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((1 + B ^ 2 + 2 * C * B) / (A' ^ 2 - A ^ 2))] with t ht h'
  have ht' := zero_le_one.trans ht
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp h') ht',
    le_mul_of_one_le_left (show 0 ≤ 1 + B ^ 2 by positivity) ht]

private lemma lift_matrixT {v : FinPlace K} {D : ℕ} (h : (D : 𝓞 K) ∉ v.asIdeal) :
    ∃ C : ℝ, ∀ {q d : ℕ} (T : Matrix (Fin d) (Fin q) (Res v)),
      ∃ M : Matrix (Fin q) (Fin q) (𝓞 K),
        (∀ i, Small C (M i)) ∧
        (∀ x i, (D : 𝓞 K) ^ 2 ∣ (M *ᵥ x) i - x i) ∧
        ∀ x (i : Fin q), Res.red v ((M *ᵥ x) i) =
          if h : i.val < d then (T *ᵥ (fun j => Res.red v (x j))) ⟨i, h⟩ else 0 := by
  have hn : (Res.red v (D : 𝓞 K)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mt (Res.red_eq_zero v).mp h)
  have hlift (y : Res v) : ∃ z, Res.red v z = y ∧ (D : 𝓞 K) ^ 2 ∣ z := by
    obtain ⟨a, ha⟩ := Res.red_surjective v (y / (Res.red v (D : 𝓞 K)) ^ 2)
    exact ⟨_ * a, by rw [map_mul, map_pow, ha, mul_div_cancel₀ _ hn], dvd_mul_right _ _⟩
  choose f hf hdvd using hlift
  obtain ⟨C, hC⟩ := Finite.exists_le fun (x : Res v × ΣK) => ‖embO x.2 (f x.1)‖
  refine ⟨1 + C, fun {q d} T => ?_⟩
  let I : Matrix (Fin q) (Fin q) (𝓞 K) := 1
  let F := Matrix.of fun i j => f ((if h : (i : Fin q).val < d then T ⟨i, h⟩ j else 0) -
    Res.red v (I i j))
  refine ⟨I + F, fun i j σ => ?_, fun x i => ?_, fun x i => ?_⟩
  · rw [Matrix.add_apply, map_add]
    refine (norm_add_le ..).trans (add_le_add ?_ (hC (_, σ)))
    simp only [I, Matrix.one_apply]
    split <;> simp
  · rw [add_mulVec, show I = 1 from rfl, one_mulVec, Pi.add_apply, add_sub_cancel_left]
    simp only [mulVec, dotProduct, F, Matrix.of_apply]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hdvd _) _
  · simp only [mulVec, dotProduct, Matrix.add_apply, F, Matrix.of_apply, map_sum, map_mul,
      map_add, hf, add_sub_cancel]
    by_cases hi : i.val < d <;> simp only [hi, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
    rfl

/-- Multi-share initial leaf shaping on a `GateTree` `t` at auxiliary prime `v` (`§7.2`). -/
structure TreeShape (K : Type) [Field K] [NumberField K] (t : GateTree)
    (v : FinPlace K) (D q : ℕ) where
  dTot : ℕ
  len : q = 2 * dTot
  denom_dvd : t.denom ∣ dTot
  M : LeafPath t → Matrix (Fin q) (Fin q) (𝓞 K)
  sig : (p : LeafPath t) → (Fin (dTot / 2 ^ p.depth) → Res v) → Fin q → 𝓞 K
  target (p : LeafPath t) (x : Fin (dTot / 2 ^ p.depth) → Res v) (i : Fin q) :
    Res.red v ((M p *ᵥ sig p x) i) =
      if h : i.val < dTot / 2 ^ p.depth then x ⟨i, h⟩ else 0
  sub_dvd (p : LeafPath t) (x : Fin q → 𝓞 K) (i : Fin q) :
    (D : 𝓞 K) ^ 2 ∣ (M p *ᵥ x) i - x i

namespace TreeShape

variable {t : GateTree} {v : FinPlace K} {D q : ℕ} (S : TreeShape K t v D q)

/-- The initial shaped leaf at path `p`. -/
def leaf (p : LeafPath t) : Leaf K q := ⟨_, S.sig p⟩

/-- Initial width of leaf `p` equals `c_p * start v`. -/
lemma width_leaf (hq : 0 < q) (p : LeafPath t) :
    (S.leaf p).width = p.share * start v := by
  have hd : 0 < S.dTot := Nat.pos_of_mul_pos_left (S.len ▸ hq)
  have he : 0 < eK := Module.finrank_pos
  change Real.log (Fintype.card (Fin (S.dTot / 2 ^ p.depth) → Res v)) / (q * (eK : ℝ)) = _
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, start,
    LeafPath.cast_div_two_pow_depth S.denom_dvd p,
    show (q : ℝ) = 2 * S.dTot by exact_mod_cast S.len]
  have hd' : (S.dTot : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have he' : (eK : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  field_simp

/-- Uniform entry, coordinate, and RMS shaping bounds across all leaves of `t`. -/
structure Bounds (B ε C : ℝ) : Prop where
  mat (p : LeafPath t) (i : Fin q) : Small C (S.M p i)
  signal (p : LeafPath t) (x : Fin (S.dTot / 2 ^ p.depth) → Res v) : Small C (S.sig p x)
  power_le (p : LeafPath t) :
    𝔼 x, power B (S.sig p x) ≤ Real.exp (p.share * start v + sphereTerm K + ε) ^ 2

end TreeShape

set_option maxHeartbeats 900000 in
/-- Choose the common block size and a threshold before specifying the place.
The same shaping argument works at every place above the threshold, with
any supplied bound for the matrix lift. The bound for the initial digits
uses only the square of the starting scale. -/
theorem tree_shapes_at (t : GateTree) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ (b : ℕ) (X : ℝ), 0 < b ∧ ∀ v : FinPlace K, X ≤ Real.exp (start v) →
      ∀ (D : ℕ) (R : ℝ), (∀ {q d : ℕ} (T : Matrix (Fin d) (Fin q) (Res v)),
        ∃ M : Matrix (Fin q) (Fin q) (𝓞 K), (∀ i, Small R (M i)) ∧
          (∀ x i, (D : 𝓞 K) ^ 2 ∣ (M *ᵥ x) i - x i) ∧
          ∀ x (i : Fin q), Res.red v ((M *ᵥ x) i) =
            if h : i.val < d then (T *ᵥ (fun j => Res.red v (x j))) ⟨i, h⟩ else 0) →
      ∀ m : ℕ, 0 < m → ∃ S : TreeShape K t v D (m * b),
        S.Bounds B ε (max R (Real.exp (start v) ^ 2)) := by
  obtain ⟨L, hL, hLe⟩ : ∃ L : ℝ, 2 < L ∧ 1 + 3 * L⁻¹ ≤ Real.exp ε := by
    have he := Real.one_lt_exp_iff.mpr hε
    obtain ⟨L, hL⟩ := exists_gt (max 2 (3 / (Real.exp ε - 1)))
    obtain ⟨h₂, h₃⟩ := max_lt_iff.mp hL
    refine ⟨L, h₂, ?_⟩
    rw [← div_eq_mul_inv, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (two_pos.trans h₂),
      mul_comm]
    exact ((div_lt_iff₀ (sub_pos.mpr he)).mp h₃).le
  have hL_nn : 0 ≤ L := (two_pos.trans hL).le
  obtain ⟨k, hk, hs⟩ := exists_sphere_block K (by positivity : 0 < ε / 4) hL_nn
  let A := Real.exp (sphereTerm K + ε / 4)
  let A' := Real.exp (sphereTerm K + ε / 2)
  let C₀ := A * √(((2 * k : ℕ) : ℝ) * eK)
  have hA : A < A' := Real.exp_lt_exp.mpr (by linarith)
  have hev_all : ∀ᶠ T : ℝ in atTop,
      1 ≤ T ∧ 2 * C₀ < T ∧
      ∀ p : LeafPath t,
        ((T ^ p.share * A) ^ 2 + (1 + B ^ 2 + 2 * (T ^ p.share * C₀) * B) ≤
          (T ^ p.share * A') ^ 2) ∧
        ∃ S : Finset (Fin (2 * k) → 𝓞 K),
          L * ((T ^ p.share) ^ (2 * eK)) ^ k < S.card ∧
            ∀ x ∈ S, ms x ≤ (T ^ p.share * A) ^ 2 := by
    have hp_ev : ∀ p : LeafPath t, ∀ᶠ T : ℝ in atTop,
        ((T ^ p.share * A) ^ 2 + (1 + B ^ 2 + 2 * (T ^ p.share * C₀) * B) ≤
          (T ^ p.share * A') ^ 2) ∧
        ∃ S : Finset (Fin (2 * k) → 𝓞 K),
          L * ((T ^ p.share) ^ (2 * eK)) ^ k < S.card ∧
            ∀ x ∈ S, ms x ≤ (T ^ p.share * A) ^ 2 := fun p =>
      (tendsto_rpow_atTop p.share_pos).eventually ((enlargeT (Real.exp_pos _) hA B C₀).and hs)
    exact (eventually_ge_atTop (1 : ℝ)).and
      ((eventually_gt_atTop (2 * C₀)).and (Filter.eventually_all.mpr hp_ev))
  let b : ℕ := 2 * (t.denom * k)
  have hb_pos : 0 < b := by
    have := t.denom_pos
    positivity
  obtain ⟨X,hX⟩ := eventually_atTop.mp hev_all
  refine ⟨b,X,hb_pos,fun v hv D R hR m hm => ?_⟩
  obtain ⟨hT1,hT2C,hleaves⟩ := hX _ hv
  set T := Real.exp (start v)
  have hT_pos : 0 < T := Real.exp_pos _
  let C_sig : ℝ := T * C₀
  have hC_sig_nn : 0 ≤ C_sig := by positivity
  have hshort : 2 * C_sig < T ^ 2 := by
    rw [pow_two, show 2 * C_sig = T * (2 * C₀) by unfold C_sig; ring]
    exact mul_lt_mul_of_pos_left hT2C hT_pos
  let q : ℕ := m * b
  let dTot : ℕ := m * (t.denom * k)
  have hq_len : q = 2 * dTot := by dsimp [q, b, dTot]; ring
  have hdvd_tot : t.denom ∣ dTot := ⟨m * k, by dsimp [dTot]; ring⟩
  -- Build shaped matrix and signal for each leaf `p : LeafPath t`.
  have hleaf_build (p : LeafPath t) :
      ∃ (M_p : Matrix (Fin q) (Fin q) (𝓞 K))
        (f_p : (Fin (dTot / 2 ^ p.depth) → Res v) → Fin q → 𝓞 K),
        (∀ x i, Res.red v ((M_p *ᵥ f_p x) i) =
          if h : i.val < dTot / 2 ^ p.depth then x ⟨i, h⟩ else 0) ∧
        (∀ x i, (D : 𝓞 K) ^ 2 ∣ (M_p *ᵥ x) i - x i) ∧
        (∀ i, Small (max R (T ^ 2)) (M_p i)) ∧
        (∀ x, Small (max R (T ^ 2)) (f_p x)) ∧
        𝔼 x, power B (f_p x) ≤ Real.exp (p.share * start v + sphereTerm K + ε) ^ 2 := by
    obtain ⟨henl, S₀, hS₀_card, hS₀_ms⟩ := hleaves p
    set tp := T ^ p.share
    have htp_pos : 0 < tp := Real.rpow_pos_of_pos hT_pos _
    have htp_eq : tp = Real.exp (p.share * start v) := by
      dsimp [tp, T]; rw [← Real.exp_mul, mul_comm]
    have htp_le_T : tp ≤ T := by
      dsimp [tp]
      calc T ^ p.share ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 p.share_le_one
        _ = T := Real.rpow_one T
    have hS₀_small (x : Fin (2 * k) → 𝓞 K) (hx : x ∈ S₀) : Small C_sig x := by
      have h1 : Small (tp * C₀) x := by
        unfold C₀; rw [← mul_assoc]
        exact small_of_msT (by positivity) (hS₀_ms x hx)
      intro i σ
      exact (h1 i σ).trans (mul_le_mul_of_nonneg_right htp_le_T (by positivity))
    have : NeZero (2 * k) := ⟨by positivity⟩
    have hS₀_pow (x : Fin (2 * k) → 𝓞 K) (hx : x ∈ S₀) :
        power B x ≤ (tp * A') ^ 2 := by
      have h1 : Small (tp * C₀) x := by
        unfold C₀; rw [← mul_assoc]
        exact small_of_msT (by positivity) (hS₀_ms x hx)
      exact (power_boundT hB h1).trans ((add_le_add (hS₀_ms x hx) le_rfl).trans henl)
    -- Repeat the block `r_rep := m * t.denom` times to reach length `q = r_rep * (2 * k)`.
    let r_rep : ℕ := m * t.denom
    have hr_pos : 0 < r_rep := Nat.mul_pos hm t.denom_pos
    have hq_rep : q = r_rep * (2 * k) := by dsimp [q, b, r_rep]; ring
    let e_idx : Fin q ≃ Fin r_rep × Fin (2 * k) :=
      (finCongr hq_rep).trans finProdFinEquiv.symm
    let X_rep := Fin r_rep → S₀
    let vec : X_rep → Fin q → 𝓞 K := fun x i => (x (e_idx i).1).1 (e_idx i).2
    have hvec_inj : Function.Injective vec := by
      intro x y hxy
      funext r
      apply Subtype.ext
      funext j
      have h1 := congrFun hxy (e_idx.symm (r, j))
      simpa [vec] using h1
    have hvec_small (x : X_rep) : Small C_sig (vec x) := fun i σ =>
      hS₀_small _ (x (e_idx i).1).2 (e_idx i).2 σ
    have hvec_pow (x : X_rep) : power B (vec x) ≤ (tp * A') ^ 2 := by
      have : NeZero r_rep := ⟨hr_pos.ne'⟩
      calc power B (vec x)
          = 𝔼 pr : Fin r_rep × Fin (2 * k), 𝔼 σ : ΣK, (1 + (‖embO σ ((x pr.1).1 pr.2)‖ + B) ^ 2) :=
            Fintype.expect_equiv e_idx _ _ (fun _ => rfl)
        _ = 𝔼 r : Fin r_rep, power B (x r).1 := by
            rw [← Finset.univ_product_univ, Finset.expect_product]
            rfl
        _ ≤ _ := Finset.expect_le Finset.univ_nonempty fun r _ => hS₀_pow _ (x r).2
    -- Check `L * |Res v|^{dTot / 2^p.depth} ≤ |X_rep|`.
    have hcard_rep : L * (Fintype.card (Res v) : ℝ) ^ (dTot / 2 ^ p.depth) ≤ Fintype.card X_rep := by
      have hdiv_eq : dTot / 2 ^ p.depth = m * p.intShare * k := by
        rw [LeafPath.div_two_pow_depth_eq hdvd_tot p]
        have hquot : dTot / t.denom = m * k := by
          dsimp [dTot]
          rw [show m * (t.denom * k) = t.denom * (m * k) by ring,
            Nat.mul_div_cancel_left _ t.denom_pos]
        rw [hquot]; ring
      have htp_pow : (tp ^ (2 * eK)) ^ k = ((Fintype.card (Res v) : ℝ) ^ p.share) ^ k := by
        congr 1
        dsimp [tp]
        rw [← Real.rpow_natCast (T ^ p.share), ← Real.rpow_mul hT_pos.le, mul_comm p.share,
          Real.rpow_mul hT_pos.le, Real.rpow_natCast, start_powT]
      have hcard_base : L * ((Fintype.card (Res v) : ℝ) ^ p.share) ^ k ≤ (S₀.card : ℝ) := by
        rw [← htp_pow]; exact hS₀_card.le
      have hpow_card :
          (L * ((Fintype.card (Res v) : ℝ) ^ p.share) ^ k) ^ r_rep ≤ (Fintype.card X_rep : ℝ) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
        exact pow_le_pow_left₀ (by positivity) hcard_base r_rep
      have hexp_eq :
          (((Fintype.card (Res v) : ℝ) ^ p.share) ^ k) ^ r_rep =
            (Fintype.card (Res v) : ℝ) ^ (dTot / 2 ^ p.depth) := by
        rw [← pow_mul, ← Real.rpow_natCast _ (k * r_rep), ← Real.rpow_mul (by positivity)]
        have hmul_eq : p.share * ((k * r_rep : ℕ) : ℝ) = ((dTot / 2 ^ p.depth : ℕ) : ℝ) := by
          rw [hdiv_eq]
          dsimp [r_rep]
          push_cast
          have := p.intShare_cast
          linear_combination (m : ℝ) * (k : ℝ) * this.symm
        rw [hmul_eq, Real.rpow_natCast]
      rw [mul_pow, hexp_eq] at hpow_card
      exact (mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) hr_pos.ne')
        (by positivity)).trans hpow_card
    have hred_inj : Function.Injective (fun x : X_rep => fun i : Fin q => Res.red v (vec x i)) := by
      intro x y hxy
      apply hvec_inj
      funext i
      exact sub_eq_zero.mp (vanish_shortT
        (by rw [map_sub]; exact sub_eq_zero.mpr (congrFun hxy i))
        ((small_subT (hvec_small x) (hvec_small y)) i) hshort)
    have : Nonempty X_rep := Fintype.card_pos_iff.mp
      (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hcard_rep))
    obtain ⟨Tmat, hmiss⟩ := matrix_projectT (d := dTot / 2 ^ p.depth) _ hred_inj
    let P_proj (z : Fin q → 𝓞 K) := Tmat *ᵥ (fun i => Res.red v (z i))
    let p_proj (x : X_rep) := P_proj (vec x)
    have hm_le : 𝔼 y, missT p_proj y ≤ L⁻¹ := hmiss.trans (by
      rw [← one_div, div_le_div_iff₀ (by positivity) (two_pos.trans hL), one_mul, mul_comm]
      exact hcard_rep)
    have henc (y : Fin (dTot / 2 ^ p.depth) → Res v) :
        ∃ z, P_proj z = y ∧ Small (2 * C_sig) z ∧
          power B z ≤ (1 + 3 * missT p_proj y) * (tp * A') ^ 2 := by
      unfold missT
      by_cases hy : y ∈ Set.range p_proj
      · rw [ite_eq_left hy, mul_zero, add_zero, one_mul]
        obtain ⟨x, rfl⟩ := hy
        exact ⟨vec x, rfl, fun i σ => (hvec_small x i σ).trans (by linarith only [hC_sig_nn]),
          hvec_pow x⟩
      · rw [ite_eq_right hy]
        have hl : L⁻¹ < 1 / 2 := by rw [← one_div]; exact one_div_lt_one_div_of_lt two_pos hL
        obtain ⟨a, b', rfl⟩ := exists_pairT (hm_le.trans_lt hl) y
        refine ⟨vec a - vec b', ?_, small_subT (hvec_small a) (hvec_small b'), ?_⟩
        · simp only [P_proj, p_proj, Pi.sub_apply, map_sub, ← mulVec_sub]; rfl
        · exact (power_subT hB _ _).trans (by linarith only [hvec_pow a, hvec_pow b'])
    choose f_p hf_p hsmall_p hpow_p using henc
    obtain ⟨M_p, hM_p, hdvd_p, ht_p⟩ := hR Tmat
    refine ⟨M_p, f_p, fun x i => ?_, hdvd_p,
      fun i j σ => le_max_of_le_left (hM_p i j σ),
      fun x i σ => le_max_of_le_right ((hsmall_p x i σ).trans hshort.le), ?_⟩
    · rw [ht_p]
      change (if h : i.val < dTot / 2 ^ p.depth then P_proj (f_p x) ⟨i.val, h⟩ else 0) = _
      rw [hf_p]
    have hpow_avg : 𝔼 x, power B (f_p x) ≤ (1 + 3 * L⁻¹) * (tp * A') ^ 2 := by
      refine (Finset.expect_le_expect fun y _ => hpow_p y).trans ?_
      rw [← Finset.expect_mul, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm_le (by norm_num))) (sq_nonneg _)
    refine hpow_avg.trans ((mul_le_mul_of_nonneg_right hLe (sq_nonneg _)).trans_eq ?_)
    rw [htp_eq]
    dsimp only [A']
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  choose M_fn f_fn htarget hdvd hM_small hf_small hf_pow using hleaf_build
  exact ⟨⟨dTot, hq_len, hdvd_tot, M_fn, f_fn, htarget, hdvd⟩, ⟨hM_small, hf_small, hf_pow⟩⟩

/-- **Multi-share leaf shaping existence (`lem:C1-abc`, auxiliary prime stage):**
For any `GateTree` `t`, step `D > 0`, low-digit margin `B ≥ 0`, and slack `ε > 0`, there exist a
single auxiliary place `v` coprime to `D`, a uniform entry bound `C ≥ 0`, and a positive block
length `b` such that every positive multiple `q = m * b` admits a `TreeShape K t v D q` satisfying
`Bounds B ε C` simultaneously at every leaf `p : LeafPath t` with share `c_p = 2^{-p.depth}`. -/
theorem exists_tree_shapes (t : GateTree) {D : ℕ} (hD : 0 < D) {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ (v : FinPlace K), (D : 𝓞 K) ∉ v.asIdeal ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ, 0 < b ∧
        ∀ m : ℕ, 0 < m → ∃ S : TreeShape K t v D (m * b), S.Bounds B ε C := by
  obtain ⟨b,X,hb,h⟩ := tree_shapes_at (K := K) t hB hε
  obtain ⟨v,hv,hvX⟩ := choose_primeT (K := K) hD (eventually_ge_atTop X)
  obtain ⟨R,hR⟩ := lift_matrixT hv
  exact ⟨v,hv,max R (Real.exp (start v) ^ 2),le_max_of_le_right (sq_nonneg _),
    b,hb,h v hvX D R hR⟩

/-! ### Low-digit restoration and `lem:C1-abc` (`C1:digits`, `C1:quotient`) -/

/-- Common uniformizer `δ ∈ 𝓞 K` simultaneously uniformizing `v₀` and all places of `L : Low K D`. -/
theorem exists_common_delta {D : ℕ} (L : Low K D) {v₀ : FinPlace K}
    (hv₀ : (D : 𝓞 K) ∉ v₀.asIdeal) :
    ∃ δ : 𝓞 K,
      v₀.intValuation δ = WithZero.exp (-1) ∧
      ∀ i : L.ι, (L.v i).intValuation δ = WithZero.exp (-1) := by
  let places : Option L.ι → FinPlace K
    | none => v₀
    | some i => L.v i
  have hne_v0 (i : L.ι) : L.v i ≠ v₀ := by
    intro h
    apply hv₀
    rw [← h]
    exact Ideal.pow_le_self (L.pos i).ne' (L.mem i)
  have hinj : Function.Injective places := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j => exact (hne_v0 j hab.symm).elim
    | some i =>
      cases b with
      | none => exact (hne_v0 i hab).elim
      | some j => exact congrArg some (L.inj hab)
  have hpinj : Function.Injective (fun w : Option L.ι => (places w).asIdeal) :=
    fun _ _ h => hinj (IsDedekindDomain.HeightOneSpectrum.ext h)
  choose x hx using fun w : Option L.ι => (places w).intValuation_exists_uniformizer
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := Finset.univ)
    (fun w : Option L.ι => (places w).asIdeal) (fun _ => 2)
    (fun w _ => (places w).prime) (fun _ _ _ _ => hpinj.ne) (fun w => x w.1)
  have hval (w : Option L.ι) : (places w).intValuation y = WithZero.exp (-1) := by
    rw [← hx w]
    apply Valuation.map_eq_of_sub_lt
    rw [hx w]
    exact (((places w).intValuation_le_pow_iff_mem _ 2).mpr (hy w (Finset.mem_univ w))).trans_lt
      (WithZero.exp_lt_exp.mpr (show (-((2 : ℕ) : ℤ)) < -1 by decide))
  exact ⟨y, hval none, fun i => hval (some i)⟩

lemma signal_inj_mod {D q : ℕ} (L : Low K D) {z z' : L.Digits q}
    (hmod : ∀ (i : L.ι) (j : Fin q), L.signal z j - L.signal z' j ∈ L.prime i ^ L.m i) :
    z = z' := by
  funext i
  suffices hpair : ∀ (r : Fin (L.m i)) (j : Fin q),
      z i (finProdFinEquiv (r, j)) = z' i (finProdFinEquiv (r, j)) by
    funext a
    obtain ⟨⟨r, j⟩, rfl⟩ := finProdFinEquiv.surjective a
    exact hpair r j
  intro r j
  have hsum_mem :
      (∑ k : Fin (L.m i), L.δ ^ k.val * (L.rep i (z i (finProdFinEquiv (k, j))) -
        L.rep i (z' i (finProdFinEquiv (k, j))))) ∈ L.prime i ^ L.m i := by
    have h1 := L.signal_lead z j i
    have h2 := L.signal_lead z' j i
    have h3 := Ideal.sub_mem _ (Ideal.sub_mem _ (hmod i j) h1) (Submodule.neg_mem _ h2)
    have heq : (L.signal z j - L.signal z' j) -
        (L.signal z j - ∑ k : Fin (L.m i), L.δ ^ k.val * L.rep i (z i (finProdFinEquiv (k, j)))) -
        -(L.signal z' j - ∑ k : Fin (L.m i), L.δ ^ k.val * L.rep i (z' i (finProdFinEquiv (k, j)))) =
        ∑ k : Fin (L.m i), L.δ ^ k.val * (L.rep i (z i (finProdFinEquiv (k, j))) -
          L.rep i (z' i (finProdFinEquiv (k, j)))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rwa [heq] at h3
  have hrec : ∀ n (hn : n < L.m i),
      z i (finProdFinEquiv (⟨n, hn⟩, j)) = z' i (finProdFinEquiv (⟨n, hn⟩, j)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hterm : L.δ ^ n * (L.rep i (z i (finProdFinEquiv (⟨n, hn⟩, j))) -
          L.rep i (z' i (finProdFinEquiv (⟨n, hn⟩, j)))) ∈ L.prime i ^ (n + 1) := by
        have htot : (∑ k : Fin (L.m i), L.δ ^ k.val * (L.rep i (z i (finProdFinEquiv (k, j))) -
            L.rep i (z' i (finProdFinEquiv (k, j))))) ∈ L.prime i ^ (n + 1) :=
          Ideal.pow_le_pow_right hn hsum_mem
        have hrest : (∑ k ∈ Finset.univ.erase ⟨n, hn⟩,
            L.δ ^ k.val * (L.rep i (z i (finProdFinEquiv (k, j))) -
              L.rep i (z' i (finProdFinEquiv (k, j))))) ∈ L.prime i ^ (n + 1) := by
          refine Ideal.sum_mem _ fun k hk => ?_
          have hne : k.val ≠ n := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [ih k.val hlt k.isLt, sub_self, mul_zero]; exact Ideal.zero_mem _
          · exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hgt (L.delta_pow_mem i k.val))
        have hsub := Ideal.sub_mem _ htot hrest
        rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨n, hn⟩ : Fin (L.m i))),
          add_sub_cancel_right] at hsub
      rw [Low.prime, ← IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem,
        map_mul, L.val_delta_pow i n] at hterm
      rw [Nat.cast_add, Nat.cast_one, neg_add, WithZero.exp_add,
        mul_le_mul_iff_right₀ WithZero.exp_pos] at hterm
      have hmem1 : L.rep i (z i (finProdFinEquiv (⟨n, hn⟩, j))) -
          L.rep i (z' i (finProdFinEquiv (⟨n, hn⟩, j))) ∈ (L.v i).asIdeal := by
        simpa using (IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem (L.v i) _ 1).mp hterm
      have hred : Res.red (L.v i) (L.rep i (z i (finProdFinEquiv (⟨n, hn⟩, j))) -
          L.rep i (z' i (finProdFinEquiv (⟨n, hn⟩, j)))) = 0 :=
        (Res.red_eq_zero (L.v i)).mpr hmem1
      rw [map_sub] at hred
      have hz := L.red_rep i (z i (finProdFinEquiv (⟨n, hn⟩, j)))
      have hz' := L.red_rep i (z' i (finProdFinEquiv (⟨n, hn⟩, j)))
      exact sub_eq_zero.mp (by simpa [Low.red, hz, hz'] using hred)
  exact hrec r.val r.isLt

lemma cancel_D_pow_prime {D : ℕ} (L : Low K D) (i : L.ι) (k : ℕ) {a : 𝓞 K}
    (h : (D : 𝓞 K) * a ∈ L.prime i ^ ((k + 1) * L.m i)) :
    a ∈ L.prime i ^ (k * L.m i) := by
  let J : Ideal (𝓞 K) := ∏ j ∈ Finset.univ.erase i, L.prime j ^ L.m j
  have hfac : Ideal.span {(D : 𝓞 K)} = L.prime i ^ L.m i * J := by
    rw [L.factor, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hcop : IsCoprime J (L.prime i ^ (k * L.m i)) := by
    refine IsCoprime.prod_left fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    exact ((IsDedekindDomain.HeightOneSpectrum.isCoprime_of_ne _ _ (L.inj.ne hne)).pow_left).pow_right
  have hle_mul : L.prime i ^ L.m i * (J * Ideal.span {a}) ≤
      L.prime i ^ L.m i * L.prime i ^ (k * L.m i) := by
    rw [← mul_assoc, ← hfac, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem,
      ← pow_add, show L.m i + k * L.m i = (k + 1) * L.m i by ring]
    exact h
  have hne0 : L.prime i ^ L.m i ≠ 0 := pow_ne_zero _ (L.v i).ne_bot
  have hle_J : J * Ideal.span {a} ≤ L.prime i ^ (k * L.m i) := by
    rw [← Ideal.dvd_iff_le] at hle_mul ⊢
    exact (mul_dvd_mul_iff_left hne0).mp hle_mul
  rw [Ideal.isCoprime_iff_add] at hcop
  have h1 : (1 : 𝓞 K) ∈ J + L.prime i ^ (k * L.m i) := by
    rw [hcop, Ideal.one_eq_top]; exact Submodule.mem_top
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp h1
  have hua : u * a ∈ L.prime i ^ (k * L.m i) :=
    hle_J (Ideal.mul_mem_mul hu (Ideal.mem_span_singleton_self a))
  have hwa : w * a ∈ L.prime i ^ (k * L.m i) := Ideal.mul_mem_right a _ hw
  have ha : a = u * a + w * a := by rw [← add_mul, huw, one_mul]
  rw [ha]
  exact Ideal.add_mem _ hua hwa

/-- Iterated low-digit leaf expansion using `L.signal`. -/
def expandLow {D q : ℕ} (L : Low K D) (l : Leaf K q) : Leaf K q :=
  ⟨l.α × L.Digits q, fun x j => (D : 𝓞 K) * l.sig x.1 j + L.signal x.2 j⟩

/-- `k`-fold low-digit expansion of a base leaf. -/
def iterExpand {D q : ℕ} (L : Low K D) : ℕ → Leaf K q → Leaf K q
  | 0, base => base
  | k + 1, base => expandLow L (iterExpand L k base)

lemma width_expandLow {D q : ℕ} (hq : 0 < q) (L : Low K D) (l : Leaf K q) :
    (expandLow L l).width = l.width + Real.log D := by
  have hc : Fintype.card (expandLow L l).α = Fintype.card l.α * (D ^ eK) ^ q := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (l.α × L.Digits q) = _
    rw [Nat.card_prod, L.card_digits, Nat.card_eq_fintype_card]
  have hD : (0 : ℝ) < D := by exact_mod_cast (zero_lt_one.trans L.gt)
  have he : 0 < eK := Module.finrank_pos
  rw [Leaf.width, Leaf.width, hc, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, add_div, ← mul_assoc,
    mul_div_cancel_left₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne')
      (Nat.cast_ne_zero.mpr he.ne'))]

lemma width_iterExpand {D q : ℕ} (hq : 0 < q) (L : Low K D) (k : ℕ) (base : Leaf K q) :
    (iterExpand L k base).width = base.width + (k : ℝ) * Real.log D := by
  induction k with
  | zero => simp [iterExpand]
  | succ k ih =>
    rw [iterExpand, width_expandLow hq, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

lemma card_iterExpand {D q : ℕ} (L : Low K D) (k : ℕ) (base : Leaf K q) :
    Fintype.card (iterExpand L k base).α = Fintype.card base.α * ((D ^ eK) ^ q) ^ k := by
  induction k with
  | zero =>
    change Fintype.card base.α = Fintype.card base.α * 1
    simp
  | succ k ih =>
    change Fintype.card ((iterExpand L k base).α × L.Digits q) = _
    rw [Fintype.card_prod, ih, ← Nat.card_eq_fintype_card (α := L.Digits q), L.card_digits,
      pow_succ, mul_assoc]

/-- Complete tree alphabet bundle constructed by `lem:C1-abc`. -/
structure TreeAlphabet (K : Type) [Field K] [NumberField K] (t : GateTree) (D : ℕ) where
  L : Low K D
  v₀ : FinPlace K
  hv₀ : (D : 𝓞 K) ∉ v₀.asIdeal
  q : ℕ
  hq : 0 < q
  δ : 𝓞 K
  hδ_v0 : v₀.intValuation δ = WithZero.exp (-1)
  hδ_low : ∀ i : L.ι, (L.v i).intValuation δ = WithZero.exp (-1)
  S : TreeShape K t v₀ D q
  B : ℝ
  hB : 0 ≤ B
  hlo : ∀ z : L.Digits q, Small B (L.signal z)
  C : ℝ
  hC : 0 ≤ C
  ε : ℝ
  hε : 0 < ε
  bounds : S.Bounds B ε C

namespace TreeAlphabet

variable {t : GateTree} {D : ℕ} (A : TreeAlphabet K t D)

instance : NeZero A.q := ⟨A.hq.ne'⟩

/-- All finite places participating in the digit ring (`none` = auxiliary `v₀`, `some i` = `L.v i`). -/
abbrev Place := Option A.L.ι

/-- Underlying `FinPlace K` of a `Place`. -/
def finPlace : A.Place → FinPlace K
  | none => A.v₀
  | some i => A.L.v i

lemma δ_val (w : A.Place) : (A.finPlace w).intValuation A.δ = WithZero.exp (-1) := by
  cases w with
  | none => exact A.hδ_v0
  | some i => exact A.hδ_low i

lemma δ_mem (w : A.Place) : A.δ ∈ (A.finPlace w).asIdeal := by
  have h1 := ((A.finPlace w).intValuation_le_pow_iff_mem A.δ 1).mp (by rw [A.δ_val w]; simp)
  simpa using h1

/-- Root width `w(n) = start v₀ + (n · d₀) log D` (`eq. C1:width`). -/
def width (n : ℕ) : ℝ := start A.v₀ + ((n * t.denom : ℕ) : ℝ) * Real.log D

/-- Leaf alphabet at step `n` and path `p`: `n · d₀ · c_p = n · intShare p` low-digit steps. -/
def leaf (n : ℕ) (p : LeafPath t) : Leaf K A.q :=
  iterExpand A.L (n * p.intShare) (A.S.leaf p)

/-- Root digit count `K_w` at place `w` (`eq. C1:width`). -/
def rootLen (n : ℕ) : A.Place → ℕ
  | none => A.S.dTot
  | some i => n * t.denom * A.L.m i * A.q

lemma denom_dvd_rootLen (n : ℕ) (w : A.Place) : t.denom ∣ A.rootLen n w := by
  cases w with
  | none => exact A.S.denom_dvd
  | some i => exact ⟨n * A.L.m i * A.q, by dsimp [rootLen]; ring⟩

/-- Leaf digit count `c_p · K_w = K_w / 2^{depth p}` at place `w`. -/
def leafLen (n : ℕ) (p : LeafPath t) (w : A.Place) : ℕ :=
  A.rootLen n w / 2 ^ p.depth

lemma leafLen_none (n : ℕ) (p : LeafPath t) :
    A.leafLen n p none = A.S.dTot / 2 ^ p.depth := rfl

lemma leafLen_some (n : ℕ) (p : LeafPath t) (i : A.L.ι) :
    A.leafLen n p (some i) = (n * p.intShare) * A.L.m i * A.q := by
  unfold leafLen
  rw [LeafPath.div_two_pow_depth_eq (A.denom_dvd_rootLen n (some i)) p]
  dsimp only [rootLen]
  have h1 : n * t.denom * A.L.m i * A.q = t.denom * (n * A.L.m i * A.q) := by ring
  rw [h1, Nat.mul_div_cancel_left _ t.denom_pos]
  ring

/-- Width of leaf `p` at step `n` equals `c_p * w(n)`. -/
theorem leaf_width (n : ℕ) (p : LeafPath t) :
    (A.leaf n p).width = p.share * A.width n := by
  unfold leaf width
  rw [width_iterExpand A.hq, A.S.width_leaf A.hq p]
  push_cast
  have := p.intShare_cast
  linear_combination (n : ℝ) * Real.log D * this

/-- Log cardinality of leaf `p`'s alphabet equals `q * e * c_p * w(n)`. -/
theorem log_card_leaf (n : ℕ) (p : LeafPath t) :
    Real.log (Fintype.card (A.leaf n p).α : ℝ) = (A.q : ℝ) * eK * p.share * A.width n := by
  have hw := A.leaf_width n p
  unfold Leaf.width at hw
  have hqe : (A.q : ℝ) * (eK : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr A.hq.ne') (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
  have h1 := (div_eq_iff hqe).mp hw
  linarith

/-- Output quotient `Q_w = ∏_w ℬ_w / (T^{K_w})` (`eq. C1:quotient`). -/
abbrev RootQuot (n : ℕ) : Type :=
  ∀ w : A.Place, BatchQuot (A.finPlace w) A.q (A.δ_mem w) (A.rootLen n w)

/-- Leaf quotient `∏_w ℬ_w / (T^{c_p K_w})` (`eq. C1:digits`). -/
abbrev LeafQuot (n : ℕ) (p : LeafPath t) : Type :=
  ∀ w : A.Place, BatchQuot (A.finPlace w) A.q (A.δ_mem w) (A.leafLen n p w)

/-- Quotient size formula (`eq. C1:quotient`): `log |Q_w| = q * e * w(n)`. -/
theorem log_card_rootQuot (n : ℕ) :
    Real.log (Nat.card (A.RootQuot n) : ℝ) = (A.q : ℝ) * eK * A.width n := by
  have hsum : ∑ w : A.Place, (A.rootLen n w : ℝ) * Real.log (Ideal.absNorm (A.finPlace w).asIdeal) =
      (A.q : ℝ) * eK * A.width n := by
    rw [Fintype.sum_option]
    simp only [finPlace, rootLen]
    have h0 : (A.S.dTot : ℝ) * Real.log (Ideal.absNorm A.v₀.asIdeal) =
        (A.q : ℝ) * eK * start A.v₀ := by
      have hq2 : (A.q : ℝ) = 2 * A.S.dTot := by exact_mod_cast A.S.len
      have he : (eK : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
      rw [← Res.card, hq2, start]
      field_simp
    have h1 : ∑ i : A.L.ι, ((n * t.denom * A.L.m i * A.q : ℕ) : ℝ) *
        Real.log (Ideal.absNorm (A.L.v i).asIdeal) =
        (A.q : ℝ) * eK * (((n * t.denom : ℕ) : ℝ) * Real.log D) := by
      have hL := A.L.log_sum
      simp_rw [Nat.card_eq_fintype_card, Low.k, Res.card] at hL
      have hr : ∑ i : A.L.ι, ((n * t.denom * A.L.m i * A.q : ℕ) : ℝ) *
          Real.log (Ideal.absNorm (A.L.v i).asIdeal) =
          (A.q : ℝ) * ((n * t.denom : ℕ) : ℝ) *
            ∑ i : A.L.ι, (A.L.m i : ℝ) * Real.log (Ideal.absNorm (A.L.v i).asIdeal) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by push_cast; ring
      rw [hr, hL]
      ring
    rw [h0, h1, width]
    ring
  rw [Nat.card_pi]
  simp_rw [card_batchQuot, Res.card]
  rw [Nat.cast_prod, Real.log_prod (fun w _ => by
    have : 0 < Ideal.absNorm (A.finPlace w).asIdeal := by rw [← Res.card]; exact Fintype.card_pos
    positivity)]
  simp_rw [Nat.cast_pow, Real.log_pow]
  exact hsum

/-- Reduction map `A_l ↦ (M_l A_l mod T^{c_l K_w})_w` (`eq. C1:digits`). -/
def leafDigitMap (n : ℕ) (p : LeafPath t) (x : (A.leaf n p).α) : A.LeafQuot n p :=
  fun w => batchQuotMk (A.finPlace w) A.q (A.δ_mem w) (A.leafLen n p w)
    ⟨A.S.M p *ᵥ (A.leaf n p).sig x⟩

/-- **Exact digit bijection (`lem:C1-abc`, eq. `C1:digits`):**
`A_l ↦ (M_l A_l mod T^{c_l K_w})_w` is a bijection from the leaf alphabet onto `∏_w ℬ_w / (T^{c_l K_w})`. -/
theorem leafDigitMap_bijective (n : ℕ) (p : LeafPath t) :
    Function.Bijective (A.leafDigitMap n p) := by
  let Qstep (k : ℕ) : Type :=
    ∀ w : A.Place, BatchQuot (A.finPlace w) A.q (A.δ_mem w)
      (match w with | none => A.S.dTot / 2 ^ p.depth | some i => k * A.L.m i * A.q)
  let φ (k : ℕ) (x : (iterExpand A.L k (A.S.leaf p)).α) : Qstep k :=
    fun w => batchQuotMk (A.finPlace w) A.q (A.δ_mem w) _
      ⟨A.S.M p *ᵥ (iterExpand A.L k (A.S.leaf p)).sig x⟩
  have hq_len : A.q = 2 * A.S.dTot := A.S.len
  have hd_le : A.S.dTot / 2 ^ p.depth ≤ A.q := by
    have h1 : A.S.dTot / 2 ^ p.depth ≤ A.S.dTot := Nat.div_le_self _ _
    omega
  have hinj : ∀ k, Function.Injective (φ k) := by
    intro k
    induction k with
    | zero =>
      intro x y hxy
      have hv0 := congrFun hxy none
      have hmem : (⟨A.S.M p *ᵥ A.S.sig p x⟩ - ⟨A.S.M p *ᵥ A.S.sig p y⟩ :
          BatchRing K A.q A.δ) ∈ idealT A.v₀ A.q (A.δ_mem none) (A.S.dTot / 2 ^ p.depth) :=
        Ideal.Quotient.eq.mp hv0
      funext j
      let j' : Fin A.q := ⟨j.val, lt_of_lt_of_le j.isLt hd_le⟩
      have hjmem := hmem j'
      rw [expOf_of_le_q hd_le j', ite_eq_left j.isLt, pow_one] at hjmem
      have hred : Res.red A.v₀ ((A.S.M p *ᵥ A.S.sig p x) j' - (A.S.M p *ᵥ A.S.sig p y) j') = 0 :=
        (Res.red_eq_zero A.v₀).mpr hjmem
      rw [map_sub, A.S.target p x j', A.S.target p y j', dite_eq_left j.isLt,
        dite_eq_left j.isLt, sub_eq_zero] at hred
      exact hred
    | succ k ih =>
      rintro ⟨x, z⟩ ⟨x', z'⟩ hxy
      let u : Fin A.q → 𝓞 K :=
        (iterExpand A.L (k + 1) (A.S.leaf p)).sig (x, z) -
        (iterExpand A.L (k + 1) (A.S.leaf p)).sig (x', z')
      have hMu_eq : A.S.M p *ᵥ u =
          A.S.M p *ᵥ (iterExpand A.L (k + 1) (A.S.leaf p)).sig (x, z) -
          A.S.M p *ᵥ (iterExpand A.L (k + 1) (A.S.leaf p)).sig (x', z') := by
        simp [u, mulVec_sub]
      have hmem_some (i : A.L.ι) (j : Fin A.q) :
          (A.S.M p *ᵥ u) j ∈ A.L.prime i ^ ((k + 1) * A.L.m i) := by
        have hi := Ideal.Quotient.eq.mp (congrFun hxy (some i)) j
        change (A.S.M p *ᵥ (iterExpand A.L (k + 1) (A.S.leaf p)).sig (x, z)) j -
          (A.S.M p *ᵥ (iterExpand A.L (k + 1) (A.S.leaf p)).sig (x', z')) j ∈
          A.L.prime i ^ expOf A.q ((k + 1) * A.L.m i * A.q) j at hi
        rw [expOf_mul_q] at hi
        rwa [hMu_eq]
      have hz_eq : z = z' := by
        refine signal_inj_mod A.L fun i j => ?_
        have hD_Mu : (D : 𝓞 K) ∣ (A.S.M p *ᵥ u) j := by
          rw [A.L.dvd_iff]
          intro i'
          exact Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)) (hmem_some i' j)
        have hD_sub : (D : 𝓞 K) ∣ (A.S.M p *ᵥ u) j - u j :=
          dvd_trans (dvd_pow_self _ two_ne_zero) (A.S.sub_dvd p u j)
        have hD_u : (D : 𝓞 K) ∣ u j := by
          have : u j = (A.S.M p *ᵥ u) j - ((A.S.M p *ᵥ u) j - u j) := by ring
          rw [this]; exact dvd_sub hD_Mu hD_sub
        have hu_exp : u j = (D : 𝓞 K) * ((iterExpand A.L k (A.S.leaf p)).sig x j -
            (iterExpand A.L k (A.S.leaf p)).sig x' j) +
            (A.L.signal z j - A.L.signal z' j) := by
          change ((D : 𝓞 K) * (iterExpand A.L k (A.S.leaf p)).sig x j + A.L.signal z j) -
            ((D : 𝓞 K) * (iterExpand A.L k (A.S.leaf p)).sig x' j + A.L.signal z' j) = _
          ring
        have hD_sig : (D : 𝓞 K) ∣ A.L.signal z j - A.L.signal z' j := by
          have : A.L.signal z j - A.L.signal z' j =
              u j - (D : 𝓞 K) * ((iterExpand A.L k (A.S.leaf p)).sig x j -
                (iterExpand A.L k (A.S.leaf p)).sig x' j) :=
            eq_sub_of_add_eq' hu_exp.symm
          rw [this]; exact dvd_sub hD_u (dvd_mul_right _ _)
        exact (A.L.dvd_iff _).mp hD_sig i
      subst hz_eq
      have hu_D : u = (D : 𝓞 K) • ((iterExpand A.L k (A.S.leaf p)).sig x -
          (iterExpand A.L k (A.S.leaf p)).sig x') := by
        funext j
        change ((D : 𝓞 K) * (iterExpand A.L k (A.S.leaf p)).sig x j + A.L.signal z j) -
          ((D : 𝓞 K) * (iterExpand A.L k (A.S.leaf p)).sig x' j + A.L.signal z j) =
          (D : 𝓞 K) * ((iterExpand A.L k (A.S.leaf p)).sig x j -
            (iterExpand A.L k (A.S.leaf p)).sig x' j)
        ring
      have hMu_D (j : Fin A.q) :
          (A.S.M p *ᵥ u) j = (D : 𝓞 K) *
            ((A.S.M p *ᵥ (iterExpand A.L k (A.S.leaf p)).sig x) j -
             (A.S.M p *ᵥ (iterExpand A.L k (A.S.leaf p)).sig x') j) := by
        rw [hu_D, mulVec_smul, mulVec_sub]; rfl
      have hprev : φ k x = φ k x' := by
        funext w
        apply Ideal.Quotient.eq.mpr
        cases w with
        | none =>
          have hmem0 := Ideal.Quotient.eq.mp (congrFun hxy none)
          intro j
          rw [expOf_of_le_q hd_le j]
          split_ifs with hj
          · rw [pow_one]
            have h0 := hmem0 j
            rw [expOf_of_le_q hd_le j, ite_eq_left hj, pow_one] at h0
            have h0' : (A.S.M p *ᵥ u) j ∈ A.v₀.asIdeal := by
              rw [hMu_eq]; exact h0
            rw [hMu_D] at h0'
            rcases A.v₀.isPrime.mem_or_mem h0' with hDmem | hrem
            · exact (A.hv₀ hDmem).elim
            · exact hrem
          · rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
        | some i =>
          intro j
          rw [expOf_mul_q]
          have h0 := hmem_some i j
          rw [hMu_D] at h0
          exact cancel_D_pow_prime A.L i k h0
      exact Prod.ext (ih hprev) rfl
  have hcard : Nat.card (A.leaf n p).α = Nat.card (A.LeafQuot n p) := by
    rw [Nat.card_pi]
    simp_rw [card_batchQuot, Res.card]
    rw [Fintype.prod_option]
    simp only [finPlace, leafLen_none, leafLen_some]
    have hprod_low :
        ∏ i : A.L.ι, (Ideal.absNorm (A.L.v i).asIdeal) ^ (n * p.intShare * A.L.m i * A.q) =
          ((D ^ eK) ^ A.q) ^ (n * p.intShare) := by
      have hL := A.L.prod_card
      simp_rw [Low.k, Res.card] at hL
      rw [← hL, ← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_mul]
      congr 1; ring
    rw [hprod_low, Nat.card_eq_fintype_card, leaf, card_iterExpand, ← Res.card]
    change Fintype.card (Fin (A.S.dTot / 2 ^ p.depth) → Res A.v₀) * _ = _
    rw [Fintype.card_fun, Fintype.card_fin]
  have hinj_n : Function.Injective (A.leafDigitMap n p) := by
    intro x y hxy
    apply hinj (n * p.intShare)
    funext w
    have hw := congrFun hxy w
    cases w with
    | none => exact hw
    | some i =>
      dsimp only [φ]
      apply Ideal.Quotient.eq.mpr
      have h0 := Ideal.Quotient.eq.mp hw
      change (⟨A.S.M p *ᵥ (A.leaf n p).sig x⟩ - ⟨A.S.M p *ᵥ (A.leaf n p).sig y⟩ :
        BatchRing K A.q A.δ) ∈ idealT (A.finPlace (some i)) A.q (A.δ_mem (some i))
          (A.leafLen n p (some i)) at h0
      simpa only [leafLen_some, leaf] using h0
  let : Fintype (A.LeafQuot n p) := Fintype.ofFinite _
  exact (Fintype.bijective_iff_injective_and_card (A.leafDigitMap n p)).mpr
    ⟨hinj_n, by simpa only [Nat.card_eq_fintype_card] using hcard⟩

/-- Margin preservation under `expandLow` (`lem:C1-abc`, RMS and coordinate bounds). -/
private lemma margin_expandLow {x : Fin A.q → 𝓞 K} {z : A.L.Digits A.q}
    (j : Fin A.q) (σ : ΣK) :
    ‖embO σ ((D : 𝓞 K) * x j + A.L.signal z j)‖ + A.B ≤
      (D : ℝ) * (‖embO σ (x j)‖ + A.B) := by
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast A.L.gt
  have hB : 0 ≤ A.B := A.hB
  rw [map_add, map_mul, map_natCast]
  refine (add_le_add_left (norm_add_le ..) _).trans ?_
  rw [norm_mul, Complex.norm_natCast, mul_add, add_assoc]
  exact add_le_add_right
    ((add_le_add_left (A.hlo z j σ) _).trans (by rw [← two_mul]; gcongr)) _

private lemma power_iterExpand (k : ℕ) (p : LeafPath t) :
    𝔼 x, power A.B ((iterExpand A.L k (A.S.leaf p)).sig x) ≤
      Real.exp ((iterExpand A.L k (A.S.leaf p)).width + sphereTerm K + A.ε) ^ 2 := by
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast A.L.gt
  have hDpos : (0 : ℝ) < D := by linarith
  have hB : 0 ≤ A.B := A.hB
  induction k with
  | zero =>
    change 𝔼 x, power A.B (A.S.sig p x) ≤ Real.exp ((A.S.leaf p).width + sphereTerm K + A.ε) ^ 2
    rw [A.S.width_leaf A.hq p]
    exact A.bounds.power_le p
  | succ k ih =>
    change 𝔼 y : (iterExpand A.L k (A.S.leaf p)).α × A.L.Digits A.q,
      power A.B (fun j => (D : 𝓞 K) * (iterExpand A.L k (A.S.leaf p)).sig y.1 j +
        A.L.signal y.2 j) ≤ _
    have hexp_le :
        𝔼 y : (iterExpand A.L k (A.S.leaf p)).α × A.L.Digits A.q,
          power A.B (fun j => (D : 𝓞 K) * (iterExpand A.L k (A.S.leaf p)).sig y.1 j +
            A.L.signal y.2 j) ≤
        (D : ℝ) ^ 2 * 𝔼 x, power A.B ((iterExpand A.L k (A.S.leaf p)).sig x) := by
      rw [← Finset.univ_product_univ, Finset.expect_product, Finset.mul_expect]
      refine Finset.expect_le_expect fun x _ =>
        Finset.expect_le Finset.univ_nonempty fun z _ => ?_
      simp only [power, Finset.mul_expect]
      refine Finset.expect_le_expect fun j _ => Finset.expect_le_expect fun σ _ => ?_
      rw [mul_add, mul_one, ← mul_pow]
      exact add_le_add (one_le_pow₀ (by linarith))
        (pow_le_pow_left₀ (by positivity) (A.margin_expandLow j σ) 2)
    refine hexp_le.trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq ?_)
    change (D : ℝ) ^ 2 * _ =
      Real.exp ((expandLow A.L (iterExpand A.L k (A.S.leaf p))).width +
        sphereTerm K + A.ε) ^ 2
    rw [width_expandLow A.hq, add_comm _ (Real.log D), add_assoc (Real.log D),
      add_assoc (Real.log D), Real.exp_add (Real.log D), Real.exp_log hDpos, mul_pow]

/-- **RMS shaping bound (`lem:C1-abc`):** every leaf alphabet `(A.leaf n p)` is `A.ε`-shaped. -/
theorem leaf_shaped (n : ℕ) (p : LeafPath t) : (A.leaf n p).Shaped A.ε := by
  rw [Leaf.Shaped, div_le_iff₀' two_pos, Real.log_le_iff_le_exp (by positivity),
    two_mul, Real.exp_add, ← pow_two, add_sub_assoc]
  refine le_trans ?_ (A.power_iterExpand (n * p.intShare) p)
  calc
    _ = 𝔼 x, 𝔼 i, 𝔼 σ : ΣK, (1 + ‖embO σ ((A.leaf n p).sig x i)‖ ^ 2) := by
      simp only [Finset.expect_add_distrib, Fintype.expect_const]
      congr 1
      refine Eq.trans ?_ (Finset.expect_comm ..).symm
      exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm ..
    _ ≤ _ := by
      unfold power leaf
      refine Finset.expect_le_expect fun x _ => Finset.expect_le_expect fun i _ =>
        Finset.expect_le_expect fun σ _ => ?_
      have hB : 0 ≤ A.B := A.hB
      have h1 : ‖embO σ ((iterExpand A.L (n * p.intShare) (A.S.leaf p)).sig x i)‖ ≤
          ‖embO σ ((iterExpand A.L (n * p.intShare) (A.S.leaf p)).sig x i)‖ + A.B :=
        le_add_of_nonneg_right hB
      exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) h1 2)

/-- **Coordinate bound (`lem:C1-abc`):** every coordinate of leaf `p` at step `n` has archimedean
size at most `(C + B) * exp (c_p * w(n))`. -/
theorem leaf_small (n : ℕ) (p : LeafPath t) (x : (A.leaf n p).α) :
    Small ((A.C + A.B) * Real.exp (p.share * A.width n)) ((A.leaf n p).sig x) := by
  rw [← A.leaf_width n p]
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (zero_lt_one.trans A.L.gt)
  suffices h : ∀ k (y : (iterExpand A.L k (A.S.leaf p)).α),
      Small ((A.C + A.B) * Real.exp (iterExpand A.L k (A.S.leaf p)).width)
        ((iterExpand A.L k (A.S.leaf p)).sig y) from h (n * p.intShare) x
  intro k y j σ
  refine (le_add_of_nonneg_right A.hB).trans ?_
  induction k with
  | zero =>
    have he : 1 ≤ Real.exp (p.share * start A.v₀) := Real.one_le_exp_iff.mpr (by
      have hst : 0 ≤ start A.v₀ := div_nonneg
        (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) (by positivity)
      exact mul_nonneg p.share_pos.le hst)
    refine (add_le_add (A.bounds.signal p y j σ) le_rfl).trans ?_
    change A.C + A.B ≤ (A.C + A.B) * Real.exp (A.S.leaf p).width
    rw [A.S.width_leaf A.hq p]
    exact le_mul_of_one_le_right (add_nonneg A.hC A.hB) he
  | succ k ih =>
    refine (A.margin_expandLow j σ).trans
      ((mul_le_mul_of_nonneg_left (ih y.1) hDpos.le).trans_eq ?_)
    change (D : ℝ) * ((A.C + A.B) * Real.exp (iterExpand A.L k (A.S.leaf p)).width) =
      (A.C + A.B) * Real.exp (expandLow A.L (iterExpand A.L k (A.S.leaf p))).width
    rw [width_expandLow A.hq, Real.exp_add, Real.exp_log hDpos]
    ring

end TreeAlphabet

/-- **Lemma `lem:C1-abc` (`spectral-main.tex` §7.2 L9007–9127):**
Given any `GateTree` `t`, integer step `D > 1`, and shaping slack `ε > 0`, there exists a
`TreeAlphabet K t D` (at arbitrarily large block length `m * b`) simultaneously providing, for
every width index `n : ℕ` and every leaf `p : LeafPath t`:
1. Exact leaf width `c_p * w(n)` and log alphabet size `q * e * c_p * w(n)`,
2. Exact bijection `leafDigitMap n p` onto `∏_w ℬ_w / (T^{c_p K_w})` (`eq. C1:digits`),
3. Root quotient log size `q * e * w(n)` (`eq. C1:quotient`),
4. Uniform coordinate size `(C + B) * exp (c_p * w(n))` and `ε`-shaping `Leaf.Shaped ε`. -/
theorem lem_C1_abc (t : GateTree) {D : ℕ} (hD : 1 < D) {ε : ℝ} (hε : 0 < ε) :
    ∃ (_L : Low K D) (v₀ : FinPlace K) (_ : (D : 𝓞 K) ∉ v₀.asIdeal) (b : ℕ), 0 < b ∧
      ∀ m : ℕ, 0 < m →
        ∃ A : TreeAlphabet K t D,
          A.q = m * b ∧ A.ε = ε ∧
          ∀ n : ℕ,
            Real.log (Nat.card (A.RootQuot n) : ℝ) = (A.q : ℝ) * eK * A.width n ∧
            ∀ p : LeafPath t,
              (A.leaf n p).width = p.share * A.width n ∧
              Function.Bijective (A.leafDigitMap n p) ∧
              (A.leaf n p).Shaped ε ∧
              ∀ x, Small ((A.C + A.B) * Real.exp (p.share * A.width n)) ((A.leaf n p).sig x) := by
  obtain ⟨L⟩ := low_exists (K := K) hD
  obtain ⟨B, hB, hlo⟩ := L.bound_signal
  obtain ⟨v₀, hv₀, C, hC, b, hb, hshapes⟩ :=
    exists_tree_shapes (K := K) t (zero_lt_one.trans hD) hB hε
  obtain ⟨δ, hδ_v0, hδ_low⟩ := exists_common_delta L hv₀
  refine ⟨L, v₀, hv₀, b, hb, fun m hm => ?_⟩
  obtain ⟨S, hS⟩ := hshapes m hm
  let A : TreeAlphabet K t D :=
    { L := L
      v₀ := v₀
      hv₀ := hv₀
      q := m * b
      hq := Nat.mul_pos hm hb
      δ := δ
      hδ_v0 := hδ_v0
      hδ_low := hδ_low
      S := S
      B := B
      hB := hB
      hlo := fun z => hlo z
      C := C
      hC := hC
      ε := ε
      hε := hε
      bounds := hS }
  refine ⟨A, rfl, rfl, fun n => ⟨A.log_card_rootQuot n, fun p =>
    ⟨A.leaf_width n p, A.leafDigitMap_bijective n p, A.leaf_shaped n p, A.leaf_small n p⟩⟩⟩

end TreeShaping

end TreeAlphabets

/-! ## Section 5 · Finite Shadows and Tree Terms (`lem:C1-shadow`) -/

section FiniteShadows

/-! ### Strong shadow extensions and series-independent shadow chains -/

/-- Strong shadow extension: two-sided cost accounting
`S.cost + seed ≤ (S.comap proj ⊔ e).cost ≤ S.cost + seed + δ` for every reading `S` on `A`. -/
structure ShadowExt {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {B : Env Y} (A : Env X) (proj : Y → X)
    (e : Read L (fun _ => B)) (seed δ : ℝ) : Prop where
  loc : B.Local A proj
  ub {r s : Read L (fun _ => A)} {d : Asymptotic u} :
    (r.comap (fun _ => proj)).UB (s.comap (fun _ => proj) ⊔ e) d →
    r.UB s (d + Asymptotic.const u δ)
  cost_ge (S : Read L (fun _ => A)) :
    S.cost + Asymptotic.const u seed ≤ (S.comap (fun _ => proj) ⊔ e).cost
  cost_le (S : Read L (fun _ => A)) :
    (S.comap (fun _ => proj) ⊔ e).cost ≤ S.cost + Asymptotic.const u (seed + δ)

namespace ShadowExt

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}

lemma loc_ev {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y} {proj : Y → X} {e : Read L (fun _ => B)} {seed δ : ℝ}
    (h : ShadowExt A proj e seed δ) : ∀ᶠ _ in (u : Filter ι), B.Local A proj :=
  .of_forall fun _ => h.loc

lemma refl {X : Type} [Finite X] [Nonempty X] (A : Env X) :
    ShadowExt A id (⊥ : Read L (fun _ => A)) 0 0 where
  loc := fun _ _ _ h => h
  ub := fun h => by simpa [Read.comap_id] using h
  cost_ge S := by simp [Read.comap_id]
  cost_le S := by simp [Read.comap_id]

lemma comp {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
    {A : Env X} {B : Env Y} {C : Env Z}
    {f : Y → X} {g : Z → Y} {e₁ : Read L (fun _ => B)} {e₂ : Read L (fun _ => C)}
    {seed₁ δ₁ seed₂ δ₂ : ℝ}
    (h₁ : ShadowExt A f e₁ seed₁ δ₁) (h₂ : ShadowExt B g e₂ seed₂ δ₂) :
    ShadowExt A (fun z => f (g z)) (e₁.comap (fun _ => g) ⊔ e₂) (seed₁ + seed₂) (δ₁ + δ₂) where
  loc := h₁.loc.comp h₂.loc
  ub {r s d} hyp := by
    rw [map_add, add_comm (Asymptotic.const u δ₁), ← add_assoc]
    refine h₁.ub <| h₂.ub ?_
    rwa [Read.comap_sup h₂.loc_ev, Read.comap_comap h₁.loc_ev h₂.loc_ev,
      Read.comap_comap h₁.loc_ev h₂.loc_ev, sup_assoc]
  cost_ge S := by
    have hA := h₁.cost_ge S
    have hB := h₂.cost_ge (S.comap (fun _ => f) ⊔ e₁)
    rw [Read.comap_sup h₂.loc_ev, Read.comap_comap h₁.loc_ev h₂.loc_ev, sup_assoc] at hB
    rw [map_add, ← add_assoc]
    exact (add_le_add hA le_rfl).trans hB
  cost_le S := by
    have hA := h₁.cost_le S
    have hB := h₂.cost_le (S.comap (fun _ => f) ⊔ e₁)
    rw [Read.comap_sup h₂.loc_ev, Read.comap_comap h₁.loc_ev h₂.loc_ev, sup_assoc] at hB
    have hadd : Asymptotic.const u (seed₁ + δ₁) + Asymptotic.const u (seed₂ + δ₂) =
        Asymptotic.const u (seed₁ + seed₂ + (δ₁ + δ₂)) := by
      rw [← map_add]; congr 1; ring
    refine hB.trans ?_
    calc (S.comap (fun _ => f) ⊔ e₁).cost + Asymptotic.const u (seed₂ + δ₂)
        ≤ (S.cost + Asymptotic.const u (seed₁ + δ₁)) + Asymptotic.const u (seed₂ + δ₂) :=
          add_le_add hA le_rfl
      _ = S.cost + Asymptotic.const u (seed₁ + seed₂ + (δ₁ + δ₂)) := by
          rw [add_assoc, hadd]

lemma comap_iso {X Y Y' : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    [Finite Y'] [Nonempty Y'] {A : Env X} {B : Env Y} {B' : Env Y'}
    {proj : Y → X} {e : Read L (fun _ => B)} {seed δ : ℝ}
    (h : ShadowExt A proj e seed δ) (iso : Y' ≃ Y) (hiso : B'.IsIso B iso) :
    ShadowExt (B := B') A (fun y' => proj (iso y'))
      (e.comap (B := fun _ => B') (fun _ => iso)) seed δ := by
  have hloc : B'.Local B iso := fun I x₁ x₂ h1 => (hiso I x₁ x₂).mp h1
  have hloc_ev : ∀ᶠ _ in (u : Filter ι), B'.Local B iso := .of_forall fun _ => hloc
  have hiso_ev : ∀ᶠ _ in (u : Filter ι), B'.IsIso B iso := .of_forall fun _ => hiso
  have hinv_loc : B.Local B' iso.symm := fun I x₁ x₂ h1 => by
    rw [← iso.apply_symm_apply x₁, ← iso.apply_symm_apply x₂] at h1
    exact (hiso I (iso.symm x₁) (iso.symm x₂)).mpr h1
  have hinv_ev : ∀ᶠ _ in (u : Filter ι), B.Local B' iso.symm := .of_forall fun _ => hinv_loc
  have hcomp_ev : ∀ᶠ _ in (u : Filter ι), B'.Local A (fun y' => proj (iso y')) :=
    .of_forall fun _ => h.loc.comp hloc
  refine ⟨h.loc.comp hloc, ?_, ?_, ?_⟩
  · intro r s d hub
    refine h.ub ?_
    have h1 := hub.comap hinv_ev
    rw [Read.comap_sup hinv_ev, Read.comap_comap hcomp_ev hinv_ev,
      Read.comap_comap hcomp_ev hinv_ev, Read.comap_comap hloc_ev hinv_ev] at h1
    have hid : (fun (_ : ι) (z : Y) => iso (iso.symm z)) = fun _ => id := by
      funext _ z; simp
    have hp : (fun (_ : ι) (z : Y) => proj (iso (iso.symm z))) = fun _ => proj := by
      funext _ z; simp
    rw [hp, hid, Read.comap_id] at h1
    exact h1
  · intro S
    have hc : ((S.comap (fun _ => proj) ⊔ e).comap (B := fun _ => B') (fun _ => iso)).cost =
        (S.comap (fun _ => proj) ⊔ e).cost := Read.cost_comap hiso_ev _
    rw [Read.comap_sup hloc_ev, Read.comap_comap h.loc_ev hloc_ev] at hc
    rw [hc]
    exact h.cost_ge S
  · intro S
    have hc : ((S.comap (fun _ => proj) ⊔ e).comap (B := fun _ => B') (fun _ => iso)).cost =
        (S.comap (fun _ => proj) ⊔ e).cost := Read.cost_comap hiso_ev _
    rw [Read.comap_sup hloc_ev, Read.comap_comap h.loc_ev hloc_ev] at hc
    rw [hc]
    exact h.cost_le S

/-- Fresh-variable tap forms a `ShadowExt` with exact seed `J.width(max(p, 0)) * log |Y|`. -/
theorem fresh_tap {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (A : Env X) (J : Sector) (p : Plane) {I : Sector}
    (g : X × Y → Z) (hg : (A.prod (Env.atom J Y)).Typed I g)
    (hr : ∀ x, Function.Injective (fun y => g (x, y))) {δ : ℝ}
    (hδ : I.width (fun r => max (temp r p) 0) * Real.log (Set.range g).ncard -
          J.width (fun r => max (temp r p) 0) * Real.log (Nat.card Y) ≤ δ) :
    ShadowExt A Prod.fst (Read.tap p (fun _ => g) : Read L (fun _ => A.prod (Env.atom J Y)))
      (J.width (fun r => max (temp r p) 0) * Real.log (Nat.card Y)) δ := by
  set seed := J.width (fun r => max (temp r p) 0) * Real.log (Nat.card Y)
  set price := I.width (fun r => max (temp r p) 0) * Real.log (Set.range g).ncard
  let E : Read L (fun _ => A.prod (Env.atom J Y)) := Read.tap p (fun _ => g)
  let D : Read L (fun _ => A) := Read.tap p (fun _ => id)
  let T : Read L (fun _ => Env.atom J Y) := Read.tap p (fun _ => id)
  have ht : T.right (fun _ => A) ≤ E ⊔ D.left (fun _ => Env.atom J Y) := by
    unfold Read.right Read.left T D E
    rw [Read.comap_tap (.of_forall fun _ => Env.local_snd),
      Read.comap_tap (.of_forall fun _ => Env.local_fst)]
    refine Read.le_iff.mpr fun W z => ?_
    simp only [World.sees_sup, World.sees_tap, id_eq]
    rintro ⟨⟨ha, he⟩, -, hd⟩
    refine ⟨ha, (he.pair hd).of_factors <| .of_forall fun i w v h => hr (z i w).1 ?_⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact h₁.trans (by rw [h₂])
  have hT_cost : T.cost = Asymptotic.const u seed := by
    unfold T
    rw [Read.cost_tap_atom, Asymptotic.mk_const]
  have he_ub : E.UB ⊥ (Asymptotic.const u price) := by
    simpa [Asymptotic.mk_const] using Read.tap_ub (L := L) p 0 (.of_forall fun _ => hg)
  have hext := SectorTap.Extension.fresh_tap L J p g hg hr hδ
  refine ⟨hext.loc, fun h => hext.ub h, fun S => ?_, fun S => ?_⟩
  · have hdec := Read.cost_decouple' (S := S) (T := T) (R := S.left (fun _ => Env.atom J Y) ⊔ E)
      le_sup_left D (ht.trans (sup_le (le_sup_of_le_left le_sup_right) le_sup_right))
    rwa [hT_cost] at hdec
  · have h1 : (S.left (fun _ => Env.atom J Y) ⊔ E).UB
        (S.left (fun _ => Env.atom J Y)) (Asymptotic.const u price) := by
      have hsup := he_ub.sup_left (S.left (fun _ => Env.atom J Y))
      simpa [sup_bot_eq] using hsup
    have h2 := h1.cost
    rw [Read.cost_left] at h2
    exact h2.trans (add_le_add le_rfl (Asymptotic.const_le.mpr (by linarith)))

/-- Perturbation lower bound (`[Prices, lem:E-perturbation]`):
`R.cost - δ ≤ (R.comap proj ⊔ e).cost - e.cost`. -/
lemma perturb_ge {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y} {proj : Y → X} {e : Read L (fun _ => B)} {seed δ : ℝ}
    (h : ShadowExt A proj e seed δ) (R : Read L (fun _ => A)) :
    R.cost - Asymptotic.const u δ ≤ (R.comap (fun _ => proj) ⊔ e).cost - e.cost := by
  have h1 := h.cost_ge R
  have h2 := h.cost_le ⊥
  rw [Read.comap_bot h.loc_ev, bot_sup_eq, Read.cost_bot, zero_add, map_add] at h2
  have h3 : R.cost + Asymptotic.const u seed + e.cost ≤
      (R.comap (fun _ => proj) ⊔ e).cost + (Asymptotic.const u seed + Asymptotic.const u δ) :=
    add_le_add h1 h2
  have h4 : (R.cost + e.cost) + Asymptotic.const u seed ≤
      ((R.comap (fun _ => proj) ⊔ e).cost + Asymptotic.const u δ) + Asymptotic.const u seed := by
    calc (R.cost + e.cost) + Asymptotic.const u seed
        = R.cost + Asymptotic.const u seed + e.cost := by
          rw [add_assoc, add_comm e.cost, ← add_assoc]
      _ ≤ (R.comap (fun _ => proj) ⊔ e).cost + (Asymptotic.const u seed + Asymptotic.const u δ) := h3
      _ = ((R.comap (fun _ => proj) ⊔ e).cost + Asymptotic.const u δ) + Asymptotic.const u seed := by
          rw [add_comm (Asymptotic.const u seed), ← add_assoc]
  have h5 : R.cost + e.cost ≤ (R.comap (fun _ => proj) ⊔ e).cost + Asymptotic.const u δ :=
    le_of_add_le_add_right h4
  have h6 : R.cost - Asymptotic.const u δ + e.cost ≤ (R.comap (fun _ => proj) ⊔ e).cost := by
    rw [sub_add_eq_add_sub, sub_le_iff_le_add]
    exact h5
  exact le_sub_iff_add_le.mpr h6

/-- Perturbation upper bound (`[Prices, lem:E-perturbation]`):
`(R.comap proj ⊔ e).cost - e.cost ≤ R.cost + δ`. -/
lemma perturb_le {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y} {proj : Y → X} {e : Read L (fun _ => B)} {seed δ : ℝ}
    (h : ShadowExt A proj e seed δ) (R : Read L (fun _ => A)) :
    (R.comap (fun _ => proj) ⊔ e).cost - e.cost ≤ R.cost + Asymptotic.const u δ := by
  have h1 := h.cost_le R
  have h2 := h.cost_ge ⊥
  rw [Read.comap_bot h.loc_ev, bot_sup_eq, Read.cost_bot, zero_add] at h2
  rw [map_add] at h1
  have h3 : (R.comap (fun _ => proj) ⊔ e).cost + Asymptotic.const u seed ≤
      (R.cost + Asymptotic.const u δ + e.cost) + Asymptotic.const u seed := by
    calc (R.comap (fun _ => proj) ⊔ e).cost + Asymptotic.const u seed
        ≤ (R.cost + (Asymptotic.const u seed + Asymptotic.const u δ)) + Asymptotic.const u seed :=
          add_le_add h1 le_rfl
      _ = (R.cost + Asymptotic.const u δ + Asymptotic.const u seed) + Asymptotic.const u seed := by
          rw [add_comm (Asymptotic.const u seed) (Asymptotic.const u δ), ← add_assoc]
      _ ≤ (R.cost + Asymptotic.const u δ + e.cost) + Asymptotic.const u seed :=
          add_le_add (add_le_add le_rfl h2) le_rfl
  exact sub_le_iff_le_add.mpr (le_of_add_le_add_right h3)

end ShadowExt

/-- Series-independent finite chain of fresh shadow steps over `A : Env X`, adding auxiliary
alphabet `Aux` with environment `auxEnv`. Sites are fixed independently of `L : Series u`
and can be dilated by any nonnegative scale `s ≥ 0`. -/
inductive ShadowChain {X : Type} [Finite X] [Nonempty X] (A : Env X) :
    (Aux : Type) → [Finite Aux] → [Nonempty Aux] → Env Aux → Type 1
  | nil : ShadowChain A Unit (Env.atom TreeAngle.allSec Unit)
  | step {Aux Y : Type} [Finite Aux] [Nonempty Aux] [Finite Y] [Nonempty Y]
      {auxEnv : Env Aux} (c : ShadowChain A Aux auxEnv)
      {Z : Type} (J I : Sector) (p : Plane)
      (g : (X × Aux) × Y → Z)
      (hg : ((A.prod auxEnv).prod (Env.atom J Y)).Typed I g)
      (hinj : ∀ x, Function.Injective (fun y => g (x, y)))
      (δ : ℝ)
      (hδ : I.width (fun r => max (temp r p) 0) * Real.log (Set.range g).ncard -
            J.width (fun r => max (temp r p) 0) * Real.log (Nat.card Y) ≤ δ) :
      ShadowChain A (Aux × Y) (auxEnv.prod (Env.atom J Y))

namespace ShadowChain

private def assocL {X A B : Type} : X × (A × B) ≃ (X × A) × B where
  toFun z := ((z.1, z.2.1), z.2.2)
  invFun z := (z.1.1, (z.1.2, z.2))
  left_inv _ := rfl
  right_inv _ := rfl

private lemma assocL_isIso {X A B : Type} (E₁ : Env X) (E₂ : Env A) (E₃ : Env B) :
    (E₁.prod (E₂.prod E₃)).IsIso ((E₁.prod E₂).prod E₃) assocL := by
  intro r x y
  constructor
  · intro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
  · intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

/-- Total seed capacity of a `ShadowChain` at scale `1`. -/
def seed {X Aux : Type} [Finite X] [Nonempty X] [Finite Aux] [Nonempty Aux]
    {A : Env X} {auxEnv : Env Aux} : ShadowChain A Aux auxEnv → ℝ
  | .nil => 0
  | @ShadowChain.step _ _ _ _ _ Y _ _ _ _ _ c _ J _ p _ _ _ _ _ =>
      c.seed + J.width (fun r => max (temp r p) 0) * Real.log (Nat.card Y)

/-- Total perturbation error of a `ShadowChain` at scale `1`. -/
def err {X Aux : Type} [Finite X] [Nonempty X] [Finite Aux] [Nonempty Aux]
    {A : Env X} {auxEnv : Env Aux} : ShadowChain A Aux auxEnv → ℝ
  | .nil => 0
  | @ShadowChain.step _ _ _ _ _ _ _ _ _ _ _ c _ _ _ _ _ _ _ δ _ => c.err + δ

/-- Realize a `ShadowChain` as a reading on `A.prod auxEnv` for any `L : Series u` and scale `s`. -/
def read {ι : Type} {u : Ultrafilter ι} (L : Series u) (s : ℝ)
    {X Aux : Type} [Finite X] [Nonempty X] [Finite Aux] [Nonempty Aux]
    {A : Env X} {auxEnv : Env Aux} :
    ShadowChain A Aux auxEnv → Read L (fun _ => A.prod auxEnv)
  | .nil => ⊥
  | @ShadowChain.step _ _ _ _ _ Y _ _ _ _ auxEnv' c _ J _ p g _ _ _ _ =>
      let E_step : Read L (fun _ => (A.prod auxEnv').prod (Env.atom J Y)) :=
        (c.read L s).comap (fun _ => Prod.fst) ⊔ Read.tap (s • p) (fun _ => g)
      E_step.comap (fun _ => assocL)

lemma read_zero {ι : Type} {u : Ultrafilter ι} (L : Series u)
    {X Aux : Type} [Finite X] [Nonempty X] [Finite Aux] [Nonempty Aux]
    {A : Env X} {auxEnv : Env Aux} (c : ShadowChain A Aux auxEnv) :
    c.read L 0 = ⊥ := by
  induction c with
  | nil => rfl
  | step c J I p g hg hinj δ hδ ih =>
    rename_i Aux' Y _ _ _ _ auxEnv' Z
    have hloc_a : (A.prod (auxEnv'.prod (Env.atom J Y))).Local
        ((A.prod auxEnv').prod (Env.atom J Y)) assocL :=
      fun I x y h => (assocL_isIso A auxEnv' (Env.atom J Y) I x y).mp h
    simp only [read, ih, zero_smul, Read.tap_zero,
      Read.comap_bot (.of_forall fun _ => Env.local_fst), bot_sup_eq,
      Read.comap_bot (.of_forall fun _ => hloc_a)]

private lemma width_max_smul {I : Sector} {p : Plane} {s : ℝ} (hs : 0 ≤ s) :
    I.width (fun r => max (temp r (s • p)) 0) = s * I.width (fun r => max (temp r p) 0) := by
  have heq : (fun r => max (temp r (s • p)) 0) = fun r => s * max (temp r p) 0 := by
    funext r
    rw [temp_smul, mul_max_of_nonneg _ _ hs, mul_zero]
  rw [heq]
  exact MeasureTheory.integral_const_mul s _

/-- Every `ShadowChain` yields a `ShadowExt` at any scale `s ≥ 0` in any `Series u`. -/
theorem shadowExt {ι : Type} {u : Ultrafilter ι} (L : Series u)
    {X Aux : Type} [Finite X] [Nonempty X] [Finite Aux] [Nonempty Aux]
    {A : Env X} {auxEnv : Env Aux} (c : ShadowChain A Aux auxEnv) {s : ℝ} (hs : 0 ≤ s) :
    ShadowExt A Prod.fst (c.read L s) (s * c.seed) (s * c.err) := by
  induction c with
  | nil =>
    have hiso : (A.prod (Env.atom TreeAngle.allSec Unit)).IsIso A (Equiv.prodPUnit X) := by
      intro r x y
      constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, fun _ => rfl⟩
    have hloc : (A.prod (Env.atom TreeAngle.allSec Unit)).Local A (Equiv.prodPUnit X) :=
      fun I x y h => (hiso I x y).mp h
    have h1 := (ShadowExt.refl (L := L) A).comap_iso (Equiv.prodPUnit X) hiso
    rw [Read.comap_bot (.of_forall fun _ => hloc)] at h1
    simpa [seed, err, read] using h1
  | step c J I p g hg hinj δ hδ ih =>
    rename_i Aux' Y _ _ _ _ auxEnv' Z
    have hstep : ShadowExt (A.prod auxEnv') Prod.fst
        (Read.tap (s • p) (fun _ => g) : Read L (fun _ => (A.prod auxEnv').prod (Env.atom J Y)))
        (s * (J.width (fun r => max (temp r p) 0) * Real.log (Nat.card Y))) (s * δ) := by
      have h1 := ShadowExt.fresh_tap (L := L) (A.prod auxEnv') J (s • p) g hg hinj (δ := s * δ) (by
        rw [width_max_smul hs, width_max_smul hs, mul_assoc, mul_assoc, ← mul_sub]
        exact mul_le_mul_of_nonneg_left hδ hs)
      rwa [width_max_smul hs, mul_assoc] at h1
    have hcomp := ih.comp hstep
    have hiso := hcomp.comap_iso assocL (assocL_isIso A auxEnv' (Env.atom J Y))
    have hf : (fun y' : X × (Aux' × Y) => (assocL y').1.1) = Prod.fst := rfl
    rw [hf] at hiso
    simpa [seed, err, read, mul_add] using hiso

/-- Pull back a `ShadowChain` along any local map `f : W → X` with identical `Aux`, `auxEnv`,
`seed`, and `err`. -/
def pullback {X W Aux : Type} [Finite X] [Nonempty X] [Finite W] [Nonempty W]
    [Finite Aux] [Nonempty Aux] {A : Env X} {B : Env W} {auxEnv : Env Aux}
    {f : W → X} (hf : B.Local A f) :
    ShadowChain A Aux auxEnv → ShadowChain B Aux auxEnv
  | .nil => .nil
  | @ShadowChain.step _ _ _ _ _ Y _ _ _ _ auxEnv' c Z J I p g hg hinj δ hδ =>
      let g' : (W × _) × Y → Z := fun z => g ((f z.1.1, z.1.2), z.2)
      have hg' : ((B.prod auxEnv').prod (Env.atom J Y)).Typed I g' := fun _ _ h =>
        hg ⟨⟨hf h.1.1, h.1.2⟩, h.2⟩
      have hinj' : ∀ w, Function.Injective (fun y => g' (w, y)) := fun w => hinj (f w.1, w.2)
      have hδ' : I.width (fun r => max (temp r p) 0) * Real.log (Set.range g').ncard -
            J.width (fun r => max (temp r p) 0) * Real.log (Nat.card Y) ≤ δ := by
        have hsub : Set.range g' ⊆ Set.range g := by
          rintro _ ⟨z, rfl⟩; exact ⟨((f z.1.1, z.1.2), z.2), rfl⟩
        have hpos : (0 : ℝ) < (Set.range g').ncard := by
          have hne : (Set.range g').Nonempty := Set.range_nonempty g'
          have hfin : (Set.range g').Finite := Set.toFinite _
          exact_mod_cast (Set.ncard_pos hfin).mpr hne
        have hle_nc : (Set.range g').ncard ≤ (Set.range g).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
        have hlog : Real.log (Set.range g').ncard ≤ Real.log (Set.range g).ncard :=
          Real.log_le_log hpos (by exact_mod_cast hle_nc)
        have hw : 0 ≤ I.width (fun r => max (temp r p) 0) :=
          I.width_nonneg fun _ _ => le_max_right _ _
        linarith [mul_le_mul_of_nonneg_left hlog hw]
      .step (c.pullback hf) J I p g' hg' hinj' δ hδ'

lemma pullback_seed {X W Aux : Type} [Finite X] [Nonempty X] [Finite W] [Nonempty W]
    [Finite Aux] [Nonempty Aux] {A : Env X} {B : Env W} {auxEnv : Env Aux}
    {f : W → X} (hf : B.Local A f) (c : ShadowChain A Aux auxEnv) :
    (c.pullback hf).seed = c.seed := by
  induction c with
  | nil => rfl
  | step c _ _ _ _ _ _ _ _ ih => simp [pullback, seed, ih]

lemma pullback_err {X W Aux : Type} [Finite X] [Nonempty X] [Finite W] [Nonempty W]
    [Finite Aux] [Nonempty Aux] {A : Env X} {B : Env W} {auxEnv : Env Aux}
    {f : W → X} (hf : B.Local A f) (c : ShadowChain A Aux auxEnv) :
    (c.pullback hf).err = c.err := by
  induction c with
  | nil => rfl
  | step c _ _ _ _ _ _ _ _ ih => simp [pullback, err, ih]

lemma pullback_read {ι : Type} {u : Ultrafilter ι} (L : Series u) (s : ℝ)
    {X W Aux : Type} [Finite X] [Nonempty X] [Finite W] [Nonempty W]
    [Finite Aux] [Nonempty Aux] {A : Env X} {B : Env W} {auxEnv : Env Aux}
    {f : W → X} (hf : B.Local A f) (c : ShadowChain A Aux auxEnv) :
    (c.pullback hf).read L s = (c.read L s).comap (fun _ z => (f z.1, z.2)) := by
  induction c with
  | nil =>
    have hloc : (B.prod (Env.atom TreeAngle.allSec Unit)).Local
        (A.prod (Env.atom TreeAngle.allSec Unit)) (fun z => (f z.1, z.2)) :=
      fun _ _ _ h => ⟨hf h.1, h.2⟩
    simp [pullback, read, Read.comap_bot (.of_forall fun _ => hloc)]
  | step c J I p g hg hinj δ hδ ih =>
    rename_i Aux' Y _ _ _ _ auxEnv' Z
    have hloc1 : (B.prod auxEnv').Local (A.prod auxEnv') (fun z => (f z.1, z.2)) :=
      fun _ _ _ h => ⟨hf h.1, h.2⟩
    have hloc_map : (B.prod (auxEnv'.prod (Env.atom J Y))).Local
        (A.prod (auxEnv'.prod (Env.atom J Y))) (fun z => (f z.1, z.2)) :=
      fun _ _ _ h => ⟨hf h.1, h.2⟩
    have hloc_a : (B.prod (auxEnv'.prod (Env.atom J Y))).Local
        ((B.prod auxEnv').prod (Env.atom J Y)) assocL :=
      fun I x y h => (assocL_isIso B auxEnv' (Env.atom J Y) I x y).mp h
    have hloc_aA : (A.prod (auxEnv'.prod (Env.atom J Y))).Local
        ((A.prod auxEnv').prod (Env.atom J Y)) assocL :=
      fun I x y h => (assocL_isIso A auxEnv' (Env.atom J Y) I x y).mp h
    have hloc_fa : (B.prod (auxEnv'.prod (Env.atom J Y))).Local (B.prod auxEnv')
        (fun z => (assocL z).1) :=
      fun _ _ _ h => ⟨h.1, h.2.1⟩
    simp only [pullback, read, ih]
    rw [Read.comap_comap (.of_forall fun _ => hloc_aA) (.of_forall fun _ => hloc_map),
      Read.comap_sup (.of_forall fun _ => hloc_a),
      Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hloc_a),
      Read.comap_comap (.of_forall fun _ => hloc1) (.of_forall fun _ => hloc_fa),
      Read.comap_tap (.of_forall fun _ => hloc_a)]
    have hcomp1 : (B.prod (auxEnv'.prod (Env.atom J Y))).Local
        ((A.prod auxEnv').prod (Env.atom J Y))
        (fun z => assocL (f z.1, z.2)) :=
      fun I x y h => (assocL_isIso A auxEnv' (Env.atom J Y) I _ _).mp (hloc_map h)
    rw [Read.comap_sup (.of_forall fun _ => hcomp1),
      Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hcomp1),
      Read.comap_tap (.of_forall fun _ => hcomp1)]
    rfl

/-- Commuting diamond comparison between two `ShadowChain`s over the same base `A : Env X`:
if seeing `R₂` (on `c₂`) implies seeing `R₁` (on `c₁`) on the joint product `X × Aux₁ × Aux₂`
whenever both chains are seen, then the incremental cost of `R₁` is bounded by that of `R₂`
plus `s * (c₁.err + c₂.err)`. -/
theorem diamond_cost_le {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ} (hs : 0 ≤ s)
    {X Aux₁ Aux₂ : Type} [Finite X] [Nonempty X] [Finite Aux₁] [Nonempty Aux₁]
    [Finite Aux₂] [Nonempty Aux₂] {A : Env X} {auxEnv₁ : Env Aux₁} {auxEnv₂ : Env Aux₂}
    (c₁ : ShadowChain A Aux₁ auxEnv₁) (c₂ : ShadowChain A Aux₂ auxEnv₂)
    (R₁ : Read L (fun _ => A.prod auxEnv₁)) (R₂ : Read L (fun _ => A.prod auxEnv₂))
    (hagree : ∀ (W : World L) (z : W.Val (fun _ => X × (Aux₁ × Aux₂))),
      W.Sees (c₁.read L s) (fun i w => ((z i w).1, (z i w).2.1)) →
      W.Sees (c₂.read L s) (fun i w => ((z i w).1, (z i w).2.2)) →
      W.Sees R₂ (fun i w => ((z i w).1, (z i w).2.2)) →
      W.Sees R₁ (fun i w => ((z i w).1, (z i w).2.1))) :
    (R₁ ⊔ c₁.read L s).cost - (c₁.read L s).cost ≤
      (R₂ ⊔ c₂.read L s).cost - (c₂.read L s).cost +
        Asymptotic.const u (s * (c₁.err + c₂.err)) := by
  let c₂' : ShadowChain (A.prod auxEnv₁) Aux₂ auxEnv₂ := c₂.pullback Env.local_fst
  let c₁' : ShadowChain (A.prod auxEnv₂) Aux₁ auxEnv₁ := c₁.pullback Env.local_fst
  have hext₂ := c₂'.shadowExt L hs
  have hext₁ := c₁'.shadowExt L hs
  rw [pullback_err] at hext₂ hext₁
  rw [pullback_read] at hext₂ hext₁
  let swap : (X × Aux₁) × Aux₂ ≃ (X × Aux₂) × Aux₁ :=
    { toFun := fun z => ((z.1.1, z.2), z.1.2)
      invFun := fun z => ((z.1.1, z.2), z.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hswap_iso : ((A.prod auxEnv₁).prod auxEnv₂).IsIso ((A.prod auxEnv₂).prod auxEnv₁) swap := by
    intro r x y; constructor
    · intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
    · intro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
  let E_joint : Read L (fun _ => (A.prod auxEnv₁).prod auxEnv₂) :=
    (c₁.read L s).comap (fun _ => Prod.fst) ⊔
      (c₂.read L s).comap (fun _ z => (z.1.1, z.2))
  let E_joint' : Read L (fun _ => (A.prod auxEnv₂).prod auxEnv₁) :=
    (c₂.read L s).comap (fun _ => Prod.fst) ⊔
      (c₁.read L s).comap (fun _ z => (z.1.1, z.2))
  have hswap_loc : ((A.prod auxEnv₁).prod auxEnv₂).Local ((A.prod auxEnv₂).prod auxEnv₁) swap :=
    fun I x y h => (hswap_iso I x y).mp h
  have hloc_p1' : ((A.prod auxEnv₂).prod auxEnv₁).Local (A.prod auxEnv₁) (fun z => (z.1.1, z.2)) :=
    fun _ _ _ h => ⟨h.1.1, h.2⟩
  have hE_swap : E_joint'.comap (fun _ => swap) = E_joint := by
    dsimp only [E_joint, E_joint']
    rw [Read.comap_sup (.of_forall fun _ => hswap_loc),
      Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hswap_loc),
      Read.comap_comap (.of_forall fun _ => hloc_p1')
        (.of_forall fun _ => hswap_loc), sup_comm]
    rfl
  -- Compare `(R₁.comap Prod.fst ⊔ E_joint)` with `(R₂.comap (z.1.1, z.2) ⊔ E_joint)`.
  have hle_joint : R₁.comap (fun _ => Prod.fst) ⊔ E_joint ≤
      R₂.comap (fun _ z => (z.1.1, z.2)) ⊔ E_joint := by
    refine Read.le_iff.mpr fun W y hy => ?_
    have ha : W.Assigns (fun _ => (A.prod auxEnv₁).prod auxEnv₂) y := hy.assigns
    have hloc1 : ((A.prod auxEnv₁).prod auxEnv₂).Local (A.prod auxEnv₁) Prod.fst := Env.local_fst
    have hloc2 : ((A.prod auxEnv₁).prod auxEnv₂).Local (A.prod auxEnv₂) (fun z => (z.1.1, z.2)) :=
      fun _ _ _ h => ⟨h.1.1, h.2⟩
    have hy2 : W.Sees (R₂.comap (fun _ z => (z.1.1, z.2)) :
        Read L (fun _ => (A.prod auxEnv₁).prod auxEnv₂)) y := (World.sees_sup.mp hy).1
    have hyE : W.Sees E_joint y := (World.sees_sup.mp hy).2
    have hE1 : W.Sees ((c₁.read L s).comap (fun _ => Prod.fst) :
        Read L (fun _ => (A.prod auxEnv₁).prod auxEnv₂)) y := (World.sees_sup.mp hyE).1
    have hE2 : W.Sees ((c₂.read L s).comap (fun _ z => (z.1.1, z.2)) :
        Read L (fun _ => (A.prod auxEnv₁).prod auxEnv₂)) y := (World.sees_sup.mp hyE).2
    have hR2 : W.Sees R₂ (fun i w => ((y i w).1.1, (y i w).2)) :=
      ((World.sees_comap (.of_forall fun _ => hloc2)).mp hy2).2
    have hc1 : W.Sees (c₁.read L s) (fun i w => (y i w).1) :=
      ((World.sees_comap (.of_forall fun _ => hloc1)).mp hE1).2
    have hc2 : W.Sees (c₂.read L s) (fun i w => ((y i w).1.1, (y i w).2)) :=
      ((World.sees_comap (.of_forall fun _ => hloc2)).mp hE2).2
    have hR1 : W.Sees R₁ (fun i w => (y i w).1) :=
      hagree W (fun i w => ((y i w).1.1, ((y i w).1.2, (y i w).2))) hc1 hc2 hR2
    exact World.sees_sup.mpr ⟨(World.sees_comap (.of_forall fun _ => hloc1)).mpr ⟨ha, hR1⟩, hyE⟩
  have hcost_le_joint : (R₁.comap (fun _ => Prod.fst) ⊔ E_joint).cost ≤
      (R₂.comap (fun _ z => (z.1.1, z.2)) ⊔ E_joint).cost :=
    Read.cost_mono hle_joint
  -- Relate both sides to the base costs via `ShadowExt`!
  have h1_ge := hext₂.cost_ge (R₁ ⊔ c₁.read L s)
  have h1_e_le := hext₂.cost_le (c₁.read L s)
  rw [Read.comap_sup (.of_forall fun _ => Env.local_fst), sup_assoc] at h1_ge
  have h2_le := hext₁.cost_le (R₂ ⊔ c₂.read L s)
  have h2_e_ge := hext₁.cost_ge (c₂.read L s)
  rw [Read.comap_sup (.of_forall fun _ => Env.local_fst), sup_assoc] at h2_le
  have hswap_cost_R2 :
      ((R₂.comap (fun _ => Prod.fst) ⊔ E_joint')).cost =
        (R₂.comap (fun _ z => (z.1.1, z.2)) ⊔ E_joint).cost := by
    have hc := Read.cost_comap (.of_forall fun _ => hswap_iso)
      (R₂.comap (fun _ => Prod.fst) ⊔ E_joint')
    rw [Read.comap_sup (.of_forall fun _ => hswap_loc),
      Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hswap_loc),
      hE_swap] at hc
    exact hc.symm
  have hswap_cost_E : E_joint'.cost = E_joint.cost := by
    have hc := Read.cost_comap (.of_forall fun _ => hswap_iso) E_joint'
    rw [hE_swap] at hc
    exact hc.symm
  have hA : (R₁ ⊔ c₁.read L s).cost - (c₁.read L s).cost - Asymptotic.const u (s * c₂.err) ≤
      (R₁.comap (fun _ => Prod.fst) ⊔ E_joint).cost - E_joint.cost := by
    have hdiff := add_le_add h1_ge h1_e_le
    rw [map_add] at hdiff
    have hcancel : (R₁ ⊔ c₁.read L s).cost + E_joint.cost ≤
        (R₁.comap (fun _ => Prod.fst) ⊔ E_joint).cost +
          ((c₁.read L s).cost + Asymptotic.const u (s * c₂.err)) := by
      refine le_of_add_le_add_right (a := Asymptotic.const u (s * c₂'.seed)) ?_
      calc (R₁ ⊔ c₁.read L s).cost + E_joint.cost + Asymptotic.const u (s * c₂'.seed)
          = ((R₁ ⊔ c₁.read L s).cost + Asymptotic.const u (s * c₂'.seed)) + E_joint.cost := by
            rw [add_assoc, add_comm E_joint.cost, ← add_assoc]
        _ ≤ (R₁.comap (fun _ => Prod.fst) ⊔ E_joint).cost +
            ((c₁.read L s).cost + (Asymptotic.const u (s * c₂'.seed) + Asymptotic.const u (s * c₂.err))) := hdiff
        _ = (R₁.comap (fun _ => Prod.fst) ⊔ E_joint).cost +
            ((c₁.read L s).cost + Asymptotic.const u (s * c₂.err)) +
            Asymptotic.const u (s * c₂'.seed) := by abel
    have hsub1 : (R₁ ⊔ c₁.read L s).cost - (c₁.read L s).cost - Asymptotic.const u (s * c₂.err) +
        E_joint.cost ≤ (R₁.comap (fun _ => Prod.fst) ⊔ E_joint).cost := by
      rw [sub_sub, sub_add_eq_add_sub, sub_le_iff_le_add]
      exact hcancel
    exact le_sub_iff_add_le.mpr hsub1
  have hB : (R₂.comap (fun _ z => (z.1.1, z.2)) ⊔ E_joint).cost - E_joint.cost ≤
      (R₂ ⊔ c₂.read L s).cost - (c₂.read L s).cost + Asymptotic.const u (s * c₁.err) := by
    rw [← hswap_cost_R2, ← hswap_cost_E]
    have hdiff := add_le_add h2_le h2_e_ge
    rw [map_add] at hdiff
    have hcancel : (R₂.comap (fun _ => Prod.fst) ⊔ E_joint').cost + (c₂.read L s).cost ≤
        ((R₂ ⊔ c₂.read L s).cost + Asymptotic.const u (s * c₁.err)) + E_joint'.cost := by
      refine le_of_add_le_add_right (a := Asymptotic.const u (s * c₁'.seed)) ?_
      calc (R₂.comap (fun _ => Prod.fst) ⊔ E_joint').cost + (c₂.read L s).cost +
              Asymptotic.const u (s * c₁'.seed)
          = (R₂.comap (fun _ => Prod.fst) ⊔ E_joint').cost +
              ((c₂.read L s).cost + Asymptotic.const u (s * c₁'.seed)) := by rw [add_assoc]
        _ ≤ ((R₂ ⊔ c₂.read L s).cost +
              (Asymptotic.const u (s * c₁'.seed) + Asymptotic.const u (s * c₁.err))) + E_joint'.cost := hdiff
        _ = ((R₂ ⊔ c₂.read L s).cost + Asymptotic.const u (s * c₁.err)) + E_joint'.cost +
              Asymptotic.const u (s * c₁'.seed) := by
            rw [add_comm (Asymptotic.const u (s * c₁'.seed)) (Asymptotic.const u (s * c₁.err)),
              ← add_assoc, add_assoc ((R₂ ⊔ c₂.read L s).cost + _),
              add_comm (Asymptotic.const u (s * c₁'.seed)) E_joint'.cost, ← add_assoc]
    have hsub1 : (R₂.comap (fun _ => Prod.fst) ⊔ E_joint').cost ≤
        ((R₂ ⊔ c₂.read L s).cost - (c₂.read L s).cost + Asymptotic.const u (s * c₁.err)) +
          E_joint'.cost := by
      have : ((R₂ ⊔ c₂.read L s).cost - (c₂.read L s).cost + Asymptotic.const u (s * c₁.err)) +
          E_joint'.cost + (c₂.read L s).cost =
          ((R₂ ⊔ c₂.read L s).cost + Asymptotic.const u (s * c₁.err)) + E_joint'.cost := by
        rw [add_assoc _ E_joint'.cost, add_comm E_joint'.cost, ← add_assoc,
          add_assoc ((R₂ ⊔ c₂.read L s).cost - _), add_comm (Asymptotic.const u (s * c₁.err)),
          ← add_assoc, sub_add_cancel]
      exact le_of_add_le_add_right (this.symm ▸ hcancel)
    exact sub_le_iff_le_add.mpr hsub1
  have hmid : (R₁ ⊔ c₁.read L s).cost - (c₁.read L s).cost - Asymptotic.const u (s * c₂.err) ≤
      (R₂ ⊔ c₂.read L s).cost - (c₂.read L s).cost + Asymptotic.const u (s * c₁.err) :=
    hA.trans ((sub_le_sub_right hcost_le_joint _).trans hB)
  have hadd : Asymptotic.const u (s * c₁.err) + Asymptotic.const u (s * c₂.err) =
      Asymptotic.const u (s * (c₁.err + c₂.err)) := by
    rw [← map_add]; congr 1; ring
  have hfin := sub_le_iff_le_add.mp hmid
  rwa [add_assoc, hadd] at hfin

/-- Compose two `ShadowChain`s `c₁` over `A` and `c₂` over `A.prod auxEnv₁` into a single
`ShadowChain` over `A` with exact additive `seed` and `err`. -/
theorem exists_comp {X Aux₁ Aux₂ : Type} [Finite X] [Nonempty X]
    [Finite Aux₁] [Nonempty Aux₁] [Finite Aux₂] [Nonempty Aux₂]
    {A : Env X} {auxEnv₁ : Env Aux₁} {auxEnv₂ : Env Aux₂}
    (c₁ : ShadowChain A Aux₁ auxEnv₁) (c₂ : ShadowChain (A.prod auxEnv₁) Aux₂ auxEnv₂) :
    ∃ (Aux : Type) (_ : Finite Aux) (_ : Nonempty Aux) (auxEnv : Env Aux)
      (c : ShadowChain A Aux auxEnv) (e : Aux ≃ Aux₁ × Aux₂),
      c.seed = c₁.seed + c₂.seed ∧
      c.err = c₁.err + c₂.err ∧
      auxEnv.IsIso (auxEnv₁.prod auxEnv₂) e ∧
      ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) (s : ℝ),
        c.read L s =
          ((c₁.read L s).comap (fun _ => Prod.fst) ⊔ c₂.read L s).comap
            (fun _ z => ((z.1, (e z.2).1), (e z.2).2)) := by
  induction c₂ with
  | nil =>
    refine ⟨Aux₁, inferInstance, inferInstance, auxEnv₁, c₁, (Equiv.prodPUnit Aux₁).symm,
      by simp [seed], by simp [err], ?_, ?_⟩
    · intro r x y
      constructor
      · intro h; exact ⟨h, fun _ => rfl⟩
      · intro h; exact h.1
    · intro ι u L s
      have hloc : (A.prod auxEnv₁).Local ((A.prod auxEnv₁).prod (Env.atom TreeAngle.allSec Unit))
          (fun z => ((z.1, z.2), ())) :=
        fun _ _ _ h => ⟨h, fun _ => rfl⟩
      simp only [read, sup_bot_eq, Equiv.prodPUnit_symm_apply]
      rw [Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hloc)]
      exact (Read.comap_id (c₁.read L s)).symm
  | step c₂' J I p g hg hinj δ hδ ih =>
    rename_i Aux₂' Y _ _ _ _ auxEnv₂' Z
    obtain ⟨Aux', _, _, auxEnv', c', e', hseed', herr', hiso', hread'⟩ := ih
    let e : Aux' × Y ≃ Aux₁ × (Aux₂' × Y) :=
      { toFun := fun z => ((e' z.1).1, ((e' z.1).2, z.2))
        invFun := fun z => (e'.symm (z.1, z.2.1), z.2.2)
        left_inv := fun z => by simp
        right_inv := fun z => by simp }
    let g' : (X × Aux') × Y → Z := fun z => g (((z.1.1, (e' z.1.2).1), (e' z.1.2).2), z.2)
    have hloc_e' : (A.prod auxEnv').Local ((A.prod auxEnv₁).prod auxEnv₂')
        (fun z => ((z.1, (e' z.2).1), (e' z.2).2)) :=
      fun I x y h => ⟨⟨h.1, ((hiso' I x.2 y.2).mp h.2).1⟩, ((hiso' I x.2 y.2).mp h.2).2⟩
    have hg' : ((A.prod auxEnv').prod (Env.atom J Y)).Typed I g' :=
      fun _ _ h => hg ⟨hloc_e' h.1, h.2⟩
    have hinj' : ∀ w, Function.Injective (fun y => g' (w, y)) :=
      fun w => hinj ((w.1, (e' w.2).1), (e' w.2).2)
    have hrange : Set.range g' = Set.range g := by
      ext v; constructor
      · rintro ⟨z, rfl⟩; exact ⟨(((z.1.1, (e' z.1.2).1), (e' z.1.2).2), z.2), rfl⟩
      · rintro ⟨z, rfl⟩
        refine ⟨((z.1.1.1, e'.symm (z.1.1.2, z.1.2)), z.2), ?_⟩
        simp [g']
    have hδ' : I.width (fun r => max (temp r p) 0) * Real.log (Set.range g').ncard -
        J.width (fun r => max (temp r p) 0) * Real.log (Nat.card Y) ≤ δ := by
      rwa [hrange]
    refine ⟨Aux' × Y, inferInstance, inferInstance, auxEnv'.prod (Env.atom J Y),
      .step c' J I p g' hg' hinj' δ hδ', e,
      by simp [seed, hseed', add_assoc], by simp [err, herr', add_assoc], ?_, ?_⟩
    · intro r x y
      constructor
      · intro h; exact ⟨((hiso' r x.1 y.1).mp h.1).1, ⟨((hiso' r x.1 y.1).mp h.1).2, h.2⟩⟩
      · intro h; exact ⟨(hiso' r x.1 y.1).mpr ⟨h.1, h.2.1⟩, h.2.2⟩
    · intro ι u L s
      have hloc_a : (A.prod (auxEnv'.prod (Env.atom J Y))).Local
          ((A.prod auxEnv').prod (Env.atom J Y)) assocL :=
        fun I x y h => (assocL_isIso A auxEnv' (Env.atom J Y) I x y).mp h
      have hloc_a2 : ((A.prod auxEnv₁).prod (auxEnv₂'.prod (Env.atom J Y))).Local
          (((A.prod auxEnv₁).prod auxEnv₂').prod (Env.atom J Y)) assocL :=
        fun I x y h => (assocL_isIso (A.prod auxEnv₁) auxEnv₂' (Env.atom J Y) I x y).mp h
      have hloc_e : (A.prod (auxEnv'.prod (Env.atom J Y))).Local
          ((A.prod auxEnv₁).prod (auxEnv₂'.prod (Env.atom J Y)))
          (fun z => ((z.1, (e z.2).1), (e z.2).2)) :=
        fun I x y h => ⟨⟨h.1, ((hiso' I x.2.1 y.2.1).mp h.2.1).1⟩,
          ⟨((hiso' I x.2.1 y.2.1).mp h.2.1).2, h.2.2⟩⟩
      have hloc_fa : (A.prod (auxEnv'.prod (Env.atom J Y))).Local (A.prod auxEnv')
          (fun z => (assocL z).1) :=
        fun _ _ _ h => ⟨h.1, h.2.1⟩
      have hloc_fst_a : (A.prod (auxEnv'.prod (Env.atom J Y))).Local
          ((A.prod auxEnv₁).prod auxEnv₂')
          (fun z => (((assocL z).1.1, (e' (assocL z).1.2).1), (e' (assocL z).1.2).2)) :=
        fun I x y h => hloc_e' (hloc_fa h)
      have hloc_a2_e : (A.prod (auxEnv'.prod (Env.atom J Y))).Local
          (((A.prod auxEnv₁).prod auxEnv₂').prod (Env.atom J Y))
          (fun z => assocL ((z.1, (e z.2).1), (e z.2).2)) :=
        fun I x y h => hloc_a2 (hloc_e h)
      simp only [read, hread']
      rw [Read.comap_sup (.of_forall fun _ => hloc_a),
        Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hloc_a),
        Read.comap_comap (.of_forall fun _ => hloc_e') (.of_forall fun _ => hloc_fa),
        Read.comap_sup (.of_forall fun _ => hloc_fst_a),
        Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hloc_fst_a),
        Read.comap_tap (.of_forall fun _ => hloc_a)]
      rw [Read.comap_sup (.of_forall fun _ => hloc_e),
        Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hloc_e),
        Read.comap_comap (.of_forall fun _ => hloc_a2) (.of_forall fun _ => hloc_e),
        Read.comap_sup (.of_forall fun _ => hloc_a2_e),
        Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hloc_a2_e),
        Read.comap_tap (.of_forall fun _ => hloc_a2_e),
        sup_assoc]
      rfl

/-- Combine two independent `ShadowChain`s `c₁, c₂` over the same base `A : Env X`. -/
theorem exists_prod {X Aux₁ Aux₂ : Type} [Finite X] [Nonempty X]
    [Finite Aux₁] [Nonempty Aux₁] [Finite Aux₂] [Nonempty Aux₂]
    {A : Env X} {auxEnv₁ : Env Aux₁} {auxEnv₂ : Env Aux₂}
    (c₁ : ShadowChain A Aux₁ auxEnv₁) (c₂ : ShadowChain A Aux₂ auxEnv₂) :
    ∃ (Aux : Type) (_ : Finite Aux) (_ : Nonempty Aux) (auxEnv : Env Aux)
      (c : ShadowChain A Aux auxEnv) (e : Aux ≃ Aux₁ × Aux₂),
      c.seed = c₁.seed + c₂.seed ∧
      c.err = c₁.err + c₂.err ∧
      auxEnv.IsIso (auxEnv₁.prod auxEnv₂) e ∧
      ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) (s : ℝ),
        c.read L s =
          ((c₁.read L s).comap (fun _ z => (z.1, (e z.2).1)) ⊔
            (c₂.read L s).comap (fun _ z => (z.1, (e z.2).2))) := by
  obtain ⟨Aux, _, _, auxEnv, c, e, hseed, herr, hiso, hread⟩ :=
    c₁.exists_comp (c₂.pullback (B := A.prod auxEnv₁) Env.local_fst)
  refine ⟨Aux, inferInstance, inferInstance, auxEnv, c, e,
    by rwa [pullback_seed] at hseed, by rwa [pullback_err] at herr, hiso, ?_⟩
  intro ι u L s
  have hloc_e : (A.prod auxEnv).Local ((A.prod auxEnv₁).prod auxEnv₂)
      (fun z => ((z.1, (e z.2).1), (e z.2).2)) :=
    fun I x y h => ⟨⟨h.1, ((hiso I x.2 y.2).mp h.2).1⟩, ((hiso I x.2 y.2).mp h.2).2⟩
  have hloc_p2 : ((A.prod auxEnv₁).prod auxEnv₂).Local (A.prod auxEnv₂) (fun z => (z.1.1, z.2)) :=
    fun _ _ _ h => ⟨h.1.1, h.2⟩
  rw [hread L s, pullback_read, Read.comap_sup (.of_forall fun _ => hloc_e),
    Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hloc_e),
    Read.comap_comap (.of_forall fun _ => hloc_p2) (.of_forall fun _ => hloc_e)]

end ShadowChain

/-! ### Finite abelian group shadow chain and integral box shadow chain -/

/-- Two-step `ShadowChain` shadowing `f : X → G` (typed on `c.I`) into a fresh `G`-valued variable
typed on `c.J` with arbitrary error `≤ ε` (`> 0`). -/
theorem exists_groupShadowChain {X G : Type} [Finite X] [Nonempty X] [Finite G] [AddCommGroup G]
    (A : Env X) (c : Cut) (f : X → G) (hf : A.Typed c.I f) {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 < ε) :
    ∃ (Aux : Type) (_ : Finite Aux) (_ : Nonempty Aux) (auxEnv : Env Aux)
      (ch : ShadowChain A Aux auxEnv) (val : X × Aux → G),
      ch.err ≤ ε ∧
      (A.prod auxEnv).Typed c.J val ∧
      ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
        ∀ (W : World L) (z : W.Val (fun _ => X × Aux)), W.Sees (ch.read L s) z →
          W.Has (Probe.mask (I := c.I) c.J 0 (up (s * H)))
            (fun i w => f (z i w).1 - val (z i w)) := by
  obtain ⟨hl, hh⟩ := Sector.le_iff.mp c.le
  let T : Sector := ⟨c.J.lo, c.I.hi, c.J.lt.trans_le hh⟩
  have hTI : T ≤ c.I := Sector.le_iff.mpr ⟨hl, le_rfl⟩
  have hJT : c.J ≤ T := Sector.le_iff.mpr ⟨le_rfl, hh⟩
  let D := c.I.hi - c.I.lo
  have hlogG : 0 ≤ Real.log (Nat.card G) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr Nat.card_pos)
  let σ : ℝ := max 1 (2 * (H * Real.log (Nat.card G) + 1) / ε)
  have hσ_pos : 0 < σ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have herr_half : H * σ⁻¹ * Real.log (Nat.card G) ≤ ε / 2 := by
    have h1 : 2 * (H * Real.log (Nat.card G) + 1) / ε ≤ σ := le_max_right _ _
    have h2 : 2 * (H * Real.log (Nat.card G) + 1) ≤ σ * ε := (div_le_iff₀ hε).mp h1
    have h3 : H * Real.log (Nat.card G) ≤ σ * (ε / 2) := by linarith
    calc H * σ⁻¹ * Real.log (Nat.card G) = (H * Real.log (Nat.card G)) / σ := by ring
      _ ≤ (σ * (ε / 2)) / σ := div_le_div_of_nonneg_right h3 hσ_pos.le
      _ = ε / 2 := mul_div_cancel_left₀ _ hσ_pos.ne'
  obtain ⟨p₁, hp₁, _, hv₁⟩ := SectorTap.exists_site hTI (.inr rfl) le_rfl hH hσ_pos
  obtain ⟨p₂, hp₂, _, hv₂⟩ := SectorTap.exists_site hJT (.inl rfl)
    (sub_le_sub_left hl _ : T.hi - T.lo ≤ D) hH hσ_pos
  let g₁ : (X × Unit) × G → G := fun z => f z.1.1 - z.2
  have hg₁ : ((A.prod (Env.atom TreeAngle.allSec Unit)).prod (Env.atom T G)).Typed c.I g₁ :=
    fun _ _ h => by dsimp [g₁]; rw [hf h.1.1, h.2 hTI]
  have hinj₁ : ∀ x, Function.Injective (fun y => g₁ (x, y)) := fun _ _ _ h => sub_right_injective h
  have hδ₁ : c.I.width (fun r => max (temp r p₁) 0) * Real.log (Set.range g₁).ncard -
      T.width (fun r => max (temp r p₁) 0) * Real.log (Nat.card G) ≤ ε / 2 := by
    have hnc : (Set.range g₁).ncard ≤ Nat.card G := by
      rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    have hpos : (0 : ℝ) < (Set.range g₁).ncard := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty g₁)
    have hlog_le : Real.log (Set.range g₁).ncard ≤ Real.log (Nat.card G) :=
      Real.log_le_log hpos (by exact_mod_cast hnc)
    have hw_nn : 0 ≤ c.I.width (fun r => max (temp r p₁) 0) :=
      c.I.width_nonneg fun _ _ => le_max_right _ _
    have h1 := mul_le_mul_of_nonneg_left hlog_le hw_nn
    have h2 := mul_le_mul_of_nonneg_right hv₁ hlogG
    linarith
  let ch₁ : ShadowChain A (Unit × G) ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G)) :=
    ShadowChain.step ShadowChain.nil T c.I p₁ g₁ hg₁ hinj₁ (ε / 2) hδ₁
  let g₂ : (X × (Unit × G)) × G → G := fun z => z.1.2.2 - z.2
  have hg₂ : ((A.prod ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G))).prod
      (Env.atom c.J G)).Typed T g₂ :=
    fun _ _ h => by dsimp [g₂]; rw [h.1.2.2 le_rfl, h.2 hJT]
  have hinj₂ : ∀ x, Function.Injective (fun y => g₂ (x, y)) := fun _ _ _ h => sub_right_injective h
  have hδ₂ : T.width (fun r => max (temp r p₂) 0) * Real.log (Set.range g₂).ncard -
      c.J.width (fun r => max (temp r p₂) 0) * Real.log (Nat.card G) ≤ ε / 2 := by
    have hnc : (Set.range g₂).ncard ≤ Nat.card G := by
      rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    have hpos : (0 : ℝ) < (Set.range g₂).ncard := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty g₂)
    have hlog_le : Real.log (Set.range g₂).ncard ≤ Real.log (Nat.card G) :=
      Real.log_le_log hpos (by exact_mod_cast hnc)
    have hw_nn : 0 ≤ T.width (fun r => max (temp r p₂) 0) :=
      T.width_nonneg fun _ _ => le_max_right _ _
    have h1 := mul_le_mul_of_nonneg_left hlog_le hw_nn
    have h2 := mul_le_mul_of_nonneg_right hv₂ hlogG
    linarith
  let ch₂ := ShadowChain.step ch₁ c.J T p₂ g₂ hg₂ hinj₂ (ε / 2) hδ₂
  refine ⟨(Unit × G) × G, inferInstance, inferInstance, _, ch₂, fun z => z.2.2,
    by simp [ch₂, ch₁, ShadowChain.err], fun _ _ h => h.2.2 le_rfl, ?_⟩
  intro ι u L s hs W z hz
  have hloc_a2 : (A.prod (((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G)).prod
      (Env.atom c.J G))).Local
      ((A.prod ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G))).prod (Env.atom c.J G))
      ShadowChain.assocL :=
    fun I x y h => (ShadowChain.assocL_isIso A _ _ I x y).mp h
  have h2 := (World.sees_comap (.of_forall fun _ => hloc_a2)).mp hz |>.2
  obtain ⟨h1_comap, htap2⟩ := World.sees_sup.mp h2
  have h1 := (World.sees_comap (.of_forall fun _ => Env.local_fst)).mp h1_comap |>.2
  have hloc_a1 : (A.prod ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G))).Local
      ((A.prod (Env.atom TreeAngle.allSec Unit)).prod (Env.atom T G)) ShadowChain.assocL :=
    fun I x y h => (ShadowChain.assocL_isIso A _ _ I x y).mp h
  have htap1 := (World.sees_sup.mp ((World.sees_comap (.of_forall fun _ => hloc_a1)).mp h1 |>.2)).2
  obtain ⟨ha1, hat1⟩ := World.sees_tap.mp htap1
  obtain ⟨ha2, hat2⟩ := World.sees_tap.mp htap2
  have hm1 : W.Has (Probe.mask (I := c.I) c.J 0 (up (s * H)))
      (fun i w => f (z i w).1 - (z i w).2.1.2) := by
    have hty := ha1.typed (.of_forall fun _ => hg₁)
    have hsite := World.has_tap.mpr ⟨hty, hat1⟩
    rw [← Probe.focus_tap _ c.le] at hsite
    exact (hsite.change_focus c.le (ha1.zero.map fun _ y => g₁ y)).mono
      (Probe.mask_mono c.le fun r hr => by
        rw [temp_up, temp_smul]
        exact mul_le_mul_of_nonneg_left (hp₁ r (hJT hr)) hs)
  have hm2 : W.Has (Probe.mask (I := c.I) c.J 0 (up (s * H)))
      (fun i w => (z i w).2.1.2 - (z i w).2.2) := by
    have hty := ha2.typed (.of_forall fun _ => hg₂.mono hTI)
    have hsite := World.has_tap.mpr ⟨hty, hat2⟩
    rw [← Probe.focus_tap _ c.le] at hsite
    exact (hsite.change_focus c.le (ha2.zero.map fun _ y => g₂ y)).mono
      (Probe.mask_mono c.le fun r hr => by
        rw [temp_up, temp_smul]
        exact mul_le_mul_of_nonneg_left (hp₂ r hr) hs)
  exact (hm1.add hm2).congr (.of_forall fun _ => funext fun _ => sub_add_sub_cancel _ _ _)

/-- Series-independent two-step integral box shadow chain (`SectorTap.exists_cast` lifted to
`ShadowChain`, independent of `L : Series u` and scale `s ≥ 0`). -/
theorem exists_castShadowChain {K X J S : Type} [Field K] [Finite X] [Nonempty X]
    [Finite J] [Finite S] (A : Env X) (b : Module.Basis S ℤ (𝓞 K)) (c : Cut)
    (f : X → J → 𝓞 K) (hf : A.Typed c.I f) {H D R ℓ : ℝ} {r : J → ℝ}
    (hD : c.I.hi - c.I.lo ≤ D) (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ Real.exp (r j)) :
    ∃ (Aux : Type) (_ : Finite Aux) (_ : Nonempty Aux) (auxEnv : Env Aux)
      (ch : ShadowChain A Aux auxEnv) (val : X × Aux → J → 𝓞 K),
      ch.err = 2 * SectorTap.fee (Nat.card (J × S)) H D R ℓ ∧
      (A.prod auxEnv).Typed c.J val ∧
      (∀ z j i, |(b.equivFun (val z j) i : ℝ)| ≤ Real.exp (r j + ℓ + ℓ)) ∧
      ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
        ∀ (W : World L) (z : W.Val (fun _ => X × Aux)), W.Sees (ch.read L s) z →
          ∀ j, W.HasTapMod c (s * H) 0 (fun i w => f (z i w).1 j - val (z i w) j) := by
  have hfee_bound {w v x y : ℝ} (hD0 : 0 ≤ D) (hw : 0 ≤ w) (hy : 0 ≤ y)
      (hu : w ≤ H * (1 + Real.exp (ℓ / 2) * D)) (hv : w ≤ v + H * (Real.exp (ℓ / 2))⁻¹)
      (hb : y ≤ Nat.card (J × S) * (R + 2 * ℓ + 2))
      (hx' : x ≤ y + Nat.card (J × S) * (4 * Real.exp (-ℓ))) :
      w * x - v * y ≤ SectorTap.fee (Nat.card (J × S)) H D R ℓ := by
    have hs1 : 1 ≤ Real.exp (ℓ / 2) := Real.one_le_exp_iff.mpr (by positivity)
    have hu' : w ≤ H * (Real.exp (ℓ / 2) * (1 + D)) :=
      hu.trans (mul_le_mul_of_nonneg_left (by linarith) hH)
    have habs : (4 * (1 + D) + (R + 2 * ℓ + 2)) * (Real.exp (ℓ / 2))⁻¹ ≤
        (R + 14 + 4 * D) * Real.exp (-ℓ / 4) := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_assoc, ← Real.exp_add,
        show -ℓ / 4 + ℓ / 2 = ℓ / 4 by ring]
      have h1 := Real.add_one_le_exp (ℓ / 4)
      have h2 : 1 ≤ Real.exp (ℓ / 4) := Real.one_le_exp_iff.mpr (by positivity)
      nlinarith
    calc w * x - v * y = w * (x - y) + (w - v) * y := by ring
      _ ≤ (H * (Real.exp (ℓ / 2) * (1 + D))) * (Nat.card (J × S) * (4 * Real.exp (-ℓ))) +
          (H * (Real.exp (ℓ / 2))⁻¹) * (Nat.card (J × S) * (R + 2 * ℓ + 2)) := by
        refine add_le_add ?_ (mul_le_mul ((sub_le_iff_le_add').mpr hv) hb hy (by positivity))
        rw [mul_comm w, mul_comm (H * _)]
        exact mul_le_mul ((sub_le_iff_le_add').mpr hx') hu' hw (by positivity)
      _ = H * Nat.card (J × S) * ((4 * (1 + D) + (R + 2 * ℓ + 2)) * (Real.exp (ℓ / 2))⁻¹) := by
        have he : Real.exp (ℓ / 2) * Real.exp (-ℓ) = (Real.exp (ℓ / 2))⁻¹ := by
          rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
        rw [← he]; ring
      _ ≤ H * Nat.card (J × S) * ((R + 14 + 4 * D) * Real.exp (-ℓ / 4)) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
      _ = SectorTap.fee (Nat.card (J × S)) H D R ℓ := by
        rw [SectorTap.fee, mul_assoc (H * _)]
  obtain ⟨hl, hh⟩ := Sector.le_iff.mp c.le
  let T : Sector := ⟨c.J.lo, c.I.hi, c.J.lt.trans_le hh⟩
  have hTI : T ≤ c.I := Sector.le_iff.mpr ⟨hl, le_rfl⟩
  have hJT : c.J ≤ T := Sector.le_iff.mpr ⟨le_rfl, hh⟩
  have hD0 : 0 ≤ D := (sub_nonneg.mpr c.I.lt.le).trans hD
  obtain ⟨p₁, hp₁, hu₁, hv₁⟩ := SectorTap.exists_site hTI (.inr rfl) hD hH (Real.exp_pos (ℓ / 2))
  obtain ⟨p₂, hp₂, hu₂, hv₂⟩ := SectorTap.exists_site hJT (.inl rfl)
    ((sub_le_sub_left hl _).trans hD) hH (Real.exp_pos (ℓ / 2))
  let B₁ := SectorTap.Box S (fun j => r j + ℓ)
  let B₂ := SectorTap.Box S (fun j => r j + ℓ + ℓ)
  let g₁ : (X × Unit) × B₁ → (J → 𝓞 K) := fun z => f z.1.1 - z.2.val b
  have hg₁ : ((A.prod (Env.atom TreeAngle.allSec Unit)).prod (Env.atom T B₁)).Typed c.I g₁ :=
    fun _ _ h => by dsimp [g₁]; rw [hf h.1.1, h.2 hTI]
  have hinj₁ : ∀ x, Function.Injective (fun y => g₁ (x, y)) :=
    fun _ _ _ h => SectorTap.Box.val_injective b (sub_right_injective h)
  have hδ₁ : c.I.width (fun r => max (temp r p₁) 0) * Real.log (Set.range g₁).ncard -
      T.width (fun r => max (temp r p₁) 0) * Real.log (Nat.card B₁) ≤
      SectorTap.fee (Nat.card (J × S)) H D R ℓ := by
    have hrg : Set.range g₁ = Set.range (fun z : X × B₁ => f z.1 - z.2.val b) := by
      ext y; constructor
      · rintro ⟨⟨⟨x, _⟩, y'⟩, rfl⟩; exact ⟨(x, y'), rfl⟩
      · rintro ⟨⟨x, y'⟩, rfl⟩; exact ⟨((x, ()), y'), rfl⟩
    rw [hrg]
    exact hfee_bound hD0 (c.I.width_nonneg fun _ _ => le_max_right _ _)
      (Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr Nat.card_pos))
      hu₁ hv₁ (SectorTap.log_card_Box_le (by positivity) fun j => by linarith [hub j])
      (SectorTap.log_range_sub b f hr hx hℓ)
  let ch₁ : ShadowChain A (Unit × B₁) ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T B₁)) :=
    ShadowChain.step ShadowChain.nil T c.I p₁ g₁ hg₁ hinj₁
      (SectorTap.fee (Nat.card (J × S)) H D R ℓ) hδ₁
  let g₂ : (X × (Unit × B₁)) × B₂ → (J → 𝓞 K) := fun z => z.1.2.2.val b - z.2.val b
  have hg₂ : ((A.prod ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T B₁))).prod
      (Env.atom c.J B₂)).Typed T g₂ :=
    fun _ _ h => by dsimp [g₂]; rw [h.1.2.2 le_rfl, h.2 hJT]
  have hinj₂ : ∀ x, Function.Injective (fun y => g₂ (x, y)) :=
    fun _ _ _ h => SectorTap.Box.val_injective b (sub_right_injective h)
  have hδ₂ : T.width (fun r => max (temp r p₂) 0) * Real.log (Set.range g₂).ncard -
      c.J.width (fun r => max (temp r p₂) 0) * Real.log (Nat.card B₂) ≤
      SectorTap.fee (Nat.card (J × S)) H D R ℓ := by
    have hrg : Set.range g₂ = Set.range (fun z : B₁ × B₂ => z.1.val b - z.2.val b) := by
      ext y; constructor
      · rintro ⟨⟨⟨_, _, x⟩, y'⟩, rfl⟩; exact ⟨(x, y'), rfl⟩
      · rintro ⟨⟨x, y'⟩, rfl⟩; exact ⟨((Classical.arbitrary X, (), x), y'), rfl⟩
    rw [hrg]
    exact hfee_bound hD0 (T.width_nonneg fun _ _ => le_max_right _ _)
      (Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr Nat.card_pos))
      hu₂ hv₂ (SectorTap.log_card_Box_le (by positivity) fun j => by linarith [hub j])
      (SectorTap.log_range_sub b (fun z : B₁ => z.val b) (fun j => add_nonneg (hr j) hℓ)
        (fun z j i => z.val_bound b j i) hℓ)
  let ch₂ := ShadowChain.step ch₁ c.J T p₂ g₂ hg₂ hinj₂
    (SectorTap.fee (Nat.card (J × S)) H D R ℓ) hδ₂
  refine ⟨(Unit × B₁) × B₂, inferInstance, inferInstance, _, ch₂, fun z => z.2.2.val b,
    by simp [ch₂, ch₁, ShadowChain.err, two_mul], fun _ _ h => by dsimp; rw [h.2.2 le_rfl],
    fun z j i => z.2.2.val_bound b j i, ?_⟩
  intro ι u L s hs W z hz j
  have hloc_a2 : (A.prod (((Env.atom TreeAngle.allSec Unit).prod (Env.atom T B₁)).prod
      (Env.atom c.J B₂))).Local
      ((A.prod ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T B₁))).prod (Env.atom c.J B₂))
      ShadowChain.assocL :=
    fun I x y h => (ShadowChain.assocL_isIso A _ _ I x y).mp h
  have h2 := (World.sees_comap (.of_forall fun _ => hloc_a2)).mp hz |>.2
  obtain ⟨h1_comap, htap2⟩ := World.sees_sup.mp h2
  have h1 := (World.sees_comap (.of_forall fun _ => Env.local_fst)).mp h1_comap |>.2
  have hloc_a1 : (A.prod ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T B₁))).Local
      ((A.prod (Env.atom TreeAngle.allSec Unit)).prod (Env.atom T B₁)) ShadowChain.assocL :=
    fun I x y h => (ShadowChain.assocL_isIso A _ _ I x y).mp h
  have htap1 := (World.sees_sup.mp ((World.sees_comap (.of_forall fun _ => hloc_a1)).mp h1 |>.2)).2
  obtain ⟨ha1, hat1⟩ := World.sees_tap.mp htap1
  obtain ⟨ha2, hat2⟩ := World.sees_tap.mp htap2
  have hm1 : W.HasTapMod c (s * H) 0 (fun i w => f (z i w).1 j - (z i w).2.1.2.val b j) :=
    World.hasTapMod_of_at ((ha1.typed (.of_forall fun _ => hg₁)).map fun _ y => y j)
      (ha1.zero.map fun _ y => g₁ y j) (hat1.map fun _ y => y j) fun r hr => by
        rw [temp_smul]; exact mul_le_mul_of_nonneg_left (hp₁ r (hJT hr)) hs
  have hm2 : W.HasTapMod c (s * H) 0 (fun i w => (z i w).2.1.2.val b j - (z i w).2.2.val b j) :=
    World.hasTapMod_of_at ((ha2.typed (.of_forall fun _ => hg₂.mono hTI)).map fun _ y => y j)
      (ha2.zero.map fun _ y => g₂ y j) (hat2.map fun _ y => y j) fun r hr => by
        rw [temp_smul]; exact mul_le_mul_of_nonneg_left (hp₂ r hr) hs
  exact (hm1.add hm2).congr (.of_forall fun _ => funext fun _ => sub_add_sub_cancel _ _ _)

/-! ### Multilinear Tree Term Evaluation `TreeEval` -/

/-- Tree-structured evaluation of a binary multiplication tree in a finite commutative ring `R`
up to accuracy `H` (`[Prices, §E1–E4]`, `spectral-main.tex` §7.2 L9130–9146). -/
def TreeEval {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {R : Type} [CommRing R] [Finite R]
    (W : World L) :
    {t : GateTree} → {η : ℝ} → {sec : Sector} → TreeAngle t η sec →
    ℝ → (LeafPath t → W.Val (fun _ => R)) → W.Val (fun _ => R) → Prop
  | .leaf, _, sec, _, H, x, y =>
      W.Has (Probe.tap 0 : Probe L sec _) y ∧
      W.Has (Probe.tap (up H) : Probe L sec _) (x .here - y)
  | .node _ _, _, _, .node a _ tl tr _, H, x, y =>
      ∃ yl yr,
        TreeEval W tl (3 * H) (fun p => x (.left p)) yl ∧
        TreeEval W tr (3 * H) (fun p => x (.right p)) yr ∧
        W.Has (Probe.tap 0 : Probe L a.mid _) y ∧
        W.Has (Probe.mask (I := a.all) a.mid 0 (up H)) (yl * yr - y)

namespace TreeEval

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {R : Type} [CommRing R] [Finite R]

/-- Helper: a masked value on `J ≤ I` that is already typed on `J` has the tap `up H` on `J`. -/
lemma has_tap_of_mask_typed {I J : Sector} (hJI : J ≤ I) {H : ℝ} {z : W.Val (fun _ => R)}
    (ht : W.Typed J z) (hm : W.Has (Probe.mask (I := I) J 0 (up H)) z) :
    W.Has (Probe.tap (up H) : Probe L J _) z := by
  have h0 : W.Has (Probe.mask (I := I) J 0 (up H)) (z - z) := by
    rw [sub_self]
    exact World.has_zero
  have hiff := World.has_focus_iff (P := (Probe.tap (up H) : Probe L J (fun _ => R)))
    hJI le_rfl ht h0
  exact hiff.mp hm

lemma out_has_zero {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {H : ℝ} {x : LeafPath t → W.Val (fun _ => R)} {y : W.Val (fun _ => R)}
    (he : TreeEval W ta H x y) :
    W.Has (Probe.tap 0 : Probe L sec _) y := by
  cases ta with
  | leaf _ _ _ _ _ => exact he.1
  | node _ _ _ _ _ => obtain ⟨_, _, _, _, hy, _⟩ := he; exact hy

lemma mono {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {H H' : ℝ} (hH' : H' ≤ H) {x : LeafPath t → W.Val (fun _ => R)} {y : W.Val (fun _ => R)}
    (he : TreeEval W ta H x y) :
    TreeEval W ta H' x y := by
  induction ta generalizing H H' y with
  | leaf _ _ _ _ _ =>
    obtain ⟨hy, hdiff⟩ := he
    exact ⟨hy, World.has_tap.mpr ⟨hdiff.typed, (World.has_tap.mp hdiff).2.cool (by simpa using hH')⟩⟩
  | node a hη tl tr hall ihl ihr =>
    obtain ⟨yl, yr, hl, hr, hy, hdiff⟩ := he
    exact ⟨yl, yr, ihl (by linarith) hl, ihr (by linarith) hr, hy,
      hdiff.mono (Probe.mask_mono a.mid_le fun _ _ => by simpa using hH')⟩

/-- Existence of a `TreeEval` witness for any zero-tapped leaf assignment (`World.fragment`). -/
theorem exists_eval {t : GateTree} {η : ℝ} {sec : Sector} (ta : TreeAngle t η sec)
    {H : ℝ} (x : LeafPath t → W.Val (fun _ => R))
    (hx : ∀ p : LeafPath t, W.Has (Probe.tap 0 : Probe L (ta.leafSec p) _) (x p)) :
    ∃ y : W.Val (fun _ => R), TreeEval W ta H x y := by
  induction ta generalizing H with
  | leaf hη hηs sec hsec hmass =>
    refine ⟨x .here, hx .here, ?_⟩
    rw [sub_self]; exact World.has_zero
  | node a hη tl tr hall ihl ihr =>
    obtain ⟨yl, hyl⟩ := ihl (H := 3 * H) (fun p => x (.left p)) (fun p => hx (.left p))
    obtain ⟨yr, hyr⟩ := ihr (H := 3 * H) (fun p => x (.right p)) (fun p => hx (.right p))
    have hprod0 : W.Has (Probe.tap 0 : Probe L a.all _) (yl * yr) := by
      have h1 := hyl.out_has_zero
      have h2 := hyr.out_has_zero
      exact World.has_tap.mpr ⟨(h1.typed.mono a.left_le).mul (h2.typed.mono a.right_le),
        (World.has_tap.mp h1).2.mul (World.has_tap.mp h2).2⟩
    obtain ⟨y, hy0, hdiff⟩ := World.fragment a.mid_le hprod0 (up H)
    exact ⟨y, yl, yr, hyl, hyr, hy0, hdiff⟩

/-- Uniqueness up to accuracy `H`: any two `TreeEval` outputs for the same leaves satisfy
`W.Has (Probe.tap (up H)) (y₁ - y₂)`. -/
theorem sub_has {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {H : ℝ} (hH : 0 ≤ H) {x : LeafPath t → W.Val (fun _ => R)} {y₁ y₂ : W.Val (fun _ => R)}
    (he₁ : TreeEval W ta H x y₁) (he₂ : TreeEval W ta H x y₂) :
    W.Has (Probe.tap (up H) : Probe L sec _) (y₁ - y₂) := by
  induction ta generalizing H y₁ y₂ with
  | leaf _ _ _ _ _ =>
    obtain ⟨_, hd₁⟩ := he₁
    obtain ⟨_, hd₂⟩ := he₂
    have hsub := hd₂.sub hd₁
    have heq : (x .here - y₂) - (x .here - y₁) = y₁ - y₂ := by ring
    rwa [heq] at hsub
  | node a hη tl tr hall ihl ihr =>
    obtain ⟨yl₁, yr₁, hl₁, hr₁, hy₁, hd₁⟩ := he₁
    obtain ⟨yl₂, yr₂, hl₂, hr₂, hy₂, hd₂⟩ := he₂
    have h3H : 0 ≤ 3 * H := by linarith
    have hdl := ihl h3H hl₁ hl₂
    have hdr := ihr h3H hr₁ hr₂
    have hw : widen a (2 * H) ≤ 3 * H := by rw [widen]; nlinarith [a.small]
    have hSl : Width.Side W a false (2 * H) (yl₁ - yl₂) :=
      ⟨by linarith, hdl.typed, (World.has_tap.mp hdl).2.cool (by simpa using hw)⟩
    have hSr0 : Width.Side W a true 0 yr₁ :=
      ⟨le_rfl, hr₁.out_has_zero.typed, by simpa using (World.has_tap.mp hr₁.out_has_zero).2⟩
    have hSl0 : Width.Side W a false 0 yl₂ :=
      ⟨le_rfl, hl₂.out_has_zero.typed, by simpa using (World.has_tap.mp hl₂.out_has_zero).2⟩
    have hSr : Width.Side W a true (2 * H) (yr₁ - yr₂) :=
      ⟨by linarith, hdr.typed, (World.has_tap.mp hdr).2.cool (by simpa using hw)⟩
    have hm1 : W.Has (Probe.mask (I := a.all) a.mid 0 (up H)) ((yl₁ - yl₂) * yr₁) :=
      hSl.combine hSr0 (h := H) (by linarith) (fun _ u v => u * v)
    have hm2 : W.Has (Probe.mask (I := a.all) a.mid 0 (up H)) (yl₂ * (yr₁ - yr₂)) :=
      hSl0.combine hSr (h := H) (by linarith) (fun _ u v => u * v)
    have hcomb := (hm1.add hm2).add (hd₂.sub hd₁)
    have heq : (yl₁ - yl₂) * yr₁ + yl₂ * (yr₁ - yr₂) + ((yl₂ * yr₂ - y₂) - (yl₁ * yr₁ - y₁)) =
        y₁ - y₂ := by ring
    rw [heq] at hcomb
    exact has_tap_of_mask_typed a.mid_le (hy₁.typed.sub hy₂.typed) hcomb

/-- Functoriality under any ring homomorphism `φ : R →+* S`. -/
theorem map {S : Type} [CommRing S] [Finite S] (φ : R →+* S)
    {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {H : ℝ} {x : LeafPath t → W.Val (fun _ => R)} {y : W.Val (fun _ => R)}
    (he : TreeEval W ta H x y) :
    TreeEval W ta H (fun p i w => φ (x p i w)) (fun i w => φ (y i w)) := by
  induction ta generalizing H y with
  | leaf _ _ sec _ _ =>
    obtain ⟨hy, hdiff⟩ := he
    refine ⟨World.has_tap.mpr ⟨hy.typed.map _, (World.has_tap.mp hy).2.map _⟩, ?_⟩
    have h1 : W.Has (Probe.tap (up H) : Probe L sec _) (fun i w => φ ((x .here - y) i w)) :=
      World.has_tap.mpr ⟨hdiff.typed.map (fun _ => φ), (World.has_tap.mp hdiff).2.map (fun _ => φ)⟩
    exact h1.congr (.of_forall fun _ => funext fun _ => map_sub φ _ _)
  | node a hη tl tr hall ihl ihr =>
    obtain ⟨yl, yr, hl, hr, hy, hdiff⟩ := he
    refine ⟨fun i w => φ (yl i w), fun i w => φ (yr i w), ihl hl, ihr hr,
      World.has_tap.mpr ⟨hy.typed.map _, (World.has_tap.mp hy).2.map _⟩, ?_⟩
    have h1 := hdiff.mask_map a.mid_le (fun _ => φ.toAddMonoidHom)
    exact h1.congr (.of_forall fun _ => funext fun _ => by simp [map_sub, map_mul])

/-- Scalar multiplication on a single leaf multiplies the tree output by the same scalar. -/
theorem smul_leaf {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {H : ℝ} {x : LeafPath t → W.Val (fun _ => R)} {y : W.Val (fun _ => R)}
    (he : TreeEval W ta H x y) (p₀ : LeafPath t) (c : R) :
    TreeEval W ta H (fun p => if p = p₀ then (fun i w => c * x p i w) else x p)
      (fun i w => c * y i w) := by
  induction ta generalizing H y with
  | leaf _ _ sec _ _ =>
    cases p₀
    obtain ⟨hy, hdiff⟩ := he
    have h1 : W.Has (Probe.tap 0 : Probe L sec _) (fun i w => c * y i w) :=
      World.has_tap.mpr ⟨hy.typed.map _, (World.has_tap.mp hy).2.map _⟩
    have h2 : W.Has (Probe.tap (up H) : Probe L sec _)
        (fun i w => c * x .here i w - c * y i w) := by
      have hm : W.Has (Probe.tap (up H) : Probe L sec _) (fun i w => c * (x .here - y) i w) :=
        World.has_tap.mpr ⟨hdiff.typed.map (fun _ a => c * a),
          (World.has_tap.mp hdiff).2.map (fun _ a => c * a)⟩
      exact hm.congr (.of_forall fun _ => funext fun _ => mul_sub c _ _)
    exact ⟨h1, by
      simp only [↓reduceIte]
      exact h2⟩
  | node a hη tl tr hall ihl ihr =>
    obtain ⟨yl, yr, hl, hr, hy, hdiff⟩ := he
    cases p₀ with
    | left pl =>
      have hl' := ihl hl pl
      have hmul : W.Has (Probe.mask (I := a.all) a.mid 0 (up H))
          ((fun i w => c * yl i w) * yr - fun i w => c * y i w) := by
        have hm := hdiff.mask_map a.mid_le (fun _ => AddMonoidHom.mulLeft c)
        exact hm.congr (.of_forall fun _ => funext fun _ => by
          change c * (yl _ _ * yr _ _ - y _ _) = c * yl _ _ * yr _ _ - c * y _ _; ring)
      refine ⟨fun i w => c * yl i w, yr, ?_, ?_,
        World.has_tap.mpr ⟨hy.typed.map _, (World.has_tap.mp hy).2.map _⟩, hmul⟩
      · convert hl' using 1; funext p; by_cases h : p = pl <;> simp [h]
      · convert hr using 1; funext p; simp
    | right pr =>
      have hr' := ihr hr pr
      have hmul : W.Has (Probe.mask (I := a.all) a.mid 0 (up H))
          (yl * (fun i w => c * yr i w) - fun i w => c * y i w) := by
        have hm := hdiff.mask_map a.mid_le (fun _ => AddMonoidHom.mulLeft c)
        exact hm.congr (.of_forall fun _ => funext fun _ => by
          change c * (yl _ _ * yr _ _ - y _ _) = yl _ _ * (c * yr _ _) - c * y _ _; ring)
      refine ⟨yl, fun i w => c * yr i w, ?_, ?_,
        World.has_tap.mpr ⟨hy.typed.map _, (World.has_tap.mp hy).2.map _⟩, hmul⟩
      · convert hl using 1; funext p; simp
      · convert hr' using 1; funext p; by_cases h : p = pr <;> simp [h]

/-- Multilinearity (additivity) at a single leaf `p₀`. -/
theorem add_leaf {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {H : ℝ} (hH : 0 ≤ H) {x₁ x₂ : LeafPath t → W.Val (fun _ => R)} {y₁ y₂ : W.Val (fun _ => R)}
    (p₀ : LeafPath t) (hagree : ∀ p, p ≠ p₀ → x₁ p = x₂ p)
    (he₁ : TreeEval W ta H x₁ y₁) (he₂ : TreeEval W ta H x₂ y₂) :
    TreeEval W ta H (fun p => if p = p₀ then x₁ p + x₂ p else x₁ p) (y₁ + y₂) := by
  induction ta generalizing H y₁ y₂ with
  | leaf _ _ _ _ _ =>
    cases p₀
    obtain ⟨hy₁, hd₁⟩ := he₁
    obtain ⟨hy₂, hd₂⟩ := he₂
    refine ⟨hy₁.add hy₂, ?_⟩
    have hsum := hd₁.add hd₂
    have heq : (x₁ .here - y₁) + (x₂ .here - y₂) = (x₁ .here + x₂ .here) - (y₁ + y₂) := by ring
    rw [heq] at hsum
    simpa using hsum
  | node a hη tl tr hall ihl ihr =>
    obtain ⟨yl₁, yr₁, hl₁, hr₁, hy₁, hd₁⟩ := he₁
    obtain ⟨yl₂, yr₂, hl₂, hr₂, hy₂, hd₂⟩ := he₂
    have h3H : 0 ≤ 3 * H := by linarith
    have hw : widen a (2 * H) ≤ 3 * H := by rw [widen]; nlinarith [a.small]
    cases p₀ with
    | left pl =>
      have hEqR : (fun p => x₁ (.right p)) = (fun p => x₂ (.right p)) :=
        funext fun p => hagree (.right p) (by intro h; cases h)
      have hhl := ihl h3H pl (fun p hp => hagree (.left p) (fun h => hp (by injection h))) hl₁ hl₂
      have hhr_sub : W.Has (Probe.tap (up (3 * H)) : Probe L a.right _) (yr₁ - yr₂) :=
        sub_has h3H hr₁ (hEqR ▸ hr₂)
      have hSl0 : Width.Side W a false 0 yl₂ :=
        ⟨le_rfl, hl₂.out_has_zero.typed, by simpa using (World.has_tap.mp hl₂.out_has_zero).2⟩
      have hSr : Width.Side W a true (2 * H) (yr₁ - yr₂) :=
        ⟨by linarith, hhr_sub.typed, (World.has_tap.mp hhr_sub).2.cool (by simpa using hw)⟩
      have hm : W.Has (Probe.mask (I := a.all) a.mid 0 (up H)) (yl₂ * (yr₁ - yr₂)) :=
        hSl0.combine hSr (h := H) (by linarith) (fun _ u v => u * v)
      have hcomb := (hd₁.add hd₂).add hm
      have heq : (yl₁ * yr₁ - y₁) + (yl₂ * yr₂ - y₂) + yl₂ * (yr₁ - yr₂) =
          (yl₁ + yl₂) * yr₁ - (y₁ + y₂) := by ring
      rw [heq] at hcomb
      refine ⟨yl₁ + yl₂, yr₁, ?_, ?_, hy₁.add hy₂, hcomb⟩
      · convert hhl using 1; funext p; by_cases h : p = pl <;> simp [h]
      · convert hr₁ using 1; funext p; simp
    | right pr =>
      have hEqL : (fun p => x₁ (.left p)) = (fun p => x₂ (.left p)) :=
        funext fun p => hagree (.left p) (by intro h; cases h)
      have hhr := ihr h3H pr (fun p hp => hagree (.right p) (fun h => hp (by injection h))) hr₁ hr₂
      have hhl_sub : W.Has (Probe.tap (up (3 * H)) : Probe L a.left _) (yl₁ - yl₂) :=
        sub_has h3H hl₁ (hEqL ▸ hl₂)
      have hSl : Width.Side W a false (2 * H) (yl₁ - yl₂) :=
        ⟨by linarith, hhl_sub.typed, (World.has_tap.mp hhl_sub).2.cool (by simpa using hw)⟩
      have hSr0 : Width.Side W a true 0 yr₂ :=
        ⟨le_rfl, hr₂.out_has_zero.typed, by simpa using (World.has_tap.mp hr₂.out_has_zero).2⟩
      have hm : W.Has (Probe.mask (I := a.all) a.mid 0 (up H)) ((yl₁ - yl₂) * yr₂) :=
        hSl.combine hSr0 (h := H) (by linarith) (fun _ u v => u * v)
      have hcomb := (hd₁.add hd₂).add hm
      have heq : (yl₁ * yr₁ - y₁) + (yl₂ * yr₂ - y₂) + (yl₁ - yl₂) * yr₂ =
          yl₁ * (yr₁ + yr₂) - (y₁ + y₂) := by ring
      rw [heq] at hcomb
      refine ⟨yl₁, yr₁ + yr₂, ?_, ?_, hy₁.add hy₂, hcomb⟩
      · convert hl₁ using 1; funext p; simp
      · convert hhr using 1; funext p; by_cases h : p = pr <;> simp [h]

/-- A leaf equal to `0` forces `0` to be a valid `TreeEval` output (assuming all leaves have `tap 0`). -/
theorem zero_at_leaf {t : GateTree} {η : ℝ} {sec : Sector} (ta : TreeAngle t η sec)
    {H : ℝ} {x : LeafPath t → W.Val (fun _ => R)}
    (p₀ : LeafPath t) (hx : ∀ p, W.Has (Probe.tap 0 : Probe L (ta.leafSec p) _) (x p))
    (hp₀ : x p₀ = 0) :
    TreeEval W ta H x 0 := by
  induction ta generalizing H with
  | leaf hη hηs sec hsec hmass =>
    cases p₀
    refine ⟨World.has_zero, ?_⟩
    rw [hp₀, sub_self]
    exact World.has_zero
  | node a hη tl tr hall ihl ihr =>
    cases p₀ with
    | left pl =>
      have hl : TreeEval W tl (3 * H) (fun p => x (.left p)) 0 :=
        ihl pl (fun p => hx (.left p)) hp₀
      obtain ⟨yr, hr⟩ := exists_eval tr (H := 3 * H) (fun p => x (.right p)) (fun p => hx (.right p))
      refine ⟨0, yr, hl, hr, World.has_zero, ?_⟩
      rw [zero_mul, sub_self]; exact World.has_zero
    | right pr =>
      obtain ⟨yl, hl⟩ := exists_eval tl (H := 3 * H) (fun p => x (.left p)) (fun p => hx (.left p))
      have hr : TreeEval W tr (3 * H) (fun p => x (.right p)) 0 :=
        ihr pr (fun p => hx (.right p)) hp₀
      refine ⟨yl, 0, hl, hr, World.has_zero, ?_⟩
      rw [mul_zero, sub_self]; exact World.has_zero

/-- Finite-sum multilinearity at a single leaf `p₀`. -/
theorem sum_leaf {α : Type*} [DecidableEq α] {t : GateTree} {η : ℝ} {sec : Sector}
    {ta : TreeAngle t η sec} {H : ℝ} (hH : 0 ≤ H)
    (s : Finset α) (p₀ : LeafPath t)
    (x₀ : LeafPath t → W.Val (fun _ => R))
    (hx₀ : ∀ p, p ≠ p₀ → W.Has (Probe.tap 0 : Probe L (ta.leafSec p) _) (x₀ p))
    (f : α → W.Val (fun _ => R)) (y : α → W.Val (fun _ => R))
    (hy : ∀ a ∈ s, TreeEval W ta H (Function.update x₀ p₀ (f a)) (y a)) :
    TreeEval W ta H (Function.update x₀ p₀ (∑ a ∈ s, f a)) (∑ a ∈ s, y a) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine zero_at_leaf ta p₀ ?_ (by simp)
    intro p
    by_cases hp : p = p₀
    · subst hp; simp [World.has_zero]
    · simp only [Function.update_of_ne hp]; exact hx₀ p hp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hy a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb => hy b (Finset.mem_insert_of_mem hb)
    have hadd := add_leaf hH p₀
      (fun p hp => by simp [Function.update_of_ne hp]) h1 h2
    convert hadd using 1
    funext p
    by_cases hp : p = p₀
    · subst hp; simp
    · simp [hp]

/-- Multilinear expansion over a finite product of summands across all leaves. -/
theorem sum_tuple {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {H : ℝ} (hH : 0 ≤ H)
    {α : LeafPath t → Type*} [∀ p, DecidableEq (α p)]
    (s : (p : LeafPath t) → Finset (α p))
    (f : (p : LeafPath t) → α p → W.Val (fun _ => R))
    (hf : ∀ p a, a ∈ s p → W.Has (Probe.tap 0 : Probe L (ta.leafSec p) _) (f p a))
    (y : ((p : LeafPath t) → α p) → W.Val (fun _ => R))
    (hy : ∀ σ, (∀ p, σ p ∈ s p) → TreeEval W ta H (fun p => f p (σ p)) (y σ)) :
    TreeEval W ta H (fun p => ∑ a ∈ s p, f p a) (∑ σ ∈ Fintype.piFinset s, y σ) := by
  classical
  have hgen : ∀ (U : Finset (LeafPath t)) (base : (p : LeafPath t) → α p),
      (∀ p, p ∉ U → base p ∈ s p) →
      TreeEval W ta H
        (fun p => if p ∈ U then ∑ a ∈ s p, f p a else f p (base p))
        (∑ σ ∈ Fintype.piFinset (fun p => if p ∈ U then s p else {base p}), y σ) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro base hbase
      have hsingle : Fintype.piFinset (fun p : LeafPath t => if p ∈ (∅ : Finset (LeafPath t)) then s p else {base p}) =
          {base} := by
        ext σ
        simp only [Fintype.mem_piFinset, Finset.notMem_empty, ↓reduceIte, Finset.mem_singleton,
          funext_iff]
      rw [hsingle, Finset.sum_singleton]
      simpa using hy base fun p => hbase p (Finset.notMem_empty p)
    | @insert p₀ U hp₀ ih =>
      intro base hbase
      let x₀ : LeafPath t → W.Val (fun _ => R) :=
        fun p => if p ∈ U then ∑ a ∈ s p, f p a else f p (base p)
      have hx₀ : ∀ p, p ≠ p₀ → W.Has (Probe.tap 0 : Probe L (ta.leafSec p) _) (x₀ p) := by
        intro p hp
        dsimp [x₀]
        split_ifs with hpU
        · exact Finset.sum_induction (fun a => f p a)
            (fun v => W.Has (Probe.tap 0 : Probe L (ta.leafSec p) _) v)
            (fun _ _ h₁ h₂ => h₁.add h₂) World.has_zero (fun a ha => hf p a ha)
        · exact hf p (base p) (hbase p (by simp [hp, hpU]))
      let S_of : α p₀ → Finset ((p : LeafPath t) → α p) := fun a =>
        Fintype.piFinset (fun p => if p ∈ U then s p else {Function.update base p₀ a p})
      have hstep : ∀ a ∈ s p₀,
          TreeEval W ta H (Function.update x₀ p₀ (f p₀ a)) (∑ σ ∈ S_of a, y σ) := by
        intro a ha
        have hih := ih (Function.update base p₀ a) fun p hpU => by
          by_cases hpp : p = p₀
          · subst p; simpa using ha
          · simp only [Function.update_of_ne hpp]; exact hbase p (by simp [hpp, hpU])
        convert hih using 1
        funext p
        by_cases hpp : p = p₀
        · subst p; simp [hp₀]
        · simp [x₀, Function.update_of_ne hpp]
      have hsum := sum_leaf hH (s p₀) p₀ x₀ hx₀ (f p₀) (fun a => ∑ σ ∈ S_of a, y σ) hstep
      have hx_eq : Function.update x₀ p₀ (∑ a ∈ s p₀, f p₀ a) =
          fun p => if p ∈ insert p₀ U then ∑ a ∈ s p, f p a else f p (base p) := by
        funext p
        by_cases hpp : p = p₀
        · subst p; simp
        · simp [x₀, hpp]
      have hbi_eq : Fintype.piFinset (fun p => if p ∈ insert p₀ U then s p else {base p}) =
          (s p₀).biUnion S_of := by
        ext σ
        simp only [Fintype.mem_piFinset, Finset.mem_biUnion, S_of, Finset.mem_insert]
        constructor
        · intro h
          refine ⟨σ p₀, by simpa using h p₀, fun p => ?_⟩
          split_ifs with hpU
          · have := h p; simp [hpU] at this; exact this
          · by_cases hpp : p = p₀
            · subst p; simp
            · have := h p; simp [hpp, hpU] at this; simp [Function.update_of_ne hpp, this]
        · rintro ⟨a, ha, hσ⟩ p
          by_cases hpp : p = p₀
          · subst p
            have h0 := hσ p₀
            simp [hp₀] at h0
            simp [h0, ha]
          · have h1 := hσ p
            by_cases hpU : p ∈ U
            · simp [hpU] at h1 ⊢; exact h1
            · simp [hpp, hpU] at h1 ⊢; exact h1
      have hdisj : Set.PairwiseDisjoint (s p₀ : Set (α p₀)) S_of := by
        intro a _ b _ hab
        change Disjoint (S_of a) (S_of b)
        rw [Finset.disjoint_left]
        intro σ hσa hσb
        have ha' : σ p₀ = a := by
          have h1 := (Fintype.mem_piFinset.mp hσa) p₀
          simp [hp₀] at h1
          exact h1
        have hb' : σ p₀ = b := by
          have h1 := (Fintype.mem_piFinset.mp hσb) p₀
          simp [hp₀] at h1
          exact h1
        exact hab (ha'.symm.trans hb')
      rw [hx_eq] at hsum
      rw [hbi_eq, Finset.sum_biUnion hdisj]
      exact hsum
  by_cases hne : ∀ p : LeafPath t, (s p).Nonempty
  · choose base hbase using hne
    simpa using hgen Finset.univ base fun p hp => (hp (Finset.mem_univ p)).elim
  · push Not at hne
    obtain ⟨p₀, hp₀⟩ := hne
    have hempty : Fintype.piFinset s = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      have := (Fintype.mem_piFinset.mp hσ) p₀
      simp [hp₀] at this
    rw [hempty, Finset.sum_empty]
    refine zero_at_leaf ta p₀ (fun p => ?_) (by simp [hp₀])
    exact Finset.sum_induction (fun a => f p a)
      (fun v => W.Has (Probe.tap 0 : Probe L (ta.leafSec p) _) v)
      (fun _ _ h₁ h₂ => h₁.add h₂) World.has_zero (fun a ha => hf p a ha)

/-- Depth-weighted average `∑ p, c_p * u_p / (1 + 2η)^{λ_p}` of leaf tap heights. -/
def weightedAvg (η : ℝ) {t : GateTree} (u : LeafPath t → ℝ) : ℝ :=
  ∑ p : LeafPath t, p.share * u p / (1 + 2 * η) ^ p.depth

lemma weightedAvg_nonneg {η : ℝ} (hη : 0 ≤ η) {t : GateTree} {u : LeafPath t → ℝ}
    (hu : ∀ p, 0 ≤ u p) : 0 ≤ weightedAvg η u :=
  Finset.sum_nonneg fun p _ => by
    have h1 : 0 ≤ p.share := by unfold LeafPath.share; positivity
    have h2 : 0 ≤ (1 + 2 * η) ^ p.depth := by positivity
    exact div_nonneg (mul_nonneg h1 (hu p)) h2

lemma weightedAvg_leaf (η : ℝ) (u : LeafPath .leaf → ℝ) :
    weightedAvg η u = u .here := by
  unfold weightedAvg
  have hu : (Finset.univ : Finset (LeafPath .leaf)) = {.here} := by
    ext p; cases p; simp
  rw [hu, Finset.sum_singleton]
  simp [LeafPath.share, LeafPath.depth]

lemma weightedAvg_node {η : ℝ} (hη : 0 ≤ η) {l r : GateTree} (u : LeafPath (.node l r) → ℝ) :
    weightedAvg η u =
      (weightedAvg η (fun p => u (.left p)) + weightedAvg η (fun p => u (.right p))) /
        (2 * (1 + 2 * η)) := by
  have h1p : (1 + 2 * η) ≠ 0 := by linarith
  unfold weightedAvg
  rw [Fintype.sum_equiv (LeafPath.nodeEquiv l r) _
    (fun s => match s with
      | .inl p => (LeafPath.left p : LeafPath (.node l r)).share * u (.left p) /
          (1 + 2 * η) ^ (LeafPath.left p : LeafPath (.node l r)).depth
      | .inr p => (LeafPath.right p : LeafPath (.node l r)).share * u (.right p) /
          (1 + 2 * η) ^ (LeafPath.right p : LeafPath (.node l r)).depth)
    (fun p => by cases p <;> rfl)]
  rw [Fintype.sum_sum_type, add_div, Finset.sum_div, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [LeafPath.share, LeafPath.depth, pow_succ]
    field_simp
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [LeafPath.share, LeafPath.depth, pow_succ]
    field_simp

lemma share_avg_div_le_weightedAvg {η : ℝ} (hη : 0 ≤ η) {t : GateTree} {u : LeafPath t → ℝ}
    (hu : ∀ p, 0 ≤ u p) :
    (∑ p : LeafPath t, p.share * u p) / (1 + 2 * η) ^ t.height ≤ weightedAvg η u := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun p _ => ?_
  have hpos : 0 < (1 + 2 * η) ^ p.depth := by positivity
  have hpow : (1 + 2 * η) ^ p.depth ≤ (1 + 2 * η) ^ t.height :=
    pow_le_pow_right₀ (by linarith) p.depth_le_height
  have hnum : 0 ≤ p.share * u p := mul_nonneg (by unfold LeafPath.share; positivity) (hu p)
  exact div_le_div_of_nonneg_left hnum hpos hpow

/-- Direct tree tap propagation: leaf taps at `up (u p)` (`u p ≥ 0`) propagate to the root tap
at `up (weightedAvg η u)` whenever `weightedAvg η u ≤ H`. -/
theorem propagate {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {H : ℝ} {x : LeafPath t → W.Val (fun _ => R)} {y : W.Val (fun _ => R)}
    (he : TreeEval W ta H x y) {u : LeafPath t → ℝ} (hu0 : ∀ p, 0 ≤ u p)
    (hu : ∀ p, W.Has (Probe.tap (up (u p)) : Probe L (ta.leafSec p) _) (x p))
    (hH : weightedAvg η u ≤ H) :
    W.Has (Probe.tap (up (weightedAvg η u)) : Probe L sec _) y := by
  induction ta generalizing H y with
  | leaf _ _ sec _ _ =>
    obtain ⟨_, hdiff⟩ := he
    rw [weightedAvg_leaf] at hH ⊢
    have hd : W.Has (Probe.tap (up (u .here)) : Probe L sec _) (x .here - y) :=
      World.has_tap.mpr ⟨hdiff.typed, (World.has_tap.mp hdiff).2.cool (by simpa using hH)⟩
    have hsub := (hu .here).sub hd
    have heq : x .here - (x .here - y) = y := by ring
    rwa [heq] at hsub
  | @node l r η' a hη tl tr hall ihl ihr =>
    obtain ⟨yl, yr, hl, hr, hy, hdiff⟩ := he
    have hη0 : 0 ≤ η' := hη ▸ a.pos.le
    have hηs : η' ≤ 1 / 10 := hη ▸ a.small
    have h1p : 0 < 1 + 2 * η' := by linarith
    set vl := weightedAvg η' (fun p => u (.left p))
    set vr := weightedAvg η' (fun p => u (.right p))
    have hvl0 : 0 ≤ vl := weightedAvg_nonneg hη0 fun p => hu0 (.left p)
    have hvr0 : 0 ≤ vr := weightedAvg_nonneg hη0 fun p => hu0 (.right p)
    have havg : weightedAvg η' u = (vl + vr) / (2 * (1 + 2 * η')) := weightedAvg_node hη0 u
    have hvl_le : vl ≤ 3 * H := by
      have h1 : vl + vr = 2 * (1 + 2 * η') * weightedAvg η' u := by
        rw [havg]; field_simp
      have h2 : 0 ≤ weightedAvg η' u := weightedAvg_nonneg hη0 hu0
      nlinarith
    have hvr_le : vr ≤ 3 * H := by
      have h1 : vl + vr = 2 * (1 + 2 * η') * weightedAvg η' u := by
        rw [havg]; field_simp
      have h2 : 0 ≤ weightedAvg η' u := weightedAvg_nonneg hη0 hu0
      nlinarith
    have hyl := ihl hl (fun p => hu0 (.left p)) (fun p => hu (.left p)) hvl_le
    have hyr := ihr hr (fun p => hu0 (.right p)) (fun p => hu (.right p)) hvr_le
    have hSl : Width.Side W a false (vl / (1 + 2 * η')) yl :=
      ⟨div_nonneg hvl0 h1p.le, hyl.typed, by
        have hw : widen a (vl / (1 + 2 * η')) = vl := by
          rw [widen, hη]; field_simp
        rw [hw]; exact (World.has_tap.mp hyl).2⟩
    have hSr : Width.Side W a true (vr / (1 + 2 * η')) yr :=
      ⟨div_nonneg hvr0 h1p.le, hyr.typed, by
        have hw : widen a (vr / (1 + 2 * η')) = vr := by
          rw [widen, hη]; field_simp
        rw [hw]; exact (World.has_tap.mp hyr).2⟩
    have hh : 2 * weightedAvg η' u ≤ vl / (1 + 2 * η') + vr / (1 + 2 * η') := by
      rw [havg]; field_simp; linarith
    have hm_prod : W.Has (Probe.mask (I := a.all) a.mid 0 (up (weightedAvg η' u))) (yl * yr) :=
      hSl.combine hSr hh (fun _ u v => u * v)
    have hm_diff : W.Has (Probe.mask (I := a.all) a.mid 0 (up (weightedAvg η' u))) (yl * yr - y) :=
      hdiff.mono (Probe.mask_mono a.mid_le fun _ _ => by simpa using hH)
    have hm_y := hm_prod.sub hm_diff
    have heq : yl * yr - (yl * yr - y) = y := by ring
    rw [heq] at hm_y
    exact has_tap_of_mask_typed a.mid_le hy.typed hm_y

/-- Lowering the floor of a mask from `up C` (`C ≥ 0`) to `0` produces a weaker probe. -/
private lemma mask_zero_le_mask_up {I J : Sector} (hJI : J ≤ I) {C H' : ℝ}
    (hC : 0 ≤ C) (hH' : 0 ≤ H') :
    (Probe.mask (I := I) J 0 (up (C + H')) : Probe L I (fun _ => R)) ≤
      Probe.mask (I := I) J (up C) (up (C + H')) := by
  have h0C : (Probe.tap 0 : Probe L I (fun _ => R)) ≤ Probe.tap (up C) :=
    Probe.tap_mono fun _ _ => by simpa using hC
  have hCm : (Probe.tap (up C) : Probe L I (fun _ => R)) ≤
      Probe.mask (I := I) J (up C) (up (C + H')) :=
    Probe.tap_le_mask hJI fun _ _ => by simpa using hH'
  change (Probe.tap (up (C + H')) : Probe L J (fun _ => R)).focus I 0 ≤ _
  rw [Probe.focus_le_iff hJI (h0C.trans hCm), Probe.res_mask _ _ hJI]

/-- Shifted uniqueness: comparing a `TreeEval` in `W` at height `H` with a `TreeEval` in
`W.shift (-up C)` at height `H'` (`C, H' ≥ 0`, `C + H' ≤ H`) gives a difference tap at `C + H'`. -/
theorem sub_has_shift {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {C H H' : ℝ} (hC : 0 ≤ C) (hH' : 0 ≤ H') (hCH : C + H' ≤ H)
    {x : LeafPath t → W.Val (fun _ => R)} {y y' : W.Val (fun _ => R)}
    (he : TreeEval W ta H x y) (he' : TreeEval (W.shift (-up C)) ta H' x y') :
    W.Has (Probe.tap (up (C + H')) : Probe L sec _) (y - y') := by
  have hup_sub (a : ℝ) : up (C + a) + -up C = up a := by
    rw [up_add, add_neg_cancel_comm]
  induction ta generalizing H H' y y' with
  | leaf _ _ sec _ _ =>
    obtain ⟨_, hd⟩ := he
    obtain ⟨_, hd'⟩ := he'
    have hd1 : W.Has (Probe.tap (up (C + H')) : Probe L sec _) (x .here - y) :=
      World.has_tap.mpr ⟨hd.typed, (World.has_tap.mp hd).2.cool (by simpa using hCH)⟩
    have hd2 : W.Has (Probe.tap (up (C + H')) : Probe L sec _) (x .here - y') := by
      rw [← World.has_shift (a := -up C), Probe.shift_tap, hup_sub]
      exact hd'
    have hsub := hd2.sub hd1
    have heq : (x .here - y') - (x .here - y) = y - y' := by ring
    rwa [heq] at hsub
  | node a hη tl tr hall ihl ihr =>
    obtain ⟨yl, yr, hl, hr, hy, hd⟩ := he
    obtain ⟨yl', yr', hl', hr', hy', hd'⟩ := he'
    have h3H' : 0 ≤ 3 * H' := by linarith
    have hCH3 : C + 3 * H' ≤ 3 * H := by linarith
    have hdl := ihl h3H' hCH3 hl hl'
    have hdr := ihr h3H' hCH3 hr hr'
    have hdl' : (W.shift (-up C)).Has (Probe.tap (up (3 * H')) : Probe L a.left _) (yl - yl') := by
      rw [← hup_sub (3 * H'), ← Probe.shift_tap, World.has_shift]
      exact hdl
    have hdr' : (W.shift (-up C)).Has (Probe.tap (up (3 * H')) : Probe L a.right _) (yr - yr') := by
      rw [← hup_sub (3 * H'), ← Probe.shift_tap, World.has_shift]
      exact hdr
    have hw : widen a (2 * H') ≤ 3 * H' := by rw [widen]; nlinarith [a.small]
    have hSl : Width.Side (W.shift (-up C)) a false (2 * H') (yl - yl') :=
      ⟨by linarith, hdl'.typed, (World.has_tap.mp hdl').2.cool (by simpa using hw)⟩
    have hSr : Width.Side (W.shift (-up C)) a true (2 * H') (yr - yr') :=
      ⟨by linarith, hdr'.typed, (World.has_tap.mp hdr').2.cool (by simpa using hw)⟩
    have hSl0 : Width.Side (W.shift (-up C)) a false 0 yl' :=
      ⟨le_rfl, hl'.out_has_zero.typed, by simpa using (World.has_tap.mp hl'.out_has_zero).2⟩
    have hSr0 : Width.Side (W.shift (-up C)) a true 0 yr' :=
      ⟨le_rfl, hr'.out_has_zero.typed, by simpa using (World.has_tap.mp hr'.out_has_zero).2⟩
    have unshift_mask {z : W.Val (fun _ => R)}
        (hz : (W.shift (-up C)).Has (Probe.mask (I := a.all) a.mid 0 (up H')) z) :
        W.Has (Probe.mask (I := a.all) a.mid 0 (up (C + H'))) z := by
      have h1 : W.Has (Probe.mask (I := a.all) a.mid (up C) (up (C + H'))) z := by
        rw [← World.has_shift (a := -up C), Probe.shift_mask _ _ _ a.mid_le,
          add_neg_cancel, hup_sub]
        exact hz
      exact h1.mono (mask_zero_le_mask_up a.mid_le hC hH')
    have hm1 := unshift_mask (hSl.combine hSr0 (h := H') (by linarith) (fun _ u v => u * v))
    have hm2 := unshift_mask (hSl0.combine hSr (h := H') (by linarith) (fun _ u v => u * v))
    have hm3 := unshift_mask (hSl.combine hSr (h := H') (by linarith) (fun _ u v => u * v))
    have hm_d' := unshift_mask hd'
    have hm_d : W.Has (Probe.mask (I := a.all) a.mid 0 (up (C + H'))) (yl * yr - y) :=
      hd.mono (Probe.mask_mono a.mid_le fun _ _ => by simpa using hCH)
    have hcomb := (((hm1.add hm2).add hm3).add hm_d').sub hm_d
    have hcomb' : W.Has (Probe.mask (I := a.all) a.mid 0 (up (C + H'))) (y - y') :=
      hcomb.congr (.of_forall fun i => funext fun w => by
        simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; ring)
    have hy'_W : W.Has (Probe.tap (up C) : Probe L a.mid _) y' := by
      rw [← World.has_shift (a := -up C), Probe.shift_tap, add_neg_cancel]
      exact hy'
    exact has_tap_of_mask_typed a.mid_le (hy.typed.sub hy'_W.typed) hcomb'

/-- Shifted tree propagation with ZERO angular distortion on the uniform base shift `C ≥ 0`:
if each leaf `p` is tapped at `C + u p` (`u p ≥ 0`) and `C + weightedAvg η u ≤ H`, then the root
output `y` is tapped at `C + weightedAvg η u`! -/
theorem propagate_shifted {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {C H : ℝ} (hC : 0 ≤ C) {x : LeafPath t → W.Val (fun _ => R)} {y : W.Val (fun _ => R)}
    (he : TreeEval W ta H x y) {u : LeafPath t → ℝ} (hu0 : ∀ p, 0 ≤ u p)
    (hu : ∀ p, W.Has (Probe.tap (up (C + u p)) : Probe L (ta.leafSec p) _) (x p))
    (hH : C + weightedAvg η u ≤ H) :
    W.Has (Probe.tap (up (C + weightedAvg η u)) : Probe L sec _) y := by
  have hη0 : 0 ≤ η := by
    cases ta with
    | leaf hη _ _ _ _ => exact hη.le
    | node a hη _ _ _ => exact hη ▸ a.pos.le
  set H' := weightedAvg η u
  have hH'0 : 0 ≤ H' := weightedAvg_nonneg hη0 hu0
  have hup_sub (a : ℝ) : up (C + a) + -up C = up a := by
    rw [up_add, add_neg_cancel_comm]
  have hu' : ∀ p, (W.shift (-up C)).Has (Probe.tap (up (u p)) : Probe L (ta.leafSec p) _) (x p) := by
    intro p
    rw [← hup_sub (u p), ← Probe.shift_tap, World.has_shift]
    exact hu p
  have hx0' : ∀ p, (W.shift (-up C)).Has (Probe.tap 0 : Probe L (ta.leafSec p) _) (x p) := fun p =>
    World.has_tap.mpr ⟨(hu' p).typed, (World.has_tap.mp (hu' p)).2.cool (by simpa using hu0 p)⟩
  obtain ⟨y', he'⟩ := exists_eval (W := W.shift (-up C)) ta (H := H') x hx0'
  have hy'_shift : (W.shift (-up C)).Has (Probe.tap (up H') : Probe L sec _) y' :=
    he'.propagate hu0 hu' le_rfl
  have hy' : W.Has (Probe.tap (up (C + H')) : Probe L sec _) y' := by
    rw [← World.has_shift (a := -up C), Probe.shift_tap, hup_sub]
    exact hy'_shift
  have hdiff : W.Has (Probe.tap (up (C + H')) : Probe L sec _) (y - y') :=
    sub_has_shift hC hH'0 hH he he'
  have hadd := hdiff.add hy'
  have heq : (y - y') + y' = y := by ring
  rwa [heq] at hadd

end TreeEval

/-! ### Basis Multiplication Bounds and Tree Shadows (`lem:C1-shadow`) -/

/-- Multiplicative structure constant of a finite `ℤ`-basis `b` of `𝓞 K`. -/
def basisMulConst {K S : Type} [Field K] [Finite S] (b : Module.Basis S ℤ (𝓞 K)) : ℝ :=
  letI : Fintype S := Fintype.ofFinite S
  max 1 (∑ k : S, ∑ i : S, ∑ j : S, |(b.equivFun (b i * b j) k : ℝ)|)

lemma one_le_basisMulConst {K S : Type} [Field K] [Finite S] (b : Module.Basis S ℤ (𝓞 K)) :
    1 ≤ basisMulConst b := le_max_left _ _

lemma basis_mul_coord_le {K S : Type} [Field K] [Finite S] (b : Module.Basis S ℤ (𝓞 K))
    {x y : 𝓞 K} {Mx My : ℝ} (hMx : 0 ≤ Mx) (hMy : 0 ≤ My)
    (hx : ∀ i, |(b.equivFun x i : ℝ)| ≤ Mx) (hy : ∀ j, |(b.equivFun y j : ℝ)| ≤ My) (k : S) :
    |(b.equivFun (x * y) k : ℝ)| ≤ basisMulConst b * Mx * My := by
  let : Fintype S := Fintype.ofFinite S
  have hdecomp : x * y = ∑ i : S, ∑ j : S, (b.equivFun x i * b.equivFun y j) • (b i * b j) := by
    have h1 : x = ∑ i : S, b.equivFun x i • b i := (b.sum_equivFun x).symm
    have h2 : y = ∑ j : S, b.equivFun y j • b j := (b.sum_equivFun y).symm
    conv_lhs => rw [h1, h2]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm]
  have hcoord : (b.equivFun (x * y) k : ℝ) =
      ∑ i : S, ∑ j : S, (b.equivFun x i : ℝ) * (b.equivFun y j : ℝ) *
        (b.equivFun (b i * b j) k : ℝ) := by
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul]
  rw [hcoord]
  calc |∑ i : S, ∑ j : S, (b.equivFun x i : ℝ) * (b.equivFun y j : ℝ) *
          (b.equivFun (b i * b j) k : ℝ)|
      ≤ ∑ i : S, |∑ j : S, (b.equivFun x i : ℝ) * (b.equivFun y j : ℝ) *
          (b.equivFun (b i * b j) k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : S, ∑ j : S, |(b.equivFun x i : ℝ) * (b.equivFun y j : ℝ) *
          (b.equivFun (b i * b j) k : ℝ)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : S, ∑ j : S, Mx * My * |(b.equivFun (b i * b j) k : ℝ)| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hx i) (hy j) (abs_nonneg _) hMx) (abs_nonneg _)
    _ = (∑ i : S, ∑ j : S, |(b.equivFun (b i * b j) k : ℝ)|) * (Mx * My) := by
        simp_rw [← Finset.mul_sum, mul_comm (Mx * My)]
    _ ≤ basisMulConst b * (Mx * My) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hMx hMy)
        refine (le_trans ?_ (le_max_right 1 _))
        have hmem : k ∈ (Finset.univ : Finset S) := Finset.mem_univ k
        exact Finset.single_le_sum
          (f := fun k' : S => ∑ i : S, ∑ j : S, |(b.equivFun (b i * b j) k' : ℝ)|)
          (fun k' _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hmem
    _ = basisMulConst b * Mx * My := by ring

/-- Additive log-coordinate overhead per `BatchRing K q δ` multiplication in basis `b`. -/
def batchRingMulLog {K S : Type} [Field K] [Finite S] (b : Module.Basis S ℤ (𝓞 K))
    (q : ℕ) (δ : 𝓞 K) : ℝ :=
  letI : Fintype S := Fintype.ofFinite S
  Real.log (max 1 (q : ℝ)) + 2 * Real.log (basisMulConst b) +
    Real.log (max 1 (∑ s : S, |(b.equivFun δ s : ℝ)| + ∑ s : S, |(b.equivFun (1 : 𝓞 K) s : ℝ)|))

lemma batchRingMulLog_nonneg {K S : Type} [Field K] [Finite S] (b : Module.Basis S ℤ (𝓞 K))
    (q : ℕ) (δ : 𝓞 K) : 0 ≤ batchRingMulLog b q δ := by
  unfold batchRingMulLog
  exact add_nonneg
    (add_nonneg (Real.log_nonneg (le_max_left _ _))
      (mul_nonneg (by norm_num) (Real.log_nonneg (one_le_basisMulConst b))))
    (Real.log_nonneg (le_max_left _ _))

lemma batchRing_mul_basis_bound {K S : Type} [Field K] [Finite S] (b : Module.Basis S ℤ (𝓞 K))
    {q : ℕ} [NeZero q] {δ : 𝓞 K} {x y : BatchRing K q δ} {Rx Ry : ℝ}
    (hx : ∀ j s, |(b.equivFun (x.coeff j) s : ℝ)| ≤ Real.exp Rx)
    (hy : ∀ j s, |(b.equivFun (y.coeff j) s : ℝ)| ≤ Real.exp Ry) (k : Fin q) (s : S) :
    |(b.equivFun ((x * y).coeff k) s : ℝ)| ≤ Real.exp (Rx + Ry + batchRingMulLog b q δ) := by
  let : Fintype S := Fintype.ofFinite S
  set M_tw : ℝ := max 1 (∑ s' : S, |(b.equivFun δ s' : ℝ)| + ∑ s' : S, |(b.equivFun (1 : 𝓞 K) s' : ℝ)|)
  have hM_tw1 : 1 ≤ M_tw := le_max_left _ _
  have htw_le : ∀ (i j : Fin q) (s' : S), |(b.equivFun (BatchRing.twist q δ k i j) s' : ℝ)| ≤ M_tw := by
    intro i j s'
    unfold BatchRing.twist
    split_ifs
    · refine le_trans ?_ (le_max_right 1 _)
      have hle : |(b.equivFun (1 : 𝓞 K) s' : ℝ)| ≤ ∑ s'' : S, |(b.equivFun (1 : 𝓞 K) s'' : ℝ)| :=
        Finset.single_le_sum (f := fun s'' => |(b.equivFun (1 : 𝓞 K) s'' : ℝ)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ s')
      have h0 : 0 ≤ ∑ s'' : S, |(b.equivFun δ s'' : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    · refine le_trans ?_ (le_max_right 1 _)
      have hle : |(b.equivFun δ s' : ℝ)| ≤ ∑ s'' : S, |(b.equivFun δ s'' : ℝ)| :=
        Finset.single_le_sum (f := fun s'' => |(b.equivFun δ s'' : ℝ)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ s')
      have h0 : 0 ≤ ∑ s'' : S, |(b.equivFun (1 : 𝓞 K) s'' : ℝ)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    · simp only [map_zero, Pi.zero_apply, Int.cast_zero, abs_zero]
      linarith
  have hrow : ∀ i : Fin q,
      |(b.equivFun (∑ j : Fin q, BatchRing.twist q δ k i j * (x.coeff i * y.coeff j)) s : ℝ)| ≤
        basisMulConst b * M_tw * (basisMulConst b * Real.exp Rx * Real.exp Ry) := by
    intro i
    have hq : 0 < q := NeZero.pos q
    let j₀ : Fin q := ⟨(k.val + q - i.val) % q, Nat.mod_lt _ hq⟩
    have hsingle : ∑ j : Fin q, BatchRing.twist q δ k i j * (x.coeff i * y.coeff j) =
        BatchRing.twist q δ k i j₀ * (x.coeff i * y.coeff j₀) := by
      rw [Finset.sum_eq_single j₀]
      · intro j _ hj
        have hzero : BatchRing.twist q δ k i j = 0 := by
          rw [BatchRing.twist_eq_mod]
          have hne : (i.val + j.val) % q ≠ k.val := by
            intro hmod
            apply hj; apply Fin.ext
            have hi := i.isLt; have hj' := j.isLt; have hk := k.isLt
            dsimp only [j₀]
            rcases lt_or_ge (i.val + j.val) q with hlt | hge
            · rw [Nat.mod_eq_of_lt hlt] at hmod
              have hsub : k.val + q - i.val = j.val + q := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hj']
            · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hmod
              have hsub : k.val + q - i.val = j.val := by omega
              rw [hsub, Nat.mod_eq_of_lt hj']
          simp [hne]
        simp [hzero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsingle]
    have hxy : ∀ s', |(b.equivFun (x.coeff i * y.coeff j₀) s' : ℝ)| ≤
        basisMulConst b * Real.exp Rx * Real.exp Ry :=
      basis_mul_coord_le b (Real.exp_pos _).le (Real.exp_pos _).le (hx i) (hy j₀)
    have hC0 : 0 ≤ basisMulConst b := (zero_le_one.trans (one_le_basisMulConst b))
    exact basis_mul_coord_le b (zero_le_one.trans hM_tw1)
      (mul_nonneg (mul_nonneg hC0 (Real.exp_pos _).le) (Real.exp_pos _).le)
      (htw_le i j₀) hxy s
  rw [BatchRing.mul_coeff, map_sum, Finset.sum_apply, Int.cast_sum]
  calc |∑ i : Fin q, (b.equivFun (∑ j : Fin q, BatchRing.twist q δ k i j *
          (x.coeff i * y.coeff j)) s : ℝ)|
      ≤ ∑ i : Fin q, |(b.equivFun (∑ j : Fin q, BatchRing.twist q δ k i j *
          (x.coeff i * y.coeff j)) s : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin q, basisMulConst b * M_tw * (basisMulConst b * Real.exp Rx * Real.exp Ry) :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = (q : ℝ) * (basisMulConst b ^ 2 * M_tw) * (Real.exp Rx * Real.exp Ry) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ max 1 (q : ℝ) * (basisMulConst b ^ 2 * M_tw) * (Real.exp Rx * Real.exp Ry) := by
        have hpos : 0 ≤ basisMulConst b ^ 2 * M_tw * (Real.exp Rx * Real.exp Ry) := by
          have := one_le_basisMulConst b; positivity
        have := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (q : ℝ)) hpos
        linarith
    _ = Real.exp (Rx + Ry + batchRingMulLog b q δ) := by
        have hq1 : (0 : ℝ) < max 1 (q : ℝ) := lt_of_lt_of_le one_pos (le_max_left _ _)
        have hC1 : (0 : ℝ) < basisMulConst b := lt_of_lt_of_le one_pos (one_le_basisMulConst b)
        have hM1 : (0 : ℝ) < M_tw := lt_of_lt_of_le one_pos hM_tw1
        unfold batchRingMulLog
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
          Real.exp_log hq1, Real.exp_log hM1,
          show (2 : ℝ) * Real.log (basisMulConst b) = Real.log (basisMulConst b ^ 2) by
            rw [Real.log_pow]; norm_num,
          Real.exp_log (pow_pos hC1 2)]
        ring

lemma BatchRing.eq_sum_scalar_Tpow {K : Type} [Field K] {q : ℕ} [NeZero q] {δ : 𝓞 K}
    (x : BatchRing K q δ) :
    x = ∑ k : Fin q, BatchRing.scalar (x.coeff k) * BatchRing.Tpow k.val := by
  apply BatchRing.ext
  funext j
  have hsum : (∑ k : Fin q, BatchRing.scalar (x.coeff k) * BatchRing.Tpow k.val :
      BatchRing K q δ).coeff j =
      ∑ k : Fin q, (BatchRing.scalar (x.coeff k) * BatchRing.Tpow k.val :
        BatchRing K q δ).coeff j := by
    let ev : BatchRing K q δ →+ 𝓞 K :=
      { toFun := fun z => z.coeff j, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact map_sum ev _ _
  rw [hsum, Finset.sum_eq_single j]
  · rw [BatchRing.scalar_mul_coeff, BatchRing.Tpow]
    have hmod : j.val % q = j.val := Nat.mod_eq_of_lt j.isLt
    have hdiv : j.val / q = 0 := Nat.div_eq_of_lt j.isLt
    simp [hmod, hdiv]
  · intro k _ hkj
    rw [BatchRing.scalar_mul_coeff, BatchRing.Tpow]
    have hmod : k.val % q = k.val := Nat.mod_eq_of_lt k.isLt
    have hne : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
    simp [hmod, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Structural witness that a `ShadowChain` and root map `out` realize a binary multiplication tree
shadow for `ta : TreeAngle t η sec`, recording the child shadows and exact `HasTapMod` cut
congruence at every internal gate. -/
inductive IsTreeShadow {K X : Type} [Field K] [Finite X] [Nonempty X]
    (A : Env X) {q : ℕ} [NeZero q] (δ : 𝓞 K) :
    {t : GateTree} → {η : ℝ} → {sec : Sector} → TreeAngle t η sec →
    (H : ℝ) → ((p : LeafPath t) → X → BatchRing K q δ) →
    {Aux : Type} → [Finite Aux] → [Nonempty Aux] → {auxEnv : Env Aux} →
    ShadowChain A Aux auxEnv → (X × Aux → BatchRing K q δ) → Prop
  | leaf {η : ℝ} {sec : Sector} (ta : TreeAngle .leaf η sec) (H : ℝ)
      (leaf : LeafPath .leaf → X → BatchRing K q δ)
      (hleaf : A.Typed sec (leaf .here)) :
      IsTreeShadow A δ ta H leaf ShadowChain.nil (fun z => leaf .here z.1)
  | node {l r : GateTree} {η : ℝ} (a : OAI.NumberTheory.Beal.Angle) (hη : a.η = η)
      {tl : TreeAngle l η a.left} {tr : TreeAngle r η a.right}
      (hall : a.all = TreeAngle.allSec)
      (H : ℝ) (leaf : LeafPath (.node l r) → X → BatchRing K q δ)
      {AuxL AuxR Aux : Type} [Finite AuxL] [Nonempty AuxL] [Finite AuxR] [Nonempty AuxR]
      [Finite Aux] [Nonempty Aux]
      {auxEnvL : Env AuxL} {auxEnvR : Env AuxR} {auxEnv : Env Aux}
      {chL : ShadowChain A AuxL auxEnvL} {chR : ShadowChain A AuxR auxEnvR}
      {ch : ShadowChain A Aux auxEnv}
      {outL : X × AuxL → BatchRing K q δ} {outR : X × AuxR → BatchRing K q δ}
      {out : X × Aux → BatchRing K q δ}
      (sl : IsTreeShadow A δ tl (3 * H) (fun p => leaf (.left p)) chL outL)
      (sr : IsTreeShadow A δ tr (3 * H) (fun p => leaf (.right p)) chR outR)
      (projL : Aux → AuxL) (projR : Aux → AuxR)
      (hout_typed : (A.prod auxEnv).Typed a.mid out)
      (hseesL : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
        ∀ (W : World L) (z : W.Val (fun _ => X × Aux)), W.Sees (ch.read L s) z →
          W.Sees (chL.read L s) (fun i w => ((z i w).1, projL (z i w).2)))
      (hseesR : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
        ∀ (W : World L) (z : W.Val (fun _ => X × Aux)), W.Sees (ch.read L s) z →
          W.Sees (chR.read L s) (fun i w => ((z i w).1, projR (z i w).2)))
      (htap : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
        ∀ (W : World L) (z : W.Val (fun _ => X × Aux)), W.Sees (ch.read L s) z →
          ∀ k : Fin q, W.HasTapMod a.cut (s * H) 0 (fun i w =>
            (outL ((z i w).1, projL (z i w).2) * outR ((z i w).1, projR (z i w).2)).coeff k -
              (out (z i w)).coeff k)) :
      IsTreeShadow A δ (.node a hη tl tr hall) H leaf ch out

namespace IsTreeShadow

lemma out_typed {K X : Type} [Field K] [Finite X] [Nonempty X]
    {A : Env X} {q : ℕ} [NeZero q] {δ : 𝓞 K}
    {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {H : ℝ} {leaf : (p : LeafPath t) → X → BatchRing K q δ}
    {Aux : Type} [Finite Aux] [Nonempty Aux] {auxEnv : Env Aux}
    {ch : ShadowChain A Aux auxEnv} {out : X × Aux → BatchRing K q δ}
    (hts : IsTreeShadow A δ ta H leaf ch out) :
    (A.prod auxEnv).Typed sec out := by
  cases hts with
  | leaf _ _ _ hleaf => exact fun _ _ h => hleaf h.1
  | node _ _ _ _ _ _ _ _ _ hout _ _ _ => exact hout

/-- In ANY finite commutative ring quotient `φ : BatchRing K q δ →+* R`, at any scale `s ≥ 0`,
a tree shadow produces a `TreeEval` witness at accuracy `s * H`. -/
theorem treeEval {K X : Type} [Field K] [Finite X] [Nonempty X]
    {A : Env X} {q : ℕ} [NeZero q] {δ : 𝓞 K}
    {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {H : ℝ} {leaf : (p : LeafPath t) → X → BatchRing K q δ}
    {Aux : Type} [Finite Aux] [Nonempty Aux] {auxEnv : Env Aux}
    {ch : ShadowChain A Aux auxEnv} {out : X × Aux → BatchRing K q δ}
    (hts : IsTreeShadow A δ ta H leaf ch out)
    {R : Type} [CommRing R] [Finite R] (φ : BatchRing K q δ →+* R)
    {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ} (hs : 0 ≤ s)
    (W : World L) (z : W.Val (fun _ => X × Aux)) (hz : W.Sees (ch.read L s) z) :
    TreeEval W ta (s * H) (fun p i w => φ (leaf p (z i w).1)) (fun i w => φ (out (z i w))) := by
  induction hts with
  | leaf ta H leaf hleaf =>
    rename_i η' sec'
    have ha := hz.assigns
    have hty : W.Typed sec' (fun i w => φ (leaf .here (z i w).1)) :=
      ha.typed (f := fun _ y => φ (leaf .here y.1))
        (.of_forall fun _ _ _ h => by dsimp only; rw [hleaf h.1])
    have hy0 : W.Has (Probe.tap 0 : Probe L sec' _) (fun i w => φ (leaf .here (z i w).1)) :=
      World.has_tap.mpr ⟨hty, ha.zero.map fun _ y => φ (leaf .here y.1)⟩
    cases ta with
    | leaf _ _ _ _ _ =>
      refine ⟨hy0, ?_⟩
      rw [sub_self]; exact World.has_zero
  | @node l r η' a hη tl tr hall H leaf AuxL' AuxR' Aux' _ _ _ _ _ _ auxEnvL' auxEnvR' auxEnv'
      chL' chR' ch' outL' outR' out' sl sr projL projR hout hseesL hseesR htap ihl ihr =>
    have hzL := hseesL L hs W z hz
    have hzR := hseesR L hs W z hz
    have hl := ihl (fun i w => ((z i w).1, projL (z i w).2)) hzL
    have hr := ihr (fun i w => ((z i w).1, projR (z i w).2)) hzR
    have ha := hz.assigns
    have hy0 : W.Has (Probe.tap 0 : Probe L a.mid _) (fun i w => φ (out' (z i w))) :=
      World.has_tap.mpr ⟨ha.typed (f := fun _ y => φ (out' y))
          (.of_forall fun _ _ _ h => by dsimp only; rw [hout h]),
        ha.zero.map fun _ y => φ (out' y)⟩
    have hcoord_mask : ∀ k : Fin q,
        W.Has (Probe.mask (I := a.all) a.mid 0 (up (s * H)))
          (fun i w => φ (BatchRing.scalar
            ((outL' ((z i w).1, projL (z i w).2) * outR' ((z i w).1, projR (z i w).2)).coeff k -
              (out' (z i w)).coeff k) * BatchRing.Tpow k.val)) := by
      intro k
      let ψ : 𝓞 K →+ R :=
        { toFun := fun c => φ (BatchRing.scalar c * BatchRing.Tpow k.val)
          map_zero' := by simp
          map_add' := fun c₁ c₂ => by simp [map_add, add_mul] }
      exact (htap L hs W z hz k).send (fun _ => ψ) (fun _ _ => by simp)
    have hsum_mask : W.Has (Probe.mask (I := a.all) a.mid 0 (up (s * H)))
        (∑ k : Fin q, fun i w => φ (BatchRing.scalar
          ((outL' ((z i w).1, projL (z i w).2) * outR' ((z i w).1, projR (z i w).2)).coeff k -
            (out' (z i w)).coeff k) * BatchRing.Tpow k.val)) :=
      Finset.sum_induction _ (fun v => W.Has (Probe.mask (I := a.all) a.mid 0 (up (s * H))) v)
        (fun _ _ h₁ h₂ => h₁.add h₂) World.has_zero (fun k _ => hcoord_mask k)
    have hdiff : W.Has (Probe.mask (I := a.all) a.mid 0 (up (s * H)))
        ((fun i w => φ (outL' ((z i w).1, projL (z i w).2))) *
          (fun i w => φ (outR' ((z i w).1, projR (z i w).2))) -
          (fun i w => φ (out' (z i w)))) := by
      refine hsum_mask.congr (.of_forall fun i => funext fun w => ?_)
      simp only [Finset.sum_apply, Pi.sub_apply, Pi.mul_apply]
      rw [← map_sum]
      have hdecomp :
          ∑ k : Fin q,
            BatchRing.scalar ((outL' ((z i w).1, projL (z i w).2) *
              outR' ((z i w).1, projR (z i w).2)).coeff k - (out' (z i w)).coeff k) *
              BatchRing.Tpow k.val =
          outL' ((z i w).1, projL (z i w).2) * outR' ((z i w).1, projR (z i w).2) -
            out' (z i w) := by
        simpa [BatchRing.sub_coeff] using
          (BatchRing.eq_sum_scalar_Tpow
            (outL' ((z i w).1, projL (z i w).2) * outR' ((z i w).1, projR (z i w).2) -
              out' (z i w))).symm
      rw [hdecomp, map_sub, map_mul]
    have h3sH : 3 * (s * H) = s * (3 * H) := by ring
    exact ⟨fun i w => φ (outL' ((z i w).1, projL (z i w).2)),
      fun i w => φ (outR' ((z i w).1, projR (z i w).2)),
      h3sH ▸ hl, h3sH ▸ hr, hy0, hdiff⟩

end IsTreeShadow

/-- Explicit recursive construction of a series-independent `TreeShadow` with margin parameter `ℓ ≥ 0`,
giving exact basis coordinate bound and explicit `SectorTap.fee` error bound. -/
theorem exists_treeShadow {K X S : Type} [Field K] [Finite X] [Nonempty X] [Finite S]
    (A : Env X) (b : Module.Basis S ℤ (𝓞 K)) {q : ℕ} [NeZero q] (δ : 𝓞 K)
    {t : GateTree} {η : ℝ} {sec : Sector} (ta : TreeAngle t η sec)
    (leaf : (p : LeafPath t) → X → BatchRing K q δ)
    (hleaf : ∀ p, A.Typed (ta.leafSec p) (leaf p))
    {H ℓ : ℝ} (hH : 0 ≤ H) (hℓ : 0 ≤ ℓ)
    {Y : LeafPath t → ℝ} (hY : ∀ p, 0 ≤ Y p)
    (hbound : ∀ p x k s, |(b.equivFun ((leaf p x).coeff k) s : ℝ)| ≤ Real.exp (Y p)) :
    ∃ (Aux : Type) (_ : Finite Aux) (_ : Nonempty Aux) (auxEnv : Env Aux)
      (ch : ShadowChain A Aux auxEnv) (out : X × Aux → BatchRing K q δ),
      IsTreeShadow A δ ta H leaf ch out ∧
      ch.err ≤ (t.numInternal : ℝ) *
        (2 * SectorTap.fee (Nat.card (Fin q × S)) (3 ^ t.height * H) 2
          ((∑ p : LeafPath t, Y p) + (t.numInternal : ℝ) * (batchRingMulLog b q δ + 2 * ℓ)) ℓ) ∧
      (∀ z k s, |(b.equivFun ((out z).coeff k) s : ℝ)| ≤
        Real.exp ((∑ p : LeafPath t, Y p) + (t.numInternal : ℝ) * (batchRingMulLog b q δ + 2 * ℓ))) := by
  induction ta generalizing H with
  | leaf hη hηs sec hsec hmass =>
    have huniv : (Finset.univ : Finset (LeafPath .leaf)) = {.here} := by
      ext p; cases p; simp
    refine ⟨Unit, inferInstance, inferInstance, Env.atom TreeAngle.allSec Unit,
      ShadowChain.nil, fun z => leaf .here z.1,
      .leaf _ H leaf (hleaf .here), ?_, ?_⟩
    · simp [ShadowChain.err, GateTree.numInternal]
    · intro z k s
      simpa [huniv, GateTree.numInternal] using hbound .here z.1 k s
  | @node l r η a hη tl tr hall ihl ihr =>
    have h3H : 0 ≤ 3 * H := by linarith
    obtain ⟨AuxL, _, _, auxEnvL, chL, outL, htsL, herrL, hbdL⟩ :=
      ihl (fun p => leaf (.left p)) (fun p => hleaf (.left p)) h3H
        (fun p => hY (.left p)) (fun p => hbound (.left p))
    obtain ⟨AuxR, _, _, auxEnvR, chR, outR, htsR, herrR, hbdR⟩ :=
      ihr (fun p => leaf (.right p)) (fun p => hleaf (.right p)) h3H
        (fun p => hY (.right p)) (fun p => hbound (.right p))
    obtain ⟨AuxLR, _, _, auxEnvLR, chLR, eLR, _, herrLR, hisoLR, hreadLR⟩ :=
      chL.exists_prod chR
    let C_log := batchRingMulLog b q δ
    have hC_log : 0 ≤ C_log := batchRingMulLog_nonneg b q δ
    set RL := (∑ p : LeafPath l, Y (.left p)) + (l.numInternal : ℝ) * (C_log + 2 * ℓ)
    set RR := (∑ p : LeafPath r, Y (.right p)) + (r.numInternal : ℝ) * (C_log + 2 * ℓ)
    have hRL0 : 0 ≤ RL := add_nonneg (Finset.sum_nonneg fun p _ => hY (.left p)) (by positivity)
    have hRR0 : 0 ≤ RR := add_nonneg (Finset.sum_nonneg fun p _ => hY (.right p)) (by positivity)
    set Rprod := RL + RR + C_log
    have hRprod0 : 0 ≤ Rprod := by linarith
    have hsumY : ∑ p : LeafPath (.node l r), Y p =
        (∑ p : LeafPath l, Y (.left p)) + ∑ p : LeafPath r, Y (.right p) := by
      rw [Fintype.sum_equiv (LeafPath.nodeEquiv l r) _
        (fun s => match s with | .inl p => Y (.left p) | .inr p => Y (.right p))
        (fun p => by cases p <;> rfl), Fintype.sum_sum_type]
    have hRroot_eq : Rprod + ℓ + ℓ =
        (∑ p : LeafPath (.node l r), Y p) +
          ((GateTree.node l r).numInternal : ℝ) * (C_log + 2 * ℓ) := by
      simp only [Rprod, RL, RR, hsumY, GateTree.numInternal, Nat.cast_add, Nat.cast_one]
      ring
    let f_prod : X × AuxLR → Fin q → 𝓞 K := fun z =>
      (outL (z.1, (eLR z.2).1) * outR (z.1, (eLR z.2).2)).coeff
    have hloc_L : (A.prod auxEnvLR).Local (A.prod auxEnvL) (fun z => (z.1, (eLR z.2).1)) :=
      fun I x y h => ⟨h.1, ((hisoLR I x.2 y.2).mp h.2).1⟩
    have hloc_R : (A.prod auxEnvLR).Local (A.prod auxEnvR) (fun z => (z.1, (eLR z.2).2)) :=
      fun I x y h => ⟨h.1, ((hisoLR I x.2 y.2).mp h.2).2⟩
    have hf_typed : (A.prod auxEnvLR).Typed a.cut.I f_prod := by
      intro z₁ z₂ h
      have hL : outL (z₁.1, (eLR z₁.2).1) = outL (z₂.1, (eLR z₂.2).1) :=
        (htsL.out_typed.mono a.left_le) (hloc_L h)
      have hR : outR (z₁.1, (eLR z₁.2).2) = outR (z₂.1, (eLR z₂.2).2) :=
        (htsR.out_typed.mono a.right_le) (hloc_R h)
      dsimp [f_prod]; rw [hL, hR]
    have hD_cut : a.cut.I.hi - a.cut.I.lo ≤ 2 := by
      change a.all.hi - a.all.lo ≤ 2
      rw [hall]
      dsimp [TreeAngle.allSec]
      norm_num
    obtain ⟨AuxG, _, _, auxEnvG, chG, valG, herrG, hvalG_typed, hvalG_bd, hvalG_tap⟩ :=
      exists_castShadowChain (A.prod auxEnvLR) b a.cut f_prod hf_typed hD_cut hH hRprod0 hℓ
        (r := fun _ => Rprod) (fun _ => hRprod0) (fun _ => le_rfl)
        (fun z k s => batchRing_mul_basis_bound b
          (hbdL (z.1, (eLR z.2).1)) (hbdR (z.1, (eLR z.2).2)) k s)
    obtain ⟨Aux, _, _, auxEnv, ch, e, _, herr, hiso, hread⟩ := chLR.exists_comp chG
    let out : X × Aux → BatchRing K q δ := fun z => ⟨valG ((z.1, (e z.2).1), (e z.2).2)⟩
    have hloc_e : (A.prod auxEnv).Local ((A.prod auxEnvLR).prod auxEnvG)
        (fun z => ((z.1, (e z.2).1), (e z.2).2)) :=
      fun I x y h => ⟨⟨h.1, ((hiso I x.2 y.2).mp h.2).1⟩, ((hiso I x.2 y.2).mp h.2).2⟩
    have hout_typed : (A.prod auxEnv).Typed a.mid out := fun _ _ h => by
      apply BatchRing.ext
      exact hvalG_typed (hloc_e h)
    have hseesLR : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
        ∀ (W : World L) (z : W.Val (fun _ => X × Aux)), W.Sees (ch.read L s) z →
          W.Sees (chLR.read L s) (fun i w => ((z i w).1, (e (z i w).2).1)) ∧
          W.Sees (chG.read L s) (fun i w => (((z i w).1, (e (z i w).2).1), (e (z i w).2).2)) := by
      intro ι u L s _ W z hz
      rw [hread L s] at hz
      have hsup := (World.sees_comap (.of_forall fun _ => hloc_e)).mp hz |>.2
      obtain ⟨h1, h2⟩ := World.sees_sup.mp hsup
      exact ⟨(World.sees_comap (.of_forall fun _ => Env.local_fst)).mp h1 |>.2, h2⟩
    have hseesL : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
        ∀ (W : World L) (z : W.Val (fun _ => X × Aux)), W.Sees (ch.read L s) z →
          W.Sees (chL.read L s) (fun i w => ((z i w).1, (eLR (e (z i w).2).1).1)) := by
      intro ι u L s hs W z hz
      have hlr := (hseesLR L hs W z hz).1
      rw [hreadLR L s] at hlr
      exact (World.sees_comap (.of_forall fun _ => hloc_L)).mp (World.sees_sup.mp hlr).1 |>.2
    have hseesR : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
        ∀ (W : World L) (z : W.Val (fun _ => X × Aux)), W.Sees (ch.read L s) z →
          W.Sees (chR.read L s) (fun i w => ((z i w).1, (eLR (e (z i w).2).1).2)) := by
      intro ι u L s hs W z hz
      have hlr := (hseesLR L hs W z hz).1
      rw [hreadLR L s] at hlr
      exact (World.sees_comap (.of_forall fun _ => hloc_R)).mp (World.sees_sup.mp hlr).2 |>.2
    have htap : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
        ∀ (W : World L) (z : W.Val (fun _ => X × Aux)), W.Sees (ch.read L s) z →
          ∀ k : Fin q, W.HasTapMod a.cut (s * H) 0 (fun i w =>
            (outL ((z i w).1, (eLR (e (z i w).2).1).1) *
              outR ((z i w).1, (eLR (e (z i w).2).1).2)).coeff k - (out (z i w)).coeff k) := by
      intro ι u L s hs W z hz k
      exact hvalG_tap L hs W _ (hseesLR L hs W z hz).2 k
    have hts : IsTreeShadow A δ (.node a hη tl tr hall) H leaf ch out :=
      .node a hη hall H leaf htsL htsR (fun y => (eLR (e y).1).1) (fun y => (eLR (e y).1).2)
        hout_typed hseesL hseesR htap
    set Rroot := (∑ p : LeafPath (.node l r), Y p) +
        ((GateTree.node l r).numInternal : ℝ) * (C_log + 2 * ℓ)
    have hfee_mono {H₁ H₂ R₁ R₂ : ℝ} (hH1 : 0 ≤ H₁) (hH12 : H₁ ≤ H₂)
        (hR1 : 0 ≤ R₁) (hR12 : R₁ ≤ R₂) :
        SectorTap.fee (Nat.card (Fin q × S)) H₁ 2 R₁ ℓ ≤
          SectorTap.fee (Nat.card (Fin q × S)) H₂ 2 R₂ ℓ := by
      unfold SectorTap.fee
      have hc : (0 : ℝ) ≤ Nat.card (Fin q × S) := Nat.cast_nonneg _
      have he : 0 ≤ Real.exp (-ℓ / 4) := (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right hH12 hc) (by linarith) (by linarith)
          (mul_nonneg (hH1.trans hH12) hc)) he
    have hHL : 3 ^ l.height * (3 * H) ≤ 3 ^ (GateTree.node l r).height * H := by
      have h1 : l.height + 1 ≤ (GateTree.node l r).height := by
        simp [GateTree.height]
      have hpow : (3 : ℝ) ^ (l.height + 1) ≤ (3 : ℝ) ^ (GateTree.node l r).height :=
        pow_le_pow_right₀ (by norm_num) h1
      have hmul := mul_le_mul_of_nonneg_right hpow hH
      simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hmul
    have hHR : 3 ^ r.height * (3 * H) ≤ 3 ^ (GateTree.node l r).height * H := by
      have h1 : r.height + 1 ≤ (GateTree.node l r).height := by
        simp [GateTree.height]
      have hpow : (3 : ℝ) ^ (r.height + 1) ≤ (3 : ℝ) ^ (GateTree.node l r).height :=
        pow_le_pow_right₀ (by norm_num) h1
      have hmul := mul_le_mul_of_nonneg_right hpow hH
      simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hmul
    have hH0_le : H ≤ 3 ^ (GateTree.node l r).height * H := by
      have h1 : (1 : ℝ) ≤ 3 ^ (GateTree.node l r).height := one_le_pow₀ (by norm_num)
      nlinarith
    have hRL_le : RL ≤ Rroot := by
      have : Rroot = RL + RR + C_log + 2 * ℓ := by linarith [hRroot_eq]
      linarith
    have hRR_le : RR ≤ Rroot := by
      have : Rroot = RL + RR + C_log + 2 * ℓ := by linarith [hRroot_eq]
      linarith
    have hRprod_le : Rprod ≤ Rroot := by linarith [hRroot_eq]
    have herr_tot : ch.err ≤ ((GateTree.node l r).numInternal : ℝ) *
        (2 * SectorTap.fee (Nat.card (Fin q × S)) (3 ^ (GateTree.node l r).height * H) 2 Rroot ℓ) := by
      rw [herr, herrLR, herrG]
      have h1 := herrL.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hfee_mono (by positivity) hHL hRL0 hRL_le) (by norm_num))
        (Nat.cast_nonneg _))
      have h2 := herrR.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hfee_mono (by positivity) hHR hRR0 hRR_le) (by norm_num))
        (Nat.cast_nonneg _))
      have h3 := mul_le_mul_of_nonneg_left (hfee_mono hH hH0_le hRprod0 hRprod_le) (by norm_num : (0 : ℝ) ≤ 2)
      simp only [GateTree.numInternal, Nat.cast_add, Nat.cast_one]
      linarith
    refine ⟨Aux, inferInstance, inferInstance, auxEnv, ch, out, hts, herr_tot, fun z k s => ?_⟩
    simpa [out, hRroot_eq] using hvalG_bd ((z.1, (e z.2).1), (e z.2).2) k s

/-- **Lemma (`lem:C1-shadow`, Finite shadows)**: For any error tolerance `ε > 0`, any gate tree
`ta : TreeAngle t η sec`, and any leaf inputs in `BatchRing K q δ` bounded by `exp (Y p)` in an
integral basis `b`, there exists a series-independent `ShadowChain` and root shadow `out` with:
1. Structural `IsTreeShadow` witness (yielding `TreeEval` in every finite commutative ring quotient
   at accuracy `s * H` for all `s ≥ 0`),
2. Total perturbation error `ch.err ≤ ε` at scale `1` (hence `≤ s * ε` at every scale `s ≥ 0`),
3. Root shadow typed on `sec` with coordinate bound `exp (∑ Y + Δ_shadow)` for an explicit
   `ℓ ≥ 0` independent of any `Series u`. -/
theorem lem_C1_shadow {K X S : Type} [Field K] [Finite X] [Nonempty X] [Finite S]
    (A : Env X) (b : Module.Basis S ℤ (𝓞 K)) {q : ℕ} [NeZero q] (δ : 𝓞 K)
    {t : GateTree} {η : ℝ} {sec : Sector} (ta : TreeAngle t η sec)
    (leaf : (p : LeafPath t) → X → BatchRing K q δ)
    (hleaf : ∀ p, A.Typed (ta.leafSec p) (leaf p))
    {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 < ε)
    {Y : LeafPath t → ℝ} (hY : ∀ p, 0 ≤ Y p)
    (hbound : ∀ p x k s, |(b.equivFun ((leaf p x).coeff k) s : ℝ)| ≤ Real.exp (Y p)) :
    ∃ (ℓ : ℝ) (_ : 0 ≤ ℓ) (Aux : Type) (_ : Finite Aux) (_ : Nonempty Aux) (auxEnv : Env Aux)
      (ch : ShadowChain A Aux auxEnv) (out : X × Aux → BatchRing K q δ),
      IsTreeShadow A δ ta H leaf ch out ∧
      ch.err ≤ ε ∧
      (∀ z k s, |(b.equivFun ((out z).coeff k) s : ℝ)| ≤
        Real.exp ((∑ p : LeafPath t, Y p) + (t.numInternal : ℝ) * (batchRingMulLog b q δ + 2 * ℓ))) := by
  set M : ℝ := (t.numInternal : ℝ) * (2 * (3 ^ t.height * H * (Nat.card (Fin q × S) : ℝ)))
  set R₀ : ℝ := (∑ p : LeafPath t, Y p) + (t.numInternal : ℝ) * batchRingMulLog b q δ + 22
  set C₂ : ℝ := 2 * (t.numInternal : ℝ)
  have hM0 : 0 ≤ M := by positivity
  have hR0 : 0 ≤ R₀ := by
    have h1 : 0 ≤ ∑ p : LeafPath t, Y p := Finset.sum_nonneg fun p _ => hY p
    have h2 : 0 ≤ batchRingMulLog b q δ := batchRingMulLog_nonneg b q δ
    positivity
  have hC2 : 0 ≤ C₂ := by positivity
  -- Choose `ℓ ≥ 0` large enough so `M * (R₀ + C₂ * ℓ) * exp (-ℓ / 4) ≤ ε`.
  -- Since `exp (ℓ / 4) = (exp (ℓ / 8))^2 ≥ (1 + ℓ / 8)^2 ≥ 1 + (ℓ / 8)^2`,
  -- we have `(R₀ + C₂ * ℓ) * exp (-ℓ / 4) ≤ (R₀ + C₂ * ℓ) / (1 + ℓ^2 / 64)`.
  let ℓ : ℝ := max 1 (64 * M * (R₀ + C₂) / ε + 1)
  have hℓ1 : 1 ≤ ℓ := le_max_left _ _
  have hℓ0 : 0 ≤ ℓ := by linarith
  obtain ⟨Aux, _, _, auxEnv, ch, out, hts, herr, hbd⟩ :=
    exists_treeShadow A b δ ta leaf hleaf hH hℓ0 hY hbound
  refine ⟨ℓ, hℓ0, Aux, inferInstance, inferInstance, auxEnv, ch, out, hts, ?_, hbd⟩
  have hexp : (ℓ / 8) ^ 2 ≤ Real.exp (ℓ / 4) := by
    have h1 : ℓ / 8 ≤ Real.exp (ℓ / 8) := by linarith [Real.add_one_le_exp (ℓ / 8)]
    have h2 : (ℓ / 8) ^ 2 ≤ (Real.exp (ℓ / 8)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    have h3 : (Real.exp (ℓ / 8)) ^ 2 = Real.exp (ℓ / 4) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linarith
  have hinv : Real.exp (-ℓ / 4) ≤ 64 / ℓ ^ 2 := by
    rw [show -ℓ / 4 = -(ℓ / 4) by ring, Real.exp_neg]
    have hpos : 0 < (ℓ / 8) ^ 2 := by positivity
    calc (Real.exp (ℓ / 4))⁻¹ ≤ ((ℓ / 8) ^ 2)⁻¹ := inv_anti₀ hpos hexp
      _ = 64 / ℓ ^ 2 := by field_simp; ring
  have hlin : R₀ + C₂ * ℓ ≤ (R₀ + C₂) * ℓ := by nlinarith
  have hfee_eq : (t.numInternal : ℝ) *
      (2 * SectorTap.fee (Nat.card (Fin q × S)) (3 ^ t.height * H) 2
        ((∑ p : LeafPath t, Y p) + (t.numInternal : ℝ) * (batchRingMulLog b q δ + 2 * ℓ)) ℓ) =
      M * (R₀ + C₂ * ℓ) * Real.exp (-ℓ / 4) := by
    unfold SectorTap.fee; dsimp only [M, R₀, C₂]; ring
  rw [hfee_eq] at herr
  have hbound_ε : M * (R₀ + C₂ * ℓ) * Real.exp (-ℓ / 4) ≤ ε := by
    calc M * (R₀ + C₂ * ℓ) * Real.exp (-ℓ / 4)
        ≤ M * ((R₀ + C₂) * ℓ) * (64 / ℓ ^ 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hlin hM0) hinv (Real.exp_pos _).le ?_
          positivity
      _ = (64 * M * (R₀ + C₂)) / ℓ := by field_simp
      _ ≤ ε := by
          rw [div_le_iff₀ (by linarith)]
          have hℓ_ge : 64 * M * (R₀ + C₂) / ε + 1 ≤ ℓ := le_max_right _ _
          have h1 : 64 * M * (R₀ + C₂) / ε ≤ ℓ := by linarith
          linarith [(div_le_iff₀ hε).mp h1]
  exact herr.trans hbound_ε

end FiniteShadows

/-! ## Section 6 · Supply from Marked Leaves (`lem:C1-marker`) -/

section TreeMarkerSupply

open OAI.NumberTheory.Beal.Jets

lemma leafBand_leaf {η : ℝ} (hη : 0 < η) (hη1 : η < 1) (d : ℕ) (D : Band)
    (a : OAI.NumberTheory.Beal.Angle) (ha : a.η = η) :
    leafBand hη hη1 d (a.leaf D) = leafBand hη hη1 (d + 1) D := by
  ext <;> simp [leafBand, Angle.leaf, ha, pow_succ, mul_assoc, mul_left_comm]

/-- Left-sided energy gate for rectangular strips across an angle `a` (`η ≤ 1/10`):
`(rect (a.leaf D) h, ⊥) ↦ rect D (h / 3)`. -/
lemma strip_gate_leaf_left {p : Nat.Primes} {b : Budget p}
    (a : OAI.NumberTheory.Beal.Angle) (D : Band) {h : ℝ}
    (hh : 0 ≤ h) (hen : (a.leaf D).hi * h ≤ b.energy) :
    Strip.Gate a (Strip.rect b (a.leaf D) h) ⊥ (Strip.rect b D (h / 3)) := by
  intro r₁ r₂ r hr hsum hr₁ hr₂
  rw [Strip.bot_apply, mul_zero, add_zero]
  have hflat : (Strip.rect b (a.leaf D) h).Flat (a.leaf D) h := Strip.rect_flat hh hen
  have hrect_out := (Strip.le_rect (b := b) (D := D) (by linarith : 0 ≤ h / 3)).mp le_rfl
  by_cases hrD : r ∈ D
  · have hr₁_mem : r₁ ∈ a.leaf D := by
      have h1 : (1 - a.η) / 2 * D.lo ≤ (1 - a.η) / 2 * r :=
        mul_le_mul_of_nonneg_left hrD.1 (by linarith [a.small])
      have h2 : (1 + a.η) / 2 * r < (1 + a.η) / 2 * D.hi :=
        mul_lt_mul_of_pos_left hrD.2 (by linarith [a.pos])
      exact ⟨h1.trans hr₁.1, hr₁.2.trans_lt h2⟩
    have hv1 : (Strip.rect b (a.leaf D) h) r₁ = h := hflat.of_mem hr₁_mem
    have hvo : (Strip.rect b D (h / 3)) r ≤ h / 3 := hrect_out.2 r hr
    have hr1_ge : r / 3 ≤ r₁ := by nlinarith [hr₁.1, a.small]
    rw [hv1]
    calc r * (Strip.rect b D (h / 3)) r ≤ r * (h / 3) := mul_le_mul_of_nonneg_left hvo hr.le
      _ = (r / 3) * h := by ring
      _ ≤ r₁ * h := mul_le_mul_of_nonneg_right hr1_ge hh
  · rw [hrect_out.1 hrD, mul_zero]
    have hr₁_nn : 0 ≤ r₁ := le_trans (mul_nonneg (by linarith [a.small]) hr.le) hr₁.1
    exact mul_nonneg hr₁_nn (Strip.nonneg _ _)

/-- Right-sided energy gate for rectangular strips across an angle `a` (`η ≤ 1/10`):
`(⊥, rect (a.leaf D) h) ↦ rect D (h / 3)`. -/
lemma strip_gate_leaf_right {p : Nat.Primes} {b : Budget p}
    (a : OAI.NumberTheory.Beal.Angle) (D : Band) {h : ℝ}
    (hh : 0 ≤ h) (hen : (a.leaf D).hi * h ≤ b.energy) :
    Strip.Gate a ⊥ (Strip.rect b (a.leaf D) h) (Strip.rect b D (h / 3)) := by
  intro r₁ r₂ r hr hsum hr₁ hr₂
  rw [Strip.bot_apply, mul_zero, zero_add]
  have hflat : (Strip.rect b (a.leaf D) h).Flat (a.leaf D) h := Strip.rect_flat hh hen
  have hrect_out := (Strip.le_rect (b := b) (D := D) (by linarith : 0 ≤ h / 3)).mp le_rfl
  by_cases hrD : r ∈ D
  · have hr₂_mem : r₂ ∈ a.leaf D := by
      have h1 : (1 - a.η) / 2 * D.lo ≤ (1 - a.η) / 2 * r :=
        mul_le_mul_of_nonneg_left hrD.1 (by linarith [a.small])
      have h2 : (1 + a.η) / 2 * r < (1 + a.η) / 2 * D.hi :=
        mul_lt_mul_of_pos_left hrD.2 (by linarith [a.pos])
      exact ⟨h1.trans hr₂.1, hr₂.2.trans_lt h2⟩
    have hv2 : (Strip.rect b (a.leaf D) h) r₂ = h := hflat.of_mem hr₂_mem
    have hvo : (Strip.rect b D (h / 3)) r ≤ h / 3 := hrect_out.2 r hr
    have hr2_ge : r / 3 ≤ r₂ := by nlinarith [hr₂.1, a.small]
    rw [hv2]
    calc r * (Strip.rect b D (h / 3)) r ≤ r * (h / 3) := mul_le_mul_of_nonneg_left hvo hr.le
      _ = (r / 3) * h := by ring
      _ ≤ r₂ * h := mul_le_mul_of_nonneg_right hr2_ge hh
  · rw [hrect_out.1 hrD, mul_zero]
    have hr₂_nn : 0 ≤ r₂ := le_trans (mul_nonneg (by linarith [a.small]) hr.le) hr₂.1
    exact mul_nonneg hr₂_nn (Strip.nonneg _ _)

/-- `𝓞 K`-scalar multiplication preserves an arbitrary-order jet on `T.push W x`. -/
lemma has_jet_smul {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
    {b : Budget v.resPrime} {P : Prism v.resPrime K} (T : Frame L.series P b)
    {I : Sector} {slot : Slot v.resPrime K} {j : ℕ} {g : Strip b}
    {W : World L.series} {x : W.Val (fun _ => 𝓞 K)}
    (hx : W.Has (T.jet I slot j g).raw (T.push W x)) (c : 𝓞 K) :
    W.Has (T.jet I slot j g).raw (T.push W (c • x)) := by
  rw [Frame.push_smul]
  exact World.supplies_full.mp
    ((World.supplies_full.mpr hx).mul_const (T.stable_jet I slot j g) (fun i => T.global i c))

/-- Any finite `𝓞 K`-linear combination preserves an arbitrary-order jet (`M_l` on leaves and
primed output rows in `thm:C (1)`). -/
lemma has_jet_linear_comb {α : Type*} {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
    {b : Budget v.resPrime} {P : Prism v.resPrime K} (T : Frame L.series P b)
    {I : Sector} {slot : Slot v.resPrime K} {j : ℕ} {g : Strip b}
    {W : World L.series} (s : Finset α) (c : α → 𝓞 K) (x : α → W.Val (fun _ => 𝓞 K))
    (hx : ∀ a ∈ s, W.Has (T.jet I slot j g).raw (T.push W (x a))) :
    W.Has (T.jet I slot j g).raw (T.push W (∑ a ∈ s, c a • x a)) := by
  rw [map_sum]
  exact Finset.sum_induction (fun a => T.push W (c a • x a))
    (fun v => W.Has (T.jet I slot j g).raw v)
    (fun _ _ h₁ h₂ => h₁.add h₂) World.has_zero
    (fun a ha => has_jet_smul T (hx a ha) (c a))

/-- Helper: applying a leaf matrix `M : Matrix (Fin q) (Fin q) (𝓞 K)` preserves a common
coordinatewise jet of order `j`. -/
lemma has_jet_matrix_mulVec {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
    {b : Budget v.resPrime} {P : Prism v.resPrime K} (T : Frame L.series P b)
    {I : Sector} {slot : Slot v.resPrime K} {j : ℕ} {g : Strip b}
    {W : World L.series} {q : ℕ} (M : Matrix (Fin q) (Fin q) (𝓞 K))
    (x : Fin q → W.Val (fun _ => 𝓞 K))
    (hx : ∀ k, W.Has (T.jet I slot j g).raw (T.push W (x k))) (k : Fin q) :
    W.Has (T.jet I slot j g).raw (T.push W (fun i w => ∑ l : Fin q, M k l * x l i w)) := by
  have hcomb := has_jet_linear_comb T Finset.univ (fun l => M k l) x (fun l _ => hx l)
  exact hcomb.congr (.of_forall fun i => funext fun w => by
    simp [Frame.push, Finset.sum_apply, Pi.smul_apply, smul_eq_mul])

/-- Core arbitrary-order additive jet propagation along a `TreeShadow`:
using `TwoBand.Jets.gate_add` at every internal gate, leaf orders `ord p` sum to `∑ p, ord p`
at the root shadow `out`, dividing the common top height by `3 ^ t.height` across `t`. -/
theorem IsTreeShadow.jet_propagate {K X : Type} [Field K] [NumberField K]
    [Finite X] [Nonempty X] {A : Env X} {q : ℕ} [NeZero q] {δ : 𝓞 K}
    {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {H : ℝ} {leaf : (p : LeafPath t) → X → BatchRing K q δ}
    {Aux : Type} [Finite Aux] [Nonempty Aux] {auxEnv : Env Aux}
    {ch : ShadowChain A Aux auxEnv} {out : X × Aux → BatchRing K q δ}
    (hts : IsTreeShadow A δ ta H leaf ch out)
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
    {b : Budget v.resPrime} {P : Prism v.resPrime K} (T : Frame L.series P b)
    {slot : Slot v.resPrime K} (hslot : slot.1 ≤ b.shifts)
    {s : ℝ} (hs : 0 ≤ s) (W : World L.series) (z : W.Val (fun _ => X × Aux))
    (hz : W.Sees (ch.read L.series s) z)
    (hη_pos : 0 < η) (hη_lt : η < 1)
    (ord : LeafPath t → ℕ) (hord : 2 * (∑ l : LeafPath t, ord l) ≤ b.n)
    (D : Band) {h_root : ℝ} (hh0 : 0 ≤ h_root) (hhH : h_root ≤ s * H)
    (hen : D.hi * (3 ^ t.height * h_root) ≤ b.energy)
    (hleaf_jet : ∀ (l : LeafPath t) (k : Fin q),
      W.Has (T.jet (ta.leafSec l) slot (ord l)
        (Strip.rect b (leafBand hη_pos hη_lt l.depth D) (3 ^ l.depth * h_root))).raw
        (T.push W (fun i w => (leaf l (z i w).1).coeff k))) :
    ∀ k : Fin q,
      W.Has (T.jet sec slot (∑ l : LeafPath t, ord l) (Strip.rect b D h_root)).raw
        (T.push W (fun i w => (out (z i w)).coeff k)) := by
  induction hts generalizing D h_root with
  | leaf ta H leaf hleaf =>
    intro k
    cases ta
    have huniv : (Finset.univ : Finset (LeafPath .leaf)) = {.here} := by
      ext l; cases l; simp
    have hsum : ∑ l : LeafPath .leaf, ord l = ord .here := by rw [huniv, Finset.sum_singleton]
    have h0 := hleaf_jet .here k
    rw [hsum]
    simpa [TreeAngle.leafSec, LeafPath.depth, leafBand_zero] using h0
  | @node l r η' a hη tl tr hall H leaf AuxL' AuxR' Aux' _ _ _ _ _ _ auxEnvL' auxEnvR' auxEnv'
      chL' chR' ch' outL' outR' out' sl sr projL projR hout hseesL hseesR htap ihl ihr =>
    intro k
    set jL : ℕ := ∑ lp : LeafPath l, ord (.left lp)
    set jR : ℕ := ∑ rp : LeafPath r, ord (.right rp)
    have hsum_ord : ∑ lp : LeafPath (.node l r), ord lp = jL + jR := by
      rw [Fintype.sum_equiv (LeafPath.nodeEquiv l r) _
        (fun s => match s with | .inl lp => ord (.left lp) | .inr rp => ord (.right rp))
        (fun lp => by cases lp <;> rfl), Fintype.sum_sum_type]
    have hj : 2 * (jL + jR) ≤ b.n := by rwa [← hsum_ord]
    have h3h0 : 0 ≤ 3 * h_root := by linarith
    have h3hH : 3 * h_root ≤ s * (3 * H) := by linarith
    have hleaf_hi_le : (a.leaf D).hi ≤ D.hi := by
      change (1 + a.η) / 2 * D.hi ≤ D.hi
      nlinarith [D.hi_pos, a.small]
    have hen_L : (a.leaf D).hi * (3 ^ l.height * (3 * h_root)) ≤ b.energy := by
      have hpow : (3 : ℝ) ^ (l.height + 1) ≤ (3 : ℝ) ^ (GateTree.node l r).height :=
        pow_le_pow_right₀ (by norm_num) (by simp [GateTree.height])
      have hmul_eq : (3 : ℝ) ^ l.height * (3 * h_root) = 3 ^ (l.height + 1) * h_root := by
        rw [pow_succ]; ring
      rw [hmul_eq]
      calc (a.leaf D).hi * (3 ^ (l.height + 1) * h_root)
          ≤ D.hi * (3 ^ (l.height + 1) * h_root) :=
            mul_le_mul_of_nonneg_right hleaf_hi_le (by positivity)
        _ ≤ D.hi * (3 ^ (GateTree.node l r).height * h_root) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hh0) D.hi_pos.le
        _ ≤ b.energy := hen
    have hen_R : (a.leaf D).hi * (3 ^ r.height * (3 * h_root)) ≤ b.energy := by
      have hpow : (3 : ℝ) ^ (r.height + 1) ≤ (3 : ℝ) ^ (GateTree.node l r).height :=
        pow_le_pow_right₀ (by norm_num) (by simp [GateTree.height])
      have hmul_eq : (3 : ℝ) ^ r.height * (3 * h_root) = 3 ^ (r.height + 1) * h_root := by
        rw [pow_succ]; ring
      rw [hmul_eq]
      calc (a.leaf D).hi * (3 ^ (r.height + 1) * h_root)
          ≤ D.hi * (3 ^ (r.height + 1) * h_root) :=
            mul_le_mul_of_nonneg_right hleaf_hi_le (by positivity)
        _ ≤ D.hi * (3 ^ (GateTree.node l r).height * h_root) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hh0) D.hi_pos.le
        _ ≤ b.energy := hen
    have hen_gate : (a.leaf D).hi * (3 * h_root) ≤ b.energy := by
      have hpow : (3 : ℝ) ^ 1 ≤ (3 : ℝ) ^ (GateTree.node l r).height :=
        pow_le_pow_right₀ (by norm_num) (by simp [GateTree.height])
      calc (a.leaf D).hi * (3 * h_root)
          ≤ D.hi * (3 ^ 1 * h_root) := by rw [pow_one]; nlinarith [hleaf_hi_le, hh0]
        _ ≤ D.hi * (3 ^ (GateTree.node l r).height * h_root) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hh0) D.hi_pos.le
        _ ≤ b.energy := hen
    have hL_jet : ∀ i : Fin q,
        W.Has (T.jet a.left slot jL (Strip.rect b (a.leaf D) (3 * h_root))).raw
          (T.push W (fun i' w => (outL' ((z i' w).1, projL (z i' w).2)).coeff i)) :=
      ihl (fun i' w => ((z i' w).1, projL (z i' w).2)) (hseesL L.series hs W z hz)
        hη_pos hη_lt (fun lp => ord (.left lp)) (by omega) (a.leaf D) h3h0 h3hH hen_L
        (fun lp m => by
          have h0 := hleaf_jet (.left lp) m
          have hband : leafBand hη_pos hη_lt lp.depth (a.leaf D) =
              leafBand hη_pos hη_lt (lp.depth + 1) D := leafBand_leaf hη_pos hη_lt lp.depth D a hη
          have hht : (3 : ℝ) ^ lp.depth * (3 * h_root) = 3 ^ (lp.depth + 1) * h_root := by
            rw [pow_succ]; ring
          rw [hband, hht]
          exact h0)
    have hR_jet : ∀ j : Fin q,
        W.Has (T.jet a.right slot jR (Strip.rect b (a.leaf D) (3 * h_root))).raw
          (T.push W (fun i' w => (outR' ((z i' w).1, projR (z i' w).2)).coeff j)) :=
      ihr (fun i' w => ((z i' w).1, projR (z i' w).2)) (hseesR L.series hs W z hz)
        hη_pos hη_lt (fun rp => ord (.right rp)) (by omega) (a.leaf D) h3h0 h3hH hen_R
        (fun rp m => by
          have h0 := hleaf_jet (.right rp) m
          have hband : leafBand hη_pos hη_lt rp.depth (a.leaf D) =
              leafBand hη_pos hη_lt (rp.depth + 1) D := leafBand_leaf hη_pos hη_lt rp.depth D a hη
          have hht : (3 : ℝ) ^ rp.depth * (3 * h_root) = 3 ^ (rp.depth + 1) * h_root := by
            rw [pow_succ]; ring
          rw [hband, hht]
          exact h0)
    have hgateL : Strip.Gate a (Strip.rect b (a.leaf D) (3 * h_root)) ⊥ (Strip.rect b D h_root) := by
      have hg : Strip.Gate a (Strip.rect b (a.leaf D) (3 * h_root)) ⊥
          (Strip.rect b D ((3 * h_root) / 3)) :=
        strip_gate_leaf_left (b := b) a D h3h0 hen_gate
      rwa [mul_div_cancel_left₀ h_root (by norm_num : (3 : ℝ) ≠ 0)] at hg
    have hgateR : Strip.Gate a ⊥ (Strip.rect b (a.leaf D) (3 * h_root)) (Strip.rect b D h_root) := by
      have hg : Strip.Gate a ⊥ (Strip.rect b (a.leaf D) (3 * h_root))
          (Strip.rect b D ((3 * h_root) / 3)) :=
        strip_gate_leaf_right (b := b) a D h3h0 hen_gate
      rwa [mul_div_cancel_left₀ h_root (by norm_num : (3 : ℝ) ≠ 0)] at hg
    -- Combine coordinates using `TwoBand.Jets.gate_add`, `Supplies.mul_const`, and `Supplies.add`.
    have hterm : ∀ i j : Fin q,
        W.Supplies (output a) (T.jet a.mid slot (jL + jR) (Strip.rect b D h_root))
          (T.push W (fun i' w => BatchRing.twist q δ k i j *
            ((outL' ((z i' w).1, projL (z i' w).2)).coeff i *
              (outR' ((z i' w).1, projR (z i' w).2)).coeff j))) := by
      intro i j
      have hmul := TwoBand.Jets.gate_add T (s := slot) hslot hj hgateL hgateR (hL_jet i) (hR_jet j)
      have hpush_mul : T.push W (fun i' w => (outL' ((z i' w).1, projL (z i' w).2)).coeff i) *
          T.push W (fun i' w => (outR' ((z i' w).1, projR (z i' w).2)).coeff j) =
          T.push W (fun i' w => (outL' ((z i' w).1, projL (z i' w).2)).coeff i *
            (outR' ((z i' w).1, projR (z i' w).2)).coeff j) :=
        (map_mul (T.push W) _ _).symm
      rw [hpush_mul] at hmul
      exact (hmul.mul_const (T.stable_jet a.mid slot (jL + jR) (Strip.rect b D h_root))
        (fun i' => T.global i' (BatchRing.twist q δ k i j))).congr
        (.of_forall fun i' => funext fun w => (map_mul (T.global i') _ _).symm)
    have hprod_sup :
        W.Supplies (output a) (T.jet a.mid slot (jL + jR) (Strip.rect b D h_root))
          (T.push W (fun i' w =>
            (outL' ((z i' w).1, projL (z i' w).2) * outR' ((z i' w).1, projR (z i' w).2)).coeff k)) := by
      have hsum_s :
          W.Supplies (output a) (T.jet a.mid slot (jL + jR) (Strip.rect b D h_root))
            (∑ i : Fin q, ∑ j : Fin q, T.push W (fun i' w => BatchRing.twist q δ k i j *
              ((outL' ((z i' w).1, projL (z i' w).2)).coeff i *
                (outR' ((z i' w).1, projR (z i' w).2)).coeff j))) :=
        Finset.sum_induction _
          (fun v => W.Supplies (output a) (T.jet a.mid slot (jL + jR) (Strip.rect b D h_root)) v)
          (fun _ _ h₁ h₂ => h₁.add h₂) World.has_zero fun i _ =>
          Finset.sum_induction _
            (fun v => W.Supplies (output a) (T.jet a.mid slot (jL + jR) (Strip.rect b D h_root)) v)
            (fun _ _ h₁ h₂ => h₁.add h₂) World.has_zero fun j _ => hterm i j
      have hsum_eq :
          (∑ i : Fin q, ∑ j : Fin q, T.push W (fun i' w => BatchRing.twist q δ k i j *
              ((outL' ((z i' w).1, projL (z i' w).2)).coeff i *
                (outR' ((z i' w).1, projR (z i' w).2)).coeff j))) =
          T.push W (fun i' w =>
            (outL' ((z i' w).1, projL (z i' w).2) * outR' ((z i' w).1, projR (z i' w).2)).coeff k) := by
        simp_rw [← map_sum]
        congr 1; funext i' w
        simp only [Finset.sum_apply, BatchRing.mul_coeff]
      rwa [hsum_eq] at hsum_s
    -- Transfer from raw product to `out'` via `World.has_focus_iff` and `htap`.
    have hceil : (T.jet a.mid slot (jL + jR) (Strip.rect b D h_root)).raw ≤
        Probe.tap (up (s * H)) :=
      (T.ceil_jet a.mid slot (jL + jR)
        ((Strip.le_rect hh0).mp le_rfl).2).mono hhH
    have hty_out : W.Typed a.mid (T.push W (fun i' w => (out' (z i' w)).coeff k)) :=
      hz.assigns.typed (f := fun i' y => T.global i' ((out' y).coeff k))
        (.of_forall fun _ _ _ h => by dsimp only; rw [hout h])
    have hdiff_mask : W.Has (Probe.mask (I := a.all) a.mid 0 (up (s * H)))
        (T.push W (fun i' w => (outL' ((z i' w).1, projL (z i' w).2) *
            outR' ((z i' w).1, projR (z i' w).2)).coeff k) -
          T.push W (fun i' w => (out' (z i' w)).coeff k)) := by
      have hm := (htap L.series hs W z hz k).send (fun i' => (T.global i').toAddMonoidHom)
        (fun _ _ => by simp)
      exact hm.congr (.of_forall fun i' => funext fun w => by
        simp [Frame.push, Pi.sub_apply, map_sub])
    rw [hsum_ord]
    exact (World.has_focus_iff a.mid_le hceil hty_out hdiff_mask).mp hprod_sup

/-- One-gate companion lemmas using `TwoBand.Jets.gate_min` and `TwoBand.Jets.gate_left`
on a `TreeShadow` node, transferring directly to the shadowed node output via `htap`. -/
theorem IsTreeShadow.node_jet_min {K X : Type} [Field K] [NumberField K]
    [Finite X] [Nonempty X] {A : Env X} {q : ℕ} [NeZero q] {δ : 𝓞 K}
    {a : OAI.NumberTheory.Beal.Angle}
    {H : ℝ} {AuxL AuxR Aux : Type} [Finite AuxL] [Nonempty AuxL] [Finite AuxR] [Nonempty AuxR]
    [Finite Aux] [Nonempty Aux]
    {auxEnv : Env Aux} {ch : ShadowChain A Aux auxEnv}
    {outL : X × AuxL → BatchRing K q δ} {outR : X × AuxR → BatchRing K q δ}
    {out : X × Aux → BatchRing K q δ}
    (projL : Aux → AuxL) (projR : Aux → AuxR)
    (hout : (A.prod auxEnv).Typed a.mid out)
    (htap : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
      ∀ (W : World L) (z : W.Val (fun _ => X × Aux)), W.Sees (ch.read L s) z →
        ∀ k : Fin q, W.HasTapMod a.cut (s * H) 0 (fun i w =>
          (outL ((z i w).1, projL (z i w).2) * outR ((z i w).1, projR (z i w).2)).coeff k -
            (out (z i w)).coeff k))
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
    {b : Budget v.resPrime} {P : Prism v.resPrime K} (T : Frame L.series P b)
    {slot : Slot v.resPrime K} (hslot : slot.1 ≤ b.shifts)
    {s : ℝ} (hs : 0 ≤ s) (W : World L.series) (z : W.Val (fun _ => X × Aux))
    (hz : W.Sees (ch.read L.series s) z)
    {j₁ j₂ : ℕ} (hj₁ : 2 * j₁ ≤ b.n) (hj₂ : 2 * j₂ ≤ b.n)
    {f g h_strip : Strip b} (hfg : Strip.Gate a f g h_strip)
    (hceil : h_strip.Ceil (s * H))
    (hL : ∀ i : Fin q, W.Has (T.jet a.left slot j₁ f).raw
      (T.push W (fun i' w => (outL ((z i' w).1, projL (z i' w).2)).coeff i)))
    (hR : ∀ j : Fin q, W.Has (T.jet a.right slot j₂ g).raw
      (T.push W (fun i' w => (outR ((z i' w).1, projR (z i' w).2)).coeff j))) :
    ∀ k : Fin q, W.Has (T.jet a.mid slot (min j₁ j₂) h_strip).raw
      (T.push W (fun i' w => (out (z i' w)).coeff k)) := by
  intro k
  have hterm : ∀ i j : Fin q,
      W.Supplies (output a) (T.jet a.mid slot (min j₁ j₂) h_strip)
        (T.push W (fun i' w => BatchRing.twist q δ k i j *
          ((outL ((z i' w).1, projL (z i' w).2)).coeff i *
            (outR ((z i' w).1, projR (z i' w).2)).coeff j))) := by
    intro i j
    have hmul := TwoBand.Jets.gate_min T (s := slot) hslot hj₁ hj₂ hfg (hL i) (hR j)
    have hpm : T.push W (fun i' w => (outL ((z i' w).1, projL (z i' w).2)).coeff i) *
        T.push W (fun i' w => (outR ((z i' w).1, projR (z i' w).2)).coeff j) =
        T.push W (fun i' w => (outL ((z i' w).1, projL (z i' w).2)).coeff i *
          (outR ((z i' w).1, projR (z i' w).2)).coeff j) := (map_mul (T.push W) _ _).symm
    rw [hpm] at hmul
    exact (hmul.mul_const (T.stable_jet a.mid slot (min j₁ j₂) h_strip)
      (fun i' => T.global i' (BatchRing.twist q δ k i j))).congr
      (.of_forall fun i' => funext fun w => (map_mul (T.global i') _ _).symm)
  have hprod : W.Supplies (output a) (T.jet a.mid slot (min j₁ j₂) h_strip)
      (T.push W (fun i' w =>
        (outL ((z i' w).1, projL (z i' w).2) * outR ((z i' w).1, projR (z i' w).2)).coeff k)) := by
    have hs' : W.Supplies (output a) (T.jet a.mid slot (min j₁ j₂) h_strip)
        (∑ i : Fin q, ∑ j : Fin q, T.push W (fun i' w => BatchRing.twist q δ k i j *
          ((outL ((z i' w).1, projL (z i' w).2)).coeff i *
            (outR ((z i' w).1, projR (z i' w).2)).coeff j))) :=
      Finset.sum_induction _
        (fun v => W.Supplies (output a) (T.jet a.mid slot (min j₁ j₂) h_strip) v)
        (fun _ _ h₁ h₂ => h₁.add h₂) World.has_zero fun i _ =>
        Finset.sum_induction _
          (fun v => W.Supplies (output a) (T.jet a.mid slot (min j₁ j₂) h_strip) v)
          (fun _ _ h₁ h₂ => h₁.add h₂) World.has_zero fun j _ => hterm i j
    have hsum_eq :
        (∑ i : Fin q, ∑ j : Fin q, T.push W (fun i' w => BatchRing.twist q δ k i j *
          ((outL ((z i' w).1, projL (z i' w).2)).coeff i *
            (outR ((z i' w).1, projR (z i' w).2)).coeff j))) =
        T.push W (fun i' w =>
          (outL ((z i' w).1, projL (z i' w).2) * outR ((z i' w).1, projR (z i' w).2)).coeff k) := by
      simp_rw [← map_sum]
      congr 1; funext i' w
      simp only [Finset.sum_apply, BatchRing.mul_coeff]
    rwa [hsum_eq] at hs'
  have hty_out : W.Typed a.mid (T.push W (fun i' w => (out (z i' w)).coeff k)) :=
    hz.assigns.typed (f := fun i' y => T.global i' ((out y).coeff k))
      (.of_forall fun _ _ _ h => by dsimp only; rw [hout h])
  have hdiff : W.Has (Probe.mask (I := a.all) a.mid 0 (up (s * H)))
      (T.push W (fun i' w => (outL ((z i' w).1, projL (z i' w).2) *
          outR ((z i' w).1, projR (z i' w).2)).coeff k) -
        T.push W (fun i' w => (out (z i' w)).coeff k)) :=
    ((htap L.series hs W z hz k).send (fun i' => (T.global i').toAddMonoidHom)
      (fun _ _ => by simp)).congr (.of_forall fun i' => funext fun w => by
      simp [Frame.push, Pi.sub_apply, map_sub])
  exact (World.has_focus_iff a.mid_le (T.ceil_jet a.mid slot (min j₁ j₂) hceil) hty_out hdiff).mp hprod

theorem IsTreeShadow.node_jet_left {K X : Type} [Field K] [NumberField K]
    [Finite X] [Nonempty X] {A : Env X} {q : ℕ} [NeZero q] {δ : 𝓞 K}
    {a : OAI.NumberTheory.Beal.Angle}
    {H : ℝ} {AuxL AuxR Aux : Type} [Finite AuxL] [Nonempty AuxL] [Finite AuxR] [Nonempty AuxR]
    [Finite Aux] [Nonempty Aux]
    {auxEnv : Env Aux} {ch : ShadowChain A Aux auxEnv}
    {outL : X × AuxL → BatchRing K q δ} {outR : X × AuxR → BatchRing K q δ}
    {out : X × Aux → BatchRing K q δ}
    (projL : Aux → AuxL) (projR : Aux → AuxR)
    (hout : (A.prod auxEnv).Typed a.mid out)
    (htap : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
      ∀ (W : World L) (z : W.Val (fun _ => X × Aux)), W.Sees (ch.read L s) z →
        ∀ k : Fin q, W.HasTapMod a.cut (s * H) 0 (fun i w =>
          (outL ((z i w).1, projL (z i w).2) * outR ((z i w).1, projR (z i w).2)).coeff k -
            (out (z i w)).coeff k))
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
    {b : Budget v.resPrime} {P : Prism v.resPrime K} (T : Frame L.series P b)
    {slot : Slot v.resPrime K} (hslot : slot.1 ≤ b.shifts)
    {s : ℝ} (hs : 0 ≤ s) (W : World L.series) (z : W.Val (fun _ => X × Aux))
    (hz : W.Sees (ch.read L.series s) z)
    {j₁ j₂ : ℕ} (hj₁ : 2 * j₁ ≤ b.n) (hj₂ : 2 * j₂ ≤ b.n)
    {f g h_strip : Strip b} (hf : Strip.Gate a f ⊥ h_strip)
    (hceil : h_strip.Ceil (s * H))
    (hL : ∀ i : Fin q, W.Has (T.jet a.left slot j₁ f).raw
      (T.push W (fun i' w => (outL ((z i' w).1, projL (z i' w).2)).coeff i)))
    (hR : ∀ j : Fin q, W.Has (T.jet a.right slot j₂ g).raw
      (T.push W (fun i' w => (outR ((z i' w).1, projR (z i' w).2)).coeff j))) :
    ∀ k : Fin q, W.Has (T.jet a.mid slot j₁ h_strip).raw
      (T.push W (fun i' w => (out (z i' w)).coeff k)) := by
  intro k
  have hterm : ∀ i j : Fin q,
      W.Supplies (output a) (T.jet a.mid slot j₁ h_strip)
        (T.push W (fun i' w => BatchRing.twist q δ k i j *
          ((outL ((z i' w).1, projL (z i' w).2)).coeff i *
            (outR ((z i' w).1, projR (z i' w).2)).coeff j))) := by
    intro i j
    have hmul := TwoBand.Jets.gate_left T (s := slot) hslot hj₁ hj₂ hf (hL i) (hR j)
    have hpm : T.push W (fun i' w => (outL ((z i' w).1, projL (z i' w).2)).coeff i) *
        T.push W (fun i' w => (outR ((z i' w).1, projR (z i' w).2)).coeff j) =
        T.push W (fun i' w => (outL ((z i' w).1, projL (z i' w).2)).coeff i *
          (outR ((z i' w).1, projR (z i' w).2)).coeff j) := (map_mul (T.push W) _ _).symm
    rw [hpm] at hmul
    exact (hmul.mul_const (T.stable_jet a.mid slot j₁ h_strip)
      (fun i' => T.global i' (BatchRing.twist q δ k i j))).congr
      (.of_forall fun i' => funext fun w => (map_mul (T.global i') _ _).symm)
  have hprod : W.Supplies (output a) (T.jet a.mid slot j₁ h_strip)
      (T.push W (fun i' w =>
        (outL ((z i' w).1, projL (z i' w).2) * outR ((z i' w).1, projR (z i' w).2)).coeff k)) := by
    have hs' : W.Supplies (output a) (T.jet a.mid slot j₁ h_strip)
        (∑ i : Fin q, ∑ j : Fin q, T.push W (fun i' w => BatchRing.twist q δ k i j *
          ((outL ((z i' w).1, projL (z i' w).2)).coeff i *
            (outR ((z i' w).1, projR (z i' w).2)).coeff j))) :=
      Finset.sum_induction _
        (fun v => W.Supplies (output a) (T.jet a.mid slot j₁ h_strip) v)
        (fun _ _ h₁ h₂ => h₁.add h₂) World.has_zero fun i _ =>
        Finset.sum_induction _
          (fun v => W.Supplies (output a) (T.jet a.mid slot j₁ h_strip) v)
          (fun _ _ h₁ h₂ => h₁.add h₂) World.has_zero fun j _ => hterm i j
    have hsum_eq :
        (∑ i : Fin q, ∑ j : Fin q, T.push W (fun i' w => BatchRing.twist q δ k i j *
          ((outL ((z i' w).1, projL (z i' w).2)).coeff i *
            (outR ((z i' w).1, projR (z i' w).2)).coeff j))) =
        T.push W (fun i' w =>
          (outL ((z i' w).1, projL (z i' w).2) * outR ((z i' w).1, projR (z i' w).2)).coeff k) := by
      simp_rw [← map_sum]
      congr 1; funext i' w
      simp only [Finset.sum_apply, BatchRing.mul_coeff]
    rwa [hsum_eq] at hs'
  have hty_out : W.Typed a.mid (T.push W (fun i' w => (out (z i' w)).coeff k)) :=
    hz.assigns.typed (f := fun i' y => T.global i' ((out y).coeff k))
      (.of_forall fun _ _ _ h => by dsimp only; rw [hout h])
  have hdiff : W.Has (Probe.mask (I := a.all) a.mid 0 (up (s * H)))
      (T.push W (fun i' w => (outL ((z i' w).1, projL (z i' w).2) *
          outR ((z i' w).1, projR (z i' w).2)).coeff k) -
        T.push W (fun i' w => (out (z i' w)).coeff k)) :=
    ((htap L.series hs W z hz k).send (fun i' => (T.global i').toAddMonoidHom)
      (fun _ _ => by simp)).congr (.of_forall fun i' => funext fun w => by
      simp [Frame.push, Pi.sub_apply, map_sub])
  exact (World.has_focus_iff a.mid_le (T.ceil_jet a.mid slot j₁ hceil) hty_out hdiff).mp hprod

/-- **Lemma (`lem:C1-marker`, Supply from marked leaves)**:
If `a` leaves of a `TreeShadow` carry markers of Galois index `τ` (shift `m`) on nominal bands
containing `enlargeBand ε (c_p * D.scale (freq v κ m))` at common top `0 ≤ T_top ≤ 3^{t.height} s H`,
then on every coordinate `k : Fin q` of the root shadow `out`, the markers supply the jet of
index `(m, emb v τ)` and order `a` on `D` at floor `0` and top `T_top / 3 ^ t.height`. -/
theorem lem_C1_marker [Profiles] {K X : Type} [Field K] [NumberField K]
    [Finite X] [Nonempty X] {A : Env X} {q : ℕ} [NeZero q] {δ : 𝓞 K}
    {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {H : ℝ} {leaf : (p : LeafPath t) → X → BatchRing K q δ}
    (hleaf_typed : ∀ l, A.Typed (ta.leafSec l) (leaf l))
    {Aux : Type} [Finite Aux] [Nonempty Aux] {auxEnv : Env Aux}
    {ch : ShadowChain A Aux auxEnv} {out : X × Aux → BatchRing K q δ}
    (hts : IsTreeShadow A δ ta H leaf ch out)
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
    {P : Prism v.resPrime K} {b : Budget v.resPrime} {T : Frame L.series P b}
    (hReady : Ready T) {m : ℕ} (hm : m ≤ b.shifts) (τ : Gal(K/ℚ))
    {s : ℝ} (hs : 0 ≤ s) (W : World L.series) (z : W.Val (fun _ => X × Aux))
    (hz : W.Sees (ch.read L.series s) z)
    (hη_pos : 0 < η) (hη_small : η ≤ 1 / 10)
    (marked : LeafPath t → Bool)
    (hord : 2 * (∑ l : LeafPath t, if marked l then 1 else 0) ≤ b.n)
    (D : Band) {ε T_top : ℝ} (hε : 2 * (t.height : ℝ) * η ≤ ε)
    (hT0 : 0 ≤ T_top) (hTH : T_top / 3 ^ t.height ≤ s * H)
    (hen : D.hi * T_top ≤ b.energy)
    (f : LeafPath t → ℝ → ℝ)
    (hwin : ∀ l, marked l = true → Profile.Window 0 (f l))
    (hdom : ∀ l, marked l = true → ∀ r ∈ enlargeBand ε (le_trans (by positivity) hε)
        (D.scale (l.share * freq v κ m) (mul_pos (by unfold LeafPath.share; positivity) (freq_pos hReady.pos))),
      T_top ≤ f l r)
    (hreal : ∀ l, marked l = true → ∀ k : Fin q,
      L.RealizesProfile W (.full (ta.leafSec l)) (f l)
        (τ⁻¹ • (fun i w => (leaf l (z i w).1).coeff k))) :
    ∀ k : Fin q,
      W.Has (T.jet sec (m, emb v τ) (∑ l : LeafPath t, if marked l then 1 else 0)
        (Strip.rect b D (T_top / 3 ^ t.height))).raw
        (T.push W (fun i w => (out (z i w)).coeff k)) := by
  have hη_lt : η < 1 := by linarith
  have h3pow_pos : (0 : ℝ) < 3 ^ t.height := by positivity
  have hh0 : 0 ≤ T_top / 3 ^ t.height := div_nonneg hT0 h3pow_pos.le
  have hen' : D.hi * (3 ^ t.height * (T_top / 3 ^ t.height)) ≤ b.energy := by
    rwa [mul_div_cancel₀ _ h3pow_pos.ne']
  refine hts.jet_propagate T hm hs W z hz hη_pos hη_lt
    (fun l => if marked l then 1 else 0) hord D hh0 hTH hen' ?_
  intro l k
  by_cases hmk : marked l = true
  · simp only [hmk, ↓reduceIte]
    have hε_l : 2 * (l.depth : ℝ) * η ≤ ε := by
      have hd : (l.depth : ℝ) ≤ (t.height : ℝ) := Nat.cast_le.mpr l.depth_le_height
      nlinarith
    have hsub := leafBand_le_enlarge hη_pos hη_small l.depth D hε_l
    set g_l : Strip b := Strip.rect b (leafBand hη_pos hη_lt l.depth D)
      (3 ^ l.depth * (T_top / 3 ^ t.height))
    have hgl_nonneg : 0 ≤ 3 ^ l.depth * (T_top / 3 ^ t.height) := by positivity
    have hgl_le_T : 3 ^ l.depth * (T_top / 3 ^ t.height) ≤ T_top := by
      have hpow : (3 : ℝ) ^ l.depth ≤ (3 : ℝ) ^ t.height :=
        pow_le_pow_right₀ (by norm_num) l.depth_le_height
      calc 3 ^ l.depth * (T_top / 3 ^ t.height)
          ≤ 3 ^ t.height * (T_top / 3 ^ t.height) := mul_le_mul_of_nonneg_right hpow hh0
        _ = T_top := mul_div_cancel₀ _ h3pow_pos.ne'
    have hsup := hReady.of_realizesProfile hm (hreal l hmk k) (hwin l hmk) (g := g_l) fun r hr => by
      have hrect := (Strip.le_rect (b := b) (D := leafBand hη_pos hη_lt l.depth D) hgl_nonneg).mp le_rfl
      by_cases hr_mem : r ∈ leafBand hη_pos hη_lt l.depth D
      · have hr_enl : r ∈ enlargeBand ε (le_trans (by positivity) hε)
            (D.scale ((1 / 2 : ℝ) ^ l.depth) (by positivity)) := hsub hr_mem
        have hr_scaled : freq v κ m * r ∈ enlargeBand ε (le_trans (by positivity) hε)
            (D.scale (l.share * freq v κ m)
              (mul_pos (by unfold LeafPath.share; positivity) (freq_pos hReady.pos))) := by
          have hfpos := freq_pos (v := v) (m := m) hReady.pos
          constructor
          · change Real.exp (-ε) * (l.share * freq v κ m * D.lo) ≤ freq v κ m * r
            have hlo : Real.exp (-ε) * ((1 / 2 : ℝ) ^ l.depth * D.lo) ≤ r := hr_enl.1
            have hmul := mul_le_mul_of_nonneg_left hlo hfpos.le
            have heq : freq v κ m * (Real.exp (-ε) * ((1 / 2 : ℝ) ^ l.depth * D.lo)) =
                Real.exp (-ε) * (l.share * freq v κ m * D.lo) := by
              unfold LeafPath.share; ring
            linarith
          · change freq v κ m * r < Real.exp ε * (l.share * freq v κ m * D.hi)
            have hhi : r < Real.exp ε * ((1 / 2 : ℝ) ^ l.depth * D.hi) := hr_enl.2
            have hmul := mul_lt_mul_of_pos_left hhi hfpos
            have heq : freq v κ m * (Real.exp ε * ((1 / 2 : ℝ) ^ l.depth * D.hi)) =
                Real.exp ε * (l.share * freq v κ m * D.hi) := by
              unfold LeafPath.share; ring
            linarith
        exact (hrect.2 r hr).trans (hgl_le_T.trans (hdom l hmk _ hr_scaled))
      · rw [hrect.1 hr_mem]
        exact (hwin l hmk).le (mul_pos (freq_pos hReady.pos) hr)
    exact World.supplies_full.mp hsup
  · rw [ite_eq_right (fun h => absurd h hmk), T.jet_zero (ta.leafSec l) (s := (m, emb v τ)) hm,
      BProbe.raw_bot]
    exact World.has_tap.mpr
      ⟨hz.assigns.typed (f := fun i y => T.global i ((leaf l y.1).coeff k))
          (.of_forall fun _ _ _ h => by dsimp only; rw [hleaf_typed l h.1]),
        hz.assigns.zero.map fun i y => T.global i ((leaf l y.1).coeff k)⟩

/-- Primed-output corollary of `lem:C1-marker` (`thm:C (1)`, `spectral-main.tex` L9347–9350):
any `𝓞 K`-linear combination of tree shadow outputs with the same marking order `a` inherits the
exact same order-`a` jet on every coordinate. -/
theorem lem_C1_marker_primed {α : Type*} {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
    {b : Budget v.resPrime} {P : Prism v.resPrime K} (T : Frame L.series P b)
    {I : Sector} {slot : Slot v.resPrime K} {a : ℕ} {D : Band} {h_root : ℝ}
    {W : World L.series} (s : Finset α) (c : α → 𝓞 K) {q : ℕ}
    (out : α → W.Val (fun _ => Fin q → 𝓞 K))
    (hout : ∀ idx ∈ s, ∀ k : Fin q,
      W.Has (T.jet I slot a (Strip.rect b D h_root)).raw
        (T.push W (fun i w => out idx i w k))) (k : Fin q) :
    W.Has (T.jet I slot a (Strip.rect b D h_root)).raw
      (T.push W (fun i w => ∑ idx ∈ s, c idx * out idx i w k)) := by
  have hcomb := has_jet_linear_comb T s c (fun idx i w => out idx i w k)
    (fun idx hidx => hout idx hidx k)
  exact hcomb.congr (.of_forall fun i => funext fun w => by
    simp [Frame.push, Finset.sum_apply, Pi.smul_apply, smul_eq_mul])

end TreeMarkerSupply

/-! ## Section 7 · Pre-Marking Raw Saturation (`lem:C1-convolution`, `prop:C1-raw`) -/

section RawSaturation

open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.Width OAI.NumberTheory.Beal.Segre

/-! ### 7.1 · Truncated polynomial ring `TruncPoly F K = F[X] / (X^K)` and padded convolution -/

/-- Truncated polynomial ring `F[X] / (X^K)` represented by its coefficient vector `Fin K → F`. -/
@[ext]
structure TruncPoly (F : Type*) (K : ℕ) where
  coeff : Fin K → F

namespace TruncPoly

variable {F : Type*} {K : ℕ}

/-- Equivalence between `TruncPoly F K` and `Fin K → F`. -/
def equivFun : TruncPoly F K ≃ (Fin K → F) where
  toFun := TruncPoly.coeff
  invFun := TruncPoly.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite F] : Finite (TruncPoly F K) :=
  Finite.of_equiv (Fin K → F) equivFun.symm

instance [Nonempty F] : Nonempty (TruncPoly F K) :=
  ⟨⟨fun _ => Classical.arbitrary F⟩⟩

theorem card_eq [Finite F] : Nat.card (TruncPoly F K) = (Nat.card F) ^ K := by
  rw [Nat.card_congr equivFun, Nat.card_fun, Nat.card_fin]

section CommRingInst

variable [CommRing F]

instance : Zero (TruncPoly F K) := ⟨⟨fun _ => 0⟩⟩
instance : One (TruncPoly F K) := ⟨⟨fun k => if k.val = 0 then 1 else 0⟩⟩
instance : Add (TruncPoly F K) := ⟨fun a b => ⟨fun k => a.coeff k + b.coeff k⟩⟩
instance : Neg (TruncPoly F K) := ⟨fun a => ⟨fun k => -a.coeff k⟩⟩
instance : Sub (TruncPoly F K) := ⟨fun a b => ⟨fun k => a.coeff k - b.coeff k⟩⟩
instance : Mul (TruncPoly F K) :=
  ⟨fun a b => ⟨fun k => ∑ i : Fin K, ∑ j : Fin K,
    if i.val + j.val = k.val then a.coeff i * b.coeff j else 0⟩⟩

@[simp] lemma zero_coeff (k : Fin K) : (0 : TruncPoly F K).coeff k = 0 := rfl
@[simp] lemma one_coeff (k : Fin K) : (1 : TruncPoly F K).coeff k = if k.val = 0 then 1 else 0 := rfl
@[simp] lemma add_coeff (a b : TruncPoly F K) (k : Fin K) :
    (a + b).coeff k = a.coeff k + b.coeff k := rfl
@[simp] lemma neg_coeff (a : TruncPoly F K) (k : Fin K) : (-a).coeff k = -a.coeff k := rfl
@[simp] lemma sub_coeff (a b : TruncPoly F K) (k : Fin K) :
    (a - b).coeff k = a.coeff k - b.coeff k := rfl
lemma mul_coeff (a b : TruncPoly F K) (k : Fin K) :
    (a * b).coeff k = ∑ i : Fin K, ∑ j : Fin K,
      if i.val + j.val = k.val then a.coeff i * b.coeff j else 0 := rfl

private lemma mul_assoc_aux (a b c : TruncPoly F K) (k : Fin K) :
    ((a * b) * c).coeff k = (a * (b * c)).coeff k := by
  have hlhs : ((a * b) * c).coeff k =
      ∑ i : Fin K, ∑ j : Fin K, ∑ l : Fin K,
        if i.val + j.val + l.val = k.val then a.coeff i * b.coeff j * c.coeff l else 0 := by
    rw [mul_coeff]
    simp_rw [mul_coeff, Finset.sum_mul]
    have h1 : ∀ m l : Fin K,
        (if m.val + l.val = k.val then
          ∑ i : Fin K, ∑ j : Fin K,
            (if i.val + j.val = m.val then a.coeff i * b.coeff j else 0) * c.coeff l
        else 0) =
        ∑ i : Fin K, ∑ j : Fin K,
          if m.val + l.val = k.val then
            if i.val + j.val = m.val then a.coeff i * b.coeff j * c.coeff l else 0
          else 0 := by
      intro m l
      by_cases hml : m.val + l.val = k.val
      · simp only [hml, ↓reduceIte]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      · simp [hml]
    simp_rw [h1]
    calc ∑ m : Fin K, ∑ l : Fin K, ∑ i : Fin K, ∑ j : Fin K,
            (if m.val + l.val = k.val then
              if i.val + j.val = m.val then a.coeff i * b.coeff j * c.coeff l else 0
            else 0)
        = ∑ m : Fin K, ∑ i : Fin K, ∑ l : Fin K, ∑ j : Fin K,
            (if m.val + l.val = k.val then
              if i.val + j.val = m.val then a.coeff i * b.coeff j * c.coeff l else 0
            else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin K, ∑ m : Fin K, ∑ l : Fin K, ∑ j : Fin K,
            (if m.val + l.val = k.val then
              if i.val + j.val = m.val then a.coeff i * b.coeff j * c.coeff l else 0
            else 0) := Finset.sum_comm
      _ = ∑ i : Fin K, ∑ m : Fin K, ∑ j : Fin K, ∑ l : Fin K,
            (if m.val + l.val = k.val then
              if i.val + j.val = m.val then a.coeff i * b.coeff j * c.coeff l else 0
            else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin K, ∑ j : Fin K, ∑ m : Fin K, ∑ l : Fin K,
            (if m.val + l.val = k.val then
              if i.val + j.val = m.val then a.coeff i * b.coeff j * c.coeff l else 0
            else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin K, ∑ j : Fin K, ∑ l : Fin K, ∑ m : Fin K,
            (if m.val + l.val = k.val then
              if i.val + j.val = m.val then a.coeff i * b.coeff j * c.coeff l else 0
            else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun l _ => ?_
          by_cases hsum : i.val + j.val + l.val = k.val
          · rw [ite_eq_left hsum]
            have hlt : i.val + j.val < K := by omega
            rw [Finset.sum_eq_single ⟨i.val + j.val, hlt⟩]
            · simp [hsum]
            · intro m _ hm
              by_cases h1 : m.val + l.val = k.val
              · rw [ite_eq_left h1, ite_eq_right]
                intro heq; exact hm (Fin.ext heq.symm)
              · rw [ite_eq_right h1]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [ite_eq_right hsum]
            exact Finset.sum_eq_zero fun m _ => by
              split_ifs with h1 h2
              · omega
              · rfl
              · rfl
  have hrhs : (a * (b * c)).coeff k =
      ∑ i : Fin K, ∑ j : Fin K, ∑ l : Fin K,
        if i.val + j.val + l.val = k.val then a.coeff i * b.coeff j * c.coeff l else 0 := by
    rw [mul_coeff]
    simp_rw [mul_coeff, Finset.mul_sum]
    have h1 : ∀ i m : Fin K,
        (if i.val + m.val = k.val then
          ∑ j : Fin K, ∑ l : Fin K,
            a.coeff i * (if j.val + l.val = m.val then b.coeff j * c.coeff l else 0)
        else 0) =
        ∑ j : Fin K, ∑ l : Fin K,
          if i.val + m.val = k.val then
            if j.val + l.val = m.val then a.coeff i * b.coeff j * c.coeff l else 0
          else 0 := by
      intro i m
      by_cases him : i.val + m.val = k.val
      · simp only [him, ↓reduceIte]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> simp [mul_assoc]
      · simp [him]
    simp_rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ m : Fin K, ∑ j : Fin K, ∑ l : Fin K,
            (if i.val + m.val = k.val then
              if j.val + l.val = m.val then a.coeff i * b.coeff j * c.coeff l else 0
            else 0)
        = ∑ j : Fin K, ∑ l : Fin K, ∑ m : Fin K,
            (if i.val + m.val = k.val then
              if j.val + l.val = m.val then a.coeff i * b.coeff j * c.coeff l else 0
            else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
          by_cases hsum : i.val + j.val + l.val = k.val
          · rw [ite_eq_left hsum]
            have hlt : j.val + l.val < K := by omega
            rw [Finset.sum_eq_single ⟨j.val + l.val, hlt⟩]
            · simp [show i.val + (j.val + l.val) = k.val by omega]
            · intro m _ hm
              by_cases h1 : i.val + m.val = k.val
              · rw [ite_eq_left h1, ite_eq_right]
                intro heq; exact hm (Fin.ext heq.symm)
              · rw [ite_eq_right h1]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [ite_eq_right hsum]
            exact Finset.sum_eq_zero fun m _ => by
              split_ifs with h1 h2
              · omega
              · rfl
              · rfl
  rw [hlhs, hrhs]

instance : CommRing (TruncPoly F K) where
  add_assoc a b c := by ext k; exact add_assoc _ _ _
  zero_add a := by ext k; exact zero_add _
  add_zero a := by ext k; exact add_zero _
  add_comm a b := by ext k; exact add_comm _ _
  neg_add_cancel a := by ext k; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext k; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by ext k; exact mul_assoc_aux a b c k
  one_mul a := by
    ext k
    rw [mul_coeff]
    have h0 : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    rw [Finset.sum_eq_single ⟨0, h0⟩]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; rw [ite_eq_right (by intro h; dsimp at h; exact hj (Fin.ext (by omega)))]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by
        split_ifs with h1
        · simp [Fin.val_ne_of_ne hi]
        · rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  mul_one a := by
    ext k
    rw [mul_coeff]
    have h0 : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single ⟨0, h0⟩]
      · simp
      · intro j _ hj; rw [ite_eq_right (by intro h; exact hj (Fin.ext (by change j.val = 0; omega)))]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by
        by_cases hj : j.val = 0
        · rw [ite_eq_right (by intro h; exact hi (Fin.ext (by omega)))]
        · split_ifs <;> simp [hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  left_distrib a b c := by
    ext k
    simp only [mul_coeff, add_coeff, mul_add, ite_add_zero, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext k
    simp only [mul_coeff, add_coeff, add_mul, ite_add_zero, Finset.sum_add_distrib]
  zero_mul a := by ext k; simp [mul_coeff]
  mul_zero a := by ext k; simp [mul_coeff]
  mul_comm a b := by
    ext k
    rw [mul_coeff, mul_coeff, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_comm, mul_comm]

/-- Scalar embedding `F →+* TruncPoly F K`. -/
def scalar (c : F) : TruncPoly F K := ⟨fun k => if k.val = 0 then c else 0⟩

/-- Monomial `X^n` in `TruncPoly F K`. -/
def Xpow (n : ℕ) : TruncPoly F K := ⟨fun k => if k.val = n then 1 else 0⟩

lemma scalar_mul_Xpow_coeff (c : F) (n : ℕ) (k : Fin K) :
    (scalar c * Xpow n : TruncPoly F K).coeff k = if k.val = n then c else 0 := by
  rw [mul_coeff]
  have h0 : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  rw [Finset.sum_eq_single ⟨0, h0⟩]
  · rw [Finset.sum_eq_single k]
    · simp [scalar, Xpow]
    · intro j _ hj; rw [ite_eq_right (by intro h; dsimp at h; exact hj (Fin.ext (by omega)))]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ => by
      split_ifs <;> simp [scalar, Fin.val_ne_of_ne hi]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma Xpow_mul_Xpow (m n : ℕ) : (Xpow m : TruncPoly F K) * Xpow n = Xpow (m + n) := by
  ext k
  rw [mul_coeff]
  change _ = if k.val = m + n then 1 else 0
  by_cases hkn : k.val = m + n
  · rw [ite_eq_left hkn]
    have hm : m < K := by omega
    have hn : n < K := by omega
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp [Xpow, hkn]
      · intro j _ hj; rw [ite_eq_right (by intro h; exact hj (Fin.ext (by dsimp only at h ⊢; omega)))]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by
        split_ifs <;> simp [Xpow, Fin.val_ne_of_ne hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right hkn]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      by_cases hi : i.val = m
      · by_cases hj : j.val = n
        · rw [ite_eq_right (by omega)]
        · split_ifs <;> simp [Xpow, hj]
      · split_ifs <;> simp [Xpow, hi]

lemma scalar_mul_scalar (a b : F) : (scalar a : TruncPoly F K) * scalar b = scalar (a * b) := by
  ext k
  rw [mul_coeff]
  have hk0 : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  rw [Finset.sum_eq_single ⟨0, hk0⟩]
  · rw [Finset.sum_eq_single ⟨0, hk0⟩]
    · by_cases hk : k.val = 0 <;> simp [scalar, hk, eq_comm]
    · intro j _ hj; split_ifs <;> simp [scalar, Fin.val_ne_of_ne hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ => by split_ifs <;> simp [scalar, Fin.val_ne_of_ne hi]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma sum_coeff {α : Type*} (s : Finset α) (f : α → TruncPoly F K) (k : Fin K) :
    (∑ a ∈ s, f a).coeff k = ∑ a ∈ s, (f a).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma eq_sum_scalar_Xpow (a : TruncPoly F K) :
    a = ∑ i : Fin K, scalar (a.coeff i) * Xpow i.val := by
  ext k
  rw [sum_coeff]
  rw [Finset.sum_eq_single k]
  · rw [scalar_mul_Xpow_coeff, ite_eq_left rfl]
  · intro i _ hi; rw [scalar_mul_Xpow_coeff, ite_eq_right (Ne.symm (Fin.val_ne_of_ne hi))]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Embed a shorter vector `Fin m → F` (`m ≤ K`) into `TruncPoly F K` by zero-padding. -/
def embedVec {m : ℕ} (_hm : m ≤ K) (v : Fin m → F) : TruncPoly F K :=
  ⟨fun k => if h : k.val < m then v ⟨k.val, h⟩ else 0⟩

lemma embedVec_coeff {m : ℕ} (hm : m ≤ K) (v : Fin m → F) (k : Fin K) :
    (embedVec hm v).coeff k = if h : k.val < m then v ⟨k.val, h⟩ else 0 := rfl

/-- Padded convolution of two length-`N` vectors into a length-`2 * N` vector
(the `(2 * N - 1)`-th entry is `0` when `N ≥ 1`, by `Segre.coeff_of_ge`). -/
def padConv (N : ℕ) (x y : Fin N → F) : Fin (2 * N) → F :=
  fun k => OAI.NumberTheory.Beal.Segre.coeff (fun b => cond b.1 (y b.2) (x b.2)) k.val

lemma padConv_add_left (N : ℕ) (x₁ x₂ y : Fin N → F) (k : Fin (2 * N)) :
    padConv N (x₁ + x₂) y k = padConv N x₁ y k + padConv N x₂ y k := by
  simp only [padConv, OAI.NumberTheory.Beal.Segre.coeff, Pi.add_apply, Bool.cond_false,
    Bool.cond_true, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

lemma padConv_sub_left (N : ℕ) (x₁ x₂ y : Fin N → F) (k : Fin (2 * N)) :
    padConv N (x₁ - x₂) y k = padConv N x₁ y k - padConv N x₂ y k := by
  simp only [padConv, OAI.NumberTheory.Beal.Segre.coeff, Pi.sub_apply, Bool.cond_false,
    Bool.cond_true, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

lemma padConv_sub_right (N : ℕ) (x y₁ y₂ : Fin N → F) (k : Fin (2 * N)) :
    padConv N x (y₁ - y₂) k = padConv N x y₁ k - padConv N x y₂ k := by
  simp only [padConv, OAI.NumberTheory.Beal.Segre.coeff, Pi.sub_apply, Bool.cond_false,
    Bool.cond_true, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- Embedding a padded convolution matches multiplication in `TruncPoly F K`. -/
theorem embedVec_padConv {N : ℕ} (h2N : 2 * N ≤ K) (x y : Fin N → F) :
    embedVec h2N (padConv N x y) =
      embedVec (by omega : N ≤ K) x * embedVec (by omega : N ≤ K) y := by
  ext k
  rw [embedVec_coeff, mul_coeff]
  let emb : Fin N ↪ Fin K := ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using h)⟩
  have hrestrict :
      (∑ i : Fin K, ∑ j : Fin K,
        if i.val + j.val = k.val then
          (embedVec (by omega : N ≤ K) x).coeff i * (embedVec (by omega : N ≤ K) y).coeff j
        else 0) =
      ∑ i : Fin N, ∑ j : Fin N,
        if i.val + j.val = k.val then x i * y j else 0 := by
    have hsum_i :
        (∑ i : Fin K, ∑ j : Fin K,
          if i.val + j.val = k.val then
            (embedVec (by omega : N ≤ K) x).coeff i * (embedVec (by omega : N ≤ K) y).coeff j
          else 0) =
        ∑ i : Fin N, ∑ j : Fin K,
          if i.val + j.val = k.val then
            x i * (embedVec (by omega : N ≤ K) y).coeff j
          else 0 := by
      symm
      calc ∑ i : Fin N, ∑ j : Fin K,
              (if i.val + j.val = k.val then
                x i * (embedVec (by omega : N ≤ K) y).coeff j
              else 0)
          = ∑ i : Fin N, ∑ j : Fin K,
              (if (emb i).val + j.val = k.val then
                (embedVec (by omega : N ≤ K) x).coeff (emb i) *
                  (embedVec (by omega : N ≤ K) y).coeff j
              else 0) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hv : (emb i).val = i.val := rfl
            have hx : (embedVec (by omega : N ≤ K) x).coeff (emb i) = x i := by
              rw [embedVec_coeff, hv, dite_eq_left i.isLt]
            rw [hv, hx]
        _ = ∑ i ∈ Finset.univ.map emb, ∑ j : Fin K,
              (if i.val + j.val = k.val then
                (embedVec (by omega : N ≤ K) x).coeff i *
                  (embedVec (by omega : N ≤ K) y).coeff j
              else 0) := by rw [Finset.sum_map]
        _ = ∑ i : Fin K, ∑ j : Fin K,
              (if i.val + j.val = k.val then
                (embedVec (by omega : N ≤ K) x).coeff i *
                  (embedVec (by omega : N ≤ K) y).coeff j
              else 0) := by
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            have hge : ¬ i.val < N := fun hlt =>
              hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            exact Finset.sum_eq_zero fun j _ => by simp [embedVec, hge]
    rw [hsum_i]
    refine Finset.sum_congr rfl fun i _ => ?_
    symm
    calc ∑ j : Fin N, (if i.val + j.val = k.val then x i * y j else 0)
        = ∑ j : Fin N, (if i.val + (emb j).val = k.val then
            x i * (embedVec (by omega : N ≤ K) y).coeff (emb j) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hv : (emb j).val = j.val := rfl
          have hy : (embedVec (by omega : N ≤ K) y).coeff (emb j) = y j := by
            rw [embedVec_coeff, hv, dite_eq_left j.isLt]
          rw [hv, hy]
      _ = ∑ j ∈ Finset.univ.map emb, (if i.val + j.val = k.val then
            x i * (embedVec (by omega : N ≤ K) y).coeff j else 0) := by rw [Finset.sum_map]
      _ = ∑ j : Fin K, (if i.val + j.val = k.val then
            x i * (embedVec (by omega : N ≤ K) y).coeff j else 0) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          have hge : ¬ j.val < N := fun hlt =>
            hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [embedVec, hge]
  rw [hrestrict]
  by_cases hk : k.val < 2 * N
  · rw [dite_eq_left hk]; rfl
  · rw [dite_eq_right hk]
    symm
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      ite_eq_right (by omega)

end CommRingInst

end TruncPoly

/-! ### 7.2 · Raised shadow extensions -/

/-- Raised shadow extension: a reading `e` on `B` extending `A` along `f : Y → X` that preserves
incremental costs for every reading `R` on `A` that already taps `A` at height `M ≥ 0`. -/
structure RaisedShadowExt {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (A : Env X) {B : Env Y} (f : Y → X) (e : Read L (fun _ => B)) (M seed δ : ℝ) : Prop where
  loc : B.Local A f
  tap_M : Read.tap (up M) (fun _ => id) ≤ e
  cost_ge : ∀ R : Read L (fun _ => A),
    Read.tap (up M) (fun _ => id) ≤ R →
    R.cost + Asymptotic.const u seed ≤ (R.comap (fun _ => f) ⊔ e).cost
  cost_le : ∀ R : Read L (fun _ => A),
    Read.tap (up M) (fun _ => id) ≤ R →
    (R.comap (fun _ => f) ⊔ e).cost ≤ R.cost + Asymptotic.const u (seed + δ)

namespace RaisedShadowExt

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}

lemma refl {X : Type} [Finite X] [Nonempty X] (A : Env X) {M : ℝ} :
    RaisedShadowExt (L := L) (B := A) A id (Read.tap (up M) (fun _ => id)) M 0 0 where
  loc _ _ _ h := h
  tap_M := le_rfl
  cost_ge R hM := by
    rw [Read.comap_id, sup_eq_left.mpr hM, map_zero, add_zero]
  cost_le R hM := by
    rw [Read.comap_id, sup_eq_left.mpr hM, add_zero, map_zero, add_zero]

lemma comp {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
    {A : Env X} {B : Env Y} {C : Env Z} {f : Y → X} {g : Z → Y}
    {e₁ : Read L (fun _ => B)} {e₂ : Read L (fun _ => C)} {M c₁ δ₁ c₂ δ₂ : ℝ}
    (h₁ : RaisedShadowExt A f e₁ M c₁ δ₁) (h₂ : RaisedShadowExt B g e₂ M c₂ δ₂) :
    RaisedShadowExt (B := C) A (fun z => f (g z)) (e₁.comap (fun _ => g) ⊔ e₂) M (c₁ + c₂) (δ₁ + δ₂) where
  loc := h₁.loc.comp h₂.loc
  tap_M := le_trans h₂.tap_M le_sup_right
  cost_ge R hM := by
    have h1 := h₁.cost_ge R hM
    have h2 := h₂.cost_ge (R.comap (fun _ => f) ⊔ e₁) (le_trans h₁.tap_M le_sup_right)
    rw [Read.comap_sup (.of_forall fun _ => h₂.loc),
      Read.comap_comap (.of_forall fun _ => h₁.loc) (.of_forall fun _ => h₂.loc),
      sup_assoc] at h2
    have hadd : R.cost + Asymptotic.const u (c₁ + c₂) =
        (R.cost + Asymptotic.const u c₁) + Asymptotic.const u c₂ := by
      rw [map_add, add_assoc]
    rw [hadd]
    exact (add_le_add h1 le_rfl).trans h2
  cost_le R hM := by
    have h1 := h₁.cost_le R hM
    have h2 := h₂.cost_le (R.comap (fun _ => f) ⊔ e₁) (le_trans h₁.tap_M le_sup_right)
    rw [Read.comap_sup (.of_forall fun _ => h₂.loc),
      Read.comap_comap (.of_forall fun _ => h₁.loc) (.of_forall fun _ => h₂.loc),
      sup_assoc] at h2
    have hadd : (R.cost + Asymptotic.const u (c₁ + δ₁)) + Asymptotic.const u (c₂ + δ₂) =
        R.cost + Asymptotic.const u (c₁ + c₂ + (δ₁ + δ₂)) := by
      rw [add_assoc, ← map_add, show c₁ + δ₁ + (c₂ + δ₂) = c₁ + c₂ + (δ₁ + δ₂) by ring]
    exact h2.trans ((add_le_add h1 le_rfl).trans_eq hadd)

lemma comap_iso {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    [Finite Z] [Nonempty Z] {A : Env X} {B : Env Y} {C : Env Z}
    {f : Y → X} {e : Read L (fun _ => B)} {M seed δ : ℝ}
    (h : RaisedShadowExt A f e M seed δ) (φ : Z ≃ Y) (hφ : C.IsIso B φ) :
    RaisedShadowExt (B := C) A (fun z => f (φ z)) (e.comap (fun _ => φ)) M seed δ := by
  have hloc : C.Local B φ := fun I x y hxy => (hφ I x y).mp hxy
  refine ⟨h.loc.comp hloc, ?_, ?_, ?_⟩
  · refine Read.le_iff.mpr fun W z hz => ?_
    have hz' := ((World.sees_comap (.of_forall fun _ => hloc)).mp hz).2
    have hM := (World.sees_tap.mp (Read.le_iff.mp h.tap_M W _ hz')).2
    exact World.sees_tap.mpr ⟨hz.assigns,
      hM.map (fun _ y => φ.symm y) |>.congr (.of_forall fun _ => funext fun _ => φ.symm_apply_apply _)⟩
  · intro R hM
    have h1 := h.cost_ge R hM
    have h2 := Read.cost_comap (.of_forall fun _ => hφ) (R.comap (fun _ => f) ⊔ e)
    rw [Read.comap_sup (.of_forall fun _ => hloc),
      Read.comap_comap (.of_forall fun _ => h.loc) (.of_forall fun _ => hloc)] at h2
    rwa [h2]
  · intro R hM
    have h1 := h.cost_le R hM
    have h2 := Read.cost_comap (.of_forall fun _ => hφ) (R.comap (fun _ => f) ⊔ e)
    rw [Read.comap_sup (.of_forall fun _ => hloc),
      Read.comap_comap (.of_forall fun _ => h.loc) (.of_forall fun _ => hloc)] at h2
    rwa [h2]

/-- Single raised fresh-tap step: `(Read.tap p g).raise M` on `A.prod (Env.atom J Y)`
when `0 ≤ temp r p` on `J`. -/
lemma fresh_tap_raised {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (A : Env X) (J I : Sector) (p : Plane) (hpJ : ∀ r ∈ J, 0 ≤ temp r p)
    (g : X × Y → Z) (hg : (A.prod (Env.atom J Y)).Typed I g)
    (hr : ∀ x, Function.Injective (fun y => g (x, y)))
    {M δ : ℝ} (hM : 0 ≤ M)
    (hδ : I.width (fun r => max (temp r p) 0) * Real.log (Set.range g).ncard -
          J.width (fun r => max (temp r p) 0) * Real.log (Nat.card Y) ≤ δ) :
    RaisedShadowExt (L := L) (B := A.prod (Env.atom J Y)) A Prod.fst
      ((Read.tap p (fun _ => g)).raise M) M
      (J.width (fun r => max (temp r (p + up M)) 0) * Real.log (Nat.card Y)) δ := by
  let E_M : Read L (fun _ => A.prod (Env.atom J Y)) := (Read.tap p (fun _ => g)).raise M
  have htap_M : Read.tap (up M) (fun _ => id) ≤ E_M := by
    refine Read.le_iff.mpr fun W z hz => ?_
    have hz' := (World.sees_raise hM).mp hz
    have hAt : W.At (up M) z := by
      have ha := (World.assigns_shift_iff hz.assigns).mp hz'.assigns
      simpa using ha
    exact World.sees_tap.mpr ⟨hz.assigns, hAt⟩
  have hE_eq : E_M = Read.tap (p + up M) (fun _ => g) ⊔ Read.tap (up M) (fun _ => id) := by
    refine Read.ext fun W z hz => ?_
    rw [World.sees_raise hM, World.sees_sup, World.sees_tap, World.sees_tap, World.sees_tap]
    constructor
    · rintro ⟨has, hat⟩
      have hAtM : W.At (up M) z := by
        simpa using (World.assigns_shift_iff hz).mp has
      have hAtp : W.At (p + up M) (fun i w => g (z i w)) := by
        have h1 := (World.shift_at (W := W) (a := p) (b := -up M)).mp hat
        simpa [sub_neg_eq_add] using h1
      exact ⟨⟨hz, hAtp⟩, ⟨hz, hAtM⟩⟩
    · rintro ⟨⟨_, hAtp⟩, ⟨_, hAtM⟩⟩
      have has : (W.shift (-up M)).Assigns (fun _ => A.prod (Env.atom J Y)) z :=
        (World.assigns_shift_iff hz).mpr (by simpa using hAtM)
      refine ⟨has, (World.shift_at (W := W) (a := p) (b := -up M)).mpr ?_⟩
      simpa [sub_neg_eq_add] using hAtp
  refine ⟨Env.local_fst, htap_M, ?_, ?_⟩
  · intro R hRM
    let T : Read L (fun _ => Env.atom J Y) := Read.tap (p + up M) (fun _ => id)
    let D : Read L (fun _ => A) := Read.tap (p + up M) (fun _ => id)
    have hTcost : T.cost = Asymptotic.const u
        (J.width (fun r => max (temp r (p + up M)) 0) * Real.log (Nat.card Y)) := by
      simp only [T, Read.cost_tap_atom, Asymptotic.mk_const]
    have hTle : T.right (fun _ => A) ≤ (R.left (fun _ => Env.atom J Y) ⊔ E_M) ⊔
        D.left (fun _ => Env.atom J Y) := by
      refine Read.le_iff.mpr fun W z hz => ?_
      have hloc_snd : (A.prod (Env.atom J Y)).Local (Env.atom J Y) Prod.snd := Env.local_snd
      have hloc_fst : (A.prod (Env.atom J Y)).Local A Prod.fst := Env.local_fst
      have h1 := (World.sees_sup.mp hz).1
      have hD := (World.sees_sup.mp hz).2
      have hEM := (World.sees_sup.mp h1).2
      rw [hE_eq] at hEM
      have hg_at := (World.sees_tap.mp (World.sees_sup.mp hEM).1).2
      have hx_at := (World.sees_tap.mp ((World.sees_comap (.of_forall fun _ => hloc_fst)).mp hD).2).2
      have hy_at : W.At (p + up M) (fun i w => (z i w).2) :=
        (hg_at.pair hx_at).of_factors <| .of_forall fun i w v h => hr (z i w).1 <| by
          obtain ⟨h1', h2'⟩ := Prod.mk.inj h
          dsimp only [id_eq] at h2'
          exact h1'.trans (by rw [h2'])
      exact (World.sees_comap (.of_forall fun _ => hloc_snd)).mpr
        ⟨hz.assigns, World.sees_tap.mpr ⟨hz.assigns.map (.of_forall fun _ => hloc_snd), hy_at⟩⟩
    rw [← hTcost]
    exact Read.cost_decouple' le_sup_left D hTle
  · intro R hRM
    let T_M : Read L (fun _ => Env.atom J Y) := Read.tap (up M) (fun _ => id)
    have hprod_cost : (R.left (fun _ => Env.atom J Y) ⊔ T_M.right (fun _ => A)).cost =
        R.cost + Asymptotic.const u (J.width (fun r => max (temp r (up M)) 0) * Real.log (Nat.card Y)) := by
      rw [Read.cost_prod, Read.cost_tap_atom, Asymptotic.mk_const]
    have htap_both : Read.tap (up M) (fun _ => id) ≤
        R.left (fun _ => Env.atom J Y) ⊔ T_M.right (fun _ => A) := by
      refine Read.le_iff.mpr fun W z hz => ?_
      have hL := (World.sees_sup.mp hz).1
      have hR := (World.sees_sup.mp hz).2
      have hloc_fst : (A.prod (Env.atom J Y)).Local A Prod.fst := Env.local_fst
      have hloc_snd : (A.prod (Env.atom J Y)).Local (Env.atom J Y) Prod.snd := Env.local_snd
      have hR1 := ((World.sees_comap (.of_forall fun _ => hloc_fst)).mp hL).2
      have hx_at := (World.sees_tap.mp (Read.le_iff.mp hRM W _ hR1)).2
      have hy_at := (World.sees_tap.mp ((World.sees_comap (.of_forall fun _ => hloc_snd)).mp hR).2).2
      exact World.sees_tap.mpr ⟨hz.assigns, hx_at.pair hy_at⟩
    have htap_g_M : Read.tap (up M) (fun _ => g) ≤
        R.left (fun _ => Env.atom J Y) ⊔ T_M.right (fun _ => A) := by
      refine Read.le_iff.mpr fun W z hz => ?_
      have hAt := (World.sees_tap.mp (Read.le_iff.mp htap_both W z hz)).2
      exact World.sees_tap.mpr ⟨hz.assigns, hAt.map (fun _ => g)⟩
    have hub_g : (Read.tap (p + up M) (fun _ => g) : Read L (fun _ => A.prod (Env.atom J Y))).UB
        (Read.tap (up M) (fun _ => g))
        (Asymptotic.const u (I.width (fun r => max (temp r p) 0) * Real.log (Set.range g).ncard)) := by
      have hu := Read.tap_ub (L := L) (p + up M) (up M) (.of_forall fun _ => hg)
      have heq : (fun _ : ι => I.width (fun r => max (temp r (p + up M) - temp r (up M)) 0) *
          Real.log (Set.range g).ncard) =
          fun _ => I.width (fun r => max (temp r p) 0) * Real.log (Set.range g).ncard := by
        funext _; congr 2; funext r; simp [temp_add]
      rw [heq, Asymptotic.mk_const] at hu
      exact hu
    have hcost_E : (R.left (fun _ => Env.atom J Y) ⊔ E_M).cost ≤
        (R.left (fun _ => Env.atom J Y) ⊔ T_M.right (fun _ => A)).cost +
          Asymptotic.const u (I.width (fun r => max (temp r p) 0) * Real.log (Set.range g).ncard) := by
      have hle : R.left (fun _ => Env.atom J Y) ⊔ E_M ≤
          (R.left (fun _ => Env.atom J Y) ⊔ T_M.right (fun _ => A)) ⊔
            Read.tap (p + up M) (fun _ => g) := by
        rw [hE_eq]
        exact sup_le (le_sup_of_le_left le_sup_left)
          (sup_le le_sup_right (le_sup_of_le_left htap_both))
      refine (Read.cost_mono hle).trans ?_
      have hub := (hub_g.sup_left (R.left (fun _ => Env.atom J Y) ⊔ T_M.right (fun _ => A))).cost
      rwa [sup_eq_left.mpr htap_g_M] at hub
    have hwidth_add :
        J.width (fun r => max (temp r (p + up M)) 0) =
          J.width (fun r => max (temp r p) 0) + J.width (fun r => max (temp r (up M)) 0) := by
      have h1 : ∀ r ∈ J, max (temp r (p + up M)) 0 =
          max (temp r p) 0 + max (temp r (up M)) 0 := by
        intro r hr
        have hp0 : 0 ≤ temp r p := hpJ r hr
        rw [temp_add, temp_up, max_eq_left (add_nonneg hp0 hM), max_eq_left hp0, max_eq_left hM]
      rw [← J.width_add]
      exact J.width_congr h1
    refine hcost_E.trans ?_
    rw [hprod_cost, add_assoc, ← map_add]
    refine add_le_add le_rfl (Asymptotic.const_le.mpr ?_)
    rw [hwidth_add, add_mul]
    linarith

end RaisedShadowExt

/-- Upgraded `exists_groupShadowChain` also returning the `RaisedShadowExt` property (for all
pulled-back bases) and the `W.At (up M)` propagation property on the auxiliary variables. -/
theorem exists_groupShadowChain_raised {X G : Type} [Finite X] [Nonempty X]
    [Finite G] [AddCommGroup G] (A : Env X) (c : Cut) (f : X → G) (hf : A.Typed c.I f)
    {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 < ε) :
    ∃ (Aux : Type) (_ : Finite Aux) (_ : Nonempty Aux) (auxEnv : Env Aux)
      (ch : ShadowChain A Aux auxEnv) (val : X × Aux → G),
      ch.err ≤ ε ∧
      (A.prod auxEnv).Typed c.J val ∧
      (∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
        ∀ (W : World L) (z : W.Val (fun _ => X × Aux)), W.Sees (ch.read L s) z →
          W.Has (Probe.mask (I := c.I) c.J 0 (up (s * H)))
            (fun i w => f (z i w).1 - val (z i w))) ∧
      (∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s M : ℝ}, 0 ≤ s → 0 ≤ M →
        ∀ {X' : Type} [Finite X'] [Nonempty X'] {B : Env X'} {proj : X' → X},
          B.Local A proj →
          ∃ seed : ℝ, RaisedShadowExt (L := L) (B := B.prod auxEnv) B Prod.fst
            (((ch.read L s).comap (fun _ z => (proj z.1, z.2))).raise M) M seed (s * ch.err)) ∧
      (∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s M : ℝ}, 0 ≤ s → 0 ≤ M → M ≤ s * H →
        ∀ (W : World L) (z : W.Val (fun _ => X × Aux)),
          W.Sees (ch.read L s) z → W.At (up M) (fun i w => (z i w).1) →
          W.At (up M) z) := by
  obtain ⟨hl, hh⟩ := Sector.le_iff.mp c.le
  let T : Sector := ⟨c.J.lo, c.I.hi, c.J.lt.trans_le hh⟩
  have hTI : T ≤ c.I := Sector.le_iff.mpr ⟨hl, le_rfl⟩
  have hJT : c.J ≤ T := Sector.le_iff.mpr ⟨le_rfl, hh⟩
  let D := c.I.hi - c.I.lo
  have hlogG : 0 ≤ Real.log (Nat.card G) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr Nat.card_pos)
  let σ : ℝ := max 1 (2 * (H * Real.log (Nat.card G) + 1) / ε)
  have hσ_pos : 0 < σ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have herr_half : H * σ⁻¹ * Real.log (Nat.card G) ≤ ε / 2 := by
    have h1 : 2 * (H * Real.log (Nat.card G) + 1) / ε ≤ σ := le_max_right _ _
    have h2 : 2 * (H * Real.log (Nat.card G) + 1) ≤ σ * ε := (div_le_iff₀ hε).mp h1
    have h3 : H * Real.log (Nat.card G) ≤ σ * (ε / 2) := by linarith
    calc H * σ⁻¹ * Real.log (Nat.card G) = (H * Real.log (Nat.card G)) / σ := by ring
      _ ≤ (σ * (ε / 2)) / σ := div_le_div_of_nonneg_right h3 hσ_pos.le
      _ = ε / 2 := mul_div_cancel_left₀ _ hσ_pos.ne'
  obtain ⟨p₁, hp₁, _, hv₁⟩ := SectorTap.exists_site hTI (.inr rfl) le_rfl hH hσ_pos
  obtain ⟨p₂, hp₂, _, hv₂⟩ := SectorTap.exists_site hJT (.inl rfl)
    (sub_le_sub_left hl _ : T.hi - T.lo ≤ D) hH hσ_pos
  let g₁ : (X × Unit) × G → G := fun z => f z.1.1 - z.2
  have hg₁ : ((A.prod (Env.atom TreeAngle.allSec Unit)).prod (Env.atom T G)).Typed c.I g₁ :=
    fun _ _ h => by dsimp [g₁]; rw [hf h.1.1, h.2 hTI]
  have hinj₁ : ∀ x, Function.Injective (fun y => g₁ (x, y)) := fun _ _ _ h => sub_right_injective h
  have hδ₁ : c.I.width (fun r => max (temp r p₁) 0) * Real.log (Set.range g₁).ncard -
      T.width (fun r => max (temp r p₁) 0) * Real.log (Nat.card G) ≤ ε / 2 := by
    have hnc : (Set.range g₁).ncard ≤ Nat.card G := by
      rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    have hpos : (0 : ℝ) < (Set.range g₁).ncard := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty g₁)
    have hlog_le : Real.log (Set.range g₁).ncard ≤ Real.log (Nat.card G) :=
      Real.log_le_log hpos (by exact_mod_cast hnc)
    have hw_nn : 0 ≤ c.I.width (fun r => max (temp r p₁) 0) :=
      c.I.width_nonneg fun _ _ => le_max_right _ _
    have h1 := mul_le_mul_of_nonneg_left hlog_le hw_nn
    have h2 := mul_le_mul_of_nonneg_right hv₁ hlogG
    linarith
  let ch₁ : ShadowChain A (Unit × G) ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G)) :=
    ShadowChain.step ShadowChain.nil T c.I p₁ g₁ hg₁ hinj₁ (ε / 2) hδ₁
  let g₂ : (X × (Unit × G)) × G → G := fun z => z.1.2.2 - z.2
  have hg₂ : ((A.prod ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G))).prod
      (Env.atom c.J G)).Typed T g₂ :=
    fun _ _ h => by dsimp [g₂]; rw [h.1.2.2 le_rfl, h.2 hJT]
  have hinj₂ : ∀ x, Function.Injective (fun y => g₂ (x, y)) := fun _ _ _ h => sub_right_injective h
  have hδ₂ : T.width (fun r => max (temp r p₂) 0) * Real.log (Set.range g₂).ncard -
      c.J.width (fun r => max (temp r p₂) 0) * Real.log (Nat.card G) ≤ ε / 2 := by
    have hnc : (Set.range g₂).ncard ≤ Nat.card G := by
      rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    have hpos : (0 : ℝ) < (Set.range g₂).ncard := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty g₂)
    have hlog_le : Real.log (Set.range g₂).ncard ≤ Real.log (Nat.card G) :=
      Real.log_le_log hpos (by exact_mod_cast hnc)
    have hw_nn : 0 ≤ T.width (fun r => max (temp r p₂) 0) :=
      T.width_nonneg fun _ _ => le_max_right _ _
    have h1 := mul_le_mul_of_nonneg_left hlog_le hw_nn
    have h2 := mul_le_mul_of_nonneg_right hv₂ hlogG
    linarith
  let ch₂ := ShadowChain.step ch₁ c.J T p₂ g₂ hg₂ hinj₂ (ε / 2) hδ₂
  refine ⟨(Unit × G) × G, inferInstance, inferInstance, _, ch₂, fun z => z.2.2,
    by simp [ch₂, ch₁, ShadowChain.err], fun _ _ h => h.2.2 le_rfl, ?_, ?_, ?_⟩
  · -- Mask accuracy property (same as `exists_groupShadowChain`)
    intro ι u L s hs W z hz
    have hloc_a2 : (A.prod (((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G)).prod
        (Env.atom c.J G))).Local
        ((A.prod ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G))).prod (Env.atom c.J G))
        ShadowChain.assocL :=
      fun I x y h => (ShadowChain.assocL_isIso A _ _ I x y).mp h
    have h2 := (World.sees_comap (.of_forall fun _ => hloc_a2)).mp hz |>.2
    obtain ⟨h1_comap, htap2⟩ := World.sees_sup.mp h2
    have h1 := (World.sees_comap (.of_forall fun _ => Env.local_fst)).mp h1_comap |>.2
    have hloc_a1 : (A.prod ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G))).Local
        ((A.prod (Env.atom TreeAngle.allSec Unit)).prod (Env.atom T G)) ShadowChain.assocL :=
      fun I x y h => (ShadowChain.assocL_isIso A _ _ I x y).mp h
    have htap1 := (World.sees_sup.mp ((World.sees_comap (.of_forall fun _ => hloc_a1)).mp h1 |>.2)).2
    obtain ⟨ha1, hat1⟩ := World.sees_tap.mp htap1
    obtain ⟨ha2, hat2⟩ := World.sees_tap.mp htap2
    have hm1 : W.Has (Probe.mask (I := c.I) c.J 0 (up (s * H)))
        (fun i w => f (z i w).1 - (z i w).2.1.2) := by
      have hty := ha1.typed (.of_forall fun _ => hg₁)
      have hsite := World.has_tap.mpr ⟨hty, hat1⟩
      rw [← Probe.focus_tap _ c.le] at hsite
      exact (hsite.change_focus c.le (ha1.zero.map fun _ y => g₁ y)).mono
        (Probe.mask_mono c.le fun r hr => by
          rw [temp_up, temp_smul]
          exact mul_le_mul_of_nonneg_left (hp₁ r (hJT hr)) hs)
    have hm2 : W.Has (Probe.mask (I := c.I) c.J 0 (up (s * H)))
        (fun i w => (z i w).2.1.2 - (z i w).2.2) := by
      have hty := ha2.typed (.of_forall fun _ => hg₂.mono hTI)
      have hsite := World.has_tap.mpr ⟨hty, hat2⟩
      rw [← Probe.focus_tap _ c.le] at hsite
      exact (hsite.change_focus c.le (ha2.zero.map fun _ y => g₂ y)).mono
        (Probe.mask_mono c.le fun r hr => by
          rw [temp_up, temp_smul]
          exact mul_le_mul_of_nonneg_left (hp₂ r hr) hs)
    exact (hm1.add hm2).congr (.of_forall fun _ => funext fun _ => by
      simp only [Pi.add_apply]; abel)
  · -- `RaisedShadowExt` for every pulled-back base `B` with `B.Local A proj`
    intro ι u L s M hs hM X' _ _ B proj hproj
    -- Pull `ch₂` back along `proj` to `B` and decompose into 3 steps: `Unit`, `G` on `T`, `G` on `c.J`.
    let e0 : RaisedShadowExt (L := L) B Prod.fst
        (Read.tap (up M) (fun _ => id) : Read L (fun _ => B.prod (Env.atom TreeAngle.allSec Unit)))
        M 0 0 := by
      let φ : X' × Unit ≃ X' := Equiv.prodPUnit X'
      have hiso : (B.prod (Env.atom TreeAngle.allSec Unit)).IsIso B φ :=
        fun _ x y => ⟨fun h => h.1, fun h => ⟨h, fun _ => rfl⟩⟩
      have h := (RaisedShadowExt.refl (L := L) B (M := M)).comap_iso φ hiso
      have htap_eq : ((Read.tap (up M) (fun _ => id) : Read L (fun _ => B)).comap
          (B := fun _ => B.prod (Env.atom TreeAngle.allSec Unit)) (fun _ => φ)) =
          (Read.tap (up M) (fun _ => id) : Read L (fun _ => B.prod (Env.atom TreeAngle.allSec Unit))) := by
        refine Read.ext fun W z hz => ?_
        rw [World.sees_comap (.of_forall fun _ => fun I x y hxy => (hiso I x y).mp hxy),
          World.sees_tap, World.sees_tap]
        constructor
        · rintro ⟨_, _, hat⟩
          exact ⟨hz, hat.map (fun _ x => (x, ())) |>.congr
            (.of_forall fun _ => funext fun _ => by cases z _ _; rfl)⟩
        · rintro ⟨_, hat⟩
          exact ⟨hz, hz.map (.of_forall fun _ => fun I x y hxy => (hiso I x y).mp hxy),
            hat.map (fun _ y => y.1)⟩
      rwa [htap_eq] at h
    let g₁' : (X' × Unit) × G → G := fun z => f (proj z.1.1) - z.2
    have hg₁' : ((B.prod (Env.atom TreeAngle.allSec Unit)).prod (Env.atom T G)).Typed c.I g₁' :=
      fun _ _ h => by dsimp [g₁']; rw [hf (hproj h.1.1), h.2 hTI]
    have hinj₁' : ∀ x, Function.Injective (fun y => g₁' (x, y)) :=
      fun _ _ _ h => sub_right_injective h
    have hδ₁' : c.I.width (fun r => max (temp r (s • p₁)) 0) * Real.log (Set.range g₁').ncard -
        T.width (fun r => max (temp r (s • p₁)) 0) * Real.log (Nat.card G) ≤ s * (ε / 2) := by
      have hsub : Set.range g₁' ⊆ Set.range g₁ := by
        rintro _ ⟨⟨⟨x', u⟩, y⟩, rfl⟩; exact ⟨⟨⟨proj x', u⟩, y⟩, rfl⟩
      have hnc : (Set.range g₁').ncard ≤ (Set.range g₁).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      have hpos : (0 : ℝ) < (Set.range g₁').ncard := by
        exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty g₁')
      have hlog : Real.log (Set.range g₁').ncard ≤ Real.log (Set.range g₁).ncard :=
        Real.log_le_log hpos (by exact_mod_cast hnc)
      have hscale : ∀ (S : Sector) (p : Plane),
          S.width (fun r => max (temp r (s • p)) 0) = s * S.width (fun r => max (temp r p) 0) := by
        intro S p
        rw [← S.width_const_mul]
        refine S.width_congr fun r _ => ?_
        rw [temp_smul, mul_max_of_nonneg _ _ hs, mul_zero]
      rw [hscale, hscale]
      have hw : 0 ≤ c.I.width (fun r => max (temp r p₁) 0) :=
        c.I.width_nonneg fun _ _ => le_max_right _ _
      nlinarith [mul_le_mul_of_nonneg_left hlog (mul_nonneg hs hw)]
    have hp₁s : ∀ r ∈ T, 0 ≤ temp r (s • p₁) := fun r hr => by
      rw [temp_smul]; exact mul_nonneg hs (hH.trans (hp₁ r hr))
    have e1 := RaisedShadowExt.fresh_tap_raised (L := L)
      (B.prod (Env.atom TreeAngle.allSec Unit)) T c.I (s • p₁) hp₁s g₁' hg₁' hinj₁' hM hδ₁'
    let g₂' : (X' × (Unit × G)) × G → G := fun z => z.1.2.2 - z.2
    have hg₂' : ((B.prod ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G))).prod
        (Env.atom c.J G)).Typed T g₂' :=
      fun _ _ h => by dsimp [g₂']; rw [h.1.2.2 le_rfl, h.2 hJT]
    have hinj₂' : ∀ x, Function.Injective (fun y => g₂' (x, y)) :=
      fun _ _ _ h => sub_right_injective h
    have hδ₂' : T.width (fun r => max (temp r (s • p₂)) 0) * Real.log (Set.range g₂').ncard -
        c.J.width (fun r => max (temp r (s • p₂)) 0) * Real.log (Nat.card G) ≤ s * (ε / 2) := by
      have hsub : Set.range g₂' ⊆ Set.range g₂ := by
        rintro _ ⟨⟨⟨x', ug⟩, y⟩, rfl⟩; exact ⟨⟨⟨proj x', ug⟩, y⟩, rfl⟩
      have hnc : (Set.range g₂').ncard ≤ (Set.range g₂).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      have hpos : (0 : ℝ) < (Set.range g₂').ncard := by
        exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty g₂')
      have hlog : Real.log (Set.range g₂').ncard ≤ Real.log (Set.range g₂).ncard :=
        Real.log_le_log hpos (by exact_mod_cast hnc)
      have hscale : ∀ (S : Sector) (p : Plane),
          S.width (fun r => max (temp r (s • p)) 0) = s * S.width (fun r => max (temp r p) 0) := by
        intro S p
        rw [← S.width_const_mul]
        refine S.width_congr fun r _ => ?_
        rw [temp_smul, mul_max_of_nonneg _ _ hs, mul_zero]
      rw [hscale, hscale]
      have hw : 0 ≤ T.width (fun r => max (temp r p₂) 0) :=
        T.width_nonneg fun _ _ => le_max_right _ _
      nlinarith [mul_le_mul_of_nonneg_left hlog (mul_nonneg hs hw)]
    have hp₂s : ∀ r ∈ c.J, 0 ≤ temp r (s • p₂) := fun r hr => by
      rw [temp_smul]; exact mul_nonneg hs (hH.trans (hp₂ r hr))
    have e2 := RaisedShadowExt.fresh_tap_raised (L := L)
      (B.prod ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G))) c.J T (s • p₂) hp₂s
      g₂' hg₂' hinj₂' hM hδ₂'
    have h01 := (e0.comp e1).comap_iso ShadowChain.assocL
      (ShadowChain.assocL_isIso B (Env.atom TreeAngle.allSec Unit) (Env.atom T G))
    have h012 := (h01.comp e2).comap_iso ShadowChain.assocL
      (ShadowChain.assocL_isIso B ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G)) (Env.atom c.J G))
    have herr_eq : (0 : ℝ) + s * (ε / 2) + s * (ε / 2) = s * ch₂.err := by
      simp [ch₂, ch₁, ShadowChain.err]; ring
    rw [herr_eq] at h012
    -- Identify the composed reading with `((ch₂.read L s).comap (proj × id)).raise M`.
    let E_B : Env (X' × ((Unit × G) × G)) :=
      B.prod (((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G)).prod (Env.atom c.J G))
    let E_B1 : Env ((X' × Unit) × G) :=
      (B.prod (Env.atom TreeAngle.allSec Unit)).prod (Env.atom T G)
    let E_B2 : Env ((X' × (Unit × G)) × G) :=
      (B.prod ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G))).prod (Env.atom c.J G)
    have hread_eq :
        (((((Read.tap (up M) (fun _ => id) : Read L (fun _ => B.prod (Env.atom TreeAngle.allSec Unit))).comap
            (B := fun _ => E_B1) (fun _ => Prod.fst) ⊔
            ((Read.tap (s • p₁) (fun _ => g₁') : Read L (fun _ => E_B1)).raise M)).comap
            (B := fun _ => B.prod ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G)))
            (fun _ => ShadowChain.assocL)).comap (B := fun _ => E_B2) (fun _ => Prod.fst) ⊔
            ((Read.tap (s • p₂) (fun _ => g₂') : Read L (fun _ => E_B2)).raise M)).comap
            (B := fun _ => E_B) (fun _ => ShadowChain.assocL)) =
        (((ch₂.read L s).comap (B := fun _ => E_B) (fun _ z => (proj z.1, z.2))).raise M) := by
      refine Read.ext fun W z hz => ?_
      have hloc_proj : (B.prod (((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G)).prod (Env.atom c.J G))).Local
          (A.prod (((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G)).prod (Env.atom c.J G)))
          (fun z => (proj z.1, z.2)) := fun _ _ _ h => ⟨hproj h.1, h.2⟩
      have hloc_a2B : (B.prod (((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G)).prod (Env.atom c.J G))).Local
          ((B.prod ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G))).prod (Env.atom c.J G))
          ShadowChain.assocL :=
        fun I x y h => (ShadowChain.assocL_isIso B _ _ I x y).mp h
      have hloc_a1B : (B.prod ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G))).Local
          ((B.prod (Env.atom TreeAngle.allSec Unit)).prod (Env.atom T G)) ShadowChain.assocL :=
        fun I x y h => (ShadowChain.assocL_isIso B _ _ I x y).mp h
      have hloc_a2A : (A.prod (((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G)).prod (Env.atom c.J G))).Local
          ((A.prod ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G))).prod (Env.atom c.J G))
          ShadowChain.assocL :=
        fun I x y h => (ShadowChain.assocL_isIso A _ _ I x y).mp h
      have hloc_a1A : (A.prod ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G))).Local
          ((A.prod (Env.atom TreeAngle.allSec Unit)).prod (Env.atom T G)) ShadowChain.assocL :=
        fun I x y h => (ShadowChain.assocL_isIso A _ _ I x y).mp h
      rw [World.sees_raise hM,
        World.sees_comap (.of_forall fun _ => hloc_proj),
        World.sees_comap (.of_forall fun _ => hloc_a2B),
        World.sees_sup,
        World.sees_comap (.of_forall fun _ => Env.local_fst),
        World.sees_comap (.of_forall fun _ => hloc_a1B),
        World.sees_sup,
        World.sees_comap (.of_forall fun _ => Env.local_fst),
        World.sees_tap, World.sees_raise hM, World.sees_tap, World.sees_raise hM, World.sees_tap]
      simp only [ch₂, ch₁, ShadowChain.read, World.sees_comap (.of_forall fun _ => hloc_a2A),
        World.sees_sup, World.sees_comap (.of_forall fun _ => Env.local_fst),
        World.sees_comap (.of_forall fun _ => hloc_a1A), World.sees_tap, World.sees_bot]
      constructor
      · rintro ⟨_, ⟨_, _, ⟨_, _, _⟩, _, h1at⟩, h2as, h2at⟩
        have hAtM_z : W.At (up M) z := by
          have h2M : W.At (up M) (fun i w => ShadowChain.assocL (z i w)) := by
            have h1 := (World.assigns_shift_iff (hz.map (.of_forall fun _ => hloc_a2B))).mp h2as
            rwa [neg_neg] at h1
          exact (h2M.map (fun _ y => ShadowChain.assocL.symm y)).congr
            (.of_forall fun _ => funext fun _ => rfl)
        have hasM : (W.shift (-up M)).Assigns _ z :=
          (World.assigns_shift_iff hz).mpr (by simpa using hAtM_z)
        have hasP := hasM.map (.of_forall fun _ => hloc_proj)
        have hasA2 := hasP.map (.of_forall fun _ => hloc_a2A)
        have hasA1 := (hasA2.map (.of_forall fun _ => Env.local_fst)).map (.of_forall fun _ => hloc_a1A)
        have hasA0 := hasA1.map (.of_forall fun _ => Env.local_fst)
        exact ⟨hasM, hasP, ⟨hasA2, hasA2.map (.of_forall fun _ => Env.local_fst),
          ⟨hasA1, hasA0⟩, ⟨hasA1, h1at⟩⟩, ⟨hasA2, h2at⟩⟩
      · rintro ⟨hasM, _, ⟨_, _, _, _, h1at⟩, _, h2at⟩
        have hAtM_z : W.At (up M) z := by
          simpa using (World.assigns_shift_iff hz).mp hasM
        have hz2 : W.Assigns _ (fun i w => ShadowChain.assocL (z i w)) :=
          hz.map (.of_forall fun _ => hloc_a2B)
        have has2 : (W.shift (-up M)).Assigns _ (fun i w => ShadowChain.assocL (z i w)) :=
          hasM.map (.of_forall fun _ => hloc_a2B)
        have hz1 : W.Assigns _ (fun i w => ShadowChain.assocL (ShadowChain.assocL (z i w)).1) :=
          (hz2.map (.of_forall fun _ => Env.local_fst)).map (.of_forall fun _ => hloc_a1B)
        have has1 : (W.shift (-up M)).Assigns _ (fun i w => ShadowChain.assocL (ShadowChain.assocL (z i w)).1) :=
          (has2.map (.of_forall fun _ => Env.local_fst)).map (.of_forall fun _ => hloc_a1B)
        exact ⟨hz, ⟨hz2, hz2.map (.of_forall fun _ => Env.local_fst),
          ⟨hz1, hz1.map (.of_forall fun _ => Env.local_fst),
            hAtM_z.map fun _ y => (y.1, y.2.1.1)⟩,
          has1, h1at⟩, has2, h2at⟩
    rw [hread_eq] at h012
    exact ⟨_, h012⟩
  · -- `W.At (up M)` propagation on the auxiliary variables `Aux = (Unit × G) × G`
    intro ι u L s M hs hM hMH W z hz hAtX
    have hloc_a2 : (A.prod (((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G)).prod
        (Env.atom c.J G))).Local
        ((A.prod ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G))).prod (Env.atom c.J G))
        ShadowChain.assocL :=
      fun I x y h => (ShadowChain.assocL_isIso A _ _ I x y).mp h
    have h2 := (World.sees_comap (.of_forall fun _ => hloc_a2)).mp hz |>.2
    obtain ⟨h1_comap, htap2⟩ := World.sees_sup.mp h2
    have h1 := (World.sees_comap (.of_forall fun _ => Env.local_fst)).mp h1_comap |>.2
    have hloc_a1 : (A.prod ((Env.atom TreeAngle.allSec Unit).prod (Env.atom T G))).Local
        ((A.prod (Env.atom TreeAngle.allSec Unit)).prod (Env.atom T G)) ShadowChain.assocL :=
      fun I x y h => (ShadowChain.assocL_isIso A _ _ I x y).mp h
    have htap1 := (World.sees_sup.mp ((World.sees_comap (.of_forall fun _ => hloc_a1)).mp h1 |>.2)).2
    obtain ⟨ha1, hat1⟩ := World.sees_tap.mp htap1
    obtain ⟨ha2, hat2⟩ := World.sees_tap.mp htap2
    have hm1T : W.Has (Probe.mask (I := c.I) T 0 (up M))
        (fun i w => f (z i w).1 - (z i w).2.1.2) := by
      have hty := ha1.typed (.of_forall fun _ => hg₁)
      have hsite := World.has_tap.mpr ⟨hty, hat1⟩
      rw [← Probe.focus_tap _ hTI] at hsite
      exact (hsite.change_focus hTI (ha1.zero.map fun _ y => g₁ y)).mono
        (Probe.mask_mono hTI fun r hr => by
          rw [temp_up, temp_smul]
          exact hMH.trans (mul_le_mul_of_nonneg_left (hp₁ r hr) hs))
    have hf_M : W.Has (Probe.mask (I := c.I) T 0 (up M)) (fun i w => f (z i w).1) :=
      (World.has_tap.mpr ⟨hz.assigns.typed (.of_forall fun _ _ _ h => hf h.1),
        hAtX.map (fun _ => f)⟩).mono (Probe.mask_le_tap hTI fun _ _ => by simpa using hM)
    have hy1_mask : W.Has (Probe.mask (I := c.I) T 0 (up M)) (fun i w => (z i w).2.1.2) := by
      have hs' := hf_M.sub hm1T
      exact hs'.congr (.of_forall fun _ => funext fun _ => by simp only [Pi.sub_apply]; abel)
    have has_tap_of_mask_group {I J : Sector} (hJI : J ≤ I) {t : ℝ} {v : W.Val (fun _ => G)}
        (hty : W.Typed J v) (hm : W.Has (Probe.mask (I := I) J 0 (up t)) v) :
        W.Has (Probe.tap (up t) : Probe L J (fun _ => G)) v := by
      have hzero_mask : W.Has (Probe.mask (I := I) J 0 (up t)) (v - v) := by
        rw [sub_self]; exact World.has_zero
      exact (World.has_focus_iff (P := (Probe.tap (up t) : Probe L J (fun _ => G)))
        hJI le_rfl hty hzero_mask).mp hm
    have hy1_ty : W.Typed T (fun i w => (z i w).2.1.2) :=
      hz.assigns.typed (.of_forall fun _ _ _ h => h.2.1.2 le_rfl)
    have hy1_M : W.At (up M) (fun i w => (z i w).2.1.2) :=
      (World.has_tap.mp (has_tap_of_mask_group hTI hy1_ty hy1_mask)).2
    have hm2J : W.Has (Probe.mask (I := T) c.J 0 (up M))
        (fun i w => (z i w).2.1.2 - (z i w).2.2) := by
      have hty := ha2.typed (.of_forall fun _ => hg₂)
      have hsite := World.has_tap.mpr ⟨hty, hat2⟩
      rw [← Probe.focus_tap _ hJT] at hsite
      exact (hsite.change_focus hJT (ha2.zero.map fun _ y => g₂ y)).mono
        (Probe.mask_mono hJT fun r hr => by
          rw [temp_up, temp_smul]
          exact hMH.trans (mul_le_mul_of_nonneg_left (hp₂ r hr) hs))
    have hy1_JM : W.Has (Probe.mask (I := T) c.J 0 (up M)) (fun i w => (z i w).2.1.2) :=
      (World.has_tap.mpr ⟨hy1_ty, hy1_M⟩).mono (Probe.mask_le_tap hJT fun _ _ => by simpa using hM)
    have hy2_mask : W.Has (Probe.mask (I := T) c.J 0 (up M)) (fun i w => (z i w).2.2) := by
      have hs' := hy1_JM.sub hm2J
      exact hs'.congr (.of_forall fun _ => funext fun _ => by simp only [Pi.sub_apply]; abel)
    have hy2_ty : W.Typed c.J (fun i w => (z i w).2.2) :=
      hz.assigns.typed (.of_forall fun _ _ _ h => h.2.2 le_rfl)
    have hy2_M : W.At (up M) (fun i w => (z i w).2.2) :=
      (World.has_tap.mp (has_tap_of_mask_group hJT hy2_ty hy2_mask)).2
    have hunit_M : W.At (up M) (fun (_ : ι) (_ : W.Ω) => ()) :=
      hAtX.map (fun _ _ => ())
    exact (hAtX.pair ((hunit_M.pair hy1_M).pair hy2_M)).congr
      (.of_forall fun _ => funext fun _ => rfl)

/-! ### 7.3 · Backlink gate deficit and convolution on the tree (`lem:C1-convolution`) -/

/-- One-gate backlink deficit inequality (`spectral-main.tex` L9461–9472):
replacing two arbitrary independent child outputs `fL, fR` (with independent background readings
`BL, BR`) by fresh vectors via `Read.cost_decouple` and invoking `Segre.Saturated` gives
`Δ_out(u; BL ⊔ BR) ≤ u * a.ω * log |F| * (20 * a.η * N + √(2 * N)) + Δ_L(3u; BL) + Δ_R(3u; BR)`. -/
theorem backlink_gate_deficit {ι : Type} {u : Ultrafilter ι} {L : Series u}
    (sat : Segre.Saturated L) (a : OAI.NumberTheory.Beal.Angle) (N : ℕ)
    (F : Type) [Field F] [Finite F]
    {XL XR : Type} [Finite XL] [Nonempty XL] [Finite XR] [Nonempty XR]
    {EL : Env XL} {ER : Env XR}
    (fL : XL → Fin N → F) (hfL : EL.Typed a.left fL)
    (fR : XR → Fin N → F) (hfR : ER.Typed a.right fR)
    (BL : Read L (fun _ => EL)) (BR : Read L (fun _ => ER))
    {h : ℝ} (hh : 0 ≤ h) :
    let R_out : Read L (fun _ => EL.prod ER) :=
      Finset.univ.sup fun k : Fin (2 * N) =>
        (Probe.mask (I := a.all) a.mid 0 (up h)).read (fun _ z => TruncPoly.padConv N (fL z.1) (fR z.2) k)
    let TL : Read L (fun _ => EL) := Read.tap (up (3 * h)) (fun _ => fL)
    let TR : Read L (fun _ => ER) := Read.tap (up (3 * h)) (fun _ => fR)
    let cap_out : ℝ := 2 * (N : ℝ) * h * a.ω * Real.log (Nat.card F)
    let cap_ch : ℝ := 3 * h * a.ω * (N : ℝ) * Real.log (Nat.card F)
    Asymptotic.const u cap_out -
        ((R_out ⊔ (BL.left (fun _ => ER) ⊔ BR.right (fun _ => EL))).cost -
          (BL.left (fun _ => ER) ⊔ BR.right (fun _ => EL)).cost) ≤
      Asymptotic.const u (h * a.ω * Real.log (Nat.card F) * (20 * a.η * (N : ℝ) + √(2 * (N : ℝ)))) +
        (Asymptotic.const u cap_ch - ((TL ⊔ BL).cost - BL.cost)) +
        (Asymptotic.const u cap_ch - ((TR ⊔ BR).cost - BR.cost)) := by
  intro R_out TL TR cap_out cap_ch
  have hw2 : widen a (2 * h) ≤ 3 * h := by rw [widen]; nlinarith [a.small, hh]
  have hlogF : 0 ≤ Real.log (Nat.card F) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr Nat.card_pos)
  -- Step 1: Replace `fL` by a fresh `yL` on `AL := Env.atom a.left (Fin N → F)`.
  let AL : Env (Fin N → F) := Env.atom a.left (Fin N → F)
  let R_half : Read L (fun _ => ER.prod AL) :=
    Finset.univ.sup fun k : Fin (2 * N) =>
      (Probe.mask (I := a.all) a.mid 0 (up h)).read (fun _ z => TruncPoly.padConv N z.2 (fR z.1) k)
  let E_diffL : Read L (fun _ => EL.prod (ER.prod AL)) :=
    Read.tap (up (3 * h)) (fun _ z => fL z.1 - z.2.2)
  let R1 : Read L (fun _ => EL.prod (ER.prod AL)) :=
    ((R_out ⊔ (BL.left (fun _ => ER) ⊔ BR.right (fun _ => EL))).comap
      (fun _ z => (z.1, z.2.1))) ⊔ E_diffL
  have hloc_12 : (EL.prod (ER.prod AL)).Local (EL.prod ER) (fun z => (z.1, z.2.1)) :=
    fun _ _ _ h' => ⟨h'.1, h'.2.1⟩
  have hloc_21 : (EL.prod (ER.prod AL)).Local ER (fun z => z.2.1) :=
    fun _ _ _ h' => h'.2.1
  have hT1_le : (R_half ⊔ BR.left (fun _ => AL)).right (fun _ => EL) ≤ R1 := by
    refine Read.le_iff.mpr fun W z hz => ?_
    have hha := hz.assigns
    have hloc_snd : (EL.prod (ER.prod AL)).Local (ER.prod AL) Prod.snd := Env.local_snd
    have hbase := (World.sees_sup.mp hz).1
    have hdiff := (World.sees_sup.mp hz).2
    have hbase' := ((World.sees_comap (.of_forall fun _ => hloc_12)).mp hbase).2
    have hRout := (World.sees_sup.mp hbase').1
    have hBR := (World.sees_sup.mp (World.sees_sup.mp hbase').2).2
    have hBR' := ((World.sees_comap (.of_forall fun _ => Env.local_snd)).mp hBR).2
    have hdiff_at : W.At (up (3 * h)) (fun i w => fL (z i w).1 - (z i w).2.2) :=
      (World.sees_tap.mp hdiff).2
    have hdiff_ty : W.Typed a.left (fun i w => fL (z i w).1 - (z i w).2.2) :=
      hha.typed (f := fun _ y => fL y.1 - y.2.2)
        (.of_forall fun _ x y hxy => by dsimp only; rw [hfL hxy.1, hxy.2.2 le_rfl])
    have hfR_ty : W.Typed a.right (fun i w => fR (z i w).2.1) :=
      hha.typed (f := fun _ y => fR y.2.1) (.of_forall fun _ x y hxy => hfR hxy.2.1)
    have hSL : Width.Side W a false (2 * h) (fun i w => fL (z i w).1 - (z i w).2.2) :=
      ⟨by linarith, hdiff_ty, hdiff_at.cool (by simpa using hw2)⟩
    have hSR : Width.Side W a true 0 (fun i w => fR (z i w).2.1) :=
      ⟨le_rfl, hfR_ty, by simpa using hha.zero.map (fun _ y => fR y.2.1)⟩
    refine (World.sees_comap (.of_forall fun _ => hloc_snd)).mpr
      ⟨hha, World.sees_sup.mpr ⟨World.sees_finset_sup.mpr ⟨hha.map (.of_forall fun _ => hloc_snd), fun k _ => ?_⟩,
        (World.sees_comap (.of_forall fun _ => Env.local_fst)).mpr
          ⟨hha.map (.of_forall fun _ => hloc_snd), hBR'⟩⟩⟩
    have hty_half : (ER.prod AL).Typed a.all (fun y => TruncPoly.padConv N y.2 (fR y.1) k) :=
      fun x y hxy => by
        dsimp; rw [hxy.2 a.left_le, (hfR.mono a.right_le) hxy.1]
    have hty_out : (EL.prod ER).Typed a.all (fun y => TruncPoly.padConv N (fL y.1) (fR y.2) k) :=
      fun x y hxy => by
        dsimp; rw [(hfL.mono a.left_le) hxy.1, (hfR.mono a.right_le) hxy.2]
    rw [World.sees_read (.of_forall fun _ => hty_half)]
    refine ⟨hha.map (.of_forall fun _ => hloc_snd), ?_⟩
    have hk_out : W.Has (Probe.mask (I := a.all) a.mid 0 (up h))
        (fun i w => TruncPoly.padConv N (fL (z i w).1) (fR (z i w).2.1) k) :=
      ((World.sees_read (.of_forall fun _ => hty_out)).mp
        ((World.sees_finset_sup.mp hRout).2 k (Finset.mem_univ k))).2
    have hk_diff : W.Has (Probe.mask (I := a.all) a.mid 0 (up h))
        (fun i w => TruncPoly.padConv N (fL (z i w).1 - (z i w).2.2) (fR (z i w).2.1) k) :=
      hSL.combine hSR (h := h) (by linarith) (fun _ d r => TruncPoly.padConv N d r k)
    exact (hk_out.sub hk_diff).congr (.of_forall fun _ => funext fun _ => by
      simp only [Pi.sub_apply, TruncPoly.padConv_sub_left]; abel)
  let D1 : Read L (fun _ => ER.prod AL) := Read.tap (up (3 * h)) (fun _ z => z.2)
  have hS1_le : (TL ⊔ BL).left (fun _ => ER.prod AL) ≤ R1 ⊔ D1.right (fun _ => EL) := by
    refine Read.le_iff.mpr fun W z hz => ?_
    have hha := hz.assigns
    have hR1 := (World.sees_sup.mp hz).1
    have hD1 := (World.sees_sup.mp hz).2
    have hbase := ((World.sees_comap (.of_forall fun _ => hloc_12)).mp
      (World.sees_sup.mp hR1).1).2
    have hBL := ((World.sees_comap (.of_forall fun _ => Env.local_fst)).mp
      (World.sees_sup.mp (World.sees_sup.mp hbase).2).1).2
    have hdiff_at := (World.sees_tap.mp (World.sees_sup.mp hR1).2).2
    have hyL_at := (World.sees_tap.mp
      ((World.sees_comap (.of_forall fun _ => Env.local_snd)).mp hD1).2).2
    have hfL_at : W.At (up (3 * h)) (fun i w => fL (z i w).1) :=
      (hdiff_at.map₂ hyL_at (fun _ d y => d + y)).congr
        (.of_forall fun _ => funext fun _ => by simp)
    exact (World.sees_comap (.of_forall fun _ => Env.local_fst)).mpr
      ⟨hha, World.sees_sup.mpr ⟨World.sees_tap.mpr ⟨hha.map (.of_forall fun _ => Env.local_fst), hfL_at⟩, hBL⟩⟩
  have hdec1 := Read.cost_decouple hT1_le D1 hS1_le
  -- Upper bound `R1.cost` via `E_diffL.UB ⊥ (const cap_ch)` and dropping the unused `AL` factor.
  have hEdiff1_ub : E_diffL.UB ⊥ (Asymptotic.const u cap_ch) := by
    have hty : (EL.prod (ER.prod AL)).Typed a.left (fun z => fL z.1 - z.2.2) :=
      fun _ _ hxy => by dsimp; rw [hfL hxy.1, hxy.2.2 le_rfl]
    have hub := Read.tap_ub (L := L) (up (3 * h)) 0 (.of_forall fun _ => hty)
    rw [Read.tap_zero] at hub
    refine hub.weaken ?_
    have hnc : (Set.range (fun z : XL × (XR × (Fin N → F)) => fL z.1 - z.2.2)).ncard ≤
        (Nat.card F) ^ N := by
      calc (Set.range _).ncard ≤ Nat.card (Fin N → F) := by
            rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = (Nat.card F) ^ N := by rw [Nat.card_fun, Nat.card_fin]
    have hpos : (0 : ℝ) < (Set.range (fun z : XL × (XR × (Fin N → F)) => fL z.1 - z.2.2)).ncard := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty _)
    have hlog : Real.log (Set.range (fun z : XL × (XR × (Fin N → F)) => fL z.1 - z.2.2)).ncard ≤
        (N : ℝ) * Real.log (Nat.card F) := by
      calc Real.log _ ≤ Real.log ((Nat.card F : ℝ) ^ N) :=
            Real.log_le_log hpos (by exact_mod_cast hnc)
        _ = (N : ℝ) * Real.log (Nat.card F) := Real.log_pow _ _
    have hw : a.left.width (fun r => max (temp r (up (3 * h)) - temp r 0) 0) = 3 * h * a.ω := by
      have h1 : ∀ r ∈ a.left, max (temp r (up (3 * h)) - temp r 0) 0 = 3 * h := fun r _ => by
        rw [temp_up, temp_zero, sub_zero, max_eq_left (by linarith)]
      rw [a.left.width_congr h1, a.left.width_const, a.mass_left, mul_comm]
    rw [Asymptotic.mk_const, Asymptotic.const_le, hw]
    have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 3 * h * a.ω by nlinarith [a.omega_pos, hh])
    linarith
  have hbase1_cost :
      (((R_out ⊔ (BL.left (fun _ => ER) ⊔ BR.right (fun _ => EL))).comap
        (fun _ (z : XL × (XR × (Fin N → F))) => (z.1, z.2.1))) :
        Read L (fun _ => EL.prod (ER.prod AL))).cost =
      (R_out ⊔ (BL.left (fun _ => ER) ⊔ BR.right (fun _ => EL))).cost := by
    let φ : XL × (XR × (Fin N → F)) ≃ (XL × XR) × (Fin N → F) := ShadowChain.assocL
    have hiso : (EL.prod (ER.prod AL)).IsIso ((EL.prod ER).prod AL) φ :=
      ShadowChain.assocL_isIso EL ER AL
    have hc := Read.cost_comap (.of_forall fun _ => hiso)
      ((R_out ⊔ (BL.left (fun _ => ER) ⊔ BR.right (fun _ => EL))).left (fun _ => AL))
    rw [Read.comap_comap (.of_forall fun _ => Env.local_fst)
        (.of_forall fun _ => fun I x y hxy => (hiso I x y).mp hxy),
      Read.cost_left] at hc
    exact hc
  have hstep1 : (TL ⊔ BL).cost + (R_half ⊔ BR.left (fun _ => AL)).cost ≤
      (R_out ⊔ (BL.left (fun _ => ER) ⊔ BR.right (fun _ => EL))).cost + Asymptotic.const u cap_ch := by
    refine hdec1.trans ?_
    have hub := (hEdiff1_ub.sup_left
      ((R_out ⊔ (BL.left (fun _ => ER) ⊔ BR.right (fun _ => EL))).comap
        (fun _ (z : XL × (XR × (Fin N → F))) => (z.1, z.2.1)))).cost
    rw [sup_bot_eq, hbase1_cost] at hub
    exact hub
  -- Step 2: Replace `fR` by a fresh `yR` on `AR := Env.atom a.right (Fin N → F)`.
  let AR : Env (Fin N → F) := Env.atom a.right (Fin N → F)
  let R_fresh : Read L (fun _ => AL.prod AR) :=
    Finset.univ.sup fun k : Fin (2 * N) =>
      (Probe.mask (I := a.all) a.mid 0 (up h)).read (fun _ z => TruncPoly.padConv N z.1 z.2 k)
  let E_diffR : Read L (fun _ => ER.prod (AL.prod AR)) :=
    Read.tap (up (3 * h)) (fun _ z => fR z.1 - z.2.2)
  let R2 : Read L (fun _ => ER.prod (AL.prod AR)) :=
    ((R_half ⊔ BR.left (fun _ => AL)).comap (fun _ z => (z.1, z.2.1))) ⊔ E_diffR
  have hloc_12R : (ER.prod (AL.prod AR)).Local (ER.prod AL) (fun z => (z.1, z.2.1)) :=
    fun _ _ _ h' => ⟨h'.1, h'.2.1⟩
  have hT2_le : R_fresh.right (fun _ => ER) ≤ R2 := by
    refine Read.le_iff.mpr fun W z hz => ?_
    have hha := hz.assigns
    have hbase := ((World.sees_comap (.of_forall fun _ => hloc_12R)).mp
      (World.sees_sup.mp hz).1).2
    have hRhalf := (World.sees_sup.mp hbase).1
    have hdiff_at := (World.sees_tap.mp (World.sees_sup.mp hz).2).2
    have hdiff_ty : W.Typed a.right (fun i w => fR (z i w).1 - (z i w).2.2) :=
      hha.typed (f := fun _ y => fR y.1 - y.2.2)
        (.of_forall fun _ x y hxy => by dsimp only; rw [hfR hxy.1, hxy.2.2 le_rfl])
    have hyL_ty : W.Typed a.left (fun i w => (z i w).2.1) :=
      hha.typed (f := fun _ y => y.2.1) (.of_forall fun _ x y hxy => hxy.2.1 le_rfl)
    have hSL : Width.Side W a false 0 (fun i w => (z i w).2.1) :=
      ⟨le_rfl, hyL_ty, by simpa using hha.zero.map (fun _ y => y.2.1)⟩
    have hSR : Width.Side W a true (2 * h) (fun i w => fR (z i w).1 - (z i w).2.2) :=
      ⟨by linarith, hdiff_ty, hdiff_at.cool (by simpa using hw2)⟩
    refine (World.sees_comap (.of_forall fun _ => Env.local_snd)).mpr
      ⟨hha, World.sees_finset_sup.mpr ⟨hha.map (.of_forall fun _ => Env.local_snd), fun k _ => ?_⟩⟩
    have hty_fresh : (AL.prod AR).Typed a.all (fun y => TruncPoly.padConv N y.1 y.2 k) :=
      fun x y hxy => by dsimp; rw [hxy.1 a.left_le, hxy.2 a.right_le]
    have hty_half : (ER.prod AL).Typed a.all (fun y => TruncPoly.padConv N y.2 (fR y.1) k) :=
      fun x y hxy => by dsimp; rw [hxy.2 a.left_le, (hfR.mono a.right_le) hxy.1]
    rw [World.sees_read (.of_forall fun _ => hty_fresh)]
    refine ⟨hha.map (.of_forall fun _ => Env.local_snd), ?_⟩
    have hk_half : W.Has (Probe.mask (I := a.all) a.mid 0 (up h))
        (fun i w => TruncPoly.padConv N (z i w).2.1 (fR (z i w).1) k) :=
      ((World.sees_read (.of_forall fun _ => hty_half)).mp
        ((World.sees_finset_sup.mp hRhalf).2 k (Finset.mem_univ k))).2
    have hk_diff : W.Has (Probe.mask (I := a.all) a.mid 0 (up h))
        (fun i w => TruncPoly.padConv N (z i w).2.1 (fR (z i w).1 - (z i w).2.2) k) :=
      hSL.combine hSR (h := h) (by linarith) (fun _ l d => TruncPoly.padConv N l d k)
    exact (hk_half.sub hk_diff).congr (.of_forall fun _ => funext fun _ => by
      simp only [Pi.sub_apply, TruncPoly.padConv_sub_right]; abel)
  let D2 : Read L (fun _ => AL.prod AR) := Read.tap (up (3 * h)) (fun _ z => z.2)
  have hS2_le : (TR ⊔ BR).left (fun _ => AL.prod AR) ≤ R2 ⊔ D2.right (fun _ => ER) := by
    refine Read.le_iff.mpr fun W z hz => ?_
    have hha := hz.assigns
    have hR2 := (World.sees_sup.mp hz).1
    have hD2 := (World.sees_sup.mp hz).2
    have hbase := ((World.sees_comap (.of_forall fun _ => hloc_12R)).mp
      (World.sees_sup.mp hR2).1).2
    have hBR := ((World.sees_comap (.of_forall fun _ => Env.local_fst)).mp
      (World.sees_sup.mp hbase).2).2
    have hdiff_at := (World.sees_tap.mp (World.sees_sup.mp hR2).2).2
    have hyR_at := (World.sees_tap.mp
      ((World.sees_comap (.of_forall fun _ => Env.local_snd)).mp hD2).2).2
    have hfR_at : W.At (up (3 * h)) (fun i w => fR (z i w).1) :=
      (hdiff_at.map₂ hyR_at (fun _ d y => d + y)).congr
        (.of_forall fun _ => funext fun _ => by simp)
    exact (World.sees_comap (.of_forall fun _ => Env.local_fst)).mpr
      ⟨hha, World.sees_sup.mpr ⟨World.sees_tap.mpr ⟨hha.map (.of_forall fun _ => Env.local_fst), hfR_at⟩, hBR⟩⟩
  have hdec2 := Read.cost_decouple hT2_le D2 hS2_le
  have hEdiff2_ub : E_diffR.UB ⊥ (Asymptotic.const u cap_ch) := by
    have hty : (ER.prod (AL.prod AR)).Typed a.right (fun z => fR z.1 - z.2.2) :=
      fun _ _ hxy => by dsimp; rw [hfR hxy.1, hxy.2.2 le_rfl]
    have hub := Read.tap_ub (L := L) (up (3 * h)) 0 (.of_forall fun _ => hty)
    rw [Read.tap_zero] at hub
    refine hub.weaken ?_
    have hnc : (Set.range (fun z : XR × ((Fin N → F) × (Fin N → F)) => fR z.1 - z.2.2)).ncard ≤
        (Nat.card F) ^ N := by
      calc (Set.range _).ncard ≤ Nat.card (Fin N → F) := by
            rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = (Nat.card F) ^ N := by rw [Nat.card_fun, Nat.card_fin]
    have hpos : (0 : ℝ) < (Set.range (fun z : XR × ((Fin N → F) × (Fin N → F)) => fR z.1 - z.2.2)).ncard := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty _)
    have hlog : Real.log (Set.range (fun z : XR × ((Fin N → F) × (Fin N → F)) => fR z.1 - z.2.2)).ncard ≤
        (N : ℝ) * Real.log (Nat.card F) := by
      calc Real.log _ ≤ Real.log ((Nat.card F : ℝ) ^ N) :=
            Real.log_le_log hpos (by exact_mod_cast hnc)
        _ = (N : ℝ) * Real.log (Nat.card F) := Real.log_pow _ _
    have hw : a.right.width (fun r => max (temp r (up (3 * h)) - temp r 0) 0) = 3 * h * a.ω := by
      have h1 : ∀ r ∈ a.right, max (temp r (up (3 * h)) - temp r 0) 0 = 3 * h := fun r _ => by
        rw [temp_up, temp_zero, sub_zero, max_eq_left (by linarith)]
      rw [a.right.width_congr h1, a.right.width_const, a.mass_right, mul_comm]
    rw [Asymptotic.mk_const, Asymptotic.const_le, hw]
    have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 3 * h * a.ω by nlinarith [a.omega_pos, hh])
    linarith
  have hbase2_cost :
      (((R_half ⊔ BR.left (fun _ => AL)).comap
        (fun _ (z : XR × ((Fin N → F) × (Fin N → F))) => (z.1, z.2.1))) :
        Read L (fun _ => ER.prod (AL.prod AR))).cost =
      (R_half ⊔ BR.left (fun _ => AL)).cost := by
    let φ : XR × ((Fin N → F) × (Fin N → F)) ≃ (XR × (Fin N → F)) × (Fin N → F) := ShadowChain.assocL
    have hiso : (ER.prod (AL.prod AR)).IsIso ((ER.prod AL).prod AR) φ :=
      ShadowChain.assocL_isIso ER AL AR
    have hc := Read.cost_comap (.of_forall fun _ => hiso)
      ((R_half ⊔ BR.left (fun _ => AL)).left (fun _ => AR))
    rw [Read.comap_comap (.of_forall fun _ => Env.local_fst)
        (.of_forall fun _ => fun I x y hxy => (hiso I x y).mp hxy),
      Read.cost_left] at hc
    exact hc
  have hstep2 : (TR ⊔ BR).cost + R_fresh.cost ≤
      (R_half ⊔ BR.left (fun _ => AL)).cost + Asymptotic.const u cap_ch := by
    refine hdec2.trans ?_
    have hub := (hEdiff2_ub.sup_left
      ((R_half ⊔ BR.left (fun _ => AL)).comap
        (fun _ (z : XR × ((Fin N → F) × (Fin N → F))) => (z.1, z.2.1)))).cost
    rw [sup_bot_eq, hbase2_cost] at hub
    exact hub
  -- Step 3: Lower-bound `R_fresh.cost` using `sat : Segre.Saturated L`.
  let φ_seg : (Fin N → F) × (Fin N → F) ≃ (Bool × Fin N → F) :=
    { toFun := fun z b => cond b.1 (z.2 b.2) (z.1 b.2)
      invFun := fun f => (fun i => f (false, i), fun i => f (true, i))
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => funext fun ⟨b, i⟩ => by cases b <;> rfl }
  have hiso_seg : (AL.prod AR).IsIso (Segre.env a N F) φ_seg := by
    intro I x y
    constructor
    · intro ⟨hL, hR⟩ ⟨b, i⟩ hb
      cases b
      · exact congrFun (hL hb) i
      · exact congrFun (hR hb) i
    · intro h
      exact ⟨fun hL => funext fun i => h (false, i) hL,
             fun hR => funext fun i => h (true, i) hR⟩
  have hseg_le : (Segre.taps L a N F h).comap (fun _ => φ_seg) ≤ R_fresh := by
    refine Read.le_iff.mpr fun W z hz => ?_
    have hha := hz.assigns
    have hloc_seg : (AL.prod AR).Local (Segre.env a N F) φ_seg :=
      fun I x y hxy => (hiso_seg I x y).mp hxy
    refine (World.sees_comap (.of_forall fun _ => hloc_seg)).mpr ⟨hha, ?_⟩
    refine World.sees_finset_sup.mpr ⟨hha.map (.of_forall fun _ => hloc_seg), fun k _ => ?_⟩
    have hty_seg : (Segre.env a N F).Typed a.all (fun x => Segre.coeff x k) := Segre.typed _
    rw [World.sees_read (.of_forall fun _ => hty_seg)]
    refine ⟨hha.map (.of_forall fun _ => hloc_seg), ?_⟩
    let k' : Fin (2 * N) := ⟨k.val, by omega⟩
    have hty_fresh : (AL.prod AR).Typed a.all (fun y => TruncPoly.padConv N y.1 y.2 k') :=
      fun x y hxy => by dsimp; rw [hxy.1 a.left_le, hxy.2 a.right_le]
    have hk := ((World.sees_read (.of_forall fun _ => hty_fresh)).mp
      ((World.sees_finset_sup.mp hz).2 k' (Finset.mem_univ k'))).2
    exact hk
  have hfresh_lb :
      Asymptotic.const u (h * a.ω * Real.log (Nat.card F) *
        (2 * (N : ℝ) * (1 - 10 * a.η) - √(2 * (N : ℝ)))) ≤ R_fresh.cost := by
    refine (sat a N F h hh).trans ?_
    rw [← Read.cost_comap (.of_forall fun _ => hiso_seg)]
    exact Read.cost_mono hseg_le
  -- Step 4: Combine `hstep1`, `hstep2`, and `hfresh_lb`.
  have hprod_B : (BL.left (fun _ => ER) ⊔ BR.right (fun _ => EL)).cost = BL.cost + BR.cost :=
    Read.cost_prod BL BR
  rw [hprod_B]
  have hcomb : (TL ⊔ BL).cost + (TR ⊔ BR).cost + R_fresh.cost ≤
      (R_out ⊔ (BL.left (fun _ => ER) ⊔ BR.right (fun _ => EL))).cost +
        Asymptotic.const u cap_ch + Asymptotic.const u cap_ch := by
    refine le_of_add_le_add_right (a := (R_half ⊔ BR.left (fun _ => AL)).cost) ?_
    have h12 := add_le_add hstep1 hstep2
    have hlhs : (TL ⊔ BL).cost + (TR ⊔ BR).cost + R_fresh.cost +
        (R_half ⊔ BR.left (fun _ => AL)).cost =
        ((TL ⊔ BL).cost + (R_half ⊔ BR.left (fun _ => AL)).cost) +
          ((TR ⊔ BR).cost + R_fresh.cost) := by abel
    have hrhs : ((R_out ⊔ (BL.left (fun _ => ER) ⊔ BR.right (fun _ => EL))).cost +
          Asymptotic.const u cap_ch) +
        ((R_half ⊔ BR.left (fun _ => AL)).cost + Asymptotic.const u cap_ch) =
        (R_out ⊔ (BL.left (fun _ => ER) ⊔ BR.right (fun _ => EL))).cost +
          Asymptotic.const u cap_ch + Asymptotic.const u cap_ch +
          (R_half ⊔ BR.left (fun _ => AL)).cost := by abel
    rw [hlhs, ← hrhs]
    exact h12
  have hcap_diff :
      cap_out - h * a.ω * Real.log (Nat.card F) * (2 * (N : ℝ) * (1 - 10 * a.η) - √(2 * (N : ℝ))) =
        h * a.ω * Real.log (Nat.card F) * (20 * a.η * (N : ℝ) + √(2 * (N : ℝ))) := by
    dsimp only [cap_out]; ring
  -- Rearrange linear inequalities in the ordered additive group `Asymptotic u`.
  have hkey : Asymptotic.const u cap_out +
        ((TL ⊔ BL).cost - BL.cost) + ((TR ⊔ BR).cost - BR.cost) ≤
      ((R_out ⊔ (BL.left (fun _ => ER) ⊔ BR.right (fun _ => EL))).cost - (BL.cost + BR.cost)) +
        Asymptotic.const u (h * a.ω * Real.log (Nat.card F) *
          (20 * a.η * (N : ℝ) + √(2 * (N : ℝ)))) +
        Asymptotic.const u cap_ch + Asymptotic.const u cap_ch := by
    have h1 := add_le_add hcomb hfresh_lb
    have hcap_eq : Asymptotic.const u cap_out =
        Asymptotic.const u (h * a.ω * Real.log (Nat.card F) *
          (2 * (N : ℝ) * (1 - 10 * a.η) - √(2 * (N : ℝ)))) +
        Asymptotic.const u (h * a.ω * Real.log (Nat.card F) *
          (20 * a.η * (N : ℝ) + √(2 * (N : ℝ)))) := by
      rw [← map_add]; congr 1; linarith [hcap_diff]
    refine le_of_add_le_add_right (a := R_fresh.cost + (BL.cost + BR.cost)) ?_
    calc Asymptotic.const u cap_out + ((TL ⊔ BL).cost - BL.cost) + ((TR ⊔ BR).cost - BR.cost) +
            (R_fresh.cost + (BL.cost + BR.cost))
        = ((TL ⊔ BL).cost + (TR ⊔ BR).cost + R_fresh.cost) + Asymptotic.const u cap_out := by abel
      _ = ((TL ⊔ BL).cost + (TR ⊔ BR).cost + R_fresh.cost) +
            Asymptotic.const u (h * a.ω * Real.log (Nat.card F) *
              (2 * (N : ℝ) * (1 - 10 * a.η) - √(2 * (N : ℝ)))) +
            Asymptotic.const u (h * a.ω * Real.log (Nat.card F) *
              (20 * a.η * (N : ℝ) + √(2 * (N : ℝ)))) := by rw [hcap_eq]; abel
      _ ≤ ((R_out ⊔ (BL.left (fun _ => ER) ⊔ BR.right (fun _ => EL))).cost +
              Asymptotic.const u cap_ch + Asymptotic.const u cap_ch + R_fresh.cost) +
            Asymptotic.const u (h * a.ω * Real.log (Nat.card F) *
              (20 * a.η * (N : ℝ) + √(2 * (N : ℝ)))) := add_le_add h1 le_rfl
      _ = ((R_out ⊔ (BL.left (fun _ => ER) ⊔ BR.right (fun _ => EL))).cost - (BL.cost + BR.cost)) +
            Asymptotic.const u (h * a.ω * Real.log (Nat.card F) *
              (20 * a.η * (N : ℝ) + √(2 * (N : ℝ)))) +
            Asymptotic.const u cap_ch + Asymptotic.const u cap_ch +
            (R_fresh.cost + (BL.cost + BR.cost)) := by abel
  have hsub_le : ∀ x y z : Asymptotic u, x + y ≤ z → x ≤ z - y := fun _ _ _ h =>
    le_sub_iff_add_le.mpr h
  refine le_of_add_le_add_right
    (a := ((R_out ⊔ (BL.left (fun _ => ER) ⊔ BR.right (fun _ => EL))).cost - (BL.cost + BR.cost)) +
          ((TL ⊔ BL).cost - BL.cost) + ((TR ⊔ BR).cost - BR.cost)) ?_
  calc Asymptotic.const u cap_out -
          ((R_out ⊔ (BL.left (fun _ => ER) ⊔ BR.right (fun _ => EL))).cost - (BL.cost + BR.cost)) +
          (((R_out ⊔ (BL.left (fun _ => ER) ⊔ BR.right (fun _ => EL))).cost - (BL.cost + BR.cost)) +
            ((TL ⊔ BL).cost - BL.cost) + ((TR ⊔ BR).cost - BR.cost))
      = Asymptotic.const u cap_out + ((TL ⊔ BL).cost - BL.cost) + ((TR ⊔ BR).cost - BR.cost) := by abel
    _ ≤ ((R_out ⊔ (BL.left (fun _ => ER) ⊔ BR.right (fun _ => EL))).cost - (BL.cost + BR.cost)) +
          Asymptotic.const u (h * a.ω * Real.log (Nat.card F) *
            (20 * a.η * (N : ℝ) + √(2 * (N : ℝ)))) +
          Asymptotic.const u cap_ch + Asymptotic.const u cap_ch := hkey
    _ = Asymptotic.const u (h * a.ω * Real.log (Nat.card F) *
            (20 * a.η * (N : ℝ) + √(2 * (N : ℝ)))) +
          (Asymptotic.const u cap_ch - ((TL ⊔ BL).cost - BL.cost)) +
          (Asymptotic.const u cap_ch - ((TR ⊔ BR).cost - BR.cost)) +
          (((R_out ⊔ (BL.left (fun _ => ER) ⊔ BR.right (fun _ => EL))).cost - (BL.cost + BR.cost)) +
            ((TL ⊔ BL).cost - BL.cost) + ((TR ⊔ BR).cost - BR.cost)) := by abel

/-- Recursive product type of leaf vectors on a `GateTree` (so internal nodes are direct products
`convTreeType tl (K/2) F × convTreeType tr (K/2) F`). -/
def convTreeType : GateTree → ℕ → Type → Type
  | .leaf, K, F => Fin K → F
  | .node l r, K, F => convTreeType l (K / 2) F × convTreeType r (K / 2) F

instance convTreeType_finite (t : GateTree) (K : ℕ) (F : Type) [Finite F] :
    Finite (convTreeType t K F) := by
  induction t generalizing K with
  | leaf => dsimp [convTreeType]; infer_instance
  | node l r ihl ihr =>
    dsimp [convTreeType]
    have := ihl (K / 2); have := ihr (K / 2); infer_instance

instance convTreeType_nonempty (t : GateTree) (K : ℕ) (F : Type) [Nonempty F] :
    Nonempty (convTreeType t K F) := by
  induction t generalizing K with
  | leaf => dsimp [convTreeType]; infer_instance
  | node l r ihl ihr =>
    dsimp [convTreeType]
    have := ihl (K / 2); have := ihr (K / 2); infer_instance

/-- Recursive product environment matching `convTreeType`. -/
def convTreeEnv {t : GateTree} {η : ℝ} {sec : Sector} :
    TreeAngle t η sec → (K : ℕ) → (F : Type) → Env (convTreeType t K F)
  | .leaf _ _ sec _ _, K, F => Env.atom sec (Fin K → F)
  | .node _ _ tl tr _, K, F => (convTreeEnv tl (K / 2) F).prod (convTreeEnv tr (K / 2) F)

/-- Flat `Env.pi` leaf-vector environment for `lem:C1-convolution`. -/
abbrev convBaseEnv {t : GateTree} {η : ℝ} {sec : Sector} (ta : TreeAngle t η sec)
    (K : ℕ) (F : Type) : Env (∀ p : LeafPath t, Fin (K / 2 ^ p.depth) → F) :=
  Env.pi fun p => Env.atom (ta.leafSec p) (Fin (K / 2 ^ p.depth) → F)

/-- Extract the leaf vector at path `p` from `convTreeType t K F`. -/
def convTreeLeaf : {t : GateTree} → {K : ℕ} → {F : Type} →
    convTreeType t K F → (p : LeafPath t) → Fin (K / 2 ^ p.depth) → F
  | .leaf, _, _, x, .here => fun i => x ⟨i.val, by simpa [LeafPath.depth] using i.isLt⟩
  | .node _ _, K, _, x, .left lp =>
      fun i => convTreeLeaf x.1 lp ⟨i.val, by
        have hdiv : (K / 2) / 2 ^ lp.depth = K / 2 ^ (lp.depth + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ']
        simpa [LeafPath.depth, hdiv] using i.isLt⟩
  | .node _ _, K, _, x, .right rp =>
      fun i => convTreeLeaf x.2 rp ⟨i.val, by
        have hdiv : (K / 2) / 2 ^ rp.depth = K / 2 ^ (rp.depth + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ']
        simpa [LeafPath.depth, hdiv] using i.isLt⟩

/-- Inverse: assemble leaf vectors `(∀ p, Fin (K / 2 ^ p.depth) → F)` into `convTreeType t K F`. -/
def convTreeAssemble : {t : GateTree} → {K : ℕ} → {F : Type} →
    (∀ p : LeafPath t, Fin (K / 2 ^ p.depth) → F) → convTreeType t K F
  | .leaf, _, _, f => fun i => f .here ⟨i.val, by simp [LeafPath.depth]⟩
  | .node _ _, K, _, f =>
      (convTreeAssemble (fun lp i => f (.left lp) ⟨i.val, by
        have hdiv : (K / 2) / 2 ^ lp.depth = K / 2 ^ (lp.depth + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ']
        simp [LeafPath.depth, ← hdiv]⟩),
       convTreeAssemble (fun rp i => f (.right rp) ⟨i.val, by
        have hdiv : (K / 2) / 2 ^ rp.depth = K / 2 ^ (rp.depth + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ']
        simp [LeafPath.depth, ← hdiv]⟩))

/-- Equivalence between flat leaf vectors and `convTreeType t K F`. -/
def convTreeEquiv (t : GateTree) (K : ℕ) (F : Type) :
    (∀ p : LeafPath t, Fin (K / 2 ^ p.depth) → F) ≃ convTreeType t K F where
  toFun := convTreeAssemble
  invFun := convTreeLeaf
  left_inv f := by
    induction t generalizing K with
    | leaf => funext p i; cases p; rfl
    | node l r ihl ihr =>
      funext p i
      cases p with
      | left lp =>
        dsimp [convTreeLeaf, convTreeAssemble]
        let fL : (p : LeafPath l) → Fin ((K / 2) / 2 ^ p.depth) → F :=
          fun p j => f (.left p) ⟨j.val, by
            have hdiv : (K / 2) / 2 ^ p.depth = K / 2 ^ (p.depth + 1) := by
              rw [Nat.div_div_eq_div_mul, pow_succ']
            simp [LeafPath.depth, ← hdiv]⟩
        exact congrFun (congrFun (ihl (K / 2) fL) lp) _
      | right rp =>
        dsimp [convTreeLeaf, convTreeAssemble]
        let fR : (p : LeafPath r) → Fin ((K / 2) / 2 ^ p.depth) → F :=
          fun p j => f (.right p) ⟨j.val, by
            have hdiv : (K / 2) / 2 ^ p.depth = K / 2 ^ (p.depth + 1) := by
              rw [Nat.div_div_eq_div_mul, pow_succ']
            simp [LeafPath.depth, ← hdiv]⟩
        exact congrFun (congrFun (ihr (K / 2) fR) rp) _
  right_inv x := by
    induction t generalizing K with
    | leaf => funext i; rfl
    | node l r ihl ihr =>
      cases x with | mk xl xr =>
      dsimp [convTreeAssemble, convTreeLeaf]
      exact Prod.ext (ihl (K / 2) xl) (ihr (K / 2) xr)

theorem convTreeEquiv_isIso {t : GateTree} {η : ℝ} {sec : Sector}
    (ta : TreeAngle t η sec) (K : ℕ) (F : Type) :
    (convBaseEnv ta K F).IsIso (convTreeEnv ta K F) (convTreeEquiv t K F) := by
  induction ta generalizing K with
  | leaf _ _ sec _ _ =>
    intro I x y
    constructor
    · intro h hsec
      funext i
      exact congrFun (h .here hsec) ⟨i.val, by simp [LeafPath.depth]⟩
    · intro h p hsec
      cases p
      funext i
      exact congrFun (h hsec) ⟨i.val, by have hi := i.isLt; simp [LeafPath.depth] at hi; exact hi⟩
  | node a _ tl tr _ ihl ihr =>
    intro I x y
    let xL : ∀ lp : LeafPath _, Fin ((K / 2) / 2 ^ lp.depth) → F :=
      fun lp i => x (.left lp) ⟨i.val, by
        have hdiv : (K / 2) / 2 ^ lp.depth = K / 2 ^ (lp.depth + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ']
        simp [LeafPath.depth, ← hdiv]⟩
    let yL : ∀ lp : LeafPath _, Fin ((K / 2) / 2 ^ lp.depth) → F :=
      fun lp i => y (.left lp) ⟨i.val, by
        have hdiv : (K / 2) / 2 ^ lp.depth = K / 2 ^ (lp.depth + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ']
        simp [LeafPath.depth, ← hdiv]⟩
    let xR : ∀ rp : LeafPath _, Fin ((K / 2) / 2 ^ rp.depth) → F :=
      fun rp i => x (.right rp) ⟨i.val, by
        have hdiv : (K / 2) / 2 ^ rp.depth = K / 2 ^ (rp.depth + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ']
        simp [LeafPath.depth, ← hdiv]⟩
    let yR : ∀ rp : LeafPath _, Fin ((K / 2) / 2 ^ rp.depth) → F :=
      fun rp i => y (.right rp) ⟨i.val, by
        have hdiv : (K / 2) / 2 ^ rp.depth = K / 2 ^ (rp.depth + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ']
        simp [LeafPath.depth, ← hdiv]⟩
    constructor
    · intro h
      refine ⟨(ihl (K / 2) I xL yL).mp fun lp hsec => ?_,
              (ihr (K / 2) I xR yR).mp fun rp hsec => ?_⟩
      · funext i; exact congrFun (h (.left lp) hsec) _
      · funext i; exact congrFun (h (.right rp) hsec) _
    · rintro ⟨hL, hR⟩ p hsec
      cases p with
      | left lp =>
        have h1 := (ihl (K / 2) I xL yL).mpr hL lp hsec
        funext i
        exact congrFun h1 ⟨i.val, by
          have hdiv : (K / 2) / 2 ^ lp.depth = K / 2 ^ (lp.depth + 1) := by
            rw [Nat.div_div_eq_div_mul, pow_succ']
          simpa [LeafPath.depth, hdiv] using i.isLt⟩
      | right rp =>
        have h1 := (ihr (K / 2) I xR yR).mpr hR rp hsec
        funext i
        exact congrFun h1 ⟨i.val, by
          have hdiv : (K / 2) / 2 ^ rp.depth = K / 2 ^ (rp.depth + 1) := by
            rw [Nat.div_div_eq_div_mul, pow_succ']
          simpa [LeafPath.depth, hdiv] using i.isLt⟩

/-- Inductive witness for a padded finite-field convolution tree with independent subtree shadow
chains (`lem:C1-convolution`). -/
inductive IsConvShadow (F : Type) [Field F] [Finite F] :
    {t : GateTree} → {η : ℝ} → {sec : Sector} → (ta : TreeAngle t η sec) →
    (K : ℕ) → (H : ℝ) →
    {Aux : Type} → [Finite Aux] → [Nonempty Aux] → {auxEnv : Env Aux} →
    ShadowChain (convTreeEnv ta K F) Aux auxEnv →
    (convTreeType t K F × Aux → Fin K → F) → Prop where
  | leaf {η : ℝ} {sec : Sector} (ta : TreeAngle .leaf η sec) (K : ℕ) (H : ℝ) :
      IsConvShadow F ta K H ShadowChain.nil (fun z => z.1)
  | node {l r : GateTree} {η : ℝ} (a : OAI.NumberTheory.Beal.Angle) (hη : a.η = η)
      {tl : TreeAngle l η a.left} {tr : TreeAngle r η a.right} (hall : a.all = TreeAngle.allSec)
      (K : ℕ) (heven : 2 * (K / 2) = K) (H : ℝ)
      {AuxL AuxR AuxT Aux : Type}
      [Finite AuxL] [Nonempty AuxL] [Finite AuxR] [Nonempty AuxR]
      [Finite AuxT] [Nonempty AuxT] [Finite Aux] [Nonempty Aux]
      {auxEnvL : Env AuxL} {auxEnvR : Env AuxR} {auxEnvT : Env AuxT} {auxEnv : Env Aux}
      {chL : ShadowChain (convTreeEnv tl (K / 2) F) AuxL auxEnvL}
      {chR : ShadowChain (convTreeEnv tr (K / 2) F) AuxR auxEnvR}
      {chT : ShadowChain ((convTreeEnv tl (K / 2) F |>.prod auxEnvL).prod
        (convTreeEnv tr (K / 2) F |>.prod auxEnvR)) AuxT auxEnvT}
      {ch : ShadowChain (convTreeEnv (.node a hη tl tr hall) K F) Aux auxEnv}
      {outL : convTreeType l (K / 2) F × AuxL → Fin (K / 2) → F}
      {outR : convTreeType r (K / 2) F × AuxR → Fin (K / 2) → F}
      {out : convTreeType (.node l r) K F × Aux → Fin K → F}
      (sl : IsConvShadow F tl (K / 2) (3 * H) chL outL)
      (sr : IsConvShadow F tr (K / 2) (3 * H) chR outR)
      (e : Aux ≃ (AuxL × AuxR) × AuxT)
      (hiso : auxEnv.IsIso ((auxEnvL.prod auxEnvR).prod auxEnvT) e)
      (herr : ch.err = chL.err + chR.err + chT.err)
      (hout_typed : ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnv).Typed a.mid out)
      (hread : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) (s : ℝ),
        ch.read L s =
          (((chL.read L s).left (fun _ => (convTreeEnv tr (K / 2) F).prod auxEnvR) ⊔
            (chR.read L s).right (fun _ => (convTreeEnv tl (K / 2) F).prod auxEnvL)).left (fun _ => auxEnvT) ⊔
            chT.read L s).comap
              (fun _ z => (((z.1.1, (e z.2).1.1), (z.1.2, (e z.2).1.2)), (e z.2).2)))
      (hmask : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
        ∀ (W : World L) (z : W.Val (fun _ => convTreeType (.node l r) K F × Aux)),
          W.Sees (ch.read L s) z →
          ∀ k : Fin K,
            W.Has (Probe.mask (I := a.all) a.mid 0 (up (s * H)))
              (fun i w => TruncPoly.padConv (K / 2)
                (outL ((z i w).1.1, (e (z i w).2).1.1))
                (outR ((z i w).1.2, (e (z i w).2).1.2)) ⟨k.val, by omega⟩ -
                out (z i w) k)) :
      IsConvShadow F (.node a hη tl tr hall) K H ch out

namespace IsConvShadow

lemma out_typed {F : Type} [Field F] [Finite F]
    {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {K : ℕ} {H : ℝ} {Aux : Type} [Finite Aux] [Nonempty Aux] {auxEnv : Env Aux}
    {ch : ShadowChain (convTreeEnv ta K F) Aux auxEnv}
    {out : convTreeType t K F × Aux → Fin K → F}
    (hc : IsConvShadow F ta K H ch out) :
    ((convTreeEnv ta K F).prod auxEnv).Typed sec out := by
  cases hc with
  | leaf ta K H =>
    cases ta
    intro _ _ h; exact h.1 le_rfl
  | node _ _ _ _ _ _ _ _ _ _ _ hout_typed _ _ => exact hout_typed

/-- Every `IsConvShadow` induces a `TreeEval` in `TruncPoly F K_tot` (for any `K ≤ K_tot`). -/
theorem treeEval {F : Type} [Field F] [Finite F]
    {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {K : ℕ} {H : ℝ} {Aux : Type} [Finite Aux] [Nonempty Aux] {auxEnv : Env Aux}
    {ch : ShadowChain (convTreeEnv ta K F) Aux auxEnv}
    {out : convTreeType t K F × Aux → Fin K → F}
    (hc : IsConvShadow F ta K H ch out)
    {K_tot : ℕ} (hK : K ≤ K_tot)
    {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ} (hs : 0 ≤ s)
    (W : World L) (z : W.Val (fun _ => convTreeType t K F × Aux))
    (hz : W.Sees (ch.read L s) z) :
    TreeEval W ta (s * H)
      (fun p i w => TruncPoly.embedVec (le_trans (Nat.div_le_self K _) hK)
        (convTreeLeaf (z i w).1 p))
      (fun i w => TruncPoly.embedVec hK (out (z i w))) := by
  induction hc generalizing s with
  | leaf ta K H =>
    cases ta
    refine ⟨World.has_tap.mpr ⟨hz.assigns.typed (f := fun _ y => TruncPoly.embedVec hK y.1)
        (.of_forall fun _ _ _ h => by dsimp only; rw [h.1 le_rfl]),
        hz.assigns.zero.map (fun _ y => TruncPoly.embedVec hK y.1)⟩, ?_⟩
    have hzero : (fun i w => TruncPoly.embedVec (le_trans (Nat.div_le_self K _) hK)
          (convTreeLeaf (z i w).1 .here) - TruncPoly.embedVec hK (z i w).1) = 0 := by
      funext i w; apply sub_eq_zero.mpr; ext k
      have h1 : (TruncPoly.embedVec (le_trans (Nat.div_le_self K _) hK)
          (convTreeLeaf (z i w).1 .here)).coeff k =
          if hk : k.val < K / 2 ^ LeafPath.here.depth then
            convTreeLeaf (z i w).1 .here ⟨k.val, hk⟩ else 0 :=
        TruncPoly.embedVec_coeff _ _ _
      have h2 : (TruncPoly.embedVec hK ((z i w).1 : Fin K → F)).coeff k =
          if hk : k.val < K then ((z i w).1 : Fin K → F) ⟨k.val, hk⟩ else 0 :=
        TruncPoly.embedVec_coeff _ _ _
      change (TruncPoly.embedVec (le_trans (Nat.div_le_self K _) hK)
          (convTreeLeaf (z i w).1 .here)).coeff k =
        (TruncPoly.embedVec hK ((z i w).1 : Fin K → F)).coeff k
      rw [h1, h2]
      have hdiv : K / 2 ^ LeafPath.here.depth = K := by simp [LeafPath.depth]
      by_cases hk : k.val < K
      · rw [dite_eq_left (by omega : k.val < K / 2 ^ LeafPath.here.depth), dite_eq_left hk]; rfl
      · rw [dite_eq_right (by omega : ¬ k.val < K / 2 ^ LeafPath.here.depth), dite_eq_right hk]
    exact World.has_zero.congr (.of_forall fun i => funext fun w => (congrFun (congrFun hzero i) w).symm)
  | @node l r η' a hη tl tr hall K heven H AuxL AuxR AuxT Aux _ _ _ _ _ _ _ _ auxEnvL auxEnvR
      auxEnvT auxEnv chL chR chT ch outL outR out sl sr e hiso herr hout hread hmask ihl ihr =>
    let φ : convTreeType (.node l r) K F × Aux →
        ((convTreeType l (K / 2) F × AuxL) × (convTreeType r (K / 2) F × AuxR)) × AuxT :=
      fun z => (((z.1.1, (e z.2).1.1), (z.1.2, (e z.2).1.2)), (e z.2).2)
    have hloc_φ : ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnv).Local
        (((convTreeEnv tl (K / 2) F |>.prod auxEnvL).prod
          (convTreeEnv tr (K / 2) F |>.prod auxEnvR)).prod auxEnvT) φ :=
      fun I x y h =>
        ⟨⟨⟨h.1.1, ((hiso I x.2 y.2).mp h.2).1.1⟩, ⟨h.1.2, ((hiso I x.2 y.2).mp h.2).1.2⟩⟩,
          ((hiso I x.2 y.2).mp h.2).2⟩
    have hz_save := hz
    rw [hread L s] at hz
    have hsup := (World.sees_comap (.of_forall fun _ => hloc_φ)).mp hz |>.2
    have hLR := (World.sees_comap (.of_forall fun _ => Env.local_fst)).mp
      (World.sees_sup.mp hsup).1 |>.2
    have hzL := (World.sees_comap (.of_forall fun _ => Env.local_fst)).mp
      (World.sees_sup.mp hLR).1 |>.2
    have hzR := (World.sees_comap (.of_forall fun _ => Env.local_snd)).mp
      (World.sees_sup.mp hLR).2 |>.2
    have hNle : K / 2 ≤ K_tot := by omega
    have hEl := ihl hNle hs (fun i w => ((z i w).1.1, (e (z i w).2).1.1)) hzL
    have hEr := ihr hNle hs (fun i w => ((z i w).1.2, (e (z i w).2).1.2)) hzR
    have hty_out : W.Has (Probe.tap 0 : Probe L a.mid (fun _ => TruncPoly F K_tot))
        (fun i w => TruncPoly.embedVec hK (out (z i w))) :=
      World.has_tap.mpr ⟨hz_save.assigns.typed (f := fun _ y => TruncPoly.embedVec hK (out y))
        (.of_forall fun _ _ _ h => by dsimp only; rw [hout h]),
        hz_save.assigns.zero.map (fun _ y => TruncPoly.embedVec hK (out y))⟩
    have hpi : W.Has (Probe.mask (I := a.all) a.mid 0 (up (s * H)))
        (fun i w (k : Fin K_tot) =>
          (TruncPoly.embedVec hNle (outL ((z i w).1.1, (e (z i w).2).1.1)) *
            TruncPoly.embedVec hNle (outR ((z i w).1.2, (e (z i w).2).1.2)) -
            TruncPoly.embedVec hK (out (z i w))).coeff k) := by
      rw [World.has_mask_pi a.mid_le]
      intro k
      by_cases hk : k.val < K
      · have hm := hmask L hs W z hz_save ⟨k.val, hk⟩
        refine hm.congr (.of_forall fun i => funext fun w => ?_)
        have h2N : 2 * (K / 2) ≤ K_tot := by omega
        have heq_mul := TruncPoly.embedVec_padConv h2N
          (outL ((z i w).1.1, (e (z i w).2).1.1))
          (outR ((z i w).1.2, (e (z i w).2).1.2))
        rw [TruncPoly.sub_coeff, ← heq_mul, TruncPoly.embedVec_coeff, TruncPoly.embedVec_coeff,
          dite_eq_left (by omega), dite_eq_left hk]
      · refine World.has_zero.congr (.of_forall fun i => funext fun w => ?_)
        have h2N : 2 * (K / 2) ≤ K_tot := by omega
        have heq_mul := TruncPoly.embedVec_padConv h2N
          (outL ((z i w).1.1, (e (z i w).2).1.1))
          (outR ((z i w).1.2, (e (z i w).2).1.2))
        simp only [Pi.zero_apply]
        rw [TruncPoly.sub_coeff, ← heq_mul, TruncPoly.embedVec_coeff,
          TruncPoly.embedVec_coeff, dite_eq_right (by omega), dite_eq_right hk, sub_self]
    let toPoly : (Fin K_tot → F) →+ TruncPoly F K_tot :=
      { toFun := TruncPoly.mk
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hdiff_poly : W.Has (Probe.mask (I := a.all) a.mid 0 (up (s * H)))
        (fun i w => TruncPoly.embedVec hNle (outL ((z i w).1.1, (e (z i w).2).1.1)) *
          TruncPoly.embedVec hNle (outR ((z i w).1.2, (e (z i w).2).1.2)) -
          TruncPoly.embedVec hK (out (z i w))) :=
      (hpi.mask_map a.mid_le (fun _ => toPoly)).congr (.of_forall fun _ => funext fun _ => rfl)
    have hEl' : TreeEval W tl (3 * (s * H))
        (fun lp i w => TruncPoly.embedVec (le_trans (Nat.div_le_self K _) hK)
          (convTreeLeaf (z i w).1 (.left lp)))
        (fun i w => TruncPoly.embedVec hNle (outL ((z i w).1.1, (e (z i w).2).1.1))) := by
      have h3 : 3 * (s * H) = s * (3 * H) := by ring
      have hleafL : (fun lp i w => TruncPoly.embedVec (le_trans (Nat.div_le_self K _) hK)
          (convTreeLeaf (z i w).1 (.left lp))) =
          (fun lp i w => TruncPoly.embedVec (le_trans (Nat.div_le_self (K / 2) _) hNle)
            (convTreeLeaf (z i w).1.1 lp)) := by
        funext lp i w; ext k
        simp only [TruncPoly.embedVec_coeff, convTreeLeaf, LeafPath.depth]
        have hdiv : (K / 2) / 2 ^ lp.depth = K / 2 ^ (lp.depth + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ']
        by_cases hk : k.val < K / 2 ^ (lp.depth + 1)
        · rw [dite_eq_left hk, dite_eq_left (by omega)]
        · rw [dite_eq_right hk, dite_eq_right (by omega)]
      rw [h3, hleafL]
      exact hEl
    have hEr' : TreeEval W tr (3 * (s * H))
        (fun rp i w => TruncPoly.embedVec (le_trans (Nat.div_le_self K _) hK)
          (convTreeLeaf (z i w).1 (.right rp)))
        (fun i w => TruncPoly.embedVec hNle (outR ((z i w).1.2, (e (z i w).2).1.2))) := by
      have h3 : 3 * (s * H) = s * (3 * H) := by ring
      have hleafR : (fun rp i w => TruncPoly.embedVec (le_trans (Nat.div_le_self K _) hK)
          (convTreeLeaf (z i w).1 (.right rp))) =
          (fun rp i w => TruncPoly.embedVec (le_trans (Nat.div_le_self (K / 2) _) hNle)
            (convTreeLeaf (z i w).1.2 rp)) := by
        funext rp i w; ext k
        simp only [TruncPoly.embedVec_coeff, convTreeLeaf, LeafPath.depth]
        have hdiv : (K / 2) / 2 ^ rp.depth = K / 2 ^ (rp.depth + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ']
        by_cases hk : k.val < K / 2 ^ (rp.depth + 1)
        · rw [dite_eq_left hk, dite_eq_left (by omega)]
        · rw [dite_eq_right hk, dite_eq_right (by omega)]
      rw [h3, hleafR]
      exact hEr
    exact ⟨_, _, hEl', hEr', hty_out, hdiff_poly⟩

end IsConvShadow

/-- Existence of a padded finite-field convolution tree shadow (`IsConvShadow`) with arbitrary
error `≤ ε` (`> 0`), raised extension property, and `W.At (up M)` propagation. -/
theorem exists_convShadow (F : Type) [Field F] [Finite F]
    {t : GateTree} {η : ℝ} {sec : Sector} (ta : TreeAngle t η sec)
    {K : ℕ} (hK : t.denom ∣ K) {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 < ε) :
    ∃ (Aux : Type) (_ : Finite Aux) (_ : Nonempty Aux) (auxEnv : Env Aux)
      (ch : ShadowChain (convTreeEnv ta K F) Aux auxEnv)
      (out : convTreeType t K F × Aux → Fin K → F),
      IsConvShadow F ta K H ch out ∧ ch.err ≤ ε ∧
      (∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s M : ℝ}, 0 ≤ s → 0 ≤ M →
        ∀ {X' : Type} [Finite X'] [Nonempty X'] {B : Env X'} {proj : X' → convTreeType t K F},
          B.Local (convTreeEnv ta K F) proj →
          ∃ seed : ℝ, RaisedShadowExt (L := L) (B := B.prod auxEnv) B Prod.fst
            (((ch.read L s).comap (fun _ z => (proj z.1, z.2))).raise M) M seed (s * ch.err)) ∧
      (∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s M : ℝ}, 0 ≤ s → 0 ≤ M → M ≤ s * H →
        ∀ (W : World L) (z : W.Val (fun _ => convTreeType t K F × Aux)),
          W.Sees (ch.read L s) z → W.At (up M) (fun i w => (z i w).1) →
          W.At (up M) z) := by
  induction ta generalizing K H ε with
  | leaf hη hηs sec hsec hmass =>
    refine ⟨Unit, inferInstance, inferInstance, Env.atom TreeAngle.allSec Unit,
      ShadowChain.nil, fun z => z.1, .leaf _ K H, by simp [ShadowChain.err, hε.le], ?_, ?_⟩
    · intro ι u L s M _ hM X' _ _ B proj hproj
      refine ⟨0, ?_⟩
      let φ : X' × Unit ≃ X' := Equiv.prodPUnit X'
      have hiso : (B.prod (Env.atom TreeAngle.allSec Unit)).IsIso B φ :=
        fun _ x y => ⟨fun h => h.1, fun h => ⟨h, fun _ => rfl⟩⟩
      have h := (RaisedShadowExt.refl (L := L) B (M := M)).comap_iso φ hiso
      have heq : ((Read.tap (up M) (fun _ => id) : Read L (fun _ => B)).comap
          (B := fun _ => B.prod (Env.atom TreeAngle.allSec Unit)) (fun _ => φ)) =
          (((ShadowChain.nil (A := convTreeEnv (.leaf hη hηs sec hsec hmass) K F).read L s).comap
            (B := fun _ => B.prod (Env.atom TreeAngle.allSec Unit))
            (fun _ (z : X' × Unit) => (proj z.1, z.2))).raise M) := by
        refine Read.ext fun W z hz => ?_
        have hloc_proj : (B.prod (Env.atom TreeAngle.allSec Unit)).Local
            ((convTreeEnv (.leaf hη hηs sec hsec hmass) K F).prod (Env.atom TreeAngle.allSec Unit))
            (fun z => (proj z.1, z.2)) := fun _ _ _ h' => ⟨hproj h'.1, h'.2⟩
        rw [World.sees_raise hM, World.sees_comap (.of_forall fun _ => hloc_proj),
          World.sees_comap (.of_forall fun _ => fun I x y hxy => (hiso I x y).mp hxy),
          World.sees_tap, ShadowChain.read, World.sees_bot]
        constructor
        · rintro ⟨_, _, hat⟩
          have hat_z : W.At (up M) z :=
            (hat.map (fun _ x => (x, ()))).congr (.of_forall fun _ => funext fun _ => by
              cases z _ _; rfl)
          have has := (World.assigns_shift_iff hz).mpr (by rw [neg_neg]; exact hat_z)
          exact ⟨has, has.map (.of_forall fun _ => hloc_proj)⟩
        · rintro ⟨has, _⟩
          have hat_z : W.At (up M) z := by
            have h1 := (World.assigns_shift_iff hz).mp has
            rwa [neg_neg] at h1
          exact ⟨hz, hz.map (.of_forall fun _ => fun I x y hxy => (hiso I x y).mp hxy),
            hat_z.map (fun _ y => y.1)⟩
      rw [heq] at h
      have h' : RaisedShadowExt (B := B.prod (Env.atom TreeAngle.allSec Unit)) B Prod.fst
          (((ShadowChain.nil (A := convTreeEnv (.leaf hη hηs sec hsec hmass) K F).read L s).comap
            (B := fun _ => B.prod (Env.atom TreeAngle.allSec Unit))
            (fun _ (z : X' × Unit) => (proj z.1, z.2))).raise M) M 0 0 := h
      simpa [ShadowChain.err] using h'
    · intro ι u L s M _ _ _ W z _ hAtX
      have hAtU : W.At (up M) (fun _ _ => ()) := hAtX.map (fun _ _ => ())
      exact (hAtX.pair hAtU).congr (.of_forall fun _ => funext fun _ => by cases z _ _; rfl)
  | @node l r η' a hη tl tr hall ihl ihr =>
    have h2 : 2 ∣ K := dvd_trans (by
      unfold GateTree.denom
      have h1 : 1 ≤ (GateTree.node l r).height := by simp [GateTree.height]
      simpa only [pow_one] using pow_dvd_pow 2 h1) hK
    have heven : 2 * (K / 2) = K := Nat.mul_div_cancel' h2
    have hKl : l.denom ∣ K / 2 := by
      have h1 : 2 * l.denom ∣ (GateTree.node l r).denom := by
        unfold GateTree.denom
        have : l.height + 1 ≤ (GateTree.node l r).height := by simp [GateTree.height]
        have := pow_dvd_pow 2 this
        simpa [pow_succ'] using this
      obtain ⟨m, hm⟩ := dvd_trans h1 hK
      refine ⟨m, Nat.eq_of_mul_eq_mul_left two_pos ?_⟩
      linarith
    have hKr : r.denom ∣ K / 2 := by
      have h1 : 2 * r.denom ∣ (GateTree.node l r).denom := by
        unfold GateTree.denom
        have : r.height + 1 ≤ (GateTree.node l r).height := by simp [GateTree.height]
        have := pow_dvd_pow 2 this
        simpa [pow_succ'] using this
      obtain ⟨m, hm⟩ := dvd_trans h1 hK
      refine ⟨m, Nat.eq_of_mul_eq_mul_left two_pos ?_⟩
      linarith
    obtain ⟨AuxL, _, _, auxEnvL, chL, outL, sl, herrL, hraisedL, hatL⟩ :=
      ihl hKl (by linarith : 0 ≤ 3 * H) (by linarith : 0 < ε / 3)
    obtain ⟨AuxR, _, _, auxEnvR, chR, outR, sr, herrR, hraisedR, hatR⟩ :=
      ihr hKr (by linarith : 0 ≤ 3 * H) (by linarith : 0 < ε / 3)
    let EL := (convTreeEnv tl (K / 2) F).prod auxEnvL
    let ER := (convTreeEnv tr (K / 2) F).prod auxEnvR
    let f_pad : (convTreeType l (K / 2) F × AuxL) × (convTreeType r (K / 2) F × AuxR) → Fin K → F :=
      fun z k => TruncPoly.padConv (K / 2) (outL z.1) (outR z.2) ⟨k.val, by omega⟩
    have hf_typed : (EL.prod ER).Typed a.cut.I f_pad := by
      intro x y hxy
      have hL : outL x.1 = outL y.1 := (sl.out_typed.mono a.left_le) hxy.1
      have hR : outR x.2 = outR y.2 := (sr.out_typed.mono a.right_le) hxy.2
      funext k; dsimp [f_pad]; rw [hL, hR]
    obtain ⟨AuxT, _, _, auxEnvT, chT, valT, herrT, hvalT_typed, hvalT_mask, hraisedT, hatT⟩ :=
      exists_groupShadowChain_raised (EL.prod ER) a.cut f_pad hf_typed hH (by linarith : 0 < ε / 3)
    -- Pull `chL` and `chR` to the base `convTreeEnv (.node ...) K F = convTreeEnv tl × convTreeEnv tr`
    -- and combine via `exists_prod` + `exists_comp`.
    let chL' := chL.pullback (B := convTreeEnv (.node a hη tl tr hall) K F) Env.local_fst
    let chR' := chR.pullback (B := convTreeEnv (.node a hη tl tr hall) K F) Env.local_snd
    obtain ⟨AuxLR, _, _, auxEnvLR, chLR, eLR, _, herrLR, hisoLR, hreadLR⟩ := chL'.exists_prod chR'
    let ψ_LR : convTreeType (.node l r) K F × AuxLR ≃
        (convTreeType l (K / 2) F × AuxL) × (convTreeType r (K / 2) F × AuxR) :=
      { toFun := fun z => ((z.1.1, (eLR z.2).1), (z.1.2, (eLR z.2).2))
        invFun := fun z => ((z.1.1, z.2.1), eLR.symm (z.1.2, z.2.2))
        left_inv := fun ⟨⟨_, _⟩, _⟩ => by simp
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by simp }
    have hψ_iso : ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnvLR).IsIso
        (EL.prod ER) ψ_LR := fun I x y => by
      constructor
      · intro h; exact ⟨⟨h.1.1, ((hisoLR I x.2 y.2).mp h.2).1⟩, ⟨h.1.2, ((hisoLR I x.2 y.2).mp h.2).2⟩⟩
      · intro h; exact ⟨⟨h.1.1, h.2.1⟩, (hisoLR I x.2 y.2).mpr ⟨h.1.2, h.2.2⟩⟩
    have hψ_loc : ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnvLR).Local
        (EL.prod ER) ψ_LR := fun I x y h => (hψ_iso I x y).mp h
    let chT' := chT.pullback hψ_loc
    obtain ⟨Aux, _, _, auxEnv, ch, e1, _, herr1, hiso1, hread1⟩ := chLR.exists_comp chT'
    let e : Aux ≃ (AuxL × AuxR) × AuxT :=
      e1.trans (Equiv.prodCongr eLR (Equiv.refl AuxT))
    have hiso : auxEnv.IsIso ((auxEnvL.prod auxEnvR).prod auxEnvT) e := fun I x y => by
      constructor
      · intro h
        have h1 := (hiso1 I x y).mp h
        exact ⟨(hisoLR I (e1 x).1 (e1 y).1).mp h1.1, h1.2⟩
      · intro h
        exact (hiso1 I x y).mpr ⟨(hisoLR I (e1 x).1 (e1 y).1).mpr h.1, h.2⟩
    let φ_full : convTreeType (.node l r) K F × Aux →
        ((convTreeType l (K / 2) F × AuxL) × (convTreeType r (K / 2) F × AuxR)) × AuxT :=
      fun z => (((z.1.1, (e z.2).1.1), (z.1.2, (e z.2).1.2)), (e z.2).2)
    have hloc_φ : ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnv).Local
        ((EL.prod ER).prod auxEnvT) φ_full :=
      fun I x y h =>
        ⟨⟨⟨h.1.1, ((hiso I x.2 y.2).mp h.2).1.1⟩, ⟨h.1.2, ((hiso I x.2 y.2).mp h.2).1.2⟩⟩,
          ((hiso I x.2 y.2).mp h.2).2⟩
    let out : convTreeType (.node l r) K F × Aux → Fin K → F := fun z => valT (φ_full z)
    have herr_eq : ch.err = chL.err + chR.err + chT.err := by
      have hL' : chL'.err = chL.err := ShadowChain.pullback_err _ chL
      have hR' : chR'.err = chR.err := ShadowChain.pullback_err _ chR
      have hT' : chT'.err = chT.err := ShadowChain.pullback_err _ chT
      rw [herr1, herrLR, hL', hR', hT']
    have hread_eq : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) (s : ℝ),
        ch.read L s =
          (((chL.read L s).left (fun _ => ER) ⊔
            (chR.read L s).right (fun _ => EL)).left (fun _ => auxEnvT) ⊔
            chT.read L s).comap (fun _ => φ_full) := by
      intro ι u L s
      have hloc_e1 : ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnv).Local
          (((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnvLR).prod auxEnvT)
          (fun z => ((z.1, (e1 z.2).1), (e1 z.2).2)) :=
        fun I x y h => ⟨⟨h.1, ((hiso1 I x.2 y.2).mp h.2).1⟩, ((hiso1 I x.2 y.2).mp h.2).2⟩
      have hloc_ψ_ext : (((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnvLR).prod auxEnvT).Local
          ((EL.prod ER).prod auxEnvT) (fun z => (ψ_LR z.1, z.2)) :=
        fun I x y h => ⟨hψ_loc h.1, h.2⟩
      have hrL' : chL'.read L s = (chL.read L s).comap (fun _ z => (z.1.1, z.2)) :=
        ShadowChain.pullback_read L s _ chL
      have hrR' : chR'.read L s = (chR.read L s).comap (fun _ z => (z.1.2, z.2)) :=
        ShadowChain.pullback_read L s _ chR
      have hrT' : chT'.read L s = (chT.read L s).comap (fun _ z => (ψ_LR z.1, z.2)) :=
        ShadowChain.pullback_read L s _ chT
      have hloc_fst1 : ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnv).Local
          ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnvLR) (fun z => (z.1, (e1 z.2).1)) :=
        fun I x y h => ⟨h.1, ((hiso1 I x.2 y.2).mp h.2).1⟩
      have hloc_lr1 : ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnvLR).Local
          ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnvL) (fun z => (z.1, (eLR z.2).1)) :=
        fun I x y h => ⟨h.1, ((hisoLR I x.2 y.2).mp h.2).1⟩
      have hloc_lr2 : ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnvLR).Local
          ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnvR) (fun z => (z.1, (eLR z.2).2)) :=
        fun I x y h => ⟨h.1, ((hisoLR I x.2 y.2).mp h.2).2⟩
      have hloc_pL : ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnvL).Local EL
          (fun z => (z.1.1, z.2)) := fun _ _ _ h => ⟨h.1.1, h.2⟩
      have hloc_pR : ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnvR).Local ER
          (fun z => (z.1.2, z.2)) := fun _ _ _ h => ⟨h.1.2, h.2⟩
      have hloc_eL : ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnv).Local
          ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnvL)
          (fun z => (z.1, (eLR (e1 z.2).1).1)) := hloc_lr1.comp hloc_fst1
      have hloc_eR : ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnv).Local
          ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnvR)
          (fun z => (z.1, (eLR (e1 z.2).1).2)) := hloc_lr2.comp hloc_fst1
      have hloc_φ1 : ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnv).Local
          (EL.prod ER) (fun z => (φ_full z).1) := fun I x y h => (hloc_φ h).1
      rw [hread1 L s, hreadLR L s, hrL', hrR', hrT']
      rw [Read.comap_sup (.of_forall fun _ => hloc_e1),
        Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hloc_e1),
        Read.comap_sup (.of_forall fun _ => hloc_fst1),
        Read.comap_comap (.of_forall fun _ => hloc_lr1) (.of_forall fun _ => hloc_fst1),
        Read.comap_comap (.of_forall fun _ => hloc_lr2) (.of_forall fun _ => hloc_fst1),
        Read.comap_comap (.of_forall fun _ => hloc_pL) (.of_forall fun _ => hloc_eL),
        Read.comap_comap (.of_forall fun _ => hloc_pR) (.of_forall fun _ => hloc_eR),
        Read.comap_comap (.of_forall fun _ => hloc_ψ_ext) (.of_forall fun _ => hloc_e1)]
      rw [Read.comap_sup (.of_forall fun _ => hloc_φ),
        Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hloc_φ),
        Read.comap_sup (.of_forall fun _ => hloc_φ1),
        Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hloc_φ1),
        Read.comap_comap (.of_forall fun _ => Env.local_snd) (.of_forall fun _ => hloc_φ1)]
      rfl
    have hout_typed : ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnv).Typed a.mid out :=
      fun _ _ h => hvalT_typed (hloc_φ h)
    have hmask : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
        ∀ (W : World L) (z : W.Val (fun _ => convTreeType (.node l r) K F × Aux)),
          W.Sees (ch.read L s) z →
          ∀ k : Fin K,
            W.Has (Probe.mask (I := a.all) a.mid 0 (up (s * H)))
              (fun i w => TruncPoly.padConv (K / 2)
                (outL ((z i w).1.1, (e (z i w).2).1.1))
                (outR ((z i w).1.2, (e (z i w).2).1.2)) ⟨k.val, by omega⟩ -
                out (z i w) k) := by
      intro ι u L s hs W z hz k
      rw [hread_eq L s] at hz
      have hsup := (World.sees_comap (.of_forall fun _ => hloc_φ)).mp hz |>.2
      have hT := (World.sees_sup.mp hsup).2
      have hm := hvalT_mask L hs W (fun i w => φ_full (z i w)) hT
      have hpi := (World.has_mask_pi a.mid_le _).mp hm k
      exact hpi
    have hconv : IsConvShadow F (.node a hη tl tr hall) K H ch out :=
      .node a hη hall K heven H sl sr e hiso herr_eq hout_typed hread_eq hmask
    refine ⟨Aux, inferInstance, inferInstance, auxEnv, ch, out, hconv,
      by rw [herr_eq]; linarith, ?_, ?_⟩
    · -- `RaisedShadowExt` by composing `hraisedL`, `hraisedR`, `hraisedT`.
      intro ι u L s M hs hM X' _ _ B proj hproj
      have hprojL : B.Local (convTreeEnv tl (K / 2) F) (fun x => (proj x).1) :=
        fun _ _ _ h => (hproj h).1
      obtain ⟨cL, hL_ext⟩ := hraisedL L hs hM hprojL
      have hprojR : (B.prod auxEnvL).Local (convTreeEnv tr (K / 2) F) (fun z => (proj z.1).2) :=
        fun _ _ _ h => (hproj h.1).2
      obtain ⟨cR, hR_ext⟩ := hraisedR L hs hM hprojR
      have hprojLR : ((B.prod auxEnvL).prod auxEnvR).Local (EL.prod ER)
          (fun z => (((proj z.1.1).1, z.1.2), ((proj z.1.1).2, z.2))) :=
        fun _ _ _ h => ⟨⟨(hproj h.1.1).1, h.1.2⟩, ⟨(hproj h.1.1).2, h.2⟩⟩
      obtain ⟨cT, hT_ext⟩ := hraisedT L hs hM hprojLR
      have hcomp := (hL_ext.comp hR_ext).comp hT_ext
      let ψ : X' × Aux ≃ ((X' × AuxL) × AuxR) × AuxT :=
        { toFun := fun z => (((z.1, (e z.2).1.1), (e z.2).1.2), (e z.2).2)
          invFun := fun z => (z.1.1.1, e.symm ((z.1.1.2, z.1.2), z.2))
          left_inv := fun ⟨_, _⟩ => by simp
          right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => by simp }
      have hψ_iso' : (B.prod auxEnv).IsIso (((B.prod auxEnvL).prod auxEnvR).prod auxEnvT) ψ :=
        fun I x y => by
          constructor
          · intro h
            exact ⟨⟨⟨h.1, ((hiso I x.2 y.2).mp h.2).1.1⟩, ((hiso I x.2 y.2).mp h.2).1.2⟩,
              ((hiso I x.2 y.2).mp h.2).2⟩
          · intro h
            exact ⟨h.1.1.1, (hiso I x.2 y.2).mpr ⟨⟨h.1.1.2, h.1.2⟩, h.2⟩⟩
      have hfinal := hcomp.comap_iso ψ hψ_iso'
      have herr_f : s * chL.err + s * chR.err + s * chT.err = s * ch.err := by
        rw [herr_eq]; ring
      rw [herr_f] at hfinal
      -- Identify the reading with `((ch.read L s).comap (proj × id)).raise M`.
      have hread_m :
          ((((((chL.read L s).comap (B := fun _ => B.prod auxEnvL)
              (fun _ z => ((proj z.1).1, z.2))).raise M).comap
              (B := fun _ => (B.prod auxEnvL).prod auxEnvR) (fun _ => Prod.fst) ⊔
            (((chR.read L s).comap (B := fun _ => (B.prod auxEnvL).prod auxEnvR)
              (fun _ z => ((proj z.1.1).2, z.2))).raise M)).comap
              (B := fun _ => ((B.prod auxEnvL).prod auxEnvR).prod auxEnvT) (fun _ => Prod.fst) ⊔
            (((chT.read L s).comap (B := fun _ => ((B.prod auxEnvL).prod auxEnvR).prod auxEnvT)
              (fun _ z => ((((proj z.1.1.1).1, z.1.1.2), ((proj z.1.1.1).2, z.1.2)), z.2))).raise M)).comap
            (B := fun _ => B.prod auxEnv) (fun _ => ψ)) =
          ((ch.read L s).comap (B := fun _ => B.prod auxEnv) (fun _ z => (proj z.1, z.2))).raise M := by
        refine Read.ext fun W z hz => ?_
        have hloc_ψ : (B.prod auxEnv).Local (((B.prod auxEnvL).prod auxEnvR).prod auxEnvT) ψ :=
          fun I x y h => (hψ_iso' I x y).mp h
        have hloc_proj : (B.prod auxEnv).Local ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnv)
            (fun z => (proj z.1, z.2)) := fun _ _ _ h => ⟨hproj h.1, h.2⟩
        have hloc_projL : (B.prod auxEnvL).Local EL (fun z => ((proj z.1).1, z.2)) :=
          fun _ _ _ h => ⟨(hproj h.1).1, h.2⟩
        have hloc_projR : ((B.prod auxEnvL).prod auxEnvR).Local ER (fun z => ((proj z.1.1).2, z.2)) :=
          fun _ _ _ h => ⟨(hproj h.1.1).2, h.2⟩
        have hloc_projT : (((B.prod auxEnvL).prod auxEnvR).prod auxEnvT).Local ((EL.prod ER).prod auxEnvT)
            (fun z => ((((proj z.1.1.1).1, z.1.1.2), ((proj z.1.1.1).2, z.1.2)), z.2)) :=
          fun _ _ _ h => ⟨⟨⟨(hproj h.1.1.1).1, h.1.1.2⟩, ⟨(hproj h.1.1.1).2, h.1.2⟩⟩, h.2⟩
        rw [World.sees_raise hM, hread_eq L s,
          World.sees_comap (.of_forall fun _ => hloc_proj),
          World.sees_comap (.of_forall fun _ => hloc_φ),
          World.sees_sup, World.sees_comap (.of_forall fun _ => Env.local_fst),
          World.sees_sup, World.sees_comap (.of_forall fun _ => Env.local_fst),
          World.sees_comap (.of_forall fun _ => Env.local_snd),
          World.sees_comap (.of_forall fun _ => hloc_ψ),
          World.sees_sup, World.sees_comap (.of_forall fun _ => Env.local_fst),
          World.sees_sup, World.sees_comap (.of_forall fun _ => Env.local_fst),
          World.sees_raise hM, World.sees_comap (.of_forall fun _ => hloc_projL),
          World.sees_raise hM, World.sees_comap (.of_forall fun _ => hloc_projR),
          World.sees_raise hM, World.sees_comap (.of_forall fun _ => hloc_projT)]
        constructor
        · rintro ⟨_, ⟨_, ⟨_, _, hL⟩, _, hR⟩, hasT, hT⟩
          have hAt_ψ : W.At (up M) (fun i w => ψ (z i w)) := by
            simpa using (World.assigns_shift_iff (hz.map (.of_forall fun _ => hloc_ψ))).mp hasT
          have hAt_z : W.At (up M) z :=
            (hAt_ψ.map (fun _ y => ψ.symm y)).congr (.of_forall fun _ => funext fun _ => ψ.symm_apply_apply _)
          have hasZ : (W.shift (-up M)).Assigns (fun _ => B.prod auxEnv) z :=
            (World.assigns_shift_iff hz).mpr (by simpa using hAt_z)
          have hasP := hasZ.map (.of_forall fun _ => hloc_proj)
          have hasF := hasP.map (.of_forall fun _ => hloc_φ)
          have hasFLR := hasF.map (.of_forall fun _ => Env.local_fst)
          exact ⟨hasZ, hasP, ⟨hasF, ⟨hasFLR, hL⟩, ⟨hasFLR, hR⟩⟩, hT⟩
        · rintro ⟨hasZ, _, ⟨_, ⟨_, hL⟩, ⟨_, hR⟩⟩, hT⟩
          have hasψ := hasZ.map (.of_forall fun _ => hloc_ψ)
          have hasLR := hasψ.map (.of_forall fun _ => Env.local_fst)
          have hasL := hasLR.map (.of_forall fun _ => Env.local_fst)
          have hzψ := hz.map (.of_forall fun _ => hloc_ψ)
          have hzLR := hzψ.map (.of_forall fun _ => Env.local_fst)
          exact ⟨hz, ⟨hzψ, ⟨hzLR, hasL, hL⟩, hasLR, hR⟩, hasψ, hT⟩
      rw [hread_m] at hfinal
      exact ⟨cL + cR + cT, hfinal⟩
    · -- `W.At (up M)` propagation up the convolution node
      intro ι u L s M hs hM hMH W z hz hAtX
      rw [hread_eq L s] at hz
      have hsup := (World.sees_comap (.of_forall fun _ => hloc_φ)).mp hz |>.2
      have hLR := (World.sees_comap (.of_forall fun _ => Env.local_fst)).mp
        (World.sees_sup.mp hsup).1 |>.2
      have hzL := (World.sees_comap (.of_forall fun _ => Env.local_fst)).mp
        (World.sees_sup.mp hLR).1 |>.2
      have hzR := (World.sees_comap (.of_forall fun _ => Env.local_snd)).mp
        (World.sees_sup.mp hLR).2 |>.2
      have hzT := (World.sees_sup.mp hsup).2
      have h3MH : M ≤ s * (3 * H) := by linarith
      have hAtL := hatL L hs hM h3MH W (fun i w => ((z i w).1.1, (e (z i w).2).1.1)) hzL
        (hAtX.map (fun _ y => y.1))
      have hAtR := hatR L hs hM h3MH W (fun i w => ((z i w).1.2, (e (z i w).2).1.2)) hzR
        (hAtX.map (fun _ y => y.2))
      have hAtT := hatT L hs hM hMH W (fun i w => φ_full (z i w)) hzT (hAtL.pair hAtR)
      exact (hAtT.map (fun _ y => ((y.1.1.1, y.1.2.1), e.symm ((y.1.1.2, y.1.2.2), y.2)))).congr
        (.of_forall fun i => funext fun w => by
          dsimp only [φ_full]; simp; exact Prod.ext (Prod.ext rfl rfl) rfl)

/-- **Lemma `lem:C1-convolution` (`spectral-main.tex` §7.3 L9381–9477):**
On any padded finite-field convolution tree `IsConvShadow` of height `D = t.height` and length `K`
(`t.denom ∣ K`), for every `0 ≤ h ≤ s * H` and every `Segre.Saturated` series `L`, the incremental
cost of tapping the length-`K` root vector at height `h` satisfies
`0 ≤ h * sec.mass * K * log |F| - ((R_root ⊔ ch.read L s).cost - (ch.read L s).cost)` and
`h * sec.mass * K * log |F| - ((R_root ⊔ ch.read L s).cost - (ch.read L s).cost) ≤
   h * sec.mass * log |F| * (5 * (3 ^ t.height - 1) * η * K + (5 ^ t.height - 1) * √K) + s * ch.err`. -/
theorem lem_C1_convolution {ι : Type} {u : Ultrafilter ι} {L : Series u}
    (sat : Segre.Saturated L) (F : Type) [Field F] [Finite F]
    {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {K : ℕ} {H : ℝ} {Aux : Type} [Finite Aux] [Nonempty Aux] {auxEnv : Env Aux}
    {ch : ShadowChain (convTreeEnv ta K F) Aux auxEnv}
    {out : convTreeType t K F × Aux → Fin K → F}
    (hc : IsConvShadow F ta K H ch out)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (hhH : h ≤ s * H) :
    let R_root : Read L (fun _ => (convTreeEnv ta K F).prod auxEnv) :=
      Read.tap (up h) (fun _ => out)
    let cap : ℝ := h * sec.mass * (K : ℝ) * Real.log (Nat.card F)
    0 ≤ Asymptotic.const u cap - ((R_root ⊔ ch.read L s).cost - (ch.read L s).cost) ∧
    Asymptotic.const u cap - ((R_root ⊔ ch.read L s).cost - (ch.read L s).cost) ≤
      Asymptotic.const u (h * sec.mass * Real.log (Nat.card F) *
        (5 * ((3 : ℝ) ^ t.height - 1) * η * (K : ℝ) + ((5 : ℝ) ^ t.height - 1) * √(K : ℝ)) +
        s * ch.err) := by
  intro R_root cap
  have hlogF : 0 ≤ Real.log (Nat.card F) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr Nat.card_pos)
  constructor
  · -- Nonnegativity of the deficit by `Read.tap_ub`.
    have hub := Read.tap_ub (L := L) (up h) 0 (.of_forall fun _ => hc.out_typed)
    rw [Read.tap_zero] at hub
    have hnc : (Set.range out).ncard ≤ (Nat.card F) ^ K := by
      calc (Set.range out).ncard ≤ Nat.card (Fin K → F) := by
            rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = (Nat.card F) ^ K := by rw [Nat.card_fun, Nat.card_fin]
    have hpos : (0 : ℝ) < (Set.range out).ncard := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty out)
    have hlog : Real.log (Set.range out).ncard ≤ (K : ℝ) * Real.log (Nat.card F) := by
      calc Real.log _ ≤ Real.log ((Nat.card F : ℝ) ^ K) :=
            Real.log_le_log hpos (by exact_mod_cast hnc)
        _ = (K : ℝ) * Real.log (Nat.card F) := Real.log_pow _ _
    have hw : sec.width (fun r => max (temp r (up h) - temp r 0) 0) = h * sec.mass := by
      have h1 : ∀ r ∈ sec, max (temp r (up h) - temp r 0) 0 = h := fun r _ => by
        rw [temp_up, temp_zero, sub_zero, max_eq_left hh]
      rw [sec.width_congr h1, sec.width_const, mul_comm]
    have hub' : R_root.UB ⊥ (Asymptotic.const u cap) := by
      refine hub.weaken ?_
      rw [Asymptotic.mk_const, Asymptotic.const_le, hw]
      have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg hh sec.mass_pos.le)
      linarith
    have hc' := (hub'.sup_right (ch.read L s)).cost
    rw [bot_sup_eq] at hc'
    exact sub_nonneg.mpr (sub_le_iff_le_add.mpr (by rw [add_comm]; exact hc'))
  · -- Upper bound on the deficit by induction on `hc : IsConvShadow`.
    induction hc generalizing h with
    | @leaf η' sec' ta K H =>
      cases ta
      dsimp only [R_root, cap]
      simp only [GateTree.height, pow_zero, sub_self, mul_zero, zero_mul, add_zero,
        ShadowChain.err, ShadowChain.read, sup_bot_eq, Read.cost_bot, sub_zero]
      have hcost : (Read.tap (up h) (fun _ (z : (Fin K → F) × Unit) => z.1) :
          Read L (fun _ => (Env.atom sec' (Fin K → F)).prod (Env.atom TreeAngle.allSec Unit))).cost =
          Asymptotic.const u (h * sec'.mass * (K : ℝ) * Real.log (Nat.card F)) := by
        let φ : (Fin K → F) × Unit ≃ (Fin K → F) := Equiv.prodPUnit _
        have hiso : ((Env.atom sec' (Fin K → F)).prod (Env.atom TreeAngle.allSec Unit)).IsIso
            (Env.atom sec' (Fin K → F)) φ :=
          fun _ x y => ⟨fun h' => h'.1, fun h' => ⟨h', fun _ => rfl⟩⟩
        have hc_eq := Read.cost_comap (.of_forall fun _ => hiso)
          (Read.tap (up h) (fun _ => id) : Read L (fun _ => Env.atom sec' (Fin K → F)))
        rw [Read.comap_tap (.of_forall fun _ => fun I x y h' => (hiso I x y).mp h'),
          Read.cost_tap_atom, Asymptotic.mk_const] at hc_eq
        have hw : sec'.width (fun r => max (temp r (up h)) 0) = h * sec'.mass := by
          have h1 : ∀ r ∈ sec', max (temp r (up h)) 0 = h := fun r _ => by
            rw [temp_up, max_eq_left hh]
          rw [sec'.width_congr h1, sec'.width_const, mul_comm]
        rw [hw, Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow] at hc_eq
        simpa [φ, mul_assoc, mul_left_comm, mul_comm] using hc_eq
      change Asymptotic.const u (h * sec'.mass * (K : ℝ) * Real.log (Nat.card F)) -
          (Read.tap (up h) (fun _ (z : (Fin K → F) × Unit) => z.1) :
            Read L (fun _ => (Env.atom sec' (Fin K → F)).prod (Env.atom TreeAngle.allSec Unit))).cost ≤ _
      rw [hcost, sub_self, map_zero]
    | @node l r η' a hη tl tr hall K heven H AuxL AuxR AuxT Aux _ _ _ _ _ _ _ _ auxEnvL auxEnvR
        auxEnvT auxEnv chL chR chT ch outL outR out sl sr e hiso herr hout hread hmask ihl ihr =>
      let N := K / 2
      have hK_eq : (K : ℝ) = 2 * (N : ℝ) := by exact_mod_cast heven.symm
      have h3h0 : 0 ≤ 3 * h := by linarith
      have h3hH : 3 * h ≤ s * (3 * H) := by linarith
      have ihL := ihl h3h0 h3hH
      have ihR := ihr h3h0 h3hH
      -- Apply `backlink_gate_deficit` on `EL := (convTreeEnv tl N F).prod auxEnvL`, `ER := ...`
      let EL := (convTreeEnv tl N F).prod auxEnvL
      let ER := (convTreeEnv tr N F).prod auxEnvR
      let R_out : Read L (fun _ => EL.prod ER) :=
        Finset.univ.sup fun k : Fin (2 * N) =>
          (Probe.mask (I := a.all) a.mid 0 (up h)).read (fun _ z => TruncPoly.padConv N (outL z.1) (outR z.2) k)
      have hgate := backlink_gate_deficit sat a N F outL sl.out_typed outR sr.out_typed
        (chL.read L s) (chR.read L s) hh
      -- Connect `R_out` (on `EL.prod ER`) to `R_root` (on `convTreeEnv × auxEnv`) via `chT.shadowExt`.
      let φ_full : convTreeType (.node l r) K F × Aux ≃ (EL.prod ER |> fun _ =>
          (convTreeType l N F × AuxL) × (convTreeType r N F × AuxR)) × AuxT :=
        { toFun := fun z => (((z.1.1, (e z.2).1.1), (z.1.2, (e z.2).1.2)), (e z.2).2)
          invFun := fun z => ((z.1.1.1, z.1.2.1), e.symm ((z.1.1.2, z.1.2.2), z.2))
          left_inv := fun ⟨⟨_, _⟩, _⟩ => by simp
          right_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => by simp }
      have hφ_iso : ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnv).IsIso
          ((EL.prod ER).prod auxEnvT) φ_full := fun I x y => by
        constructor
        · intro h'
          exact ⟨⟨⟨h'.1.1, ((hiso I x.2 y.2).mp h'.2).1.1⟩,
                  ⟨h'.1.2, ((hiso I x.2 y.2).mp h'.2).1.2⟩⟩,
                ((hiso I x.2 y.2).mp h'.2).2⟩
        · intro h'
          exact ⟨⟨h'.1.1.1, h'.1.2.1⟩, (hiso I x.2 y.2).mpr ⟨⟨h'.1.1.2, h'.1.2.2⟩, h'.2⟩⟩
      have hφ_loc : ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnv).Local
          ((EL.prod ER).prod auxEnvT) φ_full := fun I x y h' => (hφ_iso I x y).mp h'
      let E_base : Read L (fun _ => EL.prod ER) :=
        (chL.read L s).left (fun _ => ER) ⊔ (chR.read L s).right (fun _ => EL)
      have hextT := chT.shadowExt L hs
      have hR_le : (R_out ⊔ E_base).comap (fun _ => Prod.fst) ⊔ chT.read L s ≤
          ((Read.tap (up h) (fun _ => out) ⊔ ch.read L s)).comap (fun _ => φ_full.symm) := by
        have hloc_symm : ((EL.prod ER).prod auxEnvT).Local
            ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnv) φ_full.symm :=
          fun I x y h' => (hφ_iso I (φ_full.symm x) (φ_full.symm y)).mpr (by simpa using h')
        refine Read.le_iff.mpr fun W y hy => ?_
        have hha := hy.assigns
        have hy' := ((World.sees_comap (.of_forall fun _ => hloc_symm)).mp hy).2
        have htap_out := (World.sees_sup.mp hy').1
        have hch := (World.sees_sup.mp hy').2
        have hch_save := hch
        rw [hread L s] at hch
        have hsupT := ((World.sees_comap (.of_forall fun _ => hφ_loc)).mp hch).2
        have hEq_y : (fun i w => φ_full (φ_full.symm (y i w))) = y :=
          funext fun i => funext fun w => φ_full.apply_symm_apply _
        rw [hEq_y] at hsupT
        have hEbase_y := ((World.sees_comap (.of_forall fun _ => Env.local_fst)).mp
          (World.sees_sup.mp hsupT).1).2
        have hT_y := (World.sees_sup.mp hsupT).2
        refine World.sees_sup.mpr ⟨(World.sees_comap (.of_forall fun _ => Env.local_fst)).mpr
          ⟨hha, World.sees_sup.mpr ⟨World.sees_finset_sup.mpr
            ⟨hha.map (.of_forall fun _ => Env.local_fst), fun k _ => ?_⟩, hEbase_y⟩⟩, hT_y⟩
        have hty_pad : (EL.prod ER).Typed a.all (fun z => TruncPoly.padConv N (outL z.1) (outR z.2) k) :=
          fun x₁ x₂ hx => by
            dsimp; rw [(sl.out_typed.mono a.left_le) hx.1, (sr.out_typed.mono a.right_le) hx.2]
        rw [World.sees_read (.of_forall fun _ => hty_pad)]
        refine ⟨hha.map (.of_forall fun _ => Env.local_fst), ?_⟩
        have hm_diff : W.Has (Probe.mask (I := a.all) a.mid 0 (up h))
            (fun i w => TruncPoly.padConv N (outL (y i w).1.1) (outR (y i w).1.2) k -
              out (φ_full.symm (y i w)) ⟨k.val, by omega⟩) := by
          have hm : W.Has (Probe.mask (I := a.all) a.mid 0 (up h))
              (fun i w => TruncPoly.padConv N
                (outL ((φ_full.symm (y i w)).1.1, (e (φ_full.symm (y i w)).2).1.1))
                (outR ((φ_full.symm (y i w)).1.2, (e (φ_full.symm (y i w)).2).1.2))
                ⟨k.val, by omega⟩ - out (φ_full.symm (y i w)) ⟨k.val, by omega⟩) :=
            (hmask L hs W (fun i w => φ_full.symm (y i w)) hch_save ⟨k.val, by omega⟩).mono
              (Probe.mask_mono a.mid_le fun _ _ => by rw [temp_up, temp_up]; exact hhH)
          refine hm.congr (.of_forall fun i => funext fun w => ?_)
          have h1 : ((φ_full.symm (y i w)).1.1, (e (φ_full.symm (y i w)).2).1.1) = (y i w).1.1 := by
            simp [φ_full]
          have h2 : ((φ_full.symm (y i w)).1.2, (e (φ_full.symm (y i w)).2).1.2) = (y i w).1.2 := by
            simp [φ_full]
          rw [h1, h2]
        have hout_at := (World.sees_tap.mp htap_out).2
        have hout_k : W.Has (Probe.mask (I := a.all) a.mid 0 (up h))
            (fun i w => out (φ_full.symm (y i w)) ⟨k.val, by omega⟩) := by
          have hty_k : W.Typed a.all (fun i w => out (φ_full.symm (y i w)) ⟨k.val, by omega⟩) :=
            (hha.map (.of_forall fun _ => hloc_symm)).typed
              (.of_forall fun _ x₁ x₂ hx => congrFun ((hout.mono a.mid_le) hx) _)
          exact (World.has_tap.mpr ⟨hty_k, hout_at.map (fun _ f => f ⟨k.val, by omega⟩)⟩).mono
            (Probe.mask_le_tap a.mid_le fun _ _ => by simpa using hh)
        exact (hm_diff.add hout_k).congr (.of_forall fun _ => funext fun _ => by
          simp only [Pi.add_apply]; abel)
      have hcost_shadow :
          ((R_out ⊔ E_base).cost - E_base.cost) - Asymptotic.const u (s * chT.err) ≤
            (Read.tap (up h) (fun _ => out) ⊔ ch.read L s).cost - (ch.read L s).cost := by
        have h1 : (R_out ⊔ E_base).cost + Asymptotic.const u (s * chT.seed) ≤
            (Read.tap (up h) (fun _ => out) ⊔ ch.read L s).cost := by
          have hiso_symm : ((EL.prod ER).prod auxEnvT).IsIso
              ((convTreeEnv (.node a hη tl tr hall) K F).prod auxEnv) φ_full.symm := fun I x y => by
            have h0 := hφ_iso I (φ_full.symm x) (φ_full.symm y)
            rw [φ_full.apply_symm_apply, φ_full.apply_symm_apply] at h0
            exact h0.symm
          refine (hextT.cost_ge (R_out ⊔ E_base)).trans ((Read.cost_mono hR_le).trans ?_)
          rw [Read.cost_comap (.of_forall fun _ => hiso_symm)]
        have h2 : (ch.read L s).cost ≤ E_base.cost + Asymptotic.const u (s * chT.seed + s * chT.err) := by
          have hc_eq := Read.cost_comap (.of_forall fun _ => hφ_iso)
            (E_base.left (fun _ => auxEnvT) ⊔ chT.read L s)
          rw [hread L s]
          change ((E_base.left (fun _ => auxEnvT) ⊔ chT.read L s).comap (fun _ => φ_full)).cost ≤ _
          rw [hc_eq]
          exact hextT.cost_le E_base
        rw [map_add] at h2
        have hsum := add_le_add h1 h2
        refine le_of_add_le_add_right (a := E_base.cost + (ch.read L s).cost +
          Asymptotic.const u (s * chT.seed) + Asymptotic.const u (s * chT.err)) ?_
        calc (R_out ⊔ E_base).cost - E_base.cost - Asymptotic.const u (s * chT.err) +
                (E_base.cost + (ch.read L s).cost + Asymptotic.const u (s * chT.seed) +
                  Asymptotic.const u (s * chT.err))
            = ((R_out ⊔ E_base).cost + Asymptotic.const u (s * chT.seed)) + (ch.read L s).cost := by abel
          _ ≤ (Read.tap (up h) (fun _ => out) ⊔ ch.read L s).cost +
                (E_base.cost + (Asymptotic.const u (s * chT.seed) + Asymptotic.const u (s * chT.err))) := hsum
          _ = (Read.tap (up h) (fun _ => out) ⊔ ch.read L s).cost - (ch.read L s).cost +
                (E_base.cost + (ch.read L s).cost + Asymptotic.const u (s * chT.seed) +
                  Asymptotic.const u (s * chT.err)) := by abel
      -- Combine `hcost_shadow`, `hgate`, `ihL`, `ihR` and simplify the recurrence constants!
      have hω_mid : a.mid.mass = a.ω := a.mass_mid
      have hω_left : a.left.mass = a.ω := a.mass_left
      have hω_right : a.right.mass = a.ω := a.mass_right
      dsimp only [cap, R_root]
      rw [hω_mid]
      rw [hω_left] at ihL
      rw [hω_right] at ihR
      have hcap_eq : h * a.ω * (K : ℝ) * Real.log (Nat.card F) =
          2 * (N : ℝ) * h * a.ω * Real.log (Nat.card F) := by rw [hK_eq]; ring
      have h_step :
          Asymptotic.const u (h * a.ω * (K : ℝ) * Real.log (Nat.card F)) -
            ((Read.tap (up h) (fun _ => out) ⊔ ch.read L s).cost - (ch.read L s).cost) ≤
          Asymptotic.const u (h * a.ω * Real.log (Nat.card F) * (20 * a.η * (N : ℝ) + √(2 * (N : ℝ)))) +
            (Asymptotic.const u (3 * h * a.ω * (N : ℝ) * Real.log (Nat.card F)) -
              ((Read.tap (up (3 * h)) (fun _ => outL) ⊔ chL.read L s).cost - (chL.read L s).cost)) +
            (Asymptotic.const u (3 * h * a.ω * (N : ℝ) * Real.log (Nat.card F)) -
              ((Read.tap (up (3 * h)) (fun _ => outR) ⊔ chR.read L s).cost - (chR.read L s).cost)) +
            Asymptotic.const u (s * chT.err) := by
        rw [hcap_eq]
        have h1 : Asymptotic.const u (2 * (N : ℝ) * h * a.ω * Real.log (Nat.card F)) -
            ((Read.tap (up h) (fun _ => out) ⊔ ch.read L s).cost - (ch.read L s).cost) ≤
            (Asymptotic.const u (2 * (N : ℝ) * h * a.ω * Real.log (Nat.card F)) -
              ((R_out ⊔ E_base).cost - E_base.cost)) + Asymptotic.const u (s * chT.err) := by
          refine le_of_add_le_add_right
            (a := ((Read.tap (up h) (fun _ => out) ⊔ ch.read L s).cost - (ch.read L s).cost) +
              ((R_out ⊔ E_base).cost - E_base.cost) - Asymptotic.const u (s * chT.err)) ?_
          have hcs := add_le_add_left hcost_shadow
            (Asymptotic.const u (2 * (N : ℝ) * h * a.ω * Real.log (Nat.card F)))
          convert hcs using 1 <;> abel
        have hgate' :
            Asymptotic.const u (2 * (N : ℝ) * h * a.ω * Real.log (Nat.card F)) -
              ((R_out ⊔ E_base).cost - E_base.cost) ≤
            Asymptotic.const u (h * a.ω * Real.log (Nat.card F) * (20 * a.η * (N : ℝ) + √(2 * (N : ℝ)))) +
              (Asymptotic.const u (3 * h * a.ω * (N : ℝ) * Real.log (Nat.card F)) -
                ((Read.tap (up (3 * h)) (fun _ => outL) ⊔ chL.read L s).cost - (chL.read L s).cost)) +
              (Asymptotic.const u (3 * h * a.ω * (N : ℝ) * Real.log (Nat.card F)) -
                ((Read.tap (up (3 * h)) (fun _ => outR) ⊔ chR.read L s).cost - (chR.read L s).cost)) := by
          exact hgate
        exact h1.trans (add_le_add hgate' le_rfl)
      refine h_step.trans ?_
      have htot := add_le_add
        (add_le_add
          (add_le_add
            (le_refl (Asymptotic.const u
              (h * a.ω * Real.log (Nat.card F) * (20 * a.η * (N : ℝ) + √(2 * (N : ℝ))))))
            ihL)
          ihR)
        (le_refl (Asymptotic.const u (s * chT.err)))
      refine htot.trans ?_
      rw [← map_add, ← map_add, ← map_add, Asymptotic.const_le]
      -- Verify the elementary height recurrence: `A_{d+1} = 10 + 3 * A_d` and `B_{d+1} ≥ 1 + 3√2 * B_d`.
      set D := (GateTree.node l r).height
      have hD_ge1 : 1 ≤ D := by simp [D, GateTree.height]
      have hl_le : l.height ≤ D - 1 := by simp [D, GateTree.height]
      have hr_le : r.height ≤ D - 1 := by simp [D, GateTree.height]
      have h3l : (3 : ℝ) ^ l.height ≤ 3 ^ (D - 1) := pow_le_pow_right₀ (by norm_num) hl_le
      have h3r : (3 : ℝ) ^ r.height ≤ 3 ^ (D - 1) := pow_le_pow_right₀ (by norm_num) hr_le
      have h5l : (5 : ℝ) ^ l.height ≤ 5 ^ (D - 1) := pow_le_pow_right₀ (by norm_num) hl_le
      have h5r : (5 : ℝ) ^ r.height ≤ 5 ^ (D - 1) := pow_le_pow_right₀ (by norm_num) hr_le
      have h3D : (3 : ℝ) ^ D = 3 * 3 ^ (D - 1) := by
        conv_lhs => rw [show D = (D - 1) + 1 by omega, pow_succ']
      have h5D : (5 : ℝ) ^ D = 5 * 5 ^ (D - 1) := by
        conv_lhs => rw [show D = (D - 1) + 1 by omega, pow_succ']
      have hsqrt_K : √(2 * (N : ℝ)) = √2 * √(N : ℝ) := Real.sqrt_mul (by norm_num) _
      have hcoef_nn : 0 ≤ h * a.ω * Real.log (Nat.card F) :=
        mul_nonneg (mul_nonneg hh a.omega_pos.le) hlogF
      have hη_nn : 0 ≤ η' := hη ▸ a.pos.le
      have h5_ge1 : (1 : ℝ) ≤ 5 ^ (D - 1) := one_le_pow₀ (by norm_num)
      have hA_bound :
          20 * a.η * (N : ℝ) +
            3 * (5 * ((3 : ℝ) ^ l.height - 1) * η' * (N : ℝ)) +
            3 * (5 * ((3 : ℝ) ^ r.height - 1) * η' * (N : ℝ)) ≤
          5 * ((3 : ℝ) ^ D - 1) * η' * (K : ℝ) := by
        rw [hη, hK_eq, h3D]
        have hηN : 0 ≤ η' * (N : ℝ) := mul_nonneg hη_nn (Nat.cast_nonneg N)
        nlinarith only [h3l, h3r, hηN]
      have hB_bound :
          √(2 * (N : ℝ)) +
            3 * (((5 : ℝ) ^ l.height - 1) * √(N : ℝ)) +
            3 * (((5 : ℝ) ^ r.height - 1) * √(N : ℝ)) ≤
          ((5 : ℝ) ^ D - 1) * √(K : ℝ) := by
        rw [hK_eq, h5D, hsqrt_K]
        have hsqN : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
        have hsq2_nn : 0 ≤ √2 := Real.sqrt_nonneg 2
        have hsq2_sq : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have h6 : (6 : ℝ) ≤ 5 * √2 := by nlinarith only [hsq2_nn, hsq2_sq]
        have h1 : 3 * (((5 : ℝ) ^ l.height - 1) * √(N : ℝ)) +
            3 * (((5 : ℝ) ^ r.height - 1) * √(N : ℝ)) ≤
            6 * ((5 : ℝ) ^ (D - 1) - 1) * √(N : ℝ) := by nlinarith only [h5l, h5r, hsqN]
        have hnonneg : 0 ≤ ((5 : ℝ) ^ (D - 1) - 1) * √(N : ℝ) :=
          mul_nonneg (by linarith only [h5_ge1]) hsqN
        have h2 : 6 * ((5 : ℝ) ^ (D - 1) - 1) * √(N : ℝ) ≤
            5 * ((5 : ℝ) ^ (D - 1) - 1) * (√2 * √(N : ℝ)) := by nlinarith only [h6, hnonneg]
        have h3 : (1 : ℝ) ≤ 5 ^ (D - 1) := h5_ge1
        have hsq2N : 0 ≤ √2 * √(N : ℝ) := mul_nonneg hsq2_nn hsqN
        nlinarith only [h1, h2, h3, hsq2N]
      have hmain :
          h * a.ω * Real.log (Nat.card F) * (20 * a.η * (N : ℝ) + √(2 * (N : ℝ))) +
            3 * h * a.ω * Real.log (Nat.card F) *
              (5 * ((3 : ℝ) ^ l.height - 1) * η' * (N : ℝ) + ((5 : ℝ) ^ l.height - 1) * √(N : ℝ)) +
            3 * h * a.ω * Real.log (Nat.card F) *
              (5 * ((3 : ℝ) ^ r.height - 1) * η' * (N : ℝ) + ((5 : ℝ) ^ r.height - 1) * √(N : ℝ)) ≤
          h * a.ω * Real.log (Nat.card F) *
            (5 * ((3 : ℝ) ^ D - 1) * η' * (K : ℝ) + ((5 : ℝ) ^ D - 1) * √(K : ℝ)) := by
        have hcomb := add_le_add hA_bound hB_bound
        have hmul := mul_le_mul_of_nonneg_left hcomb hcoef_nn
        linarith only [hmul]
      rw [herr]
      linarith only [hmain]

/-- Flat-`Env.pi` version of `lem:C1-convolution` on `convBaseEnv ta K F`, obtained directly from
`lem_C1_convolution` by pulling back along the isomorphism `convTreeEquiv`. -/
theorem lem_C1_convolution_pi {ι : Type} {u : Ultrafilter ι} {L : Series u}
    (sat : Segre.Saturated L) (F : Type) [Field F] [Finite F]
    {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {K : ℕ} {H : ℝ} {Aux : Type} [Finite Aux] [Nonempty Aux] {auxEnv : Env Aux}
    {ch : ShadowChain (convTreeEnv ta K F) Aux auxEnv}
    {out : convTreeType t K F × Aux → Fin K → F}
    (hc : IsConvShadow F ta K H ch out)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (hhH : h ≤ s * H) :
    let ch_pi := ch.pullback (fun _ _ _ h' => (convTreeEquiv_isIso ta K F _ _ _).mp h')
    let out_pi : (∀ p : LeafPath t, Fin (K / 2 ^ p.depth) → F) × Aux → Fin K → F :=
      fun z => out (convTreeEquiv t K F z.1, z.2)
    let R_root : Read L (fun _ => (convBaseEnv ta K F).prod auxEnv) :=
      Read.tap (up h) (fun _ => out_pi)
    let cap : ℝ := h * sec.mass * (K : ℝ) * Real.log (Nat.card F)
    0 ≤ Asymptotic.const u cap - ((R_root ⊔ ch_pi.read L s).cost - (ch_pi.read L s).cost) ∧
    Asymptotic.const u cap - ((R_root ⊔ ch_pi.read L s).cost - (ch_pi.read L s).cost) ≤
      Asymptotic.const u (h * sec.mass * Real.log (Nat.card F) *
        (5 * ((3 : ℝ) ^ t.height - 1) * η * (K : ℝ) + ((5 : ℝ) ^ t.height - 1) * √(K : ℝ)) +
        s * ch.err) := by
  intro ch_pi out_pi R_root cap
  let ψ : (∀ p : LeafPath t, Fin (K / 2 ^ p.depth) → F) × Aux ≃ convTreeType t K F × Aux :=
    Equiv.prodCongr (convTreeEquiv t K F) (Equiv.refl Aux)
  have hψ_iso : ((convBaseEnv ta K F).prod auxEnv).IsIso ((convTreeEnv ta K F).prod auxEnv) ψ :=
    fun I x y => by
      constructor
      · intro h'; exact ⟨(convTreeEquiv_isIso ta K F I x.1 y.1).mp h'.1, h'.2⟩
      · intro h'; exact ⟨(convTreeEquiv_isIso ta K F I x.1 y.1).mpr h'.1, h'.2⟩
  have hψ_loc : ((convBaseEnv ta K F).prod auxEnv).Local ((convTreeEnv ta K F).prod auxEnv) ψ :=
    fun I x y h' => (hψ_iso I x y).mp h'
  have h1 : (R_root ⊔ ch_pi.read L s).cost = (Read.tap (up h) (fun _ => out) ⊔ ch.read L s).cost := by
    have hEq := Read.cost_comap (.of_forall fun _ => hψ_iso)
      (Read.tap (up h) (fun _ => out) ⊔ ch.read L s)
    rw [Read.comap_sup (.of_forall fun _ => hψ_loc),
      Read.comap_tap (.of_forall fun _ => hψ_loc)] at hEq
    have hch_eq : ch_pi.read L s = (ch.read L s).comap (fun _ => ψ) :=
      ShadowChain.pullback_read _ _ _ _
    rwa [← hch_eq] at hEq
  have h2 : (ch_pi.read L s).cost = (ch.read L s).cost := by
    have hch_eq : ch_pi.read L s = (ch.read L s).comap (fun _ => ψ) :=
      ShadowChain.pullback_read _ _ _ _
    rw [hch_eq, Read.cost_comap (.of_forall fun _ => hψ_iso)]
  rw [h1, h2]
  exact lem_C1_convolution sat F hc hs hh hhH

/-! ### 7.4 · Finite-ring tree shadows, independent products, and raised diamond bridge -/

/-- Structural witness for a binary multiplication tree shadow valued in an arbitrary finite
commutative ring `R` over a fixed base environment `A : Env X`. -/
inductive IsRingShadow {X R : Type} [Finite X] [Nonempty X] [CommRing R] [Finite R]
    (A : Env X) :
    {t : GateTree} → {η : ℝ} → {sec : Sector} → TreeAngle t η sec →
    (H : ℝ) → ((p : LeafPath t) → X → R) →
    {Aux : Type} → [Finite Aux] → [Nonempty Aux] → {auxEnv : Env Aux} →
    ShadowChain A Aux auxEnv → (X × Aux → R) → Prop
  | leaf {η : ℝ} {sec : Sector} (ta : TreeAngle .leaf η sec) (H : ℝ)
      (leaf : LeafPath .leaf → X → R) (hleaf : A.Typed sec (leaf .here)) :
      IsRingShadow A ta H leaf ShadowChain.nil (fun z => leaf .here z.1)
  | node {l r : GateTree} {η : ℝ} (a : OAI.NumberTheory.Beal.Angle) (hη : a.η = η)
      {tl : TreeAngle l η a.left} {tr : TreeAngle r η a.right}
      (hall : a.all = TreeAngle.allSec)
      (H : ℝ) (leaf : LeafPath (.node l r) → X → R)
      {AuxL AuxR Aux : Type} [Finite AuxL] [Nonempty AuxL] [Finite AuxR] [Nonempty AuxR]
      [Finite Aux] [Nonempty Aux]
      {auxEnvL : Env AuxL} {auxEnvR : Env AuxR} {auxEnv : Env Aux}
      {chL : ShadowChain A AuxL auxEnvL} {chR : ShadowChain A AuxR auxEnvR}
      {ch : ShadowChain A Aux auxEnv}
      {outL : X × AuxL → R} {outR : X × AuxR → R} {out : X × Aux → R}
      (sl : IsRingShadow A tl (3 * H) (fun p => leaf (.left p)) chL outL)
      (sr : IsRingShadow A tr (3 * H) (fun p => leaf (.right p)) chR outR)
      (projL : Aux → AuxL) (projR : Aux → AuxR)
      (hout_typed : (A.prod auxEnv).Typed a.mid out)
      (hseesL : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
        ∀ (W : World L) (z : W.Val (fun _ => X × Aux)), W.Sees (ch.read L s) z →
          W.Sees (chL.read L s) (fun i w => ((z i w).1, projL (z i w).2)))
      (hseesR : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
        ∀ (W : World L) (z : W.Val (fun _ => X × Aux)), W.Sees (ch.read L s) z →
          W.Sees (chR.read L s) (fun i w => ((z i w).1, projR (z i w).2)))
      (hmask : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
        ∀ (W : World L) (z : W.Val (fun _ => X × Aux)), W.Sees (ch.read L s) z →
          W.Has (Probe.mask (I := a.all) a.mid 0 (up (s * H)))
            (fun i w => outL ((z i w).1, projL (z i w).2) * outR ((z i w).1, projR (z i w).2) -
              out (z i w))) :
      IsRingShadow A (.node a hη tl tr hall) H leaf ch out

namespace IsRingShadow

lemma out_typed {X R : Type} [Finite X] [Nonempty X] [CommRing R] [Finite R]
    {A : Env X} {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {H : ℝ} {leaf : (p : LeafPath t) → X → R}
    {Aux : Type} [Finite Aux] [Nonempty Aux] {auxEnv : Env Aux}
    {ch : ShadowChain A Aux auxEnv} {out : X × Aux → R}
    (hs : IsRingShadow A ta H leaf ch out) :
    (A.prod auxEnv).Typed sec out := by
  cases hs with
  | leaf _ _ _ hleaf => exact fun _ _ h => hleaf h.1
  | node _ _ _ _ _ _ _ _ _ hout _ _ _ => exact hout

theorem treeEval {X R : Type} [Finite X] [Nonempty X] [CommRing R] [Finite R]
    {A : Env X} {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {H : ℝ} {leaf : (p : LeafPath t) → X → R}
    {Aux : Type} [Finite Aux] [Nonempty Aux] {auxEnv : Env Aux}
    {ch : ShadowChain A Aux auxEnv} {out : X × Aux → R}
    (hrs : IsRingShadow A ta H leaf ch out)
    {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ} (hs : 0 ≤ s)
    (W : World L) (z : W.Val (fun _ => X × Aux)) (hz : W.Sees (ch.read L s) z) :
    TreeEval W ta (s * H) (fun p i w => leaf p (z i w).1) (fun i w => out (z i w)) := by
  induction hrs with
  | leaf ta H leaf hleaf =>
    rename_i η' sec'
    have ha := hz.assigns
    have hy0 : W.Has (Probe.tap 0 : Probe L sec' _) (fun i w => leaf .here (z i w).1) :=
      World.has_tap.mpr ⟨ha.typed (f := fun _ y => leaf .here y.1)
          (.of_forall fun _ _ _ h => by dsimp only; rw [hleaf h.1]),
        ha.zero.map fun _ y => leaf .here y.1⟩
    cases ta with
    | leaf _ _ _ _ _ =>
      refine ⟨hy0, ?_⟩
      rw [sub_self]; exact World.has_zero
  | @node l r η' a hη tl tr hall H leaf AuxL AuxR Aux _ _ _ _ _ _ auxEnvL auxEnvR auxEnv
      chL chR ch outL outR out sl sr projL projR hout hseesL hseesR hmask ihl ihr =>
    have hzL := hseesL L hs W z hz
    have hzR := hseesR L hs W z hz
    have hl := ihl (fun i w => ((z i w).1, projL (z i w).2)) hzL
    have hr := ihr (fun i w => ((z i w).1, projR (z i w).2)) hzR
    have ha := hz.assigns
    have hy0 : W.Has (Probe.tap 0 : Probe L a.mid _) (fun i w => out (z i w)) :=
      World.has_tap.mpr ⟨ha.typed (f := fun _ y => out y)
          (.of_forall fun _ _ _ h => by dsimp only; rw [hout h]),
        ha.zero.map fun _ y => out y⟩
    have h3sH : 3 * (s * H) = s * (3 * H) := by ring
    exact ⟨fun i w => outL ((z i w).1, projL (z i w).2),
      fun i w => outR ((z i w).1, projR (z i w).2),
      h3sH ▸ hl, h3sH ▸ hr, hy0, hmask L hs W z hz⟩

end IsRingShadow

/-- Construction of a finite commutative ring tree shadow with `RaisedShadowExt` and
`W.At (up M)` propagation on auxiliary variables. -/
theorem exists_ringShadow {X R : Type} [Finite X] [Nonempty X] [CommRing R] [Finite R]
    (A : Env X) {t : GateTree} {η : ℝ} {sec : Sector} (ta : TreeAngle t η sec)
    (leaf : (p : LeafPath t) → X → R) (hleaf : ∀ p, A.Typed (ta.leafSec p) (leaf p))
    {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 < ε) :
    ∃ (Aux : Type) (_ : Finite Aux) (_ : Nonempty Aux) (auxEnv : Env Aux)
      (ch : ShadowChain A Aux auxEnv) (out : X × Aux → R),
      IsRingShadow A ta H leaf ch out ∧
      ch.err ≤ ε ∧
      (∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s M : ℝ},
        0 ≤ s → 0 ≤ M →
        ∀ {X' : Type} [Finite X'] [Nonempty X'] {B : Env X'} {proj : X' → X},
          B.Local A proj →
          ∃ seed : ℝ, RaisedShadowExt (L := L) (B := B.prod auxEnv) B Prod.fst
            (((ch.read L s).comap (fun _ z => (proj z.1, z.2))).raise M) M seed (s * ch.err)) ∧
      (∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s M : ℝ},
        0 ≤ s → 0 ≤ M → M ≤ s * H →
        ∀ (W : World L) (z : W.Val (fun _ => X × Aux)),
          W.Sees (ch.read L s) z → W.At (up M) (fun i w => (z i w).1) → W.At (up M) z) := by
  induction ta generalizing H ε with
  | leaf hη hηs sec hsec hmass =>
    refine ⟨Unit, inferInstance, inferInstance, Env.atom TreeAngle.allSec Unit,
      ShadowChain.nil, fun z => leaf .here z.1,
      .leaf _ H leaf (hleaf .here), by simp [ShadowChain.err, hε.le], ?_, ?_⟩
    · intro ι u L s M _ hM X' _ _ B proj hproj
      refine ⟨0, ?_⟩
      let φ : X' × Unit ≃ X' := Equiv.prodPUnit X'
      have hiso : (B.prod (Env.atom TreeAngle.allSec Unit)).IsIso B φ :=
        fun _ x y => ⟨fun h => h.1, fun h => ⟨h, fun _ => rfl⟩⟩
      have h := (RaisedShadowExt.refl (L := L) B (M := M)).comap_iso φ hiso
      have heq : ((Read.tap (up M) (fun _ => id) : Read L (fun _ => B)).comap
          (B := fun _ => B.prod (Env.atom TreeAngle.allSec Unit)) (fun _ => φ)) =
          (((ShadowChain.nil (A := A).read L s).comap
            (B := fun _ => B.prod (Env.atom TreeAngle.allSec Unit))
            (fun _ (z : X' × Unit) => (proj z.1, z.2))).raise M) := by
        refine Read.ext fun W z hz => ?_
        have hloc_proj : (B.prod (Env.atom TreeAngle.allSec Unit)).Local
            (A.prod (Env.atom TreeAngle.allSec Unit))
            (fun z => (proj z.1, z.2)) := fun _ _ _ h' => ⟨hproj h'.1, h'.2⟩
        rw [World.sees_raise hM, World.sees_comap (.of_forall fun _ => hloc_proj),
          World.sees_comap (.of_forall fun _ => fun I x y hxy => (hiso I x y).mp hxy),
          World.sees_tap, ShadowChain.read, World.sees_bot]
        constructor
        · rintro ⟨_, _, hat⟩
          have hat_z : W.At (up M) z :=
            (hat.map (fun _ x => (x, ()))).congr (.of_forall fun _ => funext fun _ => by
              cases z _ _; rfl)
          have has := (World.assigns_shift_iff hz).mpr (by rw [neg_neg]; exact hat_z)
          exact ⟨has, has.map (.of_forall fun _ => hloc_proj)⟩
        · rintro ⟨has, _⟩
          have hat_z : W.At (up M) z := by
            have h1 := (World.assigns_shift_iff hz).mp has
            rwa [neg_neg] at h1
          exact ⟨hz, hz.map (.of_forall fun _ => fun I x y hxy => (hiso I x y).mp hxy),
            hat_z.map (fun _ y => y.1)⟩
      rw [heq] at h
      have h' : RaisedShadowExt (B := B.prod (Env.atom TreeAngle.allSec Unit)) B Prod.fst
          (((ShadowChain.nil (A := A).read L s).comap
            (B := fun _ => B.prod (Env.atom TreeAngle.allSec Unit))
            (fun _ (z : X' × Unit) => (proj z.1, z.2))).raise M) M 0 0 := h
      simpa [ShadowChain.err] using h'
    · intro ι u L s M _ _ _ W z _ hAtX
      have hAtU : W.At (up M) (fun _ _ => ()) := hAtX.map (fun _ _ => ())
      exact (hAtX.pair hAtU).congr (.of_forall fun _ => funext fun _ => by cases z _ _; rfl)
  | @node l r η' a hη tl tr hall ihl ihr =>
    obtain ⟨AuxL, _, _, auxEnvL, chL, outL, sl, herrL, hraisedL, hatL⟩ :=
      ihl (fun p => leaf (.left p)) (fun p => hleaf (.left p))
        (by linarith : 0 ≤ 3 * H) (by linarith : 0 < ε / 3)
    obtain ⟨AuxR, _, _, auxEnvR, chR, outR, sr, herrR, hraisedR, hatR⟩ :=
      ihr (fun p => leaf (.right p)) (fun p => hleaf (.right p))
        (by linarith : 0 ≤ 3 * H) (by linarith : 0 < ε / 3)
    obtain ⟨AuxLR, _, _, auxEnvLR, chLR, eLR, _, herrLR, hisoLR, hreadLR⟩ := chL.exists_prod chR
    let f_prod : X × AuxLR → R := fun z => outL (z.1, (eLR z.2).1) * outR (z.1, (eLR z.2).2)
    have hloc_L : (A.prod auxEnvLR).Local (A.prod auxEnvL) (fun z => (z.1, (eLR z.2).1)) :=
      fun I x y h => ⟨h.1, ((hisoLR I x.2 y.2).mp h.2).1⟩
    have hloc_R : (A.prod auxEnvLR).Local (A.prod auxEnvR) (fun z => (z.1, (eLR z.2).2)) :=
      fun I x y h => ⟨h.1, ((hisoLR I x.2 y.2).mp h.2).2⟩
    have hf_typed : (A.prod auxEnvLR).Typed a.cut.I f_prod := fun x y hxy => by
      dsimp only [f_prod]
      rw [(sl.out_typed.mono a.left_le) (hloc_L hxy), (sr.out_typed.mono a.right_le) (hloc_R hxy)]
    obtain ⟨AuxT, _, _, auxEnvT, chT, valT, herrT, hvalT_typed, hvalT_mask, hraisedT, hatT⟩ :=
      exists_groupShadowChain_raised (A.prod auxEnvLR) a.cut f_prod hf_typed hH (by linarith : 0 < ε / 3)
    obtain ⟨Aux, _, _, auxEnv, ch, e1, _, herr1, hiso1, hread1⟩ := chLR.exists_comp chT
    let out : X × Aux → R := fun z => valT ((z.1, (e1 z.2).1), (e1 z.2).2)
    have hloc_e1 : (A.prod auxEnv).Local ((A.prod auxEnvLR).prod auxEnvT)
        (fun z => ((z.1, (e1 z.2).1), (e1 z.2).2)) :=
      fun I x y h => ⟨⟨h.1, ((hiso1 I x.2 y.2).mp h.2).1⟩, ((hiso1 I x.2 y.2).mp h.2).2⟩
    have herr_eq : ch.err = chL.err + chR.err + chT.err := by rw [herr1, herrLR]
    have hseesLR : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
        ∀ (W : World L) (z : W.Val (fun _ => X × Aux)), W.Sees (ch.read L s) z →
          W.Sees (chLR.read L s) (fun i w => ((z i w).1, (e1 (z i w).2).1)) ∧
          W.Sees (chT.read L s) (fun i w => (((z i w).1, (e1 (z i w).2).1), (e1 (z i w).2).2)) := by
      intro ι u L s _ W z hz
      rw [hread1 L s] at hz
      have hsup := (World.sees_comap (.of_forall fun _ => hloc_e1)).mp hz |>.2
      obtain ⟨h1, h2⟩ := World.sees_sup.mp hsup
      exact ⟨(World.sees_comap (.of_forall fun _ => Env.local_fst)).mp h1 |>.2, h2⟩
    have hseesL : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
        ∀ (W : World L) (z : W.Val (fun _ => X × Aux)), W.Sees (ch.read L s) z →
          W.Sees (chL.read L s) (fun i w => ((z i w).1, (eLR (e1 (z i w).2).1).1)) := by
      intro ι u L s hs W z hz
      have hlr := (hseesLR L hs W z hz).1
      rw [hreadLR L s] at hlr
      exact (World.sees_comap (.of_forall fun _ => hloc_L)).mp (World.sees_sup.mp hlr).1 |>.2
    have hseesR : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
        ∀ (W : World L) (z : W.Val (fun _ => X × Aux)), W.Sees (ch.read L s) z →
          W.Sees (chR.read L s) (fun i w => ((z i w).1, (eLR (e1 (z i w).2).1).2)) := by
      intro ι u L s hs W z hz
      have hlr := (hseesLR L hs W z hz).1
      rw [hreadLR L s] at hlr
      exact (World.sees_comap (.of_forall fun _ => hloc_R)).mp (World.sees_sup.mp hlr).2 |>.2
    have hring : IsRingShadow A (.node a hη tl tr hall) H leaf ch out :=
      .node a hη hall H leaf sl sr (fun y => (eLR (e1 y).1).1) (fun y => (eLR (e1 y).1).2)
        (fun _ _ h => hvalT_typed (hloc_e1 h)) hseesL hseesR
        (fun L _ hs W z hz => hvalT_mask L hs W _ (hseesLR L hs W z hz).2)
    refine ⟨Aux, inferInstance, inferInstance, auxEnv, ch, out, hring, by linarith, ?_, ?_⟩
    · intro ι u L s M hs hM X' _ _ B proj hproj
      obtain ⟨cL, hL_ext⟩ := hraisedL L hs hM hproj
      have hprojR : (B.prod auxEnvL).Local A (fun z => proj z.1) := fun _ _ _ h => hproj h.1
      obtain ⟨cR, hR_ext⟩ := hraisedR L hs hM hprojR
      have hprojT : ((B.prod auxEnvL).prod auxEnvR).Local (A.prod auxEnvLR)
          (fun z => (proj z.1.1, eLR.symm (z.1.2, z.2))) := fun I x y h =>
        ⟨hproj h.1.1, (hisoLR I (eLR.symm (x.1.2, x.2)) (eLR.symm (y.1.2, y.2))).mpr
          (by simpa using ⟨h.1.2, h.2⟩)⟩
      obtain ⟨cT, hT_ext⟩ := hraisedT L hs hM hprojT
      have hcomp := (hL_ext.comp hR_ext).comp hT_ext
      let e : Aux ≃ (AuxL × AuxR) × AuxT := e1.trans (Equiv.prodCongr eLR (Equiv.refl AuxT))
      have hiso : auxEnv.IsIso ((auxEnvL.prod auxEnvR).prod auxEnvT) e := fun I x y =>
        ⟨fun h => ⟨(hisoLR I (e1 x).1 (e1 y).1).mp ((hiso1 I x y).mp h).1, ((hiso1 I x y).mp h).2⟩,
         fun h => (hiso1 I x y).mpr ⟨(hisoLR I (e1 x).1 (e1 y).1).mpr h.1, h.2⟩⟩
      let ψ : X' × Aux ≃ ((X' × AuxL) × AuxR) × AuxT :=
        { toFun := fun z => (((z.1, (e z.2).1.1), (e z.2).1.2), (e z.2).2)
          invFun := fun z => (z.1.1.1, e.symm ((z.1.1.2, z.1.2), z.2))
          left_inv := fun ⟨_, _⟩ => by simp
          right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => by simp }
      have hψ_iso' : (B.prod auxEnv).IsIso (((B.prod auxEnvL).prod auxEnvR).prod auxEnvT) ψ :=
        fun I x y =>
          ⟨fun h => ⟨⟨⟨h.1, ((hiso I x.2 y.2).mp h.2).1.1⟩, ((hiso I x.2 y.2).mp h.2).1.2⟩,
              ((hiso I x.2 y.2).mp h.2).2⟩,
           fun h => ⟨h.1.1.1, (hiso I x.2 y.2).mpr ⟨⟨h.1.1.2, h.1.2⟩, h.2⟩⟩⟩
      have hfinal := hcomp.comap_iso ψ hψ_iso'
      have herr_f : s * chL.err + s * chR.err + s * chT.err = s * ch.err := by rw [herr_eq]; ring
      rw [herr_f] at hfinal
      have hread_m :
          ((((((chL.read L s).comap (B := fun _ => B.prod auxEnvL)
              (fun _ z => (proj z.1, z.2))).raise M).comap
              (B := fun _ => (B.prod auxEnvL).prod auxEnvR) (fun _ => Prod.fst) ⊔
            (((chR.read L s).comap (B := fun _ => (B.prod auxEnvL).prod auxEnvR)
              (fun _ z => (proj z.1.1, z.2))).raise M)).comap
              (B := fun _ => ((B.prod auxEnvL).prod auxEnvR).prod auxEnvT) (fun _ => Prod.fst) ⊔
            (((chT.read L s).comap (B := fun _ => ((B.prod auxEnvL).prod auxEnvR).prod auxEnvT)
              (fun _ z => ((proj z.1.1.1, eLR.symm (z.1.1.2, z.1.2)), z.2))).raise M)).comap
            (B := fun _ => B.prod auxEnv) (fun _ => ψ)) =
          ((ch.read L s).comap (B := fun _ => B.prod auxEnv) (fun _ z => (proj z.1, z.2))).raise M := by
        refine Read.ext fun W z hz => ?_
        have hloc_ψ : (B.prod auxEnv).Local (((B.prod auxEnvL).prod auxEnvR).prod auxEnvT) ψ :=
          fun I x y h => (hψ_iso' I x y).mp h
        have hloc_proj : (B.prod auxEnv).Local (A.prod auxEnv) (fun z => (proj z.1, z.2)) :=
          fun _ _ _ h => ⟨hproj h.1, h.2⟩
        have hloc_projL : (B.prod auxEnvL).Local (A.prod auxEnvL) (fun z => (proj z.1, z.2)) :=
          fun _ _ _ h => ⟨hproj h.1, h.2⟩
        have hloc_projR : ((B.prod auxEnvL).prod auxEnvR).Local (A.prod auxEnvR)
            (fun z => (proj z.1.1, z.2)) := fun _ _ _ h => ⟨hproj h.1.1, h.2⟩
        have hloc_projT : (((B.prod auxEnvL).prod auxEnvR).prod auxEnvT).Local
            ((A.prod auxEnvLR).prod auxEnvT)
            (fun z => ((proj z.1.1.1, eLR.symm (z.1.1.2, z.1.2)), z.2)) :=
          fun _ _ _ h => ⟨hprojT h.1, h.2⟩
        rw [World.sees_raise hM, hread1 L s, hreadLR L s,
          World.sees_comap (.of_forall fun _ => hloc_proj),
          World.sees_comap (.of_forall fun _ => hloc_e1),
          World.sees_sup, World.sees_comap (.of_forall fun _ => Env.local_fst),
          World.sees_sup, World.sees_comap (.of_forall fun _ => hloc_L),
          World.sees_comap (.of_forall fun _ => hloc_R),
          World.sees_comap (.of_forall fun _ => hloc_ψ),
          World.sees_sup, World.sees_comap (.of_forall fun _ => Env.local_fst),
          World.sees_sup, World.sees_comap (.of_forall fun _ => Env.local_fst),
          World.sees_raise hM, World.sees_comap (.of_forall fun _ => hloc_projL),
          World.sees_raise hM, World.sees_comap (.of_forall fun _ => hloc_projR),
          World.sees_raise hM, World.sees_comap (.of_forall fun _ => hloc_projT)]
        have he_lr : ∀ y : Aux, eLR.symm ((e y).1.1, (e y).1.2) = (e1 y).1 := fun y => by
          dsimp [e]; simp
        have hT_eq : (fun i w => ((proj (ψ (z i w)).1.1.1,
              eLR.symm ((ψ (z i w)).1.1.2, (ψ (z i w)).1.2)), (ψ (z i w)).2)) =
            (fun i w => ((proj (z i w).1, (e1 (z i w).2).1), (e1 (z i w).2).2)) := by
          funext i w; dsimp [ψ]; rw [he_lr]; rfl
        rw [hT_eq]
        constructor
        · rintro ⟨_, ⟨_, ⟨_, _, hL⟩, _, hR⟩, hasT, hT⟩
          have hAt_ψ : W.At (up M) (fun i w => ψ (z i w)) := by
            simpa using (World.assigns_shift_iff (hz.map (.of_forall fun _ => hloc_ψ))).mp hasT
          have hAt_z : W.At (up M) z :=
            (hAt_ψ.map (fun _ y => ψ.symm y)).congr
              (.of_forall fun _ => funext fun _ => ψ.symm_apply_apply _)
          have hasZ : (W.shift (-up M)).Assigns (fun _ => B.prod auxEnv) z :=
            (World.assigns_shift_iff hz).mpr (by simpa using hAt_z)
          have hasP := hasZ.map (.of_forall fun _ => hloc_proj)
          have hasE1 := hasP.map (.of_forall fun _ => hloc_e1)
          have hasLR := hasE1.map (.of_forall fun _ => Env.local_fst)
          exact ⟨hasZ, hasP, ⟨hasE1, ⟨hasLR, hL⟩, ⟨hasLR, hR⟩⟩, hT⟩
        · rintro ⟨hasZ, _, ⟨_, ⟨_, hL⟩, ⟨_, hR⟩⟩, hT⟩
          have hasψ := hasZ.map (.of_forall fun _ => hloc_ψ)
          have hasLR := hasψ.map (.of_forall fun _ => Env.local_fst)
          have hasL := hasLR.map (.of_forall fun _ => Env.local_fst)
          have hzψ := hz.map (.of_forall fun _ => hloc_ψ)
          have hzLR := hzψ.map (.of_forall fun _ => Env.local_fst)
          exact ⟨hz, ⟨hzψ, ⟨hzLR, hasL, hL⟩, hasLR, hR⟩, hasψ, hT⟩
      rw [hread_m] at hfinal
      exact ⟨cL + cR + cT, hfinal⟩
    · intro ι u L s M hs hM hMH W z hz hAtX
      have h3MH : M ≤ s * (3 * H) := by linarith
      have hAtL := hatL L hs hM h3MH W _ (hseesL L hs W z hz) hAtX
      have hAtR := hatR L hs hM h3MH W _ (hseesR L hs W z hz) hAtX
      have hAtLR : W.At (up M) (fun i w => ((z i w).1, (e1 (z i w).2).1)) := by
        have hp := hAtL.pair hAtR
        exact (hp.map (fun _ y => (y.1.1, eLR.symm (y.1.2, y.2.2)))).congr
          (.of_forall fun i => funext fun w => by simp)
      have hAtT := hatT L hs hM hMH W _ (hseesLR L hs W z hz).2 hAtLR
      exact (hAtT.map (fun _ y => (y.1.1, e1.symm (y.1.2, y.2)))).congr
        (.of_forall fun i => funext fun w => by simp)

/-- Combine a finite family of independent `ShadowChain`s with `RaisedShadowExt` on `A j` into a
single `ShadowChain` on `Env.pi A` preserving independence (`Read.cost_pi`) and `RaisedShadowExt`. -/
lemma exists_pi_shadow {κ : Type} [Fintype κ] [DecidableEq κ]
    {X : κ → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] (A : ∀ j, Env (X j))
    {Aux : κ → Type} [∀ j, Finite (Aux j)] [∀ j, Nonempty (Aux j)] (auxEnv : ∀ j, Env (Aux j))
    (ch : ∀ j, ShadowChain (A j) (Aux j) (auxEnv j))
    (hraised : ∀ j {ι : Type} {u : Ultrafilter ι} (L : Series u) {s M : ℝ},
      0 ≤ s → 0 ≤ M →
      ∀ {X' : Type} [Finite X'] [Nonempty X'] {B : Env X'} {proj : X' → X j},
        B.Local (A j) proj →
        ∃ seed : ℝ, RaisedShadowExt (L := L) (B := B.prod (auxEnv j)) B Prod.fst
          ((((ch j).read L s).comap (fun _ z => (proj z.1, z.2))).raise M) M seed (s * (ch j).err)) :
    ∃ (Aux_all : Type) (_ : Finite Aux_all) (_ : Nonempty Aux_all) (auxEnv_all : Env Aux_all)
      (ch_all : ShadowChain (Env.pi A) Aux_all auxEnv_all) (e : Aux_all ≃ ∀ j, Aux j),
      ch_all.err = ∑ j, (ch j).err ∧
      auxEnv_all.IsIso (Env.pi auxEnv) e ∧
      (∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) (s : ℝ),
        ch_all.read L s =
          (Finset.univ.sup fun j : κ => ((ch j).read L s).comap
            (B := fun _ => Env.pi (fun j => (A j).prod (auxEnv j))) (fun _ y => y j)).comap
            (B := fun _ => (Env.pi A).prod auxEnv_all) (fun _ z j => (z.1 j, e z.2 j))) ∧
      (∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s M : ℝ},
        0 ≤ s → 0 ≤ M →
        ∀ {X' : Type} [Finite X'] [Nonempty X'] {B : Env X'} {proj : X' → ∀ j, X j},
          B.Local (Env.pi A) proj →
          ∃ seed : ℝ, RaisedShadowExt (L := L) (B := B.prod auxEnv_all) B Prod.fst
            (((ch_all.read L s).comap (fun _ z => (proj z.1, z.2))).raise M) M seed (s * ch_all.err)) := by
  -- Induct on `S : Finset κ` for the sub-product over `Sub S := {j : κ // j ∈ S}`.
  have hsub : ∀ S : Finset κ,
      ∃ (AuxS : Type) (_ : Finite AuxS) (_ : Nonempty AuxS) (auxEnvS : Env AuxS)
        (chS : ShadowChain (Env.pi (fun j : {x // x ∈ S} => A j.1)) AuxS auxEnvS)
        (eS : AuxS ≃ ∀ j : {x // x ∈ S}, Aux j.1),
        chS.err = ∑ j ∈ S, (ch j).err ∧
        auxEnvS.IsIso (Env.pi (fun j : {x // x ∈ S} => auxEnv j.1)) eS ∧
        (∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) (s : ℝ),
          chS.read L s =
            (Finset.univ.sup fun j : {x // x ∈ S} => ((ch j.1).read L s).comap
              (B := fun _ => Env.pi (fun j : {x // x ∈ S} => (A j.1).prod (auxEnv j.1)))
              (fun _ y => y j)).comap
              (B := fun _ => (Env.pi (fun j : {x // x ∈ S} => A j.1)).prod auxEnvS)
              (fun _ z j => (z.1 j, eS z.2 j))) ∧
        (∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s M : ℝ},
          0 ≤ s → 0 ≤ M →
          ∀ {X' : Type} [Finite X'] [Nonempty X'] {B : Env X'}
            {proj : X' → ∀ j : {x // x ∈ S}, X j.1},
            B.Local (Env.pi (fun j : {x // x ∈ S} => A j.1)) proj →
            ∃ seed : ℝ, RaisedShadowExt (L := L) (B := B.prod auxEnvS) B Prod.fst
              (((chS.read L s).comap (fun _ z => (proj z.1, z.2))).raise M) M seed (s * chS.err)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      let e0 : Unit ≃ ∀ j : {x // x ∈ (∅ : Finset κ)}, Aux j.1 :=
        { toFun := fun _ j => (Finset.notMem_empty _ j.2).elim
          invFun := fun _ => ()
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun j => (Finset.notMem_empty _ j.2).elim }
      have hiso0 : (Env.atom TreeAngle.allSec Unit).IsIso
          (Env.pi (fun j : {x // x ∈ (∅ : Finset κ)} => auxEnv j.1)) e0 := fun _ _ _ =>
        ⟨fun _ j => (Finset.notMem_empty _ j.2).elim, fun _ _ => rfl⟩
      refine ⟨Unit, inferInstance, inferInstance, Env.atom TreeAngle.allSec Unit,
        ShadowChain.nil, e0, by simp [ShadowChain.err], hiso0, ?_, ?_⟩
      · intro ι u L s
        have hloc : ((Env.pi (fun j : {x // x ∈ (∅ : Finset κ)} => A j.1)).prod
            (Env.atom TreeAngle.allSec Unit)).Local
            (Env.pi (fun j : {x // x ∈ (∅ : Finset κ)} => (A j.1).prod (auxEnv j.1)))
            (fun z j => (z.1 j, e0 z.2 j)) := fun _ _ _ _ j => (Finset.notMem_empty _ j.2).elim
        have huniv0 : (Finset.univ : Finset {x // x ∈ (∅ : Finset κ)}) = ∅ := by
          ext j; exact ⟨fun _ => (Finset.notMem_empty _ j.2).elim, fun h => (Finset.notMem_empty _ h).elim⟩
        rw [huniv0, Finset.sup_empty, Read.comap_bot (.of_forall fun _ => hloc)]
        rfl
      · intro ι u L s M _ hM X' _ _ B proj hproj
        refine ⟨0, ?_⟩
        let φ : X' × Unit ≃ X' := Equiv.prodPUnit X'
        have hiso : (B.prod (Env.atom TreeAngle.allSec Unit)).IsIso B φ :=
          fun _ x y => ⟨fun h => h.1, fun h => ⟨h, fun _ => rfl⟩⟩
        have h := (RaisedShadowExt.refl (L := L) B (M := M)).comap_iso φ hiso
        have heq : ((Read.tap (up M) (fun _ => id) : Read L (fun _ => B)).comap
            (B := fun _ => B.prod (Env.atom TreeAngle.allSec Unit)) (fun _ => φ)) =
            (((ShadowChain.nil (A := Env.pi (fun j : {x // x ∈ (∅ : Finset κ)} => A j.1)).read L s).comap
              (B := fun _ => B.prod (Env.atom TreeAngle.allSec Unit))
              (fun _ (z : X' × Unit) => (proj z.1, z.2))).raise M) := by
          refine Read.ext fun W z hz => ?_
          have hloc_proj : (B.prod (Env.atom TreeAngle.allSec Unit)).Local
              ((Env.pi (fun j : {x // x ∈ (∅ : Finset κ)} => A j.1)).prod
                (Env.atom TreeAngle.allSec Unit))
              (fun z => (proj z.1, z.2)) := fun _ _ _ h' => ⟨hproj h'.1, h'.2⟩
          rw [World.sees_raise hM, World.sees_comap (.of_forall fun _ => hloc_proj),
            World.sees_comap (.of_forall fun _ => fun I x y hxy => (hiso I x y).mp hxy),
            World.sees_tap, ShadowChain.read, World.sees_bot]
          constructor
          · rintro ⟨_, _, hat⟩
            have hat_z : W.At (up M) z :=
              (hat.map (fun _ x => (x, ()))).congr (.of_forall fun _ => funext fun _ => by
                cases z _ _; rfl)
            have has := (World.assigns_shift_iff hz).mpr (by rw [neg_neg]; exact hat_z)
            exact ⟨has, has.map (.of_forall fun _ => hloc_proj)⟩
          · rintro ⟨has, _⟩
            have hat_z : W.At (up M) z := by
              have h1 := (World.assigns_shift_iff hz).mp has
              rwa [neg_neg] at h1
            exact ⟨hz, hz.map (.of_forall fun _ => fun I x y hxy => (hiso I x y).mp hxy),
              hat_z.map (fun _ y => y.1)⟩
        rw [heq] at h
        have h' : RaisedShadowExt (B := B.prod (Env.atom TreeAngle.allSec Unit)) B Prod.fst
            (((ShadowChain.nil (A := Env.pi (fun j : {x // x ∈ (∅ : Finset κ)} => A j.1)).read L s).comap
              (B := fun _ => B.prod (Env.atom TreeAngle.allSec Unit))
              (fun _ (z : X' × Unit) => (proj z.1, z.2))).raise M) M 0 0 := h
        simpa [ShadowChain.err] using h'
    | @insert a T ha ih =>
      obtain ⟨AuxT, _, _, auxEnvT, chT, eT, herrT, hisoT, hreadT, hraisedT⟩ := ih
      let E_ins : Env (∀ j : {x // x ∈ insert a T}, X j.1) :=
        Env.pi (fun j : {x // x ∈ insert a T} => A j.1)
      let E_T : Env (∀ j : {x // x ∈ T}, X j.1) := Env.pi (fun j : {x // x ∈ T} => A j.1)
      have hloc_a : E_ins.Local (A a) (fun x => x ⟨a, Finset.mem_insert_self a T⟩) :=
        fun _ _ _ h => h ⟨a, Finset.mem_insert_self a T⟩
      have hloc_T : E_ins.Local E_T (fun x j => x ⟨j.1, Finset.mem_insert_of_mem j.2⟩) :=
        fun _ _ _ h j => h ⟨j.1, Finset.mem_insert_of_mem j.2⟩
      let chA' := (ch a).pullback hloc_a
      let chT' := chT.pullback hloc_T
      obtain ⟨AuxS, _, _, auxEnvS, chS, eP, _, herrP, hisoP, hreadP⟩ := chA'.exists_prod chT'
      let eS : AuxS ≃ ∀ j : {x // x ∈ insert a T}, Aux j.1 :=
        { toFun := fun y j =>
            if h : j.1 = a then cast (congrArg Aux h.symm) (eP y).1
            else eT (eP y).2 ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩
          invFun := fun f => eP.symm (f ⟨a, Finset.mem_insert_self a T⟩,
            eT.symm fun j => f ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
          left_inv := fun y => by
            apply eP.injective
            simp only [Equiv.apply_symm_apply]
            apply Prod.ext
            · simp
            · apply eT.injective; simp only [Equiv.apply_symm_apply]
              funext j; have hne : j.1 ≠ a := fun he => ha (he ▸ j.2)
              simp [hne]
          right_inv := fun f => by
            funext ⟨jv, hjv⟩
            by_cases h : jv = a
            · subst h; simp
            · simp [h] }
      have hisoS : auxEnvS.IsIso (Env.pi (fun j : {x // x ∈ insert a T} => auxEnv j.1)) eS := by
        intro I x y
        constructor
        · intro h j
          have hp := (hisoP I x y).mp h
          by_cases hj : j.1 = a
          · rcases j with ⟨jv, hjv⟩; dsimp only at hj; subst hj
            simpa [eS] using hp.1
          · simpa [eS, hj] using (hisoT I (eP x).2 (eP y).2).mp hp.2
              ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left hj⟩
        · intro h
          refine (hisoP I x y).mpr ⟨?_, (hisoT I (eP x).2 (eP y).2).mpr fun j => ?_⟩
          · have h0 := h ⟨a, Finset.mem_insert_self a T⟩
            simpa [eS] using h0
          · have hne : j.1 ≠ a := fun he => ha (he ▸ j.2)
            simpa [eS, hne] using h ⟨j.1, Finset.mem_insert_of_mem j.2⟩
      have herrS : chS.err = ∑ j ∈ insert a T, (ch j).err := by
        have h1 : chA'.err = (ch a).err := ShadowChain.pullback_err _ (ch a)
        have h2 : chT'.err = chT.err := ShadowChain.pullback_err _ chT
        rw [herrP, h1, h2, herrT, Finset.sum_insert ha]
      have hreadS : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) (s : ℝ),
          chS.read L s =
            (Finset.univ.sup fun j : {x // x ∈ insert a T} => ((ch j.1).read L s).comap
              (B := fun _ => Env.pi (fun j : {x // x ∈ insert a T} => (A j.1).prod (auxEnv j.1)))
              (fun _ y => y j)).comap
              (B := fun _ => E_ins.prod auxEnvS) (fun _ z j => (z.1 j, eS z.2 j)) := by
        intro ι u L s
        refine Read.ext fun W z hz => ?_
        have hrA' : chA'.read L s = ((ch a).read L s).comap (fun _ z => (z.1 ⟨a, Finset.mem_insert_self a T⟩, z.2)) :=
          ShadowChain.pullback_read L s _ (ch a)
        have hrT' : chT'.read L s = (chT.read L s).comap (fun _ z => (fun j => z.1 ⟨j.1, Finset.mem_insert_of_mem j.2⟩, z.2)) :=
          ShadowChain.pullback_read L s _ chT
        have hloc_p1 : (E_ins.prod auxEnvS).Local (E_ins.prod (auxEnv a)) (fun z => (z.1, (eP z.2).1)) :=
          fun I x y h => ⟨h.1, ((hisoP I x.2 y.2).mp h.2).1⟩
        have hloc_p2 : (E_ins.prod auxEnvS).Local (E_ins.prod auxEnvT) (fun z => (z.1, (eP z.2).2)) :=
          fun I x y h => ⟨h.1, ((hisoP I x.2 y.2).mp h.2).2⟩
        have hloc_a' : (E_ins.prod (auxEnv a)).Local ((A a).prod (auxEnv a))
            (fun z => (z.1 ⟨a, Finset.mem_insert_self a T⟩, z.2)) := fun _ _ _ h => ⟨hloc_a h.1, h.2⟩
        have hloc_T' : (E_ins.prod auxEnvT).Local (E_T.prod auxEnvT)
            (fun z => (fun j => z.1 ⟨j.1, Finset.mem_insert_of_mem j.2⟩, z.2)) := fun _ _ _ h => ⟨hloc_T h.1, h.2⟩
        have hloc_Tpi : (E_T.prod auxEnvT).Local (Env.pi (fun j : {x // x ∈ T} => (A j.1).prod (auxEnv j.1)))
            (fun z j => (z.1 j, eT z.2 j)) := fun I x y h j => ⟨h.1 j, (hisoT I x.2 y.2).mp h.2 j⟩
        have hloc_Spi : (E_ins.prod auxEnvS).Local
            (Env.pi (fun j : {x // x ∈ insert a T} => (A j.1).prod (auxEnv j.1)))
            (fun z j => (z.1 j, eS z.2 j)) := fun I x y h j => ⟨h.1 j, (hisoS I x.2 y.2).mp h.2 j⟩
        rw [hreadP L s, hrA', hrT', hreadT L s, World.sees_sup,
          World.sees_comap (.of_forall fun _ => hloc_p1),
          World.sees_comap (.of_forall fun _ => hloc_a'),
          World.sees_comap (.of_forall fun _ => hloc_p2),
          World.sees_comap (.of_forall fun _ => hloc_T'),
          World.sees_comap (.of_forall fun _ => hloc_Tpi),
          World.sees_finset_sup,
          World.sees_comap (.of_forall fun _ => hloc_Spi),
          World.sees_finset_sup]
        have hloc_evS (j : {x // x ∈ insert a T}) :
            (Env.pi (fun k : {x // x ∈ insert a T} => (A k.1).prod (auxEnv k.1))).Local
              ((A j.1).prod (auxEnv j.1)) (fun y => y j) := fun _ _ _ h => h j
        have hloc_evT (j : {x // x ∈ T}) :
            (Env.pi (fun k : {x // x ∈ T} => (A k.1).prod (auxEnv k.1))).Local
              ((A j.1).prod (auxEnv j.1)) (fun y => y j) := fun _ _ _ h => h j
        constructor
        · rintro ⟨⟨_, _, hA⟩, ⟨_, _, _, _, hT⟩⟩
          refine ⟨hz, hz.map (.of_forall fun _ => hloc_Spi), fun j _ => ?_⟩
          rw [World.sees_comap (.of_forall fun _ => hloc_evS j)]
          refine ⟨hz.map (.of_forall fun _ => hloc_Spi), ?_⟩
          by_cases hj : j.1 = a
          · rcases j with ⟨jv, hjv⟩; dsimp only at hj; subst hj
            simpa [eS] using hA
          · let j' : {x // x ∈ T} := ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left hj⟩
            have hjT := hT j' (Finset.mem_univ _)
            rw [World.sees_comap (.of_forall fun _ => hloc_evT j')] at hjT
            simpa [eS, hj, j'] using hjT.2
        · rintro ⟨_, _, hall⟩
          have hA_j := hall ⟨a, Finset.mem_insert_self a T⟩ (Finset.mem_univ _)
          rw [World.sees_comap (.of_forall fun _ => hloc_evS ⟨a, Finset.mem_insert_self a T⟩)] at hA_j
          have hA : W.Sees ((ch a).read L s) (fun i w => ((z i w).1 ⟨a, Finset.mem_insert_self a T⟩, (eP (z i w).2).1)) := by
            simpa [eS] using hA_j.2
          refine ⟨⟨hz, hz.map (.of_forall fun _ => hloc_p1), hA⟩,
            ⟨hz, hz.map (.of_forall fun _ => hloc_p2),
              (hz.map (.of_forall fun _ => hloc_p2)).map (.of_forall fun _ => hloc_T'),
              ((hz.map (.of_forall fun _ => hloc_p2)).map (.of_forall fun _ => hloc_T')).map
                (.of_forall fun _ => hloc_Tpi), fun j' _ => ?_⟩⟩
          rw [World.sees_comap (.of_forall fun _ => hloc_evT j')]
          refine ⟨((hz.map (.of_forall fun _ => hloc_p2)).map (.of_forall fun _ => hloc_T')).map
              (.of_forall fun _ => hloc_Tpi), ?_⟩
          let j : {x // x ∈ insert a T} := ⟨j'.1, Finset.mem_insert_of_mem j'.2⟩
          have hj_s := hall j (Finset.mem_univ _)
          rw [World.sees_comap (.of_forall fun _ => hloc_evS j)] at hj_s
          have hne : j'.1 ≠ a := fun he => ha (he ▸ j'.2)
          simpa [eS, hne, j] using hj_s.2
      refine ⟨AuxS, inferInstance, inferInstance, auxEnvS, chS, eS, herrS, hisoS, hreadS, ?_⟩
      intro ι u L s M hs hM X' _ _ B proj hproj
      have hprojA : B.Local (A a) (fun x => proj x ⟨a, Finset.mem_insert_self a T⟩) :=
        hloc_a.comp hproj
      obtain ⟨cA, hA_ext⟩ := hraised a L hs hM hprojA
      have hprojT : (B.prod (auxEnv a)).Local E_T
          (fun z j => proj z.1 ⟨j.1, Finset.mem_insert_of_mem j.2⟩) :=
        fun _ _ _ h => hloc_T (hproj h.1)
      obtain ⟨cT, hT_ext⟩ := hraisedT L hs hM hprojT
      have hcomp := hA_ext.comp hT_ext
      let ψ : X' × AuxS ≃ (X' × Aux a) × AuxT :=
        { toFun := fun z => ((z.1, (eP z.2).1), (eP z.2).2)
          invFun := fun z => (z.1.1, eP.symm (z.1.2, z.2))
          left_inv := fun ⟨_, _⟩ => by simp
          right_inv := fun ⟨⟨_, _⟩, _⟩ => by simp }
      have hψ_iso : (B.prod auxEnvS).IsIso ((B.prod (auxEnv a)).prod auxEnvT) ψ := fun I x y =>
        ⟨fun h => ⟨⟨h.1, ((hisoP I x.2 y.2).mp h.2).1⟩, ((hisoP I x.2 y.2).mp h.2).2⟩,
         fun h => ⟨h.1.1, (hisoP I x.2 y.2).mpr ⟨h.1.2, h.2⟩⟩⟩
      have hfinal := hcomp.comap_iso ψ hψ_iso
      have herr_f : s * (ch a).err + s * chT.err = s * chS.err := by
        rw [herrS, Finset.sum_insert ha, herrT]; ring
      rw [herr_f] at hfinal
      have hread_m :
          (((((ch a).read L s).comap (B := fun _ => B.prod (auxEnv a))
              (fun _ z => (proj z.1 ⟨a, Finset.mem_insert_self a T⟩, z.2))).raise M).comap
              (B := fun _ => (B.prod (auxEnv a)).prod auxEnvT) (fun _ => Prod.fst) ⊔
            ((chT.read L s).comap (B := fun _ => (B.prod (auxEnv a)).prod auxEnvT)
              (fun _ z => (fun j => proj z.1.1 ⟨j.1, Finset.mem_insert_of_mem j.2⟩, z.2))).raise M).comap
            (B := fun _ => B.prod auxEnvS) (fun _ => ψ) =
          ((chS.read L s).comap (B := fun _ => B.prod auxEnvS) (fun _ z => (proj z.1, z.2))).raise M := by
        refine Read.ext fun W z hz => ?_
        have hrA' : chA'.read L s = ((ch a).read L s).comap (fun _ z => (z.1 ⟨a, Finset.mem_insert_self a T⟩, z.2)) :=
          ShadowChain.pullback_read L s _ (ch a)
        have hrT' : chT'.read L s = (chT.read L s).comap (fun _ z => (fun j => z.1 ⟨j.1, Finset.mem_insert_of_mem j.2⟩, z.2)) :=
          ShadowChain.pullback_read L s _ chT
        have hloc_ψ : (B.prod auxEnvS).Local ((B.prod (auxEnv a)).prod auxEnvT) ψ :=
          fun I x y h => (hψ_iso I x y).mp h
        have hloc_proj : (B.prod auxEnvS).Local (E_ins.prod auxEnvS) (fun z => (proj z.1, z.2)) :=
          fun _ _ _ h => ⟨hproj h.1, h.2⟩
        have hloc_projA : (B.prod (auxEnv a)).Local ((A a).prod (auxEnv a))
            (fun z => (proj z.1 ⟨a, Finset.mem_insert_self a T⟩, z.2)) :=
          fun _ _ _ h => ⟨hprojA h.1, h.2⟩
        have hloc_projT : ((B.prod (auxEnv a)).prod auxEnvT).Local (E_T.prod auxEnvT)
            (fun z => (fun j => proj z.1.1 ⟨j.1, Finset.mem_insert_of_mem j.2⟩, z.2)) :=
          fun _ _ _ h => ⟨hprojT h.1, h.2⟩
        have hloc_p1 : (E_ins.prod auxEnvS).Local (E_ins.prod (auxEnv a)) (fun z => (z.1, (eP z.2).1)) :=
          fun I x y h => ⟨h.1, ((hisoP I x.2 y.2).mp h.2).1⟩
        have hloc_p2 : (E_ins.prod auxEnvS).Local (E_ins.prod auxEnvT) (fun z => (z.1, (eP z.2).2)) :=
          fun I x y h => ⟨h.1, ((hisoP I x.2 y.2).mp h.2).2⟩
        have hloc_a' : (E_ins.prod (auxEnv a)).Local ((A a).prod (auxEnv a))
            (fun z => (z.1 ⟨a, Finset.mem_insert_self a T⟩, z.2)) := fun _ _ _ h => ⟨hloc_a h.1, h.2⟩
        have hloc_T' : (E_ins.prod auxEnvT).Local (E_T.prod auxEnvT)
            (fun z => (fun j => z.1 ⟨j.1, Finset.mem_insert_of_mem j.2⟩, z.2)) := fun _ _ _ h => ⟨hloc_T h.1, h.2⟩
        rw [World.sees_raise hM, hreadP L s, hrA', hrT',
          World.sees_comap (.of_forall fun _ => hloc_proj),
          World.sees_sup,
          World.sees_comap (.of_forall fun _ => hloc_p1),
          World.sees_comap (.of_forall fun _ => hloc_a'),
          World.sees_comap (.of_forall fun _ => hloc_p2),
          World.sees_comap (.of_forall fun _ => hloc_T'),
          World.sees_comap (.of_forall fun _ => hloc_ψ),
          World.sees_sup,
          World.sees_comap (.of_forall fun _ => Env.local_fst),
          World.sees_raise hM, World.sees_comap (.of_forall fun _ => hloc_projA),
          World.sees_raise hM, World.sees_comap (.of_forall fun _ => hloc_projT)]
        constructor
        · rintro ⟨_, ⟨_, _, hA⟩, hasT, hT⟩
          have hAt_ψ : W.At (up M) (fun i w => ψ (z i w)) := by
            simpa using (World.assigns_shift_iff (hz.map (.of_forall fun _ => hloc_ψ))).mp hasT
          have hAt_z : W.At (up M) z :=
            (hAt_ψ.map (fun _ y => ψ.symm y)).congr
              (.of_forall fun _ => funext fun _ => ψ.symm_apply_apply _)
          have hasZ : (W.shift (-up M)).Assigns (fun _ => B.prod auxEnvS) z :=
            (World.assigns_shift_iff hz).mpr (by simpa using hAt_z)
          have hasP := hasZ.map (.of_forall fun _ => hloc_proj)
          exact ⟨hasZ, ⟨hasP, hasP.map (.of_forall fun _ => hloc_p1), hA⟩,
            ⟨hasP, hasP.map (.of_forall fun _ => hloc_p2), hT⟩⟩
        · rintro ⟨hasZ, ⟨_, _, hA⟩, ⟨_, _, hT⟩⟩
          have hasψ := hasZ.map (.of_forall fun _ => hloc_ψ)
          have hasA := hasψ.map (.of_forall fun _ => Env.local_fst)
          have hzψ := hz.map (.of_forall fun _ => hloc_ψ)
          exact ⟨hz, ⟨hzψ, hasA, hA⟩, hasψ, hT⟩
      rw [hread_m] at hfinal
      exact ⟨cA + cT, hfinal⟩
  obtain ⟨AuxU, _, _, auxEnvU, chU, eU, herrU, hisoU, hreadU, hraisedU⟩ := hsub Finset.univ
  have hloc_toU : (Env.pi A).Local (Env.pi (fun j : {x // x ∈ (Finset.univ : Finset κ)} => A j.1))
      (fun x j => x j.1) := fun _ _ _ h j => h j.1
  let ch_all := chU.pullback hloc_toU
  let e : AuxU ≃ ∀ j : κ, Aux j :=
    { toFun := fun y j => eU y ⟨j, Finset.mem_univ j⟩
      invFun := fun f => eU.symm (fun j => f j.1)
      left_inv := fun y => by apply eU.injective; simp
      right_inv := fun f => by funext j; simp }
  have hiso : auxEnvU.IsIso (Env.pi auxEnv) e := fun I x y =>
    ⟨fun h j => (hisoU I x y).mp h ⟨j, Finset.mem_univ j⟩,
     fun h => (hisoU I x y).mpr fun j => h j.1⟩
  have herr_all : ch_all.err = ∑ j, (ch j).err := by
    have h1 : ch_all.err = chU.err := ShadowChain.pullback_err _ chU
    rw [h1, herrU]
  refine ⟨AuxU, inferInstance, inferInstance, auxEnvU, ch_all, e, herr_all, hiso, ?_, ?_⟩
  · intro ι u L s
    refine Read.ext fun W z hz => ?_
    have hr : ch_all.read L s = (chU.read L s).comap (fun _ z => (fun j => z.1 j.1, z.2)) :=
      ShadowChain.pullback_read L s _ chU
    have hloc1 : ((Env.pi A).prod auxEnvU).Local
        ((Env.pi (fun j : {x // x ∈ (Finset.univ : Finset κ)} => A j.1)).prod auxEnvU)
        (fun z => (fun j => z.1 j.1, z.2)) := fun _ _ _ h => ⟨hloc_toU h.1, h.2⟩
    have hloc2 : ((Env.pi (fun j : {x // x ∈ (Finset.univ : Finset κ)} => A j.1)).prod auxEnvU).Local
        (Env.pi (fun j : {x // x ∈ (Finset.univ : Finset κ)} => (A j.1).prod (auxEnv j.1)))
        (fun z j => (z.1 j, eU z.2 j)) := fun I x y h j => ⟨h.1 j, (hisoU I x.2 y.2).mp h.2 j⟩
    have hloc3 : ((Env.pi A).prod auxEnvU).Local (Env.pi (fun j => (A j).prod (auxEnv j)))
        (fun z j => (z.1 j, e z.2 j)) := fun I x y h j => ⟨h.1 j, (hiso I x.2 y.2).mp h.2 j⟩
    rw [hr, hreadU L s, World.sees_comap (.of_forall fun _ => hloc1),
      World.sees_comap (.of_forall fun _ => hloc2), World.sees_finset_sup,
      World.sees_comap (.of_forall fun _ => hloc3), World.sees_finset_sup]
    have hloc_evK (j : κ) :
        (Env.pi (fun k => (A k).prod (auxEnv k))).Local ((A j).prod (auxEnv j)) (fun y => y j) :=
      fun _ _ _ h => h j
    have hloc_evU (j : {x // x ∈ (Finset.univ : Finset κ)}) :
        (Env.pi (fun k : {x // x ∈ (Finset.univ : Finset κ)} => (A k.1).prod (auxEnv k.1))).Local
          ((A j.1).prod (auxEnv j.1)) (fun y => y j) :=
      fun _ _ _ h => h j
    constructor
    · rintro ⟨_, _, _, hU⟩
      refine ⟨hz, hz.map (.of_forall fun _ => hloc3), fun j _ => ?_⟩
      rw [World.sees_comap (.of_forall fun _ => hloc_evK j)]
      have h1 := hU ⟨j, Finset.mem_univ j⟩ (Finset.mem_univ _)
      rw [World.sees_comap (.of_forall fun _ => hloc_evU ⟨j, Finset.mem_univ j⟩)] at h1
      exact ⟨hz.map (.of_forall fun _ => hloc3), h1.2⟩
    · rintro ⟨_, _, hAll⟩
      refine ⟨hz, hz.map (.of_forall fun _ => hloc1),
        (hz.map (.of_forall fun _ => hloc1)).map (.of_forall fun _ => hloc2), fun j _ => ?_⟩
      rw [World.sees_comap (.of_forall fun _ => hloc_evU j)]
      have h1 := hAll j.1 (Finset.mem_univ _)
      rw [World.sees_comap (.of_forall fun _ => hloc_evK j.1)] at h1
      exact ⟨(hz.map (.of_forall fun _ => hloc1)).map (.of_forall fun _ => hloc2), h1.2⟩
  · intro ι u L s M hs hM X' _ _ B proj hproj
    obtain ⟨seed, hre⟩ := hraisedU L hs hM (hloc_toU.comp hproj)
    have herr_eq : chU.err = ch_all.err := (ShadowChain.pullback_err _ chU).symm
    rw [herr_eq] at hre
    have hlocA : ((Env.pi A).prod auxEnvU).Local
        ((Env.pi (fun j : {x // x ∈ (Finset.univ : Finset κ)} => A j.1)).prod auxEnvU)
        (fun z => (fun j => z.1 j.1, z.2)) := fun _ _ _ h => ⟨hloc_toU h.1, h.2⟩
    have hlocB : (B.prod auxEnvU).Local ((Env.pi A).prod auxEnvU) (fun z => (proj z.1, z.2)) :=
      fun _ _ _ h => ⟨hproj h.1, h.2⟩
    have hr : (ch_all.read L s).comap (B := fun _ => B.prod auxEnvU) (fun _ z => (proj z.1, z.2)) =
        (chU.read L s).comap (B := fun _ => B.prod auxEnvU)
          (fun _ z => (((fun (x : ∀ j : κ, X j) (j : {x // x ∈ (Finset.univ : Finset κ)}) => x j.1) ∘ proj) z.1, z.2)) := by
      have h1 : ch_all.read L s = (chU.read L s).comap (fun _ z => (fun j => z.1 j.1, z.2)) :=
        ShadowChain.pullback_read L s _ chU
      rw [h1, Read.comap_comap (.of_forall fun _ => hlocA) (.of_forall fun _ => hlocB)]
      rfl
    rw [← hr] at hre
    exact ⟨seed, hre⟩

/-- Unified `z = 0` raised diamond bridge: compares a shifted cost at height `M ≥ 0` on a high-ceiling
shadow `ch₁` against an unshifted incremental cost on a low-ceiling shadow `ch₂` having
`RaisedShadowExt`. -/
lemma raised_diamond_cost_eq {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X Aux₁ Aux₂ : Type} [Finite X] [Nonempty X] [Finite Aux₁] [Nonempty Aux₁]
    [Finite Aux₂] [Nonempty Aux₂]
    {A : Env X} {auxEnv₁ : Env Aux₁} {auxEnv₂ : Env Aux₂}
    {ch₁ : ShadowChain A Aux₁ auxEnv₁} {ch₂ : ShadowChain A Aux₂ auxEnv₂}
    {Q₁ : Read L (fun _ => A.prod auxEnv₁)} {Q₂ : Read L (fun _ => A.prod auxEnv₂)}
    {s M : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M)
    (hraise₂ : ∃ seed : ℝ, RaisedShadowExt (L := L) (B := (A.prod auxEnv₁).prod auxEnv₂)
      (A.prod auxEnv₁) Prod.fst
      (((ch₂.read L s).comap (fun _ z => (z.1.1, z.2))).raise M) M seed (s * ch₂.err))
    (hat₁ : ∀ (W : World L) (z : W.Val (fun _ => X × Aux₁)),
      W.Sees (ch₁.read L s) z → W.At (up M) (fun i w => (z i w).1) → W.At (up M) z)
    (hequiv : ∀ (W : World L) (z : W.Val (fun _ => (X × Aux₁) × Aux₂)),
      W.Sees (ch₁.read L s) (fun i w => (z i w).1) →
      W.Sees ((ch₂.read L s).raise M) (fun i w => ((z i w).1.1, (z i w).2)) →
      (W.Sees Q₁ (fun i w => (z i w).1) ↔
        W.Sees (Q₂.raise M) (fun i w => ((z i w).1.1, (z i w).2)))) :
    let T_M : Read L (fun _ => A) := Read.tap (up M) (fun _ => id)
    let lhs := (Q₁ ⊔ T_M.left (fun _ => auxEnv₁) ⊔ ch₁.read L s).cost -
      T_M.cost - Asymptotic.const u (s * ch₁.seed)
    let rhs := (Q₂ ⊔ ch₂.read L s).cost - (ch₂.read L s).cost
    rhs - Asymptotic.const u (s * ch₁.err + s * ch₂.err) ≤ lhs ∧
    lhs ≤ rhs + Asymptotic.const u (2 * s * ch₁.err + s * ch₂.err) := by
  intro T_M lhs rhs
  obtain ⟨c₂, hre₂⟩ := hraise₂
  let R₁ : Read L (fun _ => A.prod auxEnv₁) := Q₁ ⊔ T_M.left (fun _ => auxEnv₁) ⊔ ch₁.read L s
  let B₁ : Read L (fun _ => A.prod auxEnv₁) := T_M.left (fun _ => auxEnv₁) ⊔ ch₁.read L s
  let e₂ : Read L (fun _ => (A.prod auxEnv₁).prod auxEnv₂) :=
    ((ch₂.read L s).comap (fun _ z => (z.1.1, z.2))).raise M
  have hB₁_tap : Read.tap (up M) (fun _ => id) ≤ B₁ := by
    refine Read.le_iff.mpr fun W z hz => ?_
    have h1 := ((World.sees_comap (.of_forall fun _ => Env.local_fst)).mp (World.sees_sup.mp hz).1).2
    have hAtX := (World.sees_tap.mp h1).2
    exact World.sees_tap.mpr ⟨hz.assigns, hat₁ W z (World.sees_sup.mp hz).2 hAtX⟩
  have hR₁_tap : Read.tap (up M) (fun _ => id) ≤ R₁ := by
    refine hB₁_tap.trans (sup_le (le_sup_of_le_left le_sup_right) le_sup_right)
  have hR₁_ge := hre₂.cost_ge R₁ hR₁_tap
  have hR₁_le := hre₂.cost_le R₁ hR₁_tap
  have hB₁_ge := hre₂.cost_ge B₁ hB₁_tap
  have hB₁_le := hre₂.cost_le B₁ hB₁_tap
  have hext₁ := ch₁.shadowExt L hs
  have hB₁_sge := hext₁.cost_ge T_M
  have hB₁_sle := hext₁.cost_le T_M
  -- Swap `((X × Aux₁) × Aux₂) ≃ ((X × Aux₂) × Aux₁)` to eliminate `ch₁` via `ch₁.pullback Env.local_fst`.
  let swap : (X × Aux₁) × Aux₂ ≃ (X × Aux₂) × Aux₁ :=
    { toFun := fun z => ((z.1.1, z.2), z.1.2)
      invFun := fun z => ((z.1.1, z.2), z.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hswap_iso : ((A.prod auxEnv₁).prod auxEnv₂).IsIso ((A.prod auxEnv₂).prod auxEnv₁) swap :=
    fun _ _ _ => ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  have hswap_loc : ((A.prod auxEnv₁).prod auxEnv₂).Local ((A.prod auxEnv₂).prod auxEnv₁) swap :=
    fun I x y h => (hswap_iso I x y).mp h
  let ch₁' : ShadowChain (A.prod auxEnv₂) Aux₁ auxEnv₁ := ch₁.pullback Env.local_fst
  have hext₁' := ch₁'.shadowExt L hs
  have hseed₁' : ch₁'.seed = ch₁.seed := ShadowChain.pullback_seed _ ch₁
  have herr₁' : ch₁'.err = ch₁.err := ShadowChain.pullback_err _ ch₁
  have hread₁' : ch₁'.read L s = (ch₁.read L s).comap (fun _ z => (z.1.1, z.2)) :=
    ShadowChain.pullback_read L s _ ch₁
  rw [hseed₁', herr₁', hread₁'] at hext₁'
  have hloc_p2 : ((A.prod auxEnv₁).prod auxEnv₂).Local (A.prod auxEnv₂) (fun z => (z.1.1, z.2)) :=
    fun _ _ _ h => ⟨h.1.1, h.2⟩
  have hRtop_eq : R₁.left (fun _ => auxEnv₂) ⊔ e₂ =
      (((Q₂ ⊔ ch₂.read L s).raise M).left (fun _ => auxEnv₁) ⊔
        (ch₁.read L s).comap (fun _ z => (z.1.1, z.2))).comap (fun _ => swap) := by
    refine Read.ext fun W z hz => ?_
    have hassigns2 : W.Assigns (fun _ => A.prod auxEnv₂) (fun i w => ((z i w).1.1, (z i w).2)) :=
      hz.map (.of_forall fun _ => hloc_p2)
    have hassigns1 : W.Assigns (fun _ => A.prod auxEnv₁) (fun i w => (z i w).1) :=
      hz.map (.of_forall fun _ => Env.local_fst)
    have hloc_s1 : ((A.prod auxEnv₂).prod auxEnv₁).Local (A.prod auxEnv₁) (fun z => (z.1.1, z.2)) :=
      fun _ _ _ h => ⟨h.1.1, h.2⟩
    rw [World.sees_sup, World.sees_comap (.of_forall fun _ => Env.local_fst),
      World.sees_sup, World.sees_sup, World.sees_comap (.of_forall fun _ => Env.local_fst),
      World.sees_tap, World.sees_raise hM, World.sees_comap (.of_forall fun _ => hloc_p2),
      World.sees_comap (.of_forall fun _ => hswap_loc), World.sees_sup,
      World.sees_comap (.of_forall fun _ => Env.local_fst), World.sees_raise hM, World.sees_sup,
      World.sees_comap (.of_forall fun _ => hloc_s1)]
    constructor
    · rintro ⟨⟨_, ⟨hQ1, _, _⟩, hch1⟩, hasZ, hch2⟩
      have hch2_r : W.Sees ((ch₂.read L s).raise M) (fun i w => ((z i w).1.1, (z i w).2)) := by
        rwa [World.sees_raise hM]
      have hQ2_r := (hequiv W z hch1 hch2_r).mp hQ1
      rw [World.sees_raise hM] at hQ2_r
      exact ⟨hz, ⟨hz.map (.of_forall fun _ => hswap_loc), hQ2_r, hch2⟩,
        hz.map (.of_forall fun _ => hswap_loc), hch1⟩
    · rintro ⟨_, ⟨_, hQ2, hch2⟩, _, hch1⟩
      have hch2_r : W.Sees ((ch₂.read L s).raise M) (fun i w => ((z i w).1.1, (z i w).2)) := by
        rwa [World.sees_raise hM]
      have hQ2_r : W.Sees (Q₂.raise M) (fun i w => ((z i w).1.1, (z i w).2)) := by
        rwa [World.sees_raise hM]
      have hQ1 := (hequiv W z hch1 hch2_r).mpr hQ2_r
      have hAt_2 : W.At (up M) (fun i w => ((z i w).1.1, (z i w).2)) := by
        simpa using (World.assigns_shift_iff hassigns2).mp hch2.assigns
      have hAt_X : W.At (up M) (fun i w => (z i w).1.1) := hAt_2.map (fun _ y => y.1)
      have hAt_1 : W.At (up M) (fun i w => (z i w).1) := hat₁ W _ hch1 hAt_X
      have hAt_z : W.At (up M) z :=
        (hAt_1.pair (hAt_2.map (fun _ y => y.2))).congr
          (.of_forall fun _ => funext fun _ => rfl)
      have hasZ : (W.shift (-up M)).Assigns (fun _ => (A.prod auxEnv₁).prod auxEnv₂) z :=
        (World.assigns_shift_iff hz).mpr (by simpa using hAt_z)
      exact ⟨⟨hz, ⟨hQ1, hassigns1, hassigns1.map (.of_forall fun _ => Env.local_fst), hAt_X⟩, hch1⟩,
        hasZ, hch2⟩
  have hBtop_eq : B₁.left (fun _ => auxEnv₂) ⊔ e₂ =
      (((ch₂.read L s).raise M).left (fun _ => auxEnv₁) ⊔
        (ch₁.read L s).comap (fun _ z => (z.1.1, z.2))).comap (fun _ => swap) := by
    refine Read.ext fun W z hz => ?_
    have hassigns2 : W.Assigns (fun _ => A.prod auxEnv₂) (fun i w => ((z i w).1.1, (z i w).2)) :=
      hz.map (.of_forall fun _ => hloc_p2)
    have hassigns1 : W.Assigns (fun _ => A.prod auxEnv₁) (fun i w => (z i w).1) :=
      hz.map (.of_forall fun _ => Env.local_fst)
    have hloc_s1 : ((A.prod auxEnv₂).prod auxEnv₁).Local (A.prod auxEnv₁) (fun z => (z.1.1, z.2)) :=
      fun _ _ _ h => ⟨h.1.1, h.2⟩
    rw [World.sees_sup, World.sees_comap (.of_forall fun _ => Env.local_fst),
      World.sees_sup, World.sees_comap (.of_forall fun _ => Env.local_fst),
      World.sees_tap, World.sees_raise hM, World.sees_comap (.of_forall fun _ => hloc_p2),
      World.sees_comap (.of_forall fun _ => hswap_loc), World.sees_sup,
      World.sees_comap (.of_forall fun _ => Env.local_fst), World.sees_raise hM,
      World.sees_comap (.of_forall fun _ => hloc_s1)]
    constructor
    · rintro ⟨⟨_, ⟨_, _⟩, hch1⟩, _, hch2⟩
      exact ⟨hz, ⟨hz.map (.of_forall fun _ => hswap_loc), hch2⟩,
        hz.map (.of_forall fun _ => hswap_loc), hch1⟩
    · rintro ⟨_, ⟨_, hch2⟩, _, hch1⟩
      have hAt_2 : W.At (up M) (fun i w => ((z i w).1.1, (z i w).2)) := by
        simpa using (World.assigns_shift_iff hassigns2).mp hch2.assigns
      have hAt_X : W.At (up M) (fun i w => (z i w).1.1) := hAt_2.map (fun _ y => y.1)
      have hAt_1 : W.At (up M) (fun i w => (z i w).1) := hat₁ W _ hch1 hAt_X
      have hAt_z : W.At (up M) z :=
        (hAt_1.pair (hAt_2.map (fun _ y => y.2))).congr
          (.of_forall fun _ => funext fun _ => rfl)
      have hasZ : (W.shift (-up M)).Assigns (fun _ => (A.prod auxEnv₁).prod auxEnv₂) z :=
        (World.assigns_shift_iff hz).mpr (by simpa using hAt_z)
      exact ⟨⟨hz, ⟨hassigns1, hassigns1.map (.of_forall fun _ => Env.local_fst), hAt_X⟩, hch1⟩,
        hasZ, hch2⟩
  have hRtop_ge : ((Q₂ ⊔ ch₂.read L s).raise M).cost + Asymptotic.const u (s * ch₁.seed) ≤
      (R₁.left (fun _ => auxEnv₂) ⊔ e₂).cost := by
    rw [hRtop_eq, Read.cost_comap (.of_forall fun _ => hswap_iso)]
    exact hext₁'.cost_ge ((Q₂ ⊔ ch₂.read L s).raise M)
  have hRtop_le : (R₁.left (fun _ => auxEnv₂) ⊔ e₂).cost ≤
      ((Q₂ ⊔ ch₂.read L s).raise M).cost + Asymptotic.const u (s * ch₁.seed + s * ch₁.err) := by
    rw [hRtop_eq, Read.cost_comap (.of_forall fun _ => hswap_iso)]
    exact hext₁'.cost_le ((Q₂ ⊔ ch₂.read L s).raise M)
  have hBtop_ge : ((ch₂.read L s).raise M).cost + Asymptotic.const u (s * ch₁.seed) ≤
      (B₁.left (fun _ => auxEnv₂) ⊔ e₂).cost := by
    rw [hBtop_eq, Read.cost_comap (.of_forall fun _ => hswap_iso)]
    exact hext₁'.cost_ge ((ch₂.read L s).raise M)
  have hBtop_le : (B₁.left (fun _ => auxEnv₂) ⊔ e₂).cost ≤
      ((ch₂.read L s).raise M).cost + Asymptotic.const u (s * ch₁.seed + s * ch₁.err) := by
    rw [hBtop_eq, Read.cost_comap (.of_forall fun _ => hswap_iso)]
    exact hext₁'.cost_le ((ch₂.read L s).raise M)
  have hraise_sub : ((Q₂ ⊔ ch₂.read L s).raise M).cost - ((ch₂.read L s).raise M).cost = rhs :=
    Read.cost_raise_sub (Q₂ ⊔ ch₂.read L s) (ch₂.read L s) hM
  -- Combine the inequalities using `add_le_add` + `abel`.
  have hconst_add (a b : ℝ) : Asymptotic.const u (a + b) =
      Asymptotic.const u a + Asymptotic.const u b := map_add _ a b
  have h2err : Asymptotic.const u (2 * s * ch₁.err + s * ch₂.err) =
      Asymptotic.const u (s * ch₁.err) + Asymptotic.const u (s * ch₁.err) +
        Asymptotic.const u (s * ch₂.err) := by
    rw [← map_add, ← map_add]; congr 1; ring
  constructor
  · -- Lower bound: `rhs - const u (s * ch₁.err + s * ch₂.err) ≤ lhs`
    have hsum := add_le_add (add_le_add hRtop_ge hBtop_le) (add_le_add hR₁_le hB₁_sge)
    have hsum' := add_le_add hsum hB₁_ge
    rw [hconst_add (s * ch₁.seed) (s * ch₁.err), hconst_add c₂ (s * ch₂.err)] at hsum'
    rw [hconst_add (s * ch₁.err) (s * ch₂.err)]
    refine le_of_add_le_add_right
      (a := ((ch₂.read L s).raise M).cost + (R₁.left (fun _ => auxEnv₂) ⊔ e₂).cost +
        (B₁.left (fun _ => auxEnv₂) ⊔ e₂).cost + B₁.cost + T_M.cost +
        Asymptotic.const u (s * ch₁.seed) + Asymptotic.const u (s * ch₁.seed) +
        Asymptotic.const u c₂ + Asymptotic.const u (s * ch₁.err) +
        Asymptotic.const u (s * ch₂.err)) ?_
    rw [← hraise_sub]
    dsimp only [lhs]
    have hl : ((Q₂ ⊔ ch₂.read L s).raise M).cost - ((ch₂.read L s).raise M).cost -
          (Asymptotic.const u (s * ch₁.err) + Asymptotic.const u (s * ch₂.err)) +
          (((ch₂.read L s).raise M).cost + (R₁.left (fun _ => auxEnv₂) ⊔ e₂).cost +
            (B₁.left (fun _ => auxEnv₂) ⊔ e₂).cost + B₁.cost + T_M.cost +
            Asymptotic.const u (s * ch₁.seed) + Asymptotic.const u (s * ch₁.seed) +
            Asymptotic.const u c₂ + Asymptotic.const u (s * ch₁.err) +
            Asymptotic.const u (s * ch₂.err)) =
        (((Q₂ ⊔ ch₂.read L s).raise M).cost + Asymptotic.const u (s * ch₁.seed) +
          (B₁.left (fun _ => auxEnv₂) ⊔ e₂).cost) +
          ((R₁.left (fun _ => auxEnv₂) ⊔ e₂).cost + (T_M.cost + Asymptotic.const u (s * ch₁.seed))) +
          (B₁.cost + Asymptotic.const u c₂) := by abel
    have hr : R₁.cost - T_M.cost - Asymptotic.const u (s * ch₁.seed) +
          (((ch₂.read L s).raise M).cost + (R₁.left (fun _ => auxEnv₂) ⊔ e₂).cost +
            (B₁.left (fun _ => auxEnv₂) ⊔ e₂).cost + B₁.cost + T_M.cost +
            Asymptotic.const u (s * ch₁.seed) + Asymptotic.const u (s * ch₁.seed) +
            Asymptotic.const u c₂ + Asymptotic.const u (s * ch₁.err) +
            Asymptotic.const u (s * ch₂.err)) =
        ((R₁.left (fun _ => auxEnv₂) ⊔ e₂).cost +
          (((ch₂.read L s).raise M).cost + (Asymptotic.const u (s * ch₁.seed) + Asymptotic.const u (s * ch₁.err)))) +
          ((R₁.cost + (Asymptotic.const u c₂ + Asymptotic.const u (s * ch₂.err))) + B₁.cost) +
          (B₁.left (fun _ => auxEnv₂) ⊔ e₂).cost := by abel
    rw [hl, hr]
    exact hsum'
  · -- Upper bound: `lhs ≤ rhs + const u (2 * s * ch₁.err + s * ch₂.err)`
    have hsum := add_le_add (add_le_add hR₁_ge hB₁_le) (add_le_add hRtop_le hBtop_ge)
    have hsum' := add_le_add hsum hB₁_sle
    rw [hconst_add (s * ch₁.seed) (s * ch₁.err), hconst_add c₂ (s * ch₂.err)] at hsum'
    rw [h2err]
    refine le_of_add_le_add_right
      (a := ((ch₂.read L s).raise M).cost + (R₁.left (fun _ => auxEnv₂) ⊔ e₂).cost +
        (B₁.left (fun _ => auxEnv₂) ⊔ e₂).cost + B₁.cost + T_M.cost +
        Asymptotic.const u (s * ch₁.seed) + Asymptotic.const u (s * ch₁.seed) +
        Asymptotic.const u c₂) ?_
    rw [← hraise_sub]
    dsimp only [lhs]
    have hl : R₁.cost - T_M.cost - Asymptotic.const u (s * ch₁.seed) +
          (((ch₂.read L s).raise M).cost + (R₁.left (fun _ => auxEnv₂) ⊔ e₂).cost +
            (B₁.left (fun _ => auxEnv₂) ⊔ e₂).cost + B₁.cost + T_M.cost +
            Asymptotic.const u (s * ch₁.seed) + Asymptotic.const u (s * ch₁.seed) +
            Asymptotic.const u c₂) =
        ((R₁.cost + Asymptotic.const u c₂) + (B₁.left (fun _ => auxEnv₂) ⊔ e₂).cost) +
          ((R₁.left (fun _ => auxEnv₂) ⊔ e₂).cost +
            (((ch₂.read L s).raise M).cost + Asymptotic.const u (s * ch₁.seed))) +
          B₁.cost := by abel
    have hr : ((Q₂ ⊔ ch₂.read L s).raise M).cost - ((ch₂.read L s).raise M).cost +
          (Asymptotic.const u (s * ch₁.err) + Asymptotic.const u (s * ch₁.err) +
            Asymptotic.const u (s * ch₂.err)) +
          (((ch₂.read L s).raise M).cost + (R₁.left (fun _ => auxEnv₂) ⊔ e₂).cost +
            (B₁.left (fun _ => auxEnv₂) ⊔ e₂).cost + B₁.cost + T_M.cost +
            Asymptotic.const u (s * ch₁.seed) + Asymptotic.const u (s * ch₁.seed) +
            Asymptotic.const u c₂) =
        ((R₁.left (fun _ => auxEnv₂) ⊔ e₂).cost +
          (B₁.cost + (Asymptotic.const u c₂ + Asymptotic.const u (s * ch₂.err)))) +
          ((((Q₂ ⊔ ch₂.read L s).raise M).cost +
            (Asymptotic.const u (s * ch₁.seed) + Asymptotic.const u (s * ch₁.err))) +
            (B₁.left (fun _ => auxEnv₂) ⊔ e₂).cost) +
          (T_M.cost + (Asymptotic.const u (s * ch₁.seed) + Asymptotic.const u (s * ch₁.err))) := by abel
    rw [hl, hr]
    exact hsum'

/-! ### 7.5 · Ideal grading, quotient reductions, and graded `TreeEval` -/

section IdealAlgebra

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
lemma idealT_antitone (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K} (hδ : δ ∈ v.asIdeal)
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    idealT v q hδ d₂ ≤ idealT v q hδ d₁ := by
  intro x hx j
  have hle : expOf q d₁ j ≤ expOf q d₂ j := by
    rw [expOf_le_iff]
    exact hd.trans ((expOf_le_iff d₂ _ j).mp le_rfl)
  exact Ideal.pow_le_pow_right hle (hx j)

omit [NumberField K] in
lemma idealT_mul_mem (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K} (hδ : δ ∈ v.asIdeal)
    {d₁ d₂ : ℕ} {x y : BatchRing K q δ}
    (hx : x ∈ idealT v q hδ d₁) (hy : y ∈ idealT v q hδ d₂) :
    x * y ∈ idealT v q hδ (d₁ + d₂) := by
  intro k
  rw [BatchRing.mul_coeff]
  refine Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ => ?_
  rw [BatchRing.twist_eq_mod]
  split_ifs with hmod
  · have hpow : expOf q (d₁ + d₂) k ≤ (i.val + j.val) / q + expOf q d₁ i + expOf q d₂ j := by
      rw [expOf_le_iff]
      have hdiv : q * ((i.val + j.val) / q) + k.val = i.val + j.val := by
        rw [← hmod]; exact Nat.div_add_mod _ _
      have h1 : d₁ ≤ q * expOf q d₁ i + i.val := (expOf_le_iff d₁ _ i).mp le_rfl
      have h2 : d₂ ≤ q * expOf q d₂ j + j.val := (expOf_le_iff d₂ _ j).mp le_rfl
      nlinarith
    refine Ideal.pow_le_pow_right hpow ?_
    rw [pow_add, pow_add, ← mul_assoc]
    exact Ideal.mul_mem_mul
      (Ideal.mul_mem_mul (Ideal.pow_mem_pow hδ _) (hx i)) (hy j)
  · rw [zero_mul]; exact Ideal.zero_mem _

omit [NumberField K] in
lemma Tpow_mem_idealT (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K} (hδ : δ ∈ v.asIdeal) (n : ℕ) :
    (BatchRing.Tpow n : BatchRing K q δ) ∈ idealT v q hδ n := by
  have h1 := batchQuotMk_Tpow_eq_zero v q hδ (K_len := n) (n := n) le_rfl (1 : 𝓞 K)
  rw [map_one, one_mul, batchQuotMk, Ideal.Quotient.eq_zero_iff_mem] at h1
  exact h1

/-- Canonical truncation homomorphism `ℬ_v / (T^{d₂}) →+* ℬ_v / (T^{d₁})` for `d₁ ≤ d₂`. -/
def truncQuot (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K} (hδ : δ ∈ v.asIdeal)
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    BatchQuot v q hδ d₂ →+* BatchQuot v q hδ d₁ :=
  Ideal.Quotient.factor (idealT_antitone v q hδ hd)

omit [NumberField K] in
lemma truncQuot_mk (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K} (hδ : δ ∈ v.asIdeal)
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (x : BatchRing K q δ) :
    truncQuot v q hδ hd (batchQuotMk v q hδ d₂ x) = batchQuotMk v q hδ d₁ x :=
  Ideal.Quotient.factor_mk _ x

/-- Constant-term residue reduction `ℬ_v →+* k_v` sending `x ↦ Res.red v (x.coeff 0)`. -/
def redBatch (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K} (hδ : δ ∈ v.asIdeal) :
    BatchRing K q δ →+* Res v where
  toFun x := Res.red v (x.coeff ⟨0, NeZero.pos q⟩)
  map_one' := by
    change Res.red v ((1 : BatchRing K q δ).coeff ⟨0, NeZero.pos q⟩) = 1
    simp [BatchRing.one_coeff]
  map_mul' x y := by
    change Res.red v ((x * y).coeff ⟨0, NeZero.pos q⟩) = _
    rw [BatchRing.mul_coeff, map_sum]
    have hq : 0 < q := NeZero.pos q
    rw [Finset.sum_eq_single ⟨0, hq⟩]
    · rw [map_sum, Finset.sum_eq_single ⟨0, hq⟩]
      · simp [BatchRing.twist]
      · intro j _ hj
        have htw : BatchRing.twist q δ ⟨0, hq⟩ ⟨0, hq⟩ j = 0 := by
          unfold BatchRing.twist
          have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
          have h1 : ¬ ((0 : ℕ) + j.val = 0) := by omega
          have h2 : ¬ ((0 : ℕ) + j.val = 0 + q) := by have := j.isLt; omega
          rw [ite_eq_right h1, ite_eq_right h2]
        rw [htw, zero_mul, map_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      unfold BatchRing.twist
      split_ifs with h1 h2
      · exfalso; dsimp only at h1
        have hiv : i.val = 0 := by omega
        exact hi (Fin.ext hiv)
      · rw [map_mul, (Res.red_eq_zero v).mpr hδ, zero_mul]
      · rw [zero_mul, map_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  map_zero' := by simp
  map_add' x y := by simp

/-- Constant-term residue reduction `ℬ_v / (T^{j+1}) →+* k_v`. -/
def redQuot (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K} (hδ : δ ∈ v.asIdeal) (j : ℕ) :
    BatchQuot v q hδ (j + 1) →+* Res v :=
  Ideal.Quotient.lift (idealT v q hδ (j + 1)) (redBatch v q hδ) fun x hx => by
    change Res.red v (x.coeff ⟨0, NeZero.pos q⟩) = 0
    rw [Res.red_eq_zero]
    have hexp : 1 ≤ expOf q (j + 1) ⟨0, NeZero.pos q⟩ := by
      by_contra! hlt
      have h0 : expOf q (j + 1) ⟨0, NeZero.pos q⟩ = 0 := by omega
      have h1 : j + 1 ≤ q * 0 + 0 := (expOf_le_iff (j + 1) 0 ⟨0, NeZero.pos q⟩).mp (by omega)
      omega
    simpa only [pow_one] using Ideal.pow_le_pow_right hexp (hx ⟨0, NeZero.pos q⟩)

lemma redQuot_mk (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K} (hδ : δ ∈ v.asIdeal) (j : ℕ)
    (x : BatchRing K q δ) :
    redQuot v q hδ j (batchQuotMk v q hδ (j + 1) x) = Res.red v (x.coeff ⟨0, NeZero.pos q⟩) := rfl

lemma redQuot_scalar (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K} (hδ : δ ∈ v.asIdeal) (j : ℕ)
    (a : 𝓞 K) :
    redQuot v q hδ j (batchQuotMk v q hδ (j + 1) (BatchRing.scalar a)) = Res.red v a := by
  rw [redQuot_mk]; simp [BatchRing.scalar]

/-- Multiplying by `T^j` in `ℬ_v / (T^{j+1})` factors through the residue reduction `redQuot` and
the additive top-digit injection `insertTopDigit`. -/
lemma Tpow_mul_eq_insertTopDigit (v : FinPlace K) (q : ℕ) [NeZero q] {δ : 𝓞 K}
    (hδ : δ ∈ v.asIdeal) (hδv : v.intValuation δ = WithZero.exp (-1)) (j : ℕ)
    (y : BatchQuot v q hδ (j + 1)) :
    batchQuotMk v q hδ (j + 1) (BatchRing.Tpow j) * y =
      insertTopDigit v q hδ hδv j (redQuot v q hδ j y) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  change batchQuotMk v q hδ (j + 1) (BatchRing.Tpow j) * batchQuotMk v q hδ (j + 1) x =
    insertTopDigit v q hδ hδv j (Res.red v (x.coeff ⟨0, NeZero.pos q⟩))
  rw [← map_mul, insertTopDigit_red, mul_comm (BatchRing.Tpow j) x]
  apply Ideal.Quotient.eq.mpr
  have hsub : x * BatchRing.Tpow j - BatchRing.scalar (x.coeff ⟨0, NeZero.pos q⟩) * BatchRing.Tpow j =
      (x - BatchRing.scalar (x.coeff ⟨0, NeZero.pos q⟩)) * BatchRing.Tpow j := by ring
  rw [hsub]
  have h1 : x - BatchRing.scalar (x.coeff ⟨0, NeZero.pos q⟩) ∈ idealT v q hδ 1 := by
    intro k
    have hq : 0 < q := NeZero.pos q
    rw [expOf_of_le_q hq k]
    by_cases hk : k.val < 1
    · have hk0 : k = ⟨0, hq⟩ := Fin.ext (show k.val = 0 by omega)
      subst hk0
      rw [ite_eq_left hk, pow_one, BatchRing.sub_coeff, BatchRing.scalar]
      simp
    · rw [ite_eq_right hk, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  have h2 := idealT_mul_mem v q hδ h1 (Tpow_mem_idealT v q hδ j)
  rwa [add_comm] at h2

end IdealAlgebra

/-- Graded ideal evaluation: if leaf inputs lie in ideals `I (deg p)` with `I a * I b ⊆ I (a + b)`,
there exists a `TreeEval` witness whose output lies pointwise in `I (∑ p, deg p)`. -/
theorem TreeEval.exists_eval_ideal {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
    {R : Type} [CommRing R] [Finite R]
    (I : ℕ → Ideal R) (hImul : ∀ a b x y, x ∈ I a → y ∈ I b → x * y ∈ I (a + b))
    {t : GateTree} {η : ℝ} {sec : Sector} (ta : TreeAngle t η sec)
    {H : ℝ} (deg : LeafPath t → ℕ) (x : LeafPath t → W.Val (fun _ => R))
    (hx : ∀ p, W.Has (Probe.tap 0 : Probe L (ta.leafSec p) _) (x p))
    (hxI : ∀ p i w, x p i w ∈ I (deg p)) :
    ∃ y : W.Val (fun _ => R), TreeEval W ta H x y ∧
      (∀ i w, y i w ∈ I (∑ p : LeafPath t, deg p)) := by
  induction ta generalizing H with
  | leaf hη hηs sec hsec hmass =>
    have huniv : (Finset.univ : Finset (LeafPath .leaf)) = {.here} := by
      ext p; cases p; simp
    refine ⟨x .here, ⟨hx .here, by rw [sub_self]; exact World.has_zero⟩, fun i w => ?_⟩
    simpa [huniv] using hxI .here i w
  | @node l r η' a hη tl tr hall ihl ihr =>
    obtain ⟨yl, hyl, hylI⟩ := ihl (H := 3 * H) (fun p => deg (.left p))
      (fun p => x (.left p)) (fun p => hx (.left p)) (fun p => hxI (.left p))
    obtain ⟨yr, hyr, hyrI⟩ := ihr (H := 3 * H) (fun p => deg (.right p))
      (fun p => x (.right p)) (fun p => hx (.right p)) (fun p => hxI (.right p))
    set dL := ∑ p : LeafPath l, deg (.left p)
    set dR := ∑ p : LeafPath r, deg (.right p)
    have hsum_deg : ∑ p : LeafPath (.node l r), deg p = dL + dR := by
      rw [Fintype.sum_equiv (LeafPath.nodeEquiv l r) _
        (fun s => match s with | .inl p => deg (.left p) | .inr p => deg (.right p))
        (fun p => by cases p <;> rfl), Fintype.sum_sum_type]
    let p_sub : W.Val (fun _ => (I (dL + dR) : Type)) :=
      fun i w => ⟨yl i w * yr i w, hImul dL dR _ _ (hylI i w) (hyrI i w)⟩
    have hprod0 : W.Has (Probe.tap 0 : Probe L a.all _) (yl * yr) := by
      have h1 := hyl.out_has_zero
      have h2 := hyr.out_has_zero
      exact World.has_tap.mpr ⟨(h1.typed.mono a.left_le).mul (h2.typed.mono a.right_le),
        (World.has_tap.mp h1).2.mul (World.has_tap.mp h2).2⟩
    have hp_sub0 : W.Has (Probe.tap 0 : Probe L a.all _) p_sub := by
      let back : R → I (dL + dR) := fun r => if h : r ∈ I (dL + dR) then ⟨r, h⟩ else 0
      have heq : p_sub = fun i w => back ((yl * yr) i w) := by
        funext i w
        dsimp [p_sub, back]
        rw [dite_eq_left (hImul dL dR _ _ (hylI i w) (hyrI i w))]
      rw [heq]
      exact World.has_tap.mpr ⟨hprod0.typed.map _, (World.has_tap.mp hprod0).2.map _⟩
    obtain ⟨y_sub, hy_sub0, hdiff_sub⟩ := World.fragment a.mid_le hp_sub0 (up H)
    let y : W.Val (fun _ => R) := fun i w => (y_sub i w).val
    have hy0 : W.Has (Probe.tap 0 : Probe L a.mid _) y :=
      World.has_tap.mpr ⟨hy_sub0.typed.map _, (World.has_tap.mp hy_sub0).2.map _⟩
    have hdiff : W.Has (Probe.mask (I := a.all) a.mid 0 (up H)) (yl * yr - y) := by
      have hm := hdiff_sub.mask_map a.mid_le (fun _ => (I (dL + dR)).toAddSubgroup.subtype)
      exact hm.congr (.of_forall fun _ => funext fun _ => rfl)
    refine ⟨y, ⟨yl, yr, hyl, hyr, hy0, hdiff⟩, fun i w => ?_⟩
    rw [hsum_deg]; exact (y_sub i w).property

/-- Scaling every leaf `p ∈ s` by a constant `c p : R` scales the tree output by `∏ p ∈ s, c p`. -/
theorem TreeEval.smul_finset {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
    {R : Type} [CommRing R] [Finite R]
    {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {H : ℝ} {x : LeafPath t → W.Val (fun _ => R)} {y : W.Val (fun _ => R)}
    (he : TreeEval W ta H x y) (s : Finset (LeafPath t)) (c : LeafPath t → R) :
    TreeEval W ta H (fun p => if p ∈ s then (fun i w => c p * x p i w) else x p)
      (fun i w => (∏ p ∈ s, c p) * y i w) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, ↓reduceIte, Finset.prod_empty, one_mul] using he
  | @insert p₀ s hp₀ ih =>
    have hsm := ih.smul_leaf p₀ (c p₀)
    convert hsm using 1
    · funext p
      by_cases h1 : p = p₀
      · subst h1; simp [hp₀]
      · simp [h1]
    · funext i w
      rw [Finset.prod_insert hp₀, mul_assoc]

/-- Scalar ring homomorphism `F →+* TruncPoly F K`. -/
def TruncPoly.scalarRingHom {F : Type} [CommRing F] {K : ℕ} : F →+* TruncPoly F K where
  toFun := TruncPoly.scalar
  map_one' := by ext k; simp [TruncPoly.scalar]
  map_mul' a b := (TruncPoly.scalar_mul_scalar a b).symm
  map_zero' := by ext k; simp [TruncPoly.scalar]
  map_add' a b := by ext k; simp [TruncPoly.scalar]; split_ifs <;> simp

lemma TruncPoly.Xpow_mul_scalar_coeff {F : Type} [CommRing F] {K : ℕ} (m : ℕ) (c : F) (k : Fin K) :
    (TruncPoly.Xpow (K := K) m * TruncPoly.scalar c).coeff k = if m = k.val then c else 0 := by
  rw [mul_comm, TruncPoly.scalar_mul_Xpow_coeff]
  by_cases h : k.val = m
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- Two-scale version of `ShadowChain.diamond_cost_le` comparing chains at possibly distinct scales
`s₁, s₂ ≥ 0`. -/
theorem ShadowChain.diamond_cost_le₂ {ι : Type} {u : Ultrafilter ι} (L : Series u)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    {X Aux₁ Aux₂ : Type} [Finite X] [Nonempty X] [Finite Aux₁] [Nonempty Aux₁]
    [Finite Aux₂] [Nonempty Aux₂] {A : Env X} {auxEnv₁ : Env Aux₁} {auxEnv₂ : Env Aux₂}
    (c₁ : ShadowChain A Aux₁ auxEnv₁) (c₂ : ShadowChain A Aux₂ auxEnv₂)
    (R₁ : Read L (fun _ => A.prod auxEnv₁)) (R₂ : Read L (fun _ => A.prod auxEnv₂))
    (hagree : ∀ (W : World L) (z : W.Val (fun _ => X × (Aux₁ × Aux₂))),
      W.Sees (c₁.read L s₁) (fun i w => ((z i w).1, (z i w).2.1)) →
      W.Sees (c₂.read L s₂) (fun i w => ((z i w).1, (z i w).2.2)) →
      W.Sees R₂ (fun i w => ((z i w).1, (z i w).2.2)) →
      W.Sees R₁ (fun i w => ((z i w).1, (z i w).2.1))) :
    (R₁ ⊔ c₁.read L s₁).cost - (c₁.read L s₁).cost ≤
      (R₂ ⊔ c₂.read L s₂).cost - (c₂.read L s₂).cost +
        Asymptotic.const u (s₁ * c₁.err + s₂ * c₂.err) := by
  let c₂' : ShadowChain (A.prod auxEnv₁) Aux₂ auxEnv₂ := c₂.pullback Env.local_fst
  let c₁' : ShadowChain (A.prod auxEnv₂) Aux₁ auxEnv₁ := c₁.pullback Env.local_fst
  have hext₂ := c₂'.shadowExt L hs₂
  have hext₁ := c₁'.shadowExt L hs₁
  have hseed₂ : c₂'.seed = c₂.seed := ShadowChain.pullback_seed _ c₂
  have herr₂ : c₂'.err = c₂.err := ShadowChain.pullback_err _ c₂
  have hread₂ : c₂'.read L s₂ = (c₂.read L s₂).comap (fun _ z => (z.1.1, z.2)) :=
    ShadowChain.pullback_read L s₂ _ c₂
  have hseed₁ : c₁'.seed = c₁.seed := ShadowChain.pullback_seed _ c₁
  have herr₁ : c₁'.err = c₁.err := ShadowChain.pullback_err _ c₁
  have hread₁ : c₁'.read L s₁ = (c₁.read L s₁).comap (fun _ z => (z.1.1, z.2)) :=
    ShadowChain.pullback_read L s₁ _ c₁
  rw [hseed₂, herr₂, hread₂] at hext₂
  rw [hseed₁, herr₁, hread₁] at hext₁
  let swap : (X × Aux₁) × Aux₂ ≃ (X × Aux₂) × Aux₁ :=
    { toFun := fun z => ((z.1.1, z.2), z.1.2)
      invFun := fun z => ((z.1.1, z.2), z.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hswap_iso : ((A.prod auxEnv₁).prod auxEnv₂).IsIso ((A.prod auxEnv₂).prod auxEnv₁) swap :=
    fun _ _ _ => ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  have hswap_loc : ((A.prod auxEnv₁).prod auxEnv₂).Local ((A.prod auxEnv₂).prod auxEnv₁) swap :=
    fun I x y h => (hswap_iso I x y).mp h
  have hloc_12 : ((A.prod auxEnv₁).prod auxEnv₂).Local (A.prod auxEnv₂) (fun z => (z.1.1, z.2)) :=
    fun _ _ _ h => ⟨h.1.1, h.2⟩
  have hloc_21 : ((A.prod auxEnv₂).prod auxEnv₁).Local (A.prod auxEnv₁) (fun z => (z.1.1, z.2)) :=
    fun _ _ _ h => ⟨h.1.1, h.2⟩
  let Q₁ : Read L (fun _ => (A.prod auxEnv₁).prod auxEnv₂) :=
    (R₁ ⊔ c₁.read L s₁).left (fun _ => auxEnv₂) ⊔ (c₂.read L s₂).comap (fun _ z => (z.1.1, z.2))
  let Q₂ : Read L (fun _ => (A.prod auxEnv₂).prod auxEnv₁) :=
    (R₂ ⊔ c₂.read L s₂).left (fun _ => auxEnv₁) ⊔ (c₁.read L s₁).comap (fun _ z => (z.1.1, z.2))
  have hQle : Q₁ ≤ Q₂.comap (fun _ => swap) := by
    refine Read.le_iff.mpr fun W z hz => ?_
    have hha := hz.assigns
    have hz' := ((World.sees_comap (.of_forall fun _ => hswap_loc)).mp hz).2
    have hL := ((World.sees_comap (.of_forall fun _ => Env.local_fst)).mp (World.sees_sup.mp hz').1).2
    have hR2 := (World.sees_sup.mp hL).1
    have hc2 := (World.sees_sup.mp hL).2
    have hc1 := ((World.sees_comap (.of_forall fun _ => hloc_21)).mp (World.sees_sup.mp hz').2).2
    have hR1 := hagree W (fun i w => ((z i w).1.1, ((z i w).1.2, (z i w).2))) hc1 hc2 hR2
    exact World.sees_sup.mpr
      ⟨(World.sees_comap (.of_forall fun _ => Env.local_fst)).mpr ⟨hha, World.sees_sup.mpr ⟨hR1, hc1⟩⟩,
       (World.sees_comap (.of_forall fun _ => hloc_12)).mpr ⟨hha, hc2⟩⟩
  have h1 : (R₁ ⊔ c₁.read L s₁).cost + Asymptotic.const u (s₂ * c₂.seed) ≤ Q₁.cost :=
    hext₂.cost_ge (R₁ ⊔ c₁.read L s₁)
  have h2 : Q₁.cost ≤ Q₂.cost :=
    (Read.cost_mono hQle).trans_eq (Read.cost_comap (.of_forall fun _ => hswap_iso) Q₂)
  have h3 : Q₂.cost ≤ (R₂ ⊔ c₂.read L s₂).cost + Asymptotic.const u (s₁ * c₁.seed + s₁ * c₁.err) :=
    hext₁.cost_le (R₂ ⊔ c₂.read L s₂)
  have h4 : (c₁.read L s₁).cost + Asymptotic.const u (s₂ * c₂.seed) ≤
      ((c₁.read L s₁).left (fun _ => auxEnv₂) ⊔ (c₂.read L s₂).comap (fun _ z => (z.1.1, z.2))).cost :=
    hext₂.cost_ge (c₁.read L s₁)
  have h5 : ((c₂.read L s₂).left (fun _ => auxEnv₁) ⊔
        (c₁.read L s₁).comap (fun _ z => (z.1.1, z.2))).cost ≤
      (c₂.read L s₂).cost + Asymptotic.const u (s₁ * c₁.seed + s₁ * c₁.err) :=
    hext₁.cost_le (c₂.read L s₂)
  have h6 : (c₂.read L s₂).cost + Asymptotic.const u (s₁ * c₁.seed) ≤
      ((c₂.read L s₂).left (fun _ => auxEnv₁) ⊔
        (c₁.read L s₁).comap (fun _ z => (z.1.1, z.2))).cost :=
    hext₁.cost_ge (c₂.read L s₂)
  have h7 : ((c₁.read L s₁).left (fun _ => auxEnv₂) ⊔
        (c₂.read L s₂).comap (fun _ z => (z.1.1, z.2))).cost ≤
      (c₁.read L s₁).cost + Asymptotic.const u (s₂ * c₂.seed + s₂ * c₂.err) :=
    hext₂.cost_le (c₁.read L s₁)
  have hB_eq : ((c₁.read L s₁).left (fun _ => auxEnv₂) ⊔
        (c₂.read L s₂).comap (fun _ z => (z.1.1, z.2))).cost =
      ((c₂.read L s₂).left (fun _ => auxEnv₁) ⊔
        (c₁.read L s₁).comap (fun _ z => (z.1.1, z.2))).cost := by
    have heq : (c₁.read L s₁).left (fun _ => auxEnv₂) ⊔
          (c₂.read L s₂).comap (fun _ z => (z.1.1, z.2)) =
        ((c₂.read L s₂).left (fun _ => auxEnv₁) ⊔
          (c₁.read L s₁).comap (fun _ z => (z.1.1, z.2))).comap (fun _ => swap) := by
      rw [Read.comap_sup (.of_forall fun _ => hswap_loc),
        Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hswap_loc),
        Read.comap_comap (.of_forall fun _ => hloc_21) (.of_forall fun _ => hswap_loc), sup_comm]
      rfl
    rw [heq, Read.cost_comap (.of_forall fun _ => hswap_iso)]
  have htop := (h1.trans h2).trans h3
  have hbot : (c₂.read L s₂).cost + Asymptotic.const u (s₁ * c₁.seed) ≤
      (c₁.read L s₁).cost + Asymptotic.const u (s₂ * c₂.seed + s₂ * c₂.err) := by
    rw [← hB_eq] at h6; exact h6.trans h7
  have hsum := add_le_add htop hbot
  rw [map_add, map_add] at hsum
  rw [map_add]
  refine le_of_add_le_add_right
    (a := (c₁.read L s₁).cost + (c₂.read L s₂).cost +
      Asymptotic.const u (s₁ * c₁.seed) + Asymptotic.const u (s₂ * c₂.seed)) ?_
  have hl : (R₁ ⊔ c₁.read L s₁).cost - (c₁.read L s₁).cost +
        ((c₁.read L s₁).cost + (c₂.read L s₂).cost +
          Asymptotic.const u (s₁ * c₁.seed) + Asymptotic.const u (s₂ * c₂.seed)) =
      ((R₁ ⊔ c₁.read L s₁).cost + Asymptotic.const u (s₂ * c₂.seed)) +
        ((c₂.read L s₂).cost + Asymptotic.const u (s₁ * c₁.seed)) := by abel
  have hr : (R₂ ⊔ c₂.read L s₂).cost - (c₂.read L s₂).cost +
        (Asymptotic.const u (s₁ * c₁.err) + Asymptotic.const u (s₂ * c₂.err)) +
        ((c₁.read L s₁).cost + (c₂.read L s₂).cost +
          Asymptotic.const u (s₁ * c₁.seed) + Asymptotic.const u (s₂ * c₂.seed)) =
      ((R₂ ⊔ c₂.read L s₂).cost + (Asymptotic.const u (s₁ * c₁.seed) + Asymptotic.const u (s₁ * c₁.err))) +
        ((c₁.read L s₁).cost + (Asymptotic.const u (s₂ * c₂.seed) + Asymptotic.const u (s₂ * c₂.err))) := by abel
  rw [hl, hr]
  exact hsum

/-! ### 7.6 · Raw packet setup, upper bound, carry elimination, and `prop:C1-raw` -/

section PropC1Raw

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

local notation "eK" => Module.finrank ℚ K

/-- Independent fresh leaf environment for a raw packet over `A : TreeAlphabet K t D`. -/
def rawLeafEnv {t : GateTree} {η : ℝ} {sec : Sector}
    (A : TreeAlphabet K t D) (ta : TreeAngle t η sec) (n : ℕ) :
    Env (∀ p : LeafPath t, (A.leaf n p).α) :=
  Env.pi fun p : LeafPath t => Env.atom (ta.leafSec p) (A.leaf n p).α

/-- Transformed leaf value `M_p · A_p ∈ BatchRing K A.q A.δ` at leaf `p`. -/
def rawLeafVal {t : GateTree} (A : TreeAlphabet K t D) (n : ℕ) (p : LeafPath t)
    (x : ∀ p' : LeafPath t, (A.leaf n p').α) : BatchRing K A.q A.δ :=
  ⟨A.S.M p *ᵥ (A.leaf n p).sig (x p)⟩

lemma rawLeafVal_typed {t : GateTree} {η : ℝ} {sec : Sector}
    (A : TreeAlphabet K t D) (ta : TreeAngle t η sec) (n : ℕ) (p : LeafPath t) :
    (rawLeafEnv A ta n).Typed (ta.leafSec p) (rawLeafVal A n p) := fun _ _ h => by
  dsimp only [rawLeafVal]
  rw [h p le_rfl]

/-- Canonical ring homomorphism `BatchRing K A.q A.δ →+* A.RootQuot n`. -/
def rootQuotHom {t : GateTree} (A : TreeAlphabet K t D) (n : ℕ) :
    BatchRing K A.q A.δ →+* A.RootQuot n :=
  RingHom.pi fun w => batchQuotMk (A.finPlace w) A.q (A.δ_mem w) (A.rootLen n w)

/-- Quotient output tap `Q_w` at height `h` on a raw packet shadow. -/
def rawQuotTap {ι : Type} {u : Ultrafilter ι} {t : GateTree} {η : ℝ} {sec : Sector}
    (A : TreeAlphabet K t D) (ta : TreeAngle t η sec) (n : ℕ) (L : Series u)
    {Aux : Type} [Finite Aux] [Nonempty Aux] {auxEnv : Env Aux}
    (out : (∀ p : LeafPath t, (A.leaf n p).α) × Aux → BatchRing K A.q A.δ) (h : ℝ) :
    Read L (fun _ => (rawLeafEnv A ta n).prod auxEnv) :=
  Read.tap (up h) (fun _ z => rootQuotHom A n (out z))

/-- Literal output tap at height `h` on a raw packet shadow. -/
def rawLitTap {ι : Type} {u : Ultrafilter ι} {t : GateTree} {η : ℝ} {sec : Sector}
    (A : TreeAlphabet K t D) (ta : TreeAngle t η sec) (n : ℕ) (L : Series u)
    {Aux : Type} [Finite Aux] [Nonempty Aux] {auxEnv : Env Aux}
    (out : (∀ p : LeafPath t, (A.leaf n p).α) × Aux → BatchRing K A.q A.δ) (h : ℝ) :
    Read L (fun _ => (rawLeafEnv A ta n).prod auxEnv) :=
  Read.tap (up h) (fun _ z => out z)

lemma rawQuotTap_le_rawLitTap {ι : Type} {u : Ultrafilter ι} {t : GateTree} {η : ℝ} {sec : Sector}
    (A : TreeAlphabet K t D) (ta : TreeAngle t η sec) (n : ℕ) (L : Series u)
    {Aux : Type} [Finite Aux] [Nonempty Aux] {auxEnv : Env Aux}
    (out : (∀ p : LeafPath t, (A.leaf n p).α) × Aux → BatchRing K A.q A.δ) (h : ℝ) :
    rawQuotTap (auxEnv := auxEnv) A ta n L out h ≤ rawLitTap (auxEnv := auxEnv) A ta n L out h :=
  Read.le_iff.mpr fun _ _ hz =>
    World.sees_tap.mpr ⟨hz.assigns, (World.sees_tap.mp hz).2.map (fun _ x => rootQuotHom A n x)⟩

/-- Independent digit product space `∏_p ∏_w (Fin (c_p K_w) → k_w)` (`eq. C1:digits`). -/
abbrev digitSpace {t : GateTree} (A : TreeAlphabet K t D) (n : ℕ) : Type :=
  ∀ (p : LeafPath t) (w : A.Place), Fin (A.leafLen n p w) → Res (A.finPlace w)

/-- Independent digit environment on `digitSpace A n`. -/
def digitEnv {t : GateTree} {η : ℝ} {sec : Sector}
    (A : TreeAlphabet K t D) (ta : TreeAngle t η sec) (n : ℕ) :
    Env (digitSpace A n) :=
  Env.pi fun p : LeafPath t =>
    Env.pi fun w : A.Place =>
      Env.pi fun _ : Fin (A.leafLen n p w) => Env.atom (ta.leafSec p) (Res (A.finPlace w))

/-- Bijection between leaf `p`'s alphabet and its tuple of independent digits across all `w`. -/
def leafToDigitEquiv {t : GateTree} (A : TreeAlphabet K t D) (n : ℕ) (p : LeafPath t) :
    (A.leaf n p).α ≃ (∀ w : A.Place, Fin (A.leafLen n p w) → Res (A.finPlace w)) :=
  (Equiv.ofBijective (A.leafDigitMap n p) (A.leafDigitMap_bijective n p)).trans
    (Equiv.piCongrRight fun w =>
      batchQuotDigitEquiv (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) (A.leafLen n p w))

/-- Global bijection from raw leaf tuples to independent digit tuples (`eq. C1:digits`). -/
def rawToDigitEquiv {t : GateTree} (A : TreeAlphabet K t D) (n : ℕ) :
    (∀ p : LeafPath t, (A.leaf n p).α) ≃ digitSpace A n :=
  Equiv.piCongrRight (leafToDigitEquiv A n)

lemma rawToDigitEquiv_isIso {t : GateTree} {η : ℝ} {sec : Sector}
    (A : TreeAlphabet K t D) (ta : TreeAngle t η sec) (n : ℕ) :
    (rawLeafEnv A ta n).IsIso (digitEnv A ta n) (rawToDigitEquiv A n) := by
  intro I x y
  constructor
  · intro h p w i hI
    change leafToDigitEquiv A n p (x p) w i = leafToDigitEquiv A n p (y p) w i
    rw [h p hI]
  · intro h p hI
    apply (leafToDigitEquiv A n p).injective
    funext w i
    exact h p w i hI

/-- Every raw leaf value equals its independent `T`-adic digit sum modulo `T^{c_p K_w}`! -/
lemma rawLeaf_digit_decomp {t : GateTree} (A : TreeAlphabet K t D) (n : ℕ)
    (p : LeafPath t) (w : A.Place) (d : digitSpace A n) :
    rawLeafVal A n p ((rawToDigitEquiv A n).symm d) -
      ∑ i : Fin (A.leafLen n p w),
        BatchRing.scalar (repOf (A.finPlace w) (d p w i)) * BatchRing.Tpow i.val ∈
      idealT (A.finPlace w) A.q (A.δ_mem w) (A.leafLen n p w) := by
  have heq : (rawToDigitEquiv A n) ((rawToDigitEquiv A n).symm d) = d :=
    (rawToDigitEquiv A n).apply_symm_apply d
  have hdw : d p w = digitOf (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) (A.leafLen n p w)
      (rawLeafVal A n p ((rawToDigitEquiv A n).symm d)) := by
    have h1 := (congrFun (congrFun heq p) w).symm
    exact h1
  rw [hdw]
  exact digitOf_spec (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) (A.leafLen n p w) _

/-- **Upper bound of `prop:C1-raw` (`spectral-main.tex` §7.3 L9482–9490):**
Raising all leaf taps to `h` supplies the literal output tap `rawLitTap` (and hence also
`rawQuotTap`) via a distinguishing finite quotient of `BatchRing K A.q A.δ`. -/
theorem prop_C1_raw_upper {ι : Type} {u : Ultrafilter ι} (L : Series u)
    {t : GateTree} {η : ℝ} {sec : Sector} (A : TreeAlphabet K t D) (ta : TreeAngle t η sec) (n : ℕ)
    {H : ℝ} {Aux : Type} [Finite Aux] [Nonempty Aux] {auxEnv : Env Aux}
    {ch : ShadowChain (rawLeafEnv A ta n) Aux auxEnv}
    {out : (∀ p : LeafPath t, (A.leaf n p).α) × Aux → BatchRing K A.q A.δ}
    (hts : IsTreeShadow (rawLeafEnv A ta n) A.δ ta H (rawLeafVal A n) ch out)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (hhH : h ≤ s * H) :
    (rawLitTap A ta n L out h ⊔ ch.read L s).cost - (ch.read L s).cost ≤
      Asymptotic.const u (h * sec.mass * ((A.q : ℝ) * eK * A.width n) + s * ch.err) := by
  let : Fintype ((∀ p : LeafPath t, (A.leaf n p).α) × Aux) := Fintype.ofFinite _
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  let S := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let : Fintype S := Fintype.ofFinite S
  -- Pick a positive integer `N_big` strictly exceeding every basis coordinate of `out z₁ - out z₂`.
  let N_big : ℕ := 1 +
    ∑ z₁ : (∀ p : LeafPath t, (A.leaf n p).α) × Aux,
      ∑ z₂ : (∀ p : LeafPath t, (A.leaf n p).α) × Aux,
        ∑ k : Fin A.q, ∑ r : S, (b.equivFun ((out z₁ - out z₂).coeff k) r).natAbs
  have hN_pos : 0 < N_big := Nat.add_pos_left one_pos _
  have : NeZero N_big := ⟨hN_pos.ne'⟩
  let I_big : Ideal (BatchRing K A.q A.δ) := Ideal.span {((N_big : ℕ) : BatchRing K A.q A.δ)}
  let R_big := BatchRing K A.q A.δ ⧸ I_big
  have hfin_big : Finite R_big := by
    let toBig : (Fin A.q → S → ZMod N_big) → R_big := fun c =>
      Ideal.Quotient.mk I_big ⟨fun k => ∑ r : S, ((c k r).val : ℤ) • b r⟩
    have hsurj : Function.Surjective toBig := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨fun k r => (b.equivFun (x.coeff k) r : ZMod N_big), ?_⟩
      apply Ideal.Quotient.eq.mpr
      -- Express each basis coordinate modulo `N_big` so the difference is a multiple of `N_big`.
      let q_elem : BatchRing K A.q A.δ :=
        ⟨fun k => ∑ r : S, ((((b.equivFun (x.coeff k) r : ZMod N_big).val : ℤ) -
          b.equivFun (x.coeff k) r) / (N_big : ℤ)) • b r⟩
      have hdiv_all (k : Fin A.q) (r : S) :
          (N_big : ℤ) ∣ (((b.equivFun (x.coeff k) r : ZMod N_big).val : ℤ) -
            b.equivFun (x.coeff k) r) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          ZMod.natCast_zmod_val, sub_self]
      have hdiff_eq :
          (⟨fun k => ∑ r : S, (((b.equivFun (x.coeff k) r : ZMod N_big).val : ℤ)) • b r⟩ - x :
            BatchRing K A.q A.δ) = ((N_big : ℕ) : BatchRing K A.q A.δ) * q_elem := by
        apply BatchRing.ext
        funext k
        have hnat_mul : (((N_big : ℕ) : BatchRing K A.q A.δ) * q_elem).coeff k =
            (N_big : ℤ) • q_elem.coeff k := by
          have : ((N_big : ℕ) : BatchRing K A.q A.δ) * q_elem = N_big • q_elem := by
            rw [nsmul_eq_mul]
          rw [this, show (N_big • q_elem).coeff k = N_big • q_elem.coeff k from by
            let ev : BatchRing K A.q A.δ →+ 𝓞 K :=
              { toFun := fun z => z.coeff k, map_zero' := rfl, map_add' := fun _ _ => rfl }
            exact map_nsmul ev N_big q_elem, natCast_zsmul]
        rw [hnat_mul, BatchRing.sub_coeff]
        have hx_exp : x.coeff k = ∑ r : S, (b.equivFun (x.coeff k) r) • b r :=
          (b.sum_equivFun (x.coeff k)).symm
        conv_lhs => rw [hx_exp]
        rw [← Finset.sum_sub_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← sub_smul, smul_smul, Int.mul_ediv_cancel' (hdiv_all k r)]
      rw [hdiff_eq]
      exact Ideal.mul_mem_right q_elem I_big (Ideal.subset_span rfl)
    exact Finite.of_surjective toBig hsurj
  -- Show `Ideal.Quotient.mk I_big` is injective on `Set.range out`.
  have hinj_out : ∀ z₁ z₂, Ideal.Quotient.mk I_big (out z₁) = Ideal.Quotient.mk I_big (out z₂) →
      out z₁ = out z₂ := by
    intro z₁ z₂ heq
    have hmem : out z₁ - out z₂ ∈ I_big := Ideal.Quotient.eq.mp heq
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨y, hy⟩ := hmem
    apply sub_eq_zero.mp
    apply BatchRing.ext
    funext k
    apply b.equivFun.injective
    funext r
    simp only [BatchRing.zero_coeff, map_zero, Pi.zero_apply]
    have hcoeff : (out z₁ - out z₂).coeff k = (N_big : ℤ) • y.coeff k := by
      have : ((N_big : ℕ) : BatchRing K A.q A.δ) * y = N_big • y := by rw [nsmul_eq_mul]
      rw [hy, this]
      let ev : BatchRing K A.q A.δ →+ 𝓞 K :=
        { toFun := fun z => z.coeff k, map_zero' := rfl, map_add' := fun _ _ => rfl }
      change ev (N_big • y) = (N_big : ℤ) • ev y
      rw [map_nsmul ev N_big y, natCast_zsmul]
    have hdvd : (N_big : ℤ) ∣ b.equivFun ((out z₁ - out z₂).coeff k) r := by
      rw [hcoeff, map_zsmul, Pi.smul_apply, smul_eq_mul]; exact dvd_mul_right _ _
    have hlt : (b.equivFun ((out z₁ - out z₂).coeff k) r).natAbs < N_big := by
      have h1 : (b.equivFun ((out z₁ - out z₂).coeff k) r).natAbs ≤
          ∑ r' : S, (b.equivFun ((out z₁ - out z₂).coeff k) r').natAbs :=
        Finset.single_le_sum (f := fun r' : S => (b.equivFun ((out z₁ - out z₂).coeff k) r').natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      have h2 : (∑ r' : S, (b.equivFun ((out z₁ - out z₂).coeff k) r').natAbs) ≤
          ∑ k' : Fin A.q, ∑ r' : S, (b.equivFun ((out z₁ - out z₂).coeff k') r').natAbs :=
        Finset.single_le_sum (f := fun k' : Fin A.q => ∑ r' : S, (b.equivFun ((out z₁ - out z₂).coeff k') r').natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have h3 : (∑ k' : Fin A.q, ∑ r' : S, (b.equivFun ((out z₁ - out z₂).coeff k') r').natAbs) ≤
          ∑ z₂' : (∀ p : LeafPath t, (A.leaf n p).α) × Aux,
            ∑ k' : Fin A.q, ∑ r' : S, (b.equivFun ((out z₁ - out z₂').coeff k') r').natAbs :=
        Finset.single_le_sum
          (f := fun z₂' : (∀ p : LeafPath t, (A.leaf n p).α) × Aux =>
            ∑ k' : Fin A.q, ∑ r' : S, (b.equivFun ((out z₁ - out z₂').coeff k') r').natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ z₂)
      have h4 : (∑ z₂' : (∀ p : LeafPath t, (A.leaf n p).α) × Aux,
            ∑ k' : Fin A.q, ∑ r' : S, (b.equivFun ((out z₁ - out z₂').coeff k') r').natAbs) ≤
          ∑ z₁' : (∀ p : LeafPath t, (A.leaf n p).α) × Aux,
            ∑ z₂' : (∀ p : LeafPath t, (A.leaf n p).α) × Aux,
              ∑ k' : Fin A.q, ∑ r' : S, (b.equivFun ((out z₁' - out z₂').coeff k') r').natAbs :=
        Finset.single_le_sum
          (f := fun z₁' : (∀ p : LeafPath t, (A.leaf n p).α) × Aux =>
            ∑ z₂' : (∀ p : LeafPath t, (A.leaf n p).α) × Aux,
              ∑ k' : Fin A.q, ∑ r' : S, (b.equivFun ((out z₁' - out z₂').coeff k') r').natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ z₁)
      dsimp only [N_big]; omega
    have hnat_dvd : N_big ∣ (b.equivFun ((out z₁ - out z₂).coeff k) r).natAbs := by
      simpa using Int.natCast_dvd.mp hdvd
    have h0 : (b.equivFun ((out z₁ - out z₂).coeff k) r).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt hnat_dvd hlt
    exact Int.natAbs_eq_zero.mp h0
  let invBig : R_big → BatchRing K A.q A.δ := fun r =>
    if h : ∃ z, Ideal.Quotient.mk I_big (out z) = r then out h.choose else 0
  have hinvBig (z) : invBig (Ideal.Quotient.mk I_big (out z)) = out z := by
    dsimp only [invBig]
    rw [dite_eq_left ⟨z, rfl⟩]
    exact hinj_out _ z (Exists.choose_spec (⟨z, rfl⟩ : ∃ z', Ideal.Quotient.mk I_big (out z') = _))
  -- Raising all leaf taps to `h` supplies `rawLitTap` via `hts.treeEval (Ideal.Quotient.mk I_big)`.
  let T_leaves : Read L (fun _ => rawLeafEnv A ta n) := Read.tap (up h) (fun _ => id)
  have hle : rawLitTap A ta n L out h ⊔ ch.read L s ≤ T_leaves.left (fun _ => auxEnv) ⊔ ch.read L s := by
    refine sup_le ?_ le_sup_right
    refine Read.le_iff.mpr fun W z hz => ?_
    have hha := hz.assigns
    have hT := ((World.sees_comap (.of_forall fun _ => Env.local_fst)).mp (World.sees_sup.mp hz).1).2
    have hch := (World.sees_sup.mp hz).2
    have hAtX := (World.sees_tap.mp hT).2
    have hev := hts.treeEval (Ideal.Quotient.mk I_big) L hs W z hch
    have hη0 : 0 ≤ η := ta.η_pos.le
    have hw0 : TreeEval.weightedAvg η (fun _ : LeafPath t => (0 : ℝ)) = 0 := by
      unfold TreeEval.weightedAvg; simp
    have hprop := hev.propagate_shifted (C := h) hh (fun _ : LeafPath t => (le_rfl : (0 : ℝ) ≤ 0))
      (fun p => World.has_tap.mpr
        ⟨(hha.map (.of_forall fun _ => Env.local_fst)).typed
            (f := fun _ x => Ideal.Quotient.mk I_big (rawLeafVal A n p x))
            (.of_forall fun _ _ _ hx => by dsimp only; rw [rawLeafVal_typed A ta n p hx]),
          by rw [add_zero]; exact hAtX.map (fun _ x => Ideal.Quotient.mk I_big (rawLeafVal A n p x))⟩)
      (by rw [hw0, add_zero]; exact hhH)
    rw [hw0, add_zero] at hprop
    have hAt_big : W.At (up h) (fun i w => Ideal.Quotient.mk I_big (out (z i w))) :=
      (World.has_tap.mp hprop).2
    exact World.sees_tap.mpr ⟨hha,
      (hAt_big.map (fun _ r => invBig r)).congr (.of_forall fun _ => funext fun _ => hinvBig _)⟩
  -- Compute `T_leaves.cost = const u (h * sec.mass * (A.q * eK * A.width n))` via `Read.cost_pi`.
  have hloc_ev (p : LeafPath t) : (rawLeafEnv A ta n).Local
      (Env.atom (ta.leafSec p) (A.leaf n p).α) (fun x => x p) := fun _ _ _ h' => h' p
  have hT_eq : T_leaves =
      Finset.univ.sup fun p : LeafPath t =>
        (Read.tap (up h) (fun _ => id) : Read L (fun _ => Env.atom (ta.leafSec p) (A.leaf n p).α)).comap
          (B := fun _ => rawLeafEnv A ta n) (fun _ x => x p) := by
    refine Read.ext fun W x hx => ?_
    rw [World.sees_tap, World.sees_finset_sup]
    constructor
    · rintro ⟨_, hAt⟩
      refine ⟨hx, fun p _ => ?_⟩
      rw [World.sees_comap (.of_forall fun _ => hloc_ev p), World.sees_tap]
      exact ⟨hx, hx.map (.of_forall fun _ => hloc_ev p), hAt.map (fun _ f => f p)⟩
    · rintro ⟨_, hall⟩
      refine ⟨hx, World.at_pi.mpr fun p => ?_⟩
      have hp := hall p (Finset.mem_univ p)
      rw [World.sees_comap (.of_forall fun _ => hloc_ev p), World.sees_tap] at hp
      exact hp.2.2
  have hT_cost : T_leaves.cost =
      Asymptotic.const u (h * sec.mass * ((A.q : ℝ) * eK * A.width n)) := by
    rw [hT_eq]
    change (Finset.univ.sup fun p : LeafPath t =>
        (Read.tap (up h) (fun _ => id) : Read L (fun _ => Env.atom (ta.leafSec p) (A.leaf n p).α)).comap
          (B := fun _ => Env.pi fun p => Env.atom (ta.leafSec p) (A.leaf n p).α) (fun _ x => x p)).cost = _
    rw [Read.cost_pi]
    have hterm (p : LeafPath t) :
        (Read.tap (up h) (fun _ => id) : Read L (fun _ => Env.atom (ta.leafSec p) (A.leaf n p).α)).cost =
          Asymptotic.const u (h * sec.mass * ((A.q : ℝ) * eK * p.share * A.width n)) := by
      rw [Read.cost_tap_atom, Asymptotic.mk_const]
      congr 1
      have hmax : ∀ r, max (temp r (up h)) 0 = h := fun r => by rw [temp_up]; exact max_eq_left hh
      simp_rw [hmax]
      rw [Sector.width_const, ta.leafSec_mass p, ta.sec_mass, Nat.card_eq_fintype_card, A.log_card_leaf n p]
      ring
    simp_rw [hterm, ← map_sum]
    congr 1
    have hfac : ∑ p : LeafPath t, h * sec.mass * ((A.q : ℝ) * eK * p.share * A.width n) =
        (h * sec.mass * ((A.q : ℝ) * eK * A.width n)) * ∑ p : LeafPath t, p.share := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [hfac, LeafPath.sum_share, mul_one]
  -- Finish via `ch.shadowExt L hs`.
  have hext := ch.shadowExt L hs
  have h1 := (Read.cost_mono hle).trans (hext.cost_le T_leaves)
  have h2 := hext.cost_ge ⊥
  rw [Read.cost_bot, zero_add, Read.comap_bot (.of_forall fun _ => Env.local_fst), bot_sup_eq] at h2
  rw [hT_cost, map_add] at h1
  rw [map_add]
  refine le_of_add_le_add_right (a := (ch.read L s).cost + Asymptotic.const u (s * ch.seed)) ?_
  have hl : (rawLitTap A ta n L out h ⊔ ch.read L s).cost - (ch.read L s).cost +
        ((ch.read L s).cost + Asymptotic.const u (s * ch.seed)) =
      (rawLitTap A ta n L out h ⊔ ch.read L s).cost + Asymptotic.const u (s * ch.seed) := by abel
  have hr : Asymptotic.const u (h * sec.mass * ((A.q : ℝ) * eK * A.width n)) +
        Asymptotic.const u (s * ch.err) + ((ch.read L s).cost + Asymptotic.const u (s * ch.seed)) =
      (Asymptotic.const u (h * sec.mass * ((A.q : ℝ) * eK * A.width n)) +
        (Asymptotic.const u (s * ch.seed) + Asymptotic.const u (s * ch.err))) + (ch.read L s).cost := by abel
  rw [hl, hr]
  exact add_le_add h1 h2

/-! #### Carry elimination, boundary upper bound, and independent convolution lower bound -/

/-- Helper Lemma A: carry elimination at `z ∈ [Z₀, 2 * Z₀]`. Under the moving digit taps `Input(z)`,
for every `w : A.Place` and `j : Fin (A.rootLen n w)`, tapping the root quotient output modulo
`T^{j+1}` at height `M + h - j * z / K_w` is equivalent to tapping the `j`-th coefficient of the
padded field convolution output at the same height! -/
private lemma raw_carry_elim_equiv {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {t : GateTree} {η : ℝ} {sec : Sector} (A : TreeAlphabet K t D) (ta : TreeAngle t η sec) (n : ℕ)
    {M h z H_hi : ℝ}
    (ht : 1 ≤ t.height) (hh : 0 < h)
    (hγ : 8 * (t.denom : ℝ) * ((Finset.univ.sup (A.rootLen n) : ℕ) : ℝ) *
      ((1 + 2 * η) ^ t.height - 1) ≤ 1)
    (hz_lo : 3 * (t.denom : ℝ) * ((Finset.univ.sup (A.rootLen n) : ℕ) : ℝ) * h ≤ z)
    (hz_hi : z ≤ 6 * (t.denom : ℝ) * ((Finset.univ.sup (A.rootLen n) : ℕ) : ℝ) * h)
    (hM_eq : M = (3 * (t.denom : ℝ) * ((Finset.univ.sup (A.rootLen n) : ℕ) : ℝ) * h) /
      ((1 + 2 * η) ^ t.height - 1))
    (hH_hi : M + 2 * h ≤ H_hi)
    (W : World L)
    (d : W.Val (fun _ => digitSpace A n))
    (hd_assigns : W.Assigns (fun _ => digitEnv A ta n) d)
    (hd_in : ∀ (p : LeafPath t) (w : A.Place) (i : Fin (A.leafLen n p w)),
      W.At (up (M - (i.val : ℝ) * z / (A.leafLen n p w : ℝ))) (fun i' ω => d i' ω p w i))
    (out_pkt : W.Val (fun _ => A.RootQuot n))
    (hev_pkt : TreeEval W ta H_hi
      (fun p i' ω => rootQuotHom A n (rawLeafVal A n p ((rawToDigitEquiv A n).symm (d i' ω))))
      out_pkt)
    (out_cv : W.Val (fun _ => ∀ w : A.Place, TruncPoly (Res (A.finPlace w)) (A.rootLen n w)))
    (hev_cv : TreeEval W ta H_hi
      (fun p i' ω w => TruncPoly.embedVec (Nat.div_le_self (A.rootLen n w) _) (d i' ω p w))
      out_cv)
    (w : A.Place) (j : Fin (A.rootLen n w)) :
    let s_req := M + h - (j.val : ℝ) * z / (A.rootLen n w : ℝ)
    W.At (up s_req) (fun i' ω => truncQuot (A.finPlace w) A.q (A.δ_mem w) (Nat.succ_le_of_lt j.isLt)
        (out_pkt i' ω w)) ↔
      W.At (up s_req) (fun i' ω => (out_cv i' ω w).coeff j) := by
  intro s_req
  set K_star : ℕ := Finset.univ.sup (A.rootLen n)
  set γ : ℝ := (1 + 2 * η) ^ t.height - 1
  have hη_pos : 0 < η := ta.η_pos
  have h1p : 1 < 1 + 2 * η := by linarith
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    have : (1 : ℝ) < (1 + 2 * η) ^ t.height := one_lt_pow₀ h1p (by omega)
    linarith
  have hK_w_pos : 0 < A.rootLen n w := Nat.pos_of_ne_zero (by intro h0; have := j.isLt; omega)
  have hK_w_le : A.rootLen n w ≤ K_star := Finset.le_sup (f := A.rootLen n) (Finset.mem_univ w)
  have hK_star_pos : 0 < K_star := lt_of_lt_of_le hK_w_pos hK_w_le
  have hd0_pos : 0 < t.denom := t.denom_pos
  have hz_pos : 0 < z := by
    have : (0 : ℝ) < 3 * (t.denom : ℝ) * (K_star : ℝ) * h := by positivity
    linarith
  have hγ_le8 : γ ≤ 1 / 8 := by
    have hdk : (1 : ℝ) ≤ (t.denom : ℝ) * (K_star : ℝ) := by
      have : 1 ≤ t.denom * K_star := Nat.mul_pos hd0_pos hK_star_pos
      exact_mod_cast this
    nlinarith only [hγ, hdk, hγ_pos]
  have hz_le_M : z ≤ M := by
    rw [hM_eq, le_div_iff₀ hγ_pos]
    have : 2 * γ ≤ 1 := by linarith only [hγ_le8]
    have hZ0_pos : 0 < 3 * (t.denom : ℝ) * (K_star : ℝ) * h := by positivity
    nlinarith only [hz_hi, this, hZ0_pos, hγ_pos]
  have hC_nn : 0 ≤ M - z := by linarith only [hz_le_M]
  have hs_req_le_H : s_req ≤ H_hi := by
    have hnn : 0 ≤ (j.val : ℝ) * z / (A.rootLen n w : ℝ) := by positivity
    dsimp only [s_req]; linarith only [hH_hi, hnn, hh]
  have hH_hi_nn : 0 ≤ H_hi := by
    have hM_nn : 0 ≤ M := by linarith only [hz_pos, hz_le_M]
    linarith only [hH_hi, hM_nn, hh]
  -- Useful relation `leafLen n p w = p.share * rootLen n w` (and positivity of `leafLen n p w`).
  have hleafLen_cast (p : LeafPath t) (w' : A.Place) :
      (A.leafLen n p w' : ℝ) = p.share * (A.rootLen n w' : ℝ) := by
    unfold TreeAlphabet.leafLen
    rw [LeafPath.cast_div_two_pow_depth (A.denom_dvd_rootLen n w') p]
  have hleafLen_pos (p : LeafPath t) : 0 < A.leafLen n p w := by
    have hcast := hleafLen_cast p w
    have hpos : (0 : ℝ) < (A.leafLen n p w : ℝ) := by
      rw [hcast]; unfold LeafPath.share; positivity
    exact_mod_cast hpos
  -- Step 1: Project `hev_cv` to place `w`, expand via `TruncPoly.eq_sum_scalar_Xpow`,
  -- and express `(out_cv w).coeff j` as the sum over `∑ (σ p).val = j.val` of field `TreeEval`s.
  let ev_w : (∀ w' : A.Place, TruncPoly (Res (A.finPlace w')) (A.rootLen n w')) →+*
      TruncPoly (Res (A.finPlace w)) (A.rootLen n w) := Pi.evalRingHom _ w
  have hev_cv_w := hev_cv.map ev_w
  -- For every tuple `σ : ∀ p, Fin (A.leafLen n p w)`, pick a field `TreeEval` witness `y_fld σ`.
  have hd_has0 (p : LeafPath t) (i : Fin (A.leafLen n p w)) :
      W.Has (Probe.tap 0 : Probe L (ta.leafSec p) _) (fun i' ω => d i' ω p w i) :=
    World.has_tap.mpr ⟨hd_assigns.typed (f := fun _ x => x p w i)
        (.of_forall fun _ _ _ h' => h' p w i le_rfl),
      hd_assigns.zero.map (fun _ x => x p w i)⟩
  let y_fld (σ : ∀ p : LeafPath t, Fin (A.leafLen n p w)) : W.Val (fun _ => Res (A.finPlace w)) :=
    (TreeEval.exists_eval ta (H := H_hi) (fun p i' ω => d i' ω p w (σ p))
      (fun p => hd_has0 p (σ p))).choose
  have hy_fld (σ : ∀ p : LeafPath t, Fin (A.leafLen n p w)) :
      TreeEval W ta H_hi (fun p i' ω => d i' ω p w (σ p)) (y_fld σ) :=
    (TreeEval.exists_eval ta (H := H_hi) (fun p i' ω => d i' ω p w (σ p))
      (fun p => hd_has0 p (σ p))).choose_spec
  have hev_cv_sum :
      TreeEval W ta H_hi
        (fun p i' ω => TruncPoly.embedVec (Nat.div_le_self (A.rootLen n w) _) (d i' ω p w))
        (∑ σ : (∀ p : LeafPath t, Fin (A.leafLen n p w)),
          fun i' ω => TruncPoly.Xpow (∑ p : LeafPath t, (σ p).val) * TruncPoly.scalar (y_fld σ i' ω)) := by
    have htuple := TreeEval.sum_tuple hH_hi_nn
      (s := fun p : LeafPath t => (Finset.univ : Finset (Fin (A.leafLen n p w))))
      (f := fun p i i' ω => TruncPoly.scalar (d i' ω p w i) * TruncPoly.Xpow i.val)
      (hf := fun p i _ =>
        World.has_tap.mpr
          ⟨(hd_has0 p i).typed.map (fun _ c => TruncPoly.scalar c * TruncPoly.Xpow i.val),
           (World.has_tap.mp (hd_has0 p i)).2.map (fun _ c => TruncPoly.scalar c * TruncPoly.Xpow i.val)⟩)
      (y := fun σ i' ω => TruncPoly.Xpow (∑ p : LeafPath t, (σ p).val) *
        TruncPoly.scalar (y_fld σ i' ω))
      (hy := fun σ _ => by
        have hsc := (hy_fld σ).map (TruncPoly.scalarRingHom (F := Res (A.finPlace w)) (K := A.rootLen n w))
        have hsm := hsc.smul_finset Finset.univ (fun p => TruncPoly.Xpow (K := A.rootLen n w) (σ p).val)
        have hprod_X (s : Finset (LeafPath t)) :
            (∏ p ∈ s, TruncPoly.Xpow (F := Res (A.finPlace w)) (K := A.rootLen n w) (σ p).val) =
              TruncPoly.Xpow (F := Res (A.finPlace w)) (K := A.rootLen n w) (∑ p ∈ s, (σ p).val) := by
          induction s using Finset.induction_on with
          | empty => ext k; rfl
          | @insert p s hp ih =>
            rw [Finset.prod_insert hp, Finset.sum_insert hp, ih, TruncPoly.Xpow_mul_Xpow]
        convert hsm using 1
        · funext p i' ω; simp only [Finset.mem_univ, ↓reduceIte, mul_comm]; rfl
        · funext i' ω; rw [hprod_X Finset.univ]; rfl)
    have hpi_univ : Fintype.piFinset (fun p : LeafPath t => (Finset.univ : Finset (Fin (A.leafLen n p w)))) =
        Finset.univ := by ext σ; simp
    rw [hpi_univ] at htuple
    convert htuple using 1
    funext p i' ω
    rw [Finset.sum_apply, Finset.sum_apply]
    ext k
    change (TruncPoly.embedVec (show A.leafLen n p w ≤ A.rootLen n w from Nat.div_le_self _ _) (d i' ω p w)).coeff k = _
    rw [TruncPoly.embedVec_coeff, TruncPoly.sum_coeff]
    by_cases hk : k.val < A.leafLen n p w
    · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k.val, hk⟩]
      · rw [TruncPoly.scalar_mul_Xpow_coeff, ite_eq_left rfl]
      · intro i _ hi
        rw [TruncPoly.scalar_mul_Xpow_coeff, ite_eq_right (fun h => hi (Fin.ext h.symm))]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [dite_eq_right hk]
      symm
      exact Finset.sum_eq_zero fun i _ => by
        rw [TruncPoly.scalar_mul_Xpow_coeff, ite_eq_right (by have := i.isLt; omega)]
  have hcv_diff : W.Has (Probe.tap (up H_hi) : Probe L sec _)
      (fun i' ω => (out_cv i' ω w).coeff j -
        ∑ σ ∈ Finset.univ.filter (fun σ : ∀ p : LeafPath t, Fin (A.leafLen n p w) =>
          ∑ p, (σ p).val = j.val), y_fld σ i' ω) := by
    have hsub := TreeEval.sub_has hH_hi_nn hev_cv_w hev_cv_sum
    have hsub_j := World.has_tap.mpr
      ⟨hsub.typed.map (fun _ p => p.coeff j), (World.has_tap.mp hsub).2.map (fun _ p => p.coeff j)⟩
    refine hsub_j.congr (.of_forall fun i' => funext fun ω => ?_)
    simp only [Pi.sub_apply, Finset.sum_apply, TruncPoly.sub_coeff,
      TruncPoly.sum_coeff, TruncPoly.Xpow_mul_scalar_coeff]
    rw [Finset.sum_filter]
    rfl
  -- Step 2: Project `hev_pkt` to `BatchQuot (A.finPlace w) A.q (A.δ_mem w) (j.val + 1)` and expand
  -- each leaf `p` over `Option (Fin (A.leafLen n p w))` (`some i` = independent digit, `none` = remainder).
  let proj_j : A.RootQuot n →+* BatchQuot (A.finPlace w) A.q (A.δ_mem w) (j.val + 1) :=
    (truncQuot (A.finPlace w) A.q (A.δ_mem w) (Nat.succ_le_of_lt j.isLt)).comp (Pi.evalRingHom _ w)
  have hev_pkt_j := hev_pkt.map proj_j
  let mk_j := batchQuotMk (A.finPlace w) A.q (A.δ_mem w) (j.val + 1)
  let rem_leaf (p : LeafPath t) (x : digitSpace A n) : BatchRing K A.q A.δ :=
    rawLeafVal A n p ((rawToDigitEquiv A n).symm x) -
      ∑ i : Fin (A.leafLen n p w),
        BatchRing.scalar (repOf (A.finPlace w) (x p w i)) * BatchRing.Tpow i.val
  have hrem_mem (p : LeafPath t) (x : digitSpace A n) :
      rem_leaf p x ∈ idealT (A.finPlace w) A.q (A.δ_mem w) (A.leafLen n p w) :=
    rawLeaf_digit_decomp A n p w x
  have hrem_typed (p : LeafPath t) : (digitEnv A ta n).Typed (ta.leafSec p) (rem_leaf p) := by
    intro x₁ x₂ hx
    have heq_p : ((rawToDigitEquiv A n).symm x₁) p = ((rawToDigitEquiv A n).symm x₂) p := by
      have h1 : (leafToDigitEquiv A n p) (((rawToDigitEquiv A n).symm x₁) p) = x₁ p := by
        have := congrFun ((rawToDigitEquiv A n).apply_symm_apply x₁) p; exact this
      have h2 : (leafToDigitEquiv A n p) (((rawToDigitEquiv A n).symm x₂) p) = x₂ p := by
        have := congrFun ((rawToDigitEquiv A n).apply_symm_apply x₂) p; exact this
      apply (leafToDigitEquiv A n p).injective
      rw [h1, h2]; funext w' i'; exact hx p w' i' le_rfl
    dsimp only [rem_leaf, rawLeafVal]
    rw [heq_p]
    have hsum_eq :
        (∑ i : Fin (A.leafLen n p w),
          BatchRing.scalar (repOf (A.finPlace w) (x₁ p w i)) * BatchRing.Tpow i.val :
            BatchRing K A.q A.δ) =
        ∑ i : Fin (A.leafLen n p w),
          BatchRing.scalar (repOf (A.finPlace w) (x₂ p w i)) * BatchRing.Tpow i.val :=
      Finset.sum_congr rfl fun i _ => by rw [hx p w i le_rfl]
    rw [hsum_eq]
  let f_opt (p : LeafPath t) (o : Option (Fin (A.leafLen n p w))) :
      W.Val (fun _ => BatchQuot (A.finPlace w) A.q (A.δ_mem w) (j.val + 1)) :=
    match o with
    | some i => fun i' ω => mk_j (BatchRing.scalar (repOf (A.finPlace w) (d i' ω p w i)) *
        BatchRing.Tpow i.val)
    | none => fun i' ω => mk_j (rem_leaf p (d i' ω))
  let deg_opt (p : LeafPath t) (o : Option (Fin (A.leafLen n p w))) : ℕ :=
    match o with
    | some i => i.val
    | none => A.leafLen n p w
  have hf_opt_has0 (p : LeafPath t) (o : Option (Fin (A.leafLen n p w))) :
      W.Has (Probe.tap 0 : Probe L (ta.leafSec p) _) (f_opt p o) := by
    cases o with
    | some i =>
      exact World.has_tap.mpr
        ⟨(hd_has0 p i).typed.map (fun _ c => mk_j (BatchRing.scalar (repOf (A.finPlace w) c) * BatchRing.Tpow i.val)),
         (World.has_tap.mp (hd_has0 p i)).2.map (fun _ c => mk_j (BatchRing.scalar (repOf (A.finPlace w) c) * BatchRing.Tpow i.val))⟩
    | none =>
      exact World.has_tap.mpr ⟨hd_assigns.typed (f := fun _ x => mk_j (rem_leaf p x))
          (.of_forall fun _ _ _ hx => by dsimp only; rw [hrem_typed p hx]),
        hd_assigns.zero.map (fun _ x => mk_j (rem_leaf p x))⟩
  -- Graded ideal family `I_q m := (idealT ... m).map mk_j` on `BatchQuot _ (j.val + 1)`.
  let I_q (m : ℕ) : Ideal (BatchQuot (A.finPlace w) A.q (A.δ_mem w) (j.val + 1)) :=
    (idealT (A.finPlace w) A.q (A.δ_mem w) m).map mk_j
  have hIq_mul : ∀ a b x y, x ∈ I_q a → y ∈ I_q b → x * y ∈ I_q (a + b) := by
    intro a b x y hx hy
    dsimp only [I_q, mk_j, batchQuotMk] at hx hy ⊢
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx hy ⊢
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    exact ⟨x₀ * y₀, idealT_mul_mem (A.finPlace w) A.q (A.δ_mem w) hx₀ hy₀, map_mul _ x₀ y₀⟩
  have hIq_bot (m : ℕ) (hm : j.val + 1 ≤ m) (x) (hx : x ∈ I_q m) : x = 0 := by
    dsimp only [I_q, mk_j, batchQuotMk] at hx
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (idealT_antitone (A.finPlace w) A.q (A.δ_mem w) hm hx₀)
  have hf_opt_mem (p : LeafPath t) (o : Option (Fin (A.leafLen n p w))) (i' : ι) (ω : W.Ω) :
      f_opt p o i' ω ∈ I_q (deg_opt p o) := by
    cases o with
    | some i =>
      exact Ideal.mem_map_of_mem mk_j (Ideal.mul_mem_left _ _ (Tpow_mem_idealT _ A.q (A.δ_mem w) i.val))
    | none =>
      exact Ideal.mem_map_of_mem mk_j (hrem_mem p (d i' ω))
  -- Choose canonical `TreeEval` output `y_opt τ` for every tuple `τ : ∀ p, Option (Fin (A.leafLen n p w))`:
  -- - if `∑ deg ≥ j + 1`: `0` (via `TreeEval.exists_eval_ideal` + `hIq_bot`)
  -- - if `∀ p, (τ p).isSome` and `∑ deg = j`: `insertTopDigit (redQuot (y_ring τ))`
  -- - otherwise (`∑ deg < j` or `∃ none` with `∑ deg ≤ j`): arbitrary `exists_eval` (will be supplied at `s_req`!)
  let isMain (τ : ∀ p : LeafPath t, Option (Fin (A.leafLen n p w))) : Prop :=
    (∀ p, (τ p).isSome) ∧ ∑ p : LeafPath t, deg_opt p (τ p) = j.val
  have hchoose_opt (τ : ∀ p : LeafPath t, Option (Fin (A.leafLen n p w))) :
      ∃ y : W.Val (fun _ => BatchQuot (A.finPlace w) A.q (A.δ_mem w) (j.val + 1)),
        TreeEval W ta H_hi (fun p => f_opt p (τ p)) y ∧
        (j.val + 1 ≤ ∑ p, deg_opt p (τ p) → y = 0) ∧
        (∀ hmain : isMain τ,
          y = fun i' ω => insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val
            (y_fld (fun p => (τ p).get (hmain.1 p)) i' ω)) := by
    by_cases hgt : j.val + 1 ≤ ∑ p, deg_opt p (τ p)
    · obtain ⟨y, hy, hyI⟩ := TreeEval.exists_eval_ideal I_q hIq_mul ta (H := H_hi)
        (fun p => deg_opt p (τ p)) (fun p => f_opt p (τ p))
        (fun p => hf_opt_has0 p (τ p)) (fun p i' ω => hf_opt_mem p (τ p) i' ω)
      have hy0 : y = 0 := funext fun i' => funext fun ω => hIq_bot _ hgt _ (hyI i' ω)
      rw [hy0] at hy
      exact ⟨0, hy, fun _ => rfl, fun hmain => (by omega : False).elim⟩
    · by_cases hmain : isMain τ
      · -- Factor `Tpow (i_p)` out of each leaf, reduce by `redQuot`, and match `y_fld`!
        let σ : ∀ p : LeafPath t, Fin (A.leafLen n p w) := fun p => (τ p).get (hmain.1 p)
        have hτ_eq (p : LeafPath t) : τ p = some (σ p) := (Option.some_get (hmain.1 p)).symm
        have hsum_σ : ∑ p : LeafPath t, (σ p).val = j.val := by
          have h1 := hmain.2
          have h2 : ∀ p, deg_opt p (τ p) = (σ p).val := fun p => by rw [hτ_eq p]
          simpa only [h2] using h1
        have hsc_has0 (p : LeafPath t) :
            W.Has (Probe.tap 0 : Probe L (ta.leafSec p) _)
              (fun i' ω => mk_j (BatchRing.scalar (repOf (A.finPlace w) (d i' ω p w (σ p))))) :=
          World.has_tap.mpr
            ⟨(hd_has0 p (σ p)).typed.map (fun _ c => mk_j (BatchRing.scalar (repOf (A.finPlace w) c))),
             (World.has_tap.mp (hd_has0 p (σ p))).2.map (fun _ c => mk_j (BatchRing.scalar (repOf (A.finPlace w) c)))⟩
        obtain ⟨y_sc, hy_sc⟩ := TreeEval.exists_eval ta (H := H_hi)
          (fun p i' ω => mk_j (BatchRing.scalar (repOf (A.finPlace w) (d i' ω p w (σ p))))) hsc_has0
        have hsm := hy_sc.smul_finset Finset.univ (fun p => mk_j (BatchRing.Tpow (σ p).val))
        have hprod_T : (∏ p : LeafPath t, mk_j (BatchRing.Tpow (σ p).val)) = mk_j (BatchRing.Tpow j.val) := by
          rw [← map_prod]
          congr 1
          rw [← hsum_σ]
          have hprod_aux (s : Finset (LeafPath t)) :
              (∏ p ∈ s, (BatchRing.Tpow (σ p).val : BatchRing K A.q A.δ)) =
                BatchRing.Tpow (∑ p ∈ s, (σ p).val) := by
            induction s using Finset.induction_on with
            | empty => simp [BatchRing.Tpow_zero]
            | @insert p s hp ih =>
              rw [Finset.prod_insert hp, Finset.sum_insert hp, ih, BatchRing.Tpow_add]
          exact hprod_aux Finset.univ
        -- Note `redQuot y_sc` is a `TreeEval` of `(d p w (σ p))`, so it agrees with `y_fld σ` up to `up H_hi`!
        have hred_ev : TreeEval W ta H_hi (fun p i' ω => d i' ω p w (σ p))
            (fun i' ω => redQuot (A.finPlace w) A.q (A.δ_mem w) j.val (y_sc i' ω)) := by
          have h1 := hy_sc.map (redQuot (A.finPlace w) A.q (A.δ_mem w) j.val)
          convert h1 using 1
          funext p i' ω
          rw [redQuot_scalar, red_repOf]
        have hdiff_fld := TreeEval.sub_has hH_hi_nn hred_ev (hy_fld σ)
        -- Build `TreeEval` directly with output `insertTopDigit (y_fld σ)` using `hdiff_fld`!
        have hsm_ev : TreeEval W ta H_hi (fun p => f_opt p (τ p))
            (fun i' ω => insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val
              (redQuot (A.finPlace w) A.q (A.δ_mem w) j.val (y_sc i' ω))) := by
          convert hsm using 1
          · funext p i' ω
            rw [hτ_eq p]
            simp only [f_opt, Finset.mem_univ, ↓reduceIte, ← map_mul, mul_comm]
          · funext i' ω
            rw [hprod_T, Tpow_mul_eq_insertTopDigit]
        -- Shift output of `hsm_ev` from `insertTopDigit (redQuot y_sc)` to `insertTopDigit (y_fld σ)`!
        have hdiff_ins : W.Has (Probe.tap (up H_hi) : Probe L sec _)
            (fun i' ω =>
              insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val
                (redQuot (A.finPlace w) A.q (A.δ_mem w) j.val (y_sc i' ω)) -
              insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val (y_fld σ i' ω)) := by
          have h1 : W.Has (Probe.tap (up H_hi) : Probe L sec _)
              (fun i' ω => insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val
                (redQuot (A.finPlace w) A.q (A.δ_mem w) j.val (y_sc i' ω) - y_fld σ i' ω)) :=
            World.has_tap.mpr
              ⟨hdiff_fld.typed.map (fun _ c => insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val c),
               (World.has_tap.mp hdiff_fld).2.map (fun _ c => insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val c)⟩
          exact h1.congr (.of_forall fun _ => funext fun _ => map_sub _ _ _)
        have hy_fld_ins0 : W.Has (Probe.tap 0 : Probe L sec _)
            (fun i' ω => insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val (y_fld σ i' ω)) :=
          World.has_tap.mpr
            ⟨(hy_fld σ).out_has_zero.typed.map (fun _ c => insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val c),
             (World.has_tap.mp (hy_fld σ).out_has_zero).2.map (fun _ c => insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val c)⟩
        have hsm_ev' : TreeEval W ta H_hi (fun p => f_opt p (τ p))
            (fun i' ω => insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val (y_fld σ i' ω)) := by
          cases ta with
          | leaf _ _ _ _ _ =>
            obtain ⟨_, hd⟩ := hsm_ev
            refine ⟨hy_fld_ins0, ?_⟩
            have hadd := hd.add hdiff_ins
            exact hadd.congr (.of_forall fun _ => funext fun _ => by
              simp only [Pi.add_apply, Pi.sub_apply]; abel)
          | node a hη tl tr hall =>
            obtain ⟨yl, yr, hl, hr, _, hd⟩ := hsm_ev
            have hdm : W.Has (Probe.mask (I := a.all) a.mid 0 (up H_hi))
                (fun i' ω =>
                  insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val
                    (redQuot (A.finPlace w) A.q (A.δ_mem w) j.val (y_sc i' ω)) -
                  insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val (y_fld σ i' ω)) :=
              (World.has_tap.mpr ⟨hdiff_ins.typed.mono a.mid_le, (World.has_tap.mp hdiff_ins).2⟩).mono
                (Probe.mask_le_tap a.mid_le fun _ _ => by simpa using hH_hi_nn)
            refine ⟨yl, yr, hl, hr, hy_fld_ins0, ?_⟩
            exact (hd.add hdm).congr (.of_forall fun _ => funext fun _ => by
              simp only [Pi.add_apply, Pi.sub_apply]; abel)
        exact ⟨_, hsm_ev', fun h => (hgt h).elim, fun _ => rfl⟩
      · obtain ⟨y, hy⟩ := TreeEval.exists_eval ta (H := H_hi) (fun p => f_opt p (τ p))
          (fun p => hf_opt_has0 p (τ p))
        exact ⟨y, hy, fun h => (hgt h).elim, fun hm => (hmain hm).elim⟩
  choose y_opt hy_opt_ev hy_opt_zero hy_opt_main using hchoose_opt
  -- Step 3: Show every non-main tuple `τ` with `∑ deg ≤ j.val` has `W.At (up s_req) (y_opt τ)`
  -- via `TreeEval.propagate_shifted` with `C := M - z`!
  have hnonmain_at (τ : ∀ p : LeafPath t, Option (Fin (A.leafLen n p w))) (hnm : ¬ isMain τ) :
      W.At (up s_req) (y_opt τ) := by
    by_cases hgt : j.val + 1 ≤ ∑ p, deg_opt p (τ p)
    · rw [hy_opt_zero τ hgt]; exact W.at_zero
    · have hle_j : ∑ p, deg_opt p (τ p) ≤ j.val := by omega
      let u_fn (p : LeafPath t) : ℝ :=
        match τ p with
        | some i => (1 - (i.val : ℝ) / (A.leafLen n p w : ℝ)) * z
        | none => z / (K_star : ℝ)
      have hu_nn (p : LeafPath t) : 0 ≤ u_fn p := by
        dsimp only [u_fn]
        cases hτp : τ p with
        | some i =>
          have h1 : (i.val : ℝ) / (A.leafLen n p w : ℝ) ≤ 1 := by
            rw [div_le_one (by exact_mod_cast hleafLen_pos p)]; exact_mod_cast i.isLt.le
          exact mul_nonneg (by linarith) hz_pos.le
        | none => positivity
      have hu_has (p : LeafPath t) :
          W.Has (Probe.tap (up ((M - z) + u_fn p)) : Probe L (ta.leafSec p) _) (f_opt p (τ p)) := by
        cases hτp : τ p with
        | some i =>
          have htemp : (M - z) + u_fn p = M - (i.val : ℝ) * z / (A.leafLen n p w : ℝ) := by
            dsimp only [u_fn]; rw [hτp]; ring
          rw [htemp]
          exact World.has_tap.mpr ⟨(hf_opt_has0 p (some i)).typed,
            (hd_in p w i).map (fun _ c => mk_j (BatchRing.scalar (repOf (A.finPlace w) c) * BatchRing.Tpow i.val))⟩
        | none =>
          -- Every independent digit `(w', i')` of leaf `p` is tapped at `≥ (M - z) + z / K_star`!
          have hAt_p : W.At (up ((M - z) + z / (K_star : ℝ))) (fun i' ω => d i' ω p) := by
            refine World.at_pi.mpr fun w' => World.at_pi.mpr fun i' => ?_
            have hLpos : 0 < A.leafLen n p w' := Nat.pos_of_ne_zero (by intro h0; have := i'.isLt; omega)
            have hLle : A.leafLen n p w' ≤ K_star :=
              (Nat.div_le_self _ _).trans (Finset.le_sup (f := A.rootLen n) (Finset.mem_univ w'))
            have hcool : (M - z) + z / (K_star : ℝ) ≤ M - (i'.val : ℝ) * z / (A.leafLen n p w' : ℝ) := by
              have h1 : (i'.val : ℝ) + 1 ≤ (A.leafLen n p w' : ℝ) := by exact_mod_cast i'.isLt
              have h2 : (1 : ℝ) / (K_star : ℝ) ≤ 1 / (A.leafLen n p w' : ℝ) :=
                one_div_le_one_div_of_le (by exact_mod_cast hLpos) (by exact_mod_cast hLle)
              have h3 : (i'.val : ℝ) / (A.leafLen n p w' : ℝ) ≤ 1 - 1 / (A.leafLen n p w' : ℝ) := by
                rw [le_sub_iff_add_le, ← add_div, div_le_one (by exact_mod_cast hLpos)]; exact h1
              have h4 : (i'.val : ℝ) * z / (A.leafLen n p w' : ℝ) =
                  ((i'.val : ℝ) / (A.leafLen n p w' : ℝ)) * z := by ring
              have h5 : z / (K_star : ℝ) = (1 / (K_star : ℝ)) * z := by ring
              rw [h4, h5]
              nlinarith only [h2, h3, hz_pos]
            exact (hd_in p w' i').cool (by simpa using hcool)
          let g_rem : (∀ w' : A.Place, Fin (A.leafLen n p w') → Res (A.finPlace w')) →
              BatchQuot (A.finPlace w) A.q (A.δ_mem w) (j.val + 1) := fun dp =>
            mk_j (⟨A.S.M p *ᵥ (A.leaf n p).sig ((leafToDigitEquiv A n p).symm dp)⟩ -
              ∑ i : Fin (A.leafLen n p w),
                BatchRing.scalar (repOf (A.finPlace w) (dp w i)) * BatchRing.Tpow i.val)
          have hAt_rem : W.At (up ((M - z) + u_fn p)) (f_opt p none) := by
            dsimp only [u_fn]; rw [hτp]
            exact (hAt_p.map (fun _ dp => g_rem dp)).congr (.of_forall fun _ => funext fun _ => rfl)
          exact World.has_tap.mpr ⟨(hf_opt_has0 p none).typed, hAt_rem⟩
      -- Bound `∑ p, p.share * u_fn p` from below!
      have hu_le_z (p : LeafPath t) : u_fn p ≤ z := by
        dsimp only [u_fn]
        cases hτp : τ p with
        | some i =>
          have hnn : 0 ≤ (i.val : ℝ) / (A.leafLen n p w : ℝ) := by positivity
          nlinarith only [hnn, hz_pos]
        | none =>
          have h1 : (1 : ℝ) ≤ (K_star : ℝ) := by exact_mod_cast hK_star_pos
          rw [div_le_iff₀ (by positivity)]; nlinarith only [h1, hz_pos]
      have havg_le_z : TreeEval.weightedAvg η u_fn ≤ z := by
        unfold TreeEval.weightedAvg
        calc ∑ p : LeafPath t, p.share * u_fn p / (1 + 2 * η) ^ p.depth
            ≤ ∑ p : LeafPath t, p.share * z := by
              refine Finset.sum_le_sum fun p _ => ?_
              have hpow : (1 : ℝ) ≤ (1 + 2 * η) ^ p.depth := one_le_pow₀ (by linarith)
              have hsh : 0 ≤ p.share := by unfold LeafPath.share; positivity
              exact (div_le_self (mul_nonneg hsh (hu_nn p)) hpow).trans
                (mul_le_mul_of_nonneg_left (hu_le_z p) hsh)
          _ = z := by rw [← Finset.sum_mul, LeafPath.sum_share, one_mul]
      have hH_le : (M - z) + TreeEval.weightedAvg η u_fn ≤ H_hi := by linarith only [havg_le_z, hH_hi, hh]
      have hprop := (hy_opt_ev τ).propagate_shifted hC_nn hu_nn hu_has hH_le
      -- Compute `∑ p, p.share * u_fn p ≥ (1 - j.val / K_w) * z + z / (d₀ * K_star)`!
      have hsum_term (p : LeafPath t) :
          p.share * u_fn p =
            (p.share * z - (deg_opt p (τ p) : ℝ) * z / (A.rootLen n w : ℝ)) +
            if (τ p).isNone then p.share * z / (K_star : ℝ) else 0 := by
        have hsh_pos : (0 : ℝ) < p.share := by unfold LeafPath.share; positivity
        cases hτp : τ p with
        | some i =>
          simp only [u_fn, deg_opt, hτp, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, add_zero]
          rw [hleafLen_cast p w]
          have hne : p.share ≠ 0 := hsh_pos.ne'
          field_simp [hne]
        | none =>
          simp only [u_fn, deg_opt, hτp, Option.isNone_none, ↓reduceIte]
          rw [hleafLen_cast p w]
          have hKw : (A.rootLen n w : ℝ) ≠ 0 := by exact_mod_cast hK_w_pos.ne'
          field_simp [hKw]
          ring
      have hsum_eq : ∑ p : LeafPath t, p.share * u_fn p =
          (1 - ((∑ p : LeafPath t, deg_opt p (τ p) : ℕ) : ℝ) / (A.rootLen n w : ℝ)) * z +
          (∑ p : LeafPath t, if (τ p).isNone then p.share * z / (K_star : ℝ) else 0) := by
        simp_rw [hsum_term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          LeafPath.sum_share, one_mul, ← Finset.sum_div, ← Finset.sum_mul, Nat.cast_sum]
        ring
      have hgain : (1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * z +
            z / ((t.denom : ℝ) * (K_star : ℝ)) ≤ ∑ p : LeafPath t, p.share * u_fn p := by
        rw [hsum_eq]
        by_cases hlt : ∑ p, deg_opt p (τ p) < j.val
        · have h1 : ((∑ p, deg_opt p (τ p) : ℕ) : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
          have h2 : 0 ≤ ∑ p : LeafPath t, if (τ p).isNone then p.share * z / (K_star : ℝ) else 0 :=
            Finset.sum_nonneg fun p _ => by
              split_ifs
              · unfold LeafPath.share; positivity
              · exact le_rfl
          have h3 : z / ((t.denom : ℝ) * (K_star : ℝ)) ≤ z / (A.rootLen n w : ℝ) := by
            have hdk : (A.rootLen n w : ℝ) ≤ (t.denom : ℝ) * (K_star : ℝ) := by
              have : A.rootLen n w ≤ 1 * K_star := by simpa using hK_w_le
              have : 1 * K_star ≤ t.denom * K_star := Nat.mul_le_mul_right K_star hd0_pos
              exact_mod_cast (le_trans (by simpa using hK_w_le) this)
            exact div_le_div_of_nonneg_left hz_pos.le (by exact_mod_cast hK_w_pos) hdk
          have h4 : (1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * z + z / (A.rootLen n w : ℝ) ≤
              (1 - ((∑ p, deg_opt p (τ p) : ℕ) : ℝ) / (A.rootLen n w : ℝ)) * z := by
            have hKw : (0 : ℝ) < (A.rootLen n w : ℝ) := by exact_mod_cast hK_w_pos
            have hsub : ((j.val : ℝ) - ((∑ p, deg_opt p (τ p) : ℕ) : ℝ)) / (A.rootLen n w : ℝ) ≥
                1 / (A.rootLen n w : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hKw.le
            rw [sub_div] at hsub
            have hmul := mul_le_mul_of_nonneg_right hsub hz_pos.le
            have hring : 1 / (A.rootLen n w : ℝ) * z = z / (A.rootLen n w : ℝ) := by ring
            linarith only [hmul, hring]
          linarith only [h2, h3, h4]
        · have heq_j : ∑ p, deg_opt p (τ p) = j.val := by omega
          have hex_none : ∃ p₀ : LeafPath t, (τ p₀).isNone := by
            by_contra hall
            push Not at hall
            exact hnm ⟨fun p => by
              cases h : τ p
              · exact ((hall p) (by simp [h])).elim
              · simp, heq_j⟩
          obtain ⟨p₀, hp₀⟩ := hex_none
          have hsh_ge : (1 : ℝ) / (t.denom : ℝ) ≤ p₀.share := by
            unfold LeafPath.share GateTree.denom
            have hpow : (2 : ℝ) ^ p₀.depth ≤ (2 : ℝ) ^ t.height :=
              pow_le_pow_right₀ (by norm_num) p₀.depth_le_height
            rw [Nat.cast_pow, Nat.cast_ofNat, _root_.one_div_pow]
            exact one_div_le_one_div_of_le (by positivity) hpow
          have hsingle : p₀.share * z / (K_star : ℝ) ≤
              ∑ p : LeafPath t, if (τ p).isNone then p.share * z / (K_star : ℝ) else 0 := by
            have hle := Finset.single_le_sum
              (f := fun p : LeafPath t => if (τ p).isNone then p.share * z / (K_star : ℝ) else 0)
              (fun p _ => by
                split_ifs
                · unfold LeafPath.share; positivity
                · exact le_rfl)
              (Finset.mem_univ p₀)
            simpa only [hp₀, ↓reduceIte] using hle
          have hbound : z / ((t.denom : ℝ) * (K_star : ℝ)) ≤ p₀.share * z / (K_star : ℝ) := by
            have : z / ((t.denom : ℝ) * (K_star : ℝ)) = ((1 : ℝ) / (t.denom : ℝ)) * (z / (K_star : ℝ)) := by
              ring
            rw [this, mul_div_assoc]
            exact mul_le_mul_of_nonneg_right hsh_ge (by positivity)
          rw [heq_j]
          linarith only [hsingle, hbound]
      have havg_ge : s_req ≤ (M - z) + TreeEval.weightedAvg η u_fn := by
        have hwa := TreeEval.share_avg_div_le_weightedAvg hη_pos.le hu_nn
        have h1γ : (1 + 2 * η) ^ t.height = 1 + γ := by dsimp only [γ]; ring
        rw [h1γ] at hwa
        have h1γ_pos : 0 < 1 + γ := by linarith only [hγ_pos]
        have hle_jKw : (j.val : ℝ) / (A.rootLen n w : ℝ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast hK_w_pos)]; exact_mod_cast j.isLt.le
        have hnn_jKw : 0 ≤ (j.val : ℝ) / (A.rootLen n w : ℝ) := by positivity
        have hstep1 : ((1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * z +
              z / ((t.denom : ℝ) * (K_star : ℝ))) / (1 + γ) ≤ TreeEval.weightedAvg η u_fn :=
          (div_le_div_of_nonneg_right hgain h1γ_pos.le).trans hwa
        have hstep2 : (1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * z + h ≤
            ((1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * z + z / ((t.denom : ℝ) * (K_star : ℝ))) / (1 + γ) := by
          rw [le_div_iff₀ h1γ_pos]
          -- Need `h * (1 + γ) + γ * (1 - j / K_w) * z ≤ z / (d₀ * K_star)`!
          have hdk_pos : (0 : ℝ) < (t.denom : ℝ) * (K_star : ℝ) := by positivity
          have hterm1 : γ * (1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * z ≤
              (1 / 8) * (z / ((t.denom : ℝ) * (K_star : ℝ))) := by
            have h1 : 1 - (j.val : ℝ) / (A.rootLen n w : ℝ) ≤ 1 := by linarith only [hnn_jKw]
            have h2 : γ ≤ (1 / 8) / ((t.denom : ℝ) * (K_star : ℝ)) := by
              rw [le_div_iff₀ hdk_pos]; linarith only [hγ]
            have h3 : γ * z ≤ ((1 / 8) / ((t.denom : ℝ) * (K_star : ℝ))) * z :=
              mul_le_mul_of_nonneg_right h2 hz_pos.le
            have h4 : γ * (1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * z ≤ γ * z := by
              have hγz : 0 ≤ γ * z := mul_nonneg hγ_pos.le hz_pos.le
              have hmul := mul_le_mul_of_nonneg_left h1 hγz
              linarith only [hmul]
            have h5 : ((1 / 8) / ((t.denom : ℝ) * (K_star : ℝ))) * z =
                (1 / 8) * (z / ((t.denom : ℝ) * (K_star : ℝ))) := by ring
            linarith only [h3, h4, h5]
          have hterm2 : h * (1 + γ) ≤ (3 / 8) * (z / ((t.denom : ℝ) * (K_star : ℝ))) := by
            have h1 : 3 * h ≤ z / ((t.denom : ℝ) * (K_star : ℝ)) := by
              rw [le_div_iff₀ hdk_pos]; linarith only [hz_lo]
            nlinarith only [h1, hγ_le8, hh]
          have hzdk_pos : 0 ≤ z / ((t.denom : ℝ) * (K_star : ℝ)) := by positivity
          have hexp : ((1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * z + h) * (1 + γ) =
              (1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * z +
                γ * (1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * z + h * (1 + γ) := by ring
          linarith only [hexp, hterm1, hterm2, hzdk_pos]
        dsimp only [s_req]
        have heq_s : M + h - (j.val : ℝ) * z / (A.rootLen n w : ℝ) =
            (M - z) + ((1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * z + h) := by ring
        rw [heq_s]
        linarith only [hstep1, hstep2]
      exact (World.has_tap.mp hprop).2.cool (by simpa using havg_ge)
  -- Step 4: Sum `y_opt` over all `τ` using `TreeEval.sum_tuple`, compare to `proj_j (out_pkt)` via
  -- `TreeEval.sub_has`, subtract all supplied non-main terms, and finish by `insertTopDigit_injective`!
  have hev_opt_sum : TreeEval W ta H_hi
      (fun p i' ω => proj_j (rootQuotHom A n (rawLeafVal A n p ((rawToDigitEquiv A n).symm (d i' ω)))))
      (∑ τ : (∀ p : LeafPath t, Option (Fin (A.leafLen n p w))), y_opt τ) := by
    have htuple := TreeEval.sum_tuple hH_hi_nn
      (s := fun p : LeafPath t => (Finset.univ : Finset (Option (Fin (A.leafLen n p w)))))
      (f := f_opt) (hf := fun p o _ => hf_opt_has0 p o) (y := y_opt) (hy := fun τ _ => hy_opt_ev τ)
    have hpi_univ : Fintype.piFinset (fun p : LeafPath t =>
        (Finset.univ : Finset (Option (Fin (A.leafLen n p w))))) = Finset.univ := by ext τ; simp
    rw [hpi_univ] at htuple
    convert htuple using 1
    funext p i' ω
    rw [Finset.sum_apply, Finset.sum_apply, Fintype.sum_option]
    dsimp only [f_opt, rem_leaf, proj_j, rootQuotHom, mk_j]
    simp only [RingHom.coe_comp, Function.comp_apply, Pi.evalRingHom_apply, RingHom.pi_apply,
      truncQuot_mk, map_sub, map_sum]
    abel
  have hpkt_diff : W.Has (Probe.tap (up H_hi) : Probe L sec _)
      (fun i' ω => proj_j (out_pkt i' ω) -
        ∑ τ : (∀ p : LeafPath t, Option (Fin (A.leafLen n p w))), y_opt τ i' ω) := by
    have hsub := TreeEval.sub_has hH_hi_nn hev_pkt_j hev_opt_sum
    exact hsub.congr (.of_forall fun _ => funext fun _ => by simp [Finset.sum_apply])
  -- Split `∑ τ, y_opt τ` into `isMain` terms (which match `insertTopDigit ((out_cv w).coeff j)`)
  -- and `¬ isMain` terms (each already `W.At (up s_req)` by `hnonmain_at`)!
  have hmain_sum_eq (i' : ι) (ω : W.Ω) :
      (∑ τ ∈ Finset.univ.filter isMain, y_opt τ i' ω) =
        insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val
          (∑ σ ∈ Finset.univ.filter (fun σ : ∀ p : LeafPath t, Fin (A.leafLen n p w) =>
            ∑ p, (σ p).val = j.val), y_fld σ i' ω) := by
    rw [map_sum]
    refine Finset.sum_bij
      (fun τ hτ => fun p => (τ p).get ((Finset.mem_filter.mp hτ).2.1 p))
      (fun τ hτ => by
        rw [Finset.mem_filter] at hτ ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := hτ.2.2
        have h2 : ∀ p, deg_opt p (τ p) = ((τ p).get (hτ.2.1 p)).val := fun p => by
          conv_lhs => rw [← Option.some_get (hτ.2.1 p)]
        simpa only [h2] using h1)
      (fun τ₁ hτ₁ τ₂ hτ₂ heq => by
        have h1 := (Finset.mem_filter.mp hτ₁).2.1
        have h2 := (Finset.mem_filter.mp hτ₂).2.1
        funext p
        rw [← Option.some_get (h1 p), ← Option.some_get (h2 p), congrFun heq p])
      (fun σ hσ => by
        refine ⟨fun p => some (σ p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p => rfl, ?_⟩, rfl⟩
        exact (Finset.mem_filter.mp hσ).2)
      (fun τ hτ => by
        have hm := (Finset.mem_filter.mp hτ).2
        exact congrFun (congrFun (hy_opt_main τ hm) i') ω)
  have hdiff_total : W.At (up s_req)
      (fun i' ω => proj_j (out_pkt i' ω) -
        insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val ((out_cv i' ω w).coeff j)) := by
    have h1 : W.At (up s_req)
        (fun i' ω => proj_j (out_pkt i' ω) - ∑ τ, y_opt τ i' ω) :=
      (World.has_tap.mp hpkt_diff).2.cool (by simpa using hs_req_le_H)
    have h2 : W.At (up s_req)
        (∑ τ ∈ Finset.univ.filter (fun τ => ¬ isMain τ), y_opt τ) :=
      World.at_sum fun τ hτ => hnonmain_at τ (Finset.mem_filter.mp hτ).2
    have h3 : W.At (up s_req)
        (fun i' ω => insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val
          ((out_cv i' ω w).coeff j -
            ∑ σ ∈ Finset.univ.filter (fun σ : ∀ p : LeafPath t, Fin (A.leafLen n p w) =>
              ∑ p, (σ p).val = j.val), y_fld σ i' ω)) :=
      ((World.has_tap.mp hcv_diff).2.cool (by simpa using hs_req_le_H)).map
        (fun _ c => insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val c)
    refine ((h1.add h2).sub h3).congr (.of_forall fun i' => funext fun ω => ?_)
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, map_sub]
    have hsplit : (∑ τ : ∀ p : LeafPath t, Option (Fin (A.leafLen n p w)), y_opt τ i' ω) =
        (∑ τ ∈ Finset.univ.filter isMain, y_opt τ i' ω) +
          (∑ τ ∈ Finset.univ.filter (fun τ => ¬ isMain τ), y_opt τ i' ω) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit, hmain_sum_eq i' ω]
    abel
  -- Equivalence follows from `hdiff_total` and `insertTopDigit_injective`!
  let invIns : BatchQuot (A.finPlace w) A.q (A.δ_mem w) (j.val + 1) → Res (A.finPlace w) :=
    fun r => if h : ∃ c, insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val c = r
      then h.choose else 0
  have hinvIns (c : Res (A.finPlace w)) :
      invIns (insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val c) = c := by
    dsimp only [invIns]
    have hex : ∃ c', insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val c' =
        insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val c := ⟨c, rfl⟩
    rw [dite_eq_left hex]
    exact insertTopDigit_injective (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val hex.choose_spec
  constructor
  · intro hpkt_at
    have hins_at : W.At (up s_req)
        (fun i' ω => insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val
          ((out_cv i' ω w).coeff j)) :=
      (hpkt_at.sub hdiff_total).congr (.of_forall fun _ => funext fun _ => by
        simp only [Pi.sub_apply, proj_j, RingHom.coe_comp, Function.comp_apply, Pi.evalRingHom_apply]
        abel)
    exact (hins_at.map (fun _ r => invIns r)).congr (.of_forall fun _ => funext fun _ => hinvIns _)
  · intro hcv_at
    have hins_at : W.At (up s_req)
        (fun i' ω => insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val
          ((out_cv i' ω w).coeff j)) :=
      hcv_at.map (fun _ c => insertTopDigit (A.finPlace w) A.q (A.δ_mem w) (A.δ_val w) j.val c)
    exact (hdiff_total.add hins_at).congr (.of_forall fun _ => funext fun _ => by
      simp only [Pi.add_apply, proj_j, RingHom.coe_comp, Function.comp_apply, Pi.evalRingHom_apply]
      abel)

/-- Helper Lemma B: boundary supply for `D_cv(±M)`. Raising every moving digit tap at `z ∈ {-M, M}`
by `Δ = h + Z₀` supplies every output coordinate `(out_cv w).coeff j` at `M + h - j * z / K_w`. -/
private lemma raw_conv_boundary_at {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {t : GateTree} {η : ℝ} {sec : Sector} (A : TreeAlphabet K t D) (ta : TreeAngle t η sec) (n : ℕ)
    {M h z Z₀ H_hi : ℝ}
    (ht : 1 ≤ t.height) (hh : 0 < h) (hZ0 : 0 < Z₀)
    (hM_eq : M = Z₀ / ((1 + 2 * η) ^ t.height - 1))
    (hz_pm : z = M ∨ z = -M)
    (hH_hi : 2 * M + h + Z₀ ≤ H_hi)
    (W : World L)
    (d : W.Val (fun _ => digitSpace A n))
    (hd_assigns : W.Assigns (fun _ => digitEnv A ta n) d)
    (hd_in : ∀ (p : LeafPath t) (w : A.Place) (i : Fin (A.leafLen n p w)),
      W.At (up (M + (h + Z₀) - (i.val : ℝ) * z / (A.leafLen n p w : ℝ))) (fun i' ω => d i' ω p w i))
    (out_cv : W.Val (fun _ => ∀ w : A.Place, TruncPoly (Res (A.finPlace w)) (A.rootLen n w)))
    (hev_cv : TreeEval W ta H_hi
      (fun p i' ω w => TruncPoly.embedVec (Nat.div_le_self (A.rootLen n w) _) (d i' ω p w))
      out_cv)
    (w : A.Place) (j : Fin (A.rootLen n w)) :
    W.At (up (M + h - (j.val : ℝ) * z / (A.rootLen n w : ℝ))) (fun i' ω => (out_cv i' ω w).coeff j) := by
  set γ : ℝ := (1 + 2 * η) ^ t.height - 1
  have hη_pos : 0 < η := ta.η_pos
  have hγ_pos : 0 < γ := by
    dsimp only [γ]; have : (1 : ℝ) < (1 + 2 * η) ^ t.height := one_lt_pow₀ (by linarith) (by omega); linarith
  have hM_pos : 0 < M := by rw [hM_eq]; exact div_pos hZ0 hγ_pos
  have hγM : γ * M = Z₀ := by rw [hM_eq]; field_simp [hγ_pos.ne']
  have hK_w_pos : 0 < A.rootLen n w := Nat.pos_of_ne_zero (by intro h0; have := j.isLt; omega)
  have hH_hi_nn : 0 ≤ H_hi := by linarith only [hH_hi, hM_pos, hh, hZ0]
  have hleafLen_cast (p : LeafPath t) :
      (A.leafLen n p w : ℝ) = p.share * (A.rootLen n w : ℝ) := by
    unfold TreeAlphabet.leafLen
    rw [LeafPath.cast_div_two_pow_depth (A.denom_dvd_rootLen n w) p]
  have hleafLen_pos (p : LeafPath t) : 0 < A.leafLen n p w := by
    have hpos : (0 : ℝ) < (A.leafLen n p w : ℝ) := by
      rw [hleafLen_cast p]; unfold LeafPath.share; positivity
    exact_mod_cast hpos
  let ev_w : (∀ w' : A.Place, TruncPoly (Res (A.finPlace w')) (A.rootLen n w')) →+*
      TruncPoly (Res (A.finPlace w)) (A.rootLen n w) := Pi.evalRingHom _ w
  have hev_cv_w := hev_cv.map ev_w
  have hd_has0 (p : LeafPath t) (i : Fin (A.leafLen n p w)) :
      W.Has (Probe.tap 0 : Probe L (ta.leafSec p) _) (fun i' ω => d i' ω p w i) :=
    World.has_tap.mpr ⟨hd_assigns.typed (f := fun _ x => x p w i)
        (.of_forall fun _ _ _ h' => h' p w i le_rfl),
      hd_assigns.zero.map (fun _ x => x p w i)⟩
  let y_fld (σ : ∀ p : LeafPath t, Fin (A.leafLen n p w)) : W.Val (fun _ => Res (A.finPlace w)) :=
    (TreeEval.exists_eval ta (H := H_hi) (fun p i' ω => d i' ω p w (σ p))
      (fun p => hd_has0 p (σ p))).choose
  have hy_fld (σ : ∀ p : LeafPath t, Fin (A.leafLen n p w)) :
      TreeEval W ta H_hi (fun p i' ω => d i' ω p w (σ p)) (y_fld σ) :=
    (TreeEval.exists_eval ta (H := H_hi) (fun p i' ω => d i' ω p w (σ p))
      (fun p => hd_has0 p (σ p))).choose_spec
  have hev_cv_sum :
      TreeEval W ta H_hi
        (fun p i' ω => TruncPoly.embedVec (Nat.div_le_self (A.rootLen n w) _) (d i' ω p w))
        (∑ σ : (∀ p : LeafPath t, Fin (A.leafLen n p w)),
          fun i' ω => TruncPoly.Xpow (∑ p : LeafPath t, (σ p).val) * TruncPoly.scalar (y_fld σ i' ω)) := by
    have htuple := TreeEval.sum_tuple hH_hi_nn
      (s := fun p : LeafPath t => (Finset.univ : Finset (Fin (A.leafLen n p w))))
      (f := fun p i i' ω => TruncPoly.scalar (d i' ω p w i) * TruncPoly.Xpow i.val)
      (hf := fun p i _ =>
        World.has_tap.mpr
          ⟨(hd_has0 p i).typed.map (fun _ c => TruncPoly.scalar c * TruncPoly.Xpow i.val),
           (World.has_tap.mp (hd_has0 p i)).2.map (fun _ c => TruncPoly.scalar c * TruncPoly.Xpow i.val)⟩)
      (y := fun σ i' ω => TruncPoly.Xpow (∑ p : LeafPath t, (σ p).val) *
        TruncPoly.scalar (y_fld σ i' ω))
      (hy := fun σ _ => by
        have hsc := (hy_fld σ).map (TruncPoly.scalarRingHom (F := Res (A.finPlace w)) (K := A.rootLen n w))
        have hsm := hsc.smul_finset Finset.univ (fun p => TruncPoly.Xpow (K := A.rootLen n w) (σ p).val)
        have hprod_X (s : Finset (LeafPath t)) :
            (∏ p ∈ s, TruncPoly.Xpow (F := Res (A.finPlace w)) (K := A.rootLen n w) (σ p).val) =
              TruncPoly.Xpow (F := Res (A.finPlace w)) (K := A.rootLen n w) (∑ p ∈ s, (σ p).val) := by
          induction s using Finset.induction_on with
          | empty => ext k; rfl
          | @insert p s hp ih =>
            rw [Finset.prod_insert hp, Finset.sum_insert hp, ih, TruncPoly.Xpow_mul_Xpow]
        convert hsm using 1
        · funext p i' ω; simp only [Finset.mem_univ, ↓reduceIte, mul_comm]; rfl
        · funext i' ω; rw [hprod_X Finset.univ]; rfl)
    have hpi_univ : Fintype.piFinset (fun p : LeafPath t => (Finset.univ : Finset (Fin (A.leafLen n p w)))) =
        Finset.univ := by ext σ; simp
    rw [hpi_univ] at htuple
    convert htuple using 1
    funext p i' ω
    rw [Finset.sum_apply, Finset.sum_apply]
    ext k
    change (TruncPoly.embedVec (show A.leafLen n p w ≤ A.rootLen n w from Nat.div_le_self _ _) (d i' ω p w)).coeff k = _
    rw [TruncPoly.embedVec_coeff, TruncPoly.sum_coeff]
    by_cases hk : k.val < A.leafLen n p w
    · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k.val, hk⟩]
      · rw [TruncPoly.scalar_mul_Xpow_coeff, ite_eq_left rfl]
      · intro i _ hi
        rw [TruncPoly.scalar_mul_Xpow_coeff, ite_eq_right (fun h => hi (Fin.ext h.symm))]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [dite_eq_right hk]
      symm
      exact Finset.sum_eq_zero fun i _ => by
        rw [TruncPoly.scalar_mul_Xpow_coeff, ite_eq_right (by have := i.isLt; omega)]
  have hcv_diff : W.Has (Probe.tap (up H_hi) : Probe L sec _)
      (fun i' ω => (out_cv i' ω w).coeff j -
        ∑ σ ∈ Finset.univ.filter (fun σ : ∀ p : LeafPath t, Fin (A.leafLen n p w) =>
          ∑ p, (σ p).val = j.val), y_fld σ i' ω) := by
    have hsub := TreeEval.sub_has hH_hi_nn hev_cv_w hev_cv_sum
    have hsub_j := World.has_tap.mpr
      ⟨hsub.typed.map (fun _ p => p.coeff j), (World.has_tap.mp hsub).2.map (fun _ p => p.coeff j)⟩
    refine hsub_j.congr (.of_forall fun i' => funext fun ω => ?_)
    simp only [Pi.sub_apply, Finset.sum_apply, TruncPoly.sub_coeff,
      TruncPoly.sum_coeff, TruncPoly.Xpow_mul_scalar_coeff]
    rw [Finset.sum_filter]
    rfl
  -- Propagate each `σ` with `∑ (σ p).val = j.val` via `TreeEval.propagate_shifted`!
  have hσ_at (σ : ∀ p : LeafPath t, Fin (A.leafLen n p w)) (hσ : ∑ p, (σ p).val = j.val) :
      W.At (up (M + h - (j.val : ℝ) * z / (A.rootLen n w : ℝ))) (y_fld σ) := by
    have h1γ : (1 + 2 * η) ^ t.height = 1 + γ := by dsimp only [γ]; ring
    have h1γ_pos : 0 < 1 + γ := by linarith only [hγ_pos]
    have hle_jKw : (j.val : ℝ) / (A.rootLen n w : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hK_w_pos)]; exact_mod_cast j.isLt.le
    have hnn_jKw : 0 ≤ (j.val : ℝ) / (A.rootLen n w : ℝ) := by positivity
    rcases hz_pm with hzM | hzM
    · rw [hzM]
      -- `z = M`: use `C = h + Z₀`, `u(p) = (1 - (σ p).val / leafLen n p w) * M`
      let u_fn (p : LeafPath t) : ℝ := (1 - ((σ p).val : ℝ) / (A.leafLen n p w : ℝ)) * M
      have hu_nn (p : LeafPath t) : 0 ≤ u_fn p := by
        have h1 : ((σ p).val : ℝ) / (A.leafLen n p w : ℝ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast hleafLen_pos p)]; exact_mod_cast (σ p).isLt.le
        exact mul_nonneg (by linarith) hM_pos.le
      have hu_le_M (p : LeafPath t) : u_fn p ≤ M := by
        have hnn : 0 ≤ ((σ p).val : ℝ) / (A.leafLen n p w : ℝ) := by positivity
        nlinarith only [hnn, hM_pos]
      have havg_le_M : TreeEval.weightedAvg η u_fn ≤ M := by
        unfold TreeEval.weightedAvg
        calc ∑ p : LeafPath t, p.share * u_fn p / (1 + 2 * η) ^ p.depth
            ≤ ∑ p : LeafPath t, p.share * M := by
              refine Finset.sum_le_sum fun p _ => ?_
              have hpow : (1 : ℝ) ≤ (1 + 2 * η) ^ p.depth := one_le_pow₀ (by linarith)
              have hsh : 0 ≤ p.share := by unfold LeafPath.share; positivity
              exact (div_le_self (mul_nonneg hsh (hu_nn p)) hpow).trans
                (mul_le_mul_of_nonneg_left (hu_le_M p) hsh)
          _ = M := by rw [← Finset.sum_mul, LeafPath.sum_share, one_mul]
      have hprop := (hy_fld σ).propagate_shifted (C := h + Z₀) (by linarith only [hh, hZ0]) hu_nn
        (fun p => by
          have htemp : (h + Z₀) + u_fn p = M + (h + Z₀) - ((σ p).val : ℝ) * z / (A.leafLen n p w : ℝ) := by
            dsimp only [u_fn]; rw [hzM]; ring
          rw [htemp]
          exact World.has_tap.mpr ⟨(hd_has0 p (σ p)).typed, hd_in p w (σ p)⟩)
        (by linarith only [havg_le_M, hH_hi, hM_pos])
      have hsum_u : ∑ p : LeafPath t, p.share * u_fn p = (1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * M := by
        have hterm (p : LeafPath t) : p.share * u_fn p =
            p.share * M - ((σ p).val : ℝ) * M / (A.rootLen n w : ℝ) := by
          dsimp only [u_fn]; rw [hleafLen_cast p]
          have hsh : p.share ≠ 0 := by unfold LeafPath.share; positivity
          field_simp [hsh]
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, LeafPath.sum_share, one_mul,
          ← Finset.sum_div, ← Finset.sum_mul, ← Nat.cast_sum, hσ]
        ring
      have hwa := TreeEval.share_avg_div_le_weightedAvg hη_pos.le hu_nn
      rw [h1γ, hsum_u] at hwa
      have hge : M + h - (j.val : ℝ) * M / (A.rootLen n w : ℝ) ≤
          (h + Z₀) + TreeEval.weightedAvg η u_fn := by
        have h1 : (1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * M ≤
            Z₀ + (1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * M / (1 + γ) := by
          have : (1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * M -
              (1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * M / (1 + γ) =
              (γ / (1 + γ)) * ((1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * M) := by
            field_simp [h1γ_pos.ne']; ring
          have h2 : (γ / (1 + γ)) * ((1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * M) ≤ γ * M := by
            have ha : γ / (1 + γ) ≤ γ := div_le_self hγ_pos.le (by linarith only [hγ_pos])
            have hb : (1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * M ≤ M := by nlinarith only [hnn_jKw, hM_pos]
            have hc : 0 ≤ (1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * M := by nlinarith only [hle_jKw, hM_pos]
            exact mul_le_mul ha hb hc hγ_pos.le
          linarith only [this, h2, hγM]
        have heq : M + h - (j.val : ℝ) * M / (A.rootLen n w : ℝ) =
            h + (1 - (j.val : ℝ) / (A.rootLen n w : ℝ)) * M := by ring
        rw [heq]; linarith only [h1, hwa]
      exact (World.has_tap.mp hprop).2.cool (by simpa using hge)
    · rw [hzM]
      -- `z = -M`: use `C = M + h + Z₀`, `u(p) = ((σ p).val / leafLen n p w) * M`
      let u_fn (p : LeafPath t) : ℝ := (((σ p).val : ℝ) / (A.leafLen n p w : ℝ)) * M
      have hu_nn (p : LeafPath t) : 0 ≤ u_fn p := by dsimp only [u_fn]; positivity
      have hu_le_M (p : LeafPath t) : u_fn p ≤ M := by
        have h1 : ((σ p).val : ℝ) / (A.leafLen n p w : ℝ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast hleafLen_pos p)]; exact_mod_cast (σ p).isLt.le
        dsimp only [u_fn]; nlinarith only [h1, hM_pos]
      have havg_le_M : TreeEval.weightedAvg η u_fn ≤ M := by
        unfold TreeEval.weightedAvg
        calc ∑ p : LeafPath t, p.share * u_fn p / (1 + 2 * η) ^ p.depth
            ≤ ∑ p : LeafPath t, p.share * M := by
              refine Finset.sum_le_sum fun p _ => ?_
              have hpow : (1 : ℝ) ≤ (1 + 2 * η) ^ p.depth := one_le_pow₀ (by linarith)
              have hsh : 0 ≤ p.share := by unfold LeafPath.share; positivity
              exact (div_le_self (mul_nonneg hsh (hu_nn p)) hpow).trans
                (mul_le_mul_of_nonneg_left (hu_le_M p) hsh)
          _ = M := by rw [← Finset.sum_mul, LeafPath.sum_share, one_mul]
      have hprop := (hy_fld σ).propagate_shifted (C := M + h + Z₀) (by linarith only [hM_pos, hh, hZ0]) hu_nn
        (fun p => by
          have htemp : (M + h + Z₀) + u_fn p = M + (h + Z₀) - ((σ p).val : ℝ) * z / (A.leafLen n p w : ℝ) := by
            dsimp only [u_fn]; rw [hzM]; ring
          rw [htemp]
          exact World.has_tap.mpr ⟨(hd_has0 p (σ p)).typed, hd_in p w (σ p)⟩)
        (by linarith only [havg_le_M, hH_hi])
      have hsum_u : ∑ p : LeafPath t, p.share * u_fn p = ((j.val : ℝ) / (A.rootLen n w : ℝ)) * M := by
        have hterm (p : LeafPath t) : p.share * u_fn p = ((σ p).val : ℝ) * M / (A.rootLen n w : ℝ) := by
          dsimp only [u_fn]; rw [hleafLen_cast p]
          have hsh : p.share ≠ 0 := by unfold LeafPath.share; positivity
          field_simp [hsh]
        simp_rw [hterm, ← Finset.sum_div, ← Finset.sum_mul, ← Nat.cast_sum, hσ]
        ring
      have hwa := TreeEval.share_avg_div_le_weightedAvg hη_pos.le hu_nn
      rw [h1γ, hsum_u] at hwa
      have hge : M + h - (j.val : ℝ) * (-M) / (A.rootLen n w : ℝ) ≤
          (M + h + Z₀) + TreeEval.weightedAvg η u_fn := by
        have h1 : ((j.val : ℝ) / (A.rootLen n w : ℝ)) * M ≤
            Z₀ + ((j.val : ℝ) / (A.rootLen n w : ℝ)) * M / (1 + γ) := by
          have : ((j.val : ℝ) / (A.rootLen n w : ℝ)) * M -
              ((j.val : ℝ) / (A.rootLen n w : ℝ)) * M / (1 + γ) =
              (γ / (1 + γ)) * (((j.val : ℝ) / (A.rootLen n w : ℝ)) * M) := by
            field_simp [h1γ_pos.ne']; ring
          have h2 : (γ / (1 + γ)) * (((j.val : ℝ) / (A.rootLen n w : ℝ)) * M) ≤ γ * M := by
            have ha : γ / (1 + γ) ≤ γ := div_le_self hγ_pos.le (by linarith only [hγ_pos])
            have hb : ((j.val : ℝ) / (A.rootLen n w : ℝ)) * M ≤ M := by nlinarith only [hle_jKw, hM_pos]
            have hc : 0 ≤ ((j.val : ℝ) / (A.rootLen n w : ℝ)) * M := by nlinarith only [hnn_jKw, hM_pos]
            exact mul_le_mul ha hb hc hγ_pos.le
          linarith only [this, h2, hγM]
        have heq : M + h - (j.val : ℝ) * (-M) / (A.rootLen n w : ℝ) =
            M + h + ((j.val : ℝ) / (A.rootLen n w : ℝ)) * M := by ring
        rw [heq]; linarith only [h1, hwa]
      exact (World.has_tap.mp hprop).2.cool (by simpa using hge)
  -- Combine `hcv_diff` (at `up H_hi`) and `∑ hσ_at`!
  have hs_le_H : M + h - (j.val : ℝ) * z / (A.rootLen n w : ℝ) ≤ H_hi := by
    have hle_jKw : (j.val : ℝ) / (A.rootLen n w : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hK_w_pos)]; exact_mod_cast j.isLt.le
    have hnn_jKw : 0 ≤ (j.val : ℝ) / (A.rootLen n w : ℝ) := by positivity
    rcases hz_pm with hzM | hzM
    · rw [hzM]
      have : 0 ≤ (j.val : ℝ) * M / (A.rootLen n w : ℝ) := by positivity
      linarith only [hH_hi, this, hM_pos, hZ0]
    · rw [hzM]
      have : -((j.val : ℝ) * (-M) / (A.rootLen n w : ℝ)) = ((j.val : ℝ) / (A.rootLen n w : ℝ)) * M := by ring
      have h2 : ((j.val : ℝ) / (A.rootLen n w : ℝ)) * M ≤ M := by nlinarith only [hle_jKw, hM_pos]
      linarith only [hH_hi, this, h2, hZ0]
  have hdiff_at : W.At (up (M + h - (j.val : ℝ) * z / (A.rootLen n w : ℝ)))
      (fun i' ω => (out_cv i' ω w).coeff j -
        ∑ σ ∈ Finset.univ.filter (fun σ : ∀ p : LeafPath t, Fin (A.leafLen n p w) =>
          ∑ p, (σ p).val = j.val), y_fld σ i' ω) :=
    (World.has_tap.mp hcv_diff).2.cool (by simpa using hs_le_H)
  have hsum_at : W.At (up (M + h - (j.val : ℝ) * z / (A.rootLen n w : ℝ)))
      (∑ σ ∈ Finset.univ.filter (fun σ : ∀ p : LeafPath t, Fin (A.leafLen n p w) =>
        ∑ p, (σ p).val = j.val), y_fld σ) :=
    World.at_sum fun σ hσ => hσ_at σ (Finset.mem_filter.mp hσ).2
  exact (hdiff_at.add hsum_at).congr (.of_forall fun _ => funext fun _ => by
    simp only [Pi.add_apply, Finset.sum_apply]; abel)

/-- Helper Lemma C: independent product across `w : A.Place` of finite-field convolution shadows
from `exists_convShadow` + `exists_pi_shadow` + `lem_C1_convolution_pi` on `digitEnv A ta n`. -/
private lemma raw_conv_pi_lb {t : GateTree} {η : ℝ} {sec : Sector}
    (A : TreeAlphabet K t D) (ta : TreeAngle t η sec) (n : ℕ)
    {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 < ε) :
    ∃ (Aux : Type) (_ : Finite Aux) (_ : Nonempty Aux) (auxEnv : Env Aux)
      (ch : ShadowChain (digitEnv A ta n) Aux auxEnv)
      (out : digitSpace A n × Aux → ∀ w : A.Place, Fin (A.rootLen n w) → Res (A.finPlace w)),
      ch.err ≤ ε ∧
      (∀ w : A.Place, ((digitEnv A ta n).prod auxEnv).Typed sec (fun z => out z w)) ∧
      (∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s : ℝ}, 0 ≤ s →
        ∀ (W : World L) (z : W.Val (fun _ => digitSpace A n × Aux)),
          W.Sees (ch.read L s) z →
          ∀ w : A.Place,
            TreeEval W ta (s * H)
              (fun p i' ω => TruncPoly.embedVec (Nat.div_le_self (A.rootLen n w) _) ((z i' ω).1 p w))
              (fun i' ω => TruncPoly.embedVec le_rfl (out (z i' ω) w))) ∧
      (∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s M : ℝ}, 0 ≤ s → 0 ≤ M →
        ∀ {X' : Type} [Finite X'] [Nonempty X'] {B : Env X'} {proj : X' → digitSpace A n},
          B.Local (digitEnv A ta n) proj →
          ∃ seed : ℝ, RaisedShadowExt (L := L) (B := B.prod auxEnv) B Prod.fst
            (((ch.read L s).comap (fun _ z => (proj z.1, z.2))).raise M) M seed (s * ch.err)) ∧
      (∀ {ι : Type} {u : Ultrafilter ι} {L : Series u}, Segre.Saturated L →
        ∀ {s h : ℝ}, 0 ≤ s → 0 ≤ h → h ≤ s * H →
          let R_out : Read L (fun _ => (digitEnv A ta n).prod auxEnv) := Read.tap (up h) (fun _ => out)
          let cap : ℝ := h * sec.mass * ((A.q : ℝ) * eK * A.width n)
          Asymptotic.const u cap - ((R_out ⊔ ch.read L s).cost - (ch.read L s).cost) ≤
            Asymptotic.const u (h * sec.mass * ((A.q : ℝ) * eK * A.width n) *
              (5 * ((3 : ℝ) ^ t.height - 1) * η +
                ((5 : ℝ) ^ t.height - 1) * √2 / √(A.q : ℝ)) + s * ch.err)) := by
  let : Fintype A.Place := inferInstance
  have hcardP : 0 < Fintype.card A.Place := Fintype.card_pos
  have hεw : 0 < ε / (Fintype.card A.Place : ℝ) := div_pos hε (by exact_mod_cast hcardP)
  -- Build a convolution shadow for each `w : A.Place` on `convTreeEnv ta (A.rootLen n w) (Res (A.finPlace w))`
  -- and pull back to `convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w))`!
  choose AuxW hFinW hNeW auxEnvW chTreeW outTreeW hspecW using
    fun w : A.Place => exists_convShadow (Res (A.finPlace w)) ta (A.denom_dvd_rootLen n w) hH hεw
  let chBaseW (w : A.Place) : ShadowChain (convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w))) (AuxW w) (auxEnvW w) :=
    (chTreeW w).pullback (fun _ _ _ h => (convTreeEquiv_isIso ta (A.rootLen n w) (Res (A.finPlace w)) _ _ _).mp h)
  have herrBaseW (w : A.Place) : (chBaseW w).err = (chTreeW w).err :=
    ShadowChain.pullback_err _ (chTreeW w)
  have hraisedBaseW (w : A.Place) :
      ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) {s M : ℝ}, 0 ≤ s → 0 ≤ M →
        ∀ {X' : Type} [Finite X'] [Nonempty X'] {B : Env X'}
          {proj : X' → ∀ p : LeafPath t, Fin (A.rootLen n w / 2 ^ p.depth) → Res (A.finPlace w)},
          B.Local (convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w))) proj →
          ∃ seed : ℝ, RaisedShadowExt (L := L) (B := B.prod (auxEnvW w)) B Prod.fst
            ((((chBaseW w).read L s).comap (fun _ z => (proj z.1, z.2))).raise M) M seed (s * (chBaseW w).err) := by
    intro ι u L s M hs hM X' _ _ B proj hproj
    have hloc_eq : (convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w))).Local
        (convTreeEnv ta (A.rootLen n w) (Res (A.finPlace w))) (convTreeEquiv t (A.rootLen n w) (Res (A.finPlace w))) :=
      fun _ _ _ h => (convTreeEquiv_isIso ta (A.rootLen n w) (Res (A.finPlace w)) _ _ _).mp h
    obtain ⟨seed, hre⟩ := (hspecW w).2.2.1 L hs hM (hloc_eq.comp hproj)
    rw [← herrBaseW w] at hre
    have hr : ((chBaseW w).read L s).comap (B := fun _ => B.prod (auxEnvW w)) (fun _ z => (proj z.1, z.2)) =
        ((chTreeW w).read L s).comap (B := fun _ => B.prod (auxEnvW w))
          (fun _ z => ((convTreeEquiv t (A.rootLen n w) (Res (A.finPlace w)) ∘ proj) z.1, z.2)) := by
      have h1 : (chBaseW w).read L s = ((chTreeW w).read L s).comap
          (fun _ z => (convTreeEquiv t (A.rootLen n w) (Res (A.finPlace w)) z.1, z.2)) :=
        ShadowChain.pullback_read L s _ (chTreeW w)
      have hloc1 : ((convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w))).prod (auxEnvW w)).Local
          ((convTreeEnv ta (A.rootLen n w) (Res (A.finPlace w))).prod (auxEnvW w))
          (fun z => (convTreeEquiv t (A.rootLen n w) (Res (A.finPlace w)) z.1, z.2)) :=
        fun _ _ _ h => ⟨hloc_eq h.1, h.2⟩
      have hloc2 : (B.prod (auxEnvW w)).Local
          ((convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w))).prod (auxEnvW w))
          (fun z => (proj z.1, z.2)) := fun _ _ _ h => ⟨hproj h.1, h.2⟩
      rw [h1, Read.comap_comap (.of_forall fun _ => hloc1) (.of_forall fun _ => hloc2)]
      rfl
    rw [← hr] at hre
    exact ⟨seed, hre⟩
  -- Combine across `w : A.Place` using `exists_pi_shadow`.
  obtain ⟨Aux, _, _, auxEnv, chPi, e, herrPi, hisoPi, hreadPi, hraisedPi⟩ :=
    exists_pi_shadow (fun w : A.Place => convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w)))
      auxEnvW chBaseW hraisedBaseW
  -- Flip `(p, w) ↔ (w, p)` to transport from `Env.pi (convBaseEnv ...)` to `digitEnv A ta n`!
  let flip : digitSpace A n ≃ ∀ w : A.Place, ∀ p : LeafPath t, Fin (A.rootLen n w / 2 ^ p.depth) → Res (A.finPlace w) :=
    { toFun := fun d w p => d p w
      invFun := fun f p w => f w p
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hflip_iso : (digitEnv A ta n).IsIso
      (Env.pi fun w : A.Place => convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w))) flip := by
    intro I x y
    constructor
    · intro h w p hI; funext i; exact h p w i hI
    · intro h p w i hI; exact congrFun (h w p hI) i
  have hflip_loc : (digitEnv A ta n).Local
      (Env.pi fun w : A.Place => convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w))) flip :=
    fun I x y h => (hflip_iso I x y).mp h
  let ch : ShadowChain (digitEnv A ta n) Aux auxEnv := chPi.pullback hflip_loc
  let out : digitSpace A n × Aux → ∀ w : A.Place, Fin (A.rootLen n w) → Res (A.finPlace w) :=
    fun z w => outTreeW w (convTreeEquiv t (A.rootLen n w) (Res (A.finPlace w)) (flip z.1 w), e z.2 w)
  have herr_ch : ch.err = ∑ w : A.Place, (chTreeW w).err := by
    have h1 : ch.err = chPi.err := ShadowChain.pullback_err _ chPi
    rw [h1, herrPi]; simp_rw [herrBaseW]
  have herr_le : ch.err ≤ ε := by
    rw [herr_ch]
    calc ∑ w : A.Place, (chTreeW w).err
        ≤ ∑ _w : A.Place, ε / (Fintype.card A.Place : ℝ) := Finset.sum_le_sum fun w _ => (hspecW w).2.1
      _ = ε := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [(Nat.cast_ne_zero.mpr hcardP.ne')]
  have hread_ch : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) (s : ℝ),
      ch.read L s =
        (Finset.univ.sup fun w : A.Place => ((chBaseW w).read L s).comap
          (B := fun _ => Env.pi (fun w : A.Place =>
            (convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w))).prod (auxEnvW w)))
          (fun _ y => y w)).comap
          (B := fun _ => (digitEnv A ta n).prod auxEnv) (fun _ z w => (flip z.1 w, e z.2 w)) := by
    intro ι u L s
    have h1 : ch.read L s = (chPi.read L s).comap (fun _ z => (flip z.1, z.2)) :=
      ShadowChain.pullback_read L s _ chPi
    have hloc1 : ((Env.pi fun w : A.Place => convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w))).prod auxEnv).Local
        (Env.pi fun w : A.Place => (convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w))).prod (auxEnvW w))
        (fun z w => (z.1 w, e z.2 w)) := fun I x y h w => ⟨h.1 w, (hisoPi I x.2 y.2).mp h.2 w⟩
    have hloc2 : ((digitEnv A ta n).prod auxEnv).Local
        ((Env.pi fun w : A.Place => convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w))).prod auxEnv)
        (fun z => (flip z.1, z.2)) := fun _ _ _ h => ⟨hflip_loc h.1, h.2⟩
    rw [h1, hreadPi L s, Read.comap_comap (.of_forall fun _ => hloc1) (.of_forall fun _ => hloc2)]
  refine ⟨Aux, inferInstance, inferInstance, auxEnv, ch, out, herr_le, ?_, ?_, ?_, ?_⟩
  · -- Typedness of `out z w` on `sec`
    intro w z₁ z₂ hz
    have h1 : ((convTreeEnv ta (A.rootLen n w) (Res (A.finPlace w))).prod (auxEnvW w)).rel sec
        (convTreeEquiv t (A.rootLen n w) (Res (A.finPlace w)) (flip z₁.1 w), e z₁.2 w)
        (convTreeEquiv t (A.rootLen n w) (Res (A.finPlace w)) (flip z₂.1 w), e z₂.2 w) :=
      ⟨(convTreeEquiv_isIso ta (A.rootLen n w) (Res (A.finPlace w)) sec _ _).mp ((hflip_loc hz.1) w),
        (hisoPi sec z₁.2 z₂.2).mp hz.2 w⟩
    exact (hspecW w).1.out_typed h1
  · -- Per-coordinate `TreeEval`
    intro ι u L s hs W z hz w
    rw [hread_ch L s] at hz
    have hloc_z : ((digitEnv A ta n).prod auxEnv).Local
        (Env.pi fun w' : A.Place => (convBaseEnv ta (A.rootLen n w') (Res (A.finPlace w'))).prod (auxEnvW w'))
        (fun z w' => (flip z.1 w', e z.2 w')) := fun I x y h w' => ⟨(hflip_loc h.1) w', (hisoPi I x.2 y.2).mp h.2 w'⟩
    have hsup := (World.sees_comap (.of_forall fun _ => hloc_z)).mp hz |>.2
    have hw_seen := (World.sees_finset_sup.mp hsup).2 w (Finset.mem_univ w)
    have hloc_ev : (Env.pi fun w' : A.Place =>
        (convBaseEnv ta (A.rootLen n w') (Res (A.finPlace w'))).prod (auxEnvW w')).Local
        ((convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w))).prod (auxEnvW w)) (fun y => y w) :=
      fun _ _ _ h => h w
    have hbase_w := (World.sees_comap (.of_forall fun _ => hloc_ev)).mp hw_seen |>.2
    have hr_base : (chBaseW w).read L s = ((chTreeW w).read L s).comap
        (fun _ y => (convTreeEquiv t (A.rootLen n w) (Res (A.finPlace w)) y.1, y.2)) :=
      ShadowChain.pullback_read L s _ (chTreeW w)
    rw [hr_base] at hbase_w
    have hloc_eq : ((convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w))).prod (auxEnvW w)).Local
        ((convTreeEnv ta (A.rootLen n w) (Res (A.finPlace w))).prod (auxEnvW w))
        (fun y => (convTreeEquiv t (A.rootLen n w) (Res (A.finPlace w)) y.1, y.2)) :=
      fun I x y h => ⟨(convTreeEquiv_isIso ta (A.rootLen n w) (Res (A.finPlace w)) I x.1 y.1).mp h.1, h.2⟩
    have htree_w := (World.sees_comap (.of_forall fun _ => hloc_eq)).mp hbase_w |>.2
    have hev := (hspecW w).1.treeEval le_rfl L hs W _ htree_w
    convert hev using 1
    funext p i' ω
    congr 1
    exact (congrFun ((convTreeEquiv t (A.rootLen n w) (Res (A.finPlace w))).symm_apply_apply (flip (z i' ω).1 w)) p).symm
  · -- `RaisedShadowExt` on `digitEnv A ta n`
    intro ι u L s M hs hM X' _ _ B proj hproj
    obtain ⟨seed, hre⟩ := hraisedPi L hs hM (hflip_loc.comp hproj)
    have herr_eq : chPi.err = ch.err := (ShadowChain.pullback_err _ chPi).symm
    rw [herr_eq] at hre
    have hr : (ch.read L s).comap (B := fun _ => B.prod auxEnv) (fun _ z => (proj z.1, z.2)) =
        (chPi.read L s).comap (B := fun _ => B.prod auxEnv) (fun _ z => ((flip ∘ proj) z.1, z.2)) := by
      have h1 : ch.read L s = (chPi.read L s).comap (fun _ z => (flip z.1, z.2)) :=
        ShadowChain.pullback_read L s _ chPi
      have hloc1 : ((digitEnv A ta n).prod auxEnv).Local
          ((Env.pi fun w : A.Place => convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w))).prod auxEnv)
          (fun z => (flip z.1, z.2)) := fun _ _ _ h => ⟨hflip_loc h.1, h.2⟩
      have hloc2 : (B.prod auxEnv).Local ((digitEnv A ta n).prod auxEnv) (fun z => (proj z.1, z.2)) :=
        fun _ _ _ h => ⟨hproj h.1, h.2⟩
      rw [h1, Read.comap_comap (.of_forall fun _ => hloc1) (.of_forall fun _ => hloc2)]
      rfl
    rw [← hr] at hre
    exact ⟨seed, hre⟩
  · -- Independent cost lower bound via `Read.cost_pi` + `lem_C1_convolution_pi`!
    intro ι u L sat s h hs hh hhH R_out cap
    let ψ : digitSpace A n × Aux ≃
        ∀ w : A.Place, (∀ p : LeafPath t, Fin (A.rootLen n w / 2 ^ p.depth) → Res (A.finPlace w)) × AuxW w :=
      { toFun := fun z w => (flip z.1 w, e z.2 w)
        invFun := fun y => (flip.symm (fun w => (y w).1), e.symm (fun w => (y w).2))
        left_inv := fun ⟨x, a⟩ => by simp
        right_inv := fun y => by funext w; simp }
    have hψ_iso : ((digitEnv A ta n).prod auxEnv).IsIso
        (Env.pi fun w : A.Place => (convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w))).prod (auxEnvW w)) ψ := by
      intro I x y
      constructor
      · intro h w; exact ⟨(hflip_iso I x.1 y.1).mp h.1 w, (hisoPi I x.2 y.2).mp h.2 w⟩
      · intro h; exact ⟨(hflip_iso I x.1 y.1).mpr fun w => (h w).1, (hisoPi I x.2 y.2).mpr fun w => (h w).2⟩
    have hψ_loc : ((digitEnv A ta n).prod auxEnv).Local
        (Env.pi fun w : A.Place => (convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w))).prod (auxEnvW w)) ψ :=
      fun I x y h => (hψ_iso I x y).mp h
    let outW (w : A.Place) (y : (∀ p : LeafPath t, Fin (A.rootLen n w / 2 ^ p.depth) → Res (A.finPlace w)) × AuxW w) :=
      outTreeW w (convTreeEquiv t (A.rootLen n w) (Res (A.finPlace w)) y.1, y.2)
    have hR_eq : R_out ⊔ ch.read L s =
        (Finset.univ.sup fun w : A.Place =>
          (Read.tap (up h) (fun _ => outW w) ⊔ (chBaseW w).read L s).comap
            (B := fun _ => Env.pi fun w' : A.Place =>
              (convBaseEnv ta (A.rootLen n w') (Res (A.finPlace w'))).prod (auxEnvW w'))
            (fun _ y => y w)).comap (B := fun _ => (digitEnv A ta n).prod auxEnv) (fun _ => ψ) := by
      refine Read.ext fun W z hz => ?_
      have hloc_ev (w : A.Place) : (Env.pi fun w' : A.Place =>
          (convBaseEnv ta (A.rootLen n w') (Res (A.finPlace w'))).prod (auxEnvW w')).Local
          ((convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w))).prod (auxEnvW w)) (fun y => y w) :=
        fun _ _ _ h => h w
      rw [hread_ch L s]
      change W.Sees (R_out ⊔ (Finset.univ.sup fun w : A.Place => ((chBaseW w).read L s).comap
            (B := fun _ => Env.pi (fun w : A.Place =>
              (convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w))).prod (auxEnvW w)))
            (fun _ y => y w)).comap (B := fun _ => (digitEnv A ta n).prod auxEnv) (fun _ => ψ)) z ↔ _
      rw [World.sees_sup, World.sees_tap,
        World.sees_comap (.of_forall fun _ => hψ_loc), World.sees_finset_sup,
        World.sees_comap (.of_forall fun _ => hψ_loc), World.sees_finset_sup]
      constructor
      · rintro ⟨⟨_, hAt⟩, _, _, hch⟩
        refine ⟨hz, hz.map (.of_forall fun _ => hψ_loc), fun w _ => ?_⟩
        rw [World.sees_comap (.of_forall fun _ => hloc_ev w), World.sees_sup, World.sees_tap]
        have hw := hch w (Finset.mem_univ w)
        rw [World.sees_comap (.of_forall fun _ => hloc_ev w)] at hw
        exact ⟨hz.map (.of_forall fun _ => hψ_loc),
          ⟨(hz.map (.of_forall fun _ => hψ_loc)).map (.of_forall fun _ => hloc_ev w),
            hAt.map (fun _ f => f w)⟩, hw.2⟩
      · rintro ⟨_, _, hall⟩
        refine ⟨⟨hz, World.at_pi.mpr fun w => ?_⟩, hz, hz.map (.of_forall fun _ => hψ_loc), fun w _ => ?_⟩
        · have hw := hall w (Finset.mem_univ w)
          rw [World.sees_comap (.of_forall fun _ => hloc_ev w), World.sees_sup, World.sees_tap] at hw
          exact hw.2.1.2
        · have hw := hall w (Finset.mem_univ w)
          rw [World.sees_comap (.of_forall fun _ => hloc_ev w), World.sees_sup] at hw
          rw [World.sees_comap (.of_forall fun _ => hloc_ev w)]
          exact ⟨hz.map (.of_forall fun _ => hψ_loc), hw.2.2⟩
    have hcost_top : (R_out ⊔ ch.read L s).cost =
        ∑ w : A.Place, (Read.tap (up h) (fun _ => outW w) ⊔ (chBaseW w).read L s).cost := by
      rw [hR_eq, Read.cost_comap (.of_forall fun _ => hψ_iso), Read.cost_pi]
    have hcost_bot : (ch.read L s).cost = ∑ w : A.Place, ((chBaseW w).read L s).cost := by
      rw [hread_ch L s]
      change ((Finset.univ.sup fun w : A.Place => ((chBaseW w).read L s).comap
            (B := fun _ => Env.pi (fun w : A.Place =>
              (convBaseEnv ta (A.rootLen n w) (Res (A.finPlace w))).prod (auxEnvW w)))
            (fun _ y => y w)).comap (B := fun _ => (digitEnv A ta n).prod auxEnv) (fun _ => ψ)).cost = _
      rw [Read.cost_comap (.of_forall fun _ => hψ_iso), Read.cost_pi]
    have hcap_sum : cap = ∑ w : A.Place,
        h * sec.mass * (A.rootLen n w : ℝ) * Real.log (Nat.card (Res (A.finPlace w))) := by
      have hlog := A.log_card_rootQuot n
      rw [Nat.card_pi] at hlog
      simp_rw [card_batchQuot] at hlog
      rw [Nat.cast_prod, Real.log_prod (fun w _ => by
        have := Fintype.card_pos (α := Res (A.finPlace w)); positivity)] at hlog
      simp_rw [Nat.cast_pow, Real.log_pow, ← Nat.card_eq_fintype_card] at hlog
      dsimp only [cap]
      rw [← hlog, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [hcap_sum, map_sum, hcost_top, hcost_bot, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hper_le (w : A.Place) := (lem_C1_convolution_pi sat (Res (A.finPlace w)) (hspecW w).1 hs hh hhH).2
    have hsum_le :
        ∑ w : A.Place,
          (Asymptotic.const u (h * sec.mass * (A.rootLen n w : ℝ) * Real.log (Nat.card (Res (A.finPlace w)))) -
            ((Read.tap (up h) (fun _ => outW w) ⊔ (chBaseW w).read L s).cost - ((chBaseW w).read L s).cost)) ≤
        ∑ w : A.Place,
          Asymptotic.const u (h * sec.mass * Real.log (Nat.card (Res (A.finPlace w))) *
            (5 * ((3 : ℝ) ^ t.height - 1) * η * (A.rootLen n w : ℝ) +
              ((5 : ℝ) ^ t.height - 1) * √(A.rootLen n w : ℝ)) + s * (chTreeW w).err) :=
      Finset.sum_le_sum fun w _ => hper_le w
    refine hsum_le.trans ?_
    rw [← map_sum, Asymptotic.const_le]
    -- Bound `∑ w, √(A.rootLen n w) * log |Res w| ≤ (√2 / √A.q) * (A.q * eK * A.width n)`!
    have hlog_sum : ∑ w : A.Place, (A.rootLen n w : ℝ) * Real.log (Nat.card (Res (A.finPlace w))) =
        (A.q : ℝ) * eK * A.width n := by
      have hlog := A.log_card_rootQuot n
      rw [Nat.card_pi] at hlog
      simp_rw [card_batchQuot] at hlog
      rw [Nat.cast_prod, Real.log_prod (fun w _ => by
        have := Fintype.card_pos (α := Res (A.finPlace w)); positivity)] at hlog
      simp_rw [Nat.cast_pow, Real.log_pow, ← Nat.card_eq_fintype_card] at hlog
      exact hlog
    have hsqrt_le (w : A.Place) :
        √(A.rootLen n w : ℝ) ≤ (√2 / √(A.q : ℝ)) * (A.rootLen n w : ℝ) := by
      by_cases hw0 : A.rootLen n w = 0
      · simp [hw0]
      · have hdTot_le : A.S.dTot ≤ A.rootLen n w := by
          cases w with
          | none => exact le_rfl
          | some i =>
            dsimp only [TreeAlphabet.rootLen] at hw0 ⊢
            have h1 : 1 ≤ n * t.denom * A.L.m i := Nat.pos_of_ne_zero (fun h0 => hw0 (by simp [h0]))
            have hq2 : A.S.dTot ≤ A.q := by have := A.S.len; omega
            exact hq2.trans (by simpa using Nat.mul_le_mul_right A.q h1)
        have hq_pos : (0 : ℝ) < (A.q : ℝ) := by exact_mod_cast A.hq
        have hKw_ge : (A.q : ℝ) / 2 ≤ (A.rootLen n w : ℝ) := by
          have h1 : (A.S.dTot : ℝ) ≤ (A.rootLen n w : ℝ) := by exact_mod_cast hdTot_le
          have h2 : (A.q : ℝ) = 2 * (A.S.dTot : ℝ) := by exact_mod_cast A.S.len
          linarith only [h1, h2]
        have hsq_ge : √(A.q : ℝ) / √2 ≤ √(A.rootLen n w : ℝ) := by
          rw [← Real.sqrt_div hq_pos.le]
          exact Real.sqrt_le_sqrt hKw_ge
        have hKw_pos : (0 : ℝ) < (A.rootLen n w : ℝ) := by linarith only [hq_pos, hKw_ge]
        have hsqKw_pos : 0 < √(A.rootLen n w : ℝ) := Real.sqrt_pos.mpr hKw_pos
        have h1 : √(A.rootLen n w : ℝ) = (A.rootLen n w : ℝ) / √(A.rootLen n w : ℝ) := by
          rw [eq_div_iff hsqKw_pos.ne', Real.mul_self_sqrt hKw_pos.le]
        rw [h1, show (√2 / √(A.q : ℝ)) * (A.rootLen n w : ℝ) =
            (A.rootLen n w : ℝ) / (√(A.q : ℝ) / √2) by field_simp]
        exact div_le_div_of_nonneg_left hKw_pos.le (by positivity) hsq_ge
    have hlog_nn (w : A.Place) : 0 ≤ Real.log (Nat.card (Res (A.finPlace w)) : ℝ) := by
      apply Real.log_nonneg
      rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos (α := Res (A.finPlace w))
    have h5_ge1 : (0 : ℝ) ≤ (5 : ℝ) ^ t.height - 1 := by
      have : (1 : ℝ) ≤ 5 ^ t.height := one_le_pow₀ (by norm_num); linarith
    have hterm_le (w : A.Place) :
        h * sec.mass * Real.log (Nat.card (Res (A.finPlace w))) *
          (5 * ((3 : ℝ) ^ t.height - 1) * η * (A.rootLen n w : ℝ) +
            ((5 : ℝ) ^ t.height - 1) * √(A.rootLen n w : ℝ)) + s * (chTreeW w).err ≤
        h * sec.mass * ((A.rootLen n w : ℝ) * Real.log (Nat.card (Res (A.finPlace w)))) *
          (5 * ((3 : ℝ) ^ t.height - 1) * η + ((5 : ℝ) ^ t.height - 1) * √2 / √(A.q : ℝ)) +
          s * (chTreeW w).err := by
      have hcoef : 0 ≤ h * sec.mass * Real.log (Nat.card (Res (A.finPlace w))) :=
        mul_nonneg (mul_nonneg hh (by rw [ta.sec_mass]; unfold TreeAngle.ω; have := ta.η_pos; positivity))
          (hlog_nn w)
      have hinner : ((5 : ℝ) ^ t.height - 1) * √(A.rootLen n w : ℝ) ≤
          ((5 : ℝ) ^ t.height - 1) * ((√2 / √(A.q : ℝ)) * (A.rootLen n w : ℝ)) :=
        mul_le_mul_of_nonneg_left (hsqrt_le w) h5_ge1
      have hmul := mul_le_mul_of_nonneg_left hinner hcoef
      have hre : h * sec.mass * ((A.rootLen n w : ℝ) * Real.log (Nat.card (Res (A.finPlace w)))) *
            (5 * ((3 : ℝ) ^ t.height - 1) * η + ((5 : ℝ) ^ t.height - 1) * √2 / √(A.q : ℝ)) =
          h * sec.mass * Real.log (Nat.card (Res (A.finPlace w))) *
            (5 * ((3 : ℝ) ^ t.height - 1) * η * (A.rootLen n w : ℝ)) +
          h * sec.mass * Real.log (Nat.card (Res (A.finPlace w))) *
            (((5 : ℝ) ^ t.height - 1) * ((√2 / √(A.q : ℝ)) * (A.rootLen n w : ℝ))) := by ring
      have hre2 : h * sec.mass * Real.log (Nat.card (Res (A.finPlace w))) *
            (5 * ((3 : ℝ) ^ t.height - 1) * η * (A.rootLen n w : ℝ) +
              ((5 : ℝ) ^ t.height - 1) * √(A.rootLen n w : ℝ)) =
          h * sec.mass * Real.log (Nat.card (Res (A.finPlace w))) *
            (5 * ((3 : ℝ) ^ t.height - 1) * η * (A.rootLen n w : ℝ)) +
          h * sec.mass * Real.log (Nat.card (Res (A.finPlace w))) *
            (((5 : ℝ) ^ t.height - 1) * √(A.rootLen n w : ℝ)) := by ring
      linarith only [hmul, hre, hre2]
    calc ∑ w : A.Place,
            (h * sec.mass * Real.log (Nat.card (Res (A.finPlace w))) *
              (5 * ((3 : ℝ) ^ t.height - 1) * η * (A.rootLen n w : ℝ) +
                ((5 : ℝ) ^ t.height - 1) * √(A.rootLen n w : ℝ)) + s * (chTreeW w).err)
        ≤ ∑ w : A.Place,
            (h * sec.mass * ((A.rootLen n w : ℝ) * Real.log (Nat.card (Res (A.finPlace w)))) *
              (5 * ((3 : ℝ) ^ t.height - 1) * η + ((5 : ℝ) ^ t.height - 1) * √2 / √(A.q : ℝ)) +
              s * (chTreeW w).err) := Finset.sum_le_sum fun w _ => hterm_le w
      _ = h * sec.mass * (∑ w : A.Place, (A.rootLen n w : ℝ) * Real.log (Nat.card (Res (A.finPlace w)))) *
            (5 * ((3 : ℝ) ^ t.height - 1) * η + ((5 : ℝ) ^ t.height - 1) * √2 / √(A.q : ℝ)) +
            s * ∑ w : A.Place, (chTreeW w).err := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = h * sec.mass * ((A.q : ℝ) * eK * A.width n) *
            (5 * ((3 : ℝ) ^ t.height - 1) * η + ((5 : ℝ) ^ t.height - 1) * √2 / √(A.q : ℝ)) +
            s * ch.err := by rw [hlog_sum, herr_ch]

/-- Relative saturation error coefficient for `prop:C1-raw`: combines the convexity carry-elimination
loss `12 · d₀ · K_* · ((1 + 2η)^D - 1)` with the finite-field convolution deficit
`5(3^D - 1)η + (5^D - 1)√2 / √q`. Note that `rawSatErr = 0` when `t = .leaf` (`D = 0`). -/
def rawSatErr {t : GateTree} (A : TreeAlphabet K t D) (n : ℕ) (η : ℝ) : ℝ :=
  12 * (t.denom : ℝ) * ((Finset.univ.sup (A.rootLen n) : ℕ) : ℝ) * ((1 + 2 * η) ^ t.height - 1) +
    5 * ((3 : ℝ) ^ t.height - 1) * η +
    ((5 : ℝ) ^ t.height - 1) * √2 / √(A.q : ℝ)

lemma rawSatErr_nonneg {t : GateTree} (A : TreeAlphabet K t D) (n : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ rawSatErr A n η := by
  unfold rawSatErr
  have h1 : (0 : ℝ) ≤ (1 + 2 * η) ^ t.height - 1 := by
    have : (1 : ℝ) ≤ (1 + 2 * η) ^ t.height := one_le_pow₀ (by linarith); linarith
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ t.height - 1 := by
    have : (1 : ℝ) ≤ (3 : ℝ) ^ t.height := one_le_pow₀ (by norm_num); linarith
  have h5 : (0 : ℝ) ≤ (5 : ℝ) ^ t.height - 1 := by
    have : (1 : ℝ) ≤ (5 : ℝ) ^ t.height := one_le_pow₀ (by norm_num); linarith
  positivity

/-- Any `ShadowChain` has nonnegative error `0 ≤ c.err` (witnessed by any `Series u`). -/
lemma ShadowChain.err_nonneg_of_series {ι : Type} {u : Ultrafilter ι} (L : Series u)
    {X Aux : Type} [Finite X] [Nonempty X] [Finite Aux] [Nonempty Aux]
    {A : Env X} {auxEnv : Env Aux} (c : ShadowChain A Aux auxEnv) :
    0 ≤ c.err := by
  have hge := (c.shadowExt L zero_le_one).cost_ge ⊥
  have hle := (c.shadowExt L zero_le_one).cost_le ⊥
  rw [Read.cost_bot, zero_add, one_mul] at hge
  rw [Read.cost_bot, zero_add, one_mul, one_mul] at hle
  have h1 := Asymptotic.const_le.mp (hge.trans hle)
  linarith only [h1]

set_option maxHeartbeats 600000 in
/-- **Lower bound of `prop:C1-raw` (`spectral-main.tex` §7.3 L9491–9642):**
In any `Segre.Saturated` series `L`, the incremental cost of tapping the raw packet output modulo
`Q_w` at height `h` (`0 ≤ h ≤ s * H`) is at least
`h * sec.mass * (q * eK * w(n)) * (1 - rawSatErr A n η) - s * ch.err`. -/
theorem prop_C1_raw_lower {ι : Type} {u : Ultrafilter ι} {L : Series u}
    (sat : Segre.Saturated L)
    {t : GateTree} {η : ℝ} {sec : Sector} (A : TreeAlphabet K t D) (ta : TreeAngle t η sec) (n : ℕ)
    {H : ℝ} {Aux : Type} [Finite Aux] [Nonempty Aux] {auxEnv : Env Aux}
    {ch : ShadowChain (rawLeafEnv A ta n) Aux auxEnv}
    {out : (∀ p : LeafPath t, (A.leaf n p).α) × Aux → BatchRing K A.q A.δ}
    (hts : IsTreeShadow (rawLeafEnv A ta n) A.δ ta H (rawLeafVal A n) ch out)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (hhH : h ≤ s * H) :
    Asymptotic.const u (h * sec.mass * ((A.q : ℝ) * eK * A.width n) * (1 - rawSatErr A n η) -
        s * ch.err) ≤
      (rawQuotTap (auxEnv := auxEnv) A ta n L out h ⊔ ch.read L s).cost - (ch.read L s).cost := by
  have hη_pos : 0 < η := ta.η_pos
  have hsec_pos : 0 < sec.mass := by rw [ta.sec_mass]; unfold TreeAngle.ω; positivity
  have hwidth_nn : 0 ≤ (A.q : ℝ) * eK * A.width n := by
    rw [← A.log_card_rootQuot n]
    apply Real.log_nonneg
    have hpos : 0 < Nat.card (A.RootQuot n) := Nat.card_pos
    exact_mod_cast hpos
  have herr_nn : 0 ≤ ch.err := ch.err_nonneg_of_series L
  have hcost_nn : 0 ≤ (rawQuotTap (auxEnv := auxEnv) A ta n L out h ⊔ ch.read L s).cost -
      (ch.read L s).cost :=
    sub_nonneg.mpr (Read.cost_mono le_sup_right)
  -- Case 1: `h = 0`
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · refine (Asymptotic.const_nonpos.mpr ?_).trans hcost_nn
    have : 0 ≤ s * ch.err := mul_nonneg hs herr_nn
    linarith only [this]
  -- Case 2: `t = .leaf` (`t.height = 0`): exact equality via `leafDigitMap_bijective`!
  cases t with
  | leaf =>
    clear herr_nn hcost_nn
    cases hts with
    | leaf _ _ _ _ =>
      cases ta with
      | leaf hη' hηs' _ hsec' hmass' =>
        have hsat0 : rawSatErr A n η = 0 := by unfold rawSatErr; simp [GateTree.height]
        rw [hsat0, sub_zero, ShadowChain.err, mul_zero, sub_zero]
        -- On a single leaf, `rootQuotHom A n (rawLeafVal A n .here x) = A.leafDigitMap n .here (x .here)` is a bijection!
        let ψ_leaf : (∀ p : LeafPath .leaf, (A.leaf n p).α) × Unit ≃ (A.leaf n .here).α :=
          { toFun := fun z => z.1 .here
            invFun := fun a => (fun p => by cases p; exact a, ())
            left_inv := fun ⟨f, u⟩ => Prod.ext (funext fun p => by cases p; rfl) rfl
            right_inv := fun _ => rfl }
        have hiso_leaf : ((rawLeafEnv A (.leaf hη' hηs' sec hsec' hmass') n).prod
            (Env.atom TreeAngle.allSec Unit)).IsIso (Env.atom sec (A.leaf n .here).α) ψ_leaf := by
          intro I x y
          constructor
          · intro h hI; exact h.1 .here hI
          · intro h; exact ⟨fun p hI => by cases p; exact h hI, fun _ => rfl⟩
        have hloc_leaf : ((rawLeafEnv A (.leaf hη' hηs' sec hsec' hmass') n).prod
            (Env.atom TreeAngle.allSec Unit)).Local (Env.atom sec (A.leaf n .here).α) ψ_leaf :=
          fun I x y h => (hiso_leaf I x y).mp h
        have htap_eq :
            rawQuotTap (auxEnv := Env.atom TreeAngle.allSec Unit) A (.leaf hη' hηs' sec hsec' hmass') n L
              (fun z => rawLeafVal A n .here z.1) h ⊔ ShadowChain.nil.read L s =
            (Read.tap (up h) (fun _ => id) : Read L (fun _ => Env.atom sec (A.leaf n .here).α)).comap
              (fun _ => ψ_leaf) := by
          refine Read.ext fun W z hz => ?_
          rw [ShadowChain.read, sup_bot_eq, rawQuotTap, World.sees_tap,
            World.sees_comap (.of_forall fun _ => hloc_leaf), World.sees_tap]
          let e_lr : A.LeafQuot n .here ≃ A.RootQuot n :=
            Equiv.piCongrRight fun w =>
              Equiv.cast (congrArg (BatchQuot (A.finPlace w) A.q (A.δ_mem w))
                (Nat.div_one (A.rootLen n w)))
          let e_dig : (A.leaf n .here).α ≃ A.RootQuot n :=
            (Equiv.ofBijective (A.leafDigitMap n .here) (A.leafDigitMap_bijective n .here)).trans e_lr
          have he_eq : ∀ f : ∀ p : LeafPath .leaf, (A.leaf n p).α,
              rootQuotHom A n (rawLeafVal A n .here f) = e_dig (f .here) := by
            intro f
            funext w
            have hcast_mk : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (b : BatchRing K A.q A.δ),
                batchQuotMk (A.finPlace w) A.q (A.δ_mem w) m₂ b =
                  cast (congrArg (BatchQuot (A.finPlace w) A.q (A.δ_mem w)) hm)
                    (batchQuotMk (A.finPlace w) A.q (A.δ_mem w) m₁ b) := by
              intro m₁ m₂ hm b; subst hm; rfl
            exact hcast_mk (A.leafLen n .here w) (A.rootLen n w) (Nat.div_one _) _
          constructor
          · rintro ⟨_, hAt⟩
            refine ⟨hz, hz.map (.of_forall fun _ => hloc_leaf), ?_⟩
            have h1 : (fun i' ω => rootQuotHom A n (rawLeafVal A n .here (z i' ω).1)) =
                fun i' ω => e_dig (ψ_leaf (z i' ω)) :=
              funext fun i' => funext fun ω => he_eq (z i' ω).1
            rw [h1] at hAt
            exact (hAt.map (fun _ y => e_dig.symm y)).congr
              (.of_forall fun _ => funext fun _ => e_dig.symm_apply_apply _)
          · rintro ⟨_, _, hAt⟩
            exact ⟨hz, (hAt.map (fun _ a => e_dig a)).congr
              (.of_forall fun i' => funext fun ω => (he_eq (z i' ω).1).symm)⟩
        have hbot_eq : (ShadowChain.nil (A := rawLeafEnv A (.leaf hη' hηs' sec hsec' hmass') n).read L s).cost = 0 :=
          Read.cost_bot
        rw [htap_eq, Read.cost_comap (.of_forall fun _ => hiso_leaf), hbot_eq, sub_zero,
          Read.cost_tap_atom, Asymptotic.mk_const]
        have hmax : ∀ r, max (temp r (up h)) 0 = h := fun r => by rw [temp_up]; exact max_eq_left hh
        simp_rw [hmax]
        rw [Sector.width_const, Nat.card_eq_fintype_card, A.log_card_leaf n .here]
        have hsh1 : (LeafPath.here : LeafPath .leaf).share = 1 := by simp [LeafPath.share, LeafPath.depth]
        rw [hsh1, mul_one]
        exact le_of_eq (congrArg _ (by ring))
  | node l r =>
    have ht_ge1 : 1 ≤ (GateTree.node l r).height := by simp [GateTree.height]
    set K_star : ℕ := Finset.univ.sup (A.rootLen n)
    set γ : ℝ := (1 + 2 * η) ^ (GateTree.node l r).height - 1
    have hγ_pos : 0 < γ := by
      dsimp only [γ]
      have : (1 : ℝ) < (1 + 2 * η) ^ (GateTree.node l r).height := one_lt_pow₀ (by linarith) (by omega)
      linarith
    -- Case 3: `8 * d₀ * K_* * γ > 1`: trivial since `rawSatErr ≥ 1`, so LHS ≤ 0 ≤ RHS!
    by_cases hsmall : 8 * ((GateTree.node l r).denom : ℝ) * (K_star : ℝ) * γ ≤ 1
    swap
    · push Not at hsmall
      have hsat_ge1 : 1 ≤ rawSatErr A n η := by
        unfold rawSatErr
        have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (GateTree.node l r).height - 1 := by
          have : (1 : ℝ) ≤ (3 : ℝ) ^ (GateTree.node l r).height := one_le_pow₀ (by norm_num); linarith
        have h5 : (0 : ℝ) ≤ (5 : ℝ) ^ (GateTree.node l r).height - 1 := by
          have : (1 : ℝ) ≤ (5 : ℝ) ^ (GateTree.node l r).height := one_le_pow₀ (by norm_num); linarith
        have hrest : 0 ≤ 5 * ((3 : ℝ) ^ (GateTree.node l r).height - 1) * η +
            ((5 : ℝ) ^ (GateTree.node l r).height - 1) * √2 / √(A.q : ℝ) := by positivity
        dsimp only [K_star, γ] at hsmall
        linarith only [hsmall, hrest]
      refine (Asymptotic.const_nonpos.mpr ?_).trans hcost_nn
      have hcap_nn : 0 ≤ h * sec.mass * ((A.q : ℝ) * eK * A.width n) := by positivity
      have hsch_nn : 0 ≤ s * ch.err := mul_nonneg hs herr_nn
      nlinarith only [hcap_nn, hsat_ge1, hsch_nn]
    -- Case 4: Main regime `1 ≤ t.height`, `0 < h`, `8 * d₀ * K_* * γ ≤ 1`!
    -- Apply `Asymptotic.le_of_forall_le_add_const`: for every `ε > 0`, show bound up to `+ ε`.
    apply Asymptotic.le_of_forall_le_add_const
    intro ε hε
    set ε' : ℝ := ε / 20
    have hε'_pos : 0 < ε' := by positivity
    have hK_star_pos : 0 < K_star := by
      have hd_pos : 0 < A.S.dTot := by have := A.hq; have := A.S.len; omega
      exact lt_of_lt_of_le hd_pos (Finset.le_sup (f := A.rootLen n) (Finset.mem_univ none))
    have hd0_pos : 0 < (GateTree.node l r).denom := (GateTree.node l r).denom_pos
    set Z₀ : ℝ := 3 * ((GateTree.node l r).denom : ℝ) * (K_star : ℝ) * h
    have hZ0_pos : 0 < Z₀ := by positivity
    set M : ℝ := Z₀ / γ
    have hM_pos : 0 < M := div_pos hZ0_pos hγ_pos
    have hγ_le8 : γ ≤ 1 / 8 := by
      have hdk : (1 : ℝ) ≤ ((GateTree.node l r).denom : ℝ) * (K_star : ℝ) := by
        exact_mod_cast Nat.mul_pos hd0_pos hK_star_pos
      nlinarith only [hsmall, hdk, hγ_pos]
    have h8Z0_le_M : 8 * Z₀ ≤ M := by
      dsimp only [M]; rw [le_div_iff₀ hγ_pos]; nlinarith only [hγ_le8, hZ0_pos]
    set H_hi : ℝ := 3 * M + 2 * h + 2 * Z₀ + 1
    have hH_hi_nn : 0 ≤ H_hi := by positivity
    -- Build the 4 auxiliary finite-ring / convolution shadows on `digitEnv A ta n`.
    let leaf_pkt (p : LeafPath (.node l r)) (x : digitSpace A n) : A.RootQuot n :=
      rootQuotHom A n (rawLeafVal A n p ((rawToDigitEquiv A n).symm x))
    have hleaf_pkt_typed (p : LeafPath (.node l r)) : (digitEnv A ta n).Typed (ta.leafSec p) (leaf_pkt p) := by
      intro x₁ x₂ hx
      have hiso := rawToDigitEquiv_isIso A ta n (ta.leafSec p) ((rawToDigitEquiv A n).symm x₁)
        ((rawToDigitEquiv A n).symm x₂)
      have hrel : (rawLeafEnv A ta n).rel (ta.leafSec p) ((rawToDigitEquiv A n).symm x₁)
          ((rawToDigitEquiv A n).symm x₂) := by
        rw [hiso, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hx
      dsimp only [leaf_pkt]; rw [rawLeafVal_typed A ta n p hrel]
    let leaf_cv (p : LeafPath (.node l r)) (x : digitSpace A n) :
        ∀ w : A.Place, TruncPoly (Res (A.finPlace w)) (A.rootLen n w) :=
      fun w => TruncPoly.embedVec (Nat.div_le_self (A.rootLen n w) _) (x p w)
    have hleaf_cv_typed (p : LeafPath (.node l r)) : (digitEnv A ta n).Typed (ta.leafSec p) (leaf_cv p) := by
      intro x₁ x₂ hx; funext w; dsimp only [leaf_cv]
      have hpw : x₁ p w = x₂ p w := funext fun i => hx p w i le_rfl
      rw [hpw]
    obtain ⟨Aux_ph, _, _, auxEnv_ph, ch_ph, out_ph, hrs_ph, herr_ph, _, hat_ph⟩ :=
      exists_ringShadow (digitEnv A ta n) ta leaf_pkt hleaf_pkt_typed hH_hi_nn hε'_pos
    obtain ⟨Aux_ch, _, _, auxEnv_ch, ch_ch, out_ch, hrs_ch, herr_ch, _, hat_ch⟩ :=
      exists_ringShadow (digitEnv A ta n) ta leaf_cv hleaf_cv_typed hH_hi_nn hε'_pos
    obtain ⟨Aux_pl, _, _, auxEnv_pl, ch_pl, out_pl, hrs_pl, herr_pl, hraise_pl, _⟩ :=
      exists_ringShadow (digitEnv A ta n) ta leaf_pkt hleaf_pkt_typed (by positivity : 0 ≤ h + 1) hε'_pos
    obtain ⟨Aux_cl, _, _, auxEnv_cl, ch_cl, out_cl, herr_cl, _, hev_cl, hraise_cl, hlb_cl⟩ :=
      raw_conv_pi_lb A ta n (by positivity : 0 ≤ h + 1) hε'_pos
    -- Moving input & output readings on `[-M, M]`.
    let Input (z : ℝ) : Read L (fun _ => digitEnv A ta n) :=
      Finset.univ.sup fun p : LeafPath (.node l r) =>
        Finset.univ.sup fun w : A.Place =>
          Finset.univ.sup fun i : Fin (A.leafLen n p w) =>
            Read.tap (up (M - (i.val : ℝ) * z / (A.leafLen n p w : ℝ))) (fun _ d => d p w i)
    let InputRaised (z : ℝ) : Read L (fun _ => digitEnv A ta n) :=
      Finset.univ.sup fun p : LeafPath (.node l r) =>
        Finset.univ.sup fun w : A.Place =>
          Finset.univ.sup fun i : Fin (A.leafLen n p w) =>
            Read.tap (up (M + (h + Z₀) - (i.val : ℝ) * z / (A.leafLen n p w : ℝ))) (fun _ d => d p w i)
    let Out_pkt (z : ℝ) : Read L (fun _ => (digitEnv A ta n).prod auxEnv_ph) :=
      Finset.univ.sup fun w : A.Place =>
        Finset.univ.sup fun j : Fin (A.rootLen n w) =>
          Read.tap (up (M + h - (j.val : ℝ) * z / (A.rootLen n w : ℝ)))
            (fun _ y => truncQuot (A.finPlace w) A.q (A.δ_mem w) (Nat.succ_le_of_lt j.isLt) (out_ph y w))
    let Out_cv (z : ℝ) : Read L (fun _ => (digitEnv A ta n).prod auxEnv_ch) :=
      Finset.univ.sup fun w : A.Place =>
        Finset.univ.sup fun j : Fin (A.rootLen n w) =>
          Read.tap (up (M + h - (j.val : ℝ) * z / (A.rootLen n w : ℝ)))
            (fun _ y => (out_ch y w).coeff j)
    let F_fn (z : ℝ) : Asymptotic u :=
      (Out_pkt z ⊔ (Input z).left (fun _ => auxEnv_ph) ⊔ ch_ph.read L 1).cost -
        (Input z).cost - Asymptotic.const u ch_ph.seed
    let D_fn (z : ℝ) : Asymptotic u :=
      (Out_cv z ⊔ (Input z).left (fun _ => auxEnv_ch) ⊔ ch_ch.read L 1).cost -
        (Input z).cost - Asymptotic.const u ch_ch.seed
    -- Exact cost formula for any nonneg-height digit tap `Finset.univ.sup` on `digitEnv A ta n`!
    have hdigit_cost (temp_fn : (p : LeafPath (.node l r)) → (w : A.Place) → Fin (A.leafLen n p w) → ℝ)
        (hnn : ∀ p w i, 0 ≤ temp_fn p w i) :
        (Finset.univ.sup fun p : LeafPath (.node l r) =>
          Finset.univ.sup fun w : A.Place =>
            Finset.univ.sup fun i : Fin (A.leafLen n p w) =>
              (Read.tap (up (temp_fn p w i)) (fun _ (d : digitSpace A n) => d p w i) :
                Read L (fun _ => digitEnv A ta n))).cost =
          Asymptotic.const u (∑ p : LeafPath (.node l r), ∑ w : A.Place, ∑ i : Fin (A.leafLen n p w),
            temp_fn p w i * sec.mass * Real.log (Nat.card (Res (A.finPlace w)))) := by
      have hrew :
          (Finset.univ.sup fun p : LeafPath (.node l r) =>
            Finset.univ.sup fun w : A.Place =>
              Finset.univ.sup fun i : Fin (A.leafLen n p w) =>
                (Read.tap (up (temp_fn p w i)) (fun _ (d : digitSpace A n) => d p w i) :
                  Read L (fun _ => digitEnv A ta n))) =
          Finset.univ.sup fun p : LeafPath (.node l r) =>
            (Finset.univ.sup fun w : A.Place =>
              (Finset.univ.sup fun i : Fin (A.leafLen n p w) =>
                (Read.tap (up (temp_fn p w i)) (fun _ => id) :
                  Read L (fun _ => Env.atom (ta.leafSec p) (Res (A.finPlace w)))).comap
                  (B := fun _ => Env.pi fun _ : Fin (A.leafLen n p w) =>
                    Env.atom (ta.leafSec p) (Res (A.finPlace w))) (fun _ x => x i)).comap
                (B := fun _ => Env.pi fun w' : A.Place =>
                  Env.pi fun _ : Fin (A.leafLen n p w') =>
                    Env.atom (ta.leafSec p) (Res (A.finPlace w'))) (fun _ x => x w)).comap
              (B := fun _ => digitEnv A ta n) (fun _ d => d p) := by
        refine Read.ext fun W d hd => ?_
        have hloc_p (p : LeafPath (.node l r)) : (digitEnv A ta n).Local
            (Env.pi fun w' : A.Place => Env.pi fun _ : Fin (A.leafLen n p w') =>
              Env.atom (ta.leafSec p) (Res (A.finPlace w'))) (fun d => d p) := fun _ _ _ h => h p
        have hloc_w (p : LeafPath (.node l r)) (w : A.Place) :
            (Env.pi fun w' : A.Place => Env.pi fun _ : Fin (A.leafLen n p w') =>
              Env.atom (ta.leafSec p) (Res (A.finPlace w'))).Local
            (Env.pi fun _ : Fin (A.leafLen n p w) => Env.atom (ta.leafSec p) (Res (A.finPlace w)))
            (fun x => x w) := fun _ _ _ h => h w
        have hloc_i (p : LeafPath (.node l r)) (w : A.Place) (i : Fin (A.leafLen n p w)) :
            (Env.pi fun _ : Fin (A.leafLen n p w) => Env.atom (ta.leafSec p) (Res (A.finPlace w))).Local
            (Env.atom (ta.leafSec p) (Res (A.finPlace w))) (fun x => x i) := fun _ _ _ h => h i
        simp only [World.sees_finset_sup, World.sees_tap, World.sees_comap (.of_forall fun _ => hloc_p _),
          World.sees_comap (.of_forall fun _ => hloc_w _ _), World.sees_comap (.of_forall fun _ => hloc_i _ _ _)]
        constructor
        · rintro ⟨_, h1⟩
          refine ⟨hd, fun p _ => ⟨hd, hd.map (.of_forall fun _ => hloc_p p), fun w _ =>
            ⟨hd.map (.of_forall fun _ => hloc_p p),
             (hd.map (.of_forall fun _ => hloc_p p)).map (.of_forall fun _ => hloc_w p w), fun i _ =>
            ⟨(hd.map (.of_forall fun _ => hloc_p p)).map (.of_forall fun _ => hloc_w p w),
             ((hd.map (.of_forall fun _ => hloc_p p)).map (.of_forall fun _ => hloc_w p w)).map
               (.of_forall fun _ => hloc_i p w i),
             (((h1 p (Finset.mem_univ _)).2 w (Finset.mem_univ _)).2 i (Finset.mem_univ _)).2⟩⟩⟩⟩
        · rintro ⟨_, h2⟩
          refine ⟨hd, fun p _ => ⟨hd, fun w _ => ⟨hd, fun i _ =>
            ⟨hd, (((((h2 p (Finset.mem_univ _)).2.2 w (Finset.mem_univ _)).2.2 i (Finset.mem_univ _)).2.2))⟩⟩⟩⟩
      rw [hrew]
      unfold digitEnv
      rw [Read.cost_pi]
      simp_rw [Read.cost_pi, Read.cost_tap_atom, Asymptotic.mk_const]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hmax : ∀ r, max (temp r (up (temp_fn p w i))) 0 = temp_fn p w i := fun r => by
        rw [temp_up]; exact max_eq_left (hnn p w i)
      simp_rw [hmax]
      rw [Sector.width_const, ta.leafSec_mass p, ta.sec_mass]; ring
    have hInput_cost (z : ℝ) (hz : |z| ≤ M) :
        (Input z).cost = Asymptotic.const u
          (∑ p : LeafPath (.node l r), ∑ w : A.Place, ∑ i : Fin (A.leafLen n p w),
            (M - (i.val : ℝ) * z / (A.leafLen n p w : ℝ)) * sec.mass *
              Real.log (Nat.card (Res (A.finPlace w)))) := by
      refine hdigit_cost (fun p w i => M - (i.val : ℝ) * z / (A.leafLen n p w : ℝ)) fun p w i => ?_
      have hLpos : 0 < A.leafLen n p w := Nat.pos_of_ne_zero (by intro h0; have := i.isLt; omega)
      have hle1 : (i.val : ℝ) / (A.leafLen n p w : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hLpos)]; exact_mod_cast i.isLt.le
      have hnn1 : 0 ≤ (i.val : ℝ) / (A.leafLen n p w : ℝ) := by positivity
      have habs : |(i.val : ℝ) * z / (A.leafLen n p w : ℝ)| ≤ M := by
        rw [show (i.val : ℝ) * z / (A.leafLen n p w : ℝ) = ((i.val : ℝ) / (A.leafLen n p w : ℝ)) * z by ring,
          abs_mul, abs_of_nonneg hnn1]
        nlinarith only [hle1, hz, abs_nonneg z, hM_pos]
      linarith only [(abs_le.mp habs).2]
    have hInput_affine (z₀ z₁ t_wt : ℝ) (hz₀ : |z₀| ≤ M) (hz₁ : |z₁| ≤ M)
        (ht_wt : t_wt ∈ Set.Icc (0 : ℝ) 1) :
        (Input ((1 - t_wt) * z₀ + t_wt * z₁)).cost =
          (1 - t_wt) • (Input z₀).cost + t_wt • (Input z₁).cost := by
      have hzm : |(1 - t_wt) * z₀ + t_wt * z₁| ≤ M := by
        calc |(1 - t_wt) * z₀ + t_wt * z₁|
            ≤ |(1 - t_wt) * z₀| + |t_wt * z₁| := abs_add_le _ _
          _ = (1 - t_wt) * |z₀| + t_wt * |z₁| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht_wt.2]), abs_of_nonneg ht_wt.1]
          _ ≤ (1 - t_wt) * M + t_wt * M := by nlinarith only [hz₀, hz₁, ht_wt.1, ht_wt.2]
          _ = M := by ring
      rw [hInput_cost _ hzm, hInput_cost z₀ hz₀, hInput_cost z₁ hz₁, ← map_smul, ← map_smul, ← map_add]
      congr 1
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun w _ =>
        Finset.sum_congr rfl fun i _ => by ring
    -- Convexity of `F_fn` and `D_fn` on `[-M, M]` via `Read.interp_tap` + `Read.interp_finset_sup` + `Read.interp_refl`!
    have hInput_interp (z₀ z₁ t_wt : ℝ) :
        Read.Interp t_wt (Input z₀) (Input z₁) (Input ((1 - t_wt) * z₀ + t_wt * z₁)) := by
      refine Read.interp_finset_sup fun p _ => Read.interp_finset_sup fun w _ =>
        Read.interp_finset_sup fun i _ => Read.interp_tap _ ?_
      rw [← up_mul, ← up_mul, ← up_add]; congr 1; ring
    have hF_convex (z₀ z₁ t_wt : ℝ) (hz₀ : |z₀| ≤ M) (hz₁ : |z₁| ≤ M)
        (ht_wt : t_wt ∈ Set.Icc (0 : ℝ) 1) :
        F_fn ((1 - t_wt) * z₀ + t_wt * z₁) ≤ (1 - t_wt) • F_fn z₀ + t_wt • F_fn z₁ := by
      have hOut : Read.Interp t_wt (Out_pkt z₀) (Out_pkt z₁) (Out_pkt ((1 - t_wt) * z₀ + t_wt * z₁)) := by
        refine Read.interp_finset_sup fun w _ => Read.interp_finset_sup fun j _ => Read.interp_tap _ ?_
        rw [← up_mul, ← up_mul, ← up_add]; congr 1; ring
      have hAll := (hOut.sup ((hInput_interp z₀ z₁ t_wt).comap (.of_forall fun _ => Env.local_fst))).sup
        (Read.interp_refl t_wt (ch_ph.read L 1))
      have hcost := hAll.cost ht_wt
      have haff := hInput_affine z₀ z₁ t_wt hz₀ hz₁ ht_wt
      dsimp only [F_fn]
      rw [haff, smul_sub, smul_sub, smul_sub, smul_sub]
      have hseed : (1 - t_wt) • Asymptotic.const u ch_ph.seed + t_wt • Asymptotic.const u ch_ph.seed =
          Asymptotic.const u ch_ph.seed := by rw [← add_smul, sub_add_cancel, one_smul]
      refine le_of_add_le_add_right
        (a := ((1 - t_wt) • (Input z₀).cost + t_wt • (Input z₁).cost) + Asymptotic.const u ch_ph.seed) ?_
      have hl : (Out_pkt ((1 - t_wt) * z₀ + t_wt * z₁) ⊔
            (Input ((1 - t_wt) * z₀ + t_wt * z₁)).left (fun _ => auxEnv_ph) ⊔ ch_ph.read L 1).cost -
          ((1 - t_wt) • (Input z₀).cost + t_wt • (Input z₁).cost) - Asymptotic.const u ch_ph.seed +
          (((1 - t_wt) • (Input z₀).cost + t_wt • (Input z₁).cost) + Asymptotic.const u ch_ph.seed) =
          (Out_pkt ((1 - t_wt) * z₀ + t_wt * z₁) ⊔
            (Input ((1 - t_wt) * z₀ + t_wt * z₁)).left (fun _ => auxEnv_ph) ⊔ ch_ph.read L 1).cost := by abel
      have hr : ((1 - t_wt) • (Out_pkt z₀ ⊔ (Input z₀).left (fun _ => auxEnv_ph) ⊔ ch_ph.read L 1).cost -
            (1 - t_wt) • (Input z₀).cost - (1 - t_wt) • Asymptotic.const u ch_ph.seed) +
          (t_wt • (Out_pkt z₁ ⊔ (Input z₁).left (fun _ => auxEnv_ph) ⊔ ch_ph.read L 1).cost -
            t_wt • (Input z₁).cost - t_wt • Asymptotic.const u ch_ph.seed) +
          (((1 - t_wt) • (Input z₀).cost + t_wt • (Input z₁).cost) + Asymptotic.const u ch_ph.seed) =
          ((1 - t_wt) • (Out_pkt z₀ ⊔ (Input z₀).left (fun _ => auxEnv_ph) ⊔ ch_ph.read L 1).cost +
            t_wt • (Out_pkt z₁ ⊔ (Input z₁).left (fun _ => auxEnv_ph) ⊔ ch_ph.read L 1).cost) +
          (Asymptotic.const u ch_ph.seed -
            ((1 - t_wt) • Asymptotic.const u ch_ph.seed + t_wt • Asymptotic.const u ch_ph.seed)) := by abel
      rw [hl, hr, hseed, sub_self, add_zero]
      exact hcost
    have hD_convex (z₀ z₁ t_wt : ℝ) (hz₀ : |z₀| ≤ M) (hz₁ : |z₁| ≤ M)
        (ht_wt : t_wt ∈ Set.Icc (0 : ℝ) 1) :
        D_fn ((1 - t_wt) * z₀ + t_wt * z₁) ≤ (1 - t_wt) • D_fn z₀ + t_wt • D_fn z₁ := by
      have hOut : Read.Interp t_wt (Out_cv z₀) (Out_cv z₁) (Out_cv ((1 - t_wt) * z₀ + t_wt * z₁)) := by
        refine Read.interp_finset_sup fun w _ => Read.interp_finset_sup fun j _ => Read.interp_tap _ ?_
        rw [← up_mul, ← up_mul, ← up_add]; congr 1; ring
      have hAll := (hOut.sup ((hInput_interp z₀ z₁ t_wt).comap (.of_forall fun _ => Env.local_fst))).sup
        (Read.interp_refl t_wt (ch_ch.read L 1))
      have hcost := hAll.cost ht_wt
      have haff := hInput_affine z₀ z₁ t_wt hz₀ hz₁ ht_wt
      dsimp only [D_fn]
      rw [haff, smul_sub, smul_sub, smul_sub, smul_sub]
      have hseed : (1 - t_wt) • Asymptotic.const u ch_ch.seed + t_wt • Asymptotic.const u ch_ch.seed =
          Asymptotic.const u ch_ch.seed := by rw [← add_smul, sub_add_cancel, one_smul]
      refine le_of_add_le_add_right
        (a := ((1 - t_wt) • (Input z₀).cost + t_wt • (Input z₁).cost) + Asymptotic.const u ch_ch.seed) ?_
      have hl : (Out_cv ((1 - t_wt) * z₀ + t_wt * z₁) ⊔
            (Input ((1 - t_wt) * z₀ + t_wt * z₁)).left (fun _ => auxEnv_ch) ⊔ ch_ch.read L 1).cost -
          ((1 - t_wt) • (Input z₀).cost + t_wt • (Input z₁).cost) - Asymptotic.const u ch_ch.seed +
          (((1 - t_wt) • (Input z₀).cost + t_wt • (Input z₁).cost) + Asymptotic.const u ch_ch.seed) =
          (Out_cv ((1 - t_wt) * z₀ + t_wt * z₁) ⊔
            (Input ((1 - t_wt) * z₀ + t_wt * z₁)).left (fun _ => auxEnv_ch) ⊔ ch_ch.read L 1).cost := by abel
      have hr : ((1 - t_wt) • (Out_cv z₀ ⊔ (Input z₀).left (fun _ => auxEnv_ch) ⊔ ch_ch.read L 1).cost -
            (1 - t_wt) • (Input z₀).cost - (1 - t_wt) • Asymptotic.const u ch_ch.seed) +
          (t_wt • (Out_cv z₁ ⊔ (Input z₁).left (fun _ => auxEnv_ch) ⊔ ch_ch.read L 1).cost -
            t_wt • (Input z₁).cost - t_wt • Asymptotic.const u ch_ch.seed) +
          (((1 - t_wt) • (Input z₀).cost + t_wt • (Input z₁).cost) + Asymptotic.const u ch_ch.seed) =
          ((1 - t_wt) • (Out_cv z₀ ⊔ (Input z₀).left (fun _ => auxEnv_ch) ⊔ ch_ch.read L 1).cost +
            t_wt • (Out_cv z₁ ⊔ (Input z₁).left (fun _ => auxEnv_ch) ⊔ ch_ch.read L 1).cost) +
          (Asymptotic.const u ch_ch.seed -
            ((1 - t_wt) • Asymptotic.const u ch_ch.seed + t_wt • Asymptotic.const u ch_ch.seed)) := by abel
      rw [hl, hr, hseed, sub_self, add_zero]
      exact hcost
    -- Nonnegativity `0 ≤ D_fn z` for all `z`.
    have hD_nn (z : ℝ) : 0 ≤ D_fn z := by
      have hge := (ch_ch.shadowExt L zero_le_one).cost_ge (Input z)
      rw [one_mul] at hge
      have hmono : ((Input z).left (fun _ => auxEnv_ch) ⊔ ch_ch.read L 1).cost ≤
          (Out_cv z ⊔ (Input z).left (fun _ => auxEnv_ch) ⊔ ch_ch.read L 1).cost :=
        Read.cost_mono (sup_le (le_sup_of_le_left le_sup_right) le_sup_right)
      have h1 := hge.trans hmono
      dsimp only [D_fn]
      refine le_of_add_le_add_right (a := (Input z).cost + Asymptotic.const u ch_ch.seed) ?_
      have hl : (0 : Asymptotic u) + ((Input z).cost + Asymptotic.const u ch_ch.seed) =
          (Input z).cost + Asymptotic.const u ch_ch.seed := by abel
      have hr : (Out_cv z ⊔ (Input z).left (fun _ => auxEnv_ch) ⊔ ch_ch.read L 1).cost -
            (Input z).cost - Asymptotic.const u ch_ch.seed +
            ((Input z).cost + Asymptotic.const u ch_ch.seed) =
          (Out_cv z ⊔ (Input z).left (fun _ => auxEnv_ch) ⊔ ch_ch.read L 1).cost := by abel
      rw [hl, hr]; exact h1
    -- Boundary upper bound `D_fn z ≤ const u U_bd` for `z ∈ {-M, M}` via `raw_conv_boundary_at`!
    set U_bd : ℝ := (h + Z₀) * sec.mass * ((A.q : ℝ) * eK * A.width n) + ch_ch.err
    have hD_bd (z : ℝ) (hz_pm : z = M ∨ z = -M) : D_fn z ≤ Asymptotic.const u U_bd := by
      have hz_abs : |z| ≤ M := by rcases hz_pm with rfl | rfl <;> simp [abs_of_pos hM_pos]
      have hle_R : Out_cv z ⊔ (Input z).left (fun _ => auxEnv_ch) ⊔ ch_ch.read L 1 ≤
          (InputRaised z).left (fun _ => auxEnv_ch) ⊔ ch_ch.read L 1 := by
        refine sup_le (sup_le ?_ ?_) le_sup_right
        · refine Read.le_iff.mpr fun W y hy => ?_
          have hha := hy.assigns
          have hIR := ((World.sees_comap (.of_forall fun _ => Env.local_fst)).mp (World.sees_sup.mp hy).1).2
          have hch := (World.sees_sup.mp hy).2
          have hd_in : ∀ (p : LeafPath (.node l r)) (w : A.Place) (i : Fin (A.leafLen n p w)),
              W.At (up (M + (h + Z₀) - (i.val : ℝ) * z / (A.leafLen n p w : ℝ)))
                (fun i' ω => (y i' ω).1 p w i) := fun p w i =>
            (World.sees_tap.mp (((World.sees_finset_sup.mp
              ((World.sees_finset_sup.mp ((World.sees_finset_sup.mp hIR).2 p (Finset.mem_univ _))).2
                w (Finset.mem_univ _))).2 i (Finset.mem_univ _)))).2
          have hev := hrs_ch.treeEval L zero_le_one W y hch
          rw [one_mul] at hev
          refine World.sees_finset_sup.mpr ⟨hha, fun w _ => World.sees_finset_sup.mpr ⟨hha, fun j _ =>
            World.sees_tap.mpr ⟨hha, ?_⟩⟩⟩
          exact raw_conv_boundary_at A ta n ht_ge1 hh_pos hZ0_pos rfl hz_pm (by linarith only [hM_pos, hh_pos, hZ0_pos])
            W (fun i' ω => (y i' ω).1) (hha.map (.of_forall fun _ => Env.local_fst)) hd_in
            (fun i' ω => out_ch (y i' ω)) hev w j
        · refine le_sup_of_le_left (Read.comap_mono (.of_forall fun _ => Env.local_fst) ?_)
          refine Read.le_iff.mpr fun W d hd => ?_
          refine World.sees_finset_sup.mpr ⟨hd.assigns, fun p _ =>
            World.sees_finset_sup.mpr ⟨hd.assigns, fun w _ =>
              World.sees_finset_sup.mpr ⟨hd.assigns, fun i _ => World.sees_tap.mpr ⟨hd.assigns, ?_⟩⟩⟩⟩
          have hAt := (World.sees_tap.mp ((World.sees_finset_sup.mp
            ((World.sees_finset_sup.mp ((World.sees_finset_sup.mp hd).2 p (Finset.mem_univ _))).2
              w (Finset.mem_univ _))).2 i (Finset.mem_univ _))).2
          exact hAt.cool (by simpa using (by linarith only [hh_pos, hZ0_pos] :
            M - (i.val : ℝ) * z / (A.leafLen n p w : ℝ) ≤ M + (h + Z₀) - (i.val : ℝ) * z / (A.leafLen n p w : ℝ)))
      have hcost_R := (Read.cost_mono hle_R).trans ((ch_ch.shadowExt L zero_le_one).cost_le (InputRaised z))
      rw [one_mul, one_mul] at hcost_R
      have hIR_cost : (InputRaised z).cost = Asymptotic.const u
          (∑ p : LeafPath (.node l r), ∑ w : A.Place, ∑ i : Fin (A.leafLen n p w),
            (M + (h + Z₀) - (i.val : ℝ) * z / (A.leafLen n p w : ℝ)) * sec.mass *
              Real.log (Nat.card (Res (A.finPlace w)))) := by
        refine hdigit_cost (fun p w i => M + (h + Z₀) - (i.val : ℝ) * z / (A.leafLen n p w : ℝ)) fun p w i => ?_
        have hLpos : 0 < A.leafLen n p w := Nat.pos_of_ne_zero (by intro h0; have := i.isLt; omega)
        have hle1 : (i.val : ℝ) / (A.leafLen n p w : ℝ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast hLpos)]; exact_mod_cast i.isLt.le
        have hnn1 : 0 ≤ (i.val : ℝ) / (A.leafLen n p w : ℝ) := by positivity
        have habs : |(i.val : ℝ) * z / (A.leafLen n p w : ℝ)| ≤ M := by
          rw [show (i.val : ℝ) * z / (A.leafLen n p w : ℝ) = ((i.val : ℝ) / (A.leafLen n p w : ℝ)) * z by ring,
            abs_mul, abs_of_nonneg hnn1]
          nlinarith only [hle1, hz_abs, abs_nonneg z, hM_pos]
        linarith only [(abs_le.mp habs).2, hh_pos, hZ0_pos]
      have hdiff_in : (InputRaised z).cost - (Input z).cost =
          Asymptotic.const u ((h + Z₀) * sec.mass * ((A.q : ℝ) * eK * A.width n)) := by
        rw [hIR_cost, hInput_cost z hz_abs, ← map_sub]
        congr 1
        have hlog_sum : ∑ w : A.Place, (A.rootLen n w : ℝ) * Real.log (Nat.card (Res (A.finPlace w))) =
            (A.q : ℝ) * eK * A.width n := by
          have hlog := A.log_card_rootQuot n
          rw [Nat.card_pi] at hlog
          simp_rw [card_batchQuot] at hlog
          rw [Nat.cast_prod, Real.log_prod (fun w _ => by
            have := Fintype.card_pos (α := Res (A.finPlace w)); positivity)] at hlog
          simp_rw [Nat.cast_pow, Real.log_pow, ← Nat.card_eq_fintype_card] at hlog
          exact hlog
        have hleaf_len (p : LeafPath (.node l r)) (w : A.Place) :
            (A.leafLen n p w : ℝ) = p.share * (A.rootLen n w : ℝ) := by
          unfold TreeAlphabet.leafLen
          exact LeafPath.cast_div_two_pow_depth (A.denom_dvd_rootLen n w) p
        rw [← Finset.sum_sub_distrib]
        have hsimp : ∑ p : LeafPath (.node l r),
            ((∑ w : A.Place, ∑ i : Fin (A.leafLen n p w),
              (M + (h + Z₀) - (i.val : ℝ) * z / (A.leafLen n p w : ℝ)) * sec.mass *
                Real.log (Nat.card (Res (A.finPlace w)))) -
             (∑ w : A.Place, ∑ i : Fin (A.leafLen n p w),
              (M - (i.val : ℝ) * z / (A.leafLen n p w : ℝ)) * sec.mass *
                Real.log (Nat.card (Res (A.finPlace w))))) =
            ∑ p : LeafPath (.node l r), p.share * ((h + Z₀) * sec.mass * ((A.q : ℝ) * eK * A.width n)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_sub_distrib]
          have hw_eq (w : A.Place) :
              (∑ i : Fin (A.leafLen n p w), (M + (h + Z₀) - (i.val : ℝ) * z / (A.leafLen n p w : ℝ)) *
                sec.mass * Real.log (Nat.card (Res (A.finPlace w)))) -
              (∑ i : Fin (A.leafLen n p w), (M - (i.val : ℝ) * z / (A.leafLen n p w : ℝ)) *
                sec.mass * Real.log (Nat.card (Res (A.finPlace w)))) =
              p.share * ((h + Z₀) * sec.mass * ((A.rootLen n w : ℝ) *
                Real.log (Nat.card (Res (A.finPlace w))))) := by
            rw [← Finset.sum_sub_distrib]
            have hterm (i : Fin (A.leafLen n p w)) :
                (M + (h + Z₀) - (i.val : ℝ) * z / (A.leafLen n p w : ℝ)) * sec.mass *
                  Real.log (Nat.card (Res (A.finPlace w))) -
                (M - (i.val : ℝ) * z / (A.leafLen n p w : ℝ)) * sec.mass *
                  Real.log (Nat.card (Res (A.finPlace w))) =
                (h + Z₀) * sec.mass * Real.log (Nat.card (Res (A.finPlace w))) := by ring
            simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hleaf_len]
            ring
          simp_rw [hw_eq, ← Finset.mul_sum, hlog_sum]
        rw [hsimp, ← Finset.sum_mul, LeafPath.sum_share, one_mul]
      dsimp only [D_fn, U_bd]
      rw [map_add] at hcost_R ⊢
      refine le_of_add_le_add_right (a := (Input z).cost + Asymptotic.const u ch_ch.seed) ?_
      have hl : (Out_cv z ⊔ (Input z).left (fun _ => auxEnv_ch) ⊔ ch_ch.read L 1).cost -
            (Input z).cost - Asymptotic.const u ch_ch.seed +
            ((Input z).cost + Asymptotic.const u ch_ch.seed) =
          (Out_cv z ⊔ (Input z).left (fun _ => auxEnv_ch) ⊔ ch_ch.read L 1).cost := by abel
      have hr : Asymptotic.const u ((h + Z₀) * sec.mass * ((A.q : ℝ) * eK * A.width n)) +
            Asymptotic.const u ch_ch.err + ((Input z).cost + Asymptotic.const u ch_ch.seed) =
          (InputRaised z).cost + (Asymptotic.const u ch_ch.seed + Asymptotic.const u ch_ch.err) := by
        rw [← hdiff_in]; abel
      rw [hl, hr]; exact hcost_R
    -- Agreement `|F_fn z - D_fn z| ≤ const u (2 * (ch_ph.err + ch_ch.err))` at `z ∈ [Z₀, 2 * Z₀]`!
    have hFD_eq (z : ℝ) (hz_lo : Z₀ ≤ z) (hz_hi : z ≤ 2 * Z₀) :
        D_fn z - Asymptotic.const u (2 * (ch_ph.err + ch_ch.err)) ≤ F_fn z ∧
        F_fn z ≤ D_fn z + Asymptotic.const u (2 * (ch_ph.err + ch_ch.err)) := by
      have hagree12 : ∀ (W : World L) (y : W.Val (fun _ => digitSpace A n × (Aux_ph × Aux_ch))),
          W.Sees (ch_ph.read L 1) (fun i' ω => ((y i' ω).1, (y i' ω).2.1)) →
          W.Sees (ch_ch.read L 1) (fun i' ω => ((y i' ω).1, (y i' ω).2.2)) →
          (W.Sees (Out_pkt z ⊔ (Input z).left (fun _ => auxEnv_ph)) (fun i' ω => ((y i' ω).1, (y i' ω).2.1)) ↔
           W.Sees (Out_cv z ⊔ (Input z).left (fun _ => auxEnv_ch)) (fun i' ω => ((y i' ω).1, (y i' ω).2.2))) := by
        intro W y hph hch
        have hev_p := hrs_ph.treeEval L zero_le_one W _ hph; rw [one_mul] at hev_p
        have hev_c := hrs_ch.treeEval L zero_le_one W _ hch; rw [one_mul] at hev_c
        rw [World.sees_sup, World.sees_sup, World.sees_comap (.of_forall fun _ => Env.local_fst),
          World.sees_comap (.of_forall fun _ => Env.local_fst)]
        constructor
        · rintro ⟨hOut, _, hIn⟩
          have hd_in : ∀ p w i, W.At (up (M - (i.val : ℝ) * z / (A.leafLen n p w : ℝ)))
              (fun i' ω => (y i' ω).1 p w i) := fun p w i =>
            (World.sees_tap.mp ((World.sees_finset_sup.mp
              ((World.sees_finset_sup.mp ((World.sees_finset_sup.mp hIn).2 p (Finset.mem_univ _))).2
                w (Finset.mem_univ _))).2 i (Finset.mem_univ _))).2
          refine ⟨World.sees_finset_sup.mpr ⟨hch.assigns, fun w _ =>
              World.sees_finset_sup.mpr ⟨hch.assigns, fun j _ => World.sees_tap.mpr ⟨hch.assigns, ?_⟩⟩⟩,
            hch.assigns, hIn⟩
          have hAt_p := (World.sees_tap.mp ((World.sees_finset_sup.mp
            ((World.sees_finset_sup.mp hOut).2 w (Finset.mem_univ _))).2 j (Finset.mem_univ _))).2
          exact (raw_carry_elim_equiv A ta n ht_ge1 hh_pos hsmall hz_lo
            (by dsimp only [Z₀] at hz_hi; linarith only [hz_hi]) rfl
            (by dsimp only [H_hi]; linarith only [hM_pos, hh_pos, hZ0_pos])
            W (fun i' ω => (y i' ω).1) hIn.assigns hd_in
            (fun i' ω => out_ph ((y i' ω).1, (y i' ω).2.1)) hev_p
            (fun i' ω => out_ch ((y i' ω).1, (y i' ω).2.2)) hev_c w j).mp hAt_p
        · rintro ⟨hOut, _, hIn⟩
          have hd_in : ∀ p w i, W.At (up (M - (i.val : ℝ) * z / (A.leafLen n p w : ℝ)))
              (fun i' ω => (y i' ω).1 p w i) := fun p w i =>
            (World.sees_tap.mp ((World.sees_finset_sup.mp
              ((World.sees_finset_sup.mp ((World.sees_finset_sup.mp hIn).2 p (Finset.mem_univ _))).2
                w (Finset.mem_univ _))).2 i (Finset.mem_univ _))).2
          refine ⟨World.sees_finset_sup.mpr ⟨hph.assigns, fun w _ =>
              World.sees_finset_sup.mpr ⟨hph.assigns, fun j _ => World.sees_tap.mpr ⟨hph.assigns, ?_⟩⟩⟩,
            hph.assigns, hIn⟩
          have hAt_c := (World.sees_tap.mp ((World.sees_finset_sup.mp
            ((World.sees_finset_sup.mp hOut).2 w (Finset.mem_univ _))).2 j (Finset.mem_univ _))).2
          exact (raw_carry_elim_equiv A ta n ht_ge1 hh_pos hsmall hz_lo
            (by dsimp only [Z₀] at hz_hi; linarith only [hz_hi]) rfl
            (by dsimp only [H_hi]; linarith only [hM_pos, hh_pos, hZ0_pos])
            W (fun i' ω => (y i' ω).1) hIn.assigns hd_in
            (fun i' ω => out_ph ((y i' ω).1, (y i' ω).2.1)) hev_p
            (fun i' ω => out_ch ((y i' ω).1, (y i' ω).2.2)) hev_c w j).mpr hAt_c
      have hd_pc := ShadowChain.diamond_cost_le L zero_le_one ch_ph ch_ch
        (Out_pkt z ⊔ (Input z).left (fun _ => auxEnv_ph))
        (Out_cv z ⊔ (Input z).left (fun _ => auxEnv_ch))
        (fun W y h1 h2 hR => (hagree12 W y h1 h2).mpr hR)
      have hd_cp := ShadowChain.diamond_cost_le L zero_le_one ch_ch ch_ph
        (Out_cv z ⊔ (Input z).left (fun _ => auxEnv_ch))
        (Out_pkt z ⊔ (Input z).left (fun _ => auxEnv_ph))
        (fun W y h1 h2 hR => (hagree12 W (fun i' ω => ((y i' ω).1, ((y i' ω).2.2, (y i' ω).2.1))) h2 h1).mp hR)
      rw [one_mul] at hd_pc hd_cp
      have hph_ge := (ch_ph.shadowExt L zero_le_one).cost_ge ⊥
      have hph_le := (ch_ph.shadowExt L zero_le_one).cost_le ⊥
      have hch_ge := (ch_ch.shadowExt L zero_le_one).cost_ge ⊥
      have hch_le := (ch_ch.shadowExt L zero_le_one).cost_le ⊥
      rw [Read.cost_bot, zero_add, Read.comap_bot (.of_forall fun _ => Env.local_fst), bot_sup_eq, one_mul] at hph_ge hch_ge
      rw [Read.cost_bot, zero_add, Read.comap_bot (.of_forall fun _ => Env.local_fst), bot_sup_eq, one_mul, one_mul, map_add] at hph_le hch_le
      have h2e : Asymptotic.const u (2 * (ch_ph.err + ch_ch.err)) =
          Asymptotic.const u (ch_ph.err + ch_ch.err) + Asymptotic.const u ch_ph.err + Asymptotic.const u ch_ch.err := by
        rw [← map_add, ← map_add]; congr 1; ring
      have h2e' : Asymptotic.const u (2 * (ch_ph.err + ch_ch.err)) =
          Asymptotic.const u (ch_ch.err + ch_ph.err) + Asymptotic.const u ch_ch.err + Asymptotic.const u ch_ph.err := by
        rw [← map_add, ← map_add]; congr 1; ring
      constructor
      · rw [h2e']
        have hstep := add_le_add (add_le_add hd_cp hch_le) hph_ge
        have hnn : 0 ≤ Asymptotic.const u ch_ph.err :=
          Asymptotic.const_nonneg.mpr (ch_ph.err_nonneg_of_series L)
        have hstep' := add_le_add hstep hnn
        dsimp only [F_fn, D_fn]
        refine le_of_add_le_add_right
          (a := (Input z).cost + Asymptotic.const u ch_ch.seed + Asymptotic.const u ch_ph.seed +
            Asymptotic.const u (ch_ch.err + ch_ph.err) + Asymptotic.const u ch_ch.err +
            Asymptotic.const u ch_ph.err) ?_
        have h1 : (Out_cv z ⊔ (Input z).left (fun _ => auxEnv_ch) ⊔ ch_ch.read L 1).cost -
              (Input z).cost - Asymptotic.const u ch_ch.seed -
              (Asymptotic.const u (ch_ch.err + ch_ph.err) + Asymptotic.const u ch_ch.err + Asymptotic.const u ch_ph.err) +
              ((Input z).cost + Asymptotic.const u ch_ch.seed + Asymptotic.const u ch_ph.seed +
                Asymptotic.const u (ch_ch.err + ch_ph.err) + Asymptotic.const u ch_ch.err +
                Asymptotic.const u ch_ph.err) =
            ((((Out_cv z ⊔ (Input z).left (fun _ => auxEnv_ch) ⊔ ch_ch.read L 1).cost - (ch_ch.read L 1).cost) +
              (ch_ch.read L 1).cost) + Asymptotic.const u ch_ph.seed) + 0 := by abel
        have h2 : (Out_pkt z ⊔ (Input z).left (fun _ => auxEnv_ph) ⊔ ch_ph.read L 1).cost -
              (Input z).cost - Asymptotic.const u ch_ph.seed +
              ((Input z).cost + Asymptotic.const u ch_ch.seed + Asymptotic.const u ch_ph.seed +
                Asymptotic.const u (ch_ch.err + ch_ph.err) + Asymptotic.const u ch_ch.err +
                Asymptotic.const u ch_ph.err) =
            ((((Out_pkt z ⊔ (Input z).left (fun _ => auxEnv_ph) ⊔ ch_ph.read L 1).cost - (ch_ph.read L 1).cost +
              Asymptotic.const u (ch_ch.err + ch_ph.err)) +
              (Asymptotic.const u ch_ch.seed + Asymptotic.const u ch_ch.err)) + (ch_ph.read L 1).cost) +
              Asymptotic.const u ch_ph.err := by abel
        rw [h1, h2]; exact hstep'
      · rw [h2e]
        have hstep := add_le_add (add_le_add hd_pc hph_le) hch_ge
        have hnn : 0 ≤ Asymptotic.const u ch_ch.err :=
          Asymptotic.const_nonneg.mpr (ch_ch.err_nonneg_of_series L)
        have hstep' := add_le_add hstep hnn
        dsimp only [F_fn, D_fn]
        refine le_of_add_le_add_right
          (a := (Input z).cost + Asymptotic.const u ch_ph.seed + Asymptotic.const u ch_ch.seed) ?_
        have h1 : (Out_pkt z ⊔ (Input z).left (fun _ => auxEnv_ph) ⊔ ch_ph.read L 1).cost -
              (Input z).cost - Asymptotic.const u ch_ph.seed +
              ((Input z).cost + Asymptotic.const u ch_ph.seed + Asymptotic.const u ch_ch.seed) =
            ((((Out_pkt z ⊔ (Input z).left (fun _ => auxEnv_ph) ⊔ ch_ph.read L 1).cost - (ch_ph.read L 1).cost) +
              (ch_ph.read L 1).cost) + Asymptotic.const u ch_ch.seed) + 0 := by abel
        have h2 : (Out_cv z ⊔ (Input z).left (fun _ => auxEnv_ch) ⊔ ch_ch.read L 1).cost -
              (Input z).cost - Asymptotic.const u ch_ch.seed +
              (Asymptotic.const u (ch_ph.err + ch_ch.err) + Asymptotic.const u ch_ph.err + Asymptotic.const u ch_ch.err) +
              ((Input z).cost + Asymptotic.const u ch_ph.seed + Asymptotic.const u ch_ch.seed) =
            ((((Out_cv z ⊔ (Input z).left (fun _ => auxEnv_ch) ⊔ ch_ch.read L 1).cost - (ch_ch.read L 1).cost +
              Asymptotic.const u (ch_ph.err + ch_ch.err)) +
              (Asymptotic.const u ch_ph.seed + Asymptotic.const u ch_ph.err)) + (ch_ch.read L 1).cost) +
              Asymptotic.const u ch_ch.err := by abel
        rw [h1, h2]; exact hstep'
    -- 3-point convexity on `-M < 0 < Z₀ < 2 * Z₀ < M`!
    have hZ0_abs : |Z₀| ≤ M := by rw [abs_of_pos hZ0_pos]; linarith only [h8Z0_le_M, hZ0_pos]
    have h2Z0_abs : |2 * Z₀| ≤ M := by rw [abs_of_pos (by positivity)]; linarith only [h8Z0_le_M, hZ0_pos]
    have h0_abs : |(0 : ℝ)| ≤ M := by simp [hM_pos.le]
    have hM_abs : |M| ≤ M := by rw [abs_of_pos hM_pos]
    have hnM_abs : |-M| ≤ M := by rw [abs_neg, abs_of_pos hM_pos]
    -- (a) `2 • F_fn Z₀ - F_fn (2 * Z₀) ≤ F_fn 0`
    have hF_step : (2 : ℝ) • F_fn Z₀ - F_fn (2 * Z₀) ≤ F_fn 0 := by
      have hc := hF_convex 0 (2 * Z₀) (1 / 2) h0_abs h2Z0_abs (by constructor <;> norm_num)
      have hmid : (1 - (1 : ℝ) / 2) * 0 + (1 / 2) * (2 * Z₀) = Z₀ := by ring
      rw [hmid] at hc
      have hmul := smul_le_smul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)
      rw [smul_add, smul_smul, smul_smul] at hmul
      have h1 : (2 : ℝ) * (1 - 1 / 2) = 1 := by norm_num
      have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      rw [h1, h2, one_smul, one_smul] at hmul
      exact sub_le_iff_le_add.mpr hmul
    -- (b) `D_fn 0 - (Z₀ / M) • D_fn (-M) ≤ D_fn Z₀`
    have hD_left : D_fn 0 - (Z₀ / M) • D_fn (-M) ≤ D_fn Z₀ := by
      set t₁ : ℝ := M / (M + Z₀)
      have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · positivity
        · rw [div_le_one (by linarith only [hM_pos, hZ0_pos])]; linarith only [hZ0_pos]
      have hmid : (1 - t₁) * (-M) + t₁ * Z₀ = 0 := by
        dsimp only [t₁]; field_simp [(by linarith only [hM_pos, hZ0_pos] : M + Z₀ ≠ 0)]; ring
      have hc := hD_convex (-M) Z₀ t₁ hnM_abs hZ0_abs ht₁_mem
      rw [hmid] at hc
      have hcoef : 0 ≤ (M + Z₀) / M := by positivity
      have hmul := smul_le_smul_of_nonneg_left hc hcoef
      rw [smul_add, smul_smul, smul_smul] at hmul
      have h1 : (M + Z₀) / M * (1 - t₁) = Z₀ / M := by
        dsimp only [t₁]; field_simp [hM_pos.ne', (by linarith only [hM_pos, hZ0_pos] : M + Z₀ ≠ 0)]; ring
      have h2 : (M + Z₀) / M * t₁ = 1 := by
        dsimp only [t₁]; field_simp [hM_pos.ne', (by linarith only [hM_pos, hZ0_pos] : M + Z₀ ≠ 0)]
      have h3 : (1 : ℝ) ≤ (M + Z₀) / M := by rw [le_div_iff₀ hM_pos]; linarith only [hZ0_pos]
      have hD0_le : D_fn 0 ≤ ((M + Z₀) / M) • D_fn 0 := by
        simpa only [one_smul] using smul_le_smul_of_nonneg_right h3 (hD_nn 0)
      rw [h1, h2, one_smul] at hmul
      exact sub_le_iff_le_add'.mpr (hD0_le.trans hmul)
    -- (c) `D_fn Z₀ - D_fn (2 * Z₀) ≥ -(Z₀ / (M - Z₀)) • D_fn M`
    have hD_right : D_fn (2 * Z₀) ≤ D_fn Z₀ + (Z₀ / (M - Z₀)) • D_fn M := by
      have hMZ_pos : 0 < M - Z₀ := by linarith only [h8Z0_le_M, hZ0_pos]
      set t₂ : ℝ := Z₀ / (M - Z₀)
      have ht₂_mem : t₂ ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · positivity
        · rw [div_le_one hMZ_pos]; linarith only [h8Z0_le_M, hZ0_pos]
      have hmid : (1 - t₂) * Z₀ + t₂ * M = 2 * Z₀ := by
        dsimp only [t₂]; field_simp [hMZ_pos.ne']; ring
      have hc := hD_convex Z₀ M t₂ hZ0_abs hM_abs ht₂_mem
      rw [hmid] at hc
      have hle1 : (1 - t₂) • D_fn Z₀ ≤ D_fn Z₀ := by
        simpa only [one_smul] using smul_le_smul_of_nonneg_right (by linarith only [ht₂_mem.1] : 1 - t₂ ≤ 1) (hD_nn Z₀)
      exact hc.trans (add_le_add hle1 le_rfl)
    -- Combine (a), (b), (c), `hFD_eq` at `Z₀, 2*Z₀`, and `hD_bd` at `±M`!
    have hconv_comb :
        D_fn 0 - Asymptotic.const u ((Z₀ / M + Z₀ / (M - Z₀)) * U_bd + 6 * (ch_ph.err + ch_ch.err)) ≤
          F_fn 0 := by
      have hMZ_pos : 0 < M - Z₀ := by linarith only [h8Z0_le_M, hZ0_pos]
      have hFD1 := (hFD_eq Z₀ le_rfl (by linarith only [hZ0_pos])).1
      have hFD2 := (hFD_eq (2 * Z₀) (by linarith only [hZ0_pos]) le_rfl).2
      have hbd_neg := smul_le_smul_of_nonneg_left (hD_bd (-M) (Or.inr rfl)) (by positivity : 0 ≤ Z₀ / M)
      have hbd_pos := smul_le_smul_of_nonneg_left (hD_bd M (Or.inl rfl)) (by positivity : 0 ≤ Z₀ / (M - Z₀))
      have hFD1_2 := smul_le_smul_of_nonneg_left hFD1 (by norm_num : (0 : ℝ) ≤ 2)
      rw [smul_sub, ← map_smul] at hFD1_2
      rw [← map_smul] at hbd_neg
      rw [← map_smul] at hbd_pos
      have h2D : (2 : ℝ) • D_fn Z₀ = D_fn Z₀ + D_fn Z₀ := by rw [two_smul]
      have hconst_split :
          Asymptotic.const u ((Z₀ / M + Z₀ / (M - Z₀)) * U_bd + 6 * (ch_ph.err + ch_ch.err)) =
          Asymptotic.const u ((Z₀ / M) • U_bd) + Asymptotic.const u ((Z₀ / (M - Z₀)) • U_bd) +
            Asymptotic.const u ((2 : ℝ) • (2 * (ch_ph.err + ch_ch.err))) +
            Asymptotic.const u (2 * (ch_ph.err + ch_ch.err)) := by
        rw [← map_add, ← map_add, ← map_add]; congr 1; simp only [smul_eq_mul]; ring
      rw [hconst_split]
      have h1 : D_fn 0 - Asymptotic.const u ((Z₀ / M) • U_bd) ≤ D_fn Z₀ :=
        (sub_le_sub_left hbd_neg (D_fn 0)).trans hD_left
      have h2 : D_fn (2 * Z₀) ≤ D_fn Z₀ + Asymptotic.const u ((Z₀ / (M - Z₀)) • U_bd) :=
        hD_right.trans (add_le_add le_rfl hbd_pos)
      have h3 : D_fn 0 - Asymptotic.const u ((Z₀ / M) • U_bd) - Asymptotic.const u ((Z₀ / (M - Z₀)) • U_bd) ≤
          (2 : ℝ) • D_fn Z₀ - D_fn (2 * Z₀) := by
        rw [h2D]
        have hsum12 := add_le_add h1 h2
        refine le_of_add_le_add_right (a := D_fn (2 * Z₀) + Asymptotic.const u ((Z₀ / (M - Z₀)) • U_bd)) ?_
        have hl' : D_fn 0 - Asymptotic.const u ((Z₀ / M) • U_bd) - Asymptotic.const u ((Z₀ / (M - Z₀)) • U_bd) +
            (D_fn (2 * Z₀) + Asymptotic.const u ((Z₀ / (M - Z₀)) • U_bd)) =
            (D_fn 0 - Asymptotic.const u ((Z₀ / M) • U_bd)) + D_fn (2 * Z₀) := by abel
        have hr' : D_fn Z₀ + D_fn Z₀ - D_fn (2 * Z₀) +
            (D_fn (2 * Z₀) + Asymptotic.const u ((Z₀ / (M - Z₀)) • U_bd)) =
            D_fn Z₀ + (D_fn Z₀ + Asymptotic.const u ((Z₀ / (M - Z₀)) • U_bd)) := by abel
        rw [hl', hr']; exact hsum12
      have h4 : (2 : ℝ) • D_fn Z₀ - D_fn (2 * Z₀) -
            Asymptotic.const u ((2 : ℝ) • (2 * (ch_ph.err + ch_ch.err))) -
            Asymptotic.const u (2 * (ch_ph.err + ch_ch.err)) ≤
          (2 : ℝ) • F_fn Z₀ - F_fn (2 * Z₀) := by
        have hsum12 := add_le_add hFD1_2 hFD2
        refine le_of_add_le_add_right
          (a := D_fn (2 * Z₀) + F_fn (2 * Z₀) + Asymptotic.const u (2 * (ch_ph.err + ch_ch.err))) ?_
        have hl'' : (2 : ℝ) • D_fn Z₀ - D_fn (2 * Z₀) -
              Asymptotic.const u ((2 : ℝ) • (2 * (ch_ph.err + ch_ch.err))) -
              Asymptotic.const u (2 * (ch_ph.err + ch_ch.err)) +
              (D_fn (2 * Z₀) + F_fn (2 * Z₀) + Asymptotic.const u (2 * (ch_ph.err + ch_ch.err))) =
            ((2 : ℝ) • D_fn Z₀ - Asymptotic.const u ((2 : ℝ) • (2 * (ch_ph.err + ch_ch.err)))) + F_fn (2 * Z₀) := by
          abel
        have hr'' : (2 : ℝ) • F_fn Z₀ - F_fn (2 * Z₀) +
              (D_fn (2 * Z₀) + F_fn (2 * Z₀) + Asymptotic.const u (2 * (ch_ph.err + ch_ch.err))) =
            (2 : ℝ) • F_fn Z₀ + (D_fn (2 * Z₀) + Asymptotic.const u (2 * (ch_ph.err + ch_ch.err))) := by abel
        rw [hl'', hr'']; exact hsum12
      have h34 : D_fn 0 -
            (Asymptotic.const u ((Z₀ / M) • U_bd) + Asymptotic.const u ((Z₀ / (M - Z₀)) • U_bd) +
              Asymptotic.const u ((2 : ℝ) • (2 * (ch_ph.err + ch_ch.err))) +
              Asymptotic.const u (2 * (ch_ph.err + ch_ch.err))) ≤
          (2 : ℝ) • F_fn Z₀ - F_fn (2 * Z₀) := by
        have h3' := sub_le_sub_right (sub_le_sub_right h3
          (Asymptotic.const u ((2 : ℝ) • (2 * (ch_ph.err + ch_ch.err)))))
          (Asymptotic.const u (2 * (ch_ph.err + ch_ch.err)))
        have hcomb := h3'.trans h4
        convert hcomb using 1
        abel
      exact h34.trans hF_step
    -- Now bridge `z = 0` on BOTH sides (`D_fn 0` vs `ch_cl`, and `F_fn 0` vs `ch_pl` vs caller `ch`)!
    have hInput0_eq : Input 0 = (Read.tap (up M) (fun _ => id) : Read L (fun _ => digitEnv A ta n)) := by
      refine Read.ext fun W d hd => ?_
      simp only [Input, mul_zero, zero_div, sub_zero, World.sees_finset_sup, World.sees_tap]
      constructor
      · rintro ⟨_, h1⟩
        exact ⟨hd, World.at_pi.mpr fun p => World.at_pi.mpr fun w => World.at_pi.mpr fun i =>
          (((h1 p (Finset.mem_univ _)).2 w (Finset.mem_univ _)).2 i (Finset.mem_univ _)).2⟩
      · rintro ⟨_, hAt⟩
        exact ⟨hd, fun p _ => ⟨hd, fun w _ => ⟨hd, fun i _ => ⟨hd, hAt.map (fun _ x => x p w i)⟩⟩⟩⟩
    -- (1) Bridge `D_fn 0` down to `ch_cl` via `raised_diamond_cost_eq`!
    have hD0_lb :
        ((Read.tap (up h) (fun _ => out_cl) ⊔ ch_cl.read L 1).cost - (ch_cl.read L 1).cost) -
          Asymptotic.const u (ch_ch.err + ch_cl.err) ≤ D_fn 0 := by
      have hbridge := raised_diamond_cost_eq (L := L) (ch₁ := ch_ch) (ch₂ := ch_cl)
        (Q₁ := Out_cv 0) (Q₂ := Read.tap (up h) (fun _ => out_cl)) zero_le_one hM_pos.le
        (hraise_cl L zero_le_one hM_pos.le (B := (digitEnv A ta n).prod auxEnv_ch) Env.local_fst)
        (fun W y hy hAt => hat_ch L zero_le_one hM_pos.le (by dsimp only [H_hi]; linarith only [hM_pos, hh_pos, hZ0_pos]) W y hy hAt)
        (fun W y h1 h2 => by
          rw [World.sees_raise hM_pos.le] at h2 ⊢
          have hev_hi := hrs_ch.treeEval L zero_le_one W _ h1; rw [one_mul] at hev_hi
          have hassigns1 := h1.assigns
          have hassigns2 := h2.assigns
          have hdiff_w (w : A.Place) :
              W.At (up (M + h)) (fun i' ω => out_ch (y i' ω).1 w -
                TruncPoly.embedVec le_rfl (out_cl ((y i' ω).1.1, (y i' ω).2) w)) := by
            have hev_lo := hev_cl L zero_le_one (W.shift (-up M)) _ h2 w; rw [one_mul] at hev_lo
            have hsub := TreeEval.sub_has_shift hM_pos.le (by linarith only [hh_pos] : 0 ≤ h + 1)
              (by dsimp only [H_hi]; linarith only [hM_pos, hh_pos, hZ0_pos])
              (hev_hi.map (Pi.evalRingHom _ w)) hev_lo
            exact (World.has_tap.mp hsub).2.cool (by simp)
          rw [World.sees_tap, World.shift_at]
          have hadd : up h - (-up M) = up (M + h) := by rw [sub_neg_eq_add, add_comm, up_add]
          rw [hadd, and_iff_right hassigns2]
          simp only [Out_cv, mul_zero, zero_div, sub_zero, World.sees_finset_sup, World.sees_tap]
          constructor
          · rintro ⟨_, hall⟩
            refine World.at_pi.mpr fun w => World.at_pi.mpr fun j => ?_
            have hAt_hi : W.At (up (M + h)) (fun i' ω => (out_ch (y i' ω).1 w).coeff j) :=
              (((hall w (Finset.mem_univ _)).2 j (Finset.mem_univ _))).2
            have hAt_d : W.At (up (M + h)) (fun i' ω =>
                (out_ch (y i' ω).1 w).coeff j - out_cl ((y i' ω).1.1, (y i' ω).2) w j) :=
              ((hdiff_w w).map (fun _ p => p.coeff j)).congr (.of_forall fun _ => funext fun _ => by
                rw [TruncPoly.sub_coeff, TruncPoly.embedVec_coeff, dite_eq_left j.isLt])
            exact (hAt_hi.sub hAt_d).congr (.of_forall fun _ => funext fun _ => by
              simp only [Pi.sub_apply]; abel)
          · intro hAt_lo
            refine ⟨hassigns1, fun w _ => ⟨hassigns1, fun j _ => ⟨hassigns1, ?_⟩⟩⟩
            have hAt_loj : W.At (up (M + h)) (fun i' ω => out_cl ((y i' ω).1.1, (y i' ω).2) w j) :=
              hAt_lo.map (fun _ f => f w j)
            have hAt_d : W.At (up (M + h)) (fun i' ω =>
                (out_ch (y i' ω).1 w).coeff j - out_cl ((y i' ω).1.1, (y i' ω).2) w j) :=
              ((hdiff_w w).map (fun _ p => p.coeff j)).congr (.of_forall fun _ => funext fun _ => by
                rw [TruncPoly.sub_coeff, TruncPoly.embedVec_coeff, dite_eq_left j.isLt])
            exact (hAt_d.add hAt_loj).congr (.of_forall fun _ => funext fun _ => by
              simp only [Pi.add_apply]; abel))
      have hb1 := hbridge.1
      rw [one_mul, one_mul, one_mul] at hb1
      dsimp only [D_fn]
      rw [hInput0_eq]
      exact hb1
    -- (2) Bridge `F_fn 0` up to `ch_pl` via `raised_diamond_cost_eq`!
    have hF0_ub :
        F_fn 0 ≤
          ((Read.tap (up h) (fun _ => out_pl) ⊔ ch_pl.read L 1).cost - (ch_pl.read L 1).cost) +
            Asymptotic.const u (2 * ch_ph.err + ch_pl.err) := by
      have hbridge := raised_diamond_cost_eq (L := L) (ch₁ := ch_ph) (ch₂ := ch_pl)
        (Q₁ := Out_pkt 0) (Q₂ := Read.tap (up h) (fun _ => out_pl)) zero_le_one hM_pos.le
        (hraise_pl L zero_le_one hM_pos.le (B := (digitEnv A ta n).prod auxEnv_ph) Env.local_fst)
        (fun W y hy hAt => hat_ph L zero_le_one hM_pos.le (by dsimp only [H_hi]; linarith only [hM_pos, hh_pos, hZ0_pos]) W y hy hAt)
        (fun W y h1 h2 => by
          rw [World.sees_raise hM_pos.le] at h2 ⊢
          have hev_hi := hrs_ph.treeEval L zero_le_one W _ h1; rw [one_mul] at hev_hi
          have hev_lo := hrs_pl.treeEval L zero_le_one (W.shift (-up M)) _ h2; rw [one_mul] at hev_lo
          have hassigns1 := h1.assigns
          have hassigns2 := h2.assigns
          have hsub := TreeEval.sub_has_shift hM_pos.le (by linarith only [hh_pos] : 0 ≤ h + 1)
            (by dsimp only [H_hi]; linarith only [hM_pos, hh_pos, hZ0_pos]) hev_hi hev_lo
          have hdiff_at : W.At (up (M + h))
              (fun i' ω => out_ph (y i' ω).1 - out_pl ((y i' ω).1.1, (y i' ω).2)) :=
            (World.has_tap.mp hsub).2.cool (by simp)
          rw [World.sees_tap, World.shift_at]
          have hadd : up h - (-up M) = up (M + h) := by rw [sub_neg_eq_add, add_comm, up_add]
          rw [hadd, and_iff_right hassigns2]
          simp only [Out_pkt, mul_zero, zero_div, sub_zero, World.sees_finset_sup, World.sees_tap]
          constructor
          · rintro ⟨_, hall⟩
            have hAt_ph : W.At (up (M + h)) (fun i' ω => out_ph (y i' ω).1) := by
              refine World.at_pi.mpr fun w => ?_
              by_cases hw0 : A.rootLen n w = 0
              · have hcard1 : Nat.card (BatchQuot (A.finPlace w) A.q (A.δ_mem w) (A.rootLen n w)) = 1 := by
                  rw [card_batchQuot, hw0, pow_zero]
                have : Subsingleton (BatchQuot (A.finPlace w) A.q (A.δ_mem w) (A.rootLen n w)) :=
                  (Nat.card_eq_one_iff_unique.mp hcard1).1
                exact (W.at_const (up (M + h)) (fun _ => (0 : BatchQuot (A.finPlace w) A.q (A.δ_mem w) (A.rootLen n w)))).congr
                  (.of_forall fun _ => funext fun _ => Subsingleton.elim _ _)
              · have hw_pos : 0 < A.rootLen n w := Nat.pos_of_ne_zero hw0
                let j_last : Fin (A.rootLen n w) := ⟨A.rootLen n w - 1, Nat.sub_lt hw_pos one_pos⟩
                have hAt_last := (((hall w (Finset.mem_univ _)).2 j_last (Finset.mem_univ _))).2
                have hsucc : j_last.val + 1 = A.rootLen n w := Nat.sub_add_cancel hw_pos
                have hcast : ∀ r : BatchQuot (A.finPlace w) A.q (A.δ_mem w) (A.rootLen n w),
                    truncQuot (A.finPlace w) A.q (A.δ_mem w) (Nat.succ_le_of_lt j_last.isLt) r =
                      cast (congrArg (BatchQuot (A.finPlace w) A.q (A.δ_mem w)) hsucc.symm) r := by
                  intro r
                  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
                  have hcast_mk : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (b : BatchRing K A.q A.δ),
                      batchQuotMk (A.finPlace w) A.q (A.δ_mem w) m₁ b =
                        cast (congrArg (BatchQuot (A.finPlace w) A.q (A.δ_mem w)) hm.symm)
                          (batchQuotMk (A.finPlace w) A.q (A.δ_mem w) m₂ b) := by
                    intro m₁ m₂ hm b; subst hm; rfl
                  exact hcast_mk (j_last.val + 1) (A.rootLen n w) hsucc x
                exact (hAt_last.map (fun _ r =>
                  cast (congrArg (BatchQuot (A.finPlace w) A.q (A.δ_mem w)) hsucc) r)).congr
                  (.of_forall fun i' => funext fun ω => by rw [hcast]; simp)
            exact (hAt_ph.sub hdiff_at).congr (.of_forall fun _ => funext fun _ => by
              simp only [Pi.sub_apply]; abel)
          · intro hAt_pl
            have hAt_ph : W.At (up (M + h)) (fun i' ω => out_ph (y i' ω).1) :=
              (hdiff_at.add hAt_pl).congr (.of_forall fun _ => funext fun _ => by
                simp only [Pi.add_apply]; abel)
            refine ⟨hassigns1, fun w _ => ⟨hassigns1, fun j _ => ⟨hassigns1, ?_⟩⟩⟩
            exact hAt_ph.map (fun _ f => truncQuot (A.finPlace w) A.q (A.δ_mem w) (Nat.succ_le_of_lt j.isLt) (f w)))
      have hb2 := hbridge.2
      rw [one_mul, one_mul, mul_one] at hb2
      dsimp only [F_fn]
      rw [hInput0_eq]
      exact hb2
    -- (3) Bridge `ch_pl` (scale `1`) to caller's `ch` (scale `s`) via `ShadowChain.diamond_cost_le₂`!
    have hpl_to_ch :
        ((Read.tap (up h) (fun _ => out_pl) ⊔ ch_pl.read L 1).cost - (ch_pl.read L 1).cost) ≤
          ((rawQuotTap (auxEnv := auxEnv) A ta n L out h ⊔ ch.read L s).cost - (ch.read L s).cost) +
            Asymptotic.const u (ch_pl.err + s * ch.err) := by
      have hiso_symm : (digitEnv A ta n).IsIso (rawLeafEnv A ta n) (rawToDigitEquiv A n).symm := fun I x y => by
        have h0 := rawToDigitEquiv_isIso A ta n I ((rawToDigitEquiv A n).symm x) ((rawToDigitEquiv A n).symm y)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h0
        exact h0.symm
      have hloc_symm : (digitEnv A ta n).Local (rawLeafEnv A ta n) (rawToDigitEquiv A n).symm :=
        fun I x y h' => (hiso_symm I x y).mp h'
      let ch_d := ch.pullback hloc_symm
      let out_d : digitSpace A n × Aux → A.RootQuot n := fun z => rootQuotHom A n (out ((rawToDigitEquiv A n).symm z.1, z.2))
      have hd_le := ShadowChain.diamond_cost_le₂ L zero_le_one hs ch_pl ch_d
        (Read.tap (up h) (fun _ => out_pl)) (Read.tap (up h) (fun _ => out_d))
        (fun W y h1 h2 hR => by
          have hr_d : ch_d.read L s = (ch.read L s).comap (fun _ z => ((rawToDigitEquiv A n).symm z.1, z.2)) :=
            ShadowChain.pullback_read L s _ ch
          rw [hr_d] at h2
          have hloc_d : ((digitEnv A ta n).prod auxEnv).Local ((rawLeafEnv A ta n).prod auxEnv)
              (fun z => ((rawToDigitEquiv A n).symm z.1, z.2)) := fun _ _ _ h' => ⟨hloc_symm h'.1, h'.2⟩
          have h2' := (World.sees_comap (.of_forall fun _ => hloc_d)).mp h2 |>.2
          have hev1 := (hrs_pl.treeEval L zero_le_one W _ h1).mono (by linarith : h ≤ 1 * (h + 1))
          have hev2 := (hts.treeEval (rootQuotHom A n) L hs W _ h2').mono hhH
          have hsub := TreeEval.sub_has hh hev1 hev2
          have hAt_d := (World.sees_tap.mp hR).2
          have hAt_sub := (World.has_tap.mp hsub).2
          exact World.sees_tap.mpr ⟨h1.assigns,
            (hAt_sub.add hAt_d).congr (.of_forall fun _ => funext fun _ => by
              simp only [Pi.add_apply, Pi.sub_apply, out_d]; abel)⟩)
      have herr_d : ch_d.err = ch.err := ShadowChain.pullback_err _ ch
      rw [one_mul, herr_d] at hd_le
      -- Identify `(Read.tap (up h) out_d ⊔ ch_d.read L s).cost - (ch_d.read L s).cost` with caller's!
      let ψ_d : digitSpace A n × Aux ≃ (∀ p : LeafPath (.node l r), (A.leaf n p).α) × Aux :=
        Equiv.prodCongr (rawToDigitEquiv A n).symm (Equiv.refl Aux)
      have hψ_iso : ((digitEnv A ta n).prod auxEnv).IsIso ((rawLeafEnv A ta n).prod auxEnv) ψ_d :=
        fun I x y => ⟨fun h' => ⟨(hiso_symm I x.1 y.1).mp h'.1, h'.2⟩,
          fun h' => ⟨(hiso_symm I x.1 y.1).mpr h'.1, h'.2⟩⟩
      have hψ_loc : ((digitEnv A ta n).prod auxEnv).Local ((rawLeafEnv A ta n).prod auxEnv) ψ_d :=
        fun I x y h' => (hψ_iso I x y).mp h'
      have hcost_top : (Read.tap (up h) (fun _ => out_d) ⊔ ch_d.read L s).cost =
          (rawQuotTap (auxEnv := auxEnv) A ta n L out h ⊔ ch.read L s).cost := by
        have hEq := Read.cost_comap (.of_forall fun _ => hψ_iso)
          (rawQuotTap (auxEnv := auxEnv) A ta n L out h ⊔ ch.read L s)
        rw [Read.comap_sup (.of_forall fun _ => hψ_loc), rawQuotTap,
          Read.comap_tap (.of_forall fun _ => hψ_loc)] at hEq
        have hr_d : ch_d.read L s = (ch.read L s).comap (fun _ => ψ_d) := ShadowChain.pullback_read L s _ ch
        rwa [← hr_d] at hEq
      have hcost_bot : (ch_d.read L s).cost = (ch.read L s).cost := by
        have hr_d : ch_d.read L s = (ch.read L s).comap (fun _ => ψ_d) := ShadowChain.pullback_read L s _ ch
        rw [hr_d, Read.cost_comap (.of_forall fun _ => hψ_iso)]
      rwa [hcost_top, hcost_bot] at hd_le
    -- (4) Combine `hlb_cl`, `hD0_lb`, `hconv_comb`, `hF0_ub`, `hpl_to_ch` and check the real constants!
    have hcl_lb := hlb_cl sat zero_le_one hh (by linarith : h ≤ 1 * (h + 1))
    rw [one_mul] at hcl_lb
    set cap_val : ℝ := h * sec.mass * ((A.q : ℝ) * eK * A.width n)
    set conv_err : ℝ := cap_val * (5 * ((3 : ℝ) ^ (GateTree.node l r).height - 1) * η +
      ((5 : ℝ) ^ (GateTree.node l r).height - 1) * √2 / √(A.q : ℝ))
    have hcl_lb' : Asymptotic.const u (cap_val - conv_err - ch_cl.err) ≤
        (Read.tap (up h) (fun _ => out_cl) ⊔ ch_cl.read L 1).cost - (ch_cl.read L 1).cost := by
      rw [map_sub, map_sub]
      refine le_of_add_le_add_right
        (a := Asymptotic.const u conv_err + Asymptotic.const u ch_cl.err -
          ((Read.tap (up h) (fun _ => out_cl) ⊔ ch_cl.read L 1).cost - (ch_cl.read L 1).cost)) ?_
      have h1 : Asymptotic.const u cap_val - ((Read.tap (up h) (fun _ => out_cl) ⊔ ch_cl.read L 1).cost - (ch_cl.read L 1).cost) ≤
          Asymptotic.const u conv_err + Asymptotic.const u ch_cl.err := by
        rw [← map_add]; exact hcl_lb
      have hl : Asymptotic.const u cap_val - Asymptotic.const u conv_err - Asymptotic.const u ch_cl.err +
            (Asymptotic.const u conv_err + Asymptotic.const u ch_cl.err -
              ((Read.tap (up h) (fun _ => out_cl) ⊔ ch_cl.read L 1).cost - (ch_cl.read L 1).cost)) =
          Asymptotic.const u cap_val - ((Read.tap (up h) (fun _ => out_cl) ⊔ ch_cl.read L 1).cost - (ch_cl.read L 1).cost) := by
        abel
      have hr : (Read.tap (up h) (fun _ => out_cl) ⊔ ch_cl.read L 1).cost - (ch_cl.read L 1).cost +
            (Asymptotic.const u conv_err + Asymptotic.const u ch_cl.err -
              ((Read.tap (up h) (fun _ => out_cl) ⊔ ch_cl.read L 1).cost - (ch_cl.read L 1).cost)) =
          Asymptotic.const u conv_err + Asymptotic.const u ch_cl.err := by abel
      rw [hl, hr]; exact h1
    -- Chain all 5 inequalities together!
    have hchain :
        Asymptotic.const u (cap_val - conv_err - ch_cl.err - (ch_ch.err + ch_cl.err) -
            ((Z₀ / M + Z₀ / (M - Z₀)) * U_bd + 6 * (ch_ph.err + ch_ch.err)) -
            (2 * ch_ph.err + ch_pl.err) - (ch_pl.err + s * ch.err)) ≤
          (rawQuotTap (auxEnv := auxEnv) A ta n L out h ⊔ ch.read L s).cost - (ch.read L s).cost := by
      have hstep1 : Asymptotic.const u (cap_val - conv_err - ch_cl.err) -
            Asymptotic.const u (ch_ch.err + ch_cl.err) ≤ D_fn 0 :=
        (sub_le_sub_right hcl_lb' _).trans hD0_lb
      have hstep2 : Asymptotic.const u (cap_val - conv_err - ch_cl.err) -
            Asymptotic.const u (ch_ch.err + ch_cl.err) -
            Asymptotic.const u ((Z₀ / M + Z₀ / (M - Z₀)) * U_bd + 6 * (ch_ph.err + ch_ch.err)) ≤
          F_fn 0 :=
        (sub_le_sub_right hstep1 _).trans hconv_comb
      have hstep3 : F_fn 0 - Asymptotic.const u (2 * ch_ph.err + ch_pl.err) -
            Asymptotic.const u (ch_pl.err + s * ch.err) ≤
          (rawQuotTap (auxEnv := auxEnv) A ta n L out h ⊔ ch.read L s).cost - (ch.read L s).cost := by
        have ha : F_fn 0 ≤ ((rawQuotTap (auxEnv := auxEnv) A ta n L out h ⊔ ch.read L s).cost - (ch.read L s).cost) +
            Asymptotic.const u (ch_pl.err + s * ch.err) + Asymptotic.const u (2 * ch_ph.err + ch_pl.err) :=
          hF0_ub.trans (add_le_add hpl_to_ch le_rfl)
        exact sub_le_iff_le_add.mpr (sub_le_iff_le_add.mpr ha)
      have htot := (sub_le_sub_right (sub_le_sub_right hstep2 _) _).trans hstep3
      simpa only [map_sub] using htot
    -- Verify the pure real arithmetic inequality!
    have hreal :
        cap_val * (1 - rawSatErr A n η) - s * ch.err ≤
          (cap_val - conv_err - ch_cl.err - (ch_ch.err + ch_cl.err) -
            ((Z₀ / M + Z₀ / (M - Z₀)) * U_bd + 6 * (ch_ph.err + ch_ch.err)) -
            (2 * ch_ph.err + ch_pl.err) - (ch_pl.err + s * ch.err)) + ε := by
      have hZM : Z₀ / M = γ := by dsimp only [M]; field_simp [hZ0_pos.ne', hγ_pos.ne']
      have hMZ_pos : 0 < M - Z₀ := by linarith only [h8Z0_le_M, hZ0_pos]
      have hZM2 : Z₀ / (M - Z₀) ≤ (8 / 7) * γ := by
        rw [div_le_iff₀ hMZ_pos]
        have hM_eq' : M * γ = Z₀ := by dsimp only [M]; field_simp [hγ_pos.ne']
        have : (8 / 7) * γ * (M - Z₀) = (8 / 7) * Z₀ * (1 - γ) := by
          calc (8 / 7) * γ * (M - Z₀) = (8 / 7) * (M * γ) - (8 / 7) * γ * Z₀ := by ring
            _ = (8 / 7) * Z₀ - (8 / 7) * γ * Z₀ := by rw [hM_eq']
            _ = (8 / 7) * Z₀ * (1 - γ) := by ring
        rw [this]
        nlinarith only [hγ_le8, hZ0_pos]
      have hcoef_le : Z₀ / M + Z₀ / (M - Z₀) ≤ (15 / 7) * γ := by linarith only [hZM, hZM2]
      have hcoef_le1 : Z₀ / M + Z₀ / (M - Z₀) ≤ 1 := by linarith only [hcoef_le, hγ_le8]
      have hcoef_nn : 0 ≤ Z₀ / M + Z₀ / (M - Z₀) := by positivity
      have hdk_ge1 : (1 : ℝ) ≤ ((GateTree.node l r).denom : ℝ) * (K_star : ℝ) := by
        exact_mod_cast Nat.mul_pos hd0_pos hK_star_pos
      have hhZ0 : h + Z₀ ≤ 4 * ((GateTree.node l r).denom : ℝ) * (K_star : ℝ) * h := by
        dsimp only [Z₀]; nlinarith only [hdk_ge1, hh_pos]
      have hcap_nn : 0 ≤ cap_val := by positivity
      have hconv_loss :
          (Z₀ / M + Z₀ / (M - Z₀)) * ((h + Z₀) * sec.mass * ((A.q : ℝ) * eK * A.width n)) ≤
          cap_val * (12 * ((GateTree.node l r).denom : ℝ) * (K_star : ℝ) * γ) := by
        have h1 : (h + Z₀) * sec.mass * ((A.q : ℝ) * eK * A.width n) ≤
            (4 * ((GateTree.node l r).denom : ℝ) * (K_star : ℝ)) * cap_val := by
          dsimp only [cap_val]
          have hsw : 0 ≤ sec.mass * ((A.q : ℝ) * eK * A.width n) := mul_nonneg hsec_pos.le hwidth_nn
          have hmul := mul_le_mul_of_nonneg_right hhZ0 hsw
          linarith only [hmul]
        have h2 : (Z₀ / M + Z₀ / (M - Z₀)) * ((h + Z₀) * sec.mass * ((A.q : ℝ) * eK * A.width n)) ≤
            ((15 / 7) * γ) * ((4 * ((GateTree.node l r).denom : ℝ) * (K_star : ℝ)) * cap_val) :=
          mul_le_mul hcoef_le h1 (by positivity) (by positivity)
        have h3 : ((15 / 7) * γ) * ((4 * ((GateTree.node l r).denom : ℝ) * (K_star : ℝ)) * cap_val) ≤
            cap_val * (12 * ((GateTree.node l r).denom : ℝ) * (K_star : ℝ) * γ) := by
          have hpos : 0 ≤ cap_val * (((GateTree.node l r).denom : ℝ) * (K_star : ℝ) * γ) := by positivity
          nlinarith only [hpos]
        exact h2.trans h3
      have herr_ch_bd : (Z₀ / M + Z₀ / (M - Z₀)) * ch_ch.err ≤ ch_ch.err := by
        nlinarith only [hcoef_le1, ch_ch.err_nonneg_of_series L]
      have hU_expand : (Z₀ / M + Z₀ / (M - Z₀)) * U_bd =
          (Z₀ / M + Z₀ / (M - Z₀)) * ((h + Z₀) * sec.mass * ((A.q : ℝ) * eK * A.width n)) +
          (Z₀ / M + Z₀ / (M - Z₀)) * ch_ch.err := by dsimp only [U_bd]; ring
      have hraw_expand : cap_val * (1 - rawSatErr A n η) =
          cap_val - cap_val * (12 * ((GateTree.node l r).denom : ℝ) * (K_star : ℝ) * γ) - conv_err := by
        dsimp only [rawSatErr, conv_err, K_star, γ]; ring
      rw [hraw_expand, hU_expand]
      dsimp only [ε'] at herr_ph herr_ch herr_pl herr_cl
      linarith only [hconv_loss, herr_ch_bd, herr_ph, herr_ch, herr_pl, herr_cl]
    have hreal_a := Asymptotic.const_le (u := u).mpr hreal
    rw [map_add] at hreal_a
    exact hreal_a.trans (add_le_add hchain le_rfl)

/-- **Proposition `prop:C1-raw` (`spectral-main.tex` §7.3 L9361–9370) — Quotient output tap:**
In a raw packet at background scale `s ≥ 0` over any `Segre.Saturated` series `L`, the incremental
cost of tapping the output modulo `Q_w` through `h` (`0 ≤ h ≤ s * H`) equals
`h * sec.mass * (q * eK * w(n))` up to `rawSatErr A n η` and the shadow error `s * ch.err`. -/
theorem prop_C1_raw {ι : Type} {u : Ultrafilter ι} {L : Series u}
    (sat : Segre.Saturated L)
    {t : GateTree} {η : ℝ} {sec : Sector} (A : TreeAlphabet K t D) (ta : TreeAngle t η sec) (n : ℕ)
    {H : ℝ} {Aux : Type} [Finite Aux] [Nonempty Aux] {auxEnv : Env Aux}
    {ch : ShadowChain (rawLeafEnv A ta n) Aux auxEnv}
    {out : (∀ p : LeafPath t, (A.leaf n p).α) × Aux → BatchRing K A.q A.δ}
    (hts : IsTreeShadow (rawLeafEnv A ta n) A.δ ta H (rawLeafVal A n) ch out)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (hhH : h ≤ s * H) :
    Asymptotic.const u (h * sec.mass * ((A.q : ℝ) * eK * A.width n) * (1 - rawSatErr A n η) -
        s * ch.err) ≤
      (rawQuotTap (auxEnv := auxEnv) A ta n L out h ⊔ ch.read L s).cost - (ch.read L s).cost ∧
    (rawQuotTap (auxEnv := auxEnv) A ta n L out h ⊔ ch.read L s).cost - (ch.read L s).cost ≤
      Asymptotic.const u (h * sec.mass * ((A.q : ℝ) * eK * A.width n) + s * ch.err) := by
  refine ⟨prop_C1_raw_lower sat A ta n hts hs hh hhH, ?_⟩
  have hmono : (rawQuotTap (auxEnv := auxEnv) A ta n L out h ⊔ ch.read L s).cost - (ch.read L s).cost ≤
      (rawLitTap (auxEnv := auxEnv) A ta n L out h ⊔ ch.read L s).cost - (ch.read L s).cost :=
    sub_le_sub_right (Read.cost_mono (sup_le_sup_right (rawQuotTap_le_rawLitTap A ta n L out h) _)) _
  exact hmono.trans (prop_C1_raw_upper L A ta n hts hs hh hhH)

/-- **Proposition `prop:C1-raw` (`spectral-main.tex` §7.3 L9368–9369) — Literal output tap:**
The identical two-sided saturation estimate holds for the literal output tap `rawLitTap`. -/
theorem prop_C1_raw_literal {ι : Type} {u : Ultrafilter ι} {L : Series u}
    (sat : Segre.Saturated L)
    {t : GateTree} {η : ℝ} {sec : Sector} (A : TreeAlphabet K t D) (ta : TreeAngle t η sec) (n : ℕ)
    {H : ℝ} {Aux : Type} [Finite Aux] [Nonempty Aux] {auxEnv : Env Aux}
    {ch : ShadowChain (rawLeafEnv A ta n) Aux auxEnv}
    {out : (∀ p : LeafPath t, (A.leaf n p).α) × Aux → BatchRing K A.q A.δ}
    (hts : IsTreeShadow (rawLeafEnv A ta n) A.δ ta H (rawLeafVal A n) ch out)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (hhH : h ≤ s * H) :
    Asymptotic.const u (h * sec.mass * ((A.q : ℝ) * eK * A.width n) * (1 - rawSatErr A n η) -
        s * ch.err) ≤
      (rawLitTap (auxEnv := auxEnv) A ta n L out h ⊔ ch.read L s).cost - (ch.read L s).cost ∧
    (rawLitTap (auxEnv := auxEnv) A ta n L out h ⊔ ch.read L s).cost - (ch.read L s).cost ≤
      Asymptotic.const u (h * sec.mass * ((A.q : ℝ) * eK * A.width n) + s * ch.err) := by
  have hmono : (rawQuotTap (auxEnv := auxEnv) A ta n L out h ⊔ ch.read L s).cost - (ch.read L s).cost ≤
      (rawLitTap (auxEnv := auxEnv) A ta n L out h ⊔ ch.read L s).cost - (ch.read L s).cost :=
    sub_le_sub_right (Read.cost_mono (sup_le_sup_right (rawQuotTap_le_rawLitTap A ta n L out h) _)) _
  exact ⟨(prop_C1_raw_lower sat A ta n hts hs hh hhH).trans hmono,
    prop_C1_raw_upper L A ta n hts hs hh hhH⟩

/-- **System instantiation of `prop:C1-raw` over `WindowPrice.System K`:**
For any pricing system `P : WindowPrice.System K` (under `[Profiles] [Bose] [SegreTheory]`) and
any `ScaledModel v κ` whose test prices agree with `P.C` on pure tap tests (`SameTaps`), both the
quotient output tap and literal output tap satisfy the raw saturation bounds of `prop:C1-raw`. -/
theorem prop_C1_raw_system [OAI.NumberTheory.Beal.Profiles] [OAI.NumberTheory.Beal.Bose]
    [OAI.NumberTheory.Beal.Degree.SegreTheory]
    (P : WindowPrice.System K) {v : FinPlace K} {κ : ℝ} (Z : ScaledModel v κ)
    (hSame : Z.testPrice.SameTaps P.C)
    {t : GateTree} {η : ℝ} {sec : Sector} (A : TreeAlphabet K t D) (ta : TreeAngle t η sec) (n : ℕ)
    {H : ℝ} {Aux : Type} [Finite Aux] [Nonempty Aux] {auxEnv : Env Aux}
    {ch : ShadowChain (rawLeafEnv A ta n) Aux auxEnv}
    {out : (∀ p : LeafPath t, (A.leaf n p).α) × Aux → BatchRing K A.q A.δ}
    (hts : IsTreeShadow (rawLeafEnv A ta n) A.δ ta H (rawLeafVal A n) ch out)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (hhH : h ≤ s * H) :
    (Asymptotic.const Z.U (h * sec.mass * ((A.q : ℝ) * eK * A.width n) * (1 - rawSatErr A n η) -
        s * ch.err) ≤
      (rawQuotTap (auxEnv := auxEnv) A ta n Z.series out h ⊔ ch.read Z.series s).cost -
        (ch.read Z.series s).cost ∧
     (rawQuotTap (auxEnv := auxEnv) A ta n Z.series out h ⊔ ch.read Z.series s).cost -
        (ch.read Z.series s).cost ≤
      Asymptotic.const Z.U (h * sec.mass * ((A.q : ℝ) * eK * A.width n) + s * ch.err)) ∧
    (Asymptotic.const Z.U (h * sec.mass * ((A.q : ℝ) * eK * A.width n) * (1 - rawSatErr A n η) -
        s * ch.err) ≤
      (rawLitTap (auxEnv := auxEnv) A ta n Z.series out h ⊔ ch.read Z.series s).cost -
        (ch.read Z.series s).cost ∧
     (rawLitTap (auxEnv := auxEnv) A ta n Z.series out h ⊔ ch.read Z.series s).cost -
        (ch.read Z.series s).cost ≤
      Asymptotic.const Z.U (h * sec.mass * ((A.q : ℝ) * eK * A.width n) + s * ch.err)) :=
  let hsat := OAI.NumberTheory.Beal.Segre.saturated P Z hSame
  ⟨prop_C1_raw hsat A ta n hts hs hh hhH, prop_C1_raw_literal hsat A ta n hts hs hh hhH⟩

end PropC1Raw

end RawSaturation

end TwoBand.Calibration

