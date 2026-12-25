import TwoBand.Jets.MultiLayerPack
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
import OAI.NumberTheory.Beal.SectorTap.SweepPrice
import OAI.NumberTheory.Beal.SectorTap
import OAI.NumberTheory.Beal.WindowPrice.CostReduction
import OAI.NumberTheory.Beal.WindowPrice.System
import Mathlib.NumberTheory.NumberField.House

/-!
# Sweep costs on actual readings (§7.5, Lemma C5)

One coordinate is raised at a time. The auxiliary input is independent of the
starting context. All probes on the fresh input are charged at their actual
cost by decoupling. A lattice code of the mixed residual gives the upper bound.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.SweepCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Transcendence.Arith
open NumberField Real Filter World
open scoped BigOperators Classical Topology

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {K : Type} [Field K] [NumberField K]
  {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {A : Env X} {I : Sector} {a b : ℝ}

/-- Literal tap of a fixed observable. -/
abbrev ask {β : Type} (a : ℝ) (f : X → β) : Read L (fun _ => A) :=
  Read.tap (up a) (fun _ => f)

/-- Add an independent multiple of the modulus of the prefix. -/
def mixed (U : X → 𝓞 K) (P : 𝓞 K) (z : Y → 𝓞 K) (w : X × Y) := U w.1 + P * z w.2

section Decoupling
omit [NumberField K]
variable {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]

/-- Joint reading of all credited probes on the fresh factor before raising
its floor. The functions may use the entire fresh input. -/
def fresh (Q : Probe L I G) (φ : ∀ i, 𝓞 K →+ G i) (P : 𝓞 K) (z : Y → 𝓞 K) :
    Read L (fun _ => Env.atom I Y) :=
  Q.read (fun i y => φ i (P * z y))

/-- The decoupling inequality `C₊ ≥ Cᵤ + Cᵣ`. The cost of the floor on the
fresh factor is included on the left and cancels in the upper bound. -/
theorem noisy_lower (S : Read L (fun _ => A)) (U : X → 𝓞 K) (hU : A.Typed I U)
    (P : 𝓞 K) (z : Y → 𝓞 K)
    (Q : Probe L I G) (φ : ∀ i, 𝓞 K →+ G i)
    (hQ : Q ≤ Probe.tap (up b))
    (hs : Q.read (fun i x => φ i (U x)) ≤ S) :
    let floor : Read L (fun _ => Env.atom I Y) := ask a id
    (S ⊔ ask b U).cost + (floor ⊔ fresh Q φ P z).cost ≤
      (S.prod floor ⊔ ask b (mixed U P z)).cost := by
  intro floor
  refine Read.cost_decouple ?_ (ask b id) ?_
  · refine Read.le_iff.mpr fun W x hx => sees_right.mpr ⟨hx.assigns, ?_⟩
    simp only [sees_sup, sees_prod, sees_tap, floor, ask, id_eq] at hx
    obtain ⟨⟨hx, hy⟩, _, hm⟩ := hx
    have hu := (sees_read (.of_forall fun i => hU.post (φ i))).mp (hx.mono hs) |>.2
    have hmix : W.Has Q
        (fun i w => φ i (mixed U P z (x i w))) := by
      apply Has.mono _ hQ
      rw [has_tap]
      have ht := hx.assigns.typed (.of_forall fun _ => hU)
      have ht' := hy.1.typed (.of_forall fun _ => (Env.typed_atom (f := z)))
      exact ⟨(ht.add (ht'.map (fun _ v => P * v))).map (fun i v => φ i v),
        hm.map (fun i v => φ i v)⟩
    rw [sees_sup, fresh, sees_read (.of_forall fun _ => Env.typed_atom)]
    refine ⟨sees_tap.mpr hy, hy.1, ?_⟩
    refine (hmix.sub hu).congr (.of_forall fun i => funext fun w => ?_)
    simp [mixed]
  · refine Read.le_iff.mpr fun W x hx => sees_left.mpr ⟨hx.assigns, ?_⟩
    simp only [sees_sup, sees_prod, sees_tap, sees_right, ask, id_eq] at hx
    obtain ⟨⟨⟨hx, _⟩, _, hm⟩, _, _, hy⟩ := hx
    refine sees_sup.mpr ⟨hx, sees_tap.mpr ⟨hx.assigns, ?_⟩⟩
    refine (hm.sub (hy.map (fun _ y => P * z y))).congr
      (.of_forall fun i => funext fun w => ?_)
    simp [mixed]

end Decoupling

section Projection
variable {Z : Type}

/-- Normalized mixed residual. Given the prefix and earlier observations, its
integer codes recover the mixed signal, without an extra rounding error. -/
def residual (U : X → 𝓞 K) (P : 𝓞 K) (z : Y → 𝓞 K) (label : X → Z)
    (est : (K →+* ℂ) → Z → ℂ) (σ : K →+* ℂ) (w : X × Y) : ℂ :=
  (σ (mixed U P z w) - est σ (label w.1)) / σ P

def code (r : ℂ) : ℤ := ⌊r.re + r.im⌋

private lemma lattice {x : 𝓞 K}
    (h : ∀ σ : K →+* ℂ, |(σ x).re + (σ x).im| < 1) : x = 0 := by
  by_contra hn
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm hn
  have hp := abs_lt.mp (h σ)
  have hm := abs_lt.mp (h ((starRingEnd ℂ).comp σ))
  simp only [RingHom.comp_apply, Complex.conj_re, Complex.conj_im] at hm
  refine (hσ.trans (Complex.norm_le_abs_re_add_abs_im _)).not_gt ?_
  rw [abs_eq_max_neg, abs_eq_max_neg, max_add, add_max, add_max, max_lt_iff, max_lt_iff,
    max_lt_iff]
  exact ⟨⟨hp.2, hm.2⟩, ⟨by linarith, by linarith⟩⟩

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] in
lemma recover_mixed (U : X → 𝓞 K) {P : 𝓞 K} (hP : P ≠ 0) (z : Y → 𝓞 K)
    (label : X → Z) (est : (K →+* ℂ) → Z → ℂ)
    (hprefix : ∀ x x', label x = label x' → P ∣ U x - U x')
    {v w : X × Y} (hl : label v.1 = label w.1)
    (hc : ∀ σ, code (residual U P z label est σ v) = code (residual U P z label est σ w)) :
    mixed U P z v = mixed U P z w := by
  obtain ⟨t, ht⟩ := hprefix _ _ hl
  have hd : mixed U P z v - mixed U P z w = P * (t + (z v.2 - z w.2)) := by
    unfold mixed
    rw [add_sub_add_comm, ht]
    ring
  have hz : t + (z v.2 - z w.2) = 0 := by
    refine lattice fun σ => ?_
    have hσ : σ P ≠ 0 := (map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hP)
    have he : residual U P z label est σ v - residual U P z label est σ w =
        σ (t + (z v.2 - z w.2) : 𝓞 K) := by
      unfold residual
      rw [hl, ← sub_div, sub_sub_sub_cancel_right]
      let f := σ.comp (algebraMap (𝓞 K) K)
      change (f (mixed U P z v) - f (mixed U P z w)) / f P = f _
      rw [← map_sub, hd, map_mul, mul_div_cancel_left₀ _ (show f P ≠ 0 from hσ)]
    rw [← he, Complex.sub_re, Complex.sub_im, sub_add_sub_comm]
    exact Int.abs_sub_lt_one_of_floor_eq_floor (hc σ)
  exact sub_eq_zero.mp (hd.trans (by rw [hz, mul_zero]))

/-- Charge the sum tap using actual second moments, with the arithmetic
prefix and the earlier observations available through the target depth. -/
theorem noisy_upper [Fintype X] [Fintype Y]
    (S : Read L (fun _ => A)) (U : X → 𝓞 K) (hU : A.Typed I U)
    {P : 𝓞 K} (hP : P ≠ 0) (z : Y → 𝓞 K) (hab : a ≤ b)
    (label : X → Z) (hl : A.Typed I label) (est : (K →+* ℂ) → Z → ℂ)
    (hprefix : ∀ x x', label x = label x' → P ∣ U x - U x')
    (hstart : ask a U ≤ S) (hlabel : ask b label ≤ S)
    (s : (K →+* ℂ) → ℝ) (hs : ∀ σ, 0 ≤ s σ)
    (hm : ∀ σ, (𝔼 w, ‖residual U P z label est σ w‖ ^ 2) ≤ exp (s σ) ^ 2) :
    let floor : Read L (fun _ => Env.atom I Y) := ask a id
    (S.prod floor ⊔ ask b (mixed U P z)).cost ≤
      S.cost + floor.cost + Asymptotic.const u (I.mass * (b - a) * ∑ σ, (s σ + 7)) := by
  intro floor
  let C := A.prod (Env.atom I Y)
  let r := residual U P z label est
  let T (t : ℝ) (σ : K →+* ℂ) : Read L (fun _ => C) := ask t (fun w => code (r σ w))
  have hr (σ : K →+* ℂ) : C.Typed I (r σ) := by
    intro w w' he
    have hy : w.2 = w'.2 := he.2 le_rfl
    simp only [r, residual, mixed, hU he.1, hl he.1, hy]
  have hb : (Finset.univ.sup (T b)).Bound (Finset.univ.sup (T a))
      (Asymptotic.const u (I.mass * (b - a) * ∑ σ, (s σ + 7))) := by
    rw [Finset.mul_sum, map_sum]
    exact Read.bound_finset_sup fun σ _ => SectorTap.tap_floor_bound L hab (hs σ) _ (hr σ) (hm σ)
  have hbase : Finset.univ.sup (T a) ≤ S.prod floor := by
    refine Finset.sup_le fun σ _ => Read.le_iff.mpr fun W x hx =>
      sees_tap.mpr ⟨hx.assigns, ?_⟩
    obtain ⟨hleft, hright⟩ := sees_prod.mp hx
    have hu := (sees_tap.mp (hleft.mono hstart)).2
    have hh := (sees_tap.mp (hleft.mono hlabel)).2.cool
      (b := up a) (fun _ => by simpa using hab)
    have hz := (sees_tap.mp hright).2
    refine ((hu.pair hh).pair hz).of_factors (.of_forall fun i w v he => ?_)
    obtain ⟨⟨he₁, he₂⟩, he₃⟩ := (Prod.mk.inj he).imp_left Prod.mk.inj
    simp only [id_eq] at he₃
    simp only [r, residual, mixed, he₁, he₂, he₃]
  have htop : ask b (mixed U P z) ≤ S.prod floor ⊔ Finset.univ.sup (T b) := by
    refine Read.le_iff.mpr fun W x hx => sees_tap.mpr ⟨hx.assigns, ?_⟩
    obtain ⟨hprior, hcodes⟩ := sees_sup.mp hx
    have hlab := (sees_tap.mp ((sees_prod.mp hprior).1.mono hlabel)).2
    have hc : W.At (up b) (fun i w σ => code (r σ (x i w))) :=
      at_pi.mpr fun σ => (sees_tap.mp ((sees_finset_sup.mp hcodes).2 σ
        (Finset.mem_univ _))).2
    refine (hlab.pair hc).of_factors (.of_forall fun i w v he => ?_)
    exact recover_mixed U hP z label est hprefix (Prod.mk.inj he).1
      (fun σ => congrFun (Prod.mk.inj he).2 σ)
  refine (Read.cost_mono (sup_le le_sup_left htop)).trans ?_
  have h := (hb.sup_left (S.prod floor)).cost
  rw [sup_eq_left.mpr hbase, Read.prod_cost] at h
  exact h

end Projection

section Step

variable {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
  {Z : Type} [Fintype X] [Fintype Y]

/-- One step of the sweep, with the full cost of all supplied probes
above the starting floor subtracted from the lattice entropy bound. -/
theorem coordinate (S : Read L (fun _ => A)) (U : X → 𝓞 K) (hU : A.Typed I U)
    {P : 𝓞 K} (hP : P ≠ 0) (z : Y → 𝓞 K) (ha : 0 ≤ a) (hab : a ≤ b)
    (label : X → Z) (hl : A.Typed I label) (est : (K →+* ℂ) → Z → ℂ)
    (hprefix : ∀ x x', label x = label x' → P ∣ U x - U x')
    (hstart : ask a U ≤ S) (hlabel : ask b label ≤ S)
    (s : (K →+* ℂ) → ℝ) (hs : ∀ σ, 0 ≤ s σ)
    (hm : ∀ σ, (𝔼 w, ‖residual U P z label est σ w‖ ^ 2) ≤ exp (s σ) ^ 2)
    (Q : BProbe L I G) (φ : ∀ i, 𝓞 K →+ G i)
    (hQ : Q.Ceil b) (hread : Q.raw.read (fun i x => φ i (U x)) ≤ S) :
    (S ⊔ ask b U).cost + ((Q.cool a).read (fun i y => φ i (P * z y))).cost ≤
      S.cost + Asymptotic.const u (I.mass * (b - a) * ∑ σ, (s σ + 7)) := by
  let floor : Read L (fun _ => Env.atom I Y) := ask a id
  have h := (noisy_lower S U hU P z Q.raw φ hQ hread (a := a)).trans
    (noisy_upper S U hU hP z hab label hl est hprefix hstart hlabel s hs hm)
  have he : (floor ⊔ fresh Q.raw φ P z).cost =
      ((Q.cool a).read (fun i y => φ i (P * z y))).cost + floor.cost := by
    rw [← Read.cost_raise _ ha, BProbe.raise_cool _ _ ha]
    rfl
  change (S ⊔ ask b U).cost + (floor ⊔ fresh Q.raw φ P z).cost ≤ S.cost + floor.cost + _ at h
  rw [he, ← add_assoc, add_right_comm S.cost] at h
  exact le_of_add_le_add_right h

end Step

section Split
variable {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
  {F : Type} [AddCommGroup F] [Finite F]

private lemma atom_prod (I : Sector) (Y F : Type) :
    Env.atom I (Y × F) = (Env.atom I Y).prod (Env.atom I F) := by
  apply Env.ext
  intro J x y
  simp only [Env.prod_rel, Env.atom_rel, Prod.ext_iff, forall_and]

/-- Joint probe on the calibration tile and the auxiliary reductions. -/
def combined (φ : ∀ i, 𝓞 K →+ G i) (ψ : 𝓞 K →+ F) :=
  fun i => (φ i).prod ψ

private lemma combined_ceil (Q : BProbe L I G) (B : BProbe L I (fun _ => F))
    (hQ : Q.Ceil b) (hB : B.Ceil b) :
    Q.raw.prod B.raw ≤ Probe.tap (up b) := by
  refine Probe.le_iff.mpr fun W x hx => has_prod.mpr ?_
  obtain ⟨ht, ha⟩ := has_tap.mp hx
  exact ⟨Has.mono (has_tap.mpr ⟨ht.map (fun _ => Prod.fst), ha.map (fun _ => Prod.fst)⟩) hQ,
    Has.mono (has_tap.mpr ⟨ht.map (fun _ => Prod.snd), ha.map (fun _ => Prod.snd)⟩) hB⟩

omit [NumberField K] in
/-- Additional reductions may change the full lift of the first tile.
Read the auxiliary label at full depth only for decoupling; this incurs
no charge in the lower bound. -/
lemma split_credit (Q : BProbe L I G) (B : BProbe L I (fun _ => F))
    (hQ : Q.Ceil b) (ha : 0 ≤ a)
    (φ : ∀ i, 𝓞 K →+ G i) (ψ : 𝓞 K →+ F) (P : 𝓞 K)
    (z : Y → 𝓞 K) (z' : F → 𝓞 K) (hz : ∀ y t, ψ (P * (z y + z' t)) = t) :
    let floor : Read L (fun _ => Env.atom I (Y × F)) := ask a id
    ((Q.cool a).read (fun i y => φ i (P * z y))).cost +
      ((B.cool a).read (fun _ => id)).cost + floor.cost ≤
      (floor ⊔ fresh (Q.raw.prod B.raw) (combined φ ψ) P (fun t => z t.1 + z' t.2)).cost := by
  dsimp only [fresh, ask]
  rw [atom_prod, Read.cost_tap_id_prod, add_add_add_comm,
    ← Read.cost_raise _ ha, ← Read.cost_raise _ ha,
    BProbe.raise_cool _ _ ha, BProbe.raise_cool _ _ ha]
  have ht (i : ι) : ((Env.atom I Y).prod (Env.atom I F)).Typed I
      (fun t => combined φ ψ i (P * (z t.1 + z' t.2))) := by
    rw [← atom_prod]
    exact Env.typed_atom
  refine Read.cost_decouple ?_ (ask b id) ?_
  · refine Read.le_iff.mpr fun W x hx => sees_right.mpr ⟨hx.assigns, ?_⟩
    rw [sees_sup, sees_tap, sees_read (.of_forall ht), has_prod] at hx
    have hy := (assigns_prod.mp hx.1.1).2
    rw [sees_sup, sees_tap, BProbe.read, sees_read (.of_forall fun _ => Env.typed_atom)]
    exact ⟨⟨hy, hx.1.2.map (fun _ => Prod.snd)⟩, hy,
      hx.2.2.2.congr (.of_forall fun i => funext fun _ => hz _ _)⟩
  · refine Read.le_iff.mpr fun W x hx => sees_left.mpr ⟨hx.assigns, ?_⟩
    simp only [sees_sup, sees_tap, sees_read (.of_forall ht), has_prod, sees_right,
      ask, id_eq] at hx
    have hy := (assigns_prod.mp hx.1.1.1).1
    rw [sees_sup, sees_tap, BProbe.read, sees_read (.of_forall fun _ => Env.typed_atom)]
    refine ⟨⟨hy, hx.1.1.2.map (fun _ => Prod.fst)⟩, hy, ?_⟩
    have hw := (assigns_prod.mp hx.1.1.1).2
    have haux : W.Has Q.raw (fun i w => φ i (P * z' (x i w).2)) := by
      exact Has.mono (has_tap.mpr ⟨hw.typed (f := fun i t => φ i (P * z' t)) (.of_forall fun _ => Env.typed_atom),
        hx.2.2.2.map (fun i t => φ i (P * z' t))⟩) hQ
    refine (hx.1.2.2.1.sub haux).congr (.of_forall fun i => funext fun w => ?_)
    simp [combined, mul_add]

end Split

section WithAux
variable {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
  {F : Type} [AddCommGroup F] [Fintype F] {Z : Type} [Fintype X] [Fintype Y]

/-- Joint coordinate bound. A single residual code pays for both the
prime-power jet tile and the extra, possibly unequal-depth residue taps. -/
theorem coordinate_aux (S : Read L (fun _ => A)) (U : X → 𝓞 K) (hU : A.Typed I U)
    {P : 𝓞 K} (hP : P ≠ 0) (z : Y → 𝓞 K) (z' : F → 𝓞 K) (ha : 0 ≤ a) (hab : a ≤ b)
    (label : X → Z) (hl : A.Typed I label) (est : (K →+* ℂ) → Z → ℂ)
    (hprefix : ∀ x x', label x = label x' → P ∣ U x - U x')
    (hstart : ask a U ≤ S) (hlabel : ask b label ≤ S)
    (s : (K →+* ℂ) → ℝ) (hs : ∀ σ, 0 ≤ s σ)
    (hm : ∀ σ, (𝔼 w, ‖residual U P (fun t : Y × F => z t.1 + z' t.2) label est σ w‖ ^ 2)
      ≤ exp (s σ) ^ 2)
    (Q : BProbe L I G) (B : BProbe L I (fun _ => F))
    (φ : ∀ i, 𝓞 K →+ G i) (ψ : 𝓞 K →+ F)
    (hz : ∀ y t, ψ (P * (z y + z' t)) = t)
    (hQ : Q.Ceil b) (hB : B.Ceil b)
    (hread : (Q.raw.prod B.raw).read (fun i x => combined φ ψ i (U x)) ≤ S) :
    (S ⊔ ask b U).cost + (((Q.cool a).read (fun i y => φ i (P * z y))).cost +
      Asymptotic.const u (I.mass * (B.cool a).cap)) ≤
      S.cost + Asymptotic.const u (I.mass * (b - a) * ∑ σ, (s σ + 7)) := by
  let f (t : Y × F) := z t.1 + z' t.2
  have h := (noisy_lower S U hU P f _ _ (combined_ceil Q B hQ hB) hread (a := a)).trans
    (noisy_upper S U hU hP f hab label hl est hprefix hstart hlabel s hs hm)
  have hc := split_credit Q B hQ ha φ ψ P z z' hz
  dsimp only at hc
  rw [BProbe.cost_read_id, BProbe.scale_apply] at hc
  have hh := (add_le_add (le_refl ((S ⊔ ask b U).cost)) hc).trans h
  rw [← add_assoc, add_right_comm S.cost] at hh
  exact le_of_add_le_add_right hh

end WithAux

section Tile
open OAI.NumberTheory.Beal.Jets

/-- Independent fresh digits at the calibration prime. The frame precision
may exceed the number of digits; the lift in the probe uses full precision. -/
structure Tile (L : Series u) (I : Sector) (K : Type) [Field K] [NumberField K] where
  p : Nat.Primes
  budget : Budget p
  prism : Prism p K
  frame : Frame L prism budget
  m : ℕ
  j : ℕ
  shifts : m ≤ budget.shifts
  precision : j ≤ budget.n
  strip : Strip budget
  simple : strip.Simple
  probe : BProbe L I frame.X
  within : probe ≤ frame.block I m j strip

namespace Tile
variable (D : Tile L I K)

/-- Letters of the fresh factor. -/
abbrev Digits := ModO K (D.p.val ^ D.j)

/-- The probe acts on a lift to the full frame precision. -/
abbrev measured := D.probe.pull D.frame.lit

abbrev reduce := (modO (K := K) (D.p.val ^ D.budget.n)).toAddMonoidHom

def supply (U : X → 𝓞 K) : Read L (fun _ => A) :=
  D.measured.raw.read (fun _ x => D.reduce (U x))

/-- Exact evaluation of the fresh cost at the starting floor. -/
lemma credit (P : 𝓞 K) (z : D.Digits → 𝓞 K)
    (hz : ∀ y, modO _ (P * z y) = y) (a : ℝ) :
    ((D.measured.cool a).read (fun _ y => D.reduce (P * z y))).cost =
      Asymptotic.const u (I.mass * (D.probe.cool a).cap) := by
  rw [measured, BProbe.cool_pull]
  exact TwoBand.Jets.cost_tile' D.frame I D.shifts D.precision
    (fun y => P * z y) hz D.simple ((D.probe.cool_le a).trans D.within)

end Tile

/-- Per-coordinate data in Lemma C5. Supply of the label and of the
listed probe is verified against the actual prior, separately below. -/
structure Step (L : Series u) {X : Type} [Fintype X] (A : Env X) (I : Sector)
    (U : X → 𝓞 K) (b : ℝ) where
  D : Tile L I K
  ceil : D.probe.Ceil b
  P : 𝓞 K
  nz : P ≠ 0
  z : D.Digits → 𝓞 K
  lift : ∀ y, modO _ (P * z y) = y
  F : Type
  [grp : AddCommGroup F]
  [fin : Fintype F]
  aux : BProbe L I (fun _ => F)
  auxCeil : aux.Ceil b
  reduce : 𝓞 K →+ F
  plus : F → 𝓞 K
  auxLift : ∀ y t, reduce (P * (z y + plus t)) = t
  Z : Type
  label : X → Z
  typed : A.Typed I label
  congr : ∀ x x', label x = label x' → P ∣ U x - U x'
  est : (K →+* ℂ) → Z → ℂ
  s : (K →+* ℂ) → ℝ
  nonneg : ∀ σ, 0 ≤ s σ
  moment : let _ := Fintype.ofFinite D.Digits
           ∀ σ, (𝔼 w, ‖residual U P (fun t : D.Digits × F => z t.1 + plus t.2) label est σ w‖ ^ 2)
             ≤ exp (s σ) ^ 2

attribute [instance] Step.grp Step.fin

namespace Step
variable [Fintype X] {U : X → 𝓞 K} (D : Step L A I U b)

def need : Read L (fun _ => A) := ask b D.label ⊔
  (D.D.measured.raw.prod D.aux.raw).read (fun i x => combined (fun _ => D.D.reduce) D.reduce i (U x))

def price (a : ℝ) : ℝ :=
  (b - a) * (∑ σ, (D.s σ + 7)) - ((D.D.probe.cool a).cap + (D.aux.cool a).cap)

theorem cost (S : Read L (fun _ => A)) (hU : A.Typed I U)
    (ha : 0 ≤ a) (hab : a ≤ b) (hstart : ask a U ≤ S) (hneed : D.need ≤ S) :
    (S ⊔ ask b U).cost ≤ S.cost + Asymptotic.const u (I.mass * D.price a) := by
  let _ := Fintype.ofFinite D.D.Digits
  have hh := coordinate_aux S U hU D.nz D.z D.plus ha hab D.label D.typed D.est D.congr
    hstart (le_sup_left.trans hneed) D.s D.nonneg D.moment D.D.measured D.aux
    (fun _ => D.D.reduce) D.reduce D.auxLift (D.ceil.pull (ha.trans hab) _) D.auxCeil
    (le_sup_right.trans hneed)
  rw [D.D.credit D.P D.z D.lift] at hh
  rw [price, mul_sub, mul_add, ← mul_assoc, map_sub, map_add, ← add_sub_assoc, le_sub_iff_add_le]
  exact hh

end Step

end Tile

section Ordered
variable {J : Type} [Fintype J] [LinearOrder J]

/-- An ordered family of raised taps telescopes over the common prior. -/
theorem telescope (R : Read L (fun _ => A)) (T : J → Read L (fun _ => A)) (d : J → ℝ)
    (h : ∀ j, let S := R ⊔ (Finset.univ.filter fun i => i < j).sup T
      (S ⊔ T j).cost ≤ S.cost + Asymptotic.const u (d j)) :
    (R ⊔ Finset.univ.sup T).cost ≤ R.cost + Asymptotic.const u (∑ j, d j) := by
  suffices hh : ∀ s : Finset J, (∀ j ∈ s, ∀ i, i < j → i ∈ s) →
      (R ⊔ s.sup T).cost ≤ R.cost + Asymptotic.const u (∑ j ∈ s, d j) from
    hh _ (fun _ _ i _ => Finset.mem_univ i)
  intro s
  induction s using Finset.induction_on_max with
  | empty => intro _; simp
  | insert j s hmax ih =>
    intro hdown
    have hj : j ∉ s := fun hj => lt_irrefl j (hmax _ hj)
    have he : (Finset.univ.filter fun i => i < j) = s := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hi => (Finset.mem_insert.mp (hdown j (Finset.mem_insert_self ..) i hi)).resolve_left
        hi.ne, hmax i⟩
    have hs := ih (fun i hi l hl => by
      rw [← he]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.trans (hmax _ hi)⟩)
    have ht := h j
    rw [he] at ht
    rw [Finset.sup_insert, sup_comm (T j), ← sup_assoc, Finset.sum_insert hj,
      add_comm (d j), map_add, ← add_assoc]
    exact ht.trans (add_le_add hs le_rfl)

def taps (L : Series u) (A : Env X) (U : J → X → 𝓞 K) (h : J → ℝ) :
    Read L (fun _ => A) := Finset.univ.sup fun j => ask (h j) (U j)

def before (R : Read L (fun _ => A)) (U : J → X → 𝓞 K) (d t : J → ℝ) (j : J) :
    Read L (fun _ => A) :=
  (R ⊔ taps L A U d) ⊔ (Finset.univ.filter fun i => i < j).sup fun i => ask (t i) (U i)

omit [NumberField K] [LinearOrder J] in
lemma taps_mono (L : Series u) (A : Env X) (U : J → X → 𝓞 K)
    {d t : J → ℝ} (h : ∀ j, d j ≤ t j) :
    taps L A U d ≤ taps L A U t := by
  refine Finset.sup_le fun j hj => le_trans ?_
    (Finset.le_sup (f := fun i => ask (t i) (U i)) hj)
  refine Read.le_iff.mpr fun W x hx => sees_tap.mpr ⟨hx.assigns, ?_⟩
  exact (sees_tap.mp hx).2.cool (fun _ => by simpa using h j)

variable [Fintype X]

/-- Positive-scale sweep for an arbitrary starting context, including extra
readings in the limit system. The order can include the batch coordinate
as a secondary key. Each deduction is the capacity above the row's floor. -/
theorem sweep (R : Read L (fun _ => A)) (U : J → X → 𝓞 K) (hU : ∀ j, A.Typed I (U j))
    (d t : J → ℝ) (hd : ∀ j, 0 ≤ d j) (ht : ∀ j, d j ≤ t j)
    (D : ∀ j, Step L A I (U j) (t j))
    (hs : ∀ j, (D j).need ≤ before R U d t j) :
    (R ⊔ taps L A U t).cost ≤ (R ⊔ taps L A U d).cost +
      Asymptotic.const u (I.mass * ∑ j, (D j).price (d j)) := by
  have hh := telescope (R ⊔ taps L A U d) (fun j => ask (t j) (U j))
    (fun j => I.mass * (D j).price (d j)) fun j =>
      (D j).cost (before R U d t j) (hU j) (hd j) (ht j)
        (((Finset.le_sup (f := fun i => ask (d i) (U i))
          (Finset.mem_univ j)).trans le_sup_right).trans le_sup_left) (hs j)
  change ((R ⊔ taps L A U d) ⊔ taps L A U t).cost ≤ _ at hh
  rw [sup_assoc, sup_eq_right.mpr (taps_mono _ _ _ ht), ← Finset.mul_sum] at hh
  exact hh

end Ordered

section Prices
variable {J : Type} [Fintype J] [LinearOrder J]
  {v : FinPlace K} {κ : ℝ} [Fintype X]

/-- Fixed full-sector tensor test above its prior. -/
def test (R : Test K A) (U : J → X → 𝓞 K) (hU : ∀ j, A.Typed I (U j))
    (d : J → ℝ) : Test K A :=
  R + ∑ j, Test.tap (⟨.full I, U j, hU j, 0⟩ : Tap K A) (d j)

omit [NumberField K] [Finite X] [Nonempty X] [Fintype X] [LinearOrder J] in
lemma pure (R : Test K A) (hR : R.Pure) (U : J → X → 𝓞 K)
    (hU : ∀ j, A.Typed I (U j)) (d : J → ℝ) : (test R U hU d).Pure := by
  rw [test, Test.Pure, Test.all_add, Test.all_sum]
  exact ⟨hR, fun _ _ => Test.all_tap _ _ _⟩

omit [Fintype X] [LinearOrder J] in
lemma read_test (Z : ScaledModel v κ) (R : Test K A) (U : J → X → 𝓞 K)
    (hU : ∀ j, A.Typed I (U j)) (d : J → ℝ) :
    (test R U hU d).read Z = R.read Z ⊔ taps Z.series A U d := by
  rw [test, Test.read_add, Test.read_sum]
  unfold taps
  congr 1
  apply congrArg (Finset.univ.sup)
  funext j
  rw [Test.read_tap, Tap.read, Read.tapMod_eq_tap (c := .full I) (hU j)]

/-- The arithmetic inequalities needed at a single coordinate: the
log-length budget and the capacity of the supplied layers. The common
filler and pivot term `base` cancels, leaving the extra credit `extra`. -/
def Budgeted {U : X → 𝓞 K} (D : Step L A I U b) (a price slack extra : ℝ) : Prop :=
  ∃ base : ℝ, (∑ σ, (D.s σ + 7)) ≤ price + slack + base ∧
    (b - a) * base + extra ≤ (D.D.probe.cool a).cap + (D.aux.cool a).cap

omit [LinearOrder J] [Finite X] [Nonempty X] in
lemma Budgeted.le {U : X → 𝓞 K} {D : Step L A I U b} {price slack extra : ℝ}
    (h : Budgeted D a price slack extra) (hab : a ≤ b) :
    D.price a ≤ (b - a) * (price + slack) - extra := by
  obtain ⟨base, hs, hc⟩ := h
  unfold Step.price
  linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hab), hc]

/-- Direct sweep on a positive-scale laboratory. The prior can include
extra readings depending on this laboratory. -/
theorem sweep_bound (R : Read L (fun _ => A)) (U : J → X → 𝓞 K)
    (hU : ∀ j, A.Typed I (U j)) (d t : J → ℝ) (hd : ∀ j, 0 ≤ d j) (ht : ∀ j, d j ≤ t j)
    (price extra : J → ℝ) (slack : ℝ) (D : ∀ j, Step L A I (U j) (t j))
    (hs : ∀ j, (D j).need ≤ before R U d t j)
    (hb : ∀ j, Budgeted (D j) (d j) (price j) slack (extra j)) :
    (R ⊔ taps L A U t).cost ≤ (R ⊔ taps L A U d).cost +
      Asymptotic.const u (I.mass * ∑ j, ((t j - d j) * (price j + slack) - extra j)) := by
  refine (sweep R U hU d t hd ht D hs).trans (add_le_add le_rfl ?_)
  rw [Asymptotic.const_le]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    (hb j).le (ht j)) I.mass_pos.le

/-- The tests are fixed before the laboratory is chosen. Only the auxiliary
readings and their finite certificates are allowed to depend on it. -/
def Supplies (R : Test K A) (I : Sector) (U : J → X → 𝓞 K)
    (d t price : J → ℝ) (slack : ℝ) (Z : ScaledModel v κ) : Prop :=
  ∃ D : ∀ j, Step Z.series A I (U j) (t j),
    (∀ j, (D j).need ≤ before (R.read Z) U d t j) ∧
    ∀ j, Budgeted (D j) (d j) (price j) slack 0

/-- Finite-scale C5 with only markers and taps in the prior. -/
theorem warm [Profiles] (P : WindowPrice.System K) (v : FinPlace K) (hk : 0 < κ)
    (R : Test K A) (U : J → X → 𝓞 K) (hU : ∀ j, A.Typed I (U j))
    (d t : J → ℝ) (hd : ∀ j, 0 ≤ d j) (ht : ∀ j, d j ≤ t j)
    (price : J → ℝ) (slack : ℝ)
    (hs : ∀ Z : ScaledModel v κ, Supplies R I U d t price slack Z) :
    (P.W v κ).cost (test R U hU t) ≤ (P.W v κ).cost (test R U hU d) +
      I.mass * ∑ j, (t j - d j) * (price j + slack) := by
  transfer_price P.W_transfer v hk
  intro Z
  obtain ⟨D, hs, hb⟩ := hs Z
  rw [← Asymptotic.const_le (u := Z.U), map_add, Z.const_testPrice, Z.const_testPrice,
    read_test, read_test]
  simpa only [sub_zero] using sweep_bound (R.read Z) U hU d t hd ht price (fun _ => 0)
    slack D hs hb

/-- Thermal passage with the tests fixed and auxiliary data allowed to vary
with both the laboratory and the positive scale. No uniform fee limit is needed. -/
theorem cold [Profiles] (P : WindowPrice.System K) (v : FinPlace K)
    (R : Test K A) (hR : R.Pure) (U : J → X → 𝓞 K) (hU : ∀ j, A.Typed I (U j))
    (d t : J → ℝ) (hd : ∀ j, 0 ≤ d j) (ht : ∀ j, d j ≤ t j)
    (price : J → ℝ) (slack : ℝ)
    (hs : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ Z : ScaledModel v κ, Supplies R I U d t price slack Z) :
    P.C.cost (test R U hU t) - P.C.cost (test R U hU d) ≤
      I.mass * ∑ j, (t j - d j) * (price j + slack) := by
  apply sub_nonpos.mp
  have hl : Tendsto (fun κ : ℝ => κ * ((test R U hU t).fee / v.place.weight))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      (a := 0) (s := Set.Ioi (0 : ℝ))
      ((tendsto_id (α := ℝ)).mul_const ((test R U hU t).fee / v.place.weight))
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin, hs] with κ hk hκ
  have hk' : 0 < κ := hk
  linarith only [P.pf_single v hk' (pure R hR U hU t), P.dom v hk' (pure R hR U hU d),
    warm P v hk' R U hU d t hd ht price slack hκ]

end Prices

end TwoBand.Calibration.SweepCost
