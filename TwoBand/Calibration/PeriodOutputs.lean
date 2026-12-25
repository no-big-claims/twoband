import TwoBand.Calibration.PeriodShadows
import TwoBand.Calibration.PeriodLiteral

/-!
For any finite family of linear output taps the same digit readings
suffice. Exact observations and modular observations use different
cancellation arguments. The sector cuts and depths may vary by tap.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period
open Real NumberField Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical
open OAI.NumberTheory.Beal.Width

variable {K : Type} [Field K] [NumberField K]
    {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
    {I : Sector} {H : ℝ} {J F : Type} [Fintype J] [Fintype F]

/-- Divide a literal tap by the common multiplier. For finite targets a
Bézout identity in the ring of integers does the cancellation. -/
theorem cancel {c : 𝓞 K} {p n m : ℕ} (hp : 0 < p) (hc : c ∣ (p : 𝓞 K) ^ n)
    (hm : m = 0 ∨ p.Coprime m) {b : Cut} {x : W.Val (fun _ => 𝓞 K)}
    (ht : W.Typed b.I x) (h0 : W.At 0 x)
    (hs : W.HasTapMod b H m (fun i w => c * x i w)) :
    W.HasTapMod b H m x := by
  by_cases h : m = 0
  · subst m
    exact hs.of_mul (ne_zero_of_dvd_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne')) hc)
  let : NeZero m := ⟨h⟩
  have hcop : IsCoprime c (m : 𝓞 K) :=
    ((hm.resolve_left h).cast.pow_left).of_isCoprime_of_dvd_left hc
  obtain ⟨a,d,had⟩ := hcop
  have hm0 : modO m (m : 𝓞 K) = 0 := modO_eq_zero.mpr dvd_rfl
  have ha : modO m (a * c) = 1 := by
    have hh := congrArg (modO m) had
    rw [map_add, map_mul (modO m) d, hm0, mul_zero, add_zero, map_one] at hh
    exact hh
  apply (World.hasTapMod_iff_mod ht h0).mpr
  apply (hs.mul_left a).send_mod.congr
  exact .of_forall fun i => funext fun w => by rw [← mul_assoc, map_mul, ha, one_mul]

structure Request (K J : Type) [Field K] [NumberField K] (I : Sector) where
  cut : Cut
  incl : I ≤ cut.I
  a : J → 𝓞 K
  m : ℕ
  h : ℝ

namespace Request
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

def lin (b : Request K J I) (y : J → 𝓞 K) : 𝓞 K := ∑ j, b.a j * y j

def query (b : Request K J I) {y : X → J → 𝓞 K} (hy : A.Typed I y) : Test K A :=
  Test.tap ⟨b.cut, b.lin ∘ y, (hy.post b.lin).mono b.incl, b.m⟩ b.h

theorem sees {b : Request K J I} {y : X → J → 𝓞 K} {hy : A.Typed I y}
    {v : FinPlace K} {κ : ℝ} {S : ScaledModel v κ} {W : World S.series}
    {x : W.Val (fun _ => X)} :
    W.Sees ((b.query hy).read S) x ↔ W.Assigns (fun _ => A) x ∧
      W.HasTapMod b.cut b.h b.m (fun i w => b.lin (y (x i w))) := by
  rw [query, Test.read_tap, Tap.sees_read]
  rfl

theorem recover (b : Request K J I)
    {c : 𝓞 K} {p n : ℕ} (hp : 0 < p) (hc : c ∣ (p : 𝓞 K) ^ n)
    (hm : b.m = 0 ∨ p.Coprime b.m) (hh : b.h ≤ H)
    {y z : W.Val (fun _ => J → 𝓞 K)}
    (ht : W.Typed I y) (h0 : W.At 0 y)
    (ht' : W.Typed I z) (h0' : W.At 0 z)
    (hd : ∀ j, W.At (up H) (fun i w => z i w j - c * y i w j : W.Val (fun _ => 𝓞 K)))
    (hs : W.HasTapMod b.cut b.h b.m (fun i w => b.lin (z i w))) :
    W.HasTapMod b.cut b.h b.m (fun i w => b.lin (y i w)) := by
  let f (z y : J → 𝓞 K) := b.lin fun j => z j - c * y j
  have hdiff : W.HasTapMod b.cut b.h b.m (fun i w => f (z i w) (y i w)) := by
    refine World.hasTapMod_of_at (((ht'.pair ht).map fun _ a => f a.1 a.2).mono b.incl)
      ((h0'.pair h0).map fun _ a => f a.1 a.2)
      ((World.at_pi.mpr hd).map fun _ => b.lin) ?_
    intro r _
    simpa using hh
  refine cancel hp hc hm ((ht.map fun _ => b.lin).mono b.incl)
    (h0.map fun _ => b.lin) ?_
  apply (hs.sub hdiff).congr
  exact .of_forall fun i => funext fun w => by
    simp only [Pi.sub_apply, f, lin, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

end Request
variable {X U V N : Type} [Finite X] [Nonempty X] [Finite U] [Nonempty U]
    [Finite V] [Nonempty V] [Fintype N] {A : Env X} {E : Env U} {G : Env V}
    {v : FinPlace K} {κ T s s' : ℝ} {S : ScaledModel v κ}

def queries (b : N → Request K J I) {y : X → J → 𝓞 K} (hy : A.Typed I y) : Test K A :=
  ∑ j, (b j).query hy

omit [Finite X] [Nonempty X] in
theorem taps (b : N → Request K J I) {y : X → J → 𝓞 K} (hy : A.Typed I y) :
    (queries b hy).Taps := by
  unfold queries Test.Taps Request.query
  exact (Test.all_sum ..).mpr fun _ _ => Test.all_tap _ _ _

/-- A common multiplier suffices even for simultaneous tests mixing
any number of packets. Neither the number of linear images nor their
coefficients occur in the bound in warm_shadows. -/
theorem sends_queries (R : F → Row K X A)
    {C : ShadowChain A U E} {C' : ShadowChain (A.prod (tags R)) V G}
    {y : X × U → J → 𝓞 K} {z : (X × Digits R) × V → J → 𝓞 K}
    (hy : (A.prod E).Typed I y) (hz : ((A.prod (tags R)).prod G).Typed I z)
    (b : N → Request K J I)
    {c : 𝓞 K} {p n : ℕ} (hp : 0 < p) (hc : c ∣ (p : 𝓞 K) ^ n)
    (hm : ∀ i, (b i).m = 0 ∨ p.Coprime (b i).m) (hh : ∀ i, (b i).h ≤ H)
    (hd : ∀ (W : World S.series) (x : W.Val (fun _ => (X × Digits R) × (U × V))),
      W.Sees (C.read S.series s) (fun i w => ((x i w).1.1,(x i w).2.1)) →
      W.Sees (C'.read S.series s') (fun i w => ((x i w).1,(x i w).2.2)) →
      (∀ l, W.Has (Probe.tap (up T) : Probe S.series (R l).I _)
        (fun i w => (x i w).1.2 l : W.Val (fun _ => (R l).Digit))) →
      ∀ j, W.At (up H) (fun i w =>
        z ((x i w).1,(x i w).2.2) j - c * y ((x i w).1.1,(x i w).2.1) j :
          W.Val (fun _ => 𝓞 K))) :
    Sends R (L := S) C C' s s' T ((queries b hy).read S) ((queries b hz).read S) := by
  intro W x h₁ h₂ hq hdig
  rw [queries, Test.read_sum, World.sees_finset_sup] at hq ⊢
  refine ⟨h₁.assigns, fun j hj => Request.sees.mpr ⟨h₁.assigns,?_⟩⟩
  exact (b j).recover hp hc (hm j) (hh j)
    (h₁.assigns.typed (.of_forall fun _ => hy)) (h₁.assigns.zero.map fun _ => y)
    (h₂.assigns.typed (.of_forall fun _ => hz)) (h₂.assigns.zero.map fun _ => z)
    (hd W x h₁ h₂ hdig) (Request.sees.mp (hq.2 j hj)).2

section Tree
variable (R : F → Row K X A)
    {C : ShadowChain A U E} {C' : ShadowChain (A.prod (tags R)) V G}
    {q : ℕ} [NeZero q] {δ : 𝓞 K} {t : GateTree} {η : ℝ} {ta : TreeAngle t η I}
    {a a' : ℝ}
    {x : LeafPath t → X → BatchRing K q δ}
    {x' : LeafPath t → X × Digits R → BatchRing K q δ}
    {y : X × U → BatchRing K q δ} {z : (X × Digits R) × V → BatchRing K q δ}
    (hy : IsTreeShadow A δ ta a x C y) (hz : IsTreeShadow (A.prod (tags R)) δ ta a' x' C' z)

set_option maxHeartbeats 650000 in
/-- The arithmetic condition on a leaf is just a pointwise identity.
The fresh term can use all digits in the packet. Its depth and the
literal output recovery both follow from the readings. -/
theorem sends_tree
    (hs : 0 ≤ s) (hs' : 0 ≤ s') (hH : 0 ≤ H) (ha : H ≤ s * a) (ha' : H ≤ s' * a')
    (hT : 3 ^ t.height * H ≤ T)
    (c : LeafPath t → 𝓞 K) (hp : ∀ l, c l ∣ (v.resPrime.val : 𝓞 K))
    (noise : LeafPath t → Digits R → BatchRing K q δ)
    (hx : ∀ l w d, x' l (w,d) = BatchRing.scalar (c l) * x l w + noise l d)
    (b : N → Request K (Fin q) I)
    (hm : ∀ i, (b i).m = 0 ∨ v.resPrime.val.Coprime (b i).m) (hh : ∀ i, (b i).h ≤ H) :
    Sends R (L := S) C C' s s' T
      ((queries b (hy.out_typed.post BatchRing.coeff)).read S)
      ((queries b (hz.out_typed.post BatchRing.coeff)).read S) := by
  have hc : (∏ l, c l) ∣ (v.resPrime.val : 𝓞 K) ^ Fintype.card (LeafPath t) := by
    simpa only [Finset.prod_const, Finset.card_univ] using
      Finset.prod_dvd_prod_of_dvd (s := Finset.univ) c (fun _ => (v.resPrime.val : 𝓞 K))
        (fun l _ => hp l)
  refine sends_queries R _ _ b v.resPrime.property.pos hc hm hh ?_
  intro W w h₁ h₂ hd j
  have hall : W.At (up T) (fun i a => (w i a).1.2 : W.Val (fun _ => Digits R)) :=
    World.at_pi.mpr fun l => (World.has_tap.mp (hd l)).2
  have ho := hy.recover_literal hz hs hs' h₁ h₂ hH ha ha' hT
    (fun l => BatchRing.scalar (c l)) (by
      intro l
      apply (hall.map fun _ => noise l).congr
      exact .of_forall fun i => funext fun ω => by
        rw [hx l (w i ω).1.1 (w i ω).1.2,add_sub_cancel_left])
  rw [← map_prod] at ho
  simpa only [Function.comp_apply, BatchRing.sub_coeff, BatchRing.scalar_mul_coeff] using!
    ho.map (fun _ r => r.coeff j)

end Tree

end TwoBand.Calibration.Period
