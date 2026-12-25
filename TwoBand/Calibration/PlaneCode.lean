import TwoBand.Calibration.PeriodPackets

/-!
# Finite residue codes for tilted-plane readings

Only the finite image of a typed signal needs to be encoded. Choose a
positive modulus with at least that many residue classes and lift distinct
classes to integral representatives. The encoding is independent of the
plane, the series, the cut and the scaled model.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration
open NumberField Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {X Y Z : Type} [Finite X] [Nonempty X] {A : Env X} {I J : Sector}

/-- Every signal on a nonempty finite alphabet admits a typed integral
representative with exactly the original fibers modulo a positive integer. -/
theorem exists_plane_code (K : Type) [Field K] [NumberField K]
    {g : X → Z} (hg : A.Typed I g) :
    ∃ (m : ℕ) (_ : NeZero m) (f : X → 𝓞 K), A.Typed I f ∧
      ∀ x y, g x = g y ↔ modO m (f x) = modO m (f y) := by
  let m := Nat.card (Set.range g)
  have hm : 0 < m := Nat.card_pos
  let : NeZero m := ⟨hm.ne'⟩
  let := Fintype.ofFinite (Set.range g)
  let := Fintype.ofFinite (ModO K m)
  have hcard : Fintype.card (Set.range g) ≤ Fintype.card (ModO K m) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ModO.card]
    exact Nat.le_self_pow Module.finrank_pos.ne' m
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let f := fun x => ModO.rep (RingOfIntegers.basis K) (e (Set.rangeFactorization g x))
  refine ⟨m, inferInstance, f, ?_, ?_⟩
  · intro x y h
    exact congrArg (fun w => ModO.rep (RingOfIntegers.basis K) (e w))
      (show Set.rangeFactorization g x = Set.rangeFactorization g y from Subtype.ext (hg h))
  · intro x y
    unfold f
    rw [ModO.modO_rep, ModO.modO_rep, e.injective.eq_iff]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- A plane tap depends only on the equivalence relation of its signal. -/
theorem tap_eq_of_fibers {ι : Type} {u : Ultrafilter ι} (L : Series u) (p : Plane)
    {g : X → Z} {h : X → Y} (he : ∀ x y, g x = g y ↔ h x = h y) :
    (Read.tap p (fun _ => g) : Read L (fun _ => A)) = Read.tap p (fun _ => h) := by
  refine Read.ext fun W x _ => ?_
  rw [World.sees_tap, World.sees_tap]
  exact and_congr_right fun _ =>
    ⟨fun hx => hx.of_factors (.of_forall fun _ _ _ => (he _ _).mp),
     fun hx => hx.of_factors (.of_forall fun _ _ _ => (he _ _).mpr)⟩

/-- The window-price test on a nonzero modulus is exactly the finite mask
of the reduced signal at the prescribed height and subsector. -/
theorem test_tap_mask {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} (S : ScaledModel v κ) (hJI : J ≤ I)
    {f : X → 𝓞 K} (hf : A.Typed I f) (m : ℕ) [NeZero m] (d : ℝ) :
    (Test.tap (⟨⟨I, J, hJI⟩, f, hf, m⟩ : Tap K A) d).read S =
      (Probe.mask (I := I) J 0 (up d)).read (fun _ => modO m ∘ f) := by
  rw [Test.read_tap, Tap.read, Read.tapMod_ne_zero]
  rfl

end TwoBand.Calibration
