import TwoBand.Calibration.PlaneCode
import TwoBand.Calibration.PeriodPackets

/-!
# Module-valued linear output taps

The observation is a linear map into an arbitrary module over the ring of
integers. On a finite alphabet its image can be sent by one positive-modulus
test. The test reproduces the full-sector reading in every scaled model.
Cancellation is a separate property of the output module.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period
open NumberField Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Transcendence.Arith
open scoped Classical

structure Output (K J : Type) [Field K] [NumberField K] where
  Y : Type
  [group : AddCommGroup Y]
  [moduleY : Module (𝓞 K) Y]
  f : (J → 𝓞 K) →ₗ[𝓞 K] Y
  h : ℝ

attribute [instance] Output.group Output.moduleY

variable {K J : Type} [Field K] [NumberField K]

namespace Output

def Good (o : Output K J) (p : ℕ) : Prop :=
  Function.Injective (fun y : o.Y => (p : 𝓞 K) • y)

/-- Every divisor of a power of an injective scalar acts injectively. -/
theorem cancel (o : Output K J) {p n : ℕ} {c : 𝓞 K} (hg : o.Good p)
    (hc : c ∣ (p : 𝓞 K)^n) : Function.Injective (fun y : o.Y => c • y) := by
  have hn : Function.Injective (fun y : o.Y => (p : 𝓞 K)^n • y) := by
    clear hc
    induction n with
    | zero => intro x y he; simpa using he
    | succ n ih =>
      intro x y he
      simp only [pow_succ, mul_smul] at he
      exact hg (ih he)
  obtain ⟨d,hd⟩ := hc
  intro x y he
  apply hn
  change c • x = c • y at he
  simp only [hd, mul_comm c d, mul_smul, he]

/-- Literal integral outputs allow cancellation of any positive integer. -/
def literal (f : (J → 𝓞 K) →ₗ[𝓞 K] 𝓞 K) (h : ℝ) : Output K J :=
  ⟨𝓞 K,f,h⟩

theorem literal_good (f : (J → 𝓞 K) →ₗ[𝓞 K] 𝓞 K) (h : ℝ) {p : ℕ} (hp : 0 < p) :
    (literal f h).Good p := by
  change Function.Injective (fun y : 𝓞 K => (p : 𝓞 K) * y)
  intro x y hxy
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne' : (p : 𝓞 K) ≠ 0) hxy

/-- On a finite output module, coprimality with its cardinality suffices. -/
theorem good_of_coprime (o : Output K J) {p : ℕ} (hp : p.Coprime (Nat.card o.Y)) :
    o.Good p := by
  intro x y hxy
  apply hp.symm.nsmul_right_bijective.injective
  simpa only [Nat.cast_smul_eq_nsmul] using hxy

variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}

theorem exists_test (o : Output K J) {y : X → J → 𝓞 K} (hy : A.Typed I y) :
    ∃ t : Test K A, t.Taps ∧ ∀ {v : FinPlace K} {κ : ℝ} (S : ScaledModel v κ),
      t.read S = Read.tap (up o.h) (fun _ x => o.f (y x)) := by
  obtain ⟨m,hm,f,hf,he⟩ := exists_plane_code K (hy.post o.f)
  let t : Tap K A := ⟨⟨I,I,le_rfl⟩,f,hf,m⟩
  refine ⟨Test.tap t o.h, Test.all_tap _ _ _, ?_⟩
  intro v κ S
  have ht := tap_eq_of_fibers (A := A) (h := modO m ∘ f) S.series (up o.h) he
  refine Eq.trans ?_ ht.symm
  unfold t
  rw [test_tap_mask, Probe.mask_self]
  refine Read.ext fun W x hx => ?_
  have htyped := hf.post (modO m)
  rw [World.sees_read (.of_forall fun _ => htyped), World.has_tap, World.sees_tap]
  exact and_congr_right fun _ => and_iff_right (hx.typed (.of_forall fun _ => htyped))

def test (o : Output K J) {y : X → J → 𝓞 K} (hy : A.Typed I y) : Test K A :=
  (o.exists_test hy).choose

theorem test_taps (o : Output K J) {y : X → J → 𝓞 K} (hy : A.Typed I y) :
    (o.test hy).Taps := (o.exists_test hy).choose_spec.1

theorem test_read (o : Output K J) {y : X → J → 𝓞 K} (hy : A.Typed I y)
    {v : FinPlace K} {κ : ℝ} (S : ScaledModel v κ) :
    (o.test hy).read S = Read.tap (up o.h) (fun _ x => o.f (y x)) :=
  (o.exists_test hy).choose_spec.2 S

end Output

variable {X N : Type} [Finite X] [Nonempty X] [Fintype N] {A : Env X} {I : Sector}

def outputs (b : N → Output K J) {y : X → J → 𝓞 K} (hy : A.Typed I y) : Test K A :=
  ∑ j, (b j).test hy

theorem outputs_taps (b : N → Output K J) {y : X → J → 𝓞 K} (hy : A.Typed I y) :
    (outputs b hy).Taps := by
  unfold outputs Test.Taps
  exact (Test.all_sum ..).mpr fun j _ => (b j).test_taps hy

theorem sees_outputs {b : N → Output K J} {y : X → J → 𝓞 K} {hy : A.Typed I y}
    {v : FinPlace K} {κ : ℝ} {S : ScaledModel v κ} {W : World S.series}
    {x : W.Val (fun _ => X)} :
    W.Sees ((outputs b hy).read S) x ↔ W.Assigns (fun _ => A) x ∧
      ∀ j, W.At (up (b j).h) (fun i w => (b j).f (y (x i w))) := by
  rw [outputs, Test.read_sum, World.sees_finset_sup]
  apply and_congr_right
  intro hx
  simp only [Output.test_read, World.sees_tap, hx, true_and, Finset.mem_univ, forall_true_left]

end TwoBand.Calibration.Period
