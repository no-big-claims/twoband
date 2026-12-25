import TwoBand.Calibration.BackgroundPrice
import TwoBand.Calibration.PlaneGrid
import TwoBand.Calibration.PlaneCode
import TwoBand.Calibration.PlaneDefect

/-!
Finite tap approximations for arbitrary tilted readings. Each sector is
partitioned once, independently of the model. The same finite code and
grid apply in every lab. The construction is closed under the entire
recursive definition of a ShadowChain.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period
open Real NumberField Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y}
variable {I : Sector}

namespace Background

def plane (A : Env X) {Z : Type} (p : Plane) (g : X → Z) : Background A :=
  ⟨fun _ => Read.tap p (fun _ => g)⟩

private def piece {f : X → 𝓞 K} (hf : A.Typed I f) (m : ℕ) (d : Sector → ℝ)
    (J : Sector) : Test K A :=
  if h : J ≤ I then Test.tap ⟨⟨I,J,h⟩,f,hf,m⟩ (d J) else 0

def grid {f : X → 𝓞 K} (hf : A.Typed I f) (m : ℕ) (S : Finset Sector)
    (d : Sector → ℝ) : Test K A := ∑ J ∈ S, piece hf m d J

omit [Finite X] [Nonempty X] [NumberField K] in
theorem grid_taps {f : X → 𝓞 K} (hf : A.Typed I f) (m : ℕ) (S : Finset Sector)
    (d : Sector → ℝ) : (grid hf m S d).Taps := by
  refine (Test.all_sum ..).mpr fun J _ => ?_
  unfold piece
  split
  · exact Test.all_tap _ _ _
  · exact Test.all_zero _

theorem grid_read {f : X → 𝓞 K} (hf : A.Typed I f) (m : ℕ) [NeZero m]
    {S : Finset Sector} (hs : I.Partition S) (d : Sector → ℝ) (L : ScaledModel v κ) :
    (grid hf m S d).read L =
      (plane_probe (L := L.series) hs d).read (fun _ => modO m ∘ f) := by
  rw [grid, Test.read_sum, plane_probe_read hs d (.of_forall fun _ => hf.post (modO m))]
  refine Finset.sup_congr rfl fun J hJ => ?_
  rw [piece,dite_eq_left (hs.le hJ)]
  exact test_tap_mask L (hs.le hJ) hf m (d J)

theorem approx_plane {Z : Type} {g : X → Z} (hg : A.Typed I g) (p : Plane) :
    (plane A p g).Approx K := by
  intro ε hε
  obtain ⟨m,hm,f,hf,he⟩ := exists_plane_code K hg
  let G := ModO K m
  let c := I.mass * Real.log (Nat.card G)
  let a := ε / (|c| + 1)
  have ha : 0 < a := div_pos hε (by positivity)
  have hb : I.mass * a * Real.log (Nat.card G) ≤ ε := by
    rw [mul_comm I.mass,mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one))
      ha.le).trans_eq (div_mul_cancel₀ _ (by positivity))
  obtain ⟨S,d,hs,hd⟩ := plane_grid I p ha
  have hr {w : FinPlace K} {α : ℝ} (L : ScaledModel w α) :
      (plane A p g).read L.series ≤ (grid hf m S d).read L ∧
        ((grid hf m S d).read L).UB ((plane A p g).read L.series) (Asymptotic.const L.U ε) := by
    have hu := plane_sandwich (L := L.series) (X := fun _ => G) ha.le hs hd
    have ht : ∀ᶠ _ in L.U.toFilter, A.Typed I (modO m ∘ f) := .of_forall fun _ => hf.post _
    simp only [plane, grid_read hf m hs, tap_eq_of_fibers (A := A) (h := modO m ∘ f) L.series p he]
    exact ⟨plane_read_le hu.1 ht,
      (plane_read_ub ha.le hu.2 ht).weaken (Asymptotic.const_le.mpr hb)⟩
  exact ⟨grid hf m S d, ⟨grid_taps hf m S d, fun L => (hr L).1⟩, fun L => (hr L).2⟩

end Background

def background (C : ShadowChain A Y B) (s : ℝ) : Background (A.prod B) :=
  ⟨fun L => C.read L s⟩

theorem approx_background (C : ShadowChain A Y B) (s : ℝ) :
    (background C s).Approx K := by
  induction C with
  | nil => exact Background.approx_empty
  | step C J I p g hg hinj δ hδ ih =>
    rename_i V Z _ _ _ _ E W
    let reassoc : X × (V × Z) → (X × V) × Z := fun z => ((z.1,z.2.1),z.2.2)
    have hl : (A.prod (E.prod (Env.atom J Z))).Local ((A.prod E).prod (Env.atom J Z)) reassoc :=
      fun _ _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩
    exact ((ih.pull (B := (A.prod E).prod (Env.atom J Z)) Env.local_fst).join
      (Background.approx_plane hg (s • p))).pull hl

end TwoBand.Calibration.Period
