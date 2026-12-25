import TwoBand.Calibration.CorrectedPackets
import TwoBand.Calibration.CorrectedSupport

/-!
Arithmetic inputs for a fixed finite placement. The gap, height cap,
excluded primes, precision and level count can all be specified after
the bounds on the auxiliary ideals. No principal prime is required.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule
open Real NumberField Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {F K Y : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ C θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}
    {Z : Type} {I : Sector} {tree : GateTree} {η : ℝ}
    {n : ℕ} {ta : TreeAngle tree η I} {idx : Z → LeafPath tree → Fin n → Y}
    {T m : ℝ} {D₁ D₂ : Polynomial ℝ} {err : ℝ → ℝ}

/-- Exclude the output support and all primes below the requested
log cutoff. The same list is used at every level. -/
def excluded (M : ℕ) (bad : Finset ℕ) (X : ℝ) :=
  bad ∪ M.primeFactors ∪ range (⌈exp X⌉₊ + 1)

theorem Fresh.cutoff {X : ℝ} (q : Fresh K (excluded M bad X) R) : X ≤ q.weight := by
  have hp : (q.v.resPrime.val : ℝ) > 0 := by exact_mod_cast q.v.resPrime.property.pos
  refine (le_log_iff_exp_le hp).mpr ((Nat.le_ceil _).trans (Nat.cast_le.mpr ?_))
  by_contra! h
  exact q.outside (mem_union_right _ (mem_range.mpr (Nat.lt_succ_of_le h.le)))

/-- The arithmetic and geometric choices for all symbols and candidates
at once. The construction still needs bounds on the alphabets generated
by the packet program in order to compare prices. -/
structure FinitePlacement (A : F → ℕ → Finset Band) (k L J : ℕ) (bad : Finset ℕ)
    (g : F → 𝓞 K ≃+* 𝓞 K) (σ : Fin e ≃ Gal(K/ℚ)) (M R : ℕ)
    (D θ C δ G T tol X : ℝ) where
  u : ℝ
  v : ℝ
  τ : ℝ
  ξ : ℝ
  W : ℝ
  ε : ℝ
  positive : 0 < ε
  scales : Scales k (slotsNeeded A k e L J) C u v τ ξ W G ε
  cutoff : X ≤ u / 2 / e
  U : CorrectedAssembly A k L J (excluded M bad (max X (T / exp (G/2)))) g σ M R D θ δ u v τ ξ W G ε
  cap : T ≤ exp (G/2) * min (u / 2 / e) (periods Fresh.weight U.Z.p 0)
  rounding : 2 * ε * (roundingUnits A k e : ℝ) ≤ tol

def HasFinitePlacements (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ {F : Type} [Fintype F] {k : ℕ} (M : ℕ), 0 < M →
    ∀ A : F → ℕ → Finset Band, (∀ l i, i ≤ k → PatternInput.Apart (A l i)) →
      (∀ l, A l 0 = ∅) →
      ∃ (R : ℕ) (D θ C δ : ℝ), 0 ≤ D ∧ 0 < θ ∧ θ < C ∧ 0 < δ ∧
        ∀ (bad : Finset ℕ) {e : ℕ} (L J : ℕ) (g : F → 𝓞 K ≃+* 𝓞 K) (σ : Fin e ≃ Gal(K/ℚ))
          (G T tol X : ℝ), 0 ≤ G → 0 < tol →
          Nonempty (FinitePlacement A k L J bad g σ M R D θ C δ G T tol X)

theorem finite_placements [IsGalois ℚ K] (h : RawWindows K) : HasFinitePlacements K := by
  intro F inst k M hM A hd h0
  obtain ⟨R,D,θ,C,δ,hD,hθ,hc,hδ,hfill⟩ := corrected_common_fillers h M hM A hd h0
  refine ⟨R,D,θ,C,δ,hD,hθ,hc,hδ,?_⟩
  intro bad e L J g σ G T tol X hG htol
  let X' := max X (T / exp (G/2))
  let a : ℝ := roundingUnits A k e
  have ha : 0 ≤ a := Nat.cast_nonneg _
  let ε := min (1/4) (tol / (2 * (a+1)))
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have he' : 2 * ε < 1 := by
    have : ε ≤ 1 / 4 := min_le_left _ _
    linarith
  obtain ⟨u,v,τ,ξ,W,sc,hx,⟨U⟩⟩ := hfill (excluded M bad X') L J g σ G ε X' hG he he'
  refine ⟨⟨u,v,τ,ξ,W,ε,he,sc,(le_max_left _ _).trans hx,U,?_,?_⟩⟩
  · rw [mul_comm,← div_le_iff₀ (exp_pos _)]
    apply (le_max_right X _).trans
    exact le_min hx (Fresh.cutoff (U.Z.p (some 0)))
  · have hh : ε * (2 * (a+1)) ≤ tol :=
      (le_div_iff₀ (by positivity : 0 < 2 * (a+1))).mp (min_le_right _ _)
    change 2 * ε * a ≤ tol
    linarith only [hh,he]

namespace CorrectedRoute

/-- Literal outputs and finite targets supported on the fixed primes
can be used at every step of every corrected program. -/
theorem visits_good (rs : List (CorrectedRoute U Y)) (hM : 0 < M) (hb : M.primeFactors ⊆ bad)
    {I : Type} (o : Output K I)
    (ho : (∀ p : ℕ, 0 < p → o.Good p) ∨ (Finite o.Y ∧ ∀ q ∈ (Nat.card o.Y).primeFactors, q ∣ M))
    {p : ℕ} (hp : p ∈ visits rs) : o.Good p := by
  induction rs with
  | nil => simp [visits] at hp
  | cons r rs ih =>
    rcases mem_union.mp hp with h|h
    · rcases ho with h₁|⟨h₁,h₂⟩
      · exact h₁ p (r.supports_pos h)
      · exact r.supports_good_factors o h hM hb h₂
    · exact ih h

/-- After division the linear part is exactly a signed product of the
selected primes. The new digit error is bounded on every embedding,
uniformly across all starting signals. -/
theorem endAt_expansion [Fintype Y] (r : CorrectedRoute U Y) (a : MarkerState K Y)
    (w : (r.endAt a).X) :
    ∃ x : a.X, ∀ y, ∃ (z : ℤ) (b : 𝓞 K),
      z.natAbs = U.primeProduct r.symbol (fun f => r.active f y) ∧
      ((r.endAt a).R y).z w = (z : 𝓞 K) * (a.R y).z x + b ∧
      ∀ ρ : K →+* ℂ, ‖ρ (b : K)‖ ≤ r.digitBound y ρ r.order := by
  obtain ⟨x,hx⟩ := r.result_expansion_all r.order a w
  refine ⟨x,fun y => ?_⟩
  obtain ⟨b,hb,hρ⟩ := hx y
  obtain ⟨z,hz,hp⟩ := (U.ordered_level r.level r.symbol).choose_spec.2.2.2.2
    (fun f => r.active f y)
  have hh : r.suffixMultiplier y r.order = r.scale y * (z : 𝓞 K) := hp
  refine ⟨z,b,hz,?_,hρ⟩
  apply mul_left_cancel₀ (r.scale_ne y)
  have hd : ((r.result r.order a).R y).z w = r.scale y * ((r.endAt a).R y).z w :=
    divideSignals_eq _ _ (r.divisible a) y w
  rw [← hd,hb,hh,mul_add,mul_assoc]
  rfl

end CorrectedRoute
end TwoBand.Calibration.Period.Schedule

namespace TwoBand.Calibration.Period.Schedule

open Real NumberField Finset CorrectedRoute
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open scoped Classical

variable {K Y Z : Type} [Field K] [NumberField K]
    {k e L J M R n : ℕ} {D θ C δ G T X C' m η : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)} {I : Sector} {ta : TreeAngle tree η I}
    {idx : Z → LeafPath tree → Fin n → Y}
    {D₁ D₂ : Polynomial ℝ} {err : ℝ → ℝ}

/-- The output condition is independent of the sampled primes. The first
alternative includes the ordinary integral linear forms. -/
def AllowedOutput {I : Type} (M : ℕ) (o : Output K I) : Prop :=
  (∀ p : ℕ, 0 < p → o.Good p) ∨ (Finite o.Y ∧ ∀ q ∈ (Nat.card o.Y).primeFactors, q ∣ M)

theorem literal_allowed {I : Type} (M : ℕ) (f : (I → 𝓞 K) →ₗ[𝓞 K] 𝓞 K) (h : ℝ) :
    AllowedOutput M (Output.literal f h) := .inl fun _ hp => Output.literal_good f h hp

set_option maxHeartbeats 1500000 in
/-- Uniform finite comparison for the selected placement. Neither the
prime-window hypotheses nor a cancellation test at each visited scalar
is needed here. -/
theorem FinitePlacement.compare [Fintype Y] [IsGalois ℚ K] [Fintype Z] {q : ℕ} [NeZero q]
    (V : FinitePlacement A k L J bad (fun a => runAut (σ a.2)) σ M R D θ C δ G T (err G) X)
    (hM : 0 < M) (leaf : Y → LeafPath tree) (shift : LeafPath tree → ℝ)
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k+1))
    (a : MarkerState K Y) (hL : 0 < L)
    (hraw : ∀ y, (a.R y).n = 0)
    (hsectors : ∀ j b d, (a.R (idx j b d)).I = ta.leafSec b)
    (hleaf : ∀ j b d, leaf (idx j b d) = b)
    (hshift : ∀ b, ShiftOK C' G V.ε (shift b))
    (hs : AllSizes T m D₁ D₂ (program V.U leaf shift candidate symbol) a)
    (d : 𝓞 K) (B : Z → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    {H : ℝ} (hH : 0 ≤ H) (hdepth : 3 ^ tree.height * H ≤ T) (hm : 0 < m) :
    let xs := program V.U leaf shift candidate symbol
    let a₂ := finishAt xs a
    costSteps xs ≤ L * (Fintype.card (LeafPath tree × Fin e) * k * e + 1) ∧
    ∃ (r₁ : Original a.R d ta idx B H) (r₂ : Original a₂.R d ta idx B H),
      ∀ (sys : System K) (N : Type) [Fintype N] (b : N → Output K (Z × Fin q)),
        (∀ i, AllowedOutput M (b i)) → (∀ i, (b i).h ≤ H) →
        normalized a.R d ta idx B r₁ sys T m b - costSteps xs * loss D₁ D₂ err G ≤
          normalized a₂.R d ta idx B r₂ sys T m b := by
  obtain ⟨hl,ra,rb,h⟩ := corrected_packet_levels V.U leaf shift candidate symbol a hL
    hraw hsectors hleaf hshift V.cap (err := err) V.rounding hs d B hH hdepth hm
  refine ⟨hl,ra,rb,?_⟩
  intro sys N inst b hb hh
  exact h sys N b (fun i _ hp => visits_good _ hM
    (fun _ hx => mem_union_left _ (mem_union_right _ hx)) (b i) (hb i) hp) hh

end TwoBand.Calibration.Period.Schedule
