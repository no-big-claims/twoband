import TwoBand.Calibration.CorrectedExpansion
import TwoBand.Calibration.Rescale

/-!
Removing the bounded factors after a complete level. The lift of a
shadow on the divided rows keeps its original error budget. The number
of charged steps is still the number of singletons plus one completion.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {F K Y : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ C θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}
    [Fintype Y] (r : CorrectedRoute U Y) {Z : Type} {I : Sector} {tree : GateTree} {η : ℝ}
    {n : ℕ} {ta : TreeAngle tree η I} {idx : Z → LeafPath tree → Fin n → Y}
    {T m : ℝ} {D₁ D₂ : Polynomial ℝ} {err : ℝ → ℝ}

def order := (U.ordered_level r.level r.symbol).choose

omit [Fintype Y] in
theorem order_set : r.order.toFinset = runSet F k e r.symbol.val :=
  (U.ordered_level r.level r.symbol).choose_spec.2.1

omit [Fintype Y] in
theorem order_count : r.order.length = Fintype.card F * (k-r.symbol.val) * e :=
  (U.ordered_level r.level r.symbol).choose_spec.2.2.1

def scale (y : Y) : 𝓞 K := r.factor y

omit [Fintype Y] in
theorem scale_ne (y : Y) : r.scale y ≠ 0 :=
  Nat.cast_ne_zero.mpr (U.correction_pos _ _).ne'

/-- The factor divides the actual row for every outcome of all digits,
even when the chosen conjugates belong to interleaved runs. -/
theorem divisible (a : MarkerState K Y) (y : Y) (w : (r.result r.order a).X) :
    r.scale y ∣ ((r.result r.order a).R y).z w := by
  obtain ⟨x,b,hb⟩ := r.result_expansion r.order a y w
  obtain ⟨z,_,hz⟩ := (U.ordered_level r.level r.symbol).choose_spec.2.2.2.2
    (fun f => r.active f y)
  rw [hb]
  change ((U.correction r.symbol (fun f => r.active f y)) : 𝓞 K) ∣
    (((U.Z.p (some r.symbol)).v.resPrime.val : 𝓞 K) *
      ((U.ordered_level r.level r.symbol).choose.map (U.mult (fun f => r.active f y))).prod) *
      (a.R y).z x + (r.factor y : 𝓞 K) * b
  rw [hz,mul_assoc]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)

/-- The next level starts with integral signals. All installed markers
and sector labels survive the division. -/
def endAt (a : MarkerState K Y) : MarkerState K Y :=
  let b := r.result r.order a
  ⟨b.X,b.A,divideRows b.R r.scale r.scale_ne (r.divisible a)⟩

omit [Fintype Y] in
theorem common_scale (action : F → LeafPath tree → Prop)
    (hmask : ∀ f j b d, r.active f (idx j b d) ↔ action f b) :
    ∀ j b d, r.scale (idx j b d) =
      (U.correction r.symbol (fun f => action f b) : 𝓞 K) := by
  intro j b d
  have he : (fun f => r.active f (idx j b d)) = (fun f => action f b) :=
    funext fun f => propext (hmask f j b d)
  unfold scale factor
  rw [he]

variable [Fintype Z] {q : ℕ} [NeZero q] (d : 𝓞 K)
    (B : Z → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K)) {H : ℝ}
    {N : Type} [Fintype N]

set_option maxHeartbeats 1300000 in
/-- Preparing the pending data leaves every current reading unchanged. -/
theorem compare_prepared (a b : MarkerState K Y) (o : Option (RunKey F k e))
    {s : Finset ℕ} {l : ℕ}
    (chain : Steps ta idx T m G D₁ D₂ err (r.prepare o a) b s l)
    (hH : 0 ≤ H) (hdepth : 3 ^ tree.height * H ≤ T) (hm : 0 < m) (hr : 0 ≤ err G)
    (ra : Original a.R d ta idx B H) (rb : Original b.R d ta idx B H)
    (ha : ra.C.err ≤ exp (-G) * m / 2) (hb : rb.C.err ≤ exp (-G) * m / 2)
    (sys : System K) (out : N → Output K (Z × Fin q))
    (hf : ∀ i p, p ∈ s → (out i).Good p) (hh : ∀ i, (out i).h ≤ H) :
    normalized a.R d ta idx B ra sys T m out - l * loss D₁ D₂ err G ≤
      normalized b.R d ta idx B rb sys T m out := by
  cases o <;> exact Steps.compare d B chain hH hdepth hm hr ra rb ha hb sys out hf hh

set_option maxHeartbeats 1600000 in
theorem compare_level [IsGalois ℚ K] (a : MarkerState K Y)
    (h : r.Bounds C T err) (hold : ∀ y z, r.Earlier C r.order.head? ((a.R y).old z).D)
    (hsectors : ∀ j b d, (a.R (idx j b d)).I = ta.leafSec b)
    (action : F → LeafPath tree → Prop) (hmask : ∀ f j b d, r.active f (idx j b d) ↔ action f b)
    (hs : r.Sizes T m D₁ D₂ r.order a)
    (hH : 0 ≤ H) (hdepth : 3 ^ tree.height * H ≤ T) (hm : 0 < m) (hr : 0 ≤ err G)
    (ra : Original a.R d ta idx B H) (rb : Original (r.endAt a).R d ta idx B H)
    (ha : ra.C.err ≤ exp (-G) * m / 2) (hb : rb.C.err ≤ exp (-G) * m / 2)
    (sys : System K) (out : N → Output K (Z × Fin q))
    (hf : ∀ i p, p ∈ r.supports r.order → (out i).Good p) (hh : ∀ i, (out i).h ≤ H) :
    normalized a.R d ta idx B ra sys T m out - (↑(r.order.length + 1) : ℝ) * loss D₁ D₂ err G ≤
      normalized (r.endAt a).R d ta idx B rb sys T m out := by
  have hx (i : RunKey F k e) (hi : i ∈ r.order) :
      r.symbol.val < group U.Z.P (label U.Z.P i) :=
    (key_mem i).mp (r.order_set ▸ List.mem_toFinset.mpr hi)
  have st := r.steps a r.order h hx (U.ordered_level r.level r.symbol).choose_spec.2.2.2.1
    hold hsectors action hmask hs
  have lift := normalized_divide (r.result r.order a).R r.scale _ r.scale_ne (r.divisible a)
    (r.common_scale action hmask) (δ := d) (ta := ta) (idx := idx) (B := B) (H := H)
    rb sys T hm.le out
  exact le_trans (r.compare_prepared d B a _ _ st hH hdepth hm hr ra _ ha hb sys out hf hh) lift

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
