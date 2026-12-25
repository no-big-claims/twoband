import TwoBand.Calibration.SizePolynomials
import TwoBand.Calibration.ExtraSupport

/-!
For a fixed field and fixed input bounds, the cost polynomials and the
loss function are chosen before the level count. The quantified bound
includes arbitrary subprograms and every symbol or candidate history.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField Finset Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {F K Y : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ C θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}
    [Fintype Y] {d P S H B jmax T₀ : ℝ}
    {T m : ℝ} {D₁ D₂ : Polynomial ℝ} {err : ℝ → ℝ}


/-- Control for all programs of length at most G. No intermediate
alphabet is an input to this condition. -/
def UniformSizes (U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε)
    (B : ℝ) (H₀ D₁ D₂ : Polynomial ℝ) : Prop :=
  ∀ {Y : Type} [Fintype Y] (rs : List (CorrectedRoute U Y)), (rs.length : ℝ) ≤ G →
    ∀ (a : MarkerState K Y), (∀ y, (a.R y).n = 0) →
      ∀ m : ℝ, 0 ≤ m → (∑ y, (a.R y).I.mass) ≤ B * m →
        0 ≤ H₀.eval G → Signal a (H₀.eval G) → AllSizes (G^300) m D₁ D₂ rs a

omit [Fintype Y] in
theorem uniform_sizes (h : SizeRange U d (maxPeriod k G)) (hB : 0 ≤ B)
    (H₀ : Polynomial ℝ) :
    UniformSizes U B H₀ (oldPoly K A k e R C₀ d B H₀) (freshPoly e B) := by
  intro Y inst rs hn a h₀ m hm hmass hH hs
  exact (sizes_of_raw H₀ h rs hn a h₀ hB hm hmass hH hs).1

theorem maxPeriod_le_of_log (k : ℕ) {G : ℝ} (hG : 1 ≤ G) :
    ((k:ℝ)+2) * (log G)^8 + 1 ≤ maxPeriod k G := by
  have hp := Real.log_nonneg hG
  have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hG)
  unfold maxPeriod
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp (by linarith only [h] : log G ≤ G) 8) (by positivity)) 1

/-- All the size and depth conditions for the calibrated comparison at
the chosen level count. The marker depth is G^300 and output depth G^250. -/
structure ProgramBounds (U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε)
    (tree : GateTree) (B : ℝ) (H₀ D₁ D₂ : Polynomial ℝ) : Prop where
  levels : 0 < L
  gap : (L:ℝ) = G
  depth : 3 ^ tree.height * G^250 ≤ G^300
  cap : G^300 ≤ exp (G/2) * min (u/2/e) (periods Fresh.weight U.Z.p 0)
  rounding : 2 * ε * (roundingUnits A k e : ℝ) ≤ roundingError A k e G
  sizes : UniformSizes U B H₀ D₁ D₂

/-- The selected schedule, uniform size bounds and negligible loss
hold at the same G. The initial mass ratio B and raw polynomial H₀
are fixed before the alphabets, output tests and excluded primes. -/
theorem controlled_placements (h : HasGrowingPlacements K) (tree : GateTree)
    (M : ℕ) (hM : 0 < M) (A : F → ℕ → Finset Band)
    (hd : ∀ l i, i ≤ k → PatternInput.Apart (A l i)) (h0 : ∀ l, A l 0 = ∅)
    (σ : Fin e ≃ Gal(K/ℚ)) (hB : 0 ≤ B) (H₀ : Polynomial ℝ) :
    ∃ (R : ℕ) (D θ C δ : ℝ) (D₁ D₂ : Polynomial ℝ),
      0 ≤ D ∧ 0 < θ ∧ θ < C ∧ 0 < δ ∧ Negligible (totalLoss A k e D₁ D₂) ∧
        ∀ᶠ l : ℕ in atTop,
          let G := (l:ℝ)
          let t := log G
          let u := t^8
          let W := ((k:ℝ)+2)*u
          let ε := exp (-(t^2))
          PhaseBounds k (slotsNeeded A k e l (l^2)) C G ∧
          2*t^3 ≤ u/2/e ∧
          ∀ (bad : Finset ℕ), (∀ p ∈ bad, log (p:ℝ) ≤ u/2/e) →
            ∀ g : F → 𝓞 K ≃+* 𝓞 K, ∃ U : CorrectedAssembly A k l (l^2) bad g σ M R D θ δ
              u (G^6) (ε/100) (exp (-(t^3))) W G ε, ProgramBounds U tree B H₀ D₁ D₂ := by
  obtain ⟨R,D,θ,C,δ,hD,hθ,hc,hδ,hp⟩ := h M hM A hd h0
  obtain ⟨d,hpos,hd',hmin⟩ := marker_minimum A k hδ
  have he : 0 < e := Nat.zero_lt_of_lt (σ.symm 1).isLt
  refine ⟨R,D,θ,C,δ,oldPoly K A k e R D d B H₀,freshPoly e B,hD,hθ,hc,hδ,
    totalLoss_negligible A k e _ _,?_⟩
  filter_upwards [hp σ,packet_depth tree he,eventually_gt_atTop 0] with l hl hdepth hL
  obtain ⟨hphase,hcut,hsel⟩ := hl
  obtain ⟨hdep,hlo,hcap⟩ := hdepth
  refine ⟨hphase,hcut,?_⟩
  intro bad hbad g
  obtain ⟨U⟩ := hsel bad hbad g
  refine ⟨U,hL,rfl,hdep,hcap U,le_rfl,uniform_sizes ?_ hB H₀⟩
  have hG : (1:ℝ) ≤ l := by exact_mod_cast hL
  have hsc := hphase.1
  exact ⟨hpos,(le_min_iff.mp hd').1,(le_min_iff.mp hd').2.trans hlo,hmin,hsc.enlarge.le,
    maxPeriod_le_of_log k hG,by unfold maxPeriod; positivity,hD⟩

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
