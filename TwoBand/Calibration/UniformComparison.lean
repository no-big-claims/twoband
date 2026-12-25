import TwoBand.Calibration.UniformSizes
import TwoBand.Calibration.RawInput

/-!
Comparison with a single polynomial loss bound chosen before the schedule,
and its specialization to the actual untransformed leaf digits. The
shaping matrices enter only in the packet map.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField Finset Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Width
open scoped Classical

variable {K Y Z : Type} [Field K] [NumberField K]
    {k e L J M R n : ℕ} {u v τ ξ C θ δ W G ε C₀ m η B : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u v τ ξ W G ε}
    {I : Sector} {ta : TreeAngle tree η I} {idx : Z → LeafPath tree → Fin n → Y}
    {H₀ D₁ D₂ : Polynomial ℝ}


set_option maxHeartbeats 1400000 in
theorem ProgramBounds.compare [Fintype Y] [IsGalois ℚ K] [Fintype Z] {q : ℕ} [NeZero q]
    (h : ProgramBounds U tree B H₀ D₁ D₂)
    (leaf : Y → LeafPath tree) (shift : LeafPath tree → ℝ)
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k+1))
    (a : MarkerState K Y) (hraw : ∀ y, (a.R y).n = 0)
    (hsectors : ∀ j b d, (a.R (idx j b d)).I = ta.leafSec b)
    (hleaf : ∀ j b d, leaf (idx j b d) = b)
    (hshift : ∀ b, ShiftOK C G ε (shift b)) (hm : 0 < m)
    (hmass : (∑ y, (a.R y).I.mass) ≤ B * m)
    (hH : 0 ≤ H₀.eval G) (hs : Signal a (H₀.eval G))
    (d : 𝓞 K) (f : Z → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K)) :
    let xs := program U leaf shift candidate symbol
    let a₂ := finishAt xs a
    ∃ (ra : Original a.R d ta idx f (G^250)) (rb : Original a₂.R d ta idx f (G^250)),
      ∀ (sys : System K) (N : Type) [Fintype N] (b : N → Output K (Z × Fin q)),
        (∀ i p, p ∈ visits xs → (b i).Good p) → (∀ i, (b i).h ≤ G^250) →
        normalized a.R d ta idx f ra sys (G^300) m b - totalLoss A k e D₁ D₂ G ≤
          normalized a₂.R d ta idx f rb sys (G^300) m b := by
  intro xs a₂
  have hg : 0 ≤ G := (Nat.cast_nonneg L).trans_eq h.gap
  have hl : (xs.length : ℝ) ≤ G := by
    unfold xs
    rw [program_length, h.gap]
  have hsize := h.sizes xs hl a hraw m hm.le hmass hH hs
  obtain ⟨_,ra,rb,hh⟩ := corrected_packet_levels U leaf shift candidate symbol a h.levels
    hraw hsectors hleaf hshift h.cap h.rounding hsize d f (pow_nonneg hg 250) h.depth hm
  refine ⟨ra,rb,?_⟩
  intro sys N inst b hb hht
  have hc : (costSteps xs : ℝ) ≤ maxSteps (LeafPath tree × Fin e) k e G := by
    refine (Nat.cast_le.mpr (costSteps_le xs)).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)
  have he : 0 ≤ loss D₁ D₂ (roundingError A k e) G := by
    unfold loss roundingError
    positivity
  exact (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hc he)).trans (hh sys N b hb hht)

variable {D : ℕ}

/-- The output cost of the tree alphabet through an arbitrary full
history. The price bound is independent of every intermediate letter,
every digit, and every particular allowed test. -/
def RawComparison (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ
    M R C₀ θ δ u v τ ξ W G ε) (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (n : ℕ) (shift : LeafPath tree → ℝ) (candidate : Fin L → Fin J)
    (symbol : Fin L → Fin (k+1)) (support : ℕ) (E : ℝ) : Prop :=
  let x := rawState a ta n
  let xs := program U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree) shift candidate symbol
  let x' := finishAt xs x
  let i := fun (_ : Unit) (p : LeafPath tree) (j : Fin a.q) => (p,j)
  let f := fun (_ : Unit) => a.S.M
  let m := (a.q : ℝ) * I.mass
  ∃ (ra : Original x.R a.δ ta i f (G^250)) (rb : Original x'.R a.δ ta i f (G^250)),
    ∀ (sys : System K) (N : Type) [Fintype N] (b : N → Output K (Unit × Fin a.q)),
      (∀ j, AllowedOutput support (b j)) → (∀ j, (b j).h ≤ G^250) →
      normalized x.R a.δ ta i f ra sys (G^300) m b - E ≤
        normalized x'.R a.δ ta i f rb sys (G^300) m b

set_option maxHeartbeats 1500000 in
theorem ProgramBounds.compare_raw [IsGalois ℚ K]
    (h : ProgramBounds U tree (tree.numLeaves:ℝ) H₀ D₁ D₂)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I) (n : ℕ)
    (ha : a.width n + log (max 1 (a.C + a.B)) ≤ H₀.eval G)
    (shift : LeafPath tree → ℝ) (hshift : ∀ b, ShiftOK C G ε (shift b))
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k+1))
    (hM : 0 < M) (hb : M.primeFactors ⊆ bad) {p₀ : ℕ}
    (h₀ : Nat.Prime p₀) (hbad : p₀ ∈ bad) (hlarge : R < p₀) :
    RawComparison U a ta n shift candidate symbol (M * p₀) (totalLoss A k e D₁ D₂ G) := by
  have hm : 0 < (a.q : ℝ) * I.mass := mul_pos (Nat.cast_pos.mpr a.hq) I.mass_pos
  have hmass : (∑ y, ((rawState a ta n).R y).I.mass) ≤
      (tree.numLeaves:ℝ) * ((a.q:ℝ) * I.mass) := by
    rw [raw_mass,ta.sec_mass,mul_assoc]
  have hsig : Signal (rawState a ta n) (H₀.eval G) :=
    fun y ρ x => (raw_signal a ta n y ρ x).trans ha
  obtain ⟨ra,rb,hh⟩ := h.compare (idx := fun (_ : Unit) p j => (p,j)) (ta := ta)
    Prod.fst shift candidate symbol (rawState a ta n) (raw_zero a ta n)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hshift hm hmass
    ((raw_bound_nonneg a n).trans ha) hsig a.δ (fun _ => a.S.M)
  refine ⟨ra,rb,?_⟩
  intro sys N inst b htests hht
  exact hh sys N b (fun i _ hp => visits_good_extra _ hM hb h₀ hbad hlarge (b i) (htests i) hp) hht

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
