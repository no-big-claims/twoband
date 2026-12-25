import TwoBand.Calibration.UniformComparison

/-!
Independent packets may start at different residual widths. The history
here is shared, but the tests may mix arbitrary output coordinates.
The normalization by the number of packets keeps the same loss bound.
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

variable {D : ℕ} [Fintype Z] [Nonempty Z]

/-- Joint environment, independent across packets as well as leaves. -/
def rawBatch (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I) (r : Z → ℕ) :
    MarkerState K (Z × LeafPath tree × Fin a.q) where
  X := ∀ j, (rawState a ta (r j)).X
  A := Env.pi fun j => (rawState a ta (r j)).A
  R y := {
    I := ta.leafSec y.2.1
    z := fun x => ((rawState a ta (r y.1)).R y.2).z (x y.1)
    typed := fun _ _ h => ((rawState a ta (r y.1)).R y.2).typed (h y.1)
    P := ⊤
    finite := inferInstance
    c := 1
    rep := fun _ => 0
    hrep := fun _ => Subsingleton.elim _ _
    n := 0
    old := Fin.elim0
    k := 0
    g := Fin.elim0
    s := Fin.elim0
    D := Fin.elim0 }

def BatchComparison (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ
    M R C₀ θ δ u v τ ξ W G ε) (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (r : Z → ℕ) (shift : LeafPath tree → ℝ) (candidate : Fin L → Fin J)
    (symbol : Fin L → Fin (k+1)) (support : ℕ) (E : ℝ) : Prop :=
  let x := rawBatch a ta r
  let xs := program U (fun y : Z × LeafPath tree × Fin a.q => y.2.1) shift candidate symbol
  let x' := finishAt xs x
  let i := fun j p d => (j,p,d)
  let f := fun (_ : Z) => a.S.M
  let m := (Fintype.card Z : ℝ) * a.q * I.mass
  ∃ (ra : Original x.R a.δ ta i f (G^250)) (rb : Original x'.R a.δ ta i f (G^250)),
    ∀ (sys : System K) (N : Type) [Fintype N] (b : N → Output K (Z × Fin a.q)),
      (∀ j, AllowedOutput support (b j)) → (∀ j, (b j).h ≤ G^250) →
      normalized x.R a.δ ta i f ra sys (G^300) m b - E ≤
        normalized x'.R a.δ ta i f rb sys (G^300) m b

set_option maxHeartbeats 1500000 in
theorem ProgramBounds.compare_batch [IsGalois ℚ K]
    (h : ProgramBounds U tree (tree.numLeaves:ℝ) H₀ D₁ D₂)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I) (r : Z → ℕ)
    (ha : ∀ j, a.width (r j) + log (max 1 (a.C + a.B)) ≤ H₀.eval G)
    (shift : LeafPath tree → ℝ) (hshift : ∀ b, ShiftOK C G ε (shift b))
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k+1))
    (hM : 0 < M) (hb : M.primeFactors ⊆ bad) {p₀ : ℕ}
    (h₀ : Nat.Prime p₀) (hbad : p₀ ∈ bad) (hlarge : R < p₀) :
    BatchComparison U a ta r shift candidate symbol (M * p₀) (totalLoss A k e D₁ D₂ G) := by
  have hm : 0 < (Fintype.card Z:ℝ) * a.q * I.mass :=
    mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr a.hq)) I.mass_pos
  have hmass : (∑ y, ((rawBatch a ta r).R y).I.mass) ≤
      (tree.numLeaves:ℝ) * ((Fintype.card Z:ℝ) * a.q * I.mass) := by
    change (∑ y : Z × LeafPath tree × Fin a.q, (ta.leafSec y.2.1).mass) ≤ _
    simp only [ta.leafSec_mass,Finset.sum_const,nsmul_eq_mul,card_univ,
      Fintype.card_prod,Fintype.card_fin,LeafPath.card_eq_numLeaves,Nat.cast_mul,ta.sec_mass]
    exact le_of_eq (by ring)
  have hsig : Signal (rawBatch a ta r) (H₀.eval G) :=
    fun y ρ x => (raw_signal a ta (r y.1) y.2 ρ (x y.1)).trans (ha y.1)
  let j₀ : Z := Classical.arbitrary Z
  obtain ⟨ra,rb,hh⟩ := h.compare (idx := fun (j : Z) p d => (j,p,d)) (ta := ta)
    (fun y => y.2.1) shift candidate symbol (rawBatch a ta r) (fun _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hshift hm hmass
    ((raw_bound_nonneg a (r j₀)).trans (ha j₀)) hsig a.δ (fun _ => a.S.M)
  refine ⟨ra,rb,?_⟩
  intro sys N inst b htests hht
  exact hh sys N b (fun i _ hp => visits_good_extra _ hM hb h₀ hbad hlarge (b i) (htests i) hp) hht

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
