import TwoBand.Archimedean.Transmission
import TwoBand.Archimedean.Cascade

/-!
# Eventual separation of the actual shifted edge scores
-/

noncomputable section
set_option autoImplicit false
open scoped Matrix Classical
open Filter Topology NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone

namespace TwoBand.Archimedean.CascadeData.Arithmetic.Transmission

variable {K X J : Type} [Field K] [NumberField K] {A : Env X} (C₀ : CascadeSpec K A J)

/-- The score margin is uniform over all edges, including the first one.
The threshold for S is independent of b, the alphabet and the embedding. -/
theorem separated_eventually (Δ : Fin (C₀.n+1) → Fin C₀.m → ℝ) (G : ℝ) :
    ∀ᶠ S : ℝ in atTop, Separated C₀.l (C₀.pertD Δ S) G (C₀.r₀ * S) := by
  let q (j : Fin (C₀.n+1)) (S : ℝ) := if j.val = 0 then S^2 - C₀.start*S else S
  have he (j : Fin (C₀.n+1)) (i : Fin C₀.m) (S : ℝ) :
      C₀.pertD Δ S j i = q j S * C₀.l j i + Δ j i := by
    unfold CascadeSpec.pertD CascadeSpec.dEdge q
    split_ifs with hj
    · have h : j = 0 := Fin.ext hj
      rw [h]
    · rfl
  have hq : ∀ᶠ S : ℝ in atTop, ∀ j, S ≤ q j S := by
    filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (C₀.start+1)] with S hS hs
    intro j
    unfold q
    split_ifs <;> nlinarith
  have hmin : ∀ᶠ S : ℝ in atTop, ∀ j i, G + C₀.r₀ * S < C₀.pertD Δ S j i := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
    have hp : 0 < C₀.l j i - C₀.r₀ := by linarith [C₀.r₀_pos, C₀.two_mul_r₀_le j i]
    filter_upwards [hq,eventually_gt_atTop ((G - Δ j i) / (C₀.l j i - C₀.r₀))] with S hq' hs
    rw [he]
    linarith only [(div_lt_iff₀ hp).mp hs,
      mul_le_mul_of_nonneg_right (hq' j) (C₀.l_pos_all j i).le]
  have hgap : ∀ᶠ S : ℝ in atTop, ∀ j i k, C₀.l j i < C₀.l j k →
      C₀.pertD Δ S j i < C₀.pertD Δ S j k - G := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    by_cases h : C₀.l j i < C₀.l j k
    · have hp := sub_pos.mpr h
      filter_upwards [hq,eventually_gt_atTop ((G+Δ j i-Δ j k) / (C₀.l j k-C₀.l j i))]
        with S hq' hs _
      rw [he,he]
      linarith only [(div_lt_iff₀ hp).mp hs,mul_le_mul_of_nonneg_right (hq' j) hp.le]
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [hmin,hgap,eventually_gt_atTop 0] with S hmin' hg hs
  exact ⟨fun j i => (lt_add_of_pos_right _ (mul_pos C₀.r₀_pos hs)).trans (hmin' j i),
    fun j i => by linarith only [hmin' j i], hg⟩

/-- All four transmission inequalities for the perturbations in Lemma A3,
with G the loss on off-diagonal entries and the local error rate C₀.r₀. -/
theorem cascade_scores {R B : Type} [CommRing R] [Field B]
    (Δ : Fin (C₀.n+1) → Fin C₀.m → ℝ) {G : ℝ} (hG : 0 ≤ G)
    {W : Coeffs C₀.n C₀.m R} (ht : Triangular C₀.l W) :
    ∀ᶠ S : ℝ in atTop, ∀ (f : AbsoluteValue B ℝ), IsNonarchimedean f →
      ∀ (g : R →+* B), (∀ a, f (g a) ≤ 1) → ∀ b : ℝ, 0 < b →
      ∀ z : Input C₀.n C₀.m B, (∀ j i, f (z j i) = rad b (C₀.pertD Δ S j i)) →
      ∀ d : B, f d ≤ Real.exp (G/b) →
      let p := read g W z
      (∀ j i, f (Mmat p z d j i i) = rad b (C₀.pertD Δ S j.succ i)) ∧
      (∀ j i k, i ≠ k → f (Mmat p z d j i k) ≤
        rad b (max (C₀.pertD Δ S j.succ i) (C₀.pertD Δ S j.succ k) - G)) ∧
      (∀ j i k, f (Pmat p z d j i k) ≤ rad b (C₀.r₀*S)) ∧
      (∀ j i k, f (Qmat p z d j i k) ≤ rad b (C₀.r₀*S)) := by
  filter_upwards [separated_eventually C₀ Δ G] with _ hsep
  exact fun f hf g hg b hb z hz d hd => scores f hf hG hb hsep C₀.l_inj g hg ht z hz d hd

end TwoBand.Archimedean.CascadeData.Arithmetic.Transmission
