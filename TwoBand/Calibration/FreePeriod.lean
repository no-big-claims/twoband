import TwoBand.Calibration.PeriodChain

/-!
A full-period example requiring no prescribed placement. We construct
the band and both auxiliary systems uniformly in the output tests, for
arbitrarily small loss at scale zero. The same enlarged rows can serve
as the input of another step.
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

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
    {X : Type} [Finite X] [Nonempty X]
    {A : Env X}
variable {J N : Type} [Fintype J] [Fintype N]
    {I : Sector} {t : GateTree} {η : ℝ} {q : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle t η I} {H : ℝ}
    {F : Type} [Fintype F] {T M : ℝ} (R : F → Row K X A)
    {k : ℕ} (δ : 𝓞 K) (ta : TreeAngle t η I)
    (idx : J → LeafPath t → Fin k → F) (B : J → LeafPath t → Matrix (Fin q) (Fin k) (𝓞 K))

omit [Nonempty X] in
theorem free_placement (v : FinPlace K) (he : v.e = 1) (hf : v.f = 1)
    (hP : ∀ l, (R l).P = ⨅ j, v.asIdeal.comap ((R l).g j))
    (hgen : ∀ l, (R l).P = Ideal.span {(R l).c})
    (hi : ∀ l, independent (R l) v) (hT : 0 < T)
    {ε Z : ℝ} (heps : 0 < ε) (hZ : 0 < Z) :
    ∃ (D : Band) (M M' G : ℝ), D.len = log (v.resPrime.val : ℝ) ∧ D.hi < Z ∧
      (∀ l j, D.hi < ((R l).old j).D.lo) ∧ Placement (fill R D) v T M M' G ∧
      midScale M' G / M * markerCost (fill R D) v < ε := by
  obtain ⟨M,hM,hfreq⟩ := common_lower R
  let p := (v.resPrime.val : ℝ)
  have hlog : 0 < log p := log_pos (by unfold p; exact_mod_cast v.resPrime.property.one_lt)
  obtain ⟨G,he',hG,hgt⟩ :=
    ((eventually_midScale_error (Polynomial.C (markerCost R v)) heps).and
      ((eventually_ge_atTop (0 : ℝ)).and (eventually_ge_atTop (2 * (T / log p))))).exists
  have ht : T ≤ exp (G / 2) * log p := by
    rw [← div_le_iff₀ hlog]
    linarith only [hgt, Real.add_one_le_exp (G / 2)]
  let M' := M / exp G
  have hp : 0 < M' := div_pos hM (exp_pos G)
  have hs : M' * exp G ≤ M := (div_mul_cancel₀ _ (exp_pos G).ne').le
  have hl : M' ≤ M := div_le_self hM.le (Real.one_le_exp hG)
  obtain ⟨D,hd,hlo,hcover,_⟩ := band_exists v (midScale_bounds hp hs).2.1 hT (lt_min hp hZ)
  obtain ⟨hn,hz⟩ := lt_min_iff.mp hlo
  refine ⟨D,M,M',G,hd,hz,fun l j => hn.trans_le
    (hl.trans (hfreq l j _ (Band.lo_mem _))),?_,?_⟩
  · refine ⟨he,hf,hP,hgen,hi,?_,fun _ _ _ _ => hn.le,
      fun l j => hfreq l j _ (Band.lo_mem _),hp,hs,hT.le,ht⟩
    intro l j
    simpa only [fill, Finset.mem_singleton, Set.iUnion_iUnion_eq_left] using hcover
  · exact he' hp hs (show markerCost R v ≤ (Polynomial.C (markerCost R v)).eval G by simp)

set_option maxHeartbeats 850000 in
/-- With one freely placed band, no growth hypothesis on the old
alphabet or marker counts is needed. The fee is absorbed by the choice
of frequency. The old and new queries evaluate different outputs. -/
theorem free_period (v : FinPlace K) (he : v.e = 1) (hf : v.f = 1)
    (hP : ∀ l, (R l).P = ⨅ j, v.asIdeal.comap ((R l).g j))
    (hgen : ∀ l, (R l).P = Ideal.span {(R l).c})
    (hi : ∀ l, independent (R l) v) (hT : 0 < T)
    {c : LeafPath t → 𝓞 K} (hc : Layout R ta idx v c)
    (hH : 0 ≤ H) (hdepth : 3 ^ t.height * H ≤ T)
    {ε m Z : ℝ} (heps : 0 < ε) (hm : 0 < m) (hZ : 0 < Z) :
    ∃ (D : Band) (r : Original R δ ta idx B H) (r' : Enlarged (fill R D) δ ta idx B H),
      D.len = log (v.resPrime.val : ℝ) ∧ D.hi < Z ∧
      (∀ l j, D.hi < ((R l).old j).D.lo) ∧
      ∀ (S : F → Row K (X × Digits (fill R D)) (A.prod (tags (fill R D))))
        (P : System K) (N : Type) [Fintype N] (b : N → Output K (J × Fin q)),
        (∀ i, (b i).Good v.resPrime.val) → (∀ i, (b i).h ≤ H) →
        normalized R δ ta idx B r P T m b - ε <
          normalized (updated (fill R D) S) δ ta idx B r' P T m b := by
  have htol := half_pos (mul_pos heps hm)
  obtain ⟨D,M,M',G,hd,hz,hlo,h,he'⟩ := free_placement R v he hf hP hgen hi hT htol hZ
  have hc' : Layout (fill R D) ta idx v c := ⟨hc.sectors,hc.common,hc.divisor⟩
  obtain ⟨r,r',herr⟩ := choose_packets (fill R D) δ ta idx B hc' hH htol
  refine ⟨D,r,r',hd,hz,hlo,?_⟩
  intro S P N hN b hg hh
  have hlen : ∀ l j, ∑ i ∈ (fill R D l).s j, addedLen (fill R D) l j i ≤
      log (v.resPrime.val : ℝ) + 0 := by
    intro l j
    simp [fill,addedLen,hd]
  have hw := period_comparison (fill R D) δ ta idx B h hc' hH hdepth r r' P b hg hh hlen S hm
  rw [zero_mul,add_zero] at hw
  have hl := (div_lt_iff₀ hm).mpr
    ((add_lt_add_of_le_of_lt herr he').trans_eq (add_halves _))
  exact lt_of_lt_of_le (sub_lt_sub_left hl _) hw

end TwoBand.Calibration.Period
