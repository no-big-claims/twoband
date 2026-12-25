import TwoBand.Calibration.PeriodCost

/-!
A one-period construction at an arbitrarily small error. This case is
free to place the next band. It does not impose the simultaneous common
fillers or disjointness of several prescribed patterns from §7.4.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period
open Real NumberField Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical
open scoped Topology

variable {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ T : ℝ} {F X : Type} [Fintype F] {A : Env X}

def fill (R : F → Row K X A) (D : Band) (l : F) : Row K X A :=
  { R l with s := fun _ => {0}, D := fun _ _ => D }

theorem band_exists (v : FinPlace K) (hκ : 0 < κ) (hT : 0 < T) {M : ℝ} (hM : 0 < M) :
    ∃ D : Band, D.len = log (v.resPrime.val : ℝ) ∧ D.hi < M ∧
      Covers (v.resPrime.val : ℝ) D ∧
      ∀ u ∈ D, u * T ≤ κ * log (v.resPrime.val : ℝ) := by
  let p := (v.resPrime.val : ℝ)
  have hp : 1 < p := by unfold p; exact_mod_cast v.resPrime.property.one_lt
  have hp0 := zero_lt_one.trans hp
  let a := min (M / 2) (κ * log p / T)
  have ha : 0 < a := lt_min (half_pos hM) (div_pos (mul_pos hκ (log_pos hp)) hT)
  have hlo : 0 < a / p := div_pos ha hp0
  let D : Band := ⟨a / p, a, hlo, div_lt_self ha hp⟩
  refine ⟨D, ?_, (min_le_left _ _).trans_lt (half_lt_self hM),
    D.covers hp (mul_div_cancel₀ _ hp0.ne').le, ?_⟩
  · change log (a / (a / p)) = log p
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ ha.ne']
  · intro u hu
    exact (le_div_iff₀ hT).mp (hu.2.le.trans (min_le_right _ _))

theorem common_lower (R : F → Row K X A) :
    ∃ M : ℝ, 0 < M ∧ ∀ l j u, u ∈ ((R l).old j).D → M ≤ u := by
  have h : ∀ᶠ M : ℝ in 𝓝[>] (0:ℝ), ∀ l j, M < ((R l).old j).D.lo := by
    refine eventually_all.mpr fun l => eventually_all.mpr fun j => ?_
    exact (gt_mem_nhds ((R l).old j).D.pos).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ M : ℝ in 𝓝[>] (0:ℝ), 0 < M := self_mem_nhdsWithin
  obtain ⟨M,hpos,hM⟩ := (hpos.and h).exists
  exact ⟨M,hpos,fun l j _ hu => (hM l j).le.trans hu.1⟩

theorem small_error (R : F → Row K X A) (L e : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ κ * e + restoration R (κ * L) < ε := by
  let a := e + restoration R L
  let κ := ε / (|a| + 1)
  have hκ : 0 < κ := div_pos he (by positivity)
  have heq : restoration R (κ * L) = κ * restoration R L := by
    unfold restoration
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨κ,hκ,?_⟩
  rw [heq, ← mul_add]
  exact (mul_lt_mul_of_pos_left ((le_abs_self a).trans_lt (lt_add_one _)) hκ).trans_eq
    (div_mul_cancel₀ _ (by positivity))

omit [NumberField K] in
lemma pull_taps {Y : Type} {B : Env Y} {f : Y → X} (hf : B.Local A f)
    {t : Test K A} (ht : t.Taps) : (t.pull hf).Taps := by
  induction t using Test.induct2 with
  | zero => simp [Test.Taps]
  | tap =>
    rw [Test.tap,Test.pull_run,Cmd.pull]
    exact Test.all_tap _ _ _
  | win => simp [Test.Taps] at ht
  | add a b ha hb =>
    obtain ⟨h₁,h₂⟩ := (Test.all_add _ _ _).mp ht
    rw [map_add]
    exact (Test.all_add _ _ _).mpr ⟨ha h₁,hb h₂⟩

variable [Finite X] [Nonempty X]

/-- For old markers and an arbitrary unchanged tap list, add one full
period at every requested place, strictly below all old bands.
Both the band and the scale are chosen independently of the tap list.
The cold price increases by the entire fresh capacity up to ε. -/
theorem one_period [Profiles] (P : System K) (R : F → Row K X A)
    (v : FinPlace K) (he : v.e = 1) (hf : v.f = 1)
    (hP : ∀ l, (R l).P = ⨅ j, v.asIdeal.comap ((R l).g j))
    (hgen : ∀ l, (R l).P = Ideal.span {(R l).c})
    (hi : ∀ l, independent (R l) v) (hT : 0 < T) {ε : ℝ} (heps : 0 < ε) :
    ∃ D : Band, D.len = log (v.resPrime.val : ℝ) ∧
      (∀ l j, D.hi < ((R l).old j).D.lo) ∧
      ∀ t : Test K A, t.Taps →
        P.C.cost (before R T + t) +
            (∑ l, (R l).I.mass * T * ((R l).k * log (v.resPrime.val : ℝ))) - ε <
          P.C.cost (afterStep (fill R D) T + t.pull Env.local_fst) := by
  obtain ⟨M,hM,hfreq⟩ := common_lower R
  obtain ⟨κ,hκ,hsmall⟩ := small_error R (log (v.resPrime.val : ℝ) / M)
    ((before R T).fee / v.place.weight) heps
  obtain ⟨D,hd,hlo,hcover,hspan⟩ := band_exists v hκ hT hM
  have hg (l : F) : (fill R D l).Good v κ T M := by
    obtain ⟨hc,hdiv⟩ := principal (R l) v (hP l) (hgen l)
    refine ⟨hP l,hc,hdiv,?_,fun _ _ _ => hspan,hfreq l⟩
    intro j
    simpa only [fill, Finset.mem_singleton, Set.iUnion_iUnion_eq_left] using hcover
  have hv : capacity (fill R D) T =
      ∑ l, (R l).I.mass * T * ((R l).k * log (v.resPrime.val : ℝ)) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [volume _ (hg l) hf (hi l)]
    rfl
  refine ⟨D,hd,fun l j => hlo.trans_le (hfreq l j _ (Band.lo_mem _)),fun t ht => ?_⟩
  have h := cold (fill R D) P hκ hM zero_lt_one hT.le hg he hf ht
    (pull_taps Env.local_fst ht) (supplies_pull _ _ _ _ _)
    (C := 0) (C' := capacity (fill R D) T) (δ := 0) (by simp)
  rw [hv,sub_zero,add_zero,div_one,div_one,div_one] at h
  rw [← mul_div_assoc κ _ M] at hsmall
  change P.C.cost (before R T + t) -
    (κ * ((before R T).fee / v.place.weight) +
      restoration R (κ * log (v.resPrime.val : ℝ) / M)) ≤ _ at h
  linarith only [h,hsmall]

end TwoBand.Calibration.Period
