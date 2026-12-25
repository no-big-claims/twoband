import TwoBand.Calibration.LevelSteps

/-!
# Uniform rounding and height caps for a whole level

Count the distinct compressed cuts directly on the original bands.
Changing the common translation moves all of these cuts together.
There is just one possible additional cut at the origin. This gives
one integer independent of the periods, primes, shifts and candidates.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule

open Real NumberField Finset OAI.NumberTheory.Beal
open scoped Classical

variable {F K Y : Type} {k e L J s : ℕ} {u v τ ξ C θ δ W G ε C₀ : ℝ}
    {A : F → ℕ → Finset Band}

/-- Cut locations before translating the pattern by θ. Coincident
cuts from different symbols count just once. -/
def rawCuts (A : F → ℕ → Finset Band) (k : ℕ) (f : F) : Finset ℝ :=
  (range (k+1)).biUnion fun i => (A f i).image fun D =>
    log D.lo - ∑ E ∈ A f i with E.lo < D.lo, E.len

def tileLimit (A : F → ℕ → Finset Band) (k e : ℕ) (f : F) (s : ℕ) : ℕ :=
  (A f s).card + ((rawCuts A k f).card + 1 + s * e)

section
variable {H : ℝ} {R : ℕ → ℝ} {P : F → TilingPlan k H R}

theorem Exact.cuts (h : Exact A θ P) (f : F) :
    (P f).strip.cuts = insert 0 ((rawCuts A k f).image (θ + ·)) := by
  rw [rawCuts,biUnion_image]
  apply congrArg (insert (0 : ℝ))
  apply biUnion_congr rfl
  intro i hi
  obtain ⟨hs,hl,hcard,_⟩ := h f i (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [hs] at hcard
  rw [hs,image_image,image_image]
  apply image_congr
  intro D _
  simp only [Function.comp_apply, Pattern.shrink, Pattern.beforeLen, Pattern.left,
    sum_filter, hs, sum_image (card_image_iff.mp hcard), add_lt_add_iff_left]
  rw [← add_sub_assoc]
  refine congrArg ((θ + log D.lo) - ·) (sum_congr rfl fun E hE => ?_)
  simp only [hl E hE,log_lt_log_iff E.pos D.pos]

theorem Exact.tiles_le (h : Exact A θ P) (f : F) (hs : s ≤ k) :
    ((P f).tiles e s).card ≤ tileLimit A k e f s := by
  rw [TilingPlan.tiles,card_disjSum,(h f s hs).2.2.1,TilingPlan.piece_count,h.cuts f,tileLimit]
  exact Nat.add_le_add_left (Nat.add_le_add_right
    (card_insert_le _ _ |>.trans (Nat.add_le_add_right card_image_le _)) _) _

theorem Exact.tiles_eq (h : Exact A θ P) (f : F) (hs : s ≤ k)
    (ht : 0 ∉ (rawCuts A k f).image (θ + ·)) :
    ((P f).tiles e s).card = tileLimit A k e f s := by
  rw [TilingPlan.tiles,card_disjSum,(h f s hs).2.2.1,TilingPlan.piece_count,h.cuts f,
    card_insert_of_notMem ht,card_image_of_injective _ (add_right_injective θ),tileLimit]

end

variable [Fintype F]

/-- At least one unit is needed for singleton steps. -/
def roundingUnits (A : F → ℕ → Finset Band) (k e : ℕ) : ℕ :=
  max 1 (univ.sup fun f => (range (k+1)).sup (tileLimit A k e f))

theorem roundingUnits_le {n : ℕ} :
    roundingUnits A k e ≤ n ↔ 1 ≤ n ∧ ∀ f s, s ≤ k → tileLimit A k e f s ≤ n := by
  simp only [roundingUnits,max_le_iff,Finset.sup_le_iff,mem_univ,forall_true_left,mem_range,
    Nat.lt_succ_iff]

/-- Exact minimum integer coefficient for a pattern family when no
translated cut coincides with the left boundary. -/
theorem Exact.rounding_minimum {H : ℝ} {R : ℕ → ℝ} {P : F → TilingPlan k H R}
    (h : Exact A θ P) (ht : ∀ f, 0 ∉ (rawCuts A k f).image (θ + ·)) {n : ℕ} :
    roundingUnits A k e ≤ n ↔ 1 ≤ n ∧ ∀ f s, s ≤ k → ((P f).tiles e s).card ≤ n := by
  rw [roundingUnits_le]
  exact and_congr_right fun _ => forall_congr' fun f => forall_congr' fun s =>
    forall_congr' fun hs => by rw [h.tiles_eq f hs (ht f)]

theorem Exact.amount_le {H : ℝ} {R : ℕ → ℝ} {P : F → TilingPlan k H R}
    (h : Exact A θ P) (f : F) (hs : s ≤ k) (hε : 0 ≤ ε) :
    amount P e s f ε ≤ 2 * ε * (roundingUnits A k e : ℝ) := by
  have hn := (roundingUnits_le (A := A) (k := k) (e := e)).mp le_rfl
  have hcard := (h.tiles_le (e := e) f hs).trans (hn.2 f s hs)
  rw [amount,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity)

variable [Field K] [NumberField K] {bad : Finset ℕ}
    {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : Assembly A k L J bad g σ θ δ u v τ ξ W G ε C₀}

theorem Assembly.run_lower (U : Assembly A k L J bad g σ θ δ u v τ ξ W G ε C₀)
    (b : F × Fin k) : u / 2 / e ≤ (U.q b).val.lp :=
  (U.Z.runs b.1 b.2.val b.2.isLt).trans (U.window b).1

namespace Route
variable (r : Route U Y) {T : ℝ} {err : ℝ → ℝ}

theorem final_lower (f : F) (hbase : u / 2 / e ≤ periods (lp K bad) U.Z.p 0) :
    u / 2 / e ≤ r.finalPrime.lp := by
  have h := (U.Z.P f).period_le (Nat.le_of_lt_succ r.symbol.isLt)
  rw [periods_at _ _ r.symbol] at h
  exact hbase.trans h

theorem bounds_of_lower (hfinal : u / 2 / e ≤ r.finalPrime.lp)
    (hshift : ∀ y, ShiftOK C G ε (r.shift y)) (hoffset : ∀ f, ShiftOK C G ε (r.offset f))
    (hr : 2 * ε * (roundingUnits A k e : ℝ) ≤ err G)
    (hT : 0 ≤ T) (hcap : T ≤ exp (G/2) * (u / 2 / e)) :
    r.Bounds C T err := by
  have hε := U.Z.placed.margin.le
  have h1 : (1 : ℝ) ≤ (roundingUnits A k e : ℝ) := by
    exact_mod_cast ((roundingUnits_le (A := A) (k := k) (e := e)).mp le_rfl).1
  exact ⟨hshift,hoffset,fun y i => (U.Z.actual.amount_le (r.source y i)
    (Nat.le_of_lt_succ r.symbol.isLt) hε).trans hr,
    (le_mul_of_one_le_right (by positivity) h1).trans hr,hT,
    hcap.trans (mul_le_mul_of_nonneg_left hfinal (exp_pos _).le),
    fun b => hcap.trans (mul_le_mul_of_nonneg_left (U.run_lower b) (exp_pos _).le)⟩

/-- Two scalar inequalities suffice across all levels and symbols,
once a common interval for the shifts and the base period are fixed. -/
theorem bounds_of_common (f : F) (hbase : u / 2 / e ≤ periods (lp K bad) U.Z.p 0)
    (hshift : ∀ y, ShiftOK C G ε (r.shift y)) (hoffset : ∀ f, ShiftOK C G ε (r.offset f))
    (hr : 2 * ε * (roundingUnits A k e : ℝ) ≤ err G)
    (hT : 0 ≤ T) (hcap : T ≤ exp (G/2) * (u / 2 / e)) :
    r.Bounds C T err :=
  r.bounds_of_lower (r.final_lower f hbase) hshift hoffset hr hT hcap

end Route
end TwoBand.Calibration.Period.Schedule
