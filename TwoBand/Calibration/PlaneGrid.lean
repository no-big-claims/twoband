import TwoBand.Calibration.PeriodPackets
import OAI.NumberTheory.Beal.ProbeCalculus.Partition

/-!
# Finite grids for a plane tap

Split the sector into pieces on which the affine temperature has
oscillation at most ε. The clipped maximum on each piece is a
constant tap height. These masked readings dominate the original
reading and are themselves dominated by its vertical ε-shift.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period

open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open scoped BigOperators Classical

private theorem fine_partition (J : Sector) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset Sector, J.Partition S ∧ ∀ K ∈ S, K.hi - K.lo ≤ δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((J.hi - J.lo) / δ)
  have hw := (div_lt_iff₀ hδ).mp hn
  clear hn
  induction n generalizing J with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hw
    exact (not_lt.mpr J.lt.le (sub_neg.mp hw)).elim
  | succ n ih =>
    by_cases h : J.hi - J.lo ≤ δ
    · exact ⟨{J}, Sector.partition_singleton J, by simpa using h⟩
    let A : Sector := ⟨J.lo, J.lo + δ, by linarith⟩
    let B : Sector := ⟨J.lo + δ, J.hi, by linarith⟩
    have hs : J.Split A B := ⟨rfl,rfl,rfl⟩
    rw [Nat.cast_succ, add_mul, one_mul] at hw
    obtain ⟨S, hS, hsize⟩ := ih B (by dsimp [B]; linarith)
    refine ⟨insert A S, hs.bisect.insert hS, fun K hK => ?_⟩
    rcases Finset.mem_insert.mp hK with rfl | hk
    · dsimp [A]; linarith
    · exact hsize K hk

/-- A fixed finite approximation independent of model, alphabet, and observations. -/
theorem plane_grid (J : Sector) (p : Plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset Sector) (d : Sector → ℝ), J.Partition S ∧
      ∀ K ∈ S, 0 ≤ d K ∧ ∀ r ∈ K,
        temp r p ≤ d K ∧ d K ≤ max (temp r p) 0 + ε := by
  let δ := ε / (|p 0| + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : |p 0| * δ ≤ ε := by
    refine le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le) ?_
    exact (mul_div_cancel₀ _ (by positivity : |p 0| + 1 ≠ 0)).le
  obtain ⟨S,hS,hsize⟩ := fine_partition J hδ
  let v (K : Sector) := if 0 ≤ p 0 then K.hi else K.lo
  refine ⟨S, fun K => max (temp (v K) p) 0, hS, fun K hK => ⟨le_max_right .., ?_⟩⟩
  intro r hr
  have hv : v K ∈ K := by unfold v; split <;> simp
  have hdist : |v K - r| ≤ δ := by
    rw [abs_le]
    constructor <;> linarith [hv.1, hv.2, hr.1, hr.2, hsize K hK]
  have hle : temp r p ≤ temp (v K) p := by
    unfold temp v
    split
    · exact add_le_add_left (mul_le_mul_of_nonneg_left hr.2 ‹_›) _
    · exact add_le_add_left (mul_le_mul_of_nonpos_left hr.1 (le_of_not_ge ‹_›)) _
  refine ⟨hle.trans (le_max_left ..), max_le ?_ (add_nonneg (le_max_right ..) hε.le)⟩
  have hub : p 0 * (v K - r) ≤ ε := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hdist (abs_nonneg _)).trans he
  refine le_trans ?_ (add_le_add_left (le_max_left (temp r p) 0) ε)
  unfold temp
  linarith

open Probe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
  {J : Sector} {p : Plane} {ε : ℝ} {S : Finset Sector} {d : Sector → ℝ}

/-- The finite join of the cell readings, each taken over the zero tap. -/
def plane_probe (hS : J.Partition S) (d : Sector → ℝ) : Probe L J X :=
  S.sup' hS.nonempty fun K => mask K 0 (up (d K))

/-- The order bounds do not depend on the alphabet size or its tags. -/
theorem plane_sandwich (hε : 0 ≤ ε) (hS : J.Partition S)
    (hd : ∀ K ∈ S, 0 ≤ d K ∧ ∀ r ∈ K,
      temp r p ≤ d K ∧ d K ≤ max (temp r p) 0 + ε) :
    (tap 0 ⊔ tap p : Probe L J X) ≤ plane_probe hS d ∧
      (plane_probe hS d : Probe L J X) ≤ (tap 0 ⊔ tap p).shift (up ε) := by
  constructor
  · refine (le_partition hS).mpr fun K hK => ?_
    have hk := hS.le hK
    have hm : (mask K 0 (up (d K)) : Probe L J X) ≤ plane_probe hS d :=
      Finset.le_sup' (fun U => mask U 0 (up (d U))) hK
    refine le_trans ?_ (res_mono hk hm)
    rw [res_sup _ _ hk, res_tap _ hk, res_tap _ hk, res_mask _ _ hk]
    exact sup_le (tap_mono fun _ _ => by simpa using (hd K hK).1)
      (tap_mono fun r hr => by simpa using ((hd K hK).2 r hr).1)
  · rw [shift_sup, shift_tap, shift_tap, zero_add]
    have h0 : (tap 0 : Probe L J X) ≤ tap (up ε) ⊔ tap (p + up ε) :=
      le_sup_of_le_left (tap_mono fun _ _ => by simpa using hε)
    refine Finset.sup'_le _ _ fun K hK => ?_
    have hk := hS.le hK
    apply (focus_le_iff hk h0).mpr
    rw [res_sup _ _ hk, res_tap _ hk, res_tap _ hk]
    rcases le_or_gt (d K) ε with h | h
    · exact le_sup_of_le_left (tap_mono fun _ _ => by simpa using h)
    · apply le_sup_of_le_right
      refine tap_mono fun r hr => ?_
      have ht := ((hd K hK).2 r hr).2
      have hp : 0 ≤ temp r p := by
        by_contra! hneg
        rw [max_eq_right hneg.le] at ht
        linarith
      simpa only [temp_up, temp_add, max_eq_left hp] using ht

theorem plane_probe_read {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    {A : ∀ i, Env (Y i)} {f : ∀ i, Y i → X i} (hS : J.Partition S) (d : Sector → ℝ)
    (hf : ∀ᶠ i in u, (A i).Typed J (f i)) :
    ((plane_probe hS d : Probe L J X).read f : Read L A) =
      S.sup fun K => (mask K 0 (up (d K)) : Probe L J X).read f := by
  apply Read.ext
  intro W x hx
  simp only [plane_probe, World.sees_read hf, World.has_sup', World.sees_finset_sup,
    hx, true_and]

end TwoBand.Calibration.Period
