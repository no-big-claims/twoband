import TwoBand.Calibration.CommonTiling
import TwoBand.Calibration.LogCover
import TwoBand.Calibration.BandFamily

/-!
Enlarge the common tiling after placement. Each prescribed interval moves
with the same candidate. Each filler has its own location, independent
of both the symbol and the candidate. The unused runs are added singly.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {k e s : ℕ} {H : ℝ} {R : ℕ → ℝ} {ε p : ℝ}

def placedStart (t : ℝ) (u : Filler e → ℝ) : Tile e → ℝ :=
  Sum.elim (fun a => t + a) u

namespace TilingPlan
variable (P : TilingPlan k H R)

/-- An inactive filler may be assigned any phase. -/
def target (s : ℕ) (i : Filler e) := if i ∈ P.pieces e s then P.dest s i else 0

lemma target_bounds (he : 0 < e) (hs : s ≤ k) (i : Filler e) :
    0 ≤ P.target s i ∧ P.target s i ≤ R s := by
  rw [target]
  split
  next h =>
    obtain ⟨hl,hd,hu⟩ := P.piece_bounds he hs i h
    exact ⟨hd,(le_add_of_nonneg_right hl.le).trans hu⟩
  next => exact ⟨le_rfl,P.pos.le.trans (P.period_le hs)⟩

def completion (s : ℕ) (t : ℝ) (u : Filler e → ℝ) (c ε : ℝ) : BandFamily :=
  BandFamily.enc (P.tiles e s) (fun i => logBand (placedStart t u i + c) (P.size s i) ε)

theorem blank_eq (t t' : ℝ) (u : Filler e → ℝ) (c ε : ℝ) :
    P.completion 0 t u c ε = P.completion 0 t' u c ε := by
  unfold completion BandFamily.enc
  congr 1
  funext n
  split
  next h =>
    let i := (P.tiles e 0).equivFin.symm ⟨n,h⟩
    have heq : placedStart t u i = placedStart t' u i := by
      obtain ⟨a,ha,ha'⟩|⟨a,_,ha'⟩ := mem_disjSum.mp i.property
      · rw [P.blank] at ha
        exact False.elim (notMem_empty _ ha)
      · rw [← ha']; rfl
    change logBand (placedStart t u i + c) _ _ = logBand (placedStart t' u i + c) _ _
    rw [heq]
  next => rfl

theorem completion_sum (he : 0 < e) (hs : s ≤ k) (t : ℝ) (u : Filler e → ℝ)
    (c : ℝ) (hε : 0 ≤ ε) :
    let b := P.completion s t u c ε
    ∑ i ∈ range b.n, (b.D i).len = R s + (P.tiles e s).card * (2 * ε) := by
  dsimp only [completion]
  rw [BandFamily.sum_enc _ _ Band.len]
  exact (logBand_sum (placedStart t u) c hε (P.sizes_pos he hs)).trans
    (congrArg (· + (P.tiles e s).card * (2 * ε)) (P.total he s))

theorem completion_good (he : 0 < e) (hs : s ≤ k) (hp : 1 < p) (hR : R s = log p)
    {t B : ℝ} {u : Filler e → ℝ} (c : ℝ) (hε : 0 ≤ ε)
    (ht : ∃ z : ℤ, |t - z * R s| ≤ ε)
    (hu : ∀ i ∈ P.pieces e s, ∃ z : ℤ, |u i - P.target s i - z * R s| ≤ ε)
    (hB : ∀ i ∈ P.tiles e s, placedStart t u i + P.size s i ≤ B) :
    (P.completion s t u c ε).Good p ((P.tiles e s).card * (2 * ε)) (exp (B + c + ε)) := by
  have pos := P.sizes_pos he hs
  refine BandFamily.good_enc _ _ (logBand_covers (ideal := P.ideal s) c hp hε pos ?_ ?_) ?_ ?_
  · rw [← hR]; exact P.covers he hs
  · rw [← hR]
    rintro (a|a) ha
    · obtain ⟨z,hz⟩ := ht
      refine ⟨z,?_⟩
      change |t + a - a - _| ≤ ε
      rwa [add_sub_cancel_right]
    · have h := inr_mem_disjSum.mp ha
      simpa only [target,ite_eq_left h,placedStart,ideal,Sum.elim_inr] using hu a h
  · rw [logBand_sum (placedStart t u) c hε pos,P.total he s,hR]
  · intro i hi
    rw [logBand_hi _ (pos i hi) hε, exp_le_exp]
    linarith only [hB i hi]

end TilingPlan

/-- Each remaining run piece is a separate step, for a log prime just
above its nominal length. No phase is required at that prime. -/
def alone (t u c ε : ℝ) : BandFamily :=
  BandFamily.enc ({0} : Finset ℕ) (fun _ => logBand (t + c) u ε)

theorem alone_good (t c : ℝ) {u : ℝ} (hp : 1 < p) (hε : 0 ≤ ε)
    (hu : 0 < u) (hl : u ≤ log p) (hh : log p ≤ u + 2 * ε) :
    (alone t u c ε).Good p (2 * ε) (exp (t + u + c + ε)) := by
  apply BandFamily.good_enc
  · simpa only [mem_singleton, Set.iUnion_iUnion_eq_left] using logBand_single (t + c) hp hε hu hh
  · rw [sum_singleton,logBand_len _ hu hε]
    exact add_le_add_left hl _
  · intro i _
    rw [logBand_hi _ hu hε,exp_le_exp]
    exact le_of_eq (by ring)

end TwoBand.Calibration.Period
