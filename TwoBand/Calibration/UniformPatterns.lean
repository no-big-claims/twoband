import TwoBand.Calibration.PatternInput
import TwoBand.Calibration.StripMinimum
import TwoBand.Calibration.BandSchedule

/-!
The fixed pattern data determine a common translation and a minimum
piece length before any primes are chosen. A reference array avoids
requiring the same endpoints to be re-sorted as the period varies.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {F : Type} {k : ℕ} {R : ℕ → ℝ} {H θ : ℝ} (A : F → ℕ → Finset Band)

def Exact (θ : ℝ) (P : F → TilingPlan k H R) : Prop :=
  ∀ l i, i ≤ k →
    ((P l).pat i).starts = (A l i).image (fun D => θ + log D.lo) ∧
    (∀ D ∈ A l i, ((P l).pat i).len (θ + log D.lo) = D.len) ∧
    ((P l).pat i).starts.card = (A l i).card ∧
    ((P l).pat i).mass = ∑ D ∈ A l i, D.len

lemma exact_cuts {R' : ℕ → ℝ} {H' : ℝ} {P : F → TilingPlan k H R} {Q : F → TilingPlan k H' R'}
    (h : Exact A θ P) (h' : Exact A θ Q) (f : F) : (P f).strip.cuts = (Q f).strip.cuts := by
  apply same_cuts
  · intro i hi
    exact (h f i hi).1.trans (h' f i hi).1.symm
  · intro i hi a ha
    rw [(h f i hi).1] at ha
    obtain ⟨D,hD,rfl⟩ := mem_image.mp ha
    exact ((h f i hi).2.1 D hD).trans ((h' f i hi).2.1 D hD).symm

variable [Fintype F]

def slotsNeeded (k e L J : ℕ) :=
  L * (J + ∑ f, ((1 + ∑ s ∈ range (k+1), (A f s).card) + k * e))

theorem enough_slots {P : F → TilingPlan k H R} (h : Exact A θ P) (e L J : ℕ) :
    Fintype.card (Slot P e L J) ≤ slotsNeeded A k e L J := by
  refine (count_le P e L J).trans_eq ?_
  unfold countBound slotsNeeded
  refine congrArg (fun x : ℕ => L * (J + x)) (sum_congr rfl fun f _ => ?_)
  refine congrArg (fun x : ℕ => 1 + x + k * e) (sum_congr rfl fun i hi => ?_)
  exact (h f i (Nat.le_of_lt_succ (mem_range.mp hi))).2.2.1

theorem uniform_strip (hd : ∀ l i, i ≤ k → PatternInput.Apart (A l i))
    (h0 : ∀ l, A l 0 = ∅) :
    ∃ θ C δ : ℝ, 0 < θ ∧ θ < C ∧ 0 < δ ∧
      ∀ R : ℕ → ℝ, C ≤ R 0 → (∀ i < k, R i + C < R (i+1)) →
      ∃ P : F → TilingPlan k (R 0) R, Exact A θ P ∧
        ∀ f a, a ∈ (P f).strip.cuts → δ ≤ (P f).strip.edge a - a := by
  obtain ⟨θ,C,ht,hc,_,hu⟩ := PatternInput.uniform k A hd h0
  let R' (i : ℕ) := (i + 1 : ℝ) * (C + 1)
  have he : R' 0 = C + 1 := by simp [R']
  obtain ⟨Q,hq⟩ := hu R' (by rw [he]; linarith) (by
    intro i _
    simp only [R',Nat.cast_add,Nat.cast_one]
    linarith)
  obtain ⟨δ,hδ,hl⟩ := strip_minimum (fun f => (Q f).strip.cuts) (C + 1)
    (fun f a ha => ((Q f).strip.mem a ha).2.le.trans_eq he)
  refine ⟨θ,C + 1 + 1,δ,ht,by linarith,hδ,?_⟩
  intro R hR hg
  obtain ⟨P,hp⟩ := hu R (by linarith) (fun i hi => by linarith only [hg i hi])
  exact ⟨P,hp,fun f a ha => hl hR f (P f).strip (exact_cuts A hp hq f) a ha⟩

end TwoBand.Calibration.Period.Schedule
