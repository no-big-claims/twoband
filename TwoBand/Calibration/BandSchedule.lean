import TwoBand.Calibration.TiledBands
import TwoBand.Calibration.RankedSlots
import TwoBand.Calibration.SlotOrder

/-!
One translation for each candidate and each physical filler, across
all levels, pairs, and symbols. The label of a filler remembers the
(leaf,embedding) pair, not the symbol or candidate.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period
open Finset
open scoped Classical

namespace Schedule

variable {F : Type} {k e L J : ℕ} {R : ℕ → ℝ} {H S W G ε B : ℝ}
    (P : F → TilingPlan k H R)

abbrev Label (e : ℕ) := Σ f : F, ↥((P f).pieces e k)

abbrev Slot (e L J : ℕ) := LevelSlot L J (Label P e)

def clocks (k : ℕ) (R : ℕ → ℝ) (S : ℝ) : Option (Fin (k+1)) → ℝ
  | none => S
  | some i => R i.val

def phase (a : Slot P e L J) (i : Fin (k+1)) : ℝ :=
  Sum.elim (fun _ => 0) (fun b => (P b.1).target i b.2.val) a.2

def group (a : Label P e) : ℕ := groupNo a.2.val
def placeNo (a : Label P e) : ℕ := Sum.elim (fun _ => 0) (fun r => r.2.val) a.2.val

def start (t : Slot P e L J → ℝ) (l : Fin L) (f : F) (i : Filler e) :=
  if h : i ∈ (P f).pieces e k then t (l,.inr ⟨f,⟨i,h⟩⟩) else 0

def bands (t : Slot P e L J → ℝ) (l : Fin L) (j : Fin J) (f : F)
    (s : ℕ) (c ε : ℝ) : BandFamily :=
  (P f).completion s (t (l,.inl j)) (start P t l f) c ε

theorem same_blank (t : Slot P e L J → ℝ) (l : Fin L) (j j' : Fin J) (f : F)
    (c ε : ℝ) : bands P t l j f 0 c ε = bands P t l j' f 0 c ε :=
  (P f).blank_eq _ _ _ _ _

variable [Fintype F]

def run (a : Label P e) : ℕ := (Fintype.equivFin F a.1).val

/-- The slot count has no factor for the number of alternative symbols
or the number of packets. Each pair pays for each of its cuts just once. -/
theorem count (e L J : ℕ) :
    Fintype.card (Slot P e L J) =
      L * (J + ∑ f, ((P f).strip.cuts.card + k * e)) := by
  simp only [Slot,LevelSlot,Label,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_sigma,Fintype.card_coe,TilingPlan.piece_count]

/-- At fixed patterns this bound is independent of the chosen periods. -/
def countBound (e L J : ℕ) := L * (J + ∑ f, ((1 +
    ∑ s ∈ range (k+1), ((P f).pat s).starts.card) + k * e))

theorem count_le (e L J : ℕ) : Fintype.card (Slot P e L J) ≤ countBound P e L J := by
  rw [count]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (sum_le_sum
    fun f _ => Nat.add_le_add_right (P f).cut_count _) _)

structure Ordered (idx : Slot P e L J ≃ Fin (Fintype.card (Slot P e L J))) : Prop where
  level : ∀ (l l' : Fin L) x y, l < l' → idx (l,x) < idx (l',y)
  first : ∀ l j a, idx (l,.inl j) < idx (l,.inr a)
  candidates : ∀ l (j j' : Fin J), j < j' → idx (l,.inl j) < idx (l,.inl j')
  groups : ∀ l a b, group P a < group P b → idx (l,.inr a) < idx (l,.inr b)
  runs : ∀ l a b, group P a = group P b → run P a < run P b →
    idx (l,.inr a) < idx (l,.inr b)
  parts : ∀ l a b, group P a = group P b → run P a = run P b →
    placeNo P a < placeNo P b → idx (l,.inr a) < idx (l,.inr b)

/-- A single output for all candidate and symbol choices. The slot
order is increasing frequency, hence construction reads it backwards. -/
structure Placed (P : F → TilingPlan k H R) (S W G ε B : ℝ)
    (t : Slot P e L J → ℝ) where
  idx : Slot P e L J ≃ Fin (Fintype.card (Slot P e L J))
  order : Ordered P idx
  slots : RankedPlacement (clocks k R S) idx (phase P) W G ε B t
  degree : 0 < e
  margin : 0 < ε
  fit : ∀ s ≤ k, R s ≤ W

/-- A finite form of the simultaneous placement construction. The grid
data include the numerical short-window conditions. No prescribed
phases, candidate locations, or covering witnesses need to be supplied. -/
theorem simultaneous {n : ℕ} (he : 0 < e) (hR : ∀ s ≤ k, 0 < R s)
    (hW : ∀ s ≤ k, R s ≤ W)
    (D : SlotData (clocks k R S) W G ε n) (hn : Fintype.card (Slot P e L J) ≤ n) :
    ∃ t : Slot P e L J → ℝ, Nonempty (Placed P S W G ε D.bound t) := by
  obtain ⟨f,hl,hf,hc,hg,hr,hp⟩ :=
    level_order_slots L J (group P (e := e)) (run P) (placeNo P)
  have hphase : ∀ a : Slot P e L J, ∀ i, 0 ≤ phase P a i ∧
      phase P a i ≤ clocks k R S (some i) := by
    rintro ⟨l,j|b⟩ i
    · exact ⟨le_rfl,(hR _ (Nat.le_of_lt_succ i.isLt)).le⟩
    · exact (P b.1).target_bounds he (Nat.le_of_lt_succ i.isLt) b.2
  obtain ⟨t,h⟩ := (D.restrict hn).place f (phase P) hphase
  exact ⟨t,⟨⟨f,⟨hl,hf,hc,hg,hr,hp⟩,
    ⟨h.pos,fun a => (h.upper a).trans (D.bound_mono hn),h.gap,h.phases,h.inj⟩,he,D.pos,hW⟩⟩⟩

end Schedule
end TwoBand.Calibration.Period
