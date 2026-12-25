import TwoBand.Calibration.PeriodPackets
import TwoBand.Calibration.PeriodAlphabet

/-!
# Carrying marker lists to the next period

Index the old list and every newly added occurrence by a disjoint sum.
Flattening that sum preserves multiplicities, even if some marker values
coincide. The next step therefore starts with the very same test, alphabet
and transformed input that the preceding step produced.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period

open NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
    {X : Type} {A : Env X} {F : Type} [Fintype F]

namespace Row

variable (r : Row K X A)

/-- A separate index for each occurrence, independent of marker equality. -/
abbrev Occurrence := Fin r.n ⊕ Σ j : Fin r.k, ↥(r.s j)

def markerAt : r.Occurrence → Marker K
  | .inl i => r.old i
  | .inr ⟨j,i⟩ => ⟨r.g j, r.D j i.1⟩

def flattened (i : Fin (Fintype.card r.Occurrence)) : Marker K :=
  r.markerAt ((Fintype.equivFin r.Occurrence).symm i)

/-- Any additive count of markers after flattening is the previous count
plus that of every inserted occurrence. -/
theorem sum_flattened {Z : Type} [AddCommMonoid Z] (f : Marker K → Z) :
    ∑ i, f (r.flattened i) =
      (∑ i, f (r.old i)) + ∑ j, ∑ i ∈ r.s j, f ⟨r.g j,r.D j i⟩ := by
  refine ((Fintype.equivFin r.Occurrence).symm.sum_comp (fun i => f (r.markerAt i))).trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  apply congrArg ((∑ i, f (r.old i)) + ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_attach (r.s j) (fun i => f ⟨r.g j, r.D j i⟩)

theorem forall_flattened (P : Marker K → Prop) :
    (∀ i, P (r.flattened i)) ↔
      (∀ i, P (r.old i)) ∧ ∀ j, ∀ i ∈ r.s j, P ⟨r.g j,r.D j i⟩ := by
  rw [show (∀ i, P (r.flattened i)) ↔ ∀ m : r.Occurrence, P (r.markerAt m) from
    ⟨fun h m => by simpa [flattened] using h (Fintype.equivFin r.Occurrence m),
      fun h _ => h _⟩]
  exact ⟨fun h => ⟨fun i => h (.inl i), fun j i hi => h (.inr ⟨j,i,hi⟩)⟩,
    fun h => Sum.rec (fun i => h.1 i) (fun i => h.2 i.1 i.2.1 i.2.2)⟩

end Row

variable (R : F → Row K X A) (N : F → Row K (X × Digits R) (A.prod (tags R)))

/-- Use the next residue data while retaining the actual enlarged alphabet,
coordinate signals, sectors and all marker occurrences. -/
def updated (l : F) : Row K (X × Digits R) (A.prod (tags R)) :=
  { N l with
    I := (R l).I
    z := (R l).change (fun d => d l)
    typed := (R l).change_typed (component R l)
    n := Fintype.card (R l).Occurrence
    old := (R l).flattened }

@[simp] theorem updated_I (l : F) : (updated R N l).I = (R l).I := rfl
@[simp] theorem updated_z (l : F) :
    (updated R N l).z = (R l).change (fun d => d l) := rfl
@[simp] theorem updated_n (l : F) :
    (updated R N l).n = Fintype.card (R l).Occurrence := rfl
@[simp] theorem updated_old (l : F) :
    (updated R N l).old = (R l).flattened := rfl
@[simp] theorem updated_P (l : F) : (updated R N l).P = (N l).P := rfl
@[simp] theorem updated_c (l : F) : (updated R N l).c = (N l).c := rfl
@[simp] theorem updated_rep (l : F) : (updated R N l).rep = (N l).rep := rfl
@[simp] theorem updated_k (l : F) : (updated R N l).k = (N l).k := rfl
@[simp] theorem updated_g (l : F) : (updated R N l).g = (N l).g := rfl
@[simp] theorem updated_s (l : F) : (updated R N l).s = (N l).s := rfl
@[simp] theorem updated_D (l : F) : (updated R N l).D = (N l).D := rfl

theorem before_updated (T : ℝ) : before (updated R N) T = afterStep R T := by
  refine Finset.sum_congr rfl fun l _ => ?_
  exact (R l).sum_flattened (fun m => test ((R l).change_typed (component R l)) m T)

theorem input_updated {t : GateTree} {k q : ℕ} (δ : 𝓞 K)
    (idx : LeafPath t → Fin k → F) (B : LeafPath t → Matrix (Fin q) (Fin k) (𝓞 K)) :
    input δ (updated R N) idx B = enlargedInput δ R idx B := rfl

theorem updated_count (l : F) :
    (updated R N l).n = (R l).n + ∑ j, ((R l).s j).card := by
  simp only [updated_n, Row.Occurrence, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_sigma, Fintype.card_coe]

theorem restoration_updated (a : ℝ) :
    restoration (updated R N) a = restoration R a +
      ∑ l, ∑ j, ∑ i ∈ (R l).s j, (R l).I.mass * ((R l).D j i).len * a := by
  unfold restoration
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ =>
    (R l).sum_flattened (fun m => (R l).I.mass * m.D.len * a)

variable {v : FinPlace K} {κ T M M' : ℝ}

@[simp] theorem independent_updated (l : F) :
    independent (updated R N l) v ↔ independent (N l) v := Iff.rfl

/-- Nothing else is needed for recovery of all coordinates on the enlarged
alphabet once the old alphabet was presented by its rows. -/
theorem updated_presents (hp : Presents R) (hg : ∀ l, (R l).Good v κ T M) :
    Presents (updated R N) :=
  fun I x y h => (values_rel hp hg I x y).mpr h

/-- For the next step it is the lower bound on both parts of the carried
list that matters. Only the new residue and band data are taken from the next row. -/
theorem updated_good (l : F) (hg : (N l).Good v κ T M')
    (hold : ∀ i, ∀ u ∈ ((R l).old i).D, M ≤ u)
    (hadded : ∀ j, ∀ i ∈ (R l).s j, ∀ u ∈ (R l).D j i, M ≤ u) :
    (updated R N l).Good v κ T M := by
  refine ⟨hg.hP,hg.hp,hg.hdiv,hg.hcov,hg.hT,?_⟩
  exact ((R l).forall_flattened (fun m => ∀ u ∈ m.D, M ≤ u)).mpr ⟨hold,hadded⟩

/-- Total marker capacity already charged at common height T. -/
def budget (T : ℝ) : ℝ :=
  ∑ l, (R l).I.mass * T * ∑ i, ((R l).old i).D.len

def addedLen (l : F) (j : Fin (R l).k) (i : ℕ) : ℝ := ((R l).D j i).len

theorem budget_updated (T : ℝ) :
    budget (updated R N) T = budget R T + debit R T (addedLen R) := by
  unfold budget debit
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_add]
  exact congrArg ((R l).I.mass * T * ·) ((R l).sum_flattened (fun m => m.D.len))

theorem restoration_eq_budget (a : ℝ) : restoration R a = budget R a := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end TwoBand.Calibration.Period
