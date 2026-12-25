import Mathlib.LinearAlgebra.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# Scalar packet filtrations

All isomorphisms below are common to every slot and every level. The levels of
the first and second blocks are respectively an intersection and a projection.
The middle terms when composing two such splits need not be orthogonal direct
sums. We construct their filtration by projection before splitting them again.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace TwoBand.Height.ScalarRouting

abbrev Profile (G : Type) := G → ℝ → ℝ
abbrev Level (G : Type) := G × ℝ × ℝ

structure Space (E G : Type) [Field E] where
  V : Type
  [add : AddCommGroup V]
  [modE : Module E V]
  level : Level G → Submodule E V

attribute [instance] Space.add Space.modE

variable {E G : Type} [Field E]

abbrev pair (A B : Space E G) : Space E G where
  V := A.V × B.V
  level := fun z => (A.level z).prod (B.level z)

local infixr:30 " ⊙ " => pair

abbrev empty (E G : Type) [Field E] : Space E G where
  V := Fin 0 → E
  level := fun _ => ⊤

abbrev line (E : Type) [Field E] (q : Profile G) : Space E G where
  V := E
  level := fun z => if z.2.2 ≤ q z.1 z.2.1 then ⊤ else ⊥

/-- A common coordinate map identifies A with a subspace and B with
its quotient, exactly at every level. -/
def Cut (U A B : Space E G) : Prop :=
  ∃ f : (A.V × B.V) ≃ₗ[E] U.V,
    (∀ z a, f (a, 0) ∈ U.level z ↔ a ∈ A.level z) ∧
    (∀ z b, (∃ a, f (a, b) ∈ U.level z) ↔ b ∈ B.level z)

variable {U A B H K : Space E G}

theorem cut_pair (A B : Space E G) : Cut (A ⊙ B) A B := by
  refine ⟨LinearEquiv.refl E _, ?_, ?_⟩
  · intro z a
    exact ⟨And.left, fun h => ⟨h, (B.level z).zero_mem⟩⟩
  · intro z b
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨0, (A.level z).zero_mem, h⟩⟩

theorem Cut.reindex (h : Cut U A B) (e : U.V ≃ₗ[E] H.V)
    (he : ∀ z x, e x ∈ H.level z ↔ x ∈ U.level z) : Cut H A B := by
  obtain ⟨f, hl, hr⟩ := h
  refine ⟨f.trans e, fun z a => (he z _).trans (hl z a), ?_⟩
  intro z b
  exact (exists_congr fun _ => he z _).trans (hr z b)

theorem Cut.fresh_left (h : Cut U A B) (D : Space E G) :
    Cut (U ⊙ D) (A ⊙ D) B := by
  obtain ⟨f, hl, hr⟩ := h
  let e : ((A.V × D.V) × B.V) ≃ₗ[E] U.V × D.V := {
    toFun := fun p => (f (p.1.1, p.2), p.1.2)
    invFun := fun p => (((f.symm p.1).1, p.2), (f.symm p.1).2)
    left_inv := fun _ => by simp
    right_inv := fun _ => by simp
    map_add' := fun p q => by
      exact Prod.ext (f.map_add (p.1.1, p.2) (q.1.1, q.2)) rfl
    map_smul' := fun c p => Prod.ext (f.map_smul c (p.1.1, p.2)) rfl
  }
  refine ⟨e, ?_, ?_⟩
  · intro z p
    exact and_congr (hl z p.1) Iff.rfl
  · intro z b
    rw [← hr]
    exact ⟨fun ⟨p,hp⟩ => ⟨p.1, hp.1⟩,
      fun ⟨a,ha⟩ => ⟨(a,0), ha, (D.level z).zero_mem⟩⟩

theorem Cut.fresh_right (h : Cut U A B) (D : Space E G) :
    Cut (U ⊙ D) A (B ⊙ D) := by
  obtain ⟨f, hl, hr⟩ := h
  let e := (LinearEquiv.prodAssoc E A.V B.V D.V).symm.trans
    (f.prodCongr (LinearEquiv.refl E D.V))
  refine ⟨e, ?_, ?_⟩
  · intro z a
    exact ⟨fun p => (hl z a).mp p.1, fun p => ⟨(hl z a).mpr p, (D.level z).zero_mem⟩⟩
  · intro z b
    change (∃ a, f (a,b.1) ∈ U.level z ∧ b.2 ∈ D.level z) ↔
      (b.1 ∈ B.level z ∧ b.2 ∈ D.level z)
    rw [← hr, exists_and_right]

/-- Refining the first block preserves the quotient flag. The new quotient
is obtained by projecting the transported filtration, not by replacing its
levels by a direct sum of the two new graded pieces. -/
theorem Cut.assoc (h : Cut U A B) (k : Cut A H K) :
    ∃ Z : Space E G, Cut U H Z ∧ Cut Z K B := by
  obtain ⟨f, hl, hr⟩ := h
  obtain ⟨g, gl, gr⟩ := k
  let e := (LinearEquiv.prodAssoc E H.V K.V B.V).symm.trans
    ((g.prodCongr (LinearEquiv.refl E B.V)).trans f)
  let Z : Space E G := {
    V := K.V × B.V
    level := fun z => ((U.level z).comap e.toLinearMap).map (LinearMap.snd E H.V _)
  }
  have hz (z : Level G) (y : K.V × B.V) :
      y ∈ Z.level z ↔ ∃ x, f (g (x, y.1), y.2) ∈ U.level z := by
    constructor
    · rintro ⟨⟨x, y⟩, hx, rfl⟩
      exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨(x, y), hx, rfl⟩
  refine ⟨Z, ⟨e, fun z x => (hl z _).trans (gl z x), fun z y => (hz z y).symm⟩,
    LinearEquiv.refl E _, ?_, ?_⟩
  · intro z y
    exact (hz z (y,0)).trans ((exists_congr fun _ => hl z _).trans (gr z y))
  · intro z b
    rw [← hr]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨x,hx⟩ := (hz z (y,b)).mp hy
      exact ⟨_, hx⟩
    · rintro ⟨a,ha⟩
      obtain ⟨⟨x,y⟩, rfl⟩ := g.surjective a
      exact ⟨y, (hz z (y,b)).mpr ⟨x,ha⟩⟩

theorem line_mem (q : Profile G) (z : Level G) (a : E) :
    a ∈ (line E q).level z ↔ (q z.1 z.2.1 < z.2.2 → a = 0) := by
  by_cases h : z.2.2 ≤ q z.1 z.2.1
  · simp [line, h, h.not_gt]
  · change a ∈ (if z.2.2 ≤ q z.1 z.2.1 then (⊤ : Submodule E E) else ⊥) ↔ _
    rw [ite_eq_right h]
    exact ⟨fun ha _ => ha, fun ha => ha (lt_of_not_ge h)⟩

/-- The diagonal and difference realize minimum and maximum simultaneously
at every slot and every level. -/
theorem cut_compare (E : Type) [Field E] (p q : Profile G) :
    Cut (line E p ⊙ line E q) (line E (min p q)) (line E (max p q)) := by
  let f : (E × E) ≃ₗ[E] E × E := {
    toFun := fun x => (x.1, x.1 + x.2)
    invFun := fun y => (y.1, y.2 - y.1)
    left_inv := fun _ => by simp
    right_inv := fun _ => by simp
    map_add' := fun _ _ => by ext <;> simp [add_add_add_comm]
    map_smul' := fun _ _ => by ext <;> simp [mul_add]
  }
  refine ⟨f, ?_, ?_⟩
  · intro z a
    change (a ∈ (line E p).level z ∧ a + 0 ∈ (line E q).level z) ↔ _
    rw [add_zero, line_mem, line_mem, line_mem]
    change _ ↔ (min (p z.1 z.2.1) (q z.1 z.2.1) < z.2.2 → (a : E) = 0)
    rw [min_lt_iff, or_imp]
  · intro z b
    change (∃ a : E, a ∈ (line E p).level z ∧ a + b ∈ (line E q).level z) ↔ _
    rw [line_mem]
    conv_lhs => arg 1; ext a; rw [line_mem, line_mem]
    change _ ↔ (max (p z.1 z.2.1) (q z.1 z.2.1) < z.2.2 → (b : E) = 0)
    rw [max_lt_iff]
    constructor
    · rintro ⟨a, ha, hb⟩ ⟨hp, hq⟩
      simpa [ha hp] using hb hq
    · intro h
      by_cases hp : p z.1 z.2.1 < z.2.2
      · exact ⟨0, fun _ => rfl, fun hq => by simpa using h ⟨hp, hq⟩⟩
      · exact ⟨-b, fun h' => (hp h').elim, fun _ => neg_add_cancel _⟩

/-- Direct sums of independent input lines. -/
inductive Free : Space E G → Multiset (Profile G) → Prop
  | none : Free (empty E G) 0
  | single (p : Profile G) : Free (line E p) {p}
  | add {A B P Q} : Free A P → Free B Q → Free (A ⊙ B) (P + Q)

/-- A common flag with scalar graded pieces. Each split records the actual
coordinate equivalence, not an assignment chosen independently by slot. -/
inductive Flag : Space E G → Multiset (Profile G) → Prop
  | none : Flag (empty E G) 0
  | single (p : Profile G) : Flag (line E p) {p}
  | cut {U A B P Q} : Cut U A B → Flag A P → Flag B Q → Flag U (P + Q)

/-- A plan uses fresh input lines and leaves the distinguished output A
as the first block, followed by scalar residue blocks. Recorded inductively
so downstream metric proofs can extract exact unit-volume and uniform norm bounds. -/
inductive Plan : Space E G → Multiset (Profile G) → Space E G → Multiset (Profile G) → Prop
  | start_empty : Plan (empty E G) 0 (empty E G) 0
  | start_line (p : Profile G) : Plan (line E p) 0 (line E p) 0
  | supply_mk (p : Profile G) : Plan (empty E G) {p} (line E p) 0
  | absorb_mk (p : Profile G) : Plan (line E p) 0 (empty E G) {p}
  | seq {U A B : Space E G} {P Q R S : Multiset (Profile G)} :
      Plan U P A R → Plan A Q B S → Plan U (P + Q) B (R + S)
  | compareThen {x y : Profile G} {P Q R S : Multiset (Profile G)} :
      Plan (empty E G) P (line E y) R →
      Plan (line E (max x y)) Q (empty E G) S →
      Plan (line E x) (P + Q) (line E (min x y)) (R + S)

namespace Plan

variable {P Q R S : Multiset (Profile G)}

theorem supply (E : Type) [Field E] (p : Profile G) :
    Plan (empty E G) {p} (line E p) 0 :=
  Plan.supply_mk p

theorem absorb (E : Type) [Field E] (p : Profile G) :
    Plan (line E p) 0 (empty E G) {p} :=
  Plan.absorb_mk p

theorem compare (E : Type) [Field E] (x y : Profile G) :
    Plan (line E x) {y} (line E (min x y)) {max x y} := by
  simpa using Plan.compareThen (supply E y) (absorb E (max x y))

private def CutPlan (U : Space E G) (P : Multiset (Profile G))
    (A : Space E G) (R : Multiset (Profile G)) : Prop :=
  ∃ X Y : Space E G, Free X P ∧ Flag Y R ∧ Cut (U ⊙ X) A Y

private theorem cutPlan_seq {U A B : Space E G} (h : CutPlan U P A R) (k : CutPlan A Q B S) :
    CutPlan U (P + Q) B (R + S) := by
  obtain ⟨X,Y,hX,hY,hc⟩ := h
  obtain ⟨V,W,hV,hW,kc⟩ := k
  obtain ⟨Z,hZ,hz⟩ := (hc.fresh_left V).assoc kc
  rw [add_comm R S]
  refine ⟨_, _, hX.add hV, Flag.cut hz hW hY, ?_⟩
  exact hZ.reindex (LinearEquiv.prodAssoc E U.V X.V V.V) (fun _ _ => and_assoc.symm)

private theorem cutPlan_adjoin {B : Space E G} (h : CutPlan (empty E G) P B R) (A : Space E G) :
    CutPlan A P (A ⊙ B) R := by
  obtain ⟨X,Y,hX,hY,⟨f,hl,hr⟩⟩ := h
  let u : ((Fin 0 → E) × X.V) ≃ₗ[E] X.V := LinearEquiv.uniqueProd
  let e := (LinearEquiv.prodAssoc E A.V B.V Y.V).trans
    ((LinearEquiv.refl E A.V).prodCongr (f.trans u))
  refine ⟨_, _, hX, hY, e, ?_, ?_⟩
  · intro z p
    have H := hl z p.2
    exact and_congr Iff.rfl
      (Iff.trans (show (f (p.2,0)).2 ∈ X.level z ↔ _ from
        ⟨fun hx => ⟨Submodule.mem_top, hx⟩, And.right⟩) H)
  · intro z b
    rw [← hr]
    exact ⟨fun ⟨p,hp⟩ => ⟨p.2, Submodule.mem_top, hp.2⟩,
      fun ⟨a,ha⟩ => ⟨(0,a), (A.level z).zero_mem, ha.2⟩⟩

private theorem cutPlan_compareSink {p q : Profile G}
    (h : CutPlan (line E (max p q)) P (empty E G) R) :
    CutPlan (line E p ⊙ line E q) P (line E (min p q)) R := by
  obtain ⟨X,Y,hX,hY,hc⟩ := h
  have hr := Flag.cut hc Flag.none hY
  rw [zero_add] at hr
  exact ⟨_, _, hX, hr, (cut_compare E p q).fresh_right X⟩

/-- Any inductive routing plan realizes the corresponding filtered coordinate cut. -/
theorem toCut {U A : Space E G} (h : Plan U P A R) :
    ∃ X Y : Space E G, Free X P ∧ Flag Y R ∧ Cut (U ⊙ X) A Y := by
  induction h with
  | start_empty => exact ⟨_, _, Free.none, Flag.none, cut_pair _ _⟩
  | start_line _ => exact ⟨_, _, Free.none, Flag.none, cut_pair _ _⟩
  | supply_mk p =>
    refine ⟨_, _, Free.single _, Flag.none, ?_⟩
    exact (cut_pair (line E p) (empty E G)).reindex
      (LinearEquiv.prodComm E E (Fin 0 → E)) (fun _ _ => and_comm)
  | absorb_mk p =>
    refine ⟨_, _, Free.none, Flag.single _, ?_⟩
    exact (cut_pair (empty E G) (line E p)).reindex
      (LinearEquiv.prodComm E (Fin 0 → E) E) (fun _ _ => and_comm)
  | seq _ _ ih₁ ih₂ => exact cutPlan_seq ih₁ ih₂
  | compareThen _ _ ih₁ ih₂ => exact cutPlan_seq (cutPlan_adjoin ih₁ _) (cutPlan_compareSink ih₂)

end Plan

/-- Count profiles with multiplicity before evaluating at a slot. -/
def bag {ι : Type} [Fintype ι] (p : ι → Profile G) : Multiset (Profile G) :=
  ∑ i, {p i}

@[simp] theorem bag_zero (p : Fin 0 → Profile G) : bag p = 0 := by simp [bag]

@[simp] theorem bag_one (p : Profile G) : bag (fun _ : Fin 1 => p) = {p} := by simp [bag]

theorem bag_add {m n : ℕ} (p : Fin m → Profile G) (q : Fin n → Profile G) :
    bag (fun i => Fin.addCases p q i) = bag p + bag q := by
  unfold bag
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]

/-- Every intermediate comparison in the absorbing chain is realized on the
same fresh scalar coordinates. The final minimum becomes the last residue. -/
theorem plan_chain {n : ℕ} (E : Type) [Field E]
    (x : Profile G) (p : Fin n → Profile G) (r : Fin (n+1) → Profile G)
    (u : ℕ → Profile G) (hx : u 0 = x)
    (hmin : ∀ i : Fin n, u (i.val+1) = min (u i.val) (p i))
    (hmax : ∀ i : Fin n, r i.castSucc = max (u i.val) (p i))
    (hend : r (Fin.last n) = u n) :
    Plan (line E x) (bag p) (empty E G) (bag r) := by
  have work (j : ℕ) (hj : j ≤ n) :
      Plan (line E x) (bag (fun i : Fin j => p (Fin.castLE hj i)))
        (line E (u j)) (bag (fun i : Fin j => r (Fin.castLE hj i).castSucc)) := by
    induction j with
    | zero => rw [bag_zero, bag_zero, hx]; exact Plan.start_line _
    | succ j ih =>
      have h := (ih (Nat.le_of_succ_le hj)).seq (Plan.compare E (u j) (p ⟨j,hj⟩))
      unfold bag
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hmn : min (u j) (p ⟨j,hj⟩) = u (j+1) := (hmin ⟨j,hj⟩).symm
      have hmx : max (u j) (p ⟨j,hj⟩) = r (Fin.castSucc ⟨j,hj⟩) := (hmax ⟨j,hj⟩).symm
      rw [hmn, hmx] at h
      exact h
  have h := (work n le_rfl).seq (Plan.absorb E (u n))
  rw [add_zero] at h
  unfold bag
  rw [Fin.sum_univ_castSucc (fun i => ({r i} : Multiset (Profile G))), hend]
  exact h

end TwoBand.Height.ScalarRouting
