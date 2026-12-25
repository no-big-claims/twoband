import TwoBand.Height.ScalarRouting

/-!
# Composition of packet and block filtrations

Supply, absorption and a distinguished block are expressed through common
linear isomorphisms on the indicated direct sums. A distinguished block may
have scalar residues on both sides in the flag.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace TwoBand.Height.ScalarRouting

variable {E G : Type} [Field E]
local infixr:30 " ⊙ " => pair

/-- A common isomorphism taking every filtration level onto its counterpart. -/
def Same (A B : Space E G) : Prop :=
  ∃ e : A.V ≃ₗ[E] B.V, ∀ z x, e x ∈ B.level z ↔ x ∈ A.level z

variable {U A B H K T : Space E G} {P Q R S : Multiset (Profile G)}

theorem Same.symm (h : Same A B) : Same B A := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun z x => (he z (e.symm x)).symm.trans (by rw [e.apply_symm_apply])⟩

theorem Same.trans (h : Same A B) (k : Same B H) : Same A H := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := k
  exact ⟨e.trans f, fun z x => (hf z _).trans (he z x)⟩

theorem Same.left (h : Same A B) (C : Space E G) : Same (A ⊙ C) (B ⊙ C) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.prodCongr (LinearEquiv.refl E C.V), fun z x => and_congr (he z _) Iff.rfl⟩

theorem Same.unit (A : Space E G) : Same (A ⊙ empty E G) A :=
  ⟨(LinearEquiv.prodUnique : (A.V × (Fin 0 → E)) ≃ₗ[E] A.V),
    fun _ _ => ⟨fun h => ⟨h, Submodule.mem_top⟩, And.left⟩⟩

theorem Cut.same (h : Cut U A B) (k : Same U H) : Cut H A B := by
  obtain ⟨e, he⟩ := k
  exact h.reindex e he

theorem Cut.changeLeft (h : Cut U A B) (k : Same A H) : Cut U H B := by
  obtain ⟨e, he⟩ := k.symm
  obtain ⟨f, hf, hr⟩ := h
  refine ⟨(e.prodCongr (LinearEquiv.refl E _)).trans f,
    fun z a => (hf z _).trans (he z a), ?_⟩
  intro z b
  rw [← hr]
  constructor
  · exact fun ⟨x,hx⟩ => ⟨e x, hx⟩
  · rintro ⟨a, ha⟩
    obtain ⟨x, rfl⟩ := e.surjective a
    exact ⟨x, ha⟩

theorem Cut.parallel (h : Cut U A B) (k : Cut T H K) :
    Cut (U ⊙ T) (A ⊙ H) (B ⊙ K) := by
  obtain ⟨f, hl, hr⟩ := h
  obtain ⟨g, gl, gr⟩ := k
  let e : ((A.V × H.V) × B.V × K.V) ≃ₗ[E] U.V × T.V := {
    toFun := fun p => (f (p.1.1,p.2.1), g (p.1.2,p.2.2))
    invFun := fun q =>
      (((f.symm q.1).1, (g.symm q.2).1), (f.symm q.1).2, (g.symm q.2).2)
    left_inv := fun _ => by simp
    right_inv := fun _ => by simp
    map_add' := fun p q => Prod.ext
      (f.map_add (p.1.1,p.2.1) (q.1.1,q.2.1)) (g.map_add (p.1.2,p.2.2) (q.1.2,q.2.2))
    map_smul' := fun c p => Prod.ext
      (f.map_smul c (p.1.1,p.2.1)) (g.map_smul c (p.1.2,p.2.2))
  }
  refine ⟨e, fun z x => and_congr (hl z _) (gl z _), ?_⟩
  intro z p
  constructor
  · rintro ⟨x,hx,hy⟩
    exact ⟨(hr z _).mp ⟨x.1,hx⟩, (gr z _).mp ⟨x.2,hy⟩⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨x,hx⟩ := (hr z _).mpr hx
    obtain ⟨y,hy⟩ := (gr z _).mpr hy
    exact ⟨(x,y),hx,hy⟩

/-- Supply a block with the prescribed direct-sum levels, followed by scalar
residue blocks. -/
def Supply (P : Multiset (Profile G)) (U : Space E G) (R : Multiset (Profile G)) : Prop :=
  ∃ X Y, Free X P ∧ Flag Y R ∧ Cut X U Y

/-- Absorb a block, using fresh inputs, into a scalar flag. -/
def Sink (U : Space E G) (P R : Multiset (Profile G)) : Prop :=
  ∃ X, Free X P ∧ Flag (U ⊙ X) R

theorem Plan.asSupply (h : Plan (empty E G) P U R) : Supply P U R := by
  obtain ⟨X,Y,hX,hY,hc⟩ := h.toCut
  exact ⟨X,Y,hX,hY,hc.reindex (LinearEquiv.uniqueProd : ((Fin 0 → E) × X.V) ≃ₗ[E] X.V)
    (fun _ _ => ⟨fun p => ⟨Submodule.mem_top,p⟩, And.right⟩)⟩

theorem Plan.asSink (h : Plan U P (line E 0) R) : Sink U P ({0} + R) := by
  obtain ⟨X,Y,hX,hY,hc⟩ := h.toCut
  exact ⟨X,hX,Flag.cut hc (Flag.single _) hY⟩

theorem Supply.parallel (h : Supply P A R) (k : Supply Q B S) :
    Supply (P+Q) (A ⊙ B) (R+S) := by
  obtain ⟨X,Y,hX,hY,hc⟩ := h
  obtain ⟨V,W,hV,hW,kc⟩ := k
  exact ⟨_,_,hX.add hV,Flag.cut (cut_pair _ _) hY hW,hc.parallel kc⟩

theorem Supply.same (h : Supply P A R) (k : Same A B) : Supply P B R := by
  obtain ⟨X,Y,hX,hY,hc⟩ := h
  exact ⟨X,Y,hX,hY,hc.changeLeft k⟩

/-- A distinguished central block and scalar blocks before and after it. -/
inductive Around (T : Space E G) : Space E G → Multiset (Profile G) → Prop
  | center {U : Space E G} : Same U T → Around T U 0
  | before {U A B : Space E G} {R S : Multiset (Profile G)} : Cut U A B → Flag A R → Around T B S → Around T U (R + S)
  | after {U A B : Space E G} {R S : Multiset (Profile G)} : Cut U A B → Around T A R → Flag B S → Around T U (R + S)

theorem Around.same (h : Around T A R) (k : Same A B) : Around T B R := by
  cases h with
  | center h => exact .center (k.symm.trans h)
  | before c f t => exact .before (c.same k) f t
  | after c t f => exact .after (c.same k) t f

/-- After adjoining fresh packets, U admits the specified central block. -/
def Finish (U : Space E G) (P : Multiset (Profile G)) (T : Space E G)
    (R : Multiset (Profile G)) : Prop :=
  ∃ X, Free X P ∧ Around T (U ⊙ X) R

theorem Finish.center (h : Same U T) : Finish U 0 T 0 :=
  ⟨_, Free.none, Around.center ((Same.unit U).trans h)⟩

theorem Finish.same (h : Finish U P T R) (k : Same U A) : Finish A P T R := by
  obtain ⟨X,hX,hf⟩ := h
  exact ⟨X,hX,hf.same (k.left X)⟩

theorem Cut.fresh (h : Cut U A B) (X Y : Space E G) :
    Cut (U ⊙ X ⊙ Y) (A ⊙ X) (B ⊙ Y) :=
  ((h.fresh_left X).fresh_right Y).reindex
    (LinearEquiv.prodAssoc E _ _ _) (fun _ _ => and_assoc.symm)

theorem Finish.before (h : Cut U A B) (p : Sink A P R) (q : Finish B Q T S) :
    Finish U (P+Q) T (R+S) := by
  obtain ⟨X,hX,hp⟩ := p
  obtain ⟨Y,hY,hq⟩ := q
  exact ⟨_,hX.add hY,Around.before (h.fresh X Y) hp hq⟩

theorem Finish.after (h : Cut U A B) (p : Finish A P T R) (q : Sink B Q S) :
    Finish U (P+Q) T (R+S) := by
  obtain ⟨X,hX,hp⟩ := p
  obtain ⟨Y,hY,hq⟩ := q
  exact ⟨_,hX.add hY,Around.after (h.fresh X Y) hp hq⟩

theorem Sink.parallel (h : Sink A P R) (k : Sink B Q S) :
    Sink (A ⊙ B) (P+Q) (R+S) := by
  obtain ⟨X,hX,hp⟩ := h
  obtain ⟨Y,hY,hq⟩ := k
  exact ⟨_,hX.add hY, Flag.cut ((cut_pair _ _).fresh X Y) hp hq⟩

theorem Sink.same (h : Sink A P R) (k : Same A B) : Sink B P R := by
  obtain ⟨X,hX,hp⟩ := h
  refine ⟨X,hX,?_⟩
  have hc := (cut_pair (A ⊙ X) (empty E G)).same ((Same.unit _).trans (k.left X))
  simpa only [add_zero] using Flag.cut hc hp Flag.none

theorem Supply.close (h : Supply P U R) (k : Finish U Q T S) :
    ∃ V, Free V (P + Q) ∧ Around T V (S + R) := by
  obtain ⟨X,Y,hX,hY,hc⟩ := h
  obtain ⟨V,hV,hf⟩ := k
  exact ⟨_,hX.add hV,Around.after (hc.fresh_left V) hf hY⟩

section Arrays

variable {W : Type} [AddCommGroup W] [Module E W] {n : ℕ}

abbrev cell (f : Level G → Submodule E W) : Space E G where
  V := W
  level := f

abbrev array (f : Fin n → Level G → Submodule E W) : Space E G where
  V := Fin n → W
  level := fun z => {
    carrier := {x | ∀ i, x i ∈ f i z}
    add_mem' := fun hx hy i => (f i z).add_mem (hx i) (hy i)
    zero_mem' := fun i => (f i z).zero_mem
    smul_mem' := fun a _ hx i => (f i z).smul_mem a (hx i)
  }

theorem array_nil (f : Fin 0 → Level G → Submodule E W) :
    Same (empty E G) (array f) := by
  let e : (Fin 0 → E) ≃ₗ[E] (Fin 0 → W) := {
    toFun := fun _ => 0
    invFun := fun _ => 0
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _
    map_add' := fun _ _ => Subsingleton.elim _ _
    map_smul' := fun _ _ => Subsingleton.elim _ _
  }
  exact ⟨e, fun _ _ => ⟨fun _ => Submodule.mem_top, fun _ i => Fin.elim0 i⟩⟩

theorem array_cons (f : Fin (n+1) → Level G → Submodule E W) :
    Same (cell (f 0) ⊙ array (fun i : Fin n => f i.succ)) (array f) := by
  let e : (Fin (n+1) → W) ≃ₗ[E] W × (Fin n → W) := {
    toFun := fun p => (p 0, fun i => p i.succ)
    invFun := fun q => Fin.cons q.1 q.2
    left_inv := fun p => by
      funext i
      cases i using Fin.cases <;> simp
    right_inv := fun _ => by simp
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  apply Same.symm
  refine ⟨e, fun z x => ⟨?_, fun hx => ⟨hx 0, fun i => hx i.succ⟩⟩⟩
  intro hx i
  cases i using Fin.cases with
  | zero => exact hx.1
  | succ i => exact hx.2 i

theorem supply_array (P R : Fin n → Multiset (Profile G)) (f : Fin n → Level G → Submodule E W)
    (h : ∀ i, Supply (P i) (cell (f i)) (R i)) :
    Supply (∑ i, P i) (array f) (∑ i, R i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hu : Supply 0 (empty E G) 0 := Plan.start_empty.asSupply
    exact hu.same (array_nil _)
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact ((h 0).parallel (ih (P ∘ Fin.succ) (R ∘ Fin.succ)
      (f ∘ Fin.succ) (fun i => h i.succ))).same (array_cons f)

theorem sink_array (P R : Fin n → Multiset (Profile G)) (f : Fin n → Level G → Submodule E W)
    (h : ∀ i, Sink (cell (f i)) (P i) (R i)) :
    Sink (array f) (∑ i, P i) (∑ i, R i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hu : Sink (empty E G) 0 0 := by
      refine ⟨_,Free.none, ?_⟩
      simpa only [add_zero] using Flag.cut (cut_pair (empty E G) (empty E G)) Flag.none Flag.none
    exact hu.same (array_nil _)
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact ((h 0).parallel (ih (P ∘ Fin.succ) (R ∘ Fin.succ)
      (f ∘ Fin.succ) (fun i => h i.succ))).same (array_cons f)

end Arrays

end TwoBand.Height.ScalarRouting
