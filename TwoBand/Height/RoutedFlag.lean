import TwoBand.Height.ExchangeFlag
import TwoBand.Height.PacketComposition

/-!
# Realizing scalar sources and sinks around the symmetric flag

Use the same exchange coordinates for all slots, and compose their induced
filtrations with the common scalar flags of the packet operations.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace TwoBand.Height.FilteredExchange

open ScalarRouting

section Lift

variable {E G V W X α : Type} [Field E]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    [AddCommGroup X] [Module E X]

theorem cut_of_induces (e : V ≃ₗ[E] X × W)
    (U : Level G → Submodule E V)
    (A : Level G → Submodule E X) (B : Level G → Submodule E W)
    (h : ∀ z, Induces e (U z) (A z) (B z)) :
    Cut (cell U) (cell A) (cell B) := by
  refine ⟨e.symm, fun z => ((induces_iff _ _ _ _).mp (h z)).1, ?_⟩
  intro z b
  rw [← ((induces_iff _ _ _ _).mp (h z)).2]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, ha, congrArg Prod.snd (e.apply_symm_apply (a,b))⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨(e v).1, by simpa using hv⟩

theorem finish_flag {ks : List α} (dec : α → Bool)
    (R : α → Level G → Submodule E W) (T : Level G → Submodule E V)
    (U : Level G → Submodule E (Bundle V W ks.length))
    (p r : α → Multiset (Profile G))
    (hs : ∀ k ∈ ks, Sink (cell (R k)) (p k) (r k))
    (hf : ∀ z, Flag dec (fun k => R k z) (T z) ks (U z)) :
    Finish (cell U) (ks.map p).sum (cell T) (ks.map r).sum := by
  induction ks with
  | nil =>
    apply Finish.center
    refine ⟨(LinearEquiv.prodUnique : Bundle V W 0 ≃ₗ[E] V), ?_⟩
    intro z x
    have h := hf z
    rw [Flag] at h
    change x.1 ∈ T z ↔ x ∈ U z
    rw [← h]
    constructor
    · rintro ⟨y,hy,he⟩
      have hyx : y = x := Prod.ext he (funext fun i => Fin.elim0 i)
      rwa [← hyx]
    · exact fun hx => ⟨_,hx,rfl⟩
  | cons k ks ih =>
    simp only [Flag] at hf
    choose B hstep htail using hf
    have hnext := ih B (fun i hi => hs i (List.mem_cons_of_mem k hi)) htail
    have hhere := hs k List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    cases hd : dec k
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hstep
      exact Finish.before (cut_of_induces _ U (R k) B hstep) hhere hnext
    · simp only [hd, ↓reduceIte] at hstep
      rw [add_comm, add_comm (r k)]
      exact Finish.after (cut_of_induces _ U B (R k) hstep) hnext hhere

/-- Extending from a core interval to a slot off the support where all
input and output orders are zero. -/
theorem flag_bot (dec : α → Bool) (ks : List α) :
    Flag dec (fun _ => (⊥ : Submodule E W)) (⊥ : Submodule E V) ks ⊥ := by
  induction ks with
  | nil => simp [Flag]
  | cons k ks ih =>
    rw [Flag]
    refine ⟨⊥, ?_, ih⟩
    cases hd : dec k <;> simp [Induces]

theorem flag_top (dec : α → Bool) (ks : List α) :
    Flag dec (fun _ => (⊤ : Submodule E W)) (⊤ : Submodule E V) ks ⊤ := by
  induction ks with
  | nil =>
    rw [Flag, Submodule.map_top, LinearMap.range_eq_top]
    exact fun x => ⟨(x,0),rfl⟩
  | cons k ks ih =>
    rw [Flag]
    refine ⟨⊤, ?_, ih⟩
    cases hd : dec k <;> simp [Induces]

end Lift

section Levels

variable {E : Type} [Field E] {F : CyclotomicFieldData} {N m J : ℕ}
    {Cls : Type} [DecidableEq Cls] {P : CorePartition N}
    {t a b : Fin N → ℕ} {cls : F.G × Fin N → Cls} {C : Finset F.G}

def Inside (P : CorePartition N) (u : ℝ) (i : Fin N) := u ∈ Set.Ico (P.ℓ i) (P.r i)

theorem eval_core (v : F.G × Fin N → ℝ) (g : F.G) (u : ℝ)
    (i : Fin N) (hi : Inside P u i) :
    slotProfileOfPieces F P.ℓ P.r v g u = v (g,i) := by
  unfold slotProfileOfPieces
  rw [Finset.sum_eq_single i, Set.indicator_of_mem hi]
  · intro j _ hj
    exact Set.indicator_of_notMem (Set.disjoint_left.mp (P.disjoint_Ico i j hj.symm) hi) _
  · simp

theorem scalarLevel_const {n : ℕ} (x l : ℝ) :
    scalarLevel E (m := n) (fun _ => x) l = if l ≤ x then ⊤ else ⊥ := by
  split_ifs with h
  · exact scalarLevel_full fun _ => h
  · exact scalarLevel_empty fun _ => lt_of_not_ge h

def initial (F : CyclotomicFieldData) (P : CorePartition N) (t : Fin N → ℕ)
    (m : ℕ) (C : Finset F.G) (z : Level F.G) : Submodule E (Rows E (2*m+1)) :=
  scalarLevel E (fun _ => Presentation.init F P t m C z.1 z.2.1) z.2.2

def exchangeOrder (P : CorePartition N) (t a b : Fin N → ℕ)
    (cls : F.G × Fin N → Cls) (J : ℕ) (C : Finset F.G)
    (src : Bool) (k : Keys Cls) (x : Fin m) : Profile F.G :=
  Presentation.exch P t a b cls J C k.2.2 x k.2.1
    (if src then k.1 + 1 else k.1) (if k.2.1 then k.1 + 1 else k.1)

def atOrder (P : CorePartition N) (t a b : Fin N → ℕ)
    (cls : F.G × Fin N → Cls) (J : ℕ) (C : Finset F.G)
    (src : Bool) (k : Keys Cls) (z : Level F.G) : Submodule E (Rows E m) :=
  scalarLevel E (fun x => exchangeOrder P t a b cls J C src k x z.1 z.2.1) z.2.2

def wholeLevel (P : CorePartition N) (T : State E F N m) (z : Level F.G) :
    Submodule E (Rows E (2*m+1)) :=
  if hi : ∃ i, Inside P z.2.1 i then T (z.1,hi.choose) z.2.2
  else if z.2.2 ≤ 0 then ⊤ else ⊥

theorem atOrder_core (src : Bool) (k : Keys Cls) (z : Level F.G) (i : Fin N)
    (hi : Inside P z.2.1 i) :
    atOrder (m := m) (E := E) P t a b cls J C src k z =
      auxiliary t a b cls J C src (z.1,i) z.2.2 k := by
  unfold atOrder exchangeOrder Presentation.exch
  simp only [eval_core _ z.1 z.2.1 i hi]
  rfl

theorem initial_core (z : Level F.G) (i : Fin N) (hi : Inside P z.2.1 i) :
    initial (E := E) F P t m C z =
      if z.2.2 ≤ (data t a b C (z.1,i)).center m then ⊤ else ⊥ := by
  unfold initial Presentation.init
  rw [scalarLevel_const, eval_core _ _ _ i hi]
  by_cases h : z.1 ∈ C <;> simp [data, h, Piece.center]

theorem inputs_const {W α : Type} [AddCommGroup W] [Module E W]
    (ks : List α) (p : Prop) [Decidable p] :
    inputs (fun _ => if p then (⊤ : Submodule E W) else ⊥) ks = if p then ⊤ else ⊥ := by
  split_ifs
  · exact top_unique fun _ _ _ => Submodule.mem_top
  · exact bot_unique fun _ h => show _ = 0 from funext fun i => h i

theorem change_slot {ks : List (Keys Cls)} {T : State E F N m}
    {e : ExchangeSpace E m ks.length ≃ₗ[E] ExchangeSpace E m ks.length}
    (h : CommonChange t a b cls J C ks
      (fun s l => if l ≤ (data t a b C s).center m then ⊤ else ⊥) T e) (z : Level F.G) :
    Flag (fun k : Keys Cls => k.2.1) (fun k => atOrder P t a b cls J C false k z)
      (wholeLevel P T z) ks
      (((initial F P t m C z).prod
        (inputs (fun k => atOrder P t a b cls J C true k z) ks)).map e.toLinearMap) := by
  unfold wholeLevel
  split_ifs with hi hz
  · rw [initial_core (a := a) (b := b) _ _ hi.choose_spec]
    simp only [atOrder_core _ _ z _ hi.choose_spec]
    exact h _ _
  · have hnot : ∀ i, z.2.1 ∉ Set.Ico (P.ℓ i) (P.r i) := fun i h => hi ⟨i,h⟩
    have hu : ∀ p k, atOrder (m := m) (E := E) P t a b cls J C p k z = ⊤ := by
      intro p k
      apply scalarLevel_full
      intro i
      simpa [exchangeOrder, Presentation.exch, slotProfileOfPieces, hnot] using hz
    have hv : initial (E := E) F P t m C z = ⊤ := by
      unfold initial
      simp [scalarLevel_const, Presentation.init, slotProfileOfPieces, hnot, hz]
    have ht : inputs (fun _ => (⊤ : Submodule E (Rows E m))) ks = ⊤ :=
      top_unique fun _ _ _ => Submodule.mem_top
    simp only [hu, hv, ht, Submodule.prod_top, Submodule.map_top, LinearEquiv.range]
    exact flag_top _ _
  · have hnot : ∀ i, z.2.1 ∉ Set.Ico (P.ℓ i) (P.r i) := fun i h => hi ⟨i,h⟩
    have hu : ∀ p k, atOrder (m := m) (E := E) P t a b cls J C p k z = ⊥ := by
      intro p k
      apply scalarLevel_empty
      intro i
      simpa [exchangeOrder, Presentation.exch, slotProfileOfPieces, hnot] using lt_of_not_ge hz
    have hv : initial (E := E) F P t m C z = ⊥ := by
      unfold initial
      simp [scalarLevel_const, Presentation.init, slotProfileOfPieces, hnot, hz]
    have ht : inputs (fun _ => (⊥ : Submodule E (Rows E m))) ks = ⊥ :=
      bot_unique fun _ h => show _ = 0 from funext fun i => h i
    simp only [hu, hv, ht, Submodule.prod_bot, Submodule.map_bot]
    exact flag_bot _ _

end Levels

section CoordinateLines

variable {E G : Type} [Field E] {n : ℕ}

theorem scalar_array (q : Fin n → Profile G) :
    Same (array (fun i => (line E (q i)).level))
      (cell (fun z : Level G => scalarLevel E (fun i => q i z.1 z.2.1) z.2.2)) := by
  refine ⟨LinearEquiv.refl E _, ?_⟩
  intro z x
  exact forall_congr' fun i => (line_mem (q i) z (x i)).symm

theorem supply_lines (q : Fin n → Profile G) (p r : Fin n → Multiset (Profile G))
    (h : ∀ i, Supply (p i) (line E (q i)) (r i)) :
    Supply (∑ i, p i)
      (cell (fun z : Level G => scalarLevel E (fun i => q i z.1 z.2.1) z.2.2)) (∑ i, r i) :=
  (supply_array p r (fun i => (line E (q i)).level) h).same (scalar_array q)

theorem sink_lines (q : Fin n → Profile G) (p r : Fin n → Multiset (Profile G))
    (h : ∀ i, Sink (line E (q i)) (p i) (r i)) :
    Sink (cell (fun z : Level G => scalarLevel E (fun i => q i z.1 z.2.1) z.2.2))
      (∑ i, p i) (∑ i, r i) :=
  (sink_array p r (fun i => (line E (q i)).level) h).same (scalar_array q)

end CoordinateLines

section Component

open Presentation

variable {E : Type} [Field E] {F : CyclotomicFieldData} {N m J : ℕ}
    {Cls : Type} [DecidableEq Cls] {P : CorePartition N}
    {t a b : Fin N → ℕ} {cls : F.G × Fin N → Cls}
    {ιP ιH : Type} [Fintype ιP] [Fintype ιH]
    {q : ιP → ScalarRouting.Profile F.G} {r : ιH → ScalarRouting.Profile F.G}
    (R : Routes F P t a b cls m J q r) (C : ↥(conjComponents F))

abbrev Batch (a : Fin N → ℕ) (cls : F.G × Fin N → Cls) (m J : ℕ) :=
  Job a cls m J → Multiset (ScalarRouting.Profile F.G)

def validKey (a : Fin N → ℕ) (cls : F.G × Fin N → Cls) (J : ℕ) (k : Keys Cls) : Prop :=
  k.1 < J ∧ k.2.2 ∈ markedClassesIn F a cls C.val

def schedule (a : Fin N → ℕ) (cls : F.G × Fin N → Cls) (J : ℕ) :=
  (List.range J).flatMap (roundKeys (markedClassesIn F a cls C.val).toList)

theorem key_valid {k : Keys Cls} (hk : k ∈ schedule C a cls J) :
    validKey C a cls J k := by
  obtain ⟨j,hj,hk⟩ := List.mem_flatMap.mp hk
  have hj' := List.mem_range.mp hj
  rw [roundKeys, List.mem_append] at hk
  rcases hk with h | h <;> obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h <;>
    exact ⟨hj',Finset.mem_toList.mp hc⟩

def jobKey (k : Keys Cls) (hk : validKey C a cls J k) (p : Bool) (x : Fin m) : Job a cls m J :=
  .inr ⟨C,⟨k.2.2,hk.2⟩,⟨k.1,hk.1⟩,x,k.2.1,p⟩

def select (d : Batch a cls m J) (p : Bool) (k : Keys Cls) (x : Fin m) :=
  if hk : validKey C a cls J k then d (jobKey C k hk p x) else 0

def costs (d : Batch a cls m J) (p : Bool) (k : Keys Cls) :=
  ∑ x, select C d p k x

def remaining (d : Batch a cls m J) (k : Keys Cls) :=
  ∑ x : Fin m, ({0} + select C d false k x : Multiset (ScalarRouting.Profile F.G))

def incoming (d : Batch a cls m J) :=
  (∑ i, d (.inl (i,C))) +
    ∑ i : Fin (schedule C a cls J).length, costs C d true ((schedule C a cls J).get i)

theorem supplied (E : Type) [Field E] :
    Supply (incoming C R.packets)
      (pair (cell (initial (E := E) F P t m C.val))
        (cell (fun z => inputs
          (fun k => atOrder (E := E) (m := m) P t a b cls J C.val true k z)
          (schedule C a cls J))))
      (incoming C R.residues) := by
  apply Supply.parallel
  · exact supply_lines (fun _ => Presentation.init F P t m C.val)
      (fun i => R.packets (.inl (i,C))) (fun i => R.residues (.inl (i,C)))
      (fun i => (R.routed (.inl (i,C)) E).asSupply)
  · let ks := schedule C a cls J
    refine supply_array (E := E) (W := Rows E m)
      (fun i => costs C R.packets true (ks.get i))
      (fun i => costs C R.residues true (ks.get i))
      (fun i : Fin ks.length => atOrder (m := m) P t a b cls J C.val true (ks.get i)) ?_
    intro i
    let k := ks.get i
    have hk : validKey C a cls J k := key_valid C (List.get_mem _ i)
    refine supply_lines (exchangeOrder P t a b cls J C.val true k)
      (select C R.packets true k) (select C R.residues true k) ?_
    intro x
    simp only [select, hk, ↓reduceDIte]
    exact (R.routed (jobKey C k hk true x) E).asSupply

theorem absorbed (E : Type) [Field E] (k : Keys Cls) (hk : k ∈ schedule C a cls J) :
    Sink (cell (atOrder (E := E) (m := m) P t a b cls J C.val false k))
      (costs C R.packets false k) (remaining C R.residues k) := by
  have hv := key_valid C hk
  refine sink_lines (exchangeOrder P t a b cls J C.val false k)
    (select C R.packets false k) (fun x => {0} + select C R.residues false k x) ?_
  intro x
  simp only [select, hv, ↓reduceDIte]
  exact (R.routed (jobKey C k hv false x) E).asSink

def componentPackets (d : Batch a cls m J) :=
  incoming C d + ((schedule C a cls J).map (costs C d false)).sum

def componentResidues (d : Batch a cls m J) :=
  ((schedule C a cls J).map (remaining C d)).sum + incoming C d

/-- A single common flag over the actual input packet lines for this
component. Every localized source and sink uses its own packet group
from the presentation. All auxiliary outputs and all their residue
lines are retained. The target uses the prescribed class bases. -/
theorem component_realization (hJ : 1 ≤ J) (hab : ∀ i, a i ≤ b i)
    (B : Cls → Rows E (2 * m + 1) ≃ₗ[E] Rows E (2 * m + 1)) :
    ∃ V, Free V (componentPackets C R.packets) ∧
      Around (cell (wholeLevel P
        (fun s l => (scalarLevel E (data t a b C.val s).target l).comap (B (cls s)).toLinearMap)))
        V (componentResidues C R.residues) := by
  let ks := schedule C a cls J
  let T : State E F N m :=
    fun s l => (scalarLevel E (data t a b C.val s).target l).comap (B (cls s)).toLinearMap
  let A := pair (cell (initial (E := E) F P t m C.val))
    (cell (fun z => inputs
      (fun k => atOrder (E := E) (m := m) P t a b cls J C.val true k z) ks))
  obtain ⟨e,he⟩ := interlaced_common_flag t a b cls J C.val hJ hab B
    (markedClassesIn F a cls C.val).toList (Finset.nodup_toList _) (Finset.toList_toFinset _)
  let U := fun z => (A.level z).map e.toLinearMap
  have hh : Same A (cell U) := by
    refine ⟨e, ?_⟩
    intro z x
    constructor
    · rintro ⟨y,hy,heq⟩
      exact e.injective heq ▸ hy
    · exact fun hx => ⟨x,hx,rfl⟩
  have hf := finish_flag (ks := ks) (fun k => k.2.1)
    (atOrder (E := E) (m := m) P t a b cls J C.val false)
    (wholeLevel P T) U (costs C R.packets false) (remaining C R.residues)
    (absorbed R C E) (change_slot he)
  exact ((supplied R C E).same hh).close hf

end Component

end TwoBand.Height.FilteredExchange
