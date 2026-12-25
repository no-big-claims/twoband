import TwoBand.Height.FilteredExchange

/-!
# A single flag for all symmetric exchanges

The entire list of incoming auxiliary lines can be adjoined at the start.
This module constructs one invertible change of coordinates, independent of
the slot and level, on that direct sum with the initial symmetric block.
For each increase the outgoing auxiliary block precedes the remaining blocks.
For each decrease it follows them. The successive induced filtrations in this
ordered flag are precisely the prescribed sink orders and terminal symmetric
filtration. The scalar packet constructions before and after the exchanges
and the metric estimates on the resulting flag are separate.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical

namespace TwoBand.Height.FilteredExchange

variable {E : Type*} [Field E]
variable {A B D X Y : Type*}
  [AddCommGroup A] [Module E A] [AddCommGroup B] [Module E B]
  [AddCommGroup D] [Module E D] [AddCommGroup X] [Module E X]
  [AddCommGroup Y] [Module E Y]

/-- Leave the first output unchanged, then operate jointly on the second
output and the auxiliary input. -/
def extendRight (f : A ≃ₗ[E] X × Y) (g : (Y × D) ≃ₗ[E] B) :
    (A × D) ≃ₗ[E] X × B where
  toFun := fun p => ((f p.1).1, g ((f p.1).2, p.2))
  invFun := fun q => (f.symm (q.1, (g.symm q.2).1), (g.symm q.2).2)
  left_inv := fun _ => by simp
  right_inv := fun _ => by simp
  map_add' := fun p q => by
    refine Prod.ext (by simp) ?_
    change g _ = g _ + g _
    rw [← map_add]
    simp
  map_smul' := fun a p => by
    refine Prod.ext (by simp) ?_
    change g _ = a • g _
    rw [← map_smul]
    simp

/-- Dual operation for a first output followed by a fixed last block. -/
def extendLeft (f : A ≃ₗ[E] X × Y) (g : (X × D) ≃ₗ[E] B) :
    (A × D) ≃ₗ[E] B × Y where
  toFun := fun p => (g ((f p.1).1, p.2), (f p.1).2)
  invFun := fun q => (f.symm ((g.symm q.1).1, q.2), (g.symm q.1).2)
  left_inv := fun _ => by simp
  right_inv := fun _ => by simp
  map_add' := fun p q => by
    refine Prod.ext ?_ (by simp)
    change g _ = g _ + g _
    rw [← map_add]
    simp
  map_smul' := fun a p => by
    refine Prod.ext ?_ (by simp)
    change g _ = a • g _
    rw [← map_smul]
    simp

variable {f : A ≃ₗ[E] X × Y} {U : Submodule E A} {L : Submodule E X} {H : Submodule E Y}

theorem Induces.right (h : Induces f U L H)
    (g : (Y × D) ≃ₗ[E] B) (Z : Submodule E D) :
    Induces (extendRight f g) (U.prod Z) L ((H.prod Z).map g.toLinearMap) := by
  obtain ⟨hl, hh⟩ := (induces_iff _ _ _ _).mp h
  rw [induces_iff]
  constructor
  · intro x
    simp [extendRight, Submodule.mem_prod, hl]
  · intro b
    constructor
    · rintro ⟨⟨a, d⟩, ⟨ha, hd⟩, rfl⟩
      exact ⟨((f a).2, d), ⟨(hh _).mp ⟨a, ha, rfl⟩, hd⟩, rfl⟩
    · rintro ⟨⟨y, d⟩, ⟨hy, hd⟩, rfl⟩
      obtain ⟨a, ha, hya⟩ := (hh _).mpr hy
      exact ⟨(a, d), ⟨ha, hd⟩, congrArg (fun y => g (y, d)) hya⟩

theorem Induces.left (h : Induces f U L H)
    (g : (X × D) ≃ₗ[E] B) (Z : Submodule E D) :
    Induces (extendLeft f g) (U.prod Z) ((L.prod Z).map g.toLinearMap) H := by
  obtain ⟨hl, hh⟩ := (induces_iff _ _ _ _).mp h
  rw [induces_iff]
  constructor
  · intro b
    change (f.symm ((g.symm b).1, 0) ∈ U ∧ (g.symm b).2 ∈ Z) ↔ _
    rw [hl]
    constructor
    · exact fun hb => ⟨g.symm b, hb, g.apply_symm_apply _⟩
    · rintro ⟨p, hp, rfl⟩
      change ((g.symm (g p)).1 ∈ L ∧ (g.symm (g p)).2 ∈ Z)
      rw [g.symm_apply_apply]
      exact hp
  · intro y
    rw [← hh]
    constructor
    · rintro ⟨⟨a, d⟩, ⟨ha, _⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(a, 0), ⟨ha, Z.zero_mem⟩, rfl⟩

theorem Induces.transport (h : Induces f U L H)
    (a : B ≃ₗ[E] A) (b : B ≃ₗ[E] X × Y)
    (Z : Submodule E B) (ha : Z.map a.toLinearMap = U) :
    Induces b (Z.map (a.trans (f.trans b.symm)).toLinearMap) L H := by
  have he :
      (Z.map (a.trans (f.trans b.symm)).toLinearMap).map b.toLinearMap = U.map f.toLinearMap := by
    ext y
    rw [← ha]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨a x, ⟨x, hx, rfl⟩, (b.apply_symm_apply (f (a x))).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, b.apply_symm_apply (f (a x))⟩
  unfold Induces
  rw [he]
  exact h

section Bundle

variable {α V W : Type*} [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    {n : ℕ}

abbrev Bundle (V W : Type*) (n : ℕ) := V × (Fin n → W)

/-- Input coordinates, separating the symmetric and first auxiliary spaces
from the future auxiliary inputs. -/
def takeInput (E : Type*) [Field E] (V W : Type*) [AddCommGroup V] [Module E V]
    [AddCommGroup W] [Module E W] (n : ℕ) :
    Bundle V W (n + 1) ≃ₗ[E] (V × W) × (Fin n → W) where
  toFun := fun p => ((p.1, p.2 0), fun i => p.2 i.succ)
  invFun := fun q => (q.1.1, Fin.cons q.1.2 q.2)
  left_inv := fun p => by
    refine Prod.ext rfl (funext fun i => ?_)
    cases i using Fin.cases <;> simp
  right_inv := fun q => by simp
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- The first exchanged line precedes every remaining block. -/
def firstBlock (E : Type*) [Field E] (V W : Type*) [AddCommGroup V] [Module E V]
    [AddCommGroup W] [Module E W] (n : ℕ) :
    Bundle V W (n + 1) ≃ₗ[E] W × Bundle V W n where
  toFun := fun p => (p.2 0, p.1, fun i => p.2 i.succ)
  invFun := fun q => (q.2.1, Fin.cons q.1 q.2.2)
  left_inv := fun p => by
    refine Prod.ext rfl (funext fun i => ?_)
    cases i using Fin.cases <;> simp
  right_inv := fun q => by simp
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- The first exchanged line follows every remaining block. -/
def lastBlock (E : Type*) [Field E] (V W : Type*) [AddCommGroup V] [Module E V]
    [AddCommGroup W] [Module E W] (n : ℕ) :
    Bundle V W (n + 1) ≃ₗ[E] Bundle V W n × W :=
  (firstBlock E V W n).trans (LinearEquiv.prodComm E _ _)

/-- Direct sum of the levels on all auxiliary inputs. -/
def inputs (Q : α → Submodule E W) (ks : List α) :
    Submodule E (Fin ks.length → W) where
  carrier := {w | ∀ i, w i ∈ Q (ks.get i)}
  add_mem' hu hv i := (Q _).add_mem (hu i) (hv i)
  zero_mem' _ := (Q _).zero_mem
  smul_mem' a _ hu i := (Q _).smul_mem a (hu i)

theorem takeInput_map (U : Submodule E V) (Q : α → Submodule E W) (k : α) (ks : List α) :
    (U.prod (inputs Q (k :: ks))).map (takeInput E V W ks.length).toLinearMap =
      (U.prod (Q k)).prod (inputs Q ks) := by
  ext p
  constructor
  · rintro ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩
    exact ⟨⟨hv, hw 0⟩, fun i => hw i.succ⟩
  · rintro ⟨⟨hv, hw⟩, ht⟩
    let a := takeInput E V W ks.length
    refine ⟨a.symm p, ⟨hv, ?_⟩, a.apply_symm_apply _⟩
    intro i
    change (Fin.cons p.1.2 p.2 : Fin (ks.length + 1) → W) i ∈ Q ((k :: ks).get i)
    cases i using Fin.cases with
    | zero => simpa using hw
    | succ i => simpa using ht i

/-- An ordered block flag in coordinates. Recursively strip off either a
first or last auxiliary block, with the given induced space on that block.
At the center remains the target symmetric filtration. -/
def Flag (dec : α → Bool) (R : α → Submodule E W) (T : Submodule E V) :
    (ks : List α) → Submodule E (Bundle V W ks.length) → Prop
  | [], U => U.map (LinearMap.fst E V _) = T
  | k :: ks, U =>
    ∃ B : Submodule E (Bundle V W ks.length),
      (if dec k then Induces (lastBlock E V W ks.length) U B (R k)
       else Induces (firstBlock E V W ks.length) U (R k) B) ∧ Flag dec R T ks B

end Bundle

section Combined

variable {F : CyclotomicFieldData} {N m : ℕ} {Cls : Type} [DecidableEq Cls]
    (t a b : Fin N → ℕ) (cls : F.G × Fin N → Cls) (J : ℕ)
    (C : Finset F.G) (A : Cls → Chart E m)

abbrev Keys (Cls : Type) := ℕ × Bool × Cls

abbrev ExchangeSpace (E : Type*) (m n : ℕ) :=
  Bundle (Rows E (2 * m + 1)) (Rows E m) n

def auxiliary (src : Bool) (s : F.G × Fin N) (l : ℝ) (key : Keys Cls) :
    Submodule E (Rows E m) :=
  let (j, d, c) := key
  scalarLevel E
    (fun x => exchPieceVal F t a b cls m J C c d x
      (if src then j + 1 else j) (if d then j + 1 else j) s) l

/-- The same change of basis works at every level of every piece. -/
def CommonChange (ks : List (Keys Cls)) (U T : State E F N m)
    (e : ExchangeSpace E m ks.length ≃ₗ[E] ExchangeSpace E m ks.length) : Prop :=
  ∀ s l,
    Flag (fun k : Keys Cls => k.2.1) (auxiliary t a b cls J C false s l)
      (T s l) ks (((U s l).prod (inputs (auxiliary t a b cls J C true s l) ks)).map
        e.toLinearMap)

theorem path_change {ks : List (Keys Cls)} {U T : State E F N m}
    (h : Path (Transition t a b cls J C A) U ks T) :
    ∃ e, CommonChange t a b cls J C ks U T e := by
  induction ks generalizing U with
  | nil =>
    change U = T at h
    subst U
    refine ⟨LinearEquiv.refl E _, ?_⟩
    intro s l
    rw [Flag]
    ext v
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact hp.1
    · intro hv
      exact ⟨(v, 0), ⟨(v, 0), ⟨hv, Submodule.zero_mem _⟩, rfl⟩, rfl⟩
  | cons key ks ih =>
    obtain ⟨V, hstep, hrest⟩ := h
    obtain ⟨g, hg⟩ := ih hrest
    let a₀ := takeInput E (Rows E (2 * m + 1)) (Rows E m) ks.length
    rcases key with ⟨j, d, c⟩
    cases d
    · let f := symIncreaseEquiv (inject (A c))
      let b₀ := firstBlock E (Rows E (2 * m + 1)) (Rows E m) ks.length
      let e := a₀.trans ((extendRight f g).trans b₀.symm)
      refine ⟨e, ?_⟩
      intro s l
      rw [Flag]
      refine ⟨_, ?_, hg s l⟩
      let P := auxiliary (E := E) (m := m) t a b cls J C true s l
      let Q := auxiliary (E := E) (m := m) t a b cls J C false s l
      have hh : Induces f ((U s l).prod (P (j, false, c))) (Q (j, false, c)) (V s l) :=
        hstep s l
      exact (hh.right g (inputs P ks)).transport a₀ b₀ _
        (takeInput_map (U s l) P (j, false, c) ks)
    · let f := symDecreaseEquiv (project (flip (A c)))
      let b₀ := lastBlock E (Rows E (2 * m + 1)) (Rows E m) ks.length
      let e := a₀.trans ((extendLeft f g).trans b₀.symm)
      refine ⟨e, ?_⟩
      intro s l
      rw [Flag]
      refine ⟨_, ?_, hg s l⟩
      let P := auxiliary (E := E) (m := m) t a b cls J C true s l
      let Q := auxiliary (E := E) (m := m) t a b cls J C false s l
      have hh : Induces f ((U s l).prod (P (j, true, c))) (V s l) (Q (j, true, c)) :=
        hstep s l
      exact (hh.left g (inputs P ks)).transport a₀ b₀ _
        (takeInput_map (U s l) P (j, true, c) ks)

/-- Full common flag for the symmetric exchanges within a component. The
auxiliary coordinates of the input are all independent. The leading
filtrations in the output flag recover every sink order and the full
monomial target in the chosen bases. -/
theorem interlaced_common_flag (hJ : 1 ≤ J) (hab : ∀ i, a i ≤ b i)
    (B : Cls → Rows E (2 * m + 1) ≃ₗ[E] Rows E (2 * m + 1))
    (cs : List Cls) (hn : cs.Nodup) (hs : cs.toFinset = markedClassesIn F a cls C) :
    ∃ e, CommonChange t a b cls J C ((List.range J).flatMap (roundKeys cs))
      (fun s l => if l ≤ (data t a b C s).center m then ⊤ else ⊥)
      (fun s l => (scalarLevel E (data t a b C s).target l).comap (B (cls s)).toLinearMap) e :=
  path_change t a b cls J C _ (interlaced_path t a b cls J C hJ hab B cs hn hs)

end Combined

section Leading

variable {α V W : Type*} [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    {dec : α → Bool} {R : α → Submodule E W} {T : Submodule E V}

/-- Only the auxiliary blocks from decreases lie later than the symmetric
block in the common flag. -/
def LateZero (dec : α → Bool) (ks : List α) (w : Fin ks.length → W) : Prop :=
  ∀ i, dec (ks.get i) = true → w i = 0

theorem LateZero.tail {k : α} {ks : List α} {w : Fin (k :: ks).length → W}
    (h : LateZero dec (k :: ks) w) : LateZero dec ks (fun i => w i.succ) :=
  fun i => h i.succ

theorem LateZero.cons {k : α} {ks : List α} {w : Fin ks.length → W}
    (h : LateZero dec ks w) (x : W) (hx : dec k = true → x = 0) :
    LateZero dec (k :: ks) (Fin.cons x w) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using hx
  | succ i => simpa using h i

/-- Direct characterization of the central block level by lifting through
the prefix of the ordered flag, with no restriction on earlier blocks. -/
theorem Flag.leading {ks : List α} {U : Submodule E (Bundle V W ks.length)}
    (h : Flag dec R T ks U) (v : V) :
    v ∈ T ↔ ∃ w, (v, w) ∈ U ∧ LateZero dec ks w := by
  induction ks with
  | nil =>
    rw [Flag] at h
    rw [← h]
    constructor
    · rintro ⟨⟨v, w⟩, hw, rfl⟩
      exact ⟨w, hw, fun i => Fin.elim0 i⟩
    · rintro ⟨w, hw, _⟩
      exact ⟨(v, w), hw, rfl⟩
  | cons k ks ih =>
    rw [Flag] at h
    obtain ⟨B, hstep, htail⟩ := h
    rw [ih htail]
    cases hd : dec k
    · rw [hd, ite_eq_right (by decide)] at hstep
      have hb := ((induces_iff _ _ _ _).mp hstep).2
      constructor
      · rintro ⟨w, hw, hz⟩
        obtain ⟨⟨u, z⟩, hu, he⟩ := (hb _).mpr hw
        change (u, fun i => z i.succ) = (v, w) at he
        have huv : u = v := congrArg Prod.fst he
        have hzw : (fun i : Fin ks.length => z i.succ) = w := congrArg Prod.snd he
        subst u w
        refine ⟨z, hu, ?_⟩
        have hh := hz.cons (k := k) (z 0) (by simp [hd])
        rwa [show (fun i : Fin ks.length => z i.succ) = Fin.tail z by rfl,
          Fin.cons_self_tail] at hh
      · rintro ⟨w, hw, hz⟩
        exact ⟨_, (hb _).mp ⟨(v, w), hw, rfl⟩, hz.tail⟩
    · rw [hd, ite_eq_left rfl] at hstep
      have hb := ((induces_iff _ _ _ _).mp hstep).1
      constructor
      · rintro ⟨w, hw, hz⟩
        exact ⟨_, (hb _).mpr hw, hz.cons 0 (fun _ => rfl)⟩
      · rintro ⟨w, hw, hz⟩
        refine ⟨_, (hb _).mp ?_, hz.tail⟩
        change (v, Fin.cons (0 : W) (Fin.tail w)) ∈ U
        have hw0 : w 0 = 0 := hz 0 hd
        rwa [← hw0, Fin.cons_self_tail]

end Leading

section Lifting

variable {F : CyclotomicFieldData} {N m : ℕ} {Cls : Type} [DecidableEq Cls]
    {t a b : Fin N → ℕ} {cls : F.G × Fin N → Cls} {J : ℕ}
    {C : Finset F.G} {ks : List (Keys Cls)}
    {U T : State E F N m}
    {e : ExchangeSpace E m ks.length ≃ₗ[E] ExchangeSpace E m ks.length}

theorem CommonChange.leading (h : CommonChange t a b cls J C ks U T e)
    (s : F.G × Fin N) (l : ℝ) (v : Rows E (2 * m + 1)) :
    v ∈ T s l ↔ ∃ w,
      e.symm (v, w) ∈ (U s l).prod (inputs (auxiliary t a b cls J C true s l) ks) ∧
      LateZero (fun k : Keys Cls => k.2.1) ks w := by
  rw [(h s l).leading]
  apply exists_congr
  intro w
  apply and_congr_left'
  constructor
  · rintro ⟨p, hp, he⟩
    change e p = (v, w) at he
    rwa [← he, e.symm_apply_apply]
  · exact fun hp => ⟨_, hp, e.apply_symm_apply _⟩

/-- At every piece, the kth monomial has a leading lift exactly through
its assigned order. The same change of basis and flag apply to all k. -/
theorem CommonChange.monomial
    (B : Cls → Rows E (2 * m + 1) ≃ₗ[E] Rows E (2 * m + 1))
    (h : CommonChange t a b cls J C ks U
      (fun s l => (scalarLevel E (data t a b C s).target l).comap (B (cls s)).toLinearMap) e)
    (s : F.G × Fin N) (l : ℝ) (i : Fin (2 * m + 1)) :
    l ≤ (data t a b C s).target i ↔ ∃ w,
      e.symm ((B (cls s)).symm (Pi.single i (1 : E)), w) ∈
        (U s l).prod (inputs (auxiliary t a b cls J C true s l) ks) ∧
      LateZero (fun k : Keys Cls => k.2.1) ks w := by
  rw [← h.leading]
  change _ ↔ B (cls s) ((B (cls s)).symm (Pi.single i (1 : E))) ∈
    scalarLevel E (data t a b C s).target l
  rw [LinearEquiv.apply_symm_apply]
  constructor
  · intro hi j hj
    exact Pi.single_eq_of_ne (show j ≠ i by rintro rfl; exact hj.not_ge hi) _
  · intro hi
    by_contra! hlt
    have := hi i hlt
    simp at this

end Lifting

end TwoBand.Height.FilteredExchange
