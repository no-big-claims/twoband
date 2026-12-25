import TwoBand.Height.Interlacing

/-!
# Filtered symmetric exchanges, §9.6

Compute the induced subspace and quotient at each level under the actual graph
equivalences. A coordinate split is fixed across all slots. At a piece in the
chosen class it records the basis rows being changed. At any other piece the
current filtration can use a completely different basis.

The theorem `interlaced_path` joins these maps across every class and
every round, from the uniform initial level to the monomial target in any
specified class basis. The lemma `merge` verifies the final sum map on
disjoint component supports. Realizing the scalar operations, composing
all maps in one flag, and the metric determinant estimates for that flag
remain separate tasks.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical

namespace TwoBand.Height.SymPresentationResult

variable {F : CyclotomicFieldData} {N : ℕ} {P : CorePartition N}
    {t a b : Fin N → ℕ} {Cls : Type} [DecidableEq Cls] {cls : F.G × Fin N → Cls}
    {m J₀ K : ℕ} (pres : SymPresentationResult F P t a b cls m J₀ K)

/-- Packet orders count the marked leaves. -/
theorem pkt_order_count (j : pres.ιP) (g : F.G) (u : ℝ) :
    pres.q_pkt j g u =
      ((Finset.univ.filter (fun l => pres.d_leaf j l g u = 1)).card : ℝ) := by
  rw [← pres.hpkt_sum]
  have hf : ∀ l, pres.d_leaf j l g u = if pres.d_leaf j l g u = 1 then 1 else 0 := by
    intro l
    rcases (pres.hleaf_spec j l).2 g u with h | h <;> simp [h]
  exact (Finset.sum_congr rfl fun l _ => hf l).trans (by
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one])

/-- Every symmetric or scalar output order is a nonnegative integer bounded
by the number of packet leaves. -/
theorem output_order_nat (g : F.G) (u : ℝ) (i : Fin (2 * m + 1) ⊕ pres.ιH) :
    ∃ n : ℕ, n ≤ pres.D.numLeaves ∧
      Sum.elim (fun k => symTargetProfile F P t a m k g u)
        (fun h => pres.q_sc h g u) i = (n : ℝ) := by
  obtain ⟨e, he⟩ := pres.order_equiv g u
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [← he, pres.pkt_order_count]
  exact ⟨_, (Finset.card_filter_le _ _).trans_eq (by simp), rfl⟩

end TwoBand.Height.SymPresentationResult

namespace TwoBand.Height.FilteredExchange

variable {E : Type*} [Field E]
variable {V X Y : Type*}
  [AddCommGroup V] [Module E V] [AddCommGroup X] [Module E X]
  [AddCommGroup Y] [Module E Y]

/-- At one level of a slot, transport the input space by the common coordinate
map and take the induced subspace and quotient filtrations in block order. -/
def Induces (f : V ≃ₗ[E] X × Y) (U : Submodule E V)
    (L : Submodule E X) (H : Submodule E Y) : Prop :=
  (U.map f.toLinearMap).comap (LinearMap.inl E X Y) = L ∧
  (U.map f.toLinearMap).map (LinearMap.snd E X Y) = H

theorem induces_iff (f : V ≃ₗ[E] X × Y) (U : Submodule E V)
    (L : Submodule E X) (H : Submodule E Y) :
    Induces f U L H ↔
      (∀ x, f.symm (x, 0) ∈ U ↔ x ∈ L) ∧
      (∀ y, (∃ v ∈ U, (f v).2 = y) ↔ y ∈ H) := by
  unfold Induces
  rw [Submodule.ext_iff, Submodule.ext_iff]
  apply and_congr
  · apply forall_congr'
    intro x
    change ((x, 0) ∈ U.map f.toLinearMap ↔ x ∈ L) ↔ _
    rw [Submodule.mem_map]
    apply iff_congr _ Iff.rfl
    constructor
    · rintro ⟨v, hv, heq⟩
      change f v = (x, 0) at heq
      rwa [← heq, f.symm_apply_apply]
    · exact fun h => ⟨_, h, f.apply_symm_apply _⟩
  · apply forall_congr'
    intro y
    rw [Submodule.mem_map]
    apply iff_congr _ Iff.rfl
    constructor
    · rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨f v, ⟨v, hv, rfl⟩, rfl⟩

variable {r m : ℕ}

abbrev Rows (E : Type*) (r : ℕ) := Fin r → E

/-- Inclusion and projection for the chosen coordinates in an arbitrary basis. -/
def inject (A : Rows E r ≃ₗ[E] X × Rows E m) : Rows E m →ₗ[E] Rows E r :=
  A.symm.toLinearMap.comp (LinearMap.inr E X _)

def project (A : Rows E r ≃ₗ[E] X × Rows E m) : Rows E r →ₗ[E] Rows E m :=
  (LinearMap.snd E X _).comp A.toLinearMap

@[simp] theorem apply_inject (A : Rows E r ≃ₗ[E] X × Rows E m) (w : Rows E m) :
    A (inject A w) = (0, w) :=
  A.apply_symm_apply _

@[simp] theorem project_apply (A : Rows E r ≃ₗ[E] X × Rows E m) (v : Rows E r) :
    project A v = (A v).2 := rfl

/-- P describes the unchanged coordinates and Q describes the coordinates
at which the exchange takes place. -/
def split (A : Rows E r ≃ₗ[E] X × Rows E m) (P : Submodule E X)
    (Q : Submodule E (Rows E m)) : Submodule E (Rows E r) :=
  (P.prod Q).comap A.toLinearMap

@[simp] theorem mem_split (A : Rows E r ≃ₗ[E] X × Rows E m) (P : Submodule E X)
    (Q : Submodule E (Rows E m)) (v : Rows E r) :
    v ∈ split A P Q ↔ (A v).1 ∈ P ∧ (A v).2 ∈ Q := Iff.rfl

/-- Increase in the chosen class. The graph kernel receives the old level and
the symmetric quotient receives the enlarged one. -/
theorem increase (A : Rows E r ≃ₗ[E] X × Rows E m)
    (P : Submodule E X) {L H : Submodule E (Rows E m)} (hLH : L ≤ H) :
    Induces (symIncreaseEquiv (inject A)) ((split A P L).prod H) L (split A P H) := by
  rw [induces_iff]
  constructor
  · intro w
    change ((0 - inject A w, w) ∈ (split A P L).prod H) ↔ _
    simp [Submodule.mem_prod, and_iff_left_of_imp (show w ∈ L → w ∈ H from fun h => hLH h)]
  · intro v
    constructor
    · rintro ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
      change u + inject A w ∈ split A P H
      obtain ⟨hx, hy⟩ := (mem_split _ _ _ _).mp hu
      simpa using And.intro hx (H.add_mem (hLH hy) hw)
    · intro hv
      obtain ⟨hx, hy⟩ := (mem_split _ _ _ _).mp hv
      refine ⟨(v - inject A (A v).2, (A v).2), ⟨?_, hy⟩, ?_⟩
      · change v - inject A (A v).2 ∈ split A P L
        simp [hx]
      · exact sub_add_cancel _ _

/-- Decrease in the chosen class. The graph subspace receives the smaller
level and the auxiliary quotient receives the old one. -/
theorem decrease (A : Rows E r ≃ₗ[E] X × Rows E m)
    (P : Submodule E X) {L H : Submodule E (Rows E m)} (hLH : L ≤ H) :
    Induces (symDecreaseEquiv (project A)) ((split A P H).prod L) (split A P L) H := by
  rw [induces_iff]
  constructor
  · intro v
    change ((v, 0 + project A v) ∈ (split A P H).prod L) ↔ _
    simp only [Submodule.mem_prod, mem_split, zero_add, project_apply]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hLH h.2⟩, h.2⟩⟩
  · intro w
    constructor
    · rintro ⟨⟨u, z⟩, ⟨hu, hz⟩, rfl⟩
      exact H.sub_mem (hLH hz) ((mem_split _ _ _ _).mp hu).2
    · intro hw
      refine ⟨(-inject A w, 0), ⟨?_, L.zero_mem⟩, ?_⟩
      · change -inject A w ∈ split A P H
        simp [hw]
      · change 0 - project A (-inject A w) = w
        simp

/-- At exterior slots the auxiliary level maps inside the symmetric level
during an increase. The symmetric filtration itself is unchanged, with no
assumption that it is adapted to the chosen class basis. -/
theorem increase_exterior (i : Rows E m →ₗ[E] Rows E r)
    (U : Submodule E (Rows E r)) (L : Submodule E (Rows E m))
    (h : ∀ w ∈ L, i w ∈ U) :
    Induces (symIncreaseEquiv i) (U.prod L) L U := by
  rw [induces_iff]
  constructor
  · intro w
    change (0 - i w ∈ U ∧ w ∈ L) ↔ _
    exact ⟨And.right, fun hw => ⟨U.sub_mem U.zero_mem (h w hw), hw⟩⟩
  · intro v
    constructor
    · rintro ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
      exact U.add_mem hu (h w hw)
    · intro hv
      exact ⟨(v, 0), ⟨hv, L.zero_mem⟩, show v + i 0 = v by simp⟩

/-- At exterior slots the symmetric level projects inside the auxiliary
level during a decrease. Both filtrations are unchanged. -/
theorem decrease_exterior (p : Rows E r →ₗ[E] Rows E m)
    (U : Submodule E (Rows E r)) (L : Submodule E (Rows E m))
    (h : ∀ v ∈ U, p v ∈ L) :
    Induces (symDecreaseEquiv p) (U.prod L) U L := by
  rw [induces_iff]
  constructor
  · intro v
    change (v ∈ U ∧ 0 + p v ∈ L) ↔ _
    exact ⟨And.left, fun hv => ⟨hv, L.add_mem L.zero_mem (h v hv)⟩⟩
  · intro w
    constructor
    · rintro ⟨⟨v, z⟩, ⟨hv, hz⟩, rfl⟩
      exact L.sub_mem hz (h v hv)
    · intro hw
      exact ⟨(0, w), ⟨U.zero_mem, hw⟩, show w - p 0 = w by simp⟩

/-- The subspace spanned by scalar lines whose order reaches a given level.
Orders are allowed to be real so this can be applied directly to the profiles
without any rounding or conversion of the profiles. -/
def scalarLevel (E : Type*) [Field E] (q : Fin m → ℝ) (l : ℝ) :
    Submodule E (Rows E m) where
  carrier := {x | ∀ i, q i < l → x i = 0}
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  smul_mem' a _ hx i hi := by simp [hx i hi]
  zero_mem' _ _ := rfl

theorem scalarLevel_mono {p q : Fin m → ℝ} (h : ∀ i, p i ≤ q i) (l : ℝ) :
    scalarLevel E p l ≤ scalarLevel E q l :=
  fun _ hx i hi => hx i ((h i).trans_lt hi)

theorem scalarLevel_full {q : Fin m → ℝ} {l : ℝ} (h : ∀ i, l ≤ q i) :
    scalarLevel E q l = ⊤ := by
  exact top_unique fun _ _ i hi => (hi.not_ge (h i)).elim

theorem scalarLevel_empty {q : Fin m → ℝ} {l : ℝ} (h : ∀ i, q i < l) :
    scalarLevel E q l = ⊥ := by
  exact bot_unique fun _ hx => (show _ = 0 from funext fun i => hx i (h i))

theorem scalarLevel_eq_span (q : Fin m → ℝ) (l : ℝ) :
    scalarLevel E q l = Submodule.span E
      {v | ∃ i : Fin m, l ≤ q i ∧ Pi.single i (1 : E) = v} := by
  apply le_antisymm
  · intro x hx
    have hex : x = ∑ i, x i • (Pi.single i (1 : E) : Rows E m) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hex]
    apply Submodule.sum_mem
    intro i _
    rcases le_or_gt l (q i) with hi | hi
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [hx i hi, zero_smul]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩ j hj
    have hji : j ≠ i := fun e => hj.not_ge (e.symm ▸ hi)
    exact Pi.single_eq_of_ne hji _

/-- Agreement with the original packet filtration at every natural-number level. -/
theorem scalarLevel_eq_ofOrders (q : Fin m → ℕ) (l : ℕ) :
    scalarLevel E (fun i => (q i : ℝ)) l =
      (SlotFiltration.ofOrders (E := E) (fun i => Pi.single i (1 : E)) q).level l := by
  by_cases hl : l = 0
  · subst l
    exact (scalarLevel_full (fun i => by simp)).trans (SlotFiltration.level_zero _).symm
  · rw [scalarLevel_eq_span]
    simp [SlotFiltration.ofOrders, hl]

/-- At each positive level at most one component is active. -/
def oneComponent (c : Fin m) (U : Submodule E (Rows E r)) :
    Submodule E (Fin m → Rows E r) where
  carrier := {v | v c ∈ U ∧ ∀ j, j ≠ c → v j = 0}
  add_mem' hx hy := ⟨U.add_mem hx.1 hy.1, fun j hj => by simp [hx.2 j hj, hy.2 j hj]⟩
  smul_mem' a _ hx := ⟨U.smul_mem a hx.1, fun j hj => by simp [hx.2 j hj]⟩
  zero_mem' := ⟨U.zero_mem, fun _ _ => rfl⟩

/-- On one-component levels the coordinate sum has zero filtered kernel,
and the quotient is exactly the active level. This also applies off the
union of the supports, by setting the active level to zero. -/
theorem merge (hm : 0 < m) (c : Fin m) (U : Submodule E (Rows E r)) :
    Induces (sumComponentsEquiv E hm) (oneComponent c U) ⊥ U := by
  have hsum : ∀ v ∈ oneComponent c U, (sumComponentsEquiv E hm v).2 = v c := by
    intro v hv
    change ∑ j, v j = v c
    exact Finset.sum_eq_single c (fun j _ hj => hv.2 j hj) (by simp)
  rw [induces_iff]
  constructor
  · intro x
    constructor
    · intro hx
      let f := sumComponentsEquiv E (rV := r) hm
      let v := f.symm (x, 0)
      have hv : f v = (x, 0) := f.apply_symm_apply _
      have hv0 : v c = 0 := (hsum _ hx).symm.trans (congrArg Prod.snd hv)
      have hz : v = 0 := by
        ext j : 1
        by_cases hj : j = c
        · exact hj.symm ▸ hv0
        · exact hx.2 _ hj
      rw [hz, map_zero] at hv
      exact (congrArg Prod.fst hv).symm
    · intro hx
      change x = 0 at hx
      rw [hx, show ((0, 0) : (Fin (m - 1) → Rows E r) × Rows E r) = 0 by rfl, map_zero]
      exact (oneComponent c U).zero_mem
  · intro y
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [hsum _ hv]
      exact hv.1
    · intro hy
      have hv : Pi.single c y ∈ oneComponent c U :=
        ⟨by simpa using hy, fun j hj => Pi.single_eq_of_ne hj _⟩
      exact ⟨_, hv, (hsum _ hv).trans (Pi.single_eq_same _ _)⟩

/-! ## Interlacing with the actual clipped orders -/

/-- The coordinates of the middle, lower half and upper half of the list, in
that order. The xth entry of either half is at distance x+1 from the middle. -/
abbrev Chart (E : Type*) [Field E] (m : ℕ) :=
  Rows E (2 * m + 1) ≃ₗ[E] (E × Rows E m) × Rows E m

/-- Select the lower half instead of the upper half, using the same basis. -/
def flip (A : Chart E m) : Chart E m :=
  A.trans {
    toFun := fun p => ((p.1.1, p.2), p.1.2)
    invFun := fun p => ((p.1.1, p.2), p.1.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

/-- Nonnegative integer data at a single piece, set to zero off the component. -/
structure Piece where
  t : ℕ
  a : ℕ
  b : ℕ

namespace Piece

variable (p : Piece) (m J : ℕ)

def center := (2 * m : ℝ) * (p.t : ℝ)

def width (j : ℕ) := (p.b : ℝ) * (clipMesh m J j : ℝ)

def ramp (j : ℕ) (x : Fin m) :=
  min ((p.a : ℝ) * ((x.val + 1 : ℕ) : ℝ)) (p.width m J j)

def above (j : ℕ) (x : Fin m) := p.center m + p.ramp m J j x

def below (j : ℕ) (x : Fin m) := p.center m - p.ramp m J j x

theorem width_nonneg (j : ℕ) : 0 ≤ p.width m J j := by unfold width; positivity

theorem ramp_nonneg (j : ℕ) (x : Fin m) : 0 ≤ p.ramp m J j x :=
  le_min (by positivity) (p.width_nonneg _ _ _)

theorem ramp_mono (j : ℕ) (x : Fin m) : p.ramp m J j x ≤ p.ramp m J (j + 1) x :=
  min_le_min le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (clipMesh_mono m J (Nat.le_succ j))) (by positivity))

variable {m}

/-- The middle line is either full or zero at every level. -/
def middle (E : Type*) [Field E] (m : ℕ) (l : ℝ) : Submodule E E :=
  if l ≤ p.center m then ⊤ else ⊥

/-- Current clipped symmetric level. The upper and lower halves may have
advanced to different mesh points. -/
def level (A : Chart E m) (up down : ℕ) (l : ℝ) : Submodule E (Rows E (2 * m + 1)) :=
  split A ((p.middle E m l).prod (scalarLevel E (p.below m J down) l))
    (scalarLevel E (p.above m J up) l)

theorem level_flip (A : Chart E m) (up down : ℕ) (l : ℝ) :
    p.level J A up down l =
      split (flip A) ((p.middle E m l).prod (scalarLevel E (p.above m J up) l))
        (scalarLevel E (p.below m J down) l) := by
  ext v
  simp only [level, mem_split, Submodule.mem_prod]
  change ((_ ∧ _) ∧ _) ↔ (((A v).1.1 ∈ p.middle E m l ∧
    (A v).2 ∈ scalarLevel E (p.above m J up) l) ∧
    (A v).1.2 ∈ scalarLevel E (p.below m J down) l)
  tauto

theorem level_full (A : Chart E m) (up down : ℕ) (l : ℝ)
    (hl : l ≤ p.center m - p.width m J down) :
    p.level J A up down l = ⊤ := by
  have hc : l ≤ p.center m := hl.trans (sub_le_self _ (p.width_nonneg _ _ _))
  have hb : ∀ i, l ≤ p.below m J down i :=
    fun i => hl.trans (sub_le_sub_left (min_le_right _ _) _)
  have ha : ∀ i, l ≤ p.above m J up i :=
    fun i => hc.trans (le_add_of_nonneg_right (p.ramp_nonneg _ _ _ i))
  refine top_unique fun v _ => ?_
  simp [level, middle, hc, scalarLevel_full ha, scalarLevel_full hb]

theorem level_empty (A : Chart E m) (up down : ℕ) (l : ℝ)
    (hl : p.center m + p.width m J up < l) :
    p.level J A up down l = ⊥ := by
  have hc : p.center m < l :=
    (le_add_of_nonneg_right (p.width_nonneg _ _ _)).trans_lt hl
  have hb : ∀ i, p.below m J down i < l :=
    fun i => (sub_le_self _ (p.ramp_nonneg _ _ _ i)).trans_lt hc
  have ha : ∀ i, p.above m J up i < l :=
    fun i => (add_le_add_right (min_le_right _ _) _).trans_lt hl
  apply bot_unique
  intro v hv
  simp only [level, mem_split, Submodule.mem_prod, middle, ite_eq_right hc.not_ge,
    scalarLevel_empty ha, scalarLevel_empty hb] at hv
  change v = 0
  apply A.injective
  rw [map_zero]
  exact Prod.ext (Prod.ext hv.1.1 hv.1.2) hv.2

theorem step_up (A : Chart E m) (j : ℕ) (l : ℝ) :
    Induces (symIncreaseEquiv (inject A))
      ((p.level J A j j l).prod (scalarLevel E (p.above m J (j + 1)) l))
      (scalarLevel E (p.above m J j) l) (p.level J A (j + 1) j l) :=
  increase A _ (scalarLevel_mono
    (fun x => add_le_add_right (p.ramp_mono m J j x) _) l)

theorem step_down (A : Chart E m) (j : ℕ) (l : ℝ) :
    Induces (symDecreaseEquiv (project (flip A)))
      ((p.level J A (j + 1) j l).prod (scalarLevel E (p.below m J (j + 1)) l))
      (p.level J A (j + 1) (j + 1) l) (scalarLevel E (p.below m J j) l) := by
  rw [level_flip, level_flip]
  exact decrease (flip A) _ (scalarLevel_mono
    (fun x => sub_le_sub_left (p.ramp_mono m J j x) _) l)

theorem outside_up (A B : Chart E m) (up j : ℕ) (l : ℝ) :
    let L := scalarLevel E (m := m) (fun _ => p.center m - p.width m J j) l
    Induces (symIncreaseEquiv (inject B)) ((p.level J A up j l).prod L)
      L (p.level J A up j l) := by
  intro L
  apply increase_exterior
  intro w hw
  rcases le_or_gt l (p.center m - p.width m J j) with hl | hl
  · rw [p.level_full J _ _ _ _ hl]
    exact Submodule.mem_top
  · have hzero : w = 0 := funext fun i => hw i hl
    rw [hzero, map_zero]
    exact Submodule.zero_mem _

theorem outside_down (A B : Chart E m) (up down : ℕ) (l : ℝ) :
    let H := scalarLevel E (m := m) (fun _ => p.center m + p.width m J up) l
    Induces (symDecreaseEquiv (project (flip B))) ((p.level J A up down l).prod H)
      (p.level J A up down l) H := by
  intro H
  apply decrease_exterior
  intro v hv
  rcases le_or_gt l (p.center m + p.width m J up) with hl | hl
  · exact fun _ hi => (hi.not_ge hl).elim
  · rw [p.level_empty J _ _ _ _ hl] at hv
    change v = 0 at hv
    rw [hv, map_zero]
    exact H.zero_mem

end Piece

section Component

variable {F : CyclotomicFieldData} {N : ℕ} {Cls : Type} [DecidableEq Cls]
    (t a b : Fin N → ℕ) (cls : F.G × Fin N → Cls) (J : ℕ)
    (C : Finset F.G) (c : Cls)

def data (s : F.G × Fin N) : Piece :=
  if s.1 ∈ C then ⟨t s.2, a s.2, b s.2⟩ else ⟨0, 0, 0⟩

/-- Convert the exchanged order at a piece to clipped list coordinates.
On the exterior of the chosen class the incoming and outgoing orders agree. -/
theorem order_formula (s : F.G × Fin N) (d : Bool) (k e : ℕ) :
    let p := data t a b C s
    (fun x => exchPieceVal F t a b cls m J C c d x k e s) =
      if a s.2 ≠ 0 ∧ cls s = c then
        if d then p.below m J k else p.above m J k
      else
        if d then fun _ => p.center m + p.width m J e
        else fun _ => p.center m - p.width m J e := by
  intro p
  funext x
  by_cases hs : s.1 ∈ C <;> by_cases hc : a s.2 ≠ 0 ∧ cls s = c <;>
    cases d <;> simp [exchPieceVal, p, data, hs, hc, Piece.below, Piece.above,
      Piece.center, Piece.width, Piece.ramp]

/-- At every piece, one and the same graph map implements the increase.
Other classes may already have advanced their upper half in this round.
The auxiliary input and output are the two scalar orders used by the
presentation builder. -/
theorem increase_piece (A : Cls → Chart E m) (j : ℕ) (s : F.G × Fin N)
    (up : ℕ) (hup : a s.2 ≠ 0 ∧ cls s = c → up = j) (l : ℝ) :
    let p := data t a b C s
    let level := fun k => p.level J (A (cls s)) k j l
    let aux := fun k => scalarLevel E
      (fun x => exchPieceVal F t a b cls m J C c false x k j s) l
    Induces (symIncreaseEquiv (inject (A c))) ((level up).prod (aux (j + 1)))
      (aux j) (level (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else up)) := by
  intro p level aux
  by_cases hc : a s.2 ≠ 0 ∧ cls s = c
  · have hu := hup hc
    simp only [aux, order_formula, ite_eq_left hc, ↓reduceIte, level, hu, Bool.false_eq_true]
    rw [hc.2]
    exact p.step_up J (A c) j l
  · simp only [aux, order_formula, hc, ↓reduceIte, level, Bool.false_eq_true]
    exact p.outside_up J (A (cls s)) (A c) up j l

/-- Analogous common map for the decreases. At this stage the upper half
at each piece has already reached the next mesh point. -/
theorem decrease_piece (A : Cls → Chart E m) (j : ℕ) (s : F.G × Fin N)
    (down : ℕ) (hdn : a s.2 ≠ 0 ∧ cls s = c → down = j) (l : ℝ) :
    let p := data t a b C s
    let level := fun k => p.level J (A (cls s)) (j + 1) k l
    let aux := fun k => scalarLevel E
      (fun x => exchPieceVal F t a b cls m J C c true x k (j + 1) s) l
    Induces (symDecreaseEquiv (project (flip (A c))))
      ((level down).prod (aux (j + 1)))
      (level (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else down)) (aux j) := by
  intro p level aux
  by_cases hc : a s.2 ≠ 0 ∧ cls s = c
  · have hd := hdn hc
    simp only [aux, order_formula, ite_eq_left hc, ↓reduceIte, level, hd]
    rw [hc.2]
    exact p.step_down J (A c) j l
  · simp only [aux, order_formula, hc, ↓reduceIte, level]
    exact p.outside_down J (A (cls s)) (A c) (j + 1) down l

end Component

/-! ## Exact start and end levels -/

def middleIndex (m : ℕ) : Fin (2 * m + 1) := ⟨m, by omega⟩

def minusIndex (x : Fin m) : Fin (2 * m + 1) := ⟨m - (x.val + 1), by omega⟩

def plusIndex (x : Fin m) : Fin (2 * m + 1) := ⟨m + (x.val + 1), by omega⟩

theorem index_cases (k : Fin (2 * m + 1)) :
    k = middleIndex m ∨ (∃ x : Fin m, k = minusIndex x) ∨ ∃ x : Fin m, k = plusIndex x := by
  rcases lt_trichotomy k.val m with h | h | h
  · exact Or.inr (Or.inl ⟨⟨m - (k.val + 1), by omega⟩, Fin.ext (by simp [minusIndex]; omega)⟩)
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inr ⟨⟨k.val - (m + 1), by omega⟩, Fin.ext (by simp [plusIndex]; omega)⟩)

/-- Split monomial coordinates into the middle line and the two half lists. -/
def coordinates (E : Type*) [Field E] (m : ℕ) : Chart E m where
  toFun := fun v => ((v (middleIndex m), fun x => v (minusIndex x)), fun x => v (plusIndex x))
  invFun := fun w i =>
    if h : i.val < m then w.1.2 ⟨m - (i.val + 1), by omega⟩
    else if h' : m < i.val then w.2 ⟨i.val - (m + 1), by omega⟩
    else w.1.1
  left_inv v := by
    funext i
    rcases lt_trichotomy i.val m with h | h | h
    · simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; simp [minusIndex]; omega
    · simp only [h, lt_self_iff_false, ↓reduceDIte]
      exact congrArg v (Fin.ext h.symm)
    · simp only [h, h.not_gt, ↓reduceDIte]
      congr 1; apply Fin.ext; simp [plusIndex]; omega
  right_inv w := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp [middleIndex]
    · funext i
      simp only [minusIndex, show m - (i.val + 1) < m by omega, ↓reduceDIte]
      exact congrArg w.1.2 (Fin.ext (by simp; omega))
    · funext i
      simp only [plusIndex, show ¬ m + (i.val + 1) < m by omega,
        show m < m + (i.val + 1) by omega, ↓reduceDIte]
      exact congrArg w.2 (Fin.ext (by simp; omega))
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

namespace Piece

variable (p : Piece) (J : ℕ)

/-- At the start every coordinate has the same order, in any basis. -/
theorem start (A : Chart E m) (l : ℝ) :
    p.level J A 0 0 l = if l ≤ p.center m then ⊤ else ⊥ := by
  split_ifs with h
  · exact p.level_full J _ _ _ _ (by simpa [width, clipMesh_zero] using h)
  · exact p.level_empty J _ _ _ _ (by simpa [width, clipMesh_zero] using lt_of_not_ge h)

/-- The target at one piece of the partition. -/
def target (k : Fin (2 * m + 1)) := p.center m + ((k.val : ℝ) - (m : ℝ)) * (p.a : ℝ)

theorem ramp_last (hJ : 1 ≤ J) (hab : p.a ≤ p.b) (x : Fin m) :
    p.ramp m J J x = (p.a : ℝ) * ((x.val + 1 : ℕ) : ℝ) := by
  unfold ramp width
  rw [clipMesh_self m hJ]
  exact min_eq_left (mul_le_mul (Nat.cast_le.mpr hab) (Nat.cast_le.mpr x.isLt)
    (by positivity) (by positivity))

theorem target_below (hJ : 1 ≤ J) (hab : p.a ≤ p.b) (x : Fin m) :
    p.target (minusIndex x) = p.below m J J x := by
  unfold target below
  rw [p.ramp_last J hJ hab]
  simp only [minusIndex, Nat.cast_sub x.isLt]
  ring

theorem target_above (hJ : 1 ≤ J) (hab : p.a ≤ p.b) (x : Fin m) :
    p.target (plusIndex x) = p.above m J J x := by
  unfold target above
  rw [p.ramp_last J hJ hab]
  simp only [plusIndex, Nat.cast_add]
  ring

theorem mem_middle (x : E) (l : ℝ) :
    x ∈ p.middle E m l ↔ (p.target (middleIndex m) < l → x = 0) := by
  have he : p.target (middleIndex m) = p.center m := by simp [target, middleIndex]
  rw [he]
  by_cases h : l ≤ p.center m
  · simp [middle, h, h.not_gt]
  · rw [middle, ite_eq_right h]
    exact ⟨fun hx _ => hx, fun hx => hx (lt_of_not_ge h)⟩

/-- At the last mesh point the level is exactly the target monomial
filtration in the specified coordinates. -/
theorem finish (hJ : 1 ≤ J) (hab : p.a ≤ p.b)
    (A : Rows E (2 * m + 1) ≃ₗ[E] Rows E (2 * m + 1)) (l : ℝ) :
    p.level J (A.trans (coordinates E m)) J J l =
      (scalarLevel E p.target l).comap A.toLinearMap := by
  ext v
  let w := A v
  change ((w (middleIndex m) ∈ p.middle E m l ∧
    (fun x => w (minusIndex x)) ∈ scalarLevel E (p.below m J J) l) ∧
    (fun x => w (plusIndex x)) ∈ scalarLevel E (p.above m J J) l) ↔
    w ∈ scalarLevel E p.target l
  rw [mem_middle]
  constructor
  · intro h k hk
    rcases index_cases k with rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact h.1.1 hk
    · exact h.1.2 x (by rwa [← p.target_below J hJ hab])
    · exact h.2 x (by rwa [← p.target_above J hJ hab])
  · intro h
    exact ⟨⟨h _, fun x hx => h _ (by rwa [p.target_below J hJ hab])⟩,
      fun x hx => h _ (by rwa [p.target_above J hJ hab])⟩

end Piece

/-! ## Sequence every class of every round -/

section Path

variable {S α β : Type*}

/-- A sequence of labelled steps with one intermediate state shared by each
pair of consecutive steps. -/
def Path (R : α → S → S → Prop) (s : S) : List α → S → Prop
  | [], t => s = t
  | a :: as, t => ∃ u, R a s u ∧ Path R u as t

theorem Path.append {R : α → S → S → Prop} {s u t : S} {l k : List α}
    (h : Path R s l u) (h' : Path R u k t) : Path R s (l ++ k) t := by
  induction l generalizing s with
  | nil =>
    change s = u at h
    exact h.symm ▸ h'
  | cons a l ih =>
    obtain ⟨v, hstep, hrest⟩ := h
    exact ⟨v, hstep, ih hrest⟩

theorem path_finset [DecidableEq β] {R : α → S → S → Prop} (f : Finset β → S)
    (g : β → α) (hstep : ∀ D c, c ∉ D → R (g c) (f D) (f (insert c D)))
    {l : List β} (hl : l.Nodup) :
    Path R (f ∅) (l.reverse.map g) (f l.toFinset) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.reverse_cons, List.map_append, List.toFinset_cons]
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hl
    exact (ih hd).append ⟨_, hstep _ c (by simpa using hn), rfl⟩

theorem path_range {R : α → S → S → Prop} (f : ℕ → S) (g : ℕ → List α)
    (hstep : ∀ j, Path R (f j) (g j) (f (j + 1))) (J : ℕ) :
    Path R (f 0) ((List.range J).flatMap g) (f J) := by
  induction J with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact ih.append (hstep j)

end Path

section Schedule

variable {F : CyclotomicFieldData} {N : ℕ} {Cls : Type} [DecidableEq Cls]
    (t a b : Fin N → ℕ) (cls : F.G × Fin N → Cls) (J : ℕ)
    (C : Finset F.G) (A : Cls → Chart E m)

abbrev State (E : Type*) [Field E] (F : CyclotomicFieldData) (N m : ℕ) :=
  F.G × Fin N → ℝ → Submodule E (Rows E (2 * m + 1))

/-- The state of the symmetric filtration at a round boundary. -/
def boundary (j : ℕ) : State E F N m :=
  fun s l => (data t a b C s).level J (A (cls s)) j j l

/-- State during increases or decreases, with the given set of classes already
processed in the current phase. -/
def phase (j : ℕ) (dec : Bool) (D : Finset Cls) : State E F N m :=
  fun s l =>
    let k := if a s.2 ≠ 0 ∧ cls s ∈ D then j + 1 else j
    let level := (data t a b C s).level J (A (cls s))
    if dec then level (j + 1) k l else level k j l

/-- Every step transports all levels at all slots by one fixed graph map.
The auxiliary orders for the source and sink are precisely those in the
profile calculation. -/
def Transition (key : ℕ × Bool × Cls) (U V : State E F N m) : Prop :=
  let (j, d, c) := key
  ∀ s l,
    let aux := fun k => scalarLevel E
      (fun x => exchPieceVal F t a b cls m J C c d x k (if d then j+1 else j) s) l
    if d then
      Induces (symDecreaseEquiv (project (flip (A c)))) ((U s l).prod (aux (j + 1)))
        (V s l) (aux j)
    else
      Induces (symIncreaseEquiv (inject (A c))) ((U s l).prod (aux (j + 1)))
        (aux j) (V s l)

theorem transition_phase (j : ℕ) (d : Bool) (D : Finset Cls) (c : Cls) (hc : c ∉ D) :
    Transition t a b cls J C A (j, d, c)
      (phase t a b cls J C A j d D) (phase t a b cls J C A j d (insert c D)) := by
  intro s l
  let k := if a s.2 ≠ 0 ∧ cls s ∈ D then j + 1 else j
  have hk : a s.2 ≠ 0 ∧ cls s = c → k = j := by
    intro h
    simp [k, h.2, hc]
  have hi :
      (if a s.2 ≠ 0 ∧ cls s ∈ insert c D then j + 1 else j) =
      (if a s.2 ≠ 0 ∧ cls s = c then j + 1 else k) := by
    by_cases hz : a s.2 = 0
    · simp [k, hz]
    by_cases he : cls s = c <;> simp [k, hz, he]
  cases d
  · simp only [phase, Bool.false_eq_true, ↓reduceIte, hi]
    exact increase_piece t a b cls J C c A j s k hk l
  · simp only [phase, ↓reduceIte, hi]
    exact decrease_piece t a b cls J C c A j s k hk l

theorem phase_complete (j : ℕ) (d : Bool) :
    phase t a b cls J C A j d (markedClassesIn F a cls C) =
      fun s l => (data t a b C s).level J (A (cls s)) (j + 1) (if d then j + 1 else j) l := by
  funext s l
  by_cases hm : a s.2 ≠ 0 ∧ cls s ∈ markedClassesIn F a cls C
  · cases d <;> simp only [phase, ite_eq_left hm, Bool.false_eq_true, ↓reduceIte]
  have hzero : (data t a b C s).a = 0 := by
    by_cases hs : s.1 ∈ C
    · by_cases ha : a s.2 = 0
      · simp [data, hs, ha]
      exact (hm ⟨ha, Finset.mem_image.mpr ⟨s, by simp [hs, ha], rfl⟩⟩).elim
    · simp [data, hs]
  let p := data t a b C s
  have hz : ∀ i (x : Fin m), p.ramp m J i x = 0 := by
    intro i x
    have hpa : p.a = 0 := hzero
    simp [Piece.ramp, hpa, min_eq_left (p.width_nonneg m J i)]
  have he : ∀ i k, p.level J (A (cls s)) i k l = p.level J (A (cls s)) j j l := by
    intro i k
    unfold Piece.level Piece.above Piece.below
    simp only [hz]
  cases d <;> simp only [phase, ite_eq_right hm, Bool.false_eq_true, ↓reduceIte] <;>
    exact (he _ _).trans (he _ _).symm

/-- Finish each phase in any order visiting each marked class exactly once. -/
theorem phase_path (j : ℕ) (d : Bool) (cs : List Cls) (hn : cs.Nodup)
    (hs : cs.toFinset = markedClassesIn F a cls C) :
    Path (Transition t a b cls J C A) (phase t a b cls J C A j d ∅)
      (cs.map (fun c => (j, d, c)))
      (fun s l => (data t a b C s).level J (A (cls s)) (j + 1) (if d then j + 1 else j) l) := by
  have h := path_finset (phase t a b cls J C A j d) (fun c => (j, d, c))
    (transition_phase t a b cls J C A j d) (List.nodup_reverse.mpr hn)
  rwa [List.reverse_reverse, List.toFinset_reverse, hs, phase_complete] at h

def roundKeys (cs : List Cls) (j : ℕ) : List (ℕ × Bool × Cls) :=
  cs.map (fun c => (j, false, c)) ++ cs.map (fun c => (j, true, c))

theorem round_path (cs : List Cls) (hn : cs.Nodup)
    (hs : cs.toFinset = markedClassesIn F a cls C) (j : ℕ) :
    Path (Transition t a b cls J C A) (boundary t a b cls J C A j)
      (roundKeys cs j) (boundary t a b cls J C A (j + 1)) := by
  have hup := phase_path t a b cls J C A j false cs hn hs
  have hdn := phase_path t a b cls J C A j true cs hn hs
  unfold phase at hup hdn
  simp only [Finset.notMem_empty, and_false, Bool.false_eq_true, ↓reduceIte] at hup hdn
  exact hup.append hdn

/-- Full symmetric exchange schedule on a component. The start level is
uniform over the entire symmetric block. The terminal level is the span
of precisely the target coordinates that reach the given order, in any
specified class basis. The schedule uses the auxiliary orders computed
by the profile construction and no additional exchanges. -/
theorem interlaced_path (hJ : 1 ≤ J) (hab : ∀ i, a i ≤ b i)
    (B : Cls → Rows E (2 * m + 1) ≃ₗ[E] Rows E (2 * m + 1))
    (cs : List Cls) (hn : cs.Nodup) (hs : cs.toFinset = markedClassesIn F a cls C) :
    Path (Transition t a b cls J C (fun c => (B c).trans (coordinates E m)))
      (fun s l => if l ≤ (data t a b C s).center m then ⊤ else ⊥)
      ((List.range J).flatMap (roundKeys cs))
      (fun s l => (scalarLevel E (data t a b C s).target l).comap (B (cls s)).toLinearMap) := by
  let A : Cls → Chart E m := fun c => (B c).trans (coordinates E m)
  have h := path_range (boundary t a b cls J C A) (roundKeys cs)
    (round_path t a b cls J C A cs hn hs) J
  have hab' : ∀ s : F.G × Fin N, (data t a b C s).a ≤ (data t a b C s).b := by
    intro s
    by_cases hc : s.1 ∈ C <;> simp [data, hc, hab]
  have hfin : boundary t a b cls J C A J =
      fun s l => (scalarLevel E (data t a b C s).target l).comap (B (cls s)).toLinearMap :=
    funext fun s => funext fun l =>
      (data t a b C s).finish J hJ (hab' s) (B (cls s)) l
  have hstart : boundary t a b cls J C A 0 =
      fun s l => if l ≤ (data t a b C s).center m then ⊤ else ⊥ :=
    funext fun s => funext fun l => (data t a b C s).start J (A (cls s)) l
  rwa [hstart, hfin] at h

end Schedule

end TwoBand.Height.FilteredExchange
