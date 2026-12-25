import TwoBand.Height.PacketTotals

/-!
# Global packet flag

Combine the distinguished blocks, one from each conjugation component.
At a positive level only the component containing the slot can be active.
Thus the common summation map has a kernel of zero orders and gives the
target monomial filtration on its quotient. These are algebraic assertions
and leave the norm and determinant estimates separate.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace TwoBand.Height.ScalarRouting

variable {E G : Type} [Field E]
local infixr:30 " ⊙ " => pair
variable {U A B H K T : Space E G} {P Q R S : Multiset (Profile G)}

theorem Same.refl (A : Space E G) : Same A A :=
  ⟨LinearEquiv.refl E _, fun _ _ => Iff.rfl⟩

theorem Same.swap (A B : Space E G) : Same (A ⊙ B) (B ⊙ A) :=
  ⟨LinearEquiv.prodComm E _ _, fun _ _ => and_comm⟩

theorem Around.focus (h : Around T A R) (k : Same T H) : Around H A R := by
  induction h with
  | center p => exact .center (p.trans k)
  | before c f _ ih => exact .before c f ih
  | after c _ f ih => exact .after c ih f

theorem Around.pair_right (h : Around T A R) (B : Space E G) :
    Around (T ⊙ B) (A ⊙ B) R := by
  induction h with
  | center p => exact .center (p.left B)
  | before c f _ ih => exact .before (c.fresh_right B) f ih
  | after c _ f ih => exact .after (c.fresh_left B) ih f

theorem Around.parallel (h : Around T A R) (k : Around H B S) :
    Around (T ⊙ H) (A ⊙ B) (R+S) := by
  induction h with
  | @center U p =>
    rw [zero_add]
    exact ((k.pair_right U).same (Same.swap _ _)).focus
      ((Same.swap _ _).trans (p.left H))
  | before c f _ ih =>
    rw [add_assoc]
    exact .before (c.fresh_right B) f ih
  | after c _ f ih =>
    rw [add_right_comm]
    exact .after (c.fresh_left B) ih f

theorem Around.refine_center (h : Around T A R) (k : Around H T S) :
    Around H A (R+S) := by
  induction h with
  | center p =>
    rw [zero_add]
    exact k.same p.symm
  | before c f _ ih =>
    rw [add_assoc]
    exact .before c f ih
  | after c _ f ih =>
    rw [add_right_comm]
    exact .after c ih f

theorem Flag.same (h : Flag A R) (k : Same A B) : Flag B R := by
  have hc := (cut_pair A (empty E G)).same ((Same.unit _).trans k)
  simpa only [add_zero] using Flag.cut hc h Flag.none

section Arrays

variable {W : Type} [AddCommGroup W] [Module E W] {n : ℕ}

theorem flag_array (r : Fin n → Multiset (Profile G)) (f : Fin n → Level G → Submodule E W)
    (h : ∀ i, Flag (cell (f i)) (r i)) : Flag (array f) (∑ i, r i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact Flag.none.same (array_nil _)
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact (Flag.cut (cut_pair _ _) (h 0)
      (ih (r ∘ Fin.succ) (f ∘ Fin.succ) (fun i => h i.succ))).same (array_cons f)

theorem around_array (p r : Fin n → Multiset (Profile G))
    (f : Fin n → Level G → Submodule E W)
    (h : ∀ i, ∃ V, Free V (p i) ∧ Around (cell (f i)) V (r i)) :
    ∃ V, Free V (∑ i, p i) ∧ Around (array f) V (∑ i, r i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact ⟨_,Free.none,Around.center (array_nil _)⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    obtain ⟨X,hX,hx⟩ := h 0
    obtain ⟨Y,hY,hy⟩ := ih (p ∘ Fin.succ) (r ∘ Fin.succ) (f ∘ Fin.succ) (fun i => h i.succ)
    exact ⟨_,hX.add hY,(hx.parallel hy).focus (array_cons f)⟩

/-- All lines have order zero, including the zero-dimensional case. -/
def emptyOrders (E G W : Type) [Field E] [AddCommGroup W] [Module E W] :
    Level G → Submodule E W := fun z => if z.2.2 ≤ 0 then ⊤ else ⊥

theorem null_array (n : ℕ) :
    Same (array (fun _ : Fin n => emptyOrders E G W))
      (cell (emptyOrders E G (Fin n → W))) := by
  refine ⟨LinearEquiv.refl E _, ?_⟩
  intro z x
  change x ∈ emptyOrders E G _ z ↔ ∀ i, x i ∈ emptyOrders E G _ z
  unfold emptyOrders
  split_ifs
  · exact ⟨fun _ _ => Submodule.mem_top, fun _ => Submodule.mem_top⟩
  · change x = 0 ↔ ∀ i, x i = 0
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩

theorem null_flag (n : ℕ) (h : Flag (cell (emptyOrders E G W)) R) :
    Flag (cell (emptyOrders E G (Fin n → W))) (n • R) :=
  by
    have hh := flag_array (fun _ : Fin n => R) (fun _ => emptyOrders E G W) (fun _ => h)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hh
    exact hh.same (null_array n)

end Arrays

end TwoBand.Height.ScalarRouting
namespace TwoBand.Height.FilteredExchange

open ScalarRouting

variable {E : Type} [Field E] {F : CyclotomicFieldData} {N m J : ℕ}
    {Cls : Type} [DecidableEq Cls] {P : CorePartition N}
    {t a b : Fin N → ℕ} {cls : F.G × Fin N → Cls}
    (B : Cls → Rows E (2 * m + 1) ≃ₗ[E] Rows E (2 * m + 1))

/-- The levels of the symmetric block. At a piece its coordinates are the
classes' monomial coordinates, evaluated with the target order profiles. -/
def targetLevel (P : CorePartition N) (t a : Fin N → ℕ) (cls : F.G × Fin N → Cls)
    (z : Level F.G) : Submodule E (Rows E (2*m+1)) :=
  let L := scalarLevel E (fun k => symTargetProfile F P t a m k z.1 z.2.1) z.2.2
  if hi : ∃ i, Inside P z.2.1 i then L.comap (B (cls (z.1,hi.choose))).toLinearMap else L

def localLevel (P : CorePartition N) (t a b : Fin N → ℕ) (cls : F.G × Fin N → Cls)
    (C : ↥(conjComponents F)) : Level F.G → Submodule E (Rows E (2*m+1)) :=
  wholeLevel P (fun s l =>
    (scalarLevel E (data t a b C.val s).target l).comap (B (cls s)).toLinearMap)

omit [DecidableEq Cls] in
theorem target_of_nonpositive (ha : ∀ i, a i ≤ 2*t i)
    (z : Level F.G) (hz : z.2.2 ≤ 0) : targetLevel B P t a cls z = ⊤ := by
  have hn : ∀ k, z.2.2 ≤ symTargetProfile F P t a m k z.1 z.2.1 := by
    intro k
    unfold symTargetProfile slotProfileOfPieces
    apply hz.trans
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hi : z.2.1 ∈ Set.Ico (P.ℓ i) (P.r i)
    · rw [Set.indicator_of_mem hi]
      have h : (a i : ℝ) ≤ 2 * t i := by exact_mod_cast ha i
      nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m : (0:ℝ) ≤ m),
        mul_nonneg (Nat.cast_nonneg k.val) (Nat.cast_nonneg (a i) : (0:ℝ) ≤ a i)]
    · exact le_of_eq (Set.indicator_of_notMem hi _).symm
  unfold targetLevel
  rw [scalarLevel_full hn]
  split <;> simp

omit [DecidableEq Cls] in
theorem local_eq (C : ↥(conjComponents F)) (z : Level F.G) :
    localLevel B P t a b cls C z =
      if z.1 ∈ C.val then targetLevel B P t a cls z
      else emptyOrders E F.G (Rows E (2*m+1)) z := by
  unfold localLevel wholeLevel targetLevel
  by_cases hi : ∃ i, Inside P z.2.1 i
  · simp only [hi, ↓reduceDIte]
    by_cases hc : z.1 ∈ C.val
    · simp only [hc, ↓reduceIte, data,
        symTargetProfile, eval_core _ _ _ _ hi.choose_spec]
      rfl
    · have hzero : (data t a b C.val (z.1,hi.choose)).target (m := m) = fun _ => 0 := by
        funext k
        simp [data, hc, Piece.target, Piece.center]
      simp only [hzero, scalarLevel_const, emptyOrders, hc, ↓reduceIte]
      split_ifs <;> simp
  · have hn : ∀ i, z.2.1 ∉ Set.Ico (P.ℓ i) (P.r i) := fun i hu => hi ⟨i,hu⟩
    simp [hi, symTargetProfile, slotProfileOfPieces, hn, scalarLevel_const, emptyOrders]

omit [DecidableEq Cls] in
/-- Merge all component copies in one fixed coordinate system. -/
theorem merge_cut (ha : ∀ i, a i ≤ 2*t i)
    {n : ℕ} (hn : 0 < n) (e : Fin n ≃ ↥(conjComponents F)) :
    Cut (array (fun i => localLevel B P t a b cls (e i)))
      (cell (emptyOrders E F.G (Fin (n - 1) → Rows E (2*m+1))))
      (cell (targetLevel B P t a cls)) := by
  apply cut_of_induces (sumComponentsEquiv E hn)
  intro z
  let T := targetLevel B P t a cls z
  let D := fun i => localLevel B P t a b cls (e i)
  change Induces _ ((array D).level z) _ _
  by_cases hz : z.2.2 ≤ 0
  · have ht := target_of_nonpositive B (P := P) (cls := cls) ha z hz
    have hu : (array D).level z = ⊤ := by
      refine top_unique fun _ _ i => ?_
      simp [D,local_eq,emptyOrders,hz,ht]
    rw [hu,ht]
    simp [emptyOrders,hz,Induces]
  · let c : ↥(conjComponents F) :=
      ⟨conjComponent F z.1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let j := e.symm c
    have hc : ∀ i, z.1 ∈ (e i).val ↔ i = j := by
      intro i
      rw [mem_conjComponent_iff_eq F (e i).property]
      constructor
      · intro h
        exact e.injective (by rw [show e j = c from e.apply_symm_apply _]; exact Subtype.ext h.symm)
      · rintro rfl
        rw [show e j = c from e.apply_symm_apply _]
    have hu : (array D).level z = oneComponent j T := by
      ext v
      change (∀ i, v i ∈ D i z) ↔ (v j ∈ T ∧ ∀ i, i ≠ j → v i = 0)
      have hd : ∀ i, D i z = if i = j then T else ⊥ := by
        intro i
        simp only [D,local_eq,hc,emptyOrders,hz,↓reduceIte,T]
      constructor
      · intro h
        exact ⟨by simpa [hd] using h j, fun i hne => by simpa [hd,hne] using h i⟩
      · rintro ⟨h,h'⟩ i
        rw [hd]
        split_ifs with he
        · exact he.symm ▸ h
        · exact h' i he
    rw [hu,emptyOrders,ite_eq_right hz]
    exact merge hn j T

/-- For every presentation made by the profile builder, the actual input
packets admit a common flag whose graded pieces are the target monomial
filtration and exactly the listed scalar residues. -/
theorem global_packet_flag {K : ℕ} (hJ : 1 ≤ J) (hab : ∀ i, a i ≤ b i)
    (hbt : ∀ i, b i ≤ 2 * t i)
    (pres : SymPresentationResult F P t a b cls m J K) :
    ∃ V, Free V (bag pres.q_pkt) ∧
      Around (cell (targetLevel B P t a cls)) V (bag pres.q_sc) := by
  let n := (conjComponents F).card
  have hn : 0 < n :=
    Finset.card_pos.mpr ⟨conjComponent F 1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let e : Fin n ≃ ↥(conjComponents F) := Fintype.equivOfCardEq (by simp [n])
  let D := fun i => localLevel B P t a b cls (e i)
  let T := cell (targetLevel B P t a cls)
  have hc := merge_cut B (P := P) (cls := cls) (b := b) (fun i => (hab i).trans (hbt i)) hn e
  have hz : ScalarRouting.Flag (cell (emptyOrders E F.G E))
      ({0} : Multiset (Presentation.Profile F)) :=
    ScalarRouting.Flag.single (E := E) 0
  have hzero := null_flag (n-1) (null_flag (2*m+1) hz)
  rw [← mul_smul] at hzero
  have hcenter : Around T T 0 := Around.center (Same.refl _)
  have hmerge := Around.before hc hzero hcenter
  rw [add_zero] at hmerge
  let p := fun C => componentPackets C pres.routes.packets
  let r := fun C => componentResidues C pres.routes.residues
  obtain ⟨V,hfree,haround⟩ := around_array (p ∘ e) (r ∘ e) D
    (fun i => component_realization pres.routes (e i) hJ hab B)
  have hp := e.sum_comp p
  have hr := e.sum_comp r
  change ∑ i, (p ∘ e) i = ∑ C, p C at hp
  change ∑ i, (r ∘ e) i = ∑ C, r C at hr
  rw [hp] at hfree
  rw [hr] at haround
  obtain ⟨hp',hr'⟩ := exact_totals pres.routes
  rw [hp',hr']
  exact ⟨V,hfree,haround.refine_center hmerge⟩

end TwoBand.Height.FilteredExchange
