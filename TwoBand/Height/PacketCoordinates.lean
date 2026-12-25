import TwoBand.Height.GlobalPacketFlag

/-!
# The common flag in the original packet coordinates

Use one bijection of the entire packet profiles to identify the direct sums
of scalar lines with the supplied packet coordinates. This reindexing does
not depend on the automorphism, frequency or level.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace TwoBand.Height.ScalarRouting

variable {E G I J : Type} [Field E]

abbrev byOrders (E : Type) [Field E] (p : I → Profile G) : Space E G where
  V := I → E
  level := fun z => {
    carrier := {x | ∀ i, x i ∈ (line E (p i)).level z}
    add_mem' := fun hx hy i => ((line E (p i)).level z).add_mem (hx i) (hy i)
    zero_mem' := fun i => ((line E (p i)).level z).zero_mem
    smul_mem' := fun a _ hx i => ((line E (p i)).level z).smul_mem a (hx i)
  }

theorem byOrders_mem (p : I → Profile G) (z : Level G) (x : I → E) :
    x ∈ (byOrders E p).level z ↔ ∀ i, p i z.1 z.2.1 < z.2.2 → x i = 0 :=
  forall_congr' fun _ => line_mem _ _ _

theorem byOrders_sum (p : I → Profile G) (q : J → Profile G) :
    Same (pair (byOrders E p) (byOrders E q)) (byOrders E (Sum.elim p q)) := by
  apply Same.symm
  refine ⟨LinearEquiv.sumArrowLequivProdArrow I J E E, ?_⟩
  intro z x
  constructor
  · intro h i
    cases i with
    | inl i => exact h.1 i
    | inr j => exact h.2 j
  · intro h
    exact ⟨fun i => h (.inl i), fun j => h (.inr j)⟩

theorem Free.enumerate {V : Space E G} {P : Multiset (Profile G)}
    (h : Free V P) :
    ∃ (I : Type) (_ : Fintype I) (q : I → Profile G), bag q = P ∧ Same V (byOrders E q) := by
  induction h with
  | none =>
    refine ⟨Fin 0, inferInstance, fun _ => 0, bag_zero _, LinearEquiv.refl E _, ?_⟩
    exact fun _ _ => ⟨fun _ => Submodule.mem_top, fun _ i => Fin.elim0 i⟩
  | single p =>
    let e : E ≃ₗ[E] (Fin 1 → E) := {
      toFun := fun x _ => x
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => congrArg f (Subsingleton.elim _ _)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    exact ⟨Fin 1, inferInstance, fun _ => p, bag_one _, e, fun _ _ =>
      ⟨fun h => h 0, fun h _ => h⟩⟩
  | add h k ih ik =>
    obtain ⟨I,_,p,rfl,hp⟩ := ih
    obtain ⟨J,_,q,rfl,hq⟩ := ik
    refine ⟨I ⊕ J, inferInstance, Sum.elim p q, ?_, ?_⟩
    · simp [bag, Fintype.sum_sum_type]
    · exact (hp.left _).trans (((Same.swap _ _).trans (hq.left _)).trans
        ((Same.swap _ _).trans (byOrders_sum _ _)))

theorem count_bag [Fintype I] (p : I → Profile G) (y : Profile G) :
    Multiset.count y (bag p) = Fintype.card {i // p i = y} := by
  change Multiset.count y ((Finset.univ : Finset I).val.map
    (fun i => ({p i} : Multiset (Profile G)))).sum = _
  rw [Multiset.count_sum, Fintype.card_subtype]
  change ∑ i, Multiset.count y ({p i} : Multiset (Profile G)) = _
  simp only [Multiset.count_singleton, eq_comm (a := y), ← Finset.sum_filter,
    Finset.sum_const, smul_eq_mul, mul_one]

theorem same_of_bag [Fintype I] [Fintype J] {p : I → Profile G} {q : J → Profile G}
    (h : bag p = bag q) : Same (byOrders E p) (byOrders E q) := by
  have hc : ∀ y, Fintype.card {i // p i = y} = Fintype.card {j // q j = y} := by
    intro y
    rw [← count_bag, ← count_bag, h]
  let f := fun y => Fintype.equivOfCardEq (hc y)
  let e := Equiv.ofFiberEquiv f
  have he : ∀ i, q (e i) = p i := Equiv.ofFiberEquiv_map f
  let L : (I → E) ≃ₗ[E] (J → E) := {
    toFun := fun x j => x (e.symm j)
    invFun := fun x i => x (e i)
    left_inv := fun x => funext fun i => congrArg x (e.symm_apply_apply i)
    right_inv := fun x => funext fun j => congrArg x (e.apply_symm_apply j)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  refine ⟨L, ?_⟩
  intro z x
  rw [byOrders_mem, byOrders_mem]
  constructor
  · intro hx i hi
    have hh := hx (e i) (by rwa [he])
    change x (e.symm (e i)) = 0 at hh
    rwa [e.symm_apply_apply] at hh
  · intro hx j hj
    exact hx (e.symm j) (by rwa [← he, e.apply_symm_apply])

theorem Free.coordinates [Fintype I] {p : I → Profile G} {U : Space E G}
    (h : Free U (bag p)) : Same U (byOrders E p) := by
  obtain ⟨_,_,_,he,hU⟩ := h.enumerate
  exact hU.trans (same_of_bag he)

end TwoBand.Height.ScalarRouting

namespace TwoBand.Height

open ScalarRouting FilteredExchange

/-- In the original packet coordinates there is one common ordered flag
inducing the target symmetric levels in the chosen bases and precisely the
prescribed scalar residue profiles. No metric bound is asserted here. -/
theorem SymPresentationResult.packet_flag {E : Type} [Field E]
    {F : CyclotomicFieldData} {N m J K : ℕ} {Cls : Type} [DecidableEq Cls]
    {P : CorePartition N} {t a b : Fin N → ℕ} {cls : F.G × Fin N → Cls}
    (pres : SymPresentationResult F P t a b cls m J K)
    (hJ : 1 ≤ J) (hab : ∀ i, a i ≤ b i) (hbt : ∀ i, b i ≤ 2*t i)
    (B : Cls → Rows E (2 * m + 1) ≃ₗ[E] Rows E (2 * m + 1)) :
    Around (cell (targetLevel B P t a cls)) (byOrders E pres.q_pkt) (bag pres.q_sc) := by
  obtain ⟨_,hfree,hflag⟩ := global_packet_flag B hJ hab hbt pres
  exact hflag.same hfree.coordinates

end TwoBand.Height
