import TwoBand.Height.RoutedFlag

/-!
# Exact packet accounting across components

The packets entering the component flags are the full original packet
multiset. The outgoing auxiliary zero lines account for all the extra
residues except the kernel of the component sum.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace TwoBand.Height.FilteredExchange

open Presentation

variable {F : CyclotomicFieldData} {N m J : ℕ} {Cls : Type} [DecidableEq Cls]
    {a : Fin N → ℕ} {cls : F.G × Fin N → Cls}
    (C : ↥(conjComponents F))

theorem sum_flat_lists {α β M : Type} [AddCommMonoid M] (l : List α)
    (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem sum_schedule {M : Type} [AddCommMonoid M]
    (a : Fin N → ℕ) (cls : F.G × Fin N → Cls) (J : ℕ) (f : Keys Cls → M) :
    ((schedule C a cls J).map f).sum =
      ∑ c : ↥(markedClassesIn F a cls C.val), ∑ j : Fin J,
        (f (j.val,false,c.val) + f (j.val,true,c.val)) := by
  unfold schedule
  rw [sum_flat_lists, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, ← Fin.sum_univ_eq_sum_range, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold roundKeys
  rw [List.map_append, List.sum_append, List.map_map, List.map_map,
    ← List.sum_toFinset _ (Finset.nodup_toList _), ← List.sum_toFinset _ (Finset.nodup_toList _)]
  simp only [Finset.toList_toFinset, Function.comp_apply, Finset.sum_add_distrib]
  rw [← Finset.sum_coe_sort (markedClassesIn F a cls C.val),
    ← Finset.sum_coe_sort (markedClassesIn F a cls C.val)]

theorem sum_get {M α : Type} [AddCommMonoid M] (l : List α) (f : α → M) :
    (∑ i, f (l.get i)) = (l.map f).sum := Fin.sum_univ_fun_getElem l f

theorem costs_at (d : Batch a cls m J) (p : Bool)
    (c : ↥(markedClassesIn F a cls C.val)) (j : Fin J) (s : Bool) :
    costs C d p (j.val,s,c.val) =
      ∑ x : Fin m, d (.inr ⟨C,c,j,x,s,p⟩) := by
  have hv : validKey C a cls J (j.val,s,c.val) := ⟨j.isLt,c.property⟩
  simp only [costs, select, hv, ↓reduceDIte, jobKey]

theorem componentPackets_sum (d : Batch a cls m J) :
    componentPackets C d = (∑ i, d (.inl (i,C))) +
      ∑ c : ↥(markedClassesIn F a cls C.val), ∑ j : Fin J, ∑ x : Fin m,
        ∑ s : Bool, ∑ p : Bool, d (.inr ⟨C,c,j,x,s,p⟩) := by
  unfold componentPackets incoming
  rw [sum_get _ (costs C d true), sum_schedule, sum_schedule]
  simp only [costs_at, Fintype.sum_bool, Finset.sum_add_distrib]
  ac_rfl

theorem packet_total (d : Batch a cls m J) :
    (∑ C, componentPackets C d) = ∑ i, d i := by
  simp only [componentPackets_sum, Finset.sum_add_distrib]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma, Finset.sum_comm]
  simp only [Fintype.sum_prod_type]

theorem componentResidues_eq (d : Batch a cls m J) :
    componentResidues C d = componentPackets C d +
      ((schedule C a cls J).length * m) • ({0} : Multiset (Profile F)) := by
  unfold componentResidues componentPackets
  rw [← sum_get, ← sum_get]
  simp only [remaining, costs, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, mul_smul]
  ac_rfl

theorem sources_count (a : Fin N → ℕ) (cls : F.G × Fin N → Cls) (m J : ℕ) :
    (∑ i : Job a cls m J, if src i then 1 else 0) =
      symRank (2*m) * (conjComponents F).card +
        ∑ C : ↥(conjComponents F), (schedule C a cls J).length * m := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma]
  congr 1
  · simp [src]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h := sum_schedule c a cls J (fun _ => m)
  rw [← sum_get] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [h]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, src, Bool.false_eq_true, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]
  ring

theorem residual_padding (a : Fin N → ℕ) (cls : F.G × Fin N → Cls) (m J : ℕ) :
    ((∑ i : Job a cls m J, if src i then 1 else 0) - symRank (2*m)) =
      (∑ C : ↥(conjComponents F), (schedule C a cls J).length * m) +
        ((conjComponents F).card - 1) * symRank (2*m) := by
  rw [sources_count, Nat.sub_mul, one_mul, Nat.mul_comm (symRank (2*m))]
  have hc : 1 ≤ (conjComponents F).card :=
    Finset.card_pos.mpr ⟨conjComponent F 1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hm := Nat.mul_le_mul_right (symRank (2*m)) hc
  rw [one_mul] at hm
  omega

variable {P : CorePartition N} {t b : Fin N → ℕ}
    {ιP ιH : Type} [Fintype ιP] [Fintype ιH]
    {q : ιP → Profile F} {r : ιH → Profile F}

theorem exact_totals (R : Routes F P t a b cls m J q r) :
    ScalarRouting.bag q = (∑ C, componentPackets C R.packets) ∧
    ScalarRouting.bag r = (∑ C, componentResidues C R.residues) +
      (((conjComponents F).card - 1) * symRank (2*m)) • ({0} : Multiset (Profile F)) := by
  constructor
  · rw [R.packet_eq, packet_total]
  · simp only [R.residue_eq, residual_padding, componentResidues_eq,
      Finset.sum_add_distrib, packet_total, add_smul, Finset.sum_smul, add_assoc]

end TwoBand.Height.FilteredExchange
