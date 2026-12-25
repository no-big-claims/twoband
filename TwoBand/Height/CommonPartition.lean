import TwoBand.Height.Interlacing

/-!
# Simultaneous integer partition of the trace and the mark

Compactly supported step profiles can overlap. Refine both families of
intervals at once, then read the integer values at the left endpoint of
each refined half-open interval. Domination by the trace is preserved
pointwise, including at the endpoints.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical

namespace TwoBand.Height

lemma IsNatStepProfile.cast_real {a : ℝ → ℕ} (ha : IsNatStepProfile a) :
    IsRealStepProfile (fun u => (a u : ℝ)) := by
  obtain ⟨ps, hps, hv⟩ := ha
  refine ⟨ps.map (fun p => (p.1, p.2.1, p.2.2.re)), ?_, ?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact hps q hq
  · intro u
    have hu := congrArg Complex.re (hv u)
    simp only [Complex.natCast_re] at hu
    refine hu.trans ?_
    clear hv hu hps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Complex.add_re, ih]
      congr 1
      simp only [Set.indicator]
      split_ifs <;> simp

lemma core_of_endpoints {N : ℕ} (ℓ r : Fin N → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (hr : ∀ i, ℓ i < r i)
    (hd : ∀ i j, i ≠ j → r i ≤ ℓ j ∨ r j ≤ ℓ i) :
    ∃ P : CorePartition N, P.ℓ = ℓ ∧ P.r = r := by
  let L : Finset ℝ := insert 1 (Finset.univ.image ℓ)
  let R : Finset ℝ := insert 2 (Finset.univ.image r)
  have hl : 1 ∈ L := Finset.mem_insert_self _ _
  have hu : 2 ∈ R := Finset.mem_insert_self _ _
  let lo := L.min' ⟨_,hl⟩
  let hi := R.max' ⟨_,hu⟩
  have hlo : 0 < lo := by
    rcases Finset.mem_insert.mp (L.min'_mem ⟨_,hl⟩) with he | hm
    · exact lt_of_lt_of_eq zero_lt_one he.symm
    · obtain ⟨i,_,he⟩ := Finset.mem_image.mp hm
      exact (hℓ i).trans_eq he
  have hlt : lo < hi :=
    (L.min'_le _ hl).trans_lt ((by norm_num : (1:ℝ) < 2).trans_le (R.le_max' _ hu))
  refine ⟨⟨lo,hi,hlo,hlt,ℓ,r,?_,hd⟩,rfl,rfl⟩
  exact fun i => ⟨L.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
    hr i, R.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩

theorem exists_common_nat_partition {t a : ℝ → ℕ}
    (ht : IsNatStepProfile t) (ha : IsNatStepProfile a)
    (hdom : ∀ u, (a u : ℝ) / 2 ≤ (t u : ℝ)) :
    ∃ (N : ℕ) (P : CorePartition N) (t' a' : Fin N → ℕ),
      (∀ i, a' i ≤ 2 * t' i) ∧
      SymPresentationResult.traceStep P t' = (fun u => (t u : ℝ)) ∧
      SymPresentationResult.traceStep P a' = (fun u => (a u : ℝ)) := by
  -- The refinement lemma only uses slot indices, so a fixed nonempty slot set suffices.
  let F := CyclotomicFieldData.cyclotomic 3 (by decide) (by decide)
  let empty : CorePartition 0 := ⟨1,2,by norm_num,by norm_num,Fin.elim0,Fin.elim0,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  let f (j : Fin 2) : ℝ → ℕ := if j = 0 then t else a
  let bs (j : Fin 2) (_g : F.G) (u : ℝ) := (f j u : ℝ)
  have hbs : ∀ j, IsRealSlotStepProfile (bs j) := by
    intro j _
    dsimp only [bs, f]
    split_ifs
    · exact ht.cast_real
    · exact ha.cast_real
  obtain ⟨N,ℓ,r,hℓ,hr,hd,q,hrep,_,hval⟩ := exists_common_slot_partition F empty bs hbs
  obtain ⟨P,rfl,rfl⟩ := core_of_endpoints ℓ r hℓ hr hd
  have hstep : ∀ j, SymPresentationResult.traceStep P (fun i => f j (P.ℓ i)) =
      (fun u => (f j u : ℝ)) := by
    intro j
    funext u
    have h := hrep j 1 u
    unfold slotProfileOfPieces at h
    simp only [hval, bs] at h
    exact h.symm
  refine ⟨N,P,fun i => t (P.ℓ i),fun i => a (P.ℓ i),?_,?_,?_⟩
  · intro i
    have hh : (a (P.ℓ i) : ℝ) ≤ 2 * (t (P.ℓ i) : ℝ) := by linarith only [hdom (P.ℓ i)]
    exact_mod_cast hh
  · simpa [f] using hstep 0
  · simpa [f] using hstep 1

end TwoBand.Height
