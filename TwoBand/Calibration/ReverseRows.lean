import TwoBand.Calibration.SweepPolar

/-!
# Simultaneous residue ranks for the reverse rows (§7.6)

The grid of bounded integers is common to all reduction places. The
first column also complements the full triangular matrix at every
place. The remaining columns restore the ranks lost upon deleting
the x-columns. The residue fields may vary with the place.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration
open Module
open scoped BigOperators Classical

section Grid
variable {n b : ℕ} {K : Type} [Field K]

/-- At most one value of the omitted coordinate is forbidden on each
line parallel to a coordinate direction transverse to V. -/
theorem grid_bound (V : Submodule K (Fin (n+1) → K)) (hV : V ≠ ⊤)
    (f : Fin b → K) (hf : Function.Injective f) :
    (Finset.univ.filter fun x : Fin (n+1) → Fin b => f ∘ x ∈ V).card ≤ b^n := by
  obtain ⟨i,hi⟩ : ∃ i, (Pi.basisFun K (Fin (n+1))) i ∉ V := by
    by_contra! h
    apply hV
    apply top_unique
    rw [← (Pi.basisFun K (Fin (n+1))).span_eq]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
  rw [Pi.basisFun_apply] at hi
  suffices hh : (Finset.univ.filter fun x : Fin (n+1) → Fin b => f ∘ x ∈ V).card ≤
      (Finset.univ : Finset (Fin n → Fin b)).card by simpa [Fintype.card_fun] using hh
  apply Finset.card_le_card_of_injOn (fun x => x ∘ i.succAbove)
    (by intro x _; exact Finset.mem_univ _)
  intro x hx y hy he
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  have eq (j : Fin (n+1)) (h : j ≠ i) : x j = y j := by
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
    exact congrFun he k
  funext j
  by_cases hj : j = i
  · subst j
    apply hf
    by_contra h
    have hz := sub_ne_zero.mpr h
    have hmem := V.smul_mem (f (x i) - f (y i))⁻¹ (V.sub_mem hx' hy')
    apply hi
    convert hmem using 1
    ext j
    by_cases hji : j = i
    · subst j; simp [hz]
    · simp [Pi.single_eq_of_ne hji, eq j hji]
  exact eq j hj

variable {ι : Type} [Fintype ι] {F : ι → Type} [∀ v, Field (F v)]

/-- One vector avoids a proper subspace simultaneously over every field.
The bound is independent of the residue characteristics. -/
theorem grid_avoid (f : ∀ v, Fin b → F v) (hf : ∀ v, Function.Injective (f v))
    (hb : Fintype.card ι < b) (V : ∀ v, Submodule (F v) (Fin n → F v)) :
    ∃ x : Fin n → Fin b, ∀ v, V v ≠ ⊤ → f v ∘ x ∉ V v := by
  cases n with
  | zero =>
    refine ⟨Fin.elim0, fun v h => (h ?_).elim⟩
    apply top_unique
    intro x _
    rw [show x = 0 by ext i; exact Fin.elim0 i]
    exact (V v).zero_mem
  | succ n =>
    let bad (v : ι) := Finset.univ.filter fun x : Fin (n+1) → Fin b =>
      V v ≠ ⊤ ∧ f v ∘ x ∈ V v
    have hcard (v : ι) : (bad v).card ≤ b^n := by
      by_cases h : V v = ⊤
      · simp [bad, h]
      simpa [bad, h] using grid_bound (V v) h (f v) (hf v)
    have hsize : (Finset.univ.biUnion bad).card <
        (Finset.univ : Finset (Fin (n+1) → Fin b)).card := by
      calc
        _ ≤ ∑ v, (bad v).card := Finset.card_biUnion_le
        _ ≤ ∑ _v : ι, b^n := Finset.sum_le_sum (fun v _ => hcard v)
        _ = Fintype.card ι * b^n := by simp
        _ < b * b^n := Nat.mul_lt_mul_of_pos_right hb (pow_pos (by omega) n)
        _ = _ := by simp [pow_succ']
    obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hsize
    exact ⟨x,fun v hv h => hx (Finset.mem_biUnion.mpr
      ⟨v,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,h⟩⟩)⟩

lemma grow {V W : Submodule K (Fin n → K)} {s : ℕ}
    (h : n ≤ finrank K V + (s+1)) (hw : V ≤ W) {x : Fin n → K}
    (hx : W ≠ ⊤ → x ∉ W) (hproper : W ≠ ⊤) :
    n ≤ finrank K ↥(V ⊔ Submodule.span K {x}) + s := by
  have hlt : V < V ⊔ Submodule.span K {x} := by
    refine lt_of_le_not_ge le_sup_left (fun he => hx hproper (hw ?_))
    exact he (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
  have := Submodule.finrank_lt_finrank_of_lt hlt
  omega

lemma top_of_rank {V : Submodule K (Fin n → K)} (h : n ≤ finrank K V) : V = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm V.finrank_le (by simpa using h)

lemma add_columns (f : ∀ v, Fin b → F v) (hf : ∀ v, Function.Injective (f v))
    (hb : Fintype.card ι < b) (s : ℕ) (V : ∀ v, Submodule (F v) (Fin n → F v))
    (hV : ∀ v, n ≤ finrank (F v) (V v) + s) :
    ∃ U : Fin s → Fin n → Fin b, ∀ v, V v ⊔
      Submodule.span (F v) (Set.range fun j => f v ∘ U j) = ⊤ := by
  induction s generalizing V with
  | zero =>
    refine ⟨Fin.elim0, fun v => ?_⟩
    rw [top_of_rank (V := V v) (by simpa using hV v), top_sup_eq]
  | succ s ih =>
    obtain ⟨x,hx⟩ := grid_avoid f hf hb V
    let W (v : ι) := V v ⊔ Submodule.span (F v) {f v ∘ x}
    have hW (v : ι) : n ≤ finrank (F v) (W v) + s := by
      by_cases h : V v = ⊤
      · have htop : W v = ⊤ := by unfold W; rw [h, top_sup_eq]
        rw [htop]
        simp
      exact grow (hV v) le_rfl (hx v) h
    obtain ⟨U,hU⟩ := ih W hW
    refine ⟨Fin.cons x U, fun v => ?_⟩
    have hc : (fun j => f v ∘ (Fin.cons x U : Fin (s+1) → Fin n → Fin b) j) =
        Fin.cons (f v ∘ x) (fun j => f v ∘ U j) := by
      funext j
      cases j using Fin.cases <;> simp
    rw [hc, Fin.range_cons, Submodule.span_insert, ← sup_assoc]
    exact hU v

/-- Both rank conditions in C6:ranks. Here W is the column space of
R, and V the column space remaining after multiplying by the retained
columns of M. One joint choice works at every place. -/
theorem reverse_columns (f : ∀ v, Fin b → F v) (hf : ∀ v, Function.Injective (f v))
    (hb : Fintype.card ι < b) (k : ℕ) (V W : ∀ v, Submodule (F v) (Fin n → F v))
    (hle : ∀ v, V v ≤ W v) (hW : ∀ v, W v ≠ ⊤)
    (hr : ∀ v, n ≤ finrank (F v) (W v) + 1)
    (hd : ∀ v, finrank (F v) (W v) ≤ finrank (F v) (V v) + k) :
    ∃ U : Fin (k+1) → Fin n → Fin b, ∀ v,
      (V v ⊔ Submodule.span (F v) (Set.range fun j => f v ∘ U j) = ⊤) ∧
      (W v ⊔ Submodule.span (F v) {f v ∘ U 0} = ⊤) := by
  obtain ⟨x,hx⟩ := grid_avoid f hf hb W
  let V' (v : ι) := V v ⊔ Submodule.span (F v) {f v ∘ x}
  have hv (v : ι) : n ≤ finrank (F v) (V' v) + k :=
    grow (s := k) (V := V v) (by have := hr v; have := hd v; omega) (hle v) (hx v) (hW v)
  obtain ⟨U,hU⟩ := add_columns f hf hb k V' hv
  refine ⟨Fin.cons x U, fun v => ⟨?_,?_⟩⟩
  · have hc : (fun j => f v ∘ (Fin.cons x U : Fin (k+1) → Fin n → Fin b) j) =
        Fin.cons (f v ∘ x) (fun j => f v ∘ U j) := by
      funext j
      cases j using Fin.cases <;> simp
    rw [hc, Fin.range_cons, Submodule.span_insert, ← sup_assoc]
    exact hU v
  · rw [Fin.cons_zero]
    exact top_of_rank (by simpa using grow (s := 0) (hr v) le_rfl (hx v) (hW v))


end Grid
section Matrices
variable {n k p : ℕ} {K : Type} [Field K]

/-- At a place above Q_j exactly one diagonal entry vanishes. The
complementary minor is invertible, including when n = 0. -/
theorem triangular_loss (R : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (htri : R.IsLowerTriangular) (j : Fin (n+1))
    (hzero : R j j = 0) (hnz : ∀ i, i ≠ j → R i i ≠ 0) :
    R.mulVecLin.range ≠ ⊤ ∧ n+1 ≤ finrank K R.mulVecLin.range + 1 := by
  constructor
  · intro h
    have hu : IsUnit R := Matrix.mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp h)
    have hd := (R.isUnit_iff_isUnit_det.mp hu).ne_zero
    rw [R.det_of_isLowerTriangular htri] at hd
    exact hd (Finset.prod_eq_zero (Finset.mem_univ j) hzero)
  · let Q := R.submatrix j.succAbove j.succAbove
    have hq : Q.IsLowerTriangular := fun _ _ h => htri (j.strictMono_succAbove h)
    have hu : IsUnit Q := Q.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (by
      rw [Q.det_of_isLowerTriangular hq]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => hnz _ (j.succAbove_ne i))))
    have hr : n ≤ R.rank := by
      simpa only [Q.rank_of_isUnit hu, Fintype.card_fin] using
        (show Q.rank ≤ R.rank from R.rank_submatrix_le j.succAbove j.succAbove)
    exact Nat.add_le_add_right hr 1

/-- Deleting k columns after any invertible change of basis costs at most k
dimensions. The retained and removed lists only need to cover the columns. -/
theorem delete_columns (R M : Matrix (Fin n) (Fin n) K) (hm : IsUnit M)
    (keep : Fin p → Fin n) (drop : Fin k → Fin n)
    (cover : ∀ j, (∃ i, keep i = j) ∨ ∃ i, drop i = j) :
    let V := Submodule.span K (Set.range fun i => (R*M).col (keep i))
    V ≤ R.mulVecLin.range ∧ finrank K R.mulVecLin.range ≤ finrank K V + k := by
  intro V
  have he : Submodule.span K (Set.range (R*M).col) = R.mulVecLin.range := by
    rw [← Matrix.range_mulVecLin, Matrix.mulVecLin_mul, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr (show Function.Surjective M.mulVecLin from
        Matrix.mulVec_surjective_iff_isUnit.mpr hm), Submodule.map_top]
  rw [← he]
  constructor
  · apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨keep i,rfl⟩
  let D := Submodule.span K (Set.range fun i => (R*M).col (drop i))
  have hs : Submodule.span K (Set.range (R*M).col) ≤ V ⊔ D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rcases cover j with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i,rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i,rfl⟩)
  have hd : finrank K D ≤ k := by
    simpa [D, Set.finrank] using
      (finrank_range_le_card (R := K) (fun i => (R*M).col (drop i)))
  exact (Submodule.finrank_mono hs).trans ((Nat.le_add_right _ _).trans
    ((Submodule.finrank_sup_add_finrank_inf_eq V D).le.trans (Nat.add_le_add_left hd _)))


/-- C6:ranks over the fields at all selected places. Only the bound on
the number of places and the distinctness and size of the primes are
used. U has integer entries between 0 and b−1, independent of prime size. -/
theorem reverse_ranks {ι : Type} [Fintype ι] {F : ι → Type} [∀ v, Field (F v)]
    {b : ℕ} (hb : Fintype.card ι < b) (Q : Fin (n+1) → ℕ)
    (hp : ∀ i, (Q i).Prime) (hq : Function.Injective Q) (hlarge : ∀ i, b ≤ Q i)
    (atPrime : ι → Fin (n+1)) [∀ v, CharP (F v) (Q (atPrime v))]
    (R M : ∀ v, Matrix (Fin (n+1)) (Fin (n+1)) (F v))
    (htri : ∀ v, (R v).IsLowerTriangular) (hdiag : ∀ v i, R v i i = Q i)
    (hm : ∀ v, IsUnit (M v))
    (keep : Fin p → Fin (n+1)) (drop : Fin k → Fin (n+1))
    (cover : ∀ j, (∃ i, keep i = j) ∨ ∃ i, drop i = j) :
    ∃ U : Fin (k+1) → Fin (n+1) → Fin b, ∀ v,
      (Submodule.span (F v) (Set.range fun i => (R v * M v).col (keep i)) ⊔
        Submodule.span (F v) (Set.range fun j i => ((U j i).val : F v)) = ⊤) ∧
      ((R v).mulVecLin.range ⊔ Submodule.span (F v) {fun i => ((U 0 i).val : F v)} = ⊤) := by
  let f (v : ι) (i : Fin b) : F v := i.val
  have hf (v : ι) : Function.Injective (f v) := by
    intro i j h
    exact Fin.ext (((CharP.natCast_eq_natCast (F v) (Q (atPrime v))).mp h).eq_of_lt_of_lt
      (i.isLt.trans_le (hlarge _)) (j.isLt.trans_le (hlarge _)))
  have ht (v : ι) := triangular_loss (R v) (htri v) (atPrime v)
    ((hdiag v _).trans (CharP.cast_eq_zero (F v) _)) (by
      intro i hi
      rw [hdiag, Ne, CharP.cast_eq_zero_iff (F v) (Q (atPrime v))]
      intro hd
      exact hi (hq (((hp i).dvd_iff_eq (hp (atPrime v)).ne_one).mp hd)))
  have hd (v : ι) := delete_columns (R v) (M v) (hm v) keep drop cover
  exact reverse_columns f hf hb k
    (fun v => Submodule.span (F v) (Set.range fun i => (R v * M v).col (keep i)))
    (fun v => (R v).mulVecLin.range) (fun v => (hd v).1) (fun v => (ht v).1)
    (fun v => (ht v).2) (fun v => (hd v).2)


end Matrices

end TwoBand.Calibration
