import TwoBand.Calibration.ReverseRows
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Ideal.Quotient.Operations
import OAI.NumberTheory.Beal.Calibration.LatticeApproximation

/-!
# Integral completion of the reverse rows (§7.6, C6)

After eliminating the other auxiliary columns, the remaining matrix is `[R | u]`.
The new column and row are indexed by `Sum.inr ()`. The top block is left unchanged.
After the simultaneous grid choice, the CRT proof yields a determinant-one
completion, including the spare rows and the return to the original coordinates.
The quantitative lemma bounds the added row in the intermediate coordinates.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration

open Matrix
open scoped BigOperators Classical

section Border
variable {n : ℕ} {A : Type*} [CommRing A]

/-- Initial extension, with last row equal to the last coordinate. -/
def borderBase (R : Matrix (Fin n) (Fin n) A) (u : Fin n → A) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) A :=
  fromBlocks R (Matrix.of fun i _ => u i) 0 1

/-- Adjoin a free row to the rectangular matrix `[R | u]`. -/
def reverseBorder (R : Matrix (Fin n) (Fin n) A) (u : Fin n → A)
    (x : Fin n ⊕ Unit → A) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) A :=
  (borderBase R u).updateRow (Sum.inr ()) x

@[simp] theorem reverseBorder_left (R : Matrix (Fin n) (Fin n) A) (u : Fin n → A)
    (x : Fin n ⊕ Unit → A) (i j : Fin n) :
    reverseBorder R u x (.inl i) (.inl j) = R i j := by simp [reverseBorder, borderBase]

@[simp] theorem reverseBorder_right (R : Matrix (Fin n) (Fin n) A) (u : Fin n → A)
    (x : Fin n ⊕ Unit → A) (i : Fin n) :
    reverseBorder R u x (.inl i) (.inr ()) = u i := by simp [reverseBorder, borderBase]

@[simp] theorem reverseBorder_last (R : Matrix (Fin n) (Fin n) A) (u : Fin n → A)
    (x : Fin n ⊕ Unit → A) (j : Fin n ⊕ Unit) :
    reverseBorder R u x (.inr ()) j = x j := by simp [reverseBorder]

lemma reverseBorder_det_map {B : Type*} [CommRing B] (f : A →+* B)
    (R : Matrix (Fin n) (Fin n) A) (u : Fin n → A) (x : Fin n ⊕ Unit → A) :
    f (reverseBorder R u x).det =
      (reverseBorder (R.map f) (f ∘ u) (f ∘ x)).det := by
  rw [RingHom.map_det]
  congr 1
  have hu : ∀ s : Unit, s = () := fun _ => rfl
  ext i j
  cases i <;> cases j <;> simp [hu]

/-- The last coefficient of the determinant as a linear form in the new row. -/
lemma reverseBorder_last_cofactor (R : Matrix (Fin n) (Fin n) A) (u : Fin n → A) :
    (reverseBorder R u (Pi.single (Sum.inr ()) 1)).det = R.det := by
  have he : reverseBorder R u (Pi.single (Sum.inr ()) 1) = borderBase R u := by
    have hu : ∀ s : Unit, s = () := fun _ => rfl
    ext i j
    cases i <;> cases j <;> simp [hu, borderBase]
  rw [he, borderBase, det_fromBlocks_zero₂₁, det_one, mul_one]

/-- Correct only the last coordinate to turn a congruence into exact determinant one. -/
lemma reverseBorder_correct (R : Matrix (Fin n) (Fin n) A) (u : Fin n → A)
    (x : Fin n ⊕ Unit → A) (h : R.det ∣ 1 - (reverseBorder R u x).det) :
    ∃ c : A, (reverseBorder R u (x + c • Pi.single (.inr ()) 1)).det = 1 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  have he := reverseBorder_last_cofactor R u
  unfold reverseBorder at *
  rw [det_updateRow_add, det_updateRow_smul, he, mul_comm c, ← hc, add_sub_cancel]

end Border

section Local
variable {n : ℕ} {K : Type*} [Field K]

/-- Over a residue field a nonzero kernel vector singles out a coordinate
that may be prescribed freely after solving the original system. -/
theorem reverseBorder_local (R : Matrix (Fin n) (Fin n) K) (u : Fin n → K)
    (hd : R.det = 0)
    (hr : R.mulVecLin.range ⊔ Submodule.span K {u} = ⊤) :
    ∃ x : Fin n ⊕ Unit → K, (reverseBorder R u x).det = 1 := by
  obtain ⟨v, hv, hRv⟩ := R.exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  change v j ≠ 0 at hj
  let w : Fin n ⊕ Unit → K := Pi.single (.inl j) 1
  have hu : IsUnit (reverseBorder R u w) := by
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    intro y
    have hym : (fun i => y (.inl i)) ∈ R.mulVecLin.range ⊔ Submodule.span K {u} :=
      hr.symm ▸ Submodule.mem_top
    obtain ⟨_, ⟨x, rfl⟩, z, hz, he⟩ := Submodule.mem_sup.mp hym
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    let d := (y (.inr ()) - x j) / v j
    let x' := x + d • v
    refine ⟨Sum.elim x' (fun _ => t), ?_⟩
    funext i
    cases i with
    | inl i =>
      have hx : R *ᵥ x' = R *ᵥ x := by simp [x', Matrix.mulVec_add, Matrix.mulVec_smul, hRv]
      have hxy : (R *ᵥ x') i + t * u i = y (.inl i) := by
        rw [hx]; exact congrFun he i
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm t] using hxy
    | inr i =>
      have heq : x' j = y (.inr ()) := by
        simp only [x', d, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hj]
        ring
      change w ⬝ᵥ Sum.elim x' (fun _ => t) = _
      simpa [w, single_dotProduct] using heq
  have hn := ((reverseBorder R u w).isUnit_iff_isUnit_det.mp hu).ne_zero
  refine ⟨(reverseBorder R u w).det⁻¹ • w, ?_⟩
  unfold reverseBorder at *
  rw [det_updateRow_smul, inv_mul_cancel₀ hn]

end Local

section CRT
variable {n : ℕ} {A : Type*} [CommRing A]

/-- Row rank over the residue field in the second condition of `C6:ranks`. -/
def ResidueSpans (R : Matrix (Fin n) (Fin n) A) (u : Fin n → A) (I : Ideal A) : Prop :=
  (R.map (Ideal.Quotient.mk I)).mulVecLin.range ⊔
    Submodule.span (A ⧸ I) {Ideal.Quotient.mk I ∘ u} = ⊤

private lemma residue_row (R : Matrix (Fin n) (Fin n) A) (u : Fin n → A)
    (I : Ideal A) [I.IsMaximal] (hd : R.det ∈ I) (hr : ResidueSpans R u I) :
    ∃ x : Fin n ⊕ Unit → A ⧸ I,
      (reverseBorder (R.map (Ideal.Quotient.mk I)) (Ideal.Quotient.mk I ∘ u) x).det = 1 := by
  let _ := Ideal.Quotient.field I
  apply reverseBorder_local _ _ _ hr
  change ((Ideal.Quotient.mk I).mapMatrix R).det = 0
  rw [← RingHom.map_det]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hd

/-- Solve simultaneously modulo all prime factors of the squarefree principal ideal.
The sole use of squarefreeness is the supplied intersection identity. -/
theorem reverseBorder_crt {ι : Type*} [Finite ι] (R : Matrix (Fin n) (Fin n) A)
    (u : Fin n → A) (I : ι → Ideal A) [∀ v, (I v).IsMaximal]
    (hcp : Pairwise fun i j => IsCoprime (I i) (I j))
    (hD : (⨅ v, I v) = Ideal.span {R.det}) (hr : ∀ v, ResidueSpans R u (I v)) :
    ∃ x : Fin n ⊕ Unit → A, R.det ∣ 1 - (reverseBorder R u x).det := by
  have hd : R.det ∈ ⨅ v, I v := by rw [hD]; exact Ideal.mem_span_singleton.mpr dvd_rfl
  choose y hy using fun v => residue_row R u (I v) (Ideal.mem_iInf.mp hd v) (hr v)
  choose x hx using fun j => Ideal.pi_quotient_surjective (I := I) hcp (fun v => y v j)
  refine ⟨x, ?_⟩
  rw [← Ideal.mem_span_singleton, ← hD, Ideal.mem_iInf]
  intro v
  have he : Ideal.Quotient.mk (I v) ∘ x = y v := funext fun j => hx j v
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, map_one, reverseBorder_det_map, he, hy, sub_self]

/-- Exact determinant one from the finitely many residue ranks in the paper. -/
theorem reverseBorder_unimodular {ι : Type*} [Finite ι] (R : Matrix (Fin n) (Fin n) A)
    (u : Fin n → A) (I : ι → Ideal A) [∀ v, (I v).IsMaximal]
    (hcp : Pairwise fun i j => IsCoprime (I i) (I j))
    (hD : (⨅ v, I v) = Ideal.span {R.det}) (hr : ∀ v, ResidueSpans R u (I v)) :
    ∃ x : Fin n ⊕ Unit → A, (reverseBorder R u x).det = 1 := by
  obtain ⟨x, hx⟩ := reverseBorder_crt R u I hcp hD hr
  obtain ⟨c, hc⟩ := reverseBorder_correct R u x hx
  exact ⟨_, hc⟩

/-- The qualitative assertion holds even for nonsquarefree determinants.
The attainable determinants form an ideal. If this ideal were proper,
a maximal ideal containing it would contradict the residue-field construction. -/
theorem reverseBorder_of_residue_spans (R : Matrix (Fin n) (Fin n) A) (u : Fin n → A)
    (hr : ∀ I : Ideal A, I.IsMaximal → R.det ∈ I → ResidueSpans R u I) :
    ∃ x : Fin n ⊕ Unit → A, (reverseBorder R u x).det = 1 := by
  let d : (Fin n ⊕ Unit → A) →ₗ[A] A :=
    { toFun := fun x => (reverseBorder R u x).det
      map_add' := fun x y => det_updateRow_add _ _ x y
      map_smul' := fun c x => det_updateRow_smul _ _ c x }
  have he : d.range = ⊤ := by
    by_contra hp
    obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal d.range hp
    have hd : R.det ∈ I := hle ⟨_, reverseBorder_last_cofactor R u⟩
    obtain ⟨y, hy⟩ := residue_row R u I hd (hr I hI hd)
    choose x hx using fun j => Ideal.Quotient.mk_surjective (y j)
    have hxy : Ideal.Quotient.mk I ∘ x = y := funext hx
    have hz : Ideal.Quotient.mk I (reverseBorder R u x).det = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hle ⟨x, rfl⟩)
    rw [reverseBorder_det_map, hxy, hy] at hz
    exact one_ne_zero hz
  have h1 : (1 : A) ∈ d.range := by rw [he]; exact Submodule.mem_top
  exact h1

end CRT

section Coordinates
variable {n k : ℕ} {A : Type*} [CommRing A]

/-- Return to the original coordinates by multiplying on the right by
`diag(M,1)`, and put back the remaining auxiliary coordinate rows. -/
def reverseBasis (R M : Matrix (Fin n) (Fin n) A) (U : Fin (k + 1) → Fin n → A)
    (x : Fin n ⊕ Unit → A) :
    Matrix ((Fin n ⊕ Unit) ⊕ Fin k) ((Fin n ⊕ Unit) ⊕ Fin k) A :=
  fromBlocks (reverseBorder R (U 0) x * fromBlocks M 0 0 1)
    (Matrix.of fun i j => Sum.elim (U j.succ) (fun _ => 0) i) 0 1

@[simp] theorem reverseBasis_main (R M : Matrix (Fin n) (Fin n) A)
    (U : Fin (k + 1) → Fin n → A) (x : Fin n ⊕ Unit → A) (i j : Fin n) :
    reverseBasis R M U x (.inl (.inl i)) (.inl (.inl j)) = (R * M) i j := by
  simp [reverseBasis, Matrix.mul_apply, Fintype.sum_sum_type]

@[simp] theorem reverseBasis_first (R M : Matrix (Fin n) (Fin n) A)
    (U : Fin (k + 1) → Fin n → A) (x : Fin n ⊕ Unit → A) (i : Fin n) :
    reverseBasis R M U x (.inl (.inl i)) (.inl (.inr ())) = U 0 i := by
  simp [reverseBasis, Matrix.mul_apply, Fintype.sum_sum_type]

@[simp] theorem reverseBasis_remaining (R M : Matrix (Fin n) (Fin n) A)
    (U : Fin (k + 1) → Fin n → A) (x : Fin n ⊕ Unit → A) (i : Fin n) (j : Fin k) :
    reverseBasis R M U x (.inl (.inl i)) (.inr j) = U j.succ i := rfl

theorem reverseBasis_det (R M : Matrix (Fin n) (Fin n) A)
    (U : Fin (k + 1) → Fin n → A) (x : Fin n ⊕ Unit → A) :
    (reverseBasis R M U x).det = (reverseBorder R (U 0) x).det * M.det := by
  rw [reverseBasis, det_fromBlocks_zero₂₁, det_one, mul_one, det_mul,
    det_fromBlocks_zero₂₁, det_one, mul_one]

/-- Keep the determinant exactly one even when the change of coordinates has
a nontrivial unit determinant. Only the free row needs to be rescaled. -/
theorem reverseBasis_of_border (R M : Matrix (Fin n) (Fin n) A)
    (U : Fin (k + 1) → Fin n → A) (hM : IsUnit M)
    (x : Fin n ⊕ Unit → A) (hx : (reverseBorder R (U 0) x).det = 1) :
    ∃ y : Fin n ⊕ Unit → A, (reverseBasis R M U y).det = 1 := by
  obtain ⟨d, hd⟩ := M.isUnit_iff_isUnit_det.mp hM
  refine ⟨(↑d⁻¹ : A) • x, ?_⟩
  rw [reverseBasis_det, reverseBorder, det_updateRow_smul]
  unfold reverseBorder at hx
  rw [hx, mul_one, ← hd, Units.inv_mul]

/-- Unimodular completion of all reverse rows, after adjoining the remaining
coordinate rows, in the `(𝒟,Y₀)` coordinates of Proposition C6. -/
theorem reverseBasis_unimodular {ι : Type*} [Finite ι] (R M : Matrix (Fin n) (Fin n) A)
    (U : Fin (k + 1) → Fin n → A) (hM : IsUnit M)
    (I : ι → Ideal A) [∀ v, (I v).IsMaximal]
    (hcp : Pairwise fun i j => IsCoprime (I i) (I j))
    (hD : (⨅ v, I v) = Ideal.span {R.det}) (hr : ∀ v, ResidueSpans R (U 0) (I v)) :
    ∃ x : Fin n ⊕ Unit → A, (reverseBasis R M U x).det = 1 := by
  obtain ⟨x, hx⟩ := reverseBorder_unimodular R (U 0) I hcp hD hr
  exact reverseBasis_of_border R M U hM x hx

end Coordinates

section Combined
variable {n k p b : ℕ} {A : Type} [CommRing A] {ι : Type} [Fintype ι]

/-- Joint bounded grid choice for `C6:ranks`, followed by the determinant-one
completion. The intersection identity records the squarefree factorization of
the determinant in the coefficient ring. -/
theorem reverse_ranks_and_completion
    (I : ι → Ideal A) [∀ v, (I v).IsMaximal]
    (hcp : Pairwise fun i j => IsCoprime (I i) (I j))
    (hb : Fintype.card ι < b) (Q : Fin (n + 1) → ℕ)
    (hp : ∀ i, (Q i).Prime) (hq : Function.Injective Q) (hlarge : ∀ i, b ≤ Q i)
    (atPrime : ι → Fin (n + 1)) [∀ v, CharP (A ⧸ I v) (Q (atPrime v))]
    (R M : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (htri : R.IsLowerTriangular) (hdiag : ∀ i, R i i = Q i) (hM : IsUnit M)
    (hD : (⨅ v, I v) = Ideal.span {∏ i, (Q i : A)})
    (keep : Fin p → Fin (n + 1)) (drop : Fin k → Fin (n + 1))
    (cover : ∀ j, (∃ i, keep i = j) ∨ ∃ i, drop i = j) :
    ∃ U : Fin (k + 1) → Fin (n + 1) → Fin b,
      (∀ v, Submodule.span (A ⧸ I v)
          (Set.range fun i => ((R * M).map (Ideal.Quotient.mk (I v))).col (keep i)) ⊔
        Submodule.span (A ⧸ I v) (Set.range fun j i => ((U j i).val : A ⧸ I v)) = ⊤) ∧
      (∀ v, ResidueSpans R (fun i => (U 0 i).val) (I v)) ∧
      ∃ x : Fin (n + 1) ⊕ Unit → A,
        (reverseBasis R M (fun j i => (U j i).val) x).det = 1 := by
  let _ : ∀ v, Field (A ⧸ I v) := fun v => Ideal.Quotient.field (I v)
  let f (v : ι) := Ideal.Quotient.mk (I v)
  have ht (v : ι) : (R.map (f v)).IsLowerTriangular := by
    intro i j hij
    rw [Matrix.map_apply, htri hij, map_zero]
  have hd (v : ι) (i : Fin (n + 1)) : (R.map (f v)) i i = Q i := by
    rw [Matrix.map_apply, hdiag, map_natCast]
  have hm (v : ι) : IsUnit (M.map (f v)) := hM.map (f v).mapMatrix
  obtain ⟨U, hU⟩ := reverse_ranks (F := fun v => A ⧸ I v)
    hb Q hp hq hlarge atPrime (fun v => R.map (f v)) (fun v => M.map (f v))
    ht hd hm keep drop cover
  have hr (v : ι) : ResidueSpans R (fun i => (U 0 i).val) (I v) := by
    simpa only [ResidueSpans, Function.comp_def, map_natCast, f] using (hU v).2
  refine ⟨U, fun v => ?_, hr, reverseBasis_unimodular R M _ hM I hcp ?_ hr⟩
  · rw [Matrix.map_mul]
    exact (hU v).1
  · simpa only [R.det_of_isLowerTriangular htri, hdiag] using hD

end Combined

section Bounds
open NumberField
open scoped ComplexConjugate

variable {E : Type*} [Field E] [NumberField E]

/-- A common bounded set of representatives modulo a positive integer in the
ring of integers. The constant depends only on the number field. -/
theorem exists_small_representatives (E : Type*) [Field E] [NumberField E] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ D : ℕ, 0 < D → ∀ x : 𝓞 E, ∃ t : 𝓞 E,
      ∀ σ : E →+* ℂ, ‖σ ((x - D * t : 𝓞 E) : E)‖ ≤ C * D := by
  obtain ⟨C, hC⟩ := OAI.NumberTheory.Beal.ArchApprox.rounding (K := E)
  refine ⟨max C 1, le_max_right _ _, fun D hD x => ?_⟩
  obtain ⟨t, ht⟩ := hC (fun σ => σ x / (D : ℂ)) (by simp)
  refine ⟨t, fun σ => ?_⟩
  have hn : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  change ‖σ (algebraMap (𝓞 E) E (x - D * t))‖ ≤ _
  rw [map_sub, map_mul, map_natCast, map_sub, map_mul, map_natCast]
  rw [norm_sub_rev, show (D : ℂ) * σ t - σ x = (σ t - σ x / D) * D by
    rw [sub_mul, div_mul_cancel₀ _ hn, mul_comm], norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right ((ht σ).trans (le_max_left _ _)) (Nat.cast_nonneg _)

private lemma norm_det_bound {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ)
    {B : ℝ} (h : ∀ i j, ‖M i j‖ ≤ B) :
    ‖M.det‖ ≤ Fintype.card (Equiv.Perm m) * B ^ Fintype.card m := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun π _ => ?_
  have hsign : ‖((↑(Equiv.Perm.sign π) : ℤ) : ℂ)‖ = 1 := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs,
      Equiv.Perm.sign_abs, Int.cast_one]
  rw [norm_mul, hsign, one_mul, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _)

/-- Polynomial entry bound for the added row in `(W,Y₀)` coordinates.
For fixed dimension and field, input bounds of log-plus `O(G³)` therefore
give the same order after exact determinant correction. -/
theorem reverseBorder_bounded (E : Type*) [Field E] [NumberField E] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n D : ℕ} (R : Matrix (Fin n) (Fin n) (𝓞 E))
      (u : Fin n → 𝓞 E) (B : ℝ), 0 < D → R.det = D → (D : ℝ) ≤ B →
      (∀ (σ : E →+* ℂ) i j, ‖σ (R i j)‖ ≤ B) →
      (∀ (σ : E →+* ℂ) i, ‖σ (u i)‖ ≤ B) →
      (∃ x, (reverseBorder R u x).det = 1) →
      ∃ y, (reverseBorder R u y).det = 1 ∧ ∀ (σ : E →+* ℂ) i,
        ‖σ (y i)‖ ≤ C * B + (1 + (Nat.factorial (n + 1) : ℝ) * (C * B) ^ (n + 1)) := by
  obtain ⟨C, hC, hsmall⟩ := exists_small_representatives E
  refine ⟨C, hC, ?_⟩
  intro n D R u B hD hdet hB hR hu hex
  obtain ⟨x, hx⟩ := hex
  choose t ht using fun i => hsmall D hD (x i)
  let z := x - (D : 𝓞 E) • t
  let c := (reverseBorder R u t).det
  have he : (reverseBorder R u z).det + D * c = 1 := by
    unfold c
    unfold reverseBorder at hx ⊢
    rw [← det_updateRow_smul, ← det_updateRow_add, show z + (D : 𝓞 E) • t = x
      from sub_add_cancel _ _, hx]
  refine ⟨z + c • Pi.single (.inr ()) 1, ?_, ?_⟩
  · have hh := reverseBorder_last_cofactor R u
    unfold reverseBorder at he hh ⊢
    rw [det_updateRow_add, det_updateRow_smul, hh, hdet, mul_comm c, he]
  intro σ i
  let f := σ.comp (algebraMap (𝓞 E) E)
  have hz (j : Fin n ⊕ Unit) : ‖f (z j)‖ ≤ C * B :=
    (ht j σ).trans (mul_le_mul_of_nonneg_left hB (by linarith only [hC]))
  have hB' : B ≤ C * B :=
    le_mul_of_one_le_left ((Nat.cast_nonneg D).trans hB) hC
  have hentry (i j : Fin n ⊕ Unit) : ‖f (reverseBorder R u z i j)‖ ≤ C * B := by
    rcases i with i|i
    · rcases j with j|j
      · rw [reverseBorder_left]; exact (hR σ i j).trans hB'
      · cases j; rw [reverseBorder_right]; exact (hu σ i).trans hB'
    · cases i; rw [reverseBorder_last]; exact hz j
  have hd : ‖f (reverseBorder R u z).det‖ ≤ (Nat.factorial (n + 1) : ℝ) * (C * B) ^ (n + 1) := by
    rw [RingHom.map_det]
    simpa only [Fintype.card_perm, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] using
      norm_det_bound (f.mapMatrix (reverseBorder R u z)) hentry
  have hc : ‖f c‖ ≤ 1 + (Nat.factorial (n + 1) : ℝ) * (C * B) ^ (n + 1) := by
    have hh := congrArg f he
    rw [map_add, map_mul, map_natCast, map_one] at hh
    calc
      ‖f c‖ ≤ ‖(D : ℂ) * f c‖ := by
        rw [norm_mul, Complex.norm_natCast]
        exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hD)
      _ = ‖1 - f (reverseBorder R u z).det‖ := by rw [← eq_sub_of_add_eq' hh]
      _ ≤ _ := (norm_sub_le _ _).trans (by rw [norm_one]; exact add_le_add_right hd 1)
  change ‖f (z i + c * (Pi.single (Sum.inr ()) (1 : 𝓞 E) : Fin n ⊕ Unit → 𝓞 E) i)‖ ≤ _
  rw [map_add, map_mul]
  refine (norm_add_le _ _).trans (add_le_add (hz i) ?_)
  by_cases hi : i = Sum.inr ()
  · simpa only [hi, Pi.single_eq_same, map_one, mul_one] using hc
  · rw [Pi.single_eq_of_ne hi, map_zero, mul_zero, norm_zero]
    exact (norm_nonneg _).trans hc

end Bounds

end TwoBand.Calibration
