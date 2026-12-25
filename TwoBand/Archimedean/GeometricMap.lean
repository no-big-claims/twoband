import TwoBand.Archimedean.Transmission

/-!
# Integral map and separate phase in the geometric estimate

The empirical comparison applies the common phase only after forming
the batch. Accordingly the matrix here acts on the unphased Hermite
entries. Their entry at the zero index is identically one.
-/
noncomputable section
set_option autoImplicit false
open scoped Matrix Classical
open Filter Topology
namespace TwoBand.Archimedean.CascadeData.Arithmetic.Transmission

variable {m n : ℕ} {R B : Type} [CommRing R] [Field B]
variable (f : AbsoluteValue B ℝ) (hf : IsNonarchimedean f)

include hf in
lemma scaled_diff (g : R →+* B) (hg : ∀ a, f (g a) ≤ 1) {E : Type}
    {χ : ℝ} (hχ : 1 ≤ χ) (z : E → B) (hz : ∀ e, χ * f (z e) ≤ 1)
    (P : MvPolynomial E R) :
    χ * f (MvPolynomial.eval₂Hom g z P - g (P.coeff 0)) ≤ 1 := by
  have hn := zero_le_one.trans hχ
  have hu (e : E) := (le_mul_of_one_le_left (f.nonneg (z e)) hχ).trans (hz e)
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.coeff_C]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add,Finsupp.add_apply, map_add, add_sub_add_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (hf _ _) hn) ?_
    rw [mul_max_of_nonneg _ _ hn]
    exact max_le hp hq
  | mul_X p i _ =>
    have h0 : (p * MvPolynomial.X i).coeff 0 = 0 := by
      rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_X, mul_zero]
    rw [h0,map_zero,sub_zero,map_mul,MvPolynomial.eval₂Hom_X',map_mul,mul_comm (f _),
      ← mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg hn (f.nonneg _))
      (eval_le f hf g hg z hu p)).trans (hz i)

section Algebra
variable {F : Type} [CommRing F]
def shiftVal (p : Table n m F) (d : F) (i : Fin m) : F := (1-d) * p (.shift i)

def shapeVal (p : Table n m F) (d : F) : MatrixB m F :=
  Matrix.of fun i k => (1-d) * p (sorted i k)

def phaseVal (p : Table n m F) (d : F) : F := 1 + (1-d) * p .phase

def mixed (p : Table n m F) (z : Input n m F) (d : F) (s : Fin m → F) : Fin m → F :=
  let v := Matrix.diagonal (z 0) *ᵥ s
  v + (1-d) • ((Matrix.of fun i k => z 0 i * p (.row i k)) *ᵥ s + fun i => p (.shift i))

end Algebra

def relative (p : Table n m B) (z : Input n m B) (d : B) : MatrixB m B :=
  1 + Matrix.of fun i k => (1-d) * z 0 i * p (.row i k) / z 0 k

lemma mixed_affine (p : Table n m B) (z : Input n m B) (d : B) (s : Fin m → B)
    (h : ∀ i, z 0 i ≠ 0) :
    mixed p z d s = shiftVal p d + relative p z d *ᵥ (Matrix.diagonal (z 0) *ᵥ s) := by
  rw [mixed, relative, Matrix.add_mulVec, Matrix.one_mulVec, smul_add]
  have he : (Matrix.of fun i k => (1-d) * z 0 i * p (.row i k) / z 0 k) *ᵥ
      (Matrix.diagonal (z 0) *ᵥ s) =
      (1-d) • ((Matrix.of fun i k => z 0 i * p (.row i k)) *ᵥ s) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.of_apply,Matrix.of_apply,Matrix.mulVec_diagonal]
    field_simp [h k]
  rw [he]
  have hs : shiftVal p d = (1-d) • fun i => p (.shift i) := rfl
  rw [hs]
  abel

def Integral (p : Table n m B) (z : Input n m B) (d : B) :=
  f (phaseVal p d) ≤ 1 ∧
  (∀ i, f (shiftVal p d i) ≤ 1) ∧
  (∀ i k, f (shapeVal p d i k) ≤ 1) ∧
  (∀ i k, f (relative p z d i k) ≤ 1)

include hf in
theorem integral_of_scores {l D : Fin (n+1) → Fin m → ℝ} {G H b : ℝ}
    (hG : 0 ≤ G) (hb : 0 < b) (hsep : Separated l D G H)
    (g : R →+* B) (hg : ∀ a, f (g a) ≤ 1)
    {W : Coeffs n m R} (ht : Triangular l W) (z : Input n m B)
    (hz : ∀ j i, f (z j i) = rad b (D j i)) (d : B) (hd : f d ≤ Real.exp (G/b)) :
    Integral f (read g W z) z d := by
  let χ := Real.exp (G/b)
  have he : 1 ≤ χ := Real.one_le_exp_iff.mpr (div_nonneg hG hb.le)
  have hgate : f (1 - d) ≤ χ := (sub_le f hf 1 d).trans (max_le (by simpa using he) hd)
  have hvar (j : Fin (n+1)) (i : Fin m) : χ * f (z j i) ≤ 1 := by
    unfold χ
    rw [hz,gate_mul_rad,rad,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr (hsep.1 _ _).le) hb.le)
  have hsmall (j : Fin (n+1)) (i : Fin m) : f (z j i) ≤ 1 :=
    (le_mul_of_one_le_left (f.nonneg _) he).trans (hvar j i)
  have hno (k : Key n m) (hk : (W k).coeff 0 = 0) :
      f ((1-d) * read g W z k) ≤ 1 := by
    rw [map_mul]
    refine (mul_le_mul_of_nonneg_right hgate (f.nonneg _)).trans ?_
    have ha (e : Edges n m) : χ * f (arg z k e) ≤ 1 := by
      cases k <;> try exact hvar _ _
      simp only [arg]
      split_ifs
      · exact hvar _ _
      · simp
    simpa only [hk,map_zero,sub_zero,read] using scaled_diff f hf g hg he (arg z k) ha (W k)
  refine ⟨(hf _ _).trans (max_le (by simp) (hno _ ht.2.2.2.2.2)),
    fun i => hno _ (ht.2.2.2.1 i),
    fun i k => hno _ (ht.2.2.2.2.1 (min i k) (max i k)),?_⟩
  intro i k
  rw [relative,Matrix.add_apply,Matrix.of_apply]
  refine (hf _ _).trans (max_le ?_ ?_)
  · simp [Matrix.one_apply]; split_ifs <;> simp
  by_cases hw : W (.row i k) = 0
  · simp [read,hw]
  have hl := ht.2.2.1 i k hw
  have hh : χ * f (z 0 i) ≤ f (z 0 k) := by
    unfold χ
    rw [hz,hz,gate_mul_rad]
    exact (rad_anti hb (hsep.2.2 0 k i hl)).le
  have hp : 0 < f (z 0 k) := by rw [hz]; exact Real.exp_pos _
  rw [map_div₀,map_mul,map_mul,div_le_iff₀ hp,one_mul]
  exact (mul_le_of_le_one_right (mul_nonneg (f.nonneg _) (f.nonneg _))
    (read_le f hf g hg W z hsmall _)).trans ((mul_le_mul_of_nonneg_right hgate (f.nonneg _)).trans hh)


open HermiteMap

def ring (f : AbsoluteValue B ℝ) (hf : IsNonarchimedean f) : Subring B where
  carrier := {x | f x ≤ 1}
  one_mem' := by simp
  zero_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change f (x*y) ≤ 1
    rw [map_mul]
    exact (mul_le_of_le_one_left (f.nonneg _) hx).trans hy
  add_mem' := by
    intro x y hx hy
    exact (hf x y).trans (max_le hx hy)
  neg_mem' := by
    intro x hx
    change f (-x) ≤ 1
    rw [f.map_neg]
    exact hx

include hf in
/-- Geometric linear map for the actual unphased entries. The phase is
estimated separately by integral_of_scores, exactly as in lem_A5emp. -/
theorem integral_map (q : ℚ →+* B) (hq : ∀ r, f (q r) ≤ 1)
    {p : Table n m B} {z : Input n m B} {d : B} (hi : Integral f p z d)
    (hz : ∀ i, z 0 i ≠ 0) (b : ℕ) :
    ∃ M : Matrix (Rows m b) (Cols m b) B, (∀ i k, f (M i k) ≤ 1) ∧
      ∀ s : Fin m → B,
        M *ᵥ powers (Matrix.diagonal (z 0) *ᵥ s) =
          fun k => entry q b 1 (mixed p z d s) (shapeVal p d) (fun i => (k i).val) := by
  let O := ring f hf
  let q' : ℚ →+* O := q.codRestrict O hq
  let a : Fin m → O := fun i => ⟨shiftVal p d i,hi.2.1 i⟩
  let L : MatrixB m O := Matrix.of fun i k => ⟨relative p z d i k,hi.2.2.2 i k⟩
  let Z : MatrixB m O := Matrix.of fun i k => ⟨shapeVal p d i k,hi.2.2.1 i k⟩
  refine ⟨(powerMap q' b 1 a L Z).map O.subtype,fun i k =>
    (powerMap q' b 1 a L Z i k).property,fun s => ?_⟩
  rw [powerMap_apply,mixed_affine p z d s hz]
  rfl

/-- The unphased zero index supplies the unit required in DeformTrial. -/
theorem entry_unit (q : ℚ →+* R) (b : ℕ) (y : Fin m → R) (Z : MatrixB m R) :
    entry q b 1 y Z 0 = 1 := by
  have he : toFinsupp (0 : Fin m → ℕ) = 0 := by ext; simp
  simp [entry,he]

/-- At d = 1 the unphased input is the original sensor. The remaining
multiplier is one, with no dependence on the assignment. -/
theorem specialize {F : Type} [CommRing F] (p : Table n m F) (z : Input n m F) (s : Fin m → F) :
    phaseVal p 1 = 1 ∧ shapeVal p 1 = 0 ∧ mixed p z 1 s = Matrix.diagonal (z 0) *ᵥ s := by
  refine ⟨by simp [phaseVal],?_,by simp [mixed]⟩
  ext i k
  simp [shapeVal]

end TwoBand.Archimedean.CascadeData.Arithmetic.Transmission
