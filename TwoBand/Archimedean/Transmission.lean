import TwoBand.Archimedean.ArithmeticEstimate

/-!
# Nonarchimedean transmission estimates for the arithmetic trial

The norm of the diagonal transmission is exact. The strict improvement
in the error at the diagonal uses frequency separation after deleting
its own linear term. The nonlinear contribution contains an edge factor
on each side and therefore also has the required strict improvement.
-/
noncomputable section
set_option autoImplicit false
open scoped Matrix Classical
open Filter Topology
namespace TwoBand.Archimedean.CascadeData.Arithmetic.Transmission
open Transfer

variable {m n : ℕ} {R B : Type} [CommRing R] [Field B]

section Algebra
variable {F : Type} [CommRing F]
abbrev MatrixB (m : ℕ) (F : Type) := Matrix (Fin m) (Fin m) F
abbrev Input (n m : ℕ) (F : Type) := Fin (n+1) → Fin m → F

def arg (z : Input n m F) (i : Key n m) (e : Edges n m) : F :=
  match i with
  | .mid j _ _ => if j.val < e.1.val then z e.1 e.2 else 0
  | _ => z e.1 e.2

def read (g : R →+* F) (W : Coeffs n m R) (z : Input n m F) : Table n m F :=
  fun i => MvPolynomial.eval₂Hom g (arg z i) (W i)

lemma read_complex (g : R →+* ℂ) (W : Coeffs n m R) (z : Vars n m) :
    read g W (pack z) = values (mapped g W) z := by
  funext i
  have he : arg (pack z) i = point z i := by
    funext e
    cases i <;> rfl
  rw [read,he,values,mapped,MvPolynomial.eval_map]
  rfl

def U (p : Table n m F) (j : Fin n) : MatrixB m F := Matrix.of fun i k => p (.u j i k)
def L (p : Table n m F) (j : Fin n) : MatrixB m F := Matrix.of fun i k => p (.l j i k)
def H (p : Table n m F) (j : Fin n) : MatrixB m F := Matrix.of fun i k => p (.mid j i k)
def C (p : Table n m F) (j : Fin n) : MatrixB m F := Matrix.of fun i k => p (.c j i k)
def A (p : Table n m F) (z : Input n m F) (j : Fin n) : MatrixB m F :=
  Matrix.diagonal fun i => p (.scale j i) * z j.succ i

def linear (p : Table n m F) (z : Input n m F) (j : Fin n) : MatrixB m F :=
  U p j * A p z j * L p j - Matrix.diagonal (fun i =>
    (p (.u j i i) * p (.scale j i) * p (.l j i i)) * z j.succ i)

def nonlinear (p : Table n m F) (z : Input n m F) (j : Fin n) : MatrixB m F :=
  U p j * A p z j * H p j * C p j * A p z j * L p j

def Mmat (p : Table n m F) (z : Input n m F) (d : F) (j : Fin n) : MatrixB m F :=
  Matrix.diagonal (z j.succ) + (1-d) • (linear p z j - nonlinear p z j)

def Pmat (p : Table n m F) (z : Input n m F) (d : F) (j : Fin n) : MatrixB m F :=
  (1-d) • -(U p j * A p z j * H p j * C p j * Matrix.of (fun i k => p (.inv j i k)))

def Qmat (p : Table n m F) (z : Input n m F) (d : F) (j : Fin n) : MatrixB m F :=
  (1-d) • (U p j * A p z j * H p j * Matrix.of (fun i k => p (.cinv j i k)))

lemma matrices_complex (p : Table n m ℂ) (z : Inputs n m) (d : ℂ) (j : Fin n) :
    Mmat p z d j = Matrix.diagonal (z j.succ) + (1-d) • Arithmetic.transmit p z j ∧
    Pmat p z d j = (1-d) • Arithmetic.localP p z j ∧
    Qmat p z d j = (1-d) • Arithmetic.localQ p z j := ⟨rfl,rfl,rfl⟩

end Algebra

variable (f : AbsoluteValue B ℝ) (hf : IsNonarchimedean f)

include hf in
lemma eval_le (g : R →+* B) (hg : ∀ a, f (g a) ≤ 1) {E : Type}
    (z : E → B) (hz : ∀ e, f (z e) ≤ 1) (P : MvPolynomial E R) :
    f (MvPolynomial.eval₂Hom g z P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂Hom_C]; exact hg a
  | add p q hp hq =>
    rw [map_add]
    exact (hf _ _).trans (max_le hp hq)
  | mul_X p i hp =>
    rw [map_mul,MvPolynomial.eval₂Hom_X',map_mul]
    exact (mul_le_of_le_one_right (f.nonneg _) (hz i)).trans hp

include hf in
lemma read_le (g : R →+* B) (hg : ∀ a, f (g a) ≤ 1) (W : Coeffs n m R)
    (z : Input n m B) (hz : ∀ j i, f (z j i) ≤ 1) (i : Key n m) :
    f (read g W z i) ≤ 1 := by
  refine eval_le f hf g hg (arg z i) ?_ _
  intro e
  cases i <;> try exact hz _ _
  simp only [arg]
  split_ifs
  · exact hz _ _
  · simp

include hf in
lemma mul_entry {X Y : MatrixB m B} {i k : Fin m} {a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hx : ∀ j, f (X i j) ≤ a) (hy : ∀ j, f (Y j k) ≤ b) :
    f ((X * Y) i k) ≤ a * b := by
  rw [Matrix.mul_apply]
  obtain ⟨j,_,hj⟩ := hf.finset_image_add_of_nonempty (fun j => X i j * Y j k)
    (Finset.univ_nonempty_iff.mpr ⟨i⟩)
  apply hj.trans
  rw [map_mul]
  exact mul_le_mul (hx j) (hy j) (f.nonneg _) ha


include hf in
lemma times_integral {X Y : MatrixB m B} {i k : Fin m} {a : ℝ} (ha : 0 ≤ a)
    (hx : ∀ j, f (X i j) ≤ a) (hy : ∀ j, f (Y j k) ≤ 1) :
    f ((X * Y) i k) ≤ a :=
  (mul_entry f hf ha zero_le_one hx hy).trans_eq (mul_one _)

include hf in
lemma sub_le (x y : B) : f (x-y) ≤ max (f x) (f y) := by
  rw [sub_eq_add_neg, ← f.map_neg y]
  exact hf _ _

/-- Conditions for an individual edge, expressed in the absolute value
of its frequencies and variables. -/
structure Sized (p : Table n m B) (z : Input n m B) (d : B) (j : Fin n) (l : Fin m → ℝ)
    (χ : ℝ) : Prop where
  hp : ∀ a, f (p a) ≤ 1
  hU : ∀ i k, p (.u j i k) ≠ 0 → l i ≤ l k
  hL : ∀ i k, p (.l j i k) ≠ 0 → l k ≤ l i
  hinj : Function.Injective l
  hd : f (1 - d) ≤ χ
  hχ : 1 ≤ χ
  hpos : ∀ i, 0 < f (z j.succ i)
  hsmall : ∀ i, χ * f (z j.succ i) < 1
  hgap : ∀ i k, l i < l k → χ * f (z j.succ k) < f (z j.succ i)

variable {f} {p : Table n m B} {z : Input n m B} {d : B} {j : Fin n}
  {l : Fin m → ℝ} {χ : ℝ} (b : Sized f p z d j l χ)

namespace Sized

include b

lemma mono {i k : Fin m} (h : l i ≤ l k) : f (z j.succ k) ≤ f (z j.succ i) := by
  rcases h.eq_or_lt with h|h
  · rw [b.hinj h]
  · exact (le_mul_of_one_le_left (f.nonneg _) b.hχ).trans (b.hgap i k h).le

lemma bound (i : Fin m) : f (z j.succ i) ≤ 1 :=
  (le_mul_of_one_le_left (f.nonneg _) b.hχ).trans (b.hsmall i).le

lemma left (i k : Fin m) : f ((U p j * A p z j) i k) ≤ f (z j.succ i) := by
  rw [A,Matrix.mul_diagonal,U,Matrix.of_apply]
  by_cases h : p (.u j i k) = 0
  · simp [h]
  rw [map_mul,map_mul]
  exact (mul_le_of_le_one_left (mul_nonneg (f.nonneg _) (f.nonneg _)) (b.hp _)).trans
    ((mul_le_of_le_one_left (f.nonneg _) (b.hp _)).trans (b.mono (b.hU i k h)))

lemma right (i k : Fin m) : f ((A p z j * L p j) i k) ≤ f (z j.succ k) := by
  rw [A,Matrix.diagonal_mul,L,Matrix.of_apply]
  by_cases h : p (.l j i k) = 0
  · simp [h]
  rw [map_mul,map_mul]
  exact (mul_le_of_le_one_right (mul_nonneg (f.nonneg _) (f.nonneg _)) (b.hp _)).trans
    ((mul_le_of_le_one_left (f.nonneg _) (b.hp _)).trans (b.mono (b.hL i k h)))

include hf

lemma left_mid (i k : Fin m) : f ((U p j * A p z j * H p j) i k) ≤ f (z j.succ i) :=
  times_integral f hf (f.nonneg _) (b.left i) (fun t => b.hp (.mid j t k))

lemma left_mid_c (i k : Fin m) : f ((U p j * A p z j * H p j * C p j) i k) ≤ f (z j.succ i) :=
  times_integral f hf (f.nonneg _) (b.left_mid hf i) (fun t => b.hp (.c j t k))

lemma nonlinear_le (i k : Fin m) :
    f (nonlinear p z j i k) ≤ f (z j.succ i) * f (z j.succ k) := by
  unfold nonlinear
  rw [Matrix.mul_assoc _ (A p z j) (L p j)]
  exact mul_entry f hf (f.nonneg _) (f.nonneg _) (b.left_mid_c hf i) (fun t => b.right t k)

lemma p_bound (i k : Fin m) : f (Pmat p z d j i k) ≤ χ * f (z j.succ i) := by
  rw [Pmat, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply, map_mul, f.map_neg]
  exact mul_le_mul b.hd
    (times_integral f hf (f.nonneg _) (b.left_mid_c hf i) (fun t => b.hp (.inv j t k)))
    (f.nonneg _) (zero_le_one.trans b.hχ)

lemma q_bound (i k : Fin m) : f (Qmat p z d j i k) ≤ χ * f (z j.succ i) := by
  rw [Qmat, Matrix.smul_apply, smul_eq_mul, map_mul]
  exact mul_le_mul b.hd
    (times_integral f hf (f.nonneg _) (b.left_mid hf i) (fun t => b.hp (.cinv j t k)))
    (f.nonneg _) (zero_le_one.trans b.hχ)

lemma offdiag {i k : Fin m} (hik : i ≠ k) :
    f (Mmat p z d j i k) ≤ χ * min (f (z j.succ i)) (f (z j.succ k)) := by
  rw [Mmat, Matrix.add_apply, Matrix.diagonal_apply_ne _ hik, zero_add, Matrix.smul_apply,
    smul_eq_mul, map_mul]
  refine mul_le_mul b.hd ((sub_le f hf _ _).trans (max_le ?_ ?_)) (f.nonneg _)
    (zero_le_one.trans b.hχ)
  · rw [linear, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hik, sub_zero]
    refine le_min (times_integral f hf (f.nonneg _) (b.left i) (fun t => b.hp (.l j t k))) ?_
    rw [Matrix.mul_assoc]
    exact (mul_entry f hf zero_le_one (f.nonneg _) (fun t => b.hp (.u j i t))
      (fun t => b.right t k)).trans_eq (one_mul _)
  · exact (b.nonlinear_le hf i k).trans (le_min
      (mul_le_of_le_one_right (f.nonneg _) (b.bound k))
      (mul_le_of_le_one_left (f.nonneg _) (b.bound i)))


lemma diagonal_linear (i : Fin m) : χ * f (linear p z j i i) < f (z j.succ i) := by
  let T (k : Fin m) := (U p j * A p z j) i k * L p j k i
  have he : linear p z j i i = ∑ k ∈ Finset.univ.erase i, T k := by
    have ht : T i = p (.u j i i) * p (.scale j i) * p (.l j i i) * z j.succ i := by
      simp only [T,U,A,L,Matrix.mul_diagonal,Matrix.of_apply]
      ring
    rw [linear, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.mul_apply, ← ht]
    exact sub_eq_of_eq_add (Finset.sum_erase_add _ T (Finset.mem_univ i)).symm
  rw [he]
  by_cases hn : (Finset.univ.erase i).Nonempty
  · obtain ⟨k,hk,hk'⟩ := hf.finset_image_add_of_nonempty T hn
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hk' (zero_le_one.trans b.hχ)) ?_
    have hne := (Finset.mem_erase.mp hk).1
    unfold T
    rw [U,A,L,Matrix.mul_diagonal,Matrix.of_apply,Matrix.of_apply]
    by_cases h : p (.u j i k) = 0
    · simpa [h] using b.hpos i
    have hlt : l i < l k := lt_of_le_of_ne (b.hU i k h) (fun he => hne (b.hinj he.symm))
    refine lt_of_le_of_lt ?_ (b.hgap i k hlt)
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans b.hχ)
    rw [map_mul,map_mul,map_mul]
    exact (mul_le_of_le_one_right (by positivity) (b.hp _)).trans
      ((mul_le_of_le_one_left (by positivity) (b.hp _)).trans
      (mul_le_of_le_one_left (f.nonneg _) (b.hp _)))
  · simpa [Finset.not_nonempty_iff_eq_empty.mp hn] using b.hpos i

/-- After multiplying by the potentially large gate, the entire correction
is still strictly smaller than the principal linear term. -/
lemma diagonal (i : Fin m) : f (Mmat p z d j i i) = f (z j.succ i) := by
  have hnil : χ * f (nonlinear p z j i i) < f (z j.succ i) := by
    calc
      _ ≤ χ * (f (z j.succ i) * f (z j.succ i)) :=
        mul_le_mul_of_nonneg_left (b.nonlinear_le hf i i) (zero_le_one.trans b.hχ)
      _ = χ * f (z j.succ i) * f (z j.succ i) := (mul_assoc _ _ _).symm
      _ < 1 * f (z j.succ i) := mul_lt_mul_of_pos_right (b.hsmall i) (b.hpos i)
      _ = _ := one_mul _
  rw [Mmat,Matrix.add_apply,Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul]
  refine hf.add_eq_left_of_lt f.map_neg ?_
  rw [map_mul]
  refine lt_of_le_of_lt (mul_le_mul b.hd (sub_le f hf _ _) (f.nonneg _)
    (zero_le_one.trans b.hχ)) ?_
  rw [mul_max_of_nonneg _ _ (zero_le_one.trans b.hχ)]
  exact max_lt (b.diagonal_linear hf i) hnil

end Sized


def rad (b x : ℝ) := Real.exp (-(x/b))

lemma rad_anti {b x y : ℝ} (hb : 0 < b) (h : x < y) : rad b y < rad b x :=
  Real.exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_right h hb))

lemma gate_mul_rad (b G x : ℝ) : Real.exp (G/b) * rad b x = rad b (x-G) := by
  rw [rad,rad,← Real.exp_add]
  congr 1
  ring

lemma rad_max (x y b : ℝ) (hb : 0 < b) :
    min (rad b x) (rad b y) = rad b (max x y) := by
  rcases lt_trichotomy x y with h|h|h
  · rw [max_eq_right h.le, min_eq_right (rad_anti hb h).le]
  · rw [h,min_self,max_self]
  · rw [max_eq_left h.le,min_eq_left (rad_anti hb h).le]

def Separated (l D : Fin (n+1) → Fin m → ℝ) (G H : ℝ) : Prop :=
  (∀ j i, G < D j i) ∧ (∀ j i, H ≤ D j i - G) ∧
  ∀ j i k, l j i < l j k → D j i < D j k - G

variable (f)

include hf in
theorem sized_of_scores {l D : Fin (n+1) → Fin m → ℝ} {G H b : ℝ}
    (hG : 0 ≤ G) (hb : 0 < b) (hsep : Separated l D G H)
    (hinj : ∀ j, Function.Injective (l j)) (g : R →+* B) (hg : ∀ a, f (g a) ≤ 1)
    {W : Coeffs n m R} (ht : Triangular l W) (z : Input n m B)
    (hz : ∀ j i, f (z j i) = rad b (D j i)) (d : B) (hd : f d ≤ Real.exp (G/b))
    (j : Fin n) : Sized f (read g W z) z d j (l j.succ) (Real.exp (G/b)) := by
  have he : 1 ≤ Real.exp (G/b) := Real.one_le_exp_iff.mpr (div_nonneg hG hb.le)
  have hlo (t : Fin (n+1)) (i : Fin m) : f (z t i) ≤ 1 := by
    rw [hz,rad,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (hG.trans (hsep.1 _ _).le) hb.le)
  refine ⟨read_le f hf g hg W z hlo,?_,?_,hinj _,?_,he,?_,?_,?_⟩
  · intro i k hn
    exact ht.1 j i k (fun h => hn (by simp [read,h]))
  · intro i k hn
    exact ht.2.1 j i k (fun h => hn (by simp [read,h]))
  · exact (sub_le f hf 1 d).trans (max_le (by simpa using he) hd)
  · intro i
    rw [hz]
    exact Real.exp_pos _
  · intro i
    rw [hz,gate_mul_rad,rad,Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (div_pos (sub_pos.mpr (hsep.1 _ _)) hb)
  · intro i k h
    rw [hz,hz,gate_mul_rad]
    exact rad_anti hb (hsep.2.2 _ _ _ h)

include hf in
/-- The four estimates required for the perturbed edge matrices in
Lemma A3. H is the common lower bound for the local error scores. -/
theorem scores {l D : Fin (n+1) → Fin m → ℝ} {G H b : ℝ}
    (hG : 0 ≤ G) (hb : 0 < b) (hsep : Separated l D G H)
    (hinj : ∀ j, Function.Injective (l j)) (g : R →+* B) (hg : ∀ a, f (g a) ≤ 1)
    {W : Coeffs n m R} (ht : Triangular l W) (z : Input n m B)
    (hz : ∀ j i, f (z j i) = rad b (D j i)) (d : B) (hd : f d ≤ Real.exp (G/b)) :
    let p := read g W z
    (∀ j i, f (Mmat p z d j i i) = rad b (D j.succ i)) ∧
    (∀ j i k, i ≠ k → f (Mmat p z d j i k) ≤ rad b (max (D j.succ i) (D j.succ k) - G)) ∧
    (∀ j i k, f (Pmat p z d j i k) ≤ rad b H) ∧
    (∀ j i k, f (Qmat p z d j i k) ≤ rad b H) := by
  intro p
  have hs := sized_of_scores f hf hG hb hsep hinj g hg ht z hz d hd
  have hlocal (t : Fin (n+1)) (i : Fin m) : Real.exp (G/b) * f (z t i) ≤ rad b H := by
    rw [hz,gate_mul_rad]
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (hsep.2.1 _ _) hb.le))
  refine ⟨fun j i => ((hs j).diagonal hf i).trans (hz _ _),?_,?_,?_⟩
  · intro j i k h
    refine ((hs j).offdiag hf h).trans_eq ?_
    rw [hz,hz,rad_max _ _ _ hb,gate_mul_rad]
  · exact fun j i k => ((hs j).p_bound hf i k).trans (hlocal _ _)
  · exact fun j i k => ((hs j).q_bound hf i k).trans (hlocal _ _)

end TwoBand.Archimedean.CascadeData.Arithmetic.Transmission
