import TwoBand.Archimedean.TrialEstimate

/-!
# The scalar extension and finite power map for Hermite entries

Over any nontrivial commutative ring R equipped with a homomorphism
from ℚ, an affine change of the joint inputs and a common phase give a
single R-valued matrix, independent of the assignment. Its entries act
on input powers through m (b² − 1) in each variable. Taking R to be the
geometric valuation ring gives the integral map once its scalar inputs
are shown to lie in R.
-/

noncomputable section
set_option autoImplicit false
open scoped Matrix Classical
open MvPolynomial
namespace TwoBand.Archimedean.HermiteMap

variable {m : ℕ} {R S : Type} [CommRing R] [CommRing S]

abbrev Poly (m : ℕ) (R : Type) [CommRing R] := MvPolynomial (Fin m) R
abbrev Mat (m : ℕ) (R : Type) := Matrix (Fin m) (Fin m) R

def exponent (q : ℚ →+* R) (b : ℕ) (y : Fin m → R) (Z : Mat m R) : Poly m R :=
  (∑ i, C (y i) * X i) -
    C (q ((2 : ℚ)⁻¹)) * ∑ i, ∑ j, C (q ((b : ℚ)⁻¹) * Z i j) * X i * X j

def entry (q : ℚ →+* R) (b : ℕ) (Φ : R) (y : Fin m → R) (Z : Mat m R) (k : Fin m → ℕ) : R :=
  Φ ^ b * ((multiFactorial k : R) *
    ∑ d ∈ Finset.range ((∑ i, k i) + 1), q ((d.factorial : ℚ)⁻¹) *
      ((exponent q b y Z) ^ d).coeff (toFinsupp k))

lemma map_exponent (g : R →+* S) (q : ℚ →+* R) (b : ℕ) (y : Fin m → R) (Z : Mat m R) :
    MvPolynomial.map g (exponent q b y Z) =
      exponent (g.comp q) b (g ∘ y) (Z.map g) := by
  simp only [exponent, map_sub, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
    RingHom.comp_apply, Function.comp_apply, Matrix.map_apply]

lemma map_entry (g : R →+* S) (q : ℚ →+* R) (b : ℕ) (Φ : R) (y : Fin m → R) (Z : Mat m R)
    (k : Fin m → ℕ) :
    g (entry q b Φ y Z k) = entry (g.comp q) b (g Φ) (g ∘ y) (Z.map g) k := by
  simp only [entry, map_mul, map_pow, map_natCast, map_sum, ← coeff_map, map_exponent,
    RingHom.comp_apply]

lemma entry_complex (b : ℕ) (Φ : ℂ) (y : Fin m → ℂ) (Z : Mat m ℂ) (k : Fin m → ℕ) :
    entry (Rat.castHom ℂ) b Φ y Z k = Φ ^ b * hermiteArray (b : ℂ) y Z k := by
  simp [entry, exponent, hermiteArray, expQuadCoeff, expQuadPoly]

/-- Every coefficient in the auxiliary Taylor variables has bounded
degree in the actual inputs. -/
def Degree (r : ℕ) (P : Poly m (Poly m R)) : Prop :=
  ∀ d, (P.coeff d).totalDegree ≤ r

lemma degree_C {r : ℕ} {p : Poly m R} (hp : p.totalDegree ≤ r) :
    Degree r (C p) := by
  intro d
  rw [coeff_C]
  split_ifs
  · exact hp
  · simp

lemma degree_X (i : Fin m) : Degree 0 (X i : Poly m (Poly m R)) := by
  intro d
  rw [coeff_X]
  split_ifs <;> simp

lemma Degree.sub {r : ℕ} {P Q : Poly m (Poly m R)} (hp : Degree r P) (hq : Degree r Q) :
    Degree r (P - Q) := by
  intro d
  rw [coeff_sub]
  exact (totalDegree_sub _ _).trans (max_le (hp d) (hq d))

lemma Degree.mul {r s : ℕ} {P Q : Poly m (Poly m R)} (hp : Degree r P) (hq : Degree s Q) :
    Degree (r+s) (P * Q) := by
  intro d
  rw [coeff_mul]
  exact totalDegree_finsetSum_le fun i _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hp i.1) (hq i.2))

lemma Degree.sum {I : Type} [Fintype I] {r : ℕ} (f : I → Poly m (Poly m R))
    (hf : ∀ i, Degree r (f i)) : Degree r (∑ i, f i) := by
  intro d
  rw [coeff_sum]
  exact totalDegree_finsetSum_le fun i _ => hf i d

lemma Degree.pow {P : Poly m (Poly m R)} (hp : Degree 1 P) (n : ℕ) : Degree n (P ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    simpa only [map_one] using degree_C (p := (1 : Poly m R)) (r := 0) (by simp)
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hp

lemma degree_exponent (q : ℚ →+* R) (b : ℕ) (y : Fin m → Poly m R)
    (hy : ∀ i, (y i).totalDegree ≤ 1) (Z : Mat m R) :
    Degree 1 (exponent (C.comp q) b y (Z.map C)) := by
  apply Degree.sub
  · exact Degree.sum _ fun i => (degree_C (hy i)).mul (degree_X i)
  · have h : Degree 0 (C ((C.comp q) ((2 : ℚ)⁻¹)) * ∑ i, ∑ j,
        C ((C.comp q) ((b : ℚ)⁻¹) * (Z.map C) i j) * X i * X j) := by
      refine (degree_C (p := ((C.comp q) ((2 : ℚ)⁻¹) : Poly m R)) (r := 0) (by simp)).mul (s := 0) ?_
      refine Degree.sum _ fun i => ?_
      refine Degree.sum _ fun j => ?_
      have hc : (C (q ((b : ℚ)⁻¹)) * C (Z i j) : Poly m R).totalDegree ≤ 0 := by
        rw [← map_mul, totalDegree_C]
      exact ((degree_C hc).mul (degree_X i)).mul (degree_X j)
    exact fun d => (h d).trans (by decide)

lemma degree_entry (q : ℚ →+* R) (b : ℕ) (Φ : R) (y : Fin m → Poly m R)
    (hy : ∀ i, (y i).totalDegree ≤ 1) (Z : Mat m R) (k : Fin m → ℕ) :
    (entry (C.comp q) b (C Φ) y (Z.map C) k).totalDegree ≤ ∑ i, k i := by
  unfold entry
  refine (totalDegree_mul _ _).trans ?_
  rw [← map_pow, totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ?_
  rw [show (multiFactorial k : Poly m R) = C (multiFactorial k : R) by simp, totalDegree_C, zero_add]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [RingHom.comp_apply, totalDegree_C, zero_add]
  exact ((degree_exponent q b y hy Z).pow d _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hd))


abbrev Box (m N : ℕ) := Fin m → Fin (N+1)

def index {N : ℕ} (a : Box m N) : Fin m →₀ ℕ := toFinsupp fun i => (a i).val

lemma index_injective {N : ℕ} : Function.Injective (index (m := m) (N := N)) := by
  intro a b h
  funext i
  exact Fin.ext (congrArg (fun d : Fin m →₀ ℕ => d i) h)

def powers {N : ℕ} (x : Fin m → S) (a : Box m N) : S := ∏ i, x i ^ (a i).val

theorem eval_box (g : R →+* S) (x : Fin m → S) (p : Poly m R) {N : ℕ}
    (hp : p.totalDegree ≤ N) :
    eval₂Hom g x p = ∑ a : Box m N, g (p.coeff (index a)) * powers x a := by
  let I := Finset.univ.image (index (m := m) (N := N))
  have hs : p.support ⊆ I := by
    intro d hd
    have h (i : Fin m) : d i ≤ N :=
      (le_degreeOf_of_mem_support i hd).trans ((degreeOf_le_totalDegree p i).trans hp)
    let a : Box m N := fun i => ⟨d i, Nat.lt_succ_of_le (h i)⟩
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _, Finsupp.ext (fun i => toFinsupp_apply _ i)⟩
  change eval₂ g x p = _
  rw [eval₂_eq]
  refine Eq.trans (Finset.sum_subset hs (fun d _ h => ?_)) ?_
  · have h0 : p.coeff d = 0 := by simpa [mem_support_iff] using h
    rw [h0,map_zero,zero_mul]
  · unfold I
    rw [Finset.sum_image index_injective.injOn]
    refine Finset.sum_congr rfl fun a _ => ?_
    have he := Finsupp.prod_fintype (index a) (fun i n => x i ^ n) (fun i => pow_zero _)
    rw [show (∏ i ∈ (index a).support, x i ^ (index a) i) = powers x a from he]

def affine (a : Fin m → R) (L : Mat m R) (i : Fin m) : Poly m R :=
  C (a i) + ∑ j, C (L i j) * X j

lemma affine_degree [Nontrivial R] (a : Fin m → R) (L : Mat m R) (i : Fin m) :
    (affine a L i).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  exact totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by simp)

lemma eval_affine (g : R →+* S) (x : Fin m → S) (a : Fin m → R) (L : Mat m R) :
    (eval₂Hom g x) ∘ (affine a L) = (g ∘ a) + L.map g *ᵥ x := by
  funext i
  simp [affine, Matrix.mulVec, dotProduct]

lemma eval_entry (g : R →+* S) (x : Fin m → S) (q : ℚ →+* R) (b : ℕ)
    (Φ : R) (a : Fin m → R) (L Z : Mat m R) (k : Fin m → ℕ) :
    eval₂Hom g x (entry (C.comp q) b (C Φ) (affine a L) (Z.map C) k) =
      entry (g.comp q) b (g Φ) ((g ∘ a) + L.map g *ᵥ x) (Z.map g) k := by
  have he : (eval₂Hom g x).comp (C.comp q) = g.comp q := by
    ext t
    simp
  have hZ : (Z.map C).map (eval₂Hom g x) = Z.map g := by
    ext i j
    simp
  rw [map_entry, he, hZ, eval_affine, eval₂Hom_C]


abbrev Rows (m b : ℕ) := Fin m → Fin (b ^ 2)
abbrev Cols (m b : ℕ) := Box m (m * (b ^ 2 - 1))

def powerMap (q : ℚ →+* R) (b : ℕ) (Φ : R) (a : Fin m → R) (L Z : Mat m R) :
    Matrix (Rows m b) (Cols m b) R := Matrix.of fun k u =>
  (entry (C.comp q) b (C Φ) (affine a L) (Z.map C) (fun i => (k i).val)).coeff (index u)

theorem sum_row_le {b : ℕ} (k : Rows m b) : ∑ i, (k i).val ≤ m * (b ^ 2 - 1) := by
  calc
    _ ≤ ∑ _ : Fin m, (b ^ 2 - 1) :=
      Finset.sum_le_sum (fun i _ => Nat.le_sub_one_of_lt (k i).isLt)
    _ = _ := by simp

/-- A single matrix with entries in R works simultaneously for every input x
and after arbitrary scalar extension g. -/
theorem powerMap_apply [Nontrivial R] (q : ℚ →+* R) (b : ℕ)
    (Φ : R) (a : Fin m → R) (L Z : Mat m R) (g : R →+* S) (x : Fin m → S) :
    (powerMap q b Φ a L Z).map g *ᵥ powers x =
      fun k : Rows m b => entry (g.comp q) b (g Φ)
        ((g ∘ a) + L.map g *ᵥ x) (Z.map g) (fun i => (k i).val) := by
  funext k
  rw [← eval_entry]
  exact (eval_box g x _ ((degree_entry q b Φ (affine a L) (affine_degree a L)
    Z (fun i => (k i).val)).trans (sum_row_le k))).symm

/-- Specialization of the universal matrix to the complex array used
by the analytic estimates. -/
theorem powerMap_complex [Nontrivial R] (q : ℚ →+* R) (b : ℕ)
    (Φ : R) (a : Fin m → R) (L Z : Mat m R) (g : R →+* ℂ) (x : Fin m → ℂ) :
    (powerMap q b Φ a L Z).map g *ᵥ powers x =
      fun k : Rows m b => (g Φ) ^ b * hermiteArray (b : ℂ)
        ((g ∘ a) + L.map g *ᵥ x) (Z.map g) (fun i => (k i).val) := by
  rw [powerMap_apply, show g.comp q = Rat.castHom ℂ from Subsingleton.elim _ _]
  funext k
  exact entry_complex _ _ _ _ _

section Trial

open CascadeData CascadeData.Transfer
variable {n : ℕ} (D : CascadeData n m)

def deformed (T : Trial n m) (C₀ : ℝ) (b : ℕ) (z : Vars n m) (d : ℂ)
    (a : Inputs n m) (k : Rows m b) : ℂ :=
  phaseMultiplier T.P z d ^ b * hermiteArray (b : ℂ) (outputY D T C₀ z d a)
    (outputZ C₀ T.M z d) (fun i => (k i).val)

/-- At specialization d = 1 the whole unpenalized entry is the original
joint monomial, for each assignment and every output index. -/
theorem deformed_at_one (T : Trial n m) (C₀ : ℝ) (b : ℕ) (z : Vars n m)
    (a : Inputs n m) (k : Rows m b) :
    deformed D T C₀ b z 1 a k =
      ∏ i, (pack z 0 i * origSensorRev (pack z) a n le_rfl i) ^ (k i).val := by
  obtain ⟨hp,hZ,hy⟩ := trial_at_one D T C₀ z a
  rw [deformed, hp, one_pow, one_mul, hy, hZ, hermiteArray_zero_matrix]
  simp [Matrix.mulVec_diagonal]



def offset (T : Trial n m) (z : Vars n m) (d : ℂ) : Fin m → ℂ :=
  (1-d) • fun i => MvPolynomial.eval z (T.r i)

def linearPart (C₀ : ℝ) (z : Vars n m) (d : ℂ) : Mat m ℂ :=
  let V := Matrix.diagonal (pack z 0)
  (V + (1-d) • (scaledRow D C₀ (pack z) - V)) * V⁻¹

def sensed (T : Trial n m) (z : Vars n m) (d : ℂ) (a : Inputs n m) : Fin m → ℂ :=
  Matrix.diagonal (pack z 0) *ᵥ sensor D (pack z) a d (evalMid T.B z)

lemma output_affine (T : Trial n m) (C₀ : ℝ) {z : Vars n m}
    (hz : D.onPolytorus (pack z)) (d : ℂ) (a : Inputs n m) :
    outputY D T C₀ z d a = offset T z d + linearPart D C₀ z d *ᵥ sensed D T z d a := by
  let V := Matrix.diagonal (pack z 0)
  have hu : IsUnit V.det := by
    rw [show V = Matrix.diagonal (pack z 0) from rfl, Matrix.det_diagonal]
    apply isUnit_iff_ne_zero.mpr
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    exact norm_pos_iff.mp ((hz 0 i).symm ▸ Real.exp_pos _)
  simp only [outputY, output, offset, linearPart, sensed, ← Matrix.mulVec_mulVec]
  have hv (x : Fin m → ℂ) : V⁻¹ *ᵥ (V *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  unfold V at hv
  rw [hv, Matrix.add_mulVec, Matrix.smul_mulVec, smul_add]
  abel

/-- Single complex matrix for the structured trial. The formula for
powerMap is independent of the signal and noise assignment. -/
theorem deformed_powerMap (T : Trial n m) (C₀ : ℝ) (b : ℕ) {z : Vars n m}
    (hz : D.onPolytorus (pack z)) (d : ℂ) (a : Inputs n m) :
    powerMap (Rat.castHom ℂ) b (phaseMultiplier T.P z d) (offset T z d)
        (linearPart D C₀ z d) (outputZ C₀ T.M z d) *ᵥ powers (sensed D T z d a) =
      deformed D T C₀ b z d a := by
  have he := powerMap_complex (Rat.castHom ℂ) b (phaseMultiplier T.P z d)
    (offset T z d) (linearPart D C₀ z d) (outputZ C₀ T.M z d) (RingHom.id _) (sensed D T z d a)
  have hm {I J : Type} (M : Matrix I J ℂ) : M.map (RingHom.id ℂ) = M := rfl
  simp only [hm, RingHom.id_apply] at he
  rw [he]
  funext k
  rw [deformed, output_affine D T C₀ hz]
  rfl

end Trial

end TwoBand.Archimedean.HermiteMap
