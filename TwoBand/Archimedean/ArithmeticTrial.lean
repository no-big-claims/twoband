import TwoBand.Archimedean.HermiteMap
import Mathlib.Tactic.DeriveFintype

/-!
# Arithmetic coefficients for the sensor trial

The correction on a diagonal entry must omit the linear term in its own
variable. Subtract that term symbolically, with the same coefficients as
in the transmission, before perturbing any coefficient. This allows all
constants to be approximated independently. The top row is treated by
the same construction, and the symmetric matrix uses one coefficient
polynomial per unordered pair.
-/

noncomputable section
set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator Classical
open Filter Topology
namespace TwoBand.Archimedean.CascadeData.Arithmetic
open Transfer
open Noise (Mat Vec)

variable {m n : ℕ}

inductive Key (n m : ℕ)
  | u (j : Fin n) (i k : Fin m)
  | l (j : Fin n) (i k : Fin m)
  | scale (j : Fin n) (i : Fin m)
  | c (j : Fin n) (i k : Fin m)
  | inv (j : Fin n) (i k : Fin m)
  | cinv (j : Fin n) (i k : Fin m)
  | mid (j : Fin n) (i k : Fin m)
  | row (i k : Fin m)
  | shift (i : Fin m)
  | shape (i k : Fin m)
  | phase
  deriving Fintype

abbrev Table (n m : ℕ) (R : Type) := Key n m → R
abbrev Coeffs (n m : ℕ) (R : Type) [CommRing R] :=
  Table n m (MvPolynomial (Edges n m) R)

def point (z : Vars n m) : Key n m → Vars n m
  | .mid j _ _ => mask j z
  | _ => z

def values (W : Coeffs n m ℂ) (z : Vars n m) : Table n m ℂ :=
  fun i => MvPolynomial.eval (point z i) (W i)

def sorted (i k : Fin m) : Key n m := .shape (min i k) (max i k)

def upper (p : Table n m ℂ) (j : Fin n) : Mat m := Matrix.of fun i k => p (.u j i k)
def lower (p : Table n m ℂ) (j : Fin n) : Mat m := Matrix.of fun i k => p (.l j i k)
def mid (p : Table n m ℂ) (j : Fin n) : Mat m := Matrix.of fun i k => p (.mid j i k)
def kernel (p : Table n m ℂ) (j : Fin n) : Mat m := Matrix.of fun i k => p (.c j i k)
def scale (p : Table n m ℂ) (v : Inputs n m) (j : Fin n) : Mat m :=
  Matrix.diagonal fun i => p (.scale j i) * v j.succ i

def diagTerm (p : Table n m ℂ) (j : Fin n) (i : Fin m) : ℂ :=
  p (.u j i i) * p (.scale j i) * p (.l j i i)

def transmit (p : Table n m ℂ) (v : Inputs n m) (j : Fin n) : Mat m :=
  let U := upper p j
  let L := lower p j
  let Λ := scale p v j
  U * Λ * L - Matrix.diagonal (fun i => diagTerm p j i * v j.succ i) -
    U * Λ * mid p j * kernel p j * Λ * L

def localP (p : Table n m ℂ) (v : Inputs n m) (j : Fin n) : Mat m :=
  -(upper p j * scale p v j * mid p j * kernel p j * Matrix.of (fun i k => p (.inv j i k)))

def localQ (p : Table n m ℂ) (v : Inputs n m) (j : Fin n) : Mat m :=
  upper p j * scale p v j * mid p j * Matrix.of (fun i k => p (.cinv j i k))

def row (p : Table n m ℂ) (v : Inputs n m) : Mat m :=
  Matrix.of fun i k => v 0 i * p (.row i k)

def trialY (p : Table n m ℂ) (v a : Inputs n m) (d : ℂ) : Vec m :=
  let t := perturbedSensorRev v a d (transmit p v) (localP p v) (localQ p v) n le_rfl
  Matrix.diagonal (v 0) *ᵥ t + (1-d) • (row p v *ᵥ t + fun i => p (.shift i))

def trialZ (p : Table n m ℂ) (d : ℂ) : Mat m :=
  (1-d) • Matrix.of fun i k => p (sorted i k)

def phase (p : Table n m ℂ) (d : ℂ) : ℂ := 1 + (1-d) * p .phase

lemma trialZ_sym (p : Table n m ℂ) (d : ℂ) : (trialZ p d)ᵀ = trialZ p d := by
  ext i k
  simp [trialZ,sorted,min_comm,max_comm]

lemma specialize (p : Table n m ℂ) (v a : Inputs n m) :
    phase p 1 = 1 ∧ trialZ p 1 = 0 ∧
    trialY p v a 1 = Matrix.diagonal (v 0) *ᵥ origSensorRev v a n le_rfl := by
  simp [trialY,trialZ,phase,perturbedSensorRev_at_one]

variable (D : CascadeData n m)

def rowCoeff (C₀ : ℝ) (i k : Fin m) : ℂ :=
  (Real.exp C₀ : ℂ) * (Real.exp (-D.ρ 0 i) : ℂ) * D.edgeL 0 i k -
    if i = k then 1 else 0

def chart (C₀ : ℝ) (T : Trial n m) : Coeffs n m ℂ
  | .u j i k => MvPolynomial.C ((D.nodes j).U i k)
  | .l j i k => MvPolynomial.C (D.edgeL j.succ i k)
  | .scale j i => MvPolynomial.C (Real.exp (-D.ρ j.succ i) : ℂ)
  | .c j i k => MvPolynomial.C ((D.nodes j).C i k)
  | .inv j i k => MvPolynomial.C ((D.nodes j).U⁻¹ i k)
  | .cinv j i k => MvPolynomial.C (matConj (D.nodes j).U⁻¹ i k)
  | .mid j i k => T.B j i k
  | .row i k => MvPolynomial.C (rowCoeff D C₀ i k)
  | .shift i => T.r i
  | .shape i k => MvPolynomial.C (Real.exp (2*C₀) : ℂ) * T.M i k
  | .phase => T.P

def calibrated : Prop := ∀ (j : Fin n) i,
  (Real.exp (D.ρ j.succ i) : ℂ) = (D.nodes j).U i i * D.edgeL j.succ i i

lemma chart_diag (hc : calibrated D) (C₀ : ℝ) (T : Trial n m) (z : Vars n m)
    (j : Fin n) (i : Fin m) :
    diagTerm (values (chart D C₀ T) z) j i = 1 := by
  simp only [diagTerm, values, chart, MvPolynomial.eval_C]
  rw [mul_right_comm, ← hc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, Complex.ofReal_one]

lemma chart_row (C₀ : ℝ) (T : Trial n m) (z : Vars n m) :
    row (values (chart D C₀ T) z) (pack z) =
      scaledRow D C₀ (pack z) - Matrix.diagonal (pack z 0) := by
  ext i k
  simp only [row, values, chart, rowCoeff, MvPolynomial.eval_C, Matrix.of_apply,
    scaledRow, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, edgeDiag, Matrix.diagonal_mul]
  by_cases h : i = k
  · subst k
    simp only [ite_true,Matrix.diagonal_apply_eq]
    ring
  · simp only [h,ite_false,Matrix.diagonal_apply_ne _ h]
    ring

lemma chart_z (C₀ : ℝ) (T : Trial n m) (z : Vars n m) (d : ℂ) :
    trialZ (values (chart D C₀ T) z) d = outputZ C₀ T.M z d := by
  ext i k
  have he : T.M (min i k) (max i k) = T.M i k := by
    rcases le_total i k with h | h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h]
      exact congrArg (fun M => M i k) T.M_sym
  simp only [trialZ, values, sorted, point, chart, map_mul, MvPolynomial.eval_C, he,
    outputZ, evalMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  ring


lemma chart_y (hc : calibrated D) (C₀ : ℝ) (T : Trial n m) (z : Vars n m) (a : Inputs n m)
    (d : ℂ) :
    trialY (values (chart D C₀ T) z) (pack z) a d = outputY D T C₀ z d a := by
  let p := values (chart D C₀ T) z
  have hu (j : Fin n) : upper p j = (D.nodes j).U := by ext; simp [upper,p,values,chart]
  have hl (j : Fin n) : lower p j = D.edgeL j.succ := by ext; simp [lower,p,values,chart]
  have hs (j : Fin n) : scale p (pack z) j = D.edgeDiag (pack z) j.succ := by
    simp [scale,p,values,chart,edgeDiag]
  have hk (j : Fin n) : kernel p j = (D.nodes j).C := by ext; simp [kernel,p,values,chart]
  have hd (j : Fin n) (i : Fin m) : diagTerm p j i = 1 := chart_diag D hc C₀ T z j i
  have ha : transmit p (pack z) = A D (pack z) (evalMid T.B z) := by
    funext j
    simp only [transmit,hu,hl,hs,hk,hd,one_mul]
    rfl
  have hp : localP p (pack z) = P D (pack z) (evalMid T.B z) := by
    funext j
    simp only [localP,hu,hs,hk]
    have hi : Matrix.of (fun i k => p (.inv j i k)) = (D.nodes j).U⁻¹ := by
      ext; simp [p,values,chart]
    rw [hi]
    rfl
  have hq : localQ p (pack z) = Q D (pack z) (evalMid T.B z) := by
    funext j
    simp only [localQ,hu,hs]
    have hi : Matrix.of (fun i k => p (.cinv j i k)) = matConj (D.nodes j).U⁻¹ := by
      ext; simp [p,values,chart]
    rw [hi]
    rfl
  unfold p at ha hp hq
  simp only [trialY, ha, hp, hq, chart_row]
  rfl

lemma chart_phase (C₀ : ℝ) (T : Trial n m) (z : Vars n m) (d : ℂ) :
    phase (values (chart D C₀ T) z) d = phaseMultiplier T.P z d := rfl

lemma point_continuous (i : Key n m) : Continuous (fun z => point z i) := by
  cases i <;> try exact continuous_id
  simp only [point]
  refine continuous_pi fun e => ?_
  unfold mask
  split_ifs <;> fun_prop

lemma values_continuous (W : Coeffs n m ℂ) : Continuous (values W) :=
  continuous_pi fun i => (continuous_mvPoly_eval (W i)).comp (point_continuous i)

section Continuous

variable {Y : Type} [TopologicalSpace Y] {p : Y → Table n m ℂ} {v a : Y → Inputs n m} {d : Y → ℂ}

private lemma rev_cont (V a : Y → Inputs n m) (d : Y → ℂ)
    (B P Q : Y → Fin n → Mat m) (hV : Continuous V) (ha : Continuous a)
    (hd : Continuous d) (hB : Continuous B) (hP : Continuous P) (hQ : Continuous Q)
    (k : ℕ) (hk : k ≤ n) :
    Continuous (fun t => perturbedSensorRev (V t) (a t) (d t) (B t) (P t) (Q t) k hk) := by
  induction k with
  | zero =>
    simp only [perturbedSensorRev]
    exact (continuous_apply _).comp ha
  | succ k ih =>
    have hv := ih (by omega)
    simp only [perturbedSensorRev]
    exact (((continuous_apply _).comp ha).add
      (((continuous_apply _).comp hV).matrix_diagonal.matrix_mulVec hv)).add
        ((continuous_const.sub hd).smul
          (((((continuous_apply _).comp hB).matrix_mulVec hv).add
            (((continuous_apply _).comp hP).matrix_mulVec ((continuous_apply _).comp ha))).add
            (((continuous_apply _).comp hQ).matrix_mulVec (((continuous_apply _).comp ha).star))))

lemma phase_cont (hp : Continuous p) (hd : Continuous d) :
    Continuous (fun x => phase (p x) (d x)) :=
  continuous_const.add ((continuous_const.sub hd).mul ((continuous_apply _).comp hp))

lemma z_cont (hp : Continuous p) (hd : Continuous d) :
    Continuous (fun x => trialZ (p x) (d x)) := by
  unfold trialZ
  fun_prop

set_option maxHeartbeats 650000 in
lemma y_cont (hp : Continuous p) (hv : Continuous v) (ha : Continuous a) (hd : Continuous d) :
    Continuous (fun x => trialY (p x) (v x) (a x) (d x)) := by
  have hb : Continuous (fun x => transmit (p x) (v x)) := by
    unfold transmit upper lower scale mid kernel diagTerm
    fun_prop
  have hP : Continuous (fun x => localP (p x) (v x)) := by
    unfold localP upper scale mid kernel
    fun_prop
  have hQ : Continuous (fun x => localQ (p x) (v x)) := by
    unfold localQ upper scale mid
    fun_prop
  have hr := rev_cont _ _ _ _ _ _ hv ha hd hb hP hQ n le_rfl
  have he : Continuous (fun x => row (p x) (v x)) := by
    unfold row
    fun_prop
  have ht : Continuous (fun x => fun i => p x (.shift i)) :=
    continuous_pi fun _ => (continuous_apply _).comp hp
  exact ((((continuous_apply _).comp hv).matrix_diagonal.matrix_mulVec hr)).add
    ((continuous_const.sub hd).smul ((he.matrix_mulVec hr).add ht))

end Continuous


def mapped {R : Type} [CommRing R] (g : R →+* ℂ) (W : Coeffs n m R) :
    Coeffs n m ℂ := fun i => MvPolynomial.map g (W i)

def Refines {R : Type} [CommRing R] (W : Coeffs n m R) (F : Coeffs n m ℂ) : Prop :=
  ∀ i, (W i).support ⊆ (F i).support

/-- All ports are approximated at once. The result is a family of actual
polynomials over R, with no new monomial and no new variable dependence. -/
theorem approx {R : Type} [CommRing R] (g : R →+* ℂ) (hi : Function.Injective g)
    (hd : Dense (Set.range g)) (F : Coeffs n m ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Coeffs n m R, Refines W F ∧ ∀ z ∈ closedPolydisk D.radii,
      ‖values (mapped g W) z - values F z‖ < ε := by
  choose B hcoeff hs herr using fun i => mvPoly_approx_dense_coeffs hd (F i)
    (fun e => (D.radii_pos e).le) hε
  have hr (i : Key n m) : B i ∈ Set.range (MvPolynomial.map g) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.mpr ?_
    intro c hc
    obtain ⟨d,h,rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact hcoeff i d h
  choose W hw using hr
  refine ⟨W,fun i d h => hs i ?_,fun z hz => (pi_norm_lt_iff hε).mpr fun i => ?_⟩
  · rw [← hw, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, ne_eq, ← map_zero g,
      hi.eq_iff]
    exact MvPolynomial.mem_support_iff.mp h
  · have hm : point z i ∈ closedPolydisk D.radii := by
      cases i <;> try exact hz
      exact mask_mem D _ hz
    simp only [values,mapped,Pi.sub_apply,hw]
    exact herr i _ hm

lemma Refines.coeff_zero {R : Type} [CommRing R] {W : Coeffs n m R} {F : Coeffs n m ℂ}
    (h : Refines W F) (i : Key n m) (d : Edges n m →₀ ℕ) (hz : (F i).coeff d = 0) :
    (W i).coeff d = 0 := by
  by_contra hn
  exact MvPolynomial.mem_support_iff.mp (h i (MvPolynomial.mem_support_iff.mpr hn)) hz

lemma Refines.zero {R : Type} [CommRing R] {W : Coeffs n m R} {F : Coeffs n m ℂ}
    (h : Refines W F) (i : Key n m) (hz : F i = 0) : W i = 0 := by
  ext d
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  exact h.coeff_zero i d (by simp [hz])

lemma Refines.constant {R : Type} [CommRing R] {W : Coeffs n m R} {F : Coeffs n m ℂ}
    (h : Refines W F) (i : Key n m) (c : ℂ) (hz : F i = MvPolynomial.C c) :
    W i = MvPolynomial.C ((W i).coeff 0) := by
  ext d
  rw [MvPolynomial.coeff_C]
  split_ifs with he
  · rw [he]
  · exact h.coeff_zero i d (by rw [hz, MvPolynomial.coeff_C, ite_eq_right he])


/-- Exact triangular restrictions on the arithmetic polynomials. -/
def Triangular {R : Type} [CommRing R] (l : Fin (n+1) → Fin m → ℝ)
    (W : Coeffs n m R) : Prop :=
  (∀ j i k, W (.u j i k) ≠ 0 → l j.succ i ≤ l j.succ k) ∧
  (∀ j i k, W (.l j i k) ≠ 0 → l j.succ k ≤ l j.succ i) ∧
  (∀ i k, W (.row i k) ≠ 0 → l 0 k < l 0 i) ∧
  (∀ i, (W (.shift i)).coeff 0 = 0) ∧
  (∀ i k, (W (.shape i k)).coeff 0 = 0) ∧
  (W .phase).coeff 0 = 0

def Ordered (C₀ : ℝ) (l : Fin (n+1) → Fin m → ℝ) : Prop :=
  (∀ j i k, (D.nodes j).U i k ≠ 0 → l j.succ i ≤ l j.succ k) ∧
  (∀ j i k, D.edgeL j i k ≠ 0 → l j k ≤ l j i) ∧
  Function.Injective (l 0) ∧
  ∀ i, (Real.exp (D.ρ 0 i) : ℂ) = (Real.exp C₀ : ℂ) * D.edgeL 0 i i

lemma triangular {R : Type} [CommRing R] {W : Coeffs n m R} {l : Fin (n+1) → Fin m → ℝ}
    {C₀ : ℝ} {T : Trial n m} (h : Refines W (chart D C₀ T)) (ho : Ordered D C₀ l) :
    Triangular l W := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro j i k hn
    exact ho.1 j i k (fun he => hn (h.zero _ (by simp [chart,he])))
  · intro j i k hn
    exact ho.2.1 j.succ i k (fun he => hn (h.zero _ (by simp [chart,he])))
  · intro i k hn
    have hij : i ≠ k := by
      intro he
      subst k
      apply hn
      apply h.zero
      have hd : rowCoeff D C₀ i i = 0 := by
        unfold rowCoeff
        rw [ite_eq_left rfl, mul_right_comm, ← ho.2.2.2, ← Complex.ofReal_mul, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, Complex.ofReal_one, sub_self]
      simp [chart, hd]
    have hn' : D.edgeL 0 i k ≠ 0 := fun he =>
      hn (h.zero _ (by simp [chart,rowCoeff,he,hij]))
    exact lt_of_le_of_ne (ho.2.1 0 i k hn') (fun he => hij (ho.2.2.1 he.symm))
  · exact fun i => h.coeff_zero _ _ (T.r_zero i)
  · exact fun i k => h.coeff_zero _ _ (by
      simp only [chart,MvPolynomial.coeff_C_mul,T.M_zero,mul_zero])
  · exact h.coeff_zero _ _ T.P_zero

end TwoBand.Archimedean.CascadeData.Arithmetic
