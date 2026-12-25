import TwoBand.Archimedean.GeometricMap
import TwoBand.Archimedean.EdgeScores
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Polynomial deformed sensor over the field of assignments

A signal and its conjugate are separate coefficient inputs. Every map
of coefficients and every evaluation of the edge variables commutes
with the recursion. The same polynomials can therefore be used at
the complex and the geometric places.
-/
noncomputable section
set_option autoImplicit false
open scoped Matrix Classical
open Filter Topology
namespace TwoBand.Archimedean.CascadeData.Arithmetic.Transmission

open HermiteMap

variable {m n : ℕ} {R B F : Type} [CommRing R] [CommRing B] [CommRing F]

def change (φ : B →+* F) (a : Input n m B) : Input n m F := fun j i => φ (a j i)

def pass (p : Table n m B) (z : Input n m B) (d : B) (a c : Input n m B) :
    (k : ℕ) → k ≤ n → Fin m → B
  | 0, _ => a (Fin.last n)
  | k+1, _ =>
    let j : Fin n := ⟨n-(k+1),by omega⟩
    a j.castSucc + Mmat p z d j *ᵥ pass p z d a c k (by omega) +
      Pmat p z d j *ᵥ a j.castSucc + Qmat p z d j *ᵥ c j.castSucc

lemma pass_complex (p : Table n m ℂ) (z a : Inputs n m) (d : ℂ) (k : ℕ) (hk : k ≤ n) :
    pass p z d a (star a) k hk =
      perturbedSensorRev z a d (transmit p z) (localP p z) (localQ p z) k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let j : Fin n := ⟨n-(k+1),by omega⟩
    have he : j.succ = (⟨n-k,by omega⟩ : Fin (n+1)) := by ext; simp [j]; omega
    obtain ⟨hm,hp,hq⟩ := matrices_complex p z d j
    rw [pass,perturbedSensorRev,ih,hm,hp,hq,he,Matrix.add_mulVec,
      Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,smul_add,smul_add]
    change a j.castSucc + _ + _ + _ = a j.castSucc + _ + _
    simp only [Pi.star_apply]
    abel

lemma pass_at_one (p : Table n m B) (z a c : Input n m B) (k : ℕ) (hk : k ≤ n) :
    pass p z 1 a c k hk = pass 0 z 1 a 0 k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pass, Mmat, Pmat, Qmat, sub_self, zero_smul, Matrix.zero_mulVec, add_zero, ih]

lemma pass_is_original (p : Table n m ℂ) (z a c : Inputs n m) :
    pass p z 1 a c n le_rfl = origSensorRev z a n le_rfl := by
  rw [pass_at_one, ← pass_at_one p z a (star a), pass_complex, perturbedSensorRev_at_one]

lemma map_read (φ : B →+* F) (g : R →+* B) (W : Coeffs n m R) (z : Input n m B) :
    φ ∘ read g W z = read (φ.comp g) W (change φ z) := by
  funext i
  have he : φ ∘ arg z i = arg (change φ z) i := by
    funext e
    cases i <;> try rfl
    simp [arg,change,apply_ite φ]
  simp only [Function.comp_apply,read]
  have hh : φ.comp (MvPolynomial.eval₂Hom g (arg z i)) =
      MvPolynomial.eval₂Hom (φ.comp g) (arg (change φ z) i) := by
    rw [← he]
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro e; simp
  exact DFunLike.congr_fun hh (W i)

lemma map_M (φ : B →+* F) (p : Table n m B) (z : Input n m B) (d : B) (j : Fin n) :
    (Mmat p z d j).map φ = Mmat (φ ∘ p) (change φ z) (φ d) j := by
  ext i k
  simp only [Mmat, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    linear, nonlinear, Matrix.sub_apply, U,A,L,H,C,Matrix.mul_apply,Matrix.of_apply,
    Matrix.diagonal_apply, change, Function.comp_apply, map_add,map_sub,map_mul,map_one,map_sum,
    apply_ite φ,map_zero]

lemma map_P (φ : B →+* F) (p : Table n m B) (z : Input n m B) (d : B) (j : Fin n) :
    (Pmat p z d j).map φ = Pmat (φ ∘ p) (change φ z) (φ d) j := by
  ext i k
  simp only [Pmat, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    U,A,H,C,Matrix.mul_apply,Matrix.of_apply,Matrix.diagonal_apply, change, Function.comp_apply,
    map_sub,map_mul,map_one,map_neg,map_sum,apply_ite φ,map_zero]

lemma map_Q (φ : B →+* F) (p : Table n m B) (z : Input n m B) (d : B) (j : Fin n) :
    (Qmat p z d j).map φ = Qmat (φ ∘ p) (change φ z) (φ d) j := by
  ext i k
  simp only [Qmat, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    U,A,H,Matrix.mul_apply,Matrix.of_apply,Matrix.diagonal_apply,change,Function.comp_apply,
    map_sub,map_mul,map_one,map_sum,apply_ite φ,map_zero]

lemma map_pass (φ : B →+* F) (p : Table n m B) (z : Input n m B) (d : B)
    (a c : Input n m B) (k : ℕ) (hk : k ≤ n) :
    φ ∘ pass p z d a c k hk =
      pass (φ ∘ p) (change φ z) (φ d) (change φ a) (change φ c) k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    simp only [pass, Function.comp_apply, Pi.add_apply, map_add, RingHom.map_mulVec,
      map_M,map_P,map_Q,ih]
    rfl


lemma map_mixed (φ : B →+* F) (p : Table n m B) (z : Input n m B) (d : B) (s : Fin m → B) :
    φ ∘ mixed p z d s = mixed (φ ∘ p) (change φ z) (φ d) (φ ∘ s) := by
  funext i
  simp only [mixed, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Matrix.diagonal_apply, Matrix.of_apply,change,map_add,map_mul,map_sub,map_one,
    map_sum,apply_ite φ,map_zero]

lemma map_shape (φ : B →+* F) (p : Table n m B) (d : B) :
    (shapeVal p d).map φ = shapeVal (φ ∘ p) (φ d) := by
  ext i k
  simp [shapeVal]

def raw (q : ℚ →+* B) (b : ℕ) (p : Table n m B) (z : Input n m B) (d : B)
    (a c : Input n m B) (k : Fin m → ℕ) : B :=
  entry q b 1 (mixed p z d (pass p z d a c n le_rfl)) (shapeVal p d) k

lemma raw_unit (q : ℚ →+* B) (b : ℕ) (p : Table n m B) (z : Input n m B) (d : B)
    (a c : Input n m B) : raw q b p z d a c 0 = 1 := entry_unit _ _ _ _

lemma map_raw (φ : B →+* F) (q : ℚ →+* B) (b : ℕ) (p : Table n m B)
    (z : Input n m B) (d : B) (a c : Input n m B) (k : Fin m → ℕ) :
    φ (raw q b p z d a c k) =
      raw (φ.comp q) b (φ ∘ p) (change φ z) (φ d) (change φ a) (change φ c) k := by
  rw [raw,map_entry,map_one,map_mixed,map_pass,map_shape]
  rfl

lemma raw_complex (b : ℕ) (p : Table n m ℂ) (z a : Inputs n m) (d : ℂ) (k : Fin m → ℕ) :
    raw (Rat.castHom ℂ) b p z d a (star a) k =
      hermiteArray (b : ℂ) (trialY p z a d) (trialZ p d) k := by
  rw [raw,pass_complex,entry_complex,one_pow,one_mul]
  rfl

lemma raw_powerMap {E : Type} [Field E] (f : AbsoluteValue E ℝ) (hf : IsNonarchimedean f)
    (q : ℚ →+* E) (hq : ∀ r, f (q r) ≤ 1) {p : Table n m E} {z : Input n m E}
    {d : E} (hi : Integral f p z d) (hz : ∀ i, z 0 i ≠ 0) (b : ℕ) :
    ∃ M : Matrix (Rows m b) (Cols m b) E, (∀ i k, f (M i k) ≤ 1) ∧
      ∀ a c : Input n m E,
        M *ᵥ powers (Matrix.diagonal (z 0) *ᵥ pass p z d a c n le_rfl) =
          fun k => raw q b p z d a c (fun i => (k i).val) := by
  obtain ⟨M,hM,he⟩ := integral_map f hf q hq hi hz b
  exact ⟨M,hM,fun a c => he (pass p z d a c n le_rfl)⟩

abbrev Ring (n m : ℕ) (B : Type) [CommRing B] := MvPolynomial (Edges n m ⊕ Unit) B

def edgeVars : Input n m (Ring n m B) :=
  fun j i => MvPolynomial.X (Sum.inl (j,i))

def gate : Ring n m B := MvPolynomial.X (Sum.inr ())

def coefficient (g : R →+* B) (W : Coeffs n m R) (q : ℚ →+* B) (b : ℕ)
    (a c : Input n m B) (k : Fin m → ℕ) : Ring n m B :=
  raw (MvPolynomial.C.comp q) b (read (MvPolynomial.C.comp g) W edgeVars) edgeVars gate
    (change MvPolynomial.C a) (change MvPolynomial.C c) k

def multiplier (g : R →+* B) (W : Coeffs n m R) (b : ℕ) : Ring n m B :=
  phaseVal (read (MvPolynomial.C.comp g) W edgeVars) gate ^ b

theorem coefficient_zero (g : R →+* B) (W : Coeffs n m R) (q : ℚ →+* B) (b : ℕ)
    (a c : Input n m B) : coefficient g W q b a c 0 = 1 := raw_unit _ _ _ _ _ _ _

def evaluator (φ : B →+* F) (z : Input n m F) (d : F) : Ring n m B →+* F :=
  MvPolynomial.eval₂Hom φ (Sum.elim (fun e => z e.1 e.2) (fun _ => d))

lemma eval_edgeVars (φ : B →+* F) (z : Input n m F) (d : F) :
    change (evaluator φ z d) edgeVars = z := by
  funext j i
  simp [change,evaluator,edgeVars]

lemma eval_gate (φ : B →+* F) (z : Input n m F) (d : F) : evaluator φ z d gate = d := by
  simp [evaluator,gate]

lemma eval_constants (φ : B →+* F) (z : Input n m F) (d : F) {A : Type} [CommRing A]
    (h : A →+* B) : (evaluator φ z d).comp (MvPolynomial.C.comp h) = φ.comp h := by
  ext x
  simp [evaluator]

lemma eval_input (φ : B →+* F) (z : Input n m F) (d : F) (a : Input n m B) :
    change (evaluator φ z d) (change MvPolynomial.C a) = change φ a := by
  funext j i
  simp [evaluator,change]

theorem eval_coefficient (φ : B →+* F) (z : Input n m F) (d : F) (g : R →+* B)
    (W : Coeffs n m R) (q : ℚ →+* B) (b : ℕ) (a c : Input n m B) (k : Fin m → ℕ) :
    evaluator φ z d (coefficient g W q b a c k) =
      raw (φ.comp q) b (read (φ.comp g) W z) z d (change φ a) (change φ c) k := by
  rw [coefficient,map_raw,map_read,eval_constants,eval_constants,eval_edgeVars,eval_gate,
    eval_input,eval_input]

theorem eval_multiplier (φ : B →+* F) (z : Input n m F) (d : F) (g : R →+* B)
    (W : Coeffs n m R) (b : ℕ) :
    evaluator φ z d (multiplier g W b) =
      phaseVal (read (φ.comp g) W z) d ^ b := by
  have he := map_read (evaluator φ z d) (MvPolynomial.C.comp g) W edgeVars
  rw [eval_constants,eval_edgeVars] at he
  rw [multiplier,map_pow,phaseVal,map_add,map_one,map_mul,map_sub,map_one,eval_gate,
    phaseVal, ← he,Function.comp_apply]


lemma evalD1_gate : evalD1 (gate (n := n) (m := m) (B := B)) = 1 := by
  simp [evalD1,gate]

theorem multiplier_at_one (g : R →+* B) (W : Coeffs n m R) (b : ℕ) :
    evalD1 (multiplier g W b) = 1 := by
  simp [multiplier,phaseVal,evalD1_gate]

lemma entry_zero_poly {E : Type} [Field E] [CharZero E] (σ : E →+* ℂ) {J : Type}
    (q : ℚ →+* MvPolynomial J E) (b : ℕ) (y : Fin m → MvPolynomial J E) (k : Fin m → ℕ) :
    entry q b 1 y 0 k = ∏ i, y i ^ k i := by
  apply MvPolynomial.funext
  intro z
  apply σ.injective
  let ψ := σ.comp (MvPolynomial.eval z)
  have he : (0 : MatrixB m (MvPolynomial J E)).map ψ = 0 := by ext; simp
  change ψ (entry q b 1 y 0 k) = ψ (∏ i, y i ^ k i)
  rw [map_entry, he, map_one, show ψ.comp q = Rat.castHom ℂ from Subsingleton.elim _ _,
    entry_complex, one_pow, one_mul, hermiteArray_zero_matrix, map_prod]
  simp [map_pow]

def original (a : Input n m B) (k : Fin m → ℕ) : MvPolynomial (Edges n m) B :=
  let z : Input n m (MvPolynomial (Edges n m) B) := fun j i => MvPolynomial.X (j,i)
  let s := pass 0 z 1 (change MvPolynomial.C a) 0 n le_rfl
  ∏ i, (z 0 i * s i) ^ k i

theorem coefficient_at_one {E : Type} [Field E] [CharZero E] (σ : E →+* ℂ)
    (g : R →+* E) (W : Coeffs n m R) (q : ℚ →+* E) (b : ℕ)
    (a c : Input n m E) (k : Fin m → ℕ) :
    evalD1 (coefficient g W q b a c k) = original a k := by
  let φ : Ring n m E →+* MvPolynomial (Edges n m) E := evalD1.toRingHom
  let z : Input n m (MvPolynomial (Edges n m) E) := fun j i => MvPolynomial.X (j,i)
  have he : change φ edgeVars = z := by
    funext j i
    simp [φ,evalD1,change,edgeVars,z]
  have hg : φ gate = 1 := evalD1_gate
  have ha : change φ (change MvPolynomial.C a) = change MvPolynomial.C a := by
    funext j i
    simp [φ,evalD1,change]
  change φ (coefficient g W q b a c k) = _
  rw [coefficient,map_raw,hg,he,ha,raw,pass_at_one]
  rw [(specialize _ z 0).2.1,(specialize _ _ _).2.2,entry_zero_poly σ]
  simp only [original,Matrix.mulVec_diagonal,z]

/-- At the chosen complex embedding, the polynomial evaluates to the
unphased array whenever c is the conjugate input in this embedding. -/
theorem coefficient_complex (φ : B →+* ℂ) (z : Transfer.Vars n m) (d : ℂ) (g : R →+* B)
    (W : Coeffs n m R) (q : ℚ →+* B) (b : ℕ) (a c : Input n m B)
    (hc : change φ c = star (change φ a)) (k : Fin m → ℕ) :
    let p := values (mapped (φ.comp g) W) z
    evaluator φ (pack z) d (coefficient g W q b a c k) =
      hermiteArray (b : ℂ) (trialY p (pack z) (change φ a) d) (trialZ p d) k := by
  rw [eval_coefficient, read_complex, hc, show φ.comp q = Rat.castHom ℂ from Subsingleton.elim _ _]
  exact raw_complex _ _ _ _ _ _


/-- The arithmetic polynomial array evaluated in an arbitrary geometric
field. Every statement uses the same p, z, d, g and q. -/
theorem geometric_evaluation {E : Type} [Field E]
    (φ : B →+* E) (g : R →+* B) (q : ℚ →+* B) (b : ℕ)
    (f : AbsoluteValue E ℝ) (hf : IsNonarchimedean f)
    (hg : ∀ x, f ((φ.comp g) x) ≤ 1) (hq : ∀ x, f ((φ.comp q) x) ≤ 1)
    {l D : Fin (n+1) → Fin m → ℝ} {G H β : ℝ} (hG : 0 ≤ G) (hβ : 0 < β)
    (hsep : Separated l D G H) (hinj : ∀ j, Function.Injective (l j))
    {W : Coeffs n m R} (ht : Triangular l W)
    (z : Input n m E) (hz : ∀ j i, f (z j i) = rad β (D j i))
    (d : E) (hd : f d ≤ Real.exp (G/β)) :
    let p := read (φ.comp g) W z
    f (evaluator φ z d (multiplier g W b)) ≤ 1 ∧
    (∀ j i, f (Mmat p z d j i i) = rad β (D j.succ i)) ∧
    (∀ j i k, i ≠ k → f (Mmat p z d j i k) ≤ rad β (max (D j.succ i) (D j.succ k) - G)) ∧
    (∀ j i k, f (Pmat p z d j i k) ≤ rad β H) ∧
    (∀ j i k, f (Qmat p z d j i k) ≤ rad β H) ∧
    ∃ M : Matrix (Rows m b) (Cols m b) E, (∀ i k, f (M i k) ≤ 1) ∧
      ∀ a c : Input n m B,
        M *ᵥ powers (Matrix.diagonal (z 0) *ᵥ
          pass p z d (change φ a) (change φ c) n le_rfl) =
          fun k => evaluator φ z d (coefficient g W q b a c (fun i => (k i).val)) := by
  intro p
  have hi := integral_of_scores f hf hG hβ hsep (φ.comp g) hg ht z hz d hd
  obtain ⟨hM,hoff,hP,hQ⟩ := scores f hf hG hβ hsep hinj (φ.comp g) hg ht z hz d hd
  have h0 (i : Fin m) : z 0 i ≠ 0 := by
    intro he
    have h := hz 0 i
    rw [he,map_zero] at h
    exact (Real.exp_pos _).ne h
  obtain ⟨M,hint,hm⟩ := raw_powerMap f hf (φ.comp q) hq hi h0 b
  refine ⟨?_,hM,hoff,hP,hQ,M,hint,fun a c => ?_⟩
  · rw [eval_multiplier,map_pow]
    exact pow_le_one₀ (f.nonneg _) hi.1
  · simp only [eval_coefficient]
    exact hm _ _

/-- At the complex place the multiplier and the unphased polynomial
entry give exactly the penalized array from the analytic estimate. -/
def polyCost (C₀ : ℝ) (φ : B →+* ℂ) (z : Transfer.Vars n m) (d : ℂ)
    (g : R →+* B) (W : Coeffs n m R) (q : ℚ →+* B) (b : ℕ)
    (a c : Input n m B) : ℝ :=
  Real.log (Real.sqrt (∑ k : Rows m b,
    ‖evaluator φ (pack z) d (multiplier g W b) *
      ((Real.exp (-(b : ℝ) * ∑ i : Fin m, penalty C₀ (((k i).val : ℝ) / b)) : ℂ) *
        evaluator φ (pack z) d (coefficient g W q b a c (fun i => (k i).val)))‖ ^ 2))

lemma polyCost_eq (C₀ : ℝ) (φ : B →+* ℂ) (z : Transfer.Vars n m) (d : ℂ)
    (g : R →+* B) (W : Coeffs n m R) (q : ℚ →+* B) (b : ℕ) (a c : Input n m B)
    (hc : change φ c = star (change φ a)) :
    let p := values (mapped (φ.comp g) W) z
    polyCost C₀ φ z d g W q b a c =
      Sample.logCost C₀ b (phase p d) (trialY p (pack z) (change φ a) d) (trialZ p d) := by
  intro p
  simp only [polyCost,eval_multiplier,read_complex,coefficient_complex φ z d g W q b a c hc]
  rfl


open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith

/-- The arithmetic estimate directly in terms of the polynomial array.
The assignment and conjugate can be in any common field containing the
noise roots. Only their images under the chosen embedding enter here. -/
theorem analytic_evaluation {X K : Type} [Fintype X] [Field K] [NumberField K]
    [IsTotallyComplex K] (D : CascadeData n m) (v : FinPlace K) (σ : K →+* ℂ)
    (S : Signal n m X) (C₀ : ℝ) {l : Fin (n+1) → Fin m → ℝ}
    (hc : calibrated D) (ho : Ordered D C₀ l) {η : ℝ} (hη : 0 < η) :
    ∃ (W : Coeffs n m (Integers v)) (M₀ : ℝ), Triangular l W ∧
      ∀ᶠ b : ℕ in atTop, ∀ [Fintype (Seed b)] (E : Type) [Field E] [CharZero E] [IsAlgClosed E]
        (φ : E →+* ℂ) (g : Integers v →+* E), φ.comp g = atInfinity v σ →
        ∀ (a c : X × (Edges n m → Seed b) → Input n m E),
        (∀ u, change φ (a u) = Transfer.assignment S φ u) →
        (∀ u, change φ (c u) = star (change φ (a u))) →
        ∀ z, D.onPolytorus (pack z) →
        ∀ M : ℝ, M₀ ≤ M → ∀ d : ℂ, ‖d‖ ≤ Real.exp (-M) →
        evaluator φ (pack z) d (multiplier g W b) ≠ 0 ∧
          ∑ u, (S.px u.1 * Noise.prob u.2) *
            polyCost C₀ φ z d g W (Rat.castHom E) b (a u) (c u) ≤
            (b : ℝ) * (S.refCharge D + η) := by
  obtain ⟨W,M₀,htr,_,ht⟩ := exists_integral_trial D v σ S C₀ hc ho hη
  refine ⟨W,M₀,htr,?_⟩
  filter_upwards [ht] with b hb
  intro _ E _ _ _ φ g hg a c ha hc' z hz M hM d hd
  obtain ⟨hne,hcost⟩ := hb E φ z hz M hM d hd
  constructor
  · rw [eval_multiplier,read_complex,hg]
    exact pow_ne_zero _ hne
  · refine le_trans (le_of_eq ?_) hcost
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [polyCost_eq _ _ _ _ _ _ _ _ _ _ (hc' u),ha,hg]
    rfl

end TwoBand.Archimedean.CascadeData.Arithmetic.Transmission
