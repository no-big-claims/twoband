import TwoBand.Archimedean.Assignment
import OAI.NumberTheory.Beal.Bose.SeedBasic

/-!
# Moments of the seed alphabet

The grid in each prime slot is a complete geometric sum with one additional
copy of one. After any complex embedding its first two power sums are one.
They remain one in the product of the slots. Thus the normalized moments
are exactly the reciprocal of the cardinality of the seed type.
-/
noncomputable section
set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator Classical
open Filter Topology OAI.NumberTheory.Beal
namespace TwoBand.Archimedean.Noise

private lemma duplicated_sum {q e : ℕ} {ζ : ℂ} (hq : 1 < q)
    (hζ : IsPrimitiveRoot ζ (q - 1)) (he : e ≠ 0) (heq : e < q - 1) :
    ∑ i : Fin q, (ζ ^ (i.val - 1)) ^ e = 1 := by
  cases q with
  | zero => omega
  | succ q =>
    simp only [Nat.add_sub_cancel] at hζ heq
    have hg : ∑ i ∈ Finset.range q, (ζ ^ e) ^ i = 0 := by
      have hh := geom_sum_mul (ζ ^ e) q
      rw [pow_right_comm, hζ.pow_eq_one, one_pow, sub_self] at hh
      exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr
        (hζ.pow_ne_one_of_pos_of_lt he heq))
    rw [Fin.sum_univ_succ]
    have ht (i : Fin q) : (ζ ^ (i.succ.val - 1)) ^ e = (ζ ^ e) ^ i.val := by
      simp only [Fin.val_succ, Nat.add_sub_cancel, pow_right_comm ζ i.val e]
    simp_rw [ht, Fin.sum_univ_eq_sum_range (fun i => (ζ ^ e) ^ i), hg]
    simp

section Actual

variable {b : ℝ} {A : Type} [Field A] [CharZero A] [IsAlgClosed A] (σ : A →+* ℂ)

theorem slot_sum (p : Nat.Primes) (n : ℕ) (hn : 1 ≤ n) {e : ℕ} (he : 0 < e)
    (he' : e ≤ 2) :
    ∑ i : Fin (Seed.q p n), σ (Seed.slot A i) ^ e = 1 := by
  have h4 : 4 ≤ Seed.q p n :=
    (show 4 ≤ p.val ^ 2 by
      exact (show 4 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_left p.property.two_le _)).trans
        (Nat.pow_le_pow_right p.property.pos (by omega))
  simp only [Seed.slot, map_pow]
  exact duplicated_sum (Seed.one_lt_q p n)
    ((Seed.root_isPrimitiveRoot A p n).map_of_injective σ.injective) he.ne' (by omega)

open scoped OAI.NumberTheory.Beal.Seed
local instance (b : ℝ) : Fintype (Seed.Index b) := Fintype.ofFinite _

theorem seed_power_sum [Fintype (Seed b)] (hb : 1 ≤ Seed.cutoff b) {e : ℕ} (he : 0 < e)
    (he' : e ≤ 2) :
    ∑ s : Seed b, σ (Seed.value A s) ^ e = 1 := by
  let f (p : Seed.Index b) (i : Fin (Seed.q p.val (Seed.cutoff b))) :=
    σ (Seed.slot A i) ^ e
  have h (s : Seed b) : σ (Seed.value A s) ^ e = ∏ p : Seed.Index b, f p (s p) := by
    rw [Seed.value_eq, map_prod, ← Finset.prod_pow]
  simp_rw [h]
  let E : Seed b ≃ (∀ p : Seed.Index b, Fin (Seed.q p.val (Seed.cutoff b))) :=
    Equiv.refl _
  have heq := Equiv.sum_comp E (fun s => ∏ p : Seed.Index b, f p (s p))
  refine heq.trans ((Fintype.prod_sum f).symm.trans ?_)
  exact Finset.prod_eq_one fun p _ => slot_sum σ p.val _ hb he he'

theorem seed_card_tendsto : Tendsto (fun b => Nat.card (Seed b)) atTop atTop := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  apply tendsto_atTop_mono' atTop _ ((Seed.tends_q p).comp Seed.tends_cutoff)
  filter_upwards [Seed.tends_cutoff.eventually (eventually_gt_atTop 2)] with b hb
  let i : Seed.Index b := ⟨p,hb⟩
  have h := Nat.card_le_card_of_surjective (fun s : Seed b => s i)
    (Function.surjective_eval (β := fun j : Seed.Index b => Fin (Seed.q j.val (Seed.cutoff b))) i)
  rwa [Nat.card_fin] at h

def τ (b : ℝ) : ℝ := (Nat.card (Seed b) : ℝ)⁻¹

theorem τ_tendsto : Tendsto τ atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp seed_card_tendsto)

end Actual


section Uniform

variable {E T : Type} [Fintype T] [Nonempty T] [Fintype E]

def prob (_t : T) : ℝ := (Fintype.card T : ℝ)⁻¹

def ave {K : Type} [Field K] [CharZero K] (f : T → K) : K :=
  ∑ t, (Fintype.card T : K)⁻¹ * f t

theorem prob_nonneg (t : T) : 0 ≤ prob t := by unfold prob; positivity

theorem prob_sum : ∑ t : T, prob t = 1 := by
  simp [prob, nsmul_eq_mul, Fintype.card_ne_zero]

variable {K : Type} [Field K] [CharZero K]

theorem ave_const (x : K) : ave (fun _ : T => x) = x := by
  simp [ave, nsmul_eq_mul, Fintype.card_ne_zero]

variable [DecidableEq E]

omit [Nonempty T] in
theorem ave_pi_prod (f : E → T → K) :
    ave (fun s : E → T => ∏ i, f i (s i)) = ∏ i, ave (f i) := by
  simp only [ave, ← Finset.mul_sum, Finset.prod_mul_distrib,
    Fintype.prod_sum f, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow, inv_pow]

theorem ave_at (f : T → K) (i : E) :
    ave (fun s : E → T => f (s i)) = ave f := by
  let g (j : E) (t : T) := if j = i then f t else 1
  have he (s : E → T) : (∏ j, g j (s j)) = f (s i) := by simp [g]
  have hg (j : E) : ave (g j) = if j = i then ave f else 1 := by
    by_cases h : j = i
    · simp [g,h]
    · simp [g,h,ave_const]
  simpa only [he, hg, Finset.prod_ite_eq', Finset.mem_univ, ite_true] using ave_pi_prod g

theorem ave_pair (f g : T → K) (i j : E) (hij : i ≠ j) :
    ave (fun s : E → T => f (s i) * g (s j)) = ave f * ave g := by
  let v (k : E) (t : T) := (if k = i then f t else 1) * (if k = j then g t else 1)
  have he (s : E → T) : (∏ k, v k (s k)) = f (s i) * g (s j) := by
    simp only [v, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have hv (k : E) : ave (v k) = (if k = i then ave f else 1) * (if k = j then ave g else 1) := by
    by_cases h : k = i
    · simp [h, v, hij]
    by_cases h' : k = j
    · simp [h', v, hij.symm]
    simp [v, h,h',ave_const]
  simpa only [he, hv, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    using ave_pi_prod v

end Uniform


/-- Both moments of a seed are equal and real. A grid without the duplicated
point is accommodated by setting the parameter to zero. -/
structure Letter (T : Type) [Fintype T] (μ : ℝ) where
  val : T → ℂ
  unit : ∀ t, ‖val t‖ = 1
  mean : ave val = (μ : ℂ)
  second : ave (fun t => (val t) ^ 2) = (μ : ℂ)

def seed {b : ℝ} [Fintype (Seed b)] {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (σ : A →+* ℂ) (hb : 1 ≤ Seed.cutoff b) : Letter (Seed b) (τ b) where
  val s := σ (Seed.value A s)
  unit s := Seed.norm_embedding_value A σ s
  mean := by
    have h := seed_power_sum σ hb (e := 1) (by decide) (by decide)
    simp only [pow_one] at h
    rw [ave, ← Finset.mul_sum, h, mul_one]
    simp only [τ, Complex.ofReal_inv, Complex.ofReal_natCast, Nat.card_eq_fintype_card]
  second := by
    rw [ave, ← Finset.mul_sum, seed_power_sum σ hb (by decide) le_rfl, mul_one]
    simp only [τ, Complex.ofReal_inv, Complex.ofReal_natCast, Nat.card_eq_fintype_card]

def ideal : Letter (Fin 4) 0 where
  val := ![1, -1, Complex.I, -Complex.I]
  unit := by
    intro t; fin_cases t <;> simp
  mean := by
    simp [ave, Fin.sum_univ_succ]
  second := by
    simp [ave, Fin.sum_univ_succ, Complex.I_sq]

section Features

variable {E T : Type} [Fintype T] [Fintype E] {μ : ℝ}

theorem re_ave (f : T → ℂ) : (ave f).re = ave (fun t => (f t).re) := by
  simp only [ave, Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul]

theorem im_ave (f : T → ℂ) : (ave f).im = ave (fun t => (f t).im) := by
  simp only [ave, Complex.im_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.im_ofReal_mul]

def proj (t : Bool) (x : ℂ) : ℝ := if t then x.im else x.re

def first (t : Bool) (μ : ℝ) : ℝ := if t then 0 else μ

def second (s t : Bool) (μ : ℝ) : ℝ :=
  if s = t then (if s then (1-μ)/2 else (1+μ)/2) else 0

theorem proj_mean (L : Letter T μ) (s : Bool) :
    ave (fun t => proj s (L.val t)) = first s μ := by
  cases s
  · exact (re_ave L.val).symm.trans (congrArg Complex.re L.mean)
  · exact (im_ave L.val).symm.trans (congrArg Complex.im L.mean)

theorem proj_second [Nonempty T] (L : Letter T μ) (s t : Bool) :
    ave (fun v => proj s (L.val v) * proj t (L.val v)) = second s t μ := by
  have h1 : ave (fun v => (L.val v).re * (L.val v).re) +
      ave (fun v => (L.val v).im * (L.val v).im) = 1 := by
    have hn (v : T) : (L.val v).re * (L.val v).re + (L.val v).im * (L.val v).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, L.unit, one_pow]
    simp only [ave, ← Finset.sum_add_distrib, ← mul_add, hn]
    exact ave_const 1
  have h2 := congrArg Complex.re L.second
  have h3 := congrArg Complex.im L.second
  rw [re_ave, Complex.ofReal_re] at h2
  rw [im_ave, Complex.ofReal_im] at h3
  simp only [pow_two, Complex.mul_re, Complex.mul_im, ave, mul_sub,
    mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h2 h3
  simp only [ave] at h1
  have hswap (x : T) : (L.val x).im * (L.val x).re = (L.val x).re * (L.val x).im := mul_comm _ _
  simp only [hswap] at h3
  cases s <;> cases t <;> simp only [ave, proj, second, Bool.false_eq_true,
    ite_false, ite_true, Bool.true_eq_false, hswap] <;> linarith

end Features


abbrev Index (E : Type) := Option (E × Bool)

variable {E T : Type} [DecidableEq E] [Fintype T] [Nonempty T] [Fintype E] {μ : ℝ}

def coeff (v : E → ℂ) : Index E → ℝ
  | none => 1
  | some (e,t) => proj t (v e)

def moment (μ : ℝ) : Index E → Index E → ℝ
  | none, none => 1
  | some (_,s), none => first s μ
  | none, some (_,t) => first t μ
  | some (e,s), some (d,t) =>
    if e = d then second s t μ else first s μ * first t μ

omit [Fintype E] in
theorem moment_cont (i j : Index E) : Continuous (fun μ => moment μ i j) := by
  rcases i with _|⟨e,s⟩ <;> rcases j with _|⟨d,t⟩ <;>
    simp only [moment, first, second] <;> (try split_ifs) <;> fun_prop

theorem coeff_moment (L : Letter T μ) (i j : Index E) :
    ave (fun u : E → T => coeff (L.val ∘ u) i * coeff (L.val ∘ u) j) = moment μ i j := by
  rcases i with _|⟨e,s⟩ <;> rcases j with _|⟨d,t⟩ <;>
    simp only [moment, coeff, Function.comp_apply, mul_one, one_mul]
  · exact ave_const _
  · exact (ave_at (fun v => proj t (L.val v)) d).trans (proj_mean L t)
  · exact (ave_at (fun v => proj s (L.val v)) e).trans (proj_mean L s)
  · split_ifs with h
    · subst d
      exact (ave_at (fun v => proj s (L.val v) * proj t (L.val v)) e).trans (proj_second L s t)
    · exact (ave_pair (fun v => proj s (L.val v)) (fun v => proj t (L.val v)) e d h).trans
        (congrArg₂ (· * ·) (proj_mean L s) (proj_mean L t))

def basis (e : E) (t : Bool) : E → ℂ :=
  fun i => if e = i then if t then Complex.I else 1 else 0

lemma expansion (v : E → ℂ) :
    ∑ i : E × Bool, coeff v (some i) • basis i.1 i.2 = v := by
  ext j
  all_goals
    simp [Fintype.sum_prod_type, Finset.sum_apply, basis, coeff, proj,
      Complex.real_smul, Finset.sum_add_distrib, add_comm, Complex.re_add_im]

variable {V : Type} [AddCommGroup V] [Module ℝ V]

def values (x : V) (f : (E → ℂ) →ₗ[ℝ] V) : Index E → V
  | none => x
  | some (e,t) => f (basis e t)

theorem affine_expansion (x : V) (f : (E → ℂ) →ₗ[ℝ] V) (v : E → ℂ) :
    ∑ i, coeff v i • values x f i = x + f v := by
  rw [Fintype.sum_option]
  simp only [coeff, values, one_smul]
  congr 1
  have he := congrArg f (expansion v)
  simp only [map_sum, map_smul, coeff] at he
  exact he


variable {m : ℕ}

abbrev Vec (m : ℕ) := Fin m → ℂ
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

def bil (Z : Mat m) (v w : Vec m) : ℝ := (star (solVec Z v) ⬝ᵥ w).re

def polar (Z : Mat m) (v w : Vec m) : ℝ :=
  (quadForm Z (v + w) - quadForm Z v - quadForm Z w) / 2

lemma polar_bil (Z : Mat m) (v w : Vec m) :
    polar Z v w = (bil Z v w + bil Z w v) / 2 := by
  simp only [polar, quadForm, solVec_add, star_add, add_dotProduct, dotProduct_add,
    Complex.add_re, bil]
  ring

lemma bil_scale (Z : Mat m) (v w : Vec m) (r s : ℝ) :
    bil Z (r • v) (s • w) = r * s * bil Z v w := by
  have he (r : ℝ) (v : Vec m) : r • v = (r : ℂ) • v := by
    ext; simp [Complex.real_smul]
  simp only [he, bil, solVec_smul_real, star_smul, RCLike.star_def, Complex.conj_ofReal,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  ring

omit [DecidableEq E] in
theorem quad_expansion (Z : Mat m) (v : Index E → Vec m) (r : Index E → ℝ) :
    quadForm Z (∑ i, r i • v i) =
      ∑ i, ∑ j, r i * r j * polar Z (v i) (v j) := by
  let L : Vec m →+ Vec m := {
    toFun := solVec Z
    map_zero' := solVec_zero_vec Z
    map_add' := solVec_add Z }
  have hsol : solVec Z (∑ i, r i • v i) = ∑ i, solVec Z (r i • v i) :=
    map_sum L _ _
  have hbil : quadForm Z (∑ i, r i • v i) =
      ∑ i, ∑ j, r i * r j * bil Z (v i) (v j) := by
    simp only [quadForm, hsol, star_sum, sum_dotProduct, dotProduct_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => bil_scale Z (v i) (v j) (r i) (r j)
  have hbil' : quadForm Z (∑ i, r i • v i) =
      ∑ i, ∑ j, r i * r j * bil Z (v j) (v i) := by
    rw [hbil, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [mul_comm (r j)]
  calc
    _ = (quadForm Z (∑ i, r i • v i) + quadForm Z (∑ i, r i • v i)) / 2 := by ring
    _ = _ := by
      nth_rw 1 [hbil]
      rw [hbil']
      simp only [← Finset.sum_add_distrib, Finset.sum_div, polar_bil, ← mul_div_assoc, mul_add]

/-- The expected quadratic cost has a fixed expression, depending on the
size and embedding of an alphabet only through the moment parameter. -/
def model (Z : Mat m) (v : Index E → Vec m) (μ : ℝ) : ℝ :=
  ∑ i, ∑ j, moment μ i j * polar Z (v i) (v j)

theorem ave_quad (L : Letter T μ) (Z : Mat m) (x : Vec m) (f : (E → ℂ) →ₗ[ℝ] Vec m) :
    ave (fun u : E → T => quadForm Z (x + f (L.val ∘ u))) = model Z (values x f) μ := by
  simp_rw [← affine_expansion x f, quad_expansion]
  unfold ave model
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← coeff_moment L i j, ave, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end TwoBand.Archimedean.Noise
