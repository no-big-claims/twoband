import TwoBand.Height.Interlacing

/-!
# Quantitative error estimates for the symmetric presentation (§9.6)

The four bounds in `build_interlaced_presentation_fixed` suffice for an arbitrarily
small normalized cost. Choose the mesh, the field, the dyadic parameter, a uniform
frame bound and then the symmetric degree, in that order. The extra 1 in the budget
allows a one-unit error in the integrated determinant.

The transfer lemma below takes a genuine `SymTransferData` and matching packet,
residue, norm and determinant data. It does not assert existence of adapted frame
rows or the volume comparison.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical Real
open Filter

namespace TwoBand.Height

variable {N : ℕ} {F : CyclotomicFieldData} {P : CorePartition N}
    {t a b : Fin N → ℕ} {Cls : Type} [DecidableEq Cls] {cls : F.G × Fin N → Cls}
    {m J₀ K : ℕ}

namespace SymPresentationResult

variable (pres : SymPresentationResult F P t a b cls m J₀ K)

/-- Sum of the three profile costs and the frame term, allowing unit
slack for the integrated determinant approximation. -/
def cost : ℝ :=
  pres.epsDisp + pres.epsRes + pres.epsGamma +
    Real.log pres.Λ * (∑ j, R_slot F (pres.q_pkt j)) + 1

/-- Conditions matching a concrete presentation to a volume comparison. -/
structure Realizes {ιV : Type*} [Fintype ιV]
    (D : SymTransferData (2*m) (Fintype.card F.G) ιV pres.ιP pres.ιH) : Prop where
  discr : D.D_E = D_E F
  radius : ∀ j, D.R_pkt j = R_slot F (pres.q_pkt j)
  pktArch : ∀ j, D.A_Gamma_pkt j = A_Gamma F (pres.q_pkt j)
  pktEnergy : ∀ j, D.W_pkt j = W_energy F (pres.q_pkt j)
  leaves : ∀ j, D.leafEnergySum j =
    ∑ l : Fin pres.D.numLeaves, W_energy F (pres.d_leaf j l) / pres.D.leafShare l
  scRadius : ∀ h, D.R_sc h = R_slot F (pres.q_sc h)
  scLog : ∀ h, D.B_sc h = B_slot F (pres.q_sc h)
  scSq : ∀ h, D.R2_sc h = R2_slot F (pres.q_sc h)
  scArch : ∀ h, D.A_Gamma_sc h = A_Gamma F (pres.q_sc h)
  scContact : ∀ h, D.C_sc h = C_slot F (pres.q_sc h)
  archTrace : D.A_real_t = A_real (traceStep P t)
  marks : A_star F P cls (fun s => (a s.2 : ℝ)) (fun s => (b s.2 : ℝ)) =
    (Fintype.card F.G : ℝ) * (D.C_P_val + D.D_P_val)
  frame : D.logLambda = Real.log pres.Λ
  det : D.D_mult_int ≤ D.L_inf + 1

theorem totalErr_le_cost {ιV : Type*} [Fintype ιV]
    (D : SymTransferData (2*m) (Fintype.card F.G) ιV pres.ιP pres.ιH)
    (h : pres.Realizes D) : D.totalErr ≤ pres.cost := by
  have hd : D.epsDisp = pres.epsDisp := by
    simp only [SymTransferData.epsDisp, epsDisp, h.leaves, h.pktEnergy]
  have hr : D.epsRes = pres.epsRes := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.discr, h.scRadius, h.scLog, h.scSq, h.scArch, h.scContact]
    exact (W_energy_eq_explicit F (pres.hq_sc_step i)).symm
  have hg : D.epsGamma = pres.epsGamma := by
    simp only [SymTransferData.epsGamma, epsGamma, h.pktArch, h.scArch,
      SymTransferData.A_sym, A_sym_target, symBlockBudget, h.marks, h.archTrace]
    push_cast
    ring
  unfold cost SymTransferData.totalErr
  rw [hd, hr, hg]
  simp only [SymTransferData.epsMet, h.frame, h.radius]
  linarith only [h.det]

theorem normalized_error {ιV : Type*} [Fintype ιV]
    (D : SymTransferData (2*m) (Fintype.card F.G) ιV pres.ιP pres.ιH)
    (h : pres.Realizes D) {ε : ℝ}
    (hc : pres.cost ≤ ε * ((Fintype.card F.G : ℝ) * (dynkinIndex (2*m) : ℝ))) :
    D.totalErr / ((Fintype.card F.G : ℝ) * (dynkinIndex (2*m) : ℝ)) ≤ ε := by
  have hp := dynkinIndex_pos_real D.hn
  have he : (0 : ℝ) < Fintype.card F.G := Nat.cast_pos.mpr D.he
  exact (div_le_iff₀ (mul_pos he hp)).mpr ((pres.totalErr_le_cost D h).trans hc)

end SymPresentationResult

namespace Presentation

/-- A direct lower bound for the cubic normalizing factor. -/
lemma cubic_le_index (m : ℕ) : (m : ℝ)^3 ≤ dynkinIndex (2*m) := by
  rw [dynkinIndex_cast_real]
  push_cast
  linarith only [show 0 ≤ (m : ℝ)^3 by positivity,
    show 0 ≤ (m : ℝ)^2 by positivity, Nat.cast_nonneg (α := ℝ) m]

/-- Divide the error among the four choices of scale. -/
lemma eventually_ratio (c : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ n : ℕ, B ≤ n → c ≤ δ * (n : ℝ) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (c/δ)
  refine ⟨B+1,by omega,fun n hn => ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ hd).mp (hB.le.trans (Nat.cast_le.mpr (by omega)))

/-- Mesh contribution after division by the cubic denominator. -/
lemma mesh_error {A j m e δ : ℝ} (ha : 0 ≤ A) (he : 0 ≤ e)
    (hj : 0 < j) (hm : j ≤ m) (h : A ≤ δ * j^2) :
    e*A*(m/4)*(1 + m/j)^2 ≤ δ * (e*m^3) := by
  have hm0 := hj.trans_le hm
  have h1 := (one_le_div hj).mpr hm
  calc e*A*(m/4)*(1 + m/j)^2
    _ ≤ e*A*(m/4)*(2*(m/j))^2 := by gcongr; linarith
    _ = e * m^3 * (A / j^2) := by ring
    _ ≤ e * m^3 * δ := by gcongr; exact (div_le_iff₀ (by positivity)).mpr h
    _ = _ := mul_comm _ _

/-- Standing charges (dispersion, one unit per residue and metric error)
are quadratic. The remaining residue and cluster charges are cubic. -/
lemma operation_errors {e m d o z Z K C R W M u L δ : ℝ}
    (he : 1 ≤ e) (hm : 1 ≤ m) (hd : 0 ≤ d) (_ho : 0 ≤ o)
    (hz : 0 ≤ z) (hC : 0 ≤ C) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hM : 0 < M) (hu : 0 < u) (hL : 0 ≤ L)
    (hK : 0 < K) (hmK : K ≤ m)
    (hop : o ≤ e*m*d) (hZ : z ≤ m*Z) (hZ0 : 0 ≤ Z)
    (harch : d * W * Z^2 ≤ δ * (M*u))
    (hres : d * (6*C) * (1+2*Z)^2 ≤ δ * K)
    (hsmall : d * (3*Z*C + 2 + L*R*Z) + 1 ≤ δ * m) :
    o * (3*z*C + 1) + o * (6*K*C*(1 + 2*z/K)^2 + 1) +
    o * (W * z^2 / (M*u)) + L * (o * (R*z)) + 1 ≤
    3 * δ * (e*m^3) := by
  have he0 : 0 < e := by linarith
  have hm0 : 0 < m := by linarith
  have har : o * (W*z^2 / (M*u)) ≤ δ * (e*m^3) := by
    calc o * (W*z^2 / (M*u))
      _ ≤ e*m*d * (W*(m*Z)^2 / (M*u)) := by gcongr
      _ = (d*W*Z^2 / (M*u)) * (e*m^3) := by ring
      _ ≤ _ := by gcongr; exact (div_le_iff₀ (by positivity)).mpr harch
  have hr : o * (6*K*C*(1 + 2*z/K)^2) ≤ δ * (e*m^3) := by
    have hr1 : 1 + 2*z/K ≤ m * (1+2*Z) / K := by
      rw [le_div_iff₀ hK, add_mul, div_mul_cancel₀ _ hK.ne']
      linarith
    calc o * (6*K*C*(1 + 2*z/K)^2)
      _ ≤ e*m*d * (6*K*C*(m * (1+2*Z)/K)^2) := by gcongr
      _ = (d * (6*C) * (1+2*Z)^2 / K) * (e*m^3) := by field_simp
      _ ≤ _ := by gcongr; exact (div_le_iff₀ hK).mpr hres
  have hs : o * (3*z*C + 2 + L*R*z) + 1 ≤ δ * (e*m^3) := by
    have hone : 1 ≤ e*m^2 := one_le_mul_of_one_le_of_one_le he (one_le_pow₀ hm)
    calc o * (3*z*C + 2 + L*R*z) + 1
      _ ≤ e*m*d * (3*(m*Z)*C + 2*m + L*R*(m*Z)) + e*m^2 := by
        gcongr; linarith
      _ = (d * (3*Z*C + 2 + L*R*Z) + 1) * (e*m^2) := by ring
      _ ≤ δ * m * (e*m^2) := by gcongr
      _ = δ * (e*m^3) := by ring
  linarith only [hr, har, hs]

end Presentation
/-- Uniform quantitative choice of parameters for the profile costs of
Proposition 9.7. No empirical constant is assumed. The cluster bound is
independent of the field degree. -/
theorem prop_E_presentation_cost (P : CorePartition N)
    (t a b : Fin N → ℕ) (ha : ∀ i, a i ≤ b i) (hb : ∀ i, b i ≤ 2 * t i)
    (C_cl : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J₀ M₀ : ℕ, 1 ≤ J₀ ∧ ∀ (F : CyclotomicFieldData), M₀ ≤ F.M →
      (∀ h₀ : (ZMod F.M)ˣ, (clusterSet F h₀).card ≤ C_cl) →
      ∃ K : ℕ, 1 ≤ K ∧ ∀ Λ : ℝ, 1 ≤ Λ → 2 ≤ Λ^2 →
      ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∀ {Mark Cls : Type} [DecidableEq Cls] (act : F.G → Mark → Mark) (mark : Fin N → Mark)
        (cls : F.G × Fin N → Cls),
        ValidClassPartition F act (fun s => (a s.2 : ℝ)) (fun s => mark s.2) cls →
      ∃ pres : SymPresentationResult F P t a b cls m J₀ K, pres.Λ = Λ ∧
        pres.cost ≤ ε * ((Fintype.card F.G : ℝ) * (dynkinIndex (2*m) : ℝ)) := by
  let δ := ε/4
  have hd : 0 < δ := by unfold δ; positivity
  let T := max 1 (Finset.univ.sup fun i : Fin N => t i + b i)
  let Z := 4 * (T : ℝ) + 1
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hu := P.hu_min
  have hl := Real.log_nonneg ((one_le_div hu).mpr P.hu_lt.le)
  let W := 56 * (N : ℝ) * (C_cl : ℝ) * Real.log (P.u_max / P.u_min)
  have hw : 0 ≤ W := by unfold W; positivity
  obtain ⟨J₀,hJ,hmsh⟩ := Presentation.eventually_ratio (archCrossBound P b) hd
  let d := 2 * (3 + 4*(J₀ : ℝ)*(N : ℝ))
  have hd0 : 0 ≤ d := by unfold d; positivity
  obtain ⟨M₁, -, hM₁⟩ := Presentation.eventually_ratio (d*W*Z^2) (mul_pos hd hu)
  obtain ⟨M₂, -, hM₂⟩ := Presentation.eventually_ratio (2 * P.u_max + 1) hu
  refine ⟨J₀, max M₁ M₂ + 1, hJ, ?_⟩
  intro F hM hcl
  have hm₁ : M₁ ≤ F.M-1 := by omega
  have hm₂ : M₂ ≤ F.M-1 := by omega
  have hm0 : 0 < ((F.M-1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := F.M_prime.two_le; omega)
  have hsep : 2 * P.u_max < ((F.M-1 : ℕ) : ℝ) * P.u_min := by
    linarith only [hM₂ _ hm₂]
  have har : d * W * Z^2 ≤ δ * (((F.M-1 : ℕ) : ℝ)*P.u_min) := by
    exact (hM₁ _ hm₁).trans_eq (by ring)
  obtain ⟨C,hC,hcore⟩ := W_energy_core_quadratic_bound F P
  obtain ⟨K,hK,hr⟩ := Presentation.eventually_ratio (d*(6*C)*(1+2*Z)^2) hd
  refine ⟨K,hK,?_⟩
  intro Λ hΛ hΛ2
  let e := (Fintype.card F.G : ℝ)
  have he : 1 ≤ e := by
    unfold e; exact_mod_cast (show 1 ≤ Fintype.card F.G from Fintype.card_pos)
  let R := (4 + 6*(K:ℝ)) * (e*(4*(N:ℝ)+1) / P.u_min)
  have hR : 0 ≤ R := by unfold R e; positivity
  have hlog := Real.log_nonneg hΛ
  obtain ⟨m₁, -, hs⟩ := Presentation.eventually_ratio (d * (3*Z*C+2+Real.log Λ*R*Z)+1) hd
  refine ⟨max m₁ (max J₀ K), by omega, ?_⟩
  intro m hm Mark Cls _ act mark cls valid
  have hm1 : 1 ≤ m := by omega
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hJ' : (1:ℝ) ≤ J₀ := by exact_mod_cast hJ
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hmJ : (J₀:ℝ) ≤ m := Nat.cast_le.mpr (by omega)
  have hmK : (K:ℝ) ≤ m := Nat.cast_le.mpr (by omega)
  let o := e * (3 + 4 * (J₀:ℝ) * (N:ℝ)) * ((m:ℝ)+1)
  let z := 2 * ((2*m*T : ℕ) : ℝ) + 1
  have ho : 0 ≤ o := by unfold o e; positivity
  have hz0 : 0 ≤ z := by unfold z; positivity
  have hop : o ≤ e * m * d := by
    unfold o d
    calc _ ≤ e * (3 + 4 * (J₀:ℝ) * (N:ℝ)) * ((m:ℝ)+m) := by
              have he0 : 0 ≤ e := le_trans zero_le_one he
              gcongr
         _ = _ := by ring
  have hZ : z ≤ (m:ℝ) * Z := by unfold z Z; push_cast; linarith only [hm']
  have charges := Presentation.operation_errors he hm' hd0 ho hz0 hC hR hw hm0 hu
    hlog hK' hmK hop hZ hz har (hr K le_rfl) (hs m (by omega))
  have mesh := Presentation.mesh_error (archCrossBound_nonneg P b)
    (le_trans zero_le_one he) (lt_of_lt_of_le zero_lt_one hJ') hmJ
    ((hmsh _ le_rfl).trans (mul_le_mul_of_nonneg_left (by nlinarith only [hJ']) hd.le))
  obtain ⟨pres,hpresΛ,hdsp,hres,hgamma,hmass⟩ := build_interlaced_presentation_fixed
    F P t a b ha hb act mark cls valid hsep C_cl hcl hC hcore m J₀ K hm1 hJ hK Λ hΛ hΛ2
  refine ⟨pres,hpresΛ,?_⟩
  have hmCost : Real.log Λ * (∑ j, R_slot F (pres.q_pkt j)) ≤ Real.log Λ * (o * (R*z)) := by
    apply mul_le_mul_of_nonneg_left _ hlog
    exact hmass.trans_eq (by dsimp only [R,o,z,e,T]; ring)
  have htotal : pres.cost ≤ ε * (e * (m:ℝ)^3) := by
    unfold SymPresentationResult.cost
    rw [hpresΛ]
    change |pres.epsDisp| ≤ o * (3*z*C+1) at hdsp
    change |pres.epsRes| ≤ o * (6*(K:ℝ)*C*(1+2*z/(K:ℝ))^2+1) at hres
    change pres.epsGamma ≤ o * (W*z^2/(((F.M-1 : ℕ):ℝ)*P.u_min)) +
      e*archCrossBound P b*((m:ℝ)/4)*(1+(m:ℝ)/(J₀:ℝ))^2 at hgamma
    unfold δ at charges mesh
    linarith only [charges, mesh, (le_abs_self _).trans hdsp, (le_abs_self _).trans hres, hgamma, hmCost]
  exact htotal.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Presentation.cubic_le_index m) (Nat.cast_nonneg _)) hε.le)

end TwoBand.Height
